import ProofsLean.BusLayout
import ProofsLean.Issue
import ProofsLean.PlusOne
import ProofsLean.Masks
import ProofsLean.MaskedPEMemory
import ProofsLean.ControlNormalization
import ProofsLean.Forwarding

/-! A deliberately partial instruction fragment: direct PE-memory reads,
the parsed integer ALU request, and masked or unmasked memory writes. This
composes existing datapath pieces without claiming timing, hazards, or
ISA-wide operand legality. -/
namespace ProofsLean.MNCore.PEMemory

open ProofsLean.MNCore.Issue

structure IntegerRegisterFiles where
  lm0 : Memory .lm0
  lm1 : Memory .lm1
  grf0 : Memory .grf0
  grf1 : Memory .grf1
  t : Memory .t
  maskRegisters : ProofsLean.MNCore.Masks.RegisterFile

structure DirectMemoryAccess where
  bank : Bank
  width : Width
  address : Fin bank.capacity
  deriving DecidableEq, Repr

structure ParsedIntegerContext where
  pe : Fin 4
  cycle : Fin 4
  bar0 : BitVec 12
  bar1 : BitVec 12
  tWord : BitVec 32
  group : Fin 4
  l2b : Fin 2
  l1b : Fin 8
  mab : Fin 16
  deriving DecidableEq, Repr

/-- Coordinates shared by the four PEs in one MAB, with per-PE BAR/T state. -/
structure ParsedPEGroupContext where
  group : Fin 4
  l2b : Fin 2
  l1b : Fin 8
  mab : Fin 16
  bar0 : Fin 4 → BitVec 12
  bar1 : Fin 4 → BitVec 12
  tWord : Fin 4 → BitVec 32

def ParsedPEGroupContext.at (groupContext : ParsedPEGroupContext)
    (pe cycle : Fin 4) : ParsedIntegerContext where
  pe := pe
  cycle := cycle
  bar0 := groupContext.bar0 pe
  bar1 := groupContext.bar1 pe
  tWord := groupContext.tWord pe
  group := groupContext.group
  l2b := groupContext.l2b
  l1b := groupContext.l1b
  mab := groupContext.mab

def ParsedIntegerContext.linearIndex (context : ParsedIntegerContext) : Nat :=
  (((context.group.val * 2 + context.l2b.val) * 8 + context.l1b.val) * 16 +
    context.mab.val) * 4 + context.pe.val

def ParsedIntegerContext.ofLinearIndex (index : Fin 4096) : ParsedIntegerContext where
  pe := ⟨index.val % 4, by have h := index.isLt; omega⟩
  cycle := 0
  bar0 := 0
  bar1 := 0
  tWord := 0
  group := ⟨index.val / 1024, by have h := index.isLt; omega⟩
  l2b := ⟨index.val / 512 % 2, by have h := index.isLt; omega⟩
  l1b := ⟨index.val / 64 % 8, by have h := index.isLt; omega⟩
  mab := ⟨index.val / 4 % 16, by have h := index.isLt; omega⟩

theorem ParsedIntegerContext.linearIndex_ofLinearIndex (index : Fin 4096) :
    (ParsedIntegerContext.ofLinearIndex index).linearIndex = index.val := by
  simp [ParsedIntegerContext.linearIndex, ParsedIntegerContext.ofLinearIndex]
  have h := index.isLt
  omega

theorem ParsedIntegerContext.linearIndex_lt (context : ParsedIntegerContext) :
    context.linearIndex < 4096 := by
  simp [ParsedIntegerContext.linearIndex]
  have hg := context.group.isLt
  have hl2 := context.l2b.isLt
  have hl1 := context.l1b.isLt
  have hm := context.mab.isLt
  have hp := context.pe.isLt
  omega

inductive ParsedIntegerInput where
  | memory (access : DirectMemoryAccess) (rounded : Bool)
  | fixed (value : IntegerALU.Bus)
  | forward (kind : ParsedForward) (rounded : Bool)
  deriving DecidableEq, Repr

def replicateIntegerLane : (precision : IntegerALU.Precision) → Nat → IntegerALU.Bus
  | .long, value =>
      let lane := BitVec.ofNat 64 value
      ⟨lane, lane⟩
  | .word, value =>
      let lane := BitVec.ofNat 32 value
      let longword := lane ++ lane
      ⟨longword, longword⟩
  | .half, value =>
      let lane := BitVec.ofNat 16 value
      let longword := lane ++ lane ++ lane ++ lane
      ⟨longword, longword⟩


def issueBankToRegisterBank : ProofsLean.MNCore.Issue.Bank → Option Bank
  | .lm0 => some .lm0
  | .lm1 => some .lm1
  | .grf0 => some .grf0
  | .grf1 => some .grf1
  | .t => some .t
  | .l1bm | .l2bm | .pdm | .dram | .omr => none

def parsedRegionAddressAt (region : ProofsLean.MNCore.Issue.Region) (cycle : Fin 4) : Nat :=
  match cycle.val with
  | 0 => region.address0
  | 1 => region.address1
  | 2 => region.address2
  | _ => region.address3

def parsedWidth? (encoded : Nat) : Option Width :=
  match encoded with
  | 1 => some .word
  | 2 => some .long
  | 4 => some .double
  | _ => none

/-- Syntactic PE-address modes accepted by the direct-memory transition.
This is separate from value semantics: unsupported address encodings are
malformed instructions and should fail before partial lowering returns unknown. -/
def ParsedOperand.directMemoryAddressModeValid : ParsedOperand → Bool
  | .mem access _ _ _ _ =>
      match issueBankToRegisterBank access.bank with
      | none => false
      | some bank =>
          (parsedWidth? access.region.width).isSome &&
            (!access.region.tIndirect || bank == .lm0) &&
            (access.region.madpe.isNone || bank == .lm0 || bank == .lm1)
  | _ => true

/-- Resolve the memory address fields of a parsed operand for one PE and cycle.
This intentionally rejects rounded inputs and banks outside the PE memories.
The surrounding caller still supplies current BAR and T values. -/
def ParsedOperand.toDirectMemoryAccessMode? (operand : ParsedOperand)
    (allowDestinationMask : Bool)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    Option DirectMemoryAccess :=
  match operand with
  | .mem access negated extended rounded mask =>
      if negated || extended || rounded || (!allowDestinationMask && mask.isSome) then none else
      match issueBankToRegisterBank access.bank, parsedWidth? access.region.width with
      | some bank, some width =>
          if (access.region.tIndirect && bank != .lm0) ||
              (access.region.madpe.isSome && bank != .lm0 && bank != .lm1) then none
          else
            let cycleAddress := parsedRegionAddressAt access.region cycle
            let effective := if bank == .t then cycle.val * 4 else
              let bar := if bank == .lm0 then bar0.toNat
                else if bank == .lm1 then bar1.toNat else 0
              let indirect := if access.region.tIndirect then tWord.toNat else 0
              let madpe := match access.region.madpe with
                | some threshold => if pe.val ≤ threshold then width.words else 0
                | none => 0
              let raw := bar + indirect + cycleAddress + madpe
              (raw / width.words * width.words) % bank.capacity
            some ⟨bank, width, ⟨effective, by
              by_cases isT : bank = .t
              · subst bank
                simp [effective, Bank.capacity]
                have hc := cycle.isLt
                omega
              · simp [effective, isT]
                exact Nat.mod_lt _ (Bank.capacity_positive bank)⟩⟩
      | none, _ | _, none => none
  | _ => none


def ParsedOperand.toDirectMemoryAccess? (operand : ParsedOperand)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    Option DirectMemoryAccess :=
  ParsedOperand.toDirectMemoryAccessMode? operand false pe cycle bar0 bar1 tWord

/-- Integer ALU reads ignore memory source sign, extension, and mask selectors.
Rounded sources are kept out of this raw-access lowering. -/
def ParsedOperand.toUnroundedIntegerSourceAccess? (operand : ParsedOperand)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    Option DirectMemoryAccess :=
  match operand with
  | .mem access _ _ false _ =>
      ParsedOperand.toDirectMemoryAccess? (.mem access false false false none)
        pe cycle bar0 bar1 tWord
  | _ => none

theorem parsedIntegerUnroundedSourceAccess_ignores_attributes
    (access : Access) (negated extended : Bool) (mask : Option ParsedMask)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    ParsedOperand.toUnroundedIntegerSourceAccess?
      (.mem access negated extended false mask) pe cycle bar0 bar1 tWord =
      ParsedOperand.toDirectMemoryAccess? (.mem access false false false none)
        pe cycle bar0 bar1 tWord := rfl

theorem parsedIntegerRoundedSourceAccess_is_rejected
    (access : Access) (mask : Option ParsedMask)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    ParsedOperand.toUnroundedIntegerSourceAccess?
      (.mem access false false true mask) pe cycle bar0 bar1 tWord = none := rfl

def ParsedOperand.toIntegerMaskSourceAccess? (operand : ParsedOperand)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    Option (DirectMemoryAccess × Bool) :=
  match operand with
  | .mem access _ _ rounded _ =>
      (ParsedOperand.toDirectMemoryAccess? (.mem access false false false none)
        pe cycle bar0 bar1 tWord).map (fun resolved => (resolved, rounded))
  | _ => none

theorem parsedIntegerMaskSourceAccess_preserves_rounding_ignores_attributes
    (access : Access) (negated extended rounded : Bool) (mask : Option ParsedMask)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    ParsedOperand.toIntegerMaskSourceAccess?
      (.mem access negated extended rounded mask) pe cycle bar0 bar1 tWord =
      (ParsedOperand.toDirectMemoryAccess? (.mem access false false false none)
        pe cycle bar0 bar1 tWord).map (fun resolved => (resolved, rounded)) := rfl

def ParsedFixed.integerValue (fixed : ParsedFixed) (precision : IntegerALU.Precision)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16) (pe : Fin 4) : Nat :=
  match fixed with
  | .l2bid => group.val * 2 + l2b.val
  | .l1bid => l1b.val
  | .mabid => mab.val
  | .peid => mab.val * 4 + pe.val
  | .subpeid => pe.val
  | .msb1 => 2 ^ (precision.width - 1)

theorem parsed_fixed_integerValue_ofLinearIndex (fixed : ParsedFixed)
    (precision : IntegerALU.Precision) (index : Fin 4096) :
    ParsedFixed.integerValue fixed precision
      (ParsedIntegerContext.ofLinearIndex index).group
      (ParsedIntegerContext.ofLinearIndex index).l2b
      (ParsedIntegerContext.ofLinearIndex index).l1b
      (ParsedIntegerContext.ofLinearIndex index).mab
      (ParsedIntegerContext.ofLinearIndex index).pe =
    match fixed with
    | .l2bid => index.val / 512
    | .l1bid => index.val / 64 % 8
    | .mabid => index.val / 4 % 16
    | .peid => index.val % 64
    | .subpeid => index.val % 4
    | .msb1 => 2 ^ (precision.width - 1) := by
  cases fixed <;> simp [ParsedFixed.integerValue, ParsedIntegerContext.ofLinearIndex] <;> omega

example : ParsedFixed.integerValue .l2bid .long 1 1 0 0 0 = 3 := by decide
example : ParsedFixed.integerValue .l1bid .long 0 0 7 0 0 = 7 := by decide
example : ParsedFixed.integerValue .mabid .long 0 0 0 15 0 = 15 := by decide
example : ParsedFixed.integerValue .peid .long 0 0 0 15 3 = 63 := by decide

def roundNearestEven (kept remainder midpoint : Nat) : Nat :=
  kept + if midpoint < remainder || (remainder == midpoint && kept % 2 == 1)
    then 1 else 0

theorem roundNearestEven_tie_even (kept midpoint : Nat)
    (even : kept % 2 = 0) :
    roundNearestEven kept midpoint midpoint = kept := by
  simp [roundNearestEven, even]

theorem roundNearestEven_tie_odd (kept midpoint : Nat)
    (odd : kept % 2 = 1) :
    roundNearestEven kept midpoint midpoint = kept + 1 := by
  simp [roundNearestEven, odd]

/-- Rust `read_alu_input` converts each rounded single word through the MN-Core
half format: 1/6/9 sign/exponent/mantissa bits, round-to-nearest-even, no subnormals. -/
def roundSingleWordToHalf (word : BitVec 32) : BitVec 16 :=
  let raw := word.toNat
  let sign := raw / 2 ^ 31
  let exponent := raw / 2 ^ 23 % 256
  let mantissa := raw % 2 ^ 23
  let signBit := sign * 2 ^ 15
  if exponent == 0 then 0
  else if exponent == 255 then BitVec.ofNat 16 (signBit + 63 * 2 ^ 9)
  else
    let significand := 2 ^ 23 + mantissa
    let kept := significand / 2 ^ 14
    let remainder := significand % 2 ^ 14
    let rounded := roundNearestEven kept remainder (2 ^ 13)
    let carried := rounded == 2 ^ 10
    let halfExponent : Int := Int.ofNat exponent - 96 + if carried then 1 else 0
    if halfExponent >= 63 then BitVec.ofNat 16 (signBit + 63 * 2 ^ 9)
    else if halfExponent <= 0 then 0
    else BitVec.ofNat 16 (signBit + halfExponent.toNat * 2 ^ 9 +
      if carried then 0 else rounded % 2 ^ 9)

def roundSingleWordBusToHalf (words : WordBus) : WordBus := fun index =>
  match index.val with
  | 0 => roundSingleWordToHalf (words 0) ++ roundSingleWordToHalf (words 1)
  | 1 => roundSingleWordToHalf (words 2) ++ roundSingleWordToHalf (words 3)
  | _ => 0

def roundSingleInputBusToHalf (bus : IntegerALU.Bus) : IntegerALU.Bus :=
  pack (roundSingleWordBusToHalf (unpackALUBus bus))

theorem roundSingleWordBusToHalf_lane0 (words : WordBus) :
    IntegerALU.lane .half (pack (roundSingleWordBusToHalf words)) 0 =
      roundSingleWordToHalf (words 3) := by
  simp only [IntegerALU.lane, IntegerALU.Precision.width,
    roundSingleWordBusToHalf, pack, Fin.val_zero, Fin.val_one]
  simp only [Nat.reduceMul]
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  exact BitVec.extractLsb'_append_eq_right

theorem roundSingleWordBusToHalf_lane1 (words : WordBus) :
    IntegerALU.lane .half (pack (roundSingleWordBusToHalf words)) 1 =
      roundSingleWordToHalf (words 2) := by
  simp only [IntegerALU.lane, IntegerALU.Precision.width,
    roundSingleWordBusToHalf, pack, Fin.val_zero, Fin.val_one]
  simp only [Nat.reduceMul]
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
  simp

theorem roundSingleWordBusToHalf_lane2 (words : WordBus) :
    IntegerALU.lane .half (pack (roundSingleWordBusToHalf words)) 2 =
      roundSingleWordToHalf (words 1) := by
  simp only [IntegerALU.lane, IntegerALU.Precision.width,
    roundSingleWordBusToHalf, pack, Fin.val_zero, Fin.val_one]
  simp only [Nat.reduceMul]
  rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
  exact BitVec.extractLsb'_append_eq_right

theorem roundSingleWordBusToHalf_lane3 (words : WordBus) :
    IntegerALU.lane .half (pack (roundSingleWordBusToHalf words)) 3 =
      roundSingleWordToHalf (words 0) := by
  simp only [IntegerALU.lane, IntegerALU.Precision.width,
    roundSingleWordBusToHalf, pack, Fin.val_zero, Fin.val_one]
  simp only [Nat.reduceMul]
  rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
  rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
  simp

theorem roundSingleInputBusToHalf_lane0 (bus : IntegerALU.Bus) :
    IntegerALU.lane .half (roundSingleInputBusToHalf bus) 0 =
      roundSingleWordToHalf (unpackALUBus bus 3) := by
  simpa [roundSingleInputBusToHalf] using
    roundSingleWordBusToHalf_lane0 (unpackALUBus bus)

theorem roundSingleInputBusToHalf_lane1 (bus : IntegerALU.Bus) :
    IntegerALU.lane .half (roundSingleInputBusToHalf bus) 1 =
      roundSingleWordToHalf (unpackALUBus bus 2) := by
  simpa [roundSingleInputBusToHalf] using
    roundSingleWordBusToHalf_lane1 (unpackALUBus bus)

theorem roundSingleInputBusToHalf_lane2 (bus : IntegerALU.Bus) :
    IntegerALU.lane .half (roundSingleInputBusToHalf bus) 2 =
      roundSingleWordToHalf (unpackALUBus bus 1) := by
  simpa [roundSingleInputBusToHalf] using
    roundSingleWordBusToHalf_lane2 (unpackALUBus bus)

theorem roundSingleInputBusToHalf_lane3 (bus : IntegerALU.Bus) :
    IntegerALU.lane .half (roundSingleInputBusToHalf bus) 3 =
      roundSingleWordToHalf (unpackALUBus bus 0) := by
  simpa [roundSingleInputBusToHalf] using
    roundSingleWordBusToHalf_lane3 (unpackALUBus bus)

example : roundSingleWordToHalf 0x3f800000 = 0x3e00 := by decide
example : roundSingleWordToHalf 0x3f802000 = 0x3e00 := by decide
example : roundSingleWordToHalf 0x3f806000 = 0x3e02 := by decide
example : roundSingleWordToHalf 0x3f807fff = 0x3e02 := by decide
example : roundSingleWordToHalf 0x3f804000 = 0x3e01 := by decide
example : roundSingleWordToHalf 0x00000001 = 0 := by decide
example : roundSingleWordToHalf 0x30000000 = 0 := by decide
example : roundSingleWordToHalf 0x30800000 = 0x0200 := by decide
example : roundSingleWordToHalf 0x4f7fffff = 0x7e00 := by decide
example : roundSingleWordToHalf 0x7f800000 = 0x7e00 := by decide
example : roundSingleWordToHalf 0xff800000 = 0xfe00 := by decide

def ParsedOperand.toParsedIntegerInput? (operand : ParsedOperand)
    (precision : IntegerALU.Precision)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16) (pe cycle : Fin 4)
    (bar0 bar1 : BitVec 12) (tWord : BitVec 32) : Option ParsedIntegerInput :=
  match operand with
  | .fixed fixed =>
      some (.fixed (replicateIntegerLane precision
        (ParsedFixed.integerValue fixed precision group l2b l1b mab pe)))
  | .forward kind _ _ rounded => some (.forward kind rounded)
  | .mem access _ _ rounded _ =>
      (ParsedOperand.toDirectMemoryAccess? (.mem access false false false none)
        pe cycle bar0 bar1 tWord).map (fun resolved => .memory resolved rounded)
  | _ =>
      (ParsedOperand.toDirectMemoryAccess? operand pe cycle bar0 bar1 tWord).map
        (fun resolved => .memory resolved false)

theorem parsed_fixed_integer_input
    (fixed : ParsedFixed) (precision : IntegerALU.Precision)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16) (pe cycle : Fin 4)
    (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    ParsedOperand.toParsedIntegerInput? (.fixed fixed) precision
      group l2b l1b mab pe cycle bar0 bar1 tWord =
        some (.fixed (replicateIntegerLane precision
          (ParsedFixed.integerValue fixed precision group l2b l1b mab pe))) := rfl

theorem parsed_integer_memory_input_ignores_negation_extension
    (access : Access) (negated extended : Bool) (precision : IntegerALU.Precision)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    ParsedOperand.toParsedIntegerInput?
      (.mem access negated extended false none) precision group l2b l1b mab pe cycle
      bar0 bar1 tWord =
    (ParsedOperand.toDirectMemoryAccess? (.mem access false false false none)
      pe cycle bar0 bar1 tWord).map (fun resolved => .memory resolved false) := rfl

theorem parsed_forward_integer_input (kind : ParsedForward) (negated extended rounded : Bool)
    (precision : IntegerALU.Precision)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    ParsedOperand.toParsedIntegerInput?
      (.forward kind negated extended rounded) precision group l2b l1b mab pe cycle
      bar0 bar1 tWord = some (.forward kind rounded) := rfl

theorem parsed_integer_memory_input_preserves_rounding_and_ignores_mask
    (access : Access) (negated extended rounded : Bool) (mask : Option ParsedMask)
    (precision : IntegerALU.Precision)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    ParsedOperand.toParsedIntegerInput?
      (.mem access negated extended rounded mask) precision group l2b l1b mab pe cycle
      bar0 bar1 tWord =
    (ParsedOperand.toDirectMemoryAccess? (.mem access false false false none)
      pe cycle bar0 bar1 tWord).map (fun resolved => .memory resolved rounded) := rfl

def ParsedOperand.toDirectMemoryDestination? (operand : ParsedOperand)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    Option DirectMemoryAccess :=
  ParsedOperand.toDirectMemoryAccessMode? operand true pe cycle bar0 bar1 tWord

def ParsedOperand.toUnmaskedDirectDestination? (operand : ParsedOperand)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    Option DirectMemoryAccess :=
  match operand with
  | .mem _ _ _ _ none =>
      ParsedOperand.toDirectMemoryAccess? operand pe cycle bar0 bar1 tWord
  | _ => none

def ParsedOperand.toMaskRegisterEntry? (operand : ParsedOperand) : Option (Fin 15) :=
  match operand with
  | .omr entry _ =>
      if h : 1 ≤ entry.val ∧ entry.val < 16 then
        some ⟨entry.val - 1, by omega⟩ else none
  | _ => none

def parsedOperandHasSingleLineWriteMask : ParsedOperand → Bool
  | .mem _ _ _ _ mask | .bar _ _ mask | .omr _ mask => mask.isSome
  | _ => false

def trimMaskSelectorModifiers (text : String) : List Char :=
  (text.toList.reverse.dropWhile fun c => c == 't' || c == 'p').reverse

def parseMaskSelectorDigits : List Char → Nat → Option Nat
  | [], value => some value
  | digit :: rest, value =>
      if 48 ≤ digit.toNat && digit.toNat ≤ 57 then
        parseMaskSelectorDigits rest (value * 10 + digit.toNat - 48)
      else none

def parseMaskSelector? (text : String) : Option ParsedMask := do
  let chars := trimMaskSelectorModifiers text
  let (longLong, body) :=
    if chars.take 6 == "$llimr".toList then (true, "$imr".toList ++ chars.drop 6)
    else if chars.take 2 == "ll".toList then (true, chars.drop 2)
    else (false, chars)
  if body.take 4 == "$imr".toList then
    let rawDigits := body.drop 4
    let digits := if rawDigits.head? == some '+' then rawDigits.drop 1 else rawDigits
    if digits.isEmpty then none else
    let index ← parseMaskSelectorDigits digits 0
    if h : index < 256 then some (.entry longLong ⟨index, h⟩) else none
  else
    match body with
    | [b3, b2, b1, b0] =>
        if [b3, b2, b1, b0].all (fun bit => bit == '0' || bit == '1') then
          let value := (if b3 == '1' then 8 else 0) +
            (if b2 == '1' then 4 else 0) +
            (if b1 == '1' then 2 else 0) + (if b0 == '1' then 1 else 0)
          some (.pattern longLong (BitVec.ofNat 4 value))
        else none
    | _ => none

theorem parseMaskSelector_pattern :
    parseMaskSelector? "1010" = some (.pattern false 10) := by
  rfl

theorem parseMaskSelector_ll_imr :
    parseMaskSelector? "ll$imr7tp" = some (.entry true 7) := by
  rfl

theorem parseMaskSelector_positive_imr :
    parseMaskSelector? "$imr+7" = some (.entry false 7) := by
  rfl

theorem parseMaskSelector_llimr :
    parseMaskSelector? "$llimr15p" = some (.entry true 15) := by
  rfl

theorem parseMaskSelector_rejects_u8_overflow :
    parseMaskSelector? "$imr256" = none := by
  rfl

theorem parseMaskSelector_rejects_bad_pattern :
    parseMaskSelector? "10x0" = none := by
  rfl

def maskDirectiveDigit? (base : Nat) (digit : Char) : Option Nat :=
  let code := digit.toNat
  if 48 ≤ code && code ≤ 57 then
    let value := code - 48
    if value < base then some value else none
  else if base == 16 && 65 ≤ code && code ≤ 70 then some (code - 55)
  else if base == 16 && 97 ≤ code && code ≤ 102 then some (code - 87)
  else none

def parseMaskDirectiveDigits (base : Nat) : List Char → Nat → Option Nat
  | [], value => some value
  | digit :: rest, value => do
      let digitValue ← maskDirectiveDigit? base digit
      parseMaskDirectiveDigits base rest (value * base + digitValue)

def parseMaskDirectiveNumber? (text : String) : Option Nat := do
  let chars := text.toList
  let (base, rawDigits) :=
    if chars.take 2 == "0x".toList then (16, chars.drop 2)
    else if chars.take 2 == "0b".toList then (2, chars.drop 2)
    else (10, chars)
  let digits := if rawDigits.head? == some '+' then rawDigits.drop 1 else rawDigits
  if digits.isEmpty then none else
  let value ← parseMaskDirectiveDigits base digits 0
  if value < 2 ^ 64 then some value else none

def parseMaskDirectiveTargets : List Char → ParsedMaskTargets → Option ParsedMaskTargets
  | [], targets => some targets
  | target :: rest, targets =>
      match target with
      | 'r' => parseMaskDirectiveTargets rest { targets with grf0 := true }
      | 's' => parseMaskDirectiveTargets rest { targets with grf1 := true }
      | 't' => parseMaskDirectiveTargets rest { targets with t := true }
      | 'm' => parseMaskDirectiveTargets rest { targets with lm0 := true }
      | 'n' => parseMaskDirectiveTargets rest { targets with lm1 := true }
      | 'k' => parseMaskDirectiveTargets rest { targets with maskRegister := true }
      | _ => none

def parseMaskDirectiveOperator? (operator : String) :
    Option (Nat × ParsedMaskTargets) := do
  let chars := operator.toList
  if chars.take 4 != "mask".toList then none else
  let suffix := chars.drop 4
  let (widthWords, targets) :=
    if suffix.take 2 == "ll".toList then (4, suffix.drop 2)
    else if suffix.head? == some 'l' then (2, suffix.drop 1)
    else (2, suffix)
  let targets ← parseMaskDirectiveTargets targets {}
  some (widthWords, targets)

def splitMaskDirectiveWhitespace : List Char → List Char → List String → List String
  | [], current, tokens =>
      if current.isEmpty then tokens.reverse
      else (String.ofList current.reverse :: tokens).reverse
  | char :: rest, current, tokens =>
      if char.isWhitespace then
        if current.isEmpty then splitMaskDirectiveWhitespace rest [] tokens
        else splitMaskDirectiveWhitespace rest [] (String.ofList current.reverse :: tokens)
      else splitMaskDirectiveWhitespace rest (char :: current) tokens

def parseMaskDirective? (text : String) : Option ParsedLine := do
  let tokens := splitMaskDirectiveWhitespace text.toList [] []
  let [operator, address] := tokens | none
  let (widthWords, targets) ← parseMaskDirectiveOperator? operator
  let entry ← parseMaskDirectiveNumber? address
  some (.maskDirective widthWords targets ⟨entry % 256, Nat.mod_lt _ (by decide)⟩)

/-- The mask operator parser can only produce the two instruction widths used
by the directive syntax, so its width component is already in a finite range. -/
theorem parseMaskDirectiveOperator_width_inFiniteEnvelope
    (operator : String) (widthWords : Nat) (targets : ParsedMaskTargets)
    (parsed : parseMaskDirectiveOperator? operator = some (widthWords, targets)) :
    widthWords = 2 ∨ widthWords = 4 := by
  simp [parseMaskDirectiveOperator?] at parsed
  rcases parsed with ⟨_, parsed⟩
  rcases Option.bind_eq_some_iff.mp parsed with ⟨parsedTargets, _, pairEq⟩
  by_cases isLong : List.take 2 (List.drop 4 operator.toList) = ['l', 'l']
  · simp_all
  · by_cases isLong : operator.toList[4]? = some 'l'
    · simp_all
    · simp_all

/-- Complete parsed mask lines inherit the finite width from their parsed
operator. The selector bound is an explicit legality premise because the
syntax parser casts to u8 while the assembler accepts only selectors 0..31. -/
theorem parseMaskDirective_inFiniteEnvelope
    (text : String) (widthWords : Nat) (targets : ParsedMaskTargets)
    (entry : Fin 256)
    (parsed : parseMaskDirective? text =
      some (.maskDirective widthWords targets entry))
    (entryBound : entry.val < 32) :
    (.maskDirective widthWords targets entry : ParsedLine).maskDirectiveInFiniteEnvelope := by
  unfold parseMaskDirective? at parsed
  cases tokensEq : splitMaskDirectiveWhitespace text.toList [] [] with
  | nil => simp [tokensEq] at parsed
  | cons operator rest =>
    cases rest with
    | nil => simp [tokensEq] at parsed
    | cons address tail =>
      cases tail with
      | nil =>
        simp [tokensEq] at parsed
        rcases Option.bind_eq_some_iff.mp parsed with ⟨pair, operatorParsed, numberParsed⟩
        rcases pair with ⟨parsedWidth, parsedTargets⟩
        rcases Option.bind_eq_some_iff.mp numberParsed with
          ⟨parsedNumber, _, lineEq⟩
        have widthEq : parsedWidth = widthWords := by
          injection lineEq with someEq
          injection someEq with widthEq
        rw [← widthEq]
        exact ⟨parseMaskDirectiveOperator_width_inFiniteEnvelope operator
          parsedWidth parsedTargets operatorParsed, entryBound⟩
      | cons extra more => simp [tokensEq] at parsed

theorem parseMaskDirective_targets_and_u8_cast :
    parseMaskDirective? "maskllrstmnk 0x123" = some
      (.maskDirective 4 (⟨true, true, true, true, true, true⟩ : ParsedMaskTargets) 35) := by
  rfl

theorem parseMaskDirective_binary_entry_cast :
    parseMaskDirective? "maskl 0b111111111" =
      some (.maskDirective 2 {} 255) := by
  rfl

theorem parseMaskDirective_decimal_plus :
    parseMaskDirective? "maskk +257" =
      some (.maskDirective 2 { maskRegister := true } 1) := by
  rfl

theorem parseMaskDirective_u64_max_casts_to_u8 :
    parseMaskDirective? "mask 18446744073709551615" =
      some (.maskDirective 2 {} 255) := by
  rfl

theorem parseMaskDirective_rejects_u64_overflow :
    parseMaskDirective? "mask 18446744073709551616" = none := by
  rfl

theorem parseMaskDirective_rejects_bad_target :
    parseMaskDirective? "maskx 1" = none := by
  rfl

theorem parseMaskDirective_rejects_extra_token :
    parseMaskDirective? "mask 1 trailing" = none := by
  rfl

theorem parsed_mask_directive_updates_runtime_state (state : ParsedMaskDirective) :
    (parseMaskDirective? "maskllm 258").map
      (fun line => ParsedLine.updateMaskState line state) =
        some ⟨4, ⟨false, false, false, true, false, false⟩, 2⟩ := by
  rfl

/-- Resolve the write mask for one PE cycle. Explicit selectors take priority;
the caller supplies an already-resolved multiline directive when no selector
appears on the OMR destination. -/
def resolveParsedMaskFlags? (mask : ParsedMask)
    (registers : ProofsLean.MNCore.Masks.RegisterFile) (cycle : Fin 4) :
    Option (BitVec 4) :=
  match mask with
  | .pattern _ bits =>
      some (if bits.getLsbD (3 - cycle.val) then BitVec.allOnes 4 else 0)
  | .entry _ index =>
      let index := index.val
      if index == 0 then some (BitVec.allOnes 4)
      else if h : index < 16 then
        some (registers ⟨index - 1, by omega⟩ cycle)
      else if h : index < 256 then
        some (if (index / 2 ^ (3 - cycle.val)) % 2 == 1
          then BitVec.allOnes 4 else 0)
      else none

theorem mask_entry_zero_selects_all_cycles
    (registers : ProofsLean.MNCore.Masks.RegisterFile) (cycle : Fin 4) :
    resolveParsedMaskFlags? (.entry false 0) registers cycle =
      some (BitVec.allOnes 4) := by
  simp [resolveParsedMaskFlags?]

theorem mask_entry_32_is_pattern_not_entry_zero
    (registers : ProofsLean.MNCore.Masks.RegisterFile) (cycle : Fin 4) :
    resolveParsedMaskFlags? (.entry false 32) registers cycle = some 0 := by
  have hs : 3 - cycle.val = 0 ∨ 3 - cycle.val = 1 ∨
      3 - cycle.val = 2 ∨ 3 - cycle.val = 3 := by omega
  rcases hs with h | h | h | h <;> simp [resolveParsedMaskFlags?, h]

theorem mask_entry_255_selects_all_cycles
    (registers : ProofsLean.MNCore.Masks.RegisterFile) (cycle : Fin 4) :
    resolveParsedMaskFlags? (.entry false 255) registers cycle =
      some (BitVec.allOnes 4) := by
  have hs : 3 - cycle.val = 0 ∨ 3 - cycle.val = 1 ∨
      3 - cycle.val = 2 ∨ 3 - cycle.val = 3 := by omega
  rcases hs with h | h | h | h <;> simp [resolveParsedMaskFlags?, h]

theorem parsed_mask_selector_32_resolves_as_cycle_pattern
    (registers : ProofsLean.MNCore.Masks.RegisterFile) (cycle : Fin 4) :
    (parseMaskSelector? "$imr32").bind
      (fun mask => resolveParsedMaskFlags? mask registers cycle) = some 0 := by
  have hp : parseMaskSelector? "$imr32" = some (.entry false 32) := rfl
  rw [hp]
  exact mask_entry_32_is_pattern_not_entry_zero registers cycle

structure PEWordSelection where
  flags : BitVec 4
  longLong : Bool
  deriving DecidableEq, Repr

def parsedMaskLongLong : ParsedMask → Bool
  | .pattern ll _ | .entry ll _ => ll

def resolveParsedMaskSelection? (mask : ParsedMask)
    (registers : ProofsLean.MNCore.Masks.RegisterFile) (cycle : Fin 4) :
    Option PEWordSelection :=
  (resolveParsedMaskFlags? mask registers cycle).map fun flags =>
    ⟨flags, parsedMaskLongLong mask⟩

/-- OMR flag selection is independent of the directive's word width. -/
def resolveOmrDirectiveSelection? (directive : ParsedMaskDirective)
    (registers : ProofsLean.MNCore.Masks.RegisterFile) (cycle : Fin 4) :
    Option (BitVec 4) :=
  if directive.targets.maskRegister && directive.entry != 0 then
    resolveParsedMaskFlags? (.entry (directive.widthWords == 4)
      directive.entry)
      registers cycle
  else none

def directiveTargetsBank (targets : ParsedMaskTargets) : Bank → Bool
  | .lm0 => targets.lm0
  | .lm1 => targets.lm1
  | .grf0 => targets.grf0
  | .grf1 => targets.grf1
  | .t => targets.t

def resolveMemoryDirectiveSelection? (directive : ParsedMaskDirective) (bank : Bank)
    (registers : ProofsLean.MNCore.Masks.RegisterFile) (cycle : Fin 4) :
    Option PEWordSelection :=
  if directiveTargetsBank directive.targets bank && directive.entry != 0 then
    resolveParsedMaskSelection? (.entry (directive.widthWords == 4)
      directive.entry)
      registers cycle
  else none

example (registers : ProofsLean.MNCore.Masks.RegisterFile) (cycle : Fin 4) :
    resolveOmrDirectiveSelection?
      { targets := { maskRegister := true }, entry := 1 } registers cycle =
      some (registers 0 cycle) := by
  simp [resolveOmrDirectiveSelection?, resolveParsedMaskFlags?,
    ProofsLean.MNCore.Masks.readEntry]

example (registers : ProofsLean.MNCore.Masks.RegisterFile) (cycle : Fin 4) :
    resolveOmrDirectiveSelection? {} registers cycle = none := by
  simp [resolveOmrDirectiveSelection?]

def ParsedOperand.resolveOmrWriteSelection? (operand : ParsedOperand)
    (registers : ProofsLean.MNCore.Masks.RegisterFile) (cycle : Fin 4)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool) : Option (BitVec 4) :=
  match operand with
  | .omr _ (some mask) => resolveParsedMaskFlags? mask registers cycle
  | .omr _ none =>
      if hasSingleLineMask then some (BitVec.allOnes 4)
      else some ((resolveOmrDirectiveSelection? directive registers cycle).getD
        (BitVec.allOnes 4))
  | _ => none

def ParsedOperand.resolveMemoryWriteSelection? (operand : ParsedOperand) (bank : Bank)
    (registers : ProofsLean.MNCore.Masks.RegisterFile) (cycle : Fin 4)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool) :
    Option PEWordSelection :=
  match operand with
  | .mem _ _ _ _ (some mask) => resolveParsedMaskSelection? mask registers cycle
  | .mem _ _ _ _ none =>
      if hasSingleLineMask then some ⟨BitVec.allOnes 4, true⟩
      else some ((resolveMemoryDirectiveSelection? directive bank registers cycle).getD
        ⟨BitVec.allOnes 4, true⟩)
  | .bar lm1 _ (some mask) => resolveParsedMaskSelection? mask registers cycle
  | .bar lm1 _ none =>
      let bank := if lm1 then .lm1 else .lm0
      if hasSingleLineMask then some ⟨BitVec.allOnes 4, true⟩
      else some ((resolveMemoryDirectiveSelection? directive bank registers cycle).getD
        ⟨BitVec.allOnes 4, true⟩)
  | _ => none

def resolveFlushSelection? (flush : Option ParsedMask)
    (registers : ProofsLean.MNCore.Masks.RegisterFile) (cycle : Fin 4) :
    Option (Option PEWordSelection) :=
  match flush with
  | none => some none
  | some mask => (resolveParsedMaskSelection? mask registers cycle).map some

theorem resolveParsedMaskSelection?_always_resolves (mask : ParsedMask)
    (registers : ProofsLean.MNCore.Masks.RegisterFile) (cycle : Fin 4) :
    ∃ selection, resolveParsedMaskSelection? mask registers cycle = some selection := by
  cases mask with
  | pattern longLong bits =>
      exact ⟨⟨if bits.getLsbD (3 - cycle.val) then BitVec.allOnes 4 else 0,
        longLong⟩, by simp [resolveParsedMaskSelection?, resolveParsedMaskFlags?,
          parsedMaskLongLong]⟩
  | entry longLong index =>
      have indexLt : index.val < 256 := index.isLt
      by_cases indexZero : index.val == 0
      · refine ⟨⟨BitVec.allOnes 4, longLong⟩, ?_⟩
        simp [resolveParsedMaskSelection?, resolveParsedMaskFlags?, parsedMaskLongLong,
          indexZero]
      · by_cases indexSmall : index.val < 16
        · refine ⟨⟨registers ⟨index.val - 1, by omega⟩ cycle, longLong⟩, ?_⟩
          simp [resolveParsedMaskSelection?, resolveParsedMaskFlags?, parsedMaskLongLong, indexZero,
            indexSmall]
        · refine ⟨⟨if (index.val / 2 ^ (3 - cycle.val)) % 2 == 1
            then BitVec.allOnes 4 else 0, longLong⟩, ?_⟩
          simp [resolveParsedMaskSelection?, resolveParsedMaskFlags?, parsedMaskLongLong, indexZero,
            indexSmall, indexLt]

theorem resolveFlushSelection?_always_resolves
    (flush : Option ParsedMask) (registers : ProofsLean.MNCore.Masks.RegisterFile)
    (cycle : Fin 4) :
    ∃ selection, resolveFlushSelection? flush registers cycle = some selection := by
  cases flush with
  | none => exact ⟨none, rfl⟩
  | some mask =>
      obtain ⟨selection, resolved⟩ :=
        resolveParsedMaskSelection?_always_resolves mask registers cycle
      exact ⟨some selection, by simp [resolveFlushSelection?, resolved]⟩

def parsedExprHasSingleLineWriteMask (expression : ParsedExpr) : Bool :=
  expression.destinations.any parsedOperandHasSingleLineWriteMask

theorem parsed_issue_line_mask_flag_iff
    (expressions : List ParsedExpr) :
    expressions.any parsedExprHasSingleLineWriteMask = true ↔
      ∃ expression, expression ∈ expressions ∧
        parsedExprHasSingleLineWriteMask expression = true := by
  simp [List.any_eq_true]

theorem parsed_issue_line_mask_cancels_unmasked_memory_target
    (expressions : List ParsedExpr)
    (registers : ProofsLean.MNCore.Masks.RegisterFile) (cycle : Fin 4)
    (directive : ParsedMaskDirective) (bank : Bank) (access : Access)
    (lineHasMask : expressions.any parsedExprHasSingleLineWriteMask = true) :
    ParsedOperand.resolveMemoryWriteSelection?
      (.mem access false false false none) bank registers cycle directive
      (expressions.any parsedExprHasSingleLineWriteMask) =
      some ⟨BitVec.allOnes 4, true⟩ := by
  simp [lineHasMask, ParsedOperand.resolveMemoryWriteSelection?]

theorem single_line_mask_cancels_omr_directive
    (registers : ProofsLean.MNCore.Masks.RegisterFile) (cycle : Fin 4)
    (directive : ParsedMaskDirective) :
    ParsedOperand.resolveOmrWriteSelection? (.omr 1 none) registers cycle directive true =
      some (BitVec.allOnes 4) := by
  simp [ParsedOperand.resolveOmrWriteSelection?]

theorem own_omr_mask_precedes_multiline_directive
    (registers : ProofsLean.MNCore.Masks.RegisterFile) (cycle : Fin 4)
    (directive : ParsedMaskDirective) (mask : ParsedMask) :
    ParsedOperand.resolveOmrWriteSelection? (.omr 1 (some mask)) registers cycle directive true =
      resolveParsedMaskFlags? mask registers cycle := rfl

theorem own_memory_mask_precedes_multiline_directive
    (registers : ProofsLean.MNCore.Masks.RegisterFile) (cycle : Fin 4)
    (directive : ParsedMaskDirective) (bank : Bank) (access : Access)
    (mask : ParsedMask) :
    ParsedOperand.resolveMemoryWriteSelection?
      (.mem access false false false (some mask)) bank registers cycle directive true =
      resolveParsedMaskSelection? mask registers cycle := rfl

theorem single_line_mask_cancels_memory_directive
    (registers : ProofsLean.MNCore.Masks.RegisterFile) (cycle : Fin 4)
    (directive : ParsedMaskDirective) (bank : Bank) (access : Access) :
    ParsedOperand.resolveMemoryWriteSelection?
      (.mem access false false false none) bank registers cycle directive true =
      some ⟨BitVec.allOnes 4, true⟩ := by
  simp [ParsedOperand.resolveMemoryWriteSelection?]

theorem single_line_bar_write_mask_cancels_multiline_directive
    (registers : ProofsLean.MNCore.Masks.RegisterFile) (cycle : Fin 4)
    (directive : ParsedMaskDirective) :
    ParsedOperand.resolveMemoryWriteSelection? (.bar true 1 none) .lm1
      registers cycle directive true = some ⟨BitVec.allOnes 4, true⟩ := by
  simp [ParsedOperand.resolveMemoryWriteSelection?]

theorem untargeted_memory_uses_unmasked_selection
    (registers : ProofsLean.MNCore.Masks.RegisterFile) (cycle : Fin 4)
    (directive : ParsedMaskDirective) (bank : Bank) (access : Access)
    (notTargeted : directiveTargetsBank directive.targets bank = false) :
    ParsedOperand.resolveMemoryWriteSelection?
      (.mem access false false false none) bank registers cycle directive false =
      some ⟨BitVec.allOnes 4, true⟩ := by
  simp [ParsedOperand.resolveMemoryWriteSelection?, resolveMemoryDirectiveSelection?,
    notTargeted]

example (registers : ProofsLean.MNCore.Masks.RegisterFile) :
    resolveParsedMaskFlags? (.pattern false 8) registers 0 =
      some (BitVec.allOnes 4) := by simp [resolveParsedMaskFlags?]
example (registers : ProofsLean.MNCore.Masks.RegisterFile) :
    resolveParsedMaskFlags? (.pattern false 8) registers 1 = some 0 := by simp [resolveParsedMaskFlags?]

def ParsedAluName.integerInputCount (name : ParsedAluName) : Nat :=
  name.inputCount

structure ParsedIntegerAccesses where
  op : ParsedOp
  sourceX : DirectMemoryAccess
  sourceY : DirectMemoryAccess
  destination : DirectMemoryAccess
  hasIntegerRequest : ∃ precision aluOp,
    op.integerRequest = .ok (.integer precision aluOp)

structure ParsedMaskedIntegerAccesses where
  op : ParsedOp
  sourceX : ParsedIntegerInput
  sourceY : ParsedIntegerInput
  destination : DirectMemoryAccess
  writeSelection : PEWordSelection
  flushSelection : Option PEWordSelection
  hasRequest : ∃ request, op.executionRequest = .ok request

def ParsedIntegerAccesses.locations (accesses : ParsedIntegerAccesses) :=
  (accesses.sourceX, accesses.sourceY, accesses.destination)

structure ParsedIntegerMaskAccesses where
  op : ParsedOp
  sourceX : DirectMemoryAccess
  sourceY : DirectMemoryAccess
  sourceXRounded : Bool
  sourceYRounded : Bool
  destination : Fin 15
  selection : BitVec 4
  hasIntegerRequest : ∃ precision aluOp,
    op.integerRequest = .ok (.integer precision aluOp)

structure ParsedIntegerMaskInputAccesses where
  op : ParsedOp
  sourceX : ParsedIntegerInput
  sourceY : ParsedIntegerInput
  destination : Fin 15
  selection : BitVec 4
  hasIntegerRequest : ∃ precision aluOp,
    op.integerRequest = .ok (.integer precision aluOp)

structure ParsedIntegerMaskMemoryThenInputAccesses where
  op : ParsedOp
  sourceX : ParsedIntegerInput
  sourceY : ParsedIntegerInput
  memory : DirectMemoryAccess
  memorySelection : PEWordSelection
  destination : Fin 15
  omrSelection : BitVec 4
  hasIntegerRequest : ∃ precision aluOp,
    op.integerRequest = .ok (.integer precision aluOp)

structure ParsedIntegerMaskInputThenMemoryAccesses where
  op : ParsedOp
  sourceX : ParsedIntegerInput
  sourceY : ParsedIntegerInput
  destination : Fin 15
  omrSelection : BitVec 4
  memoryOperand : ParsedOperand
  memory : DirectMemoryAccess
  hasIntegerRequest : ∃ precision aluOp,
    op.integerRequest = .ok (.integer precision aluOp)

def ParsedIntegerMaskAccesses.locations (accesses : ParsedIntegerMaskAccesses) :=
  (accesses.sourceX, accesses.sourceY, accesses.destination)

structure ParsedIntegerNoWriteAccesses where
  op : ParsedOp
  sourceX : ParsedIntegerInput
  sourceY : ParsedIntegerInput
  flushSelection : Option PEWordSelection
  hasRequest : ∃ request, op.executionRequest = .ok request

structure ParsedIntegerBarAccesses where
  op : ParsedOp
  sourceX : ParsedIntegerInput
  sourceY : ParsedIntegerInput
  lm1 : Bool
  writeSelection : PEWordSelection
  flushSelection : Option PEWordSelection
  hasRequest : ∃ request, op.executionRequest = .ok request

/-- Lower the memory-only ALU expression subset from ParsedExpr to explicit
per-cycle accesses. Inputs with unsupported transformations, non-memory
sources, and instructions whose exact inputs are not represented stay out. -/
def ParsedExpr.toDirectIntegerAccesses? (expression : ParsedExpr)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    Option ParsedIntegerAccesses :=
  match expression.op with
  | .alu name (some _) _ _ =>
      match hRequest : expression.op.integerRequest with
      | .ok (.integer precision aluOp) =>
          if expression.flush.isSome then none else
          match expression.sources, expression.destinations with
          | [source], [destination] =>
              if ParsedAluName.integerInputCount name != 1 then none else
              match ParsedOperand.toUnroundedIntegerSourceAccess? source pe cycle bar0 bar1 tWord,
                    ParsedOperand.toUnmaskedDirectDestination? destination pe cycle bar0 bar1 tWord with
              | some sourceAccess, some destinationAccess =>
                  some ⟨expression.op, sourceAccess, sourceAccess, destinationAccess,
                    ⟨precision, aluOp, hRequest⟩⟩
              | _, _ => none
          | [sourceX, sourceY], [destination] =>
              if ParsedAluName.integerInputCount name != 2 then none else
              match ParsedOperand.toUnroundedIntegerSourceAccess? sourceX pe cycle bar0 bar1 tWord,
                    ParsedOperand.toUnroundedIntegerSourceAccess? sourceY pe cycle bar0 bar1 tWord,
                    ParsedOperand.toUnmaskedDirectDestination? destination pe cycle bar0 bar1 tWord with
              | some xAccess, some yAccess, some destinationAccess =>
                  some ⟨expression.op, xAccess, yAccess, destinationAccess,
                    ⟨precision, aluOp, hRequest⟩⟩
              | _, _, _ => none
          | _, _ => none
      | _ => none
  | _ => none

/-- Lower an integer ALU expression with a direct PE-memory destination,
resolving its explicit or multiline write mask and output flush for this cycle. -/
def ParsedExpr.toDirectMaskedIntegerAccessesInLine? (expression : ParsedExpr)
    (registers : ProofsLean.MNCore.Masks.RegisterFile)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    Option ParsedMaskedIntegerAccesses :=
  match expression.op with
  | .alu name (some parsedPrecision) _ _ =>
      match hRequest : expression.op.executionRequest with
      | .ok (.integer precision aluOp) =>
          match expression.sources, expression.destinations with
          | [source], [destination] =>
              if ParsedAluName.integerInputCount name != 1 then none else
              match ParsedOperand.toParsedIntegerInput? source parsedPrecision.laneWidth
                  group l2b l1b mab pe cycle bar0 bar1 tWord with
              | none => none
              | some sourceAccess =>
                  match ParsedOperand.toDirectMemoryDestination? destination pe cycle bar0 bar1 tWord with
                  | none => none
                  | some destinationAccess =>
                      match ParsedOperand.resolveMemoryWriteSelection? destination
                          destinationAccess.bank registers cycle directive
                          hasSingleLineMask,
                          resolveFlushSelection? expression.flush registers cycle with
                      | some writeSelection, some flushSelection =>
                          some ⟨expression.op, sourceAccess, sourceAccess, destinationAccess,
                            writeSelection, flushSelection, ⟨.integer precision aluOp, hRequest⟩⟩
                      | _, _ => none
          | [sourceX, sourceY], [destination] =>
              if ParsedAluName.integerInputCount name != 2 then none else
              match ParsedOperand.toParsedIntegerInput? sourceX parsedPrecision.laneWidth
                    group l2b l1b mab pe cycle bar0 bar1 tWord,
                    ParsedOperand.toParsedIntegerInput? sourceY parsedPrecision.laneWidth
                    group l2b l1b mab pe cycle bar0 bar1 tWord with
              | some xAccess, some yAccess =>
                  match ParsedOperand.toDirectMemoryDestination? destination pe cycle bar0 bar1 tWord with
                  | none => none
                  | some destinationAccess =>
                      match ParsedOperand.resolveMemoryWriteSelection? destination
                          destinationAccess.bank registers cycle directive
                          hasSingleLineMask,
                          resolveFlushSelection? expression.flush registers cycle with
                      | some writeSelection, some flushSelection =>
                          some ⟨expression.op, xAccess, yAccess, destinationAccess,
                            writeSelection, flushSelection, ⟨.integer precision aluOp, hRequest⟩⟩
                      | _, _ => none
              | _, _ => none
          | _, _ => none
      | _ => none
  | .zero | .immediate .. =>
      match hRequest : expression.op.executionRequest with
      | .ok request =>
          match expression.sources, expression.destinations with
          | [], [destination] =>
              match ParsedOperand.toDirectMemoryDestination? destination pe cycle bar0 bar1 tWord with
              | none => none
              | some destinationAccess =>
                  match ParsedOperand.resolveMemoryWriteSelection? destination
                      destinationAccess.bank registers cycle directive hasSingleLineMask,
                      resolveFlushSelection? expression.flush registers cycle with
                  | some writeSelection, some flushSelection =>
                      some ⟨expression.op, .memory destinationAccess false, .memory destinationAccess false,
                        destinationAccess, writeSelection, flushSelection, ⟨request, hRequest⟩⟩
                  | _, _ => none
          | _, _ => none
      | _ => none
  | _ => none

def ParsedExpr.toDirectMaskedIntegerAccesses? (expression : ParsedExpr)
    (registers : ProofsLean.MNCore.Masks.RegisterFile)
    (directive : ParsedMaskDirective)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    Option ParsedMaskedIntegerAccesses :=
  ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression registers directive
    (parsedExprHasSingleLineWriteMask expression) group l2b l1b mab pe cycle bar0 bar1 tWord

/-- Lower every direct PE-memory destination of one integer ALU expression.
Each destination receives the same prepared ALU result, in source order. -/
def ParsedExpr.toDirectMaskedIntegerWritesInLine? (expression : ParsedExpr)
    (registers : ProofsLean.MNCore.Masks.RegisterFile)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    Option (List ParsedMaskedIntegerAccesses) :=
  match expression.op, expression.destinations with
  | .alu .., _ :: _ =>
      expression.destinations.mapM fun destination =>
        ParsedExpr.toDirectMaskedIntegerAccessesInLine?
          { expression with destinations := [destination] }
          registers directive hasSingleLineMask group l2b l1b mab pe cycle
          bar0 bar1 tWord
  | _, _ => none

def parsedTwoDestinationInteger : ParsedExpr where
  op := .alu .inc (some .i) false none
  sources := [.mem ⟨.lm0, ⟨2, 0, 0, 0, 0, false, none⟩⟩ false false false none]
  destinations := [
    .mem ⟨.lm1, ⟨2, 0, 0, 0, 0, false, none⟩⟩ false false false none,
    .mem ⟨.grf0, ⟨2, 0, 0, 0, 0, false, none⟩⟩ false false false none]
  flush := none
  text := "iinc $lm0v $lr0v $ls0v"

theorem parsed_integer_multiple_destinations_lower_in_order :
    (ParsedExpr.toDirectMaskedIntegerWritesInLine? parsedTwoDestinationInteger
      (fun _ _ => 0) {} false 0 0 0 0 0 0 0 0 0).map
      (List.map fun accesses => accesses.destination) =
        some [⟨.lm1, .long, ⟨0, by decide⟩⟩,
          ⟨.grf0, .long, ⟨0, by decide⟩⟩] := by
  decide

inductive ParsedConstantDestination where
  | memory (accesses : ParsedMaskedIntegerAccesses)
  | maskRegister (entry : Fin 15)
  | noWrite

def ParsedExpr.toDirectMaskedConstantDestination? (expression : ParsedExpr)
    (registers : ProofsLean.MNCore.Masks.RegisterFile)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32)
    (destination : ParsedOperand) : Option ParsedConstantDestination :=
  match destination with
  | .nowrite => some .noWrite
  | .omr _ _ => do
      let entry ← ParsedOperand.toMaskRegisterEntry? destination
      let _ ← ParsedOperand.resolveOmrWriteSelection? destination registers cycle
        directive hasSingleLineMask
      some (.maskRegister entry)
  | _ => do
      let oneDestination := { expression with destinations := [destination] }
      let lowered ← ParsedExpr.toDirectMaskedIntegerAccessesInLine? oneDestination
        registers directive hasSingleLineMask group l2b l1b mab pe cycle bar0 bar1 tWord
      some (.memory lowered)

/-- Lower all zero/imm/immu destinations in source order. -/
def ParsedExpr.toDirectMaskedConstantDestinations? (expression : ParsedExpr)
    (registers : ProofsLean.MNCore.Masks.RegisterFile)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    List ParsedOperand → Option (List ParsedConstantDestination)
  | [] => some []
  | destination :: rest => do
      let first ← ParsedExpr.toDirectMaskedConstantDestination? expression registers directive
        hasSingleLineMask group l2b l1b mab pe cycle bar0 bar1 tWord destination
      let tail ← ParsedExpr.toDirectMaskedConstantDestinations? expression registers directive
        hasSingleLineMask group l2b l1b mab pe cycle bar0 bar1 tWord rest
      some (first :: tail)

/-- Lower each destination of zero/imm/immu independently, as the Rust executor
writes the same computed bus to every destination in source order. -/
def ParsedExpr.toDirectMaskedConstantWrites? (expression : ParsedExpr)
    (registers : ProofsLean.MNCore.Masks.RegisterFile)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    Option (List ParsedConstantDestination) :=
  match expression.op with
  | .zero | .immediate .. =>
      ParsedExpr.toDirectMaskedConstantDestinations? expression registers directive
        hasSingleLineMask group l2b l1b mab pe cycle bar0 bar1 tWord expression.destinations
  | _ => none

theorem ParsedExpr.toDirectMaskedIntegerAccessesInLine_constant_sources_are_memory
    (expression : ParsedExpr) (registers : ProofsLean.MNCore.Masks.RegisterFile)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32)
    (isConstant : expression.op = .zero ∨
      ∃ payload sparse, expression.op = .immediate payload sparse)
    (accesses : ParsedMaskedIntegerAccesses)
    (lowered : ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression registers directive
      hasSingleLineMask group l2b l1b mab pe cycle bar0 bar1 tWord = some accesses) :
    accesses.sourceX = .memory accesses.destination false ∧
      accesses.sourceY = .memory accesses.destination false := by
  cases expression with
  | mk op sources destinations flush text =>
      rcases isConstant with isZero | ⟨payload, sparse, isImmediate⟩
      · cases isZero
        cases sources with
        | nil =>
            cases destinations with
            | nil => simp [ParsedExpr.toDirectMaskedIntegerAccessesInLine?,
                ParsedOp.executionRequest] at lowered
            | cons destination tail =>
                cases tail with
                | nil =>
                    cases direct : ParsedOperand.toDirectMemoryDestination?
                        destination pe cycle bar0 bar1 tWord with
                    | none => simp [ParsedExpr.toDirectMaskedIntegerAccessesInLine?,
                        ParsedOp.executionRequest, direct] at lowered
                    | some directAccess =>
                        cases selection : ParsedOperand.resolveMemoryWriteSelection?
                            destination directAccess.bank registers cycle directive
                            hasSingleLineMask with
                        | none => simp [ParsedExpr.toDirectMaskedIntegerAccessesInLine?,
                            ParsedOp.executionRequest, direct, selection] at lowered
                        | some writeSelection =>
                            cases flushSelection : resolveFlushSelection? flush registers cycle with
                            | none => simp [ParsedExpr.toDirectMaskedIntegerAccessesInLine?,
                                ParsedOp.executionRequest, direct, selection, flushSelection]
                                at lowered
                            | some flushSel =>
                                simp [ParsedExpr.toDirectMaskedIntegerAccessesInLine?,
                                  ParsedOp.executionRequest, direct, selection, flushSelection]
                                  at lowered
                                cases lowered
                                constructor <;> rfl
                | cons second rest =>
                    simp [ParsedExpr.toDirectMaskedIntegerAccessesInLine?,
                      ParsedOp.executionRequest] at lowered
          | cons source rest =>
              simp [ParsedExpr.toDirectMaskedIntegerAccessesInLine?,
                ParsedOp.executionRequest] at lowered
      · cases isImmediate
        cases sources with
        | nil =>
            cases destinations with
            | nil => simp [ParsedExpr.toDirectMaskedIntegerAccessesInLine?,
                ParsedOp.executionRequest] at lowered
            | cons destination tail =>
                cases tail with
                | nil =>
                    cases direct : ParsedOperand.toDirectMemoryDestination?
                        destination pe cycle bar0 bar1 tWord with
                    | none => simp [ParsedExpr.toDirectMaskedIntegerAccessesInLine?,
                        ParsedOp.executionRequest, direct] at lowered
                    | some directAccess =>
                        cases selection : ParsedOperand.resolveMemoryWriteSelection?
                            destination directAccess.bank registers cycle directive
                            hasSingleLineMask with
                        | none => simp [ParsedExpr.toDirectMaskedIntegerAccessesInLine?,
                            ParsedOp.executionRequest, direct, selection] at lowered
                        | some writeSelection =>
                            cases flushSelection : resolveFlushSelection? flush registers cycle with
                            | none => simp [ParsedExpr.toDirectMaskedIntegerAccessesInLine?,
                                ParsedOp.executionRequest, direct, selection, flushSelection]
                                at lowered
                            | some flushSel =>
                                simp [ParsedExpr.toDirectMaskedIntegerAccessesInLine?,
                                  ParsedOp.executionRequest, direct, selection, flushSelection]
                                  at lowered
                                cases lowered
                                constructor <;> rfl
                | cons second rest =>
                    simp [ParsedExpr.toDirectMaskedIntegerAccessesInLine?,
                      ParsedOp.executionRequest] at lowered
          | cons source rest =>
              simp [ParsedExpr.toDirectMaskedIntegerAccessesInLine?,
                ParsedOp.executionRequest] at lowered

def parsedZeroMaskedExpr : ParsedExpr where
  op := .zero
  sources := []
  destinations := [plusOneWrite]
  flush := none
  text := "zero $ln0v"

def parsedImmediateMaskedExpr (value : BitVec 32) (unsigned : Bool) : ParsedExpr where
  op := .immediate value unsigned
  sources := []
  destinations := [plusOneWrite]
  flush := none
  text := "imm $ln0v"

def parsedSubpeidMaskedExpr : ParsedExpr where
  op := .alu .inc (some .i) false none
  sources := [.fixed .subpeid]
  destinations := [plusOneWrite]
  flush := none
  text := "iinc $subpeid $ln0v"

def parsedMsb1MaskedExpr : ParsedExpr where
  op := .alu .inc (some .i) false none
  sources := [.fixed .msb1]
  destinations := [plusOneWrite]
  flush := none
  text := "iinc $msb1 $ln0v"

example : (ParsedExpr.toDirectMaskedIntegerAccesses? parsedSubpeidMaskedExpr
    (fun _ _ => 0) {} 0 0 0 0 0 2 0 0 0).isSome = true := by decide

example : (ParsedExpr.toDirectMaskedIntegerAccesses? parsedMsb1MaskedExpr
    (fun _ _ => 0) {} 0 0 0 0 0 2 0 0 0).isSome = true := by decide

def parsedMaskedSourceIntegerExpr : ParsedExpr where
  op := .alu .inc (some .i) false none
  sources := [.mem ⟨.lm0, ⟨1, 0, 0, 0, 0, false, none⟩⟩ false false false
    (some (.pattern false 0))]
  destinations := [plusOneWrite]
  flush := none
  text := "iinc $lm0v$0000 $ln0v"

example : (ParsedExpr.toDirectMaskedIntegerAccesses? parsedMaskedSourceIntegerExpr
    (fun _ _ => 0) {} 0 0 0 0 0 0 0 0 0).isSome = true := by decide

def parsedImmediateMultiDestinationExpr : ParsedExpr where
  op := .immediate 0x12345678 false
  sources := []
  destinations := [plusOneWrite,
    .mem ⟨.grf0, ⟨1, 1, 1, 1, 1, false, none⟩⟩ false false false none,
    .nowrite]
  flush := none
  text := "imm f\"1.0\" $ln0v $lr1v"

example :
    (ParsedExpr.toDirectMaskedConstantWrites? parsedImmediateMultiDestinationExpr
      (fun _ _ => 0) {} false 0 0 0 0 0 0 0 0 0).isSome = true := by decide

def parsedZeroOmrExpr : ParsedExpr where
  op := .zero
  sources := []
  destinations := [.omr 1 none]
  flush := none
  text := "zero $omr1"

def parsedZeroNowriteExpr : ParsedExpr where
  op := .zero
  sources := []
  destinations := [.nowrite]
  flush := none
  text := "zero $nowrite"

example :
    (ParsedExpr.toDirectMaskedConstantWrites? parsedZeroOmrExpr
      (fun _ _ => 0) {} false 0 0 0 0 0 0 0 0 0).isSome = true := by decide

example :
    (ParsedExpr.toDirectMaskedConstantWrites? parsedZeroNowriteExpr
      (fun _ _ => 0) {} false 0 0 0 0 0 0 0 0 0).isSome = true := by decide

example :
    (ParsedExpr.toDirectMaskedIntegerAccesses? parsedZeroMaskedExpr (fun _ _ => 0) {}
      0 0 0 0 0 0 0 0 0).isSome = true := by decide

example :
    (ParsedExpr.toDirectMaskedIntegerAccesses?
      (parsedImmediateMaskedExpr 0x12345678 false) (fun _ _ => 0) {} 0 0 0 0 0 0 0 0 0).isSome =
      true := by decide

example : ParsedOperand.toDirectMemoryAccess?
    (.mem ⟨.grf0, ⟨1, 5, 5, 5, 5, false, none⟩⟩ false false false none)
    0 0 0 0 0 = some ⟨.grf0, .word, ⟨5, by decide⟩⟩ := by decide

example : ParsedOperand.toDirectMemoryAccess?
    (.mem ⟨.lm0, ⟨2, 3, 3, 3, 3, false, some 2⟩⟩ false false false none)
    2 0 3 0 0 = some ⟨.lm0, .long, ⟨8, by decide⟩⟩ := by decide

example : ParsedOperand.toDirectMemoryAccess?
    (.mem ⟨.lm0, ⟨1, 0, 0, 0, 0, false, none⟩⟩ true false false none)
    0 0 0 0 0 = none := by decide

example : ParsedOperand.toDirectMemoryAccess?
    (.mem ⟨.lm0, ⟨1, 0, 0, 0, 0, false, none⟩⟩ false true false none)
    0 0 0 0 0 = none := by decide

def parsedAlufForwardMaskedExpr : ParsedExpr where
  op := .alu .inc (some .i) false none
  sources := [.forward .aluf false false false]
  destinations := [plusOneWrite]
  flush := none
  text := "iinc $aluf $ln0v"

theorem parsed_forward_expr_lowering :
    (ParsedExpr.toDirectMaskedIntegerAccesses? parsedAlufForwardMaskedExpr (fun _ _ => 0) {}
      0 0 0 0 0 0 0 0 0).map (fun accesses => accesses.sourceX) =
        some (.forward .aluf false) := by decide

example : ParsedOperand.toDirectMemoryAccess?
    (.mem ⟨.lm0, ⟨1, 0, 0, 0, 0, false, none⟩⟩ false false false
      (some (.pattern false 0)))
    0 0 0 0 0 = none := by decide

example : ParsedOperand.toMaskRegisterEntry? (.omr 1 none) = some 0 := by decide
example : ParsedOperand.toMaskRegisterEntry? (.omr 15 none) = some 14 := by decide
example : ParsedOperand.toMaskRegisterEntry? (.omr 0 none) = none := by decide

example : (ParsedExpr.toDirectIntegerAccesses?
    ProofsLean.MNCore.Issue.plusOneParsed 0 0 0 0 0).map
      ParsedIntegerAccesses.locations = some
        (⟨.lm0, .long, ⟨0, by decide⟩⟩,
         ⟨.lm0, .long, ⟨0, by decide⟩⟩,
         ⟨.lm1, .long, ⟨0, by decide⟩⟩) := by decide


def readRegisterBank (files : IntegerRegisterFiles) (bank : Bank) (width : Width)
    (address : Fin bank.capacity) : WordBus :=
  match bank with
  | .lm0 => readWords .lm0 width files.lm0 address
  | .lm1 => readWords .lm1 width files.lm1 address
  | .grf0 => readWords .grf0 width files.grf0 address
  | .grf1 => readWords .grf1 width files.grf1 address
  | .t => readWords .t width files.t address

theorem readRegisterBank_t_reads_all_four_words (files : IntegerRegisterFiles)
    (width : Width) (address : Fin Bank.t.capacity) (index : Fin 4) :
    readRegisterBank files .t width address index =
      files.t (advance .t address index.val) := by
  simp [readRegisterBank, readWords, count, Bank.capacity, advance]

theorem readRegisterBank_t_independent_of_width (files : IntegerRegisterFiles)
    (width : Width) (address : Fin Bank.t.capacity) :
    readRegisterBank files .t width address =
      readRegisterBank files .t .word address := by
  funext index
  have hindex : index.val < 4 := by have h := index.isLt; exact h
  simp [readRegisterBank, readWords, count, Bank.capacity, advance, hindex]

def writeRegisterBank (files : IntegerRegisterFiles) (bank : Bank) (width : Width)
    (address : Fin bank.capacity) (data : WordBus) : IntegerRegisterFiles :=
  match bank with
  | .lm0 => { files with lm0 := writeWords .lm0 width files.lm0 address data }
  | .lm1 => { files with lm1 := writeWords .lm1 width files.lm1 address data }
  | .grf0 => { files with grf0 := writeWords .grf0 width files.grf0 address data }
  | .grf1 => { files with grf1 := writeWords .grf1 width files.grf1 address data }
  | .t => { files with t := writeWords .t width files.t address data }

def writeRegisterBankMasked (files : IntegerRegisterFiles) (bank : Bank) (width : Width)
    (address : Fin bank.capacity) (data : WordBus) (selection : PEWordSelection) :
    IntegerRegisterFiles :=
  match bank with
  | .lm0 => { files with lm0 :=
      (writeWordsMasked .lm0 width files.lm0 address data selection.flags selection.longLong) }
  | .lm1 => { files with lm1 :=
      (writeWordsMasked .lm1 width files.lm1 address data selection.flags selection.longLong) }
  | .grf0 => { files with grf0 :=
      (writeWordsMasked .grf0 width files.grf0 address data selection.flags selection.longLong) }
  | .grf1 => { files with grf1 :=
      (writeWordsMasked .grf1 width files.grf1 address data selection.flags selection.longLong) }
  | .t => { files with t :=
      (writeWordsMasked .t width files.t address data selection.flags selection.longLong) }

def readDirectAccess (files : IntegerRegisterFiles) (access : DirectMemoryAccess) : WordBus :=
  readRegisterBank files access.bank access.width access.address

def ParsedIntegerInput.applyRounding (rounded : Bool) (bus : IntegerALU.Bus) :
    IntegerALU.Bus := if rounded then roundSingleInputBusToHalf bus else bus

def ParsedIntegerInput.forwardUnit : ParsedForward → ProofsLean.MNCore.Forwarding.Unit
  | .aluf => .alu
  | .mauf => .mau
  | .lbf => .l1ToPE
  | .mreadf => .matrixRead

def ParsedIntegerInput.read (files : IntegerRegisterFiles) (input : ParsedIntegerInput) :
    ProofsLean.StepResult IntegerALU.Bus :=
  match input with
  | .memory access rounded =>
      .ok (applyRounding rounded (pack (readDirectAccess files access)))
  | .fixed value => .ok value
  | .forward _ _ => .unknown

theorem ParsedExpr.toDirectMaskedIntegerAccessesInLine_constant_reads_known
    (expression : ParsedExpr) (files : IntegerRegisterFiles)
    (registers : ProofsLean.MNCore.Masks.RegisterFile)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32)
    (isConstant : expression.op = .zero ∨
      ∃ payload sparse, expression.op = .immediate payload sparse)
    (accesses : ParsedMaskedIntegerAccesses)
    (lowered : ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression registers directive
      hasSingleLineMask group l2b l1b mab pe cycle bar0 bar1 tWord = some accesses) :
    ParsedIntegerInput.read files accesses.sourceX ≠ .unknown ∧
      ParsedIntegerInput.read files accesses.sourceY ≠ .unknown := by
  obtain ⟨sourceX, sourceY⟩ :=
    ParsedExpr.toDirectMaskedIntegerAccessesInLine_constant_sources_are_memory
      expression registers directive hasSingleLineMask group l2b l1b mab pe cycle bar0 bar1
      tWord isConstant accesses lowered
  simp [sourceX, sourceY, ParsedIntegerInput.read]

theorem ParsedExpr.toDirectMaskedConstantDestination_memory_reads_known
    (expression : ParsedExpr) (files : IntegerRegisterFiles)
    (registers : ProofsLean.MNCore.Masks.RegisterFile)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32)
    (isConstant : expression.op = .zero ∨
      ∃ payload sparse, expression.op = .immediate payload sparse)
    (destination : ParsedOperand) (accesses : ParsedMaskedIntegerAccesses)
    (lowered : ParsedExpr.toDirectMaskedConstantDestination? expression registers
      directive hasSingleLineMask group l2b l1b mab pe cycle bar0 bar1 tWord destination =
        some (.memory accesses)) :
    ParsedIntegerInput.read files accesses.sourceX ≠ .unknown ∧
      ParsedIntegerInput.read files accesses.sourceY ≠ .unknown := by
  let oneDestination := { expression with destinations := [destination] }
  have directLowered : ParsedExpr.toDirectMaskedIntegerAccessesInLine? oneDestination
      registers directive hasSingleLineMask group l2b l1b mab pe cycle bar0 bar1 tWord =
        some accesses := by
    cases destination
    all_goals
      try simp [ParsedExpr.toDirectMaskedConstantDestination?, Option.bind_eq_some_iff]
        at lowered
      all_goals
        cases direct : ParsedExpr.toDirectMaskedIntegerAccessesInLine? oneDestination
            registers directive hasSingleLineMask group l2b l1b mab pe cycle bar0 bar1 tWord with
        | none => simp [oneDestination, direct,
            ParsedExpr.toDirectMaskedConstantDestination?] at lowered
        | some directAccess =>
            have memoryEq : ParsedConstantDestination.memory directAccess =
                ParsedConstantDestination.memory accesses := by
              simpa [oneDestination, direct, ParsedExpr.toDirectMaskedConstantDestination?]
                using lowered
            injection memoryEq with accessEq
            cases accessEq
            simpa [oneDestination] using direct
  exact ParsedExpr.toDirectMaskedIntegerAccessesInLine_constant_reads_known oneDestination
    files registers directive hasSingleLineMask group l2b l1b mab pe cycle bar0 bar1 tWord
    (by simpa [oneDestination] using isConstant) accesses (by simpa [oneDestination] using directLowered)

theorem ParsedExpr.toDirectMaskedConstantDestinations_reads_known
    (expression : ParsedExpr) (files : IntegerRegisterFiles)
    (registers : ProofsLean.MNCore.Masks.RegisterFile)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32)
    (destinations : List ParsedOperand)
    (isConstant : expression.op = .zero ∨
      ∃ payload sparse, expression.op = .immediate payload sparse)
    (targets : List ParsedConstantDestination)
    (lowered : ParsedExpr.toDirectMaskedConstantDestinations? expression registers
      directive hasSingleLineMask group l2b l1b mab pe cycle bar0 bar1 tWord destinations =
        some targets) :
    ∀ target, target ∈ targets → ∀ accesses, target = .memory accesses →
      ParsedIntegerInput.read files accesses.sourceX ≠ .unknown ∧
      ParsedIntegerInput.read files accesses.sourceY ≠ .unknown := by
  induction destinations generalizing targets with
  | nil =>
      simp [ParsedExpr.toDirectMaskedConstantDestinations?] at lowered
      subst targets
      simp
  | cons destination rest ih =>
      cases firstReady : ParsedExpr.toDirectMaskedConstantDestination? expression
          registers directive hasSingleLineMask group l2b l1b mab pe cycle
          bar0 bar1 tWord destination with
      | none => simp [ParsedExpr.toDirectMaskedConstantDestinations?, firstReady] at lowered
      | some first =>
          cases tailReady : ParsedExpr.toDirectMaskedConstantDestinations? expression
              registers directive hasSingleLineMask group l2b l1b mab pe cycle
              bar0 bar1 tWord rest with
          | none => simp [ParsedExpr.toDirectMaskedConstantDestinations?, firstReady, tailReady]
              at lowered
          | some tail =>
              have targetsEq : first :: tail = targets := by
                simpa [ParsedExpr.toDirectMaskedConstantDestinations?, firstReady, tailReady]
                  using lowered
              subst targets
              intro target member accesses isMemory
              simp only [List.mem_cons] at member
              rcases member with same | member
              · have firstIsMemory : first = .memory accesses := by
                  simpa [same] using isMemory
                exact ParsedExpr.toDirectMaskedConstantDestination_memory_reads_known expression
                  files registers directive hasSingleLineMask group l2b l1b mab pe cycle
                  bar0 bar1 tWord isConstant destination accesses (by
                    rw [firstReady]
                    exact congrArg some firstIsMemory)
              · exact ih tail tailReady target member accesses isMemory

theorem ParsedExpr.toDirectMaskedConstantWrites_reads_known
    (expression : ParsedExpr) (files : IntegerRegisterFiles)
    (registers : ProofsLean.MNCore.Masks.RegisterFile)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32)
    (isConstant : expression.op = .zero ∨
      ∃ payload sparse, expression.op = .immediate payload sparse)
    (targets : List ParsedConstantDestination)
    (lowered : ParsedExpr.toDirectMaskedConstantWrites? expression registers directive
      hasSingleLineMask group l2b l1b mab pe cycle bar0 bar1 tWord = some targets) :
    ∀ target, target ∈ targets → ∀ accesses, target = .memory accesses →
      ParsedIntegerInput.read files accesses.sourceX ≠ .unknown ∧
      ParsedIntegerInput.read files accesses.sourceY ≠ .unknown := by
  rcases isConstant with isZero | ⟨payload, sparse, isImmediate⟩
  · have destinationLowered := by
      simpa [ParsedExpr.toDirectMaskedConstantWrites?, isZero] using lowered
    exact ParsedExpr.toDirectMaskedConstantDestinations_reads_known expression files registers
      directive hasSingleLineMask group l2b l1b mab pe cycle bar0 bar1 tWord
      expression.destinations (Or.inl isZero) targets destinationLowered
  · have destinationLowered := by
      simpa [ParsedExpr.toDirectMaskedConstantWrites?, isImmediate] using lowered
    exact ParsedExpr.toDirectMaskedConstantDestinations_reads_known expression files registers
      directive hasSingleLineMask group l2b l1b mab pe cycle bar0 bar1 tWord
      expression.destinations (Or.inr ⟨payload, sparse, isImmediate⟩) targets destinationLowered

def ParsedIntegerInput.readWithForwarding (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots) (cycle : Fin 4)
    (input : ParsedIntegerInput) : ProofsLean.StepResult IntegerALU.Bus :=
  match input with
  | .forward kind rounded =>
      match slots (ParsedIntegerInput.forwardUnit kind) cycle with
      | .known bus => .ok (applyRounding rounded bus)
      | .poison => .failure
      | .unknown => .unknown
  | _ => read files input

theorem ParsedIntegerInput.readWithForwarding_never_unknown_of_slots_resolved
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (input : ParsedIntegerInput)
    (resolved : ∀ unit, slots unit cycle ≠ .unknown) :
    readWithForwarding files slots cycle input ≠ .unknown := by
  cases input with
  | memory access rounded => simp [readWithForwarding, read]
  | fixed value => simp [readWithForwarding, read]
  | forward kind rounded =>
      cases slot : slots (forwardUnit kind) cycle with
      | known bus => simp [readWithForwarding, slot]
      | poison => simp [readWithForwarding, slot]
      | unknown => exact (resolved (forwardUnit kind) slot).elim

def ParsedIntegerInput.resolveForwarding? (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (input : ParsedIntegerInput) : Option ParsedIntegerInput :=
  match input with
  | .forward kind rounded =>
      match slots (forwardUnit kind) cycle with
      | .known bus => some (.fixed (applyRounding rounded bus))
      | .poison | .unknown => none
  | _ => some input

theorem ParsedIntegerInput.readWithForwarding_resolved
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (input resolved : ParsedIntegerInput)
    (hResolved : resolveForwarding? slots cycle input = some resolved) :
    readWithForwarding files slots cycle input = read files resolved := by
  cases input with
  | memory access rounded =>
      simp [resolveForwarding?] at hResolved
      cases hResolved
      rfl
  | fixed value =>
      simp [resolveForwarding?] at hResolved
      cases hResolved
      rfl
  | forward kind rounded =>
      cases hSlot : slots (forwardUnit kind) cycle with
      | known bus =>
          simp [resolveForwarding?, hSlot] at hResolved
          cases hResolved
          simp [readWithForwarding, hSlot, read]
      | poison => simp [resolveForwarding?, hSlot] at hResolved
      | unknown => simp [resolveForwarding?, hSlot] at hResolved

theorem parsedIntegerInput_read_rounded (files : IntegerRegisterFiles)
    (access : DirectMemoryAccess) :
    ParsedIntegerInput.read files (.memory access true) =
      .ok (roundSingleInputBusToHalf (pack (readDirectAccess files access))) := rfl

theorem parsedIntegerInput_read_unrounded (files : IntegerRegisterFiles)
    (access : DirectMemoryAccess) :
    ParsedIntegerInput.read files (.memory access false) =
      .ok (pack (readDirectAccess files access)) := rfl

theorem parsedIntegerInput_forward_known (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots) (cycle : Fin 4)
    (kind : ParsedForward) (rounded : Bool) (bus : IntegerALU.Bus)
    (known : slots (ParsedIntegerInput.forwardUnit kind) cycle = .known bus) :
    ParsedIntegerInput.readWithForwarding files slots cycle (.forward kind rounded) =
      .ok (ParsedIntegerInput.applyRounding rounded bus) := by
  simp [ParsedIntegerInput.readWithForwarding, known]

theorem parsedIntegerInput_forward_poison_fails (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots) (cycle : Fin 4)
    (kind : ParsedForward) (rounded : Bool)
    (poisoned : slots (ParsedIntegerInput.forwardUnit kind) cycle = .poison) :
    ParsedIntegerInput.readWithForwarding files slots cycle (.forward kind rounded) =
      .failure := by simp [ParsedIntegerInput.readWithForwarding, poisoned]

theorem parsedIntegerInput_forward_unknown_stays_unknown (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots) (cycle : Fin 4)
    (kind : ParsedForward) (rounded : Bool)
    (unresolved : slots (ParsedIntegerInput.forwardUnit kind) cycle = .unknown) :
    ParsedIntegerInput.readWithForwarding files slots cycle (.forward kind rounded) =
      .unknown := by simp [ParsedIntegerInput.readWithForwarding, unresolved]

/-- One selected MN-Core matrix face at double precision. Rows and columns
are logical 64-bit elements; the executor stores each element as two adjacent
32-bit words in a physical row. -/
abbrev DoubleMatrixFace := Fin 4 → Fin 4 → BitVec 64

abbrev DoubleMatrixPhysicalFace := Fin 16 → Fin 8 → BitVec 32
abbrev ParsedMatrixReadStore := Fin 16 → Bool → DoubleMatrixPhysicalFace

inductive ParsedMatrixReadTarget where
  | memory (access : DirectMemoryAccess) (selection : PEWordSelection)
  | bar (lm1 : Bool) (selection : PEWordSelection)
  | noWrite

structure ParsedMatrixReadAccesses where
  precision : ProofsLean.MNCore.Issue.ParsedPrecision
  sideY : Bool
  row : Nat
  targets : List ParsedMatrixReadTarget

def ParsedExpr.toDirectMatrixReadAccesses?
    (expression : ParsedExpr) (registers : ProofsLean.MNCore.Masks.RegisterFile)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (context : ParsedIntegerContext) : Option ParsedMatrixReadAccesses := do
  match expression.op, expression.sources with
  | .matrixRead precision, [.matrix sideY _ (some row)] =>
      let targets ← expression.destinations.mapM fun target =>
        match target with
        | .nowrite => some .noWrite
        | .mem .. => do
            let access ← ParsedOperand.toDirectMemoryDestination? target context.pe
              context.cycle context.bar0 context.bar1 context.tWord
            let selection ← ParsedOperand.resolveMemoryWriteSelection? target access.bank
              registers context.cycle directive hasSingleLineMask
            some (.memory access selection)
        | .bar lm1 .. => do
            let bank := if lm1 then Bank.lm1 else Bank.lm0
            let selection ← ParsedOperand.resolveMemoryWriteSelection? target bank
              registers context.cycle directive hasSingleLineMask
            some (.bar lm1 selection)
        | _ => none
      some ⟨precision, sideY, row.val, targets⟩
  | _, _ => none

structure ParsedDoubleMatrixWriteAccesses where
  source : ParsedIntegerInput
  sideY : Bool
  row : Nat

structure ParsedDoubleMatrixWriteShape where
  source : ParsedOperand
  sideY : Bool
  row : Nat

def ParsedExpr.toDirectDoubleMatrixWriteShape?
    (expression : ParsedExpr) : Option ParsedDoubleMatrixWriteShape :=
  match expression.op, expression.sources, expression.destinations with
  | .matrixWrite .d, [source], [.matrix sideY _ (some row)] =>
      match source with
      | .mem _ false false false _ | .forward _ false false false =>
          some ⟨source, sideY, row.val⟩
      | _ => none
  | _, _, _ => none

/-- Lower the raw-bit D-precision matrix-write subset. Matrix-write operands
with numerical conversion flags and fixed sources remain unresolved. -/
def ParsedExpr.toDirectDoubleMatrixWriteAccesses?
    (expression : ParsedExpr) (context : ParsedIntegerContext) :
    Option ParsedDoubleMatrixWriteAccesses := do
  let shape ← ParsedExpr.toDirectDoubleMatrixWriteShape? expression
  let source ← ParsedOperand.toParsedIntegerInput? shape.source .long
    context.group context.l2b context.l1b context.mab context.pe context.cycle
    context.bar0 context.bar1 context.tWord
  some ⟨source, shape.sideY, shape.row⟩

theorem ParsedExpr.toDirectDoubleMatrixWriteAccesses_destination_invariant
    (expression : ParsedExpr) (contextA contextB : ParsedIntegerContext)
    (accessesA accessesB : ParsedDoubleMatrixWriteAccesses)
    (loweredA : ParsedExpr.toDirectDoubleMatrixWriteAccesses? expression contextA = some accessesA)
    (loweredB : ParsedExpr.toDirectDoubleMatrixWriteAccesses? expression contextB = some accessesB) :
    accessesA.sideY = accessesB.sideY ∧ accessesA.row = accessesB.row := by
  cases hShape : ParsedExpr.toDirectDoubleMatrixWriteShape? expression with
  | none => simp [ParsedExpr.toDirectDoubleMatrixWriteAccesses?, hShape] at loweredA
  | some shape =>
      simp only [ParsedExpr.toDirectDoubleMatrixWriteAccesses?, hShape] at loweredA loweredB
      cases hSourceA : ParsedOperand.toParsedIntegerInput? shape.source .long
        contextA.group contextA.l2b contextA.l1b contextA.mab contextA.pe contextA.cycle
        contextA.bar0 contextA.bar1 contextA.tWord <;>
        simp [hSourceA] at loweredA
      cases hSourceB : ParsedOperand.toParsedIntegerInput? shape.source .long
        contextB.group contextB.l2b contextB.l1b contextB.mab contextB.pe contextB.cycle
        contextB.bar0 contextB.bar1 contextB.tWord <;>
        simp [hSourceB] at loweredB
      cases loweredA
      cases loweredB
      exact ⟨rfl, rfl⟩

structure ParsedSingleMatrixWriteAccesses where
  source : ParsedIntegerInput
  sideY : Bool
  row : Nat

structure ParsedSingleMatrixWriteShape where
  source : ParsedOperand
  sideY : Bool
  row : Nat

def ParsedExpr.toDirectSingleMatrixWriteShape?
    (expression : ParsedExpr) : Option ParsedSingleMatrixWriteShape :=
  match expression.op, expression.sources, expression.destinations with
  -- F and G share the 32-bit physical row layout.  Keep G values raw: in
  -- particular, block-float encodings must not be normalized here.
  | .matrixWrite .f, [source], [.matrix sideY _ (some row)] =>
      match source with
      | .mem _ false false false _ | .forward _ false false false =>
          some ⟨source, sideY, row.val⟩
      | _ => none
  | .matrixWrite .g, [source], [.matrix sideY _ (some row)] =>
      match source with
      | .mem _ false false false _ | .forward _ false false false =>
          some ⟨source, sideY, row.val⟩
      | _ => none
  | _, _, _ => none

theorem ParsedExpr.toDirectSingleMatrixWriteShape?_g
    (access : Access) (sideY : Bool) (row : Fin (2 ^ 32)) (mask : Option ParsedMask) :
    ParsedExpr.toDirectSingleMatrixWriteShape?
      ⟨.matrixWrite .g, [.mem access false false false mask],
        [.matrix sideY 0 (some row)], none, "g-mwrite"⟩ =
      some ⟨.mem access false false false mask, sideY, row.val⟩ := by
  simp [ParsedExpr.toDirectSingleMatrixWriteShape?]

def ParsedExpr.toDirectSingleMatrixWriteAccesses?
    (expression : ParsedExpr) (context : ParsedIntegerContext) :
    Option ParsedSingleMatrixWriteAccesses := do
  let shape ← ParsedExpr.toDirectSingleMatrixWriteShape? expression
  let source ← ParsedOperand.toParsedIntegerInput? shape.source .long
    context.group context.l2b context.l1b context.mab context.pe context.cycle
    context.bar0 context.bar1 context.tWord
  some ⟨source, shape.sideY, shape.row⟩

theorem ParsedExpr.toDirectSingleMatrixWriteAccesses_destination_invariant
    (expression : ParsedExpr) (contextA contextB : ParsedIntegerContext)
    (accessesA accessesB : ParsedSingleMatrixWriteAccesses)
    (loweredA : ParsedExpr.toDirectSingleMatrixWriteAccesses? expression contextA = some accessesA)
    (loweredB : ParsedExpr.toDirectSingleMatrixWriteAccesses? expression contextB = some accessesB) :
    accessesA.sideY = accessesB.sideY ∧ accessesA.row = accessesB.row := by
  cases hShape : ParsedExpr.toDirectSingleMatrixWriteShape? expression with
  | none => simp [ParsedExpr.toDirectSingleMatrixWriteAccesses?, hShape] at loweredA
  | some shape =>
      simp only [ParsedExpr.toDirectSingleMatrixWriteAccesses?, hShape] at loweredA loweredB
      cases hSourceA : ParsedOperand.toParsedIntegerInput? shape.source .long
        contextA.group contextA.l2b contextA.l1b contextA.mab contextA.pe contextA.cycle
        contextA.bar0 contextA.bar1 contextA.tWord <;>
        simp [hSourceA] at loweredA
      cases hSourceB : ParsedOperand.toParsedIntegerInput? shape.source .long
        contextB.group contextB.l2b contextB.l1b contextB.mab contextB.pe contextB.cycle
        contextB.bar0 contextB.bar1 contextB.tWord <;>
        simp [hSourceB] at loweredB
      cases loweredA
      cases loweredB
      exact ⟨rfl, rfl⟩

def parsedMatrixReadBaseD (row : Nat) : Fin 4 :=
  ⟨row % 4, Nat.mod_lt _ (by decide)⟩

def parsedMatrixReadBaseS (row : Nat) : Fin 8 :=
  ⟨row % 8, Nat.mod_lt _ (by decide)⟩

def parsedMatrixReadBaseH (row : Nat) : Fin 16 :=
  ⟨row % 16, Nat.mod_lt _ (by decide)⟩

def doubleMatrixPhysicalRow (row : Fin 4) : Fin 16 :=
  ⟨row.val * 4, by have h := row.isLt; omega⟩

def doubleMatrixPhysicalColumnHigh (column : Fin 4) : Fin 8 :=
  ⟨column.val * 2, by have h := column.isLt; omega⟩

def doubleMatrixPhysicalColumnLow (column : Fin 4) : Fin 8 :=
  ⟨column.val * 2 + 1, by have h := column.isLt; omega⟩

def doubleMatrixFaceFromPhysicalWords (words : DoubleMatrixPhysicalFace) :
    DoubleMatrixFace := fun row column =>
  words (doubleMatrixPhysicalRow row) (doubleMatrixPhysicalColumnHigh column) ++
    words (doubleMatrixPhysicalRow row) (doubleMatrixPhysicalColumnLow column)

def doubleMatrixWriteRowWords (values : Fin 4 → BitVec 64) :
    Fin 8 → BitVec 32 := fun word =>
  let value := values ⟨word.val / 2, by have h := word.isLt; omega⟩
  if word.val % 2 = 0 then value.extractLsb' 32 32 else value.extractLsb' 0 32

def writeDoubleMatrixPhysicalRow (old : DoubleMatrixPhysicalFace)
    (row : Fin 4) (values : Fin 4 → BitVec 64) : DoubleMatrixPhysicalFace :=
  let physicalRow := doubleMatrixPhysicalRow row
  fun targetRow => if targetRow = physicalRow then doubleMatrixWriteRowWords values
    else old targetRow

def doubleMatrixWriteRowAt (base : Nat) (cycle : Fin 4) : Fin 4 :=
  ⟨(base + cycle.val) % 4, Nat.mod_lt _ (by decide)⟩

theorem doubleMatrixWriteRowAt_injective (base : Nat) :
    Function.Injective (doubleMatrixWriteRowAt base) := by
  intro left right equal
  apply Fin.ext
  have values := congrArg Fin.val equal
  simp [doubleMatrixWriteRowAt] at values
  have leftLt := left.isLt
  have rightLt := right.isLt
  omega

def writeParsedDoubleMatrixStoreRow (old : ParsedMatrixReadStore)
    (mab : Fin 16) (sideY : Bool) (row : Fin 4)
    (values : Fin 4 → BitVec 64) : ParsedMatrixReadStore :=
  fun nextMab nextSide =>
    if nextMab = mab ∧ nextSide = sideY then
      writeDoubleMatrixPhysicalRow (old nextMab nextSide) row values
    else old nextMab nextSide

def parsedMatrixWritePEs : List (Fin 4) := [0, 1, 2, 3]

def prepareParsedSingleMatrixWritePEs (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots) (expression : ParsedExpr)
    (groupContext : ParsedPEGroupContext) (cycle : Fin 4)
    (pes : List (Fin 4)) (buses : Fin 4 → IntegerALU.Bus) :
    ProofsLean.StepResult (Fin 4 → IntegerALU.Bus) :=
  match pes with
  | [] => .ok buses
  | pe :: rest =>
      let context := groupContext.at pe cycle
      match ParsedExpr.toDirectSingleMatrixWriteAccesses? expression context with
      | none => .unknown
      | some accesses =>
          match ParsedIntegerInput.readWithForwarding files slots cycle accesses.source with
          | .failure => .failure
          | .unknown => .unknown
          | .ok bus =>
              prepareParsedSingleMatrixWritePEs files slots expression groupContext cycle rest
                (fun index => if index = pe then bus else buses index)

theorem prepareParsedSingleMatrixWritePEs_all
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (expression : ParsedExpr) (groupContext : ParsedPEGroupContext) (cycle : Fin 4)
    (accesses : Fin 4 → ParsedSingleMatrixWriteAccesses)
    (buses : Fin 4 → IntegerALU.Bus)
    (lowered : ∀ pe, ParsedExpr.toDirectSingleMatrixWriteAccesses? expression
      (groupContext.at pe cycle) = some (accesses pe))
    (read : ∀ pe, ParsedIntegerInput.readWithForwarding files slots cycle
      (accesses pe).source = .ok (buses pe)) :
    prepareParsedSingleMatrixWritePEs files slots expression groupContext cycle
      parsedMatrixWritePEs (fun _ => ⟨0, 0⟩) = .ok buses := by
  simp [prepareParsedSingleMatrixWritePEs, parsedMatrixWritePEs, lowered, read]
  funext pe
  have peCases : pe = 0 ∨ pe = 1 ∨ pe = 2 ∨ pe = 3 := by
    have h := pe.isLt
    omega
  rcases peCases with h | h | h | h <;> simp [h]

def prepareParsedDoubleMatrixWritePEs (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots) (expression : ParsedExpr)
    (groupContext : ParsedPEGroupContext) (cycle : Fin 4)
    (pes : List (Fin 4)) (values : Fin 4 → BitVec 64) :
    ProofsLean.StepResult (Fin 4 → BitVec 64) :=
  match pes with
  | [] => .ok values
  | pe :: rest =>
      let context := groupContext.at pe cycle
      match ParsedExpr.toDirectDoubleMatrixWriteAccesses? expression context with
      | none => .unknown
      | some accesses =>
          match ParsedIntegerInput.readWithForwarding files slots cycle accesses.source with
          | .failure => .failure
          | .unknown => .unknown
          | .ok bus =>
              prepareParsedDoubleMatrixWritePEs files slots expression groupContext cycle rest
                (fun index => if index = pe then bus.high else values index)

theorem prepareParsedDoubleMatrixWritePEs_all
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (expression : ParsedExpr) (groupContext : ParsedPEGroupContext) (cycle : Fin 4)
    (accesses : Fin 4 → ParsedDoubleMatrixWriteAccesses)
    (buses : Fin 4 → IntegerALU.Bus)
    (lowered : ∀ pe, ParsedExpr.toDirectDoubleMatrixWriteAccesses? expression
      (groupContext.at pe cycle) = some (accesses pe))
    (read : ∀ pe, ParsedIntegerInput.readWithForwarding files slots cycle
      (accesses pe).source = .ok (buses pe)) :
    prepareParsedDoubleMatrixWritePEs files slots expression groupContext cycle
      parsedMatrixWritePEs (fun _ => 0) = .ok (fun pe => (buses pe).high) := by
  simp [prepareParsedDoubleMatrixWritePEs, parsedMatrixWritePEs, lowered, read]
  funext pe
  have peCases : pe = 0 ∨ pe = 1 ∨ pe = 2 ∨ pe = 3 := by
    have h := pe.isLt
    omega
  rcases peCases with h | h | h | h <;> simp [h]

def parsedDoubleMatrixWriteCycle (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots)
    (groupContext : ParsedPEGroupContext) (expression : ParsedExpr)
    (oldStore : ParsedMatrixReadStore) (cycle : Fin 4) :
    ProofsLean.StepResult ParsedMatrixReadStore :=
  let context := groupContext.at 0 cycle
  match ParsedExpr.toDirectDoubleMatrixWriteAccesses? expression context with
  | none => .unknown
  | some accesses =>
      match prepareParsedDoubleMatrixWritePEs files slots expression groupContext cycle
          parsedMatrixWritePEs (fun _ => 0) with
      | .failure => .failure
      | .unknown => .unknown
      | .ok values =>
          .ok (writeParsedDoubleMatrixStoreRow oldStore groupContext.mab accesses.sideY
            (doubleMatrixWriteRowAt accesses.row cycle) values)

/-- D-precision matrix write over one four-PE MAB. All source reads use the
old PE files and forwarding slots; each cycle writes row `(addr + cycle) % 4`
to the selected matrix side. Only raw, unconverted memory/forward sources are
currently lowered, matching `read_raw_elems` when its format is already D. -/
def parsedDoubleMatrixWriteCycles (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots)
    (groupContext : ParsedPEGroupContext) (expression : ParsedExpr) :
    List (Fin 4) → ParsedMatrixReadStore → ProofsLean.StepResult ParsedMatrixReadStore
  | [], store => .ok store
  | cycle :: rest, store =>
      match parsedDoubleMatrixWriteCycle files slots groupContext expression store cycle with
      | .failure => .failure
      | .unknown => .unknown
      | .ok nextStore => parsedDoubleMatrixWriteCycles files slots groupContext expression rest nextStore

def parsedDoubleMatrixWriteFourCycle (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots)
    (groupContext : ParsedPEGroupContext) (expression : ParsedExpr)
    (oldStore : ParsedMatrixReadStore) :
    ProofsLean.StepResult ParsedMatrixReadStore :=
  parsedDoubleMatrixWriteCycles files slots groupContext expression [0, 1, 2, 3] oldStore

theorem doubleMatrixWriteRowWords_high_word (values : Fin 4 → BitVec 64)
    (column : Fin 4) :
    doubleMatrixWriteRowWords values (doubleMatrixPhysicalColumnHigh column) =
      (values column).extractLsb' 32 32 := by
  simp [doubleMatrixWriteRowWords, doubleMatrixPhysicalColumnHigh]

theorem doubleMatrixWriteRowWords_low_word (values : Fin 4 → BitVec 64)
    (column : Fin 4) :
    doubleMatrixWriteRowWords values (doubleMatrixPhysicalColumnLow column) =
      (values column).extractLsb' 0 32 := by
  have division : (column.val * 2 + 1) / 2 = column.val := by omega
  simp [doubleMatrixWriteRowWords, doubleMatrixPhysicalColumnLow, division]

theorem doubleMatrixPhysicalRow_injective :
    Function.Injective doubleMatrixPhysicalRow := by
  intro left right equal
  apply Fin.ext
  have values := congrArg Fin.val equal
  simp [doubleMatrixPhysicalRow] at values
  omega

theorem doubleMatrixFaceFromPhysicalWords_after_write
    (old : DoubleMatrixPhysicalFace) (writeRow logicalRow column : Fin 4)
    (values : Fin 4 → BitVec 64) :
    doubleMatrixFaceFromPhysicalWords
      (writeDoubleMatrixPhysicalRow old writeRow values) logicalRow column =
        if logicalRow = writeRow then values column
        else doubleMatrixFaceFromPhysicalWords old logicalRow column := by
  by_cases same : logicalRow = writeRow
  · subst logicalRow
    simp [doubleMatrixFaceFromPhysicalWords, writeDoubleMatrixPhysicalRow,
      doubleMatrixWriteRowWords_high_word, doubleMatrixWriteRowWords_low_word]
    exact BitVec.extractLsb'_append_extractLsb'
  · have physicalDifferent : doubleMatrixPhysicalRow logicalRow ≠
        doubleMatrixPhysicalRow writeRow := by
      intro equal
      exact same (doubleMatrixPhysicalRow_injective equal)
    simp [doubleMatrixFaceFromPhysicalWords, writeDoubleMatrixPhysicalRow, physicalDifferent,
      same]

def doubleMatrixReadRow (base cycle : Fin 4) : Fin 4 :=
  ⟨(base.val + cycle.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- Rust `compute_mread` at D precision selects the PE as matrix row and the
operand row plus cycle as matrix column, then packs that 64-bit element in
the most-significant long word and zero-fills the rest of the bus. -/
def doubleMatrixReadBus (face : DoubleMatrixFace) (base pe cycle : Fin 4) :
    IntegerALU.Bus :=
  ⟨face pe (doubleMatrixReadRow base cycle), 0⟩

theorem doubleMatrixRead_after_transposed_write
    (old : DoubleMatrixPhysicalFace) (writeRow sourcePE : Fin 4)
    (values : Fin 4 → BitVec 64) :
    doubleMatrixReadBus
      (doubleMatrixFaceFromPhysicalWords (writeDoubleMatrixPhysicalRow old writeRow values))
      sourcePE writeRow 0 = ⟨values sourcePE, 0⟩ := by
  simp [doubleMatrixReadBus, doubleMatrixReadRow,
    Nat.mod_eq_of_lt sourcePE.isLt,
    doubleMatrixFaceFromPhysicalWords_after_write]

theorem parsedDoubleMatrixStore_write_readback
    (old : ParsedMatrixReadStore) (mab : Fin 16) (sideY : Bool)
    (row sourcePE : Fin 4) (values : Fin 4 → BitVec 64) :
    doubleMatrixReadBus
      (doubleMatrixFaceFromPhysicalWords
        ((writeParsedDoubleMatrixStoreRow old mab sideY row values) mab sideY))
      sourcePE row 0 = ⟨values sourcePE, 0⟩ := by
  simp [writeParsedDoubleMatrixStoreRow, doubleMatrixRead_after_transposed_write]

theorem parsedDoubleMatrixStore_other_write_preserves_readback
    (old : ParsedMatrixReadStore) (mab : Fin 16) (sideY : Bool)
    (writeRow readRow sourcePE : Fin 4) (values : Fin 4 → BitVec 64)
    (different : readRow ≠ writeRow) :
    doubleMatrixReadBus
      (doubleMatrixFaceFromPhysicalWords
        ((writeParsedDoubleMatrixStoreRow old mab sideY writeRow values) mab sideY))
      sourcePE readRow 0 =
    doubleMatrixReadBus (doubleMatrixFaceFromPhysicalWords (old mab sideY))
      sourcePE readRow 0 := by
  simp [writeParsedDoubleMatrixStoreRow, doubleMatrixReadBus, doubleMatrixReadRow,
    Nat.mod_eq_of_lt sourcePE.isLt,
    doubleMatrixFaceFromPhysicalWords_after_write, different]

def writeParsedDoubleMatrixStoreFourRows (old : ParsedMatrixReadStore)
    (mab : Fin 16) (sideY : Bool) (base : Nat)
    (values : Fin 4 → Fin 4 → BitVec 64) : ParsedMatrixReadStore :=
  writeParsedDoubleMatrixStoreRow
    (writeParsedDoubleMatrixStoreRow
      (writeParsedDoubleMatrixStoreRow
        (writeParsedDoubleMatrixStoreRow old mab sideY (doubleMatrixWriteRowAt base 0)
          (values 0))
        mab sideY (doubleMatrixWriteRowAt base 1) (values 1))
      mab sideY (doubleMatrixWriteRowAt base 2) (values 2))
    mab sideY (doubleMatrixWriteRowAt base 3) (values 3)

theorem parsedDoubleMatrixWriteFourCycle_store
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (groupContext : ParsedPEGroupContext) (expression : ParsedExpr)
    (oldStore : ParsedMatrixReadStore)
    (accesses : Fin 4 → Fin 4 → ParsedDoubleMatrixWriteAccesses)
    (buses : Fin 4 → Fin 4 → IntegerALU.Bus)
    (lowered : ∀ cycle pe, ParsedExpr.toDirectDoubleMatrixWriteAccesses? expression
      (groupContext.at pe cycle) = some (accesses cycle pe))
    (read : ∀ cycle pe, ParsedIntegerInput.readWithForwarding files slots cycle
      (accesses cycle pe).source = .ok (buses cycle pe)) :
    parsedDoubleMatrixWriteFourCycle files slots groupContext expression oldStore =
      .ok (writeParsedDoubleMatrixStoreFourRows oldStore groupContext.mab
        (accesses 0 0).sideY (accesses 0 0).row
        (fun cycle pe => (buses cycle pe).high)) := by
  have sameDestination (cycle pe : Fin 4) :=
    ParsedExpr.toDirectDoubleMatrixWriteAccesses_destination_invariant expression
      (groupContext.at pe cycle) (groupContext.at 0 0) (accesses cycle pe) (accesses 0 0)
      (lowered cycle pe) (lowered 0 0)
  have cycleStep (cycle : Fin 4) (store : ParsedMatrixReadStore) :
      parsedDoubleMatrixWriteCycle files slots groupContext expression store cycle =
        .ok (writeParsedDoubleMatrixStoreRow store groupContext.mab (accesses 0 0).sideY
          (doubleMatrixWriteRowAt (accesses 0 0).row cycle)
          (fun pe => (buses cycle pe).high)) := by
    have prepared := prepareParsedDoubleMatrixWritePEs_all files slots expression
      groupContext cycle (accesses cycle) (buses cycle) (lowered cycle) (read cycle)
    have hLower := lowered cycle 0
    have hDestination := sameDestination cycle 0
    simp only [parsedDoubleMatrixWriteCycle, hLower, prepared, hDestination.1, hDestination.2]
  simp [parsedDoubleMatrixWriteFourCycle, parsedDoubleMatrixWriteCycles, cycleStep,
    writeParsedDoubleMatrixStoreFourRows]

theorem parsedDoubleMatrixStore_four_rows_readback
    (old : ParsedMatrixReadStore) (mab : Fin 16) (sideY : Bool) (base : Nat)
    (values : Fin 4 → Fin 4 → BitVec 64) (cycle sourcePE : Fin 4) :
    doubleMatrixReadBus
      (doubleMatrixFaceFromPhysicalWords
        ((writeParsedDoubleMatrixStoreFourRows old mab sideY base values) mab sideY))
      sourcePE (doubleMatrixWriteRowAt base cycle) 0 = ⟨values cycle sourcePE, 0⟩ := by
  have rowDifferent (left right : Fin 4) (different : left ≠ right) :
      doubleMatrixWriteRowAt base left ≠ doubleMatrixWriteRowAt base right := by
    intro equal
    exact different (doubleMatrixWriteRowAt_injective base equal)
  have cycleCases : cycle = 0 ∨ cycle = 1 ∨ cycle = 2 ∨ cycle = 3 := by
    have h := cycle.isLt
    omega
  rcases cycleCases with cycleEq | cycleEq | cycleEq | cycleEq
  · subst cycle
    simp only [writeParsedDoubleMatrixStoreFourRows]
    rw [parsedDoubleMatrixStore_other_write_preserves_readback _ _ _
      (doubleMatrixWriteRowAt base 3) (doubleMatrixWriteRowAt base 0) sourcePE (values 3)
      (rowDifferent 0 3 (by decide))]
    rw [parsedDoubleMatrixStore_other_write_preserves_readback _ _ _
      (doubleMatrixWriteRowAt base 2) (doubleMatrixWriteRowAt base 0) sourcePE (values 2)
      (rowDifferent 0 2 (by decide))]
    rw [parsedDoubleMatrixStore_other_write_preserves_readback _ _ _
      (doubleMatrixWriteRowAt base 1) (doubleMatrixWriteRowAt base 0) sourcePE (values 1)
      (rowDifferent 0 1 (by decide))]
    exact parsedDoubleMatrixStore_write_readback old mab sideY
      (doubleMatrixWriteRowAt base 0) sourcePE (values 0)
  · subst cycle
    simp only [writeParsedDoubleMatrixStoreFourRows]
    rw [parsedDoubleMatrixStore_other_write_preserves_readback _ _ _
      (doubleMatrixWriteRowAt base 3) (doubleMatrixWriteRowAt base 1) sourcePE (values 3)
      (rowDifferent 1 3 (by decide))]
    rw [parsedDoubleMatrixStore_other_write_preserves_readback _ _ _
      (doubleMatrixWriteRowAt base 2) (doubleMatrixWriteRowAt base 1) sourcePE (values 2)
      (rowDifferent 1 2 (by decide))]
    exact parsedDoubleMatrixStore_write_readback
      (writeParsedDoubleMatrixStoreRow old mab sideY (doubleMatrixWriteRowAt base 0)
        (values 0)) mab sideY (doubleMatrixWriteRowAt base 1) sourcePE (values 1)
  · subst cycle
    simp only [writeParsedDoubleMatrixStoreFourRows]
    rw [parsedDoubleMatrixStore_other_write_preserves_readback _ _ _
      (doubleMatrixWriteRowAt base 3) (doubleMatrixWriteRowAt base 2) sourcePE (values 3)
      (rowDifferent 2 3 (by decide))]
    exact parsedDoubleMatrixStore_write_readback
      (writeParsedDoubleMatrixStoreRow
        (writeParsedDoubleMatrixStoreRow old mab sideY (doubleMatrixWriteRowAt base 0)
          (values 0)) mab sideY (doubleMatrixWriteRowAt base 1) (values 1))
      mab sideY (doubleMatrixWriteRowAt base 2) sourcePE (values 2)
  · subst cycle
    simp only [writeParsedDoubleMatrixStoreFourRows]
    exact parsedDoubleMatrixStore_write_readback
      (writeParsedDoubleMatrixStoreRow
        (writeParsedDoubleMatrixStoreRow
          (writeParsedDoubleMatrixStoreRow old mab sideY (doubleMatrixWriteRowAt base 0)
            (values 0)) mab sideY (doubleMatrixWriteRowAt base 1) (values 1))
        mab sideY (doubleMatrixWriteRowAt base 2) (values 2))
      mab sideY (doubleMatrixWriteRowAt base 3) sourcePE (values 3)

theorem parsedDoubleMatrixWriteFourCycle_readback
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (groupContext : ParsedPEGroupContext) (expression : ParsedExpr)
    (oldStore : ParsedMatrixReadStore)
    (accesses : Fin 4 → Fin 4 → ParsedDoubleMatrixWriteAccesses)
    (buses : Fin 4 → Fin 4 → IntegerALU.Bus)
    (lowered : ∀ cycle pe, ParsedExpr.toDirectDoubleMatrixWriteAccesses? expression
      (groupContext.at pe cycle) = some (accesses cycle pe))
    (read : ∀ cycle pe, ParsedIntegerInput.readWithForwarding files slots cycle
      (accesses cycle pe).source = .ok (buses cycle pe))
    (cycle sourcePE : Fin 4) :
    ∃ newStore, parsedDoubleMatrixWriteFourCycle files slots groupContext expression oldStore =
        .ok newStore ∧
      doubleMatrixReadBus
        (doubleMatrixFaceFromPhysicalWords
          (newStore groupContext.mab (accesses 0 0).sideY))
        sourcePE (doubleMatrixWriteRowAt (accesses 0 0).row cycle) 0 =
          ⟨(buses cycle sourcePE).high, 0⟩ := by
  refine ⟨writeParsedDoubleMatrixStoreFourRows oldStore groupContext.mab
    (accesses 0 0).sideY (accesses 0 0).row
    (fun writtenCycle pe => (buses writtenCycle pe).high), ?_, ?_⟩
  · exact parsedDoubleMatrixWriteFourCycle_store files slots groupContext expression oldStore
      accesses buses lowered read
  · exact parsedDoubleMatrixStore_four_rows_readback oldStore groupContext.mab
      (accesses 0 0).sideY (accesses 0 0).row
      (fun writtenCycle pe => (buses writtenCycle pe).high) cycle sourcePE


theorem parsedDoubleMatrixWriteCycle_readback
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (groupContext : ParsedPEGroupContext) (expression : ParsedExpr)
    (oldStore : ParsedMatrixReadStore) (cycle sourcePE : Fin 4)
    (accesses : ParsedDoubleMatrixWriteAccesses) (values : Fin 4 → BitVec 64)
    (lowered : ParsedExpr.toDirectDoubleMatrixWriteAccesses? expression
      (groupContext.at 0 cycle) = some accesses)
    (prepared : prepareParsedDoubleMatrixWritePEs files slots expression groupContext cycle
      parsedMatrixWritePEs (fun _ => 0) = .ok values) :
    ∃ newStore, parsedDoubleMatrixWriteCycle files slots groupContext expression oldStore cycle =
        .ok newStore ∧
      doubleMatrixReadBus
        (doubleMatrixFaceFromPhysicalWords (newStore groupContext.mab accesses.sideY))
        sourcePE (doubleMatrixWriteRowAt accesses.row cycle) 0 = ⟨values sourcePE, 0⟩ := by
  refine ⟨writeParsedDoubleMatrixStoreRow oldStore groupContext.mab accesses.sideY
    (doubleMatrixWriteRowAt accesses.row cycle) values, ?_, ?_⟩
  · simp only [parsedDoubleMatrixWriteCycle, lowered, prepared]
  · exact parsedDoubleMatrixStore_write_readback oldStore groupContext.mab accesses.sideY
      (doubleMatrixWriteRowAt accesses.row cycle) sourcePE values

theorem parsedDoubleMatrixWriteCycle_readback_of_pe_reads
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (groupContext : ParsedPEGroupContext) (expression : ParsedExpr)
    (oldStore : ParsedMatrixReadStore) (cycle sourcePE : Fin 4)
    (accesses : Fin 4 → ParsedDoubleMatrixWriteAccesses)
    (buses : Fin 4 → IntegerALU.Bus)
    (lowered : ∀ pe, ParsedExpr.toDirectDoubleMatrixWriteAccesses? expression
      (groupContext.at pe cycle) = some (accesses pe))
    (read : ∀ pe, ParsedIntegerInput.readWithForwarding files slots cycle
      (accesses pe).source = .ok (buses pe)) :
    ∃ newStore, parsedDoubleMatrixWriteCycle files slots groupContext expression oldStore cycle =
        .ok newStore ∧
      doubleMatrixReadBus
        (doubleMatrixFaceFromPhysicalWords (newStore groupContext.mab (accesses 0).sideY))
        sourcePE (doubleMatrixWriteRowAt (accesses 0).row cycle) 0 =
          ⟨(buses sourcePE).high, 0⟩ := by
  have prepared := prepareParsedDoubleMatrixWritePEs_all files slots expression groupContext
    cycle accesses buses lowered read
  refine ⟨writeParsedDoubleMatrixStoreRow oldStore groupContext.mab (accesses 0).sideY
    (doubleMatrixWriteRowAt (accesses 0).row cycle) (fun pe => (buses pe).high), ?_, ?_⟩
  · simp only [parsedDoubleMatrixWriteCycle, lowered, prepared]
  · exact parsedDoubleMatrixStore_write_readback oldStore groupContext.mab (accesses 0).sideY
      (doubleMatrixWriteRowAt (accesses 0).row cycle) sourcePE (fun pe => (buses pe).high)

def writeDoubleMatrixReadSlots (old : ProofsLean.MNCore.Forwarding.Slots)
    (face : DoubleMatrixFace) (base pe : Fin 4) (noForward : Bool) :
    ProofsLean.StepResult ProofsLean.MNCore.Forwarding.Slots :=
  if noForward then .ok old else .ok (fun unit cycle =>
    if unit = .matrixRead then
      .known (doubleMatrixReadBus face base pe cycle)
    else old unit cycle)

theorem doubleMatrixRead_mreadf_readback
    (files : IntegerRegisterFiles) (old : ProofsLean.MNCore.Forwarding.Slots)
    (words : DoubleMatrixPhysicalFace) (base pe cycle : Fin 4) :
    ParsedIntegerInput.readWithForwarding files
      (fun unit slotCycle =>
        if unit = .matrixRead then
          .known (doubleMatrixReadBus (doubleMatrixFaceFromPhysicalWords words)
            base pe slotCycle)
        else old unit slotCycle)
      cycle (.forward .mreadf false) =
        .ok (doubleMatrixReadBus (doubleMatrixFaceFromPhysicalWords words)
          base pe cycle) := by
  simp [ParsedIntegerInput.readWithForwarding, ParsedIntegerInput.forwardUnit,
    ParsedIntegerInput.applyRounding]

theorem doubleMatrixReadBus_physical_layout
    (words : DoubleMatrixPhysicalFace) (base pe cycle : Fin 4) :
    doubleMatrixReadBus (doubleMatrixFaceFromPhysicalWords words) base pe cycle =
      ⟨words (doubleMatrixPhysicalRow pe)
          (doubleMatrixPhysicalColumnHigh (doubleMatrixReadRow base cycle)) ++
        words (doubleMatrixPhysicalRow pe)
          (doubleMatrixPhysicalColumnLow (doubleMatrixReadRow base cycle)), 0⟩ := rfl

def singleMatrixPhysicalRow (row : Fin 8) : Fin 16 :=
  ⟨row.val * 2, by have h := row.isLt; omega⟩

theorem singleMatrixPhysicalRow_injective : Function.Injective singleMatrixPhysicalRow := by
  intro left right equal
  apply Fin.ext
  have values := congrArg Fin.val equal
  simp [singleMatrixPhysicalRow] at values
  omega

def singleMatrixReadColumn (base : Fin 8) (cycle : Fin 4) : Fin 8 :=
  ⟨(base.val + cycle.val) % 8, Nat.mod_lt _ (by decide)⟩

def singleMatrixReadBus (words : DoubleMatrixPhysicalFace)
    (base : Fin 8) (pe cycle : Fin 4) : IntegerALU.Bus :=
  let column := singleMatrixReadColumn base cycle
  let row0 : Fin 8 := ⟨2 * pe.val, by have h := pe.isLt; omega⟩
  let row1 : Fin 8 := ⟨2 * pe.val + 1, by have h := pe.isLt; omega⟩
  ⟨words (singleMatrixPhysicalRow row0) column ++
    words (singleMatrixPhysicalRow row1) column, 0⟩

def singleMatrixWriteRowAt (base : Nat) (cycle : Fin 4) : Fin 8 :=
  ⟨(base + cycle.val) % 8, Nat.mod_lt _ (by decide)⟩

theorem singleMatrixWriteRowAt_injective (base : Nat) :
    Function.Injective (singleMatrixWriteRowAt base) := by
  intro left right equal
  apply Fin.ext
  have values := congrArg Fin.val equal
  simp [singleMatrixWriteRowAt] at values
  have leftLt := left.isLt
  have rightLt := right.isLt
  omega

/-- Rust `unpack(..., 32, 2)` for one PE reads the two high 32-bit words. -/
def singleMatrixWriteValues (buses : Fin 4 → IntegerALU.Bus) : Fin 8 → BitVec 32 :=
  fun index =>
    let pe : Fin 4 := ⟨index.val / 2, by have h := index.isLt; omega⟩
    if index.val % 2 = 0 then (buses pe).high.extractLsb' 32 32
    else (buses pe).high.extractLsb' 0 32

def writeSingleMatrixPhysicalRow (old : DoubleMatrixPhysicalFace)
    (row : Fin 8) (values : Fin 8 → BitVec 32) : DoubleMatrixPhysicalFace :=
  let physicalRow := singleMatrixPhysicalRow row
  fun targetRow => if targetRow = physicalRow then values else old targetRow

def writeParsedSingleMatrixStoreRow (old : ParsedMatrixReadStore)
    (mab : Fin 16) (sideY : Bool) (row : Fin 8)
    (values : Fin 8 → BitVec 32) : ParsedMatrixReadStore :=
  fun nextMab nextSide =>
    if nextMab = mab ∧ nextSide = sideY then
      writeSingleMatrixPhysicalRow (old nextMab nextSide) row values
    else old nextMab nextSide

def writeParsedSingleMatrixStoreFourRows (old : ParsedMatrixReadStore)
    (mab : Fin 16) (sideY : Bool) (base : Nat)
    (values : Fin 4 → Fin 8 → BitVec 32) : ParsedMatrixReadStore :=
  writeParsedSingleMatrixStoreRow
    (writeParsedSingleMatrixStoreRow
      (writeParsedSingleMatrixStoreRow
        (writeParsedSingleMatrixStoreRow old mab sideY (singleMatrixWriteRowAt base 0)
          (values 0))
        mab sideY (singleMatrixWriteRowAt base 1) (values 1))
      mab sideY (singleMatrixWriteRowAt base 2) (values 2))
    mab sideY (singleMatrixWriteRowAt base 3) (values 3)

theorem singleMatrixWriteValues_high_word
    (buses : Fin 4 → IntegerALU.Bus) (pe : Fin 4) :
    singleMatrixWriteValues buses ⟨2 * pe.val, by have h := pe.isLt; omega⟩ =
      (buses pe).high.extractLsb' 32 32 := by
  simp [singleMatrixWriteValues]

theorem singleMatrixWriteValues_low_word
    (buses : Fin 4 → IntegerALU.Bus) (pe : Fin 4) :
    singleMatrixWriteValues buses ⟨2 * pe.val + 1, by have h := pe.isLt; omega⟩ =
      (buses pe).high.extractLsb' 0 32 := by
  have division : (2 * pe.val + 1) / 2 = pe.val := by omega
  simp [singleMatrixWriteValues, division]

theorem singleMatrixReadBus_after_write_high_cell
    (old : DoubleMatrixPhysicalFace) (row column : Fin 8)
    (values : Fin 8 → BitVec 32)
    (even : row.val % 2 = 0) :
    (singleMatrixReadBus (writeSingleMatrixPhysicalRow old row values) column
      ⟨row.val / 2, by have _h := row.isLt; omega⟩ 0).high.extractLsb' 32 32 =
        values column := by
  let row0 : Fin 8 := ⟨2 * (row.val / 2), by have h := row.isLt; omega⟩
  let row1 : Fin 8 := ⟨2 * (row.val / 2) + 1, by have h := row.isLt; omega⟩
  have row0Eq : row0 = row := by
    apply Fin.ext
    simp [row0]
    omega
  have row1Ne : row1 ≠ row := by
    intro equal
    have values := congrArg Fin.val equal
    simp [row1] at values
    omega
  have row0PhysicalEq : singleMatrixPhysicalRow row0 = singleMatrixPhysicalRow row :=
    congrArg singleMatrixPhysicalRow row0Eq
  have row1PhysicalNe : singleMatrixPhysicalRow row1 ≠ singleMatrixPhysicalRow row := by
    intro equal
    exact row1Ne (singleMatrixPhysicalRow_injective equal)
  simp [singleMatrixReadBus, singleMatrixReadColumn, writeSingleMatrixPhysicalRow,
    row0, row1, row0PhysicalEq, row1PhysicalNe,
    Nat.mod_eq_of_lt column.isLt]
  exact BitVec.extractLsb'_append_eq_left

theorem singleMatrixReadBus_after_write_low_cell
    (old : DoubleMatrixPhysicalFace) (row column : Fin 8)
    (values : Fin 8 → BitVec 32)
    (odd : row.val % 2 = 1) :
    (singleMatrixReadBus (writeSingleMatrixPhysicalRow old row values) column
      ⟨row.val / 2, by have _h := row.isLt; omega⟩ 0).high.extractLsb' 0 32 =
        values column := by
  let row0 : Fin 8 := ⟨2 * (row.val / 2), by have h := row.isLt; omega⟩
  let row1 : Fin 8 := ⟨2 * (row.val / 2) + 1, by have h := row.isLt; omega⟩
  have row1Eq : row1 = row := by
    apply Fin.ext
    simp [row1]
    omega
  have row0Ne : row0 ≠ row := by
    intro equal
    have values := congrArg Fin.val equal
    simp [row0] at values
    omega
  have row1PhysicalEq : singleMatrixPhysicalRow row1 = singleMatrixPhysicalRow row :=
    congrArg singleMatrixPhysicalRow row1Eq
  have row0PhysicalNe : singleMatrixPhysicalRow row0 ≠ singleMatrixPhysicalRow row := by
    intro equal
    exact row0Ne (singleMatrixPhysicalRow_injective equal)
  simp [singleMatrixReadBus, singleMatrixReadColumn, writeSingleMatrixPhysicalRow,
    row0, row1, row1PhysicalEq, row0PhysicalNe,
    Nat.mod_eq_of_lt column.isLt]
  exact BitVec.extractLsb'_append_eq_right

theorem parsedSingleMatrixStore_readback_cell
    (old : ParsedMatrixReadStore) (mab : Fin 16) (sideY : Bool)
    (row column : Fin 8) (values : Fin 8 → BitVec 32) :
    let readPE : Fin 4 := ⟨row.val / 2, by have h := row.isLt; omega⟩
    if row.val % 2 = 0 then
      (singleMatrixReadBus
        (writeParsedSingleMatrixStoreRow old mab sideY row values mab sideY)
        column readPE 0).high.extractLsb' 32 32 = values column
    else
      (singleMatrixReadBus
        (writeParsedSingleMatrixStoreRow old mab sideY row values mab sideY)
        column readPE 0).high.extractLsb' 0 32 = values column := by
  dsimp
  by_cases even : row.val % 2 = 0
  · simp [even, writeParsedSingleMatrixStoreRow]
    exact singleMatrixReadBus_after_write_high_cell (old mab sideY) row column values even
  · have odd : row.val % 2 = 1 := by
      have h : row.val % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    simp [writeParsedSingleMatrixStoreRow, odd]
    exact singleMatrixReadBus_after_write_low_cell (old mab sideY) row column values odd

theorem singleMatrixReadBus_other_write_preserves_high_cell
    (old : DoubleMatrixPhysicalFace) (writeRow readRow column : Fin 8)
    (values : Fin 8 → BitVec 32) (even : readRow.val % 2 = 0)
    (different : readRow ≠ writeRow) :
    (singleMatrixReadBus (writeSingleMatrixPhysicalRow old writeRow values) column
      ⟨readRow.val / 2, by have h := readRow.isLt; omega⟩ 0).high.extractLsb' 32 32 =
    (singleMatrixReadBus old column
      ⟨readRow.val / 2, by have h := readRow.isLt; omega⟩ 0).high.extractLsb' 32 32 := by
  let row0 : Fin 8 := ⟨2 * (readRow.val / 2), by have h := readRow.isLt; omega⟩
  let row1 : Fin 8 := ⟨2 * (readRow.val / 2) + 1, by have h := readRow.isLt; omega⟩
  have row0Eq : row0 = readRow := by
    apply Fin.ext
    simp [row0]
    omega
  have row0NeWrite : row0 ≠ writeRow := by
    intro h
    exact different (row0Eq.symm.trans h)
  have row0PhysicalNe : singleMatrixPhysicalRow row0 ≠ singleMatrixPhysicalRow writeRow := by
    intro h
    exact row0NeWrite (singleMatrixPhysicalRow_injective h)
  simp [singleMatrixReadBus, singleMatrixReadColumn, writeSingleMatrixPhysicalRow,
    row0, row1, row0PhysicalNe, Nat.mod_eq_of_lt column.isLt]
  rw [BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_left]

theorem singleMatrixReadBus_other_write_preserves_low_cell
    (old : DoubleMatrixPhysicalFace) (writeRow readRow column : Fin 8)
    (values : Fin 8 → BitVec 32) (odd : readRow.val % 2 = 1)
    (different : readRow ≠ writeRow) :
    (singleMatrixReadBus (writeSingleMatrixPhysicalRow old writeRow values) column
      ⟨readRow.val / 2, by have h := readRow.isLt; omega⟩ 0).high.extractLsb' 0 32 =
    (singleMatrixReadBus old column
      ⟨readRow.val / 2, by have h := readRow.isLt; omega⟩ 0).high.extractLsb' 0 32 := by
  let row0 : Fin 8 := ⟨2 * (readRow.val / 2), by have h := readRow.isLt; omega⟩
  let row1 : Fin 8 := ⟨2 * (readRow.val / 2) + 1, by have h := readRow.isLt; omega⟩
  have row1Eq : row1 = readRow := by
    apply Fin.ext
    simp [row1]
    omega
  have row1NeWrite : row1 ≠ writeRow := by
    intro h
    exact different (row1Eq.symm.trans h)
  have row1PhysicalNe : singleMatrixPhysicalRow row1 ≠ singleMatrixPhysicalRow writeRow := by
    intro h
    exact row1NeWrite (singleMatrixPhysicalRow_injective h)
  simp [singleMatrixReadBus, singleMatrixReadColumn, writeSingleMatrixPhysicalRow,
    row0, row1, row1PhysicalNe, Nat.mod_eq_of_lt column.isLt]
  rw [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_right]

def singleMatrixReadSelectedWord (words : DoubleMatrixPhysicalFace)
    (row column : Fin 8) : BitVec 32 :=
  let pe : Fin 4 := ⟨row.val / 2, by have h := row.isLt; omega⟩
  if row.val % 2 = 0 then
    (singleMatrixReadBus words column pe 0).high.extractLsb' 32 32
  else
    (singleMatrixReadBus words column pe 0).high.extractLsb' 0 32

theorem singleMatrixReadSelectedWord_after_write
    (old : DoubleMatrixPhysicalFace) (row column : Fin 8)
    (values : Fin 8 → BitVec 32) :
    singleMatrixReadSelectedWord (writeSingleMatrixPhysicalRow old row values) row column =
      values column := by
  unfold singleMatrixReadSelectedWord
  by_cases even : row.val % 2 = 0
  · simp [even]
    exact singleMatrixReadBus_after_write_high_cell old row column values even
  · have odd : row.val % 2 = 1 := by
      have h : row.val % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    simp [even, odd]
    exact singleMatrixReadBus_after_write_low_cell old row column values odd

theorem singleMatrixReadSelectedWord_other_write
    (old : DoubleMatrixPhysicalFace) (writeRow readRow column : Fin 8)
    (values : Fin 8 → BitVec 32) (different : readRow ≠ writeRow) :
    singleMatrixReadSelectedWord (writeSingleMatrixPhysicalRow old writeRow values)
      readRow column = singleMatrixReadSelectedWord old readRow column := by
  unfold singleMatrixReadSelectedWord
  by_cases even : readRow.val % 2 = 0
  · simp [even]
    exact singleMatrixReadBus_other_write_preserves_high_cell
      old writeRow readRow column values even different
  · have odd : readRow.val % 2 = 1 := by
      have h : readRow.val % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    simp [even, odd]
    exact singleMatrixReadBus_other_write_preserves_low_cell
      old writeRow readRow column values odd different

theorem parsedSingleMatrixStore_readback_selected_word
    (old : ParsedMatrixReadStore) (mab : Fin 16) (sideY : Bool)
    (row column : Fin 8) (values : Fin 8 → BitVec 32) :
    singleMatrixReadSelectedWord
      ((writeParsedSingleMatrixStoreRow old mab sideY row values) mab sideY) row column =
        values column := by
  simpa [writeParsedSingleMatrixStoreRow] using
    singleMatrixReadSelectedWord_after_write (old mab sideY) row column values

theorem parsedSingleMatrixStore_other_write_preserves_selected_word
    (old : ParsedMatrixReadStore) (mab : Fin 16) (sideY : Bool)
    (writeRow readRow column : Fin 8) (values : Fin 8 → BitVec 32)
    (different : readRow ≠ writeRow) :
    singleMatrixReadSelectedWord
      ((writeParsedSingleMatrixStoreRow old mab sideY writeRow values) mab sideY)
      readRow column = singleMatrixReadSelectedWord (old mab sideY) readRow column := by
  simpa [writeParsedSingleMatrixStoreRow] using
    singleMatrixReadSelectedWord_other_write (old mab sideY) writeRow readRow column
      values different

theorem parsedSingleMatrixStore_four_rows_readback
    (old : ParsedMatrixReadStore) (mab : Fin 16) (sideY : Bool) (base : Nat)
    (values : Fin 4 → Fin 8 → BitVec 32) (cycle : Fin 4) (column : Fin 8) :
    singleMatrixReadSelectedWord
      ((writeParsedSingleMatrixStoreFourRows old mab sideY base values) mab sideY)
      (singleMatrixWriteRowAt base cycle) column = values cycle column := by
  have rowDifferent (left right : Fin 4) (different : left ≠ right) :
      singleMatrixWriteRowAt base left ≠ singleMatrixWriteRowAt base right := by
    intro equal
    exact different (singleMatrixWriteRowAt_injective base equal)
  have cycleCases : cycle = 0 ∨ cycle = 1 ∨ cycle = 2 ∨ cycle = 3 := by
    have h := cycle.isLt
    omega
  rcases cycleCases with cycleEq | cycleEq | cycleEq | cycleEq
  · subst cycle
    simp only [writeParsedSingleMatrixStoreFourRows]
    rw [parsedSingleMatrixStore_other_write_preserves_selected_word _ _ _
      (singleMatrixWriteRowAt base 3) (singleMatrixWriteRowAt base 0) column (values 3)
      (rowDifferent 0 3 (by decide))]
    rw [parsedSingleMatrixStore_other_write_preserves_selected_word _ _ _
      (singleMatrixWriteRowAt base 2) (singleMatrixWriteRowAt base 0) column (values 2)
      (rowDifferent 0 2 (by decide))]
    rw [parsedSingleMatrixStore_other_write_preserves_selected_word _ _ _
      (singleMatrixWriteRowAt base 1) (singleMatrixWriteRowAt base 0) column (values 1)
      (rowDifferent 0 1 (by decide))]
    exact parsedSingleMatrixStore_readback_selected_word old mab sideY
      (singleMatrixWriteRowAt base 0) column (values 0)
  · subst cycle
    simp only [writeParsedSingleMatrixStoreFourRows]
    rw [parsedSingleMatrixStore_other_write_preserves_selected_word _ _ _
      (singleMatrixWriteRowAt base 3) (singleMatrixWriteRowAt base 1) column (values 3)
      (rowDifferent 1 3 (by decide))]
    rw [parsedSingleMatrixStore_other_write_preserves_selected_word _ _ _
      (singleMatrixWriteRowAt base 2) (singleMatrixWriteRowAt base 1) column (values 2)
      (rowDifferent 1 2 (by decide))]
    exact parsedSingleMatrixStore_readback_selected_word
      (writeParsedSingleMatrixStoreRow old mab sideY (singleMatrixWriteRowAt base 0)
        (values 0)) mab sideY (singleMatrixWriteRowAt base 1) column (values 1)
  · subst cycle
    simp only [writeParsedSingleMatrixStoreFourRows]
    rw [parsedSingleMatrixStore_other_write_preserves_selected_word _ _ _
      (singleMatrixWriteRowAt base 3) (singleMatrixWriteRowAt base 2) column (values 3)
      (rowDifferent 2 3 (by decide))]
    exact parsedSingleMatrixStore_readback_selected_word
      (writeParsedSingleMatrixStoreRow
        (writeParsedSingleMatrixStoreRow old mab sideY (singleMatrixWriteRowAt base 0)
          (values 0)) mab sideY (singleMatrixWriteRowAt base 1) (values 1))
      mab sideY (singleMatrixWriteRowAt base 2) column (values 2)
  · subst cycle
    simp only [writeParsedSingleMatrixStoreFourRows]
    exact parsedSingleMatrixStore_readback_selected_word
      (writeParsedSingleMatrixStoreRow
        (writeParsedSingleMatrixStoreRow
          (writeParsedSingleMatrixStoreRow old mab sideY (singleMatrixWriteRowAt base 0)
            (values 0)) mab sideY (singleMatrixWriteRowAt base 1) (values 1))
        mab sideY (singleMatrixWriteRowAt base 2) (values 2))
      mab sideY (singleMatrixWriteRowAt base 3) column (values 3)

def parsedSingleMatrixWriteCycle (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots)
    (groupContext : ParsedPEGroupContext) (expression : ParsedExpr)
    (oldStore : ParsedMatrixReadStore) (cycle : Fin 4) :
    ProofsLean.StepResult ParsedMatrixReadStore :=
  let context := groupContext.at 0 cycle
  match ParsedExpr.toDirectSingleMatrixWriteAccesses? expression context with
  | none => .unknown
  | some accesses =>
      match prepareParsedSingleMatrixWritePEs files slots expression groupContext cycle
          parsedMatrixWritePEs (fun _ => ⟨0, 0⟩) with
      | .failure => .failure
      | .unknown => .unknown
      | .ok buses =>
          .ok (writeParsedSingleMatrixStoreRow oldStore groupContext.mab accesses.sideY
            (singleMatrixWriteRowAt accesses.row cycle) (singleMatrixWriteValues buses))

def parsedSingleMatrixWriteCycles (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots)
    (groupContext : ParsedPEGroupContext) (expression : ParsedExpr) :
    List (Fin 4) → ParsedMatrixReadStore → ProofsLean.StepResult ParsedMatrixReadStore
  | [], store => .ok store
  | cycle :: rest, store =>
      match parsedSingleMatrixWriteCycle files slots groupContext expression store cycle with
      | .failure => .failure
      | .unknown => .unknown
      | .ok nextStore => parsedSingleMatrixWriteCycles files slots groupContext expression rest nextStore

def parsedSingleMatrixWriteFourCycle (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots)
    (groupContext : ParsedPEGroupContext) (expression : ParsedExpr)
    (oldStore : ParsedMatrixReadStore) :
    ProofsLean.StepResult ParsedMatrixReadStore :=
  parsedSingleMatrixWriteCycles files slots groupContext expression [0, 1, 2, 3] oldStore

theorem parsedSingleMatrixWriteCycle_readback_cell
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (groupContext : ParsedPEGroupContext) (expression : ParsedExpr)
    (oldStore : ParsedMatrixReadStore) (cycle column : Fin 4)
    (accesses : Fin 4 → ParsedSingleMatrixWriteAccesses)
    (buses : Fin 4 → IntegerALU.Bus)
    (lowered : ∀ pe, ParsedExpr.toDirectSingleMatrixWriteAccesses? expression
      (groupContext.at pe cycle) = some (accesses pe))
    (read : ∀ pe, ParsedIntegerInput.readWithForwarding files slots cycle
      (accesses pe).source = .ok (buses pe)) :
    ∃ newStore, parsedSingleMatrixWriteCycle files slots groupContext expression oldStore cycle =
      .ok newStore ∧
      (let writeRow := singleMatrixWriteRowAt (accesses 0).row cycle
       let readPE : Fin 4 := ⟨writeRow.val / 2, by have h := writeRow.isLt; omega⟩
       if writeRow.val % 2 = 0 then
         (singleMatrixReadBus
           (newStore groupContext.mab (accesses 0).sideY)
           ⟨2 * column.val, by have h := column.isLt; omega⟩ readPE 0).high.extractLsb' 32 32 =
             singleMatrixWriteValues buses ⟨2 * column.val, by have h := column.isLt; omega⟩
       else
         (singleMatrixReadBus
           (newStore groupContext.mab (accesses 0).sideY)
           ⟨2 * column.val + 1, by have h := column.isLt; omega⟩ readPE 0).high.extractLsb' 0 32 =
             singleMatrixWriteValues buses ⟨2 * column.val + 1, by have h := column.isLt; omega⟩) := by
  have prepared := prepareParsedSingleMatrixWritePEs_all files slots expression groupContext
    cycle accesses buses lowered read
  refine ⟨writeParsedSingleMatrixStoreRow oldStore groupContext.mab (accesses 0).sideY
    (singleMatrixWriteRowAt (accesses 0).row cycle) (singleMatrixWriteValues buses), ?_, ?_⟩
  · simp only [parsedSingleMatrixWriteCycle, lowered, prepared]
  · let writeRow := singleMatrixWriteRowAt (accesses 0).row cycle
    dsimp
    by_cases even : writeRow.val % 2 = 0
    · simpa [even, writeRow] using parsedSingleMatrixStore_readback_cell oldStore
        groupContext.mab (accesses 0).sideY writeRow
        ⟨2 * column.val, by have h := column.isLt; omega⟩
        (singleMatrixWriteValues buses)
    · have odd : writeRow.val % 2 = 1 := by
        have h : writeRow.val % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      simpa [even, odd, writeRow] using parsedSingleMatrixStore_readback_cell oldStore
        groupContext.mab (accesses 0).sideY writeRow
        ⟨2 * column.val + 1, by have h := column.isLt; omega⟩
        (singleMatrixWriteValues buses)

theorem parsedSingleMatrixWriteFourCycle_store
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (groupContext : ParsedPEGroupContext) (expression : ParsedExpr)
    (oldStore : ParsedMatrixReadStore)
    (accesses : Fin 4 → Fin 4 → ParsedSingleMatrixWriteAccesses)
    (buses : Fin 4 → Fin 4 → IntegerALU.Bus)
    (lowered : ∀ cycle pe, ParsedExpr.toDirectSingleMatrixWriteAccesses? expression
      (groupContext.at pe cycle) = some (accesses cycle pe))
    (read : ∀ cycle pe, ParsedIntegerInput.readWithForwarding files slots cycle
      (accesses cycle pe).source = .ok (buses cycle pe)) :
    parsedSingleMatrixWriteFourCycle files slots groupContext expression oldStore =
      .ok (writeParsedSingleMatrixStoreFourRows oldStore groupContext.mab
        (accesses 0 0).sideY (accesses 0 0).row
        (fun cycle => singleMatrixWriteValues (buses cycle))) := by
  have sameDestination (cycle pe : Fin 4) :=
    ParsedExpr.toDirectSingleMatrixWriteAccesses_destination_invariant expression
      (groupContext.at pe cycle) (groupContext.at 0 0) (accesses cycle pe) (accesses 0 0)
      (lowered cycle pe) (lowered 0 0)
  have cycleStep (cycle : Fin 4) (store : ParsedMatrixReadStore) :
      parsedSingleMatrixWriteCycle files slots groupContext expression store cycle =
        .ok (writeParsedSingleMatrixStoreRow store groupContext.mab (accesses 0 0).sideY
          (singleMatrixWriteRowAt (accesses 0 0).row cycle)
          (singleMatrixWriteValues (buses cycle))) := by
    have prepared := prepareParsedSingleMatrixWritePEs_all files slots expression
      groupContext cycle (accesses cycle) (buses cycle) (lowered cycle) (read cycle)
    have hLower := lowered cycle 0
    have hDestination := sameDestination cycle 0
    simp only [parsedSingleMatrixWriteCycle, hLower, prepared,
      hDestination.1, hDestination.2]
  simp [parsedSingleMatrixWriteFourCycle, parsedSingleMatrixWriteCycles, cycleStep,
    writeParsedSingleMatrixStoreFourRows]

theorem parsedSingleMatrixWriteFourCycle_readback_selected_word
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (groupContext : ParsedPEGroupContext) (expression : ParsedExpr)
    (oldStore : ParsedMatrixReadStore)
    (accesses : Fin 4 → Fin 4 → ParsedSingleMatrixWriteAccesses)
    (buses : Fin 4 → Fin 4 → IntegerALU.Bus)
    (lowered : ∀ cycle pe, ParsedExpr.toDirectSingleMatrixWriteAccesses? expression
      (groupContext.at pe cycle) = some (accesses cycle pe))
    (read : ∀ cycle pe, ParsedIntegerInput.readWithForwarding files slots cycle
      (accesses cycle pe).source = .ok (buses cycle pe))
    (cycle : Fin 4) (column : Fin 8) :
    ∃ newStore, parsedSingleMatrixWriteFourCycle files slots groupContext expression oldStore =
        .ok newStore ∧
      singleMatrixReadSelectedWord
        (newStore groupContext.mab (accesses 0 0).sideY)
        (singleMatrixWriteRowAt (accesses 0 0).row cycle) column =
          singleMatrixWriteValues (buses cycle) column := by
  refine ⟨writeParsedSingleMatrixStoreFourRows oldStore groupContext.mab
    (accesses 0 0).sideY (accesses 0 0).row
    (fun writtenCycle => singleMatrixWriteValues (buses writtenCycle)), ?_, ?_⟩
  · exact parsedSingleMatrixWriteFourCycle_store files slots groupContext expression oldStore
      accesses buses lowered read
  · exact parsedSingleMatrixStore_four_rows_readback oldStore groupContext.mab
      (accesses 0 0).sideY (accesses 0 0).row
      (fun writtenCycle => singleMatrixWriteValues (buses writtenCycle)) cycle column

/-- G precision has the same raw 32-bit physical write and selected-word
readback semantics as F, provided each PE's direct source lowering and read
succeed. The opcode premise pins this result to the block-float ISA operation. -/
theorem parsedGMatrixWriteFourCycle_readback_selected_word
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (groupContext : ParsedPEGroupContext) (expression : ParsedExpr)
    (isGWrite : expression.op = .matrixWrite .g)
    (oldStore : ParsedMatrixReadStore)
    (accesses : Fin 4 → Fin 4 → ParsedSingleMatrixWriteAccesses)
    (buses : Fin 4 → Fin 4 → IntegerALU.Bus)
    (lowered : ∀ cycle pe, ParsedExpr.toDirectSingleMatrixWriteAccesses? expression
      (groupContext.at pe cycle) = some (accesses cycle pe))
    (read : ∀ cycle pe, ParsedIntegerInput.readWithForwarding files slots cycle
      (accesses cycle pe).source = .ok (buses cycle pe))
    (cycle : Fin 4) (column : Fin 8) :
    ∃ newStore, parsedSingleMatrixWriteFourCycle files slots groupContext expression oldStore =
        .ok newStore ∧
      singleMatrixReadSelectedWord
        (newStore groupContext.mab (accesses 0 0).sideY)
        (singleMatrixWriteRowAt (accesses 0 0).row cycle) column =
          singleMatrixWriteValues (buses cycle) column := by
  cases expression with
  | mk op sources destinations flush text =>
    cases isGWrite
    exact parsedSingleMatrixWriteFourCycle_readback_selected_word files slots groupContext
      { op := .matrixWrite .g, sources := sources, destinations := destinations,
        flush := flush, text := text } oldStore accesses buses lowered read cycle column

def halfMatrixReadColumn (base : Fin 16) (cycle : Fin 4) : Fin 16 :=
  ⟨(base.val + 2 * cycle.val) % 16, Nat.mod_lt _ (by decide)⟩

def halfMatrixReadNextColumn (column : Fin 16) : Fin 16 :=
  ⟨(column.val + 1) % 16, Nat.mod_lt _ (by decide)⟩

def halfMatrixPhysicalElement (words : DoubleMatrixPhysicalFace)
    (row column : Fin 16) : BitVec 16 :=
  let word := words row ⟨column.val / 2, by have h := column.isLt; omega⟩
  if column.val % 2 = 0 then word.extractLsb' 16 16 else word.extractLsb' 0 16

def halfMatrixReadBus (words : DoubleMatrixPhysicalFace)
    (base : Fin 16) (pe cycle : Fin 4) : IntegerALU.Bus :=
  let column0 := halfMatrixReadColumn base cycle
  let column1 := halfMatrixReadNextColumn column0
  let row0 : Fin 16 := ⟨4 * pe.val, by have h := pe.isLt; omega⟩
  let row1 : Fin 16 := ⟨4 * pe.val + 1, by have h := pe.isLt; omega⟩
  let row2 : Fin 16 := ⟨4 * pe.val + 2, by have h := pe.isLt; omega⟩
  let row3 : Fin 16 := ⟨4 * pe.val + 3, by have h := pe.isLt; omega⟩
  let h0 := halfMatrixPhysicalElement words row0 column0
  let h1 := halfMatrixPhysicalElement words row1 column0
  let h2 := halfMatrixPhysicalElement words row2 column0
  let h3 := halfMatrixPhysicalElement words row3 column0
  let h4 := halfMatrixPhysicalElement words row0 column1
  let h5 := halfMatrixPhysicalElement words row1 column1
  let h6 := halfMatrixPhysicalElement words row2 column1
  let h7 := halfMatrixPhysicalElement words row3 column1
  ⟨h0 ++ h1 ++ h2 ++ h3, h4 ++ h5 ++ h6 ++ h7⟩

def parsedMatrixReadBus (store : ParsedMatrixReadStore)
    (accesses : ParsedMatrixReadAccesses) (context : ParsedIntegerContext) :
    IntegerALU.Bus :=
  let face := store context.mab accesses.sideY
  match accesses.precision with
  | .d => doubleMatrixReadBus (doubleMatrixFaceFromPhysicalWords face)
      (parsedMatrixReadBaseD accesses.row) context.pe context.cycle
  | .h => halfMatrixReadBus face (parsedMatrixReadBaseH accesses.row)
      context.pe context.cycle
  | _ => singleMatrixReadBus face (parsedMatrixReadBaseS accesses.row)
      context.pe context.cycle

/-- Raw logical element lookup shared by matrix MAU execution. The indexing
and physical row stride mirror Rust `Machine::mat_get`: double uses four
logical rows with stride four, single and pseudo-single use eight rows with
stride two, and half uses sixteen rows with stride one. -/
def parsedMatrixMAUElement (store : ParsedMatrixReadStore) (mab : Fin 16)
    (sideY : Bool) (precision : ParsedPrecision) (row column : Nat) : Option Nat :=
  let face := store mab sideY
  match precision with
  | .d =>
      let logical := doubleMatrixFaceFromPhysicalWords face
      some (logical (parsedMatrixReadBaseD row) (parsedMatrixReadBaseD column)).toNat
  | .f | .g =>
      let logicalRow := parsedMatrixReadBaseS row
      let logicalColumn := parsedMatrixReadBaseS column
      some (face (singleMatrixPhysicalRow logicalRow) logicalColumn).toNat
  | .h =>
      some (halfMatrixPhysicalElement face (parsedMatrixReadBaseH row)
        (parsedMatrixReadBaseH column)).toNat
  | .l | .i | .s => none

def parsedMatrixMAURowCount : ParsedPrecision → Nat
  | .d => 4
  | .f | .g => 8
  | .h => 16
  | .l | .i | .s => 0

/-- Columns consumed by one block-float matrix dot product. The F-precision
matrix format has eight stored columns, while the FMA datapath consumes only
the even columns, matching Rust's `0, 2, 4, 6` selection. -/
def parsedMatrixMAUDotWidth : ParsedPrecision → Nat
  | .d => 4
  | .f => 4
  | .g => 8
  | .h => 16
  | .l | .i | .s => 0

def parsedMatrixMAUProductRow? (store : ParsedMatrixReadStore) (mab : Fin 16)
    (sideY : Bool) (precision : ParsedPrecision) (row : Nat) : Option (List Nat) :=
  (List.range (parsedMatrixMAUDotWidth precision)).mapM fun index =>
    parsedMatrixMAUElement store mab sideY precision row
      (index * if precision == .f then 2 else 1)

theorem parsedMatrixMAURowCount_shapes :
    parsedMatrixMAURowCount .d = 4 ∧ parsedMatrixMAURowCount .f = 8 ∧
    parsedMatrixMAURowCount .g = 8 ∧ parsedMatrixMAURowCount .h = 16 := by
  decide

theorem parsedMatrixMAUDotWidth_shapes :
    parsedMatrixMAUDotWidth .d = 4 ∧ parsedMatrixMAUDotWidth .f = 4 ∧
    parsedMatrixMAUDotWidth .g = 8 ∧ parsedMatrixMAUDotWidth .h = 16 := by
  decide

theorem parsedMatrixMAUElement_double_layout (store : ParsedMatrixReadStore)
    (mab : Fin 16) (sideY : Bool) (row column : Fin 4) :
    parsedMatrixMAUElement store mab sideY .d row.val column.val =
      some (doubleMatrixFaceFromPhysicalWords (store mab sideY) row column).toNat := by
  simp [parsedMatrixMAUElement, parsedMatrixReadBaseD,
    Nat.mod_eq_of_lt row.isLt, Nat.mod_eq_of_lt column.isLt]

theorem parsedMatrixMAUElement_single_layout (store : ParsedMatrixReadStore)
    (mab : Fin 16) (sideY : Bool) (row column : Fin 8) :
    parsedMatrixMAUElement store mab sideY .f row.val column.val =
      some ((store mab sideY) (singleMatrixPhysicalRow row) column).toNat := by
  simp [parsedMatrixMAUElement, parsedMatrixReadBaseS,
    Nat.mod_eq_of_lt row.isLt, Nat.mod_eq_of_lt column.isLt]

theorem parsedMatrixMAUElement_pseudoSingle_layout (store : ParsedMatrixReadStore)
    (mab : Fin 16) (sideY : Bool) (row column : Fin 8) :
    parsedMatrixMAUElement store mab sideY .g row.val column.val =
      some ((store mab sideY) (singleMatrixPhysicalRow row) column).toNat := by
  simp [parsedMatrixMAUElement, parsedMatrixReadBaseS,
    Nat.mod_eq_of_lt row.isLt, Nat.mod_eq_of_lt column.isLt]

theorem parsedMatrixMAUElement_half_layout (store : ParsedMatrixReadStore)
    (mab : Fin 16) (sideY : Bool) (row column : Fin 16) :
    parsedMatrixMAUElement store mab sideY .h row.val column.val =
      some (halfMatrixPhysicalElement (store mab sideY) row column).toNat := by
  simp [parsedMatrixMAUElement, parsedMatrixReadBaseH,
    Nat.mod_eq_of_lt row.isLt, Nat.mod_eq_of_lt column.isLt]

def writeMatrixReadOutputs (old : ProofsLean.MNCore.Forwarding.Slots)
    (outputs : Fin 4 → IntegerALU.Bus) (noForward : Bool) :
    ProofsLean.StepResult ProofsLean.MNCore.Forwarding.Slots :=
  if noForward then .ok old else .ok (fun unit cycle =>
    if unit = .matrixRead then .known (outputs cycle) else old unit cycle)

theorem writeMatrixReadOutputs_semantics
    (old : ProofsLean.MNCore.Forwarding.Slots)
    (outputs : Fin 4 → IntegerALU.Bus) (noForward : Bool) :
    writeMatrixReadOutputs old outputs noForward =
      if noForward then .ok old else .ok (fun unit cycle =>
        if unit = .matrixRead then .known (outputs cycle) else old unit cycle) := by
  cases noForward <;> rfl

theorem singleMatrixReadBus_physical_layout
    (words : DoubleMatrixPhysicalFace) (base : Fin 8) (pe cycle : Fin 4) :
    (singleMatrixReadBus words base pe cycle).high =
        words (singleMatrixPhysicalRow ⟨2 * pe.val, by have h := pe.isLt; omega⟩)
          (singleMatrixReadColumn base cycle) ++
        words (singleMatrixPhysicalRow ⟨2 * pe.val + 1, by have h := pe.isLt; omega⟩)
          (singleMatrixReadColumn base cycle) ∧
      (singleMatrixReadBus words base pe cycle).low = 0 := by
  simp [singleMatrixReadBus]

theorem halfMatrixReadBus_physical_layout
    (words : DoubleMatrixPhysicalFace) (base : Fin 16) (pe cycle : Fin 4) :
    halfMatrixReadBus words base pe cycle =
      ⟨(halfMatrixPhysicalElement words ⟨4 * pe.val, by have h := pe.isLt; omega⟩
          (halfMatrixReadColumn base cycle) ++
        halfMatrixPhysicalElement words ⟨4 * pe.val + 1, by have h := pe.isLt; omega⟩
          (halfMatrixReadColumn base cycle) ++
        halfMatrixPhysicalElement words ⟨4 * pe.val + 2, by have h := pe.isLt; omega⟩
          (halfMatrixReadColumn base cycle) ++
        halfMatrixPhysicalElement words ⟨4 * pe.val + 3, by have h := pe.isLt; omega⟩
          (halfMatrixReadColumn base cycle)),
       (halfMatrixPhysicalElement words ⟨4 * pe.val, by have h := pe.isLt; omega⟩
          (halfMatrixReadNextColumn (halfMatrixReadColumn base cycle)) ++
        halfMatrixPhysicalElement words ⟨4 * pe.val + 1, by have h := pe.isLt; omega⟩
          (halfMatrixReadNextColumn (halfMatrixReadColumn base cycle)) ++
        halfMatrixPhysicalElement words ⟨4 * pe.val + 2, by have h := pe.isLt; omega⟩
          (halfMatrixReadNextColumn (halfMatrixReadColumn base cycle)) ++
        halfMatrixPhysicalElement words ⟨4 * pe.val + 3, by have h := pe.isLt; omega⟩
          (halfMatrixReadNextColumn (halfMatrixReadColumn base cycle)))⟩ := by
  simp [halfMatrixReadBus]

theorem matrixReadOutputs_mreadf_readback
    (files : IntegerRegisterFiles) (old : ProofsLean.MNCore.Forwarding.Slots)
    (outputs : Fin 4 → IntegerALU.Bus) (cycle : Fin 4) :
    ParsedIntegerInput.readWithForwarding files
      (fun unit slotCycle =>
        if unit = .matrixRead then .known (outputs slotCycle) else old unit slotCycle)
      cycle (.forward .mreadf false) = .ok (outputs cycle) := by
  simp [ParsedIntegerInput.readWithForwarding, ParsedIntegerInput.forwardUnit,
    ParsedIntegerInput.applyRounding]

def writeDirectAccess (files : IntegerRegisterFiles) (access : DirectMemoryAccess)
    (data : WordBus) : IntegerRegisterFiles :=
  writeRegisterBank files access.bank access.width access.address data

theorem writeDirectAccess_lm0_preserved (files : IntegerRegisterFiles)
    (access : DirectMemoryAccess) (data : WordBus)
    (destinationLM1 : access.bank = .lm1) :
    (writeDirectAccess files access data).lm0 = files.lm0 := by
  cases access with
  | mk bank width address =>
      cases bank <;> simp_all [writeDirectAccess, writeRegisterBank]

def writeDirectAccessMasked (files : IntegerRegisterFiles) (access : DirectMemoryAccess)
    (data : WordBus) (selection : PEWordSelection) : IntegerRegisterFiles :=
  writeRegisterBankMasked files access.bank access.width access.address data selection

theorem readRegisterBank_after_write (files : IntegerRegisterFiles)
    (bank : Bank) (width : Width) (address : Fin bank.capacity)
    (data : WordBus) (index : Fin 4) (within : index.val < count bank width) :
    readRegisterBank (writeRegisterBank files bank width address data) bank width address index =
      data index := by
  cases bank <;> exact read_after_write _ _ _ _ _ _ within

theorem readDirectAccessMasked_after_write (files : IntegerRegisterFiles)
    (access : DirectMemoryAccess) (data : WordBus) (selection : PEWordSelection)
    (index : Fin 4) (within : index.val < count access.bank access.width) :
    readDirectAccess (writeDirectAccessMasked files access data selection) access index =
      mergeSelectedWord (readDirectAccess files access index) (data index)
        (selectedWordMask selection.flags selection.longLong index) := by
  cases access with
  | mk bank width address =>
    cases bank with
    | lm0 =>
        simp only [readDirectAccess, readRegisterBank, writeDirectAccessMasked,
          writeRegisterBankMasked]
        rw [readWordsMasked_after_mask .lm0 width files.lm0 address data
          selection.flags selection.longLong index within]
        simp [readWords, within]
    | lm1 =>
        simp only [readDirectAccess, readRegisterBank, writeDirectAccessMasked,
          writeRegisterBankMasked]
        rw [readWordsMasked_after_mask .lm1 width files.lm1 address data
          selection.flags selection.longLong index within]
        simp [readWords, within]
    | grf0 =>
        simp only [readDirectAccess, readRegisterBank, writeDirectAccessMasked,
          writeRegisterBankMasked]
        rw [readWordsMasked_after_mask .grf0 width files.grf0 address data
          selection.flags selection.longLong index within]
        simp [readWords, within]
    | grf1 =>
        simp only [readDirectAccess, readRegisterBank, writeDirectAccessMasked,
          writeRegisterBankMasked]
        rw [readWordsMasked_after_mask .grf1 width files.grf1 address data
          selection.flags selection.longLong index within]
        simp [readWords, within]
    | t =>
        simp only [readDirectAccess, readRegisterBank, writeDirectAccessMasked,
          writeRegisterBankMasked]
        rw [readWordsMasked_after_mask .t width files.t address data
          selection.flags selection.longLong index within]
        simp [readWords, within]


def parsedOutputAfterFlush (selection : Option PEWordSelection)
    (output : IntegerALU.Bus) : IntegerALU.Bus :=
  match selection with
  | none => output
  | some selected => ProofsLean.MNCore.Masks.flushBus
      (if selected.longLong then .double else .long) selected.flags output

def parsedIntegerMaskedRegisterStep (files : IntegerRegisterFiles)
    (accesses : ParsedMaskedIntegerAccesses) (reduced : Bool) :
    ProofsLean.StepResult IntegerRegisterFiles :=
  match ParsedIntegerInput.read files accesses.sourceX with
  | .failure => .failure
  | .unknown => .unknown
  | .ok x =>
    match ParsedIntegerInput.read files accesses.sourceY with
    | .failure => .failure
    | .unknown => .unknown
    | .ok y =>
      match evaluateParsedIntegerAlu accesses.op x y reduced with
      | .ok output =>
          .ok (writeDirectAccessMasked files accesses.destination
            (unpackALUBus (parsedOutputAfterFlush accesses.flushSelection output.value))
            accesses.writeSelection)
      | .failure => .failure
      | .unknown => .unknown

theorem parsedIntegerMaskedRegisterStep_success (files : IntegerRegisterFiles)
    (accesses : ParsedMaskedIntegerAccesses) (reduced : Bool)
    (x y : IntegerALU.Bus) (output : IntegerALU.BusResult)
    (sourceX : ParsedIntegerInput.read files accesses.sourceX = .ok x)
    (sourceY : ParsedIntegerInput.read files accesses.sourceY = .ok y)
    (evaluated : evaluateParsedIntegerAlu accesses.op x y reduced = .ok output) :
    parsedIntegerMaskedRegisterStep files accesses reduced =
      .ok (writeDirectAccessMasked files accesses.destination
        (unpackALUBus (parsedOutputAfterFlush accesses.flushSelection output.value))
        accesses.writeSelection) := by
  simp [parsedIntegerMaskedRegisterStep, sourceX, sourceY, evaluated]

theorem parsedIntegerMaskedRegisterStep_masked_readback
    (files : IntegerRegisterFiles) (accesses : ParsedMaskedIntegerAccesses)
    (reduced : Bool) (x y : IntegerALU.Bus) (output : IntegerALU.BusResult)
    (sourceX : ParsedIntegerInput.read files accesses.sourceX = .ok x)
    (sourceY : ParsedIntegerInput.read files accesses.sourceY = .ok y)
    (evaluated : evaluateParsedIntegerAlu accesses.op x y reduced = .ok output)
    (index : Fin 4) (within : index.val < count accesses.destination.bank
      accesses.destination.width) :
    ∃ nextFiles, parsedIntegerMaskedRegisterStep files accesses reduced = .ok nextFiles ∧
      readDirectAccess nextFiles accesses.destination index =
        mergeSelectedWord (readDirectAccess files accesses.destination index)
          (unpackALUBus
            (parsedOutputAfterFlush accesses.flushSelection output.value) index)
          (selectedWordMask accesses.writeSelection.flags
            accesses.writeSelection.longLong index) := by
  refine ⟨writeDirectAccessMasked files accesses.destination
      (unpackALUBus (parsedOutputAfterFlush accesses.flushSelection output.value))
      accesses.writeSelection, ?_, ?_⟩
  · exact parsedIntegerMaskedRegisterStep_success files accesses reduced x y output
      sourceX sourceY evaluated
  · exact readDirectAccessMasked_after_write files accesses.destination
      (unpackALUBus (parsedOutputAfterFlush accesses.flushSelection output.value))
      accesses.writeSelection index within

def executeParsedMaskedIntegerExpr? (files : IntegerRegisterFiles)
    (expression : ParsedExpr) (directive : ParsedMaskDirective)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    Option (ProofsLean.StepResult IntegerRegisterFiles) :=
  match ParsedExpr.toDirectMaskedIntegerAccesses? expression files.maskRegisters
      directive group l2b l1b mab pe cycle bar0 bar1 tWord with
  | some accesses => some (parsedIntegerMaskedRegisterStep files accesses false)
  | none => none

structure ParsedMaskExecutionControl where
  directive : ParsedMaskDirective
  context : ParsedIntegerContext
  elapsedWords : Nat
  deriving DecidableEq, Repr

inductive ParsedMaskedIssueLine where
  | pe (expressions : List ParsedExpr)
  | nop
  deriving DecidableEq, Repr

abbrev ParsedMaskedSourceStatement :=
  ProofsLean.ControlNormalization.Statement ParsedMaskDirective ParsedMaskedIssueLine

def updateParsedMaskDirective (next : ParsedMaskDirective)
    (current : ParsedMaskExecutionControl) : ParsedMaskExecutionControl :=
  { current with directive := next }

def advanceParsedMaskControl (current : ParsedMaskExecutionControl)
    (_line : ParsedMaskedIssueLine) : ParsedMaskExecutionControl :=
  { current with elapsedWords := current.elapsedWords + 1 }

def parsedAccessAbsoluteCycle (control : ParsedMaskExecutionControl)
    (cycle : Fin 4) : Nat := control.elapsedWords * 4 + cycle.val

def advanceParsedControlThroughSource :
    List ParsedMaskedSourceStatement → ParsedMaskExecutionControl →
      ParsedMaskExecutionControl
  | [], control => control
  | .directive directive :: rest, control =>
      advanceParsedControlThroughSource rest (updateParsedMaskDirective directive control)
  | .issue line :: rest, control =>
      advanceParsedControlThroughSource rest (advanceParsedMaskControl control line)

theorem parsed_source_clock_matches_issue_cost
    (source : List ParsedMaskedSourceStatement) (control : ParsedMaskExecutionControl) :
    (advanceParsedControlThroughSource source control).elapsedWords =
      control.elapsedWords + ProofsLean.ControlNormalization.cost source := by
  induction source generalizing control with
  | nil => rfl
  | cons statement rest ih =>
      cases statement with
      | directive directive =>
          simp [advanceParsedControlThroughSource,
            updateParsedMaskDirective, ProofsLean.ControlNormalization.cost, ih]
      | issue line =>
          simp [advanceParsedControlThroughSource, advanceParsedMaskControl,
            ProofsLean.ControlNormalization.cost, ih]
          omega

theorem parsed_source_access_clock_matches_issue_cost
    (source : List ParsedMaskedSourceStatement) (control : ParsedMaskExecutionControl)
    (cycle : Fin 4) :
    parsedAccessAbsoluteCycle (advanceParsedControlThroughSource source control) cycle =
      parsedAccessAbsoluteCycle control cycle +
        4 * ProofsLean.ControlNormalization.cost source := by
  simp [parsedAccessAbsoluteCycle, parsed_source_clock_matches_issue_cost]
  omega

inductive PEHazardDistance where
  | steps (count : Nat)
  | cycles (count : Nat)
  deriving DecidableEq, Repr

inductive BlockHazardResource where
  | l1bm (index : Fin 8)
  | l2bm (index : Fin 2)
  deriving DecidableEq, Repr

inductive BlockHazardPath where
  | l1ToPe
  | peToL1
  | l2ToL1
  | l1ToL2
  | multicast
  | mv
  deriving DecidableEq, Repr

inductive BlockHazardKind where
  | dataRace
  | portConflict
  deriving DecidableEq, Repr

structure TimedBlockAccess where
  resource : BlockHazardResource
  path : BlockHazardPath
  write : Bool
  address : Option Nat
  length : Nat
  startWord : Nat
  cycle : Fin 4
  deriving DecidableEq, Repr

structure BlockHazardRule where
  kind : BlockHazardKind
  distance : PEHazardDistance
  deriving DecidableEq, Repr

def timedBlockAccessesOverlap (left right : TimedBlockAccess) : Bool :=
  match left.address, right.address with
  | some leftAddress, some rightAddress =>
      leftAddress < rightAddress + right.length &&
        rightAddress < leftAddress + left.length
  | _, _ => true

/-- SDM 3.6.3.1–3.6.3.8 block-memory rules transcribed from
`simulator/core/src/hazard.rs`; same-resource filtering is part of this relation. -/
def blockHazardRule? (earlier later : TimedBlockAccess) : Option BlockHazardRule :=
  if earlier.resource != later.resource || !earlier.write || later.write then none
  else match earlier.path, later.path, earlier.resource with
  | .l1ToL2, .mv, .l2bm _ => some ⟨.dataRace, .steps 2⟩
  | .l1ToL2, .l2ToL1, .l2bm _ => some ⟨.portConflict, .steps 4⟩
  | .l2ToL1, .l1ToL2, .l1bm _ => some ⟨.portConflict, .steps 3⟩
  | .l2ToL1, .multicast, .l1bm _ => some ⟨.portConflict, .steps 3⟩
  | .multicast, .l1ToL2, .l1bm _ => some ⟨.portConflict, .steps 4⟩
  | .multicast, .multicast, .l1bm _ => some ⟨.portConflict, .steps 4⟩
  | .multicast, .l1ToPe, .l1bm _ => some ⟨.dataRace, .cycles 11⟩
  | .l2ToL1, .l1ToPe, .l1bm _ => some ⟨.dataRace, .cycles 7⟩
  | .peToL1, .l1ToL2, .l1bm _ => some ⟨.dataRace, .cycles 11⟩
  | .peToL1, .multicast, .l1bm _ => some ⟨.dataRace, .cycles 11⟩
  | .peToL1, .l1ToPe, .l1bm _ => some ⟨.portConflict, .steps 3⟩
  | _, _, _ => none

/-- Data-race rules require overlapping regions; port conflicts cover the whole
resource regardless of address. -/
def applicableBlockHazardRule? (earlier later : TimedBlockAccess) :
    Option BlockHazardRule := do
  let rule ← blockHazardRule? earlier later
  if rule.kind == .dataRace && !timedBlockAccessesOverlap earlier later then none
  else some rule

def TimedBlockAccess.absoluteCycle (access : TimedBlockAccess) : Nat :=
  access.startWord * 4 + access.cycle.val

structure TimedBlockHazardConstraint where
  earlier : TimedBlockAccess
  later : TimedBlockAccess
  kind : BlockHazardKind
  distance : Nat
  required : Nat
  deriving DecidableEq, Repr

/-- Construct an in-window constraint with the step/cycle units used by the
Rust analyzer. -/
def makeTimedBlockHazardConstraint? (earlier later : TimedBlockAccess) :
    Option TimedBlockHazardConstraint := do
  if !(earlier.startWord < later.startWord) ||
      later.startWord - earlier.startWord > 4 then none else
    let rule ← applicableBlockHazardRule? earlier later
    match rule.distance with
    | .steps count =>
        some ⟨earlier, later, rule.kind,
          (later.startWord - earlier.startWord) * 4, count * 4⟩
    | .cycles count =>
        some ⟨earlier, later, rule.kind,
          later.absoluteCycle - earlier.absoluteCycle, count⟩

/-- A data-race constraint is emitted only for overlapping locations. -/
theorem applicableBlockHazardRule_dataRace_overlaps
    (earlier later : TimedBlockAccess) (rule : BlockHazardRule)
    (applicable : applicableBlockHazardRule? earlier later = some rule)
    (dataRace : rule.kind = .dataRace) :
    timedBlockAccessesOverlap earlier later = true := by
  cases hRule : blockHazardRule? earlier later with
  | none => simp [applicableBlockHazardRule?, hRule] at applicable
  | some found =>
      cases hKind : found.kind with
      | dataRace =>
          cases hOverlap : timedBlockAccessesOverlap earlier later with
          | false => simp [applicableBlockHazardRule?, hRule, hKind, hOverlap] at applicable
          | true =>
              have same : found = rule := by
                simpa [applicableBlockHazardRule?, hRule, hKind, hOverlap] using applicable
              simpa [same] using hOverlap
      | portConflict =>
          simp [applicableBlockHazardRule?, hRule, hKind] at applicable
          have same : found = rule := applicable
          subst rule
          simp [hKind] at dataRace

/-- Port conflicts do not depend on address overlap. -/
theorem applicableBlockHazardRule_portConflict_keeps_disjoint
    (earlier later : TimedBlockAccess) (rule : BlockHazardRule)
    (generated : blockHazardRule? earlier later = some rule)
    (portConflict : rule.kind = .portConflict)
    (disjoint : timedBlockAccessesOverlap earlier later = false) :
    applicableBlockHazardRule? earlier later = some rule := by
  simp [applicableBlockHazardRule?, generated, portConflict, disjoint]

theorem l1ToL2_mv_l2bm_hazard_rule (index : Fin 2) :
    blockHazardRule?
      ⟨.l2bm index, .l1ToL2, true, some 0, 1, 0, 0⟩
      ⟨.l2bm index, .mv, false, some 8, 1, 2, 0⟩ =
      some ⟨.dataRace, .steps 2⟩ := by simp [blockHazardRule?]

theorem l1ToL2_l2ToL1_l2bm_hazard_rule (index : Fin 2) :
    blockHazardRule?
      ⟨.l2bm index, .l1ToL2, true, some 0, 1, 0, 0⟩
      ⟨.l2bm index, .l2ToL1, false, some 8, 1, 4, 0⟩ =
      some ⟨.portConflict, .steps 4⟩ := by simp [blockHazardRule?]

theorem l2ToL1_l1ToL2_l1bm_hazard_rule (index : Fin 8) :
    blockHazardRule?
      ⟨.l1bm index, .l2ToL1, true, some 0, 1, 0, 0⟩
      ⟨.l1bm index, .l1ToL2, false, some 8, 1, 3, 0⟩ =
      some ⟨.portConflict, .steps 3⟩ := by simp [blockHazardRule?]

theorem l2ToL1_multicast_l1bm_hazard_rule (index : Fin 8) :
    blockHazardRule?
      ⟨.l1bm index, .l2ToL1, true, some 0, 1, 0, 0⟩
      ⟨.l1bm index, .multicast, false, some 8, 1, 3, 0⟩ =
      some ⟨.portConflict, .steps 3⟩ := by simp [blockHazardRule?]

theorem multicast_l1ToL2_l1bm_hazard_rule (index : Fin 8) :
    blockHazardRule?
      ⟨.l1bm index, .multicast, true, some 0, 1, 0, 0⟩
      ⟨.l1bm index, .l1ToL2, false, some 8, 1, 4, 0⟩ =
      some ⟨.portConflict, .steps 4⟩ := by simp [blockHazardRule?]

theorem multicast_multicast_l1bm_hazard_rule (index : Fin 8) :
    blockHazardRule?
      ⟨.l1bm index, .multicast, true, some 0, 1, 0, 0⟩
      ⟨.l1bm index, .multicast, false, some 8, 1, 4, 0⟩ =
      some ⟨.portConflict, .steps 4⟩ := by simp [blockHazardRule?]

theorem multicast_l1ToPe_l1bm_hazard_rule (index : Fin 8) :
    blockHazardRule?
      ⟨.l1bm index, .multicast, true, some 0, 1, 0, 0⟩
      ⟨.l1bm index, .l1ToPe, false, some 8, 1, 11, 0⟩ =
      some ⟨.dataRace, .cycles 11⟩ := by simp [blockHazardRule?]

theorem l2ToL1_l1ToPe_l1bm_hazard_rule (index : Fin 8) :
    blockHazardRule?
      ⟨.l1bm index, .l2ToL1, true, some 0, 1, 0, 0⟩
      ⟨.l1bm index, .l1ToPe, false, some 8, 1, 7, 0⟩ =
      some ⟨.dataRace, .cycles 7⟩ := by simp [blockHazardRule?]

theorem peToL1_l1ToL2_l1bm_hazard_rule (index : Fin 8) :
    blockHazardRule?
      ⟨.l1bm index, .peToL1, true, some 0, 1, 0, 0⟩
      ⟨.l1bm index, .l1ToL2, false, some 8, 1, 11, 0⟩ =
      some ⟨.dataRace, .cycles 11⟩ := by simp [blockHazardRule?]

theorem peToL1_multicast_l1bm_hazard_rule (index : Fin 8) :
    blockHazardRule?
      ⟨.l1bm index, .peToL1, true, some 0, 1, 0, 0⟩
      ⟨.l1bm index, .multicast, false, some 8, 1, 11, 0⟩ =
      some ⟨.dataRace, .cycles 11⟩ := by simp [blockHazardRule?]

theorem peToL1_l1ToPe_l1bm_hazard_rule (index : Fin 8) :
    blockHazardRule?
      ⟨.l1bm index, .peToL1, true, some 0, 1, 0, 0⟩
      ⟨.l1bm index, .l1ToPe, false, some 8, 1, 3, 0⟩ =
      some ⟨.portConflict, .steps 3⟩ := by simp [blockHazardRule?]

structure TimedPEAccess where
  access : DirectMemoryAccess
  write : Bool
  startWord : Nat
  cycle : Fin 4
  deriving DecidableEq, Repr

def TimedPEAccess.absoluteCycle (event : TimedPEAccess) : Nat :=
  event.startWord * 4 + event.cycle.val

def TimedPEAccess.ofControl (control : ParsedMaskExecutionControl)
    (access : DirectMemoryAccess) (write : Bool) (cycle : Fin 4) : TimedPEAccess :=
  ⟨access, write, control.elapsedWords, cycle⟩

def TimedPEAccess.rangeStart (event : TimedPEAccess) : Nat :=
  if event.access.bank = .t then event.cycle.val else event.access.address.val

def TimedPEAccess.rangeLength (event : TimedPEAccess) : Nat :=
  if event.access.bank = .t then 1 else event.access.width.words

def TimedPEAccess.rangesOverlap (left right : TimedPEAccess) : Bool :=
  left.access.bank == right.access.bank &&
    left.rangeStart < right.rangeStart + right.rangeLength &&
    right.rangeStart < left.rangeStart + left.rangeLength

def peHazardRequirement? (earlier later : TimedPEAccess) : Option PEHazardDistance :=
  if !earlier.write || later.write then none
  else match earlier.access.bank, later.access.bank with
    | .lm0, .lm0 | .lm1, .lm1 => some (.steps 3)
    | .grf0, .grf0 | .grf1, .grf1 | .t, .t =>
        if earlier.rangesOverlap later then some (.cycles 7) else none
    | _, _ => none

def peHazardSatisfied (earlier later : TimedPEAccess) : Prop :=
  earlier.startWord < later.startWord ∧
    match peHazardRequirement? earlier later with
    | none => True
    | some (.steps count) =>
        count * 4 ≤ (later.startWord - earlier.startWord) * 4
    | some (.cycles count) =>
        count ≤ later.absoluteCycle - earlier.absoluteCycle

def parsedHazardCycles : List (Fin 4) := [0, 1, 2, 3]

def parsedHazardPatternEnables (mask : Option ParsedMask) (cycle : Fin 4) : Bool :=
  match mask with
  | some (.pattern _ bits) => bits.getLsbD (3 - cycle.val)
  | _ => true

def tIndirectHazardAccess (cycle : Fin 4) : DirectMemoryAccess :=
  ⟨.t, .word, ⟨cycle.val, by have h := cycle.isLt; simp [Bank.capacity]; omega⟩⟩

/-- PE hazard tracking needs the address and bank, but operand value modifiers
do not change either. Strip those modifiers before resolving the access so a
valid signed/extended/rounded memory operand does not make hazard extraction
partial. Preserve the per-line write mask because it selects written cycles. -/
def ParsedOperand.forHazardAddress : ParsedOperand → ParsedOperand
  | .mem access _ _ _ mask => .mem access false false false mask
  | operand => operand

theorem ParsedOperand.forHazardAddress_mem (access : Access)
    (negated extended rounded : Bool) (mask : Option ParsedMask) :
    ParsedOperand.forHazardAddress (.mem access negated extended rounded mask) =
      .mem access false false false mask := rfl

/-- Once operand modifiers are removed, every direct memory mode admitted by
the address-mode guard has a concrete effective address for each cycle. -/
theorem ParsedOperand.toHazardDirectAccess_isSome_of_valid
    (access : Access) (mask : Option ParsedMask) (pe cycle : Fin 4)
    (bar0 bar1 : BitVec 12) (tWord : BitVec 32)
    (valid : ParsedOperand.directMemoryAddressModeValid
      (.mem access false false false mask) = true) :
    (ParsedOperand.toDirectMemoryAccessMode?
      (ParsedOperand.forHazardAddress (.mem access false false false mask)) true
      pe cycle bar0 bar1 tWord).isSome = true := by
  cases bank : access.bank <;>
    cases width : parsedWidth? access.region.width <;>
      simp_all [ParsedOperand.directMemoryAddressModeValid, bank, width,
        issueBankToRegisterBank, ParsedOperand.toDirectMemoryAccessMode?,
        ParsedOperand.forHazardAddress, parsedWidth?]

def ParsedOperand.integerInputLoweringValid : ParsedOperand → Prop
  | .mem access .. => ParsedOperand.directMemoryAddressModeValid
      (.mem access false false false none) = true
  | .fixed .. | .forward .. => True
  | _ => False

theorem ParsedOperand.toParsedIntegerInput_isSome_of_lowering_valid
    (operand : ParsedOperand) (precision : IntegerALU.Precision)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32)
    (valid : ParsedOperand.integerInputLoweringValid operand) :
    (toParsedIntegerInput? operand precision group l2b l1b mab pe cycle
      bar0 bar1 tWord).isSome = true := by
  cases operand with
  | fixed kind => simp [toParsedIntegerInput?]
  | forward kind neg ext rounded => simp [toParsedIntegerInput?]
  | mem access neg ext rounded mask =>
      simp only [ParsedOperand.integerInputLoweringValid] at valid
      have direct := ParsedOperand.toHazardDirectAccess_isSome_of_valid access none pe cycle
        bar0 bar1 tWord valid
      have directRead : (ParsedOperand.toDirectMemoryAccess?
          (.mem access false false false none) pe cycle bar0 bar1 tWord).isSome = true := by
        simpa [toDirectMemoryAccess?, toDirectMemoryAccessMode?, forHazardAddress] using direct
      simp only [toParsedIntegerInput?]
      simpa using directRead
  | bar lm1 width mask => exact False.elim valid
  | omr entry mask => exact False.elim valid
  | matrix y width row => exact False.elim valid
  | nowrite => exact False.elim valid
  | l1bm width address => exact False.elim valid
  | l2bm address l2b => exact False.elim valid
  | dar address => exact False.elim valid

theorem ParsedOperand.toDirectMemoryDestination_isSome_of_valid
    (access : ProofsLean.MNCore.Issue.Access) (mask : Option ParsedMask)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32)
    (valid : ParsedOperand.directMemoryAddressModeValid
      (.mem access false false false mask) = true) :
    (ParsedOperand.toDirectMemoryDestination?
      (.mem access false false false mask) pe cycle bar0 bar1 tWord).isSome = true := by
  have direct := ParsedOperand.toHazardDirectAccess_isSome_of_valid access mask pe cycle
    bar0 bar1 tWord valid
  simpa [ParsedOperand.toDirectMemoryDestination?, ParsedOperand.forHazardAddress] using direct

theorem ParsedOperand.resolveMemoryWriteSelection_mem_isSome
    (parsedAccess : ProofsLean.MNCore.Issue.Access) (access : DirectMemoryAccess)
    (mask : Option ParsedMask)
    (registers : ProofsLean.MNCore.Masks.RegisterFile) (cycle : Fin 4)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool) :
    (resolveMemoryWriteSelection? (.mem parsedAccess false false false mask) access.bank
      registers cycle directive hasSingleLineMask).isSome = true := by
  cases mask with
  | none => cases hasSingleLineMask <;> simp [resolveMemoryWriteSelection?]
  | some mask =>
      obtain ⟨selection, resolved⟩ :=
        resolveParsedMaskSelection?_always_resolves mask registers cycle
      simp [resolveMemoryWriteSelection?, resolved]

/-- Unary integer ALU lowering succeeds when its sole source and direct
memory destination satisfy the address and operand lowering guards. -/
theorem ParsedExpr.toDirectMaskedIntegerAccessesInLine_isSome_of_unary_lowering_valid
    (registers : ProofsLean.MNCore.Masks.RegisterFile)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32)
    (name : ParsedAluName) (parsedPrecision : ParsedPrecision)
    (unsigned : Bool) (arg : Option (Fin 256)) (precision : IntegerALU.Precision)
    (aluOp : IntegerALU.Op) (source : ParsedOperand)
    (access : ProofsLean.MNCore.Issue.Access) (mask : Option ParsedMask)
    (flush : Option ParsedMask) (text : String)
    (request : (ParsedOp.alu name (some parsedPrecision) unsigned arg).executionRequest =
      .ok (.integer precision aluOp))
    (inputCount : ParsedAluName.integerInputCount name = 1)
    (sourceValid : ParsedOperand.integerInputLoweringValid source)
    (destinationValid : ParsedOperand.directMemoryAddressModeValid
      (.mem access false false false mask) = true) :
    (ParsedExpr.toDirectMaskedIntegerAccessesInLine?
      ⟨.alu name (some parsedPrecision) unsigned arg, [source],
        [.mem access false false false mask], flush, text⟩ registers directive
      hasSingleLineMask group l2b l1b mab pe cycle bar0 bar1 tWord).isSome = true := by
  have sourceLowered := ParsedOperand.toParsedIntegerInput_isSome_of_lowering_valid
    source parsedPrecision.laneWidth group l2b l1b mab pe cycle bar0 bar1 tWord sourceValid
  obtain ⟨sourceAccess, sourceResolved⟩ := Option.isSome_iff_exists.mp sourceLowered
  have destinationLowered := ParsedOperand.toDirectMemoryDestination_isSome_of_valid
    access mask pe cycle bar0 bar1 tWord destinationValid
  obtain ⟨destinationAccess, destinationResolved⟩ :=
    Option.isSome_iff_exists.mp destinationLowered
  have writeSelection := ParsedOperand.resolveMemoryWriteSelection_mem_isSome
    access destinationAccess mask registers cycle directive hasSingleLineMask
  obtain ⟨writeSelectionValue, writeResolved⟩ :=
    Option.isSome_iff_exists.mp writeSelection
  obtain ⟨flushSelection, flushResolved⟩ :=
    resolveFlushSelection?_always_resolves flush registers cycle
  simp only [ParsedExpr.toDirectMaskedIntegerAccessesInLine?, inputCount,
    sourceResolved, destinationResolved, writeResolved, flushResolved]
  split <;> simp_all

/-- Binary integer ALU lowering succeeds when both sources and the direct
memory destination satisfy their address and operand lowering guards. -/
theorem ParsedExpr.toDirectMaskedIntegerAccessesInLine_isSome_of_binary_lowering_valid
    (registers : ProofsLean.MNCore.Masks.RegisterFile)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32)
    (name : ParsedAluName) (parsedPrecision : ParsedPrecision)
    (unsigned : Bool) (arg : Option (Fin 256)) (precision : IntegerALU.Precision)
    (aluOp : IntegerALU.Op) (sourceX sourceY : ParsedOperand)
    (access : ProofsLean.MNCore.Issue.Access) (mask : Option ParsedMask)
    (flush : Option ParsedMask) (text : String)
    (request : (ParsedOp.alu name (some parsedPrecision) unsigned arg).executionRequest =
      .ok (.integer precision aluOp))
    (inputCount : ParsedAluName.integerInputCount name = 2)
    (sourceXValid : ParsedOperand.integerInputLoweringValid sourceX)
    (sourceYValid : ParsedOperand.integerInputLoweringValid sourceY)
    (destinationValid : ParsedOperand.directMemoryAddressModeValid
      (.mem access false false false mask) = true) :
    (ParsedExpr.toDirectMaskedIntegerAccessesInLine?
      ⟨.alu name (some parsedPrecision) unsigned arg, [sourceX, sourceY],
        [.mem access false false false mask], flush, text⟩ registers directive
      hasSingleLineMask group l2b l1b mab pe cycle bar0 bar1 tWord).isSome = true := by
  have sourceXLowered := ParsedOperand.toParsedIntegerInput_isSome_of_lowering_valid
    sourceX parsedPrecision.laneWidth group l2b l1b mab pe cycle bar0 bar1 tWord sourceXValid
  obtain ⟨sourceXAccess, sourceXResolved⟩ :=
    Option.isSome_iff_exists.mp sourceXLowered
  have sourceYLowered := ParsedOperand.toParsedIntegerInput_isSome_of_lowering_valid
    sourceY parsedPrecision.laneWidth group l2b l1b mab pe cycle bar0 bar1 tWord sourceYValid
  obtain ⟨sourceYAccess, sourceYResolved⟩ :=
    Option.isSome_iff_exists.mp sourceYLowered
  have destinationLowered := ParsedOperand.toDirectMemoryDestination_isSome_of_valid
    access mask pe cycle bar0 bar1 tWord destinationValid
  obtain ⟨destinationAccess, destinationResolved⟩ :=
    Option.isSome_iff_exists.mp destinationLowered
  have writeSelection := ParsedOperand.resolveMemoryWriteSelection_mem_isSome
    access destinationAccess mask registers cycle directive hasSingleLineMask
  obtain ⟨writeSelectionValue, writeResolved⟩ :=
    Option.isSome_iff_exists.mp writeSelection
  obtain ⟨flushSelection, flushResolved⟩ :=
    resolveFlushSelection?_always_resolves flush registers cycle
  simp only [ParsedExpr.toDirectMaskedIntegerAccessesInLine?, inputCount,
    sourceXResolved, sourceYResolved, destinationResolved, writeResolved, flushResolved]
  split <;> simp_all

theorem list_mapM_isSome_of_forall {α β : Type}
    (items : List α) (resolve : α → Option β)
    (each : ∀ item, item ∈ items → (resolve item).isSome = true) :
    (items.mapM resolve).isSome = true := by
  induction items with
  | nil => simp
  | cons item rest ih =>
      have itemSome := each item (by simp)
      have restSome : ∀ value, value ∈ rest → (resolve value).isSome = true := by
        intro value member
        exact each value (by simp [member])
      cases resolved : resolve item with
      | none => simp [resolved] at itemSome
      | some value =>
          have restResolved := ih restSome
          cases mapped : List.mapM resolve rest with
          | none => simp [List.mapM_cons, resolved, mapped] at restResolved
          | some values => simp [List.mapM_cons, resolved, mapped]

theorem ParsedOperand.parsedHazardCycles_resolve_of_valid
    (access : Access) (mask : Option ParsedMask) (context : ParsedIntegerContext)
    (valid : ParsedOperand.directMemoryAddressModeValid
      (.mem access false false false mask) = true) :
    (parsedHazardCycles.mapM fun cycle =>
      ParsedOperand.toDirectMemoryAccessMode?
        (ParsedOperand.forHazardAddress (.mem access false false false mask)) true
        context.pe cycle context.bar0 context.bar1 context.tWord).isSome = true := by
  apply list_mapM_isSome_of_forall
  intro cycle member
  exact ParsedOperand.toHazardDirectAccess_isSome_of_valid access mask context.pe cycle
    context.bar0 context.bar1 context.tWord valid

def ParsedOperand.toTimedPEHazardEvents? (operand : ParsedOperand) (write : Bool)
    (control : ParsedMaskExecutionControl) : Option (List TimedPEAccess) :=
  match operand with
  | .mem access _ _ _ ownMask =>
      match issueBankToRegisterBank access.bank with
      | none => some []
      | some _ => do
          let resolved ← parsedHazardCycles.mapM fun cycle =>
            ParsedOperand.toDirectMemoryAccessMode?
              (ParsedOperand.forHazardAddress operand) true
              control.context.pe cycle control.context.bar0 control.context.bar1
              control.context.tWord
          pure <| (parsedHazardCycles.zip resolved).flatMap fun (cycle, direct) =>
            if write && !parsedHazardPatternEnables ownMask cycle then []
            else
              let primary := [TimedPEAccess.ofControl control direct write cycle]
              let indirect := if !write && access.region.tIndirect then
                [TimedPEAccess.ofControl control (tIndirectHazardAccess cycle) false cycle]
                else []
              primary ++ indirect
  | _ => some []

theorem ParsedOperand.toTimedPEHazardEvents?_isSome_of_valid
    (operand : ParsedOperand) (write : Bool) (control : ParsedMaskExecutionControl)
    (valid : ParsedOperand.directMemoryAddressModeValid operand = true) :
    (ParsedOperand.toTimedPEHazardEvents? operand write control).isSome = true := by
  cases operand with
  | mem access negated extended rounded mask =>
      have valid' : ParsedOperand.directMemoryAddressModeValid
          (.mem access false false false mask) = true := by
        simpa [ParsedOperand.directMemoryAddressModeValid] using valid
      cases hbank : issueBankToRegisterBank access.bank with
      | none => simp [ParsedOperand.toTimedPEHazardEvents?, hbank]
      | some bank =>
          have hmap := ParsedOperand.parsedHazardCycles_resolve_of_valid access mask
            control.context valid'
          have hmap' : (parsedHazardCycles.mapM fun cycle =>
              ParsedOperand.toDirectMemoryAccessMode?
                (ParsedOperand.forHazardAddress (.mem access negated extended rounded mask)) true
                control.context.pe cycle control.context.bar0 control.context.bar1
                control.context.tWord).isSome = true := by
            simpa [ParsedOperand.forHazardAddress] using hmap
          unfold ParsedOperand.toTimedPEHazardEvents?
          dsimp only
          cases resolved : parsedHazardCycles.mapM (fun cycle =>
              ParsedOperand.toDirectMemoryAccessMode?
                (ParsedOperand.forHazardAddress (.mem access negated extended rounded mask)) true
                control.context.pe cycle control.context.bar0 control.context.bar1
                control.context.tWord) with
          | none => simp [resolved] at hmap'
          | some accesses => simp [hbank, resolved]
  | bar lm1 width mask => simp [ParsedOperand.directMemoryAddressModeValid,
      ParsedOperand.toTimedPEHazardEvents?]
  | forward kind neg ext rnd => simp [ParsedOperand.directMemoryAddressModeValid,
      ParsedOperand.toTimedPEHazardEvents?]
  | fixed kind => simp [ParsedOperand.directMemoryAddressModeValid,
      ParsedOperand.toTimedPEHazardEvents?]
  | omr entry mask => simp [ParsedOperand.directMemoryAddressModeValid,
      ParsedOperand.toTimedPEHazardEvents?]
  | matrix y width row => simp [ParsedOperand.directMemoryAddressModeValid,
      ParsedOperand.toTimedPEHazardEvents?]
  | nowrite => simp [ParsedOperand.directMemoryAddressModeValid,
      ParsedOperand.toTimedPEHazardEvents?]
  | l1bm width address => simp [ParsedOperand.directMemoryAddressModeValid,
      ParsedOperand.toTimedPEHazardEvents?]
  | l2bm address l2b => simp [ParsedOperand.directMemoryAddressModeValid,
      ParsedOperand.toTimedPEHazardEvents?]
  | dar address => simp [ParsedOperand.directMemoryAddressModeValid,
      ParsedOperand.toTimedPEHazardEvents?]

/-- The static PE hazard analyzer ignores the multiline mask directive; only a
single-line mask attached to the memory operand affects written cycles. -/
theorem ParsedOperand.toTimedPEHazardEvents?_directive_irrelevant
    (operand : ParsedOperand) (write : Bool) (control : ParsedMaskExecutionControl)
    (directive : ParsedMaskDirective) :
    ParsedOperand.toTimedPEHazardEvents? operand write
        { control with directive := directive } =
      ParsedOperand.toTimedPEHazardEvents? operand write control := by
  cases operand <;> rfl

def ParsedExpr.toTimedPEHazardEvents? (expression : ParsedExpr)
    (control : ParsedMaskExecutionControl) : Option (List TimedPEAccess) := do
  let reads ← expression.sources.mapM fun operand =>
    ParsedOperand.toTimedPEHazardEvents? operand false control
  let writes ← expression.destinations.mapM fun operand =>
    ParsedOperand.toTimedPEHazardEvents? operand true control
  pure (reads.flatten ++ writes.flatten)

theorem ParsedExpr.toTimedPEHazardEvents?_isSome_of_valid
    (expression : ParsedExpr) (control : ParsedMaskExecutionControl)
    (valid : (expression.sources ++ expression.destinations).all
      ParsedOperand.directMemoryAddressModeValid = true) :
    (ParsedExpr.toTimedPEHazardEvents? expression control).isSome = true := by
  have sourceValid : ∀ operand, operand ∈ expression.sources →
      ParsedOperand.directMemoryAddressModeValid operand = true := by
    intro operand member
    have inAll : operand ∈ expression.sources ++ expression.destinations := by
      simp [member]
    exact (List.all_eq_true.mp valid) operand inAll
  have destinationValid : ∀ operand, operand ∈ expression.destinations →
      ParsedOperand.directMemoryAddressModeValid operand = true := by
    intro operand member
    have inAll : operand ∈ expression.sources ++ expression.destinations := by
      simp [member]
    exact (List.all_eq_true.mp valid) operand inAll
  have readsSome := list_mapM_isSome_of_forall expression.sources
    (fun operand => ParsedOperand.toTimedPEHazardEvents? operand false control)
    (fun operand member => ParsedOperand.toTimedPEHazardEvents?_isSome_of_valid
      operand false control (sourceValid operand member))
  have writesSome := list_mapM_isSome_of_forall expression.destinations
    (fun operand => ParsedOperand.toTimedPEHazardEvents? operand true control)
    (fun operand member => ParsedOperand.toTimedPEHazardEvents?_isSome_of_valid
      operand true control (destinationValid operand member))
  cases reads : expression.sources.mapM
      (fun operand => ParsedOperand.toTimedPEHazardEvents? operand false control) with
  | none => simp [reads] at readsSome
  | some readEvents =>
      cases writes : expression.destinations.mapM
          (fun operand => ParsedOperand.toTimedPEHazardEvents? operand true control) with
      | none => simp [writes] at writesSome
      | some writeEvents =>
          simp [ParsedExpr.toTimedPEHazardEvents?, reads, writes]

theorem ParsedExpr.toTimedPEHazardEvents?_directive_irrelevant
    (expression : ParsedExpr) (control : ParsedMaskExecutionControl)
    (directive : ParsedMaskDirective) :
    ParsedExpr.toTimedPEHazardEvents? expression
        { control with directive := directive } =
      ParsedExpr.toTimedPEHazardEvents? expression control := by
  simp [ParsedExpr.toTimedPEHazardEvents?,
    ParsedOperand.toTimedPEHazardEvents?_directive_irrelevant]

def ParsedMaskedIssueLine.toTimedPEHazardEvents?
    (line : ParsedMaskedIssueLine) (control : ParsedMaskExecutionControl) :
    Option (List TimedPEAccess) :=
  match line with
  | .nop => some []
  | .pe expressions => do
      let perExpression ← expressions.mapM fun expression =>
        ParsedExpr.toTimedPEHazardEvents? expression control
      pure perExpression.flatten

theorem ParsedMaskedIssueLine.toTimedPEHazardEvents?_isSome_of_valid
    (line : ParsedMaskedIssueLine) (control : ParsedMaskExecutionControl)
    (valid : match line with
      | .nop => True
      | .pe expressions => ∀ expression ∈ expressions,
          (expression.sources ++ expression.destinations).all
            ParsedOperand.directMemoryAddressModeValid = true) :
    (ParsedMaskedIssueLine.toTimedPEHazardEvents? line control).isSome = true := by
  cases line with
  | nop => simp [ParsedMaskedIssueLine.toTimedPEHazardEvents?]
  | pe expressions =>
      have eventsSome := list_mapM_isSome_of_forall expressions
        (fun expression => ParsedExpr.toTimedPEHazardEvents? expression control)
        (fun expression member => ParsedExpr.toTimedPEHazardEvents?_isSome_of_valid
          expression control (valid expression (by simp [member])))
      cases mapped : expressions.mapM
          (fun expression => ParsedExpr.toTimedPEHazardEvents? expression control) with
      | none => simp [mapped] at eventsSome
      | some perExpression => simp [ParsedMaskedIssueLine.toTimedPEHazardEvents?, mapped]

theorem ParsedMaskedIssueLine.toTimedPEHazardEvents?_directive_irrelevant
    (line : ParsedMaskedIssueLine) (control : ParsedMaskExecutionControl)
    (directive : ParsedMaskDirective) :
    ParsedMaskedIssueLine.toTimedPEHazardEvents? line
        { control with directive := directive } =
      ParsedMaskedIssueLine.toTimedPEHazardEvents? line control := by
  cases line with
  | nop => rfl
  | pe expressions =>
      simp [ParsedMaskedIssueLine.toTimedPEHazardEvents?,
        ParsedExpr.toTimedPEHazardEvents?_directive_irrelevant]

theorem parsed_mask_pattern_controls_hazard_write_cycle
    (cycle : Fin 4) (bits : BitVec 4) :
    parsedHazardPatternEnables (some (.pattern false bits)) cycle =
      bits.getLsbD (3 - cycle.val) := rfl

theorem parsed_mask_entry_keeps_all_hazard_write_cycles
    (cycle : Fin 4) (longLong : Bool) (entry : Fin 256) :
    parsedHazardPatternEnables (some (.entry longLong entry)) cycle = true := rfl

theorem t_indirect_hazard_access_uses_cycle_region (cycle : Fin 4) :
    (tIndirectHazardAccess cycle).bank = .t ∧
      TimedPEAccess.rangeStart
        (TimedPEAccess.ofControl
          ⟨{}, ⟨0, cycle, 0, 0, 0, 0, 0, 0, 0⟩, 0⟩
          (tIndirectHazardAccess cycle) false cycle) = cycle.val := by
  constructor
  · rfl
  · simp [TimedPEAccess.rangeStart, TimedPEAccess.ofControl, tIndirectHazardAccess]

structure PEHazardConstraint where
  earlier : TimedPEAccess
  later : TimedPEAccess
  distance : Nat
  required : Nat
  deriving DecidableEq, Repr

def PEHazardConstraint.violated (constraint : PEHazardConstraint) : Bool :=
  constraint.distance < constraint.required

def violatingPEHazardConstraints (constraints : List PEHazardConstraint) :
    List PEHazardConstraint :=
  constraints.filter PEHazardConstraint.violated

theorem pe_hazard_violation_filter_exact
    (constraints : List PEHazardConstraint) (constraint : PEHazardConstraint) :
    constraint ∈ violatingPEHazardConstraints constraints ↔
      constraint ∈ constraints ∧ constraint.distance < constraint.required := by
  simp [violatingPEHazardConstraints, PEHazardConstraint.violated]

/-- An empty violation report certifies every emitted distance constraint. -/
theorem pe_hazard_no_violations_satisfies_constraints
    (constraints : List PEHazardConstraint)
    (noViolations : violatingPEHazardConstraints constraints = []) :
    ∀ constraint ∈ constraints, constraint.required ≤ constraint.distance := by
  intro constraint member
  have notViolated : constraint.violated = false := by
    cases value : constraint.violated with
    | false => rfl
    | true =>
        have present : constraint ∈ violatingPEHazardConstraints constraints := by
          simp [violatingPEHazardConstraints, member, value]
        rw [noViolations] at present
        simp at present
  simp [PEHazardConstraint.violated] at notViolated
  omega

def makePEHazardConstraint? (earlier later : TimedPEAccess) :
    Option PEHazardConstraint :=
  if earlier.startWord < later.startWord then
    match peHazardRequirement? earlier later with
    | none => none
    | some (.steps count) =>
        some ⟨earlier, later, (later.startWord - earlier.startWord) * 4, count * 4⟩
    | some (.cycles count) =>
        some ⟨earlier, later,
          later.absoluteCycle - earlier.absoluteCycle, count⟩
  else none

def peHazardConstraintsBetween (earlier later : List TimedPEAccess) :
    List PEHazardConstraint :=
  earlier.flatMap fun write =>
    later.filterMap fun access =>
      match makePEHazardConstraint? write access with
      | some constraint =>
          if access.startWord - write.startWord ≤ 4 then some constraint else none
      | none => none

theorem pe_hazard_constraints_between_complete
    (earlier later : List TimedPEAccess) (constraint : PEHazardConstraint) :
    constraint ∈ peHazardConstraintsBetween earlier later ↔
      ∃ write, write ∈ earlier ∧ ∃ access, access ∈ later ∧
        (match makePEHazardConstraint? write access with
         | some candidate =>
             if access.startWord - write.startWord ≤ 4 then some candidate else none
         | none => none) = some constraint := by
  simp [peHazardConstraintsBetween, List.mem_flatMap, List.mem_filterMap]

def collectPEHazardConstraintsAux (earlier : List TimedPEAccess)
    (remaining : List (List TimedPEAccess)) : List PEHazardConstraint :=
  match remaining with
  | [] => []
  | current :: rest =>
      peHazardConstraintsBetween earlier current ++
        collectPEHazardConstraintsAux (earlier ++ current) rest

def collectPEHazardConstraints (eventsByIssue : List (List TimedPEAccess)) :
    List PEHazardConstraint :=
  collectPEHazardConstraintsAux [] eventsByIssue

/-- Provenance that a constraint was emitted while comparing a prior issue
window with a later issue's events. -/
inductive PEHazardConstraintEmitted : List TimedPEAccess →
    List (List TimedPEAccess) → PEHazardConstraint → Prop where
  | current {earlier current rest constraint} :
      constraint ∈ peHazardConstraintsBetween earlier current →
      PEHazardConstraintEmitted earlier (current :: rest) constraint
  | later {earlier current rest constraint} :
      PEHazardConstraintEmitted (earlier ++ current) rest constraint →
      PEHazardConstraintEmitted earlier (current :: rest) constraint

theorem collectPEHazardConstraintsAux_mem_iff_emitted
    (earlier : List TimedPEAccess) (remaining : List (List TimedPEAccess))
    (constraint : PEHazardConstraint) :
    constraint ∈ collectPEHazardConstraintsAux earlier remaining ↔
      PEHazardConstraintEmitted earlier remaining constraint := by
  induction remaining generalizing earlier with
  | nil =>
      constructor
      · simp [collectPEHazardConstraintsAux]
      · intro emitted
        cases emitted
  | cons current rest ih =>
      simp only [collectPEHazardConstraintsAux, List.mem_append]
      constructor
      · intro member
        rcases member with currentMember | laterMember
        · exact .current currentMember
        · exact .later ((ih (earlier ++ current)).mp laterMember)
      · intro emitted
        cases emitted with
        | current currentMember => exact Or.inl currentMember
        | later laterEmitted => exact Or.inr ((ih (earlier ++ current)).mpr laterEmitted)

/-- Every collected constraint has an issue-group pair that emitted it. -/
theorem collectPEHazardConstraintsAux_mem_has_emitting_groups
    (earlier : List TimedPEAccess) (remaining : List (List TimedPEAccess))
    (constraint : PEHazardConstraint)
    (member : constraint ∈ collectPEHazardConstraintsAux earlier remaining) :
    ∃ prior current, constraint ∈ peHazardConstraintsBetween prior current := by
  induction remaining generalizing earlier with
  | nil => simp [collectPEHazardConstraintsAux] at member
  | cons current rest ih =>
      simp only [collectPEHazardConstraintsAux, List.mem_append] at member
      rcases member with currentMember | laterMember
      · exact ⟨earlier, current, currentMember⟩
      · exact ih (earlier ++ current) laterMember

/-- A collected constraint records concrete write and read events from the
issue groups compared by the hazard collector. -/
theorem collectPEHazardConstraintsAux_mem_has_event_pair
    (earlier : List TimedPEAccess) (remaining : List (List TimedPEAccess))
    (constraint : PEHazardConstraint)
    (member : constraint ∈ collectPEHazardConstraintsAux earlier remaining) :
    ∃ (prior current : List TimedPEAccess) (write access : TimedPEAccess),
      write ∈ prior ∧ access ∈ current ∧
      makePEHazardConstraint? write access = some constraint ∧
      access.startWord - write.startWord ≤ 4 := by
  obtain ⟨prior, current, betweenMember⟩ :=
    collectPEHazardConstraintsAux_mem_has_emitting_groups
      earlier remaining constraint member
  obtain ⟨write, writeMember, access, accessMember, generated⟩ :=
    (pe_hazard_constraints_between_complete prior current constraint).mp betweenMember
  cases made : makePEHazardConstraint? write access with
  | none => simp [made] at generated
  | some candidate =>
      simp only [made] at generated
      split at generated
      · rename_i withinWindow
        cases generated
        exact ⟨prior, current, write, access, writeMember, accessMember,
          made, withinWindow⟩
      · simp at generated

def parsedSourcePEHazardEvents? (source : List ParsedMaskedSourceStatement)
    (control : ParsedMaskExecutionControl) : Option (List (List TimedPEAccess)) :=
  let compiled := ProofsLean.ControlNormalization.compileAdvancing
    updateParsedMaskDirective advanceParsedMaskControl source control
  compiled.mapM fun instruction =>
    instruction.2.toTimedPEHazardEvents? instruction.1

def parsedSourcePEHazardConstraints? (source : List ParsedMaskedSourceStatement)
    (control : ParsedMaskExecutionControl) : Option (List PEHazardConstraint) :=
  (parsedSourcePEHazardEvents? source control).map collectPEHazardConstraints

def parsedSourcePEHazardViolations? (source : List ParsedMaskedSourceStatement)
    (control : ParsedMaskExecutionControl) : Option (List PEHazardConstraint) :=
  (parsedSourcePEHazardConstraints? source control).map violatingPEHazardConstraints

theorem pe_hazard_constraint_uses_rule_distance
    (earlier later : TimedPEAccess) (constraint : PEHazardConstraint)
    (made : makePEHazardConstraint? earlier later = some constraint) :
    earlier.startWord < later.startWord ∧
      ∃ ruleDistance, peHazardRequirement? earlier later = some ruleDistance ∧
        constraint.earlier = earlier ∧ constraint.later = later ∧
      (match ruleDistance with
       | .steps count => constraint.distance =
            (later.startWord - earlier.startWord) * 4 ∧ constraint.required = count * 4
       | .cycles count => constraint.distance =
            later.absoluteCycle - earlier.absoluteCycle ∧ constraint.required = count) := by
  by_cases htime : earlier.startWord < later.startWord
  · cases hreq : peHazardRequirement? earlier later with
    | none => simp [makePEHazardConstraint?, htime, hreq] at made
    | some ruleDistance =>
        cases ruleDistance with
        | steps count =>
            simp [makePEHazardConstraint?, htime, hreq] at made
            cases made
            exact ⟨htime, .steps count, rfl, rfl, rfl, by simp⟩
        | cycles count =>
            simp [makePEHazardConstraint?, htime, hreq] at made
            cases made
            exact ⟨htime, .cycles count, rfl, rfl, rfl, by simp⟩
  · simp [makePEHazardConstraint?, htime] at made

theorem pe_hazard_constraint_violation_matches_pair_safety
    (earlier later : TimedPEAccess) (constraint : PEHazardConstraint)
    (made : makePEHazardConstraint? earlier later = some constraint) :
    constraint.violated = true ↔ ¬ peHazardSatisfied earlier later := by
  have info := pe_hazard_constraint_uses_rule_distance earlier later constraint made
  rcases info with ⟨timeOrder, ruleDistance, requirement, sourceEq, targetEq, distanceFields⟩
  cases ruleDistance with
  | steps count =>
      rcases distanceFields with ⟨hdistance, hrequired⟩
      simp [PEHazardConstraint.violated, peHazardSatisfied, requirement,
        hdistance, hrequired, timeOrder]

  | cycles count =>
      rcases distanceFields with ⟨hdistance, hrequired⟩
      simp [PEHazardConstraint.violated, peHazardSatisfied, requirement,
        hdistance, hrequired, timeOrder]

/-- Passing the list-level check implies each modeled write/read pair meets its
rule-specific distance whenever that pair emitted a constraint. -/
theorem pe_hazard_checked_constraint_matches_pair_safety
    (constraints : List PEHazardConstraint) (earlier later : TimedPEAccess)
    (constraint : PEHazardConstraint)
    (member : constraint ∈ constraints)
    (made : makePEHazardConstraint? earlier later = some constraint)
    (noViolations : violatingPEHazardConstraints constraints = []) :
    peHazardSatisfied earlier later := by
  have safeDistance := pe_hazard_no_violations_satisfies_constraints
    constraints noViolations constraint member
  have pairRelation := pe_hazard_constraint_violation_matches_pair_safety
    earlier later constraint made
  by_cases safe : peHazardSatisfied earlier later
  · exact safe
  · have violated := pairRelation.mpr safe
    simp [PEHazardConstraint.violated] at safeDistance violated
    omega

/-- A source-level empty hazard report certifies that each reported constraint
comes from concrete events in two issue groups and that the corresponding
write/read pair satisfies the modeled distance rule. -/
theorem parsedSourcePEHazardViolations_empty_certifies_pairs
    (source : List ParsedMaskedSourceStatement) (control : ParsedMaskExecutionControl)
    (events : List (List TimedPEAccess))
    (eventsGenerated : parsedSourcePEHazardEvents? source control = some events)
    (noViolations : parsedSourcePEHazardViolations? source control = some [])
    (constraint : PEHazardConstraint)
    (member : constraint ∈ collectPEHazardConstraints events) :
    ∃ (prior current : List TimedPEAccess) (write access : TimedPEAccess),
      write ∈ prior ∧ access ∈ current ∧
      makePEHazardConstraint? write access = some constraint ∧
      access.startWord - write.startWord ≤ 4 ∧
      peHazardSatisfied write access := by
  have noGeneratedViolations :
      violatingPEHazardConstraints (collectPEHazardConstraints events) = [] := by
    simpa [parsedSourcePEHazardViolations?, parsedSourcePEHazardConstraints?,
      eventsGenerated] using noViolations
  obtain ⟨prior, current, write, access, writeMember, accessMember, made, withinWindow⟩ :=
    collectPEHazardConstraintsAux_mem_has_event_pair [] events constraint member
  exact ⟨prior, current, write, access, writeMember, accessMember, made, withinWindow,
    pe_hazard_checked_constraint_matches_pair_safety
      (collectPEHazardConstraints events) write access constraint member made
      noGeneratedViolations⟩

theorem lm_pe_hazard_requires_three_issue_words
    (earlier later : TimedPEAccess)
    (write : earlier.write = true) (read : later.write = false)
    (sameBank : earlier.access.bank = later.access.bank)
    (lm : earlier.access.bank = .lm0 ∨ earlier.access.bank = .lm1) :
    peHazardRequirement? earlier later = some (.steps 3) := by
  cases hEarlier : earlier.access.bank <;>
    cases hLater : later.access.bank <;>
    simp_all [peHazardRequirement?]

theorem grf_t_pe_hazard_requires_seven_cycles
    (earlier later : TimedPEAccess)
    (write : earlier.write = true) (read : later.write = false)
    (sameBank : earlier.access.bank = later.access.bank)
    (grfT : earlier.access.bank = .grf0 ∨ earlier.access.bank = .grf1 ∨
      earlier.access.bank = .t)
    (overlap : earlier.rangesOverlap later = true) :
    peHazardRequirement? earlier later = some (.cycles 7) := by
  cases hEarlier : earlier.access.bank <;>
    cases hLater : later.access.bank <;>
    simp_all [peHazardRequirement?]

theorem lm_pe_hazard_satisfied_after_three_words
    (earlier later : TimedPEAccess)
    (sameBank : earlier.access.bank = later.access.bank)
    (lm : earlier.access.bank = .lm0 ∨ earlier.access.bank = .lm1)
    (accessed : earlier.write = true ∧ later.write = false)
    (distance : earlier.startWord + 3 ≤ later.startWord) :
    peHazardSatisfied earlier later := by
  constructor
  · omega
  rw [lm_pe_hazard_requires_three_issue_words earlier later accessed.1 accessed.2
    sameBank lm]
  omega

theorem grf_t_pe_hazard_satisfied_after_seven_cycles
    (earlier later : TimedPEAccess)
    (sameBank : earlier.access.bank = later.access.bank)
    (grfT : earlier.access.bank = .grf0 ∨ earlier.access.bank = .grf1 ∨
      earlier.access.bank = .t)
    (accessed : earlier.write = true ∧ later.write = false)
    (overlap : earlier.rangesOverlap later = true)
    (distance : earlier.absoluteCycle + 7 ≤ later.absoluteCycle) :
    peHazardSatisfied earlier later := by
  have earlierCycleBound := earlier.cycle.isLt
  have laterCycleBound := later.cycle.isLt
  simp only [peHazardSatisfied]
  unfold TimedPEAccess.absoluteCycle at distance ⊢
  constructor
  · omega
  rw [grf_t_pe_hazard_requires_seven_cycles earlier later accessed.1 accessed.2
    sameBank grfT overlap]
  omega

theorem parsed_issue_advances_elapsed_word
    (control : ParsedMaskExecutionControl) (line : ParsedMaskedIssueLine) :
    (advanceParsedMaskControl control line).elapsedWords = control.elapsedWords + 1 := rfl

theorem parsed_issue_advances_absolute_cycle
    (control : ParsedMaskExecutionControl) (line : ParsedMaskedIssueLine)
    (cycle : Fin 4) :
    parsedAccessAbsoluteCycle (advanceParsedMaskControl control line) cycle =
      parsedAccessAbsoluteCycle control cycle + 4 := by
  simp [advanceParsedMaskControl, parsedAccessAbsoluteCycle]
  omega

theorem mask_directive_replaces_selection_preserves_context
    (next : ParsedMaskDirective) (current : ParsedMaskExecutionControl) :
    (updateParsedMaskDirective next current).directive = next ∧
      (updateParsedMaskDirective next current).context = current.context ∧
      (updateParsedMaskDirective next current).elapsedWords = current.elapsedWords := by
  constructor
  · rfl
  constructor <;> rfl

structure PreparedParsedMaskedWrite where
  destination : Option DirectMemoryAccess
  maskUpdate : Option (Fin 15 × Fin 4 × BitVec 4)
  data : WordBus
  selection : PEWordSelection

/-- Apply one already-computed integer ALU bus to each remaining destination,
changing only its destination and write selection. -/
def replicatePreparedIntegerResult (accesses : List ParsedMaskedIntegerAccesses)
    (result : PreparedParsedMaskedWrite) : List PreparedParsedMaskedWrite :=
  accesses.map fun access =>
    { result with destination := some access.destination, selection := access.writeSelection }

theorem replicatePreparedIntegerResult_preserves_data
    (accesses : List ParsedMaskedIntegerAccesses) (result : PreparedParsedMaskedWrite) :
    ∀ write, write ∈ replicatePreparedIntegerResult accesses result →
      write.data = result.data := by
  induction accesses with
  | nil => simp [replicatePreparedIntegerResult]
  | cons access rest ih => simp [replicatePreparedIntegerResult, ih]

def prepareParsedMaskedWrite (files : IntegerRegisterFiles)
    (accesses : ParsedMaskedIntegerAccesses) (reduced : Bool) :
    ProofsLean.StepResult PreparedParsedMaskedWrite :=
  match ParsedIntegerInput.read files accesses.sourceX with
  | .failure => .failure
  | .unknown => .unknown
  | .ok x =>
    match ParsedIntegerInput.read files accesses.sourceY with
    | .failure => .failure
    | .unknown => .unknown
    | .ok y =>
      match evaluateParsedIntegerAlu accesses.op x y reduced with
      | .ok output =>
          let bus := parsedOutputAfterFlush accesses.flushSelection output.value
          .ok ⟨some accesses.destination, none, unpackALUBus bus, accesses.writeSelection⟩
      | .failure => .failure
      | .unknown => .unknown

theorem prepareParsedMaskedWrite_never_unknown_of_reads
    (files : IntegerRegisterFiles) (accesses : ParsedMaskedIntegerAccesses)
    (reduced : Bool)
    (readXKnown : ParsedIntegerInput.read files accesses.sourceX ≠ .unknown)
    (readYKnown : ParsedIntegerInput.read files accesses.sourceY ≠ .unknown) :
    prepareParsedMaskedWrite files accesses reduced ≠ .unknown := by
  obtain ⟨request, hasRequest⟩ := accesses.hasRequest
  unfold prepareParsedMaskedWrite
  cases readX : ParsedIntegerInput.read files accesses.sourceX with
  | failure => simp [readX]
  | unknown => exact (readXKnown readX).elim
  | ok x =>
      cases readY : ParsedIntegerInput.read files accesses.sourceY with
      | failure => simp [readX, readY]
      | unknown => exact (readYKnown readY).elim
      | ok y => simp [readX, readY, evaluateParsedIntegerAlu, hasRequest]


def prepareParsedMaskedWriteWithForwarding (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots) (cycle : Fin 4)
    (accesses : ParsedMaskedIntegerAccesses) (reduced : Bool) :
    ProofsLean.StepResult PreparedParsedMaskedWrite :=
  match ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX with
  | .failure => .failure
  | .unknown => .unknown
  | .ok x =>
    match ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY with
    | .failure => .failure
    | .unknown => .unknown
    | .ok y =>
      match evaluateParsedIntegerAlu accesses.op x y reduced with
      | .ok output =>
          let bus := parsedOutputAfterFlush accesses.flushSelection output.value
          .ok ⟨some accesses.destination, none, unpackALUBus bus, accesses.writeSelection⟩
      | .failure => .failure
      | .unknown => .unknown

theorem prepareParsedMaskedWriteWithForwarding_never_unknown_of_reads
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (accesses : ParsedMaskedIntegerAccesses) (reduced : Bool)
    (readXKnown : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX ≠
      .unknown)
    (readYKnown : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY ≠
      .unknown) :
    prepareParsedMaskedWriteWithForwarding files slots cycle accesses reduced ≠ .unknown := by
  obtain ⟨request, hasRequest⟩ := accesses.hasRequest
  unfold prepareParsedMaskedWriteWithForwarding
  cases readX : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX with
  | failure => simp [readX]
  | unknown => exact (readXKnown readX).elim
  | ok x =>
      cases readY : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY with
      | failure => simp [readX, readY]
      | unknown => exact (readYKnown readY).elim
      | ok y => simp [readX, readY, evaluateParsedIntegerAlu, hasRequest]

def prepareParsedConstantTarget (files : IntegerRegisterFiles) (cycle : Fin 4)
    (target : ParsedConstantDestination) : ProofsLean.StepResult PreparedParsedMaskedWrite :=
  match target with
  | .memory accesses => prepareParsedMaskedWrite files accesses false
  | .maskRegister entry =>
      .ok ⟨none, some (entry, cycle, 0), (fun _ => 0), ⟨BitVec.allOnes 4, true⟩⟩
  | .noWrite => .ok ⟨none, none, (fun _ => 0), ⟨BitVec.allOnes 4, true⟩⟩

theorem prepareParsedConstantTarget_never_unknown_of_reads
    (files : IntegerRegisterFiles) (cycle : Fin 4) (target : ParsedConstantDestination)
    (known : ∀ accesses, target = .memory accesses →
      ParsedIntegerInput.read files accesses.sourceX ≠ .unknown ∧
      ParsedIntegerInput.read files accesses.sourceY ≠ .unknown) :
    prepareParsedConstantTarget files cycle target ≠ .unknown := by
  cases target with
  | memory accesses =>
      exact prepareParsedMaskedWrite_never_unknown_of_reads files accesses false
        (known accesses rfl).1 (known accesses rfl).2
  | maskRegister entry => simp [prepareParsedConstantTarget]
  | noWrite => simp [prepareParsedConstantTarget]

def evaluateParsedIntegerMaskSources (files : IntegerRegisterFiles) (op : ParsedOp)
    (sourceX sourceY : DirectMemoryAccess) (sourceXRounded sourceYRounded reduced : Bool) :
    ProofsLean.StepResult IntegerALU.BusResult :=
  evaluateParsedIntegerAlu op
    (ParsedIntegerInput.applyRounding sourceXRounded (pack (readDirectAccess files sourceX)))
    (ParsedIntegerInput.applyRounding sourceYRounded (pack (readDirectAccess files sourceY))) reduced

def evaluateParsedIntegerMaskAccesses (files : IntegerRegisterFiles)
    (accesses : ParsedIntegerMaskAccesses) (reduced : Bool) :
    ProofsLean.StepResult IntegerALU.BusResult :=
  evaluateParsedIntegerMaskSources files accesses.op accesses.sourceX accesses.sourceY
    accesses.sourceXRounded accesses.sourceYRounded reduced

/-- Prepare an integer ALU write to OMR while retaining both architectural
outputs: raw ALU flags update the mask register, and the flush-adjusted bus is
available to the ordinary ALU forwarding update. -/
def prepareParsedIntegerMaskALUWriteWithForwarding (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots) (cycle : Fin 4)
    (accesses : ParsedIntegerMaskAccesses) (flushSelection : Option PEWordSelection)
    (reduced : Bool) : ProofsLean.StepResult PreparedParsedMaskedWrite :=
  let sourceX : ParsedIntegerInput := .memory accesses.sourceX accesses.sourceXRounded
  let sourceY : ParsedIntegerInput := .memory accesses.sourceY accesses.sourceYRounded
  match ParsedIntegerInput.readWithForwarding files slots cycle sourceX with
  | .failure => .failure
  | .unknown => .unknown
  | .ok x =>
    match ParsedIntegerInput.readWithForwarding files slots cycle sourceY with
    | .failure => .failure
    | .unknown => .unknown
    | .ok y =>
      match evaluateParsedIntegerAlu accesses.op x y reduced with
      | .failure => .failure
      | .unknown => .unknown
      | .ok output =>
          let bus := parsedOutputAfterFlush flushSelection output.value
          let flags := BitVec.ofBoolListLE
            [output.flags 0, output.flags 1, output.flags 2, output.flags 3]
          .ok ⟨none, some (accesses.destination, cycle, flags),
            unpackALUBus bus, ⟨accesses.selection, true⟩⟩

def prepareParsedIntegerMaskInputALUWriteWithForwarding (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots) (cycle : Fin 4)
    (accesses : ParsedIntegerMaskInputAccesses) (flushSelection : Option PEWordSelection)
    (reduced : Bool) : ProofsLean.StepResult PreparedParsedMaskedWrite :=
  match ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX with
  | .failure => .failure
  | .unknown => .unknown
  | .ok x =>
      match ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY with
      | .failure => .failure
      | .unknown => .unknown
      | .ok y =>
          match evaluateParsedIntegerAlu accesses.op x y reduced with
          | .failure => .failure
          | .unknown => .unknown
          | .ok output =>
              let bus := parsedOutputAfterFlush flushSelection output.value
              let flags := BitVec.ofBoolListLE
                [output.flags 0, output.flags 1, output.flags 2, output.flags 3]
              .ok ⟨none, some (accesses.destination, cycle, flags),
                unpackALUBus bus, ⟨accesses.selection, true⟩⟩

theorem prepareParsedIntegerMaskInputALUWriteWithForwarding_never_unknown_of_reads
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (accesses : ParsedIntegerMaskInputAccesses)
    (flushSelection : Option PEWordSelection) (reduced : Bool)
    (readXKnown : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX ≠
      .unknown)
    (readYKnown : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY ≠
      .unknown) :
    prepareParsedIntegerMaskInputALUWriteWithForwarding files slots cycle accesses
      flushSelection reduced ≠ .unknown := by
  obtain ⟨precision, aluOp, hasRequest⟩ := accesses.hasIntegerRequest
  unfold prepareParsedIntegerMaskInputALUWriteWithForwarding
  cases readX : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX with
  | failure => simp [readX]
  | unknown => exact (readXKnown readX).elim
  | ok x =>
      cases readY : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY with
      | failure => simp [readX, readY]
      | unknown => exact (readYKnown readY).elim
      | ok y =>
          have execution := integer_request_is_execution_request accesses.op precision aluOp hasRequest
          simp [readX, readY, evaluateParsedIntegerAlu, execution,
            evaluateParsedExecutionRequest]

def prepareParsedIntegerMaskMemoryThenInputALUWritesWithForwarding
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (accesses : ParsedIntegerMaskMemoryThenInputAccesses)
    (flushSelection : Option PEWordSelection) (reduced : Bool) :
    ProofsLean.StepResult (List PreparedParsedMaskedWrite × PreparedParsedMaskedWrite) :=
  match ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX with
  | .failure => .failure
  | .unknown => .unknown
  | .ok x =>
      match ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY with
      | .failure => .failure
      | .unknown => .unknown
      | .ok y =>
          match evaluateParsedIntegerAlu accesses.op x y reduced with
          | .failure => .failure
          | .unknown => .unknown
          | .ok output =>
              let bus := unpackALUBus (parsedOutputAfterFlush flushSelection output.value)
              let flags := BitVec.ofBoolListLE
                [output.flags 0, output.flags 1, output.flags 2, output.flags 3]
              let memoryWrite : PreparedParsedMaskedWrite :=
                ⟨some accesses.memory, none, bus, accesses.memorySelection⟩
              let omrWrite : PreparedParsedMaskedWrite :=
                ⟨none, some (accesses.destination, cycle, flags), bus,
                  ⟨accesses.omrSelection, true⟩⟩
              .ok ([memoryWrite], omrWrite)

def prepareParsedIntegerMaskInputThenMemoryALUWritesWithForwarding
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (accesses : ParsedIntegerMaskInputThenMemoryAccesses)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (flushSelection : Option PEWordSelection) (reduced : Bool) :
    ProofsLean.StepResult (List PreparedParsedMaskedWrite × PreparedParsedMaskedWrite) :=
  match ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX with
  | .failure => .failure
  | .unknown => .unknown
  | .ok x =>
      match ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY with
      | .failure => .failure
      | .unknown => .unknown
      | .ok y =>
          match evaluateParsedIntegerAlu accesses.op x y reduced with
          | .failure => .failure
          | .unknown => .unknown
          | .ok output =>
              let bus := unpackALUBus (parsedOutputAfterFlush flushSelection output.value)
              let flags := BitVec.ofBoolListLE
                [output.flags 0, output.flags 1, output.flags 2, output.flags 3]
              let omrWrite : PreparedParsedMaskedWrite :=
                ⟨none, some (accesses.destination, cycle, flags), bus,
                  ⟨accesses.omrSelection, true⟩⟩
              let nextMaskRegisters := ProofsLean.MNCore.Masks.writeRegister
                files.maskRegisters accesses.destination cycle flags accesses.omrSelection
              match ParsedOperand.resolveMemoryWriteSelection? accesses.memoryOperand
                  accesses.memory.bank nextMaskRegisters cycle directive hasSingleLineMask with
              | none => .failure
              | some memorySelection =>
                  let memoryWrite : PreparedParsedMaskedWrite :=
                    ⟨some accesses.memory, none, bus, memorySelection⟩
                  .ok ([omrWrite, memoryWrite], omrWrite)

theorem prepareParsedIntegerMaskInputThenMemoryALUWritesWithForwarding_never_unknown_of_reads
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (accesses : ParsedIntegerMaskInputThenMemoryAccesses)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (flushSelection : Option PEWordSelection) (reduced : Bool)
    (readXKnown : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX ≠
      .unknown)
    (readYKnown : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY ≠
      .unknown) :
    prepareParsedIntegerMaskInputThenMemoryALUWritesWithForwarding files slots cycle accesses
      directive hasSingleLineMask flushSelection reduced ≠ .unknown := by
  obtain ⟨precision, aluOp, hasRequest⟩ := accesses.hasIntegerRequest
  unfold prepareParsedIntegerMaskInputThenMemoryALUWritesWithForwarding
  cases readX : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX with
  | failure => simp [readX]
  | unknown => exact (readXKnown readX).elim
  | ok x =>
      cases readY : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY with
      | failure => simp [readX, readY]
      | unknown => exact (readYKnown readY).elim
      | ok y =>
          have execution := integer_request_is_execution_request accesses.op precision aluOp
            hasRequest
          simp only [readX, readY, evaluateParsedIntegerAlu, execution,
            evaluateParsedExecutionRequest]
          cases selection : ParsedOperand.resolveMemoryWriteSelection?
              accesses.memoryOperand accesses.memory.bank
              (ProofsLean.MNCore.Masks.writeRegister files.maskRegisters
                accesses.destination cycle
                (BitVec.ofBoolListLE
                  [(IntegerALU.evaluateBus precision aluOp x y reduced).flags 0,
                    (IntegerALU.evaluateBus precision aluOp x y reduced).flags 1,
                    (IntegerALU.evaluateBus precision aluOp x y reduced).flags 2,
                    (IntegerALU.evaluateBus precision aluOp x y reduced).flags 3])
                accesses.omrSelection)
              cycle directive hasSingleLineMask with
          | none => simp [selection]
          | some memorySelection => simp [selection]

theorem prepareParsedIntegerMaskMemoryThenInputALUWritesWithForwarding_never_unknown_of_reads
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (accesses : ParsedIntegerMaskMemoryThenInputAccesses)
    (flushSelection : Option PEWordSelection) (reduced : Bool)
    (readXKnown : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX ≠
      .unknown)
    (readYKnown : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY ≠
      .unknown) :
    prepareParsedIntegerMaskMemoryThenInputALUWritesWithForwarding files slots cycle accesses
      flushSelection reduced ≠ .unknown := by
  obtain ⟨precision, aluOp, hasRequest⟩ := accesses.hasIntegerRequest
  unfold prepareParsedIntegerMaskMemoryThenInputALUWritesWithForwarding
  cases readX : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX with
  | failure => simp [readX]
  | unknown => exact (readXKnown readX).elim
  | ok x =>
      cases readY : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY with
      | failure => simp [readX, readY]
      | unknown => exact (readYKnown readY).elim
      | ok y =>
          have execution := integer_request_is_execution_request accesses.op precision aluOp
            hasRequest
          simp [readX, readY, evaluateParsedIntegerAlu, execution,
            evaluateParsedExecutionRequest]

theorem prepareParsedIntegerMaskALUWriteWithForwarding_outputs
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (accesses : ParsedIntegerMaskAccesses)
    (flushSelection : Option PEWordSelection) (reduced : Bool)
    (x y : IntegerALU.Bus) (output : IntegerALU.BusResult)
    (readX : ParsedIntegerInput.readWithForwarding files slots cycle
      (.memory accesses.sourceX accesses.sourceXRounded) = .ok x)
    (readY : ParsedIntegerInput.readWithForwarding files slots cycle
      (.memory accesses.sourceY accesses.sourceYRounded) = .ok y)
    (evaluated : evaluateParsedIntegerAlu accesses.op x y reduced = .ok output) :
    prepareParsedIntegerMaskALUWriteWithForwarding files slots cycle accesses
      flushSelection reduced =
        .ok ⟨none,
          some (accesses.destination, cycle,
            BitVec.ofBoolListLE [output.flags 0, output.flags 1, output.flags 2, output.flags 3]),
          unpackALUBus (parsedOutputAfterFlush flushSelection output.value),
          ⟨accesses.selection, true⟩⟩ := by
  simp [prepareParsedIntegerMaskALUWriteWithForwarding, readX, readY, evaluated]

theorem prepareParsedIntegerMaskALUWriteWithForwarding_never_unknown_of_reads
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (accesses : ParsedIntegerMaskAccesses)
    (flushSelection : Option PEWordSelection) (reduced : Bool)
    (readXKnown : ParsedIntegerInput.readWithForwarding files slots cycle
      (.memory accesses.sourceX accesses.sourceXRounded) ≠ .unknown)
    (readYKnown : ParsedIntegerInput.readWithForwarding files slots cycle
      (.memory accesses.sourceY accesses.sourceYRounded) ≠ .unknown) :
    prepareParsedIntegerMaskALUWriteWithForwarding files slots cycle accesses
      flushSelection reduced ≠ .unknown := by
  obtain ⟨precision, aluOp, hasRequest⟩ := accesses.hasIntegerRequest
  unfold prepareParsedIntegerMaskALUWriteWithForwarding
  cases readX : ParsedIntegerInput.readWithForwarding files slots cycle
      (.memory accesses.sourceX accesses.sourceXRounded) with
  | failure => simp [readX]
  | unknown => exact (readXKnown readX).elim
  | ok x =>
      cases readY : ParsedIntegerInput.readWithForwarding files slots cycle
          (.memory accesses.sourceY accesses.sourceYRounded) with
      | failure => simp [readX, readY]
      | unknown => exact (readYKnown readY).elim
      | ok y =>
          have execution := integer_request_is_execution_request
            accesses.op precision aluOp hasRequest
          simp [readX, readY, evaluateParsedIntegerAlu, execution,
            evaluateParsedExecutionRequest]

def prepareParsedIntegerNoWriteALUWithForwarding (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots) (cycle : Fin 4)
    (accesses : ParsedIntegerNoWriteAccesses) (reduced : Bool) :
    ProofsLean.StepResult PreparedParsedMaskedWrite :=
  match ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX with
  | .failure => .failure
  | .unknown => .unknown
  | .ok x =>
      match ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY with
      | .failure => .failure
      | .unknown => .unknown
      | .ok y =>
          match evaluateParsedIntegerAlu accesses.op x y reduced with
          | .failure => .failure
          | .unknown => .unknown
          | .ok output =>
              let bus := parsedOutputAfterFlush accesses.flushSelection output.value
              .ok ⟨none, none, unpackALUBus bus, ⟨BitVec.allOnes 4, true⟩⟩

theorem prepareParsedIntegerNoWriteALUWithForwarding_outputs
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (accesses : ParsedIntegerNoWriteAccesses) (reduced : Bool)
    (x y : IntegerALU.Bus) (output : IntegerALU.BusResult)
    (readX : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX = .ok x)
    (readY : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY = .ok y)
    (evaluated : evaluateParsedIntegerAlu accesses.op x y reduced = .ok output) :
    prepareParsedIntegerNoWriteALUWithForwarding files slots cycle accesses reduced =
      .ok ⟨none, none,
        unpackALUBus (parsedOutputAfterFlush accesses.flushSelection output.value),
        ⟨BitVec.allOnes 4, true⟩⟩ := by
  simp [prepareParsedIntegerNoWriteALUWithForwarding, readX, readY, evaluated]

theorem prepareParsedIntegerNoWriteALUWithForwarding_never_unknown_of_reads
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (accesses : ParsedIntegerNoWriteAccesses) (reduced : Bool)
    (readXKnown : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX ≠
      .unknown)
    (readYKnown : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY ≠
      .unknown) :
    prepareParsedIntegerNoWriteALUWithForwarding files slots cycle accesses reduced ≠ .unknown := by
  obtain ⟨request, hasRequest⟩ := accesses.hasRequest
  unfold prepareParsedIntegerNoWriteALUWithForwarding
  cases readX : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX with
  | failure => simp [readX]
  | unknown => exact (readXKnown readX).elim
  | ok x =>
      cases readY : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY with
      | failure => simp [readX, readY]
      | unknown => exact (readYKnown readY).elim
      | ok y => simp [readX, readY, evaluateParsedIntegerAlu, hasRequest]

def prepareParsedIntegerBarALUWithForwarding (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots) (cycle : Fin 4)
    (accesses : ParsedIntegerBarAccesses) (reduced : Bool) :
    ProofsLean.StepResult PreparedParsedMaskedWrite :=
  match ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX with
  | .failure => .failure
  | .unknown => .unknown
  | .ok x =>
      match ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY with
      | .failure => .failure
      | .unknown => .unknown
      | .ok y =>
          match evaluateParsedIntegerAlu accesses.op x y reduced with
          | .failure => .failure
          | .unknown => .unknown
          | .ok output =>
              let bus := parsedOutputAfterFlush accesses.flushSelection output.value
              .ok ⟨none, none, unpackALUBus bus, accesses.writeSelection⟩

theorem prepareParsedIntegerBarALUWithForwarding_never_unknown_of_reads
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (accesses : ParsedIntegerBarAccesses) (reduced : Bool)
    (readXKnown : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX ≠
      .unknown)
    (readYKnown : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY ≠
      .unknown) :
    prepareParsedIntegerBarALUWithForwarding files slots cycle accesses reduced ≠ .unknown := by
  obtain ⟨request, hasRequest⟩ := accesses.hasRequest
  unfold prepareParsedIntegerBarALUWithForwarding
  cases readX : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX with
  | failure => simp [readX]
  | unknown => exact (readXKnown readX).elim
  | ok x =>
      cases readY : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY with
      | failure => simp [readX, readY]
      | unknown => exact (readYKnown readY).elim
      | ok y => simp [readX, readY, evaluateParsedIntegerAlu, hasRequest]

def prepareParsedIntegerMaskWrite (files : IntegerRegisterFiles) (cycle : Fin 4)
    (accesses : ParsedIntegerMaskAccesses) (reduced : Bool) :
    ProofsLean.StepResult PreparedParsedMaskedWrite :=
  match evaluateParsedIntegerMaskAccesses files accesses reduced with
  | .failure => .failure
  | .unknown => .unknown
  | .ok output =>
      .ok ⟨none,
        some (accesses.destination, cycle,
          BitVec.ofBoolListLE [output.flags 0, output.flags 1, output.flags 2, output.flags 3]),
        (fun _ => 0), ⟨accesses.selection, true⟩⟩

def prepareParsedMaskedConstantWrites (files : IntegerRegisterFiles) (cycle : Fin 4)
    (targets : List ParsedConstantDestination) :
    ProofsLean.StepResult (List PreparedParsedMaskedWrite) :=
  match targets with
  | [] => .ok []
  | target :: rest =>
      match prepareParsedConstantTarget files cycle target with
      | .failure => .failure
      | .unknown => .unknown
      | .ok write =>
          match prepareParsedMaskedConstantWrites files cycle rest with
          | .ok writes => .ok (write :: writes)
          | .failure => .failure
          | .unknown => .unknown

theorem prepareParsedMaskedConstantWrites_never_unknown_of_reads
    (files : IntegerRegisterFiles) (cycle : Fin 4)
    (targets : List ParsedConstantDestination)
    (known : ∀ target, target ∈ targets → ∀ accesses, target = .memory accesses →
      ParsedIntegerInput.read files accesses.sourceX ≠ .unknown ∧
      ParsedIntegerInput.read files accesses.sourceY ≠ .unknown) :
    prepareParsedMaskedConstantWrites files cycle targets ≠ .unknown := by
  induction targets with
  | nil => simp [prepareParsedMaskedConstantWrites]
  | cons target rest ih =>
      have headKnown : prepareParsedConstantTarget files cycle target ≠ .unknown :=
        prepareParsedConstantTarget_never_unknown_of_reads files cycle target
          (fun accesses isMemory => known target (by simp) accesses isMemory)
      have tailKnown : ∀ item, item ∈ rest → ∀ accesses, item = .memory accesses →
          ParsedIntegerInput.read files accesses.sourceX ≠ .unknown ∧
          ParsedIntegerInput.read files accesses.sourceY ≠ .unknown := by
        intro item member accesses isMemory
        exact known item (List.mem_cons_of_mem _ member) accesses isMemory
      cases head : prepareParsedConstantTarget files cycle target with
      | failure => simp [prepareParsedMaskedConstantWrites, head]
      | unknown => exact (headKnown head).elim
      | ok write =>
          cases tail : prepareParsedMaskedConstantWrites files cycle rest with
          | failure => simp [prepareParsedMaskedConstantWrites, head, tail]
          | unknown => exact (ih tailKnown tail).elim
          | ok writes => simp [prepareParsedMaskedConstantWrites, head, tail]

theorem prepareParsedMaskedConstantWrites_preserves_order
    (files : IntegerRegisterFiles) (cycle : Fin 4)
    (target : ParsedConstantDestination) (rest : List ParsedConstantDestination)
    (write : PreparedParsedMaskedWrite) (writes : List PreparedParsedMaskedWrite)
    (headReady : prepareParsedConstantTarget files cycle target = .ok write)
    (tailReady : prepareParsedMaskedConstantWrites files cycle rest = .ok writes) :
    prepareParsedMaskedConstantWrites files cycle (target :: rest) = .ok (write :: writes) := by
  simp [prepareParsedMaskedConstantWrites, headReady, tailReady]

def prepareParsedMaskedIntegerWrites (files : IntegerRegisterFiles)
    (accesses : List ParsedMaskedIntegerAccesses) (reduced : Bool) :
    ProofsLean.StepResult (List PreparedParsedMaskedWrite) :=
  match accesses with
  | [] => .ok []
  | access :: rest =>
      match prepareParsedMaskedWrite files access reduced with
      | .failure => .failure
      | .unknown => .unknown
      | .ok write =>
          match prepareParsedMaskedIntegerWrites files rest reduced with
          | .failure => .failure
          | .unknown => .unknown
          | .ok writes => .ok (write :: writes)

def traverseStepResult {α β : Type} (f : α → ProofsLean.StepResult β) :
    List α → ProofsLean.StepResult (List β)
  | [] => .ok []
  | value :: rest =>
      match f value with
      | .failure => .failure
      | .unknown => .unknown
      | .ok head =>
          match traverseStepResult f rest with
          | .failure => .failure
          | .unknown => .unknown
          | .ok tail => .ok (head :: tail)

theorem prepareParsedMaskedIntegerWrites_preserves_order
    (files : IntegerRegisterFiles) (access : ParsedMaskedIntegerAccesses)
    (rest : List ParsedMaskedIntegerAccesses) (reduced : Bool)
    (write : PreparedParsedMaskedWrite) (writes : List PreparedParsedMaskedWrite)
    (headReady : prepareParsedMaskedWrite files access reduced = .ok write)
    (tailReady : prepareParsedMaskedIntegerWrites files rest reduced = .ok writes) :
    prepareParsedMaskedIntegerWrites files (access :: rest) reduced = .ok (write :: writes) := by
  simp [prepareParsedMaskedIntegerWrites, headReady, tailReady]

theorem prepareParsedMaskedIntegerWrites_is_traverse (files : IntegerRegisterFiles)
    (accesses : List ParsedMaskedIntegerAccesses) (reduced : Bool) :
    prepareParsedMaskedIntegerWrites files accesses reduced =
      traverseStepResult
        (fun access => prepareParsedMaskedWrite files access reduced) accesses := by
  induction accesses with
  | nil => rfl
  | cons access rest ih =>
      cases h : prepareParsedMaskedWrite files access reduced with
      | failure => simp [prepareParsedMaskedIntegerWrites, traverseStepResult, h]
      | unknown => simp [prepareParsedMaskedIntegerWrites, traverseStepResult, h]
      | ok write =>
          cases htail : traverseStepResult
              (fun access => prepareParsedMaskedWrite files access reduced) rest with
          | failure =>
              simp [prepareParsedMaskedIntegerWrites, traverseStepResult, h, htail, ih]
          | unknown =>
              simp [prepareParsedMaskedIntegerWrites, traverseStepResult, h, htail, ih]
          | ok writes =>
              simp [prepareParsedMaskedIntegerWrites, traverseStepResult, h, htail, ih]

def prepareParsedMaskedIntegerWritesWithForwarding (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots) (cycle : Fin 4)
    (accesses : List ParsedMaskedIntegerAccesses) (reduced : Bool) :
    ProofsLean.StepResult (List PreparedParsedMaskedWrite) :=
  match accesses with
  | [] => .ok []
  | access :: rest =>
      match prepareParsedMaskedWriteWithForwarding files slots cycle access reduced with
      | .failure => .failure
      | .unknown => .unknown
      | .ok write =>
          match prepareParsedMaskedIntegerWritesWithForwarding
              files slots cycle rest reduced with
          | .failure => .failure
          | .unknown => .unknown
          | .ok writes => .ok (write :: writes)

theorem prepareParsedMaskedIntegerWritesWithForwarding_preserves_order
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (access : ParsedMaskedIntegerAccesses)
    (rest : List ParsedMaskedIntegerAccesses) (reduced : Bool)
    (write : PreparedParsedMaskedWrite) (writes : List PreparedParsedMaskedWrite)
    (headReady : prepareParsedMaskedWriteWithForwarding files slots cycle access reduced =
      .ok write)
    (tailReady : prepareParsedMaskedIntegerWritesWithForwarding
      files slots cycle rest reduced = .ok writes) :
    prepareParsedMaskedIntegerWritesWithForwarding files slots cycle
      (access :: rest) reduced = .ok (write :: writes) := by
  simp [prepareParsedMaskedIntegerWritesWithForwarding, headReady, tailReady]

theorem prepareParsedMaskedIntegerWritesWithForwarding_is_traverse
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (accesses : List ParsedMaskedIntegerAccesses) (reduced : Bool) :
    prepareParsedMaskedIntegerWritesWithForwarding files slots cycle accesses reduced =
      traverseStepResult (fun access =>
        prepareParsedMaskedWriteWithForwarding files slots cycle access reduced) accesses := by
  induction accesses with
  | nil => rfl
  | cons access rest ih =>
      cases h : prepareParsedMaskedWriteWithForwarding files slots cycle access reduced with
      | failure =>
          simp [prepareParsedMaskedIntegerWritesWithForwarding, traverseStepResult, h]
      | unknown =>
          simp [prepareParsedMaskedIntegerWritesWithForwarding, traverseStepResult, h]
      | ok write =>
          cases htail : traverseStepResult
              (fun access => prepareParsedMaskedWriteWithForwarding files slots cycle access reduced)
              rest with
          | failure =>
              simp [prepareParsedMaskedIntegerWritesWithForwarding,
                traverseStepResult, h, htail, ih]
          | unknown =>
              simp [prepareParsedMaskedIntegerWritesWithForwarding,
                traverseStepResult, h, htail, ih]
          | ok writes =>
              simp [prepareParsedMaskedIntegerWritesWithForwarding,
                traverseStepResult, h, htail, ih]

def parsedIntegerMaskExprAccessesInLine? (expression : ParsedExpr)
    (registers : ProofsLean.MNCore.Masks.RegisterFile)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    Option ParsedIntegerMaskAccesses :=
  match expression.op with
  | .alu name (some _) _ _ =>
      match hRequest : expression.op.integerRequest with
      | .ok (.integer precision aluOp) =>
          match expression.sources, expression.destinations with
          | [source], [destination] =>
              if ParsedAluName.integerInputCount name != 1 then none else
              match ParsedOperand.toIntegerMaskSourceAccess? source pe cycle bar0 bar1 tWord,
                    ParsedOperand.toMaskRegisterEntry? destination,
                    ParsedOperand.resolveOmrWriteSelection? destination registers cycle directive
                      hasSingleLineMask with
              | some (sourceAccess, rounded), some entry, some selection =>
                  some ⟨expression.op, sourceAccess, sourceAccess, rounded, rounded, entry,
                    selection, ⟨precision, aluOp, hRequest⟩⟩
              | _, _, _ => none
          | [sourceX, sourceY], [destination] =>
              if ParsedAluName.integerInputCount name != 2 then none else
              match ParsedOperand.toIntegerMaskSourceAccess? sourceX pe cycle bar0 bar1 tWord,
                    ParsedOperand.toIntegerMaskSourceAccess? sourceY pe cycle bar0 bar1 tWord,
                    ParsedOperand.toMaskRegisterEntry? destination,
                    ParsedOperand.resolveOmrWriteSelection? destination registers cycle directive
                      hasSingleLineMask with
              | some (xAccess, xRounded), some (yAccess, yRounded), some entry, some selection =>
                  some ⟨expression.op, xAccess, yAccess, xRounded, yRounded, entry,
                    selection, ⟨precision, aluOp, hRequest⟩⟩
              | _, _, _, _ => none
          | _, _ => none
      | _ => none
  | _ => none

def parsedIntegerMaskExprAccesses? (expression : ParsedExpr)
    (registers : ProofsLean.MNCore.Masks.RegisterFile)
    (directive : ParsedMaskDirective)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    Option ParsedIntegerMaskAccesses :=
  parsedIntegerMaskExprAccessesInLine? expression registers directive
    (parsedExprHasSingleLineWriteMask expression) pe cycle bar0 bar1 tWord

def parsedIntegerMaskInputExprAccessesInLine? (expression : ParsedExpr)
    (registers : ProofsLean.MNCore.Masks.RegisterFile)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    Option ParsedIntegerMaskInputAccesses :=
  match expression.op with
  | .alu name (some parsedPrecision) _ _ =>
      match hRequest : expression.op.integerRequest with
      | .ok (.integer precision aluOp) =>
          match expression.sources, expression.destinations with
          | [source], [destination] =>
              if ParsedAluName.integerInputCount name != 1 then none else
              match ParsedOperand.toParsedIntegerInput? source parsedPrecision.laneWidth
                  group l2b l1b mab pe cycle bar0 bar1 tWord,
                  ParsedOperand.toMaskRegisterEntry? destination,
                  ParsedOperand.resolveOmrWriteSelection? destination registers cycle directive
                    hasSingleLineMask with
              | some sourceAccess, some entry, some selection =>
                  some ⟨expression.op, sourceAccess, sourceAccess, entry, selection,
                    ⟨precision, aluOp, hRequest⟩⟩
              | _, _, _ => none
          | [sourceX, sourceY], [destination] =>
              if ParsedAluName.integerInputCount name != 2 then none else
              match ParsedOperand.toParsedIntegerInput? sourceX parsedPrecision.laneWidth
                    group l2b l1b mab pe cycle bar0 bar1 tWord,
                    ParsedOperand.toParsedIntegerInput? sourceY parsedPrecision.laneWidth
                    group l2b l1b mab pe cycle bar0 bar1 tWord,
                    ParsedOperand.toMaskRegisterEntry? destination,
                    ParsedOperand.resolveOmrWriteSelection? destination registers cycle directive
                      hasSingleLineMask with
              | some xAccess, some yAccess, some entry, some selection =>
                  some ⟨expression.op, xAccess, yAccess, entry, selection,
                    ⟨precision, aluOp, hRequest⟩⟩
              | _, _, _, _ => none
          | _, _ => none
      | _ => none
  | _ => none

def parsedIntegerMaskMemoryThenInputExprAccessesInLine? (expression : ParsedExpr)
    (registers : ProofsLean.MNCore.Masks.RegisterFile)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    Option ParsedIntegerMaskMemoryThenInputAccesses :=
  match expression.op with
  | .alu name (some parsedPrecision) _ _ =>
      match hRequest : expression.op.integerRequest with
      | .ok (.integer precision aluOp) =>
          match expression.sources, expression.destinations with
          | [source], [memoryDestination, omrDestination] =>
              if ParsedAluName.integerInputCount name != 1 then none else
              match ParsedOperand.toParsedIntegerInput? source parsedPrecision.laneWidth
                  group l2b l1b mab pe cycle bar0 bar1 tWord,
                  ParsedOperand.toDirectMemoryDestination? memoryDestination pe cycle
                    bar0 bar1 tWord,
                  ParsedOperand.toMaskRegisterEntry? omrDestination,
                  ParsedOperand.resolveMemoryWriteSelection? memoryDestination
                    (issueBankToRegisterBank (match memoryDestination with
                      | .mem access .. => access.bank | _ => .lm0) |>.getD .lm0)
                    registers cycle directive hasSingleLineMask,
                  ParsedOperand.resolveOmrWriteSelection? omrDestination registers cycle
                    directive hasSingleLineMask with
              | some sourceAccess, some memory, some entry, some memorySelection,
                  some omrSelection =>
                  some ⟨expression.op, sourceAccess, sourceAccess, memory,
                    memorySelection, entry, omrSelection, ⟨precision, aluOp, hRequest⟩⟩
              | _, _, _, _, _ => none
          | [sourceX, sourceY], [memoryDestination, omrDestination] =>
              if ParsedAluName.integerInputCount name != 2 then none else
              match ParsedOperand.toParsedIntegerInput? sourceX parsedPrecision.laneWidth
                    group l2b l1b mab pe cycle bar0 bar1 tWord,
                    ParsedOperand.toParsedIntegerInput? sourceY parsedPrecision.laneWidth
                    group l2b l1b mab pe cycle bar0 bar1 tWord,
                    ParsedOperand.toDirectMemoryDestination? memoryDestination pe cycle
                      bar0 bar1 tWord,
                    ParsedOperand.toMaskRegisterEntry? omrDestination,
                    ParsedOperand.resolveMemoryWriteSelection? memoryDestination
                      (issueBankToRegisterBank (match memoryDestination with
                        | .mem access .. => access.bank | _ => .lm0) |>.getD .lm0)
                      registers cycle directive hasSingleLineMask,
                    ParsedOperand.resolveOmrWriteSelection? omrDestination registers cycle
                      directive hasSingleLineMask with
              | some xAccess, some yAccess, some memory, some entry,
                  some memorySelection, some omrSelection =>
                  some ⟨expression.op, xAccess, yAccess, memory, memorySelection,
                    entry, omrSelection, ⟨precision, aluOp, hRequest⟩⟩
              | _, _, _, _, _, _ => none
          | _, _ => none
      | _ => none
  | _ => none

def parsedIntegerMaskInputThenMemoryExprAccessesInLine? (expression : ParsedExpr)
    (registers : ProofsLean.MNCore.Masks.RegisterFile)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    Option ParsedIntegerMaskInputThenMemoryAccesses :=
  match expression.op with
  | .alu name (some parsedPrecision) _ _ =>
      match hRequest : expression.op.integerRequest with
      | .ok (.integer precision aluOp) =>
          match expression.sources, expression.destinations with
          | [source], [omrDestination, memoryDestination] =>
              if ParsedAluName.integerInputCount name != 1 then none else
              match ParsedOperand.toParsedIntegerInput? source parsedPrecision.laneWidth
                  group l2b l1b mab pe cycle bar0 bar1 tWord,
                  ParsedOperand.toMaskRegisterEntry? omrDestination,
                  ParsedOperand.resolveOmrWriteSelection? omrDestination registers cycle
                    directive hasSingleLineMask,
                  ParsedOperand.toDirectMemoryDestination? memoryDestination pe cycle
                    bar0 bar1 tWord with
              | some sourceAccess, some entry, some omrSelection, some memory =>
                  some ⟨expression.op, sourceAccess, sourceAccess, entry, omrSelection,
                    memoryDestination, memory, ⟨precision, aluOp, hRequest⟩⟩
              | _, _, _, _ => none
          | [sourceX, sourceY], [omrDestination, memoryDestination] =>
              if ParsedAluName.integerInputCount name != 2 then none else
              match ParsedOperand.toParsedIntegerInput? sourceX parsedPrecision.laneWidth
                    group l2b l1b mab pe cycle bar0 bar1 tWord,
                    ParsedOperand.toParsedIntegerInput? sourceY parsedPrecision.laneWidth
                    group l2b l1b mab pe cycle bar0 bar1 tWord,
                    ParsedOperand.toMaskRegisterEntry? omrDestination,
                    ParsedOperand.resolveOmrWriteSelection? omrDestination registers cycle
                      directive hasSingleLineMask,
                    ParsedOperand.toDirectMemoryDestination? memoryDestination pe cycle
                      bar0 bar1 tWord with
              | some xAccess, some yAccess, some entry, some omrSelection, some memory =>
                  some ⟨expression.op, xAccess, yAccess, entry, omrSelection,
                    memoryDestination, memory, ⟨precision, aluOp, hRequest⟩⟩
              | _, _, _, _, _ => none
          | _, _ => none
      | _ => none
  | _ => none

def parsedIntegerNoWriteExprAccessesInLine? (expression : ParsedExpr)
    (registers : ProofsLean.MNCore.Masks.RegisterFile)
    (pe cycle : Fin 4) (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8)
    (mab : Fin 16) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    Option ParsedIntegerNoWriteAccesses :=
  match expression.op with
  | .alu name (some parsedPrecision) _ _ =>
      match hRequest : expression.op.executionRequest with
      | .ok request =>
          match expression.sources, expression.destinations with
          | [source], [.nowrite] =>
              if ParsedAluName.integerInputCount name != 1 then none else
              match ParsedOperand.toParsedIntegerInput? source parsedPrecision.laneWidth
                  group l2b l1b mab pe cycle bar0 bar1 tWord,
                  resolveFlushSelection? expression.flush registers cycle with
              | some sourceAccess, some flushSelection =>
                  some ⟨expression.op, sourceAccess, sourceAccess, flushSelection,
                    ⟨request, hRequest⟩⟩
              | _, _ => none
          | [sourceX, sourceY], [.nowrite] =>
              if ParsedAluName.integerInputCount name != 2 then none else
              match ParsedOperand.toParsedIntegerInput? sourceX parsedPrecision.laneWidth
                    group l2b l1b mab pe cycle bar0 bar1 tWord,
                    ParsedOperand.toParsedIntegerInput? sourceY parsedPrecision.laneWidth
                    group l2b l1b mab pe cycle bar0 bar1 tWord,
                    resolveFlushSelection? expression.flush registers cycle with
              | some xAccess, some yAccess, some flushSelection =>
                  some ⟨expression.op, xAccess, yAccess, flushSelection,
                    ⟨request, hRequest⟩⟩
              | _, _, _ => none
          | _, _ => none
      | _ => none
  | _ => none

def parsedIntegerBarExprAccessesInLine? (expression : ParsedExpr)
    (registers : ProofsLean.MNCore.Masks.RegisterFile)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    Option ParsedIntegerBarAccesses :=
  match expression.op with
  | .alu name (some parsedPrecision) _ _ =>
      match hRequest : expression.op.executionRequest with
      | .ok request =>
          match expression.sources, expression.destinations with
          | [source], [.bar lm1 width mask] =>
              if ParsedAluName.integerInputCount name != 1 then none else
              let bank := if lm1 then Bank.lm1 else Bank.lm0
              match ParsedOperand.toParsedIntegerInput? source parsedPrecision.laneWidth
                  group l2b l1b mab pe cycle bar0 bar1 tWord,
                  ParsedOperand.resolveMemoryWriteSelection? (.bar lm1 width mask) bank
                    registers cycle directive hasSingleLineMask,
                  resolveFlushSelection? expression.flush registers cycle with
              | some sourceAccess, some writeSelection, some flushSelection =>
                  some ⟨expression.op, sourceAccess, sourceAccess, lm1,
                    writeSelection, flushSelection, ⟨request, hRequest⟩⟩
              | _, _, _ => none
          | [sourceX, sourceY], [.bar lm1 width mask] =>
              if ParsedAluName.integerInputCount name != 2 then none else
              let bank := if lm1 then Bank.lm1 else Bank.lm0
              match ParsedOperand.toParsedIntegerInput? sourceX parsedPrecision.laneWidth
                    group l2b l1b mab pe cycle bar0 bar1 tWord,
                    ParsedOperand.toParsedIntegerInput? sourceY parsedPrecision.laneWidth
                    group l2b l1b mab pe cycle bar0 bar1 tWord,
                    ParsedOperand.resolveMemoryWriteSelection? (.bar lm1 width mask) bank
                      registers cycle directive hasSingleLineMask,
                    resolveFlushSelection? expression.flush registers cycle with
              | some xAccess, some yAccess, some writeSelection, some flushSelection =>
                  some ⟨expression.op, xAccess, yAccess, lm1,
                    writeSelection, flushSelection, ⟨request, hRequest⟩⟩
              | _, _, _, _ => none
          | _, _ => none
      | _ => none
  | _ => none


def prepareParsedMaskedLine (files : IntegerRegisterFiles)
    (expressions : List ParsedExpr) (control : ParsedMaskExecutionControl) :
    ProofsLean.StepResult (List PreparedParsedMaskedWrite) :=
  let hasSingleLineMask := expressions.any parsedExprHasSingleLineWriteMask
  let rec prepare : List ParsedExpr → ProofsLean.StepResult (List PreparedParsedMaskedWrite)
    | [] => .ok []
    | expression :: rest =>
        match expression.op with
        | .wait _ | .noforward => prepare rest
        | .zero | .immediate .. =>
          match ParsedExpr.toDirectMaskedConstantWrites? expression files.maskRegisters
              control.directive hasSingleLineMask control.context.group control.context.l2b
              control.context.l1b control.context.mab control.context.pe control.context.cycle
              control.context.bar0 control.context.bar1 control.context.tWord with
          | none => .unknown
          | some accesses =>
              match prepareParsedMaskedConstantWrites files control.context.cycle accesses with
              | .failure => .failure
              | .unknown => .unknown
              | .ok lineWrites =>
                  match prepare rest with
                  | .ok writes => .ok (lineWrites ++ writes)
                  | .failure => .failure
                  | .unknown => .unknown
        | .alu .. =>
          match parsedIntegerMaskExprAccessesInLine? expression files.maskRegisters
              control.directive hasSingleLineMask control.context.pe control.context.cycle
              control.context.bar0 control.context.bar1 control.context.tWord with
          | some accesses =>
              match prepareParsedIntegerMaskWrite files control.context.cycle accesses false with
              | .failure => .failure
              | .unknown => .unknown
              | .ok write =>
                  match prepare rest with
                  | .ok writes => .ok (write :: writes)
                  | .failure => .failure
                  | .unknown => .unknown
          | none =>
              match ParsedExpr.toDirectMaskedIntegerWritesInLine? expression files.maskRegisters
                  control.directive hasSingleLineMask control.context.group control.context.l2b
                  control.context.l1b control.context.mab control.context.pe control.context.cycle
                  control.context.bar0 control.context.bar1 control.context.tWord with
              | none => .unknown
              | some accesses =>
                  match prepareParsedMaskedIntegerWrites files accesses false with
                  | .failure => .failure
                  | .unknown => .unknown
                  | .ok lineWrites =>
                      match prepare rest with
                      | .ok writes => .ok (lineWrites ++ writes)
                      | .failure => .failure
                      | .unknown => .unknown
        | _ =>
          match ParsedExpr.toDirectMaskedIntegerWritesInLine? expression files.maskRegisters
              control.directive hasSingleLineMask control.context.group control.context.l2b
              control.context.l1b control.context.mab control.context.pe control.context.cycle
              control.context.bar0 control.context.bar1 control.context.tWord with
          | none => .unknown
          | some accesses =>
              match prepareParsedMaskedIntegerWrites files accesses false with
              | .failure => .failure
              | .unknown => .unknown
              | .ok lineWrites =>
                  match prepare rest with
                  | .ok writes => .ok (lineWrites ++ writes)
                  | .failure => .failure
                  | .unknown => .unknown
  prepare expressions

def prepareParsedMaskedLineWithForwarding (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots)
    (expressions : List ParsedExpr) (control : ParsedMaskExecutionControl) :
    ProofsLean.StepResult (List PreparedParsedMaskedWrite) :=
  let hasSingleLineMask := expressions.any parsedExprHasSingleLineWriteMask
  let rec prepare : List ParsedExpr → ProofsLean.StepResult (List PreparedParsedMaskedWrite)
    | [] => .ok []
    | expression :: rest =>
        match expression.op with
        | .wait _ | .noforward => prepare rest
        | .zero | .immediate .. =>
          match ParsedExpr.toDirectMaskedConstantWrites? expression files.maskRegisters
              control.directive hasSingleLineMask control.context.group control.context.l2b
              control.context.l1b control.context.mab control.context.pe control.context.cycle
              control.context.bar0 control.context.bar1 control.context.tWord with
          | none => .unknown
          | some targets =>
              match prepareParsedMaskedConstantWrites files control.context.cycle targets with
              | .failure => .failure
              | .unknown => .unknown
              | .ok writes =>
                  match prepare rest with
                  | .ok tail => .ok (writes ++ tail)
                  | .failure => .failure
                  | .unknown => .unknown
        | .alu .. =>
          match parsedIntegerMaskExprAccessesInLine? expression files.maskRegisters
              control.directive hasSingleLineMask control.context.pe control.context.cycle
              control.context.bar0 control.context.bar1 control.context.tWord with
          | some accesses =>
              match prepareParsedIntegerMaskWrite files control.context.cycle accesses false with
              | .failure => .failure
              | .unknown => .unknown
              | .ok write =>
                  match prepare rest with
                  | .ok tail => .ok (write :: tail)
                  | .failure => .failure
                  | .unknown => .unknown
          | none =>
              match ParsedExpr.toDirectMaskedIntegerWritesInLine? expression
                  files.maskRegisters control.directive hasSingleLineMask
                  control.context.group control.context.l2b control.context.l1b control.context.mab
                  control.context.pe control.context.cycle control.context.bar0 control.context.bar1
                  control.context.tWord with
              | none => .unknown
              | some accesses =>
                  match prepareParsedMaskedIntegerWritesWithForwarding files slots
                      control.context.cycle accesses false with
                  | .failure => .failure
                  | .unknown => .unknown
                  | .ok lineWrites =>
                      match prepare rest with
                      | .ok tail => .ok (lineWrites ++ tail)
                      | .failure => .failure
                      | .unknown => .unknown
        | _ =>
          match ParsedExpr.toDirectMaskedIntegerWritesInLine? expression
              files.maskRegisters control.directive hasSingleLineMask
              control.context.group control.context.l2b control.context.l1b control.context.mab
              control.context.pe control.context.cycle control.context.bar0 control.context.bar1
              control.context.tWord with
          | none => .unknown
          | some accesses =>
              match prepareParsedMaskedIntegerWritesWithForwarding files slots
                  control.context.cycle accesses false with
              | .failure => .failure
              | .unknown => .unknown
              | .ok lineWrites =>
                  match prepare rest with
                  | .ok tail => .ok (lineWrites ++ tail)
                  | .failure => .failure
                  | .unknown => .unknown
  prepare expressions

def commitParsedMaskedWrites (files : IntegerRegisterFiles)
    (writes : List PreparedParsedMaskedWrite) : IntegerRegisterFiles :=
  writes.foldl (fun current write =>
    match write.maskUpdate with
    | some (entry, cycle, flags) =>
        { current with maskRegisters :=
            (ProofsLean.MNCore.Masks.writeRegister current.maskRegisters entry cycle
              flags write.selection.flags) }
    | none =>
        match write.destination with
        | some destination =>
            writeDirectAccessMasked current destination write.data write.selection
        | none => current) files

def parsedIntegerALUBarUpdates (expression : ParsedExpr)
    (writes : List PreparedParsedMaskedWrite) : List (Bool × BitVec 12) :=
  match expression.destinations with
  | [.bar lm1 _ _] =>
      writes.filterMap fun write =>
        if write.selection.flags == 0 then none
        else some (lm1, BitVec.ofNat 12 ((write.data 0).toNat % 2 ^ 12))
  | _ => []

theorem commitParsedMaskedWrite_nowrite_preserves_files
    (files : IntegerRegisterFiles) (data : WordBus) (selection : PEWordSelection) :
    commitParsedMaskedWrites files [⟨none, none, data, selection⟩] = files := by
  simp [commitParsedMaskedWrites]

theorem commitParsedMaskedWrites_append (files : IntegerRegisterFiles)
    (first second : List PreparedParsedMaskedWrite) :
    commitParsedMaskedWrites files (first ++ second) =
      commitParsedMaskedWrites (commitParsedMaskedWrites files first) second := by
  simp [commitParsedMaskedWrites, List.foldl_append]

def updateParsedMatrixReadForwardingCycle
    (old : ProofsLean.MNCore.Forwarding.Slots) (cycle : Fin 4)
    (output : IntegerALU.Bus) (noForward : Bool) :
    ProofsLean.MNCore.Forwarding.Slots :=
  if noForward then old else fun unit slotCycle =>
    if unit = .matrixRead ∧ slotCycle = cycle then .known output else old unit slotCycle

theorem updateParsedMatrixReadForwardingCycle_semantics
    (old : ProofsLean.MNCore.Forwarding.Slots) (cycle : Fin 4)
    (output : IntegerALU.Bus) (noForward : Bool) :
    updateParsedMatrixReadForwardingCycle old cycle output noForward =
      if noForward then old else fun unit slotCycle =>
        if unit = .matrixRead ∧ slotCycle = cycle then .known output else old unit slotCycle := by
  cases noForward <;> rfl

theorem updateParsedMatrixReadForwardingCycle_reads_back
    (files : IntegerRegisterFiles) (old : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (output : IntegerALU.Bus) :
    ParsedIntegerInput.readWithForwarding files
      (updateParsedMatrixReadForwardingCycle old cycle output false)
      cycle (.forward .mreadf false) = .ok output := by
  simp [updateParsedMatrixReadForwardingCycle, ParsedIntegerInput.readWithForwarding,
    ParsedIntegerInput.forwardUnit, ParsedIntegerInput.applyRounding]

def prepareParsedMatrixReadTargets (targets : List ParsedMatrixReadTarget)
    (output : IntegerALU.Bus) : ProofsLean.StepResult
      (List PreparedParsedMaskedWrite × List (Bool × BitVec 12)) :=
  match targets with
  | [] => .ok ([], [])
  | .noWrite :: rest =>
      match prepareParsedMatrixReadTargets rest output with
      | .failure => .failure
      | .unknown => .unknown
      | .ok (writes, barUpdates) =>
          .ok (⟨none, none, unpackALUBus output, ⟨BitVec.allOnes 4, true⟩⟩ :: writes,
            barUpdates)
  | .memory access selection :: rest =>
      match prepareParsedMatrixReadTargets rest output with
      | .failure => .failure
      | .unknown => .unknown
      | .ok (writes, barUpdates) =>
          .ok (⟨some access, none, unpackALUBus output, selection⟩ :: writes, barUpdates)
  | .bar lm1 selection :: rest =>
      match prepareParsedMatrixReadTargets rest output with
      | .failure => .failure
      | .unknown => .unknown
      | .ok (writes, laterUpdates) =>
          let barValue := BitVec.ofNat 12
            ((output.high.extractLsb' 32 32).toNat % 2 ^ 12)
          let updates := if selection.flags == 0 then laterUpdates
            else (lm1, barValue) :: laterUpdates
          .ok (writes, updates)

theorem prepareParsedMatrixReadTargets_never_unknown
    (targets : List ParsedMatrixReadTarget) (output : IntegerALU.Bus) :
    prepareParsedMatrixReadTargets targets output ≠ .unknown := by
  induction targets with
  | nil => simp [prepareParsedMatrixReadTargets]
  | cons target rest ih =>
      cases target <;>
        cases recursive : prepareParsedMatrixReadTargets rest output <;>
        simp [prepareParsedMatrixReadTargets, recursive] at ih ⊢

theorem prepareParsedMatrixReadTargets_single_bar
    (lm1 : Bool) (selection : PEWordSelection) (output : IntegerALU.Bus) :
    prepareParsedMatrixReadTargets [.bar lm1 selection] output =
      .ok ([], if selection.flags == 0 then [] else
        [(lm1, BitVec.ofNat 12
          ((output.high.extractLsb' 32 32).toNat % 2 ^ 12))]) := by
  simp [prepareParsedMatrixReadTargets]

/-- Prepare one cycle of a parsed matrix-read expression. -/
def prepareParsedMatrixReadCycle (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots) (store : ParsedMatrixReadStore)
    (expression : ParsedExpr) (directive : ParsedMaskDirective)
    (hasSingleLineMask noForward : Bool) (context : ParsedIntegerContext) :
    ProofsLean.StepResult (List PreparedParsedMaskedWrite ×
      ProofsLean.MNCore.Forwarding.Slots × List (Bool × BitVec 12)) :=
  match ParsedExpr.toDirectMatrixReadAccesses? expression files.maskRegisters
      directive hasSingleLineMask context with
  | none => .unknown
  | some accesses =>
      match resolveFlushSelection? expression.flush files.maskRegisters context.cycle with
      | none => .unknown
      | some flushSelection =>
          let output := parsedOutputAfterFlush flushSelection
            (parsedMatrixReadBus store accesses context)
          match prepareParsedMatrixReadTargets accesses.targets output with
          | .failure => .failure
          | .unknown => .unknown
          | .ok (writes, barUpdates) =>
              .ok (writes, updateParsedMatrixReadForwardingCycle
                slots context.cycle output noForward, barUpdates)

theorem prepareParsedMatrixReadCycle_never_unknown_of_resolved
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (store : ParsedMatrixReadStore) (expression : ParsedExpr)
    (directive : ParsedMaskDirective) (hasSingleLineMask noForward : Bool)
    (context : ParsedIntegerContext) (accesses : ParsedMatrixReadAccesses)
    (flushSelection : Option PEWordSelection)
    (lowered : ParsedExpr.toDirectMatrixReadAccesses? expression files.maskRegisters
      directive hasSingleLineMask context = some accesses)
    (flushResolved : resolveFlushSelection? expression.flush files.maskRegisters context.cycle =
      some flushSelection) :
    prepareParsedMatrixReadCycle files slots store expression directive
      hasSingleLineMask noForward context ≠ .unknown := by
  unfold prepareParsedMatrixReadCycle
  rw [lowered, flushResolved]
  cases targetsReady : prepareParsedMatrixReadTargets accesses.targets
      (parsedOutputAfterFlush flushSelection (parsedMatrixReadBus store accesses context)) with
  | failure => simp [targetsReady]
  | unknown =>
      exact (prepareParsedMatrixReadTargets_never_unknown accesses.targets
        (parsedOutputAfterFlush flushSelection (parsedMatrixReadBus store accesses context))
        targetsReady).elim
  | ok result => simp [targetsReady]

def parsedMatrixReadCycleStep (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots) (store : ParsedMatrixReadStore)
    (expression : ParsedExpr) (directive : ParsedMaskDirective)
    (hasSingleLineMask noForward : Bool) (context : ParsedIntegerContext) :
    ProofsLean.StepResult (IntegerRegisterFiles × ProofsLean.MNCore.Forwarding.Slots ×
      List (Bool × BitVec 12)) :=
  match prepareParsedMatrixReadCycle files slots store expression directive
      hasSingleLineMask noForward context with
  | .failure => .failure
  | .unknown => .unknown
  | .ok (writes, nextSlots, barUpdates) =>
      .ok (commitParsedMaskedWrites files writes, nextSlots, barUpdates)

theorem parsedMatrixReadCycleStep_output_forwardable
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (store : ParsedMatrixReadStore) (expression : ParsedExpr)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (context : ParsedIntegerContext) (accesses : ParsedMatrixReadAccesses)
    (flushSelection : Option PEWordSelection) (writes : List PreparedParsedMaskedWrite)
    (barUpdates : List (Bool × BitVec 12))
    (lowered : ParsedExpr.toDirectMatrixReadAccesses? expression files.maskRegisters
      directive hasSingleLineMask context = some accesses)
    (flushResolved : resolveFlushSelection? expression.flush files.maskRegisters context.cycle =
      some flushSelection)
    (writesReady : prepareParsedMatrixReadTargets accesses.targets
      (parsedOutputAfterFlush flushSelection (parsedMatrixReadBus store accesses context)) =
        .ok (writes, barUpdates)) :
    ∃ nextFiles nextSlots nextBarUpdates,
      parsedMatrixReadCycleStep files slots store expression directive hasSingleLineMask false
        context = .ok (nextFiles, nextSlots, nextBarUpdates) ∧
      ParsedIntegerInput.readWithForwarding files nextSlots context.cycle
        (.forward .mreadf false) =
          .ok (parsedOutputAfterFlush flushSelection (parsedMatrixReadBus store accesses context)) := by
  apply Exists.intro (commitParsedMaskedWrites files writes)
  apply Exists.intro (updateParsedMatrixReadForwardingCycle slots context.cycle
    (parsedOutputAfterFlush flushSelection (parsedMatrixReadBus store accesses context)) false)
  apply Exists.intro barUpdates
  constructor
  · simp [parsedMatrixReadCycleStep, prepareParsedMatrixReadCycle,
      lowered, flushResolved, writesReady]
  · exact updateParsedMatrixReadForwardingCycle_reads_back files slots context.cycle _

def parsedMatrixReadCycles : List (Fin 4) := [0, 1, 2, 3]

/-- Accumulate one matrix-read expression over an explicit cycle list. -/
def prepareParsedMatrixReadCycles (files : IntegerRegisterFiles)
    (store : ParsedMatrixReadStore)
    (expression : ParsedExpr) (directive : ParsedMaskDirective)
    (hasSingleLineMask noForward : Bool) (context : ParsedIntegerContext) :
    List (Fin 4) → List PreparedParsedMaskedWrite →
      ProofsLean.MNCore.Forwarding.Slots → List (Bool × BitVec 12) →
      ProofsLean.StepResult (List PreparedParsedMaskedWrite ×
        ProofsLean.MNCore.Forwarding.Slots × List (Bool × BitVec 12))
  | [], writes, nextSlots, barUpdates => .ok (writes, nextSlots, barUpdates)
  | cycle :: rest, writes, nextSlots, barUpdates =>
      match prepareParsedMatrixReadCycle files nextSlots store expression directive
          hasSingleLineMask noForward { context with cycle := cycle } with
      | .failure => .failure
      | .unknown => .unknown
      | .ok (cycleWrites, cycleSlots, cycleBarUpdates) =>
          prepareParsedMatrixReadCycles files store expression directive
            hasSingleLineMask noForward context rest (writes ++ cycleWrites) cycleSlots
            (barUpdates ++ cycleBarUpdates)

theorem prepareParsedMatrixReadCycles_never_unknown
    (files : IntegerRegisterFiles) (store : ParsedMatrixReadStore) (expression : ParsedExpr)
    (directive : ParsedMaskDirective) (hasSingleLineMask noForward : Bool)
    (context : ParsedIntegerContext) (cycles : List (Fin 4))
    (writes : List PreparedParsedMaskedWrite)
    (nextSlots : ProofsLean.MNCore.Forwarding.Slots)
    (barUpdates : List (Bool × BitVec 12))
    (known : ∀ cycle, cycle ∈ cycles → ∀ slots,
      prepareParsedMatrixReadCycle files slots store expression directive
        hasSingleLineMask noForward { context with cycle := cycle } ≠ .unknown) :
    prepareParsedMatrixReadCycles files store expression directive
      hasSingleLineMask noForward context cycles writes nextSlots barUpdates ≠ .unknown := by
  induction cycles generalizing writes nextSlots barUpdates with
  | nil => simp [prepareParsedMatrixReadCycles]
  | cons cycle rest ih =>
      have cycleKnown := known cycle (by simp) nextSlots
      cases result : prepareParsedMatrixReadCycle files nextSlots store expression directive
          hasSingleLineMask noForward { context with cycle := cycle } with
      | failure => simp [prepareParsedMatrixReadCycles, result]
      | unknown => exact (cycleKnown result).elim
      | ok cycleResult =>
          simp only [prepareParsedMatrixReadCycles, result]
          apply ih
          intro nextCycle member slots
          exact known nextCycle (by simp [member]) slots

/-- Prepare one matrix-read expression across all four cycles using the old
PE-memory and matrix state, then commit the cycle-ordered destination writes. -/
def prepareParsedMatrixReadExprCycles (files : IntegerRegisterFiles)
    (initialSlots : ProofsLean.MNCore.Forwarding.Slots) (store : ParsedMatrixReadStore)
    (expression : ParsedExpr) (directive : ParsedMaskDirective)
    (hasSingleLineMask noForward : Bool) (context : ParsedIntegerContext) :
    ProofsLean.StepResult (List PreparedParsedMaskedWrite ×
      ProofsLean.MNCore.Forwarding.Slots × List (Bool × BitVec 12)) :=
  prepareParsedMatrixReadCycles files store expression directive
    hasSingleLineMask noForward context parsedMatrixReadCycles [] initialSlots []

theorem prepareParsedMatrixReadExprCycles_never_unknown
    (files : IntegerRegisterFiles) (initialSlots : ProofsLean.MNCore.Forwarding.Slots)
    (store : ParsedMatrixReadStore) (expression : ParsedExpr)
    (directive : ParsedMaskDirective) (hasSingleLineMask noForward : Bool)
    (context : ParsedIntegerContext)
    (known : ∀ cycle, cycle ∈ parsedMatrixReadCycles → ∀ slots,
      prepareParsedMatrixReadCycle files slots store expression directive
        hasSingleLineMask noForward { context with cycle := cycle } ≠ .unknown) :
    prepareParsedMatrixReadExprCycles files initialSlots store expression directive
      hasSingleLineMask noForward context ≠ .unknown := by
  exact prepareParsedMatrixReadCycles_never_unknown files store expression
    directive hasSingleLineMask noForward context parsedMatrixReadCycles [] initialSlots [] known

def parsedMatrixReadExprFourCycleStep (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots) (store : ParsedMatrixReadStore)
    (expression : ParsedExpr) (directive : ParsedMaskDirective)
    (hasSingleLineMask noForward : Bool) (context : ParsedIntegerContext) :
    ProofsLean.StepResult (IntegerRegisterFiles × ProofsLean.MNCore.Forwarding.Slots ×
      List (Bool × BitVec 12)) :=
  match prepareParsedMatrixReadExprCycles files slots store expression directive
      hasSingleLineMask noForward context with
  | .failure => .failure
  | .unknown => .unknown
  | .ok (writes, nextSlots, barUpdates) =>
      .ok (commitParsedMaskedWrites files writes, nextSlots, barUpdates)

theorem parsedMatrixReadExprFourCycleStep_never_unknown
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (store : ParsedMatrixReadStore) (expression : ParsedExpr)
    (directive : ParsedMaskDirective) (hasSingleLineMask noForward : Bool)
    (context : ParsedIntegerContext)
    (known : ∀ cycle, cycle ∈ parsedMatrixReadCycles → ∀ nextSlots,
      prepareParsedMatrixReadCycle files nextSlots store expression directive
        hasSingleLineMask noForward { context with cycle := cycle } ≠ .unknown) :
    parsedMatrixReadExprFourCycleStep files slots store expression directive
      hasSingleLineMask noForward context ≠ .unknown := by
  unfold parsedMatrixReadExprFourCycleStep
  cases result : prepareParsedMatrixReadExprCycles files slots store expression directive
      hasSingleLineMask noForward context with
  | failure => simp [result]
  | unknown =>
      exact (prepareParsedMatrixReadExprCycles_never_unknown files slots store expression
        directive hasSingleLineMask noForward context known result).elim
  | ok prepared => simp [result]

theorem parsedMatrixReadExprFourCycleStep_never_unknown_of_resolved
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (store : ParsedMatrixReadStore) (expression : ParsedExpr)
    (directive : ParsedMaskDirective) (hasSingleLineMask noForward : Bool)
    (context : ParsedIntegerContext)
    (resolved : ∀ cycle, cycle ∈ parsedMatrixReadCycles →
      ∃ accesses flushSelection,
        ParsedExpr.toDirectMatrixReadAccesses? expression files.maskRegisters
          directive hasSingleLineMask { context with cycle := cycle } = some accesses ∧
        resolveFlushSelection? expression.flush files.maskRegisters cycle =
          some flushSelection) :
    parsedMatrixReadExprFourCycleStep files slots store expression directive
      hasSingleLineMask noForward context ≠ .unknown := by
  apply parsedMatrixReadExprFourCycleStep_never_unknown
  intro cycle member nextSlots
  obtain ⟨accesses, flushSelection, lowered, flushResolved⟩ := resolved cycle member
  exact prepareParsedMatrixReadCycle_never_unknown_of_resolved files nextSlots store
    expression directive hasSingleLineMask noForward { context with cycle := cycle }
    accesses flushSelection lowered flushResolved

/-- Update the ALU forwarding value for one cycle from an already prepared
integer ALU result. `data` is the post-flush four-word bus; the flag controls
the architectural noforward behavior for this producer. This primitive does
not summarize other producers or execute the other three cycles. -/
def updateParsedIntegerALUForwardingCycle
    (old : ProofsLean.MNCore.Forwarding.Slots) (cycle : Fin 4)
    (prepared : ProofsLean.StepResult PreparedParsedMaskedWrite) (noForward : Bool) :
    ProofsLean.StepResult ProofsLean.MNCore.Forwarding.Slots :=
  match prepared with
  | .failure => .failure
  | .unknown => .unknown
  | .ok write =>
      if noForward then .ok old
      else .ok (fun unit slotCycle =>
        if unit = .alu ∧ slotCycle = cycle then
          .known (pack write.data)
        else old unit slotCycle)

theorem updateParsedIntegerALUForwardingCycle_semantics
    (old : ProofsLean.MNCore.Forwarding.Slots) (cycle : Fin 4)
    (write : PreparedParsedMaskedWrite) (noForward : Bool) :
    updateParsedIntegerALUForwardingCycle old cycle (.ok write) noForward =
      if noForward then .ok old else .ok (fun unit slotCycle =>
        if unit = .alu ∧ slotCycle = cycle then
          .known (pack write.data)
        else old unit slotCycle) := by
  cases noForward <;> rfl

theorem updateParsedIntegerALUForwardingCycle_reads_back
    (files : IntegerRegisterFiles) (old : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (write : PreparedParsedMaskedWrite) :
    ParsedIntegerInput.readWithForwarding files
      (fun unit slotCycle =>
        if unit = .alu ∧ slotCycle = cycle then
          .known (pack write.data)
        else old unit slotCycle)
      cycle (.forward .aluf false) = .ok (pack write.data) := by
  simp [ParsedIntegerInput.readWithForwarding, ParsedIntegerInput.forwardUnit,
    ParsedIntegerInput.applyRounding]

/-- Single-expression, single-cycle integer ALU transition. The register write
and ALU forwarding update consume the same prepared, post-flush result. -/
def parsedIntegerMaskedALUAndForwardingCycleStep
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (accesses : ParsedMaskedIntegerAccesses) (reduced noForward : Bool) :
    ProofsLean.StepResult (IntegerRegisterFiles × ProofsLean.MNCore.Forwarding.Slots) :=
  match prepareParsedMaskedWriteWithForwarding files slots cycle accesses reduced with
  | .failure => .failure
  | .unknown => .unknown
  | .ok write =>
      match updateParsedIntegerALUForwardingCycle slots cycle (.ok write) noForward with
      | .failure => .failure
      | .unknown => .unknown
      | .ok nextSlots =>
          .ok (commitParsedMaskedWrites files [write], nextSlots)

theorem parsedIntegerMaskedALUAndForwardingCycleStep_prepares_once
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (accesses : ParsedMaskedIntegerAccesses) (reduced noForward : Bool) :
    parsedIntegerMaskedALUAndForwardingCycleStep files slots cycle accesses reduced noForward =
      match prepareParsedMaskedWriteWithForwarding files slots cycle accesses reduced with
      | .failure => .failure
      | .unknown => .unknown
      | .ok write =>
          match updateParsedIntegerALUForwardingCycle slots cycle (.ok write) noForward with
          | .failure => .failure
          | .unknown => .unknown
          | .ok nextSlots =>
              .ok (commitParsedMaskedWrites files [write], nextSlots) := rfl

def parsedIntegerALUCycles : List (Fin 4) := [0, 1, 2, 3]

/-- Prepare one integer ALU, zero, or immediate producer for one cycle. -/
def prepareParsedIntegerALUExprCycle (files : IntegerRegisterFiles)
    (oldSlots nextSlots : ProofsLean.MNCore.Forwarding.Slots)
    (expression : ParsedExpr) (control : ParsedMaskExecutionControl)
    (hasSingleLineMask noForward reduced : Bool) (cycle : Fin 4) :
    ProofsLean.StepResult
      (List PreparedParsedMaskedWrite × ProofsLean.MNCore.Forwarding.Slots) :=
  let cycleControl := { control with context := { control.context with cycle := cycle } }
  match expression.op with
  | .alu .. =>
      match ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression
          files.maskRegisters cycleControl.directive hasSingleLineMask
          cycleControl.context.group cycleControl.context.l2b cycleControl.context.l1b
          cycleControl.context.mab cycleControl.context.pe cycle
          cycleControl.context.bar0 cycleControl.context.bar1 cycleControl.context.tWord with
      | none =>
          match ParsedExpr.toDirectMaskedIntegerWritesInLine? expression
              files.maskRegisters cycleControl.directive hasSingleLineMask
              cycleControl.context.group cycleControl.context.l2b cycleControl.context.l1b
              cycleControl.context.mab cycleControl.context.pe cycle
              cycleControl.context.bar0 cycleControl.context.bar1 cycleControl.context.tWord with
          | none =>
              match parsedIntegerMaskExprAccessesInLine? expression files.maskRegisters
                  cycleControl.directive hasSingleLineMask cycleControl.context.pe cycle
                  cycleControl.context.bar0 cycleControl.context.bar1 cycleControl.context.tWord with
              | none =>
                  match parsedIntegerNoWriteExprAccessesInLine? expression
                      files.maskRegisters cycleControl.context.pe cycle
                      cycleControl.context.group cycleControl.context.l2b
                      cycleControl.context.l1b cycleControl.context.mab
                      cycleControl.context.bar0 cycleControl.context.bar1
                      cycleControl.context.tWord with
                  | none =>
                      match parsedIntegerBarExprAccessesInLine? expression
                          files.maskRegisters cycleControl.directive hasSingleLineMask
                          cycleControl.context.group cycleControl.context.l2b
                          cycleControl.context.l1b cycleControl.context.mab
                          cycleControl.context.pe cycle cycleControl.context.bar0
                          cycleControl.context.bar1 cycleControl.context.tWord with
                      | none =>
                          match parsedIntegerMaskInputExprAccessesInLine? expression
                              files.maskRegisters cycleControl.directive hasSingleLineMask
                              cycleControl.context.group cycleControl.context.l2b
                              cycleControl.context.l1b cycleControl.context.mab
                              cycleControl.context.pe cycle cycleControl.context.bar0
                              cycleControl.context.bar1 cycleControl.context.tWord with
                          | none =>
                              match parsedIntegerMaskMemoryThenInputExprAccessesInLine?
                                  expression files.maskRegisters cycleControl.directive
                                  hasSingleLineMask cycleControl.context.group
                                  cycleControl.context.l2b cycleControl.context.l1b
                                  cycleControl.context.mab cycleControl.context.pe cycle
                                  cycleControl.context.bar0 cycleControl.context.bar1
                                  cycleControl.context.tWord with
                              | none =>
                                  match parsedIntegerMaskInputThenMemoryExprAccessesInLine?
                                      expression files.maskRegisters cycleControl.directive
                                      hasSingleLineMask cycleControl.context.group
                                      cycleControl.context.l2b cycleControl.context.l1b
                                      cycleControl.context.mab cycleControl.context.pe cycle
                                      cycleControl.context.bar0 cycleControl.context.bar1
                                      cycleControl.context.tWord with
                                  | none =>
                                      match expression.destinations with
                                      | [.omr 0 _] => ProofsLean.StepResult.failure
                                      | _ => ProofsLean.StepResult.unknown
                                  | some accesses =>
                                      match resolveFlushSelection? expression.flush
                                          files.maskRegisters cycle with
                                      | none => ProofsLean.StepResult.unknown
                                      | some flushSelection =>
                                          match prepareParsedIntegerMaskInputThenMemoryALUWritesWithForwarding
                                              files oldSlots cycle accesses
                                              cycleControl.directive hasSingleLineMask
                                              flushSelection reduced with
                                          | .failure => ProofsLean.StepResult.failure
                                          | .unknown => ProofsLean.StepResult.unknown
                                          | .ok (writes, producerWrite) =>
                                              match updateParsedIntegerALUForwardingCycle
                                                  nextSlots cycle (.ok producerWrite) noForward with
                                              | .failure => ProofsLean.StepResult.failure
                                              | .unknown => ProofsLean.StepResult.unknown
                                              | .ok updatedSlots => .ok (writes, updatedSlots)
                              | some accesses =>
                                  match resolveFlushSelection? expression.flush
                                      files.maskRegisters cycle with
                                  | none => ProofsLean.StepResult.unknown
                                  | some flushSelection =>
                                      match prepareParsedIntegerMaskMemoryThenInputALUWritesWithForwarding
                                          files oldSlots cycle accesses flushSelection reduced with
                                      | .failure => ProofsLean.StepResult.failure
                                      | .unknown => ProofsLean.StepResult.unknown
                                      | .ok (memoryWrites, omrWrite) =>
                                          match updateParsedIntegerALUForwardingCycle nextSlots
                                              cycle (.ok omrWrite) noForward with
                                          | .failure => ProofsLean.StepResult.failure
                                          | .unknown => ProofsLean.StepResult.unknown
                                          | .ok updatedSlots =>
                                              .ok (memoryWrites ++ [omrWrite], updatedSlots)
                          | some accesses =>
                              match resolveFlushSelection? expression.flush
                                  files.maskRegisters cycle with
                              | none => ProofsLean.StepResult.unknown
                              | some flushSelection =>
                                  match prepareParsedIntegerMaskInputALUWriteWithForwarding
                                      files oldSlots cycle accesses flushSelection reduced with
                                  | .failure => ProofsLean.StepResult.failure
                                  | .unknown => ProofsLean.StepResult.unknown
                                  | .ok write =>
                                      match updateParsedIntegerALUForwardingCycle nextSlots cycle
                                          (.ok write) noForward with
                                      | .failure => ProofsLean.StepResult.failure
                                      | .unknown => ProofsLean.StepResult.unknown
                                      | .ok updatedSlots => .ok ([write], updatedSlots)
                      | some accesses =>
                          match prepareParsedIntegerBarALUWithForwarding
                              files oldSlots cycle accesses reduced with
                          | .failure => ProofsLean.StepResult.failure
                          | .unknown => ProofsLean.StepResult.unknown
                          | .ok write =>
                              match updateParsedIntegerALUForwardingCycle nextSlots cycle
                                  (.ok write) noForward with
                              | .failure => ProofsLean.StepResult.failure
                              | .unknown => ProofsLean.StepResult.unknown
                              | .ok updatedSlots => .ok ([write], updatedSlots)
                  | some accesses =>
                      match prepareParsedIntegerNoWriteALUWithForwarding
                          files oldSlots cycle accesses reduced with
                      | .failure => ProofsLean.StepResult.failure
                      | .unknown => ProofsLean.StepResult.unknown
                      | .ok write =>
                          match updateParsedIntegerALUForwardingCycle nextSlots cycle
                              (.ok write) noForward with
                          | .failure => ProofsLean.StepResult.failure
                          | .unknown => ProofsLean.StepResult.unknown
                          | .ok updatedSlots => .ok ([write], updatedSlots)
              | some accesses =>
                  match resolveFlushSelection? expression.flush files.maskRegisters cycle with
                  | none => ProofsLean.StepResult.unknown
                  | some flushSelection =>
                      match prepareParsedIntegerMaskALUWriteWithForwarding files oldSlots cycle
                          accesses flushSelection reduced with
                      | .failure => ProofsLean.StepResult.failure
                      | .unknown => ProofsLean.StepResult.unknown
                      | .ok write =>
                          match updateParsedIntegerALUForwardingCycle nextSlots cycle
                              (.ok write) noForward with
                          | .failure => ProofsLean.StepResult.failure
                          | .unknown => ProofsLean.StepResult.unknown
                          | .ok updatedSlots => .ok ([write], updatedSlots)
          | some [] => ProofsLean.StepResult.unknown
          | some (access :: rest) =>
              match prepareParsedMaskedWriteWithForwarding
                  files oldSlots cycle access reduced with
              | .failure => ProofsLean.StepResult.failure
              | .unknown => ProofsLean.StepResult.unknown
              | .ok write =>
                  let writes := replicatePreparedIntegerResult rest write
                  match updateParsedIntegerALUForwardingCycle nextSlots cycle
                      (.ok write) noForward with
                  | .failure => ProofsLean.StepResult.failure
                  | .unknown => ProofsLean.StepResult.unknown
                  | .ok updatedSlots => .ok (write :: writes, updatedSlots)
      | some accesses =>
          match prepareParsedMaskedWriteWithForwarding files oldSlots cycle accesses reduced with
          | .failure => ProofsLean.StepResult.failure
          | .unknown => ProofsLean.StepResult.unknown
          | .ok write =>
              match updateParsedIntegerALUForwardingCycle nextSlots cycle (.ok write) noForward with
              | .failure => ProofsLean.StepResult.failure
              | .unknown => ProofsLean.StepResult.unknown
              | .ok updatedSlots => .ok ([write], updatedSlots)
  | .zero | .immediate .. =>
      match ParsedExpr.toDirectMaskedConstantWrites? expression files.maskRegisters
          cycleControl.directive hasSingleLineMask cycleControl.context.group
          cycleControl.context.l2b cycleControl.context.l1b cycleControl.context.mab
          cycleControl.context.pe cycle cycleControl.context.bar0 cycleControl.context.bar1
          cycleControl.context.tWord with
      | none => ProofsLean.StepResult.unknown
      | some targets =>
          match prepareParsedMaskedConstantWrites files cycle targets with
          | .failure => ProofsLean.StepResult.failure
          | .unknown => ProofsLean.StepResult.unknown
          | .ok destinationWrites =>
              match expression.op.executionRequest with
              | .ok request =>
                  match resolveFlushSelection? expression.flush files.maskRegisters cycle with
                  | none => ProofsLean.StepResult.unknown
                  | some flushSelection =>
                      let output := evaluateParsedExecutionRequest request ⟨0, 0⟩ ⟨0, 0⟩ reduced
                      let outputBus := parsedOutputAfterFlush flushSelection output.value
                      let producerWrite : PreparedParsedMaskedWrite :=
                        ⟨none, none, unpackALUBus outputBus, ⟨BitVec.allOnes 4, true⟩⟩
                      match updateParsedIntegerALUForwardingCycle nextSlots cycle
                          (.ok producerWrite) noForward with
                      | .failure => ProofsLean.StepResult.failure
                      | .unknown => ProofsLean.StepResult.unknown
                      | .ok updatedSlots =>
                          .ok (destinationWrites ++ [producerWrite], updatedSlots)
              | .failure => ProofsLean.StepResult.failure
              | .unknown => ProofsLean.StepResult.unknown
  | _ => ProofsLean.StepResult.unknown

theorem prepareParsedIntegerALUExprCycle_alu_omr_zero_fails
    (files : IntegerRegisterFiles) (oldSlots nextSlots : ProofsLean.MNCore.Forwarding.Slots)
    (expression : ParsedExpr) (control : ParsedMaskExecutionControl)
    (hasSingleLineMask noForward reduced : Bool) (cycle : Fin 4)
    (isAlu : ∃ name precision unsigned arg,
      expression.op = .alu name precision unsigned arg)
    (mask : Option ParsedMask)
    (destination : expression.destinations = [.omr 0 mask])
    (singleFailed : ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression
      files.maskRegisters control.directive hasSingleLineMask control.context.group
      control.context.l2b control.context.l1b control.context.mab control.context.pe cycle
      control.context.bar0 control.context.bar1 control.context.tWord = none)
    (multipleFailed : ParsedExpr.toDirectMaskedIntegerWritesInLine? expression
      files.maskRegisters control.directive hasSingleLineMask control.context.group
      control.context.l2b control.context.l1b control.context.mab control.context.pe cycle
      control.context.bar0 control.context.bar1 control.context.tWord = none)
    (omrFailed : parsedIntegerMaskExprAccessesInLine? expression files.maskRegisters
      control.directive hasSingleLineMask control.context.pe cycle control.context.bar0
      control.context.bar1 control.context.tWord = none)
    (noWriteFailed : parsedIntegerNoWriteExprAccessesInLine? expression files.maskRegisters
      control.context.pe cycle control.context.group control.context.l2b control.context.l1b
      control.context.mab control.context.bar0 control.context.bar1 control.context.tWord = none)
    (barFailed : parsedIntegerBarExprAccessesInLine? expression files.maskRegisters
      control.directive hasSingleLineMask control.context.group control.context.l2b
      control.context.l1b control.context.mab control.context.pe cycle control.context.bar0
      control.context.bar1 control.context.tWord = none)
    (inputLoweringFailed : parsedIntegerMaskInputExprAccessesInLine? expression
      files.maskRegisters control.directive hasSingleLineMask control.context.group
      control.context.l2b control.context.l1b control.context.mab control.context.pe cycle
      control.context.bar0 control.context.bar1 control.context.tWord = none)
    (mixedLoweringFailed : parsedIntegerMaskMemoryThenInputExprAccessesInLine?
      expression files.maskRegisters control.directive hasSingleLineMask control.context.group
      control.context.l2b control.context.l1b control.context.mab control.context.pe cycle
      control.context.bar0 control.context.bar1 control.context.tWord = none)
    (reverseMixedLoweringFailed : parsedIntegerMaskInputThenMemoryExprAccessesInLine?
      expression files.maskRegisters control.directive hasSingleLineMask control.context.group
      control.context.l2b control.context.l1b control.context.mab control.context.pe cycle
      control.context.bar0 control.context.bar1 control.context.tWord = none) :
    prepareParsedIntegerALUExprCycle files oldSlots nextSlots expression control
      hasSingleLineMask noForward reduced cycle = .failure := by
  obtain ⟨name, precision, unsigned, arg, operation⟩ := isAlu
  unfold prepareParsedIntegerALUExprCycle
  simp only [operation, singleFailed, multipleFailed, omrFailed, noWriteFailed,
    barFailed, inputLoweringFailed, mixedLoweringFailed, reverseMixedLoweringFailed,
    destination]

theorem prepareParsedIntegerALUExprCycle_alu_omr_never_unknown_of_resolved
    (files : IntegerRegisterFiles) (oldSlots nextSlots : ProofsLean.MNCore.Forwarding.Slots)
    (expression : ParsedExpr) (control : ParsedMaskExecutionControl)
    (hasSingleLineMask noForward reduced : Bool) (cycle : Fin 4)
    (isAlu : ∃ name precision unsigned arg,
      expression.op = .alu name precision unsigned arg)
    (singleLoweringFailed : ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression
      files.maskRegisters control.directive hasSingleLineMask
      control.context.group control.context.l2b control.context.l1b control.context.mab
      control.context.pe cycle control.context.bar0 control.context.bar1 control.context.tWord = none)
    (multipleLoweringFailed : ParsedExpr.toDirectMaskedIntegerWritesInLine? expression
      files.maskRegisters control.directive hasSingleLineMask
      control.context.group control.context.l2b control.context.l1b control.context.mab
      control.context.pe cycle control.context.bar0 control.context.bar1 control.context.tWord = none)
    (accesses : ParsedIntegerMaskAccesses) (flushSelection : Option PEWordSelection)
    (omrLowered : parsedIntegerMaskExprAccessesInLine? expression files.maskRegisters
      control.directive hasSingleLineMask control.context.pe cycle
      control.context.bar0 control.context.bar1 control.context.tWord = some accesses)
    (flushResolved : resolveFlushSelection? expression.flush files.maskRegisters cycle =
      some flushSelection)
    (readXKnown : ParsedIntegerInput.readWithForwarding files oldSlots cycle
      (.memory accesses.sourceX accesses.sourceXRounded) ≠ .unknown)
    (readYKnown : ParsedIntegerInput.readWithForwarding files oldSlots cycle
      (.memory accesses.sourceY accesses.sourceYRounded) ≠ .unknown) :
    prepareParsedIntegerALUExprCycle files oldSlots nextSlots expression control
      hasSingleLineMask noForward reduced cycle ≠ .unknown := by
  obtain ⟨name, precision, unsigned, arg, isAlu⟩ := isAlu
  have preparedKnown := prepareParsedIntegerMaskALUWriteWithForwarding_never_unknown_of_reads
    files oldSlots cycle accesses flushSelection reduced readXKnown readYKnown
  unfold prepareParsedIntegerALUExprCycle
  simp only [isAlu, singleLoweringFailed, multipleLoweringFailed, omrLowered, flushResolved]
  cases prepared : prepareParsedIntegerMaskALUWriteWithForwarding files oldSlots cycle
      accesses flushSelection reduced with
  | failure => simp [prepared]
  | unknown => exact (preparedKnown prepared).elim
  | ok write =>
      cases noForward <;> simp [prepared, updateParsedIntegerALUForwardingCycle]

theorem prepareParsedIntegerALUExprCycle_alu_omr_input_never_unknown_of_resolved
    (files : IntegerRegisterFiles) (oldSlots nextSlots : ProofsLean.MNCore.Forwarding.Slots)
    (expression : ParsedExpr) (control : ParsedMaskExecutionControl)
    (hasSingleLineMask noForward reduced : Bool) (cycle : Fin 4)
    (isAlu : ∃ name precision unsigned arg,
      expression.op = .alu name precision unsigned arg)
    (singleFailed : ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression
      files.maskRegisters control.directive hasSingleLineMask control.context.group
      control.context.l2b control.context.l1b control.context.mab control.context.pe cycle
      control.context.bar0 control.context.bar1 control.context.tWord = none)
    (multipleFailed : ParsedExpr.toDirectMaskedIntegerWritesInLine? expression
      files.maskRegisters control.directive hasSingleLineMask control.context.group
      control.context.l2b control.context.l1b control.context.mab control.context.pe cycle
      control.context.bar0 control.context.bar1 control.context.tWord = none)
    (omrFailed : parsedIntegerMaskExprAccessesInLine? expression files.maskRegisters
      control.directive hasSingleLineMask control.context.pe cycle control.context.bar0
      control.context.bar1 control.context.tWord = none)
    (noWriteFailed : parsedIntegerNoWriteExprAccessesInLine? expression files.maskRegisters
      control.context.pe cycle control.context.group control.context.l2b control.context.l1b
      control.context.mab control.context.bar0 control.context.bar1 control.context.tWord = none)
    (barFailed : parsedIntegerBarExprAccessesInLine? expression files.maskRegisters
      control.directive hasSingleLineMask control.context.group control.context.l2b
      control.context.l1b control.context.mab control.context.pe cycle control.context.bar0
      control.context.bar1 control.context.tWord = none)
    (accesses : ParsedIntegerMaskInputAccesses)
    (inputLowered : parsedIntegerMaskInputExprAccessesInLine? expression files.maskRegisters
      control.directive hasSingleLineMask control.context.group control.context.l2b
      control.context.l1b control.context.mab control.context.pe cycle control.context.bar0
      control.context.bar1 control.context.tWord = some accesses)
    (flushSelection : Option PEWordSelection)
    (flushResolved : resolveFlushSelection? expression.flush files.maskRegisters cycle =
      some flushSelection)
    (readXKnown : ParsedIntegerInput.readWithForwarding files oldSlots cycle accesses.sourceX ≠
      .unknown)
    (readYKnown : ParsedIntegerInput.readWithForwarding files oldSlots cycle accesses.sourceY ≠
      .unknown) :
    prepareParsedIntegerALUExprCycle files oldSlots nextSlots expression control
      hasSingleLineMask noForward reduced cycle ≠ .unknown := by
  obtain ⟨name, precision, unsigned, arg, isAlu⟩ := isAlu
  have preparedKnown := prepareParsedIntegerMaskInputALUWriteWithForwarding_never_unknown_of_reads
    files oldSlots cycle accesses flushSelection reduced readXKnown readYKnown
  unfold prepareParsedIntegerALUExprCycle
  simp only [isAlu, singleFailed, multipleFailed, omrFailed, noWriteFailed, barFailed,
    inputLowered, flushResolved]
  cases prepared : prepareParsedIntegerMaskInputALUWriteWithForwarding files oldSlots cycle
      accesses flushSelection reduced with
  | failure => simp [prepared]
  | unknown => exact (preparedKnown prepared).elim
  | ok write =>
      cases noForward <;> simp [prepared, updateParsedIntegerALUForwardingCycle]

theorem prepareParsedIntegerALUExprCycle_alu_omr_memory_then_input_never_unknown_of_resolved
    (files : IntegerRegisterFiles) (oldSlots nextSlots : ProofsLean.MNCore.Forwarding.Slots)
    (expression : ParsedExpr) (control : ParsedMaskExecutionControl)
    (hasSingleLineMask noForward reduced : Bool) (cycle : Fin 4)
    (isAlu : ∃ name precision unsigned arg,
      expression.op = .alu name precision unsigned arg)
    (singleFailed : ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression
      files.maskRegisters control.directive hasSingleLineMask control.context.group
      control.context.l2b control.context.l1b control.context.mab control.context.pe cycle
      control.context.bar0 control.context.bar1 control.context.tWord = none)
    (multipleFailed : ParsedExpr.toDirectMaskedIntegerWritesInLine? expression
      files.maskRegisters control.directive hasSingleLineMask control.context.group
      control.context.l2b control.context.l1b control.context.mab control.context.pe cycle
      control.context.bar0 control.context.bar1 control.context.tWord = none)
    (omrFailed : parsedIntegerMaskExprAccessesInLine? expression files.maskRegisters
      control.directive hasSingleLineMask control.context.pe cycle control.context.bar0
      control.context.bar1 control.context.tWord = none)
    (noWriteFailed : parsedIntegerNoWriteExprAccessesInLine? expression files.maskRegisters
      control.context.pe cycle control.context.group control.context.l2b control.context.l1b
      control.context.mab control.context.bar0 control.context.bar1 control.context.tWord = none)
    (barFailed : parsedIntegerBarExprAccessesInLine? expression files.maskRegisters
      control.directive hasSingleLineMask control.context.group control.context.l2b
      control.context.l1b control.context.mab control.context.pe cycle control.context.bar0
      control.context.bar1 control.context.tWord = none)
    (inputFailed : parsedIntegerMaskInputExprAccessesInLine? expression files.maskRegisters
      control.directive hasSingleLineMask control.context.group control.context.l2b
      control.context.l1b control.context.mab control.context.pe cycle control.context.bar0
      control.context.bar1 control.context.tWord = none)
    (accesses : ParsedIntegerMaskMemoryThenInputAccesses)
    (mixedLowered : parsedIntegerMaskMemoryThenInputExprAccessesInLine? expression
      files.maskRegisters control.directive hasSingleLineMask control.context.group
      control.context.l2b control.context.l1b control.context.mab control.context.pe cycle
      control.context.bar0 control.context.bar1 control.context.tWord = some accesses)
    (flushSelection : Option PEWordSelection)
    (flushResolved : resolveFlushSelection? expression.flush files.maskRegisters cycle =
      some flushSelection)
    (readXKnown : ParsedIntegerInput.readWithForwarding files oldSlots cycle accesses.sourceX ≠
      .unknown)
    (readYKnown : ParsedIntegerInput.readWithForwarding files oldSlots cycle accesses.sourceY ≠
      .unknown) :
    prepareParsedIntegerALUExprCycle files oldSlots nextSlots expression control
      hasSingleLineMask noForward reduced cycle ≠ .unknown := by
  obtain ⟨name, precision, unsigned, arg, isAlu⟩ := isAlu
  have preparedKnown :=
    prepareParsedIntegerMaskMemoryThenInputALUWritesWithForwarding_never_unknown_of_reads
      files oldSlots cycle accesses flushSelection reduced readXKnown readYKnown
  unfold prepareParsedIntegerALUExprCycle
  simp only [isAlu, singleFailed, multipleFailed, omrFailed, noWriteFailed, barFailed,
    inputFailed, mixedLowered, flushResolved]
  cases prepared : prepareParsedIntegerMaskMemoryThenInputALUWritesWithForwarding
      files oldSlots cycle accesses flushSelection reduced with
  | failure => simp [prepared]
  | unknown => exact (preparedKnown prepared).elim
  | ok writes =>
      cases noForward <;> simp [prepared, updateParsedIntegerALUForwardingCycle]

theorem prepareParsedIntegerALUExprCycle_alu_omr_input_then_memory_never_unknown_of_resolved
    (files : IntegerRegisterFiles) (oldSlots nextSlots : ProofsLean.MNCore.Forwarding.Slots)
    (expression : ParsedExpr) (control : ParsedMaskExecutionControl)
    (hasSingleLineMask noForward reduced : Bool) (cycle : Fin 4)
    (isAlu : ∃ name precision unsigned arg,
      expression.op = .alu name precision unsigned arg)
    (singleFailed : ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression
      files.maskRegisters control.directive hasSingleLineMask control.context.group
      control.context.l2b control.context.l1b control.context.mab control.context.pe cycle
      control.context.bar0 control.context.bar1 control.context.tWord = none)
    (multipleFailed : ParsedExpr.toDirectMaskedIntegerWritesInLine? expression
      files.maskRegisters control.directive hasSingleLineMask control.context.group
      control.context.l2b control.context.l1b control.context.mab control.context.pe cycle
      control.context.bar0 control.context.bar1 control.context.tWord = none)
    (omrFailed : parsedIntegerMaskExprAccessesInLine? expression files.maskRegisters
      control.directive hasSingleLineMask control.context.pe cycle control.context.bar0
      control.context.bar1 control.context.tWord = none)
    (noWriteFailed : parsedIntegerNoWriteExprAccessesInLine? expression files.maskRegisters
      control.context.pe cycle control.context.group control.context.l2b control.context.l1b
      control.context.mab control.context.bar0 control.context.bar1 control.context.tWord = none)
    (barFailed : parsedIntegerBarExprAccessesInLine? expression files.maskRegisters
      control.directive hasSingleLineMask control.context.group control.context.l2b
      control.context.l1b control.context.mab control.context.pe cycle control.context.bar0
      control.context.bar1 control.context.tWord = none)
    (inputFailed : parsedIntegerMaskInputExprAccessesInLine? expression files.maskRegisters
      control.directive hasSingleLineMask control.context.group control.context.l2b
      control.context.l1b control.context.mab control.context.pe cycle control.context.bar0
      control.context.bar1 control.context.tWord = none)
    (memoryThenInputFailed : parsedIntegerMaskMemoryThenInputExprAccessesInLine? expression
      files.maskRegisters control.directive hasSingleLineMask control.context.group
      control.context.l2b control.context.l1b control.context.mab control.context.pe cycle
      control.context.bar0 control.context.bar1 control.context.tWord = none)
    (accesses : ParsedIntegerMaskInputThenMemoryAccesses)
    (mixedLowered : parsedIntegerMaskInputThenMemoryExprAccessesInLine? expression
      files.maskRegisters control.directive hasSingleLineMask control.context.group
      control.context.l2b control.context.l1b control.context.mab control.context.pe cycle
      control.context.bar0 control.context.bar1 control.context.tWord = some accesses)
    (flushSelection : Option PEWordSelection)
    (flushResolved : resolveFlushSelection? expression.flush files.maskRegisters cycle =
      some flushSelection)
    (readXKnown : ParsedIntegerInput.readWithForwarding files oldSlots cycle accesses.sourceX ≠
      .unknown)
    (readYKnown : ParsedIntegerInput.readWithForwarding files oldSlots cycle accesses.sourceY ≠
      .unknown) :
    prepareParsedIntegerALUExprCycle files oldSlots nextSlots expression control
      hasSingleLineMask noForward reduced cycle ≠ .unknown := by
  obtain ⟨name, precision, unsigned, arg, isAlu⟩ := isAlu
  have preparedKnown :=
    prepareParsedIntegerMaskInputThenMemoryALUWritesWithForwarding_never_unknown_of_reads
      files oldSlots cycle accesses control.directive hasSingleLineMask flushSelection reduced
      readXKnown readYKnown
  unfold prepareParsedIntegerALUExprCycle
  simp only [isAlu, singleFailed, multipleFailed, omrFailed, noWriteFailed, barFailed,
    inputFailed, memoryThenInputFailed, mixedLowered, flushResolved]
  cases prepared : prepareParsedIntegerMaskInputThenMemoryALUWritesWithForwarding
      files oldSlots cycle accesses control.directive hasSingleLineMask flushSelection reduced with
  | failure => simp [prepared]
  | unknown => exact (preparedKnown prepared).elim
  | ok writes =>
      cases noForward <;> simp [prepared, updateParsedIntegerALUForwardingCycle]

theorem prepareParsedIntegerALUExprCycle_alu_nowrite_never_unknown_of_resolved
    (files : IntegerRegisterFiles) (oldSlots nextSlots : ProofsLean.MNCore.Forwarding.Slots)
    (expression : ParsedExpr) (control : ParsedMaskExecutionControl)
    (hasSingleLineMask noForward reduced : Bool) (cycle : Fin 4)
    (isAlu : ∃ name precision unsigned arg,
      expression.op = .alu name precision unsigned arg)
    (singleLoweringFailed : ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression
      files.maskRegisters control.directive hasSingleLineMask
      control.context.group control.context.l2b control.context.l1b control.context.mab
      control.context.pe cycle control.context.bar0 control.context.bar1 control.context.tWord = none)
    (multipleLoweringFailed : ParsedExpr.toDirectMaskedIntegerWritesInLine? expression
      files.maskRegisters control.directive hasSingleLineMask
      control.context.group control.context.l2b control.context.l1b control.context.mab
      control.context.pe cycle control.context.bar0 control.context.bar1 control.context.tWord = none)
    (omrLoweringFailed : parsedIntegerMaskExprAccessesInLine? expression files.maskRegisters
      control.directive hasSingleLineMask control.context.pe cycle
      control.context.bar0 control.context.bar1 control.context.tWord = none)
    (accesses : ParsedIntegerNoWriteAccesses)
    (noWriteLowered : parsedIntegerNoWriteExprAccessesInLine? expression files.maskRegisters
      control.context.pe cycle control.context.group control.context.l2b control.context.l1b
      control.context.mab control.context.bar0 control.context.bar1 control.context.tWord =
        some accesses)
    (readXKnown : ParsedIntegerInput.readWithForwarding files oldSlots cycle accesses.sourceX ≠
      .unknown)
    (readYKnown : ParsedIntegerInput.readWithForwarding files oldSlots cycle accesses.sourceY ≠
      .unknown) :
    prepareParsedIntegerALUExprCycle files oldSlots nextSlots expression control
      hasSingleLineMask noForward reduced cycle ≠ .unknown := by
  obtain ⟨name, precision, unsigned, arg, isAlu⟩ := isAlu
  have preparedKnown := prepareParsedIntegerNoWriteALUWithForwarding_never_unknown_of_reads
    files oldSlots cycle accesses reduced readXKnown readYKnown
  unfold prepareParsedIntegerALUExprCycle
  simp only [isAlu, singleLoweringFailed, multipleLoweringFailed, omrLoweringFailed,
    noWriteLowered]
  cases prepared : prepareParsedIntegerNoWriteALUWithForwarding files oldSlots cycle
      accesses reduced with
  | failure => simp [prepared]
  | unknown => exact (preparedKnown prepared).elim
  | ok write =>
      cases noForward <;> simp [prepared, updateParsedIntegerALUForwardingCycle]

theorem prepareParsedIntegerALUExprCycle_alu_bar_never_unknown_of_resolved
    (files : IntegerRegisterFiles) (oldSlots nextSlots : ProofsLean.MNCore.Forwarding.Slots)
    (expression : ParsedExpr) (control : ParsedMaskExecutionControl)
    (hasSingleLineMask noForward reduced : Bool) (cycle : Fin 4)
    (isAlu : ∃ name precision unsigned arg,
      expression.op = .alu name precision unsigned arg)
    (singleLoweringFailed : ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression
      files.maskRegisters control.directive hasSingleLineMask
      control.context.group control.context.l2b control.context.l1b control.context.mab
      control.context.pe cycle control.context.bar0 control.context.bar1 control.context.tWord = none)
    (multipleLoweringFailed : ParsedExpr.toDirectMaskedIntegerWritesInLine? expression
      files.maskRegisters control.directive hasSingleLineMask
      control.context.group control.context.l2b control.context.l1b control.context.mab
      control.context.pe cycle control.context.bar0 control.context.bar1 control.context.tWord = none)
    (omrLoweringFailed : parsedIntegerMaskExprAccessesInLine? expression files.maskRegisters
      control.directive hasSingleLineMask control.context.pe cycle
      control.context.bar0 control.context.bar1 control.context.tWord = none)
    (noWriteLoweringFailed : parsedIntegerNoWriteExprAccessesInLine? expression
      files.maskRegisters control.context.pe cycle control.context.group control.context.l2b
      control.context.l1b control.context.mab control.context.bar0 control.context.bar1
      control.context.tWord = none)
    (accesses : ParsedIntegerBarAccesses)
    (barLowered : parsedIntegerBarExprAccessesInLine? expression files.maskRegisters
      control.directive hasSingleLineMask control.context.group control.context.l2b
      control.context.l1b control.context.mab control.context.pe cycle
      control.context.bar0 control.context.bar1 control.context.tWord = some accesses)
    (readXKnown : ParsedIntegerInput.readWithForwarding files oldSlots cycle accesses.sourceX ≠
      .unknown)
    (readYKnown : ParsedIntegerInput.readWithForwarding files oldSlots cycle accesses.sourceY ≠
      .unknown) :
    prepareParsedIntegerALUExprCycle files oldSlots nextSlots expression control
      hasSingleLineMask noForward reduced cycle ≠ .unknown := by
  obtain ⟨name, precision, unsigned, arg, isAlu⟩ := isAlu
  have preparedKnown := prepareParsedIntegerBarALUWithForwarding_never_unknown_of_reads
    files oldSlots cycle accesses reduced readXKnown readYKnown
  unfold prepareParsedIntegerALUExprCycle
  simp only [isAlu, singleLoweringFailed, multipleLoweringFailed, omrLoweringFailed,
    noWriteLoweringFailed, barLowered]
  cases prepared : prepareParsedIntegerBarALUWithForwarding files oldSlots cycle
      accesses reduced with
  | failure => simp [prepared]
  | unknown => exact (preparedKnown prepared).elim
  | ok write =>
      cases noForward <;> simp [prepared, updateParsedIntegerALUForwardingCycle]

theorem prepareParsedIntegerALUExprCycle_alu_never_unknown_of_resolved
    (files : IntegerRegisterFiles) (oldSlots nextSlots : ProofsLean.MNCore.Forwarding.Slots)
    (expression : ParsedExpr) (control : ParsedMaskExecutionControl)
    (hasSingleLineMask noForward reduced : Bool) (cycle : Fin 4)
    (isAlu : ∃ name precision unsigned arg,
      expression.op = .alu name precision unsigned arg)
    (accesses : ParsedMaskedIntegerAccesses)
    (lowered : ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression
      files.maskRegisters control.directive hasSingleLineMask
      control.context.group control.context.l2b control.context.l1b control.context.mab
      control.context.pe cycle control.context.bar0 control.context.bar1 control.context.tWord =
        some accesses)
    (readXKnown : ParsedIntegerInput.readWithForwarding files oldSlots cycle accesses.sourceX ≠
      .unknown)
    (readYKnown : ParsedIntegerInput.readWithForwarding files oldSlots cycle accesses.sourceY ≠
      .unknown) :
    prepareParsedIntegerALUExprCycle files oldSlots nextSlots expression control
      hasSingleLineMask noForward reduced cycle ≠ .unknown := by
  obtain ⟨name, precision, unsigned, arg, isAlu⟩ := isAlu
  unfold prepareParsedIntegerALUExprCycle
  simp only [isAlu, lowered]
  have preparedKnown := prepareParsedMaskedWriteWithForwarding_never_unknown_of_reads
    files oldSlots cycle accesses reduced readXKnown readYKnown
  cases prepared : prepareParsedMaskedWriteWithForwarding files oldSlots cycle accesses reduced with
  | failure => simp [isAlu, lowered, prepared]
  | unknown => exact (preparedKnown prepared).elim
  | ok write =>
      cases noForward <;>
        simp [isAlu, lowered, prepared, updateParsedIntegerALUForwardingCycle]

theorem prepareParsedIntegerALUExprCycle_alu_never_unknown_of_multiple_destinations_lowered
    (files : IntegerRegisterFiles) (oldSlots nextSlots : ProofsLean.MNCore.Forwarding.Slots)
    (expression : ParsedExpr) (control : ParsedMaskExecutionControl)
    (hasSingleLineMask noForward reduced : Bool) (cycle : Fin 4)
    (isAlu : ∃ name precision unsigned arg,
      expression.op = .alu name precision unsigned arg)
    (singleLoweringFailed : ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression
      files.maskRegisters control.directive hasSingleLineMask
      control.context.group control.context.l2b control.context.l1b control.context.mab
      control.context.pe cycle control.context.bar0 control.context.bar1 control.context.tWord =
        none)
    (access : ParsedMaskedIntegerAccesses)
    (rest : List ParsedMaskedIntegerAccesses)
    (multipleLowering : ParsedExpr.toDirectMaskedIntegerWritesInLine? expression
      files.maskRegisters control.directive hasSingleLineMask
      control.context.group control.context.l2b control.context.l1b control.context.mab
      control.context.pe cycle control.context.bar0 control.context.bar1 control.context.tWord =
        some (access :: rest))
    (readXKnown : ParsedIntegerInput.readWithForwarding files oldSlots cycle access.sourceX ≠
      .unknown)
    (readYKnown : ParsedIntegerInput.readWithForwarding files oldSlots cycle access.sourceY ≠
      .unknown) :
    prepareParsedIntegerALUExprCycle files oldSlots nextSlots expression control
      hasSingleLineMask noForward reduced cycle ≠ .unknown := by
  obtain ⟨name, precision, unsigned, arg, isAlu⟩ := isAlu
  have headKnown := prepareParsedMaskedWriteWithForwarding_never_unknown_of_reads
    files oldSlots cycle access reduced readXKnown readYKnown
  unfold prepareParsedIntegerALUExprCycle
  simp only [isAlu, singleLoweringFailed, multipleLowering]
  cases head : prepareParsedMaskedWriteWithForwarding files oldSlots cycle access reduced with
  | failure => simp [head]
  | unknown => exact (headKnown head).elim
  | ok write =>
      cases noForward <;>
        simp [head, replicatePreparedIntegerResult, updateParsedIntegerALUForwardingCycle]

theorem prepareParsedIntegerALUExprCycle_alu_never_unknown_of_multiple_destinations_and_slots_resolved
    (files : IntegerRegisterFiles) (oldSlots nextSlots : ProofsLean.MNCore.Forwarding.Slots)
    (expression : ParsedExpr) (control : ParsedMaskExecutionControl)
    (hasSingleLineMask noForward reduced : Bool) (cycle : Fin 4)
    (isAlu : ∃ name precision unsigned arg,
      expression.op = .alu name precision unsigned arg)
    (singleLoweringFailed : ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression
      files.maskRegisters control.directive hasSingleLineMask
      control.context.group control.context.l2b control.context.l1b control.context.mab
      control.context.pe cycle control.context.bar0 control.context.bar1 control.context.tWord =
        none)
    (access : ParsedMaskedIntegerAccesses)
    (rest : List ParsedMaskedIntegerAccesses)
    (multipleLowering : ParsedExpr.toDirectMaskedIntegerWritesInLine? expression
      files.maskRegisters control.directive hasSingleLineMask
      control.context.group control.context.l2b control.context.l1b control.context.mab
      control.context.pe cycle control.context.bar0 control.context.bar1 control.context.tWord =
        some (access :: rest))
    (slotsResolved : ∀ unit, oldSlots unit cycle ≠ .unknown) :
    prepareParsedIntegerALUExprCycle files oldSlots nextSlots expression control
      hasSingleLineMask noForward reduced cycle ≠ .unknown := by
  have readXKnown := ParsedIntegerInput.readWithForwarding_never_unknown_of_slots_resolved
    files oldSlots cycle access.sourceX slotsResolved
  have readYKnown := ParsedIntegerInput.readWithForwarding_never_unknown_of_slots_resolved
    files oldSlots cycle access.sourceY slotsResolved
  exact prepareParsedIntegerALUExprCycle_alu_never_unknown_of_multiple_destinations_lowered
    files oldSlots nextSlots expression control hasSingleLineMask noForward reduced cycle isAlu
    singleLoweringFailed access rest multipleLowering readXKnown readYKnown

theorem prepareParsedIntegerALUExprCycle_alu_never_unknown_of_lowered_and_slots_resolved
    (files : IntegerRegisterFiles) (oldSlots nextSlots : ProofsLean.MNCore.Forwarding.Slots)
    (expression : ParsedExpr) (control : ParsedMaskExecutionControl)
    (hasSingleLineMask noForward reduced : Bool) (cycle : Fin 4)
    (isAlu : ∃ name precision unsigned arg,
      expression.op = .alu name precision unsigned arg)
    (accesses : ParsedMaskedIntegerAccesses)
    (lowered : ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression
      files.maskRegisters control.directive hasSingleLineMask
      control.context.group control.context.l2b control.context.l1b control.context.mab
      control.context.pe cycle control.context.bar0 control.context.bar1 control.context.tWord =
        some accesses)
    (slotsResolved : ∀ unit, oldSlots unit cycle ≠ .unknown) :
    prepareParsedIntegerALUExprCycle files oldSlots nextSlots expression control
      hasSingleLineMask noForward reduced cycle ≠ .unknown := by
  have readXKnown := ParsedIntegerInput.readWithForwarding_never_unknown_of_slots_resolved
    files oldSlots cycle accesses.sourceX slotsResolved
  have readYKnown := ParsedIntegerInput.readWithForwarding_never_unknown_of_slots_resolved
    files oldSlots cycle accesses.sourceY slotsResolved
  exact prepareParsedIntegerALUExprCycle_alu_never_unknown_of_resolved files oldSlots
    nextSlots expression control hasSingleLineMask noForward reduced cycle isAlu accesses
    lowered readXKnown readYKnown

theorem prepareParsedIntegerALUExprCycle_constant_never_unknown_of_lowered
    (files : IntegerRegisterFiles) (oldSlots nextSlots : ProofsLean.MNCore.Forwarding.Slots)
    (expression : ParsedExpr) (control : ParsedMaskExecutionControl)
    (hasSingleLineMask noForward reduced : Bool) (cycle : Fin 4)
    (isConstant : expression.op = .zero ∨
      ∃ payload sparse, expression.op = .immediate payload sparse)
    (targets : List ParsedConstantDestination)
    (lowered : ParsedExpr.toDirectMaskedConstantWrites? expression files.maskRegisters
      control.directive hasSingleLineMask control.context.group control.context.l2b
      control.context.l1b control.context.mab control.context.pe cycle
      control.context.bar0 control.context.bar1 control.context.tWord = some targets) :
    prepareParsedIntegerALUExprCycle files oldSlots nextSlots expression control
      hasSingleLineMask noForward reduced cycle ≠ .unknown := by
  have targetReadsKnown := ParsedExpr.toDirectMaskedConstantWrites_reads_known expression files
    files.maskRegisters control.directive hasSingleLineMask control.context.group
    control.context.l2b control.context.l1b control.context.mab control.context.pe cycle
    control.context.bar0 control.context.bar1 control.context.tWord isConstant targets lowered
  have targetsKnown := prepareParsedMaskedConstantWrites_never_unknown_of_reads
    files cycle targets targetReadsKnown
  obtain ⟨flushSelection, flushResolved⟩ := resolveFlushSelection?_always_resolves
    expression.flush files.maskRegisters cycle
  rcases isConstant with isZero | ⟨payload, sparse, isImmediate⟩
  · unfold prepareParsedIntegerALUExprCycle
    simp only [isZero, lowered]
    cases prepared : prepareParsedMaskedConstantWrites files cycle targets with
    | failure => simp [prepared]
    | unknown => exact (targetsKnown prepared).elim
    | ok destinationWrites =>
        rw [flushResolved]
        cases noForward <;>
          simp [updateParsedIntegerALUForwardingCycle, ParsedOp.executionRequest]
  · unfold prepareParsedIntegerALUExprCycle
    simp only [isImmediate, lowered]
    cases prepared : prepareParsedMaskedConstantWrites files cycle targets with
    | failure => simp [prepared]
    | unknown => exact (targetsKnown prepared).elim
    | ok destinationWrites =>
        rw [flushResolved]
        cases noForward <;>
          simp [updateParsedIntegerALUForwardingCycle, ParsedOp.executionRequest]

/-- Accumulate integer producer writes and forwarding values over an explicit
cycle list. -/
def prepareParsedIntegerALUCycles (files : IntegerRegisterFiles)
    (oldSlots : ProofsLean.MNCore.Forwarding.Slots) (expression : ParsedExpr)
    (control : ParsedMaskExecutionControl) (hasSingleLineMask noForward reduced : Bool) :
    List (Fin 4) → List PreparedParsedMaskedWrite →
      ProofsLean.MNCore.Forwarding.Slots →
      ProofsLean.StepResult
        (List PreparedParsedMaskedWrite × ProofsLean.MNCore.Forwarding.Slots)
  | [], writes, nextSlots => .ok (writes, nextSlots)
  | cycle :: rest, writes, nextSlots =>
      match prepareParsedIntegerALUExprCycle files oldSlots nextSlots expression control
          hasSingleLineMask noForward reduced cycle with
      | .failure => .failure
      | .unknown => .unknown
      | .ok (cycleWrites, cycleSlots) =>
          prepareParsedIntegerALUCycles files oldSlots expression control
            hasSingleLineMask noForward reduced rest (writes ++ cycleWrites) cycleSlots

/-- Prepare one parsed integer ALU expression for all four PE cycles. Each
cycle reads the same pre-issue register files and forwarding slots; only the
accumulated output slots change. This preserves issue-line read-before-write. -/
def prepareParsedIntegerALUExprCycles (files : IntegerRegisterFiles)
    (oldSlots : ProofsLean.MNCore.Forwarding.Slots)
    (initialOutputSlots : ProofsLean.MNCore.Forwarding.Slots)
    (expression : ParsedExpr) (control : ParsedMaskExecutionControl)
    (hasSingleLineMask noForward reduced : Bool) :
    ProofsLean.StepResult
      (List PreparedParsedMaskedWrite × ProofsLean.MNCore.Forwarding.Slots) :=
  prepareParsedIntegerALUCycles files oldSlots expression control hasSingleLineMask
    noForward reduced parsedIntegerALUCycles [] initialOutputSlots

theorem prepareParsedIntegerALUCycles_never_unknown
    (files : IntegerRegisterFiles) (oldSlots : ProofsLean.MNCore.Forwarding.Slots)
    (expression : ParsedExpr) (control : ParsedMaskExecutionControl)
    (hasSingleLineMask noForward reduced : Bool) (cycles : List (Fin 4))
    (writes : List PreparedParsedMaskedWrite)
    (nextSlots : ProofsLean.MNCore.Forwarding.Slots)
    (known : ∀ cycle, cycle ∈ cycles → ∀ outputSlots,
      prepareParsedIntegerALUExprCycle files oldSlots outputSlots expression control
        hasSingleLineMask noForward reduced cycle ≠ .unknown) :
    prepareParsedIntegerALUCycles files oldSlots expression control hasSingleLineMask
      noForward reduced cycles writes nextSlots ≠ .unknown := by
  induction cycles generalizing writes nextSlots with
  | nil => simp [prepareParsedIntegerALUCycles]
  | cons cycle rest ih =>
      have cycleKnown := known cycle (by simp) nextSlots
      cases result : prepareParsedIntegerALUExprCycle files oldSlots nextSlots expression
          control hasSingleLineMask noForward reduced cycle with
      | failure => simp [prepareParsedIntegerALUCycles, result]
      | unknown => exact (cycleKnown result).elim
      | ok cycleResult =>
          simp only [prepareParsedIntegerALUCycles, result]
          apply ih
          intro nextCycle member outputSlots
          exact known nextCycle (by simp [member]) outputSlots

theorem prepareParsedIntegerALUExprCycles_never_unknown
    (files : IntegerRegisterFiles) (oldSlots initialOutputSlots :
      ProofsLean.MNCore.Forwarding.Slots) (expression : ParsedExpr)
    (control : ParsedMaskExecutionControl) (hasSingleLineMask noForward reduced : Bool)
    (known : ∀ cycle, cycle ∈ parsedIntegerALUCycles → ∀ outputSlots,
      prepareParsedIntegerALUExprCycle files oldSlots outputSlots expression control
        hasSingleLineMask noForward reduced cycle ≠ .unknown) :
    prepareParsedIntegerALUExprCycles files oldSlots initialOutputSlots expression control
      hasSingleLineMask noForward reduced ≠ .unknown := by
  exact prepareParsedIntegerALUCycles_never_unknown files oldSlots expression control
    hasSingleLineMask noForward reduced parsedIntegerALUCycles [] initialOutputSlots known

/-- Four-cycle execution of one integer ALU expression, including its
cycle-indexed `aluf` outputs. Other expressions and producer units remain
outside this transition. -/
def parsedIntegerALUExprFourCycleStep (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots)
    (expression : ParsedExpr) (control : ParsedMaskExecutionControl)
    (hasSingleLineMask noForward reduced : Bool) :
    ProofsLean.StepResult (IntegerRegisterFiles × ProofsLean.MNCore.Forwarding.Slots) :=
  match prepareParsedIntegerALUExprCycles files slots slots expression control
      hasSingleLineMask noForward reduced with
  | .failure => .failure
  | .unknown => .unknown
  | .ok (writes, nextSlots) =>
      .ok (commitParsedMaskedWrites files writes, nextSlots)

theorem parsedIntegerALUExprFourCycleStep_never_unknown
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (expression : ParsedExpr) (control : ParsedMaskExecutionControl)
    (hasSingleLineMask noForward reduced : Bool)
    (known : ∀ cycle, cycle ∈ parsedIntegerALUCycles → ∀ outputSlots,
      prepareParsedIntegerALUExprCycle files slots outputSlots expression control
        hasSingleLineMask noForward reduced cycle ≠ .unknown) :
    parsedIntegerALUExprFourCycleStep files slots expression control
      hasSingleLineMask noForward reduced ≠ .unknown := by
  unfold parsedIntegerALUExprFourCycleStep
  cases result : prepareParsedIntegerALUExprCycles files slots slots expression control
      hasSingleLineMask noForward reduced with
  | failure => simp [result]
  | unknown =>
      exact (prepareParsedIntegerALUExprCycles_never_unknown files slots slots expression
        control hasSingleLineMask noForward reduced known result).elim
  | ok prepared => simp [result]

theorem parsedIntegerALUExprFourCycleStep_alu_never_unknown_of_resolved
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (expression : ParsedExpr) (control : ParsedMaskExecutionControl)
    (hasSingleLineMask noForward reduced : Bool)
    (isAlu : ∃ name precision unsigned arg,
      expression.op = .alu name precision unsigned arg)
    (resolved : ∀ cycle, cycle ∈ parsedIntegerALUCycles →
      ∃ accesses,
        ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression files.maskRegisters
          control.directive hasSingleLineMask control.context.group control.context.l2b
          control.context.l1b control.context.mab control.context.pe cycle
          control.context.bar0 control.context.bar1 control.context.tWord = some accesses ∧
        ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX ≠ .unknown ∧
        ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY ≠ .unknown) :
    parsedIntegerALUExprFourCycleStep files slots expression control
      hasSingleLineMask noForward reduced ≠ .unknown := by
  apply parsedIntegerALUExprFourCycleStep_never_unknown
  intro cycle member outputSlots
  obtain ⟨accesses, lowered, readXKnown, readYKnown⟩ := resolved cycle member
  exact prepareParsedIntegerALUExprCycle_alu_never_unknown_of_resolved files slots
    outputSlots expression control hasSingleLineMask noForward reduced cycle isAlu accesses
    lowered readXKnown readYKnown

theorem parsedIntegerALUExprFourCycleStep_alu_never_unknown_of_lowered_and_slots_resolved
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (expression : ParsedExpr) (control : ParsedMaskExecutionControl)
    (hasSingleLineMask noForward reduced : Bool)
    (isAlu : ∃ name precision unsigned arg,
      expression.op = .alu name precision unsigned arg)
    (lowered : ∀ cycle, cycle ∈ parsedIntegerALUCycles →
      ∃ accesses,
        ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression files.maskRegisters
          control.directive hasSingleLineMask control.context.group control.context.l2b
          control.context.l1b control.context.mab control.context.pe cycle
          control.context.bar0 control.context.bar1 control.context.tWord = some accesses)
    (slotsResolved : ∀ cycle, cycle ∈ parsedIntegerALUCycles → ∀ unit,
      slots unit cycle ≠ .unknown) :
    parsedIntegerALUExprFourCycleStep files slots expression control
      hasSingleLineMask noForward reduced ≠ .unknown := by
  apply parsedIntegerALUExprFourCycleStep_never_unknown
  intro cycle member outputSlots
  obtain ⟨accesses, accessesLowered⟩ := lowered cycle member
  exact prepareParsedIntegerALUExprCycle_alu_never_unknown_of_lowered_and_slots_resolved
    files slots outputSlots expression control hasSingleLineMask noForward reduced cycle isAlu
    accesses accessesLowered (slotsResolved cycle member)

theorem parsedIntegerALUExprFourCycleStep_constant_never_unknown_of_lowered
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (expression : ParsedExpr) (control : ParsedMaskExecutionControl)
    (hasSingleLineMask noForward reduced : Bool)
    (isConstant : expression.op = .zero ∨
      ∃ payload sparse, expression.op = .immediate payload sparse)
    (resolved : ∀ cycle, cycle ∈ parsedIntegerALUCycles →
      ∃ targets,
        ParsedExpr.toDirectMaskedConstantWrites? expression files.maskRegisters
          control.directive hasSingleLineMask control.context.group control.context.l2b
          control.context.l1b control.context.mab control.context.pe cycle
          control.context.bar0 control.context.bar1 control.context.tWord = some targets) :
    parsedIntegerALUExprFourCycleStep files slots expression control
      hasSingleLineMask noForward reduced ≠ .unknown := by
  apply parsedIntegerALUExprFourCycleStep_never_unknown
  intro cycle member outputSlots
  obtain ⟨targets, lowered⟩ := resolved cycle member
  exact prepareParsedIntegerALUExprCycle_constant_never_unknown_of_lowered files slots
    outputSlots expression control hasSingleLineMask noForward reduced cycle isConstant targets
    lowered

/-- Four-cycle issue-line transition for integer ALU, zero, and immediate
producers. All
expressions read the same old files and slots. Writes are accumulated in
expression-major, then cycle-major order, matching the executor's per-output
write loop. Repeated ALU producers overwrite the same cycle slot in source
order, so the last producer wins. -/
def prepareParsedALUProducerLineCycles (files : IntegerRegisterFiles)
    (oldSlots : ProofsLean.MNCore.Forwarding.Slots)
    (expressions : List ParsedExpr) (control : ParsedMaskExecutionControl)
    (hasSingleLineMask noForward reduced : Bool) :
    ProofsLean.StepResult
      (List PreparedParsedMaskedWrite × ProofsLean.MNCore.Forwarding.Slots) :=
  let rec prepare (remaining : List ParsedExpr)
      (writes : List PreparedParsedMaskedWrite)
      (nextSlots : ProofsLean.MNCore.Forwarding.Slots) :=
    match remaining with
    | [] => ProofsLean.StepResult.ok (writes, nextSlots)
    | expression :: rest =>
        match expression.op with
        | .wait _ | .noforward => prepare rest writes nextSlots
        | .alu .. | .zero | .immediate .. =>
            match prepareParsedIntegerALUExprCycles files oldSlots nextSlots expression
                control hasSingleLineMask noForward reduced with
            | .failure => ProofsLean.StepResult.failure
            | .unknown => ProofsLean.StepResult.unknown
            | .ok (expressionWrites, expressionSlots) =>
                prepare rest (writes ++ expressionWrites) expressionSlots
        | _ => ProofsLean.StepResult.unknown
  prepare expressions [] oldSlots

def parsedALUProducerLineFourCycleStep (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots)
    (expressions : List ParsedExpr) (control : ParsedMaskExecutionControl)
    (reduced : Bool) :
    ProofsLean.StepResult (IntegerRegisterFiles × ProofsLean.MNCore.Forwarding.Slots) :=
  let hasSingleLineMask := expressions.any parsedExprHasSingleLineWriteMask
  let noForward := expressions.any fun expression =>
    match expression.op with
    | .noforward => true
    | _ => false
  match prepareParsedALUProducerLineCycles files slots expressions control
      hasSingleLineMask noForward reduced with
  | .failure => .failure
  | .unknown => .unknown
  | .ok (writes, nextSlots) =>
      .ok (commitParsedMaskedWrites files writes, nextSlots)

/-- Issue-checked entrypoint for the currently modeled ALU/constant line
subset. A line rejected by the local PE issue checker is kept unresolved;
the checker is not claimed to cover parser or assembler legality. -/
noncomputable def parsedIssueCheckedALUProducerLineFourCycleStep (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots)
    (expressions : List ParsedExpr) (control : ParsedMaskExecutionControl)
    (reduced : Bool) :
    ProofsLean.StepResult (IntegerRegisterFiles × ProofsLean.MNCore.Forwarding.Slots) :=
  if checkParsedLine expressions then
    parsedALUProducerLineFourCycleStep files slots expressions control reduced
  else .unknown

theorem parsedIssueCheckedALUProducerLineFourCycleStep_accepted
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (expressions : List ParsedExpr) (control : ParsedMaskExecutionControl)
    (reduced : Bool)
    (accepted : checkParsedLine expressions = true) :
    parsedIssueCheckedALUProducerLineFourCycleStep files slots expressions control reduced =
      parsedALUProducerLineFourCycleStep files slots expressions control reduced ∧
        LegalParsedLine expressions := by
  constructor
  · simp [parsedIssueCheckedALUProducerLineFourCycleStep, accepted]
  · exact parsed_check_sound expressions accepted

theorem parsedIssueCheckedALUProducerLineFourCycleStep_rejects
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (expressions : List ParsedExpr) (control : ParsedMaskExecutionControl)
    (reduced : Bool)
    (rejected : checkParsedLine expressions = false) :
    parsedIssueCheckedALUProducerLineFourCycleStep files slots expressions control reduced =
      .unknown := by
  simp [parsedIssueCheckedALUProducerLineFourCycleStep, rejected]

/-- Four-cycle line execution for the parsed integer ALU/constant and matrix
read producers. Every expression reads pre-issue PE memory and matrix words;
forwarding outputs accumulate by expression order, and writes commit at end. -/
def prepareParsedIntegerMatrixReadLineExpression (files : IntegerRegisterFiles)
    (oldSlots nextSlots : ProofsLean.MNCore.Forwarding.Slots) (store : ParsedMatrixReadStore)
    (expression : ParsedExpr) (control : ParsedMaskExecutionControl)
    (hasSingleLineMask noForward reduced : Bool) :
    ProofsLean.StepResult (List PreparedParsedMaskedWrite ×
      ProofsLean.MNCore.Forwarding.Slots × List (Bool × BitVec 12)) :=
  match expression.op with
  | .wait _ | .noforward => .ok ([], nextSlots, [])
  | .alu .. | .zero | .immediate .. =>
      match prepareParsedIntegerALUExprCycles files oldSlots nextSlots expression
          control hasSingleLineMask noForward reduced with
      | .failure => .failure
      | .unknown => .unknown
      | .ok (writes, outputSlots) =>
          .ok (writes, outputSlots, parsedIntegerALUBarUpdates expression writes)
  | .matrixRead .. =>
      match prepareParsedMatrixReadExprCycles files nextSlots store expression
          control.directive hasSingleLineMask noForward control.context with
      | .failure => .failure
      | .unknown => .unknown
      | .ok (writes, outputSlots, barUpdates) => .ok (writes, outputSlots, barUpdates)
  | _ => .unknown

theorem prepareParsedIntegerMatrixReadLineExpression_alu_never_unknown_of_lowered
    (files : IntegerRegisterFiles) (oldSlots nextSlots : ProofsLean.MNCore.Forwarding.Slots)
    (store : ParsedMatrixReadStore) (expression : ParsedExpr)
    (control : ParsedMaskExecutionControl) (hasSingleLineMask noForward reduced : Bool)
    (isAlu : ∃ name precision unsigned arg,
      expression.op = .alu name precision unsigned arg)
    (lowered : ∀ cycle, cycle ∈ parsedIntegerALUCycles → ∃ accesses,
      ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression files.maskRegisters
        control.directive hasSingleLineMask control.context.group control.context.l2b
        control.context.l1b control.context.mab control.context.pe cycle
        control.context.bar0 control.context.bar1 control.context.tWord = some accesses)
    (slotsResolved : ∀ cycle, cycle ∈ parsedIntegerALUCycles → ∀ unit,
      oldSlots unit cycle ≠ .unknown) :
    prepareParsedIntegerMatrixReadLineExpression files oldSlots nextSlots store expression
      control hasSingleLineMask noForward reduced ≠ .unknown := by
  obtain ⟨name, precision, unsigned, arg, operation⟩ := isAlu
  have cycleKnown : ∀ cycle, cycle ∈ parsedIntegerALUCycles → ∀ outputSlots,
      prepareParsedIntegerALUExprCycle files oldSlots outputSlots expression control
        hasSingleLineMask noForward reduced cycle ≠ .unknown := by
    intro cycle member outputSlots
    obtain ⟨accesses, accessesLowered⟩ := lowered cycle member
    exact prepareParsedIntegerALUExprCycle_alu_never_unknown_of_lowered_and_slots_resolved
      files oldSlots outputSlots expression control hasSingleLineMask noForward reduced cycle
      ⟨name, precision, unsigned, arg, operation⟩ accesses accessesLowered
      (slotsResolved cycle member)
  have cyclesKnown := prepareParsedIntegerALUExprCycles_never_unknown files oldSlots nextSlots
    expression control hasSingleLineMask noForward reduced cycleKnown
  unfold prepareParsedIntegerMatrixReadLineExpression
  simp only [operation]
  cases result : prepareParsedIntegerALUExprCycles files oldSlots nextSlots expression control
      hasSingleLineMask noForward reduced with
  | failure => simp [result]
  | unknown => exact (cyclesKnown result).elim
  | ok prepared => simp [result]

theorem prepareParsedIntegerMatrixReadLineExpression_constant_never_unknown_of_lowered
    (files : IntegerRegisterFiles) (oldSlots nextSlots : ProofsLean.MNCore.Forwarding.Slots)
    (store : ParsedMatrixReadStore) (expression : ParsedExpr)
    (control : ParsedMaskExecutionControl) (hasSingleLineMask noForward reduced : Bool)
    (isConstant : expression.op = .zero ∨
      ∃ payload sparse, expression.op = .immediate payload sparse)
    (lowered : ∀ cycle, cycle ∈ parsedIntegerALUCycles → ∃ targets,
      ParsedExpr.toDirectMaskedConstantWrites? expression files.maskRegisters
        control.directive hasSingleLineMask control.context.group control.context.l2b
        control.context.l1b control.context.mab control.context.pe cycle
        control.context.bar0 control.context.bar1 control.context.tWord = some targets) :
    prepareParsedIntegerMatrixReadLineExpression files oldSlots nextSlots store expression
      control hasSingleLineMask noForward reduced ≠ .unknown := by
  have cycleKnown : ∀ cycle, cycle ∈ parsedIntegerALUCycles → ∀ outputSlots,
      prepareParsedIntegerALUExprCycle files oldSlots outputSlots expression control
        hasSingleLineMask noForward reduced cycle ≠ .unknown := by
    intro cycle member outputSlots
    obtain ⟨targets, targetsLowered⟩ := lowered cycle member
    exact prepareParsedIntegerALUExprCycle_constant_never_unknown_of_lowered files oldSlots
      outputSlots expression control hasSingleLineMask noForward reduced cycle isConstant targets
      targetsLowered
  have cyclesKnown := prepareParsedIntegerALUExprCycles_never_unknown files oldSlots nextSlots
    expression control hasSingleLineMask noForward reduced cycleKnown
  unfold prepareParsedIntegerMatrixReadLineExpression
  rcases isConstant with isZero | ⟨payload, sparse, isImmediate⟩
  · simp only [isZero]
    cases result : prepareParsedIntegerALUExprCycles files oldSlots nextSlots expression control
        hasSingleLineMask noForward reduced with
    | failure => simp [result]
    | unknown => exact (cyclesKnown result).elim
    | ok prepared => simp [result]
  · simp only [isImmediate]
    cases result : prepareParsedIntegerALUExprCycles files oldSlots nextSlots expression control
        hasSingleLineMask noForward reduced with
    | failure => simp [result]
    | unknown => exact (cyclesKnown result).elim
    | ok prepared => simp [result]

theorem prepareParsedIntegerMatrixReadLineExpression_matrixRead_never_unknown_of_lowered
    (files : IntegerRegisterFiles) (oldSlots nextSlots : ProofsLean.MNCore.Forwarding.Slots)
    (store : ParsedMatrixReadStore) (expression : ParsedExpr)
    (control : ParsedMaskExecutionControl) (hasSingleLineMask noForward reduced : Bool)
    (isMatrixRead : ∃ precision, expression.op = .matrixRead precision)
    (lowered : ∀ cycle, cycle ∈ parsedMatrixReadCycles → ∃ accesses,
      ParsedExpr.toDirectMatrixReadAccesses? expression files.maskRegisters
        control.directive hasSingleLineMask { control.context with cycle := cycle } =
          some accesses) :
    prepareParsedIntegerMatrixReadLineExpression files oldSlots nextSlots store expression
      control hasSingleLineMask noForward reduced ≠ .unknown := by
  have cycleKnown : ∀ cycle, cycle ∈ parsedMatrixReadCycles → ∀ outputSlots,
      prepareParsedMatrixReadCycle files outputSlots store expression control.directive
        hasSingleLineMask noForward { control.context with cycle := cycle } ≠ .unknown := by
    intro cycle member outputSlots
    obtain ⟨accesses, accessesLowered⟩ := lowered cycle member
    obtain ⟨flushSelection, flushResolved⟩ := resolveFlushSelection?_always_resolves
      expression.flush files.maskRegisters cycle
    exact prepareParsedMatrixReadCycle_never_unknown_of_resolved files outputSlots store
      expression control.directive hasSingleLineMask noForward
      { control.context with cycle := cycle } accesses flushSelection accessesLowered flushResolved
  have cyclesKnown := prepareParsedMatrixReadExprCycles_never_unknown files nextSlots store
    expression control.directive hasSingleLineMask noForward control.context cycleKnown
  obtain ⟨precision, operation⟩ := isMatrixRead
  unfold prepareParsedIntegerMatrixReadLineExpression
  simp only [operation]
  cases result : prepareParsedMatrixReadExprCycles files nextSlots store expression
      control.directive hasSingleLineMask noForward control.context with
  | failure => simp [result]
  | unknown => exact (cyclesKnown result).elim
  | ok prepared => simp [result]

def parsedIntegerMatrixReadLineExpressionReady (files : IntegerRegisterFiles)
    (oldSlots : ProofsLean.MNCore.Forwarding.Slots) (expression : ParsedExpr)
    (control : ParsedMaskExecutionControl) (hasSingleLineMask : Bool) : Prop :=
  match expression.op with
  | .alu .. =>
      (∀ cycle, cycle ∈ parsedIntegerALUCycles →
        (∃ accesses,
          ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression files.maskRegisters
            control.directive hasSingleLineMask control.context.group control.context.l2b
            control.context.l1b control.context.mab control.context.pe cycle
            control.context.bar0 control.context.bar1 control.context.tWord = some accesses) ∨
        (ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression files.maskRegisters
            control.directive hasSingleLineMask control.context.group control.context.l2b
            control.context.l1b control.context.mab control.context.pe cycle
            control.context.bar0 control.context.bar1 control.context.tWord = none ∧
          ∃ access rest,
            ParsedExpr.toDirectMaskedIntegerWritesInLine? expression files.maskRegisters
              control.directive hasSingleLineMask control.context.group control.context.l2b
              control.context.l1b control.context.mab control.context.pe cycle
              control.context.bar0 control.context.bar1 control.context.tWord =
                some (access :: rest)) ∨
        (ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression files.maskRegisters
            control.directive hasSingleLineMask control.context.group control.context.l2b
            control.context.l1b control.context.mab control.context.pe cycle
            control.context.bar0 control.context.bar1 control.context.tWord = none ∧
          ParsedExpr.toDirectMaskedIntegerWritesInLine? expression files.maskRegisters
            control.directive hasSingleLineMask control.context.group control.context.l2b
            control.context.l1b control.context.mab control.context.pe cycle
            control.context.bar0 control.context.bar1 control.context.tWord = none ∧
          ∃ accesses flushSelection,
            parsedIntegerMaskExprAccessesInLine? expression files.maskRegisters
              control.directive hasSingleLineMask control.context.pe cycle
              control.context.bar0 control.context.bar1 control.context.tWord = some accesses ∧
            resolveFlushSelection? expression.flush files.maskRegisters cycle =
              some flushSelection) ∨
        (ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression files.maskRegisters
            control.directive hasSingleLineMask control.context.group control.context.l2b
            control.context.l1b control.context.mab control.context.pe cycle
            control.context.bar0 control.context.bar1 control.context.tWord = none ∧
          ParsedExpr.toDirectMaskedIntegerWritesInLine? expression files.maskRegisters
            control.directive hasSingleLineMask control.context.group control.context.l2b
            control.context.l1b control.context.mab control.context.pe cycle
            control.context.bar0 control.context.bar1 control.context.tWord = none ∧
          parsedIntegerMaskExprAccessesInLine? expression files.maskRegisters
            control.directive hasSingleLineMask control.context.pe cycle
            control.context.bar0 control.context.bar1 control.context.tWord = none ∧
          ∃ accesses,
            parsedIntegerNoWriteExprAccessesInLine? expression files.maskRegisters
              control.context.pe cycle control.context.group control.context.l2b
              control.context.l1b control.context.mab control.context.bar0
              control.context.bar1 control.context.tWord = some accesses) ∨
        (ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression files.maskRegisters
            control.directive hasSingleLineMask control.context.group control.context.l2b
            control.context.l1b control.context.mab control.context.pe cycle
            control.context.bar0 control.context.bar1 control.context.tWord = none ∧
          ParsedExpr.toDirectMaskedIntegerWritesInLine? expression files.maskRegisters
            control.directive hasSingleLineMask control.context.group control.context.l2b
            control.context.l1b control.context.mab control.context.pe cycle
            control.context.bar0 control.context.bar1 control.context.tWord = none ∧
          parsedIntegerMaskExprAccessesInLine? expression files.maskRegisters
            control.directive hasSingleLineMask control.context.pe cycle
            control.context.bar0 control.context.bar1 control.context.tWord = none ∧
          parsedIntegerNoWriteExprAccessesInLine? expression files.maskRegisters
            control.context.pe cycle control.context.group control.context.l2b
            control.context.l1b control.context.mab control.context.bar0
            control.context.bar1 control.context.tWord = none ∧
          ∃ accesses,
            parsedIntegerBarExprAccessesInLine? expression files.maskRegisters
              control.directive hasSingleLineMask control.context.group control.context.l2b
              control.context.l1b control.context.mab control.context.pe cycle
              control.context.bar0 control.context.bar1 control.context.tWord = some accesses) ∨
        (ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression files.maskRegisters
            control.directive hasSingleLineMask control.context.group control.context.l2b
            control.context.l1b control.context.mab control.context.pe cycle
            control.context.bar0 control.context.bar1 control.context.tWord = none ∧
          ParsedExpr.toDirectMaskedIntegerWritesInLine? expression files.maskRegisters
            control.directive hasSingleLineMask control.context.group control.context.l2b
            control.context.l1b control.context.mab control.context.pe cycle
            control.context.bar0 control.context.bar1 control.context.tWord = none ∧
          parsedIntegerMaskExprAccessesInLine? expression files.maskRegisters
            control.directive hasSingleLineMask control.context.pe cycle
            control.context.bar0 control.context.bar1 control.context.tWord = none ∧
          parsedIntegerNoWriteExprAccessesInLine? expression files.maskRegisters
            control.context.pe cycle control.context.group control.context.l2b
            control.context.l1b control.context.mab control.context.bar0
            control.context.bar1 control.context.tWord = none ∧
          parsedIntegerBarExprAccessesInLine? expression files.maskRegisters
            control.directive hasSingleLineMask control.context.group control.context.l2b
            control.context.l1b control.context.mab control.context.pe cycle
            control.context.bar0 control.context.bar1 control.context.tWord = none ∧
          ∃ accesses flushSelection,
            parsedIntegerMaskInputExprAccessesInLine? expression files.maskRegisters
              control.directive hasSingleLineMask control.context.group control.context.l2b
              control.context.l1b control.context.mab control.context.pe cycle
              control.context.bar0 control.context.bar1 control.context.tWord = some accesses ∧
            resolveFlushSelection? expression.flush files.maskRegisters cycle =
              some flushSelection) ∨
        (ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression files.maskRegisters
            control.directive hasSingleLineMask control.context.group control.context.l2b
            control.context.l1b control.context.mab control.context.pe cycle
            control.context.bar0 control.context.bar1 control.context.tWord = none ∧
          ParsedExpr.toDirectMaskedIntegerWritesInLine? expression files.maskRegisters
            control.directive hasSingleLineMask control.context.group control.context.l2b
            control.context.l1b control.context.mab control.context.pe cycle
            control.context.bar0 control.context.bar1 control.context.tWord = none ∧
          parsedIntegerMaskExprAccessesInLine? expression files.maskRegisters
            control.directive hasSingleLineMask control.context.pe cycle
            control.context.bar0 control.context.bar1 control.context.tWord = none ∧
          parsedIntegerNoWriteExprAccessesInLine? expression files.maskRegisters
            control.context.pe cycle control.context.group control.context.l2b
            control.context.l1b control.context.mab control.context.bar0
            control.context.bar1 control.context.tWord = none ∧
          parsedIntegerBarExprAccessesInLine? expression files.maskRegisters
            control.directive hasSingleLineMask control.context.group control.context.l2b
            control.context.l1b control.context.mab control.context.pe cycle
            control.context.bar0 control.context.bar1 control.context.tWord = none ∧
          parsedIntegerMaskInputExprAccessesInLine? expression files.maskRegisters
            control.directive hasSingleLineMask control.context.group control.context.l2b
            control.context.l1b control.context.mab control.context.pe cycle
            control.context.bar0 control.context.bar1 control.context.tWord = none ∧
          ∃ accesses flushSelection,
            parsedIntegerMaskMemoryThenInputExprAccessesInLine? expression
              files.maskRegisters control.directive hasSingleLineMask control.context.group
              control.context.l2b control.context.l1b control.context.mab control.context.pe
              cycle control.context.bar0 control.context.bar1 control.context.tWord =
                some accesses ∧
            resolveFlushSelection? expression.flush files.maskRegisters cycle =
              some flushSelection) ∨
        (ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression files.maskRegisters
            control.directive hasSingleLineMask control.context.group control.context.l2b
            control.context.l1b control.context.mab control.context.pe cycle
            control.context.bar0 control.context.bar1 control.context.tWord = none ∧
          ParsedExpr.toDirectMaskedIntegerWritesInLine? expression files.maskRegisters
            control.directive hasSingleLineMask control.context.group control.context.l2b
            control.context.l1b control.context.mab control.context.pe cycle
            control.context.bar0 control.context.bar1 control.context.tWord = none ∧
          parsedIntegerMaskExprAccessesInLine? expression files.maskRegisters
            control.directive hasSingleLineMask control.context.pe cycle
            control.context.bar0 control.context.bar1 control.context.tWord = none ∧
          parsedIntegerNoWriteExprAccessesInLine? expression files.maskRegisters
            control.context.pe cycle control.context.group control.context.l2b
            control.context.l1b control.context.mab control.context.bar0
            control.context.bar1 control.context.tWord = none ∧
          parsedIntegerBarExprAccessesInLine? expression files.maskRegisters
            control.directive hasSingleLineMask control.context.group control.context.l2b
            control.context.l1b control.context.mab control.context.pe cycle
            control.context.bar0 control.context.bar1 control.context.tWord = none ∧
          parsedIntegerMaskInputExprAccessesInLine? expression files.maskRegisters
            control.directive hasSingleLineMask control.context.group control.context.l2b
            control.context.l1b control.context.mab control.context.pe cycle
            control.context.bar0 control.context.bar1 control.context.tWord = none ∧
          parsedIntegerMaskMemoryThenInputExprAccessesInLine? expression files.maskRegisters
            control.directive hasSingleLineMask control.context.group control.context.l2b
            control.context.l1b control.context.mab control.context.pe cycle
            control.context.bar0 control.context.bar1 control.context.tWord = none ∧
          ∃ accesses flushSelection,
            parsedIntegerMaskInputThenMemoryExprAccessesInLine? expression
              files.maskRegisters control.directive hasSingleLineMask control.context.group
              control.context.l2b control.context.l1b control.context.mab control.context.pe
              cycle control.context.bar0 control.context.bar1 control.context.tWord =
                some accesses ∧
            resolveFlushSelection? expression.flush files.maskRegisters cycle =
              some flushSelection)) ∧
      (∀ cycle, cycle ∈ parsedIntegerALUCycles → ∀ unit,
        oldSlots unit cycle ≠ .unknown)
  | .zero | .immediate .. =>
      ∀ cycle, cycle ∈ parsedIntegerALUCycles → ∃ targets,
        ParsedExpr.toDirectMaskedConstantWrites? expression files.maskRegisters
          control.directive hasSingleLineMask control.context.group control.context.l2b
          control.context.l1b control.context.mab control.context.pe cycle
          control.context.bar0 control.context.bar1 control.context.tWord = some targets
  | .matrixRead .. =>
      ∀ cycle, cycle ∈ parsedMatrixReadCycles → ∃ accesses,
        ParsedExpr.toDirectMatrixReadAccesses? expression files.maskRegisters
          control.directive hasSingleLineMask { control.context with cycle := cycle } =
            some accesses
  | .wait _ | .noforward => True
  | _ => False

theorem prepareParsedIntegerMatrixReadLineExpression_never_unknown_of_ready
    (files : IntegerRegisterFiles) (oldSlots nextSlots : ProofsLean.MNCore.Forwarding.Slots)
    (store : ParsedMatrixReadStore) (expression : ParsedExpr)
    (control : ParsedMaskExecutionControl) (hasSingleLineMask noForward reduced : Bool)
    (ready : parsedIntegerMatrixReadLineExpressionReady files oldSlots expression control
      hasSingleLineMask) :
    prepareParsedIntegerMatrixReadLineExpression files oldSlots nextSlots store expression
      control hasSingleLineMask noForward reduced ≠ .unknown := by
  cases operation : expression.op with
  | alu name precision unsigned arg =>
      simp only [parsedIntegerMatrixReadLineExpressionReady, operation] at ready
      have cycleKnown : ∀ cycle, cycle ∈ parsedIntegerALUCycles → ∀ outputSlots,
          prepareParsedIntegerALUExprCycle files oldSlots outputSlots expression control
            hasSingleLineMask noForward reduced cycle ≠ .unknown := by
        intro cycle member outputSlots
        rcases ready.1 cycle member with
          singleLowered | multipleLowered | omrLowered | noWriteLowered | barLowered |
          omrInputLowered | omrMemoryThenInputLowered | omrInputThenMemoryLowered
        · obtain ⟨accesses, lowered⟩ := singleLowered
          exact prepareParsedIntegerALUExprCycle_alu_never_unknown_of_lowered_and_slots_resolved
            files oldSlots outputSlots expression control hasSingleLineMask noForward reduced
            cycle ⟨name, precision, unsigned, arg, operation⟩ accesses lowered
            (ready.2 cycle member)
        · rcases multipleLowered with ⟨singleFailed, access, rest, lowered⟩
          exact prepareParsedIntegerALUExprCycle_alu_never_unknown_of_multiple_destinations_and_slots_resolved
            files oldSlots outputSlots expression control hasSingleLineMask noForward reduced
            cycle ⟨name, precision, unsigned, arg, operation⟩ singleFailed access rest lowered
            (ready.2 cycle member)
        · rcases omrLowered with
            ⟨singleFailed, multipleFailed, accesses, flushSelection, omrLowered, flushResolved⟩
          exact prepareParsedIntegerALUExprCycle_alu_omr_never_unknown_of_resolved
            files oldSlots outputSlots expression control hasSingleLineMask noForward reduced
            cycle ⟨name, precision, unsigned, arg, operation⟩ singleFailed multipleFailed
            accesses flushSelection omrLowered flushResolved
            (ParsedIntegerInput.readWithForwarding_never_unknown_of_slots_resolved
              files oldSlots cycle (.memory accesses.sourceX accesses.sourceXRounded)
              (ready.2 cycle member))
            (ParsedIntegerInput.readWithForwarding_never_unknown_of_slots_resolved
              files oldSlots cycle (.memory accesses.sourceY accesses.sourceYRounded)
              (ready.2 cycle member))
        · rcases noWriteLowered with
            ⟨singleFailed, multipleFailed, omrFailed, accessesLowered⟩
          obtain ⟨accesses, lowered⟩ := accessesLowered
          exact prepareParsedIntegerALUExprCycle_alu_nowrite_never_unknown_of_resolved
            files oldSlots outputSlots expression control hasSingleLineMask noForward reduced
            cycle ⟨name, precision, unsigned, arg, operation⟩ singleFailed multipleFailed
            omrFailed accesses lowered
            (ParsedIntegerInput.readWithForwarding_never_unknown_of_slots_resolved
              files oldSlots cycle accesses.sourceX (ready.2 cycle member))
            (ParsedIntegerInput.readWithForwarding_never_unknown_of_slots_resolved
              files oldSlots cycle accesses.sourceY (ready.2 cycle member))
        · rcases barLowered with
            ⟨singleFailed, multipleFailed, omrFailed, noWriteFailed, accessesLowered⟩
          obtain ⟨accesses, lowered⟩ := accessesLowered
          exact prepareParsedIntegerALUExprCycle_alu_bar_never_unknown_of_resolved
            files oldSlots outputSlots expression control hasSingleLineMask noForward reduced
            cycle ⟨name, precision, unsigned, arg, operation⟩ singleFailed multipleFailed
            omrFailed noWriteFailed accesses lowered
            (ParsedIntegerInput.readWithForwarding_never_unknown_of_slots_resolved
              files oldSlots cycle accesses.sourceX (ready.2 cycle member))
            (ParsedIntegerInput.readWithForwarding_never_unknown_of_slots_resolved
              files oldSlots cycle accesses.sourceY (ready.2 cycle member))
        · rcases omrInputLowered with
            ⟨singleFailed, multipleFailed, omrFailed, noWriteFailed, barFailed,
              accessesLowered⟩
          obtain ⟨accesses, flushSelection, lowered, flushResolved⟩ := accessesLowered
          exact prepareParsedIntegerALUExprCycle_alu_omr_input_never_unknown_of_resolved
            files oldSlots outputSlots expression control hasSingleLineMask noForward reduced
            cycle ⟨name, precision, unsigned, arg, operation⟩ singleFailed multipleFailed
            omrFailed noWriteFailed barFailed accesses lowered flushSelection flushResolved
            (ParsedIntegerInput.readWithForwarding_never_unknown_of_slots_resolved
              files oldSlots cycle accesses.sourceX (ready.2 cycle member))
            (ParsedIntegerInput.readWithForwarding_never_unknown_of_slots_resolved
              files oldSlots cycle accesses.sourceY (ready.2 cycle member))
        · rcases omrMemoryThenInputLowered with
            ⟨singleFailed, multipleFailed, omrFailed, noWriteFailed, barFailed,
              inputFailed, accessesLowered⟩
          obtain ⟨accesses, flushSelection, lowered, flushResolved⟩ := accessesLowered
          exact prepareParsedIntegerALUExprCycle_alu_omr_memory_then_input_never_unknown_of_resolved
            files oldSlots outputSlots expression control hasSingleLineMask noForward reduced
            cycle ⟨name, precision, unsigned, arg, operation⟩ singleFailed multipleFailed
            omrFailed noWriteFailed barFailed inputFailed accesses lowered flushSelection
            flushResolved
            (ParsedIntegerInput.readWithForwarding_never_unknown_of_slots_resolved
              files oldSlots cycle accesses.sourceX (ready.2 cycle member))
            (ParsedIntegerInput.readWithForwarding_never_unknown_of_slots_resolved
              files oldSlots cycle accesses.sourceY (ready.2 cycle member))
        · rcases omrInputThenMemoryLowered with
            ⟨singleFailed, multipleFailed, omrFailed, noWriteFailed, barFailed,
              inputFailed, memoryThenInputFailed, accessesLowered⟩
          obtain ⟨accesses, flushSelection, lowered, flushResolved⟩ := accessesLowered
          exact prepareParsedIntegerALUExprCycle_alu_omr_input_then_memory_never_unknown_of_resolved
            files oldSlots outputSlots expression control hasSingleLineMask noForward reduced
            cycle ⟨name, precision, unsigned, arg, operation⟩ singleFailed multipleFailed
            omrFailed noWriteFailed barFailed inputFailed memoryThenInputFailed accesses lowered
            flushSelection flushResolved
            (ParsedIntegerInput.readWithForwarding_never_unknown_of_slots_resolved
              files oldSlots cycle accesses.sourceX (ready.2 cycle member))
            (ParsedIntegerInput.readWithForwarding_never_unknown_of_slots_resolved
              files oldSlots cycle accesses.sourceY (ready.2 cycle member))
      have cyclesKnown := prepareParsedIntegerALUExprCycles_never_unknown files oldSlots
        nextSlots expression control hasSingleLineMask noForward reduced cycleKnown
      unfold prepareParsedIntegerMatrixReadLineExpression
      simp only [operation]
      cases result : prepareParsedIntegerALUExprCycles files oldSlots nextSlots expression control
          hasSingleLineMask noForward reduced with
      | failure => simp [result]
      | unknown => exact (cyclesKnown result).elim
      | ok prepared => simp [result]
  | zero =>
      simp only [parsedIntegerMatrixReadLineExpressionReady, operation] at ready
      exact prepareParsedIntegerMatrixReadLineExpression_constant_never_unknown_of_lowered
        files oldSlots nextSlots store expression control hasSingleLineMask noForward reduced
        (Or.inl operation) ready
  | immediate value unsigned =>
      simp only [parsedIntegerMatrixReadLineExpressionReady, operation] at ready
      exact prepareParsedIntegerMatrixReadLineExpression_constant_never_unknown_of_lowered
        files oldSlots nextSlots store expression control hasSingleLineMask noForward reduced
        (Or.inr ⟨value, unsigned, operation⟩) ready
  | matrixRead precision =>
      simp only [parsedIntegerMatrixReadLineExpressionReady, operation] at ready
      exact prepareParsedIntegerMatrixReadLineExpression_matrixRead_never_unknown_of_lowered
        files oldSlots nextSlots store expression control hasSingleLineMask noForward reduced
        ⟨precision, operation⟩ ready
  | wait tag => simp [prepareParsedIntegerMatrixReadLineExpression, operation]
  | noforward => simp [prepareParsedIntegerMatrixReadLineExpression, operation]
  | mau precision matrix kind half round =>
      simp only [parsedIntegerMatrixReadLineExpressionReady, operation] at ready
  | matrixWrite precision =>
      simp only [parsedIntegerMatrixReadLineExpressionReady, operation] at ready
  | l1bm op =>
      simp only [parsedIntegerMatrixReadLineExpressionReady, operation] at ready
  | l2bm op =>
      simp only [parsedIntegerMatrixReadLineExpressionReady, operation] at ready

def prepareParsedIntegerMatrixReadLineExpressions (files : IntegerRegisterFiles)
    (oldSlots : ProofsLean.MNCore.Forwarding.Slots) (store : ParsedMatrixReadStore)
    (control : ParsedMaskExecutionControl) (hasSingleLineMask noForward reduced : Bool) :
    List ParsedExpr → List PreparedParsedMaskedWrite →
      ProofsLean.MNCore.Forwarding.Slots → List (Bool × BitVec 12) →
      ProofsLean.StepResult (List PreparedParsedMaskedWrite ×
        ProofsLean.MNCore.Forwarding.Slots × List (Bool × BitVec 12))
  | [], writes, nextSlots, barUpdates => .ok (writes, nextSlots, barUpdates)
  | expression :: rest, writes, nextSlots, barUpdates =>
      match prepareParsedIntegerMatrixReadLineExpression files oldSlots nextSlots store
          expression control hasSingleLineMask noForward reduced with
      | .failure => .failure
      | .unknown => .unknown
      | .ok (expressionWrites, expressionSlots, expressionBarUpdates) =>
          prepareParsedIntegerMatrixReadLineExpressions files oldSlots store control
            hasSingleLineMask noForward reduced rest (writes ++ expressionWrites)
            expressionSlots (barUpdates ++ expressionBarUpdates)

def prepareParsedIntegerMatrixReadLineCycles (files : IntegerRegisterFiles)
    (oldSlots : ProofsLean.MNCore.Forwarding.Slots) (store : ParsedMatrixReadStore)
    (expressions : List ParsedExpr) (control : ParsedMaskExecutionControl)
    (reduced : Bool) :
    ProofsLean.StepResult (List PreparedParsedMaskedWrite ×
      ProofsLean.MNCore.Forwarding.Slots × List (Bool × BitVec 12)) :=
  let hasSingleLineMask := expressions.any parsedExprHasSingleLineWriteMask
  let noForward := expressions.any fun expression =>
    match expression.op with
    | .noforward => true
    | _ => false
  prepareParsedIntegerMatrixReadLineExpressions files oldSlots store control
    hasSingleLineMask noForward reduced expressions [] oldSlots []

theorem prepareParsedIntegerMatrixReadLineExpressions_never_unknown
    (files : IntegerRegisterFiles) (oldSlots : ProofsLean.MNCore.Forwarding.Slots)
    (store : ParsedMatrixReadStore) (control : ParsedMaskExecutionControl)
    (hasSingleLineMask noForward reduced : Bool) (expressions : List ParsedExpr)
    (writes : List PreparedParsedMaskedWrite) (nextSlots : ProofsLean.MNCore.Forwarding.Slots)
    (barUpdates : List (Bool × BitVec 12))
    (known : ∀ expression, expression ∈ expressions → ∀ outputSlots,
      prepareParsedIntegerMatrixReadLineExpression files oldSlots outputSlots store
        expression control hasSingleLineMask noForward reduced ≠ .unknown) :
    prepareParsedIntegerMatrixReadLineExpressions files oldSlots store control
      hasSingleLineMask noForward reduced expressions writes nextSlots barUpdates ≠ .unknown := by
  induction expressions generalizing writes nextSlots barUpdates with
  | nil => simp [prepareParsedIntegerMatrixReadLineExpressions]
  | cons expression rest ih =>
      have headKnown := known expression (by simp) nextSlots
      cases result : prepareParsedIntegerMatrixReadLineExpression files oldSlots nextSlots store
          expression control hasSingleLineMask noForward reduced with
      | failure => simp [prepareParsedIntegerMatrixReadLineExpressions, result]
      | unknown => exact (headKnown result).elim
      | ok expressionResult =>
          obtain ⟨expressionWrites, expressionSlots, expressionBarUpdates⟩ := expressionResult
          simp only [prepareParsedIntegerMatrixReadLineExpressions, result]
          apply ih
          intro nextExpression member outputSlots
          exact known nextExpression (by simp [member]) outputSlots

theorem prepareParsedIntegerMatrixReadLineCycles_never_unknown
    (files : IntegerRegisterFiles) (oldSlots : ProofsLean.MNCore.Forwarding.Slots)
    (store : ParsedMatrixReadStore) (expressions : List ParsedExpr)
    (control : ParsedMaskExecutionControl) (reduced : Bool)
    (known : ∀ expression, expression ∈ expressions → ∀ outputSlots,
      prepareParsedIntegerMatrixReadLineExpression files oldSlots outputSlots store
        expression control (expressions.any parsedExprHasSingleLineWriteMask)
        (expressions.any fun expression =>
          match expression.op with | .noforward => true | _ => false) reduced ≠ .unknown) :
    prepareParsedIntegerMatrixReadLineCycles files oldSlots store expressions control reduced ≠
      .unknown := by
  unfold prepareParsedIntegerMatrixReadLineCycles
  exact prepareParsedIntegerMatrixReadLineExpressions_never_unknown files oldSlots store
    control (expressions.any parsedExprHasSingleLineWriteMask)
    (expressions.any fun expression =>
      match expression.op with | .noforward => true | _ => false)
    reduced expressions [] oldSlots [] known

def parsedIntegerMatrixReadLineFourCycleStep (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots) (store : ParsedMatrixReadStore)
    (expressions : List ParsedExpr) (control : ParsedMaskExecutionControl)
    (reduced : Bool) :
    ProofsLean.StepResult (IntegerRegisterFiles × ProofsLean.MNCore.Forwarding.Slots ×
      List (Bool × BitVec 12)) :=
  match prepareParsedIntegerMatrixReadLineCycles files slots store expressions control reduced with
  | .failure => .failure
  | .unknown => .unknown
  | .ok (writes, nextSlots, barUpdates) =>
      .ok (commitParsedMaskedWrites files writes, nextSlots, barUpdates)

theorem parsedIntegerMatrixReadLineFourCycleStep_never_unknown
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (store : ParsedMatrixReadStore) (expressions : List ParsedExpr)
    (control : ParsedMaskExecutionControl) (reduced : Bool)
    (known : ∀ expression, expression ∈ expressions → ∀ outputSlots,
      prepareParsedIntegerMatrixReadLineExpression files slots outputSlots store
        expression control (expressions.any parsedExprHasSingleLineWriteMask)
        (expressions.any fun expression =>
          match expression.op with | .noforward => true | _ => false) reduced ≠ .unknown) :
    parsedIntegerMatrixReadLineFourCycleStep files slots store expressions control reduced ≠
      .unknown := by
  unfold parsedIntegerMatrixReadLineFourCycleStep
  cases prepared : prepareParsedIntegerMatrixReadLineCycles files slots store expressions
      control reduced with
  | failure => simp [prepared]
  | unknown =>
      exact (prepareParsedIntegerMatrixReadLineCycles_never_unknown files slots store
        expressions control reduced known prepared).elim
  | ok result => simp [prepared]

theorem parsedIntegerMatrixReadLineFourCycleStep_never_unknown_of_ready
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (store : ParsedMatrixReadStore) (expressions : List ParsedExpr)
    (control : ParsedMaskExecutionControl) (reduced : Bool)
    (ready : ∀ expression, expression ∈ expressions →
      parsedIntegerMatrixReadLineExpressionReady files slots expression control
        (expressions.any parsedExprHasSingleLineWriteMask)) :
    parsedIntegerMatrixReadLineFourCycleStep files slots store expressions control reduced ≠
      .unknown := by
  apply parsedIntegerMatrixReadLineFourCycleStep_never_unknown
  intro expression member outputSlots
  exact prepareParsedIntegerMatrixReadLineExpression_never_unknown_of_ready files slots
    outputSlots store expression control (expressions.any parsedExprHasSingleLineWriteMask)
    (expressions.any fun expression =>
      match expression.op with | .noforward => true | _ => false) reduced
    (ready expression member)

theorem parsedIntegerALUCycles_complete :
    parsedIntegerALUCycles = [0, 1, 2, 3] := rfl

def parsedIntegerMaskedLineStepWithForwarding (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots)
    (expressions : List ParsedExpr) (control : ParsedMaskExecutionControl) :
    ProofsLean.StepResult IntegerRegisterFiles :=
  match prepareParsedMaskedLineWithForwarding files slots expressions control with
  | .ok writes => .ok (commitParsedMaskedWrites files writes)
  | .failure => .failure
  | .unknown => .unknown

theorem parsedIntegerMaskedLineStepWithForwarding_prepares_then_commits
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (expressions : List ParsedExpr) (control : ParsedMaskExecutionControl) :
    parsedIntegerMaskedLineStepWithForwarding files slots expressions control =
      match prepareParsedMaskedLineWithForwarding files slots expressions control with
      | .ok writes => .ok (commitParsedMaskedWrites files writes)
      | .failure => .failure
      | .unknown => .unknown := rfl

def parsedIntegerMaskedRegisterStepWithForwarding (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots) (cycle : Fin 4)
    (accesses : ParsedMaskedIntegerAccesses) (reduced : Bool) :
    ProofsLean.StepResult IntegerRegisterFiles :=
  match prepareParsedMaskedWriteWithForwarding files slots cycle accesses reduced with
  | .ok write => .ok (commitParsedMaskedWrites files [write])
  | .failure => .failure
  | .unknown => .unknown

def executeParsedMaskedIntegerExprWithForwarding? (files : IntegerRegisterFiles)
    (slots : ProofsLean.MNCore.Forwarding.Slots) (expression : ParsedExpr)
    (directive : ParsedMaskDirective)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    Option (ProofsLean.StepResult IntegerRegisterFiles) :=
  match ParsedExpr.toDirectMaskedIntegerAccesses? expression files.maskRegisters
      directive group l2b l1b mab pe cycle bar0 bar1 tWord with
  | some accesses =>
      some (parsedIntegerMaskedRegisterStepWithForwarding files slots cycle accesses false)
  | none => none

theorem executeParsedMaskedIntegerExprWithForwarding?_uses_lowering
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (expression : ParsedExpr) (directive : ParsedMaskDirective)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32)
    (accesses : ParsedMaskedIntegerAccesses)
    (lowered : ParsedExpr.toDirectMaskedIntegerAccesses? expression files.maskRegisters
      directive group l2b l1b mab pe cycle bar0 bar1 tWord = some accesses) :
    executeParsedMaskedIntegerExprWithForwarding? files slots expression directive
      group l2b l1b mab pe cycle bar0 bar1 tWord =
        some (parsedIntegerMaskedRegisterStepWithForwarding files slots cycle accesses false) := by
  simp [executeParsedMaskedIntegerExprWithForwarding?, lowered]

theorem parsedIntegerMaskedRegisterStepWithForwarding_success
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (accesses : ParsedMaskedIntegerAccesses) (reduced : Bool)
    (write : PreparedParsedMaskedWrite)
    (prepared : prepareParsedMaskedWriteWithForwarding files slots cycle accesses reduced = .ok write) :
    parsedIntegerMaskedRegisterStepWithForwarding files slots cycle accesses reduced =
      .ok (commitParsedMaskedWrites files [write]) := by
  simp [parsedIntegerMaskedRegisterStepWithForwarding, prepared]


theorem commitParsedMaskedWrites_single_memory (files : IntegerRegisterFiles)
    (destination : DirectMemoryAccess) (data : WordBus) (selection : PEWordSelection) :
    commitParsedMaskedWrites files
      [⟨some destination, none, data, selection⟩] =
    writeDirectAccessMasked files destination data selection := by
  cases destination with
  | mk bank width address =>
      cases bank <;>
        simp [commitParsedMaskedWrites, writeDirectAccessMasked,
          writeRegisterBankMasked]

theorem parsedIntegerMaskedRegisterStepWithForwarding_resolves_to_fixed
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (accesses : ParsedMaskedIntegerAccesses) (reduced : Bool)
    (sourceX sourceY : ParsedIntegerInput)
    (resolvedX : ParsedIntegerInput.resolveForwarding? slots cycle accesses.sourceX = some sourceX)
    (resolvedY : ParsedIntegerInput.resolveForwarding? slots cycle accesses.sourceY = some sourceY) :
    parsedIntegerMaskedRegisterStepWithForwarding files slots cycle accesses reduced =
      parsedIntegerMaskedRegisterStep files
        { accesses with sourceX := sourceX, sourceY := sourceY } reduced := by
  unfold parsedIntegerMaskedRegisterStepWithForwarding
  simp only [prepareParsedMaskedWriteWithForwarding,
    ParsedIntegerInput.readWithForwarding_resolved files slots cycle accesses.sourceX sourceX resolvedX,
    ParsedIntegerInput.readWithForwarding_resolved files slots cycle accesses.sourceY sourceY resolvedY]
  cases hx : ParsedIntegerInput.read files sourceX with
  | failure => simp [parsedIntegerMaskedRegisterStep, hx]
  | unknown => simp [parsedIntegerMaskedRegisterStep, hx]
  | ok x =>
    cases hy : ParsedIntegerInput.read files sourceY with
    | failure => simp [parsedIntegerMaskedRegisterStep, hx, hy]
    | unknown => simp [parsedIntegerMaskedRegisterStep, hx, hy]
    | ok y =>
      cases hv : evaluateParsedIntegerAlu accesses.op x y reduced <;>
        simp [parsedIntegerMaskedRegisterStep, hx, hy, hv,
          commitParsedMaskedWrites_single_memory]

theorem commit_constant_omr_destination_writes_zero
    (files : IntegerRegisterFiles) (entry : Fin 15) (cycle : Fin 4) :
    (commitParsedMaskedWrites files
      [⟨none, some (entry, cycle, 0), (fun _ => 0), ⟨BitVec.allOnes 4, true⟩⟩]).maskRegisters
      entry cycle = 0 := by
  simp [commitParsedMaskedWrites, ProofsLean.MNCore.Masks.writeRegister]

def parsedIntegerMaskedLineStep (files : IntegerRegisterFiles)
    (expressions : List ParsedExpr) (control : ParsedMaskExecutionControl) :
    ProofsLean.StepResult IntegerRegisterFiles :=
  match prepareParsedMaskedLine files expressions control with
  | .ok writes => .ok (commitParsedMaskedWrites files writes)
  | .failure => .failure
  | .unknown => .unknown

theorem parsedIntegerMaskedLineStep_prepares_then_commits
    (files : IntegerRegisterFiles) (expressions : List ParsedExpr)
    (control : ParsedMaskExecutionControl) :
    parsedIntegerMaskedLineStep files expressions control =
      match prepareParsedMaskedLine files expressions control with
      | .ok writes => .ok (commitParsedMaskedWrites files writes)
      | .failure => .failure
      | .unknown => .unknown := rfl


def parsedMaskedExpressionStep (control : ParsedMaskExecutionControl)
    (line : ParsedMaskedIssueLine) (files : IntegerRegisterFiles) :
    Option IntegerRegisterFiles :=
  match line with
  | .pe expressions =>
      match parsedIntegerMaskedLineStep files expressions control with
      | .ok next => some next
      | .failure | .unknown => none
  | .nop => some files

def parsedLineHasNoForward (expressions : List ParsedExpr) : Bool :=
  expressions.any fun expression => match expression.op with
    | .noforward => true
    | _ => false

def advanceParsedLineForwarding (old : ProofsLean.MNCore.Forwarding.Slots)
    (expressions : List ParsedExpr)
    (outputs : ProofsLean.MNCore.Forwarding.Unit →
      Option (Fin 4 → ProofsLean.MNCore.Forwarding.Value IntegerALU.Bus)) :
    ProofsLean.StepResult ProofsLean.MNCore.Forwarding.Slots :=
  ProofsLean.MNCore.Forwarding.advance old
    (.issue (parsedLineHasNoForward expressions) outputs)

theorem parsed_noforward_suppresses_forwarding_updates
    (old : ProofsLean.MNCore.Forwarding.Slots) (expressions : List ParsedExpr)
    (outputs : ProofsLean.MNCore.Forwarding.Unit →
      Option (Fin 4 → ProofsLean.MNCore.Forwarding.Value IntegerALU.Bus))
    (hasNoForward : parsedLineHasNoForward expressions = true) :
    advanceParsedLineForwarding old expressions outputs = .ok old := by
  simp [advanceParsedLineForwarding, hasNoForward,
    ProofsLean.MNCore.Forwarding.advance]

def ParsedLine.toParsedMaskedStatements? :
    ParsedLine → Option (List ParsedMaskedSourceStatement)
  | .maskDirective widthWords targets entry =>
      some [.directive ⟨widthWords, targets, entry⟩]
  | .pe expressions => some [.issue (.pe expressions)]
  | .nop count _ => some (List.replicate count (.issue .nop))
  | _ => none

def lowerParsedMaskedSource : List ParsedLine →
    Option (List ParsedMaskedSourceStatement)
  | [] => some []
  | line :: rest => do
      let head ← ParsedLine.toParsedMaskedStatements? line
      let tail ← lowerParsedMaskedSource rest
      pure (head ++ tail)

def ParsedLine.parsedMaskedIssueWords? : ParsedLine → Option Nat
  | .pe _ => some 1
  | .mv _ => some 1
  | .nop count _ => some count
  | .maskDirective _ _ _ => some 0
  | _ => none

def parsedMaskedIssueWordTotal? : List ParsedLine → Option Nat
  | [] => some 0
  | line :: rest => do
      let lineWords ← ParsedLine.parsedMaskedIssueWords? line
      let restWords ← parsedMaskedIssueWordTotal? rest
      pure (lineWords + restWords)



def runParsedMaskedSource (source : List ParsedMaskedSourceStatement)
    (control : ParsedMaskExecutionControl) (files : IntegerRegisterFiles) :
    Option IntegerRegisterFiles :=
  ProofsLean.ControlNormalization.runSourceAdvancing updateParsedMaskDirective
    advanceParsedMaskControl parsedMaskedExpressionStep source control files

def parsedMaskedIssueLineLegal : ParsedMaskedIssueLine → Prop
  | .pe expressions => LegalParsedLine expressions
  | .nop => True

def parsedMaskedIssueLegal : List (ParsedMaskExecutionControl × ParsedMaskedIssueLine) → Prop :=
  fun lines => ∀ line ∈ lines, parsedMaskedIssueLineLegal line.2

def parsedMaskedNormalizedMachine : ProofsLean.Machine where
  Line := ParsedMaskExecutionControl × ParsedMaskedIssueLine
  State := IntegerRegisterFiles
  Input := Unit
  step := fun pair files => parsedMaskedExpressionStep pair.1 pair.2 files
  legal := parsedMaskedIssueLegal
  lineCost := fun _ => 1
  positiveCost := fun _ => by decide

def runParsedMaskedCompiled (source : List ParsedMaskedSourceStatement)
    (control : ParsedMaskExecutionControl) (files : IntegerRegisterFiles) :
    Option IntegerRegisterFiles :=
  let compiled := ProofsLean.ControlNormalization.compileAdvancing
    updateParsedMaskDirective advanceParsedMaskControl source control
  ProofsLean.execute parsedMaskedNormalizedMachine compiled files

theorem parsedMaskedSource_execution (source : List ParsedMaskedSourceStatement)
    (control : ParsedMaskExecutionControl) (files : IntegerRegisterFiles) :
    runParsedMaskedSource source control files =
      runParsedMaskedCompiled source control files := by
  exact ProofsLean.ControlNormalization.source_execution_advancing
    updateParsedMaskDirective advanceParsedMaskControl parsedMaskedExpressionStep
    parsedMaskedIssueLegal Unit source control files

theorem mask_directive_has_zero_issue_cost (directive : ParsedMaskDirective) :
    ProofsLean.ControlNormalization.cost
      ([.directive directive] : List ParsedMaskedSourceStatement) = 0 := rfl

theorem parsed_wait_expression_preserves_register_state
    (files : IntegerRegisterFiles) (control : ParsedMaskExecutionControl)
    (tag : Fin 256) :
    parsedIntegerMaskedLineStep files
      [{ op := .wait tag, sources := [], destinations := [], flush := none, text := "wait" }]
      control = .ok files := by
  unfold parsedIntegerMaskedLineStep prepareParsedMaskedLine
  rfl

theorem parsed_nop_preserves_register_state
    (control : ParsedMaskExecutionControl) (files : IntegerRegisterFiles) :
    parsedMaskedExpressionStep control .nop files = some files := rfl

theorem parsed_nop_count_has_matching_issue_cost (count : Nat) :
    ProofsLean.ControlNormalization.cost
      (List.replicate count (.issue ParsedMaskedIssueLine.nop) :
        List ParsedMaskedSourceStatement) = count := by
  induction count with
  | zero => rfl
  | succ count ih => simp [List.replicate_succ, ProofsLean.ControlNormalization.cost, ih]; omega

theorem parsed_line_lowering_preserves_issue_words (line : ParsedLine)
    (statements : List ParsedMaskedSourceStatement)
    (lowered : ParsedLine.toParsedMaskedStatements? line = some statements) :
    ∃ words, ParsedLine.parsedMaskedIssueWords? line = some words ∧
      ProofsLean.ControlNormalization.cost statements = words := by
  cases line with
  | pe expressions =>
      simp [ParsedLine.toParsedMaskedStatements?] at lowered
      subst statements
      exact ⟨1, rfl, rfl⟩
  | nop count wait =>
      simp [ParsedLine.toParsedMaskedStatements?] at lowered
      subst statements
      exact ⟨count, rfl, parsed_nop_count_has_matching_issue_cost count⟩
  | maskDirective width targets entry =>
      simp [ParsedLine.toParsedMaskedStatements?] at lowered
      subst statements
      exact ⟨0, rfl, rfl⟩
  | mv _ => simp [ParsedLine.toParsedMaskedStatements?] at lowered
  | debugSet => simp [ParsedLine.toParsedMaskedStatements?] at lowered
  | debugGet => simp [ParsedLine.toParsedMaskedStatements?] at lowered
  | dramSet => simp [ParsedLine.toParsedMaskedStatements?] at lowered

theorem parsedMaskedSourceCost_append (left right : List ParsedMaskedSourceStatement) :
    ProofsLean.ControlNormalization.cost (left ++ right) =
      ProofsLean.ControlNormalization.cost left +
        ProofsLean.ControlNormalization.cost right := by
  induction left with
  | nil => simp [ProofsLean.ControlNormalization.cost]
  | cons statement rest ih =>
      cases statement <;>
        simp [ProofsLean.ControlNormalization.cost, ih, Nat.add_assoc]

theorem parsed_source_lowering_preserves_total_issue_words
    (lines : List ParsedLine) (source : List ParsedMaskedSourceStatement)
    (lowered : lowerParsedMaskedSource lines = some source) :
    parsedMaskedIssueWordTotal? lines =
      some (ProofsLean.ControlNormalization.cost source) := by
  induction lines generalizing source with
  | nil =>
      simp [lowerParsedMaskedSource] at lowered
      subst source
      rfl
  | cons line rest ih =>
      cases hline : ParsedLine.toParsedMaskedStatements? line with
      | none =>
          simp [lowerParsedMaskedSource, hline] at lowered
      | some lineSource =>
          have hlineCost := parsed_line_lowering_preserves_issue_words line lineSource hline
          rcases hlineCost with ⟨lineWords, hscore, hcost⟩
          cases hrest : lowerParsedMaskedSource rest with
          | none => simp [lowerParsedMaskedSource, hline, hrest] at lowered
          | some restSource =>
              simp [lowerParsedMaskedSource, hline, hrest] at lowered
              subst source
              have hrestCost := ih restSource hrest
              rw [parsedMaskedSourceCost_append, hcost]
              simp [parsedMaskedIssueWordTotal?, hscore, hrestCost]
theorem parsed_nop_line_lowers_to_count_issue_words
    (count : Nat) (wait : Option (Fin 256)) :
    lowerParsedMaskedSource [.nop count wait] =
      some (List.replicate count (.issue ParsedMaskedIssueLine.nop)) := by
  simp [lowerParsedMaskedSource, ParsedLine.toParsedMaskedStatements?]

theorem parsed_mask_directive_text_lowers_to_zero_cost :
    (parseMaskDirective? "maskllm 258").bind (fun line =>
      (lowerParsedMaskedSource [line]).map ProofsLean.ControlNormalization.cost) =
        some 0 := by
  rfl

theorem parsed_mask_directive_text_controls_following_issue
    (control : ParsedMaskExecutionControl) :
    (parseMaskDirective? "maskllm 258").bind (fun line =>
      (lowerParsedMaskedSource [line, .pe []]).map (fun source =>
        advanceParsedControlThroughSource source control =
          { control with
            directive := ⟨4, ⟨false, false, false, true, false, false⟩, 2⟩,
            elapsedWords := control.elapsedWords + 1 })) = some true := by
  rw [show parseMaskDirective? "maskllm 258" =
    some (.maskDirective 4 ⟨false, false, false, true, false, false⟩ 2) by rfl]
  simp [lowerParsedMaskedSource, ParsedLine.toParsedMaskedStatements?,
    advanceParsedControlThroughSource, updateParsedMaskDirective,
    advanceParsedMaskControl]

theorem parsedMaskedSource_score (source : List ParsedMaskedSourceStatement)
    (control : ParsedMaskExecutionControl) :
    ProofsLean.score parsedMaskedNormalizedMachine
      (ProofsLean.ControlNormalization.compileAdvancing updateParsedMaskDirective
        advanceParsedMaskControl source control) =
      ProofsLean.ControlNormalization.cost source :=
  ProofsLean.ControlNormalization.source_score_advancing updateParsedMaskDirective
    advanceParsedMaskControl parsedMaskedExpressionStep parsedMaskedIssueLegal Unit
    source control

theorem parsed_source_issue_words_equal_compiled_score
    (lines : List ParsedLine) (source : List ParsedMaskedSourceStatement)
    (lowered : lowerParsedMaskedSource lines = some source)
    (control : ParsedMaskExecutionControl) :
    parsedMaskedIssueWordTotal? lines = some
      (ProofsLean.score parsedMaskedNormalizedMachine
        (ProofsLean.ControlNormalization.compileAdvancing updateParsedMaskDirective
          advanceParsedMaskControl source control)) := by
  rw [parsedMaskedSource_score]
  exact parsed_source_lowering_preserves_total_issue_words lines source lowered

theorem lowered_parsed_masked_source_executes_as_normalized
    (lines : List ParsedLine) (source : List ParsedMaskedSourceStatement)
    (lowered : lowerParsedMaskedSource lines = some source)
    (control : ParsedMaskExecutionControl) (files : IntegerRegisterFiles) :
    (lowerParsedMaskedSource lines).map
      (fun loweredSource => runParsedMaskedSource loweredSource control files) =
      some (ProofsLean.execute parsedMaskedNormalizedMachine
        (ProofsLean.ControlNormalization.compileAdvancing updateParsedMaskDirective
          advanceParsedMaskControl source control)
        files) := by
  rw [lowered]
  simp only [Option.map_some]
  rw [parsedMaskedSource_execution]
  constructor <;> rfl

def parsedIntegerRegisterStep (files : IntegerRegisterFiles)
    (sourceX sourceY destination : DirectMemoryAccess) (op : ParsedOp)
    (reduced : Bool) : ProofsLean.StepResult IntegerRegisterFiles :=
  let x := pack (readDirectAccess files sourceX)
  let y := pack (readDirectAccess files sourceY)
  match evaluateParsedIntegerAlu op x y reduced with
  | .ok output => .ok (writeDirectAccess files destination (unpackALUBus output.value))
  | .failure => .failure
  | .unknown => .unknown

def executeParsedIntegerExpr? (files : IntegerRegisterFiles)
    (expression : ParsedExpr) (pe cycle : Fin 4) (bar0 bar1 : BitVec 12)
    (tWord : BitVec 32) : Option (ProofsLean.StepResult IntegerRegisterFiles) :=
  match ParsedExpr.toDirectIntegerAccesses? expression pe cycle bar0 bar1 tWord with
  | some accesses => some (parsedIntegerRegisterStep files accesses.sourceX
      accesses.sourceY accesses.destination accesses.op false)
  | none => none

def executeParsedIntegerExprCycles? (files : IntegerRegisterFiles)
    (expression : ParsedExpr) (pe : Fin 4) (cycles : List (Fin 4))
    (bar0 bar1 : BitVec 12) (tWord : BitVec 32) :
    Option IntegerRegisterFiles :=
  match cycles with
  | [] => some files
  | cycle :: rest =>
      match executeParsedIntegerExpr? files expression pe cycle bar0 bar1 tWord with
      | some (.ok nextFiles) =>
          executeParsedIntegerExprCycles? nextFiles expression pe rest bar0 bar1 tWord
      | _ => none

def parsedIntegerRegisterOutput (files : IntegerRegisterFiles)
    (sourceX sourceY : DirectMemoryAccess) (precision : IntegerALU.Precision)
    (aluOp : IntegerALU.Op) (reduced : Bool) : IntegerALU.BusResult :=
  IntegerALU.evaluateBus precision aluOp
    (pack (readDirectAccess files sourceX))
    (pack (readDirectAccess files sourceY)) reduced

/-- The two values presented by a parsed integer instruction to the ALU. This
atom type makes the boundary between memory/forwarding resolution and the
operator abstraction explicit. -/
inductive ParsedIntegerSource where
  | x | y
  deriving DecidableEq, Repr

def parsedIntegerSourceEnvironment (files : IntegerRegisterFiles)
    (sourceX sourceY : DirectMemoryAccess) :
    ParsedIntegerSource → IntegerALU.Bus := fun source =>
  match source with
  | .x => pack (readDirectAccess files sourceX)
  | .y => pack (readDirectAccess files sourceY)

def abstractParsedIntegerRegisterOutput
    (precision : IntegerALU.Precision) (aluOp : IntegerALU.Op)
    (reduced : Bool) :
    AbstractComputation ParsedIntegerSource IntegerALU.Bus IntegerALU.BusResult :=
  IntegerALU.abstractEvaluate precision aluOp reduced
    (AbstractValue.input UnitKind.integerAlu .x)
    (AbstractValue.input UnitKind.integerAlu .y)

/-- The machine's parsed integer output is exactly the evaluation of the
abstract operator node over the two resolved source buses. This is the
operator-to-execution soundness boundary used by dependence arguments: the
abstract node wraps the same total `evaluateBus` function as the concrete
register step. -/
theorem parsedIntegerRegisterOutput_matches_abstract
    (files : IntegerRegisterFiles) (sourceX sourceY : DirectMemoryAccess)
    (precision : IntegerALU.Precision) (aluOp : IntegerALU.Op) (reduced : Bool) :
    (abstractParsedIntegerRegisterOutput precision aluOp reduced).evaluate
      (parsedIntegerSourceEnvironment files sourceX sourceY) =
      parsedIntegerRegisterOutput files sourceX sourceY precision aluOp reduced := by
  change (IntegerALU.abstractEvaluate precision aluOp reduced
    (AbstractValue.input UnitKind.integerAlu ParsedIntegerSource.x)
    (AbstractValue.input UnitKind.integerAlu ParsedIntegerSource.y)).evaluate
      (parsedIntegerSourceEnvironment files sourceX sourceY) = _
  rw [IntegerALU.abstractEvaluate_evaluation]
  rfl

theorem abstractParsedIntegerRegisterOutput_dependencies
    (precision : IntegerALU.Precision) (aluOp : IntegerALU.Op) (reduced : Bool) :
    (abstractParsedIntegerRegisterOutput precision aluOp reduced).dependencies = [.x, .y] := by
  rfl

def parsedIntegerMaskRegisterOutput (files : IntegerRegisterFiles)
    (accesses : ParsedIntegerMaskAccesses) (precision : IntegerALU.Precision)
    (aluOp : IntegerALU.Op) (reduced : Bool) : IntegerALU.BusResult :=
  IntegerALU.evaluateBus precision aluOp
    (ParsedIntegerInput.applyRounding accesses.sourceXRounded
      (pack (readDirectAccess files accesses.sourceX)))
    (ParsedIntegerInput.applyRounding accesses.sourceYRounded
      (pack (readDirectAccess files accesses.sourceY))) reduced

def integerFlagsVector (output : IntegerALU.BusResult) : BitVec 4 :=
  BitVec.ofBoolListLE [output.flags 0, output.flags 1, output.flags 2, output.flags 3]

theorem integerFlagsVector_bit0 (output : IntegerALU.BusResult) :
    (integerFlagsVector output).getLsbD 0 = output.flags 0 := by
  change (BitVec.ofBoolListLE
    [output.flags 0, output.flags 1, output.flags 2, output.flags 3]).getLsbD 0 = _
  rw [BitVec.getLsbD_ofBoolListLE]
  simp

theorem integerFlagsVector_bit1 (output : IntegerALU.BusResult) :
    (integerFlagsVector output).getLsbD 1 = output.flags 1 := by
  change (BitVec.ofBoolListLE
    [output.flags 0, output.flags 1, output.flags 2, output.flags 3]).getLsbD 1 = _
  rw [BitVec.getLsbD_ofBoolListLE]
  simp

theorem integerFlagsVector_bit2 (output : IntegerALU.BusResult) :
    (integerFlagsVector output).getLsbD 2 = output.flags 2 := by
  change (BitVec.ofBoolListLE
    [output.flags 0, output.flags 1, output.flags 2, output.flags 3]).getLsbD 2 = _
  rw [BitVec.getLsbD_ofBoolListLE]
  simp

theorem integerFlagsVector_bit3 (output : IntegerALU.BusResult) :
    (integerFlagsVector output).getLsbD 3 = output.flags 3 := by
  change (BitVec.ofBoolListLE
    [output.flags 0, output.flags 1, output.flags 2, output.flags 3]).getLsbD 3 = _
  rw [BitVec.getLsbD_ofBoolListLE]
  simp

def parsedIntegerMaskRegisterStep (files : IntegerRegisterFiles)
    (sourceX sourceY : DirectMemoryAccess) (entry : Fin 15) (cycle : Fin 4)
    (selection : BitVec 4) (op : ParsedOp) (sourceXRounded sourceYRounded : Bool)
    (reduced : Bool) :
    ProofsLean.StepResult IntegerRegisterFiles :=
  match evaluateParsedIntegerMaskSources files op sourceX sourceY
      sourceXRounded sourceYRounded reduced with
  | .ok output => .ok { files with maskRegisters :=
      (ProofsLean.MNCore.Masks.writeRegister files.maskRegisters entry cycle
        (integerFlagsVector output) selection) }
  | .failure => .failure
  | .unknown => .unknown

theorem parsedIntegerMaskPreparedStep_matches_direct_step
    (files : IntegerRegisterFiles) (cycle : Fin 4)
    (accesses : ParsedIntegerMaskAccesses) (reduced : Bool) :
    (match prepareParsedIntegerMaskWrite files cycle accesses reduced with
     | .ok write => .ok (commitParsedMaskedWrites files [write])
     | .failure => .failure
     | .unknown => .unknown) =
      parsedIntegerMaskRegisterStep files accesses.sourceX accesses.sourceY
        accesses.destination cycle accesses.selection accesses.op
        accesses.sourceXRounded accesses.sourceYRounded reduced := by
  simp only [prepareParsedIntegerMaskWrite, parsedIntegerMaskRegisterStep,
    evaluateParsedIntegerMaskAccesses]
  cases h : evaluateParsedIntegerMaskSources files accesses.op accesses.sourceX accesses.sourceY
      accesses.sourceXRounded accesses.sourceYRounded reduced <;>
    simp [h, commitParsedMaskedWrites, integerFlagsVector,
      ProofsLean.MNCore.Masks.writeRegister]

example : (parsedIntegerMaskExprAccesses?
    ({ op := .alu .inc (some .i) false none,
       sources := [.mem ⟨.lm0, ⟨2, 0, 0, 0, 0, false, none⟩⟩ false false false none],
       destinations := [.omr 1 none], flush := none, text := "iinc $lm0v $omr1" } : ParsedExpr)
    (fun _ _ => 0) {}
    0 0 0 0 0).map ParsedIntegerMaskAccesses.locations =
      some (⟨.lm0, .long, ⟨0, by decide⟩⟩,
        ⟨.lm0, .long, ⟨0, by decide⟩⟩, 0) := by decide

example : (parsedIntegerMaskExprAccesses?
    ({ op := .alu .inc (some .i) false none,
       sources := [.mem ⟨.lm0, ⟨2, 0, 0, 0, 0, false, none⟩⟩ false false false none],
       destinations := [.omr 1 none], flush := none, text := "iinc $lm0v $omr1" } : ParsedExpr)
    (fun _ _ => 0) {} 0 0 0 0 0).map ParsedIntegerMaskAccesses.selection =
      some (BitVec.allOnes 4) := by decide

example : (parsedIntegerMaskExprAccesses?
    ({ op := .alu .inc (some .i) false none,
       sources := [.mem ⟨.lm0, ⟨2, 0, 0, 0, 0, false, none⟩⟩ false false false
         (some (.pattern false 0))],
       destinations := [.omr 1 none], flush := none,
       text := "iinc $lm0v$0000 $omr1" } : ParsedExpr)
    (fun _ _ => 0) {} 0 0 0 0 0).isSome = true := by decide

def executeParsedIntegerMaskExpr? (files : IntegerRegisterFiles)
    (expression : ParsedExpr) (pe cycle : Fin 4) (bar0 bar1 : BitVec 12)
    (tWord : BitVec 32) (directive : ParsedMaskDirective) :
    Option (ProofsLean.StepResult IntegerRegisterFiles) :=
  match parsedIntegerMaskExprAccesses? expression files.maskRegisters directive
      pe cycle bar0 bar1 tWord with
  | some accesses => some (parsedIntegerMaskRegisterStep files accesses.sourceX
      accesses.sourceY accesses.destination cycle accesses.selection accesses.op
      accesses.sourceXRounded accesses.sourceYRounded false)
  | none => none

theorem executeParsedIntegerMaskExpr?_uses_lowering
    (files : IntegerRegisterFiles) (expression : ParsedExpr)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32)
    (directive : ParsedMaskDirective) (accesses : ParsedIntegerMaskAccesses)
    (lowered : parsedIntegerMaskExprAccesses? expression files.maskRegisters directive
      pe cycle bar0 bar1 tWord = some accesses) :
    executeParsedIntegerMaskExpr? files expression pe cycle bar0 bar1 tWord directive =
      some (parsedIntegerMaskRegisterStep files accesses.sourceX accesses.sourceY
        accesses.destination cycle accesses.selection accesses.op
        accesses.sourceXRounded accesses.sourceYRounded false) := by
  simp [executeParsedIntegerMaskExpr?, lowered]

theorem mask_read_after_selected_write (registers : ProofsLean.MNCore.Masks.RegisterFile)
    (entry : Fin 15) (cycle : Fin 4) (flags selection : BitVec 4) :
    ProofsLean.MNCore.Masks.readEntry
      (ProofsLean.MNCore.Masks.writeRegister registers entry cycle flags selection)
      ⟨entry.val + 1, by have := entry.isLt; omega⟩ cycle = flags &&& selection := by
  simp [ProofsLean.MNCore.Masks.readEntry, ProofsLean.MNCore.Masks.writeRegister,
    show entry.val + 1 < 16 by have := entry.isLt; omega]

theorem mask_read_after_writeRegister (registers : ProofsLean.MNCore.Masks.RegisterFile)
    (entry : Fin 15) (cycle : Fin 4) (flags : BitVec 4) :
    ProofsLean.MNCore.Masks.readEntry
      (ProofsLean.MNCore.Masks.writeRegister registers entry cycle flags (BitVec.allOnes 4))
      ⟨entry.val + 1, by have := entry.isLt; omega⟩ cycle = flags := by
  simp [ProofsLean.MNCore.Masks.readEntry, ProofsLean.MNCore.Masks.writeRegister,
    show entry.val + 1 < 16 by have := entry.isLt; omega]
  change flags &&& BitVec.allOnes 4 = flags
  exact BitVec.and_allOnes

theorem parsedIntegerMaskStep_readback (files : IntegerRegisterFiles)
    (sourceX sourceY : DirectMemoryAccess) (entry : Fin 15) (cycle : Fin 4)
    (selection : BitVec 4) (op : ParsedOp)
    (sourceXRounded sourceYRounded : Bool)
    (precision : IntegerALU.Precision) (aluOp : IntegerALU.Op)
    (selected : op.integerRequest = .ok (.integer precision aluOp))
    (reduced : Bool) :
    ∃ nextFiles,
      parsedIntegerMaskRegisterStep files sourceX sourceY entry cycle selection op
        sourceXRounded sourceYRounded reduced =
        .ok nextFiles ∧
      ProofsLean.MNCore.Masks.readEntry nextFiles.maskRegisters
        ⟨entry.val + 1, by have := entry.isLt; omega⟩ cycle =
        integerFlagsVector (IntegerALU.evaluateBus precision aluOp
          (ParsedIntegerInput.applyRounding sourceXRounded
            (pack (readDirectAccess files sourceX)))
          (ParsedIntegerInput.applyRounding sourceYRounded
            (pack (readDirectAccess files sourceY))) reduced) &&& selection := by
  let output := IntegerALU.evaluateBus precision aluOp
    (ParsedIntegerInput.applyRounding sourceXRounded (pack (readDirectAccess files sourceX)))
    (ParsedIntegerInput.applyRounding sourceYRounded (pack (readDirectAccess files sourceY))) reduced
  refine ⟨{ files with maskRegisters :=
      (ProofsLean.MNCore.Masks.writeRegister files.maskRegisters entry cycle
        (integerFlagsVector output) selection) }, ?_, ?_⟩
  · have selectedExec := integer_request_is_execution_request op precision aluOp selected
    have hEval := parsed_integer_evaluation_uses_requested_semantics op precision aluOp selectedExec
      (ParsedIntegerInput.applyRounding sourceXRounded (pack (readDirectAccess files sourceX)))
      (ParsedIntegerInput.applyRounding sourceYRounded (pack (readDirectAccess files sourceY)))
      reduced
    unfold parsedIntegerMaskRegisterStep evaluateParsedIntegerMaskSources
    rw [hEval]
  · exact mask_read_after_selected_write files.maskRegisters entry cycle
      (integerFlagsVector output) selection

theorem parsed_iinc_output_eq_incrementPair (files : IntegerRegisterFiles)
    (address : Fin Bank.lm0.capacity) :
    (parsedIntegerRegisterOutput files ⟨.lm0, .long, address⟩
      ⟨.lm0, .long, address⟩ .word (.arith .inc false) false).value.high =
      ProofsLean.MNCore.PlusOne.incrementPair
        (files.lm0 address) (files.lm0 (advance .lm0 address 1)) := by
  have hzero : advance .lm0 address 0 = address := by
    apply Fin.ext
    simp [advance, Nat.mod_eq_of_lt address.isLt]
  have hread0 : readWords .lm0 .long files.lm0 address 0 = files.lm0 address := by
    simp [readWords, count, Width.words, advance, Nat.mod_eq_of_lt address.isLt]
  have hread1 : readWords .lm0 .long files.lm0 address 1 =
      files.lm0 (advance .lm0 address 1) := by
    simp [readWords, count, Width.words]
  simp [parsedIntegerRegisterOutput, readDirectAccess, readRegisterBank,
    ProofsLean.MNCore.PlusOne.incrementPair, pack, hread0, hread1,
    IntegerALU.evaluateBus, IntegerALU.lane, IntegerALU.Precision.lanes,
    IntegerALU.Precision.width, IntegerALU.evaluateLane, IntegerALU.arithmetic,
    List.range, List.range.loop]

def plusOneFiles (state : ProofsLean.MNCore.PlusOne.State) : IntegerRegisterFiles where
  lm0 := ProofsLean.MNCore.PlusOne.sourceMemory state
  lm1 := fun address =>
    if h : address.val < 16 then state.lm1 ⟨address.val, h⟩ else 0
  grf0 := fun _ => 0
  grf1 := fun _ => 0
  t := fun _ => 0
  maskRegisters := fun _ _ => 0

theorem plusOneFiles_lm0 (state : ProofsLean.MNCore.PlusOne.State) :
    (plusOneFiles state).lm0 = ProofsLean.MNCore.PlusOne.sourceMemory state := rfl

theorem plusOneFiles_lm1_word (state : ProofsLean.MNCore.PlusOne.State)
    (address : Fin 16) :
    (plusOneFiles state).lm1 ⟨address.val, Nat.lt_trans address.isLt (by decide)⟩ =
      state.lm1 address := by
  simp [plusOneFiles]

def plusOneMemoryAddress (address : Fin 16) : Fin Bank.lm0.capacity :=
  ⟨address.val, by have h := address.isLt; change address.val < 4096; omega⟩

theorem plusOne_cycleLow_eq_advance (line : ProofsLean.MNCore.PlusOne.Line)
    (cycle : Fin 4) :
    plusOneMemoryAddress (ProofsLean.MNCore.PlusOne.cycleLow line cycle) =
      advance .lm0 (plusOneMemoryAddress
        (ProofsLean.MNCore.PlusOne.cycleHigh line cycle)) 1 := by
  apply Fin.ext
  simp [plusOneMemoryAddress, advance, Bank.capacity,
    ProofsLean.MNCore.PlusOne.cycleHigh,
    ProofsLean.MNCore.PlusOne.cycleLow]
  have hl := line.isLt
  have hc := cycle.isLt
  omega

theorem parsed_iinc_cycle_matches_plusOne
    (state : ProofsLean.MNCore.PlusOne.State)
    (line : ProofsLean.MNCore.PlusOne.Line) (cycle : Fin 4) :
    (parsedIntegerRegisterOutput (plusOneFiles state)
      ⟨.lm0, .long, plusOneMemoryAddress
        (ProofsLean.MNCore.PlusOne.cycleHigh line cycle)⟩
      ⟨.lm0, .long, plusOneMemoryAddress
        (ProofsLean.MNCore.PlusOne.cycleHigh line cycle)⟩
      .word (.arith .inc false) false).value.high =
      ProofsLean.MNCore.PlusOne.cycleOutput state line cycle := by
  have highBound : (ProofsLean.MNCore.PlusOne.cycleHigh line cycle).val < 16 := by
    simp [ProofsLean.MNCore.PlusOne.cycleHigh]
    have hl := line.isLt
    have hc := cycle.isLt
    omega
  have highRead : ProofsLean.MNCore.PlusOne.sourceMemory state
      (plusOneMemoryAddress (ProofsLean.MNCore.PlusOne.cycleHigh line cycle)) =
      state.lm0 (ProofsLean.MNCore.PlusOne.cycleHigh line cycle) := by
    simp [ProofsLean.MNCore.PlusOne.sourceMemory,
      plusOneMemoryAddress, highBound]
  have lowRead : ProofsLean.MNCore.PlusOne.sourceMemory state
      (advance .lm0 (plusOneMemoryAddress
        (ProofsLean.MNCore.PlusOne.cycleHigh line cycle)) 1) =
      state.lm0 (ProofsLean.MNCore.PlusOne.cycleLow line cycle) := by
    rw [← plusOne_cycleLow_eq_advance]
    have lowBound : (ProofsLean.MNCore.PlusOne.cycleLow line cycle).val < 16 := by
      simp [ProofsLean.MNCore.PlusOne.cycleLow]
      have hl := line.isLt
      have hc := cycle.isLt
      omega
    simp [ProofsLean.MNCore.PlusOne.sourceMemory,
      plusOneMemoryAddress, lowBound]
  calc
    _ = ProofsLean.MNCore.PlusOne.incrementPair
        ((plusOneFiles state).lm0 (plusOneMemoryAddress
          (ProofsLean.MNCore.PlusOne.cycleHigh line cycle)))
        ((plusOneFiles state).lm0 (advance .lm0 (plusOneMemoryAddress
          (ProofsLean.MNCore.PlusOne.cycleHigh line cycle)) 1)) :=
      parsed_iinc_output_eq_incrementPair (plusOneFiles state)
        (plusOneMemoryAddress (ProofsLean.MNCore.PlusOne.cycleHigh line cycle))
    _ = ProofsLean.MNCore.PlusOne.cycleOutput state line cycle := by
      rw [plusOneFiles_lm0, highRead, lowRead]
      calc
        ProofsLean.MNCore.PlusOne.incrementPair
            (state.lm0 (ProofsLean.MNCore.PlusOne.cycleHigh line cycle))
            (state.lm0 (ProofsLean.MNCore.PlusOne.cycleLow line cycle)) =
          ProofsLean.MNCore.PlusOne.busWord state
              (ProofsLean.MNCore.PlusOne.cycleHigh line cycle) ++
            ProofsLean.MNCore.PlusOne.busWord state
              (ProofsLean.MNCore.PlusOne.cycleLow line cycle) :=
          ProofsLean.MNCore.PlusOne.cycle_pair_bus state line cycle
        _ = ProofsLean.MNCore.PlusOne.cycleOutput state line cycle := by
          simpa [ProofsLean.MNCore.PlusOne.cycleOutput] using
            (ProofsLean.MNCore.PlusOne.cycle_alu_output state line cycle).symm

theorem parsed_iinc_cycle_high_word_matches_plusOne
    (state : ProofsLean.MNCore.PlusOne.State)
    (line : ProofsLean.MNCore.PlusOne.Line) (cycle : Fin 4) :
    unpackALUBus (parsedIntegerRegisterOutput (plusOneFiles state)
      ⟨.lm0, .long, plusOneMemoryAddress
        (ProofsLean.MNCore.PlusOne.cycleHigh line cycle)⟩
      ⟨.lm0, .long, plusOneMemoryAddress
        (ProofsLean.MNCore.PlusOne.cycleHigh line cycle)⟩
      .word (.arith .inc false) false).value 0 =
      (ProofsLean.MNCore.PlusOne.step line state).lm1
        (ProofsLean.MNCore.PlusOne.cycleHigh line cycle) := by
  rw [unpackALUBus, parsed_iinc_cycle_matches_plusOne]
  exact (ProofsLean.MNCore.PlusOne.step_writes_cycle_output_high
    line state cycle).symm

theorem parsed_iinc_cycle_low_word_matches_plusOne
    (state : ProofsLean.MNCore.PlusOne.State)
    (line : ProofsLean.MNCore.PlusOne.Line) (cycle : Fin 4) :
    unpackALUBus (parsedIntegerRegisterOutput (plusOneFiles state)
      ⟨.lm0, .long, plusOneMemoryAddress
        (ProofsLean.MNCore.PlusOne.cycleHigh line cycle)⟩
      ⟨.lm0, .long, plusOneMemoryAddress
        (ProofsLean.MNCore.PlusOne.cycleHigh line cycle)⟩
      .word (.arith .inc false) false).value 1 =
      (ProofsLean.MNCore.PlusOne.step line state).lm1
        (ProofsLean.MNCore.PlusOne.cycleLow line cycle) := by
  rw [unpackALUBus, parsed_iinc_cycle_matches_plusOne]
  exact (ProofsLean.MNCore.PlusOne.step_writes_cycle_output_low
    line state cycle).symm


def plusOneParsedCycleLocations (base : Nat) (cycle : Fin 4) :
    Option (DirectMemoryAccess × DirectMemoryAccess × DirectMemoryAccess) :=
  (ParsedExpr.toDirectIntegerAccesses?
    (ProofsLean.MNCore.Issue.plusOneParsedAt base) 0 cycle 0 0 0).map
      ParsedIntegerAccesses.locations

theorem plusOneFirstLine_fourCycleLowering :
    (List.finRange 4).map (plusOneParsedCycleLocations 0) =
      [some (⟨.lm0, .long, ⟨0, by decide⟩⟩,
        ⟨.lm0, .long, ⟨0, by decide⟩⟩, ⟨.lm1, .long, ⟨0, by decide⟩⟩),
       some (⟨.lm0, .long, ⟨2, by decide⟩⟩,
        ⟨.lm0, .long, ⟨2, by decide⟩⟩, ⟨.lm1, .long, ⟨2, by decide⟩⟩),
       some (⟨.lm0, .long, ⟨4, by decide⟩⟩,
        ⟨.lm0, .long, ⟨4, by decide⟩⟩, ⟨.lm1, .long, ⟨4, by decide⟩⟩),
       some (⟨.lm0, .long, ⟨6, by decide⟩⟩,
        ⟨.lm0, .long, ⟨6, by decide⟩⟩, ⟨.lm1, .long, ⟨6, by decide⟩⟩)] := by decide

theorem plusOneSecondLine_fourCycleLowering :
    (List.finRange 4).map (plusOneParsedCycleLocations 8) =
      [some (⟨.lm0, .long, ⟨8, by decide⟩⟩,
        ⟨.lm0, .long, ⟨8, by decide⟩⟩, ⟨.lm1, .long, ⟨8, by decide⟩⟩),
       some (⟨.lm0, .long, ⟨10, by decide⟩⟩,
        ⟨.lm0, .long, ⟨10, by decide⟩⟩, ⟨.lm1, .long, ⟨10, by decide⟩⟩),
       some (⟨.lm0, .long, ⟨12, by decide⟩⟩,
        ⟨.lm0, .long, ⟨12, by decide⟩⟩, ⟨.lm1, .long, ⟨12, by decide⟩⟩),
       some (⟨.lm0, .long, ⟨14, by decide⟩⟩,
        ⟨.lm0, .long, ⟨14, by decide⟩⟩, ⟨.lm1, .long, ⟨14, by decide⟩⟩)] := by decide


theorem parsedIntegerAccesses_exists_of_locations
    (lowered : Option ParsedIntegerAccesses)
    (locations : DirectMemoryAccess × DirectMemoryAccess × DirectMemoryAccess)
    (h : lowered.map ParsedIntegerAccesses.locations = some locations) :
    ∃ accesses, lowered = some accesses ∧ accesses.locations = locations := by
  cases lowered with
  | none => simp at h
  | some accesses => exact ⟨accesses, rfl, Option.some.inj h⟩

theorem plusOneFirstLine_cycle_lowers (cycle : Fin 4) :
    ∃ accesses,
      ParsedExpr.toDirectIntegerAccesses?
        ProofsLean.MNCore.Issue.plusOneParsed 0 cycle 0 0 0 = some accesses ∧
      accesses.locations =
        (⟨.lm0, .long, ⟨2 * cycle.val, by have hc := cycle.isLt; change 2 * cycle.val < 4096; omega⟩⟩,
         ⟨.lm0, .long, ⟨2 * cycle.val, by have hc := cycle.isLt; change 2 * cycle.val < 4096; omega⟩⟩,
         ⟨.lm1, .long, ⟨2 * cycle.val, by have hc := cycle.isLt; change 2 * cycle.val < 4096; omega⟩⟩) := by
  have hc := cycle.isLt
  have cases : cycle.val = 0 ∨ cycle.val = 1 ∨ cycle.val = 2 ∨ cycle.val = 3 := by omega
  rcases cases with h0 | h1 | h2 | h3
  · have same : cycle = 0 := Fin.ext h0
    subst cycle
    exact parsedIntegerAccesses_exists_of_locations _ _ (by decide)
  · have same : cycle = 1 := Fin.ext h1
    subst cycle
    exact parsedIntegerAccesses_exists_of_locations _ _ (by decide)
  · have same : cycle = 2 := Fin.ext h2
    subst cycle
    exact parsedIntegerAccesses_exists_of_locations _ _ (by decide)
  · have same : cycle = 3 := Fin.ext h3
    subst cycle
    exact parsedIntegerAccesses_exists_of_locations _ _ (by decide)

theorem plusOneSecondLine_cycle_lowers (cycle : Fin 4) :
    ∃ accesses,
      ParsedExpr.toDirectIntegerAccesses?
        ProofsLean.MNCore.Issue.plusOneSecondParsed 0 cycle 0 0 0 = some accesses ∧
      accesses.locations =
        (⟨.lm0, .long, ⟨8 + 2 * cycle.val, by have hc := cycle.isLt; change 8 + 2 * cycle.val < 4096; omega⟩⟩,
         ⟨.lm0, .long, ⟨8 + 2 * cycle.val, by have hc := cycle.isLt; change 8 + 2 * cycle.val < 4096; omega⟩⟩,
         ⟨.lm1, .long, ⟨8 + 2 * cycle.val, by have hc := cycle.isLt; change 8 + 2 * cycle.val < 4096; omega⟩⟩) := by
  have hc := cycle.isLt
  have cases : cycle.val = 0 ∨ cycle.val = 1 ∨ cycle.val = 2 ∨ cycle.val = 3 := by omega
  rcases cases with h0 | h1 | h2 | h3
  · have same : cycle = 0 := Fin.ext h0
    subst cycle
    exact parsedIntegerAccesses_exists_of_locations _ _ (by decide)
  · have same : cycle = 1 := Fin.ext h1
    subst cycle
    exact parsedIntegerAccesses_exists_of_locations _ _ (by decide)
  · have same : cycle = 2 := Fin.ext h2
    subst cycle
    exact parsedIntegerAccesses_exists_of_locations _ _ (by decide)
  · have same : cycle = 3 := Fin.ext h3
    subst cycle
    exact parsedIntegerAccesses_exists_of_locations _ _ (by decide)

theorem direct_access_write_readback (files : IntegerRegisterFiles)
    (destination : DirectMemoryAccess) (data : WordBus) (index : Fin 4)
    (within : index.val < count destination.bank destination.width) :
    readDirectAccess (writeDirectAccess files destination data) destination index = data index := by
  cases destination with
  | mk bank width address =>
    exact readRegisterBank_after_write files bank width address data index within


theorem parsedIntegerRegisterStep_succeeds (files : IntegerRegisterFiles)
    (sourceX sourceY destination : DirectMemoryAccess) (op : ParsedOp)
    (reduced : Bool) (precision : IntegerALU.Precision) (aluOp : IntegerALU.Op)
    (selected : op.integerRequest = .ok (.integer precision aluOp)) :
    parsedIntegerRegisterStep files sourceX sourceY destination op reduced =
      .ok (writeDirectAccess files destination
        (unpackALUBus (parsedIntegerRegisterOutput files sourceX sourceY
          precision aluOp reduced).value)) := by
  have selectedExec : op.executionRequest = .ok (.integer precision aluOp) := by
    exact integer_request_is_execution_request op precision aluOp selected
  simp [parsedIntegerRegisterStep, evaluateParsedIntegerAlu, selectedExec,
    parsedIntegerRegisterOutput, evaluateParsedExecutionRequest]

theorem parsedIntegerRegisterStep_readback (files : IntegerRegisterFiles)
    (sourceX sourceY destination : DirectMemoryAccess) (op : ParsedOp)
    (reduced : Bool) (precision : IntegerALU.Precision) (aluOp : IntegerALU.Op)
    (selected : op.integerRequest = .ok (.integer precision aluOp))
    (index : Fin 4) (within : index.val < count destination.bank destination.width) :
    ∃ nextFiles,
      parsedIntegerRegisterStep files sourceX sourceY destination op reduced = .ok nextFiles ∧
      readDirectAccess nextFiles destination index =
        unpackALUBus (parsedIntegerRegisterOutput files sourceX sourceY
          precision aluOp reduced).value index := by
  refine ⟨writeDirectAccess files destination
    (unpackALUBus (parsedIntegerRegisterOutput files sourceX sourceY
      precision aluOp reduced).value),
    parsedIntegerRegisterStep_succeeds files sourceX sourceY destination op reduced
      precision aluOp selected, ?_⟩
  exact direct_access_write_readback files destination
    (unpackALUBus (parsedIntegerRegisterOutput files sourceX sourceY
      precision aluOp reduced).value) index within

theorem executeParsedIntegerExpr_readback (files : IntegerRegisterFiles)
    (expression : ParsedExpr) (pe cycle : Fin 4) (bar0 bar1 : BitVec 12)
    (tWord : BitVec 32) (accesses : ParsedIntegerAccesses)
    (lowered : ParsedExpr.toDirectIntegerAccesses? expression pe cycle bar0 bar1 tWord =
      some accesses)
    (index : Fin 4)
    (within : index.val < count accesses.destination.bank accesses.destination.width) :
    ∃ precision aluOp nextFiles,
      accesses.op.integerRequest = .ok (.integer precision aluOp) ∧
      executeParsedIntegerExpr? files expression pe cycle bar0 bar1 tWord =
        some (.ok nextFiles) ∧
      readDirectAccess nextFiles accesses.destination index =
        unpackALUBus (parsedIntegerRegisterOutput files accesses.sourceX
          accesses.sourceY precision aluOp false).value index := by
  rcases accesses.hasIntegerRequest with ⟨precision, aluOp, selected⟩
  refine ⟨precision, aluOp,
    writeDirectAccess files accesses.destination
      (unpackALUBus (parsedIntegerRegisterOutput files accesses.sourceX
        accesses.sourceY precision aluOp false).value), selected, ?_, ?_⟩
  · simp only [executeParsedIntegerExpr?, lowered, Option.some.injEq]
    exact parsedIntegerRegisterStep_succeeds files accesses.sourceX accesses.sourceY
      accesses.destination accesses.op false precision aluOp selected
  · exact direct_access_write_readback files accesses.destination
      (unpackALUBus (parsedIntegerRegisterOutput files accesses.sourceX
        accesses.sourceY precision aluOp false).value) index within

theorem executeParsedIntegerExpr_lm0_preserved (files : IntegerRegisterFiles)
    (expression : ParsedExpr) (pe cycle : Fin 4) (bar0 bar1 : BitVec 12)
    (tWord : BitVec 32) (accesses : ParsedIntegerAccesses)
    (lowered : ParsedExpr.toDirectIntegerAccesses? expression pe cycle bar0 bar1 tWord =
      some accesses)
    (destinationLM1 : accesses.destination.bank = .lm1) :
    ∃ nextFiles,
      executeParsedIntegerExpr? files expression pe cycle bar0 bar1 tWord =
        some (.ok nextFiles) ∧ nextFiles.lm0 = files.lm0 := by
  obtain ⟨precision, aluOp, selected⟩ := accesses.hasIntegerRequest
  let nextFiles := writeDirectAccess files accesses.destination
    (unpackALUBus (parsedIntegerRegisterOutput files accesses.sourceX
      accesses.sourceY precision aluOp false).value)
  refine ⟨nextFiles, ?_, ?_⟩
  · simp [executeParsedIntegerExpr?, lowered, nextFiles,
      parsedIntegerRegisterStep_succeeds files accesses.sourceX accesses.sourceY
        accesses.destination accesses.op false precision aluOp selected]
  · exact writeDirectAccess_lm0_preserved files accesses.destination _ destinationLM1

theorem executeParsedIntegerExprCycles_success (files : IntegerRegisterFiles)
    (expression : ParsedExpr) (pe : Fin 4) (cycles : List (Fin 4))
    (bar0 bar1 : BitVec 12) (tWord : BitVec 32)
    (lowered : ∀ cycle ∈ cycles, ∃ accesses,
      ParsedExpr.toDirectIntegerAccesses? expression pe cycle bar0 bar1 tWord =
        some accesses) :
    ∃ result, executeParsedIntegerExprCycles? files expression pe cycles
      bar0 bar1 tWord = some result := by
  induction cycles generalizing files with
  | nil => exact ⟨files, rfl⟩
  | cons cycle rest ih =>
      obtain ⟨accesses, headLowered⟩ := lowered cycle (by simp)
      obtain ⟨precision, aluOp, selected⟩ := accesses.hasIntegerRequest
      let nextFiles := writeDirectAccess files accesses.destination
        (unpackALUBus (parsedIntegerRegisterOutput files accesses.sourceX
          accesses.sourceY precision aluOp false).value)
      have firstStep : executeParsedIntegerExpr? files expression pe cycle bar0 bar1 tWord =
          some (.ok nextFiles) := by
        simp [executeParsedIntegerExpr?, headLowered, nextFiles,
          parsedIntegerRegisterStep_succeeds files accesses.sourceX accesses.sourceY
            accesses.destination accesses.op false precision aluOp selected]
      have tailLowered : ∀ next ∈ rest, ∃ nextAccesses,
          ParsedExpr.toDirectIntegerAccesses? expression pe next bar0 bar1 tWord =
            some nextAccesses := by
        intro next member
        exact lowered next (by simp [member])
      obtain ⟨result, restSteps⟩ := ih nextFiles tailLowered
      refine ⟨result, ?_⟩
      simp [executeParsedIntegerExprCycles?, firstStep, restSteps]

theorem executeParsedIntegerExprCycles_lm0_preserved (files : IntegerRegisterFiles)
    (expression : ParsedExpr) (pe : Fin 4) (cycles : List (Fin 4))
    (bar0 bar1 : BitVec 12) (tWord : BitVec 32)
    (lowered : ∀ cycle ∈ cycles, ∃ accesses,
      ParsedExpr.toDirectIntegerAccesses? expression pe cycle bar0 bar1 tWord =
        some accesses ∧ accesses.destination.bank = .lm1) :
    ∃ result, executeParsedIntegerExprCycles? files expression pe cycles
      bar0 bar1 tWord = some result ∧ result.lm0 = files.lm0 := by
  induction cycles generalizing files with
  | nil => exact ⟨files, rfl, rfl⟩
  | cons cycle rest ih =>
      obtain ⟨accesses, headLowered, destinationLM1⟩ := lowered cycle (by simp)
      obtain ⟨middle, firstStep, middleLM0⟩ :=
        executeParsedIntegerExpr_lm0_preserved files expression pe cycle bar0 bar1 tWord
          accesses headLowered destinationLM1
      have tailLowered : ∀ next ∈ rest, ∃ nextAccesses,
          ParsedExpr.toDirectIntegerAccesses? expression pe next bar0 bar1 tWord =
            some nextAccesses ∧ nextAccesses.destination.bank = .lm1 := by
        intro next member
        exact lowered next (by simp [member])
      obtain ⟨result, restSteps, resultLM0⟩ := ih middle tailLowered
      refine ⟨result, ?_, ?_⟩
      · simp [executeParsedIntegerExprCycles?, firstStep, restSteps]
      · rw [resultLM0, middleLM0]

theorem ParsedExpr.toDirectIntegerAccesses?_preserves_op
    (expression : ParsedExpr) (pe cycle : Fin 4)
    (bar0 bar1 : BitVec 12) (tWord : BitVec 32)
    (accesses : ParsedIntegerAccesses)
    (lowered : ParsedExpr.toDirectIntegerAccesses? expression pe cycle bar0 bar1 tWord =
      some accesses) :
    accesses.op = expression.op := by
  unfold ParsedExpr.toDirectIntegerAccesses? at lowered
  repeat' (split at lowered <;> simp_all)
  all_goals
    rcases lowered with ⟨_, _, haccess⟩
    cases haccess
    rfl

theorem plusOneParsedAt_lowering_selects_iinc (base : Nat) (cycle : Fin 4)
    (accesses : ParsedIntegerAccesses)
    (lowered : ParsedExpr.toDirectIntegerAccesses?
      (ProofsLean.MNCore.Issue.plusOneParsedAt base) 0 cycle 0 0 0 = some accesses) :
    accesses.op.integerRequest = .ok (.integer .word (.arith .inc false)) := by
  rw [ParsedExpr.toDirectIntegerAccesses?_preserves_op
    (ProofsLean.MNCore.Issue.plusOneParsedAt base) 0 cycle 0 0 0 accesses lowered]
  simp [ProofsLean.MNCore.Issue.plusOneParsedAt,
    ProofsLean.MNCore.Issue.ParsedOp.integerRequest,
    ParsedAluName.supportsIntegerAt, ParsedAluName.toIntegerOp,
    ParsedPrecision.laneWidth]

theorem executeParsedIntegerExpr_plusOne_cycle_writeback
    (state : ProofsLean.MNCore.PlusOne.State)
    (line : ProofsLean.MNCore.PlusOne.Line) (cycle : Fin 4)
    (expression : ParsedExpr) (accesses : ParsedIntegerAccesses)
    (lowered : ParsedExpr.toDirectIntegerAccesses? expression 0 cycle 0 0 0 =
      some accesses)
    (locations : accesses.locations =
      (⟨.lm0, .long, plusOneMemoryAddress
          (ProofsLean.MNCore.PlusOne.cycleHigh line cycle)⟩,
       ⟨.lm0, .long, plusOneMemoryAddress
          (ProofsLean.MNCore.PlusOne.cycleHigh line cycle)⟩,
       ⟨.lm1, .long, plusOneMemoryAddress
          (ProofsLean.MNCore.PlusOne.cycleHigh line cycle)⟩))
    (selected : accesses.op.integerRequest =
      .ok (.integer .word (.arith .inc false)))
    (index : Fin 4) (indexBound : index.val < 2) :
    ∃ nextFiles,
      executeParsedIntegerExpr? (plusOneFiles state) expression 0 cycle 0 0 0 =
        some (.ok nextFiles) ∧
      readDirectAccess nextFiles accesses.destination index =
        (ProofsLean.MNCore.PlusOne.step line state).lm1
          (if index.val = 0 then
            ProofsLean.MNCore.PlusOne.cycleHigh line cycle
          else ProofsLean.MNCore.PlusOne.cycleLow line cycle) := by
  have parts : accesses.sourceX =
      ⟨.lm0, .long, plusOneMemoryAddress
        (ProofsLean.MNCore.PlusOne.cycleHigh line cycle)⟩ ∧
      accesses.sourceY =
      ⟨.lm0, .long, plusOneMemoryAddress
        (ProofsLean.MNCore.PlusOne.cycleHigh line cycle)⟩ ∧
      accesses.destination =
      ⟨.lm1, .long, plusOneMemoryAddress
        (ProofsLean.MNCore.PlusOne.cycleHigh line cycle)⟩ := by
    simpa [ParsedIntegerAccesses.locations] using locations
  rcases parts with ⟨sourceX, sourceY, destination⟩
  have within : index.val < count accesses.destination.bank accesses.destination.width := by
    rw [destination]
    simp [count, ProofsLean.MNCore.PEMemory.Width.words]
    exact indexBound
  obtain ⟨precision, aluOp, nextFiles, selectedResult, executed, readback⟩ :=
    executeParsedIntegerExpr_readback (plusOneFiles state) expression 0 cycle 0 0 0
      accesses lowered index within
  have params : precision = .word ∧ aluOp = .arith .inc false := by
    rw [selected] at selectedResult
    cases selectedResult
    exact ⟨rfl, rfl⟩
  rcases params with ⟨rfl, rfl⟩
  refine ⟨nextFiles, executed, ?_⟩
  rw [readback, sourceX, sourceY]
  by_cases high : index.val = 0
  · have indexZero : index = 0 := Fin.ext high
    subst index
    simp
    simpa [unpackALUBus] using
      parsed_iinc_cycle_high_word_matches_plusOne state line cycle
  · have indexOne : index = 1 := Fin.ext (by omega)
    subst index
    simp
    simpa [unpackALUBus] using
      parsed_iinc_cycle_low_word_matches_plusOne state line cycle

theorem executePlusOneParsedLine_cycle_writeback
    (state : ProofsLean.MNCore.PlusOne.State)
    (line : ProofsLean.MNCore.PlusOne.Line) (cycle : Fin 4)
    (index : Fin 4) (indexBound : index.val < 2) :
    ∃ accesses nextFiles,
      ParsedExpr.toDirectIntegerAccesses?
        (ProofsLean.MNCore.Issue.plusOneParsedAt (8 * line.val)) 0 cycle 0 0 0 =
          some accesses ∧
      executeParsedIntegerExpr? (plusOneFiles state)
        (ProofsLean.MNCore.Issue.plusOneParsedAt (8 * line.val)) 0 cycle 0 0 0 =
          some (.ok nextFiles) ∧
      readDirectAccess nextFiles accesses.destination index =
        (ProofsLean.MNCore.PlusOne.step line state).lm1
          (if index.val = 0 then
            ProofsLean.MNCore.PlusOne.cycleHigh line cycle
          else ProofsLean.MNCore.PlusOne.cycleLow line cycle) := by
  cases line using Fin.cases with
  | zero =>
      rcases plusOneFirstLine_cycle_lowers cycle with
        ⟨accesses, lowered, locations⟩
      have loweredAt : ParsedExpr.toDirectIntegerAccesses?
          (ProofsLean.MNCore.Issue.plusOneParsedAt (8 * (0 : Fin 2).val))
          0 cycle 0 0 0 = some accesses := by
        simpa [ProofsLean.MNCore.Issue.plusOneParsed] using lowered
      have locationsAt : accesses.locations =
          (⟨.lm0, .long, plusOneMemoryAddress
              (ProofsLean.MNCore.PlusOne.cycleHigh (0 : Fin 2) cycle)⟩,
           ⟨.lm0, .long, plusOneMemoryAddress
              (ProofsLean.MNCore.PlusOne.cycleHigh (0 : Fin 2) cycle)⟩,
           ⟨.lm1, .long, plusOneMemoryAddress
              (ProofsLean.MNCore.PlusOne.cycleHigh (0 : Fin 2) cycle)⟩) := by
        let raw : Fin Bank.lm0.capacity :=
          ⟨2 * cycle.val, by have hc := cycle.isLt; change 2 * cycle.val < 4096; omega⟩
        have rawEq : raw = plusOneMemoryAddress
            (ProofsLean.MNCore.PlusOne.cycleHigh (0 : Fin 2) cycle) := by
          apply Fin.ext
          simp [raw, plusOneMemoryAddress, ProofsLean.MNCore.PlusOne.cycleHigh]
        have sourceEq : (⟨.lm0, .long, raw⟩ : DirectMemoryAccess) =
            ⟨.lm0, .long, plusOneMemoryAddress
              (ProofsLean.MNCore.PlusOne.cycleHigh (0 : Fin 2) cycle)⟩ := by
          congr 1
        have destEq : (⟨.lm1, .long, raw⟩ : DirectMemoryAccess) =
            ⟨.lm1, .long, plusOneMemoryAddress
              (ProofsLean.MNCore.PlusOne.cycleHigh (0 : Fin 2) cycle)⟩ := by
          congr 1
        rw [locations]
        exact Prod.ext sourceEq (Prod.ext sourceEq destEq)
      have selected := plusOneParsedAt_lowering_selects_iinc 0 cycle accesses loweredAt
      obtain ⟨nextFiles, executed, readback⟩ :=
        executeParsedIntegerExpr_plusOne_cycle_writeback state (0 : Fin 2) cycle
          (ProofsLean.MNCore.Issue.plusOneParsedAt 0) accesses loweredAt
          locationsAt selected index indexBound
      exact ⟨accesses, nextFiles, loweredAt, executed, readback⟩
  | succ line =>
      have lineEq : line = 0 := Fin.ext (by have h := line.isLt; omega)
      subst line
      rcases plusOneSecondLine_cycle_lowers cycle with
        ⟨accesses, lowered, locations⟩
      have loweredAt : ParsedExpr.toDirectIntegerAccesses?
          (ProofsLean.MNCore.Issue.plusOneParsedAt (8 * (1 : Fin 2).val))
          0 cycle 0 0 0 = some accesses := by
        simpa [ProofsLean.MNCore.Issue.plusOneSecondParsed] using lowered
      have locationsAt : accesses.locations =
          (⟨.lm0, .long, plusOneMemoryAddress
              (ProofsLean.MNCore.PlusOne.cycleHigh (1 : Fin 2) cycle)⟩,
           ⟨.lm0, .long, plusOneMemoryAddress
              (ProofsLean.MNCore.PlusOne.cycleHigh (1 : Fin 2) cycle)⟩,
           ⟨.lm1, .long, plusOneMemoryAddress
              (ProofsLean.MNCore.PlusOne.cycleHigh (1 : Fin 2) cycle)⟩) := by
        let raw : Fin Bank.lm0.capacity :=
          ⟨8 + 2 * cycle.val, by have hc := cycle.isLt; change 8 + 2 * cycle.val < 4096; omega⟩
        have rawEq : raw = plusOneMemoryAddress
            (ProofsLean.MNCore.PlusOne.cycleHigh (1 : Fin 2) cycle) := by
          apply Fin.ext
          simp [raw, plusOneMemoryAddress, ProofsLean.MNCore.PlusOne.cycleHigh]
        have sourceEq : (⟨.lm0, .long, raw⟩ : DirectMemoryAccess) =
            ⟨.lm0, .long, plusOneMemoryAddress
              (ProofsLean.MNCore.PlusOne.cycleHigh (1 : Fin 2) cycle)⟩ := by
          congr 1
        have destEq : (⟨.lm1, .long, raw⟩ : DirectMemoryAccess) =
            ⟨.lm1, .long, plusOneMemoryAddress
              (ProofsLean.MNCore.PlusOne.cycleHigh (1 : Fin 2) cycle)⟩ := by
          congr 1
        rw [locations]
        exact Prod.ext sourceEq (Prod.ext sourceEq destEq)
      have selected := plusOneParsedAt_lowering_selects_iinc 8 cycle accesses loweredAt
      obtain ⟨nextFiles, executed, readback⟩ :=
        executeParsedIntegerExpr_plusOne_cycle_writeback state (1 : Fin 2) cycle
          (ProofsLean.MNCore.Issue.plusOneParsedAt 8) accesses loweredAt
          locationsAt selected index indexBound
      exact ⟨accesses, nextFiles, loweredAt, executed, readback⟩

theorem plusOneParsedAt_cycle_lowers
    (line : ProofsLean.MNCore.PlusOne.Line) (cycle : Fin 4) :
    ∃ accesses, ParsedExpr.toDirectIntegerAccesses?
      (ProofsLean.MNCore.Issue.plusOneParsedAt (8 * line.val))
      0 cycle 0 0 0 = some accesses ∧ accesses.destination.bank = .lm1 := by
  cases line using Fin.cases with
  | zero =>
      obtain ⟨accesses, lowered, locations⟩ := plusOneFirstLine_cycle_lowers cycle
      have destinationLM1 : accesses.destination.bank = .lm1 := by
        have hbank := congrArg (fun locations => locations.2.2.bank) locations
        simpa [ParsedIntegerAccesses.locations] using hbank
      exact ⟨accesses,
        by simpa [ProofsLean.MNCore.Issue.plusOneParsed] using lowered,
        destinationLM1⟩
  | succ line =>
      have lineEq : line = 0 := Fin.ext (by have h := line.isLt; omega)
      subst line
      obtain ⟨accesses, lowered, locations⟩ := plusOneSecondLine_cycle_lowers cycle
      have destinationLM1 : accesses.destination.bank = .lm1 := by
        have hbank := congrArg (fun locations => locations.2.2.bank) locations
        simpa [ParsedIntegerAccesses.locations] using hbank
      exact ⟨accesses,
        by simpa [ProofsLean.MNCore.Issue.plusOneSecondParsed] using lowered,
        destinationLM1⟩

theorem executePlusOneParsedLine_cycles_succeed
    (files : IntegerRegisterFiles)
    (line : ProofsLean.MNCore.PlusOne.Line) :
    ∃ result, executeParsedIntegerExprCycles? files
      (ProofsLean.MNCore.Issue.plusOneParsedAt (8 * line.val)) 0
      (List.finRange 4) 0 0 0 = some result := by
  apply executeParsedIntegerExprCycles_success
  intro cycle _member
  obtain ⟨accesses, lowered, _⟩ := plusOneParsedAt_cycle_lowers line cycle
  exact ⟨accesses, lowered⟩

theorem executePlusOneParsedLine_cycles_preserveLM0
    (files : IntegerRegisterFiles)
    (line : ProofsLean.MNCore.PlusOne.Line) :
    ∃ result, executeParsedIntegerExprCycles? files
      (ProofsLean.MNCore.Issue.plusOneParsedAt (8 * line.val)) 0
      (List.finRange 4) 0 0 0 = some result ∧ result.lm0 = files.lm0 := by
  apply executeParsedIntegerExprCycles_lm0_preserved
  intro cycle _member
  exact plusOneParsedAt_cycle_lowers line cycle

def executePlusOneParsedAnswer? (files : IntegerRegisterFiles) :
    Option IntegerRegisterFiles :=
  match executeParsedIntegerExprCycles? files
      (ProofsLean.MNCore.Issue.plusOneParsedAt 0) 0 (List.finRange 4) 0 0 0 with
  | some firstLineFiles =>
      executeParsedIntegerExprCycles? firstLineFiles
        (ProofsLean.MNCore.Issue.plusOneParsedAt 8) 0 (List.finRange 4) 0 0 0
  | none => none

theorem executePlusOneParsedAnswer_succeeds (files : IntegerRegisterFiles) :
    ∃ result, executePlusOneParsedAnswer? files = some result := by
  obtain ⟨firstLineFiles, firstLineExecutes⟩ :=
    executePlusOneParsedLine_cycles_succeed files (0 : Fin 2)
  obtain ⟨result, secondLineExecutes⟩ :=
    executePlusOneParsedLine_cycles_succeed firstLineFiles (1 : Fin 2)
  have firstLineExecutes' : executeParsedIntegerExprCycles? files
      (ProofsLean.MNCore.Issue.plusOneParsedAt 0) 0
      (List.finRange 4) 0 0 0 = some firstLineFiles := by
    simpa using firstLineExecutes
  have secondLineExecutes' : executeParsedIntegerExprCycles? firstLineFiles
      (ProofsLean.MNCore.Issue.plusOneParsedAt 8) 0
      (List.finRange 4) 0 0 0 = some result := by
    simpa using secondLineExecutes
  refine ⟨result, ?_⟩
  unfold executePlusOneParsedAnswer?
  rw [firstLineExecutes']
  exact secondLineExecutes'

theorem executePlusOneParsedAnswer_preservesLM0 (files : IntegerRegisterFiles) :
    ∃ result, executePlusOneParsedAnswer? files = some result ∧
      result.lm0 = files.lm0 := by
  obtain ⟨firstLineFiles, firstLineExecutes, firstLineLM0⟩ :=
    executePlusOneParsedLine_cycles_preserveLM0 files (0 : Fin 2)
  obtain ⟨result, secondLineExecutes, resultLM0⟩ :=
    executePlusOneParsedLine_cycles_preserveLM0 firstLineFiles (1 : Fin 2)
  have firstLineExecutes' : executeParsedIntegerExprCycles? files
      (ProofsLean.MNCore.Issue.plusOneParsedAt 0) 0
      (List.finRange 4) 0 0 0 = some firstLineFiles := by
    simpa using firstLineExecutes
  have secondLineExecutes' : executeParsedIntegerExprCycles? firstLineFiles
      (ProofsLean.MNCore.Issue.plusOneParsedAt 8) 0
      (List.finRange 4) 0 0 0 = some result := by
    simpa using secondLineExecutes
  refine ⟨result, ?_, ?_⟩
  · unfold executePlusOneParsedAnswer?
    rw [firstLineExecutes']
    exact secondLineExecutes'
  · exact resultLM0.trans firstLineLM0

theorem executeParsedIntegerMaskExpr_readback (files : IntegerRegisterFiles)
    (expression : ParsedExpr) (pe cycle : Fin 4) (bar0 bar1 : BitVec 12)
    (tWord : BitVec 32) (directive : ParsedMaskDirective)
    (accesses : ParsedIntegerMaskAccesses)
    (lowered : parsedIntegerMaskExprAccesses? expression files.maskRegisters directive
      pe cycle bar0 bar1 tWord =
      some accesses) :
    ∃ precision aluOp nextFiles,
      accesses.op.integerRequest = .ok (.integer precision aluOp) ∧
      executeParsedIntegerMaskExpr? files expression pe cycle bar0 bar1 tWord directive =
        some (.ok nextFiles) ∧
      ProofsLean.MNCore.Masks.readEntry nextFiles.maskRegisters
        ⟨accesses.destination.val + 1, by have := accesses.destination.isLt; omega⟩ cycle =
        integerFlagsVector (parsedIntegerMaskRegisterOutput files accesses
          precision aluOp false) &&& accesses.selection := by
  rcases accesses.hasIntegerRequest with ⟨precision, aluOp, selected⟩
  let output := parsedIntegerMaskRegisterOutput files accesses precision aluOp false
  refine ⟨precision, aluOp,
    { files with maskRegisters :=
      (ProofsLean.MNCore.Masks.writeRegister files.maskRegisters accesses.destination cycle
        (integerFlagsVector output) accesses.selection) }, selected, ?_, ?_⟩
  · have selectedExec : accesses.op.executionRequest = .ok (.integer precision aluOp) := by
      exact integer_request_is_execution_request accesses.op precision aluOp selected
    have hEval := parsed_integer_evaluation_uses_requested_semantics accesses.op precision aluOp selectedExec
      (ParsedIntegerInput.applyRounding accesses.sourceXRounded
        (pack (readDirectAccess files accesses.sourceX)))
      (ParsedIntegerInput.applyRounding accesses.sourceYRounded
        (pack (readDirectAccess files accesses.sourceY))) false
    unfold executeParsedIntegerMaskExpr?
    rw [lowered]
    simp only [Option.some.injEq]
    unfold parsedIntegerMaskRegisterStep evaluateParsedIntegerMaskSources
    rw [hEval]
    rfl
  · exact mask_read_after_selected_write files.maskRegisters accesses.destination cycle
      (integerFlagsVector output) accesses.selection


end ProofsLean.MNCore.PEMemory
