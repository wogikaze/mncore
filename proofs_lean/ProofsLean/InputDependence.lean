import ProofsLean.LineExec

/-! # Read locality and the bank-word non-interference chain

A step's writes depend only on what it reads.  This module proves that for the
PE register words and lifts it to whole programs on `valueMachine`:

1. **Read locality** (§1–§2).  A direct PE-memory access resolves to one region
   of at most four words (`accessRegion`, `accessRegion_subset_advance`), and
   `readDirectAccess` is unchanged when the register files change outside that
   region (`readDirectAccess_congr`).  Every integer source operand is either a
   direct memory access (`.memory`), a constant bus (`.fixed`) or a forwarding
   slot (`.forward`), so the bus a line reads from an operand is unchanged
   outside that one region (`ParsedIntegerInput.readWithForwarding_congr_of_agree`,
   `ParsedIntegerInput.readsRegion_shape`).  The contrapositive
   (`exists_word_diff_of_readDirectAccess_ne`) exhibits a differing word inside
   the region whenever two read buses differ.

2. **Independence** (§3–§4).  If two register files agree on the region a
   prepared write reads, the prepared write is *the same write record*
   (`prepareParsedMaskedWriteWithForwarding_congr_of_agree`); its `data` bus is
   therefore identical (`prepareParsedMaskedWriteWithForwarding_data_eq_of_agree`).
   Committing the same write list to two files that agree on a word set `R`
   keeps them agreeing on `R` (`commitParsedMaskedWrites_congr_on`).

3. **Chain through a program** (§5).  If every line is *write-determined* on
   its read footprint (`LineDeterminedAt`) and the footprints avoid a difference
   set `D`, two executions from states that agree outside `D` end agreeing
   outside `D` (`execute_agreeOutside_of_determined`).  The contrapositive
   (`exists_footprint_meets_of_output_ne`): a differing output word forces some
   line's footprint to meet `D`.  `nop` lines satisfy the contract
   (`nop_lineDeterminedOn`).

4. **The concrete footprint** (§6).  `lineReadFootprint` is the union of the
   access regions of a `.pe` line's source operands at `firstPE`, as reported by
   the hazard-event lowering; `peRegisters_congr_of_commitList` turns a pinned
   commit list into word agreement.

The bank-word contract alone is not a theorem of the executor: the committed
write list also depends on non-bank channels (`WriteDetermination.lean`).  The
channel-aware contract that is discharged for real lines is in
`InputDependenceChannels.lean` … `ALUReadSetBound.lean`.

No `sorry`, no `admit`, no `native_decide`, no new axioms. -/

namespace ProofsLean.MNCore

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
set_option autoImplicit false

open Issue
open PEMemory

/-! ## 1. Word references, agreement, and the region of one access -/

/-- A concrete addressable 32-bit word of a PE register file.  The bank is part
of the reference so that agreement can be stated for the five files at once. -/
abbrev WordRef : Type := Sigma (fun bank : PEMemory.Bank => Fin bank.capacity)

/-- The value of one PE-register word. -/
def wordValue (files : IntegerRegisterFiles) (w : WordRef) : BitVec 32 :=
  match w with
  | ⟨.lm0, address⟩ => files.lm0 address
  | ⟨.lm1, address⟩ => files.lm1 address
  | ⟨.grf0, address⟩ => files.grf0 address
  | ⟨.grf1, address⟩ => files.grf1 address
  | ⟨.t, address⟩ => files.t address

@[simp] theorem wordValue_mk (files : IntegerRegisterFiles) (bank : PEMemory.Bank)
    (address : Fin bank.capacity) :
    wordValue files ⟨bank, address⟩ =
      (match bank with
       | .lm0 => files.lm0 address
       | .lm1 => files.lm1 address
       | .grf0 => files.grf0 address
       | .grf1 => files.grf1 address
       | .t => files.t address) := by
  cases bank <;> rfl

theorem wordValue_lm0 (files : IntegerRegisterFiles) (address : Fin PEMemory.Bank.lm0.capacity) :
    wordValue files ⟨.lm0, address⟩ = files.lm0 address := rfl

theorem wordValue_lm1 (files : IntegerRegisterFiles) (address : Fin PEMemory.Bank.lm1.capacity) :
    wordValue files ⟨.lm1, address⟩ = files.lm1 address := rfl

/-- **Agreement on a set of words.**  Two register files agree on `R` when they
store the same 32-bit value at every word of `R`. -/
def FilesAgreeOn (R : Set WordRef) (files files' : IntegerRegisterFiles) : Prop :=
  ∀ w, w ∈ R → wordValue files w = wordValue files' w

theorem filesAgreeOn_refl (R : Set WordRef) (files : IntegerRegisterFiles) :
    FilesAgreeOn R files files := fun _ _ => rfl

theorem filesAgreeOn_symm {R : Set WordRef} {files files' : IntegerRegisterFiles}
    (h : FilesAgreeOn R files files') : FilesAgreeOn R files' files :=
  fun w hw => (h w hw).symm

theorem filesAgreeOn_trans {R : Set WordRef} {files files' files'' : IntegerRegisterFiles}
    (h : FilesAgreeOn R files files') (h' : FilesAgreeOn R files' files'') :
    FilesAgreeOn R files files'' :=
  fun w hw => (h w hw).trans (h' w hw)

theorem FilesAgreeOn.mono {R R' : Set WordRef} {files files' : IntegerRegisterFiles}
    (h : FilesAgreeOn R files files') (subset : R' ⊆ R) : FilesAgreeOn R' files files' :=
  fun w hw => h w (subset hw)

/-- `advance` inverts `distance` at every capacity. -/
theorem nat_advance_distance_capacity (capacity start target : Nat) (hcap : 0 < capacity)
    (hs : start < capacity) (ht : target < capacity) :
    (start + (target + capacity - start) % capacity) % capacity = target := by
  rcases Nat.lt_or_ge target start with hlt | hge
  · have h1 : target + capacity - start < capacity := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : start + (target + capacity - start) = target + capacity := by omega
    rw [h2, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt ht
  · have h1 : target + capacity - start = (target - start) + capacity := by omega
    have h2 : target - start < capacity := by omega
    have h3 : (target - start + capacity) % capacity = target - start := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    rw [h1, h3]
    have h4 : start + (target - start) = target := by omega
    rw [h4, Nat.mod_eq_of_lt ht]

/-- **`advance` inverts `distance`** at every bank. -/
theorem advance_distance_capacity (bank : PEMemory.Bank) (start target : Fin bank.capacity) :
    advance bank start (distance bank start target) = target := by
  apply Fin.ext
  have ht := target.isLt
  have hs := start.isLt
  have hcap := bank.capacity_positive
  change (start.val + distance bank start target) % bank.capacity = target.val
  unfold distance
  exact nat_advance_distance_capacity bank.capacity start.val target.val hcap hs ht

/-- **The words covered by one direct access.**  A read or write of a direct
PE-memory access touches exactly the words at distance `< count bank width`
from the resolved address; `count` is at most four. -/
def accessRegion (access : DirectMemoryAccess) : Set WordRef :=
  match access with
  | ⟨bank, width, start⟩ =>
      {w | ∃ address : Fin bank.capacity,
        w = ⟨bank, address⟩ ∧ distance bank start address < count bank width}

theorem mem_accessRegion_iff (access : DirectMemoryAccess) (w : WordRef) :
    w ∈ accessRegion access ↔
      ∃ (address : Fin access.bank.capacity),
        w = ⟨access.bank, address⟩ ∧
          distance access.bank access.address address <
            count access.bank access.width := by
  cases access with
  | mk bank width start => rfl

theorem accessRegion_bank (access : DirectMemoryAccess) {w : WordRef}
    (hw : w ∈ accessRegion access) : w.1 = access.bank := by
  obtain ⟨bank, width, start⟩ := access
  obtain ⟨address, hwEq, within⟩ := (mem_accessRegion_iff ⟨bank, width, start⟩ w).mp hw
  rw [hwEq]

/-- **A direct access covers at most four words.**  The region is contained in
the four-word window starting at the resolved address. -/
theorem accessRegion_subset_advance (access : DirectMemoryAccess) :
    accessRegion access ⊆
      {w | ∃ i : Fin 4, w = ⟨access.bank, advance access.bank access.address i.val⟩} := by
  intro w hw
  obtain ⟨address, hwEq, within⟩ := (mem_accessRegion_iff access w).mp hw
  subst hwEq
  refine ⟨⟨distance access.bank access.address address,
    Nat.lt_of_lt_of_le within (count_le_four access.bank access.width)⟩, ?_⟩
  rw [advance_distance_capacity]

/-- A read of a window is the window word at the corresponding index, or zero
outside the written width. -/
theorem readWords_congr (bank : PEMemory.Bank) (width : PEMemory.Width) (memory memory' : PEMemory.Memory bank)
    (start : Fin bank.capacity)
    (h : ∀ address : Fin bank.capacity,
      distance bank start address < count bank width → memory address = memory' address) :
    readWords bank width memory start = readWords bank width memory' start := by
  funext index
  simp only [readWords]
  by_cases within : index.val < count bank width
  · rw [ite_eq_left within, ite_eq_left within]
    exact h (advance bank start index.val) (by rw [distance_advance]; exact within)
  · rw [ite_eq_right within, ite_eq_right within]

/-- **Read locality of one direct access.**  Changing the register files
outside `accessRegion access` does not change the four-word bus read by that
access.  This is the read half of the dependency kernel. -/
theorem readDirectAccess_congr (access : DirectMemoryAccess) (files files' :
    IntegerRegisterFiles) (h : FilesAgreeOn (accessRegion access) files files') :
    readDirectAccess files access = readDirectAccess files' access := by
  obtain ⟨bank, width, start⟩ := access
  cases bank with
  | lm0 =>
      show readWords .lm0 width files.lm0 start = readWords .lm0 width files'.lm0 start
      apply readWords_congr
      intro address within
      exact h ⟨.lm0, address⟩ ⟨address, rfl, within⟩
  | lm1 =>
      show readWords .lm1 width files.lm1 start = readWords .lm1 width files'.lm1 start
      apply readWords_congr
      intro address within
      exact h ⟨.lm1, address⟩ ⟨address, rfl, within⟩
  | grf0 =>
      show readWords .grf0 width files.grf0 start = readWords .grf0 width files'.grf0 start
      apply readWords_congr
      intro address within
      exact h ⟨.grf0, address⟩ ⟨address, rfl, within⟩
  | grf1 =>
      show readWords .grf1 width files.grf1 start = readWords .grf1 width files'.grf1 start
      apply readWords_congr
      intro address within
      exact h ⟨.grf1, address⟩ ⟨address, rfl, within⟩
  | t =>
      show readWords .t width files.t start = readWords .t width files'.t start
      apply readWords_congr
      intro address within
      exact h ⟨.t, address⟩ ⟨address, rfl, within⟩

/-- **The contrapositive engine at one access.**  If two register files read
different four-word buses at an access, then they differ at some word *inside*
that access's region.  This is the form used to trace a differing output back to
a differing input word. -/
theorem exists_word_diff_of_readDirectAccess_ne (access : DirectMemoryAccess)
    (files files' : IntegerRegisterFiles)
    (hne : readDirectAccess files access ≠ readDirectAccess files' access) :
    ∃ w, w ∈ accessRegion access ∧ wordValue files w ≠ wordValue files' w := by
  refine Classical.byContradiction fun none => ?_
  apply hne
  apply readDirectAccess_congr
  intro w hw
  refine Classical.byContradiction fun different => ?_
  exact none ⟨w, hw, different⟩

/-! ## 2. Read locality of one source operand

An integer source is a `.memory` access, a `.fixed` constant bus, or a
`.forward` slot.  Only the first reads the register files, and it reads exactly
the region of §1. -/

theorem ParsedIntegerInput.read_congr_memory (files files' : IntegerRegisterFiles)
    (access : DirectMemoryAccess) (rounded : Bool)
    (h : FilesAgreeOn (accessRegion access) files files') :
    ParsedIntegerInput.read files (.memory access rounded) =
      ParsedIntegerInput.read files' (.memory access rounded) := by
  simp only [ParsedIntegerInput.read, readDirectAccess_congr access files files' h]

theorem ParsedIntegerInput.read_fixed (files files' : IntegerRegisterFiles)
    (value : IntegerALU.Bus) :
    ParsedIntegerInput.read files (.fixed value) = ParsedIntegerInput.read files' (.fixed value) :=
  rfl

/-- **Rounding is a pure function of the bus**, so read agreement survives the
`.e` / rounding attribute. -/
theorem ParsedIntegerInput.readWithForwarding_rounding_congr
    (bus bus' : IntegerALU.Bus) (rounded : Bool) (h : bus = bus') :
    ParsedIntegerInput.applyRounding rounded bus =
      ParsedIntegerInput.applyRounding rounded bus' := by
  rw [h]

/-- **Read locality of a forwarding-aware source read.**  When the forwarding
slots agree, the bus read from an operand depends on the register files only
through the operand's own kind: a memory source through its region, a fixed
source not at all, and a forwarding source not at all. -/
theorem ParsedIntegerInput.readWithForwarding_congr_of_read
    (files files' : IntegerRegisterFiles) (slots : Forwarding.Slots)
    (cycle : Fin 4) (input : ParsedIntegerInput)
    (hRead : ParsedIntegerInput.read files input = ParsedIntegerInput.read files' input) :
    ParsedIntegerInput.readWithForwarding files slots cycle input =
      ParsedIntegerInput.readWithForwarding files' slots cycle input := by
  cases input with
  | memory access rounded => simpa [ParsedIntegerInput.readWithForwarding] using hRead
  | fixed value => simpa [ParsedIntegerInput.readWithForwarding] using hRead
  | forward kind rounded => simp [ParsedIntegerInput.readWithForwarding]

/-- **Read locality of a memory source through the forwarding layer.** -/
theorem ParsedIntegerInput.readWithForwarding_memory_congr
    (files files' : IntegerRegisterFiles) (slots : Forwarding.Slots)
    (cycle : Fin 4) (access : DirectMemoryAccess) (rounded : Bool)
    (h : FilesAgreeOn (accessRegion access) files files') :
    ParsedIntegerInput.readWithForwarding files slots cycle (.memory access rounded) =
      ParsedIntegerInput.readWithForwarding files' slots cycle (.memory access rounded) :=
  ParsedIntegerInput.readWithForwarding_congr_of_read files files' slots cycle _
    (ParsedIntegerInput.read_congr_memory files files' access rounded h)

/-! ## 3. Independence of one prepared write

A prepared write is a pure function of the two source reads: the lowered
destination, the mask selection and the flush selection are already fixed in
`accesses`, and the data bus is `unpackALUBus` of the evaluated ALU result.  So
agreement of the two reads gives *the same write record*, hence the same
committed data. -/

/-- **The read footprint of one integer source.**  A memory source reads its
one access region; fixed and forwarding sources read no PE-register word. -/
def ParsedIntegerInput.readsRegion : ParsedIntegerInput → Set WordRef
  | .memory access _ => accessRegion access
  | .fixed _ => ∅
  | .forward _ _ => ∅

theorem ParsedIntegerInput.readsRegion_memory (access : DirectMemoryAccess)
    (rounded : Bool) :
    ParsedIntegerInput.readsRegion (.memory access rounded) = accessRegion access := rfl

theorem ParsedIntegerInput.readsRegion_fixed (value : IntegerALU.Bus) :
    ParsedIntegerInput.readsRegion (.fixed value) = ∅ := rfl

theorem ParsedIntegerInput.readsRegion_forward (kind : Issue.ParsedForward)
    (rounded : Bool) :
    ParsedIntegerInput.readsRegion (.forward kind rounded) = ∅ := rfl

/-- **A source reads at most one region of at most four words.**  An integer
source is either a constant bus, a forwarding slot (both read no PE-register
word), or a single direct access whose region lies in one four-word window. -/
theorem ParsedIntegerInput.readsRegion_shape (input : ParsedIntegerInput) :
    ParsedIntegerInput.readsRegion input = ∅ ∨
      ∃ (access : DirectMemoryAccess) (rounded : Bool),
        input = .memory access rounded ∧
          ParsedIntegerInput.readsRegion input ⊆
            {w | ∃ i : Fin 4, w = ⟨access.bank, advance access.bank access.address i.val⟩} := by
  cases input with
  | memory access rounded =>
      exact Or.inr ⟨access, rounded, rfl, accessRegion_subset_advance access⟩
  | fixed value => exact Or.inl rfl
  | forward kind rounded => exact Or.inl rfl

/-- **A source is read-located by its footprint.**  When the register files
agree on the source's read region, both reads of the forwarding-aware source
return the same result. -/
theorem ParsedIntegerInput.readWithForwarding_congr_of_agree
    (files files' : IntegerRegisterFiles) (slots : Forwarding.Slots)
    (cycle : Fin 4) (input : ParsedIntegerInput)
    (h : FilesAgreeOn (ParsedIntegerInput.readsRegion input) files files') :
    ParsedIntegerInput.readWithForwarding files slots cycle input =
      ParsedIntegerInput.readWithForwarding files' slots cycle input := by
  cases input with
  | memory access rounded =>
      exact ParsedIntegerInput.readWithForwarding_memory_congr files files' slots cycle
        access rounded h
  | fixed value => rfl
  | forward kind rounded => rfl

/-- **The prepared write is determined by its two source reads.** -/
theorem prepareParsedMaskedWriteWithForwarding_congr
    (files files' : IntegerRegisterFiles) (slots : Forwarding.Slots)
    (cycle : Fin 4) (accesses : ParsedMaskedIntegerAccesses) (reduced : Bool)
    (hX : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX =
      ParsedIntegerInput.readWithForwarding files' slots cycle accesses.sourceX)
    (hY : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY =
      ParsedIntegerInput.readWithForwarding files' slots cycle accesses.sourceY) :
    prepareParsedMaskedWriteWithForwarding files slots cycle accesses reduced =
      prepareParsedMaskedWriteWithForwarding files' slots cycle accesses reduced := by
  unfold prepareParsedMaskedWriteWithForwarding
  cases hx : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX with
  | failure =>
      have hx' : ParsedIntegerInput.readWithForwarding files' slots cycle accesses.sourceX =
          .failure := by rw [← hX]; exact hx
      simp [hx, hx']
  | unknown =>
      have hx' : ParsedIntegerInput.readWithForwarding files' slots cycle accesses.sourceX =
          .unknown := by rw [← hX]; exact hx
      simp [hx, hx']
  | ok x =>
      have hx' : ParsedIntegerInput.readWithForwarding files' slots cycle accesses.sourceX =
          .ok x := by rw [← hX]; exact hx
      cases hy : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY with
      | failure =>
          have hy' : ParsedIntegerInput.readWithForwarding files' slots cycle accesses.sourceY =
              .failure := by rw [← hY]; exact hy
          simp [hx, hx', hy, hy']
      | unknown =>
          have hy' : ParsedIntegerInput.readWithForwarding files' slots cycle accesses.sourceY =
              .unknown := by rw [← hY]; exact hy
          simp [hx, hx', hy, hy']
      | ok y =>
          have hy' : ParsedIntegerInput.readWithForwarding files' slots cycle accesses.sourceY =
              .ok y := by rw [← hY]; exact hy
          cases he : Issue.evaluateParsedIntegerAlu accesses.op x y reduced with
          | failure => simp [hx, hx', hy, hy', he]
          | unknown => simp [hx, hx', hy, hy', he]
          | ok output => simp [hx, hx', hy, hy', he]

/-- **Independence of one prepared write.**  If the files agree on the read
regions of both sources, the prepared write is the same record. -/
theorem prepareParsedMaskedWriteWithForwarding_congr_of_agree
    (files files' : IntegerRegisterFiles) (slots : Forwarding.Slots)
    (cycle : Fin 4) (accesses : ParsedMaskedIntegerAccesses) (reduced : Bool)
    (hX : FilesAgreeOn (ParsedIntegerInput.readsRegion accesses.sourceX) files files')
    (hY : FilesAgreeOn (ParsedIntegerInput.readsRegion accesses.sourceY) files files') :
    prepareParsedMaskedWriteWithForwarding files slots cycle accesses reduced =
      prepareParsedMaskedWriteWithForwarding files' slots cycle accesses reduced :=
  prepareParsedMaskedWriteWithForwarding_congr files files' slots cycle accesses reduced
    (ParsedIntegerInput.readWithForwarding_congr_of_agree files files' slots cycle
      accesses.sourceX hX)
    (ParsedIntegerInput.readWithForwarding_congr_of_agree files files' slots cycle
      accesses.sourceY hY)

/-- **The committed data of a prepared write is independent of the input outside
the read regions.**  Both successful preparations produce the same write, so in
particular the same data bus. -/
theorem prepareParsedMaskedWriteWithForwarding_data_congr
    (files files' : IntegerRegisterFiles) (slots : Forwarding.Slots)
    (cycle : Fin 4) (accesses : ParsedMaskedIntegerAccesses) (reduced : Bool)
    (write write' : PreparedParsedMaskedWrite)
    (prepared : prepareParsedMaskedWriteWithForwarding files slots cycle accesses reduced =
      .ok write)
    (prepared' : prepareParsedMaskedWriteWithForwarding files' slots cycle accesses reduced =
      .ok write')
    (hX : FilesAgreeOn (ParsedIntegerInput.readsRegion accesses.sourceX) files files')
    (hY : FilesAgreeOn (ParsedIntegerInput.readsRegion accesses.sourceY) files files') :
    write = write' := by
  rw [prepareParsedMaskedWriteWithForwarding_congr_of_agree files files' slots cycle accesses
    reduced hX hY] at prepared
  exact StepResult.ok.inj (prepared.symm.trans prepared')

/-- The data-bus form of the same independence. -/
theorem prepareParsedMaskedWriteWithForwarding_data_eq_of_agree
    (files files' : IntegerRegisterFiles) (slots : Forwarding.Slots)
    (cycle : Fin 4) (accesses : ParsedMaskedIntegerAccesses) (reduced : Bool)
    (write write' : PreparedParsedMaskedWrite)
    (prepared : prepareParsedMaskedWriteWithForwarding files slots cycle accesses reduced =
      .ok write)
    (prepared' : prepareParsedMaskedWriteWithForwarding files' slots cycle accesses reduced =
      .ok write')
    (hX : FilesAgreeOn (ParsedIntegerInput.readsRegion accesses.sourceX) files files')
    (hY : FilesAgreeOn (ParsedIntegerInput.readsRegion accesses.sourceY) files files') :
    write.data = write'.data := by
  rw [prepareParsedMaskedWriteWithForwarding_data_congr files files' slots cycle accesses
    reduced write write' prepared prepared' hX hY]

/-! ## 4. Independence of a committed write list

Committing the same write list to two files that agree on `R` keeps them
agreeing on `R`: a word of `R` is either written (then both runs store the same
data through the same selection) or untouched (then the old agreement applies). -/

/-- A masked write is a selection between the old and the new word. -/
theorem mergeSelectedWord_congr {old old' new enable : BitVec 32} (h : old = old') :
    mergeSelectedWord old new enable = mergeSelectedWord old' new enable := by rw [h]

/-- The word-level form of `writeWordsMasked`. -/
theorem writeWordsMasked_apply (bank : PEMemory.Bank) (width : PEMemory.Width) (memory : Memory bank)
    (start target : Fin bank.capacity) (data : WordBus) (flags : BitVec 4)
    (longLong : Bool) :
    writeWordsMasked bank width memory start data flags longLong target =
      if within : distance bank start target < count bank width then
        mergeSelectedWord (memory target)
          (data ⟨distance bank start target,
            Nat.lt_of_lt_of_le within (count_le_four bank width)⟩)
          (selectedWordMask flags longLong
            ⟨distance bank start target,
              Nat.lt_of_lt_of_le within (count_le_four bank width)⟩)
      else memory target := by
  by_cases within : distance bank start target < count bank width
  · rw [dite_eq_left within,
      writeWordsMasked_at bank width memory start target data flags longLong within]
  · rw [dite_eq_right within]
    exact writeWordsMasked_preserves_outside bank width memory start target data flags
      longLong (Nat.le_of_not_lt within)

/-- A masked write at one word only depends on the old word at that word. -/
theorem writeWordsMasked_congr (bank : PEMemory.Bank) (width : PEMemory.Width) (memory memory' : Memory bank)
    (start target : Fin bank.capacity) (data : WordBus) (flags : BitVec 4)
    (longLong : Bool) (h : memory target = memory' target) :
    writeWordsMasked bank width memory start data flags longLong target =
      writeWordsMasked bank width memory' start data flags longLong target := by
  rw [writeWordsMasked_apply, writeWordsMasked_apply]
  by_cases within : distance bank start target < count bank width
  · rw [dite_eq_left within, dite_eq_left within, h]
  · rw [dite_eq_right within, dite_eq_right within]
    exact h

/-- Updating the mask-register file leaves every bank word unchanged. -/
theorem wordValue_update_maskRegisters (files : IntegerRegisterFiles)
    (masks : ProofsLean.MNCore.Masks.RegisterFile) (w : WordRef) :
    wordValue { files with maskRegisters := masks } w = wordValue files w := by
  obtain ⟨bank, address⟩ := w
  cases bank <;> rfl

/-- **One commit step is independent of the input outside `R`.**  Committing the
same prepared write to two files that agree on `R` keeps them agreeing on `R`. -/
theorem parsedMaskedCommitStep_word_congr (files files' : IntegerRegisterFiles)
    (write : PreparedParsedMaskedWrite) (R : Set WordRef)
    (hAgree : FilesAgreeOn R files files') (w : WordRef) (hw : w ∈ R) :
    wordValue (parsedMaskedCommitStep files write) w =
      wordValue (parsedMaskedCommitStep files' write) w := by
  obtain ⟨destination, maskUpdate, data, selection⟩ := write
  cases maskUpdate with
  | some update =>
      simp only [parsedMaskedCommitStep]
      rw [wordValue_update_maskRegisters, wordValue_update_maskRegisters]
      exact hAgree w hw
  | none =>
      cases destination with
      | none => simpa [parsedMaskedCommitStep] using hAgree w hw
      | some access =>
          obtain ⟨abank, awidth, aaddress⟩ := access
          obtain ⟨wbank, waddress⟩ := w
          have hW : wordValue files ⟨wbank, waddress⟩ =
              wordValue files' ⟨wbank, waddress⟩ := hAgree ⟨wbank, waddress⟩ hw
          cases wbank <;> cases abank <;>
            simp only [parsedMaskedCommitStep, writeDirectAccessMasked, writeRegisterBankMasked,
              wordValue] <;>
            first
            | exact hW
            | exact writeWordsMasked_congr _ _ _ _ _ _ _ _ _ hW

/-- **A commit list is independent of the input outside `R`.** -/
theorem commitParsedMaskedWrites_congr_on (files files' : IntegerRegisterFiles)
    (writes : List PreparedParsedMaskedWrite) (R : Set WordRef)
    (hAgree : FilesAgreeOn R files files') :
    FilesAgreeOn R (commitParsedMaskedWrites files writes)
      (commitParsedMaskedWrites files' writes) := by
  induction writes generalizing files files' with
  | nil => simpa [commitParsedMaskedWrites] using hAgree
  | cons write rest ih =>
      rw [commitParsedMaskedWrites_cons, commitParsedMaskedWrites_cons]
      exact ih _ _ (fun w hw => parsedMaskedCommitStep_word_congr files files' write R hAgree w hw)

/-! ## 5. The program-level chain

The independence of §4 is lifted to a whole program.  The only per-line input is
a *read footprint* and the statement that agreement on it determines the write
list committed to the observed PE.  Everything else — the lock-step induction,
the growing agreement set and the contrapositive — is proved here once. -/

/-- A line's step is the machine step of the sealed model. -/
def StepTo (line : InstructionLine) (state next : State) : Prop :=
  valueMachine.step line state = some next

theorem stepTo_iff (line : InstructionLine) (state next : State) :
    StepTo line state next ↔ valueMachine.step line state = some next :=
  Iff.rfl

/-- A write list that explains the observed PE's commit in one step. -/
def CommitsWrites (pe : PEId) (state next : State)
    (writes : List PreparedParsedMaskedWrite) : Prop :=
  next.peRegisters pe = commitParsedMaskedWrites (state.peRegisters pe) writes

/-- **Per-line write determination at one PE.**  Two states that agree on the
line's read footprint and both take the line to a next state commit the *same*
write list to `pe`.  For the plain integer executor this is §3: the prepared
writes are functions of the source reads, and a line's write list is the
concatenation of its prepared writes. -/
def LineDeterminedAt (footprint : InstructionLine → State → Set WordRef)
    (pe : PEId) (line : InstructionLine) : Prop :=
  ∀ (s s' next next' : State),
    FilesAgreeOn (footprint line s ∪ footprint line s')
      (s.peRegisters pe) (s'.peRegisters pe) →
    StepTo line s next → StepTo line s' next' →
    ∃ writes writes',
      CommitsWrites pe s next writes ∧ CommitsWrites pe s' next' writes' ∧ writes = writes'

/-- Per-line write determination at every PE. -/
def LineDeterminedOn (footprint : InstructionLine → State → Set WordRef)
    (line : InstructionLine) : Prop :=
  ∀ pe, LineDeterminedAt footprint pe line

/-- The uniform form of the per-line contract. -/
def LineWriteDetermined (footprint : InstructionLine → State → Set WordRef) : Prop :=
  ∀ line, LineDeterminedOn footprint line

/-- **The program chain.**  If every line of a program is write-determined and no
line's footprint meets the difference set `D`, then two executions from states
that agree outside `D` end agreeing outside `D`. -/
theorem execute_agreeOutside_of_determined
    (footprint : InstructionLine → State → Set WordRef)
    (program : List InstructionLine) (pe : PEId) (D : Set WordRef)
    (determined : ∀ line ∈ program, LineDeterminedAt footprint pe line)
    (avoids : ∀ line ∈ program, ∀ s s' : State,
      footprint line s ∪ footprint line s' ⊆ Dᶜ)
    (s0 s0' : State) (hInit : FilesAgreeOn Dᶜ (s0.peRegisters pe) (s0'.peRegisters pe))
    (final final' : State)
    (run : ProofsLean.execute valueMachine program s0 = some final)
    (run' : ProofsLean.execute valueMachine program s0' = some final') :
    FilesAgreeOn Dᶜ (final.peRegisters pe) (final'.peRegisters pe) := by
  induction program generalizing s0 s0' with
  | nil =>
      simp only [ProofsLean.execute] at run run'
      have same : final = s0 := (Option.some.inj run).symm
      have same' : final' = s0' := (Option.some.inj run').symm
      rw [same, same']
      exact hInit
  | cons line rest ih =>
      rw [ProofsLean.execute.eq_2] at run run'
      cases hstep : valueMachine.step line s0 with
      | none => rw [hstep] at run; simp at run
      | some middle =>
          rw [hstep] at run
          simp only [Option.bind_some] at run
          cases hstep' : valueMachine.step line s0' with
          | none => rw [hstep'] at run'; simp at run'
          | some middle' =>
              rw [hstep'] at run'
              simp only [Option.bind_some] at run'
              have agrees : FilesAgreeOn (footprint line s0 ∪ footprint line s0')
                  (s0.peRegisters pe) (s0'.peRegisters pe) :=
                hInit.mono (avoids line (by simp) s0 s0')
              obtain ⟨writes, writes', commit, commit', sameWrites⟩ :=
                determined line (by simp) s0 s0' middle middle' agrees hstep hstep'
              have hMiddle : FilesAgreeOn Dᶜ (middle.peRegisters pe)
                  (middle'.peRegisters pe) := by
                rw [commit, commit']
                subst sameWrites
                exact commitParsedMaskedWrites_congr_on _ _ writes Dᶜ hInit
              exact ih (fun item mem => determined item (List.mem_cons_of_mem _ mem))
                (fun item mem s s' => avoids item (List.mem_cons_of_mem _ mem) s s')
                middle middle' hMiddle run run'

/-- **The usable contrapositive.**  If two executions of the same program end
with different values at an observed word `w` that is not in the difference set
`D`, while the initial states agreed outside `D`, then some line of the program
has a read footprint that meets `D`.  This is the form a dependence argument
uses: a differing output word can only come from a line that read a differing
input word. -/
theorem exists_footprint_meets_of_output_ne
    (footprint : InstructionLine → State → Set WordRef)
    (program : List InstructionLine) (pe : PEId) (D : Set WordRef)
    (determined : ∀ line ∈ program, LineDeterminedAt footprint pe line)
    (s0 s0' : State) (hInit : FilesAgreeOn Dᶜ (s0.peRegisters pe) (s0'.peRegisters pe))
    (final final' : State)
    (run : ProofsLean.execute valueMachine program s0 = some final)
    (run' : ProofsLean.execute valueMachine program s0' = some final')
    (w : WordRef) (hw : w ∉ D)
    (different : wordValue (final.peRegisters pe) w ≠
      wordValue (final'.peRegisters pe) w) :
    ∃ line ∈ program, ∃ s s' : State, ∃ v : WordRef,
      v ∈ D ∧ (v ∈ footprint line s ∨ v ∈ footprint line s') := by
  refine Classical.byContradiction fun none => ?_
  have avoids : ∀ line ∈ program, ∀ s s' : State,
      footprint line s ∪ footprint line s' ⊆ Dᶜ := by
    intro line mem s s' v hv
    refine Classical.byContradiction fun outside => ?_
    exact none ⟨line, mem, s, s', v, by simpa using outside, hv⟩
  exact different (execute_agreeOutside_of_determined footprint program pe D determined
    avoids s0 s0' hInit final final' run run' w hw)

/-! ### Concrete instances of the per-line contract

A line whose step leaves the PE register files untouched is determined by the
empty footprint.  `nop` lines are the basic case: they only advance the hazard
clock (and may fail on an uncompleted wait tag, in which case there is no next
state at all). -/

theorem commitParsedMaskedWrites_nil (files : IntegerRegisterFiles) :
    commitParsedMaskedWrites files [] = files := rfl

/-- A line that does not touch the register files is determined by any footprint. -/
theorem lineDeterminedAt_of_frame (footprint : InstructionLine → State → Set WordRef)
    (line : InstructionLine)
    (frame : ∀ state next : State, StepTo line state next →
      next.peRegisters = state.peRegisters) :
    ∀ pe, LineDeterminedAt footprint pe line := by
  intro pe s s' next next' agrees step step'
  refine ⟨[], [], ?_, ?_, rfl⟩
  · show next.peRegisters pe = commitParsedMaskedWrites (s.peRegisters pe) []
    rw [frame s next step, commitParsedMaskedWrites_nil]
  · show next'.peRegisters pe = commitParsedMaskedWrites (s'.peRegisters pe) []
    rw [frame s' next' step', commitParsedMaskedWrites_nil]

/-- `nop` lines leave the PE register files untouched. -/
theorem nop_step_peRegisters_frame (count : {n : Nat // 0 < n})
    (wait : Option (Fin 256)) (state next : State)
    (step : StepTo (InstructionLine.nop count wait) state next) :
    next.peRegisters = state.peRegisters := by
  have stepEq : valueMachine.step (InstructionLine.nop count wait) state =
      some next := step
  cases h : executeNormalizedLine (InstructionLine.nop count wait).toNormalizedLine state with
  | ok next' =>
      have same : next' = next := by
        simpa only [valueMachine, h, Option.some.injEq] using stepEq
      subst same
      exact executeNormalizedLine_nop_peRegisters count.val wait state next' h
  | unknown => simp [valueMachine, h] at stepEq
  | failure => simp [valueMachine, h] at stepEq

/-- **`nop` lines satisfy the contract.** -/
theorem nop_lineDeterminedOn (footprint : InstructionLine → State → Set WordRef)
    (count : {n : Nat // 0 < n}) (wait : Option (Fin 256)) :
    LineDeterminedOn footprint (InstructionLine.nop count wait) :=
  lineDeterminedAt_of_frame footprint _
    (fun _ _ step => nop_step_peRegisters_frame count wait _ _ step)

/-! ## 6. The concrete read footprint of a `.pe` line

The hazard-event lowering of `ParsedIntegerStep` already resolves each source
operand's direct accesses for the four PE cycles.  Its non-write events are the
syntactic candidate for a `.pe` line's read footprint; `accessRegion` turns each
of them into at most four register words. -/

/-- The direct accesses a `.pe` line's source operands resolve to, across the
four PE cycles, as reported by the hazard-event lowering. -/
def peLineSourceAccesses (expressions : List NormalizedExpr) (pe : PEId)
    (state : State) : List DirectMemoryAccess :=
  let control := parsedPEHazardControl state pe
  ((expressions.map fun expression =>
      (ParsedExpr.toTimedPEHazardEvents? expression.toParsed control).getD []).flatten).filterMap
    fun event => if event.write then none else some event.access

/-- **The concrete read footprint of a line.**  For a `.pe` line it is the union
of the access regions of the line's source operands; for a `nop` or `mv` line it
is empty at the PE-register level. -/
def lineReadFootprint (line : InstructionLine) (state : State) : Set WordRef :=
  match line with
  | .pe expressions =>
      {w | ∃ access ∈ peLineSourceAccesses expressions firstPE state,
        w ∈ accessRegion access}
  | _ => ∅

theorem lineReadFootprint_nop (count : {n : Nat // 0 < n})
    (wait : Option (Fin 256)) (state : State) :
    lineReadFootprint (.nop count wait) state = ∅ := rfl

theorem lineReadFootprint_mem (expressions : List NormalizedExpr) (state : State)
    {w : WordRef} :
    w ∈ lineReadFootprint (.pe expressions) state ↔
      ∃ access ∈ peLineSourceAccesses expressions firstPE state, w ∈ accessRegion access :=
  Iff.rfl

/-! ### The executor bridge

The bridge from a pinned commit list (as produced by
`executeIntegerProducerLineAtPECore_peRegisters_commit_list`) to output-word
agreement.  This is the shape every per-family provenance lemma has to feed. -/

/-- **Commit-list bridge.**  If two successful lines both commit the *same*
write list to `pe`'s file, then their PE files agree on every word set on which
the two input files agreed. -/
theorem peRegisters_congr_of_commitList
    (state state' next next' : State) (pe : PEId)
    (writes : List PreparedParsedMaskedWrite) (R : Set WordRef)
    (commit : next.peRegisters pe =
      commitParsedMaskedWrites (state.peRegisters pe) writes)
    (commit' : next'.peRegisters pe =
      commitParsedMaskedWrites (state'.peRegisters pe) writes)
    (hAgree : FilesAgreeOn R (state.peRegisters pe) (state'.peRegisters pe)) :
    FilesAgreeOn R (next.peRegisters pe) (next'.peRegisters pe) := by
  rw [commit, commit']
  exact commitParsedMaskedWrites_congr_on _ _ writes R hAgree

end ProofsLean.MNCore
