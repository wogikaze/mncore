import ProofsLean.ALUReadSetBound
import ProofsLean.ConvertEndian
import ProofsLean.ALURequestProvenance

/-! # `12.convert-endian`: specification and the three-line answer

This module and its successors (`CendAnswerExec`, `CendLine1Walk`, `CendTail`,
`CendTailExec`, `CendFinal`, `CendTailWalk`, `CendTailAssembly`) are the one
complete example in this tree of proving that a concrete VSM program meets an
all-input specification on the whole-machine value model.  They are kept as a
technique reference for program-equivalence proofs: the same symbolic
execution of `executeNormalizedLine` (issue pre-checks, the 4096-PE walk, the
integer four-cycle preparation, the float-MAU stage, the forwarding update and
the masked commit) is what relating two programs requires.

This module states the problem and names the public answer

```
imm i"0x34f80010" $r0v
ibsl $m0v $aluf $r8v; fvfma $aluf $aluf $aluf $s0v
sbsl $aluf $mauf $n[1,0,3,2]
```

as a `ProofsLean.Program cendSealedMachine`:

* §0 the specification: `cendInitialState` (the input word in LM0 long word
  `0` of every PE), `cendSealedMachine` (the sealed value model) and
  `cendSpec` (LM1 long word `0` of PE 0 is `byteSwap64 input`);
* §1–§2 the answer lines and their agreement with the repository's own parser
  (`cendAnswer_parsed`, `cendAnswerGroups_normalized`);
* §2b the issue checker accepts all three lines and all executor pre-checks
  pass (`cendAnswer_prechecks`);
* §3 the line costs.

The correctness theorem itself, `cendAnswerCorrect : ProofsLean.Correct
cendSealedMachine cendSpec cendAnswer`, is proved unconditionally in
`CendTailAssembly.lean`.

No `sorry`, no `admit`, no `native_decide`, no new axioms.
-/

namespace ProofsLean.MNCore

open Issue
open PEMemory
open ProofsLean.MNCore.ConvertEndian

/-! ## 0. The specification

The input is one 64-bit word in LM0 long word `0` of every PE; the output is
LM1 long word `0` of PE 0, which must be the byte-swapped input. -/

/-- Zero-initialised PE register file carrying the observed PE's input word in
LM0 long word `0` (the two 32-bit words, most significant first).  LM1, the GRF
files, `T` and the mask registers are zero, matching `Machine::new`. -/
def cendInitialPERegisters (input : BitVec 64) : IntegerRegisterFiles :=
  { zeroInitialPERegisterFiles with
    lm0 := fun address =>
      if address.val = 0 then input.extractLsb' 32 32
      else if address.val = 1 then input.extractLsb' 0 32
      else 0 }

/-- The initial whole-machine state of the PE-0 projection: every PE carries
the same input word. -/
def cendInitialState (input : BitVec 64) : State :=
  { rustSimulatorInitialState with
    peRegisters := fun _ => cendInitialPERegisters input }

theorem cendInitialState_peRegisters (input : BitVec 64) (pe : PEId) :
    (cendInitialState input).peRegisters pe = cendInitialPERegisters input := rfl

theorem cendInitialState_maskDirective (input : BitVec 64) :
    (cendInitialState input).maskDirective = rustSimulatorInitialState.maskDirective := rfl

theorem cendInitialState_context (input : BitVec 64) (pe : PEId) :
    (cendInitialState input).peContext pe = ParsedIntegerContext.ofLinearIndex pe := rfl

/-- The observed LM0 long word of the initial state is the input word. -/
theorem cendInitialLm0_readPair (input : BitVec 64) :
    FloatPEMemory.readPair .lm0 (cendInitialPERegisters input).lm0
      ⟨0, by decide⟩ = input := by
  unfold FloatPEMemory.readPair PEMemory.readWords PEMemory.advance PEMemory.count
    PEMemory.Width.words PEMemory.Bank.capacity cendInitialPERegisters
  simp only [Fin.val_zero, Nat.reduceAdd]
  simp
  exact BitVec.extractLsb'_append_extractLsb' 

/-- The observed PE (`n0c0b0m0p0`). -/
abbrev cendPE : PEId := firstPE

/-- The observed output pair (LM1 long word `0`) of a state. -/
def cendOutputPair (state : State) : BitVec 64 :=
  FloatPEMemory.readPair .lm1 (state.peRegisters cendPE).lm1 ⟨0, by decide⟩

/-- The sealed whole-machine value model of Convert Endian. -/
noncomputable def cendSealedMachine : ProofsLean.Machine where
  Line := InstructionLine
  State := State
  Input := BitVec 64
  step := fun line state =>
    match executeNormalizedLine line.toNormalizedLine state with
    | .ok next => some next
    | _ => none
  legal := fun _ => true
  lineCost := InstructionLine.cost
  positiveCost := InstructionLine.cost_positive

/-- The Convert Endian problem on the sealed machine, observed at PE 0 and
at LM1 long address `0`. -/
noncomputable def cendSpec : ProofsLean.Problem cendSealedMachine where
  admissible := fun _ => True
  initial := cendInitialState
  post := fun input state => cendOutputPair state = byteSwap64 input


/-! ## 1. The three answer lines

The operands are the exact `ParsedOperand` values produced by the repository's
operand parser (`ConvertEndian.answer_operands_parse`):

* `$r0v`  — GRF0 word 0 (region `[0,1,2,3]`),
* `$r8v`  — GRF0 word 8 (region `[8,9,10,11]`),
* `$m0v`  — LM0 word 0 (region `[0,1,2,3]`),
* `$s0v`  — GRF1 word 0 (region `[0,1,2,3]`),
* `$n[1,0,3,2]` — LM1 word with the permuted region `[1,0,3,2]`,
* `$aluf`, `$mauf` — the ALU / MAU forwarding reads. -/

/-- `$r0v`: GRF0 word 0. -/
def cendR0 : ParsedOperand :=
  .mem ⟨.grf0, ⟨1, 0, 1, 2, 3, false, none⟩⟩ false false false none

/-- `$r8v`: GRF0 word 8. -/
def cendR8 : ParsedOperand :=
  .mem ⟨.grf0, ⟨1, 8, 9, 10, 11, false, none⟩⟩ false false false none

/-- `$m0v`: LM0 word 0. -/
def cendM0 : ParsedOperand :=
  .mem ⟨.lm0, ⟨1, 0, 1, 2, 3, false, none⟩⟩ false false false none

/-- `$s0v`: GRF1 word 0. -/
def cendS0 : ParsedOperand :=
  .mem ⟨.grf1, ⟨1, 0, 1, 2, 3, false, none⟩⟩ false false false none

/-- `$n[1,0,3,2]`: LM1 word with the permuted destination region. -/
def cendN2103 : ParsedOperand :=
  .mem ⟨.lm1, ⟨1, 1, 0, 3, 2, false, none⟩⟩ false false false none

/-- `$aluf`: the ALU forwarding read. -/
def cendAluf : ParsedOperand := .forward .aluf false false false

/-- `$mauf`: the MAU forwarding read. -/
def cendMauf : ParsedOperand := .forward .mauf false false false

/-- `imm i"0x34f80010" $r0v`. -/
def cendImmExpr : ParsedExpr :=
  ⟨.immediate 0x34F80010 false, [], [cendR0], none, "imm i\"0x34f80010\" $r0v"⟩

/-- `ibsl $m0v $aluf $r8v` (word-precision rotate-left by the forwarded
immediate bus). -/
def cendIbslExpr : ParsedExpr :=
  ⟨.alu .bsl (some .i) false none, [cendM0, cendAluf], [cendR8], none,
    "ibsl $m0v $aluf $r8v"⟩

/-- `fvfma $aluf $aluf $aluf $s0v` (single-precision FMA of the forwarded bus
with itself three times). -/
def cendFmaExpr : ParsedExpr :=
  ⟨.mau .f false .fma none false, [cendAluf, cendAluf, cendAluf], [cendS0], none,
    "fvfma $aluf $aluf $aluf $s0v"⟩

/-- `sbsl $aluf $mauf $n[1,0,3,2]` (half-precision rotate-left by the forwarded
MAU bus, permuted LM1 destination). -/
def cendSbslExpr : ParsedExpr :=
  ⟨.alu .bsl (some .s) false none, [cendAluf, cendMauf], [cendN2103], none,
    "sbsl $aluf $mauf $n[1,0,3,2]"⟩

/-- The parsed expression groups of the answer, line by line.  The middle line
carries two expressions (the parallel issue). -/
def cendAnswerParsedGroups : List (List ParsedExpr) :=
  [[cendImmExpr], [cendIbslExpr, cendFmaExpr], [cendSbslExpr]]

/-- The normalized expression groups of the answer. -/
def cendAnswerGroups : List (List NormalizedExpr) :=
  [[cendImmExpr.normalize], [cendIbslExpr.normalize, cendFmaExpr.normalize],
    [cendSbslExpr.normalize]]

/-- **The answer program**: the three issue lines of the judge-accepted
`12.convert-endian` answer. -/
def cendAnswer : ProofsLean.Program cendSealedMachine :=
  [.pe [cendImmExpr.normalize],
   .pe [cendIbslExpr.normalize, cendFmaExpr.normalize],
   .pe [cendSbslExpr.normalize]]

/-! ## 2. The answer is the parsed public answer

`ConvertEndian.answerExpressionLines?` is the repository's own restricted
parser for the public three-line answer.  It returns exactly the expression
groups above, and normalization lands on `cendAnswerGroups`. -/

/-- The repository parser's result for the answer is the group list above. -/
theorem cendAnswer_parsed : answerExpressionLines? = some cendAnswerParsedGroups := by
  decide

/-- Normalizing the parsed groups gives the normalized groups of the answer. -/
theorem cendAnswerGroups_normalized :
    (answerExpressionLines?).map
        (List.map (List.map (fun expression : ParsedExpr => expression.normalize))) =
      some cendAnswerGroups := by
  rw [cendAnswer_parsed]
  rfl

/-- The parsed groups have the expected line shapes `[1, 2, 1]`. -/
theorem cendAnswerParsedGroups_shapes :
    cendAnswerParsedGroups.map List.length = [1, 2, 1] := rfl

/-- The answer is the normalization of the parsed public answer, line by line. -/
theorem cendAnswer_eq_normalized :
    cendAnswer =
      (cendAnswerGroups.map fun group => InstructionLine.pe group) := by
  rfl

/-! ## 2b. The three lines pass the issue checker

The sealed step is `executeNormalizedLine`, which first runs
`checkParsedTopLine`.  A line that fails the checker can never take a step, so
acceptance is a prerequisite for `Correct`.  It is proved here for all three
answer lines by unfolding the concrete `Legal` conjunction. -/

/-- Unfold the concrete legality conjunction of a `12.convert-endian` answer
line and discharge it by evaluation. -/
macro "cend_legal" : tactic =>
  `(tactic|
    (unfold LegalParsedLine projectLine projectFrom ParsedExpr.toIssueExpr
      ParsedExpr.issueGroup ParsedExpr.issueMau ParsedOperand.accesses
      ParsedOperand.matrixUseCount ParsedExpr.hasTurnaround
      ParsedExpr.maskApplications ParsedOperand.writeMask?
      ParsedExpr.maskRegisterWrites ParsedOperand.maskRegisterWrite?
      ParsedExpr.barWrites ParsedOperand.barWriteBank?
      ParsedExpr.writesLbf ParsedExpr.nowriteOutputValid
     simp [cendR0, cendR8, cendM0, cendS0, cendN2103, cendAluf, cendMauf,
       cendImmExpr, cendIbslExpr, cendFmaExpr, cendSbslExpr,
       ParsedExpr.toIssueExpr, List.filterMap, List.map, List.filter,
       ParsedOperand.matrixUseCount, ParsedOperand.accesses,
       ParsedOperand.writeMask?, ParsedOperand.maskRegisterWrite?,
       ParsedOperand.barWriteBank?, ParsedExpr.issueGroup, ParsedExpr.issueMau,
       ParsedExpr.hasTurnaround, ParsedExpr.maskApplications,
       ParsedExpr.maskRegisterWrites, ParsedExpr.barWrites, ParsedExpr.writesLbf,
       ParsedExpr.nowriteOutputValid, Legal, idsUnique, groupsUnique,
       mauCountBounded, mauExpressions, mauPrecisionsAgree, matrixWritePairAgrees,
       matrixRegistersUnique, writesUnique, Expr.writeBanks, barWritesExcludeReads,
       readsAgree, localReadWriteAgree, immediateExcludesLm0, zeroFlushUnique,
       maskWidthsAgree, maskEntriesAgree, nowriteOutputsUnique, lbfWritesUnique,
       maskRegisterWritesUnique, projectFrom]))

/-- `imm i"0x34f80010" $r0v` is a legal issue line. -/
theorem cendImmExpr_legal : LegalParsedLine [cendImmExpr] := by cend_legal

/-- `ibsl $m0v $aluf $r8v; fvfma $aluf $aluf $aluf $s0v` is a legal parallel
issue line (one integer ALU row and one float MAU row). -/
theorem cendParallelExpr_legal :
    LegalParsedLine [cendIbslExpr, cendFmaExpr] := by cend_legal

/-- `sbsl $aluf $mauf $n[1,0,3,2]` is a legal issue line. -/
theorem cendSbslExpr_legal : LegalParsedLine [cendSbslExpr] := by cend_legal

/-- Acceptance of a normalized line from the legality of its parsed form. -/
theorem check_of_legal (expressions : List ParsedExpr)
    (legal : LegalParsedLine expressions) :
    checkParsedLine (expressions.map (fun expression => expression.normalize.toParsed)) = true := by
  rw [Issue.parsed_check_unchanged_by_normalization]
  exact Issue.parsed_check_complete expressions legal

theorem cendImmExpr_check :
    checkParsedTopLine (InstructionLine.pe [cendImmExpr.normalize]).toParsed = true := by
  show checkParsedLine [cendImmExpr.normalize.toParsed] = true
  simpa using check_of_legal [cendImmExpr] cendImmExpr_legal

theorem cendParallelExpr_check :
    checkParsedTopLine
      (InstructionLine.pe [cendIbslExpr.normalize, cendFmaExpr.normalize]).toParsed = true := by
  show checkParsedLine
    [cendIbslExpr.normalize.toParsed, cendFmaExpr.normalize.toParsed] = true
  simpa using check_of_legal [cendIbslExpr, cendFmaExpr] cendParallelExpr_legal

theorem cendSbslExpr_check :
    checkParsedTopLine (InstructionLine.pe [cendSbslExpr.normalize]).toParsed = true := by
  show checkParsedLine [cendSbslExpr.normalize.toParsed] = true
  simpa using check_of_legal [cendSbslExpr] cendSbslExpr_legal

/-- No answer expression carries a wait tag, so the wait pre-check of the
executor is `false` at every state. -/
theorem cendImmExpr_waitPending (state : State) :
    parsedExprWaitPending state cendImmExpr = false := by
  unfold parsedExprWaitPending
  simp [cendImmExpr, parsedExprWaitTag?]

theorem cendIbslExpr_waitPending (state : State) :
    parsedExprWaitPending state cendIbslExpr = false := by
  unfold parsedExprWaitPending
  simp [cendIbslExpr, parsedExprWaitTag?]

theorem cendFmaExpr_waitPending (state : State) :
    parsedExprWaitPending state cendFmaExpr = false := by
  unfold parsedExprWaitPending
  simp [cendFmaExpr, parsedExprWaitTag?]

theorem cendSbslExpr_waitPending (state : State) :
    parsedExprWaitPending state cendSbslExpr = false := by
  unfold parsedExprWaitPending
  simp [cendSbslExpr, parsedExprWaitTag?]

/-- The same fact in the exact form the executor sees it (normalized line:
`NormalizedExpr.toParsed` erases the source text but not the operator). -/
theorem cendNormalized_waitPending (state : State) (expression : ParsedExpr)
    (noTag : parsedExprWaitTag? expression = none) :
    parsedExprWaitPending state expression.normalize.toParsed = false := by
  obtain ⟨op, sources, destinations, flush, text⟩ := expression
  cases op <;>
    simp_all [NormalizedExpr.toParsed, ParsedExpr.normalize, parsedExprWaitPending,
      parsedExprWaitTag?]

theorem cendImmExpr_waitTag : parsedExprWaitTag? cendImmExpr = none := by
  simp [cendImmExpr, parsedExprWaitTag?]

theorem cendIbslExpr_waitTag : parsedExprWaitTag? cendIbslExpr = none := by
  simp [cendIbslExpr, parsedExprWaitTag?]

theorem cendFmaExpr_waitTag : parsedExprWaitTag? cendFmaExpr = none := by
  simp [cendFmaExpr, parsedExprWaitTag?]

theorem cendSbslExpr_waitTag : parsedExprWaitTag? cendSbslExpr = none := by
  simp [cendSbslExpr, parsedExprWaitTag?]

theorem cendImmExprNormalized_waitPending (state : State) :
    parsedExprWaitPending state cendImmExpr.normalize.toParsed = false :=
  cendNormalized_waitPending state cendImmExpr cendImmExpr_waitTag

theorem cendIbslExprNormalized_waitPending (state : State) :
    parsedExprWaitPending state cendIbslExpr.normalize.toParsed = false :=
  cendNormalized_waitPending state cendIbslExpr cendIbslExpr_waitTag

theorem cendFmaExprNormalized_waitPending (state : State) :
    parsedExprWaitPending state cendFmaExpr.normalize.toParsed = false :=
  cendNormalized_waitPending state cendFmaExpr cendFmaExpr_waitTag

theorem cendSbslExprNormalized_waitPending (state : State) :
    parsedExprWaitPending state cendSbslExpr.normalize.toParsed = false :=
  cendNormalized_waitPending state cendSbslExpr cendSbslExpr_waitTag

theorem cendParallelNormalized_waitPending (state : State) :
    ([cendIbslExpr.normalize, cendFmaExpr.normalize].map NormalizedExpr.toParsed).any
        (parsedExprWaitPending state) = false := by
  simp [cendIbslExprNormalized_waitPending, cendFmaExprNormalized_waitPending]

/-- **The four pre-checks of `executeIntegerProducerInstructionLine` all pass**
for each answer line: accepted issue line, no pending wait tag, no
Rust-unsupported ALU row, every producer supported.  These are the tests the
executor runs before it walks the PEs, so a future executor-link proof only has
to deal with the walk, the forwarding update and the commit. -/
theorem cendAnswer_prechecks (input : BitVec 64) :
    checkParsedTopLine (InstructionLine.pe [cendImmExpr.normalize]).toParsed = true ∧
    ([cendImmExpr.normalize].map NormalizedExpr.toParsed).any
        (parsedExprWaitPending (cendInitialState input)) = false ∧
    ([cendImmExpr.normalize].map NormalizedExpr.toParsed).any
        parsedExprIsUnsupportedRustAlu = false ∧
    ([cendImmExpr.normalize].map NormalizedExpr.toParsed).all
        parsedExprIsSupportedPELineProducer = true ∧
    checkParsedTopLine
        (InstructionLine.pe [cendIbslExpr.normalize, cendFmaExpr.normalize]).toParsed = true ∧
    ([cendIbslExpr.normalize, cendFmaExpr.normalize].map NormalizedExpr.toParsed).any
        (parsedExprWaitPending (cendInitialState input)) = false ∧
    ([cendIbslExpr.normalize, cendFmaExpr.normalize].map NormalizedExpr.toParsed).any
        parsedExprIsUnsupportedRustAlu = false ∧
    ([cendIbslExpr.normalize, cendFmaExpr.normalize].map NormalizedExpr.toParsed).all
        parsedExprIsSupportedPELineProducer = true ∧
    checkParsedTopLine (InstructionLine.pe [cendSbslExpr.normalize]).toParsed = true ∧
    ([cendSbslExpr.normalize].map NormalizedExpr.toParsed).any
        (parsedExprWaitPending (cendInitialState input)) = false ∧
    ([cendSbslExpr.normalize].map NormalizedExpr.toParsed).any
        parsedExprIsUnsupportedRustAlu = false ∧
    ([cendSbslExpr.normalize].map NormalizedExpr.toParsed).all
        parsedExprIsSupportedPELineProducer = true := by
  refine ⟨cendImmExpr_check, ?_, ?_, ?_, cendParallelExpr_check, ?_, ?_, ?_,
    cendSbslExpr_check, ?_, ?_, ?_⟩
  · simpa [cendImmExpr] using cendImmExprNormalized_waitPending (cendInitialState input)
  · decide
  · decide
  · simpa [cendIbslExpr, cendFmaExpr] using
      cendParallelNormalized_waitPending (cendInitialState input)
  · decide
  · decide
  · simpa [cendSbslExpr] using cendSbslExprNormalized_waitPending (cendInitialState input)
  · decide
  · decide

/-! ## 3. Line costs

The answer has three lines, each of cost one. -/

theorem cendAnswer_length : cendAnswer.length = 3 := rfl

theorem cendAnswer_unitCost :
    ∀ line ∈ cendAnswer, InstructionLine.cost line = 1 := by
  intro line member
  have shape : line = .pe [cendImmExpr.normalize] ∨
      line = .pe [cendIbslExpr.normalize, cendFmaExpr.normalize] ∨
      line = .pe [cendSbslExpr.normalize] := by
    rcases List.mem_cons.mp member with head | rest
    · exact Or.inl head
    rcases List.mem_cons.mp rest with second | rest
    · exact Or.inr (Or.inl second)
    rcases List.mem_cons.mp rest with third | empty
    · exact Or.inr (Or.inr third)
    · simp at empty
  rcases shape with rfl | rfl | rfl <;> rfl

/-! ## 4. The correctness statement

`Correct cendSealedMachine cendSpec cendAnswer` is the whole-machine statement
that the three steps succeed for every input and that the observed LM1 long
word `0` is `byteSwap64 input`.  It is named here and proved in
`CendTailAssembly.lean` (`cendAnswerCorrect`). -/

/-- The three-line answer is correct on the sealed whole-machine value model. -/
def CendAnswerExecutorLink : Prop :=
  ProofsLean.Correct cendSealedMachine cendSpec cendAnswer

/-! ## 5. Trust report -/

#print axioms cendImmExpr_legal
#print axioms cendParallelExpr_legal
#print axioms cendSbslExpr_legal
#print axioms cendImmExpr_check
#print axioms cendParallelExpr_check
#print axioms cendSbslExpr_check
#print axioms cendImmExpr_waitPending
#print axioms cendAnswer_prechecks
#print axioms cendAnswer_parsed
#print axioms cendAnswerGroups_normalized
#print axioms cendAnswerParsedGroups_shapes
#print axioms cendAnswer_eq_normalized
#print axioms cendAnswer_length
#print axioms cendAnswer_unitCost

end ProofsLean.MNCore
