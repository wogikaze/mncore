import ProofsLean.ExecutorFrames

/-! # Per-stage commit lemmas of a `.pe` line at the first PE

A `.pe` line runs seven stages (L2BM, MSL/MSR, matrix MAU, block float, float
ReLU, L1-to-PE and the integer/float-MAU stage) over the 4096 PEs.  This module
states, for each stage, that a successful run is `commitParsedMaskedWrites` of a
list of prepared writes on the register file of `firstPE` it started from
(`FirstPEMslMsrStageCommit`, `FirstPEFloatReluStageCommit`,
`FirstPEBlockFloatStageCommit`, `FirstPEL1ToPEStageCommit`,
`FirstPEIntegerFloatStageCommit`, `FirstPEMatrixMAUStageCommit`), and proves all
of them except the matrix-MAU one (`firstPEMslMsrStageCommit`,
`firstPEFloatReluStageCommit`, `firstPEBlockFloatStageCommit`,
`firstPEL1ToPEStageCommit`, `firstPEIntegerFloatStageCommit`).
`FirstPEStageCommitForm` is the line-level shape the obligations compose to.

Each proof follows the same recipe: a per-destination commit lemma
(`writeParsedMslMsrDestination?_commit`), a destination-loop and a cycle-loop
induction over the lifted recursors of the executor, a per-PE lemma, a walk
lemma over the PE list (commit at the visited PE, frame at the others) and a
producer lemma for the family filter.  `stageCleanExpression` characterises the
rows for which every non-integer stage is the identity.

No `sorry`, no `admit`, no `native_decide`, no new axioms.
-/

namespace ProofsLean.MNCore

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

open Issue
open PEMemory

/-! ## Destination bank and width of a memory destination -/

/-- **Cycle independence of the destination bank and width.**  Resolving a
direct-memory destination at any cycle always yields the same static
`(bank, width)` pair. -/
theorem ParsedOperand.toDirectMemoryDestination?_bankWidth
    (operand : ParsedOperand) (pe cycle : Fin 4) (bar0 bar1 : BitVec 12)
    (tWord : BitVec 32) :
    (ParsedOperand.toDirectMemoryDestination? operand pe cycle bar0 bar1 tWord).map
      (fun access => (access.bank, access.width)) =
      ParsedOperand.directDestinationBankWidth? operand := by
  cases operand with
  | mem access negated extended rounded mask =>
      simp only [ParsedOperand.toDirectMemoryDestination?,
        ParsedOperand.toDirectMemoryAccessMode?, ParsedOperand.directDestinationBankWidth?,
        Bool.not_true, Bool.false_and, Bool.or_false]
      by_cases guard : (negated || extended || rounded) = true
      · simp [guard]
      · rw [if_neg (by simpa using guard)]
        cases bankEq : issueBankToRegisterBank access.bank with
        | none => simp [bankEq]
        | some bank =>
            cases widthEq : parsedWidth? access.region.width with
            | none => simp [bankEq, widthEq]
            | some width =>
                by_cases blocked : ((access.region.tIndirect && bank != PEMemory.Bank.lm0) ||
                    (access.region.madpe.isSome && bank != PEMemory.Bank.lm0 &&
                      bank != PEMemory.Bank.lm1)) = true
                · simp [bankEq, widthEq, blocked, guard]
                · simp [bankEq, widthEq, blocked, guard]
  | bar lm1 width mask => rfl
  | forward kind neg ext rnd => rfl
  | fixed kind => rfl
  | omr entry mask => rfl
  | matrix y width row => rfl
  | nowrite => rfl
  | l1bm width address => rfl
  | l2bm address l2b => rfl
  | dar address => rfl


/-! ## LM1 writes of a commit list, and plain rows -/

theorem plain_l1Predicates (expression : ParsedExpr)
    (plain : parsedExprIsPlainIntegerALU expression = true) :
    parsedExprIsL1MwriteProducer expression = false ∧
      parsedExprIsL1GatherProducer expression = false ∧
      parsedExprIsL1ReduceProducer expression = false := by
  cases expression with
  | mk op sources destinations flush text =>
    cases op <;>
      simp_all [parsedExprIsPlainIntegerALU, parsedExprIsIntegerProducer,
        parsedExprIsL1MwriteProducer, parsedExprIsL1GatherProducer,
        parsedExprIsL1ReduceProducer]

def PreparedParsedMaskedWrite.isLm1Write (write : PreparedParsedMaskedWrite) : Bool :=
  match write.destination with
  | some access => access.bank == PEMemory.Bank.lm1
  | none => false

theorem parsedMaskedCommitStep_lm1_congr (filesA filesB : IntegerRegisterFiles)
    (write : PreparedParsedMaskedWrite) (h : filesA.lm1 = filesB.lm1) :
    (parsedMaskedCommitStep filesA write).lm1 = (parsedMaskedCommitStep filesB write).lm1 := by
  unfold parsedMaskedCommitStep
  cases hmask : write.maskUpdate with
  | some update =>
      obtain ⟨entry, cycle, flags⟩ := update
      simp [h]
  | none =>
      cases hdest : write.destination with
      | none => exact h
      | some destination =>
          cases destination with
          | mk bank width address =>
              cases bank with
              | lm0 => simp [writeDirectAccessMasked, writeRegisterBankMasked, h]
              | lm1 => simp [writeDirectAccessMasked, writeRegisterBankMasked, h]
              | grf0 => simp [writeDirectAccessMasked, writeRegisterBankMasked, h]
              | grf1 => simp [writeDirectAccessMasked, writeRegisterBankMasked, h]
              | t => simp [writeDirectAccessMasked, writeRegisterBankMasked, h]

theorem commitParsedMaskedWrites_lm1_congr (filesA filesB : IntegerRegisterFiles)
    (writesA writesB : List PreparedParsedMaskedWrite)
    (hfiles : filesA.lm1 = filesB.lm1) (hwrites : writesA = writesB) :
    (commitParsedMaskedWrites filesA writesA).lm1 =
      (commitParsedMaskedWrites filesB writesB).lm1 := by
  subst hwrites
  induction writesA generalizing filesA filesB with
  | nil => exact hfiles
  | cons write rest ih =>
      rw [show commitParsedMaskedWrites filesA (write :: rest) =
            commitParsedMaskedWrites (parsedMaskedCommitStep filesA write) rest from rfl]
      rw [show commitParsedMaskedWrites filesB (write :: rest) =
            commitParsedMaskedWrites (parsedMaskedCommitStep filesB write) rest from rfl]
      exact ih _ _ (parsedMaskedCommitStep_lm1_congr filesA filesB write hfiles)


/-! ## Writes outside LM1 leave LM1 unchanged -/

theorem writeRegisterBankMasked_lm1_of_ne (files : IntegerRegisterFiles)
    (bank : PEMemory.Bank) (width : Width) (address : Fin bank.capacity)
    (data : WordBus) (selection : PEWordSelection) (ne : bank ≠ PEMemory.Bank.lm1) :
    (writeRegisterBankMasked files bank width address data selection).lm1 = files.lm1 := by
  cases bank <;> simp_all [writeRegisterBankMasked]

theorem writeDirectAccessMasked_lm1_of_ne (files : IntegerRegisterFiles)
    (access : DirectMemoryAccess) (data : WordBus) (selection : PEWordSelection)
    (ne : access.bank ≠ PEMemory.Bank.lm1) :
    (writeDirectAccessMasked files access data selection).lm1 = files.lm1 := by
  cases access with
  | mk bank width address =>
      exact writeRegisterBankMasked_lm1_of_ne files bank width address data selection ne

/-- A single commit step with no `.lm1` destination preserves `lm1`. -/
theorem parsedMaskedCommitStep_lm1_of_ne (files : IntegerRegisterFiles)
    (write : PreparedParsedMaskedWrite)
    (h : ∀ access : DirectMemoryAccess, write.destination = some access →
      access.bank ≠ PEMemory.Bank.lm1) :
    (parsedMaskedCommitStep files write).lm1 = files.lm1 := by
  unfold parsedMaskedCommitStep
  split
  · rfl
  · split
    · rename_i destination hdest
      exact writeDirectAccessMasked_lm1_of_ne files destination write.data write.selection
        (h destination hdest)
    · rfl

/-- A commit whose write list has no `.lm1` destination preserves the whole
`.lm1` bank. -/
theorem commitParsedMaskedWrites_lm1_of_no_lm1 (writes : List PreparedParsedMaskedWrite)
    (files : IntegerRegisterFiles)
    (h : ∀ write ∈ writes, ∀ access : DirectMemoryAccess,
      write.destination = some access → access.bank ≠ PEMemory.Bank.lm1) :
    (commitParsedMaskedWrites files writes).lm1 = files.lm1 := by
  induction writes generalizing files with
  | nil => rfl
  | cons write rest ih =>
      rw [commitParsedMaskedWrites_cons,
        ih _ (fun item member access hitem =>
          h item (List.mem_cons_of_mem _ member) access hitem)]
      exact parsedMaskedCommitStep_lm1_of_ne files write (fun access haccess =>
        h write (by simp) access haccess)


/-! ## The matrix-MAU stage without matrix-MAU rows -/

/-- **The matrix-MAU/write stage preserves PE register files when the line has no
matrix-MAU row.**  This is the precise sense in which a `.matrixWrite` row is
never the unique `.lm1` writer: its stage is a pure state update of the matrix
registers. -/
theorem executeParsedMatrixMAUAndWrites_peRegisters_frame_of_noMatrixMAU
    (readState currentState next : State) (expressions : List ParsedExpr)
    (noForward hasSingleLineMask : Bool)
    (noMatrixMAU : expressions.filter parsedExprIsMatrixMAUProducer = [])
    (executed : executeParsedMatrixMAUAndWrites readState currentState expressions
      noForward hasSingleLineMask = .ok next) (pe : PEId) :
    next.peRegisters pe = currentState.peRegisters pe := by
  unfold executeParsedMatrixMAUAndWrites at executed
  have mauIdentity : executeParsedMatrixMAUProducer readState currentState expressions
      noForward hasSingleLineMask = .ok currentState := by
    simp [executeParsedMatrixMAUProducer, noMatrixMAU]
  rw [mauIdentity] at executed
  have preserved := executeParsedMatrixWritesAtMABs_preserves_pe_state readState
    currentState next allMABCoordinates expressions executed
  rw [preserved.1]


/-! ## Stage-clean rows and the per-stage commit obligations -/

/-- **MSL/MSR stage.** With no MSL/MSR row the stage is the identity. -/
theorem executeParsedMslMsrProducers_eq_self
    (readState currentState : State) (expressions : List ParsedExpr)
    (noForward hasSingleLineMask : Bool)
    (absent : expressions.filter parsedExprIsMslMsrProducer = []) :
    executeParsedMslMsrProducers readState currentState expressions noForward
      hasSingleLineMask = .ok currentState := by
  simp [executeParsedMslMsrProducers, absent]

/-- **Float-relu stage.** With no float-relu row the stage is the identity. -/
theorem executeParsedFloatReluProducers_eq_self
    (readState currentState : State) (expressions : List ParsedExpr)
    (noForward hasSingleLineMask : Bool)
    (absent : expressions.filter parsedExprIsFloatReluProducer = []) :
    executeParsedFloatReluProducers readState currentState expressions noForward
      hasSingleLineMask = .ok currentState := by
  simp [executeParsedFloatReluProducers, absent]

/-- **Block-float stage.** With no block-float row the stage is the identity. -/
theorem executeParsedBlockFloatProducer_eq_self
    (readState currentState : State) (expressions : List ParsedExpr)
    (noForward hasSingleLineMask : Bool)
    (absent : expressions.filter parsedExprIsBlockFloatProducer = []) :
    executeParsedBlockFloatProducer readState currentState expressions noForward
      hasSingleLineMask = .ok currentState := by
  simp [executeParsedBlockFloatProducer, absent]

/-- **L1BM-to-PE stage.** With no L1BM-to-PE row the stage is the identity. -/
theorem executeParsedL1ToPEProducers_eq_self
    (readState currentState : State) (expressions : List ParsedExpr)
    (noForward hasSingleLineMask usePreIssueMask : Bool)
    (absent : expressions.filter parsedExprIsL1ToPEProducer = []) :
    executeParsedL1ToPEProducers readState currentState expressions noForward
      hasSingleLineMask usePreIssueMask = .ok currentState := by
  simp [executeParsedL1ToPEProducers, absent]

/-- **Matrix-MAU/write stage.** With no matrix-MAU row and no `.matrixWrite` row
the stage is the identity. -/
theorem executeParsedMatrixMAUAndWrites_eq_self
    (readState currentState : State) (expressions : List ParsedExpr)
    (noForward hasSingleLineMask : Bool)
    (noMatrixMAU : expressions.filter parsedExprIsMatrixMAUProducer = [])
    (noMatrixWrite : expressions.any parsedExprIsMatrixWriteProducer = false) :
    executeParsedMatrixMAUAndWrites readState currentState expressions noForward
      hasSingleLineMask = .ok currentState := by
  unfold executeParsedMatrixMAUAndWrites executeParsedMatrixWritesAtMABs
  rw [executeParsedMatrixMAUProducer]
  simp [noMatrixMAU, noMatrixWrite]

/-- **Stage peeling.**  A successful `.pe` step exposes the seven stage results. -/
theorem executeIntegerProducerInstructionLine_pe_stages_exists
    (expressions : List NormalizedExpr) (state next : State)
    (accepted : checkParsedTopLine (InstructionLine.pe expressions).toParsed = true)
    (waits : (expressions.map NormalizedExpr.toParsed).any (parsedExprWaitPending state) = false)
    (unsupported : (expressions.map NormalizedExpr.toParsed).any
      parsedExprIsUnsupportedRustAlu = false)
    (supported : (expressions.map NormalizedExpr.toParsed).all
      parsedExprIsSupportedPELineProducer = true)
    (step : executeIntegerProducerInstructionLine (.pe expressions) state = .ok next) :
    ∃ nextPEs nextMsl nextRelu nextBlockFloat afterMatrix nextShared nextBroadcast,
      executeIntegerProducerLineAtPEs
        ((expressions.map NormalizedExpr.toParsed).filter (fun expression =>
          !parsedExprIsL2BMProducer expression && !parsedExprIsMslMsrProducer expression &&
            !parsedExprIsMatrixMAUProducer expression &&
            !parsedExprIsBlockFloatProducer expression &&
            !parsedExprIsFloatReluProducer expression))
        (List.finRange 4096) state = .ok nextPEs ∧
      executeParsedMslMsrProducers state nextPEs
        (expressions.map NormalizedExpr.toParsed)
        (expressions.any (parsedExprIsNoForwardProducer ∘ NormalizedExpr.toParsed))
        (expressions.any (parsedExprHasSingleLineWriteMask ∘ NormalizedExpr.toParsed)) =
        .ok nextMsl ∧
      executeParsedFloatReluProducers state nextMsl
        (expressions.map NormalizedExpr.toParsed)
        (expressions.any (parsedExprIsNoForwardProducer ∘ NormalizedExpr.toParsed))
        (expressions.any (parsedExprHasSingleLineWriteMask ∘ NormalizedExpr.toParsed)) =
        .ok nextRelu ∧
      executeParsedBlockFloatProducer state nextRelu
        (expressions.map NormalizedExpr.toParsed)
        (expressions.any (parsedExprIsNoForwardProducer ∘ NormalizedExpr.toParsed))
        (expressions.any (parsedExprHasSingleLineWriteMask ∘ NormalizedExpr.toParsed)) =
        .ok nextBlockFloat ∧
      executeParsedMatrixMAUAndWrites state nextBlockFloat
        (expressions.map NormalizedExpr.toParsed)
        (expressions.any (parsedExprIsNoForwardProducer ∘ NormalizedExpr.toParsed))
        (expressions.any (parsedExprHasSingleLineWriteMask ∘ NormalizedExpr.toParsed)) =
        .ok afterMatrix ∧
      executeParsedSharedBlockProducers state afterMatrix
        (expressions.map NormalizedExpr.toParsed)
        (!(expressions.any (parsedExprIsNoForwardProducer ∘ NormalizedExpr.toParsed))) =
        .ok nextShared ∧
      executeParsedL1ToPEProducers state nextShared
        (expressions.map NormalizedExpr.toParsed)
        (expressions.any (parsedExprIsNoForwardProducer ∘ NormalizedExpr.toParsed))
        (expressions.any (parsedExprHasSingleLineWriteMask ∘ NormalizedExpr.toParsed))
        (parsedL1ToPEPrecedesOMRWriter (expressions.map NormalizedExpr.toParsed)) =
        .ok nextBroadcast ∧
      next = { nextBroadcast with
        hazardClock := nextBroadcast.hazardClock + InstructionLine.cost (.pe expressions)
        l1bmTurnaroundValid :=
          if expressions.any (parsedExprIsNoForwardProducer ∘ NormalizedExpr.toParsed)
          then nextBroadcast.l1bmTurnaroundValid
          else expressions.any (fun expression =>
            parsedExprMayWriteL1BMTurnaround expression.toParsed) } := by
  unfold executeIntegerProducerInstructionLine at step
  simp only [accepted, waits, unsupported, supported, List.any_map, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false] at step
  split at step
  · simp at step
  · simp at step
  · rename_i nextPEs walkExecuted
    split at step
    · simp at step
    · simp at step
    · rename_i nextMsl mslExecuted
      split at step
      · simp at step
      · simp at step
      · rename_i nextRelu reluExecuted
        split at step
        · simp at step
        · simp at step
        · rename_i nextBlockFloat blockExecuted
          split at step
          · simp at step
          · simp at step
          · rename_i afterMatrix matrixExecuted
            split at step
            · simp at step
            · simp at step
            · rename_i nextShared sharedExecuted
              split at step
              · simp at step
              · simp at step
              · rename_i nextBroadcast l1Executed
                simp only [StepResult.ok.injEq] at step
                exact ⟨nextPEs, nextMsl, nextRelu, nextBlockFloat, afterMatrix, nextShared,
                  nextBroadcast, walkExecuted, mslExecuted, reluExecuted, blockExecuted,
                  matrixExecuted, sharedExecuted, l1Executed, step.symm⟩

/-- The rows for which the line assembly is the identity outside the integer
stage: the integer/matrix-read stage inputs and the `.matrixWrite` rows. -/
def stageCleanExpression (expression : ParsedExpr) : Bool :=
  parsedExprIsIntegerMatrixReadStageInput expression ||
    parsedExprIsMatrixWriteProducer expression

/-- **The family predicates of a clean row.**  A clean row is not an MSL/MSR,
float-relu, block-float, matrix-MAU, L1BM-to-PE, L2BM or float-MAU producer. -/
theorem stageCleanExpression_notFamilies (expression : ParsedExpr)
    (clean : stageCleanExpression expression = true) :
    parsedExprIsL2BMProducer expression = false ∧
    parsedExprIsMslMsrProducer expression = false ∧
    parsedExprIsMatrixMAUProducer expression = false ∧
    parsedExprIsBlockFloatProducer expression = false ∧
    parsedExprIsFloatReluProducer expression = false ∧
    parsedExprIsL1ToPEProducer expression = false ∧
    parsedExprIsSupportedFloatMAUProducer expression = false := by
  rcases expression with ⟨op, sources, destinations, flush, text⟩
  simp only [stageCleanExpression, Bool.or_eq_true,
    parsedExprIsMatrixWriteProducer] at clean
  rcases clean with input | mwrite
  · obtain ⟨_, notL2BM, _, _, _, _, notL1ToPE, notMatrixMAU, notFloatMAU, notMslMsr,
      notBlockFloat, notFloatRelu⟩ :=
      (parsedExprIsIntegerMatrixReadStageInput_spec _).mp input
    exact ⟨notL2BM, notMslMsr, notMatrixMAU, notBlockFloat, notFloatRelu, notL1ToPE,
      notFloatMAU⟩
  · cases op <;>
      simp_all [parsedExprIsL2BMProducer, parsedExprIsMslMsrProducer,
        parsedExprIsMatrixMAUProducer, parsedExprIsBlockFloatProducer,
        parsedExprIsFloatReluProducer, parsedExprIsL1ToPEProducer,
        parsedExprIsSupportedFloatMAUProducer]

/-- **A supported integer-stage input row is an integer-line candidate.** -/
theorem parsedExpr_stageInput_candidate (expression : ParsedExpr)
    (input : parsedExprIsIntegerMatrixReadStageInput expression = true)
    (supported : parsedExprIsSupportedPELineProducer expression = true) :
    parsedExprIsIntegerMatrixReadLineCandidate expression = true :=
  parsedExpr_supported_stage_input_is_candidate expression [expression] supported
    (by simpa using input)

/-- The shared-block stage dispatches every integer-line candidate row to the
identity. -/
theorem candidate_sharedBlockExpression_eq_self
    (readState currentState : State) (expression : ParsedExpr) (updateTurnaround : Bool)
    (candidate : parsedExprIsIntegerMatrixReadLineCandidate expression = true) :
    executeParsedSharedBlockExpression readState currentState expression updateTurnaround =
      .ok currentState := by
  rcases expression with ⟨op, sources, destinations, flush, text⟩
  cases op <;> simp_all [parsedExprIsIntegerMatrixReadLineCandidate,
    executeParsedSharedBlockExpression]

/-- The shared-block stage dispatches every `.matrixWrite` row to the identity. -/
theorem matrixWrite_sharedBlockExpression_eq_self
    (readState currentState : State) (expression : ParsedExpr) (updateTurnaround : Bool)
    (mwrite : parsedExprIsMatrixWriteProducer expression = true) :
    executeParsedSharedBlockExpression readState currentState expression updateTurnaround =
      .ok currentState := by
  rcases expression with ⟨op, sources, destinations, flush, text⟩
  simp only [parsedExprIsMatrixWriteProducer] at mwrite
  cases op <;> simp_all [executeParsedSharedBlockExpression]

/-- **A clean row is dispatched to the identity by the shared-block stage.** -/
theorem stageCleanExpression_sharedBlock_eq_self
    (readState currentState : State) (expression : ParsedExpr) (updateTurnaround : Bool)
    (clean : stageCleanExpression expression = true)
    (supported : parsedExprIsSupportedPELineProducer expression = true) :
    executeParsedSharedBlockExpression readState currentState expression updateTurnaround =
      .ok currentState := by
  rcases expression with ⟨op, sources, destinations, flush, text⟩
  simp only [stageCleanExpression, Bool.or_eq_true,
    parsedExprIsMatrixWriteProducer] at clean
  rcases clean with input | mwrite
  · exact candidate_sharedBlockExpression_eq_self readState currentState _ updateTurnaround
      (parsedExpr_stageInput_candidate _ input supported)
  · cases op <;> simp_all [executeParsedSharedBlockExpression]

/-- **The shared-block stage is the identity on a clean line.** -/
theorem stageClean_sharedBlockProducers_eq_self
    (readState currentState : State) (expressions : List ParsedExpr)
    (updateTurnaround : Bool)
    (clean : expressions.all stageCleanExpression = true)
    (supported : expressions.all parsedExprIsSupportedPELineProducer = true) :
    executeParsedSharedBlockProducers readState currentState expressions updateTurnaround =
      .ok currentState :=
  executeParsedSharedBlockProducerList_eq_self readState updateTurnaround expressions
    currentState (fun expression member =>
      stageCleanExpression_sharedBlock_eq_self readState currentState expression
        updateTurnaround (List.all_eq_true.mp clean expression member)
        (List.all_eq_true.mp supported expression member))

/-- **The integer-stage filter of a clean line is the identity** (the five
excluded families are all absent). -/
theorem stageClean_peFilter_eq_self (expressions : List ParsedExpr)
    (clean : expressions.all stageCleanExpression = true) :
    expressions.filter (fun expression =>
      !parsedExprIsL2BMProducer expression && !parsedExprIsMslMsrProducer expression &&
        !parsedExprIsMatrixMAUProducer expression &&
        !parsedExprIsBlockFloatProducer expression &&
        !parsedExprIsFloatReluProducer expression) = expressions := by
  apply List.filter_eq_self.mpr
  intro expression member
  obtain ⟨notL2BM, notMsl, notMatrixMAU, notBlock, notRelu, _, _⟩ :=
    stageCleanExpression_notFamilies expression
      (List.all_eq_true.mp clean expression member)
  simp [notL2BM, notMsl, notMatrixMAU, notBlock, notRelu]

/-- A clean line has no MSL/MSR row. -/
theorem stageClean_mslFilter_nil (expressions : List ParsedExpr)
    (clean : expressions.all stageCleanExpression = true) :
    expressions.filter parsedExprIsMslMsrProducer = [] :=
  List.filter_eq_nil_iff.mpr fun expression member =>
    by simpa using (stageCleanExpression_notFamilies expression
      (List.all_eq_true.mp clean expression member)).2.1

/-- A clean line has no float-relu row. -/
theorem stageClean_reluFilter_nil (expressions : List ParsedExpr)
    (clean : expressions.all stageCleanExpression = true) :
    expressions.filter parsedExprIsFloatReluProducer = [] :=
  List.filter_eq_nil_iff.mpr fun expression member =>
    by simpa using (stageCleanExpression_notFamilies expression
      (List.all_eq_true.mp clean expression member)).2.2.2.2.1

/-- A clean line has no block-float row. -/
theorem stageClean_blockFilter_nil (expressions : List ParsedExpr)
    (clean : expressions.all stageCleanExpression = true) :
    expressions.filter parsedExprIsBlockFloatProducer = [] :=
  List.filter_eq_nil_iff.mpr fun expression member =>
    by simpa using (stageCleanExpression_notFamilies expression
      (List.all_eq_true.mp clean expression member)).2.2.2.1

/-- A clean line has no matrix-MAU row. -/
theorem stageClean_matrixMAUFilter_nil (expressions : List ParsedExpr)
    (clean : expressions.all stageCleanExpression = true) :
    expressions.filter parsedExprIsMatrixMAUProducer = [] :=
  List.filter_eq_nil_iff.mpr fun expression member =>
    by simpa using (stageCleanExpression_notFamilies expression
      (List.all_eq_true.mp clean expression member)).2.2.1

/-- A clean line has no L1BM-to-PE row. -/
theorem stageClean_l1ToPEFilter_nil (expressions : List ParsedExpr)
    (clean : expressions.all stageCleanExpression = true) :
    expressions.filter parsedExprIsL1ToPEProducer = [] :=
  List.filter_eq_nil_iff.mpr fun expression member =>
    by simpa using (stageCleanExpression_notFamilies expression
      (List.all_eq_true.mp clean expression member)).2.2.2.2.2.1

/-- A clean line has no float-MAU row. -/
theorem stageClean_floatFilter_nil (expressions : List ParsedExpr)
    (clean : expressions.all stageCleanExpression = true) :
    expressions.filter parsedExprIsSupportedFloatMAUProducer = [] :=
  List.filter_eq_nil_iff.mpr fun expression member =>
    by simpa using (stageCleanExpression_notFamilies expression
      (List.all_eq_true.mp clean expression member)).2.2.2.2.2.2

/-- **The clean-line assembly.**  If every row of a successful `.pe` line is an
integer/matrix-read stage input or a `.matrixWrite` row, then the whole line's
PE 0 register file is the commit of the integer stage's prepared write list: the
four middle stages, the shared-block stage and the L1BM-to-PE stage are all the
identity, and the matrix-write stage preserves every PE register file. -/
theorem executeIntegerProducerInstructionLine_pe_commit_of_clean
    (expressions : List NormalizedExpr) (state next : State)
    (accepted : checkParsedTopLine (InstructionLine.pe expressions).toParsed = true)
    (waits : (expressions.map NormalizedExpr.toParsed).any
      (parsedExprWaitPending state) = false)
    (unsupported : (expressions.map NormalizedExpr.toParsed).any
      parsedExprIsUnsupportedRustAlu = false)
    (supported : (expressions.map NormalizedExpr.toParsed).all
      parsedExprIsSupportedPELineProducer = true)
    (clean : (expressions.map NormalizedExpr.toParsed).all
      stageCleanExpression = true)
    (step : executeIntegerProducerInstructionLine (.pe expressions) state = .ok next) :
    ∃ writes slots bars,
      integerStagePrep state firstPE (expressions.map NormalizedExpr.toParsed) =
        .ok (writes, slots, bars) ∧
      next.peRegisters firstPE =
        commitParsedMaskedWrites (state.peRegisters firstPE) writes := by
  obtain ⟨nextPEs, nextMsl, nextRelu, nextBlockFloat, afterMatrix, nextShared,
    nextBroadcast, walkExecuted, mslExecuted, reluExecuted, blockExecuted, matrixExecuted,
    sharedExecuted, l1Executed, nextEq⟩ :=
    executeIntegerProducerInstructionLine_pe_stages_exists expressions state next accepted
      waits unsupported supported step
  have filterEq := stageClean_peFilter_eq_self
    (expressions.map NormalizedExpr.toParsed) clean
  rw [filterEq] at walkExecuted
  obtain ⟨writes, slots, bars, prep, committed⟩ :=
    executeIntegerProducerLineAtPEs_prepared (expressions.map NormalizedExpr.toParsed)
      (List.finRange 4096) state nextPEs
      (stageClean_floatFilter_nil _ clean) walkExecuted
      (List.nodup_finRange 4096) firstPE (List.mem_finRange firstPE)
  -- the MSL/MSR stage is the identity
  have mslId : executeParsedMslMsrProducers state nextPEs
      (expressions.map NormalizedExpr.toParsed)
      (expressions.any (parsedExprIsNoForwardProducer ∘ NormalizedExpr.toParsed))
      (expressions.any (parsedExprHasSingleLineWriteMask ∘ NormalizedExpr.toParsed)) =
      .ok nextPEs :=
    executeParsedMslMsrProducers_eq_self state nextPEs _ _ _
      (stageClean_mslFilter_nil _ clean)
  have nextMslEq : nextMsl = nextPEs := by
    rw [mslId] at mslExecuted
    exact (StepResult.ok.inj mslExecuted).symm
  -- the float-relu stage is the identity
  have reluId : executeParsedFloatReluProducers state nextPEs
      (expressions.map NormalizedExpr.toParsed)
      (expressions.any (parsedExprIsNoForwardProducer ∘ NormalizedExpr.toParsed))
      (expressions.any (parsedExprHasSingleLineWriteMask ∘ NormalizedExpr.toParsed)) =
      .ok nextPEs :=
    executeParsedFloatReluProducers_eq_self state nextPEs _ _ _
      (stageClean_reluFilter_nil _ clean)
  have nextReluEq : nextRelu = nextPEs := by
    rw [nextMslEq, reluId] at reluExecuted
    exact (StepResult.ok.inj reluExecuted).symm
  -- the block-float stage is the identity
  have blockId : executeParsedBlockFloatProducer state nextPEs
      (expressions.map NormalizedExpr.toParsed)
      (expressions.any (parsedExprIsNoForwardProducer ∘ NormalizedExpr.toParsed))
      (expressions.any (parsedExprHasSingleLineWriteMask ∘ NormalizedExpr.toParsed)) =
      .ok nextPEs :=
    executeParsedBlockFloatProducer_eq_self state nextPEs _ _ _
      (stageClean_blockFilter_nil _ clean)
  have nextBlockFloatEq : nextBlockFloat = nextPEs := by
    rw [nextReluEq, blockId] at blockExecuted
    exact (StepResult.ok.inj blockExecuted).symm
  -- the matrix-MAU/write stage preserves every PE register file
  have matrixFrame : ∀ pe : PEId,
      afterMatrix.peRegisters pe = nextBlockFloat.peRegisters pe :=
    executeParsedMatrixMAUAndWrites_peRegisters_frame_of_noMatrixMAU state nextBlockFloat
      afterMatrix (expressions.map NormalizedExpr.toParsed)
      (expressions.any (parsedExprIsNoForwardProducer ∘ NormalizedExpr.toParsed))
      (expressions.any (parsedExprHasSingleLineWriteMask ∘ NormalizedExpr.toParsed))
      (stageClean_matrixMAUFilter_nil _ clean) matrixExecuted
  -- the shared-block stage preserves every PE register file
  have sharedFrame : nextShared.peRegisters = afterMatrix.peRegisters :=
    executeParsedSharedBlockProducers_peRegisters state afterMatrix nextShared
      (expressions.map NormalizedExpr.toParsed)
      (!(expressions.any (parsedExprIsNoForwardProducer ∘ NormalizedExpr.toParsed)))
      sharedExecuted
  -- the L1BM-to-PE stage is the identity
  have l1Id : executeParsedL1ToPEProducers state nextShared
      (expressions.map NormalizedExpr.toParsed)
      (expressions.any (parsedExprIsNoForwardProducer ∘ NormalizedExpr.toParsed))
      (expressions.any (parsedExprHasSingleLineWriteMask ∘ NormalizedExpr.toParsed))
      (parsedL1ToPEPrecedesOMRWriter (expressions.map NormalizedExpr.toParsed)) =
      .ok nextShared :=
    executeParsedL1ToPEProducers_eq_self state nextShared _ _ _ _
      (stageClean_l1ToPEFilter_nil _ clean)
  have nextBroadcastEq : nextBroadcast = nextShared := by
    rw [l1Id] at l1Executed
    exact (StepResult.ok.inj l1Executed).symm
  refine ⟨writes, slots, bars, prep, ?_⟩
  rw [nextEq, nextBroadcastEq]
  simp only [sharedFrame, matrixFrame firstPE, nextBlockFloatEq, committed]

/-- **Residual obligation (integer stage, float-MAU row present).**  A successful
per-PE integer-stage step commits a prepared write list at the visited PE even
when the line carries a float-MAU producer.  The float-MAU writes happen inside
this stage (`executeParsedFloatMAUsAtPE`), which is why
`executeIntegerProducerLineAtPECore_peRegisters_commit` needs
`expressions.filter parsedExprIsSupportedFloatMAUProducer = []`. -/
def FirstPEIntegerFloatStageCommit : Prop :=
  ∀ (expressions : List ParsedExpr) (state next : State) (pe : PEId),
    executeIntegerProducerLineAtPECore expressions state pe = .ok next →
    ∃ writes, next.peRegisters pe =
      commitParsedMaskedWrites (state.peRegisters pe) writes

/-- **Residual obligation (integer stage, walk level).**  The per-PE walk of the
integer stage commits a prepared write list at every visited PE.  It is derived
below from `FirstPEIntegerFloatStageCommit`. -/
def FirstPEIntegerStageCommit : Prop :=
  ∀ (expressions : List ParsedExpr) (pes : List PEId) (state next : State),
    pes.Nodup → firstPE ∈ pes →
      executeIntegerProducerLineAtPEs expressions pes state = .ok next →
    ∃ writes, next.peRegisters firstPE =
      commitParsedMaskedWrites (state.peRegisters firstPE) writes

/-- **Residual obligation (MSL/MSR stage).** -/
def FirstPEMslMsrStageCommit : Prop :=
  ∀ (readState currentState next : State) (expressions : List ParsedExpr)
    (noForward hasSingleLineMask : Bool),
    executeParsedMslMsrProducers readState currentState expressions noForward
      hasSingleLineMask = .ok next →
    ∃ writes, next.peRegisters firstPE =
      commitParsedMaskedWrites (currentState.peRegisters firstPE) writes

/-- **Residual obligation (float-relu stage).** -/
def FirstPEFloatReluStageCommit : Prop :=
  ∀ (readState currentState next : State) (expressions : List ParsedExpr)
    (noForward hasSingleLineMask : Bool),
    executeParsedFloatReluProducers readState currentState expressions noForward
      hasSingleLineMask = .ok next →
    ∃ writes, next.peRegisters firstPE =
      commitParsedMaskedWrites (currentState.peRegisters firstPE) writes

/-- **Residual obligation (block-float stage).** -/
def FirstPEBlockFloatStageCommit : Prop :=
  ∀ (readState currentState next : State) (expressions : List ParsedExpr)
    (noForward hasSingleLineMask : Bool),
    executeParsedBlockFloatProducer readState currentState expressions noForward
      hasSingleLineMask = .ok next →
    ∃ writes, next.peRegisters firstPE =
      commitParsedMaskedWrites (currentState.peRegisters firstPE) writes

/-- **Residual obligation (matrix-MAU/write stage with a matrix-MAU row).** -/
def FirstPEMatrixMAUStageCommit : Prop :=
  ∀ (readState currentState next : State) (expressions : List ParsedExpr)
    (noForward hasSingleLineMask : Bool),
    executeParsedMatrixMAUAndWrites readState currentState expressions noForward
      hasSingleLineMask = .ok next →
    ∃ writes, next.peRegisters firstPE =
      commitParsedMaskedWrites (currentState.peRegisters firstPE) writes

/-- **Residual obligation (L1BM-to-PE stage).**  The broadcast writes are masked
stores of the broadcast bus at the destination operands' banks; each PE it
visits ends as the commit of those stores on its incoming register file. -/
def FirstPEL1ToPEStageCommit : Prop :=
  ∀ (readState currentState next : State) (expressions : List ParsedExpr)
    (noForward hasSingleLineMask usePreIssueMask : Bool),
    executeParsedL1ToPEProducers readState currentState expressions noForward
      hasSingleLineMask usePreIssueMask = .ok next →
    ∃ writes, next.peRegisters firstPE =
      commitParsedMaskedWrites (currentState.peRegisters firstPE) writes

/-- **The six per-stage commit obligations, bundled.** -/
def FirstPEStageCommitForm : Prop :=
  FirstPEIntegerStageCommit ∧ FirstPEMslMsrStageCommit ∧
    FirstPEFloatReluStageCommit ∧ FirstPEBlockFloatStageCommit ∧
      FirstPEMatrixMAUStageCommit ∧ FirstPEL1ToPEStageCommit

theorem executeIntegerProducerLineAtPE_pe_commit_of_core
    (core : ∀ (expressions : List ParsedExpr) (state next : State) (pe : PEId),
      executeIntegerProducerLineAtPECore expressions state pe = .ok next →
      ∃ writes, next.peRegisters pe =
        commitParsedMaskedWrites (state.peRegisters pe) writes)
    (expressions : List ParsedExpr) (state next : State) (pe : PEId)
    (executed : executeIntegerProducerLineAtPE expressions state pe = .ok next) :
    ∃ writes, next.peRegisters pe =
      commitParsedMaskedWrites (state.peRegisters pe) writes := by
  unfold executeIntegerProducerLineAtPE at executed
  split at executed
  · simp at executed
  · exact core expressions state next pe executed

theorem executeIntegerProducerLineAtPEs_pe_commit_of_core
    (core : ∀ (expressions : List ParsedExpr) (state next : State) (pe : PEId),
      executeIntegerProducerLineAtPECore expressions state pe = .ok next →
      ∃ writes, next.peRegisters pe =
        commitParsedMaskedWrites (state.peRegisters pe) writes)
    (expressions : List ParsedExpr) (pes : List PEId) (state next : State)
    (executed : executeIntegerProducerLineAtPEs expressions pes state = .ok next)
    (nodup : pes.Nodup) (p : PEId) (mem : p ∈ pes) :
    ∃ writes, next.peRegisters p =
      commitParsedMaskedWrites (state.peRegisters p) writes := by
  induction pes generalizing state with
  | nil => simp at mem
  | cons pe rest ih =>
      obtain ⟨peNotRest, restNodup⟩ := List.nodup_cons.mp nodup
      simp only [executeIntegerProducerLineAtPEs] at executed
      split at executed
      · simp at executed
      · simp at executed
      · rename_i middle headExecuted
        by_cases same : p = pe
        · subst p
          obtain ⟨writes, headCommit⟩ :=
            executeIntegerProducerLineAtPE_pe_commit_of_core core expressions state middle pe
              headExecuted
          have tailFrame := executeIntegerProducerLineAtPEs_peRegisters_not_mem expressions rest
            middle next executed
            (fun pe other s n he different =>
              executeIntegerProducerLineAtPE_peRegisters_other expressions s n pe other
                different he)
            pe peNotRest
          refine ⟨writes, ?_⟩
          rw [tailFrame, headCommit]
        · have pMem : p ∈ rest := by
            rcases List.mem_cons.mp mem with h | h
            · exact False.elim (same h)
            · exact h
          obtain ⟨writes, tailCommit⟩ := ih middle executed restNodup pMem
          have headFrame := executeIntegerProducerLineAtPE_peRegisters_other expressions state
            middle pe p same headExecuted
          exact ⟨writes, by rw [tailCommit, headFrame]⟩

/-- **The per-PE integer obligation gives the walk-level one.** -/
theorem firstPEIntegerStageCommit_of_float
    (float : FirstPEIntegerFloatStageCommit) : FirstPEIntegerStageCommit :=
  fun expressions pes state next nodup mem executed =>
    executeIntegerProducerLineAtPEs_pe_commit_of_core float expressions pes state next
      executed nodup firstPE mem

/-- **F1: the line-level stage assembly.**  Given the six per-stage commit
obligations, a successful `.pe` line leaves PE 0's register file equal to the
commit of the concatenation of the stage write lists:
integer ++ MSL/MSR ++ float-relu ++ block-float ++ matrix-MAU/write ++
L1BM-to-PE.  The shared-block stage contributes nothing because it preserves
every PE register file unconditionally. -/
theorem executeIntegerProducerInstructionLine_pe_stage_commit
    (stages : FirstPEStageCommitForm)
    (expressions : List NormalizedExpr) (state next : State)
    (accepted : checkParsedTopLine (InstructionLine.pe expressions).toParsed = true)
    (waits : (expressions.map NormalizedExpr.toParsed).any
      (parsedExprWaitPending state) = false)
    (unsupported : (expressions.map NormalizedExpr.toParsed).any
      parsedExprIsUnsupportedRustAlu = false)
    (supported : (expressions.map NormalizedExpr.toParsed).all
      parsedExprIsSupportedPELineProducer = true)
    (step : executeIntegerProducerInstructionLine (.pe expressions) state = .ok next) :
    ∃ intWrites mslWrites reluWrites blockWrites matrixWrites l1Writes,
      next.peRegisters firstPE =
        commitParsedMaskedWrites (state.peRegisters firstPE)
          (intWrites ++ mslWrites ++ reluWrites ++ blockWrites ++ matrixWrites ++
            l1Writes) := by
  obtain ⟨integerCommit, mslCommit, reluCommit, blockCommit, matrixCommit, l1Commit⟩ :=
    stages
  obtain ⟨nextPEs, nextMsl, nextRelu, nextBlockFloat, afterMatrix, nextShared,
    nextBroadcast, walkExecuted, mslExecuted, reluExecuted, blockExecuted, matrixExecuted,
    sharedExecuted, l1Executed, nextEq⟩ :=
    executeIntegerProducerInstructionLine_pe_stages_exists expressions state next accepted
      waits unsupported supported step
  obtain ⟨intWrites, intCommit⟩ :=
    integerCommit ((expressions.map NormalizedExpr.toParsed).filter (fun expression =>
      !parsedExprIsL2BMProducer expression && !parsedExprIsMslMsrProducer expression &&
        !parsedExprIsMatrixMAUProducer expression &&
        !parsedExprIsBlockFloatProducer expression &&
        !parsedExprIsFloatReluProducer expression))
      (List.finRange 4096) state nextPEs (List.nodup_finRange 4096)
      (List.mem_finRange firstPE) walkExecuted
  obtain ⟨mslWrites, mslCommitEq⟩ :=
    mslCommit state nextPEs nextMsl (expressions.map NormalizedExpr.toParsed)
      (expressions.any (parsedExprIsNoForwardProducer ∘ NormalizedExpr.toParsed))
      (expressions.any (parsedExprHasSingleLineWriteMask ∘ NormalizedExpr.toParsed))
      mslExecuted
  obtain ⟨reluWrites, reluCommitEq⟩ :=
    reluCommit state nextMsl nextRelu (expressions.map NormalizedExpr.toParsed)
      (expressions.any (parsedExprIsNoForwardProducer ∘ NormalizedExpr.toParsed))
      (expressions.any (parsedExprHasSingleLineWriteMask ∘ NormalizedExpr.toParsed))
      reluExecuted
  obtain ⟨blockWrites, blockCommitEq⟩ :=
    blockCommit state nextRelu nextBlockFloat (expressions.map NormalizedExpr.toParsed)
      (expressions.any (parsedExprIsNoForwardProducer ∘ NormalizedExpr.toParsed))
      (expressions.any (parsedExprHasSingleLineWriteMask ∘ NormalizedExpr.toParsed))
      blockExecuted
  obtain ⟨matrixWrites, matrixCommitEq⟩ :=
    matrixCommit state nextBlockFloat afterMatrix (expressions.map NormalizedExpr.toParsed)
      (expressions.any (parsedExprIsNoForwardProducer ∘ NormalizedExpr.toParsed))
      (expressions.any (parsedExprHasSingleLineWriteMask ∘ NormalizedExpr.toParsed))
      matrixExecuted
  obtain ⟨l1Writes, l1CommitEq⟩ :=
    l1Commit state nextShared nextBroadcast (expressions.map NormalizedExpr.toParsed)
      (expressions.any (parsedExprIsNoForwardProducer ∘ NormalizedExpr.toParsed))
      (expressions.any (parsedExprHasSingleLineWriteMask ∘ NormalizedExpr.toParsed))
      (parsedL1ToPEPrecedesOMRWriter (expressions.map NormalizedExpr.toParsed))
      l1Executed
  have sharedFrame : nextShared.peRegisters firstPE = afterMatrix.peRegisters firstPE :=
    congrFun (executeParsedSharedBlockProducers_peRegisters state afterMatrix nextShared
      (expressions.map NormalizedExpr.toParsed)
      (!(expressions.any (parsedExprIsNoForwardProducer ∘ NormalizedExpr.toParsed)))
      sharedExecuted) firstPE
  have peNext : next.peRegisters firstPE = nextBroadcast.peRegisters firstPE := by
    rw [nextEq]
  refine ⟨intWrites, mslWrites, reluWrites, blockWrites, matrixWrites, l1Writes, ?_⟩
  rw [peNext, l1CommitEq, sharedFrame, matrixCommitEq, blockCommitEq, reluCommitEq,
    mslCommitEq, intCommit]
  simp only [← commitParsedMaskedWrites_append]

theorem isLm1Write_false_bank (write : PreparedParsedMaskedWrite)
    (notLm1 : ProofsLean.MNCore.PreparedParsedMaskedWrite.isLm1Write write = false) :
    ∀ access : DirectMemoryAccess, write.destination = some access →
      access.bank ≠ PEMemory.Bank.lm1 := by
  intro access haccess
  rcases write with ⟨destination, update, data, selection⟩
  cases destination with
  | none => simp at haccess
  | some found =>
      obtain rfl := Option.some.inj haccess
      simpa [ProofsLean.MNCore.PreparedParsedMaskedWrite.isLm1Write,
        beq_eq_false_iff_ne] using notLm1

theorem isLm1Write_true_bank (write : PreparedParsedMaskedWrite)
    (yesLm1 : ProofsLean.MNCore.PreparedParsedMaskedWrite.isLm1Write write = true) :
    ∃ access : DirectMemoryAccess, write.destination = some access ∧
      access.bank = PEMemory.Bank.lm1 := by
  rcases write with ⟨destination, update, data, selection⟩
  cases destination with
  | none =>
      simp [ProofsLean.MNCore.PreparedParsedMaskedWrite.isLm1Write] at yesLm1
  | some access =>
      exact ⟨access, rfl, by
        simpa [ProofsLean.MNCore.PreparedParsedMaskedWrite.isLm1Write,
          beq_iff_eq] using yesLm1⟩

/-- **The `.lm1` bank of a commit is the commit of its `.lm1` writes.** -/
theorem commitParsedMaskedWrites_lm1_filter (files : IntegerRegisterFiles)
    (writes : List PreparedParsedMaskedWrite) :
    (commitParsedMaskedWrites files writes).lm1 =
      (commitParsedMaskedWrites files
        (writes.filter ProofsLean.MNCore.PreparedParsedMaskedWrite.isLm1Write)).lm1 := by
  induction writes generalizing files with
  | nil => rfl
  | cons write rest ih =>
      rw [commitParsedMaskedWrites_cons]
      by_cases lm1 : ProofsLean.MNCore.PreparedParsedMaskedWrite.isLm1Write write = true
      · rw [List.filter_cons_of_pos lm1, commitParsedMaskedWrites_cons]
        exact ih _
      · have notLm1 :
            ProofsLean.MNCore.PreparedParsedMaskedWrite.isLm1Write write = false := by
          cases h : ProofsLean.MNCore.PreparedParsedMaskedWrite.isLm1Write write <;> simp_all
        rw [List.filter_cons_of_neg (by simpa using notLm1)]
        rw [commitParsedMaskedWrites_lm1_congr (parsedMaskedCommitStep files write) files
          rest rest (parsedMaskedCommitStep_lm1_of_ne files write
            (isLm1Write_false_bank write notLm1)) rfl]
        exact ih files

/-- **A block of writes with no `.lm1` write does not change the `.lm1` bank.** -/
theorem commitParsedMaskedWrites_lm1_concat_of_only (files : IntegerRegisterFiles)
    (intWrites rest : List PreparedParsedMaskedWrite)
    (only : ∀ write ∈ rest,
      ProofsLean.MNCore.PreparedParsedMaskedWrite.isLm1Write write = false) :
    (commitParsedMaskedWrites files (intWrites ++ rest)).lm1 =
      (commitParsedMaskedWrites files intWrites).lm1 := by
  rw [commitParsedMaskedWrites_append]
  exact commitParsedMaskedWrites_lm1_of_no_lm1 rest
    (commitParsedMaskedWrites files intWrites)
    (fun write member access haccess =>
      isLm1Write_false_bank write (only write member) access haccess)

/-- The row-level "no `.lm1` destination operand" test: every direct-memory
destination operand of the row lowers to a bank other than `.lm1`, at every
cycle. -/
def RowHasNoLm1Destination (expression : ParsedExpr) : Prop :=
  ∀ destination ∈ expression.destinations,
    ∀ (bank : PEMemory.Bank) (width : PEMemory.Width),
      ParsedOperand.directDestinationBankWidth? destination = some (bank, width) →
        bank ≠ PEMemory.Bank.lm1

/-- **Residual obligation (integer-stage `.lm1` provenance).**  If none of the
rows the integer stage prepares has an `.lm1` destination operand, the prepared
write list has no `.lm1` write.  This is the positive companion of the
integer-stage provenance gap: it is the list-level statement that
`prepareParsedIntegerMatrixReadLineExpressions` only writes the banks its rows
name. -/
def FirstPEIntegerStageLm1Provenance : Prop :=
  ∀ (expressions : List ParsedExpr) (state : State) (pe : PEId)
    (writes : List PreparedParsedMaskedWrite) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (bars : List (Bool × BitVec 12)),
    integerStagePrep state pe expressions = .ok (writes, slots, bars) →
    (∀ expression ∈ expressions.filter parsedExprIsIntegerMatrixReadStageInput,
      RowHasNoLm1Destination expression) →
    ∀ write ∈ writes,
      ProofsLean.MNCore.PreparedParsedMaskedWrite.isLm1Write write = false

/-- **Residual obligation (middle-stage `.lm1` frames).**  The four middle stages
and the L1BM-to-PE stage preserve PE 0's `.lm1` bank when every row avoids bank
`.lm1`.  With the stage commit forms of §4 these also give the corresponding
stage write lists with no `.lm1` write. -/
def FirstPEStageLm1Frame : Prop :=
  (∀ (readState currentState next : State) (expressions : List ParsedExpr)
      (noForward hasSingleLineMask : Bool),
      (∀ expression ∈ expressions, RowHasNoLm1Destination expression) →
      executeParsedMslMsrProducers readState currentState expressions noForward
        hasSingleLineMask = .ok next →
      (next.peRegisters firstPE).lm1 = (currentState.peRegisters firstPE).lm1) ∧
  (∀ (readState currentState next : State) (expressions : List ParsedExpr)
      (noForward hasSingleLineMask : Bool),
      (∀ expression ∈ expressions, RowHasNoLm1Destination expression) →
      executeParsedFloatReluProducers readState currentState expressions noForward
        hasSingleLineMask = .ok next →
      (next.peRegisters firstPE).lm1 = (currentState.peRegisters firstPE).lm1) ∧
  (∀ (readState currentState next : State) (expressions : List ParsedExpr)
      (noForward hasSingleLineMask : Bool),
      (∀ expression ∈ expressions, RowHasNoLm1Destination expression) →
      executeParsedBlockFloatProducer readState currentState expressions noForward
        hasSingleLineMask = .ok next →
      (next.peRegisters firstPE).lm1 = (currentState.peRegisters firstPE).lm1) ∧
  (∀ (readState currentState next : State) (expressions : List ParsedExpr)
      (noForward hasSingleLineMask : Bool),
      (∀ expression ∈ expressions, RowHasNoLm1Destination expression) →
      executeParsedMatrixMAUAndWrites readState currentState expressions noForward
        hasSingleLineMask = .ok next →
      (next.peRegisters firstPE).lm1 = (currentState.peRegisters firstPE).lm1) ∧
  (∀ (readState currentState next : State) (expressions : List ParsedExpr)
      (noForward hasSingleLineMask usePreIssueMask : Bool),
      (∀ expression ∈ expressions, RowHasNoLm1Destination expression) →
      executeParsedL1ToPEProducers readState currentState expressions noForward
        hasSingleLineMask usePreIssueMask = .ok next →
      (next.peRegisters firstPE).lm1 = (currentState.peRegisters firstPE).lm1)

/-- The shared-block stage is *unconditionally* `.lm1`-preserving: it preserves
every PE register file. -/
theorem executeParsedSharedBlockProducers_lm1_frame
    (readState currentState next : State) (expressions : List ParsedExpr)
    (updateTurnaround : Bool)
    (executed : executeParsedSharedBlockProducers readState currentState expressions
      updateTurnaround = .ok next) :
    (next.peRegisters firstPE).lm1 = (currentState.peRegisters firstPE).lm1 := by
  rw [executeParsedSharedBlockProducers_peRegisters readState currentState next expressions
    updateTurnaround executed]

/-- **Residual obligation (integer-stage `.lm1` frame).**  The integer stage
leaves PE 0's `.lm1` bank unchanged when no row it prepares has an `.lm1`
destination operand.  This is the commit-level counterpart of
`FirstPEIntegerStageLm1Provenance` for lines that also carry float-MAU rows
(whose writes happen inside this stage). -/
def FirstPEIntegerStageLm1Frame : Prop :=
  ∀ (expressions : List ParsedExpr) (pes : List PEId) (state next : State),
    pes.Nodup → firstPE ∈ pes →
    (∀ expression ∈ expressions.filter parsedExprIsIntegerMatrixReadStageInput,
      RowHasNoLm1Destination expression) →
    executeIntegerProducerLineAtPEs expressions pes state = .ok next →
    (next.peRegisters firstPE).lm1 = (state.peRegisters firstPE).lm1

/-- **The line-level `.lm1` frame.**  If no row of the line has an `.lm1`
destination operand, a successful `.pe` line leaves PE 0's `.lm1` bank exactly as
it was.  This is the form in which the six family obligations consume the
assembly: a line that never names bank `.lm1` cannot produce the observed
output. -/
theorem executeIntegerProducerInstructionLine_pe_lm1_frame
    (integerFrame : FirstPEIntegerStageLm1Frame)
    (stageFrame : FirstPEStageLm1Frame)
    (expressions : List NormalizedExpr) (state next : State)
    (accepted : checkParsedTopLine (InstructionLine.pe expressions).toParsed = true)
    (waits : (expressions.map NormalizedExpr.toParsed).any
      (parsedExprWaitPending state) = false)
    (unsupported : (expressions.map NormalizedExpr.toParsed).any
      parsedExprIsUnsupportedRustAlu = false)
    (supported : (expressions.map NormalizedExpr.toParsed).all
      parsedExprIsSupportedPELineProducer = true)
    (noLm1 : ∀ expression ∈ expressions.map NormalizedExpr.toParsed,
      RowHasNoLm1Destination expression)
    (step : executeIntegerProducerInstructionLine (.pe expressions) state = .ok next) :
    (next.peRegisters firstPE).lm1 = (state.peRegisters firstPE).lm1 := by
  obtain ⟨mslF, reluF, blockF, matrixF, l1F⟩ := stageFrame
  obtain ⟨nextPEs, nextMsl, nextRelu, nextBlockFloat, afterMatrix, nextShared,
    nextBroadcast, walkExecuted, mslExecuted, reluExecuted, blockExecuted, matrixExecuted,
    sharedExecuted, l1Executed, nextEq⟩ :=
    executeIntegerProducerInstructionLine_pe_stages_exists expressions state next accepted
      waits unsupported supported step
  have intFrame := integerFrame _ (List.finRange 4096) state nextPEs
    (List.nodup_finRange 4096) (List.mem_finRange firstPE)
    (fun expression member => noLm1 expression (List.mem_filter.mp
      (List.mem_filter.mp member).1).1) walkExecuted
  have mslFrame := mslF state nextPEs nextMsl _ _ _ noLm1 mslExecuted
  have reluFrame := reluF state nextMsl nextRelu _ _ _ noLm1 reluExecuted
  have blockFrame := blockF state nextRelu nextBlockFloat _ _ _ noLm1 blockExecuted
  have matrixFrame := matrixF state nextBlockFloat afterMatrix _ _ _ noLm1 matrixExecuted
  have sharedFrame := executeParsedSharedBlockProducers_lm1_frame state afterMatrix
    nextShared _ _ sharedExecuted
  have l1Frame := l1F state nextShared nextBroadcast _ _ _ _ noLm1 l1Executed
  have peNext : next.peRegisters firstPE = nextBroadcast.peRegisters firstPE := by
    rw [nextEq]
  rw [peNext, l1Frame, sharedFrame, matrixFrame, blockFrame, reluFrame, mslFrame, intFrame]

theorem stageClean_of_plain (expressions : List ParsedExpr)
    (plain : expressions.all parsedExprIsPlainIntegerALU = true) :
    expressions.all stageCleanExpression = true := by
  apply List.all_eq_true.mpr
  intro expression member
  have h := List.all_eq_true.mp plain expression member
  obtain ⟨producer, unsupported, msl, relu, block, supported, waitTag, mmau, mwrite,
    l1tope, l2bm, nofwd, turn⟩ := parsedExprIsPlainIntegerALU_facts expression h
  have floatMau := parsedExprIsPlainIntegerALU_notFloatMAU expression h
  obtain ⟨l1m, l1g, l1r⟩ := plain_l1Predicates expression h
  have input : parsedExprIsIntegerMatrixReadStageInput expression = true := by
    rw [parsedExprIsIntegerMatrixReadStageInput_spec]
    exact ⟨waitTag, l2bm, mwrite, l1m, l1g, l1r, l1tope, mmau, floatMau, msl, block, relu⟩
  simp [stageCleanExpression, input]

theorem writeParsedMslMsrDestination?_lm1_of_ne
    (files : IntegerRegisterFiles) (destination : ParsedOperand)
    (context : ParsedIntegerContext) (output : IntegerALU.Bus) (flags : BitVec 4)
    (cycle : Fin 4) (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (noLm1 : ∀ (bank : PEMemory.Bank) (width : PEMemory.Width),
      ParsedOperand.directDestinationBankWidth? destination = some (bank, width) →
        bank ≠ PEMemory.Bank.lm1)
    (write : ParsedMslMsrDestinationWrite)
    (lowered : writeParsedMslMsrDestination? files destination context output flags cycle
      directive hasSingleLineMask = some write) :
    write.files.lm1 = files.lm1 := by
  cases destination with
  | mem access negated extended rounded mask =>
      simp only [writeParsedMslMsrDestination?] at lowered
      cases h : ParsedOperand.toDirectMemoryDestination?
        (ParsedOperand.mem access negated extended rounded mask) context.pe cycle
        context.bar0 context.bar1 context.tWord with
      | none => simp [h] at lowered
      | some found =>
          cases h2 : ParsedOperand.resolveMemoryWriteSelection?
            (ParsedOperand.mem access negated extended rounded mask) found.bank
            files.maskRegisters cycle directive hasSingleLineMask with
          | none => simp [h, h2] at lowered
          | some selection =>
              simp [h, h2] at lowered
              subst lowered
              have static := ParsedOperand.toDirectMemoryDestination?_bankWidth
                (ParsedOperand.mem access negated extended rounded mask) context.pe cycle
                context.bar0 context.bar1 context.tWord
              rw [h] at static
              exact writeDirectAccessMasked_lm1_of_ne files found _ _
                (noLm1 found.bank found.width static.symm)
  | omr entry mask =>
      simp only [writeParsedMslMsrDestination?] at lowered
      cases h : ParsedOperand.toMaskRegisterEntry? (ParsedOperand.omr entry mask) with
      | none => simp [h] at lowered
      | some found =>
          cases h2 : ParsedOperand.resolveOmrWriteSelection? (ParsedOperand.omr entry mask)
            files.maskRegisters cycle directive hasSingleLineMask with
          | none => simp [h, h2] at lowered
          | some selection =>
              simp [h, h2] at lowered
              subst lowered
              rfl
  | bar lm1 width mask =>
      simp only [writeParsedMslMsrDestination?] at lowered
      cases h : ParsedOperand.resolveMemoryWriteSelection? (ParsedOperand.bar lm1 width mask)
        (if lm1 = true then PEMemory.Bank.lm1 else PEMemory.Bank.lm0) files.maskRegisters
        cycle directive hasSingleLineMask with
      | none => simp [h] at lowered
      | some selection =>
          simp [h] at lowered
          subst lowered
          rfl
  | nowrite =>
      simp only [writeParsedMslMsrDestination?] at lowered
      obtain rfl := Option.some.inj lowered
      rfl
  | forward kind neg ext rnd => simp [writeParsedMslMsrDestination?] at lowered
  | fixed value => simp [writeParsedMslMsrDestination?] at lowered
  | matrix side width row => simp [writeParsedMslMsrDestination?] at lowered
  | l1bm width address => simp [writeParsedMslMsrDestination?] at lowered
  | l2bm address l2b => simp [writeParsedMslMsrDestination?] at lowered
  | dar value => simp [writeParsedMslMsrDestination?] at lowered


/-! ## The per-stage commits -/

/-- **The MSL/MSR destination loop is a commit.** -/
theorem executeParsedMslMsrAtPE_writeDestinations_commit
    (currentState : State) (hasSingleLineMask : Bool) (context : ParsedIntegerContext)
    (cycle : Fin 4) (output : IntegerALU.Bus) :
    ∀ (destinations : List ParsedOperand) (files : IntegerRegisterFiles) (bar0 bar1 : BitVec 12)
      (nextFiles : IntegerRegisterFiles) (nextBar0 nextBar1 : BitVec 12),
      executeParsedMslMsrAtPE.runCycles.writeDestinations currentState hasSingleLineMask context
        cycle output destinations files bar0 bar1 = some (nextFiles, nextBar0, nextBar1) →
      ∃ writes, nextFiles = commitParsedMaskedWrites files writes := by
  intro destinations
  induction destinations with
  | nil =>
      intro files bar0 bar1 nextFiles nextBar0 nextBar1 executed
      rw [executeParsedMslMsrAtPE.runCycles.writeDestinations] at executed
      obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj executed
      exact ⟨[], rfl⟩
  | cons destination rest ih =>
      intro files bar0 bar1 nextFiles nextBar0 nextBar1 executed
      rw [executeParsedMslMsrAtPE.runCycles.writeDestinations] at executed
      cases lowered : writeParsedMslMsrDestination? files destination
          { context with cycle := cycle, bar0 := bar0, bar1 := bar1 } output 0 cycle
          currentState.maskDirective hasSingleLineMask with
      | none =>
          rw [lowered] at executed
          simp at executed
      | some write =>
          rw [lowered] at executed
          have tailExecuted :
              executeParsedMslMsrAtPE.runCycles.writeDestinations currentState hasSingleLineMask
                context cycle output rest write.files
                (match write.barUpdate with
                  | some (false, value) => value
                  | _ => bar0)
                (match write.barUpdate with
                  | some (true, value) => value
                  | _ => bar1) = some (nextFiles, nextBar0, nextBar1) := executed
          obtain ⟨headWrites, head⟩ := writeParsedMslMsrDestination?_commit files destination
            { context with cycle := cycle, bar0 := bar0, bar1 := bar1 } output 0 cycle
            currentState.maskDirective hasSingleLineMask write lowered
          obtain ⟨tailWrites, tail⟩ := ih write.files _ _ nextFiles _ _ tailExecuted
          exact ⟨headWrites ++ tailWrites, by
            rw [tail, head, commitParsedMaskedWrites_append]⟩

/-- **The MSL/MSR cycle loop is a commit.** -/
theorem executeParsedMslMsrAtPE_runCycles_commit
    (readState currentState : State) (expression : ParsedExpr) (hasSingleLineMask : Bool)
    (context : ParsedIntegerContext) (destinations : List ParsedOperand) (pe : PEId)
    (sourceAt : Fin 4 → Option ParsedIntegerInput) :
    ∀ (cycles : List (Fin 4)) (files : IntegerRegisterFiles) (bar0 bar1 : BitVec 12)
      (outputs : Fin 4 → IntegerALU.Bus) (nextFiles : IntegerRegisterFiles)
      (nextBar0 nextBar1 : BitVec 12) (nextOutputs : Fin 4 → IntegerALU.Bus),
      executeParsedMslMsrAtPE.runCycles readState currentState expression hasSingleLineMask
        context destinations pe sourceAt cycles files bar0 bar1 outputs =
        .ok (nextFiles, nextBar0, nextBar1, nextOutputs) →
      ∃ writes, nextFiles = commitParsedMaskedWrites files writes := by
  intro cycles
  induction cycles with
  | nil =>
      intro files bar0 bar1 outputs nextFiles nextBar0 nextBar1 nextOutputs executed
      rw [executeParsedMslMsrAtPE.runCycles] at executed
      obtain ⟨rfl, rfl, rfl, rfl⟩ := StepResult.ok.inj executed
      exact ⟨[], rfl⟩
  | cons cycle rest ih =>
      intro files bar0 bar1 outputs nextFiles nextBar0 nextBar1 nextOutputs executed
      rw [executeParsedMslMsrAtPE.runCycles] at executed
      dsimp only at executed
      cases source : sourceAt cycle with
      | none =>
          rw [source] at executed
          dsimp only at executed
          simp at executed
      | some value =>
          rw [source] at executed
          dsimp only at executed
          cases read : ParsedIntegerInput.readWithForwarding (readState.peRegisters pe)
              (stateForwardingSlots readState pe) cycle value with
          | failure =>
              rw [read] at executed
              dsimp only at executed
              simp at executed
          | unknown =>
              rw [read] at executed
              dsimp only at executed
              simp at executed
          | ok sourceBus =>
              rw [read] at executed
              dsimp only at executed
              cases flush : resolveFlushSelection? expression.flush files.maskRegisters cycle with
              | none =>
                  rw [flush] at executed
                  dsimp only at executed
                  simp at executed
              | some flushSelection =>
                  rw [flush] at executed
                  dsimp only at executed
                  cases wrote : executeParsedMslMsrAtPE.runCycles.writeDestinations currentState
                      hasSingleLineMask context cycle
                      (parsedOutputAfterFlush flushSelection (mslMsrOutputBus sourceBus))
                      destinations files bar0 bar1 with
                  | none =>
                      rw [wrote] at executed
                      dsimp only at executed
                      simp at executed
                  | some result =>
                      rw [wrote] at executed
                      dsimp only at executed
                      obtain ⟨middleFiles, middleBar0, middleBar1⟩ := result
                      obtain ⟨headWrites, head⟩ :=
                        executeParsedMslMsrAtPE_writeDestinations_commit currentState
                          hasSingleLineMask context cycle
                          (parsedOutputAfterFlush flushSelection (mslMsrOutputBus sourceBus))
                          destinations files bar0 bar1 middleFiles middleBar0 middleBar1 wrote
                      obtain ⟨tailWrites, tail⟩ := ih middleFiles middleBar0 middleBar1 _
                        nextFiles nextBar0 nextBar1 nextOutputs executed
                      exact ⟨headWrites ++ tailWrites, by
                        rw [tail, head, commitParsedMaskedWrites_append]⟩

/-- **The MSL/MSR per-PE step commits at the visited PE.** -/
theorem executeParsedMslMsrAtPE_pe_commit
    (readState currentState next : State) (expression : ParsedExpr) (pe : PEId)
    (noForward hasSingleLineMask : Bool)
    (executed : executeParsedMslMsrAtPE readState currentState expression pe noForward
      hasSingleLineMask = .ok next) :
    ∃ writes, next.peRegisters pe =
      commitParsedMaskedWrites (currentState.peRegisters pe) writes := by
  rw [executeParsedMslMsrAtPE.eq_1] at executed
  cases lowered : lowerParsedMslMsr? expression with
  | none =>
      rw [lowered] at executed
      simp at executed
  | some accesses =>
      obtain ⟨isMsl, destinations⟩ := accesses
      rw [lowered] at executed
      dsimp only at executed
      split at executed
      · simp at executed
      · simp at executed
      · rename_i registers bar0 bar1 outputs ran
        rw [Id.run_pure] at executed
        simp only [StepResult.ok.injEq] at executed
        obtain ⟨writes, committed⟩ :=
          executeParsedMslMsrAtPE_runCycles_commit readState currentState expression
            hasSingleLineMask _ destinations _ _ [0, 1, 2, 3] (currentState.peRegisters pe) _ _ _
            registers bar0 bar1 outputs ran
        refine ⟨writes, ?_⟩
        subst executed
        simpa using committed

/-- **The MSL/MSR per-PE step leaves every other PE untouched.** -/
theorem executeParsedMslMsrAtPE_peRegisters_other
    (readState currentState next : State) (expression : ParsedExpr) (pe other : PEId)
    (different : other ≠ pe) (noForward hasSingleLineMask : Bool)
    (executed : executeParsedMslMsrAtPE readState currentState expression pe noForward
      hasSingleLineMask = .ok next) :
    next.peRegisters other = currentState.peRegisters other := by
  rw [executeParsedMslMsrAtPE.eq_1] at executed
  cases lowered : lowerParsedMslMsr? expression with
  | none =>
      rw [lowered] at executed
      simp at executed
  | some accesses =>
      rw [lowered] at executed
      dsimp only at executed
      split at executed
      · simp at executed
      · simp at executed
      · rw [Id.run_pure] at executed
        simp only [StepResult.ok.injEq] at executed
        subst executed
        simp [different]

/-- **The MSL/MSR walk commits at every PE it visits (and frames the others).** -/
theorem executeParsedMslMsrAtPEs_commit
    (readState : State) (expression : ParsedExpr) (noForward hasSingleLineMask : Bool) :
    ∀ (pes : List PEId) (state : State) (p : PEId) (next : State),
      executeParsedMslMsrAtPEs readState state expression pes noForward hasSingleLineMask =
        .ok next →
      ∃ writes, next.peRegisters p = commitParsedMaskedWrites (state.peRegisters p) writes := by
  intro pes
  induction pes with
  | nil =>
      intro state p next executed
      simp only [executeParsedMslMsrAtPEs, StepResult.ok.injEq] at executed
      subst executed
      exact ⟨[], rfl⟩
  | cons pe rest ih =>
      intro state p next executed
      simp only [executeParsedMslMsrAtPEs] at executed
      split at executed
      · simp at executed
      · simp at executed
      · rename_i middle headExecuted
        obtain ⟨tailWrites, tail⟩ := ih middle p next executed
        by_cases same : p = pe
        · rw [same] at tail ⊢
          obtain ⟨headWrites, headCommit⟩ :=
            executeParsedMslMsrAtPE_pe_commit readState state middle expression pe noForward
              hasSingleLineMask headExecuted
          exact ⟨headWrites ++ tailWrites, by
            rw [tail, headCommit, commitParsedMaskedWrites_append]⟩
        · have frame := executeParsedMslMsrAtPE_peRegisters_other readState state middle
            expression pe p same noForward hasSingleLineMask headExecuted
          exact ⟨tailWrites, by rw [tail, frame]⟩

/-- **The MSL/MSR producer commits PE 0.** -/
theorem executeParsedMslMsrProducers_commit
    (readState currentState next : State) (expressions : List ParsedExpr)
    (noForward hasSingleLineMask : Bool)
    (executed : executeParsedMslMsrProducers readState currentState expressions noForward
      hasSingleLineMask = .ok next) :
    ∃ writes, next.peRegisters firstPE =
      commitParsedMaskedWrites (currentState.peRegisters firstPE) writes := by
  cases filtered : expressions.filter parsedExprIsMslMsrProducer with
  | nil =>
      rw [executeParsedMslMsrProducers, filtered] at executed
      simp only [StepResult.ok.injEq] at executed
      subst executed
      exact ⟨[], rfl⟩
  | cons expression rest =>
      cases rest with
      | nil =>
          rw [executeParsedMslMsrProducers, filtered] at executed
          exact executeParsedMslMsrAtPEs_commit readState expression noForward hasSingleLineMask
            (List.finRange 4096) currentState firstPE next executed
      | cons second remaining =>
          rw [executeParsedMslMsrProducers, filtered] at executed
          simp at executed

/-- **`FirstPEMslMsrStageCommit`.** -/
theorem firstPEMslMsrStageCommit : FirstPEMslMsrStageCommit :=
  fun readState currentState next expressions noForward hasSingleLineMask executed =>
    executeParsedMslMsrProducers_commit readState currentState next expressions noForward
      hasSingleLineMask executed

/-- **The float-relu destination loop is a commit.** -/
theorem executeParsedFloatReluAtPE_writeDestinations_commit
    (currentState : State) (hasSingleLineMask : Bool) (coordinates : ParsedIntegerContext)
    (cycle : Fin 4) (flags : BitVec 4) (output : IntegerALU.Bus) :
    ∀ (destinations : List ParsedOperand) (files : IntegerRegisterFiles) (bar0 bar1 : BitVec 12)
      (nextFiles : IntegerRegisterFiles) (nextBar0 nextBar1 : BitVec 12),
      executeParsedFloatReluAtPE.runCycles.writeDestinations currentState hasSingleLineMask
        coordinates cycle flags output destinations files bar0 bar1 =
        some (nextFiles, nextBar0, nextBar1) →
      ∃ writes, nextFiles = commitParsedMaskedWrites files writes := by
  intro destinations
  induction destinations with
  | nil =>
      intro files bar0 bar1 nextFiles nextBar0 nextBar1 executed
      rw [executeParsedFloatReluAtPE.runCycles.writeDestinations] at executed
      obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj executed
      exact ⟨[], rfl⟩
  | cons destination rest ih =>
      intro files bar0 bar1 nextFiles nextBar0 nextBar1 executed
      rw [executeParsedFloatReluAtPE.runCycles.writeDestinations] at executed
      cases lowered : writeParsedMslMsrDestination? files destination
          { coordinates with cycle := cycle, bar0 := bar0, bar1 := bar1 } output flags cycle
          currentState.maskDirective hasSingleLineMask with
      | none =>
          rw [lowered] at executed
          simp at executed
      | some write =>
          rw [lowered] at executed
          have tailExecuted :
              executeParsedFloatReluAtPE.runCycles.writeDestinations currentState
                hasSingleLineMask coordinates cycle flags output rest write.files
                (match write.barUpdate with
                  | some (false, value) => value
                  | _ => bar0)
                (match write.barUpdate with
                  | some (true, value) => value
                  | _ => bar1) = some (nextFiles, nextBar0, nextBar1) := executed
          obtain ⟨headWrites, head⟩ := writeParsedMslMsrDestination?_commit files destination
            { coordinates with cycle := cycle, bar0 := bar0, bar1 := bar1 } output flags cycle
            currentState.maskDirective hasSingleLineMask write lowered
          obtain ⟨tailWrites, tail⟩ := ih write.files _ _ nextFiles _ _ tailExecuted
          exact ⟨headWrites ++ tailWrites, by
            rw [tail, head, commitParsedMaskedWrites_append]⟩

/-- **The float-relu cycle loop is a commit.** -/
theorem executeParsedFloatReluAtPE_runCycles_commit
    (readState currentState : State) (expression : ParsedExpr) (pe : PEId)
    (hasSingleLineMask : Bool) (coordinates sourceContext : ParsedIntegerContext) :
    ∀ (cycles : List (Fin 4)) (files : IntegerRegisterFiles) (bar0 bar1 : BitVec 12)
      (outputs : Fin 4 → IntegerALU.Bus) (nextFiles : IntegerRegisterFiles)
      (nextBar0 nextBar1 : BitVec 12) (nextOutputs : Fin 4 → IntegerALU.Bus),
      executeParsedFloatReluAtPE.runCycles readState currentState expression pe
        hasSingleLineMask coordinates sourceContext cycles files bar0 bar1 outputs =
        .ok (nextFiles, nextBar0, nextBar1, nextOutputs) →
      ∃ writes, nextFiles = commitParsedMaskedWrites files writes := by
  intro cycles
  induction cycles with
  | nil =>
      intro files bar0 bar1 outputs nextFiles nextBar0 nextBar1 nextOutputs executed
      rw [executeParsedFloatReluAtPE.runCycles] at executed
      obtain ⟨rfl, rfl, rfl, rfl⟩ := StepResult.ok.inj executed
      exact ⟨[], rfl⟩
  | cons cycle rest ih =>
      intro files bar0 bar1 outputs nextFiles nextBar0 nextBar1 nextOutputs executed
      rw [executeParsedFloatReluAtPE.runCycles] at executed
      dsimp only at executed
      cases lower : lowerParsedFloatRelu? expression { sourceContext with cycle := cycle } with
      | none =>
          rw [lower] at executed
          dsimp only at executed
          simp at executed
      | some accesses =>
          rw [lower] at executed
          dsimp only at executed
          obtain ⟨precision, name, unsigned, sourceAInput, sourceBOption, destinations⟩ :=
            accesses
          cases readA : ParsedIntegerInput.readWithForwarding (readState.peRegisters pe)
              (stateForwardingSlots readState pe) cycle sourceAInput with
          | failure =>
              rw [readA] at executed
              dsimp only at executed
              simp at executed
          | unknown =>
              rw [readA] at executed
              dsimp only at executed
              simp at executed
          | ok sourceA =>
              rw [readA] at executed
              dsimp only at executed
              cases sourceB? : sourceBOption with
              | none =>
                  rw [sourceB?] at executed
                  dsimp only at executed
                  cases flush : resolveFlushSelection? expression.flush files.maskRegisters cycle with
                  | none =>
                      rw [flush] at executed
                      dsimp only at executed
                      simp at executed
                  | some flushSelection =>
                      rw [flush] at executed
                      dsimp only at executed
                      split at executed
                      · simp at executed
                      · rename_i middleFiles middleBar0 middleBar1 wrote
                        obtain ⟨headWrites, head⟩ :=
                          executeParsedFloatReluAtPE_writeDestinations_commit currentState
                            hasSingleLineMask coordinates cycle _ _ destinations files bar0 bar1
                            middleFiles middleBar0 middleBar1 wrote
                        obtain ⟨tailWrites, tail⟩ := ih middleFiles middleBar0 middleBar1 _
                          nextFiles nextBar0 nextBar1 nextOutputs executed
                        exact ⟨headWrites ++ tailWrites, by
                          rw [tail, head, commitParsedMaskedWrites_append]⟩
              | some sourceBInput =>
                  rw [sourceB?] at executed
                  dsimp only at executed
                  cases readB : ParsedIntegerInput.readWithForwarding (readState.peRegisters pe)
                      (stateForwardingSlots readState pe) cycle sourceBInput with
                  | failure =>
                      rw [readB] at executed
                      dsimp only at executed
                      simp at executed
                  | unknown =>
                      rw [readB] at executed
                      dsimp only at executed
                      simp at executed
                  | ok sourceB =>
                      rw [readB] at executed
                      dsimp only at executed
                      cases flush : resolveFlushSelection? expression.flush files.maskRegisters cycle with
                      | none =>
                          rw [flush] at executed
                          dsimp only at executed
                          simp at executed
                      | some flushSelection =>
                          rw [flush] at executed
                          dsimp only at executed
                          split at executed
                          · simp at executed
                          · rename_i middleFiles middleBar0 middleBar1 wrote
                            obtain ⟨headWrites, head⟩ :=
                              executeParsedFloatReluAtPE_writeDestinations_commit currentState
                                hasSingleLineMask coordinates cycle _ _ destinations files bar0 bar1
                                middleFiles middleBar0 middleBar1 wrote
                            obtain ⟨tailWrites, tail⟩ := ih middleFiles middleBar0 middleBar1 _
                              nextFiles nextBar0 nextBar1 nextOutputs executed
                            exact ⟨headWrites ++ tailWrites, by
                              rw [tail, head, commitParsedMaskedWrites_append]⟩

/-- **The float-relu per-PE step commits at the visited PE.** -/
theorem executeParsedFloatReluAtPE_pe_commit
    (readState currentState next : State) (expression : ParsedExpr) (pe : PEId)
    (noForward hasSingleLineMask : Bool)
    (executed : executeParsedFloatReluAtPE readState currentState expression pe noForward
      hasSingleLineMask = .ok next) :
    ∃ writes, next.peRegisters pe =
      commitParsedMaskedWrites (currentState.peRegisters pe) writes := by
  rw [executeParsedFloatReluAtPE.eq_1] at executed
  dsimp only at executed
  split at executed
  · simp at executed
  · simp at executed
  · rename_i registers bar0 bar1 outputs ran
    rw [Id.run_pure] at executed
    simp only [StepResult.ok.injEq] at executed
    obtain ⟨writes, committed⟩ :=
      executeParsedFloatReluAtPE_runCycles_commit readState currentState expression pe
        hasSingleLineMask _ _ [0, 1, 2, 3] (currentState.peRegisters pe) _ _ _ registers bar0 bar1
        outputs ran
    refine ⟨writes, ?_⟩
    subst executed
    simpa using committed

/-- **The float-relu per-PE step leaves every other PE untouched.** -/
theorem executeParsedFloatReluAtPE_peRegisters_other
    (readState currentState next : State) (expression : ParsedExpr) (pe other : PEId)
    (different : other ≠ pe) (noForward hasSingleLineMask : Bool)
    (executed : executeParsedFloatReluAtPE readState currentState expression pe noForward
      hasSingleLineMask = .ok next) :
    next.peRegisters other = currentState.peRegisters other := by
  rw [executeParsedFloatReluAtPE.eq_1] at executed
  dsimp only at executed
  split at executed
  · simp at executed
  · simp at executed
  · rw [Id.run_pure] at executed
    simp only [StepResult.ok.injEq] at executed
    subst executed
    simp [different]

/-- **The float-relu walk commits at every PE it visits (and frames the others).** -/
theorem executeParsedFloatReluAtPEs_commit
    (readState : State) (expression : ParsedExpr) (noForward hasSingleLineMask : Bool) :
    ∀ (pes : List PEId) (state : State) (p : PEId) (next : State),
      executeParsedFloatReluAtPEs readState state expression pes noForward hasSingleLineMask =
        .ok next →
      ∃ writes, next.peRegisters p = commitParsedMaskedWrites (state.peRegisters p) writes := by
  intro pes
  induction pes with
  | nil =>
      intro state p next executed
      simp only [executeParsedFloatReluAtPEs, StepResult.ok.injEq] at executed
      subst executed
      exact ⟨[], rfl⟩
  | cons pe rest ih =>
      intro state p next executed
      simp only [executeParsedFloatReluAtPEs] at executed
      split at executed
      · simp at executed
      · simp at executed
      · rename_i middle headExecuted
        obtain ⟨tailWrites, tail⟩ := ih middle p next executed
        by_cases same : p = pe
        · rw [same] at tail ⊢
          obtain ⟨headWrites, headCommit⟩ :=
            executeParsedFloatReluAtPE_pe_commit readState state middle expression pe noForward
              hasSingleLineMask headExecuted
          exact ⟨headWrites ++ tailWrites, by
            rw [tail, headCommit, commitParsedMaskedWrites_append]⟩
        · have frame := executeParsedFloatReluAtPE_peRegisters_other readState state middle
            expression pe p same noForward hasSingleLineMask headExecuted
          exact ⟨tailWrites, by rw [tail, frame]⟩

/-- **The float-relu producer commits PE 0.** -/
theorem executeParsedFloatReluProducers_commit
    (readState currentState next : State) (expressions : List ParsedExpr)
    (noForward hasSingleLineMask : Bool)
    (executed : executeParsedFloatReluProducers readState currentState expressions noForward
      hasSingleLineMask = .ok next) :
    ∃ writes, next.peRegisters firstPE =
      commitParsedMaskedWrites (currentState.peRegisters firstPE) writes := by
  cases filtered : expressions.filter parsedExprIsFloatReluProducer with
  | nil =>
      rw [executeParsedFloatReluProducers, filtered] at executed
      simp only [StepResult.ok.injEq] at executed
      subst executed
      exact ⟨[], rfl⟩
  | cons expression rest =>
      cases rest with
      | nil =>
          rw [executeParsedFloatReluProducers, filtered] at executed
          exact executeParsedFloatReluAtPEs_commit readState expression noForward
            hasSingleLineMask (List.finRange 4096) currentState firstPE next executed
      | cons second remaining =>
          rw [executeParsedFloatReluProducers, filtered] at executed
          simp at executed

/-- **`FirstPEFloatReluStageCommit`.** -/
theorem firstPEFloatReluStageCommit : FirstPEFloatReluStageCommit :=
  fun readState currentState next expressions noForward hasSingleLineMask executed =>
    executeParsedFloatReluProducers_commit readState currentState next expressions noForward
      hasSingleLineMask executed

/-- **The L1BM-to-PE destination writer is a one-element commit.** -/
theorem writeParsedL1ToPEDestination?_commit
    (files : IntegerRegisterFiles) (maskRegisters : Masks.RegisterFile)
    (destination : ParsedOperand) (context : ParsedIntegerContext)
    (output : IntegerALU.Bus) (cycle : Fin 4) (directive : ParsedMaskDirective)
    (hasSingleLineMask : Bool) :
    ∀ (nextFiles : IntegerRegisterFiles) (barUpdate : Option (Bool × BitVec 12)),
      writeParsedL1ToPEDestination? files maskRegisters destination context output cycle
        directive hasSingleLineMask = some (nextFiles, barUpdate) →
      ∃ writes, nextFiles = commitParsedMaskedWrites files writes := by
  intro nextFiles barUpdate lowered
  cases destination with
  | mem access negated extended rounded mask =>
      simp only [writeParsedL1ToPEDestination?] at lowered
      cases h : ParsedOperand.toDirectMemoryDestination?
          (ParsedOperand.mem access negated extended rounded mask) context.pe cycle
          context.bar0 context.bar1 context.tWord with
      | none => simp [h] at lowered
      | some found =>
          cases h2 : ParsedOperand.resolveMemoryWriteSelection?
              (ParsedOperand.mem access negated extended rounded mask) found.bank
              maskRegisters cycle directive hasSingleLineMask with
          | none => simp [h, h2] at lowered
          | some selection =>
              simp [h, h2] at lowered
              obtain ⟨rfl, rfl⟩ := lowered
              exact ⟨[⟨some found, none, PEMemory.unpackALUBus output, selection⟩], by
                simp [commitParsedMaskedWrites]⟩
  | bar lm1 width mask =>
      simp only [writeParsedL1ToPEDestination?] at lowered
      cases h : ParsedOperand.resolveMemoryWriteSelection? (ParsedOperand.bar lm1 width mask)
          (if lm1 = true then PEMemory.Bank.lm1 else PEMemory.Bank.lm0) maskRegisters
          cycle directive hasSingleLineMask with
      | none => simp [h] at lowered
      | some selection =>
          simp [h] at lowered
          obtain ⟨rfl, rfl⟩ := lowered
          exact ⟨[], by simp [commitParsedMaskedWrites]⟩
  | nowrite =>
      simp only [writeParsedL1ToPEDestination?] at lowered
      obtain ⟨rfl, rfl⟩ := Option.some.inj lowered
      exact ⟨[], by simp [commitParsedMaskedWrites]⟩
  | omr entry mask => simp [writeParsedL1ToPEDestination?] at lowered
  | forward kind neg ext rnd => simp [writeParsedL1ToPEDestination?] at lowered
  | fixed value => simp [writeParsedL1ToPEDestination?] at lowered
  | matrix side width row => simp [writeParsedL1ToPEDestination?] at lowered
  | l1bm width address => simp [writeParsedL1ToPEDestination?] at lowered
  | l2bm address l2b => simp [writeParsedL1ToPEDestination?] at lowered
  | dar value => simp [writeParsedL1ToPEDestination?] at lowered

/-- **The L1BM-to-PE destination loop, `none` case.** -/
theorem executeParsedL1ToPE_writeDestinations_cons_none
    (currentState : State) (hasSingleLineMask : Bool) (maskRegisters : Masks.RegisterFile)
    (cycle : Fin 4) (context : ParsedIntegerContext) (output : IntegerALU.Bus)
    (destination : ParsedOperand) (rest : List ParsedOperand)
    (files : IntegerRegisterFiles) (bar0 bar1 : BitVec 12)
    (lowered : writeParsedL1ToPEDestination? files maskRegisters destination
      { context with bar0 := bar0, bar1 := bar1 } output cycle currentState.maskDirective
      hasSingleLineMask = none) :
    executeParsedL1ToPEAtPEs.writeCycles.writeDestinations currentState hasSingleLineMask
        maskRegisters cycle context output (destination :: rest) files bar0 bar1 = none := by
  rw [executeParsedL1ToPEAtPEs.writeCycles.writeDestinations]
  simp only [lowered]
  rfl

/-- **The L1BM-to-PE destination loop, successful write without a BAR update.** -/
theorem executeParsedL1ToPE_writeDestinations_cons_some_none
    (currentState : State) (hasSingleLineMask : Bool) (maskRegisters : Masks.RegisterFile)
    (cycle : Fin 4) (context : ParsedIntegerContext) (output : IntegerALU.Bus)
    (destination : ParsedOperand) (rest : List ParsedOperand)
    (files : IntegerRegisterFiles) (bar0 bar1 : BitVec 12)
    (nextFiles : IntegerRegisterFiles)
    (lowered : writeParsedL1ToPEDestination? files maskRegisters destination
      { context with bar0 := bar0, bar1 := bar1 } output cycle currentState.maskDirective
      hasSingleLineMask = some (nextFiles, none)) :
    executeParsedL1ToPEAtPEs.writeCycles.writeDestinations currentState hasSingleLineMask
        maskRegisters cycle context output (destination :: rest) files bar0 bar1 =
      executeParsedL1ToPEAtPEs.writeCycles.writeDestinations currentState hasSingleLineMask
        maskRegisters cycle context output rest nextFiles bar0 bar1 := by
  rw [executeParsedL1ToPEAtPEs.writeCycles.writeDestinations]
  simp only [lowered]
  rfl

/-- **The L1BM-to-PE destination loop, successful write updating BAR0.** -/
theorem executeParsedL1ToPE_writeDestinations_cons_some_false
    (currentState : State) (hasSingleLineMask : Bool) (maskRegisters : Masks.RegisterFile)
    (cycle : Fin 4) (context : ParsedIntegerContext) (output : IntegerALU.Bus)
    (destination : ParsedOperand) (rest : List ParsedOperand)
    (files : IntegerRegisterFiles) (bar0 bar1 : BitVec 12)
    (nextFiles : IntegerRegisterFiles) (value : BitVec 12)
    (lowered : writeParsedL1ToPEDestination? files maskRegisters destination
      { context with bar0 := bar0, bar1 := bar1 } output cycle currentState.maskDirective
      hasSingleLineMask = some (nextFiles, some (false, value))) :
    executeParsedL1ToPEAtPEs.writeCycles.writeDestinations currentState hasSingleLineMask
        maskRegisters cycle context output (destination :: rest) files bar0 bar1 =
      executeParsedL1ToPEAtPEs.writeCycles.writeDestinations currentState hasSingleLineMask
        maskRegisters cycle context output rest nextFiles value bar1 := by
  rw [executeParsedL1ToPEAtPEs.writeCycles.writeDestinations]
  simp only [lowered]
  rfl

/-- **The L1BM-to-PE destination loop, successful write updating BAR1.** -/
theorem executeParsedL1ToPE_writeDestinations_cons_some_true
    (currentState : State) (hasSingleLineMask : Bool) (maskRegisters : Masks.RegisterFile)
    (cycle : Fin 4) (context : ParsedIntegerContext) (output : IntegerALU.Bus)
    (destination : ParsedOperand) (rest : List ParsedOperand)
    (files : IntegerRegisterFiles) (bar0 bar1 : BitVec 12)
    (nextFiles : IntegerRegisterFiles) (value : BitVec 12)
    (lowered : writeParsedL1ToPEDestination? files maskRegisters destination
      { context with bar0 := bar0, bar1 := bar1 } output cycle currentState.maskDirective
      hasSingleLineMask = some (nextFiles, some (true, value))) :
    executeParsedL1ToPEAtPEs.writeCycles.writeDestinations currentState hasSingleLineMask
        maskRegisters cycle context output (destination :: rest) files bar0 bar1 =
      executeParsedL1ToPEAtPEs.writeCycles.writeDestinations currentState hasSingleLineMask
        maskRegisters cycle context output rest nextFiles bar0 value := by
  rw [executeParsedL1ToPEAtPEs.writeCycles.writeDestinations]
  simp only [lowered]
  rfl

/-- **The L1BM-to-PE destination loop is a commit.** -/
theorem executeParsedL1ToPE_writeDestinations_commit
    (currentState : State) (hasSingleLineMask : Bool) (maskRegisters : Masks.RegisterFile)
    (cycle : Fin 4) (context : ParsedIntegerContext) (output : IntegerALU.Bus) :
    ∀ (destinations : List ParsedOperand) (files : IntegerRegisterFiles) (bar0 bar1 : BitVec 12)
      (nextFiles : IntegerRegisterFiles) (nextBar0 nextBar1 : BitVec 12),
      executeParsedL1ToPEAtPEs.writeCycles.writeDestinations currentState hasSingleLineMask
        maskRegisters cycle context output destinations files bar0 bar1 =
        some (nextFiles, nextBar0, nextBar1) →
      ∃ writes, nextFiles = commitParsedMaskedWrites files writes := by
  intro destinations
  induction destinations with
  | nil =>
      intro files bar0 bar1 nextFiles nextBar0 nextBar1 executed
      rw [executeParsedL1ToPEAtPEs.writeCycles.writeDestinations] at executed
      obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj executed
      exact ⟨[], rfl⟩
  | cons destination rest ih =>
      intro files bar0 bar1 nextFiles nextBar0 nextBar1 executed
      cases lowered : writeParsedL1ToPEDestination? files maskRegisters destination
          { context with bar0 := bar0, bar1 := bar1 } output cycle currentState.maskDirective
          hasSingleLineMask with
      | none =>
          rw [executeParsedL1ToPE_writeDestinations_cons_none currentState hasSingleLineMask
            maskRegisters cycle context output destination rest files bar0 bar1 lowered] at executed
          simp at executed
      | some pair =>
          obtain ⟨writeFiles, barUpdate⟩ := pair
          cases barUpdate with
          | none =>
              rw [executeParsedL1ToPE_writeDestinations_cons_some_none currentState
                hasSingleLineMask maskRegisters cycle context output destination rest files bar0
                bar1 writeFiles lowered] at executed
              obtain ⟨headWrites, head⟩ := writeParsedL1ToPEDestination?_commit files
                maskRegisters destination { context with bar0 := bar0, bar1 := bar1 } output
                cycle currentState.maskDirective hasSingleLineMask writeFiles none lowered
              obtain ⟨tailWrites, tail⟩ := ih writeFiles bar0 bar1 nextFiles nextBar0 nextBar1
                executed
              exact ⟨headWrites ++ tailWrites, by
                rw [tail, head, commitParsedMaskedWrites_append]⟩
          | some update =>
              obtain ⟨lm1, value⟩ := update
              cases lm1 with
              | false =>
                  rw [executeParsedL1ToPE_writeDestinations_cons_some_false currentState
                    hasSingleLineMask maskRegisters cycle context output destination rest files
                    bar0 bar1 writeFiles value lowered] at executed
                  obtain ⟨headWrites, head⟩ := writeParsedL1ToPEDestination?_commit files
                    maskRegisters destination { context with bar0 := bar0, bar1 := bar1 } output
                    cycle currentState.maskDirective hasSingleLineMask writeFiles
                    (some (false, value)) lowered
                  obtain ⟨tailWrites, tail⟩ := ih writeFiles value bar1 nextFiles nextBar0
                    nextBar1 executed
                  exact ⟨headWrites ++ tailWrites, by
                    rw [tail, head, commitParsedMaskedWrites_append]⟩
              | true =>
                  rw [executeParsedL1ToPE_writeDestinations_cons_some_true currentState
                    hasSingleLineMask maskRegisters cycle context output destination rest files
                    bar0 bar1 writeFiles value lowered] at executed
                  obtain ⟨headWrites, head⟩ := writeParsedL1ToPEDestination?_commit files
                    maskRegisters destination { context with bar0 := bar0, bar1 := bar1 } output
                    cycle currentState.maskDirective hasSingleLineMask writeFiles
                    (some (true, value)) lowered
                  obtain ⟨tailWrites, tail⟩ := ih writeFiles bar0 value nextFiles nextBar0
                    nextBar1 executed
                  exact ⟨headWrites ++ tailWrites, by
                    rw [tail, head, commitParsedMaskedWrites_append]⟩

/-- **The L1BM-to-PE cycle loop is a commit.** -/
theorem executeParsedL1ToPE_writeCycles_commit
    (readState currentState : State) (expression : ParsedExpr) (access : ParsedL1ToPEAccess)
    (hasSingleLineMask : Bool) (pe : PEId) (coordinates readContext : ParsedIntegerContext)
    (maskRegisters : Masks.RegisterFile) :
    ∀ (cycles : List (Fin 4)) (files : IntegerRegisterFiles) (bar0 bar1 : BitVec 12)
      (nextFiles : IntegerRegisterFiles) (nextBar0 nextBar1 : BitVec 12),
      executeParsedL1ToPEAtPEs.writeCycles readState currentState expression access
        hasSingleLineMask pe coordinates readContext maskRegisters cycles files bar0 bar1 =
        .ok (nextFiles, nextBar0, nextBar1) →
      ∃ writes, nextFiles = commitParsedMaskedWrites files writes := by
  intro cycles
  induction cycles with
  | nil =>
      intro files bar0 bar1 nextFiles nextBar0 nextBar1 executed
      rw [executeParsedL1ToPEAtPEs.writeCycles] at executed
      obtain ⟨rfl, rfl, rfl⟩ := StepResult.ok.inj executed
      exact ⟨[], rfl⟩
  | cons cycle rest ih =>
      intro files bar0 bar1 nextFiles nextBar0 nextBar1 executed
      rw [executeParsedL1ToPEAtPEs.writeCycles] at executed
      dsimp only at executed
      cases flush : resolveFlushSelection? expression.flush maskRegisters cycle with
      | none =>
          rw [flush] at executed
          dsimp only at executed
          simp at executed
      | some flushSelection =>
          rw [flush] at executed
          dsimp only at executed
          split at executed
          · simp at executed
          · rename_i middleFiles middleBar0 middleBar1 wrote
            obtain ⟨headWrites, head⟩ :=
              executeParsedL1ToPE_writeDestinations_commit currentState hasSingleLineMask
                maskRegisters cycle _ _ access.destinations files bar0 bar1 middleFiles
                middleBar0 middleBar1 wrote
            obtain ⟨tailWrites, tail⟩ := ih middleFiles middleBar0 middleBar1 nextFiles
              nextBar0 nextBar1 executed
            exact ⟨headWrites ++ tailWrites, by
              rw [tail, head, commitParsedMaskedWrites_append]⟩

/-- **The L1BM-to-PE walk commits at every PE it visits (and frames the others).** -/
theorem executeParsedL1ToPEAtPEs_commit
    (readState : State) (expression : ParsedExpr) (access : ParsedL1ToPEAccess)
    (noForward hasSingleLineMask usePreIssueMask : Bool) :
    ∀ (pes : List PEId) (state : State) (p : PEId) (next : State),
      executeParsedL1ToPEAtPEs readState state expression access pes noForward
        hasSingleLineMask usePreIssueMask = .ok next →
      ∃ writes, next.peRegisters p = commitParsedMaskedWrites (state.peRegisters p) writes := by
  intro pes
  induction pes with
  | nil =>
      intro state p next executed
      simp only [executeParsedL1ToPEAtPEs.eq_1, StepResult.ok.injEq] at executed
      subst executed
      exact ⟨[], rfl⟩
  | cons pe rest ih =>
      intro state p next executed
      rw [executeParsedL1ToPEAtPEs.eq_2] at executed
      split at executed
      · simp at executed
      · simp only [] at executed
        split at executed
        · simp at executed
        · simp at executed
        · rename_i files bar0 bar1 ran
          obtain ⟨tailWrites, tail⟩ := ih _ p next executed
          by_cases same : p = pe
          · rw [same] at tail ⊢
            obtain ⟨headWrites, head⟩ :=
              executeParsedL1ToPE_writeCycles_commit readState state expression access
                hasSingleLineMask pe _ _ _ [0, 1, 2, 3] (state.peRegisters pe) _ _ files
                bar0 bar1 ran
            refine ⟨headWrites ++ tailWrites, ?_⟩
            rw [tail]
            dsimp only
            rw [head, commitParsedMaskedWrites_append]
            simp
          · refine ⟨tailWrites, ?_⟩
            rw [tail]
            simp [same]

/-- **The L1BM-to-PE producer commits PE 0.** -/
theorem executeParsedL1ToPEProducer_commit
    (readState currentState next : State) (expression : ParsedExpr)
    (noForward hasSingleLineMask usePreIssueMask : Bool)
    (executed : executeParsedL1ToPEProducer readState currentState expression noForward
      hasSingleLineMask usePreIssueMask = .ok next) :
    ∃ writes, next.peRegisters firstPE =
      commitParsedMaskedWrites (currentState.peRegisters firstPE) writes := by
  cases lowered : lowerParsedL1ToPE? expression with
  | none =>
      rw [executeParsedL1ToPEProducer, lowered] at executed
      simp at executed
  | some access =>
      rw [executeParsedL1ToPEProducer, lowered] at executed
      exact executeParsedL1ToPEAtPEs_commit readState expression access noForward
        hasSingleLineMask usePreIssueMask (List.finRange 4096) currentState firstPE next
        executed

/-- **The L1BM-to-PE producer filter commits PE 0.** -/
theorem executeParsedL1ToPEProducers_commit
    (readState currentState next : State) (expressions : List ParsedExpr)
    (noForward hasSingleLineMask usePreIssueMask : Bool)
    (executed : executeParsedL1ToPEProducers readState currentState expressions noForward
      hasSingleLineMask usePreIssueMask = .ok next) :
    ∃ writes, next.peRegisters firstPE =
      commitParsedMaskedWrites (currentState.peRegisters firstPE) writes := by
  cases filtered : expressions.filter parsedExprIsL1ToPEProducer with
  | nil =>
      rw [executeParsedL1ToPEProducers, filtered] at executed
      simp only [StepResult.ok.injEq] at executed
      subst executed
      exact ⟨[], rfl⟩
  | cons expression rest =>
      cases rest with
      | nil =>
          rw [executeParsedL1ToPEProducers, filtered] at executed
          exact executeParsedL1ToPEProducer_commit readState currentState next expression
            noForward hasSingleLineMask usePreIssueMask executed
      | cons second remaining =>
          rw [executeParsedL1ToPEProducers, filtered] at executed
          simp at executed

/-- **`FirstPEL1ToPEStageCommit`.** -/
theorem firstPEL1ToPEStageCommit : FirstPEL1ToPEStageCommit :=
  fun readState currentState next expressions noForward hasSingleLineMask usePreIssueMask
    executed =>
    executeParsedL1ToPEProducers_commit readState currentState next expressions noForward
      hasSingleLineMask usePreIssueMask executed

/-- **`FirstPEIntegerFloatStageCommit`.** -/
theorem firstPEIntegerFloatStageCommit : FirstPEIntegerFloatStageCommit :=
  fun expressions state next pe executed =>
    executeIntegerProducerLineAtPECore_peRegisters_commit_float expressions state next pe
      executed

theorem executeParsedBlockFloatAtMAB_apply_commit
    (currentState : State) (hasSingleLineMask : Bool) (cycle : Fin 4)
    (output : IntegerALU.Bus) (oldContext coords : ParsedIntegerContext) :
    ∀ (destinations : List ParsedOperand) (files : IntegerRegisterFiles) (bar0 bar1 : BitVec 12)
      (nextFiles : IntegerRegisterFiles) (nextBar0 nextBar1 : BitVec 12),
      executeParsedBlockFloatAtMAB.apply currentState hasSingleLineMask cycle output oldContext
        coords destinations files bar0 bar1 = .ok (nextFiles, nextBar0, nextBar1) →
      ∃ writes, nextFiles = commitParsedMaskedWrites files writes := by
  intro destinations
  induction destinations with
  | nil =>
      intro files bar0 bar1 nextFiles nextBar0 nextBar1 executed
      rw [executeParsedBlockFloatAtMAB.apply.eq_1] at executed
      obtain ⟨rfl, rfl, rfl⟩ := StepResult.ok.inj executed
      exact ⟨[], rfl⟩
  | cons destination rest ih =>
      intro files bar0 bar1 nextFiles nextBar0 nextBar1 executed
      rw [executeParsedBlockFloatAtMAB.apply.eq_2] at executed
      dsimp only at executed
      cases lowered : writeParsedMslMsrDestination? files destination
          { coords with cycle := cycle, bar0 := bar0, bar1 := bar1, tWord := oldContext.tWord }
          output 0 cycle currentState.maskDirective hasSingleLineMask with
      | none =>
          rw [lowered] at executed
          simp at executed
      | some write =>
          rw [lowered] at executed
          have tailExecuted :
              executeParsedBlockFloatAtMAB.apply currentState hasSingleLineMask cycle output
                oldContext coords rest write.files
                (match write.barUpdate with
                  | some (false, value) => value
                  | _ => bar0)
                (match write.barUpdate with
                  | some (true, value) => value
                  | _ => bar1) = .ok (nextFiles, nextBar0, nextBar1) := executed
          obtain ⟨headWrites, head⟩ := writeParsedMslMsrDestination?_commit files destination
            { coords with cycle := cycle, bar0 := bar0, bar1 := bar1, tWord := oldContext.tWord }
            output 0 cycle currentState.maskDirective hasSingleLineMask write lowered
          obtain ⟨tailWrites, tail⟩ := ih write.files _ _ nextFiles _ _ tailExecuted
          exact ⟨headWrites ++ tailWrites, by
            rw [tail, head, commitParsedMaskedWrites_append]⟩

theorem executeParsedBlockFloatAtMAB_writePEs_commit
    (expression : ParsedExpr)
    (writeDestinations : Fin 4 → Fin 4 → IntegerALU.Bus → IntegerRegisterFiles →
      BitVec 12 → BitVec 12 → StepResult (IntegerRegisterFiles × BitVec 12 × BitVec 12))
    (writeCommit : ∀ (pe : Fin 4) (cycle : Fin 4) (output : IntegerALU.Bus)
      (files : IntegerRegisterFiles) (bar0 bar1 : BitVec 12) (nextFiles : IntegerRegisterFiles)
      (nextBar0 nextBar1 : BitVec 12),
      writeDestinations pe cycle output files bar0 bar1 = .ok (nextFiles, nextBar0, nextBar1) →
      ∃ writes, nextFiles = commitParsedMaskedWrites files writes)
    (cycle : Fin 4) (buses : Fin 4 → IntegerALU.Bus) (target : Fin 4) :
    ∀ (pes : List (Fin 4)) (files : Fin 4 → IntegerRegisterFiles) (bar0 bar1 : Fin 4 → BitVec 12)
      (outputs : Fin 4 → Fin 4 → IntegerALU.Bus)
      (results : Fin 4 → IntegerRegisterFiles × BitVec 12 × BitVec 12 × (Fin 4 → IntegerALU.Bus)),
      executeParsedBlockFloatAtMAB.writePEs expression writeDestinations cycle buses pes files
        bar0 bar1 outputs = .ok results →
      ∃ writes, (results target).1 = commitParsedMaskedWrites (files target) writes := by
  intro pes
  induction pes with
  | nil =>
      intro files bar0 bar1 outputs results executed
      rw [executeParsedBlockFloatAtMAB.writePEs.eq_1] at executed
      obtain rfl := StepResult.ok.inj executed
      exact ⟨[], rfl⟩
  | cons pe rest ih =>
      intro files bar0 bar1 outputs results executed
      rw [executeParsedBlockFloatAtMAB.writePEs.eq_2] at executed
      dsimp only at executed
      cases flush : resolveFlushSelection? expression.flush (files pe).maskRegisters cycle with
      | none =>
          rw [flush] at executed
          dsimp only at executed
          simp at executed
      | some flushSelection =>
          rw [flush] at executed
          dsimp only at executed
          cases wrote : writeDestinations pe cycle
              (parsedOutputAfterFlush flushSelection (buses pe)) (files pe) (bar0 pe) (bar1 pe) with
          | failure =>
              rw [wrote] at executed
              dsimp only at executed
              simp at executed
          | unknown =>
              rw [wrote] at executed
              dsimp only at executed
              simp at executed
          | ok result =>
              obtain ⟨nextPEFiles, nextBar0, nextBar1⟩ := result
              rw [wrote] at executed
              dsimp only at executed
              obtain ⟨headWrites, head⟩ := writeCommit pe cycle
                (parsedOutputAfterFlush flushSelection (buses pe)) (files pe) (bar0 pe) (bar1 pe)
                nextPEFiles nextBar0 nextBar1 wrote
              have tailExecuted :
                  executeParsedBlockFloatAtMAB.writePEs expression writeDestinations cycle buses
                    rest
                    (fun other => if (other == pe) = true then nextPEFiles else files other)
                    (fun other => if (other == pe) = true then nextBar0 else bar0 other)
                    (fun other => if (other == pe) = true then nextBar1 else bar1 other)
                    (fun other index =>
                      if (other == pe && index == cycle) = true
                      then parsedOutputAfterFlush flushSelection (buses pe)
                      else outputs other index) = .ok results := executed
              obtain ⟨tailWrites, tail⟩ := ih _ _ _ _ _ tailExecuted
              by_cases same : target = pe
              · subst same
                refine ⟨headWrites ++ tailWrites, ?_⟩
                rw [tail]
                simp only [beq_self_eq_true, if_true]
                rw [head, commitParsedMaskedWrites_append]
              · refine ⟨tailWrites, ?_⟩
                rw [tail]
                have different : (target == pe) = false := by
                  simp [beq_iff_eq, same]
                simp [different]

theorem physicalPEId_inj (coordinate : MABCoordinate) {a b : Fin 4}
    (h : physicalPEId coordinate a = physicalPEId coordinate b) : a = b := by
  have := congrArg Fin.val h
  simp only [physicalPEId] at this
  have ha := a.isLt
  have hb := b.isLt
  omega

theorem physicalPEId_beq (coordinate : MABCoordinate) (a b : Fin 4) :
    (physicalPEId coordinate a == physicalPEId coordinate b) = (a == b) := by
  by_cases h : a = b
  · subst h
    simp
  · have h' : physicalPEId coordinate a ≠ physicalPEId coordinate b :=
      fun e => h (physicalPEId_inj coordinate e)
    rw [beq_false_of_ne h', beq_false_of_ne h]

theorem executeParsedBlockFloatAtMAB_foldl_peRegisters_frame (noForward : Bool) (coordinate : MABCoordinate)
    (results : Fin 4 → IntegerRegisterFiles × BitVec 12 × BitVec 12 × (Fin 4 → IntegerALU.Bus))
    (p : PEId) :
    ∀ (pes : List (Fin 4)) (state : State),
      (∀ pe ∈ pes, p ≠ physicalPEId coordinate pe) →
      ((pes.foldl (fun state pe =>
        let peId := physicalPEId coordinate pe
        let (files, bar0, bar1, outputs) := results pe
        let forwarding : Forwarding.Slots := fun unit cycle =>
          if noForward then state.forwarding peId unit cycle
          else if unit == .alu then .known (outputs cycle)
          else state.forwarding peId unit cycle
        let forwardingValid : Forwarding.Unit → Fin 4 → Bool := fun unit cycle =>
          if noForward then state.forwardingValid peId unit cycle
          else if unit == .alu then true
          else state.forwardingValid peId unit cycle
        { state with
          peRegisters := fun other => if other == peId then files else state.peRegisters other
          forwarding := fun other => if other == peId then forwarding else state.forwarding other
          forwardingValid := fun other => if other == peId then forwardingValid else state.forwardingValid other
          peContext := fun other => if other == peId then
            { state.peContext other with bar0 := bar0, bar1 := bar1 }
            else state.peContext other }) state)).peRegisters p = state.peRegisters p := by
  intro pes
  induction pes with
  | nil =>
      intro state _
      rfl
  | cons pe rest ih =>
      intro state notTouched
      rw [List.foldl_cons]
      rw [ih _ (fun pe' member => notTouched pe' (by simp [member]))]
      simp only []
      simp [beq_iff_eq, notTouched pe (by simp)]

theorem executeParsedBlockFloatAtMAB_foldl_peRegisters_target (noForward : Bool) (coordinate : MABCoordinate)
    (results : Fin 4 → IntegerRegisterFiles × BitVec 12 × BitVec 12 × (Fin 4 → IntegerALU.Bus))
    (target : Fin 4) :
    ∀ (pes : List (Fin 4)) (state : State), pes.Nodup → target ∈ pes →
      ((pes.foldl (fun state pe =>
        let peId := physicalPEId coordinate pe
        let (files, bar0, bar1, outputs) := results pe
        let forwarding : Forwarding.Slots := fun unit cycle =>
          if noForward then state.forwarding peId unit cycle
          else if unit == .alu then .known (outputs cycle)
          else state.forwarding peId unit cycle
        let forwardingValid : Forwarding.Unit → Fin 4 → Bool := fun unit cycle =>
          if noForward then state.forwardingValid peId unit cycle
          else if unit == .alu then true
          else state.forwardingValid peId unit cycle
        { state with
          peRegisters := fun other => if other == peId then files else state.peRegisters other
          forwarding := fun other => if other == peId then forwarding else state.forwarding other
          forwardingValid := fun other => if other == peId then forwardingValid else state.forwardingValid other
          peContext := fun other => if other == peId then
            { state.peContext other with bar0 := bar0, bar1 := bar1 }
            else state.peContext other }) state)).peRegisters (physicalPEId coordinate target) =
        (results target).1 := by
  intro pes
  induction pes with
  | nil =>
      intro state _ member
      simp at member
  | cons pe rest ih =>
      intro state nodup member
      obtain ⟨headNotMem, restNodup⟩ := List.nodup_cons.mp nodup
      rw [List.foldl_cons]
      by_cases same : target = pe
      · subst same
        rw [executeParsedBlockFloatAtMAB_foldl_peRegisters_frame noForward coordinate results
          (physicalPEId coordinate target) rest _
          (fun pe' member hpe' => headNotMem ((physicalPEId_inj coordinate hpe').symm ▸ member))]
        simp only []
        simp
      · have memberRest : target ∈ rest := by
          rcases List.mem_cons.mp member with h | h
          · exact absurd h same
          · exact h
        exact ih _ restNodup memberRest

theorem executeParsedBlockFloatAtMAB_runCycles_commit
    (accesses : ParsedBlockFloatAccesses)
    (readCycle : Fin 4 → StepResult (Fin 4 → IntegerALU.Bus))
    (writeCycle : Fin 4 → (Fin 4 → IntegerALU.Bus) → (Fin 4 → IntegerRegisterFiles) →
      (Fin 4 → BitVec 12) → (Fin 4 → BitVec 12) → (Fin 4 → Fin 4 → IntegerALU.Bus) →
      StepResult (Fin 4 → IntegerRegisterFiles × BitVec 12 × BitVec 12 × (Fin 4 → IntegerALU.Bus)))
    (writeCommit : ∀ (cycle : Fin 4) (buses : Fin 4 → IntegerALU.Bus)
      (files : Fin 4 → IntegerRegisterFiles) (bar0 bar1 : Fin 4 → BitVec 12)
      (outputs : Fin 4 → Fin 4 → IntegerALU.Bus)
      (results : Fin 4 → IntegerRegisterFiles × BitVec 12 × BitVec 12 × (Fin 4 → IntegerALU.Bus)),
      writeCycle cycle buses files bar0 bar1 outputs = .ok results →
      ∀ target : Fin 4, ∃ writes, (results target).1 = commitParsedMaskedWrites (files target) writes)
    (target : Fin 4) :
    ∀ (cycles : List (Fin 4)) (files : Fin 4 → IntegerRegisterFiles) (bar0 bar1 : Fin 4 → BitVec 12)
      (outputs : Fin 4 → Fin 4 → IntegerALU.Bus)
      (results : Fin 4 → IntegerRegisterFiles × BitVec 12 × BitVec 12 × (Fin 4 → IntegerALU.Bus)),
      executeParsedBlockFloatAtMAB.runCycles accesses readCycle writeCycle cycles files bar0 bar1 outputs = .ok results →
      ∃ writes, (results target).1 = commitParsedMaskedWrites (files target) writes := by
  intro cycles
  induction cycles with
  | nil =>
      intro files bar0 bar1 outputs results executed
      rw [executeParsedBlockFloatAtMAB.runCycles.eq_1] at executed
      obtain rfl := StepResult.ok.inj executed
      exact ⟨[], rfl⟩
  | cons cycle rest ih =>
      intro files bar0 bar1 outputs results executed
      rw [executeParsedBlockFloatAtMAB.runCycles.eq_2] at executed
      dsimp only at executed
      split at executed
      · simp at executed
      · simp at executed
      · rename_i inputBuses ranRead
        split at executed
        · simp at executed
        · simp at executed
        · rename_i results' ranWrite
          obtain ⟨headWrites, head⟩ := writeCommit cycle
            (parsedBlockFloatMab accesses.precision accesses.keep accesses.extended inputBuses)
            files bar0 bar1 outputs results' ranWrite target
          obtain ⟨tailWrites, tail⟩ := ih (fun pe => (results' pe).1)
            (fun pe => (results' pe).2.1) (fun pe => (results' pe).2.2.1)
            (fun pe index => (results' pe).2.2.2 index) results executed
          exact ⟨headWrites ++ tailWrites, by
            rw [tail, head, commitParsedMaskedWrites_append]⟩

theorem executeParsedBlockFloat_writeCycle_commit
    (currentState : State) (hasSingleLineMask : Bool) (expression : ParsedExpr)
    (coordinate : MABCoordinate) (accesses : ParsedBlockFloatAccesses)
    (writeCycle : Fin 4 → (Fin 4 → IntegerALU.Bus) → (Fin 4 → IntegerRegisterFiles) →
      (Fin 4 → BitVec 12) → (Fin 4 → BitVec 12) → (Fin 4 → Fin 4 → IntegerALU.Bus) →
      StepResult (Fin 4 → IntegerRegisterFiles × BitVec 12 × BitVec 12 × (Fin 4 → IntegerALU.Bus)))
    (form : ∀ (cycle : Fin 4) (buses : Fin 4 → IntegerALU.Bus)
      (files : Fin 4 → IntegerRegisterFiles) (bar0 bar1 : Fin 4 → BitVec 12)
      (outputs : Fin 4 → Fin 4 → IntegerALU.Bus),
      writeCycle cycle buses files bar0 bar1 outputs =
        Id.run (executeParsedBlockFloatAtMAB.writePEs expression
          (fun pe cycle output files bar0 bar1 =>
            Id.run (executeParsedBlockFloatAtMAB.apply currentState hasSingleLineMask cycle output
              (currentState.peContext (physicalPEId coordinate pe))
              (ParsedIntegerContext.ofLinearIndex (physicalPEId coordinate pe))
              accesses.destinations files bar0 bar1))
          cycle buses (List.finRange 4) files bar0 bar1 outputs))
    (cycle : Fin 4) (buses : Fin 4 → IntegerALU.Bus)
    (files : Fin 4 → IntegerRegisterFiles) (bar0 bar1 : Fin 4 → BitVec 12)
    (outputs : Fin 4 → Fin 4 → IntegerALU.Bus)
    (results : Fin 4 → IntegerRegisterFiles × BitVec 12 × BitVec 12 × (Fin 4 → IntegerALU.Bus))
    (executed : writeCycle cycle buses files bar0 bar1 outputs = .ok results)
    (target : Fin 4) :
    ∃ writes, (results target).1 = commitParsedMaskedWrites (files target) writes := by
  rw [form cycle buses files bar0 bar1 outputs] at executed
  have executed' :
      executeParsedBlockFloatAtMAB.writePEs expression
        (fun pe cycle output files bar0 bar1 =>
          Id.run (executeParsedBlockFloatAtMAB.apply currentState hasSingleLineMask cycle output
            (currentState.peContext (physicalPEId coordinate pe))
            (ParsedIntegerContext.ofLinearIndex (physicalPEId coordinate pe))
            accesses.destinations files bar0 bar1))
        cycle buses (List.finRange 4) files bar0 bar1 outputs = .ok results := executed
  exact executeParsedBlockFloatAtMAB_writePEs_commit expression _ (fun pe cyc out fl b0 b1 nf nb0 nb1 hh =>
    executeParsedBlockFloatAtMAB_apply_commit currentState hasSingleLineMask cyc out
      (currentState.peContext (physicalPEId coordinate pe))
      (ParsedIntegerContext.ofLinearIndex (physicalPEId coordinate pe))
      accesses.destinations fl b0 b1 nf nb0 nb1 hh)
    cycle buses target (List.finRange 4) files bar0 bar1 outputs results executed'

theorem executeParsedBlockFloatAtMAB_pe_commit
    (readState currentState : State) (expression : ParsedExpr) (coordinate : MABCoordinate)
    (noForward hasSingleLineMask : Bool) (target : Fin 4) (next : State)
    (executed : executeParsedBlockFloatAtMAB readState currentState expression coordinate
      noForward hasSingleLineMask = .ok next) :
    ∃ writes, next.peRegisters (physicalPEId coordinate target) =
      commitParsedMaskedWrites (currentState.peRegisters (physicalPEId coordinate target)) writes := by
  rw [executeParsedBlockFloatAtMAB.eq_1] at executed
  cases lowered : lowerParsedBlockFloat? expression with
  | none =>
      rw [lowered] at executed
      simp at executed
  | some accesses =>
      rw [lowered] at executed
      dsimp only at executed
      split at executed
      · simp at executed
      · simp at executed
      · rename_i results ran
        rw [Id.run_pure] at executed
        simp only [StepResult.ok.injEq] at executed
        obtain ⟨writes, committed⟩ :=
          executeParsedBlockFloatAtMAB_runCycles_commit accesses _ _
            (fun cycle buses files bar0 bar1 outputs results h target =>
              executeParsedBlockFloat_writeCycle_commit currentState hasSingleLineMask
                expression coordinate accesses _ (fun _ _ _ _ _ _ => rfl) cycle buses files bar0
                bar1 outputs results h target)
            target [0, 1, 2, 3] _ _ _ _ results ran
        refine ⟨writes, ?_⟩
        subst executed
        rw [executeParsedBlockFloatAtMAB_foldl_peRegisters_target noForward coordinate results target (List.finRange 4)
          currentState (List.nodup_finRange 4) (List.mem_finRange target)]
        simpa using committed

theorem executeParsedBlockFloatAtMAB_peRegisters_frame
    (readState currentState : State) (expression : ParsedExpr) (coordinate : MABCoordinate)
    (noForward hasSingleLineMask : Bool) (p : PEId)
    (notTouched : ∀ pe : Fin 4, p ≠ physicalPEId coordinate pe) (next : State)
    (executed : executeParsedBlockFloatAtMAB readState currentState expression coordinate
      noForward hasSingleLineMask = .ok next) :
    next.peRegisters p = currentState.peRegisters p := by
  rw [executeParsedBlockFloatAtMAB.eq_1] at executed
  cases lowered : lowerParsedBlockFloat? expression with
  | none =>
      rw [lowered] at executed
      simp at executed
  | some accesses =>
      rw [lowered] at executed
      dsimp only at executed
      split at executed
      · simp at executed
      · simp at executed
      · rename_i results ran
        rw [Id.run_pure] at executed
        simp only [StepResult.ok.injEq] at executed
        subst executed
        rw [executeParsedBlockFloatAtMAB_foldl_peRegisters_frame noForward coordinate results p (List.finRange 4) currentState
          (fun pe _ => notTouched pe)]

theorem physicalPEId_firstPE_eq (coordinate : MABCoordinate) (pe : Fin 4)
    (h : physicalPEId coordinate pe = firstPE) :
    coordinate = ⟨0, 0, 0, 0⟩ := by
  have hv : (((coordinate.group.val * 2 + coordinate.l2b.val) * 8 + coordinate.l1b.val) * 16 +
      coordinate.mab.val) * 4 + pe.val = 0 := by
    have := congrArg Fin.val h
    simpa [physicalPEId, firstPE] using this
  have hg := coordinate.group.isLt
  have h2 := coordinate.l2b.isLt
  have h1 := coordinate.l1b.isLt
  have hm := coordinate.mab.isLt
  have hp := pe.isLt
  have hgroup : coordinate.group.val = 0 := by omega
  have hl2b : coordinate.l2b.val = 0 := by omega
  have hl1b : coordinate.l1b.val = 0 := by omega
  have hmab : coordinate.mab.val = 0 := by omega
  cases coordinate with
  | mk group l2b l1b mab =>
      cases group with
      | mk gv gp => cases l2b with
        | mk lv lp => cases l1b with
          | mk bv bp => cases mab with
            | mk mv mp => simp_all

theorem executeParsedBlockFloatAtMABs_commit
    (readState : State) (expression : ParsedExpr) (noForward hasSingleLineMask : Bool)
    (p : PEId) :
    ∀ (coordinates : List MABCoordinate) (state : State) (next : State),
      executeParsedBlockFloatAtMABs readState state expression coordinates noForward
        hasSingleLineMask = .ok next →
      (∀ (coordinate : MABCoordinate) (state' next' : State), coordinate ∈ coordinates →
        executeParsedBlockFloatAtMAB readState state' expression coordinate noForward
          hasSingleLineMask = .ok next' →
        ∃ writes, next'.peRegisters p = commitParsedMaskedWrites (state'.peRegisters p) writes) →
      ∃ writes, next.peRegisters p = commitParsedMaskedWrites (state.peRegisters p) writes := by
  intro coordinates
  induction coordinates with
  | nil =>
      intro state next executed _
      simp only [executeParsedBlockFloatAtMABs.eq_1, StepResult.ok.injEq] at executed
      subst executed
      exact ⟨[], rfl⟩
  | cons coordinate rest ih =>
      intro state next executed stepCommit
      rw [executeParsedBlockFloatAtMABs.eq_2] at executed
      split at executed
      · simp at executed
      · simp at executed
      · rename_i middle ran
        obtain ⟨headWrites, head⟩ := stepCommit coordinate state middle (by simp) ran
        obtain ⟨tailWrites, tail⟩ := ih middle next executed
          (fun coordinate' state' next' member ran' =>
            stepCommit coordinate' state' next' (List.mem_cons_of_mem _ member) ran')
        exact ⟨headWrites ++ tailWrites, by
          rw [tail, head, commitParsedMaskedWrites_append]⟩

theorem executeParsedBlockFloatProducer_commit
    (readState currentState next : State) (expressions : List ParsedExpr)
    (noForward hasSingleLineMask : Bool)
    (executed : executeParsedBlockFloatProducer readState currentState expressions noForward
      hasSingleLineMask = .ok next) :
    ∃ writes, next.peRegisters firstPE =
      commitParsedMaskedWrites (currentState.peRegisters firstPE) writes := by
  cases filtered : expressions.filter parsedExprIsBlockFloatProducer with
  | nil =>
      rw [executeParsedBlockFloatProducer, filtered] at executed
      simp only [StepResult.ok.injEq] at executed
      subst executed
      exact ⟨[], rfl⟩
  | cons expression rest =>
      cases rest with
      | nil =>
          rw [executeParsedBlockFloatProducer, filtered] at executed
          refine executeParsedBlockFloatAtMABs_commit readState expression noForward
            hasSingleLineMask firstPE allMABCoordinates currentState next executed ?_
          intro coordinate state' next' member ran
          by_cases zero : coordinate = ⟨0, 0, 0, 0⟩
          · subst zero
            obtain ⟨ws, committed⟩ := executeParsedBlockFloatAtMAB_pe_commit readState state'
              expression ⟨0, 0, 0, 0⟩ noForward hasSingleLineMask 0 next' ran
            exact ⟨ws, committed⟩
          · have frame := executeParsedBlockFloatAtMAB_peRegisters_frame readState state'
              expression coordinate noForward hasSingleLineMask firstPE
              (fun pe hpe => zero (physicalPEId_firstPE_eq coordinate pe hpe.symm)) next' ran
            exact ⟨[], frame⟩
      | cons second remaining =>
          rw [executeParsedBlockFloatProducer, filtered] at executed
          simp at executed

theorem firstPEBlockFloatStageCommit : FirstPEBlockFloatStageCommit :=
  fun readState currentState next expressions noForward hasSingleLineMask executed =>
    executeParsedBlockFloatProducer_commit readState currentState next expressions noForward
      hasSingleLineMask executed


end ProofsLean.MNCore
