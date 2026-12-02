import ProofsLean.FootprintReconciled

/-! # Frame and commit lemmas of the whole-machine executor

Problem-independent facts about `executeNormalizedLine` and its stages, collected
from the former per-problem developments so that the line-execution algebra
(`StageCommitSpecific`, `StageCommitWalk`, `LineExec`) and the
non-interference modules (`InputDependence` … `ALUReadSetBound`) depend only on
the semantic core.

* `firstPE` — PE `n0c0b0m0p0` (linear index 0), the first PE of the line walk;
  `finRange4096_split_firstPE` splits the walk at it.
* `valueMachine` — the sealed value model: a step is `executeNormalizedLine`,
  a non-`.ok` result is `none`, legality is unrestricted.  Programs are run
  with `ProofsLean.execute valueMachine`.
* per-stage **commit** lemmas: a successful run of the float-MAU stage at one
  PE is `commitParsedMaskedWrites` of a list of prepared writes
  (`executeParsedFloatMAUsAtPE_commit`,
  `executeIntegerProducerLineAtPECore_peRegisters_commit_float`);
* per-stage **frame** lemmas: MV, nop, shared-block (L1/L2/DAR), inert `.pe`
  rows and the PE walk leave the PE register files they do not target
  unchanged (`executeNormalizedLine_nop_peRegisters`,
  `executeNormalizedLine_mv_peRegisters`,
  `executeParsedSharedBlockProducerList_peRegisters`,
  `executeIntegerProducerInstructionLine_pe_peRegisters_of_inert`,
  `executeIntegerProducerLineAtPE_peRegisters_other`, …);
* destination lemmas of the prepared integer writes
  (`prepareParsedMaskedWriteWithForwarding_destination`, …) and the
  integer-stage preparation `integerStagePrep` with its congruence.

No `sorry`, no `admit`, no `native_decide`, no new axioms.
-/

namespace ProofsLean.MNCore

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

open Issue
open PEMemory

/-- The sealed whole-machine value model: a step is the value transition
`executeNormalizedLine`, a non-`.ok` transition is `none`, and legality is
unrestricted.  `Input` is irrelevant to `ProofsLean.execute`; problems state
their inputs through their own initial states. -/
noncomputable abbrev valueMachine : ProofsLean.Machine where
  Line := InstructionLine
  State := State
  Input := Unit
  step := fun line state =>
    match executeNormalizedLine line.toNormalizedLine state with
    | .ok next => some next
    | _ => none
  legal := fun _ => True
  lineCost := InstructionLine.cost
  positiveCost := InstructionLine.cost_positive

/-! ## The default mask directive and the walk frame -/

/-- The default simulator mask directive (`Machine::new`): no target banks,
entry zero. A program without mask directives keeps this value in the
whole-machine state. -/
def defaultMaskDirective : ParsedMaskDirective :=
  { widthWords := 0, targets := {}, entry := ⟨0, by decide⟩ }

/-- Walking over a PE list that does not contain `p` preserves `p`'s register
file. -/
theorem executeIntegerProducerLineAtPEs_peRegisters_not_mem
    (expressions : List ParsedExpr) (pes : List PEId) (state next : State)
    (executed : executeIntegerProducerLineAtPEs expressions pes state = .ok next)
    (frame : ∀ pe p (s n : State), executeIntegerProducerLineAtPE expressions s pe = .ok n →
      p ≠ pe → n.peRegisters p = s.peRegisters p)
    (p : PEId) (notMem : p ∉ pes) :
    next.peRegisters p = state.peRegisters p := by
  induction pes generalizing state with
  | nil =>
      simp [executeIntegerProducerLineAtPEs] at executed
      subst executed
      rfl
  | cons pe rest ih =>
      simp only [List.mem_cons, not_or] at notMem
      obtain ⟨different, restNotMem⟩ := notMem
      simp only [executeIntegerProducerLineAtPEs] at executed
      split at executed
      · cases executed
      · cases executed
      · rename_i middle headExecuted
        rw [ih middle executed restNotMem, frame pe p state middle headExecuted different]


/-! ## The first PE -/

/-- PE `n0c0b0m0p0` (linear index 0), the first PE the line walk visits. -/
def firstPE : PEId := ⟨0, by decide⟩


/-! ## `nop` and `mv` leave the PE register files unchanged -/

/-- A successful `.nop` step only advances the hazard clock. -/
theorem executeIntegerProducerInstructionLine_nop_peRegisters
    (count : {n : Nat // 0 < n}) (wait : Option (Fin 256)) (state next : State)
    (executed : executeIntegerProducerInstructionLine (.nop count wait) state = .ok next) :
    next.peRegisters = state.peRegisters := by
  by_cases accepted : checkParsedTopLine (.nop count.val wait) = true
  · cases wait with
    | none =>
        rw [executeIntegerProducerInstructionLine_nop count none state accepted rfl] at executed
        cases executed
        rfl
    | some tag =>
        by_cases completed : state.mvCompletedTags tag = true
        · rw [executeIntegerProducerInstructionLine_wait_completed count tag state accepted
            completed] at executed
          cases executed
          rfl
        · have pending : state.mvCompletedTags tag = false := by
            cases h : state.mvCompletedTags tag <;> simp_all
          rw [executeIntegerProducerInstructionLine_wait_pending_unknown count tag state
            accepted pending] at executed
          simp at executed
  · have rejected : checkParsedTopLine (.nop count.val wait) = false := by
      cases h : checkParsedTopLine (.nop count.val wait) <;> simp_all
    have failure : executeIntegerProducerInstructionLine (.nop count wait) state = .failure := by
      simp [executeIntegerProducerInstructionLine, InstructionLine.toParsed, rejected]
    rw [failure] at executed
    simp at executed

/-- A successful normalized `.nop` step only advances the hazard clock. -/
theorem executeNormalizedLine_nop_peRegisters (count : Nat) (wait : Option (Fin 256))
    (state next : State)
    (executed : executeNormalizedLine (.nop count wait) state = .ok next) :
    next.peRegisters = state.peRegisters := by
  cases count with
  | zero => simp [executeNormalizedLine, NormalizedLine.toInstruction?] at executed
  | succ count =>
      simp only [executeNormalizedLine, NormalizedLine.toInstruction?] at executed
      exact executeIntegerProducerInstructionLine_nop_peRegisters ⟨count + 1, Nat.succ_pos count⟩
        wait state next executed

/-- A successful MV transfer leaves every PE register file untouched. -/
theorem executeParsedMvMemory_peRegisters (state : State) (transfer : ParsedMv) (next : State)
    (executed : executeParsedMvMemory state transfer = .ok next) :
    next.peRegisters = state.peRegisters := by
  unfold executeParsedMvMemory at executed
  split at executed
  · cases executed
  · split at executed
    · cases executed
      rfl
    · cases executed
      rfl

/-- A successful `.mv` value transition leaves every PE register file untouched. -/
theorem executeIntegerProducerInstructionLine_mv_peRegisters
    (transfer : NormalizedMv) (state next : State)
    (executed : executeIntegerProducerInstructionLine (.mv transfer) state = .ok next) :
    next.peRegisters = state.peRegisters := by
  by_cases isNop : transfer.kind = .nop
  · rw [executeIntegerProducerInstructionLine_mvnop transfer state isNop rfl] at executed
    cases executed
    rfl
  · have accepted : checkParsedTopLine (InstructionLine.mv transfer).toParsed = true := rfl
    have hbeq : (transfer.kind == .nop) = false := by
      cases h : transfer.kind == .nop with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp h) isNop
    cases memoryResult : executeParsedMvMemory state transfer.toParsed with
    | failure =>
        have stepEq : executeIntegerProducerInstructionLine (.mv transfer) state = .failure := by
          simp [executeIntegerProducerInstructionLine, accepted, hbeq, memoryResult]
        rw [stepEq] at executed
        simp at executed
    | unknown =>
        exact (executeParsedMvMemory_never_unknown state transfer.toParsed memoryResult).elim
    | ok middle =>
        have stepEq : executeIntegerProducerInstructionLine (.mv transfer) state =
            .ok { middle with hazardClock := middle.hazardClock + 1 } :=
          executeIntegerProducerInstructionLine_mv_transfer_success transfer state middle rfl
            isNop memoryResult
        rw [stepEq] at executed
        cases executed
        exact executeParsedMvMemory_peRegisters state transfer.toParsed middle memoryResult

/-- A successful normalized `.mv` step only advances the hazard clock or the
block-memory bookkeeping. -/
theorem executeNormalizedLine_mv_peRegisters (transfer : NormalizedMv) (state next : State)
    (executed : executeNormalizedLine (.mv transfer) state = .ok next) :
    next.peRegisters = state.peRegisters := by
  simp only [executeNormalizedLine, NormalizedLine.toInstruction?] at executed
  exact executeIntegerProducerInstructionLine_mv_peRegisters transfer state next executed


/-! ## One commit step -/

/-- One commit step, matching the body of `commitParsedMaskedWrites`. -/
def parsedMaskedCommitStep (files : IntegerRegisterFiles)
    (write : PreparedParsedMaskedWrite) : IntegerRegisterFiles :=
  match write.maskUpdate with
  | some (entry, cycle, flags) =>
      { files with maskRegisters :=
          (ProofsLean.MNCore.Masks.writeRegister files.maskRegisters entry cycle
            flags write.selection.flags) }
  | none =>
      match write.destination with
      | some destination => writeDirectAccessMasked files destination write.data write.selection
      | none => files

theorem commitParsedMaskedWrites_singleton (files : IntegerRegisterFiles)
    (write : PreparedParsedMaskedWrite) :
    commitParsedMaskedWrites files [write] = parsedMaskedCommitStep files write := by
  unfold commitParsedMaskedWrites parsedMaskedCommitStep
  rfl

theorem commitParsedMaskedWrites_cons (files : IntegerRegisterFiles)
    (write : PreparedParsedMaskedWrite) (rest : List PreparedParsedMaskedWrite) :
    commitParsedMaskedWrites files (write :: rest) =
      commitParsedMaskedWrites (parsedMaskedCommitStep files write) rest := by
  rw [show write :: rest = [write] ++ rest from rfl, commitParsedMaskedWrites_append,
    commitParsedMaskedWrites_singleton]


/-! ## Per-PE frames of the integer stage -/

/-- A successful four-cycle integer stage returns the commit of the write list
it prepared on the pre-issue register file. -/
theorem parsedIntegerMatrixReadLineFourCycleStep_ok_commit
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (store : ParsedMatrixReadStore) (expressions : List ParsedExpr)
    (control : ParsedMaskExecutionControl) (reduced : Bool)
    (registers : IntegerRegisterFiles) (nextSlots : ProofsLean.MNCore.Forwarding.Slots)
    (barUpdates : List (Bool × BitVec 12))
    (executed : parsedIntegerMatrixReadLineFourCycleStep files slots store expressions control
      reduced = .ok (registers, nextSlots, barUpdates)) :
    ∃ writes, registers = commitParsedMaskedWrites files writes := by
  unfold parsedIntegerMatrixReadLineFourCycleStep at executed
  split at executed
  · simp at executed
  · simp at executed
  · rename_i writes preparedSlots preparedBars prepared
    simp only [StepResult.ok.injEq, Prod.mk.injEq] at executed
    exact ⟨writes, executed.1.symm⟩

/-- A successful per-PE core step leaves every other PE's register file
untouched. -/
theorem executeIntegerProducerLineAtPECore_peRegisters_other
    (expressions : List ParsedExpr) (state next : State) (pe other : PEId)
    (different : other ≠ pe)
    (executed : executeIntegerProducerLineAtPECore expressions state pe = .ok next) :
    next.peRegisters other = state.peRegisters other := by
  rw [executeIntegerProducerLineAtPECore.eq_1] at executed
  split at executed
  · simp at executed
  · simp at executed
  · split at executed
    · simp at executed
    · simp at executed
    · simp only [updateSupportedPELineForwarding] at executed
      split at executed
      · simp at executed
      · simp at executed
      · simp only [StepResult.ok.injEq] at executed
        subst executed
        simp [different]

/-- A successful per-PE step leaves every other PE's register file untouched. -/
theorem executeIntegerProducerLineAtPE_peRegisters_other
    (expressions : List ParsedExpr) (state next : State) (pe other : PEId)
    (different : other ≠ pe)
    (executed : executeIntegerProducerLineAtPE expressions state pe = .ok next) :
    next.peRegisters other = state.peRegisters other := by
  unfold executeIntegerProducerLineAtPE at executed
  split at executed
  · simp at executed
  · exact executeIntegerProducerLineAtPECore_peRegisters_other expressions state next pe other
      different executed

/-- A plain integer-ALU row is never a float MAU producer. -/
theorem parsedExprIsPlainIntegerALU_notFloatMAU (expression : ParsedExpr)
    (plain : parsedExprIsPlainIntegerALU expression = true) :
    parsedExprIsSupportedFloatMAUProducer expression = false := by
  cases expression with
  | mk op sources destinations flush text =>
      cases op <;>
        simp_all [parsedExprIsPlainIntegerALU, parsedExprIsIntegerProducer,
          parsedExprIsUnsupportedRustAlu, parsedExprIsMslMsrProducer,
          parsedExprIsFloatReluProducer, parsedExprIsBlockFloatProducer,
          parsedExprIsSupportedFloatMAUProducer]


/-! ## The operator of the in-line integer access lowering -/

theorem toDirectMaskedIntegerAccessesInLine?_op
    (expression : ParsedExpr) (registers : ProofsLean.MNCore.Masks.RegisterFile)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (group : Fin 4) (l2b : Fin 2) (l1b : Fin 8) (mab : Fin 16)
    (pe cycle : Fin 4) (bar0 bar1 : BitVec 12) (tWord : BitVec 32)
    (accesses : ParsedMaskedIntegerAccesses)
    (lowered : ParsedExpr.toDirectMaskedIntegerAccessesInLine? expression registers directive
      hasSingleLineMask group l2b l1b mab pe cycle bar0 bar1 tWord = some accesses) :
    accesses.op = expression.op := by
  obtain ⟨op, sources, destinations, flush, text⟩ := expression
  cases op with
  | alu name precision unsigned arg =>
      cases precision with
      | none => simp [ParsedExpr.toDirectMaskedIntegerAccessesInLine?] at lowered
      | some parsedPrecision =>
          simp only [ParsedExpr.toDirectMaskedIntegerAccessesInLine?] at lowered
          repeat' split at lowered
          all_goals (try simp_all)
          all_goals rw [← lowered]
  | zero =>
      simp only [ParsedExpr.toDirectMaskedIntegerAccessesInLine?] at lowered
      repeat' split at lowered
      all_goals (try simp_all)
      all_goals rw [← lowered]
  | immediate value sparse =>
      simp only [ParsedExpr.toDirectMaskedIntegerAccessesInLine?] at lowered
      repeat' split at lowered
      all_goals (try simp_all)
      all_goals rw [← lowered]
  | mau precision matrix kind half round => simp [ParsedExpr.toDirectMaskedIntegerAccessesInLine?] at lowered
  | matrixWrite precision => simp [ParsedExpr.toDirectMaskedIntegerAccessesInLine?] at lowered
  | matrixRead precision => simp [ParsedExpr.toDirectMaskedIntegerAccessesInLine?] at lowered
  | wait tag => simp [ParsedExpr.toDirectMaskedIntegerAccessesInLine?] at lowered
  | noforward => simp [ParsedExpr.toDirectMaskedIntegerAccessesInLine?] at lowered
  | l1bm operation => simp [ParsedExpr.toDirectMaskedIntegerAccessesInLine?] at lowered
  | l2bm operation => simp [ParsedExpr.toDirectMaskedIntegerAccessesInLine?] at lowered


/-! ## Destinations of the prepared integer writes -/

/-- The static `(bank, width)` pair of a direct-memory *destination* operand
(`allowDestinationMask = true`).  The cycle is deliberately absent. -/
def ParsedOperand.directDestinationBankWidth? :
    ParsedOperand → Option (PEMemory.Bank × PEMemory.Width)
  | .mem access negated extended rounded _ =>
      if negated || extended || rounded then none
      else
        match issueBankToRegisterBank access.bank, parsedWidth? access.region.width with
        | some bank, some width =>
            if (access.region.tIndirect && bank != PEMemory.Bank.lm0) ||
                (access.region.madpe.isSome && bank != PEMemory.Bank.lm0 && bank != PEMemory.Bank.lm1) then none
            else some (bank, width)
        | _, _ => none
  | _ => none

/-- The `.immediate` constant branch. -/
theorem prepareParsedIntegerALUExprCycle_immediate
    (files : IntegerRegisterFiles) (oldSlots nextSlots : ProofsLean.MNCore.Forwarding.Slots)
    (expression : ParsedExpr) (control : ParsedMaskExecutionControl)
    (hasSingleLineMask noForward reduced : Bool) (cycle : Fin 4)
    (targets : List ParsedConstantDestination)
    (destinationWrites : List PreparedParsedMaskedWrite)
    (flushSelection : Option PEWordSelection)
    (slots : ProofsLean.MNCore.Forwarding.Slots)
    (payload : BitVec 32) (sparse : Bool)
    (isImmediate : expression.op = .immediate payload sparse)
    (lowered : ParsedExpr.toDirectMaskedConstantWrites? expression files.maskRegisters
      control.directive hasSingleLineMask control.context.group control.context.l2b
      control.context.l1b control.context.mab control.context.pe cycle
      control.context.bar0 control.context.bar1 control.context.tWord = some targets)
    (prepared : prepareParsedMaskedConstantWrites files cycle targets
      = .ok destinationWrites)
    (flushResolved : resolveFlushSelection? expression.flush files.maskRegisters cycle =
      some flushSelection)
    (updated : updateParsedIntegerALUForwardingCycle nextSlots cycle
      (.ok ⟨none, none,
        unpackALUBus (parsedOutputAfterFlush flushSelection
          (evaluateParsedExecutionRequest (.immediate payload sparse) ⟨0, 0⟩ ⟨0, 0⟩
            reduced).value),
        ⟨BitVec.allOnes 4, true⟩⟩) noForward = .ok slots) :
    prepareParsedIntegerALUExprCycle files oldSlots nextSlots expression control
        hasSingleLineMask noForward reduced cycle =
      .ok (destinationWrites ++
        [⟨none, none,
          unpackALUBus (parsedOutputAfterFlush flushSelection
            (evaluateParsedExecutionRequest (.immediate payload sparse) ⟨0, 0⟩ ⟨0, 0⟩
              reduced).value),
          ⟨BitVec.allOnes 4, true⟩⟩], slots) := by
  unfold prepareParsedIntegerALUExprCycle
  rw [isImmediate]
  dsimp only
  rw [lowered]
  dsimp only
  rw [prepared]
  dsimp only
  rw [immediate_has_execution_request]
  dsimp only
  rw [flushResolved]
  dsimp only
  rw [updated]
  try rfl

/-- Every forwarded prepared memory write keeps the access destination. -/
theorem prepareParsedMaskedWriteWithForwarding_destination
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (accesses : ParsedMaskedIntegerAccesses) (reduced : Bool)
    (write : PreparedParsedMaskedWrite)
    (prepared : prepareParsedMaskedWriteWithForwarding files slots cycle accesses reduced
      = .ok write) :
    write.destination = some accesses.destination := by
  unfold prepareParsedMaskedWriteWithForwarding at prepared
  cases hx : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX with
  | failure => simp only [hx] at prepared; simp at prepared
  | unknown => simp only [hx] at prepared; simp at prepared
  | ok x =>
      cases hy : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY with
      | failure => simp only [hx, hy] at prepared; simp at prepared
      | unknown => simp only [hx, hy] at prepared; simp at prepared
      | ok y =>
          cases he : evaluateParsedIntegerAlu accesses.op x y reduced with
          | failure => simp only [hx, hy, he] at prepared; simp at prepared
          | unknown => simp only [hx, hy, he] at prepared; simp at prepared
          | ok output =>
              simp only [hx, hy, he, StepResult.ok.injEq] at prepared
              subst prepared
              rfl

/-- The unforwarded prepared memory write keeps the access destination. -/
theorem prepareParsedMaskedWrite_destination
    (files : IntegerRegisterFiles) (accesses : ParsedMaskedIntegerAccesses) (reduced : Bool)
    (write : PreparedParsedMaskedWrite)
    (prepared : prepareParsedMaskedWrite files accesses reduced = .ok write) :
    write.destination = some accesses.destination := by
  unfold prepareParsedMaskedWrite at prepared
  cases hx : ParsedIntegerInput.read files accesses.sourceX with
  | failure => simp only [hx] at prepared; simp at prepared
  | unknown => simp only [hx] at prepared; simp at prepared
  | ok x =>
      cases hy : ParsedIntegerInput.read files accesses.sourceY with
      | failure => simp only [hx, hy] at prepared; simp at prepared
      | unknown => simp only [hx, hy] at prepared; simp at prepared
      | ok y =>
          cases he : evaluateParsedIntegerAlu accesses.op x y reduced with
          | failure => simp only [hx, hy, he] at prepared; simp at prepared
          | unknown => simp only [hx, hy, he] at prepared; simp at prepared
          | ok output =>
              simp only [hx, hy, he, StepResult.ok.injEq] at prepared
              subst prepared
              rfl

theorem prepareParsedIntegerMaskALUWriteWithForwarding_destination_none
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (accesses : ParsedIntegerMaskAccesses)
    (flushSelection : Option PEWordSelection) (reduced : Bool)
    (write : PreparedParsedMaskedWrite)
    (prepared : prepareParsedIntegerMaskALUWriteWithForwarding files slots cycle accesses
      flushSelection reduced = .ok write) :
    write.destination = none := by
  unfold prepareParsedIntegerMaskALUWriteWithForwarding at prepared
  cases hx : ParsedIntegerInput.readWithForwarding files slots cycle
      (.memory accesses.sourceX accesses.sourceXRounded) with
  | failure => simp only [hx] at prepared; simp at prepared
  | unknown => simp only [hx] at prepared; simp at prepared
  | ok x =>
      cases hy : ParsedIntegerInput.readWithForwarding files slots cycle
          (.memory accesses.sourceY accesses.sourceYRounded) with
      | failure => simp only [hx, hy] at prepared; simp at prepared
      | unknown => simp only [hx, hy] at prepared; simp at prepared
      | ok y =>
          cases he : evaluateParsedIntegerAlu accesses.op x y reduced with
          | failure => simp only [hx, hy, he] at prepared; simp at prepared
          | unknown => simp only [hx, hy, he] at prepared; simp at prepared
          | ok output =>
              simp only [hx, hy, he, StepResult.ok.injEq] at prepared
              subst prepared
              rfl

theorem prepareParsedIntegerMaskInputALUWriteWithForwarding_destination_none
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (accesses : ParsedIntegerMaskInputAccesses)
    (flushSelection : Option PEWordSelection) (reduced : Bool)
    (write : PreparedParsedMaskedWrite)
    (prepared : prepareParsedIntegerMaskInputALUWriteWithForwarding files slots cycle accesses
      flushSelection reduced = .ok write) :
    write.destination = none := by
  unfold prepareParsedIntegerMaskInputALUWriteWithForwarding at prepared
  cases hx : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX with
  | failure => simp only [hx] at prepared; simp at prepared
  | unknown => simp only [hx] at prepared; simp at prepared
  | ok x =>
      cases hy : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY with
      | failure => simp only [hx, hy] at prepared; simp at prepared
      | unknown => simp only [hx, hy] at prepared; simp at prepared
      | ok y =>
          cases he : evaluateParsedIntegerAlu accesses.op x y reduced with
          | failure => simp only [hx, hy, he] at prepared; simp at prepared
          | unknown => simp only [hx, hy, he] at prepared; simp at prepared
          | ok output =>
              simp only [hx, hy, he, StepResult.ok.injEq] at prepared
              subst prepared
              rfl

theorem prepareParsedIntegerNoWriteALUWithForwarding_destination_none
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (accesses : ParsedIntegerNoWriteAccesses) (reduced : Bool)
    (write : PreparedParsedMaskedWrite)
    (prepared : prepareParsedIntegerNoWriteALUWithForwarding files slots cycle accesses reduced
      = .ok write) :
    write.destination = none := by
  unfold prepareParsedIntegerNoWriteALUWithForwarding at prepared
  cases hx : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX with
  | failure => simp only [hx] at prepared; simp at prepared
  | unknown => simp only [hx] at prepared; simp at prepared
  | ok x =>
      cases hy : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY with
      | failure => simp only [hx, hy] at prepared; simp at prepared
      | unknown => simp only [hx, hy] at prepared; simp at prepared
      | ok y =>
          cases he : evaluateParsedIntegerAlu accesses.op x y reduced with
          | failure => simp only [hx, hy, he] at prepared; simp at prepared
          | unknown => simp only [hx, hy, he] at prepared; simp at prepared
          | ok output =>
              simp only [hx, hy, he, StepResult.ok.injEq] at prepared
              subst prepared
              rfl

theorem prepareParsedIntegerBarALUWithForwarding_destination_none
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (accesses : ParsedIntegerBarAccesses) (reduced : Bool)
    (write : PreparedParsedMaskedWrite)
    (prepared : prepareParsedIntegerBarALUWithForwarding files slots cycle accesses reduced
      = .ok write) :
    write.destination = none := by
  unfold prepareParsedIntegerBarALUWithForwarding at prepared
  cases hx : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX with
  | failure => simp only [hx] at prepared; simp at prepared
  | unknown => simp only [hx] at prepared; simp at prepared
  | ok x =>
      cases hy : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY with
      | failure => simp only [hx, hy] at prepared; simp at prepared
      | unknown => simp only [hx, hy] at prepared; simp at prepared
      | ok y =>
          cases he : evaluateParsedIntegerAlu accesses.op x y reduced with
          | failure => simp only [hx, hy, he] at prepared; simp at prepared
          | unknown => simp only [hx, hy, he] at prepared; simp at prepared
          | ok output =>
              simp only [hx, hy, he, StepResult.ok.injEq] at prepared
              subst prepared
              rfl

theorem prepareParsedIntegerMaskMemoryThenInputALUWritesWithForwarding_shape
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (accesses : ParsedIntegerMaskMemoryThenInputAccesses)
    (flushSelection : Option PEWordSelection) (reduced : Bool)
    (writes : List PreparedParsedMaskedWrite) (producerWrite : PreparedParsedMaskedWrite)
    (prepared : prepareParsedIntegerMaskMemoryThenInputALUWritesWithForwarding files slots
      cycle accesses flushSelection reduced = .ok (writes, producerWrite)) :
    ∃ (bus : WordBus) (flags : BitVec 4),
      writes = [⟨some accesses.memory, none, bus, accesses.memorySelection⟩] ∧
      producerWrite = ⟨none, some (accesses.destination, cycle, flags), bus,
        ⟨accesses.omrSelection, true⟩⟩ := by
  unfold prepareParsedIntegerMaskMemoryThenInputALUWritesWithForwarding at prepared
  cases hx : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX with
  | failure => simp only [hx] at prepared; simp at prepared
  | unknown => simp only [hx] at prepared; simp at prepared
  | ok x =>
      cases hy : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY with
      | failure => simp only [hx, hy] at prepared; simp at prepared
      | unknown => simp only [hx, hy] at prepared; simp at prepared
      | ok y =>
          cases he : evaluateParsedIntegerAlu accesses.op x y reduced with
          | failure => simp only [hx, hy, he] at prepared; simp at prepared
          | unknown => simp only [hx, hy, he] at prepared; simp at prepared
          | ok output =>
              simp only [hx, hy, he, StepResult.ok.injEq, Prod.mk.injEq] at prepared
              obtain ⟨writesEq, producerEq⟩ := prepared
              subst writesEq
              subst producerEq
              exact ⟨_, _, rfl, rfl⟩

theorem prepareParsedIntegerMaskInputThenMemoryALUWritesWithForwarding_shape
    (files : IntegerRegisterFiles) (slots : ProofsLean.MNCore.Forwarding.Slots)
    (cycle : Fin 4) (accesses : ParsedIntegerMaskInputThenMemoryAccesses)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (flushSelection : Option PEWordSelection) (reduced : Bool)
    (writes : List PreparedParsedMaskedWrite) (producerWrite : PreparedParsedMaskedWrite)
    (prepared : prepareParsedIntegerMaskInputThenMemoryALUWritesWithForwarding files slots
      cycle accesses directive hasSingleLineMask flushSelection reduced
      = .ok (writes, producerWrite)) :
    ∃ (bus : WordBus) (flags : BitVec 4) (memorySelection : PEWordSelection),
      writes = [⟨none, some (accesses.destination, cycle, flags), bus,
          ⟨accesses.omrSelection, true⟩⟩,
        ⟨some accesses.memory, none, bus, memorySelection⟩] ∧
      producerWrite = ⟨none, some (accesses.destination, cycle, flags), bus,
        ⟨accesses.omrSelection, true⟩⟩ := by
  unfold prepareParsedIntegerMaskInputThenMemoryALUWritesWithForwarding at prepared
  cases hx : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceX with
  | failure => simp only [hx] at prepared; simp at prepared
  | unknown => simp only [hx] at prepared; simp at prepared
  | ok x =>
      cases hy : ParsedIntegerInput.readWithForwarding files slots cycle accesses.sourceY with
      | failure => simp only [hx, hy] at prepared; simp at prepared
      | unknown => simp only [hx, hy] at prepared; simp at prepared
      | ok y =>
          cases he : evaluateParsedIntegerAlu accesses.op x y reduced with
          | failure => simp only [hx, hy, he] at prepared; simp at prepared
          | unknown => simp only [hx, hy, he] at prepared; simp at prepared
          | ok output =>
              cases hm : ParsedOperand.resolveMemoryWriteSelection? accesses.memoryOperand
                  accesses.memory.bank
                  (ProofsLean.MNCore.Masks.writeRegister files.maskRegisters
                    accesses.destination cycle
                    (BitVec.ofBoolListLE
                      [output.flags 0, output.flags 1, output.flags 2, output.flags 3])
                    accesses.omrSelection)
                  cycle directive hasSingleLineMask with
              | none => simp only [hx, hy, he, hm] at prepared; simp at prepared
              | some memorySelection =>
                  simp only [hx, hy, he, hm, StepResult.ok.injEq, Prod.mk.injEq] at prepared
                  obtain ⟨writesEq, producerEq⟩ := prepared
                  subst writesEq
                  subst producerEq
                  exact ⟨_, _, _, rfl, rfl⟩


/-! ## The integer-stage preparation and per-PE field frames -/

def integerStagePrep (state : State) (pe : PEId) (expressions : List ParsedExpr) :
    StepResult (List PreparedParsedMaskedWrite × Forwarding.Slots ×
      List (Bool × BitVec 12)) :=
  prepareParsedIntegerMatrixReadLineCycles (state.peRegisters pe)
    (stateForwardingSlots state pe)
    (state.matrixRegisters (ParsedIntegerContext.ofLinearIndex pe).group
      (ParsedIntegerContext.ofLinearIndex pe).l2b
      (ParsedIntegerContext.ofLinearIndex pe).l1b)
    (expressions.filter parsedExprIsIntegerMatrixReadStageInput)
    (parsedPEHazardControl state pe) false

theorem integerStagePrep_congr (expressions : List ParsedExpr) {s t : State} (p : PEId)
    (hregs : t.peRegisters p = s.peRegisters p)
    (hforwarding : t.forwarding p = s.forwarding p)
    (hvalid : t.forwardingValid p = s.forwardingValid p)
    (hmatrix : t.matrixRegisters = s.matrixRegisters)
    (hmask : t.maskDirective = s.maskDirective)
    (hcontext : t.peContext p = s.peContext p)
    (hclock : t.hazardClock = s.hazardClock) :
    integerStagePrep t p expressions = integerStagePrep s p expressions := by
  unfold integerStagePrep
  have hslots : stateForwardingSlots t p = stateForwardingSlots s p := by
    funext unit cycle
    simp [stateForwardingSlots, hforwarding, hvalid]
  have hcontrol : parsedPEHazardControl t p = parsedPEHazardControl s p := by
    simp only [parsedPEHazardControl]
    rw [hcontext, hmask, hclock]
  rw [hregs, hslots, hmatrix, hcontrol]

theorem executeIntegerProducerLineAtPECore_prepared
    (expressions : List ParsedExpr) (state next : State) (pe : PEId)
    (floatEmpty : expressions.filter parsedExprIsSupportedFloatMAUProducer = [])
    (executed : executeIntegerProducerLineAtPECore expressions state pe = .ok next) :
    ∃ writes slots bars,
      integerStagePrep state pe expressions = .ok (writes, slots, bars) ∧
      next.peRegisters pe = commitParsedMaskedWrites (state.peRegisters pe) writes := by
  rw [executeIntegerProducerLineAtPECore.eq_1] at executed
  dsimp only at executed
  split at executed
  · simp at executed
  · simp at executed
  · rename_i registers integerSlots barUpdates fourCycle
    rw [executeParsedFloatMAUsAtPE_noforward (floatEmpty := floatEmpty)] at executed
    dsimp only at executed
    simp only [updateSupportedPELineForwarding] at executed
    split at executed
    · simp at executed
    · simp at executed
    · simp only [StepResult.ok.injEq] at executed
      unfold parsedIntegerMatrixReadLineFourCycleStep at fourCycle
      split at fourCycle
      · simp at fourCycle
      · simp at fourCycle
      · rename_i writes preparedSlots preparedBars prepared
        simp only [StepResult.ok.injEq, Prod.mk.injEq] at fourCycle
        obtain ⟨rfl, rfl, rfl⟩ := fourCycle
        refine ⟨writes, preparedSlots, preparedBars, ?_, ?_⟩
        · exact prepared
        · subst executed
          simp

theorem executeIntegerProducerLineAtPECore_peFields_other
    (expressions : List ParsedExpr) (state next : State) (pe other : PEId)
    (different : other ≠ pe)
    (executed : executeIntegerProducerLineAtPECore expressions state pe = .ok next) :
    next.peRegisters other = state.peRegisters other ∧
      next.forwarding other = state.forwarding other ∧
      next.forwardingValid other = state.forwardingValid other ∧
      next.peContext other = state.peContext other := by
  rw [executeIntegerProducerLineAtPECore.eq_1] at executed
  split at executed
  · simp at executed
  · simp at executed
  · split at executed
    · simp at executed
    · simp at executed
    · simp only [updateSupportedPELineForwarding] at executed
      split at executed
      · simp at executed
      · simp at executed
      · simp only [StepResult.ok.injEq] at executed
        subst executed
        simp [different]

theorem executeIntegerProducerLineAtPE_peFields_other
    (expressions : List ParsedExpr) (state next : State) (pe other : PEId)
    (different : other ≠ pe)
    (executed : executeIntegerProducerLineAtPE expressions state pe = .ok next) :
    next.peRegisters other = state.peRegisters other ∧
      next.forwarding other = state.forwarding other ∧
      next.forwardingValid other = state.forwardingValid other ∧
      next.peContext other = state.peContext other := by
  unfold executeIntegerProducerLineAtPE at executed
  split at executed
  · simp at executed
  · exact executeIntegerProducerLineAtPECore_peFields_other expressions state next pe other
      different executed

theorem executeIntegerProducerLineAtPE_prepared
    (expressions : List ParsedExpr) (state next : State) (pe : PEId)
    (floatEmpty : expressions.filter parsedExprIsSupportedFloatMAUProducer = [])
    (executed : executeIntegerProducerLineAtPE expressions state pe = .ok next) :
    ∃ writes slots bars,
      integerStagePrep state pe expressions = .ok (writes, slots, bars) ∧
      next.peRegisters pe = commitParsedMaskedWrites (state.peRegisters pe) writes := by
  unfold executeIntegerProducerLineAtPE at executed
  split at executed
  · simp at executed
  · exact executeIntegerProducerLineAtPECore_prepared expressions state next pe floatEmpty executed

theorem executeIntegerProducerLineAtPEs_prepared
    (expressions : List ParsedExpr) (pes : List PEId) (state next : State)
    (floatEmpty : expressions.filter parsedExprIsSupportedFloatMAUProducer = [])
    (executed : executeIntegerProducerLineAtPEs expressions pes state = .ok next)
    (nodup : pes.Nodup) (p : PEId) (mem : p ∈ pes) :
    ∃ writes slots bars,
      integerStagePrep state p expressions = .ok (writes, slots, bars) ∧
      next.peRegisters p = commitParsedMaskedWrites (state.peRegisters p) writes := by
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
          obtain ⟨writes, slots, bars, prep, committed⟩ :=
            executeIntegerProducerLineAtPE_prepared expressions state middle pe floatEmpty headExecuted
          have tailFrame := executeIntegerProducerLineAtPEs_peRegisters_not_mem expressions rest
            middle next executed
            (fun pe other s n he different =>
              (executeIntegerProducerLineAtPE_peFields_other expressions s n pe other different he).1)
            pe peNotRest
          refine ⟨writes, slots, bars, prep, ?_⟩
          rw [tailFrame, committed]
        · have pMem : p ∈ rest := by
            rcases List.mem_cons.mp mem with h | h
            · exact False.elim (same h)
            · exact h
          obtain ⟨writes, slots, bars, prep, committed⟩ := ih middle executed restNodup pMem
          obtain ⟨hregs, hforwarding, hvalid, hcontext⟩ :=
            executeIntegerProducerLineAtPE_peFields_other expressions state middle pe p same headExecuted
          obtain ⟨_, _, _, _, _, _, _, _, _, _, hmatrix, hmask, hclock⟩ :=
            executeIntegerProducerLineAtPE_sameOther expressions state middle pe headExecuted
          have prepState : integerStagePrep state p expressions = .ok (writes, slots, bars) := by
            rw [← integerStagePrep_congr expressions p hregs hforwarding hvalid hmatrix.symm hmask.symm
              hcontext hclock.symm]
            exact prep
          exact ⟨writes, slots, bars, prepState, by rw [committed, hregs]⟩

theorem plain_peFilter_eq_self (expressions : List ParsedExpr)
    (plain : expressions.all parsedExprIsPlainIntegerALU = true) :
    expressions.filter (fun expression =>
      !parsedExprIsL2BMProducer expression && !parsedExprIsMslMsrProducer expression &&
        !parsedExprIsMatrixMAUProducer expression &&
        !parsedExprIsBlockFloatProducer expression &&
        !parsedExprIsFloatReluProducer expression) = expressions := by
  apply List.filter_eq_self.mpr
  intro expression member
  have facts := parsedExprIsPlainIntegerALU_facts expression (List.all_eq_true.mp plain expression member)
  obtain ⟨producer, unsupported, msl, relu, block, supported, waitTag, mmau, mwrite,
    l1tope, l2bm, nofwd, turn⟩ := facts
  simp [msl, relu, block, mmau, l2bm]

theorem plain_floatFilter_eq_nil (expressions : List ParsedExpr)
    (plain : expressions.all parsedExprIsPlainIntegerALU = true) :
    expressions.filter parsedExprIsSupportedFloatMAUProducer = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro expression member
  rw [parsedExprIsPlainIntegerALU_notFloatMAU expression
    (List.all_eq_true.mp plain expression member)]
  simp


/-! ## Shared-block (L1/L2/DAR) stages leave the PE register files unchanged -/

theorem executeL1MwriteBankList_peRegisters (readState : State)
    (access : ParsedL1MwriteAccess) (updateTurnaround : Bool) :
    ∀ (banks : List (Fin 64)) (state next : State),
      executeL1MwriteBankList readState access updateTurnaround banks state = .ok next →
      next.peRegisters = state.peRegisters := by
  intro banks
  induction banks with
  | nil =>
      intro state next executed
      simp only [executeL1MwriteBankList, StepResult.ok.injEq] at executed
      rw [executed]
  | cons bank rest ih =>
      intro state next executed
      simp only [executeL1MwriteBankList] at executed
      split at executed
      · simp at executed
      · simp at executed
      · rename_i memory turnaround step
        rw [ih _ _ executed]

theorem executeParsedL1MwriteAtAllBanks_peRegisters (readState currentState next : State)
    (expression : ParsedExpr) (updateTurnaround : Bool)
    (executed : executeParsedL1MwriteAtAllBanks readState currentState expression
      updateTurnaround = .ok next) :
    next.peRegisters = currentState.peRegisters := by
  unfold executeParsedL1MwriteAtAllBanks at executed
  split at executed
  · simp at executed
  · exact executeL1MwriteBankList_peRegisters readState _ updateTurnaround
      (List.finRange 64) currentState next executed

theorem executeL1GatherBankList_peRegisters (readState : State)
    (access : ParsedL1GatherAccess) (updateTurnaround : Bool) :
    ∀ (banks : List (Fin 64)) (state next : State),
      executeL1GatherBankList readState access updateTurnaround banks state = .ok next →
      next.peRegisters = state.peRegisters := by
  intro banks
  induction banks with
  | nil =>
      intro state next executed
      simp only [executeL1GatherBankList, StepResult.ok.injEq] at executed
      rw [executed]
  | cons bank rest ih =>
      intro state next executed
      simp only [executeL1GatherBankList] at executed
      split at executed
      · simp at executed
      · simp at executed
      · rename_i memory turnaround step
        rw [ih _ _ executed]

theorem executeParsedL1GatherAtAllBanks_peRegisters (readState currentState next : State)
    (expression : ParsedExpr) (updateTurnaround : Bool)
    (executed : executeParsedL1GatherAtAllBanks readState currentState expression
      updateTurnaround = .ok next) :
    next.peRegisters = currentState.peRegisters := by
  unfold executeParsedL1GatherAtAllBanks at executed
  split at executed
  · simp at executed
  · exact executeL1GatherBankList_peRegisters readState _ updateTurnaround
      (List.finRange 64) currentState next executed

theorem executeL1ReduceBankList_peRegisters (readState : State)
    (access : ParsedL1ReduceAccess) (updateTurnaround : Bool) :
    ∀ (banks : List (Fin 64)) (state next : State),
      executeL1ReduceBankList readState access updateTurnaround banks state = .ok next →
      next.peRegisters = state.peRegisters := by
  intro banks
  induction banks with
  | nil =>
      intro state next executed
      simp only [executeL1ReduceBankList, StepResult.ok.injEq] at executed
      rw [executed]
  | cons bank rest ih =>
      intro state next executed
      simp only [executeL1ReduceBankList] at executed
      split at executed
      · simp at executed
      · simp at executed
      · rename_i memory turnaround step
        rw [ih _ _ executed]

theorem executeParsedL1ReduceAtAllBanks_peRegisters (readState currentState next : State)
    (expression : ParsedExpr) (updateTurnaround : Bool)
    (executed : executeParsedL1ReduceAtAllBanks readState currentState expression
      updateTurnaround = .ok next) :
    next.peRegisters = currentState.peRegisters := by
  unfold executeParsedL1ReduceAtAllBanks at executed
  split at executed
  · simp at executed
  · exact executeL1ReduceBankList_peRegisters readState _ updateTurnaround
      (List.finRange 64) currentState next executed

theorem executeParsedL1PEToL1Expression_peRegisters (readState currentState next : State)
    (expression : ParsedExpr) (updateTurnaround : Bool)
    (executed : executeParsedL1PEToL1Expression readState currentState expression
      updateTurnaround = .ok next) :
    next.peRegisters = currentState.peRegisters := by
  cases operation : expression.op with
  | l1bm l1op =>
      cases l1op with
      | mwrite mab =>
          simp only [executeParsedL1PEToL1Expression, operation] at executed
          exact executeParsedL1MwriteAtAllBanks_peRegisters readState currentState next expression
            updateTurnaround executed
      | m4write mab =>
          simp only [executeParsedL1PEToL1Expression, operation] at executed
          exact executeParsedL1MwriteAtAllBanks_peRegisters readState currentState next expression
            updateTurnaround executed
      | gather mabDiff =>
          simp only [executeParsedL1PEToL1Expression, operation] at executed
          exact executeParsedL1GatherAtAllBanks_peRegisters readState currentState next expression
            updateTurnaround executed
      | reduce rrn round =>
          simp only [executeParsedL1PEToL1Expression, operation] at executed
          exact executeParsedL1ReduceAtAllBanks_peRegisters readState currentState next expression
            updateTurnaround executed
      | reduce4 rrn round =>
          simp only [executeParsedL1PEToL1Expression, operation] at executed
          exact executeParsedL1ReduceAtAllBanks_peRegisters readState currentState next expression
            updateTurnaround executed
      | pbcast =>
          simp only [executeParsedL1PEToL1Expression, operation] at executed
          simp only [StepResult.ok.injEq] at executed
          rw [executed]
      | mbcast =>
          simp only [executeParsedL1PEToL1Expression, operation] at executed
          simp only [StepResult.ok.injEq] at executed
          rw [executed]
      | m4bcast =>
          simp only [executeParsedL1PEToL1Expression, operation] at executed
          simp only [StepResult.ok.injEq] at executed
          rw [executed]
      | distrib mabdiff =>
          simp only [executeParsedL1PEToL1Expression, operation] at executed
          simp only [StepResult.ok.injEq] at executed
          rw [executed]
  | alu name precision unsigned arg =>
      simp only [executeParsedL1PEToL1Expression, operation] at executed
      simp only [StepResult.ok.injEq] at executed
      rw [executed]
  | immediate value unsigned =>
      simp only [executeParsedL1PEToL1Expression, operation] at executed
      simp only [StepResult.ok.injEq] at executed
      rw [executed]
  | zero =>
      simp only [executeParsedL1PEToL1Expression, operation] at executed
      simp only [StepResult.ok.injEq] at executed
      rw [executed]
  | mau precision matrix kind half round =>
      simp only [executeParsedL1PEToL1Expression, operation] at executed
      simp only [StepResult.ok.injEq] at executed
      rw [executed]
  | matrixWrite precision =>
      simp only [executeParsedL1PEToL1Expression, operation] at executed
      simp only [StepResult.ok.injEq] at executed
      rw [executed]
  | matrixRead precision =>
      simp only [executeParsedL1PEToL1Expression, operation] at executed
      simp only [StepResult.ok.injEq] at executed
      rw [executed]
  | wait tag =>
      simp only [executeParsedL1PEToL1Expression, operation] at executed
      simp only [StepResult.ok.injEq] at executed
      rw [executed]
  | noforward =>
      simp only [executeParsedL1PEToL1Expression, operation] at executed
      simp only [StepResult.ok.injEq] at executed
      rw [executed]
  | l2bm l2op =>
      simp only [executeParsedL1PEToL1Expression, operation] at executed
      simp only [StepResult.ok.injEq] at executed
      rw [executed]

theorem executeParsedDars_peRegisters (state next : State) (expression : ParsedExpr)
    (executed : executeParsedDars state expression = .ok next) :
    next.peRegisters = state.peRegisters := by
  unfold executeParsedDars at executed
  cases hs : parsedDarsSource? expression with
  | none => simp [hs] at executed
  | some value =>
      obtain ⟨a, b, c⟩ := value
      simp only [hs] at executed
      injection executed with hnext
      rw [← hnext]

theorem executeParsedDarw_peRegisters (state : State) :
    (executeParsedDarw state).peRegisters = state.peRegisters := rfl

theorem executeParsedL2BlockExpression_peRegisters (readState currentState next : State)
    (expression : ParsedExpr)
    (executed : executeParsedL2BlockExpression readState currentState expression = .ok next) :
    next.peRegisters = currentState.peRegisters := by
  cases operation : expression.op with
  | l1bm l1op => simp [executeParsedL2BlockExpression, operation] at executed
  | l2bm l2op =>
      cases l2op with
      | dars =>
          simp only [executeParsedL2BlockExpression, operation] at executed
          exact executeParsedDars_peRegisters currentState next expression executed
      | darw =>
          simp only [executeParsedL2BlockExpression, operation] at executed
          split at executed
          · simp only [StepResult.ok.injEq] at executed
            rw [← executed]
            exact executeParsedDarw_peRegisters currentState
          · simp at executed
      | bcast set =>
          simp only [executeParsedL2BlockExpression, operation] at executed
          split at executed
          · simp at executed
          · split at executed
            · simp at executed
            · simp only [StepResult.ok.injEq] at executed
              rw [← executed]
      | bcast2 set =>
          simp only [executeParsedL2BlockExpression, operation] at executed
          split at executed
          · simp at executed
          · split at executed
            · simp at executed
            · simp only [StepResult.ok.injEq] at executed
              rw [← executed]
      | distrib mabDiff =>
          simp only [executeParsedL2BlockExpression, operation] at executed
          split at executed
          · simp at executed
          · split at executed
            · simp at executed
            · simp only [StepResult.ok.injEq] at executed
              rw [← executed]
      | fromL1b l1b =>
          simp only [executeParsedL2BlockExpression, operation] at executed
          split at executed
          · simp at executed
          · split at executed
            · simp at executed
            · simp only [StepResult.ok.injEq] at executed
              rw [← executed]
      | reduce rrn round =>
          simp only [executeParsedL2BlockExpression, operation] at executed
          split at executed
          · simp at executed
          · split at executed
            · simp at executed
            · simp only [StepResult.ok.injEq] at executed
              rw [← executed]
      | reduce2 rrn =>
          simp only [executeParsedL2BlockExpression, operation] at executed
          split at executed
          · simp at executed
          · split at executed
            · simp at executed
            · simp only [StepResult.ok.injEq] at executed
              rw [← executed]
      | gather =>
          simp only [executeParsedL2BlockExpression, operation] at executed
          split at executed
          · simp at executed
          · split at executed
            · simp at executed
            · simp only [StepResult.ok.injEq] at executed
              rw [← executed]
      | imcast set =>
          simp only [executeParsedL2BlockExpression, operation] at executed
          split at executed
          · simp at executed
          · split at executed
            · simp at executed
            · simp only [StepResult.ok.injEq] at executed
              rw [← executed]
  | alu name precision unsigned arg => simp [executeParsedL2BlockExpression, operation] at executed
  | immediate value unsigned => simp [executeParsedL2BlockExpression, operation] at executed
  | zero => simp [executeParsedL2BlockExpression, operation] at executed
  | mau precision matrix kind half round =>
      simp [executeParsedL2BlockExpression, operation] at executed
  | matrixWrite precision => simp [executeParsedL2BlockExpression, operation] at executed
  | matrixRead precision => simp [executeParsedL2BlockExpression, operation] at executed
  | wait tag => simp [executeParsedL2BlockExpression, operation] at executed
  | noforward => simp [executeParsedL2BlockExpression, operation] at executed

theorem executeParsedSharedBlockExpression_peRegisters (readState currentState next : State)
    (expression : ParsedExpr) (updateTurnaround : Bool)
    (executed : executeParsedSharedBlockExpression readState currentState expression
      updateTurnaround = .ok next) :
    next.peRegisters = currentState.peRegisters := by
  cases operation : expression.op with
  | l1bm l1op =>
      cases l1op with
      | mwrite mab =>
          simp only [executeParsedSharedBlockExpression, operation] at executed
          exact executeParsedL1PEToL1Expression_peRegisters readState currentState next expression
            updateTurnaround executed
      | m4write mab =>
          simp only [executeParsedSharedBlockExpression, operation] at executed
          exact executeParsedL1PEToL1Expression_peRegisters readState currentState next expression
            updateTurnaround executed
      | gather mabDiff =>
          simp only [executeParsedSharedBlockExpression, operation] at executed
          exact executeParsedL1PEToL1Expression_peRegisters readState currentState next expression
            updateTurnaround executed
      | reduce rrn round =>
          simp only [executeParsedSharedBlockExpression, operation] at executed
          exact executeParsedL1PEToL1Expression_peRegisters readState currentState next expression
            updateTurnaround executed
      | reduce4 rrn round =>
          simp only [executeParsedSharedBlockExpression, operation] at executed
          exact executeParsedL1PEToL1Expression_peRegisters readState currentState next expression
            updateTurnaround executed
      | pbcast =>
          simp only [executeParsedSharedBlockExpression, operation] at executed
          simp only [StepResult.ok.injEq] at executed
          rw [executed]
      | mbcast =>
          simp only [executeParsedSharedBlockExpression, operation] at executed
          simp only [StepResult.ok.injEq] at executed
          rw [executed]
      | m4bcast =>
          simp only [executeParsedSharedBlockExpression, operation] at executed
          simp only [StepResult.ok.injEq] at executed
          rw [executed]
      | distrib mabdiff =>
          simp only [executeParsedSharedBlockExpression, operation] at executed
          simp only [StepResult.ok.injEq] at executed
          rw [executed]
  | l2bm l2op =>
      simp only [executeParsedSharedBlockExpression, operation] at executed
      exact executeParsedL2BlockExpression_peRegisters readState currentState next expression
        executed
  | alu name precision unsigned arg =>
      simp only [executeParsedSharedBlockExpression, operation] at executed
      simp only [StepResult.ok.injEq] at executed
      rw [executed]
  | immediate value unsigned =>
      simp only [executeParsedSharedBlockExpression, operation] at executed
      simp only [StepResult.ok.injEq] at executed
      rw [executed]
  | zero =>
      simp only [executeParsedSharedBlockExpression, operation] at executed
      simp only [StepResult.ok.injEq] at executed
      rw [executed]
  | mau precision matrix kind half round =>
      simp only [executeParsedSharedBlockExpression, operation] at executed
      simp only [StepResult.ok.injEq] at executed
      rw [executed]
  | matrixWrite precision =>
      simp only [executeParsedSharedBlockExpression, operation] at executed
      simp only [StepResult.ok.injEq] at executed
      rw [executed]
  | matrixRead precision =>
      simp only [executeParsedSharedBlockExpression, operation] at executed
      simp only [StepResult.ok.injEq] at executed
      rw [executed]
  | wait tag =>
      simp only [executeParsedSharedBlockExpression, operation] at executed
      simp only [StepResult.ok.injEq] at executed
      rw [executed]
  | noforward =>
      simp only [executeParsedSharedBlockExpression, operation] at executed
      simp only [StepResult.ok.injEq] at executed
      rw [executed]

theorem executeParsedSharedBlockProducerList_peRegisters (readState : State)
    (updateTurnaround : Bool) (expressions : List ParsedExpr) :
    ∀ (state next : State),
      executeParsedSharedBlockProducerList readState updateTurnaround expressions state =
        .ok next →
      next.peRegisters = state.peRegisters := by
  induction expressions with
  | nil =>
      intro state next executed
      simp only [executeParsedSharedBlockProducerList, StepResult.ok.injEq] at executed
      rw [executed]
  | cons expression rest ih =>
      intro state next executed
      simp only [executeParsedSharedBlockProducerList] at executed
      split at executed
      · simp at executed
      · simp at executed
      · rename_i middle step
        rw [ih _ _ executed]
        exact executeParsedSharedBlockExpression_peRegisters readState state middle expression
          updateTurnaround step

/-- **The shared-block stage preserves the PE register files at every PE.** -/
theorem executeParsedSharedBlockProducers_peRegisters (readState currentState next : State)
    (expressions : List ParsedExpr) (updateTurnaround : Bool)
    (executed : executeParsedSharedBlockProducers readState currentState expressions
      updateTurnaround = .ok next) :
    next.peRegisters = currentState.peRegisters :=
  executeParsedSharedBlockProducerList_peRegisters readState updateTurnaround expressions
    currentState next executed


/-! ## The shared-block producer list on non-shared rows -/

/-- **Shared-block stage.** The stage is the identity on a state whose rows are
all non-block-producer rows. -/
theorem executeParsedSharedBlockProducerList_eq_self
    (readState : State) (updateTurnaround : Bool) :
    ∀ (expressions : List ParsedExpr) (state : State),
      (∀ expression ∈ expressions,
        executeParsedSharedBlockExpression readState state expression updateTurnaround =
          .ok state) →
      executeParsedSharedBlockProducers readState state expressions updateTurnaround =
        .ok state := by
  intro expressions
  induction expressions with
  | nil => intro state _; simp [executeParsedSharedBlockProducers,
      executeParsedSharedBlockProducerList]
  | cons expression rest ih =>
      intro state identity
      have head := identity expression (by simp)
      simp only [executeParsedSharedBlockProducers, executeParsedSharedBlockProducerList,
        head]
      exact ih state (fun item member => identity item (List.mem_cons_of_mem _ member))


/-! ## The float-MAU stage commits a write list -/

/-- **The single-destination writer is a one-element commit.** -/
theorem writeParsedMslMsrDestination?_commit
    (files : IntegerRegisterFiles) (destination : ParsedOperand)
    (context : ParsedIntegerContext) (output : IntegerALU.Bus) (flags : BitVec 4)
    (cycle : Fin 4) (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (write : ParsedMslMsrDestinationWrite)
    (lowered : writeParsedMslMsrDestination? files destination context output flags cycle
      directive hasSingleLineMask = some write) :
    ∃ writes, write.files = commitParsedMaskedWrites files writes := by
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
              exact ⟨[⟨some found, none, PEMemory.unpackALUBus output, selection⟩], by
                simp [commitParsedMaskedWrites]⟩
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
              exact ⟨[⟨none, some (found, cycle, flags), PEMemory.unpackALUBus output,
                ⟨selection, false⟩⟩], by
                simp [commitParsedMaskedWrites]⟩
  | bar lm1 width mask =>
      simp only [writeParsedMslMsrDestination?] at lowered
      cases h : ParsedOperand.resolveMemoryWriteSelection? (ParsedOperand.bar lm1 width mask)
          (if lm1 = true then PEMemory.Bank.lm1 else PEMemory.Bank.lm0) files.maskRegisters
          cycle directive hasSingleLineMask with
      | none => simp [h] at lowered
      | some selection =>
          simp [h] at lowered
          subst lowered
          exact ⟨[], by simp [commitParsedMaskedWrites]⟩
  | nowrite =>
      simp only [writeParsedMslMsrDestination?] at lowered
      obtain rfl := Option.some.inj lowered
      exact ⟨[], by simp [commitParsedMaskedWrites]⟩
  | forward kind neg ext rnd => simp [writeParsedMslMsrDestination?] at lowered
  | fixed value => simp [writeParsedMslMsrDestination?] at lowered
  | matrix side width row => simp [writeParsedMslMsrDestination?] at lowered
  | l1bm width address => simp [writeParsedMslMsrDestination?] at lowered
  | l2bm address l2b => simp [writeParsedMslMsrDestination?] at lowered
  | dar value => simp [writeParsedMslMsrDestination?] at lowered

/-- **The matrix-MAU destination loop is a commit.** -/
theorem writeParsedMAUDestinations?_writeAll_commit
    (context : ParsedIntegerContext) (output : IntegerALU.Bus) (flags : BitVec 4)
    (cycle : Fin 4) (directive : ParsedMaskDirective) (hasSingleLineMask : Bool) :
    ∀ (destinations : List ParsedOperand) (files : IntegerRegisterFiles) (bar0 bar1 : BitVec 12)
      (writes : ParsedMAUDestinationWrites),
      writeParsedMAUDestinations?.writeAll context output flags cycle directive
        hasSingleLineMask destinations files bar0 bar1 = some writes →
      ∃ ws, writes.files = commitParsedMaskedWrites files ws := by
  intro destinations
  induction destinations with
  | nil =>
      intro files bar0 bar1 writes executed
      rw [writeParsedMAUDestinations?.writeAll] at executed
      obtain rfl := Option.some.inj executed
      exact ⟨[], rfl⟩
  | cons destination rest ih =>
      intro files bar0 bar1 writes executed
      rw [writeParsedMAUDestinations?.writeAll] at executed
      cases lowered : writeParsedMslMsrDestination? files destination
          { context with bar0 := bar0, bar1 := bar1 } output flags cycle directive
          hasSingleLineMask with
      | none =>
          rw [lowered] at executed
          simp at executed
      | some write =>
          rw [lowered] at executed
          have tailExecuted :
              writeParsedMAUDestinations?.writeAll context output flags cycle directive
                hasSingleLineMask rest write.files
                (match write.barUpdate with
                  | some (false, value) => value
                  | _ => bar0)
                (match write.barUpdate with
                  | some (true, value) => value
                  | _ => bar1) = some writes := executed
          obtain ⟨headWrites, head⟩ := writeParsedMslMsrDestination?_commit files destination
            { context with bar0 := bar0, bar1 := bar1 } output flags cycle directive
            hasSingleLineMask write lowered
          obtain ⟨tailWrites, tail⟩ := ih write.files _ _ writes tailExecuted
          exact ⟨headWrites ++ tailWrites, by
            rw [tail, head, commitParsedMaskedWrites_append]⟩

/-- **The matrix-MAU destination writer is a commit.** -/
theorem writeParsedMAUDestinations?_commit
    (files : IntegerRegisterFiles) (destinations : List ParsedOperand)
    (context : ParsedIntegerContext) (output : IntegerALU.Bus) (flags : BitVec 4)
    (cycle : Fin 4) (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (writes : ParsedMAUDestinationWrites)
    (executed : writeParsedMAUDestinations? files destinations context output flags cycle
      directive hasSingleLineMask = some writes) :
    ∃ ws, writes.files = commitParsedMaskedWrites files ws := by
  rw [writeParsedMAUDestinations?.eq_1] at executed
  exact writeParsedMAUDestinations?_writeAll_commit context output flags cycle directive
    hasSingleLineMask destinations files context.bar0 context.bar1 writes executed

/-- **The float-MAU cycle loop is a commit.** -/
theorem executeParsedFloatMAUCyclesAtPE_commit
    (readFiles : IntegerRegisterFiles) (oldSlots : Forwarding.Slots) (expression : ParsedExpr)
    (context : ParsedIntegerContext) (directive : ParsedMaskDirective)
    (hasSingleLineMask : Bool) :
    ∀ (cycles : List (Fin 4)) (files : IntegerRegisterFiles) (bar0 bar1 : BitVec 12)
      (outputs : Fin 4 → IntegerALU.Bus) (nextFiles : IntegerRegisterFiles)
      (nextBar0 nextBar1 : BitVec 12) (nextOutputs : Fin 4 → IntegerALU.Bus),
      executeParsedFloatMAUCyclesAtPE readFiles oldSlots expression context directive
        hasSingleLineMask cycles files bar0 bar1 outputs =
        .ok (nextFiles, nextBar0, nextBar1, nextOutputs) →
      ∃ writes, nextFiles = commitParsedMaskedWrites files writes := by
  intro cycles
  induction cycles with
  | nil =>
      intro files bar0 bar1 outputs nextFiles nextBar0 nextBar1 nextOutputs executed
      rw [executeParsedFloatMAUCyclesAtPE.eq_1] at executed
      obtain ⟨rfl, rfl, rfl, rfl⟩ := StepResult.ok.inj executed
      exact ⟨[], rfl⟩
  | cons cycle rest ih =>
      intro files bar0 bar1 outputs nextFiles nextBar0 nextBar1 nextOutputs executed
      rw [executeParsedFloatMAUCyclesAtPE.eq_2] at executed
      dsimp only at executed
      cases cycleStep : executeParsedFloatMAUCycleAtPE readFiles files oldSlots expression
          { context with cycle := cycle, bar0 := bar0, bar1 := bar1 } cycle with
      | failure =>
          rw [cycleStep] at executed
          dsimp only at executed
          simp at executed
      | unknown =>
          rw [cycleStep] at executed
          dsimp only at executed
          simp at executed
      | ok result =>
          obtain ⟨ignored, output, flags⟩ := result
          rw [cycleStep] at executed
          dsimp only at executed
          cases flush : resolveFlushSelection? expression.flush files.maskRegisters cycle with
          | none =>
              rw [flush] at executed
              dsimp only at executed
              simp at executed
          | some flushSelection =>
              rw [flush] at executed
              dsimp only at executed
              cases wrote : writeParsedMAUDestinations? files expression.destinations
                  { context with cycle := cycle, bar0 := bar0, bar1 := bar1 }
                  (parsedOutputAfterFlush flushSelection output) flags cycle directive
                  hasSingleLineMask with
              | none =>
                  rw [wrote] at executed
                  dsimp only at executed
                  simp at executed
              | some writes =>
                  rw [wrote] at executed
                  obtain ⟨headWrites, head⟩ := writeParsedMAUDestinations?_commit files
                    expression.destinations { context with cycle := cycle, bar0 := bar0, bar1 := bar1 }
                    (parsedOutputAfterFlush flushSelection output) flags cycle directive
                    hasSingleLineMask writes wrote
                  obtain ⟨tailWrites, tail⟩ := ih writes.files writes.bar0 writes.bar1 _
                    nextFiles nextBar0 nextBar1 nextOutputs executed
                  exact ⟨headWrites ++ tailWrites, by
                    rw [tail, head, commitParsedMaskedWrites_append]⟩

/-- **The float-MAU expression loop is a commit.** -/
theorem executeParsedFloatMAUsAtPE_run_commit
    (readFiles : IntegerRegisterFiles) (oldSlots : Forwarding.Slots)
    (context : ParsedIntegerContext) (directive : ParsedMaskDirective)
    (hasSingleLineMask : Bool) :
    ∀ (remaining : List ParsedExpr) (files : IntegerRegisterFiles) (bar0 bar1 : BitVec 12)
      (outputs : Fin 4 → IntegerALU.Bus) (nextFiles : IntegerRegisterFiles)
      (nextBar0 nextBar1 : BitVec 12) (nextOutputs : Fin 4 → IntegerALU.Bus),
      executeParsedFloatMAUsAtPE.run readFiles oldSlots context directive hasSingleLineMask
        remaining files bar0 bar1 outputs = .ok (nextFiles, nextBar0, nextBar1, nextOutputs) →
      ∃ writes, nextFiles = commitParsedMaskedWrites files writes := by
  intro remaining
  induction remaining with
  | nil =>
      intro files bar0 bar1 outputs nextFiles nextBar0 nextBar1 nextOutputs executed
      rw [executeParsedFloatMAUsAtPE.run] at executed
      obtain ⟨rfl, rfl, rfl, rfl⟩ := StepResult.ok.inj executed
      exact ⟨[], rfl⟩
  | cons expression rest ih =>
      intro files bar0 bar1 outputs nextFiles nextBar0 nextBar1 nextOutputs executed
      rw [executeParsedFloatMAUsAtPE.run] at executed
      split at executed
      · simp at executed
      · simp at executed
      · rename_i middleFiles middleBar0 middleBar1 middleOutputs ran
        obtain ⟨headWrites, head⟩ := executeParsedFloatMAUCyclesAtPE_commit readFiles oldSlots
          expression context directive hasSingleLineMask [0, 1, 2, 3] files bar0 bar1
          (fun _ => ⟨0, 0⟩) middleFiles middleBar0 middleBar1 middleOutputs ran
        obtain ⟨tailWrites, tail⟩ := ih middleFiles middleBar0 middleBar1 middleOutputs
          nextFiles nextBar0 nextBar1 nextOutputs executed
        exact ⟨headWrites ++ tailWrites, by
          rw [tail, head, commitParsedMaskedWrites_append]⟩

/-- **The float-MAU stage is a commit.** -/
theorem executeParsedFloatMAUsAtPE_commit
    (readFiles currentFiles : IntegerRegisterFiles) (oldSlots : Forwarding.Slots)
    (context : ParsedIntegerContext) (expressions : List ParsedExpr)
    (directive : ParsedMaskDirective) (hasSingleLineMask : Bool)
    (nextFiles : IntegerRegisterFiles) (nextBar0 nextBar1 : BitVec 12)
    (nextOutputs : Fin 4 → IntegerALU.Bus) (hasMAUProducer : Bool)
    (executed : executeParsedFloatMAUsAtPE readFiles currentFiles oldSlots context expressions
      directive hasSingleLineMask =
      .ok (nextFiles, nextBar0, nextBar1, nextOutputs, hasMAUProducer)) :
    ∃ writes, nextFiles = commitParsedMaskedWrites currentFiles writes := by
  rw [executeParsedFloatMAUsAtPE.eq_1] at executed
  split at executed
  · simp at executed
  · simp at executed
  · rename_i files bar0 bar1 outputs ran
    obtain ⟨runWrites, runCommit⟩ := executeParsedFloatMAUsAtPE_run_commit readFiles oldSlots
      context directive hasSingleLineMask _ currentFiles context.bar0 context.bar1 _
      files bar0 bar1 outputs ran
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := StepResult.ok.inj executed
    exact ⟨runWrites, runCommit⟩

/-- **The per-PE core step commits even with a float-MAU row.** -/
theorem executeIntegerProducerLineAtPECore_peRegisters_commit_float
    (expressions : List ParsedExpr) (state next : State) (pe : PEId)
    (executed : executeIntegerProducerLineAtPECore expressions state pe = .ok next) :
    ∃ writes, next.peRegisters pe =
      commitParsedMaskedWrites (state.peRegisters pe) writes := by
  rw [executeIntegerProducerLineAtPECore.eq_1] at executed
  split at executed
  · simp at executed
  · simp at executed
  · rename_i registers integerSlots barUpdates fourCycle
    split at executed
    · simp at executed
    · simp at executed
    · rename_i registersWithFloat floatBar0 floatBar1 floatOutputs hasMAUProducer floatMAU
      simp only [updateSupportedPELineForwarding] at executed
      split at executed
      · simp at executed
      · simp at executed
      · simp only [StepResult.ok.injEq] at executed
        obtain ⟨intWrites, intCommit⟩ :=
          parsedIntegerMatrixReadLineFourCycleStep_ok_commit _ _ _ _ _ _ _ _ _ fourCycle
        obtain ⟨floatWrites, floatCommit⟩ :=
          executeParsedFloatMAUsAtPE_commit _ registers _ _ expressions _ _ registersWithFloat
            floatBar0 floatBar1 floatOutputs hasMAUProducer floatMAU
        refine ⟨intWrites ++ floatWrites, ?_⟩
        subst executed
        rw [floatCommit, intCommit, commitParsedMaskedWrites_append]
        simp


/-! ## Inert `.pe` rows -/

/-- The five `.l1bm` operations that only the shared-block stage
(`executeParsedSharedBlockProducers`) executes.  It rewrites `l1bm`,
`l1bmTurnaround`, `blockMemory` and DAR state and preserves every PE register
file. -/
def parsedExprIsL1SharedBlockProducer (expression : ParsedExpr) : Bool :=
  match expression.op with
  | .l1bm (.mwrite _) | .l1bm (.m4write _) | .l1bm (.gather _)
  | .l1bm (.reduce ..) | .l1bm (.reduce4 ..) => true
  | _ => false

/-- Rows that no PE-register-writing stage executes: `.noforward`, a
non-pending `.wait` (a pending wait makes the line `.unknown`, never `.ok`),
and the five shared-block `.l1bm` operations.  A `.noforward` row is prepared
by the integer stage, which produces no write for it; the `.l1bm` rows are
excluded from the integer stage and run only in the shared-block stage. -/
def parsedExprIsPEInertProducer (expression : ParsedExpr) : Bool :=
  parsedExprIsL1SharedBlockProducer expression ||
    (match expression.op with
     | .noforward | .wait _ => true
     | _ => false)

theorem parsedExprIsPEInertProducer_cases (expression : ParsedExpr)
    (inert : parsedExprIsPEInertProducer expression = true) :
    expression.op = .noforward ∨
      (∃ tag : Fin 256, expression.op = .wait tag) ∨
      parsedExprIsL1SharedBlockProducer expression = true := by
  unfold parsedExprIsPEInertProducer at inert
  rcases Bool.or_eq_true_iff.mp inert with shared | forward
  · exact Or.inr (Or.inr shared)
  · cases expression with
    | mk op sources destinations flush text =>
        cases op with
        | noforward => exact Or.inl rfl
        | wait tag => exact Or.inr (Or.inl ⟨tag, rfl⟩)
        | alu name precision unsigned arg =>
            simp at forward
        | immediate value unsigned => simp at forward
        | zero => simp at forward
        | mau precision matrix kind half round => simp at forward
        | matrixWrite precision => simp at forward
        | matrixRead precision => simp at forward
        | l1bm l1op => simp at forward
        | l2bm l2op => simp at forward

theorem parsedExprIsPEInertProducer_facts (expression : ParsedExpr)
    (inert : parsedExprIsPEInertProducer expression = true) :
    parsedExprIsMslMsrProducer expression = false ∧
      parsedExprIsFloatReluProducer expression = false ∧
      parsedExprIsBlockFloatProducer expression = false ∧
      parsedExprIsMatrixMAUProducer expression = false ∧
      parsedExprIsMatrixWriteProducer expression = false ∧
      parsedExprIsSupportedFloatMAUProducer expression = false ∧
      parsedExprIsL1ToPEProducer expression = false ∧
      parsedExprIsL2BMProducer expression = false ∧
      parsedExprIsIntegerBARWriter expression = false := by
  cases expression with
  | mk op sources destinations flush text =>
      cases op with
      | noforward =>
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [parsedExprIsMslMsrProducer, parsedExprIsFloatReluProducer,
              parsedExprIsBlockFloatProducer, parsedExprIsMatrixMAUProducer,
              parsedExprIsMatrixWriteProducer, parsedExprIsSupportedFloatMAUProducer,
              parsedExprIsL1ToPEProducer, parsedExprIsL2BMProducer,
              parsedExprIsIntegerBARWriter]
      | «wait» tag =>
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [parsedExprIsMslMsrProducer, parsedExprIsFloatReluProducer,
              parsedExprIsBlockFloatProducer, parsedExprIsMatrixMAUProducer,
              parsedExprIsMatrixWriteProducer, parsedExprIsSupportedFloatMAUProducer,
              parsedExprIsL1ToPEProducer, parsedExprIsL2BMProducer,
              parsedExprIsIntegerBARWriter]
      | l1bm l1op =>
          cases l1op <;>
            simp [parsedExprIsPEInertProducer, parsedExprIsL1SharedBlockProducer,
              parsedExprIsMslMsrProducer, parsedExprIsFloatReluProducer,
              parsedExprIsBlockFloatProducer, parsedExprIsMatrixMAUProducer,
              parsedExprIsMatrixWriteProducer, parsedExprIsSupportedFloatMAUProducer,
              parsedExprIsL1ToPEProducer, parsedExprIsL2BMProducer,
              parsedExprIsIntegerBARWriter] at inert ⊢
      | alu name precision unsigned arg =>
          simp [parsedExprIsPEInertProducer, parsedExprIsL1SharedBlockProducer] at inert
      | immediate value unsigned =>
          simp [parsedExprIsPEInertProducer, parsedExprIsL1SharedBlockProducer] at inert
      | zero => simp [parsedExprIsPEInertProducer, parsedExprIsL1SharedBlockProducer] at inert
      | mau precision matrix kind half round =>
          simp [parsedExprIsPEInertProducer, parsedExprIsL1SharedBlockProducer] at inert
      | matrixWrite precision =>
          simp [parsedExprIsPEInertProducer, parsedExprIsL1SharedBlockProducer] at inert
      | matrixRead precision =>
          simp [parsedExprIsPEInertProducer, parsedExprIsL1SharedBlockProducer] at inert
      | l2bm l2op =>
          simp [parsedExprIsPEInertProducer, parsedExprIsL1SharedBlockProducer] at inert

theorem l1bmShared_stageInput_false (expression : ParsedExpr)
    (shared : parsedExprIsL1SharedBlockProducer expression = true) :
    parsedExprIsIntegerMatrixReadStageInput expression = false := by
  cases expression with
  | mk op sources destinations flush text =>
      cases op with
      | l1bm l1op =>
          cases l1op <;>
            simp [parsedExprIsL1SharedBlockProducer,
              parsedExprIsIntegerMatrixReadStageInput, parsedExprIsL1MwriteProducer,
              parsedExprIsL1GatherProducer, parsedExprIsL1ReduceProducer,
              parsedExprWaitTag?] at shared ⊢
      | alu name precision unsigned arg =>
          simp [parsedExprIsL1SharedBlockProducer] at shared
      | immediate value unsigned => simp [parsedExprIsL1SharedBlockProducer] at shared
      | zero => simp [parsedExprIsL1SharedBlockProducer] at shared
      | mau precision matrix kind half round =>
          simp [parsedExprIsL1SharedBlockProducer] at shared
      | matrixWrite precision => simp [parsedExprIsL1SharedBlockProducer] at shared
      | matrixRead precision => simp [parsedExprIsL1SharedBlockProducer] at shared
      | «wait» tag => simp [parsedExprIsL1SharedBlockProducer] at shared
      | noforward => simp [parsedExprIsL1SharedBlockProducer] at shared
      | l2bm l2op => simp [parsedExprIsL1SharedBlockProducer] at shared

theorem parsedExprIsPEInertProducer_stageInput_noforward (expression : ParsedExpr)
    (inert : parsedExprIsPEInertProducer expression = true)
    (stage : parsedExprIsIntegerMatrixReadStageInput expression = true) :
    expression.op = .noforward := by
  rcases parsedExprIsPEInertProducer_cases expression inert with forward | wait | shared
  · exact forward
  · rcases wait with ⟨tag, tagEq⟩
    have tagSome : parsedExprWaitTag? expression = some tag := by
      simp [parsedExprWaitTag?, tagEq]
    have spec := (parsedExprIsIntegerMatrixReadStageInput_spec expression).mp stage
    simp only [parsedExprIntegerMatrixReadStageInputSpec] at spec
    rw [tagSome] at spec
    simp at spec
  · have impossible := l1bmShared_stageInput_false expression shared
    rw [impossible] at stage
    exact Bool.noConfusion stage

theorem executeIntegerProducerInstructionLine_pe_waits_complete
    (normalizedExpressions : List NormalizedExpr) (state next : State)
    (success : executeIntegerProducerInstructionLine (.pe normalizedExpressions) state
      = .ok next) :
    (normalizedExpressions.map NormalizedExpr.toParsed).any
      (parsedExprWaitPending state) = false := by
  have accepted := executeIntegerProducerInstructionLine_accepted_of_ok
    (.pe normalizedExpressions) state next success
  refine Classical.byContradiction fun h => ?_
  rw [Bool.not_eq_false] at h
  unfold executeIntegerProducerInstructionLine at success
  simp [accepted, h] at success

theorem executeIntegerProducerInstructionLine_pe_noUnsupported_of_ok
    (normalizedExpressions : List NormalizedExpr) (state next : State)
    (success : executeIntegerProducerInstructionLine (.pe normalizedExpressions) state
      = .ok next) :
    (normalizedExpressions.map NormalizedExpr.toParsed).any
      parsedExprIsUnsupportedRustAlu = false := by
  have accepted := executeIntegerProducerInstructionLine_accepted_of_ok
    (.pe normalizedExpressions) state next success
  have waits := executeIntegerProducerInstructionLine_pe_waits_complete
    normalizedExpressions state next success
  refine Classical.byContradiction fun h => ?_
  rw [Bool.not_eq_false] at h
  unfold executeIntegerProducerInstructionLine at success
  simp [accepted, waits, h] at success

theorem executeIntegerProducerInstructionLine_pe_supported_of_ok
    (normalizedExpressions : List NormalizedExpr) (state next : State)
    (success : executeIntegerProducerInstructionLine (.pe normalizedExpressions) state
      = .ok next) :
    (normalizedExpressions.map NormalizedExpr.toParsed).all
      parsedExprIsSupportedPELineProducer = true := by
  have accepted := executeIntegerProducerInstructionLine_accepted_of_ok
    (.pe normalizedExpressions) state next success
  have waits := executeIntegerProducerInstructionLine_pe_waits_complete
    normalizedExpressions state next success
  have noUnsupported := executeIntegerProducerInstructionLine_pe_noUnsupported_of_ok
    normalizedExpressions state next success
  refine Classical.byContradiction fun h => ?_
  rw [Bool.not_eq_true] at h
  unfold executeIntegerProducerInstructionLine at success
  simp [accepted, waits, noUnsupported, h] at success

theorem inert_list_facts (expressions : List ParsedExpr)
    (all : ∀ expression ∈ expressions,
      parsedExprIsPEInertProducer expression = true) :
    expressions.filter parsedExprIsMslMsrProducer = [] ∧
      expressions.filter parsedExprIsFloatReluProducer = [] ∧
      expressions.filter parsedExprIsBlockFloatProducer = [] ∧
      expressions.filter parsedExprIsMatrixMAUProducer = [] ∧
      expressions.any parsedExprIsMatrixWriteProducer = false ∧
      expressions.filter parsedExprIsSupportedFloatMAUProducer = [] ∧
      expressions.filter parsedExprIsL1ToPEProducer = [] ∧
      expressions.any parsedExprIsIntegerBARWriter = false ∧
      (∀ expression ∈ expressions.filter
        parsedExprIsIntegerMatrixReadStageInput, expression.op = .noforward) := by
  have facts := fun expression member => parsedExprIsPEInertProducer_facts expression
    (all expression member)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.filter_eq_nil_iff.mpr fun expression member => by
      rw [(facts expression member).1]; simp
  · exact List.filter_eq_nil_iff.mpr fun expression member => by
      rw [(facts expression member).2.1]; simp
  · exact List.filter_eq_nil_iff.mpr fun expression member => by
      rw [(facts expression member).2.2.1]; simp
  · exact List.filter_eq_nil_iff.mpr fun expression member => by
      rw [(facts expression member).2.2.2.1]; simp
  · exact List.any_eq_false.mpr fun expression member => by
      rw [(facts expression member).2.2.2.2.1]; simp
  · exact List.filter_eq_nil_iff.mpr fun expression member => by
      rw [(facts expression member).2.2.2.2.2.1]; simp
  · exact List.filter_eq_nil_iff.mpr fun expression member => by
      rw [(facts expression member).2.2.2.2.2.2.1]; simp
  · exact List.any_eq_false.mpr fun expression member => by
      rw [(facts expression member).2.2.2.2.2.2.2.2]; simp
  · intro expression member
    exact parsedExprIsPEInertProducer_stageInput_noforward expression
      (all expression (List.mem_filter.mp member).1) (List.mem_filter.mp member).2

theorem executeIntegerProducerLineAtPECore_peRegisters_of_stageInput_noforward
    (expressions : List ParsedExpr) (state next : State) (pe : PEId)
    (stageAll : ∀ expression ∈ expressions.filter
      parsedExprIsIntegerMatrixReadStageInput, expression.op = .noforward)
    (floatEmpty : expressions.filter parsedExprIsSupportedFloatMAUProducer = [])
    (executed : executeIntegerProducerLineAtPECore expressions state pe = .ok next) :
    next.peRegisters = state.peRegisters := by
  rw [executeIntegerProducerLineAtPECore.eq_1] at executed
  rw [parsedIntegerMatrixReadLineFourCycleStep_noforward
    (expressions := expressions.filter parsedExprIsIntegerMatrixReadStageInput)
    (all := stageAll)] at executed
  simp only [] at executed
  rw [executeParsedFloatMAUsAtPE_noforward (floatEmpty := floatEmpty)] at executed
  simp only [] at executed
  split at executed
  · simp at executed
  · simp at executed
  · simp only [StepResult.ok.injEq] at executed
    subst executed
    funext other
    by_cases h : other = pe <;> simp [h]

theorem executeIntegerProducerLineAtPE_peRegisters_of_inert
    (expressions : List ParsedExpr) (state next : State) (pe : PEId)
    (stageAll : ∀ expression ∈ expressions.filter
      parsedExprIsIntegerMatrixReadStageInput, expression.op = .noforward)
    (floatEmpty : expressions.filter parsedExprIsSupportedFloatMAUProducer = [])
    (noBAR : expressions.any parsedExprIsIntegerBARWriter = false)
    (executed : executeIntegerProducerLineAtPE expressions state pe = .ok next) :
    next.peRegisters = state.peRegisters := by
  unfold executeIntegerProducerLineAtPE at executed
  rw [noBAR] at executed
  simp only [Bool.false_and] at executed
  exact executeIntegerProducerLineAtPECore_peRegisters_of_stageInput_noforward
    expressions state next pe stageAll floatEmpty executed

theorem executeIntegerProducerLineAtPEs_peRegisters_of_inert
    (expressions : List ParsedExpr) (pes : List PEId)
    (stageAll : ∀ expression ∈ expressions.filter
      parsedExprIsIntegerMatrixReadStageInput, expression.op = .noforward)
    (floatEmpty : expressions.filter parsedExprIsSupportedFloatMAUProducer = [])
    (noBAR : expressions.any parsedExprIsIntegerBARWriter = false) :
    ∀ (state next : State),
      executeIntegerProducerLineAtPEs expressions pes state = .ok next →
      next.peRegisters = state.peRegisters := by
  induction pes with
  | nil =>
      intro state next executed
      simp [executeIntegerProducerLineAtPEs] at executed
      subst executed
      rfl
  | cons pe rest ih =>
      intro state next executed
      simp only [executeIntegerProducerLineAtPEs] at executed
      split at executed
      · simp at executed
      · simp at executed
      · rename_i intermediate headExecuted
        have head := executeIntegerProducerLineAtPE_peRegisters_of_inert expressions
          state intermediate pe stageAll floatEmpty noBAR headExecuted
        have tail := ih intermediate next executed
        exact tail.trans head

theorem executeIntegerProducerInstructionLine_pe_peRegisters_of_inert
    (normalizedExpressions : List NormalizedExpr) (state next : State)
    (all : ∀ expression ∈ normalizedExpressions.map NormalizedExpr.toParsed,
      parsedExprIsPEInertProducer expression = true)
    (success : executeIntegerProducerInstructionLine (.pe normalizedExpressions) state
      = .ok next) :
    next.peRegisters = state.peRegisters := by
  have accepted := executeIntegerProducerInstructionLine_accepted_of_ok
    (.pe normalizedExpressions) state next success
  obtain ⟨mslEmpty, reluEmpty, blockEmpty, mauEmpty, noWrite, floatEmpty,
    l1ToPEEmpty, noBAR, stageAll⟩ :=
    inert_list_facts (normalizedExpressions.map NormalizedExpr.toParsed) all
  have supportedAny : normalizedExpressions.all
      (parsedExprIsSupportedPELineProducer ∘ NormalizedExpr.toParsed) = true := by
    simpa [List.all_map] using
      executeIntegerProducerInstructionLine_pe_supported_of_ok normalizedExpressions
        state next success
  have noUnsupportedAny : normalizedExpressions.any
      (parsedExprIsUnsupportedRustAlu ∘ NormalizedExpr.toParsed) = false := by
    simpa [List.any_map] using
      executeIntegerProducerInstructionLine_pe_noUnsupported_of_ok normalizedExpressions
        state next success
  have waitsAny : normalizedExpressions.any
      ((parsedExprWaitPending state) ∘ NormalizedExpr.toParsed) = false := by
    simpa [List.any_map] using
      executeIntegerProducerInstructionLine_pe_waits_complete normalizedExpressions
        state next success
  unfold executeIntegerProducerInstructionLine at success
  simp [accepted, supportedAny, noUnsupportedAny, waitsAny] at success
  split at success
  · cases success
  · cases success
  · rename_i nextPEs executed
    rw [executeParsedMslMsrProducers_nil state nextPEs
      (normalizedExpressions.map NormalizedExpr.toParsed) _ _ mslEmpty] at success
    dsimp only at success
    rw [executeParsedFloatReluProducers_nil state nextPEs
      (normalizedExpressions.map NormalizedExpr.toParsed) _ _ reluEmpty] at success
    dsimp only at success
    rw [executeParsedBlockFloatProducer_nil state nextPEs
      (normalizedExpressions.map NormalizedExpr.toParsed) _ _ blockEmpty] at success
    dsimp only at success
    rw [executeParsedMatrixMAUAndWrites_id state nextPEs
      (normalizedExpressions.map NormalizedExpr.toParsed) _ _ mauEmpty noWrite] at success
    dsimp only at success
    split at success
    · cases success
    · cases success
    · rename_i nextWithBlocks sharedExec
      rw [executeParsedL1ToPEProducers_nil state nextWithBlocks
        (normalizedExpressions.map NormalizedExpr.toParsed) _ _ _ l1ToPEEmpty] at success
      dsimp only at success
      simp only [StepResult.ok.injEq] at success
      rw [← success]
      simp only
      rw [executeParsedSharedBlockProducers_peRegisters state nextPEs nextWithBlocks
        (normalizedExpressions.map NormalizedExpr.toParsed) _ sharedExec]
      exact executeIntegerProducerLineAtPEs_peRegisters_of_inert
        ((normalizedExpressions.map NormalizedExpr.toParsed).filter fun expression =>
          !parsedExprIsL2BMProducer expression && !parsedExprIsMslMsrProducer expression &&
            !parsedExprIsMatrixMAUProducer expression &&
            !parsedExprIsBlockFloatProducer expression &&
            !parsedExprIsFloatReluProducer expression)
        (List.finRange 4096)
        (fun expression member =>
          stageAll expression
            (List.mem_filter.mpr
              ⟨(List.mem_filter.mp (List.mem_filter.mp member).1).1,
                (List.mem_filter.mp member).2⟩))
        (List.filter_eq_nil_iff.mpr fun expression member => by
          have member' : expression ∈ normalizedExpressions.map NormalizedExpr.toParsed :=
            (List.mem_filter.mp member).1
          have := (List.filter_eq_nil_iff.mp floatEmpty) expression member'
          simpa using this)
        (List.any_eq_false.mpr fun expression member => by
          have member' : expression ∈ normalizedExpressions.map NormalizedExpr.toParsed :=
            (List.mem_filter.mp member).1
          have := (List.any_eq_false.mp noBAR) expression member'
          simpa using this)
        state nextPEs executed


/-! ## The walk head and the `List.finRange 4096` split -/

/-- A successful walk has a successful head. -/
theorem executeIntegerProducerLineAtPEs_head_ok
    (expressions : List ParsedExpr) (head : PEId) (rest : List PEId)
    (state next : State)
    (walk : executeIntegerProducerLineAtPEs expressions (head :: rest) state = .ok next) :
    ∃ middle, executeIntegerProducerLineAtPE expressions state head = .ok middle := by
  unfold executeIntegerProducerLineAtPEs at walk
  split at walk
  · simp at walk
  · simp at walk
  · rename_i middle h
    exact ⟨middle, h⟩

/-- The head of `List.finRange 4096` is PE 0 and the tail omits it. -/
theorem finRange4096_split_firstPE :
    List.finRange 4096 = firstPE :: (List.finRange 4095).map Fin.succ ∧
      firstPE ∉ (List.finRange 4095).map Fin.succ := by
  constructor
  · have := @List.finRange_succ 4095
    simpa [firstPE, firstPE] using this
  · intro member
    simp only [List.mem_map] at member
    obtain ⟨i, _, hi⟩ := member
    have := congrArg Fin.val hi
    simp [firstPE, firstPE] at this


end ProofsLean.MNCore
