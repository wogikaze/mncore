import ProofsLean.WriteDetermination

/-! # The channel-aware non-interference contract

`WriteDetermination.lean` shows that agreement on PE register words alone does
not determine a `.pe` line's committed writes: the step also reads state
channels that are not `WordRef`s.  This module adds those channels and
re-derives the program chain.

## 1. The channels

`stateChannels pe s` collects the six non-bank channels a `.pe` step at PE `pe`
reads: the forwarding slots (`stateForwardingSlots s pe`, payloads masked by
their validity bits), the PE's OPE/OMR mask-register file, the matrix register
bank at the PE's coordinates, the mask directive, the BAR/T context
(`s.peContext pe`) and the hazard clock.  `ChanAgree pe s s'` is equality of
that tuple.

## 2. The contract

```
LineDeterminedAtChan footprint pe line :=
  ∀ s s' next next',
    FilesAgreeOn (footprint line s ∪ footprint line s') (s.peRegisters pe) (s'.peRegisters pe) →
    ChanAgree pe s s' →
    StepTo line s next → StepTo line s' next' →
    ∃ writes, CommitsWrites pe s next writes ∧ CommitsWrites pe s' next' writes ∧
      ChanAgree pe next next'
```

The conclusion also records channel agreement after the step, so the contract
composes line by line.

## 3. The program chain (§3)

`execute_agreeOutside_of_determined_chan`: if every line satisfies the contract
and no footprint meets the difference set `D`, two runs of the same program on
`valueMachine` from states that agree outside `D` and on the channels end
agreeing outside `D` and on the channels.
`exists_footprint_meets_of_output_ne_chan` is the contrapositive.

## 4. Per-line obligations (§5–§9)

* `.nop` (`nop_lineDeterminedAtChan`) and `.mv` (`mv_lineDeterminedAtChan`)
  are discharged; inert `.pe` lines commit `[]` at every PE
  (`inert_pe_commitsWrites_nil`) and are discharged given the channel frame.
* plain-ALU `.pe` lines are reduced
  (`plain_pe_lineDeterminedAtChan_of_prepared`) to two executor facts:
  `PEPreparedListCongruent` (the prepared list is a function of the channels
  plus the footprint words) and `PEChannelFrame` (the successors still agree on
  the channels).  `ChannelResiduals.lean` and `ALUReadSetBound.lean` discharge
  both for `.alu` rows at the concrete footprint `lineReadFootprint`.
* §7: the bank-word witness of `WriteDetermination.lean` disagrees on the
  mask-register channel (`writeDetCounterexample_not_chanAgree`), so it is not a
  counterexample to the channel-aware contract.

No `sorry`, no `admit`, no `native_decide`, no new axioms. -/

namespace ProofsLean.MNCore

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
set_option autoImplicit false

open Issue
open PEMemory

/-! ## 1. The non-bank channels of one PE -/

/-- The six state channels a `.pe` step at one PE reads that are **not** bank
words, and which `WordRef`/`wordValue` therefore cannot name.

The forwarding component is `stateForwardingSlots` (payload masked by validity),
the matrix component is the single matrix bank the PE's own coordinates address,
and the context component is the PE's full BAR/T/coordinate record. -/
structure NonBankChannels where
  /-- Per-PE forwarding slots, with invalid payloads masked to poison. -/
  forwardingSlots : Forwarding.Slots
  /-- The PE's OPE/OMR mask-register file. -/
  maskRegisters : Masks.RegisterFile
  /-- The matrix register bank at the PE's group/L2B/L1B coordinates. -/
  matrix : ParsedMatrixReadStore
  /-- The current multiline mask directive. -/
  maskDirective : ParsedMaskDirective
  /-- The PE's BAR/T address-lowering context. -/
  context : ParsedIntegerContext
  /-- The scored issue-word clock. -/
  clock : Nat

/-- **The non-bank channel tuple of one PE of a state.** -/
def stateChannels (pe : PEId) (s : State) : NonBankChannels where
  forwardingSlots := stateForwardingSlots s pe
  maskRegisters := (s.peRegisters pe).maskRegisters
  matrix := s.matrixRegisters (ParsedIntegerContext.ofLinearIndex pe).group
    (ParsedIntegerContext.ofLinearIndex pe).l2b
    (ParsedIntegerContext.ofLinearIndex pe).l1b
  maskDirective := s.maskDirective
  context := s.peContext pe
  clock := s.hazardClock

/-- **Channel agreement at one PE.**  Two states agree on every non-bank channel
the PE's step consults.  This is the hypothesis the bank-word footprint cannot
supply. -/
def ChanAgree (pe : PEId) (s s' : State) : Prop := stateChannels pe s = stateChannels pe s'

/-! ### Projections -/

theorem chanAgree_forwardingSlots {pe : PEId} {s s' : State} (h : ChanAgree pe s s') :
    stateForwardingSlots s pe = stateForwardingSlots s' pe :=
  congrArg NonBankChannels.forwardingSlots h

theorem chanAgree_maskRegisters {pe : PEId} {s s' : State} (h : ChanAgree pe s s') :
    (s.peRegisters pe).maskRegisters = (s'.peRegisters pe).maskRegisters :=
  congrArg NonBankChannels.maskRegisters h

theorem chanAgree_matrix {pe : PEId} {s s' : State} (h : ChanAgree pe s s') :
    s.matrixRegisters (ParsedIntegerContext.ofLinearIndex pe).group
        (ParsedIntegerContext.ofLinearIndex pe).l2b
        (ParsedIntegerContext.ofLinearIndex pe).l1b =
      s'.matrixRegisters (ParsedIntegerContext.ofLinearIndex pe).group
        (ParsedIntegerContext.ofLinearIndex pe).l2b
        (ParsedIntegerContext.ofLinearIndex pe).l1b :=
  congrArg NonBankChannels.matrix h

theorem chanAgree_maskDirective {pe : PEId} {s s' : State} (h : ChanAgree pe s s') :
    s.maskDirective = s'.maskDirective :=
  congrArg NonBankChannels.maskDirective h

theorem chanAgree_context {pe : PEId} {s s' : State} (h : ChanAgree pe s s') :
    s.peContext pe = s'.peContext pe :=
  congrArg NonBankChannels.context h

theorem chanAgree_clock {pe : PEId} {s s' : State} (h : ChanAgree pe s s') :
    s.hazardClock = s'.hazardClock :=
  congrArg NonBankChannels.clock h

@[refl] theorem chanAgree_refl (pe : PEId) (s : State) : ChanAgree pe s s := rfl

theorem chanAgree_symm {pe : PEId} {s s' : State} (h : ChanAgree pe s s') :
    ChanAgree pe s' s := h.symm

theorem chanAgree_trans {pe : PEId} {s s' s'' : State}
    (h : ChanAgree pe s s') (h' : ChanAgree pe s' s'') : ChanAgree pe s s'' := h.trans h'

/-! ### Simp lemmas for channel-preserving state updates -/

theorem stateChannels_clock (pe : PEId) (s : State) (clock : Nat) :
    stateChannels pe { s with hazardClock := clock } =
      { stateChannels pe s with clock := clock } := rfl

theorem stateChannels_maskDirective (pe : PEId) (s : State)
    (directive : ParsedMaskDirective) :
    stateChannels pe { s with maskDirective := directive } =
      { stateChannels pe s with maskDirective := directive } := rfl

theorem stateChannels_peRegisters (pe : PEId) (s : State)
    (registers : PEId → IntegerRegisterFiles) :
    stateChannels pe { s with peRegisters := registers } =
      { stateChannels pe s with
        maskRegisters := (registers pe).maskRegisters } := rfl

theorem stateChannels_peContext (pe : PEId) (s : State)
    (context : PEId → ParsedIntegerContext) :
    stateChannels pe { s with peContext := context } =
      { stateChannels pe s with context := context pe } := rfl

theorem stateChannels_matrixRegisters (pe : PEId) (s : State)
    (matrix : Fin 4 → Fin 2 → Fin 8 → ParsedMatrixReadStore) :
    stateChannels pe { s with matrixRegisters := matrix } =
      { stateChannels pe s with
        matrix := matrix (ParsedIntegerContext.ofLinearIndex pe).group
          (ParsedIntegerContext.ofLinearIndex pe).l2b
          (ParsedIntegerContext.ofLinearIndex pe).l1b } := rfl

theorem stateChannels_forwardingValid (pe : PEId) (s : State)
    (valid : PEId → Forwarding.Unit → Fin 4 → Bool) :
    stateChannels pe { s with forwardingValid := valid } =
      { stateChannels pe s with
        forwardingSlots := fun unit cycle =>
          if valid pe unit cycle then s.forwarding pe unit cycle else .poison } := by
  unfold stateChannels stateForwardingSlots
  simp only [show ({ s with forwardingValid := valid } : State).forwarding =
      s.forwarding from rfl]

theorem stateChannels_forwarding (pe : PEId) (s : State)
    (payload : PEId → Forwarding.Slots) :
    stateChannels pe { s with forwarding := payload } =
      { stateChannels pe s with
        forwardingSlots := fun unit cycle =>
          if s.forwardingValid pe unit cycle then payload pe unit cycle else .poison } := rfl

/-- Agreement survives a common clock update. -/
theorem chanAgree_clock_update {pe : PEId} {s s' : State} (h : ChanAgree pe s s')
    {a b : Nat} (hab : a = b) :
    ChanAgree pe { s with hazardClock := a } { s' with hazardClock := b } := by
  subst hab
  show ({ stateChannels pe s with clock := a } : NonBankChannels) =
    { stateChannels pe s' with clock := a }
  rw [h]

/-! ## 2. The channel-aware contract -/

/-- **Per-line write determination at one PE, channel-aware.**  Two states that
agree on the line's read footprint **and** on every non-bank channel the PE's
step consults both commit the *same* write list to `pe`, and still agree on the
channels afterwards.

The first hypothesis is the old bank-word hypothesis of
`ProofsLean/InputDependence.lean`; `ChanAgree` is the channel the footprint
cannot name (mask registers, forwarding slots, matrix store, mask directive,
BAR/T context, hazard clock); the conclusion's `ChanAgree` is what makes the
contract composable over a program. -/
def LineDeterminedAtChan (footprint : InstructionLine → State → Set WordRef)
    (pe : PEId) (line : InstructionLine) : Prop :=
  ∀ (s s' next next' : State),
    FilesAgreeOn (footprint line s ∪ footprint line s')
      (s.peRegisters pe) (s'.peRegisters pe) →
    ChanAgree pe s s' →
    StepTo line s next → StepTo line s' next' →
    ∃ writes : List PreparedParsedMaskedWrite,
      CommitsWrites pe s next writes ∧ CommitsWrites pe s' next' writes ∧
        ChanAgree pe next next'

/-- Channel-aware determination at a fixed observed PE, uniformly in the line. -/
def LineDeterminedChan (footprint : InstructionLine → State → Set WordRef)
    (pe : PEId) : Prop := ∀ line, LineDeterminedAtChan footprint pe line

/-! ## 3. The program chain for the channel-aware contract -/

/-- **The program chain.**  If every line of a program is channel-aware
write-determined and no line's footprint meets the difference set `D`, then two
executions from states that agree outside `D` *and* agree on the channels end
agreeing outside `D` and on the channels.

The channel part of the invariant is preserved line by line because the contract
concludes `ChanAgree` for the two successor states. -/
theorem execute_agreeOutside_of_determined_chan
    (footprint : InstructionLine → State → Set WordRef)
    (program : List InstructionLine) (pe : PEId) (D : Set WordRef)
    (determined : ∀ line ∈ program, LineDeterminedAtChan footprint pe line)
    (avoids : ∀ line ∈ program, ∀ s s' : State,
      footprint line s ∪ footprint line s' ⊆ Dᶜ)
    (s0 s0' : State) (hInit : FilesAgreeOn Dᶜ (s0.peRegisters pe) (s0'.peRegisters pe))
    (hChan : ChanAgree pe s0 s0')
    (final final' : State)
    (run : ProofsLean.execute valueMachine program s0 = some final)
    (run' : ProofsLean.execute valueMachine program s0' = some final') :
    FilesAgreeOn Dᶜ (final.peRegisters pe) (final'.peRegisters pe) ∧
      ChanAgree pe final final' := by
  induction program generalizing s0 s0' with
  | nil =>
      simp only [ProofsLean.execute] at run run'
      have same : final = s0 := (Option.some.inj run).symm
      have same' : final' = s0' := (Option.some.inj run').symm
      rw [same, same']
      exact ⟨hInit, hChan⟩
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
              obtain ⟨writes, commit, commit', chan⟩ :=
                determined line (by simp) s0 s0' middle middle' agrees hChan hstep hstep'
              have hBank : FilesAgreeOn Dᶜ (middle.peRegisters pe)
                  (middle'.peRegisters pe) := by
                rw [commit, commit']
                exact commitParsedMaskedWrites_congr_on _ _ writes Dᶜ hInit
              exact ih (fun item mem => determined item (List.mem_cons_of_mem _ mem))
                (fun item mem s s' => avoids item (List.mem_cons_of_mem _ mem) s s')
                middle middle' hBank chan run run'

/-- **The usable contrapositive.**  If two executions of the same program end
with different values at an observed word `w` outside the difference set `D`,
the initial states agreed outside `D` **and on every channel**, then some line of
the program has a read footprint that meets `D`.  A differing output can only
come from a line that read a differing input word; the channels cannot explain
it away any more. -/
theorem exists_footprint_meets_of_output_ne_chan
    (footprint : InstructionLine → State → Set WordRef)
    (program : List InstructionLine) (pe : PEId) (D : Set WordRef)
    (determined : ∀ line ∈ program, LineDeterminedAtChan footprint pe line)
    (s0 s0' : State) (hInit : FilesAgreeOn Dᶜ (s0.peRegisters pe) (s0'.peRegisters pe))
    (hChan : ChanAgree pe s0 s0')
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
  obtain ⟨bank, chan⟩ := execute_agreeOutside_of_determined_chan footprint program pe D
    determined avoids s0 s0' hInit hChan final final' run run'
  exact different (bank w hw)

/-! ## 5. Per-line obligations

### 5.1 `.nop`

A `nop` line only advances the hazard clock, by its own cost, and touches no
channel. -/

/-- **The `nop` step is a clock update.** -/
theorem nop_step_channels (count : {n : Nat // 0 < n}) (wait : Option (Fin 256))
    (pe : PEId) (state next : State) (step : StepTo (.nop count wait) state next) :
    stateChannels pe next =
      { stateChannels pe state with clock := state.hazardClock + count.val } := by
  have executed := stepTo_nop count wait state next step
  obtain ⟨c, hval⟩ : ∃ c, count.val = c + 1 := ⟨count.val - 1, by have := count.property; omega⟩
  rw [hval] at executed ⊢
  simp only [executeNormalizedLine, NormalizedLine.toInstruction?] at executed
  cases wait with
  | none =>
      have accepted : checkParsedTopLine (.nop (c + 1) none) = true :=
        executeIntegerProducerInstructionLine_accepted_of_ok
          (.nop ⟨c + 1, by omega⟩ none) state next executed
      rw [executeIntegerProducerInstructionLine_nop ⟨c + 1, by omega⟩ none state accepted rfl]
        at executed
      simp only [StepResult.ok.injEq] at executed
      rw [← executed, stateChannels_clock]
  | some tag =>
      cases hcomp : state.mvCompletedTags tag with
      | false =>
          rw [show executeIntegerProducerInstructionLine
              (.nop ⟨c + 1, by omega⟩ (some tag)) state = .unknown from
            executeIntegerProducerInstructionLine_wait_pending_unknown
              ⟨c + 1, by omega⟩ tag state
              (executeIntegerProducerInstructionLine_accepted_of_ok
                (.nop ⟨c + 1, by omega⟩ (some tag)) state next executed) hcomp]
            at executed
          simp at executed
      | true =>
          rw [executeIntegerProducerInstructionLine_wait_completed
            ⟨c + 1, by omega⟩ tag state
            (executeIntegerProducerInstructionLine_accepted_of_ok
              (.nop ⟨c + 1, by omega⟩ (some tag)) state next executed) hcomp] at executed
          simp only [StepResult.ok.injEq] at executed
          rw [← executed, stateChannels_clock]

/-- **`nop` lines satisfy the channel-aware contract** at any footprint. -/
theorem nop_lineDeterminedAtChan (footprint : InstructionLine → State → Set WordRef)
    (count : {n : Nat // 0 < n}) (wait : Option (Fin 256)) :
    LineDeterminedAtChan footprint firstPE (.nop count wait) := by
  intro s s' next next' agree chan step step'
  refine ⟨[], ?_, ?_, ?_⟩
  · show next.peRegisters firstPE = commitParsedMaskedWrites (s.peRegisters firstPE) []
    rw [nop_step_peRegisters_frame count wait s next step, commitParsedMaskedWrites_nil]
  · show next'.peRegisters firstPE = commitParsedMaskedWrites (s'.peRegisters firstPE) []
    rw [nop_step_peRegisters_frame count wait s' next' step', commitParsedMaskedWrites_nil]
  · show stateChannels firstPE next = stateChannels firstPE next'
    rw [nop_step_channels count wait firstPE s next step,
      nop_step_channels count wait firstPE s' next' step', chan, chanAgree_clock chan]

/-! ### 5.2 `.mv`

An `mv` line stages block-memory writes and advances the clock by one; every
channel at the observed PE is untouched. -/

/-- `executeParsedMvMemory` leaves every channel untouched. -/
theorem executeParsedMvMemory_channels (pe : PEId) (state next : State)
    (transfer : ParsedMv) (executed : executeParsedMvMemory state transfer = .ok next) :
    stateChannels pe next = stateChannels pe state := by
  unfold executeParsedMvMemory at executed
  cases h : MVSemantics.parsedMvPendingWritesWithDAR? state.blockMemory state.dar transfer with
  | none => rw [h] at executed; simp at executed
  | some writes =>
      rw [h] at executed
      dsimp only at executed
      by_cases isNop : transfer.kind == .nop
      · rw [ite_eq_left isNop] at executed
        cases executed
        rfl
      · rw [ite_eq_right isNop] at executed
        cases executed
        rfl

/-- **The `mv` step is a unit clock update** (with the block-memory staging
invisible to every channel). -/
theorem mv_step_channels (transfer : NormalizedMv) (pe : PEId) (state next : State)
    (step : StepTo (.mv transfer) state next) :
    stateChannels pe next =
      { stateChannels pe state with clock := state.hazardClock + 1 } := by
  have executed := stepTo_mv transfer state next step
  have accepted := executeIntegerProducerInstructionLine_accepted_of_ok
    (.mv transfer) state next executed
  by_cases isNop : transfer.kind == .nop
  · have isNopProp : transfer.kind = .nop := by simpa using isNop
    rw [executeIntegerProducerInstructionLine_mvnop transfer state isNopProp accepted] at executed
    simp only [StepResult.ok.injEq] at executed
    rw [← executed, stateChannels_clock]
  · have notNop : transfer.kind ≠ .nop := by simpa using isNop
    cases memory : executeParsedMvMemory state transfer.toParsed with
    | failure =>
        simp [executeIntegerProducerInstructionLine, accepted, isNop, memory] at executed
    | unknown =>
        simp [executeIntegerProducerInstructionLine, accepted, isNop, memory] at executed
    | ok middle =>
        rw [executeIntegerProducerInstructionLine_mv_transfer_success transfer state middle
          accepted notNop memory] at executed
        simp only [StepResult.ok.injEq] at executed
        rw [← executed, stateChannels_clock]
        have channels := executeParsedMvMemory_channels pe state middle transfer.toParsed memory
        rw [channels]
        have hclock : middle.hazardClock = state.hazardClock :=
          congrArg NonBankChannels.clock channels
        rw [hclock]

/-- **`mv` lines satisfy the channel-aware contract** at any footprint. -/
theorem mv_lineDeterminedAtChan (footprint : InstructionLine → State → Set WordRef)
    (transfer : NormalizedMv) :
    LineDeterminedAtChan footprint firstPE (.mv transfer) := by
  intro s s' next next' agree chan step step'
  refine ⟨[], ?_, ?_, ?_⟩
  · show next.peRegisters firstPE = commitParsedMaskedWrites (s.peRegisters firstPE) []
    rw [executeNormalizedLine_mv_peRegisters transfer s next
        (by simpa [executeNormalizedLine, NormalizedLine.toInstruction?] using
          stepTo_mv transfer s next step),
      commitParsedMaskedWrites_nil]
  · show next'.peRegisters firstPE = commitParsedMaskedWrites (s'.peRegisters firstPE) []
    rw [executeNormalizedLine_mv_peRegisters transfer s' next'
        (by simpa [executeNormalizedLine, NormalizedLine.toInstruction?] using
          stepTo_mv transfer s' next' step'),
      commitParsedMaskedWrites_nil]
  · show stateChannels firstPE next = stateChannels firstPE next'
    rw [mv_step_channels transfer firstPE s next step,
      mv_step_channels transfer firstPE s' next' step', chan, chanAgree_clock chan]

/-! ## 6. The `.pe` constructor: reduction to the executor's prepared write list

A `.pe` line's committed write list at the observed PE is the executor's own
preparation list (`executeIntegerProducerLineAtPEs_prepared`), so determination
of the line reduces to determination of that *prepared list* — the state-general
executor obligation `PEPreparedListCongruent` — plus the channel frame
`PEChannelFrame`.  The reduction below performs the whole executor bridge (the
`4096`-PE walk, the plain-ALU stage identities, and the `next`-state shape); no
part of the `.pe` executor is assumed away. -/

/-- The expression list the per-PE walk is handed for a `.pe` line. -/
def peWalkExpressions (expressions : List NormalizedExpr) : List ParsedExpr :=
  expressions.map NormalizedExpr.toParsed

/-- **The prepared-list congruence residual.**  For a fixed line, two states that
agree on the non-bank channels *and* on the line's bank-word footprint prepare
the **same** write list at the observed PE.

This is exactly the executor read-locality fact that
`ProofsLean/InputDependence.lean` §3 proves for a *single* prepared write
(`prepareParsedMaskedWriteWithForwarding_congr_of_agree`): it has to be lifted
over the line's four cycles, its expression list and the family dispatch of
`prepareParsedIntegerMatrixReadLineCycles`.  The footprint is part of the
hypothesis because the prepared writes read their source operands through it. -/
def PEPreparedListCongruent (footprint : InstructionLine → State → Set WordRef)
    (expressions : List NormalizedExpr) : Prop :=
  ∀ (s s' : State) (w w' : List PreparedParsedMaskedWrite)
      (slots slots' : Forwarding.Slots) (bars bars' : List (Bool × BitVec 12)),
    ChanAgree firstPE s s' →
    FilesAgreeOn (footprint (.pe expressions) s ∪ footprint (.pe expressions) s')
      (s.peRegisters firstPE) (s'.peRegisters firstPE) →
    integerStagePrep s firstPE (peWalkExpressions expressions) = .ok (w, slots, bars) →
    integerStagePrep s' firstPE (peWalkExpressions expressions) = .ok (w', slots', bars') →
    w = w'

/-- **The channel frame residual.**  A line's two successful steps keep the
channels agreed.  `nop` and `mv` discharge it unconditionally
(`nop_lineDeterminedAtChan`, `mv_lineDeterminedAtChan`); for a `.pe` line it is
the executor frame obligation for the walk, the special-ALU stages and the
per-PE forwarding/context updates. -/
def PEChannelFrame (pe : PEId) (line : InstructionLine) : Prop :=
  ∀ (s s' next next' : State), ChanAgree pe s s' →
    StepTo line s next → StepTo line s' next' → ChanAgree pe next next'

/-- **The `.pe` reduction for plain-ALU lines.**  Given the prepared-list
congruence and the channel frame, a `.pe` line all of whose rows are plain
integer ALU rows satisfies the channel-aware contract at *any* footprint.

The proof is the executor bridge: `executeIntegerProducerInstructionLine_pe_
plainIntegerALU_exists` exposes the walk and the `next`-state shape (only the
hazard clock and the turnaround validity flag change after the walk), and
`executeIntegerProducerLineAtPEs_prepared` pins the observed PE's file to the
commit of its own `integerStagePrep` list. -/
theorem plain_pe_lineDeterminedAtChan_of_prepared
    (footprint : InstructionLine → State → Set WordRef)
    (expressions : List NormalizedExpr)
    (plain : (expressions.map NormalizedExpr.toParsed).all
      parsedExprIsPlainIntegerALU = true)
    (prepared : PEPreparedListCongruent footprint expressions)
    (frame : PEChannelFrame firstPE (.pe expressions)) :
    LineDeterminedAtChan footprint firstPE (.pe expressions) := by
  intro s s' next next' agree chan step step'
  have executed := stepTo_pe expressions s next step
  have executed' := stepTo_pe expressions s' next' step'
  have accepted := executeIntegerProducerInstructionLine_accepted_of_ok
    (.pe expressions) s next executed
  have accepted' := executeIntegerProducerInstructionLine_accepted_of_ok
    (.pe expressions) s' next' executed'
  obtain ⟨nextPEs, walk, nextEq⟩ :=
    executeIntegerProducerInstructionLine_pe_plainIntegerALU_exists expressions s next
      accepted plain executed
  obtain ⟨nextPEs', walk', nextEq'⟩ :=
    executeIntegerProducerInstructionLine_pe_plainIntegerALU_exists expressions s' next'
      accepted' plain executed'
  rw [plain_peFilter_eq_self (expressions.map NormalizedExpr.toParsed) plain] at walk walk'
  have floatEmpty := plain_floatFilter_eq_nil (expressions.map NormalizedExpr.toParsed) plain
  obtain ⟨w, slots, bars, prep, commit⟩ :=
    executeIntegerProducerLineAtPEs_prepared (peWalkExpressions expressions)
      (List.finRange 4096) s nextPEs floatEmpty walk (List.nodup_finRange 4096)
      firstPE (by simp [firstPE, firstPE])
  obtain ⟨w', slots', bars', prep', commit'⟩ :=
    executeIntegerProducerLineAtPEs_prepared (peWalkExpressions expressions)
      (List.finRange 4096) s' nextPEs' floatEmpty walk' (List.nodup_finRange 4096)
      firstPE (by simp [firstPE, firstPE])
  have same : w = w' := prepared s s' w w' slots slots' bars bars' chan agree prep prep'
  refine ⟨w, ?_, ?_, frame s s' next next' chan step step'⟩
  · show next.peRegisters firstPE = commitParsedMaskedWrites (s.peRegisters firstPE) w
    rw [nextEq]
    exact commit
  · show next'.peRegisters firstPE = commitParsedMaskedWrites (s'.peRegisters firstPE) w
    rw [nextEq', same]
    exact commit'

/-! ## 7. The new contract excludes the old counterexample

`WriteDetermination.lean` §3 refutes the old contract with two register files
that agree on every bank word but differ in their **mask-register file**.  The
new contract's `ChanAgree` hypothesis is *false* for that pair, which is exactly
why the refutation does not apply any more. -/

theorem writeDetState_peRegisters_files (files : IntegerRegisterFiles) :
    (writeDetState files).peRegisters firstPE = files := rfl

/-- **The old counterexample pair violates the channel hypothesis.** -/
theorem writeDetCounterexample_not_chanAgree :
    ¬ ChanAgree firstPE (writeDetState writeDetFilesA) (writeDetState writeDetFilesB) := by
  intro agree
  exact writeDetFiles_maskRegisters_ne (chanAgree_maskRegisters agree)

/-- The same exclusion in the shape the old refutation used: the two witness
states agree on *every* bank word (`writeDetFiles_agree`), so the old contract's
hypothesis holds at every footprint, while the new contract's channel hypothesis
fails.  A channel-aware contract is therefore not refuted by the witness, and no
`Set WordRef`-valued footprint can substitute for the channels. -/
theorem writeDetCounterexample_excluded :
    (∀ (footprint : InstructionLine → State → Set WordRef),
      FilesAgreeOn (footprint writeDetMaskedLine (writeDetState writeDetFilesA) ∪
          footprint writeDetMaskedLine (writeDetState writeDetFilesB))
        ((writeDetState writeDetFilesA).peRegisters firstPE)
        ((writeDetState writeDetFilesB).peRegisters firstPE)) ∧
      ¬ ChanAgree firstPE (writeDetState writeDetFilesA) (writeDetState writeDetFilesB) := by
  refine ⟨?_, writeDetCounterexample_not_chanAgree⟩
  intro footprint
  exact fun w _ => writeDetFiles_agree w (Set.mem_univ w)

/-! ## 8. Channel frames for the discharged line classes

`PEChannelFrame` is stated as a separate obligation so that the `.pe` reduction
of §6 can name it; for `nop`, `mv` and inert `.pe` lines it is an immediate
corollary of the step shapes proved in §5 and §9. -/

theorem nop_channelFrame (count : {n : Nat // 0 < n}) (wait : Option (Fin 256)) :
    PEChannelFrame firstPE (.nop count wait) := by
  intro s s' next next' chan step step'
  show stateChannels firstPE next = stateChannels firstPE next'
  rw [nop_step_channels count wait firstPE s next step,
    nop_step_channels count wait firstPE s' next' step', chan, chanAgree_clock chan]

theorem mv_channelFrame (transfer : NormalizedMv) :
    PEChannelFrame firstPE (.mv transfer) := by
  intro s s' next next' chan step step'
  show stateChannels firstPE next = stateChannels firstPE next'
  rw [mv_step_channels transfer firstPE s next step,
    mv_step_channels transfer firstPE s' next' step', chan, chanAgree_clock chan]

/-! ## 9. Inert `.pe` lines: the write-list half is discharged

For a `.pe` line all of whose rows are PE-inert (`.noforward`, non-pending
`.wait`, and the five shared-block `.l1bm` forms), the committed write list is
literally `[]` at every PE, so the write-list half of the contract holds
unconditionally.  Only the channel frame remains, and it is the single named
obligation of §6. -/

/-- An inert `.pe` line commits the empty write list to every PE. -/
theorem inert_pe_commitsWrites_nil (expressions : List NormalizedExpr) (state next : State)
    (all : ∀ expression ∈ expressions.map NormalizedExpr.toParsed,
      parsedExprIsPEInertProducer expression = true)
    (step : StepTo (.pe expressions) state next) :
    CommitsWrites firstPE state next [] := by
  show next.peRegisters firstPE =
    commitParsedMaskedWrites (state.peRegisters firstPE) []
  rw [pe_inert_step_peRegisters_frame expressions state next all step,
    commitParsedMaskedWrites_nil]

/-- **Inert `.pe` lines satisfy the channel-aware contract as soon as the channel
frame holds.**  The write-list obligation is discharged here, unconditionally. -/
theorem inert_pe_lineDeterminedAtChan_of_frame
    (footprint : InstructionLine → State → Set WordRef)
    (expressions : List NormalizedExpr)
    (all : ∀ expression ∈ expressions.map NormalizedExpr.toParsed,
      parsedExprIsPEInertProducer expression = true)
    (frame : PEChannelFrame firstPE (.pe expressions)) :
    LineDeterminedAtChan footprint firstPE (.pe expressions) := by
  intro s s' next next' _agree _chan step step'
  exact ⟨[], inert_pe_commitsWrites_nil expressions s next all step,
    inert_pe_commitsWrites_nil expressions s' next' all step',
    frame s s' next next' _chan step step'⟩

/-- The empty `.pe` line is inert. -/
theorem pe_nil_lineDeterminedAtChan_of_frame
    (footprint : InstructionLine → State → Set WordRef)
    (frame : PEChannelFrame firstPE (.pe [])) :
    LineDeterminedAtChan footprint firstPE (.pe []) :=
  inert_pe_lineDeterminedAtChan_of_frame footprint []
    (by intro expression member; simp at member) frame

/-! ## 10. The witness line under the channel-aware contract -/

/-- **The witness line of `WriteDetermination.lean` is not a counterexample any
more.**  The masked constant producer that refutes the old contract is a plain
integer-ALU row, so the `.pe` reduction applies to it verbatim: its contract
obligation is exactly the two named executor residuals, and the mask-register
channel that refuted the old contract is part of `ChanAgree`. -/
theorem writeDetMaskedLine_lineDeterminedAtChan_of_prepared
    (footprint : InstructionLine → State → Set WordRef)
    (prepared : PEPreparedListCongruent footprint [writeDetMaskedNExpr])
    (frame : PEChannelFrame firstPE writeDetMaskedLine) :
    LineDeterminedAtChan footprint firstPE writeDetMaskedLine :=
  plain_pe_lineDeterminedAtChan_of_prepared footprint [writeDetMaskedNExpr]
    writeDetMaskedLine_plain prepared frame

end ProofsLean.MNCore
