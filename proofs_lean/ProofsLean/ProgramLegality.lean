import ProofsLean.HazardTrace
import ProofsLean.ParsedIntegerStep
import ProofsLean.PartialSemantics

/-! Program-level projections for normalized MN-Core instruction rows.
The candidate-domain machine deliberately treats every normalized executable
line sequence as legal. Issue conflicts, runtime hazards, and disabled-unit
errors belong in `step`. `InstructionLine.toParsed` recovers the parsed view
that the issue checker and the executor consume. -/
namespace ProofsLean.MNCore.Issue

open ProofsLean.MNCore.HazardTrace
open ProofsLean.MNCore.PEMemory

/-- Recover the parsed view used by the local issue checker. This carrier
contains executable words only; mask control directives are represented in
the separate control trace. -/
def InstructionLine.toParsed : InstructionLine → ParsedLine
  | .pe expressions => .pe (expressions.map NormalizedExpr.toParsed)
  | .nop count wait => .nop count.val wait
  | .mv transfer => .mv transfer.toParsed

def InstructionLine.toParsedMaskedStatements : InstructionLine →
    List ParsedMaskedSourceStatement
  | .pe expressions =>
      [.issue (.pe (expressions.map NormalizedExpr.toParsed))]
  | .nop count _ => List.replicate count.val (.issue .nop)
  | .mv _ => [.issue .nop]

def InstructionLine.programToParsedMaskedSource
    (program : List InstructionLine) : List ParsedMaskedSourceStatement :=
  program.flatMap InstructionLine.toParsedMaskedStatements

/-- Broad normalized-source domain. `InstructionLine` is already the executable
result type of successful source normalization, so all values of this line type
are admitted here. Operational issue and hazard failures will be represented
by `.failure` in `step` as semantics are connected. -/
noncomputable def _root_.ProofsLean.MNCore.partialMachine : ProofsLean.PartialMachine where
  Line := InstructionLine
  State := Unit
  Input := Unit
  step := fun line _ =>
    if checkParsedTopLine line.toParsed then .unknown else .failure
  legal := fun _ => True
  lineCost := InstructionLine.cost
  positiveCost := InstructionLine.cost_positive

theorem _root_.ProofsLean.MNCore.partialMachine_legal_all
    (program : ProofsLean.MNCore.partialMachine.Program) :
    ProofsLean.MNCore.partialMachine.legal program := by
  trivial

/-- Every executable row emitted by successful source normalization belongs to
the broad machine domain. Zero-cost records and mask controls have no
`InstructionLine` image and are handled by normalization/control lowering. -/
theorem _root_.ProofsLean.MNCore.normalizedExecutableLine_legal
    (source : ParsedLine) (normalized : List NormalizedLine)
    (_success : source.normalizeForSubmission? = some normalized)
    (candidate : NormalizedLine) (_member : candidate ∈ normalized)
    (line : InstructionLine) (emitted : candidate.toInstruction? = some line) :
    ProofsLean.MNCore.partialMachine.legal [line] := by
  exact ProofsLean.MNCore.partialMachine_legal_all [line]

theorem _root_.ProofsLean.MNCore.partialMachine_not_complete :
    ¬ ProofsLean.MNCore.partialMachine.Complete := by
  apply ProofsLean.unknown_prevents_sealing
  refine ⟨InstructionLine.nop ⟨1, by decide⟩ none, (), ?_⟩
  simp [ProofsLean.MNCore.partialMachine, InstructionLine.toParsed,
    checkParsedTopLine, ParsedLine.nopIssueLegalB]

/-- A normalized executable row rejected by the local issue checker is a
known failed step. Accepted rows remain unknown until their value transition
is connected to the whole-machine state. -/
theorem _root_.ProofsLean.MNCore.partialMachine_issue_failure
    (line : InstructionLine) (invalid : checkParsedTopLine line.toParsed = false) :
    ProofsLean.MNCore.partialMachine.step line () = .failure := by
  simp [ProofsLean.MNCore.partialMachine, invalid]

theorem _root_.ProofsLean.MNCore.partialMachine_accepted_issue_unknown
    (line : InstructionLine) (accepted : checkParsedTopLine line.toParsed = true) :
    ProofsLean.MNCore.partialMachine.step line () = .unknown := by
  simp [ProofsLean.MNCore.partialMachine, accepted]

end ProofsLean.MNCore.Issue
