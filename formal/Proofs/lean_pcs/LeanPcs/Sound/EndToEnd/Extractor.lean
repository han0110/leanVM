/-
  LeanPcs.Sound.EndToEnd.Extractor

  The commit-time extractor of leanPCS, on the calls of the commit stage.
-/

module

public import LeanPcs.Sound.EndToEnd.Assemble
public import LeanVM.Protocol.Compile.Rom.Extract
public import LeanVM.Protocol.Extraction.Extractor
public import Security.LeanPcsSoundness

/-!
# The commit-time extractor

`commitTimeExtractor shape commitment transcript` reads the calls of the commit stage
(`recordedCommitStage`) and nothing else, as leanVM's `transcriptExtractorASWithHash` reads the
adversary's transcript.

* The word of the root of level `0` is extracted (`Rom.extract`) through the Keccak-256 evaluations
  of the calls of the transcript (`lookupEvaluation (keccakEvaluationsOfTranscript …)`).
* The out-of-domain points `z^(0)`, `z^(1)` are the public derivation of the root
  (`oodPointsWith`) with each call of `π` answered by the next of the last `2 n` calls, which must
  be forward calls at the same input (`replayCalls`). These are the calls of the commit stage's
  own derivation.
* The table is the one that `(y_0, y_1)` picks at these points (`ZkCode.pick`), as a table of
  `2^n` words.
-/

namespace LeanPcs.Sound

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanPcs.Params

@[expose] public section

/-- A call of the statement's model as a call of `Common`'s. -/
def queryToCommon : Rpm.PermutationQuery → Common.PermutationQuery KeccakState
  | .forward x => .forward x
  | .inverse y => .inverse y

/-- The calls of the permutation in a log with their answers, oldest first, its coins left out
(leanVM's `permutationQueries`). -/
def permutationCalls (transcript : Rpm.Log) : List (Rpm.PermutationQuery × KeccakState) :=
  transcript.filterMap fun
    | ⟨.coin _, _⟩ => none
    | ⟨.permutation q, y⟩ => some (q, y)

/-- **The permutation that replays recorded calls**: the answer of the next call, if it is a
forward call at the same input. -/
def replayCalls (s : KeccakState) :
    StateT (List (Rpm.PermutationQuery × KeccakState)) Option KeccakState := do
  match ← get with
  | (.forward x, y) :: rest => if x = s then set rest *> pure y else failure
  | _ => failure

/-- **The commit-time extractor.** The word of the root through the Keccak-256
evaluations of the transcript, the out-of-domain points of the root from the last `2 n` calls, and
the table that `(y_0, y_1)` picks there, if level `0` has `n` variables. -/
noncomputable def commitTimeExtractor : CommitTimeExtractor :=
  fun shape commitment transcript ↦ do
    let C := code0 shape
    let calls := permutationCalls transcript
    let H := lookupEvaluation (keccakEvaluationsOfTranscript
      (calls.map fun e ↦ (queryToCommon e.1, e.2)))
    let ((z0, z1), _) ← (oodPointsWith replayCalls shape commitment.root).run
      (calls.drop (calls.length - 2 * shape.n))
    if h : z0.length = C.level.fold + C.level.mainVars ∧
        z1.length = C.level.fold + C.level.mainVars ∧ C.level.fold + C.level.mainVars = shape.n then
      let W := Rom.extract H commitment.root C.level.logDomain (2 ^ C.level.fold)
      (C.pick W (⟨z0.toArray, by simpa using h.1⟩, ⟨z1.toArray, by simpa using h.2.1⟩)
        (commitment.oodValues.1, commitment.oodValues.2)).map fun f ↦ h.2.2 ▸ f
    else none

end

end LeanPcs.Sound
