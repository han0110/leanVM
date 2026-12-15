module

public import Security.LeanPcsZeroKnowledge

/-!
# leanPCS: the theorems

Every end statement of leanPCS, one field of `LeanPcs.Theorems` each, defined in the file named
beside it. `Proofs/lean_pcs/LeanPcs.lean` proves `LeanPcs.Theorems` for its commit-time extractor
and its simulator (`LeanPcs.theorems_hold`) with Lean's three axioms.
-/

@[expose] public section

namespace LeanPcs

/-- **The end theorems of leanPCS**, for a commit-time extractor and a zero-knowledge simulator. -/
structure Theorems (extractor : CommitTimeExtractor) (simulator : ZeroKnowledgeSimulator) :
    Prop where
  /-- leanPCS is knowledge sound for the extractor (`LeanPcsSoundness.lean`). -/
  knowledgeSoundness : KnowledgeSoundness extractor
  /-- leanPCS is complete for its honest prover, `honestCommit` and `honestOpen`, on a shape, words
  and a point an adversary querying `π` and `π⁻¹` chooses (`LeanPcsCompleteness.lean`). -/
  completeness : Completeness
  /-- leanPCS is zero knowledge for the simulator, which runs in the programmable
  random-permutation model (`LeanPcsZeroKnowledge.lean`). -/
  zeroKnowledge : ZeroKnowledge simulator

end LeanPcs

end
