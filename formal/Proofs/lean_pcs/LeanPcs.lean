module

public import LeanPcs.Sound.KnowledgeSoundness
public import LeanPcs.Zk.ZeroKnowledge

public section

/-!
# leanPCS's proofs

The proofs of the end statements of leanPCS (`Security/LeanPcsSoundness.lean`,
`Security/LeanPcsCompleteness.lean`, `Security/LeanPcsZeroKnowledge.lean`), in the
random-permutation model.

* `LeanPcs/Sound/` proves knowledge soundness (`LeanPcs.knowledgeSoundness`,
  `LeanPcs/Sound/KnowledgeSoundness.lean`) for the commit-time extractor
  (`LeanPcs.Sound.commitTimeExtractor`).
* `LeanPcs/Zk/` proves zero knowledge (`LeanPcs.zeroKnowledge`, `LeanPcs/Zk/ZeroKnowledge.lean`)
  for the label simulator (`LeanPcs.Zk.labelSimulator`).
* `LeanPcs/Model/` holds the whole-vector form of the statement's verifier and prover, which the
  proofs above read, and proves that the statement equals it (`LeanPcs/Model/VerifierEq.lean`,
  `LeanPcs/Model/ProverEq.lean`).
-/

/-! ## The end theorems

`LeanPcs.knowledgeSoundness : LeanPcs.KnowledgeSoundness LeanPcs.Sound.commitTimeExtractor` in
`LeanPcs/Sound/KnowledgeSoundness.lean` proves the proposition of `Security/LeanPcsSoundness.lean`,
from `LeanPcs.knowledgeSoundnessVcv` and `LeanPcs.knowledgeSoundness_iff_vcv` in the same file.
`LeanPcs.zeroKnowledge : LeanPcs.ZeroKnowledge LeanPcs.Zk.labelSimulator` in
`LeanPcs/Zk/ZeroKnowledge.lean` proves the proposition of `Security/LeanPcsZeroKnowledge.lean`,
from `LeanPcs.zeroKnowledgeVcv` and `LeanPcs.zeroKnowledge_iff_vcv` in the same file.
The axioms are pinned at the end of this file. -/

/-! The build fails if a front-page theorem's axiom footprint ever grows beyond Lean's three
standard axioms. -/

/-- info: 'LeanPcs.knowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanPcs.knowledgeSoundness

/-- info: 'LeanPcs.knowledgeSoundnessVcv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanPcs.knowledgeSoundnessVcv

/-- info: 'LeanPcs.knowledgeSoundness_iff_vcv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanPcs.knowledgeSoundness_iff_vcv

/-- info: 'LeanPcs.zeroKnowledge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanPcs.zeroKnowledge

/-- info: 'LeanPcs.zeroKnowledgeVcv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanPcs.zeroKnowledgeVcv

/-- info: 'LeanPcs.zeroKnowledge_iff_vcv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanPcs.zeroKnowledge_iff_vcv

end
