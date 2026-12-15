module

public import LeanPcs.Sound.KnowledgeSoundness
public import LeanPcs.Zk.ZeroKnowledge
public import LeanPcs.Complete.Completeness
public import Security.LeanPcsTheorems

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
* `LeanPcs/Complete/` proves completeness (`LeanPcs.completeness`,
  `LeanPcs/Complete/Completeness.lean`).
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
`LeanPcs.completeness : LeanPcs.Completeness` in `LeanPcs/Complete/Completeness.lean` proves the
proposition of `Security/LeanPcsCompleteness.lean`, from `LeanPcs.completenessVcv` and
`LeanPcs.completeness_iff_vcv` in the same file.

`LeanPcs.theorems_hold` proves `LeanPcs.Theorems` (`Security/LeanPcsTheorems.lean`) at the
commit-time extractor and the label simulator, and `LeanPcs.theorems_iff_vcv` states it equivalent
to its form in VCVio's model. The build pins their axioms here, and those of the theorems above at
the end of this file. -/

/-- **Every end theorem of leanPCS**, `Security/LeanPcsTheorems.lean`, at the commit-time extractor
`LeanPcs.Sound.commitTimeExtractor` and the label simulator `LeanPcs.Zk.labelSimulator`. -/
theorem LeanPcs.theorems_hold :
    LeanPcs.Theorems LeanPcs.Sound.commitTimeExtractor LeanPcs.Zk.labelSimulator where
  knowledgeSoundness := LeanPcs.knowledgeSoundness
  completeness := LeanPcs.completeness
  zeroKnowledge := LeanPcs.zeroKnowledge

/-- info: 'LeanPcs.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanPcs.theorems_hold

/-- **The end theorems of leanPCS in VCVio's model**: `LeanPcs.Theorems` holds exactly when its
statements, each read over VCVio's oracle computations (`*Vcv`), do. -/
theorem LeanPcs.theorems_iff_vcv (extractor : LeanPcs.CommitTimeExtractor)
    (simulator : LeanPcs.ZeroKnowledgeSimulator) :
    LeanPcs.Theorems extractor simulator ↔
      (LeanPcs.KnowledgeSoundnessVcv extractor ∧ LeanPcs.CompletenessVcv ∧
        LeanPcs.ZeroKnowledgeVcv simulator) := by
  constructor
  · intro h
    exact ⟨(LeanPcs.knowledgeSoundness_iff_vcv extractor).1 h.knowledgeSoundness,
      LeanPcs.completeness_iff_vcv.1 h.completeness,
      (LeanPcs.zeroKnowledge_iff_vcv simulator).1 h.zeroKnowledge⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(LeanPcs.knowledgeSoundness_iff_vcv extractor).2 h1,
      LeanPcs.completeness_iff_vcv.2 h2, (LeanPcs.zeroKnowledge_iff_vcv simulator).2 h3⟩

/-- info: 'LeanPcs.theorems_iff_vcv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanPcs.theorems_iff_vcv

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

/-- info: 'LeanPcs.completeness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanPcs.completeness

/-- info: 'LeanPcs.completenessVcv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanPcs.completenessVcv

/-- info: 'LeanPcs.completeness_iff_vcv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanPcs.completeness_iff_vcv

end
