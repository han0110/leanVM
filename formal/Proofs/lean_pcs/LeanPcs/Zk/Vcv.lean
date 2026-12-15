/-
  LeanPcs.Zk.Vcv

  The experiments of zero knowledge and the zero-knowledge statement in VCVio.
-/

module

public import LeanPcs.Zk.Games.Label

/-!
# leanPCS's zero knowledge in VCVio

The statement's experiments (`Security/LeanPcsZeroKnowledge.lean`) are over its own models
(`Rpm.Comp` and `Rpm.ProgrammingComp`, probabilities in `Rat`). Here they are read in VCVio and run
against VCVio's lazy permutation (`Common.runWithRandomPermutation`) and its programmable form
(`Zk.progGame`), with bounds in `ℝ≥0∞`, each named with the suffix `Vcv`.
`LeanPcs/Zk/ZeroKnowledge.lean` proves the statement's form from them (`zeroKnowledge_iff_vcv`).

* `zeroKnowledgeRealExperimentVcv`: the real experiment against the lazy permutation.
* `zeroKnowledgeIdealExperimentVcv`: the ideal experiment against the programmable permutation.
* `ZeroKnowledgeVcv`: the probabilities of `true` in the two experiments differ by at most
  `zeroKnowledgeBoundVcv Q`.
-/

namespace LeanPcs

open LeanPcs.Zk OracleComp
open scoped ENNReal

@[expose] public section

/-- **The real experiment**, in VCVio (`zeroKnowledgeRealExperiment`'s), run against the lazily
sampled permutation. -/
noncomputable def zeroKnowledgeRealExperimentVcv
    (adversary : ZeroKnowledgeAdversary) : ProbComp Bool :=
  Common.runWithRandomPermutation
    (Rpm.toOracleComp (zeroKnowledgeRealExperiment adversary))

/-- **The ideal experiment**, in VCVio (`zeroKnowledgeIdealExperiment`'s), run against the lazily
sampled permutation with programming. -/
noncomputable def zeroKnowledgeIdealExperimentVcv
    (simulator : ZeroKnowledgeSimulator) (adversary : ZeroKnowledgeAdversary) :
    ProbComp Bool :=
  progGame (toProgOracle (zeroKnowledgeIdealExperiment simulator adversary))

/-- The zero-knowledge bound in `ℝ≥0∞` (`zeroKnowledgeBound`'s). -/
noncomputable def zeroKnowledgeBoundVcv (Q : ℕ) : ℝ≥0∞ :=
  8 * ((Q : ℝ≥0∞) + 2 ^ 34) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 384

/-- **Zero knowledge in the programmable random-permutation model**, in VCVio
(`ZeroKnowledge`'s). For an adversary of at most `Q` calls (`QueriesAtMost`), the probability of
`true` in each experiment is at most the one in the other plus `zeroKnowledgeBoundVcv Q`. -/
def ZeroKnowledgeVcv (simulator : ZeroKnowledgeSimulator) : Prop :=
  ∀ (adversary : ZeroKnowledgeAdversary) (Q : ℕ), adversary.QueriesAtMost Q →
    Pr{let b ← zeroKnowledgeRealExperimentVcv adversary}[b = true] ≤
        Pr{let b ← zeroKnowledgeIdealExperimentVcv simulator adversary}[b = true] +
          zeroKnowledgeBoundVcv Q ∧
      Pr{let b ← zeroKnowledgeIdealExperimentVcv simulator adversary}[b = true] ≤
        Pr{let b ← zeroKnowledgeRealExperimentVcv adversary}[b = true] +
          zeroKnowledgeBoundVcv Q

end

end LeanPcs
