/-
  LeanPcs.ToVCVio.Coins

  The model's coins read in VCVio, copied from `Rpm.SufCma.toOracleComp_toComp` of
  `formal/common/Common/SufCmaRpm.lean` at commit `bc46fecb21`, in the namespace `Rpm.Coins`.
-/

module

public import Common.Probability
public import Security.LeanPcsCompleteness

@[expose] public section

/-!
# The model's coins in VCVio

Coins asked of the model (`Rpm.Coins.toComp`), read in VCVio, are VCVio's coins
(`Rpm.Coins.toOracleComp_toComp`).
-/

open OracleComp OracleSpec

namespace Rpm.Coins

/-- **Coins asked of the model, read in VCVio, are VCVio's coins.** -/
theorem toOracleComp_toComp {α : Type} (c : Coins α) :
    toOracleComp c.toComp = liftM c.toProbComp := by
  induction c with
  | pure a => rfl
  | query n k ih =>
    simp only [Coins.toComp, Free.interp_query, toOracleComp_bind] at ih ⊢
    simp only [ih, Coins.toProbComp_query, liftM_bind]
    rfl

end Rpm.Coins
