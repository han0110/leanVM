/-
  LeanPcs.ToVCVio.QueryCost

  Worst-case query costs, copied with their names at commit `bc46fecb21`:
  `QueryCostAtMost.of_bind` from `formal/common/Common/Rerun.lean` and `mapM_cost` from
  `formal/common/Common/CostCombinators.lean`.
-/

module

public import Common.QueryCost

@[expose] public section

/-!
# Worst-case query costs

A prefix of a computation weighs at most the computation (`QueryCostAtMost.of_bind`), and `mapM`
makes the calls of its steps (`mapM_cost`).
-/

open OracleComp OracleSpec

namespace Common

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → ℕ}

/-- **A prefix weighs at most the computation.** -/
theorem QueryCostAtMost.of_bind {ι' : Type} {spec : OracleSpec.{0, 0} ι'} {α β : Type}
    {X : OracleComp spec α} {f : α → OracleComp spec β} {w : ι' → ℕ} {Q : ℕ}
    (h : QueryCostAtMost (X >>= f) w Q) : QueryCostAtMost X w Q := by
  induction X using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [bind_assoc, isWeightBound_query_bind_iff] at h
    rw [isWeightBound_query_bind_iff]
    exact ⟨h.1, fun u ↦ ih u (h.2 u)⟩

/-- `mapM` makes the calls of its steps. -/
theorem mapM_cost {α β : Type} (f : α → OracleComp spec β) (b : ℕ) (h : ∀ x, QueryCostAtMost (f x) w b) :
    ∀ l : List α, QueryCostAtMost (l.mapM f) w (l.length * b)
  | [] => by
    rw [List.mapM_nil]
    exact isWeightBound_pure _ _ _
  | x :: l => by
    rw [List.mapM_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact (h x).bind fun _ ↦ ((mapM_cost f b h l).bind fun _ ↦ isWeightBound_pure _ w 0).mono le_rfl

end Common
