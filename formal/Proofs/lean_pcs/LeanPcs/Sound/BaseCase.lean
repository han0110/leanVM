/-
  LeanPcs.Sound.BaseCase

  The base case of the last level against the round-by-round invariant: the combination `γ*`
  and the spot checks.
-/

module

public import LeanPcs.Sound.Switch
public import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.LineToAffine
public import LeanVM.Protocol.Whir.Sound.FoldRound
import LeanVM.Protocol.ToArkLib.Whir.Counting
import LeanVM.Protocol.ToArkLib.Whir.Fold

/-!
# The base case

ZOOK Construction 7.2 at the last level `L`, the specification's section 5.2. After the fold
rounds the verifier holds the folded word `C` and the claim `(Φ, σ)`. The oracle also holds the
symbol `g(x)` of the mask lane `g` at each row. The prover sends `μ*`, the verifier draws `γ*`, the
prover sends `(f*, r*, s*, v*) = g + γ* (f̄, r̄, s̄, v̄)` in storage order, and the verifier checks
the target `Σ_e Φ(position e) (f*, r*, s*, v*)_e = μ* + γ* σ` and
`P_(f*, r*, s*, v*)(x_w) = g(x_w) + γ* C(w)` at the spot positions.

* `card_baseEsc_le` bounds the `γ*` after which the invariant fails for the word `g + γ* C`
  (ZOOK Lemma 7.4). It is the line of `(g, g + C)` (`exists_pair_of_lineExact`) with one root
  for each pair of the list.
-/

namespace LeanPcs.Sound

open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound LeanVM.Protocol.EndToEnd
  Polynomial Finset

@[expose] public section

variable (C : ZkCode)

/-- The pull-back of a predicate through the combination `g + γ* C`: every pair `(P, Q)` of
degree at most `dim_L − 1` that agrees with `(g, g + C)` on the agreement set satisfies `B` at
`Q − P`. -/
def basePullT (baseCaseMask Cw : Fin C.n → E) (γ : E) (B : ((Fin 0 → Bool) → E[X]) → Prop)
    (U : (Fin 0 → Bool) → E[X]) : Prop :=
  ∀ P Q, DegLE C.deg P → DegLE C.deg Q →
    agreeT C.dom U (fun _ v ↦ baseCaseMask v + γ * Cw v) ⊆
      agreeT C.dom P (fun _ ↦ baseCaseMask) ∩ agreeT C.dom Q (fun _ v ↦ baseCaseMask v + Cw v) →
    B (Q - P)

/-- The claim of a tuple is linear in the tuple. -/
private theorem tclaim_line (κ : ℕ) (Φ : List E → E) (P Q : (Fin 0 → Bool) → E[X]) (a b : E) :
    tclaim κ Φ (fun u ↦ a • P u + b • Q u) = a * tclaim κ Φ P + b * tclaim κ Φ Q := by
  simp only [tclaim, claimSum, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mul_add, sum_add_distrib]
  simp only [Finset.mul_sum]
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring)
    (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring)

/-- The claim of a difference of tuples. -/
private theorem tclaim_sub (κ : ℕ) (Φ : List E → E) (P Q : (Fin 0 → Bool) → E[X]) :
    tclaim κ Φ (fun u ↦ P u - Q u) = tclaim κ Φ P - tclaim κ Φ Q := by
  simp only [tclaim, claimSum, map_sub, Pi.sub_apply, mul_sub, sum_sub_distrib]

open Classical in
/-- **The combination `γ*` of the base case** (ZOOK Lemma 7.4, specification section 8, row
`gamma*`). From the invariant at `(A_L, dim_L − 1)` for the folded word `C` and the claim
`(Φ, σ)`, and exact line agreement at `A_L` with at most `B_L` exceptional challenges, at most
`⌊B_L⌋ + L_L` challenges `γ*` let a polynomial close to `g + γ* C` that satisfies the pull-back
`basePullT` of `B` meet `μ* + γ* σ`. The claim of a pair of the list is linear in `γ*`, so it
meets the target at most once. The error is `(⌊B_L⌋ + L_L) / |E|`. -/
theorem card_baseEsc_le {Bexc : ℝ}
    (hline : ReedSolomon.LineExactAgreementBound C.dom (C.deg + 1) C.A Bexc) {Cw : Fin C.n → E}
    {Φ : List E → E} {σ : E} {B : ((Fin 0 → Bool) → E[X]) → Prop}
    (hviol : TViol C.level.logDomain C.dom (fun _ ↦ Cw) Φ σ C.A C.deg B)
    (baseCaseMask : Fin C.n → E) (mask : E) :
    (univ.filter fun γ : E ↦ ¬ TViol C.level.logDomain C.dom (fun _ v ↦ baseCaseMask v + γ * Cw v) Φ
        (mask + γ * σ) C.A C.deg (basePullT C baseCaseMask Cw γ B)).card ≤ ⌊Bexc⌋₊ + C.listMax := by
  -- The pair `(g, g + C)` as a word on one lane variable.
  set W : (Fin 1 → Bool) → Fin C.n → E :=
    fun v x ↦ if v 0 then baseCaseMask x + Cw x else baseCaseMask x
  obtain ⟨ex, hex, hgood⟩ := exists_pair_of_lineExact C.dom hline
    (fun _ : Fin 0 → Bool ↦ baseCaseMask) (fun _ x ↦ baseCaseMask x + Cw x)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_zero, one_mul] at hex
  set L := (tlist C.dom W C.A C.deg).filter fun T ↦
    B fun u ↦ T (Fin.cons true u) - T (Fin.cons false u)
  have hroot : ∀ T ∈ L, (univ.filter fun γ : E ↦
      (1 - γ) * tclaim C.level.logDomain Φ (fun u ↦ T (Fin.cons false u)) +
        γ * tclaim C.level.logDomain Φ (fun u ↦ T (Fin.cons true u)) = mask + γ * σ).card ≤ 1 := by
    intro T hT
    obtain ⟨hTl, hb⟩ := mem_filter.mp hT
    obtain ⟨hd, hag⟩ := (mem_tlist _ _ _ _ _).mp hTl
    -- The difference of the halves is close to `C`, so it violates the running claim.
    have hne : tclaim C.level.logDomain Φ (fun u ↦ T (Fin.cons true u)) -
        tclaim C.level.logDomain Φ (fun u ↦ T (Fin.cons false u)) ≠ σ := by
      rw [← tclaim_sub]
      refine hviol _ (fun u ↦ (natDegree_sub_le _ _).trans (max_le (hd _) (hd _)))
        (hag.trans (card_le_card fun x hx ↦ ?_)) hb
      simp only [mem_agreeT] at hx ⊢
      intro u
      rw [eval_sub, hx, hx]
      simp [W]
    refine card_le_one.mpr fun α hα α' hα' ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hα hα'
    have h : (α - α') * (tclaim C.level.logDomain Φ (fun u ↦ T (Fin.cons true u)) -
        tclaim C.level.logDomain Φ (fun u ↦ T (Fin.cons false u)) - σ) = 0 := by
      linear_combination hα - hα'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne))
  refine (card_le_card fun γ hγ ↦ ?_).trans ((card_union_le _ _).trans
    (Nat.add_le_add hex ((card_filter_exists_le L _ hroot).trans ?_)))
  · -- A bad challenge is exceptional, or a root of a pair of the list.
    rw [mem_union]
    by_cases hγex : γ ∈ ex
    · exact Or.inl hγex
    refine Or.inr ?_
    simp only [mem_filter, mem_univ, true_and, TViol, not_forall, not_not] at hγ ⊢
    obtain ⟨U, hU, hag, hT, hc⟩ := hγ
    obtain ⟨P₀, P₁, hP₀, hP₁, hUeq, hS⟩ := hgood γ hγex U _ hag
      (fun u ↦ by exact_mod_cast degree_lt_of_natDegree_le (hU u))
      (fun u x hx ↦ by rw [(mem_agreeT _ _ _ _).mp hx u]; ring)
    have hd₀ : DegLE C.deg P₀ := fun u ↦ by have := natDegree_le_of_degree_lt (hP₀ u); omega
    have hd₁ : DegLE C.deg P₁ := fun u ↦ by have := natDegree_le_of_degree_lt (hP₁ u); omega
    have hsub : agreeT C.dom U (fun _ v ↦ baseCaseMask v + γ * Cw v) ⊆
        agreeT C.dom P₀ (fun _ ↦ baseCaseMask) ∩
          agreeT C.dom P₁ (fun _ v ↦ baseCaseMask v + Cw v) := fun x hx ↦
      mem_inter.mpr ⟨(mem_agreeT _ _ _ _).mpr fun u ↦ (hS u x hx).1,
        (mem_agreeT _ _ _ _).mpr fun u ↦ (hS u x hx).2⟩
    have hjoin : agreeT C.dom U (fun _ v ↦ baseCaseMask v + γ * Cw v) ⊆
        agreeT C.dom (joinT P₀ P₁) W := fun x hx ↦ by
      have h := mem_inter.mp (hsub hx)
      rw [agreeT_joinT, mem_inter, mem_agreeT, mem_agreeT]
      exact ⟨fun u ↦ by simpa [W] using (mem_agreeT _ _ _ _).mp h.1 u,
        fun u ↦ by simpa [W] using (mem_agreeT _ _ _ _).mp h.2 u⟩
    have h0 : (fun u ↦ joinT P₀ P₁ (Fin.cons false u)) = P₀ := funext (joinT_false P₀ P₁)
    have h1 : (fun u ↦ joinT P₀ P₁ (Fin.cons true u)) = P₁ := funext (joinT_true P₀ P₁)
    refine ⟨joinT P₀ P₁, mem_filter.mpr ⟨(mem_tlist _ _ _ _ _).mpr
      ⟨degLE_joinT hd₀ hd₁, hag.trans (card_le_card hjoin)⟩, ?_⟩, ?_⟩
    · simp only [joinT_false, joinT_true]
      exact hT P₀ P₁ hd₀ hd₁ hsub
    · rw [h0, h1, ← tclaim_line, ← hc]
      exact congrArg _ (funext fun u ↦ by
        rw [hUeq u, smul_eq_C_mul, smul_eq_C_mul, map_sub, map_one])
  · rw [mul_one]
    exact (card_filter_le _ _).trans (C.card_tlist_le W)

end

end LeanPcs.Sound
