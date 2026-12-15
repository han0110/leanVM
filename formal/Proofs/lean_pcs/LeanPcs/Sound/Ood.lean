/-
  LeanPcs.Sound.Ood

  A union bound over the pairs of a finite set, which counts the out-of-domain collisions of a
  level's list.
-/

module

public import LeanVM.Protocol.ToArkLib.Whir.Ood

/-!
# A union bound over the pairs of a finite set

`card_filter_collision_le` is the union bound of leanVM's `card_ood_collision_le`
(`LeanVM/Protocol/ToArkLib/Whir/Ood.lean`) for any finite set of points, any answer map and any
count for one pair.
-/

namespace LeanPcs.Sound

open Finset CompPoly CMlPolynomialEval

@[expose] public section

/-- **A union over the pairs of a finite set.** If two distinct members of `L` have the same answer
at at most `N` points of `T`, at most `C(|L|, 2) N` points of `T` have two distinct members with
the same answer. -/
theorem card_filter_collision_le {X P Y : Type*} [DecidableEq Y] (L : Finset X) (T : Finset P)
    (ans : P → X → Y) [DecidablePred fun p ↦ ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ ans p a = ans p b]
    {N : ℕ} (h : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (T.filter fun p ↦ ans p a = ans p b).card ≤ N) :
    (T.filter fun p ↦ ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ ans p a = ans p b).card ≤
      L.card.choose 2 * N := by
  classical
  let bad : Finset X → Finset P := fun Q ↦ T.filter fun p ↦ ∀ a ∈ Q, ∀ b ∈ Q, ans p a = ans p b
  calc
    _ ≤ ((L.powersetCard 2).biUnion bad).card := by
      refine Finset.card_le_card fun p hp ↦ ?_
      simp only [Finset.mem_filter] at hp
      obtain ⟨hpT, a, ha, b, hb, hne, heq⟩ := hp
      refine Finset.mem_biUnion.mpr ⟨{a, b}, ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        exact ⟨Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb), Finset.card_pair hne⟩
      · simp only [bad, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨hpT, ?_⟩
        rintro a' (rfl | rfl) b' (rfl | rfl) <;> simp [heq]
    _ ≤ ∑ Q ∈ L.powersetCard 2, (bad Q).card := Finset.card_biUnion_le
    _ ≤ ∑ _Q ∈ L.powersetCard 2, N := by
      refine Finset.sum_le_sum fun Q hQ ↦ ?_
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hQ
      obtain ⟨a, b, hne, rfl⟩ := Finset.card_eq_two.mp hcard
      refine (Finset.card_le_card fun p hp ↦ ?_).trans
        (h a (hsub (by simp)) b (hsub (by simp)) hne)
      simp only [bad, Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2 a (by simp) b (by simp)⟩
    _ = _ := by rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]

end

end LeanPcs.Sound
