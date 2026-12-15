/-
  LeanPcs.Sound.Round

  The verifier messages of the masked lane sum of a level against the round-by-round invariant,
  the batching challenge `ε_i`.
-/

module

public import LeanPcs.Sound.Level
import LeanVM.Protocol.ToArkLib.Whir.Counting

/-!
# The batching challenge

A level opens the claim `μ̃_i + ε_i μ_i` (`rounds`). It is the mask sum `μ̃_i` against the mask
weight and the level's claim `μ_i` against its weights, batched by `ε_i`. Level `0` batches the
caller's claim and the two claims of the commitment, `μ̃_0 + ε_0 y + ε_0² y_0 + ε_0³ y_1`
(`inputClaim`). The rounds of ZOOK Lemma 6.6
then fold the lanes with leanVM's fold rounds (`card_foldEsc_le`), whose fold is the scalar fold.

* `card_batchEsc_le` is the batching step on `TViol`, with `J` claims batched by the powers of
  `ρ`. A tuple of the list that violates one of them satisfies the batched claim at at most
  `J − 1` challenges (`card_powerBatch_eq_zero_le`), as in leanVM's `card_batch_bad_le`.
* `card_batchEsc_zero_le` gives `ε_0` the error `3 L_0 / |E|`, and `card_batchEsc_succ_le` gives
  `ε_i`, `i ≥ 1`, the error `L_i / |E|`.
-/

namespace LeanPcs.Sound

open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound Polynomial Finset

@[expose] public section

variable {n m : ℕ} (κ : ℕ) (dom : Fin n ↪ E) (Q : (Fin m → Bool) → Fin n → E) (a d : ℕ)

/-- The claim of a tuple is linear in the weight. -/
private theorem tclaim_sum {J : ℕ} (c : Fin J → E) (Φ : Fin J → List E → E)
    (U : (Fin m → Bool) → E[X]) :
    tclaim κ (fun r ↦ ∑ k, c k * Φ k r) U = ∑ k, c k * tclaim κ (Φ k) U := by
  simp only [tclaim, claimSum, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

open Classical in
/-- **The batching step.** If every tuple satisfying `B` violates one of the `J` claims
`(Φ_k, σ_k)`, at most `(J − 1) |lst(Q; a, d)|` challenges `ρ` let a tuple of the list satisfying
`B` satisfy the batched claim `(Σ_k ρ^k Φ_k, Σ_k ρ^k σ_k)`. -/
theorem card_batchEsc_le {J : ℕ} (Φ : Fin J → List E → E) (σ : Fin J → E)
    (B : ((Fin m → Bool) → E[X]) → Prop) (hB : ∀ U, B U → ∃ k, tclaim κ (Φ k) U ≠ σ k) :
    (univ.filter fun ρ : E ↦ ¬ TViol κ dom Q (fun r ↦ ∑ k : Fin J, ρ ^ (k : ℕ) * Φ k r)
        (∑ k : Fin J, ρ ^ (k : ℕ) * σ k) a d B).card ≤ (tlist dom Q a d).card * (J - 1) := by
  let L := (tlist dom Q a d).filter fun U ↦ ∃ k, tclaim κ (Φ k) U ≠ σ k
  refine (card_le_card fun ρ hρ ↦ ?_).trans ((card_filter_exists_le L
    (fun U ρ ↦ ∑ k : Fin J, (tclaim κ (Φ k) U - σ k) * ρ ^ (k : ℕ) = 0) fun U hU ↦
      card_powerBatch_eq_zero_le _ ?_).trans (Nat.mul_le_mul_right _ (card_filter_le _ _)))
  · simp only [mem_filter, mem_univ, true_and, TViol, not_forall, not_not] at hρ ⊢
    obtain ⟨U, hU, hag, hb, hc⟩ := hρ
    refine ⟨U, mem_filter.mpr ⟨(mem_tlist _ _ _ _ U).mpr ⟨hU, hag⟩, hB U hb⟩, ?_⟩
    rw [tclaim_sum] at hc
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    simpa only [mul_comm] using hc
  · obtain ⟨k, hk⟩ := (mem_filter.mp hU).2
    exact ⟨k, sub_ne_zero.mpr hk⟩

open Classical in
/-- **The batching challenge of level `0`** (ZOOK Theorem 6.3, specification section 8, row
`eps_0`). At most `3 L_0` challenges `ε` let a tuple of the list that satisfies `B` and violates
the mask claim, the caller's claim or a claim of the commitment satisfy
`μ̃_0 + ε y + ε² y_0 + ε³ y_1`. The error is `3 L_0 / |E|`. -/
theorem card_batchEsc_zero_le (C : ZkCode) {m : ℕ} (Q : (Fin m → Bool) → Fin C.n → E)
    (Φmask Φcaller Φood0 Φood1 : List E → E) (mask value ood0 ood1 : E)
    (B : ((Fin m → Bool) → E[X]) → Prop) :
    (univ.filter fun ε : E ↦ ¬ TViol C.level.logDomain C.dom Q
        (fun r ↦ Φmask r + ε * Φcaller r + ε ^ 2 * Φood0 r + ε ^ 3 * Φood1 r)
        (mask + ε * value + ε ^ 2 * ood0 + ε ^ 3 * ood1) C.A C.deg fun U ↦
          B U ∧ (tclaim C.level.logDomain Φmask U ≠ mask ∨
            tclaim C.level.logDomain Φcaller U ≠ value ∨
              tclaim C.level.logDomain Φood0 U ≠ ood0 ∨
                tclaim C.level.logDomain Φood1 U ≠ ood1)).card ≤ 3 * C.listMax := by
  have hw : ∀ ε : E, (fun r ↦ ∑ k, ε ^ k.val * ![Φmask, Φcaller, Φood0, Φood1] k r) =
      fun r ↦ Φmask r + ε * Φcaller r + ε ^ 2 * Φood0 r + ε ^ 3 * Φood1 r :=
    fun ε ↦ funext fun r ↦ by simp [Fin.sum_univ_succ, add_assoc]
  have hs : ∀ ε : E, ∑ k, ε ^ k.val * ![mask, value, ood0, ood1] k =
      mask + ε * value + ε ^ 2 * ood0 + ε ^ 3 * ood1 :=
    fun ε ↦ by simp [Fin.sum_univ_succ, add_assoc]
  refine (card_le_card fun ε hε ↦ ?_).trans ((card_batchEsc_le C.level.logDomain C.dom Q C.A C.deg
    ![Φmask, Φcaller, Φood0, Φood1] ![mask, value, ood0, ood1] (fun U ↦ B U ∧
      (tclaim C.level.logDomain Φmask U ≠ mask ∨ tclaim C.level.logDomain Φcaller U ≠ value ∨
        tclaim C.level.logDomain Φood0 U ≠ ood0 ∨ tclaim C.level.logDomain Φood1 U ≠ ood1))
      fun U hU ↦ ?_).trans ?_)
  · rw [mem_filter, hw, hs]
    exact mem_filter.mp hε
  · rcases hU.2 with h | h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
  · rw [mul_comm]
    exact Nat.mul_le_mul_left 3 (C.card_tlist_le Q)

open Classical in
/-- **The batching challenge of a later level** (ZOOK Theorem 6.3, specification section 8, row
`eps_i`). At most `L_i` challenges `ε` let a tuple of the list that satisfies `B` and violates
the mask claim or the level's claim satisfy `μ̃_i + ε μ_i`. The error is `L_i / |E|`. -/
theorem card_batchEsc_succ_le (C : ZkCode) {m : ℕ} (Q : (Fin m → Bool) → Fin C.n → E)
    (Φmask Φclaim : List E → E) (mask claim : E) (B : ((Fin m → Bool) → E[X]) → Prop) :
    (univ.filter fun ε : E ↦ ¬ TViol C.level.logDomain C.dom Q
        (fun r ↦ Φmask r + ε * Φclaim r) (mask + ε * claim) C.A C.deg fun U ↦
          B U ∧ (tclaim C.level.logDomain Φmask U ≠ mask ∨
            tclaim C.level.logDomain Φclaim U ≠ claim)).card ≤ C.listMax := by
  have hw : ∀ ε : E, (fun r ↦ ∑ k, ε ^ k.val * ![Φmask, Φclaim] k r) =
      fun r ↦ Φmask r + ε * Φclaim r := fun ε ↦ funext fun r ↦ by
    simp [Fin.sum_univ_succ]
  have hs : ∀ ε : E, ∑ k, ε ^ k.val * ![mask, claim] k = mask + ε * claim :=
    fun ε ↦ by simp [Fin.sum_univ_succ]
  refine (card_le_card fun ε hε ↦ ?_).trans ((card_batchEsc_le C.level.logDomain C.dom Q C.A C.deg
    ![Φmask, Φclaim] ![mask, claim] (fun U ↦ B U ∧ (tclaim C.level.logDomain Φmask U ≠ mask ∨
      tclaim C.level.logDomain Φclaim U ≠ claim)) fun U hU ↦ ?_).trans ?_)
  · rw [mem_filter, hw, hs]
    exact mem_filter.mp hε
  · rcases hU.2 with h | h
    exacts [⟨0, h⟩, ⟨1, h⟩]
  · simpa using C.card_tlist_le Q

end

end LeanPcs.Sound
