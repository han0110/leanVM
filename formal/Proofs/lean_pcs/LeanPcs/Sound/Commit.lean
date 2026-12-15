/-
  LeanPcs.Sound.Commit

  The commitment's two out-of-domain values. It counts the points `(z^(0), z^(1))` at which two
  members of the level-0 list with different tables give the same values.
-/

module

public import LeanPcs.Sound.Level
public import LeanPcs.Sound.Ood
public import LeanVM.Protocol.Whir.Sound.Novel
import LeanVM.Protocol.Whir.Sound.Spec

/-!
# The commitment's values

ZOOK Lemma 9.1 on the table `f` of the words, the specification's section 8, row `z^(0), z^(1)`.
The commitment holds the values `y_0 = mle(f)(z^(0))` and `y_1 = mle(f)(z^(1))` of the words of
level `0` at the two points that its root fixes (`ZkCode.oodValues`). Two tables `g ≠ g'` give the
same value at a zero of the nonzero multilinear extension `mle(g − g')`, at most `n |E|^(n−1)`
points of `E^n`, so the same two values at most `(n |E|^(n−1))²` pairs of points. Members with the
same table count as one.

* `card_ood2_eq_le` bounds one pair of tables by `(n |E|^(n−1))²` of the `|E|^(2n)` pairs of points.
* `card_ood2_collision_le` is the union over the pairs of distinct tables of a finite set.
* `card_commitOod_le` bounds the list of a level-0 word by `C(L_0, 2) (n |E|^(n−1))²` pairs of
  points, the error `C(L_0, 2) n² / |E|²`.
* `inputW` is the lane weights of level `0` of a claim at a point `z`, `eq(z, c 2^k_0 + u)` on
  main cell `c` of lane `u`. Its claim against a tuple is `mle(f)(z)` (`tclaim_inputW`).
-/

namespace LeanPcs.Sound

open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound Finset CompPoly
  CMlPolynomialEval LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd Polynomial

@[expose] public section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **One pair of tables at two points.** Two distinct tables `g ≠ g'` on `κ` variables have the
same values at both points of at most `(κ |F|^(κ − 1))²` pairs of points. -/
theorem card_ood2_eq_le {κ : ℕ} {g g' : CMlPolynomialEval F κ} (hne : g ≠ g') :
    (univ.filter fun p : Vector F κ × Vector F κ ↦
        (evalMle g p.1, evalMle g p.2) = (evalMle g' p.1, evalMle g' p.2)).card ≤
      (κ * Fintype.card F ^ (κ - 1)) ^ 2 := by
  classical
  have hsub : (univ.filter fun p : Vector F κ × Vector F κ ↦
      (evalMle g p.1, evalMle g p.2) = (evalMle g' p.1, evalMle g' p.2)) ⊆
      (univ.filter fun z : Vector F κ ↦ evalMle g z = evalMle g' z) ×ˢ
        (univ.filter fun z : Vector F κ ↦ evalMle g z = evalMle g' z) := fun p hp ↦ by
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hp
    simp [hp]
  refine (card_le_card hsub).trans ?_
  rw [card_product, sq]
  exact Nat.mul_le_mul (card_evalMle_eq_le hne) (card_evalMle_eq_le hne)

/-- **The tables of a finite set at two points.** For a finite set `L` with tables `table` on `κ`
variables, at most `C(|L|, 2) (κ |F|^(κ − 1))²` pairs of points give two members with different
tables the same values. -/
theorem card_ood2_collision_le {X : Type*} {κ : ℕ} (L : Finset X)
    (table : X → CMlPolynomialEval F κ)
    [DecidablePred fun p : Vector F κ × Vector F κ ↦ ∃ U ∈ L, ∃ U' ∈ L, table U ≠ table U' ∧
      (evalMle (table U) p.1, evalMle (table U) p.2) =
        (evalMle (table U') p.1, evalMle (table U') p.2)] :
    (univ.filter fun p : Vector F κ × Vector F κ ↦ ∃ U ∈ L, ∃ U' ∈ L, table U ≠ table U' ∧
        (evalMle (table U) p.1, evalMle (table U) p.2) =
          (evalMle (table U') p.1, evalMle (table U') p.2)).card ≤
      L.card.choose 2 * (κ * Fintype.card F ^ (κ - 1)) ^ 2 := by
  classical
  have h := card_filter_collision_le (L.image table) univ
    (fun (p : Vector F κ × Vector F κ) (a : CMlPolynomialEval F κ) ↦
      (evalMle a p.1, evalMle a p.2))
    (N := (κ * Fintype.card F ^ (κ - 1)) ^ 2) fun a _ b _ hab ↦ card_ood2_eq_le hab
  refine (card_le_card fun p hp ↦ ?_).trans (h.trans (Nat.mul_le_mul_right _
    (Nat.choose_le_choose 2 card_image_le)))
  simp only [mem_filter, mem_univ, true_and] at hp ⊢
  obtain ⟨U, hU, U', hU', hne, heq⟩ := hp
  exact ⟨table U, mem_image_of_mem _ hU, table U', mem_image_of_mem _ hU', hne, heq⟩

/-- **The commitment's values** of a level-0 tuple at the points `(z^(0), z^(1))`,
`(mle(f)(z^(0)), mle(f)(z^(1)))`. -/
noncomputable def ZkCode.oodValues (C : ZkCode) (U : (Fin C.level.fold → Bool) → E[X])
    (p : Vector E (C.level.fold + C.level.mainVars) × Vector E (C.level.fold + C.level.mainVars)) :
    E × E :=
  (evalMle (C.tableOf U) p.1, evalMle (C.tableOf U) p.2)

open Classical in
/-- **The commitment's values** (ZOOK Lemma 9.1, specification section 8, row `z^(0), z^(1)`). For
any level-0 word, at most `C(L_0, 2) (n |E|^(n−1))²` of the `|E|^(2n)` pairs of points
`(z^(0), z^(1))`, `n = k_0 + μ_0`, give two members of its list with different tables the same
values. The error is `C(L_0, 2) n² / |E|²`. -/
theorem card_commitOod_le (C : ZkCode) (Q : (Fin C.level.fold → Bool) → Fin C.n → E) :
    (univ.filter fun p : Vector E (C.level.fold + C.level.mainVars) ×
          Vector E (C.level.fold + C.level.mainVars) ↦
        ∃ U ∈ tlist C.dom Q C.A C.deg, ∃ U' ∈ tlist C.dom Q C.A C.deg,
          C.tableOf U ≠ C.tableOf U' ∧ C.oodValues U p = C.oodValues U' p).card ≤
      C.listMax.choose 2 * ((C.level.fold + C.level.mainVars) *
        Fintype.card E ^ (C.level.fold + C.level.mainVars - 1)) ^ 2 :=
  (card_ood2_collision_le (tlist C.dom Q C.A C.deg) C.tableOf).trans
    (Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 (C.card_tlist_le Q)))

/-! ## The weights of level `0` -/

namespace ZkCode

variable (C : ZkCode)

/-- **The lane weights of level `0` of a claim at `z`**, `eq(z, c 2^k_0 + u)` on main cell `c` of
lane `u` and `0` on the other cells (`inputClaim`). -/
noncomputable def inputW (z : Vector E (C.level.fold + C.level.mainVars))
    (u : Fin C.level.fold → Bool) (e : ℕ) : E :=
  if e < 2 ^ C.level.mainVars then
    eqEval z.toList (boolPoint (C.level.fold + C.level.mainVars)
      (Level.messageIndex C.level (bitsToNat u) e))
  else 0

/-- The extension of a table at `z` is `Σ_j eq(z, j) t_j`. -/
private theorem evalMle_ofFn {n : ℕ} (h : Fin (2 ^ n) → E) (z : Vector E n) :
    evalMle (Vector.ofFn h) z = ∑ j : Fin (2 ^ n), eqEval z.toList (boolPoint n j) * h j := by
  have ht : Vector.ofFn h = Sound.tableOf fun p ↦ h (bitsEquiv n p) := by
    simp [Sound.tableOf]
  rw [ht, ← sum_eqEval_vec, ← Equiv.sum_comp (bitsEquiv n).symm]
  simp_rw [Equiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← boolPoint_bitsToNat, ← bitsEquiv_val, Equiv.apply_symm_apply]

/-- **The claim of level `0` at `z`** against a tuple is the extension of its table at `z`. -/
theorem tclaim_inputW (z : Vector E (C.level.fold + C.level.mainVars))
    (U : (Fin C.level.fold → Bool) → E[X]) :
    tclaim C.level.logDomain (C.weight (C.inputW z)) U = evalMle (C.tableOf U) z := by
  rw [tclaim_weight, tableOf, evalMle_ofFn]
  symm
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm, Level.laneLen, sum_range_add,
    add_eq_left.mpr (sum_eq_zero fun e _ ↦ by simp [inputW])]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc := mem_range.mp hc
  have hj := C.level.cell_lt (bitsToNat_lt u) hc
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if Level.messageIndex C.level (bitsToNat u) c = j then
      eqEval z.toList (boolPoint (C.level.fold + C.level.mainVars) j) *
        novelCoeff C.level.logDomain (U u) (C.position c) else 0),
    sum_ite_eq, ite_eq_left (mem_range.mpr hj)]
  simp only [inputW, hc, ite_true]

end ZkCode

end

end LeanPcs.Sound
