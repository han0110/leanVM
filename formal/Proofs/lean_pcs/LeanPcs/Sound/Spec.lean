/-
  LeanPcs.Sound.Spec

  The pieces of the soundness chain of the leanPCS opening that read the specification: the
  weights of a level from the verifier's claim, the query weights, and the errors of the messages.
-/

module

public import LeanPcs.Sound.BaseCase
public import LeanPcs.Sound.Commit
public import LeanVM.Protocol.Compile.Spec
import LeanVM.Protocol.EndToEnd.Complete.Gkr
import LeanVM.Protocol.Whir.Complete.Tables
public import LeanVM.Protocol.Whir.Sound.Spec
import LeanVM.Protocol.Whir.SubspaceAt
import LeanVM.Protocol.EndToEnd.Front.TableFidLeanIsaBus
import LeanVM.Protocol.EndToEnd.Front.LayoutArith
import LeanVM.Protocol.Keccak.Rmfe
import LeanVM.ToMathlib.Finset

/-!
# The specification of the leanPCS opening

The round-by-round analysis of `verifyWhir` as leanVM's (`LeanVM.Protocol.Whir.Sound.Spec`), on
the codes of ZOOK's levels.

* `ZkCode.weight_append_position`: a level weight with its lane variables bound to `γ` reads
  `W(γ)_e` at the coefficient of cell `e`.
* `ofK_novel_subspaceAt`: the verifier's `X_j(x)` from `What_b(x)` (`novel`, `subspaceAt`) is the
  novel basis polynomial at `x`, for every `x` of `K`.
* `ZkCode.claimW`, `ZkCode.maskW`, `ZkCode.levelW`: the lane weights of the verifier's `Claim`,
  the mask weight `sl(u)` and their batch `sl(u) + ε W(u)` at a level. `ZkCode.ClaimOk` states
  that each lane weight has a weight for each cell.
* `ZkLadderOk` and `ZkNumOk` state the facts of the levels that certificates of the query table
  give, as hypotheses. `zkErrMax` is the largest row of the specification's section 8.
-/

namespace LeanPcs.Sound

open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound Polynomial Finset
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd

@[expose] public section

/-! ## The fold of a level weight -/

namespace ZkCode

variable (C : ZkCode)

/-- **The fold of a level weight at a cell** (specification section 5). The weight of the lane
weights `W` with its lane variables bound to `γ` reads `W(γ)_e = Σ_u eq(γ, u) W(u)_e` at the
coefficient of cell `e`. -/
theorem weight_append_position (W : (Fin C.level.fold → Bool) → ℕ → E) {γ : List E}
    (hγ : γ.length = C.level.fold) {e : ℕ} (he : e < C.level.laneLen) :
    C.weight W (γ ++ boolPoint C.level.logDomain (C.position e)) =
      ∑ u, eqEval γ (bitsL u) * W u e := by
  have hpos : ∀ e' < C.level.laneLen, C.position e' < 2 ^ C.level.logDomain :=
    fun e' he' ↦ (position_lt C.level he').trans C.hD
  simp only [weight]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [sum_eq_single e (fun e' he' hne ↦ ?_) (fun h ↦ absurd (mem_range.mpr he) h)]
  · rw [Complete.eqEval_append _ _ _ _ (by simp [hγ]),
      Complete.eqEval_boolPoint_boolPoint _ _ _ (hpos e he) (hpos e he)]
    simp only [ite_true, mul_one]
    rw [Complete.eqEval_comm, mul_comm]
  · have he' := mem_range.mp he'
    rw [Complete.eqEval_append _ _ _ _ (by simp [hγ]),
      Complete.eqEval_boolPoint_boolPoint _ _ _ (hpos e' he') (hpos e he),
      ite_eq_right_iff.mpr fun h ↦ absurd (position_injective C.level h) hne, mul_zero,
      mul_zero]

end ZkCode

/-! ## The query weights -/

/-- The product of the entries of `l` from index `k` whose index is a bit of `j`. -/
private theorem foldl_filter_zipIdx (j : ℕ) : ∀ (l : List K) (k : ℕ) (a : K),
    ((l.zipIdx k).filter fun (_, b) ↦ j.testBit b).foldl (fun product (value, _) ↦ product * value)
        a = a * ∏ i ∈ range l.length, if j.testBit (k + i) then l.getD i 0 else 1
  | [], _, a => by simp
  | v :: l, k, a => by
    have ih := foldl_filter_zipIdx j l (k + 1)
    simp only [show ∀ i, k + 1 + i = k + (i + 1) from fun i ↦ by omega] at ih
    rw [List.zipIdx_cons, List.filter_cons, List.length_cons, prod_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    split_ifs with h
    · rw [List.foldl_cons, ih]
      ring
    · rw [ih]
      ring

/-- `X_j` of the list `f 0, …, f (L − 1)` is the product of `f b` over the bits `b < L` of `j`. -/
private theorem novel_range_map (f : ℕ → K) (L j : ℕ) :
    LeanPcs.Model.novel j ((List.range L).map f) =
      ∏ b ∈ range L, if j.testBit b then f b else 1 := by
  unfold LeanPcs.Model.novel
  rw [foldl_filter_zipIdx, one_mul, List.length_map, List.length_range]
  refine prod_congr rfl fun b hb ↦ ?_
  rw [zero_add, List.getD_eq_getElem _ _ (by simpa using hb)]
  simp

/-- **The verifier's `X_j(x)`** from `What_b(x)` (`subspaceAt`) is the novel basis polynomial at
`x`, for `j < 2^(m+1)`, `j < 2^64`. -/
theorem ofK_novel_subspaceAt {m j : ℕ} (hm : j < 2 ^ (m + 1)) (h64 : j < 2 ^ 64) (x : K) :
    ofK (LeanPcs.Model.novel j (subspaceAt m x)) = (novelE j).eval (ofK x) := by
  have hhigh : ∀ L, j < 2 ^ L → ∀ b ∈ range (L + 64) \ range L,
      (if j.testBit b then normVanishingAt b x else 1) = 1 := fun L hL b hb ↦ by
    have : L ≤ b := by simpa using (mem_sdiff.mp hb).2
    rw [Nat.testBit_lt_two_pow (hL.trans_le (Nat.pow_le_pow_right (by norm_num) this))]
    simp
  rw [subspaceAt_eq, novel_range_map, novelE, eval_map, show ofK x = algebraMap K E x from rfl,
    eval₂_hom, eval_novel, novelAt,
    prod_subset (range_subset_range.mpr (by omega : m + 1 ≤ m + 1 + 64)) fun b hb hn ↦
      hhigh (m + 1) hm b (mem_sdiff.mpr ⟨hb, hn⟩),
    ← prod_subset (range_subset_range.mpr (by omega : 64 ≤ m + 1 + 64)) fun b hb hn ↦ ?_]
  · rfl
  · rw [Nat.testBit_lt_two_pow (h64.trans_le (Nat.pow_le_pow_right (by norm_num)
      (by simpa using hn)))]
    simp

/-- **The fold of a multilinear function**: the lanes `u` weighted by `eq(γ, u)` give `f(γ)`. -/
theorem sum_eqEval_mul_of_multilinear {n : ℕ} {f : List E → E} {γ : List E}
    (hγ : γ.length = n) (hf : IsMultilinearFn n f) :
    ∑ u : Fin n → Bool, eqEval γ (bitsL u) * f (bitsL u) = f γ := by
  subst hγ
  rw [(Complete.isMultilinearFn_iff _ _).mp hf γ rfl, ← Fin.sum_univ_eq_sum_range (fun x ↦
    f (boolPoint γ.length x) * eqEval (boolPoint γ.length x) γ), ← Equiv.sum_comp (bitsEquiv _)]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [bitsEquiv_val, boolPoint_bitsToNat, Complete.eqEval_comm, mul_comm]

/-- The product with every factor `1`. -/
private theorem affProd_one : ∀ p : List E, Complete.affProd (fun _ ↦ 1) (fun _ ↦ 0) p = 1
  | [] => rfl
  | _ :: p => by simp [Complete.affProd, affProd_one p]

/-- Coordinate `k` as a product of affine factors. -/
private theorem affProd_coord : ∀ (p : List E) (k : ℕ), k < p.length →
    Complete.affProd (fun i ↦ if i = k then 0 else 1) (fun i ↦ if i = k then 1 else 0) p =
      p.getD k 0
  | [], _, h => absurd h (by simp)
  | c :: p, 0, _ => by
    simp only [Complete.affProd, ite_true, zero_add, one_mul, Nat.add_one_ne_zero, ite_false,
      affProd_one, mul_one, List.getD_cons_zero]
  | c :: p, k + 1, h => by
    simp only [Complete.affProd, Nat.zero_ne_add_one, ite_false, zero_mul, add_zero, one_mul,
      Nat.add_right_cancel_iff, List.getD_cons_succ]
    exact affProd_coord p k (by simpa using h)

/-- An affine function of the sum of the coordinates is multilinear. -/
theorem isMultilinearFn_sumE (n : ℕ) (a b : E) : IsMultilinearFn n fun x ↦ a + b * sumE x := by
  have hsum : ∀ m ≤ n, IsMultilinearFn n fun x ↦ ∑ k ∈ range m, x.getD k 0 := by
    intro m hm
    induction m with
    | zero => simpa using Complete.isMultilinearFn_const_zero n
    | succ m ih =>
      simp only [sum_range_succ]
      exact Complete.isMultilinearFn_add (ih (by omega)) (Complete.isMultilinearFn_congr
        (Complete.isMultilinearFn_affProd n _ _) fun p hp ↦ affProd_coord p m (by omega))
  have hconst : IsMultilinearFn n fun _ ↦ a := Complete.isMultilinearFn_congr
    (Complete.isMultilinearFn_const_mul (Complete.isMultilinearFn_affProd n _ _) a)
    fun p _ ↦ by rw [affProd_one, mul_one]
  refine Complete.isMultilinearFn_congr (Complete.isMultilinearFn_add hconst
    (Complete.isMultilinearFn_const_mul (hsum n le_rfl) b)) fun p hp ↦ ?_
  rw [Complete.sumE_eq, ← hp]
  congr 2
  clear hp hsum hconst
  induction p using List.reverseRecOn with
  | nil => simp
  | append_singleton p c ih =>
    rw [List.sum_append, List.length_append, List.length_singleton, sum_range_succ, ← ih]
    simp only [List.sum_singleton, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self,
      List.getD_cons_zero]
    exact congrArg (· + c) (sum_congr rfl fun k hk ↦ List.getD_append _ _ _ _
      (mem_range.mp hk))

/-- `powersFrom` has the requested length. -/
theorem length_powersFrom (acc base : E) : ∀ n, (powersFrom acc base n).length = n
  | 0 => rfl
  | n + 1 => by rw [powersFrom, List.length_cons, length_powersFrom]

/-! ## The weights of a level -/

namespace ZkCode

variable (C : ZkCode)

/-- **Each lane weight of a claim has a weight for each cell** of a lane of the level. -/
def ClaimOk (claim : Model.Claim) : Prop := ∀ w ∈ claim.weights, w.length = C.level.laneLen

/-- **The lane weights of a claim** at its level: cell `e` of lane `u` weighs `W(u)_e`, entry `e`
of entry `u` of `claim.weights`. -/
def claimW (claim : Model.Claim) (u : Fin C.level.fold → Bool) (e : ℕ) : E :=
  (claim.weights.getD (bitsToNat u) []).getD e 0

/-- The mask weight `sl(u)` of lane `u` on the mask cells (ZOOK Definition 6.1). -/
def maskW (u : Fin C.level.fold → Bool) (e : ℕ) : E :=
  if 2 ^ C.level.mainVars + C.level.seedLen ≤ e ∧
      e < 2 ^ C.level.mainVars + C.level.seedMaskLen then
    (maskWeight C.level.maskLen (sumE (bitsL u))).getD
      (e - (2 ^ C.level.mainVars + C.level.seedLen)) 0
  else 0

/-- **The lane weights of a level** at its batching challenge `ε`, `sl(u) + ε W(u)`. -/
def levelW (claim : Model.Claim) (ε : E) (u : Fin C.level.fold → Bool) (e : ℕ) : E :=
  C.maskW u e + ε * C.claimW claim u e

end ZkCode

/-! ## The errors of the messages -/

section Errors

open LeanVM.Protocol.Compile

variable (C C' : ZkCode)

/-- Row `z^(0), z^(1)` (ZOOK Lemma 9.1), `C(L_0, 2) n² / |E|²`. -/
noncomputable def eCommit : ENNReal :=
  ((C.listMax.choose 2 * (C.level.fold + C.level.mainVars) ^ 2 : ℕ) : ENNReal) /
    (Fintype.card E : ENNReal) ^ 2

/-- Row `eps_0` (ZOOK Theorem 6.3), `3 L_0 / |E|`. -/
noncomputable def eBatchZero : ENNReal :=
  ((3 * C.listMax : ℕ) : ENNReal) / (Fintype.card E : ENNReal)

/-- Row `eps_i`, `i ≥ 1` (ZOOK Theorem 6.3), `L_i / |E|`. -/
noncomputable def eBatch : ENNReal := (C.listMax : ENNReal) / (Fintype.card E : ENNReal)

/-- Row `gamma_{i,j}` (ZOOK Lemma 6.6), `(2^(k_i − j) ⌊B_i⌋ + 2 L_i) / |E|` for `1 ≤ j ≤ k_i`. -/
noncomputable def eFold (Bexc : ℝ) (j : ℕ) : ENNReal :=
  ((2 ^ (C.level.fold - j) * ⌊Bexc⌋₊ + 2 * C.listMax : ℕ) : ENNReal) / (Fintype.card E : ENNReal)

/-- Row `z_i, beta_i` (ZOOK Lemma 9.1, 9.4, Theorem 9.8), `C(L_(i+1), 2) (log2 dim_i + 1) / |E|`. -/
noncomputable def eSwitchOod : ENNReal :=
  ((C'.listMax.choose 2 * (C.level.logLaneLen + 1) : ℕ) : ENNReal) / (Fintype.card E : ENNReal)

/-- Row `positions, rho_i` (ZOOK Theorem 9.12) after the grind,
`2^-17 (((A_i − 1)/N_i)^t_i + L_(i+1) (t_i + 1) / |E|)`. -/
noncomputable def eSwitchQuery : ENNReal :=
  (2 : ENNReal)⁻¹ ^ Whir.queryGrindingBits *
    ((((C.A - 1 : ℕ) : ENNReal) / (C.n : ENNReal)) ^ C.level.queries +
      (((C.level.queries + 1) * C'.listMax : ℕ) : ENNReal) / (Fintype.card E : ENNReal))

/-- Row `gamma*` (ZOOK Lemma 7.4), `(⌊B_L⌋ + L_L) / |E|`. -/
noncomputable def eBaseCombination (Bexc : ℝ) : ENNReal :=
  ((⌊Bexc⌋₊ + C.listMax : ℕ) : ENNReal) / (Fintype.card E : ENNReal)

/-- Row `spot queries` (ZOOK Theorem 8.1) after the grind, `2^-17 ((A_L − 1)/N_L)^t_L`. -/
noncomputable def eSpot : ENNReal :=
  (2 : ENNReal)⁻¹ ^ Whir.queryGrindingBits *
    (((C.A - 1 : ℕ) : ENNReal) / (C.n : ENNReal)) ^ C.level.queries

/-- The rows of section 8 of the levels from `i`: the batching challenge, the fold rounds, then
the code switch or the base case. Each round of the base case's main sumcheck has the row
`eTail`. The commitment's row `eCommit` is outside the opening. -/
noncomputable def zkErrors (codes : ℕ → ZkCode) (Bexc : ℕ → ℝ) : ℕ → List Level → List ENNReal
  | _, [] => []
  | i, _ :: rest =>
    (if i = 0 then eBatchZero (codes i) else eBatch (codes i)) ::
      (List.range (codes i).level.fold).map (fun j ↦ eFold (codes i) (Bexc i) (j + 1)) ++
      match rest with
      | [] => [eBaseCombination (codes i) (Bexc i), eSpot (codes i), eTail]
      | _ :: _ => eSwitchOod (codes i) (codes (i + 1)) :: eSwitchQuery (codes i) (codes (i + 1)) ::
          zkErrors codes Bexc (i + 1) rest

/-- **The largest error of a message** of the opening at the codes of the levels. -/
noncomputable def zkErrMax (codes : ℕ → ZkCode) (Bexc : ℕ → ℝ) (levels : List Level) :
    ENNReal :=
  (zkErrors codes Bexc 0 levels).foldr max 0

end Errors

/-! ## The facts of the levels -/

section Opening

open LeanVM.Protocol.Compile

/-- **The facts of the levels that the certificates give** from level `i`. Each level is its
code's level, which holds the threshold `A_i` and the Johnson gap. The code has the line-exact
agreement bound at `(A_i, B_i)`, a premise that `lineExactAgreementBound_zkCodes` proves at the
deployed levels. -/
def ZkLadderOk (codes : ℕ → ZkCode) (Bexc : ℕ → ℝ) : ℕ → List Level → Prop
  | _, [] => True
  | i, level :: rest => (codes i).level = level ∧
      ReedSolomon.LineExactAgreementBound (codes i).dom ((codes i).deg + 1) (codes i).A (Bexc i) ∧
      ZkLadderOk codes Bexc (i + 1) rest

/-- **The numerical facts of the levels that the certificates give.** The largest row of section 8
is below one, and each level has a threshold at most its block length and a query, so the
probability `((A_i − 1)/N_i)^t_i` of its positions before their grind is below one. -/
def ZkNumOk (codes : ℕ → ZkCode) (Bexc : ℕ → ℝ) (levels : List Level) : Prop :=
  zkErrMax codes Bexc levels < 1 ∧
    ∀ i < levels.length, (codes i).A ≤ (codes i).n ∧ 1 ≤ (codes i).level.queries

end Opening

end

end LeanPcs.Sound
