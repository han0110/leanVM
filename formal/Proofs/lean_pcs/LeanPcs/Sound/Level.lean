/-
  LeanPcs.Sound.Level

  The code of a leanPCS level for the round-by-round analysis. It has the domain, the degree, the
  threshold and the list bound of a level, the cells and the claim of a lane, the table of a
  level-0 tuple, and the descent of a level-0 list member to `K`.
-/

module

public import LeanVM.Protocol.Whir.Sound.Tuple
public import LeanVM.Protocol.Whir.Sound.Weights
public import Spec.Schemes.LeanPcsVerifier
import LeanVM.Protocol.EndToEnd.Complete.Gkr
import LeanVM.Protocol.Whir.Complete.Tables
import LeanVM.Protocol.Whir.Sound.Spec
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
public import LeanPcs.Parameters.Layout

/-!
# The code of a level

The round-by-round analysis of the leanPCS opening (`verifyWhir`) is leanVM's
(`LeanVM.Protocol.Whir.Sound`) on the codes of ZOOK's levels. Level `i` commits `2^k_i` lanes, and
the last level also its mask lane. A lane is the evaluation at the domain points `x_v = K(v)` of a
polynomial of degree below `dim_i` in the novel basis, and its cell `e` is the coefficient of
`X_(position e)` (`novelCoeff`). The positions are a bijection of `[0, dim_i)` and the domain is
injective (`LeanPcs/Parameters/Layout.lean`), so the code is a Reed-Solomon code of the lane
dimension. leanVM's tuples (`DegLE`, `agreeT`), claims
(`tclaim`), lists (`tlist`) and invariant (`TViol`) apply as they are, at the degree `dim_i − 1`
and the threshold `A_i` in every round, and so do its fold rounds (`card_foldEsc_le`), whose fold
is the scalar fold.

* `ZkCode` is a level with its threshold `A_i`, as leanVM's `LevelCode`, with `dim_i < N_i` and the
  Johnson gap `N_i (dim_i − 1) < A_i²`. `listMax` is `L_i`.
* `weight` is the weight of a level from its lane weights `W(u)_e` in storage order. It is
  multiaffine (`isMultiaffine_weight`), and its claim against a tuple is `Σ_u Σ_e W(u)_e m_(u,e)`
  (`tclaim_weight`).
* `tableOf` is the table of the words of a level-0 tuple: word `c 2^k_0 + u` (`Level.messageIndex`)
  is main cell `c` of lane `u`.
* `novelCoeff_mem_range_ofK` gives the cells in `K` of a member of the list of a `K`-valued word
  (`exists_map_of_eval_ofK`, then `exists_msgPoly_ofK`).

## The soundness chain

Each verifier message has a count of the challenges that escape `TViol` at `(A_i, dim_i − 1)`.

* The commitment's values are in `LeanPcs/Sound/Commit.lean`. The batching challenge of a level is
  in `LeanPcs/Sound/Round.lean`, and its fold rounds are in `LeanPcs/Sound/Chain.lean`.
* The code switch (`LeanPcs/Sound/Switch.lean`) takes `TViol` at the end of level `i` to the list
  of level `i + 1`, with the out-of-domain point and the pad weights, then the queries and `ρ_i`.
  The base case (`LeanPcs/Sound/BaseCase.lean`) has `γ*` and the spot checks.
* `ZkLadderOk` and `ZkNumOk` state the facts that certificates of the query table give at each
  level: the line-exact agreement bound and the numerical bounds. The analysis applies under them
  as hypotheses. `LeanPcs/Parameters/Deployed.lean` proves them at every table in scope
  (`zkLadderOK`, `zkNumOK`).
* The pieces of the chain of the counts along `verifyWhir` (`LeanPcs/Sound/Spec.lean`,
  `LeanPcs/Sound/Chain.lean`) follow leanVM's `LeanVM/Protocol/Whir/Sound/Spec.lean`. The table of
  a member of the level-0 list is `tableOf`. It is in `K` by `novelCoeff_mem_range_ofK`, and the
  commitment's values fix it outside the points that `card_commitOod_le` counts.
-/

namespace LeanPcs.Sound

open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound Polynomial Finset
open CompPoly LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd

@[expose] public section

/-! ## The code of a level -/

/-- **The code of a level.** It is the level, the agreement threshold `A_i` of all its rounds,
the domain in `K`, a lane shorter than the domain, the Johnson gap `N_i (dim_i − 1) < A_i²`, and
a mask weight for each mask cell. -/
structure ZkCode where
  /-- The level. -/
  level : Level
  /-- The agreement threshold `A_i`. -/
  A : ℕ
  /-- The domain fits in `K`. -/
  h64 : level.logDomain < 64
  /-- `dim_i < N_i`. -/
  hD : level.laneLen < 2 ^ level.logDomain
  /-- `N_i (dim_i − 1) < A_i²`. -/
  gap : 2 ^ level.logDomain * (level.laneLen - 1) < A * A
  /-- The mask weight has a weight for each mask cell. -/
  hmask : ∀ sum, (maskWeight level.maskLen sum).length = level.maskLen

namespace ZkCode

variable (C : ZkCode)

/-- The block length `N_i`. -/
abbrev n : ℕ := 2 ^ C.level.logDomain

/-- **The domain** `x_v = K(v)`, `v < N_i`. -/
def dom : Fin C.n ↪ E := domain C.level.logDomain 0 C.h64.le

/-- The domain point of leaf `v`. -/
theorem dom_apply (v : Fin C.n) : C.dom v = ofK (K.ofBits v) := rfl

/-- **The position of cell `e`** of a lane in its polynomial. -/
abbrev position (e : ℕ) : ℕ := LeanPcs.Model.position C.level e

/-- The degree bound `dim_i − 1` of every round of the level. -/
abbrev deg : ℕ := C.level.laneLen - 1

/-- The list bound `L_i = jl(N_i, A_i, dim_i − 1)`. -/
abbrev listMax : ℕ := jl C.n C.A C.deg

/-- The list of a word has at most `L_i` members. -/
theorem card_tlist_le {ρ : Type} [Fintype ρ] (Q : ρ → Fin C.n → E) :
    (tlist C.dom Q C.A C.deg).card ≤ C.listMax :=
  card_tlist_le_jl C.dom Q C.A C.deg C.gap

/-- A lane has a cell. -/
theorem dimension_pos : 0 < C.level.laneLen :=
  Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (Nat.le_add_right _ _)

/-- The threshold is at least the lane length, `dim_i ≤ A_i`. -/
theorem dimension_le_A : C.level.laneLen ≤ C.A := by
  have hgap := C.gap
  have hD := C.hD
  by_contra h
  have hA : C.A ≤ C.level.laneLen - 1 := by omega
  have hN : C.level.laneLen - 1 ≤ 2 ^ C.level.logDomain := by omega
  have := Nat.mul_le_mul hA hA
  have := Nat.mul_le_mul_right (C.level.laneLen - 1) hN
  omega

end ZkCode

/-! ## The cells of a lane -/

/-- **The coefficient of `X_j`** in the novel basis of a polynomial of degree below `2^m`, for
`j < 2^m`. -/
noncomputable def novelCoeff (m : ℕ) (P : E[X]) (j : ℕ) : E := lowMsg m P fun b ↦ j.testBit b

namespace ZkCode

variable (C : ZkCode)

/-- **The table of the words of a level-0 tuple.** Word `j` is main cell `c` of lane `u` for
`c 2^k_0 + u = j`. -/
noncomputable def tableOf (U : (Fin C.level.fold → Bool) → E[X]) :
    CMlPolynomialEval E (C.level.fold + C.level.mainVars) :=
  Vector.ofFn fun j ↦ ∑ u, ∑ c ∈ range (2 ^ C.level.mainVars),
    if Level.messageIndex C.level (bitsToNat u) c = j then
      novelCoeff C.level.logDomain (U u) (C.position c) else 0

end ZkCode

/-! ## The claim of a level -/

/-- `j = ⟨x⟩` exactly when `x` is the bits of `j`, for `j < 2^m`. -/
private theorem eq_bitsToNat_iff {m j : ℕ} (hj : j < 2 ^ m) (x : Fin m → Bool) :
    j = bitsToNat x ↔ (fun b : Fin m ↦ j.testBit b) = x := by
  constructor
  · rintro rfl
    exact funext (testBit_bitsToNat x)
  · rintro rfl
    exact (bitsToNat_testBit hj).symm

/-- The equality weight of a lane and a cell at a cube point is its indicator. -/
private theorem eqEval_cell {l m j : ℕ} (hj : j < 2 ^ m) (u u' : Fin l → Bool)
    (x : Fin m → Bool) :
    eqEval (bitsL u ++ boolPoint m j) (bitsL u' ++ bitsL x) =
      if u = u' ∧ j = bitsToNat x then 1 else 0 := by
  rw [Complete.eqEval_append _ _ _ _ (by simp), ← boolPoint_bitsToNat u,
    ← boolPoint_bitsToNat u', ← boolPoint_bitsToNat x,
    Complete.eqEval_boolPoint_boolPoint _ _ _ (bitsToNat_lt u) (bitsToNat_lt u'),
    Complete.eqEval_boolPoint_boolPoint _ _ _ hj (bitsToNat_lt x)]
  have hinj : bitsToNat u = bitsToNat u' ↔ u = u' := ⟨fun h ↦ (bitsEquiv l).injective
    (Fin.ext (by rw [bitsEquiv_val, bitsEquiv_val, h])), fun h ↦ h ▸ rfl⟩
  by_cases h1 : u = u' <;> by_cases h2 : j = bitsToNat x <;> simp [h1, h2, hinj]

/-- The lanes of `l` bits and `c` cells each enumerate the cells below `c 2^l`, cell `e` of lane
`u` at `e 2^l + u`. -/
theorem sum_lanes {M : Type*} [AddCommMonoid M] (l c : ℕ) (f : ℕ → M) :
    ∑ u : Fin l → Bool, ∑ e ∈ range c, f (e * 2 ^ l + bitsToNat u) =
      ∑ j ∈ range (c * 2 ^ l), f j := by
  rw [Finset.sum_comm]
  have hlane : ∀ e, ∑ u : Fin l → Bool, f (e * 2 ^ l + bitsToNat u) =
      ∑ r ∈ range (2 ^ l), f (e * 2 ^ l + r) := fun e ↦ by
    rw [← Equiv.sum_comp (bitsEquiv l).symm]
    simp_rw [← bitsEquiv_val, Equiv.apply_symm_apply]
    exact Fin.sum_univ_eq_sum_range (fun r ↦ f (e * 2 ^ l + r)) _
  simp_rw [hlane]
  generalize 2 ^ l = R
  induction c with
  | zero => simp
  | succ c ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

/-- Lane `e < c` of cell `r` is at `r c + e`. -/
theorem lane_div_mod {r c e : ℕ} (he : e < c) : (r * c + e) / c = r ∧ (r * c + e) % c = e :=
  ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt he, zero_add],
    by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]⟩

/-- The low `l` bits of the index `e 2^l + u` of cell `e` of lane `u` are the bits of `u`. -/
theorem testBit_lane {l : ℕ} (e : ℕ) (u : Fin l → Bool) :
    (fun b : Fin l ↦ (e * 2 ^ l + bitsToNat u).testBit b) = u := by
  funext b
  have h := Nat.testBit_mod_two_pow (e * 2 ^ l + bitsToNat u) l b
  rw [(lane_div_mod (bitsToNat_lt u)).2, testBit_bitsToNat] at h
  simpa [b.isLt] using h.symm

namespace ZkCode

variable (C : ZkCode)

/-- **The weight of a level** with the lane weights `W u e`, cell `e` of lane `u` in storage order.
It is `Σ_u Σ_e W(u)_e eq((u, position e), ·)` on the `k_i` lane bits, then the `log2 N_i` bits of
the novel index. -/
noncomputable def weight (W : (Fin C.level.fold → Bool) → ℕ → E) : List E → E := fun p ↦
  ∑ u, ∑ e ∈ range C.level.laneLen,
    W u e * eqEval (bitsL u ++ boolPoint C.level.logDomain (C.position e)) p

/-- The weight of a level is multiaffine. -/
theorem isMultiaffine_weight (W : (Fin C.level.fold → Bool) → ℕ → E) :
    IsMultiaffine (C.level.fold + C.level.logDomain) (C.weight W) :=
  IsMultiaffine.sum _ _ fun u _ ↦ IsMultiaffine.sum _ _ fun e _ ↦ by
    have h := isMultiaffine_eqEval (bitsL u ++ boolPoint C.level.logDomain (C.position e))
    rw [List.length_append, length_bitsL, Complete.length_boolPoint] at h
    exact h.const_mul (W u e)

/-- **The claim of a level.** The weight of `W` against a tuple is `Σ_u Σ_e W(u)_e m_(u,e)`, with
`m_(u,e)` the cell `e` of lane `u`, the coefficient of `X_(position e)`. -/
theorem tclaim_weight (W : (Fin C.level.fold → Bool) → ℕ → E)
    (U : (Fin C.level.fold → Bool) → E[X]) :
    tclaim C.level.logDomain (C.weight W) U = ∑ u, ∑ e ∈ range C.level.laneLen,
      W u e * novelCoeff C.level.logDomain (U u) (C.position e) := by
  have hpos : ∀ e ∈ range C.level.laneLen, C.position e < 2 ^ C.level.logDomain :=
    fun e he ↦ (position_lt C.level (mem_range.mp he)).trans C.hD
  simp only [tclaim, claimSum, weight]
  refine Finset.sum_congr rfl fun u' _ ↦ ?_
  have hlane : ∀ x : Fin C.level.logDomain → Bool,
      ∑ u, ∑ e ∈ range C.level.laneLen, W u e *
        eqEval (bitsL u ++ boolPoint C.level.logDomain (C.position e)) (bitsL u' ++ bitsL x) =
      ∑ e ∈ range C.level.laneLen, if C.position e = bitsToNat x then W u' e else 0 := by
    intro x
    rw [Finset.sum_eq_single u' (fun u _ hu ↦ Finset.sum_eq_zero fun e he ↦ by
      simp [eqEval_cell (hpos e he), hu]) (by simp)]
    exact Finset.sum_congr rfl fun e he ↦ by simp [eqEval_cell (hpos e he)]
  simp only [hlane, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  simp only [eq_bitsToNat_iff (hpos e he), Finset.sum_ite_eq, mem_univ, ite_true, novelCoeff]

end ZkCode

/-! ## Descent to `K` -/

/-- **Descent of a polynomial.** A polynomial over `E` of degree at most `d` whose values at more
than `d` points of `K` lie in `K` is over `K`. -/
theorem exists_map_of_eval_ofK {P : E[X]} {d : ℕ} (hP : P.natDegree ≤ d) (S : Finset K)
    (hS : d < S.card) (hK : ∀ x ∈ S, ∃ c : K, P.eval (ofK x) = ofK c) :
    ∃ P₀ : K[X], P = P₀.map (algebraMap K E) := by
  classical
  choose! value hvalue using hK
  let P₀ : K[X] := Lagrange.interpolate S id value
  have hinj : Set.InjOn id (S : Set K) := Set.injOn_id _
  refine ⟨P₀, Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq (S.map ⟨ofK, ofK_injective⟩) ?_
    fun x hx ↦ ?_⟩
  · rw [card_map]
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (degree_le_of_natDegree_le hP).trans_lt (by exact_mod_cast hS)
    · rw [degree_map]
      exact Lagrange.degree_interpolate_lt _ hinj
  · obtain ⟨x, hxS, rfl⟩ := mem_map.mp hx
    change P.eval (ofK x) = (P₀.map (algebraMap K E)).eval (algebraMap K E x)
    rw [hvalue x hxS, eval_map, eval₂_hom]
    exact congrArg ofK (Lagrange.eval_interpolate_at_node value hinj hxS).symm

/-- A polynomial over `K` of degree below `2^m` is a message polynomial with `K`-valued cells. The
`X_j`, `j < 2^m`, are linearly independent over `K` and span a space of dimension `2^m`. -/
theorem exists_msgPoly_ofK {m : ℕ} (hm : m ≤ 64) {P : K[X]} (hP : P.degree < (2 ^ m : ℕ)) :
    ∃ g : (Fin m → Bool) → K, P.map (algebraMap K E) = msgPoly m fun u ↦ ofK (g u) := by
  let basis : (Fin m → Bool) → K[X] := fun u ↦ LeanVM.Protocol.Whir.novel (bitsToNat u)
  have hmap : ∀ g : (Fin m → Bool) → K,
      (Fintype.linearCombination K basis g).map (algebraMap K E) =
        msgPoly m fun u ↦ ofK (g u) := fun g ↦ by
    simp only [Fintype.linearCombination_apply, Polynomial.map_sum, Polynomial.map_smul, msgPoly,
      LinearMap.coe_mk, AddHom.coe_mk]
    rfl
  have hmem : ∀ g, Fintype.linearCombination K basis g ∈ degreeLT K (2 ^ m) := fun g ↦ by
    rw [Fintype.linearCombination_apply]
    refine Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ ?_
    rw [mem_degreeLT, degree_eq_natDegree (novel_ne_zero _), natDegree_novel
      ((bitsToNat_lt u).trans_le (Nat.pow_le_pow_right (by norm_num) hm))]
    exact_mod_cast bitsToNat_lt u
  set f := (Fintype.linearCombination K basis).codRestrict (degreeLT K (2 ^ m)) hmem
  have hinj : Function.Injective f := fun g g' h ↦ by
    have := congrArg (fun p : degreeLT K (2 ^ m) ↦ (p : K[X]).map (algebraMap K E)) h
    simp only [f, LinearMap.codRestrict_apply, hmap] at this
    funext u
    exact ofK_injective (congrFun (msgPoly_injective hm this) u)
  have hrank : Module.finrank K ((Fin m → Bool) → K) = Module.finrank K (degreeLT K (2 ^ m)) := by
    rw [Module.finrank_fintype_fun_eq_card, (degreeLTEquiv K (2 ^ m)).finrank_eq,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have : FiniteDimensional K (degreeLT K (2 ^ m)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv K (2 ^ m)).symm
  obtain ⟨g, hg⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj
    ⟨P, mem_degreeLT.mpr hP⟩
  refine ⟨g, ?_⟩
  rw [← hmap]
  exact congrArg (fun p : degreeLT K (2 ^ m) ↦ (p : K[X]).map (algebraMap K E)) hg.symm

/-- **Descent of a list member** (the commitment row of the specification's section 8). A tuple of
the list of a `K`-valued word at a level's threshold has its cells in `K`. It agrees with the word
on at least `A_i ≥ dim_i` points of `K`, so each lane polynomial is over `K`. -/
theorem novelCoeff_mem_range_ofK (C : ZkCode) {ρ : Type} [Fintype ρ] (W : ρ → Fin C.n → K)
    {U : ρ → E[X]} (hU : U ∈ tlist C.dom (fun r v ↦ ofK (W r v)) C.A C.deg) (r : ρ) (j : ℕ) :
    ∃ c : K, novelCoeff C.level.logDomain (U r) j = ofK c := by
  classical
  obtain ⟨hdeg, hag⟩ := (mem_tlist _ _ _ _ U).mp hU
  have hD := C.hD
  have hDA := C.dimension_le_A
  have hD0 := C.dimension_pos
  have hdeg' : C.deg = C.level.laneLen - 1 := rfl
  -- The agreement rows as points of `K`.
  set S := (agreeT C.dom U fun r v ↦ ofK (W r v)).image
    fun v : Fin C.n ↦ K.ofBits v
  have hS : C.deg < S.card := by
    rw [card_image_of_injOn fun a _ b _ h ↦ C.dom.injective (congrArg ofK h)]
    omega
  obtain ⟨P₀, hP₀⟩ := exists_map_of_eval_ofK (hdeg r) S hS fun x hx ↦ by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    exact ⟨W r v, (mem_agreeT _ _ _ v).mp hv r⟩
  have hlt : P₀.degree < (2 ^ C.level.logDomain : ℕ) := by
    have h := hdeg r
    rw [hP₀, natDegree_map] at h
    exact (degree_le_of_natDegree_le h).trans_lt
      (by exact_mod_cast (by omega : C.deg < 2 ^ C.level.logDomain))
  obtain ⟨g, hg⟩ := exists_msgPoly_ofK C.h64.le hlt
  refine ⟨g fun b ↦ j.testBit b, ?_⟩
  have := lowMsg_msgPoly_add C.h64.le (fun u ↦ ofK (g u)) 0
  rw [mul_zero, add_zero, ← hg, ← hP₀] at this
  rw [novelCoeff, this]

end

end LeanPcs.Sound
