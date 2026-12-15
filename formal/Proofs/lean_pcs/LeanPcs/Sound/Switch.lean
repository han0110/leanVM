/-
  LeanPcs.Sound.Switch

  The code switch from level `i` to level `i + 1`: the next message of a tuple of level `i + 1`,
  the weights on it, the out-of-domain message with its pads, and the queries with `ρ_i`.
-/

module

public import LeanPcs.Sound.Round
public import VCVio.OracleComp.Constructions.SampleableType.Basic
import LeanPcs.Sound.Ood
import Common.Log2Ceil
import LeanVM.Protocol.Whir.Sound.Spec


/-!
# The code switch

ZOOK Construction 9.9 from level `i` to level `i + 1`, the specification's section 5.1. After
the fold rounds of level `i` the verifier holds the folded word `C` and the claim `(Φ, σ)` on the
folded lane `(f̄, r̄, s̄, v̄)`. A tuple `U` of level `i + 1` carries the next message
`(f̄, r̄, s̄, v̄, r_ood)` of `dim_i + |r_ood,i|` cells (`nextCell`). Main cell `c` of lane `u'` is
cell `c 2^k_(i+1) + u'` of `f̄`, and aux cell `e` of lane `u'` is cell `e 2^k_(i+1) + u'` of
`(r̄, s̄, v̄, r_ood)`.

* `liftW` gives a weight `w` on the next message as the lane weights of level `i + 1`, and
  `tclaim_liftW` its claim `Σ_j w_j o_j`.
* `prevPoly` is the lane polynomial of level `i` of the first `dim_i` cells. Its claim against `Φ`
  is `runW` (`tclaim_prevPoly`) and its value at `x` is `queryW` (`eval_prevPoly`).
* `switchOod` is the answer `Σ_(j<dim_i) eq(z_i, j) o_j + Σ_q β_q r_ood[q]`, the claim of `oodW`.
  `card_switchSep_le` bounds the challenges `(z_i, β_i)` at which two members of the next list
  with different messages give the same answer (ZOOK Lemma 9.1, 9.4, Theorem 9.8).
-/

namespace LeanPcs.Sound

open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound Polynomial Finset
open CompPoly CMlPolynomialEval LeanVM.Protocol.EndToEnd LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The next message -/

variable (C C' : ZkCode)

/-- **Cell `j` of the next message** of a tuple of level `i + 1`. A main cell `j < 2^κ_i` is
main cell `⌊j / 2^k_(i+1)⌋` of lane `j mod 2^k_(i+1)`. Cell `2^κ_i + k` is aux cell
`⌊k / 2^k_(i+1)⌋` of lane `k mod 2^k_(i+1)`. -/
noncomputable def nextCell (U : (Fin C'.level.fold → Bool) → E[X]) (j : ℕ) : E :=
  if j < 2 ^ C.level.mainVars then
    novelCoeff C'.level.logDomain (U fun b ↦ j.testBit b)
      (C'.position (j / 2 ^ C'.level.fold))
  else
    novelCoeff C'.level.logDomain (U fun b ↦ (j - 2 ^ C.level.mainVars).testBit b)
      (C'.position (2 ^ C'.level.mainVars + C'.level.seedMaskLen +
        (j - 2 ^ C.level.mainVars) / 2 ^ C'.level.fold))

/-- **A weight on the next message as lane weights of level `i + 1`.** Main cell `c` of lane `u'`
has `w(c 2^k_(i+1) + u')`, aux cell `e` has `w(2^κ_i + e 2^k_(i+1) + u')`, the seed and mask
cells `0`. -/
def liftW (w : ℕ → E) (u : Fin C'.level.fold → Bool) (e : ℕ) : E :=
  if e < 2 ^ C'.level.mainVars then w (e * 2 ^ C'.level.fold + bitsToNat u)
  else if e < 2 ^ C'.level.mainVars + C'.level.seedMaskLen then 0
  else if e < C'.level.laneLen then
    w (2 ^ C.level.mainVars +
      ((e - (2 ^ C'.level.mainVars + C'.level.seedMaskLen)) * 2 ^ C'.level.fold + bitsToNat u))
  else 0

/-- **The claim of a lifted weight** is `Σ_j w_j o_j` over the `dim_i + |r_ood,i|` cells of the next
message. -/
theorem tclaim_liftW (hκ : C.level.mainVars = C'.level.fold + C'.level.mainVars)
    (hpad : C.level.seedMaskAuxLen + C.level.padLen = 2 ^ C'.level.fold * C'.level.auxLen)
    (w : ℕ → E) (U : (Fin C'.level.fold → Bool) → E[X]) :
    tclaim C'.level.logDomain (C'.weight (liftW C C' w)) U =
      ∑ j ∈ range (C.level.laneLen + C.level.padLen), w j * nextCell C C' U j := by
  rw [ZkCode.tclaim_weight]
  have hD : C'.level.laneLen = 2 ^ C'.level.mainVars + C'.level.seedMaskLen + C'.level.auxLen := by
    simp only [Level.laneLen, Level.seedMaskAuxLen, Level.seedMaskLen]; omega
  have hlane : ∀ u : Fin C'.level.fold → Bool, ∑ e ∈ range C'.level.laneLen, liftW C C' w u e *
      novelCoeff C'.level.logDomain (U u) (C'.position e) =
      ∑ e ∈ range (2 ^ C'.level.mainVars), w (e * 2 ^ C'.level.fold + bitsToNat u) *
        nextCell C C' U (e * 2 ^ C'.level.fold + bitsToNat u) +
      ∑ e ∈ range C'.level.auxLen,
        w (2 ^ C.level.mainVars + (e * 2 ^ C'.level.fold + bitsToNat u)) *
          nextCell C C' U (2 ^ C.level.mainVars + (e * 2 ^ C'.level.fold + bitsToNat u)) := by
    intro u
    have hu := bitsToNat_lt u
    rw [hD, sum_range_add, sum_range_add]
    have hzero : ∑ e ∈ range C'.level.seedMaskLen, liftW C C' w u (2 ^ C'.level.mainVars + e) *
        novelCoeff C'.level.logDomain (U u) (C'.position (2 ^ C'.level.mainVars + e)) = 0 :=
      sum_eq_zero fun e he ↦ by
        have he := mem_range.mp he
        simp only [liftW, show ¬ 2 ^ C'.level.mainVars + e < 2 ^ C'.level.mainVars by omega,
          show 2 ^ C'.level.mainVars + e < 2 ^ C'.level.mainVars + C'.level.seedMaskLen by omega,
          ite_true, ite_false, zero_mul]
    rw [hzero, add_zero]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine sum_congr rfl fun e he ↦ ?_
      have he := mem_range.mp he
      have hj : e * 2 ^ C'.level.fold + bitsToNat u < 2 ^ C.level.mainVars := by
        rw [hκ, pow_add]; nlinarith
      have hbits := testBit_lane e u
      simp only [liftW, he, ite_true, nextCell, hj, hbits, (lane_div_mod hu).1]
    · refine sum_congr rfl fun e he ↦ ?_
      have he := mem_range.mp he
      have hbits := testBit_lane e u
      simp only [liftW, show ¬ 2 ^ C'.level.mainVars + C'.level.seedMaskLen + e <
          2 ^ C'.level.mainVars by omega,
        show ¬ 2 ^ C'.level.mainVars + C'.level.seedMaskLen + e <
          2 ^ C'.level.mainVars + C'.level.seedMaskLen by omega,
        show 2 ^ C'.level.mainVars + C'.level.seedMaskLen + e < C'.level.laneLen by omega,
        ite_true, ite_false, nextCell, show ¬ 2 ^ C.level.mainVars +
          (e * 2 ^ C'.level.fold + bitsToNat u) < 2 ^ C.level.mainVars by omega,
        Nat.add_sub_cancel_left, hbits, (lane_div_mod hu).1]
  rw [sum_congr rfl fun u _ ↦ hlane u, sum_add_distrib, sum_lanes C'.level.fold _
    fun j ↦ w j * nextCell C C' U j, sum_lanes C'.level.fold _
    fun k ↦ w (2 ^ C.level.mainVars + k) * nextCell C C' U (2 ^ C.level.mainVars + k),
    show 2 ^ C'.level.mainVars * 2 ^ C'.level.fold = 2 ^ C.level.mainVars by
      rw [hκ, pow_add, mul_comm],
    show C'.level.auxLen * 2 ^ C'.level.fold = C.level.seedMaskAuxLen + C.level.padLen by
      rw [hpad, mul_comm],
    ← sum_range_add, Level.laneLen, add_assoc]

/-! ## The lane polynomial of level `i` -/

/-- **The lane polynomial** of the cells `o`, `Σ_(e<dim_i) o_e X_(position e)`. -/
noncomputable def ZkCode.lanePoly (o : ℕ → E) : E[X] :=
  ∑ e ∈ range C.level.laneLen, o e • novelE (C.position e)

/-- **The lane polynomial of level `i`** of the next message. -/
noncomputable abbrev prevPoly (U : (Fin C'.level.fold → Bool) → E[X]) : E[X] :=
  C.lanePoly (nextCell C C' U)

/-- The running weight `Φ` of level `i` on the next message, `Φ(position j)` on the first `dim_i`
cells. -/
def runW (Φ : List E → E) (j : ℕ) : E :=
  if j < C.level.laneLen then Φ (boolPoint C.level.logDomain (C.position j)) else 0

/-- The weight of a query at `x` on the next message, `X_(position j)(x)` on the first `dim_i`
cells. -/
noncomputable def queryW (x : E) (j : ℕ) : E :=
  if j < C.level.laneLen then (novelE (C.position j)).eval x else 0

/-- A weight that is zero from `dim_i` on reads the first `dim_i` cells. -/
private theorem sum_range_dimension {w : ℕ → E} (hw : ∀ j, C.level.laneLen ≤ j → w j = 0)
    (o : ℕ → E) :
    ∑ j ∈ range (C.level.laneLen + C.level.padLen), w j * o j =
      ∑ j ∈ range C.level.laneLen, w j * o j := by
  rw [sum_range_add, add_eq_left]
  exact sum_eq_zero fun j _ ↦ by rw [hw _ (Nat.le_add_right _ _), zero_mul]

/-- The lane polynomial has degree at most `dim_i − 1`. -/
theorem ZkCode.natDegree_lanePoly_le (o : ℕ → E) : (C.lanePoly o).natDegree ≤ C.deg := by
  refine natDegree_sum_le_of_forall_le _ _ fun e he ↦ (natDegree_smul_le _ _).trans ?_
  have hpos : C.position e < _ := position_lt C.level (mem_range.mp he)
  have hD := C.hD
  have h64 : 2 ^ C.level.logDomain ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) C.h64.le
  have hdeg : C.deg = C.level.laneLen - 1 := rfl
  rw [natDegree_map, natDegree_novel (by omega)]
  omega

/-- The low part of `X_j`, `j < 2^m`, is the indicator of `j`. -/
private theorem lowMsg_novelE {m j : ℕ} (hm : m ≤ 64) (hj : j < 2 ^ m) :
    lowMsg m (novelE j) = fun x ↦ if bitsToNat x = j then 1 else 0 := by
  have h : novelE j = msgPoly m (fun x ↦ if bitsToNat x = j then 1 else 0) := by
    simp only [msgPoly, LinearMap.coe_mk, AddHom.coe_mk, ite_smul, one_smul, zero_smul]
    rw [← Equiv.sum_comp (bitsEquiv m).symm]
    simp_rw [← bitsEquiv_val, Equiv.apply_symm_apply]
    rw [eq_comm, sum_eq_single (⟨j, hj⟩ : Fin (2 ^ m))
      (fun i _ hi ↦ ite_eq_right fun h ↦ hi (Fin.ext h)) (by simp)]
    simp
  rw [h, ← add_zero (msgPoly m _), ← mul_zero (vanE m), lowMsg_msgPoly_add hm]

/-- **The claim of a lane polynomial** is `Σ_e Φ(position e) o_e`. -/
theorem ZkCode.tclaim_lanePoly (Φ : List E → E) (o : ℕ → E) :
    tclaim C.level.logDomain Φ (fun _ : Fin 0 → Bool ↦ C.lanePoly o) =
      ∑ e ∈ range C.level.laneLen,
        Φ (boolPoint C.level.logDomain (C.position e)) * o e := by
  have hD := C.hD
  rw [tclaim, claimSum_zero]
  simp only [ZkCode.lanePoly, map_sum, map_smul]
  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun e he ↦ ?_
  have hpos : C.position e < 2 ^ C.level.logDomain :=
    (position_lt C.level (mem_range.mp he)).trans hD
  rw [lowMsg_novelE C.h64.le hpos, ← Equiv.sum_comp (bitsEquiv C.level.logDomain).symm]
  simp_rw [← boolPoint_bitsToNat, ← bitsEquiv_val, Equiv.apply_symm_apply]
  rw [sum_eq_single (⟨_, hpos⟩ : Fin (2 ^ C.level.logDomain))
    (fun i _ hi ↦ by simp [Fin.ext_iff] at hi; simp [hi]) (by simp)]
  simp only [ite_true, mul_one, mul_comm]

/-- **The running claim of the next message** is the claim of its lane polynomial of level `i`. -/
theorem tclaim_prevPoly (Φ : List E → E) (U : (Fin C'.level.fold → Bool) → E[X]) :
    tclaim C.level.logDomain Φ (fun _ : Fin 0 → Bool ↦ prevPoly C C' U) =
      ∑ j ∈ range (C.level.laneLen + C.level.padLen), runW C Φ j * nextCell C C' U j := by
  rw [sum_range_dimension C (w := runW C Φ)
    (fun j hj ↦ by simp [runW, show ¬ j < C.level.laneLen by omega]), prevPoly,
    C.tclaim_lanePoly]
  exact sum_congr rfl fun e he ↦ by rw [runW, ite_eq_left (mem_range.mp he)]

/-- **The value of the lane polynomial** at `x` is the claim of the query weight. -/
theorem eval_prevPoly (x : E) (U : (Fin C'.level.fold → Bool) → E[X]) :
    (prevPoly C C' U).eval x =
      ∑ j ∈ range (C.level.laneLen + C.level.padLen), queryW C x j * nextCell C C' U j := by
  rw [sum_range_dimension C (w := queryW C x)
    (fun j hj ↦ by simp [queryW, show ¬ j < C.level.laneLen by omega]), prevPoly,
    ZkCode.lanePoly, eval_finsetSum]
  refine sum_congr rfl fun e he ↦ ?_
  rw [Polynomial.eval_smul, smul_eq_mul, queryW, ite_eq_left (mem_range.mp he), mul_comm]

/-! ## The out-of-domain message -/

/-- **Two pairs of padded answers.** Two distinct pairs `(g, c) ≠ (g', c')` of a table on `k`
variables and `π` pads have the same answer `mle(g)(z) + Σ_q β_q c_q` at at most
`(k + 1) |F|^(k − 1 + π)` points `(z, β)`. -/
theorem card_padsOod_eq_le {F : Type} [Field F] [Fintype F] [DecidableEq F] {k π : ℕ}
    {g g' : CMlPolynomialEval F k} {c c' : Fin π → F} (hne : (g, c) ≠ (g', c')) :
    (univ.filter fun p : Vector F k × (Fin π → F) ↦
        evalMle g p.1 + ∑ q, p.2 q * c q = evalMle g' p.1 + ∑ q, p.2 q * c' q).card ≤
      (k + 1) * Fintype.card F ^ (k - 1 + π) := by
  classical
  have hF : 1 ≤ Fintype.card F := Fintype.card_pos
  by_cases hc : c = c'
  · -- With equal pads the tables differ, and each `β` leaves the zeros of `mle(g − g')`.
    subst hc
    have hg : g ≠ g' := fun h ↦ hne (by rw [h])
    have hsub : (univ.filter fun p : Vector F k × (Fin π → F) ↦
        evalMle g p.1 + ∑ q, p.2 q * c q = evalMle g' p.1 + ∑ q, p.2 q * c q) ⊆
        (univ.filter fun z : Vector F k ↦ evalMle g z = evalMle g' z) ×ˢ univ := fun p hp ↦ by
      simp only [mem_filter, mem_univ, true_and, add_left_inj] at hp
      simp [hp]
    refine (card_le_card hsub).trans ?_
    rw [card_product, card_univ, Fintype.card_fun, Fintype.card_fin, pow_add, ← mul_assoc]
    exact Nat.mul_le_mul_right _ ((card_evalMle_eq_le hg).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  · -- With distinct pads at `q` each `z` and each other `β_r` leave one `β_q`.
    obtain ⟨q, hq⟩ : ∃ q, c q ≠ c' q := by
      by_contra h
      exact hc (funext fun q ↦ not_not.mp fun hq ↦ h ⟨q, hq⟩)
    refine (card_le_card_of_injOn (t := univ)
      (fun p : Vector F k × (Fin π → F) ↦ (p.1, fun r : {r // r ≠ q} ↦ p.2 r))
      (fun _ _ ↦ mem_coe.2 (mem_univ _)) ?_).trans ?_
    · rintro ⟨z, β⟩ hp ⟨z', β'⟩ hp' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, hβ⟩ := h
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp hp'
      have hsum : ∑ r, (β r - β' r) * (c r - c' r) = 0 := by
        simp only [sub_mul, mul_sub, sum_sub_distrib]
        linear_combination hp - hp'
      rw [sum_eq_single q (fun r _ hr ↦ by
        rw [show β r = β' r from congrFun hβ ⟨r, hr⟩, sub_self, zero_mul]) (by simp)] at hsum
      have hβq : β q = β' q :=
        sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hq))
      refine Prod.ext rfl (funext fun r ↦ ?_)
      by_cases hr : r = q
      · exact hr ▸ hβq
      · exact congrFun hβ ⟨r, hr⟩
    · rw [card_univ, Fintype.card_prod, card_vector_eq_pow, Fintype.card_fun,
        Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_subtype_eq, ← pow_add]
      have := q.isLt
      exact (Nat.pow_le_pow_right hF (by omega)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-- The out-of-domain weight on the next message at `(z_i, β_i)`, `eq(z_i, j)` on the first `dim_i`
cells and `β_(i,q)` on pad cell `dim_i + q`. -/
def oodW (p : Vector E C.level.logLaneLen × (Fin C.level.padLen → E)) (j : ℕ) : E :=
  if j < C.level.laneLen then eqEval p.1.toList (boolPoint C.level.logLaneLen j)
  else if h : j - C.level.laneLen < C.level.padLen then p.2 ⟨_, h⟩ else 0

/-- **The answer of a code switch** of a tuple at `(z_i, β_i)`,
`Σ_(j<dim_i) eq(z_i, j) o_j + Σ_q β_(i,q) r_ood[q]`. -/
noncomputable def switchOod (U : (Fin C'.level.fold → Bool) → E[X])
    (p : Vector E C.level.logLaneLen × (Fin C.level.padLen → E)) : E :=
  ∑ j ∈ range (C.level.laneLen + C.level.padLen), oodW C p j * nextCell C C' U j

/-- The next message of a tuple, its `dim_i + |r_ood,i|` cells. -/
noncomputable def nextMsg (U : (Fin C'.level.fold → Bool) → E[X]) :
    Fin (C.level.laneLen + C.level.padLen) → E :=
  fun j ↦ nextCell C C' U j

/-- **Out-of-domain separation of the next list**: members of the list of `Q'` with different
next messages give different answers at `(z_i, β_i)`. -/
def SwitchSep (Q' : (Fin C'.level.fold → Bool) → Fin C'.n → E)
    (p : Vector E C.level.logLaneLen × (Fin C.level.padLen → E)) : Prop :=
  ∀ U ∈ tlist C'.dom Q' C'.A C'.deg, ∀ U' ∈ tlist C'.dom Q' C'.A C'.deg,
    nextMsg C C' U ≠ nextMsg C C' U' → switchOod C C' U p ≠ switchOod C C' U' p

/-- The table on `ood_vars_i` variables of the first `dim_i` cells of the next message. -/
noncomputable def oodTable (U : (Fin C'.level.fold → Bool) → E[X]) :
    CMlPolynomialEval E C.level.logLaneLen :=
  tableOf fun x ↦ if bitsToNat x < C.level.laneLen then nextCell C C' U (bitsToNat x) else 0

/-- `dim_i ≤ 2^ood_vars_i`. -/
theorem dimension_le_logDimension : C.level.laneLen ≤ 2 ^ C.level.logLaneLen := by
  rw [Level.logLaneLen, LeanVM.log2Ceil_eq_clog]
  exact Nat.le_pow_clog (by norm_num) _

/-- The answer is the extension of the table at `z_i` plus the pads. -/
private theorem switchOod_eq (U : (Fin C'.level.fold → Bool) → E[X])
    (p : Vector E C.level.logLaneLen × (Fin C.level.padLen → E)) :
    switchOod C C' U p = evalMle (oodTable C C' U) p.1 +
      ∑ q, p.2 q * nextCell C C' U (C.level.laneLen + q) := by
  have hk := dimension_le_logDimension C
  rw [switchOod, sum_range_add, oodTable, ← sum_eqEval_vec, ← Equiv.sum_comp
    (bitsEquiv C.level.logLaneLen).symm]
  simp_rw [← boolPoint_bitsToNat, ← bitsEquiv_val, Equiv.apply_symm_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ eqEval p.1.toList (boolPoint C.level.logLaneLen j) *
      if j < C.level.laneLen then nextCell C C' U j else 0),
    ← Nat.add_sub_cancel' hk, sum_range_add, (Fin.sum_univ_eq_sum_range
      (fun q ↦ oodW C p (C.level.laneLen + q) * nextCell C C' U (C.level.laneLen + q)) _).symm]
  have hmid : ∑ x ∈ range (2 ^ C.level.logLaneLen - C.level.laneLen),
      eqEval p.1.toList (boolPoint C.level.logLaneLen (C.level.laneLen + x)) *
        (if C.level.laneLen + x < C.level.laneLen then
          nextCell C C' U (C.level.laneLen + x) else 0) = 0 :=
    sum_eq_zero fun x _ ↦ by simp
  rw [hmid, add_zero]
  refine congrArg₂ (· + ·) (sum_congr rfl fun j hj ↦ ?_) (sum_congr rfl fun q _ ↦ ?_)
  · simp [oodW, mem_range.mp hj]
  · simp [oodW, q.isLt]

/-- Equal tables and pads give equal next messages. -/
private theorem nextMsg_eq_of_oodTable_eq {U U' : (Fin C'.level.fold → Bool) → E[X]}
    (ht : oodTable C C' U = oodTable C C' U')
    (hθ : ∀ q : Fin C.level.padLen, nextCell C C' U (C.level.laneLen + q) =
      nextCell C C' U' (C.level.laneLen + q)) :
    nextMsg C C' U = nextMsg C C' U' := by
  have hk := dimension_le_logDimension C
  funext j
  simp only [nextMsg]
  by_cases hj : (j : ℕ) < C.level.laneLen
  · have := congrFun (tableOf_injective ht) ((bitsEquiv C.level.logLaneLen).symm ⟨j, by omega⟩)
    rw [← bitsEquiv_val, Equiv.apply_symm_apply] at this
    simpa [hj] using this
  · have := hθ ⟨j - C.level.laneLen, by omega⟩
    rwa [Nat.add_sub_cancel' (by omega)] at this

open Classical in
/-- **The out-of-domain message of a code switch** (ZOOK Lemma 9.1, 9.4, Theorem 9.8,
specification section 8, row `z_i, beta_i`). For any word `Q'` of level `i + 1`, at most
`C(L_(i+1), 2) (ood_vars_i + 1) |E|^(ood_vars_i − 1 + |r_ood,i|)` of the
`|E|^(ood_vars_i + |r_ood,i|)` challenges `(z_i, β_i)` give two members of its list with different
next messages the same answer. The error is `C(L_(i+1), 2) (ood_vars_i + 1) / |E|`. -/
theorem card_switchSep_le (Q' : (Fin C'.level.fold → Bool) → Fin C'.n → E) :
    (univ.filter fun p ↦ ¬ SwitchSep C C' Q' p).card ≤ C'.listMax.choose 2 *
      ((C.level.logLaneLen + 1) * Fintype.card E ^ (C.level.logLaneLen - 1 + C.level.padLen)) := by
  set L := tlist C'.dom Q' C'.A C'.deg
  let proj : ((Fin C'.level.fold → Bool) → E[X]) →
      CMlPolynomialEval E C.level.logLaneLen × (Fin C.level.padLen → E) :=
    fun U ↦ (oodTable C C' U, fun q ↦ nextCell C C' U (C.level.laneLen + q))
  have h := card_filter_collision_le (L.image proj) univ
    (fun (p : Vector E C.level.logLaneLen × (Fin C.level.padLen → E)) a ↦
      evalMle a.1 p.1 + ∑ q, p.2 q * a.2 q) fun a _ b _ hab ↦ card_padsOod_eq_le hab
  refine (card_le_card fun p hp ↦ ?_).trans (h.trans (Nat.mul_le_mul_right _
    (Nat.choose_le_choose 2 (card_image_le.trans (C'.card_tlist_le Q')))))
  simp only [mem_filter, mem_univ, true_and, SwitchSep, not_forall, not_not] at hp ⊢
  obtain ⟨U, hU, U', hU', hne, heq⟩ := hp
  refine ⟨proj U, mem_image_of_mem _ hU, proj U', mem_image_of_mem _ hU', fun h ↦ hne ?_, ?_⟩
  · exact nextMsg_eq_of_oodTable_eq C C' (congrArg Prod.fst h)
      fun q ↦ congrFun (congrArg Prod.snd h) q
  · rwa [switchOod_eq, switchOod_eq] at heq

/-! ## The queries and `ρ_i` -/

/-- Equal next messages give equal lane polynomials of level `i`. -/
private theorem prevPoly_eq_of_nextMsg_eq {U U' : (Fin C'.level.fold → Bool) → E[X]}
    (h : nextMsg C C' U = nextMsg C C' U') : prevPoly C C' U = prevPoly C C' U' :=
  Finset.sum_congr rfl fun e he ↦ by
    rw [show nextCell C C' U e = nextCell C C' U' e from
      congrFun h ⟨e, by have := mem_range.mp he; omega⟩]

/-- **The query step** (ZOOK Lemma 9.7, 9.11). Let every polynomial of degree at most `dim_i − 1`
close to the folded word `C` that satisfies `B` violate the running claim `(Φ, σ)`, and let the
answer separate the next list. The members of the next list that satisfy `B` through their lane
polynomial, the running claim and the answer `y` agree with `C` only on a set of at most
`A_i − 1` positions. -/
theorem exists_switchAgreeSet {Cw : Fin C.n → E} {Φ : List E → E} {σ : E}
    {B : ((Fin 0 → Bool) → E[X]) → Prop}
    (hviol : TViol C.level.logDomain C.dom (fun _ ↦ Cw) Φ σ C.A C.deg B)
    {Q' : (Fin C'.level.fold → Bool) → Fin C'.n → E}
    {p : Vector E C.level.logLaneLen × (Fin C.level.padLen → E)} (hsep : SwitchSep C C' Q' p)
    (y : E) :
    ∃ S : Finset (Fin C.n), S.card + 1 ≤ C.A ∧ ∀ U ∈ tlist C'.dom Q' C'.A C'.deg,
      B (fun _ : Fin 0 → Bool ↦ prevPoly C C' U) →
        tclaim C.level.logDomain Φ (fun _ : Fin 0 → Bool ↦ prevPoly C C' U) = σ →
          switchOod C C' U p = y → ∀ v, (prevPoly C C' U).eval (C.dom v) = Cw v → v ∈ S := by
  classical
  have hA := C.dimension_le_A
  have hD := C.dimension_pos
  by_cases hex : ∃ U₀ ∈ tlist C'.dom Q' C'.A C'.deg, B (fun _ : Fin 0 → Bool ↦ prevPoly C C' U₀) ∧
      tclaim C.level.logDomain Φ (fun _ : Fin 0 → Bool ↦ prevPoly C C' U₀) = σ ∧
        switchOod C C' U₀ p = y
  · obtain ⟨U₀, hU₀, hB₀, hr₀, ha₀⟩ := hex
    refine ⟨agreeT C.dom (fun _ : Fin 0 → Bool ↦ prevPoly C C' U₀) fun _ ↦ Cw, ?_,
      fun U hU _ _ ha v hv ↦ ?_⟩
    · by_contra hS
      exact hviol _ (fun _ ↦ (C.natDegree_lanePoly_le _ : (prevPoly C C' U₀).natDegree ≤ C.deg))
        (by simp only [prevPoly] at hS ⊢; omega) hB₀ hr₀
    · have hmsg : nextMsg C C' U = nextMsg C C' U₀ := by
        by_contra hne
        exact hsep U hU U₀ hU₀ hne (ha.trans ha₀.symm)
      rw [mem_agreeT]
      intro _
      rw [← prevPoly_eq_of_nextMsg_eq C C' hmsg]
      exact hv
  · exact ⟨∅, by simp; omega, fun U hU hB hr ha ↦ absurd ⟨U, hU, hB, hr, ha⟩ hex⟩

/-- The claims of a code switch on the next message: the running weight, the out-of-domain weight
and the weight of each query. -/
noncomputable def switchW (Φ : List E → E)
    (p : Vector E C.level.logLaneLen × (Fin C.level.padLen → E)) {t : ℕ} (qs : Fin t → Fin C.n) :
    Fin (t + 2) → ℕ → E :=
  Fin.cons (runW C Φ) (Fin.cons (oodW C p) fun q ↦ queryW C (C.dom (qs q)))

/-- The values of the claims of a code switch: the running value `σ`, the answer `y` and the
folded word at each query. -/
def switchV (σ y : E) (Cw : Fin C.n → E) {t : ℕ} (qs : Fin t → Fin C.n) : Fin (t + 2) → E :=
  Fin.cons σ (Fin.cons y fun q ↦ Cw (qs q))

/-- The claim of a code switch on the next message is the running claim, the answer and the lane
polynomial of level `i` at each query. -/
private theorem tclaim_switchW (hκ : C.level.mainVars = C'.level.fold + C'.level.mainVars)
    (hpad : C.level.seedMaskAuxLen + C.level.padLen = 2 ^ C'.level.fold * C'.level.auxLen)
    (Φ : List E → E) (p : Vector E C.level.logLaneLen × (Fin C.level.padLen → E)) {t : ℕ}
    (qs : Fin t → Fin C.n)
    (U : (Fin C'.level.fold → Bool) → E[X]) (k : Fin (t + 2)) :
    tclaim C'.level.logDomain (C'.weight (liftW C C' (switchW C Φ p qs k))) U =
      (Fin.cons (tclaim C.level.logDomain Φ (fun _ : Fin 0 → Bool ↦ prevPoly C C' U))
        (Fin.cons (switchOod C C' U p) fun q ↦ (prevPoly C C' U).eval (C.dom (qs q))) :
          Fin (t + 2) → E) k := by
  rw [tclaim_liftW C C' hκ hpad]
  refine Fin.cases ?_ (fun k ↦ Fin.cases ?_ (fun q ↦ ?_) k) k
  · simp [switchW, tclaim_prevPoly]
  · simp [switchW, switchOod]
  · simp [switchW, eval_prevPoly]

open Classical in
/-- **`ρ_i` of a code switch** (ZOOK Lemma 9.11, Theorem 9.12). Let every member of the next list
that satisfies `B` through its lane polynomial, the running claim `(Φ, σ)` and the answer `y` agree
with the folded word `C` only on `S` (`exists_switchAgreeSet`). For positions not all in `S`, at
most `(t + 1) L_(i+1)` challenges `ρ` let a member of the next list that satisfies `B` satisfy the
next claim `Σ_k ρ^k (w_k, v_k)`. -/
theorem card_switchLamEsc_le (hκ : C.level.mainVars = C'.level.fold + C'.level.mainVars)
    (hpad : C.level.seedMaskAuxLen + C.level.padLen = 2 ^ C'.level.fold * C'.level.auxLen)
    {Cw : Fin C.n → E} {Φ : List E → E} {σ : E} {B : ((Fin 0 → Bool) → E[X]) → Prop}
    {Q' : (Fin C'.level.fold → Bool) → Fin C'.n → E}
    {p : Vector E C.level.logLaneLen × (Fin C.level.padLen → E)} {y : E} {S : Finset (Fin C.n)}
    (hS : ∀ U ∈ tlist C'.dom Q' C'.A C'.deg, B (fun _ : Fin 0 → Bool ↦ prevPoly C C' U) →
      tclaim C.level.logDomain Φ (fun _ : Fin 0 → Bool ↦ prevPoly C C' U) = σ →
        switchOod C C' U p = y → ∀ v, (prevPoly C C' U).eval (C.dom v) = Cw v → v ∈ S)
    {t : ℕ} (qs : Fin t → Fin C.n) (hqs : ∃ q, qs q ∉ S) :
    (univ.filter fun ξ : E ↦ ¬ TViol C'.level.logDomain C'.dom Q'
        (fun r ↦ ∑ k : Fin (t + 2), ξ ^ (k : ℕ) * C'.weight (liftW C C' (switchW C Φ p qs k)) r)
        (∑ k : Fin (t + 2), ξ ^ (k : ℕ) * switchV C σ y Cw qs k) C'.A C'.deg
        fun U ↦ B fun _ : Fin 0 → Bool ↦ prevPoly C C' U).card ≤ (t + 1) * C'.listMax := by
  refine (card_le_card fun ξ hξ ↦ ?_).trans ((card_batchEsc_le C'.level.logDomain C'.dom Q'
    C'.A C'.deg (fun k ↦ C'.weight (liftW C C' (switchW C Φ p qs k))) (switchV C σ y Cw qs)
    (fun U ↦ U ∈ tlist C'.dom Q' C'.A C'.deg ∧ B (fun _ : Fin 0 → Bool ↦ prevPoly C C' U))
    fun U hU ↦ ?_).trans ?_)
  · simp only [mem_filter, mem_univ, true_and, TViol, not_forall, not_not] at hξ ⊢
    obtain ⟨U, hdeg, hag, hB, heq⟩ := hξ
    exact ⟨U, hdeg, hag, ⟨(mem_tlist _ _ _ _ U).mpr ⟨hdeg, hag⟩, hB⟩, heq⟩
  · by_contra hall
    simp only [not_exists, not_not, tclaim_switchW C C' hκ hpad, switchV] at hall
    obtain ⟨q, hq⟩ := hqs
    exact hq (hS U hU.1 hU.2 (hall 0) (hall 1) _ (by simpa using hall q.succ.succ))
  · rw [show t + 2 - 1 = t + 1 by omega, mul_comm]
    exact Nat.mul_le_mul_left _ (C'.card_tlist_le Q')

end

end LeanPcs.Sound
