/-
  LeanPcs.Sound.Chain

  The verifier's weights of a level folded at its lane point, the claims after a code switch and at
  the start, and the fold rounds of the leanPCS opening.
-/

module

public import LeanPcs.Sound.Spec
import LeanVM.Protocol.EndToEnd.Complete.Gkr
import LeanVM.Protocol.Whir.Complete.Tables
import LeanVM.Protocol.Keccak.Rmfe
import LeanVM.Protocol.Whir.SubspaceAt
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.Protocol.EndToEnd.Front.TableFidLeanIsaBus
import LeanVM.Protocol.EndToEnd.Front.LayoutArith

/-!
# The soundness chain of the opening

The pieces of the round-by-round analysis of `verifyWhir` that read the verifier's own weights,
and the specification of the fold rounds of a level, in the form of leanVM's
(`LeanVM.Protocol.Whir.Sound.Spec`). The verifier's weights are direct sums (`linearCombination`),
so each piece is one computation.

* `ZkCode.sum_levelW`: the fold of the lane weights `levelW` by `eq(γ, ·)` is the verifier's weight
  `w'` of the folded lane (`foldedWeight`), and `ZkCode.weight_levelW_position` is the same weight
  as the level weight at the coefficient of a cell.
* `claimW_codeSwitch`: the lane weights of the claim after a code switch are the lifted weight
  `Σ_k ρ^k w_k` of `card_switchLamEsc_le`. `claimOk_laneWeights` gives each a weight for each cell.
* `ZkCode.claimW_inputClaim` is the claim of level `0`, and `ZkCode.card_startEsc_le` charges its
  batching challenge `3 L_0 / |E|` from the starting relation.
* `FoldInv` is the invariant of the fold rounds of a level and `zkFoldRoundsSpec` their
  specification. `foldsA_eq` and `dot_eqKernel_take` give the folded oracle and the verifier's
  fold of an opened row as the same fold by `eq(γ, ·)`.
-/

namespace LeanPcs.Sound

open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound Polynomial Finset
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd

@[expose] public section

/-! ## The direct sums -/

/-- One step of `linearCombination` adds `c w` to each entry of the sum. -/
private theorem foldl_combine {len e : ℕ} (he : e < len) : ∀ (ps : List (E × List E))
    (acc : List E), acc.length = len → (∀ p ∈ ps, len ≤ p.2.length) →
    (ps.foldl (fun sum (c, w) ↦ List.zipWith (· + ·) sum (w.map (c * ·))) acc).length = len ∧
      (ps.foldl (fun sum (c, w) ↦ List.zipWith (· + ·) sum (w.map (c * ·))) acc).getD e 0 =
        acc.getD e 0 + (ps.map fun p ↦ p.1 * p.2.getD e 0).sum
  | [], acc, hacc, _ => by simp [hacc]
  | (c, w) :: ps, acc, hacc, hps => by
    have hw : len ≤ w.length := hps (c, w) (by simp)
    have hlen : (List.zipWith (· + ·) acc (w.map (c * ·))).length = len := by
      simp [hacc]; omega
    obtain ⟨h1, h2⟩ := foldl_combine he ps _ hlen fun p hp ↦ hps p (by simp [hp])
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, List.map_cons, List.sum_cons, ← add_assoc]
    congr 1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_map,
      List.getElem?_eq_getElem (show e < acc.length by omega),
      List.getElem?_eq_getElem (show e < w.length by omega), Option.map_some, Option.getD_some]

/-- The sum over the pairs of two lists of `a_i b_i[e]` is a sum over the indices of the first. -/
private theorem sum_zip_getD (e : ℕ) : ∀ (a : List E) (b : List (List E)),
    ((a.zip b).map fun p ↦ p.1 * p.2.getD e 0).sum =
      ∑ i ∈ range a.length, a.getD i 0 * (b.getD i []).getD e 0
  | [], _ => by simp
  | _ :: a, [] => by simp
  | x :: a, y :: b => by
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, sum_zip_getD e a b, List.length_cons,
      sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [add_comm]

/-- **Entry `e` of a direct sum** `Σ_i c_i w_i` of vectors of at least `len` entries, `e < len`. -/
theorem getD_combine {len e : ℕ} (he : e < len) (cs : List E) (vs : List (List E))
    (hvs : ∀ v ∈ vs, len ≤ v.length) :
    (Prover.linearCombination cs vs len).length = len ∧
      (Prover.linearCombination cs vs len).getD e 0 =
        ∑ i ∈ range cs.length, cs.getD i 0 * (vs.getD i []).getD e 0 := by
  obtain ⟨h1, h2⟩ := foldl_combine he (cs.zip vs) (List.replicate len 0) (by simp)
    fun p hp ↦ hvs p.2 (List.of_mem_zip hp).2
  refine ⟨h1, ?_⟩
  rw [Prover.linearCombination, h2, sum_zip_getD]
  simp [List.getD_eq_getElem?_getD, he]

/-- Entry `e` of `zipWith`, `e` below both lengths. -/
private theorem getD_zipWith {f : E → E → E} {a b : List E} {e : ℕ} (ha : e < a.length)
    (hb : e < b.length) : (List.zipWith f a b).getD e 0 = f (a.getD e 0) (b.getD e 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem ha,
    List.getElem?_eq_getElem hb]

/-- The fold of a lane-indexed list by the equality kernel is `Σ_u eq(γ, u) f(⟨u⟩)`. -/
private theorem sum_eqKernel_getD {n : ℕ} {γ : List E} (hγ : γ.length = n) (f : ℕ → E) :
    ∑ i ∈ range (eqKernel γ).length, (eqKernel γ).getD i 0 * f i =
      ∑ u : Fin n → Bool, eqEval γ (bitsL u) * f (bitsToNat u) := by
  subst hγ
  rw [eqKernel_length, ← sum_cube_eq_range (fun j ↦ (eqKernel γ).getD j 0 * f j)]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [Complete.getD_eqKernel _ _ (bitsToNat_lt u), boolPoint_bitsToNat, Complete.eqEval_comm]

/-! ## The weights of a level at its lane point -/

/-- An entry of the mask weight is affine in the sum of the lane point. -/
private theorem exists_maskWeight_getD (mask b : ℕ) :
    ∃ a c : E, ∀ x, (maskWeight mask x).getD b 0 = a + c * x := by
  suffices h : ∀ L : List E, ∃ a c : E, ∀ x, (L ++ L.map (· * x)).getD b 0 = a + c * x from
    h (generators.take (mask / 2))
  intro L
  by_cases hb : b < L.length
  · exact ⟨L.getD b 0, 0, fun x ↦ by rw [List.getD_append _ _ _ _ hb]; simp⟩
  · refine ⟨0, L.getD (b - L.length) 0, fun x ↦ ?_⟩
    rw [List.getD_append_right _ _ _ _ (by omega), zero_add, mul_comm]
    by_cases hb' : b - L.length < L.length
    · simp [List.getElem?_eq_getElem hb', mul_comm]
    · rw [List.getD_eq_default _ _ (by simpa using hb'), List.getD_eq_default _ _ (by omega),
        mul_zero]

namespace ZkCode

variable (C : ZkCode)

/-- **The weight of the folded lane has a weight for each cell.** -/
theorem length_foldedWeight {claim : Model.Claim} (hc : C.ClaimOk claim) (ε : E) (γ : List E) :
    (Model.foldedWeight C.level claim ε γ).length = C.level.laneLen := by
  have h := (getD_combine C.dimension_pos (eqKernel γ) claim.weights fun v hv ↦ (hc v hv).ge).1
  rw [Model.foldedWeight, List.length_zipWith, h]
  simp only [List.length_append, List.length_replicate, C.hmask, Level.laneLen,
    Level.seedMaskAuxLen, Level.seedMaskLen]
  omega

/-- **The fold of the lane weights of a level** by `eq(γ, ·)` is the verifier's weight of the cell
on the folded lane (`foldedWeight`). -/
theorem sum_levelW {claim : Model.Claim} (hc : C.ClaimOk claim) {γ : List E}
    (hγ : γ.length = C.level.fold) (ε : E) {e : ℕ} (he : e < C.level.laneLen) :
    ∑ u, eqEval γ (bitsL u) * C.levelW claim ε u e =
      (Model.foldedWeight C.level claim ε γ).getD e 0 := by
  obtain ⟨hlen, hget⟩ := getD_combine he (eqKernel γ) claim.weights fun v hv ↦ (hc v hv).ge
  have hmasks : (List.replicate (2 ^ C.level.mainVars + C.level.seedLen) (0 : E) ++
      maskWeight C.level.maskLen (sumE γ) ++ List.replicate C.level.auxLen 0).length =
        C.level.laneLen := by
    simp only [List.length_append, List.length_replicate, C.hmask, Level.laneLen,
      Level.seedMaskAuxLen, Level.seedMaskLen]
    omega
  rw [Model.foldedWeight, getD_zipWith (by omega) (by omega), hget, sum_eqKernel_getD hγ]
  simp only [levelW, mul_add, sum_add_distrib, mul_left_comm _ ε, ← Finset.mul_sum, claimW]
  rw [add_comm]
  congr 1
  -- The mask weights.
  have hoff : C.level.seedMaskLen = C.level.seedLen + C.level.maskLen := rfl
  by_cases h1 : e < 2 ^ C.level.mainVars + C.level.seedLen
  · have hm : ∀ u, C.maskW u e = 0 := fun u ↦ ite_eq_right (by omega)
    rw [List.getD_append _ _ _ _ (by simp [C.hmask]; omega),
      List.getD_append _ _ _ _ (by simp; omega)]
    simp [hm]
  by_cases h2 : e < 2 ^ C.level.mainVars + C.level.seedMaskLen
  · obtain ⟨a, c, hac⟩ :=
      exists_maskWeight_getD C.level.maskLen (e - (2 ^ C.level.mainVars + C.level.seedLen))
    have hm : ∀ u, C.maskW u e = a + c * sumE (bitsL u) := fun u ↦ by
      simp only [maskW, show 2 ^ C.level.mainVars + C.level.seedLen ≤ e ∧
        e < 2 ^ C.level.mainVars + C.level.seedMaskLen by omega, and_self, ite_true]
      exact hac _
    rw [List.getD_append _ _ _ _ (by simp [C.hmask]; omega),
      List.getD_append_right _ _ _ _ (by simp; omega), List.length_replicate, hac]
    simp only [hm]
    exact sum_eqEval_mul_of_multilinear (f := fun x ↦ a + c * sumE x) hγ
      (isMultilinearFn_sumE C.level.fold a c)
  · have hm : ∀ u, C.maskW u e = 0 := fun u ↦ ite_eq_right (by omega)
    rw [List.getD_append_right _ _ _ _ (by simp [C.hmask]; omega)]
    simp [hm, List.getD_eq_getElem?_getD]

/-- **The level weight at the coefficient of a cell** with its lane variables bound to `γ` is the
verifier's weight of the cell on the folded lane. -/
theorem weight_levelW_position {claim : Model.Claim} (hc : C.ClaimOk claim) {γ : List E}
    (hγ : γ.length = C.level.fold) (ε : E) {e : ℕ} (he : e < C.level.laneLen) :
    C.weight (C.levelW claim ε) (γ ++ boolPoint C.level.logDomain (C.position e)) =
      (Model.foldedWeight C.level claim ε γ).getD e 0 := by
  rw [C.weight_append_position _ hγ he, C.sum_levelW hc hγ ε he]

end ZkCode

/-! ## The claim after a code switch -/

variable (C C' : ZkCode)

/-- **Each lane weight of `laneWeights` has a weight for each cell** of a lane. -/
theorem claimOk_laneWeights (value : E) (message : List E) :
    C.ClaimOk ⟨value, Model.laneWeights C.level message⟩ := fun w hw ↦ by
  simp only [Model.laneWeights, List.mem_map, List.mem_range] at hw
  obtain ⟨u, -, rfl⟩ := hw
  simp only [List.length_append, List.length_map, List.length_range, List.length_replicate,
    Level.laneLen, Level.seedMaskAuxLen]
  omega

/-- The weight of the switch claims batched by `ρ` is the running weight, `ρ` times the
out-of-domain weight and `ρ^(q+2)` times each query's. -/
private theorem sum_switchW (Φ : List E → E)
    (p : Vector E C.level.logLaneLen × (Fin C.level.padLen → E)) {t : ℕ} (qs : Fin t → Fin C.n)
    (ξ : E) (j : ℕ) :
    ∑ k : Fin (t + 2), ξ ^ (k : ℕ) * switchW C Φ p qs k j = runW C Φ j + ξ * oodW C p j +
      ∑ q : Fin t, ξ ^ ((q : ℕ) + 2) * queryW C (C.dom (qs q)) j := by
  simp [Fin.sum_univ_succ, switchW, add_assoc, pow_succ, mul_assoc]

/-- The query weights of a code switch, `Σ_q λ^(q+2) g(x_q)`. -/
private theorem sumE_zipWith_powersFrom (ξ : E) {t : ℕ} (f : Fin t → ℕ) (h : ℕ → List K)
    (g : E → List K → E) :
    sumE (List.zipWith g (powersFrom (ξ * ξ) ξ (List.ofFn f).length) ((List.ofFn f).map h)) =
      ∑ q : Fin t, g (ξ ^ ((q : ℕ) + 2)) (h (f q)) := by
  have h : List.zipWith g (powersFrom (ξ * ξ) ξ (List.ofFn f).length) ((List.ofFn f).map h) =
      List.ofFn fun q ↦ g (ξ ^ ((q : ℕ) + 2)) (h (f q)) := by
    refine List.ext_getElem (by simp [length_powersFrom]) fun q h₁ h₂ ↦ ?_
    have hq : q < t := by simpa using h₂
    have hp := LeanVM.Protocol.KeccakGkr.powersFrom_getD (ξ * ξ) ξ (List.ofFn f).length q
      (by simpa using hq)
    rw [List.getD_eq_getElem _ _ (by rw [length_powersFrom]; simpa using hq)] at hp
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_ofFn, hp]
    congr 1
    ring
  rw [h, Complete.sumE_eq, List.sum_ofFn]

/-- **The weight of the next message at cell `j`** is the batch of the running weight, the
out-of-domain weight and the query weights at `j`. -/
private theorem getD_messageWeight {claim : Model.Claim} (hc : C.ClaimOk claim) {γ : List E}
    (hγ : γ.length = C.level.fold) (ε ξ : E)
    (p : Vector E C.level.logLaneLen × (Fin C.level.padLen → E)) {t : ℕ} (qs : Fin t → Fin C.n)
    {j : ℕ} (hj : j < C.level.laneLen + C.level.padLen) :
    (Model.messageWeight C.level (Model.foldedWeight C.level claim ε γ) p.1.toList (List.ofFn p.2)
        ξ (List.ofFn fun q ↦ (qs q : ℕ))).getD j 0 =
      ∑ k : Fin (t + 2), ξ ^ (k : ℕ) *
        switchW C (fun r ↦ C.weight (C.levelW claim ε) (γ ++ r)) p qs k j := by
  have hlen := C.length_foldedWeight hc ε γ
  rw [sum_switchW, Model.messageWeight]
  by_cases hjD : j < C.level.laneLen
  · rw [List.getD_append _ _ _ _ (by simp [hlen, hjD])]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
      List.getElem?_eq_getElem (show j < (Model.foldedWeight C.level claim ε γ).length by omega),
      Option.map_some, Option.getD_some, zero_add]
    simp only [runW, oodW, queryW, hjD, ite_true]
    rw [C.weight_levelW_position hc hγ ε hjD, List.getD_eq_getElem _ _ (by omega), Model.eqAt,
      Vector.length_toList, Front.selectorPoint_eq_boolPoint, sumE_zipWith_powersFrom]
    refine congrArg _ (sum_congr rfl fun q _ ↦ ?_)
    have hpos := (position_lt C.level hjD).trans C.hD
    rw [Model.whatAt, ofK_novel_subspaceAt (hpos.trans (Nat.pow_lt_pow_right (by norm_num)
      (by omega))) (hpos.trans (Nat.pow_lt_pow_right (by norm_num) C.h64)), ZkCode.dom_apply]
  · have hpd : j - C.level.laneLen < C.level.padLen := by omega
    rw [List.getD_append_right _ _ _ _ (by simp [hlen]; omega)]
    simp only [List.length_map, List.length_zipIdx, hlen, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_ofFn, hpd]
    simp [runW, oodW, queryW, hjD, hpd]

/-- **The claim after a code switch** (`codeSwitch`). The lane weights of level `i + 1` of the
verifier's next claim are the lifted weight `Σ_k ρ^k w_k` of the running claim, the out-of-domain
claim and the queries on the next message. -/
theorem claimW_codeSwitch (hκ : C.level.mainVars = C'.level.fold + C'.level.mainVars)
    (hpad : C.level.seedMaskAuxLen + C.level.padLen = 2 ^ C'.level.fold * C'.level.auxLen)
    {claim : Model.Claim} (hc : C.ClaimOk claim) {γ : List E} (hγ : γ.length = C.level.fold)
    (ε ξ value : E) (p : Vector E C.level.logLaneLen × (Fin C.level.padLen → E)) {t : ℕ}
    (qs : Fin t → Fin C.n) (u : Fin C'.level.fold → Bool) (e : ℕ) :
    C'.claimW ⟨value, Model.laneWeights C'.level
        (Model.messageWeight C.level (Model.foldedWeight C.level claim ε γ)
          p.1.toList (List.ofFn p.2) ξ (List.ofFn fun q ↦ (qs q : ℕ)))⟩ u e =
      liftW C C' (fun j ↦ ∑ k : Fin (t + 2), ξ ^ (k : ℕ) *
        switchW C (fun r ↦ C.weight (C.levelW claim ε) (γ ++ r)) p qs k j) u e := by
  have hu := bitsToNat_lt u
  have hD : C'.level.laneLen = 2 ^ C'.level.mainVars + C'.level.seedMaskLen + C'.level.auxLen := by
    simp only [Level.laneLen, Level.seedMaskAuxLen]; omega
  have hmain : 2 ^ C.level.mainVars = 2 ^ C'.level.mainVars * 2 ^ C'.level.fold := by
    rw [hκ, pow_add, mul_comm]
  have hdimC : C.level.laneLen = 2 ^ C.level.mainVars + C.level.seedMaskAuxLen := rfl
  simp only [ZkCode.claimW, Model.laneWeights, Level.messageIndex, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hu, Option.map_some, Option.getD_some,
    Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  unfold liftW
  split_ifs with h1 h2 h3
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
    simp only [List.getElem?_map, List.getElem?_range h1, Option.map_some, Option.getD_some]
    rw [← List.getD_eq_getElem?_getD]
    exact getD_messageWeight C hc hγ ε ξ p qs (by nlinarith)
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_replicate, ite_eq_left (by simp; omega)]
    rfl
  · have ha : e - (2 ^ C'.level.mainVars + C'.level.seedMaskLen) < C'.level.auxLen := by omega
    rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append, List.length_map, List.length_range, List.length_replicate,
      List.getElem?_map]
    rw [List.getElem?_range (by omega), Option.map_some, Option.getD_some,
      ← List.getD_eq_getElem?_getD,
      show (2 ^ C'.level.mainVars + (e - (2 ^ C'.level.mainVars + C'.level.seedMaskLen))) *
          2 ^ C'.level.fold + bitsToNat u =
        2 ^ C.level.mainVars + ((e - (2 ^ C'.level.mainVars + C'.level.seedMaskLen)) *
          2 ^ C'.level.fold + bitsToNat u) by rw [hmain]; ring]
    exact getD_messageWeight C hc hγ ε ξ p qs (by rw [hdimC]; nlinarith)
  · rw [List.getElem?_eq_none (by simp; omega)]
    rfl

/-! ## The start of the opening -/

namespace ZkCode

variable {C}

/-- **The lane weights of level `0`** at `ε` are the caller's weights at `z` plus `ε` and `ε²`
times the commitment's at `z^(0)` and `z^(1)`. -/
theorem claimW_inputClaim (haux : C.level.auxLen = 0)
    (z z0 z1 : Vector E (C.level.fold + C.level.mainVars)) (value ood0 ood1 ε : E)
    (u : Fin C.level.fold → Bool) (e : ℕ) :
    C.claimW (Model.inputClaim C.level
        [(z.toList, value), (z0.toList, ood0), (z1.toList, ood1)] ε) u e =
      C.inputW z u e + ε * C.inputW z0 u e + ε ^ 2 * C.inputW z1 u e := by
  have hu := bitsToNat_lt u
  simp only [ZkCode.claimW, Model.inputClaim, Model.laneWeights, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hu, Option.map_some, Option.getD_some,
    Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  by_cases h1 : e < 2 ^ C.level.mainVars
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
    simp only [List.getElem?_map, List.getElem?_range h1, Option.map_some, Option.getD_some]
    have hj := C.level.cell_lt hu h1
    obtain ⟨-, hget⟩ := getD_combine hj (powers ε 3)
      [eqKernel z.toList, eqKernel z0.toList, eqKernel z1.toList] (by simp [eqKernel_length])
    rw [← List.getD_eq_getElem?_getD, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
      List.length_cons, List.length_cons, List.length_cons, List.length_nil, hget]
    simp only [inputW, h1, ite_true, powers, powersFrom, List.length_cons, List.length_nil,
      Nat.reduceAdd, sum_range_succ, sum_range_zero, List.getD_cons_zero, List.getD_cons_succ,
      zero_add, one_mul]
    have hj' : ∀ w : Vector E (C.level.fold + C.level.mainVars),
        Level.messageIndex C.level (bitsToNat u) e < 2 ^ w.toList.length := fun w ↦ by
      rw [Vector.length_toList]; exact hj
    rw [Complete.getD_eqKernel _ _ (hj' z), Complete.getD_eqKernel _ _ (hj' z0),
      Complete.getD_eqKernel _ _ (hj' z1)]
    simp only [Vector.length_toList, Complete.eqEval_comm (boolPoint _ _)]
    ring
  · have hz : ∀ w : Vector E (C.level.fold + C.level.mainVars), C.inputW w u e = 0 :=
      fun _ ↦ ite_eq_right h1
    simp only [hz, mul_zero, add_zero]
    by_cases h2 : e < 2 ^ C.level.mainVars + C.level.seedMaskLen
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega),
        List.getElem?_replicate, ite_eq_left (by simp; omega)]
      rfl
    · rw [List.getElem?_append_right (by simp; omega)]
      simp [haux]

/-- The weight of a level is linear in its lane weights. -/
private theorem weight_add_mul (W W' : (Fin C.level.fold → Bool) → ℕ → E) (c : E) :
    C.weight (fun u e ↦ W u e + c * W' u e) = fun r ↦ C.weight W r + c * C.weight W' r := by
  funext r
  simp only [ZkCode.weight, add_mul, sum_add_distrib, Finset.mul_sum, mul_assoc]

/-- The value of the claim of level `0` is `y + ε y_0 + ε² y_1`. -/
theorem inputClaim_value (level : Level) (z z0 z1 : List E)
    (value ood0 ood1 ε : E) :
    (Model.inputClaim level [(z, value), (z0, ood0), (z1, ood1)] ε).value =
      value + ε * ood0 + ε ^ 2 * ood1 := by
  simp only [Model.inputClaim, dot, powers, powersFrom, List.map, List.length, List.zipWith,
    List.foldl]
  ring

open Classical in
/-- **The batching challenge of level `0` from the start** (ZOOK Theorem 6.3, specification
section 8, row `eps_0`). Let every member of the list of `Q` whose commitment values at
`(z^(0), z^(1))` are `(y_0, y_1)` have a table whose extension at `z` is not `y`. At most `3 L_0`
challenges `ε` let a member of the list satisfy the verifier's batched claim
`μ̃_0 + ε (y + ε y_0 + ε² y_1)`. -/
theorem card_startEsc_le (haux : C.level.auxLen = 0)
    (Q : (Fin C.level.fold → Bool) → Fin C.n → E)
    (z z0 z1 : Vector E (C.level.fold + C.level.mainVars)) (value ood0 ood1 maskSum : E)
    (hpre : ∀ U ∈ tlist C.dom Q C.A C.deg, C.oodValues U (z0, z1) = (ood0, ood1) →
      CompPoly.CMlPolynomialEval.evalMle (C.tableOf U) z ≠ value) :
    (univ.filter fun ε : E ↦ ¬ TViol C.level.logDomain C.dom Q
        (C.weight (C.levelW (Model.inputClaim C.level
          [(z.toList, value), (z0.toList, ood0), (z1.toList, ood1)] ε) ε))
        (maskSum + ε * (Model.inputClaim C.level
          [(z.toList, value), (z0.toList, ood0), (z1.toList, ood1)] ε).value) C.A C.deg
        fun _ ↦ True).card ≤ 3 * C.listMax := by
  refine (card_le_card fun ε hε ↦ ?_).trans (card_batchEsc_zero_le C Q (C.weight C.maskW)
    (C.weight (C.inputW z)) (C.weight (C.inputW z0)) (C.weight (C.inputW z1)) maskSum value ood0
    ood1 fun U ↦ U ∈ tlist C.dom Q C.A C.deg)
  simp only [mem_filter, mem_univ, true_and, TViol, not_forall, not_not] at hε ⊢
  obtain ⟨U, hdeg, hag, -, hc⟩ := hε
  have hU := (mem_tlist _ _ _ _ U).mpr ⟨hdeg, hag⟩
  refine ⟨U, hdeg, hag, ⟨hU, ?_⟩, ?_⟩
  · rw [C.tclaim_inputW, C.tclaim_inputW, C.tclaim_inputW]
    by_cases ho : C.oodValues U (z0, z1) = (ood0, ood1)
    · exact Or.inr (Or.inl (hpre U hU ho))
    · simp only [ZkCode.oodValues, Prod.mk.injEq, not_and_or] at ho
      exact Or.inr (Or.inr ho)
  · have hw' : C.levelW (Model.inputClaim C.level
          [(z.toList, value), (z0.toList, ood0), (z1.toList, ood1)] ε) ε =
        fun u e ↦ ((C.maskW u e + ε * C.inputW z u e) + ε ^ 2 * C.inputW z0 u e) +
          ε ^ 3 * C.inputW z1 u e :=
      funext fun u ↦ funext fun e ↦ by
        rw [ZkCode.levelW, C.claimW_inputClaim haux]; ring
    simp only [hw', weight_add_mul, inputClaim_value] at hc
    rw [hc]
    ring

end ZkCode

/-! ## The fold rounds -/

/-- One round of `foldsA` is the scalar fold of lanes `2k` and `2k + 1`. -/
private theorem foldsA_singleton {n : ℕ} (α : E) (O : ℕ → Fin n → E) (k : ℕ) (v : Fin n) :
    foldsA [α] O k v = O (2 * k) v + α * (O (2 * k + 1) v - O (2 * k) v) := by
  simp only [foldsA, foldsC, List.foldl_cons, List.foldl_nil, foldC]
  rw [CharTwo.sub_eq_add, add_comm (O (2 * k + 1) v)]

/-- **The folded oracle** is the fold of its lanes by `eq(γs, ·)`. -/
theorem foldsA_eq {n : ℕ} : ∀ (γs : List E) (O : ℕ → Fin n → E) (k : ℕ) (v : Fin n),
    foldsA γs O k v = ∑ u : Fin γs.length → Bool,
      eqEval γs (bitsL u) * O (k * 2 ^ γs.length + bitsToNat u) v
  | [], O, k, v => by simp [foldsA, foldsC, bitsToNat]
  | α :: γs, O, k, v => by
    rw [foldsA_cons, foldsA_eq γs, List.length_cons,
      ← (Fin.consEquiv fun _ : Fin (γs.length + 1) ↦ Bool).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool, ← sum_add_distrib]
    refine sum_congr rfl fun u _ ↦ ?_
    have h2 := Complete.two_eq_zero_E
    simp only [Fin.consEquiv_apply, bitsToNat_cons, Bool.toNat_true, Bool.toNat_false,
      foldsA_singleton]
    rw [bitsL_cons, bitsL_cons, Complete.eqEval_cons, Complete.eqEval_cons]
    rw [show 2 * (k * 2 ^ γs.length + bitsToNat u) = k * 2 ^ (γs.length + 1) + (0 + 2 *
      bitsToNat u) by ring, show k * 2 ^ (γs.length + 1) + (0 + 2 * bitsToNat u) + 1 =
        k * 2 ^ (γs.length + 1) + (1 + 2 * bitsToNat u) by ring]
    simp only [bitE, ite_true, Bool.false_eq_true, ite_false, add_zero]
    linear_combination (-(eqEval γs (bitsL u) * α * O (k * 2 ^ (γs.length + 1) +
      (0 + 2 * bitsToNat u)) v) - eqEval γs (bitsL u) * O (k * 2 ^ (γs.length + 1) +
        (1 + 2 * bitsToNat u)) v) * h2

/-- The dot product with a list cut to the length of the first is the sum of the products. -/
private theorem dot_take_eq_sum : ∀ a b : List E,
    dot a (b.take a.length) = ∑ j ∈ range a.length, a.getD j 0 * b.getD j 0
  | [], _ => by simp [dot]
  | _ :: a, [] => by simp [dot]
  | x :: a, y :: b => by
    have ih := dot_take_eq_sum a b
    rw [dot, ← List.sum_eq_foldl] at ih ⊢
    rw [List.length_cons, List.take_succ_cons, List.zipWith_cons_cons, List.sum_cons, ih,
      sum_range_succ']
    simp [add_comm]

/-- **The verifier's fold of an opened row** (`codeSwitch`, `baseCase`) is the fold of its
first `2^l` values by `eq(γ, ·)`. -/
theorem dot_eqKernel_take (γ values : List E) :
    dot (eqKernel γ) (values.take (eqKernel γ).length) =
      ∑ u : Fin γ.length → Bool, eqEval γ (bitsL u) * values.getD (bitsToNat u) 0 := by
  rw [dot_take_eq_sum, eqKernel_length, ← sum_cube_eq_range]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [Complete.getD_eqKernel _ _ (bitsToNat_lt u), boolPoint_bitsToNat, Complete.eqEval_comm]

/-- **The fold invariant** of a level after the rounds `γs`. The oracle `O` folded by `γs`
violates the running claim `(Φ(γs, ·), σ)` at `(A_i, dim_i − 1)` for the tuples that satisfy `B`
pulled back through the rounds. -/
def FoldInv (O : ℕ → Fin C.n → E) (Φ : List E → E) (B : TPred) (γs : List E) (σ : E) : Prop :=
  γs.length ≤ C.level.fold ∧
    TViol C.level.logDomain C.dom (rowsOf (C.level.fold - γs.length) (foldsA γs O))
      (fun r ↦ Φ (γs ++ r)) σ C.A C.deg
      (predFrom C.dom C.deg C.A O γs B (C.level.fold - γs.length))

open Classical in
/-- **A fold round's escapes** (ZOOK Lemma 6.6, specification section 8, row `gamma_{i,j}`). From
the invariant after `j` rounds, every round polynomial with `q(0) + q(1) = σ` leaves at most
`2^(k_i − j − 1) ⌊B_i⌋ + 2 L_i` challenges after which the invariant fails. -/
theorem ZkCode.card_foldInvEsc_le {Φ : List E → E}
    (hΦ : IsMultiaffine (C.level.fold + C.level.logDomain) Φ) {Bexc : ℝ}
    (hline : ReedSolomon.LineExactAgreementBound C.dom (C.deg + 1) C.A Bexc)
    {O : ℕ → Fin C.n → E} {B : TPred} {γs : List E} {σ : E} (hj : γs.length < C.level.fold)
    (hI : FoldInv C O Φ B γs σ) {quad : List E} (hq : QuadOK quad σ) :
    (univ.filter fun α ↦ ¬ FoldInv C O Φ B (γs ++ [α]) (polyEval quad α)).card ≤
      2 ^ (C.level.fold - (γs.length + 1)) * ⌊Bexc⌋₊ + 2 * C.listMax := by
  obtain ⟨-, hv⟩ := hI
  obtain ⟨m, hm⟩ : ∃ m, m = C.level.fold - (γs.length + 1) := ⟨_, rfl⟩
  rw [← hm]
  have hm1 : C.level.fold - γs.length = m + 1 := by omega
  rw [tviol_rowsOf_congr (B := predFrom C.dom C.deg C.A O γs B) hm1] at hv
  have hΦ' : IsMultiaffine (m + 1 + C.level.logDomain) fun r ↦ Φ (γs ++ r) :=
    IsMultiaffine.append (by rw [show γs.length + (m + 1 + C.level.logDomain) =
      C.level.fold + C.level.logDomain by omega]; exact hΦ) γs rfl
  have hfloor : ReedSolomon.LineExactAgreementBound C.dom (C.deg + 1) C.A (⌊Bexc⌋₊ : ℝ) :=
    fun f g ↦ (hline f g).imp fun _ hex ↦ ⟨by exact_mod_cast Nat.le_floor hex.1, hex.2⟩
  refine (card_le_card fun α hα ↦ ?_).trans ((card_foldEsc_le C.level.logDomain C.dom _ _ σ C.A
    C.deg hfloor hΦ' hv hq).trans ?_)
  · simp only [mem_filter, mem_univ, true_and, FoldInv, not_and] at hα
    rw [foldEsc, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have hα' := hα (by simp; omega)
    have hlen : C.level.fold - (γs ++ [α]).length = m := by
      rw [List.length_append, List.length_singleton]; omega
    rw [hlen, rowsOf_foldsA_concat, predFrom_concat] at hα'
    convert hα' using 2
    simp only [List.append_assoc, List.singleton_append]
  · rw [add_comm]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (C.card_tlist_le _)) _

section FoldRounds

open LeanVM.Protocol.Compile VerifierProgram

variable {C} (Ocs : List (ℕ × ℕ × Word) → ℕ → Fin C.n → E) (Φ : List E → E)
  (Bcs : List (ℕ × ℕ × Word) → TPred)

/-- **The fold rounds' specification** (`sumcheck` over the lane variables of a level). From the
fold invariant after `γs` and an extra invariant `X` of the commitments, the `k` remaining rounds
keep both, each round within `eFold` of its index, and return the invariant with their `k` lane
points appended. -/
noncomputable def zkFoldRoundsSpec {εmax : ENNReal} (X : CInv)
    (hΦ : IsMultiaffine (C.level.fold + C.level.logDomain) Φ) {Bexc : ℝ}
    (hline : ReedSolomon.LineExactAgreementBound C.dom (C.deg + 1) C.A Bexc)
    (hε : ∀ j < C.level.fold, eFold C Bexc (j + 1) ≤ εmax) :
    (k : ℕ) → (γs : List E) → (σ : E) → γs.length + k = C.level.fold →
      Spec (sumcheck σ 3 (List.replicate k none))
        (fun h ↦ FoldInv C (Ocs (commits h)) Φ (Bcs (commits h)) γs σ ∧ X (commits h))
        (fun x h ↦ (FoldInv C (Ocs (commits h)) Φ (Bcs (commits h)) (γs ++ x.1) x.2 ∧
          X (commits h)) ∧ x.1.length = k) εmax 0 0
  | 0, γs, σ, _ => (Spec.ret ([], σ)).mono (fun _ h ↦ ⟨by simpa using h, rfl⟩) (fun _ _ h ↦ h)
      le_rfl le_rfl le_rfl
  | k + 1, γs, σ, hk => Spec.congr (sumcheck_succ σ k).symm <|
    (roundPolyInv (fun cs ↦ FoldInv C (Ocs cs) Φ (Bcs cs) γs σ ∧ X cs) σ
        (T := eFold C Bexc (γs.length + 1) + 0) (by simpa using hε _ (by omega))).bind'
      fun quad ↦
    (Spec.sampleE (Pre := fun h ↦ QuadOK quad σ ∧ (FoldInv C (Ocs (commits h)) Φ
        (Bcs (commits h)) γs σ ∧ X (commits h)))
      (Post := fun c h ↦ FoldInv C (Ocs (commits h)) Φ (Bcs (commits h)) (γs ++ [c])
        (polyEval quad c) ∧ X (commits h)) (εmax := εmax) (T := 0)
      (eFold C Bexc (γs.length + 1)) fun h₀ hp ↦ by
        rw [eFold, ENNReal.div_eq_inv_mul]
        gcongr
        refine (card_le_card fun c hc ↦ ?_).trans
          (C.card_foldInvEsc_le hΦ hline (by omega) hp.2.1 hp.1)
        have hs : commits (h₀ ++ [Ev.sample c]) = commits h₀ := by
          rw [commits_append]
          simp [commits]
        simp only [mem_filter, mem_univ, true_and, hs] at hc ⊢
        exact fun h ↦ hc ⟨h, hp.2.2⟩).bind' fun c ↦
    ((zkFoldRoundsSpec X hΦ hline hε k (γs ++ [c]) (polyEval quad c) (by simp; omega)).mono
        (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun x ↦
      (Spec.ret (c :: x.1, x.2)).mono (fun _ h ↦ ⟨by simpa using h.1, by simp [h.2]⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end FoldRounds

end

end LeanPcs.Sound
