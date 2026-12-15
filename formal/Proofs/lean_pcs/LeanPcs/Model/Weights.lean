module

public import LeanPcs.Model.Verifier
public import Common.FieldLaws
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import LeanVM.Guest.Value.Bits
import LeanVM.Protocol.EndToEnd.Complete.BusStack
import LeanVM.Protocol.EndToEnd.Front.LayoutArith
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.Protocol.Whir.Complete.Tables
import LeanVM.Protocol.Whir.SubspaceAt
import LeanVM.ToMathlib.Nat
import LeanVM.ToMathlib.List
import LeanVM.Protocol.EndToEnd.Complete.TableMath
import LeanVM.Protocol.Whir.Sound.Novel
import LeanVM.Protocol.Whir.Sound.Spec
import LeanVM.Protocol.Keccak.Words

/-!
# The weights of the verifier against the whole-vector model

The verifier of the statement computes the weights of a code switch in compressed forms. The
lemmas here state each form as the plain sum of the whole-vector model (`LeanPcs.Model`).

* `novel_eq_prod`, `novel_add_two_pow`: `X_j` at the values `What_b` is the product of `What_b`
  over the bits `b` of `j`, and `X_(c + 2^k) = X_c What_k` for `c < 2^k`.
* `novel_subspaceAtLeaf`: below `2^logLaneLen`, `X_j` at the values `subspaceAtLeaf` of a leaf is
  `X_j` at the values `whatAt` of the model.
* `getD_novelBasis`, `getD_toWeightOrder`, `novelBasis_toWeightOrder`: the novel basis in the
  weight order holds `X_(position e)` at cell `e`.
* `carriedOodWeight_eq`: the out-of-domain weight of the carried cells is `λ eq(oodPoint, 2^d + k)`
  at carried cell `k`.
* `inducedWeight_eq_sum`: the batched query weight on the main cells with the carry form is the
  plain sum `Σ_q w_q Σ_e eq(point, e) X_(start + e)(K(x_q))`. After `b` coordinates, the two
  accumulators of a query are the partial sums `carrySum b 0` and `carrySum b 1` over `e < 2^b`
  without and with a carry out of bit `b - 1` of `start mod 2^b + e` (`foldl_carryStep`).
* `inducedAuxWeight_eq_sum`: the batched query weight on the aux cells of the next level is the
  plain sum `Σ_q w_q Σ_u eq(α, u) φ_k X_k(K(x_q))` over the cells `k = h 2^ℓ + u` of aux cell `h`,
  with the factor `φ_k` of `cellFactor`. `cellFactor_mul_novel` states `φ_k X_k` as the
  model's `X_(position (2^d + k))` at the values `whatAt`, the coefficient of cell `2^d + k` of the
  folded lane, and `cellFactor_pad` gives `φ_k = 0` on the pad. `inducedAuxWeight_eq_messageWeight`
  combines them: `λ²` times entry `h` is the fold at `α` of the query part of the model's message
  weight (`messageWeight`) on the cells `2^d + h 2^ℓ + u`.
-/

@[expose] public section

namespace LeanPcs.Model

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Finset
open LeanVM.Protocol.Whir.Sound (sumE_eq_sum)
open LeanVM.Protocol.KeccakGkr (sum_map_range)

/-! ## The novel basis -/

/-- The product of the entries of `l` from index `k` whose index is a bit of `j`. -/
private theorem foldl_filter_zipIdx (j : Nat) : ∀ (l : List K) (k : Nat) (a : K),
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

/-- **`X_j` at the values `What_b`** is the product of `What_b` over the bits `b` of `j`. -/
private theorem novel_eq_prod (j : Nat) (what : List K) :
    novel j what = ∏ b ∈ range what.length, if j.testBit b then what.getD b 0 else 1 := by
  rw [novel, foldl_filter_zipIdx, one_mul]
  simp only [zero_add]

/-- For `j < 2^L`, `X_j` reads only the values `What_b` with `b < L`. -/
private theorem novel_eq_prod_range {j L : Nat} (hj : j < 2 ^ L) {what : List K}
    (hL : L ≤ what.length) :
    novel j what = ∏ b ∈ range L, if j.testBit b then what.getD b 0 else 1 := by
  rw [novel_eq_prod]
  refine (prod_subset (range_subset_range.mpr hL) fun b _ hn ↦ ?_).symm
  rw [Nat.testBit_lt_two_pow (hj.trans_le (Nat.pow_le_pow_right (by norm_num) (by simpa using hn)))]
  simp

/-- **`X_(c + 2^k) = X_c What_k`** for `c < 2^k` and a value `What_k`. -/
private theorem novel_add_two_pow {c k : Nat} (hc : c < 2 ^ k) {what : List K}
    (hk : k < what.length) :
    novel (c + 2 ^ k) what = novel c what * what.getD k 0 := by
  have hmem : k ∈ range what.length := mem_range.mpr hk
  rw [novel_eq_prod, novel_eq_prod, ← mul_prod_erase _ _ hmem, ← mul_prod_erase _ _ hmem,
    Nat.testBit_add_two_pow (Nat.testBit_lt_two_pow hc), Nat.testBit_lt_two_pow hc]
  simp only [Bool.false_or, decide_true, ite_true, Bool.false_eq_true, ite_false, one_mul]
  rw [mul_comm]
  congr 1
  refine prod_congr rfl fun i hi ↦ ?_
  rw [Nat.testBit_add_two_pow (Nat.testBit_lt_two_pow hc)]
  simp [ne_of_mem_erase hi]

/-- **The values of a leaf agree with the model's** below `logLaneLen`: `X_j` at the values
`subspaceAtLeaf` is `X_j` at the values `whatAt`, for `j < 2^logLaneLen`. -/
theorem novel_subspaceAtLeaf (level : Level) (x j : Nat) (hj : j < 2 ^ level.logLaneLen)
    (hlog : level.logLaneLen ≤ level.logDomain) :
    novel j (subspaceAtLeaf level x) = novel j (whatAt level x) := by
  have hlen : ∀ m, (subspaceAt m (K.ofBits x)).length = m + 1 := fun m ↦ by
    simp [subspaceAt_eq]
  have hget : ∀ m b, b ≤ m →
      (subspaceAt m (K.ofBits x)).getD b 0 = normVanishingAt b (K.ofBits x) := fun m b hb ↦ by
    rw [subspaceAt_eq, List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  rw [subspaceAtLeaf, whatAt, novel_eq_prod_range hj (by rw [hlen]; omega),
    novel_eq_prod_range hj (by rw [hlen]; omega)]
  refine prod_congr rfl fun b hb ↦ ?_
  have := mem_range.mp hb
  rw [hget _ b (by omega), hget _ b (by omega)]

/-- The invariant of the loop of `novelBasis` after `k` values: the basis holds `X_c` at each
index `c`, and it has `2^k` entries or at least `count`. -/
private theorem novelBasis_loop (what : List K) (count : Nat) : ∀ (n k : Nat) (B : List K),
    k + n ≤ what.length →
    B = (List.range B.length).map (fun c ↦ novel c what) → (B.length = 2 ^ k ∨ count ≤ B.length) →
    ∃ R, ((what.drop k).take n).foldl (fun basis value ↦
        if count ≤ basis.length then basis else basis ++ basis.map (· * value)) B = R ∧
      R = (List.range R.length).map (fun c ↦ novel c what) ∧
      (R.length = 2 ^ (k + n) ∨ count ≤ R.length)
  | 0, k, B, _, hB, hlen => ⟨B, by simp, hB, by simpa using hlen⟩
  | n + 1, k, B, hkn, hB, hlen => by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.foldl_cons]
    by_cases hc : count ≤ B.length
    · simp only [hc, ↓reduceIte]
      exact novelBasis_loop what count n (k + 1) B (by omega) hB (Or.inr hc) |>.imp
        fun R h ↦ ⟨h.1, h.2.1, by rw [show k + (n + 1) = k + 1 + n by omega]; exact h.2.2⟩
    · simp only [hc, ↓reduceIte]
      have hk : B.length = 2 ^ k := hlen.resolve_right hc
      refine novelBasis_loop what count n (k + 1) _ (by omega) ?_ (Or.inl ?_) |>.imp
        fun R h ↦ ⟨h.1, h.2.1, by rw [show k + (n + 1) = k + 1 + n by omega]; exact h.2.2⟩
      · rw [List.length_append, List.length_map, hk, List.range_add, List.map_append, List.map_map]
        congr 1
        · rw [← hk]; exact hB
        · conv_lhs => rw [hB, hk, List.map_map]
          refine List.map_congr_left fun i hi ↦ ?_
          simp only [Function.comp_apply]
          rw [show 2 ^ k + i = i + 2 ^ k by omega,
            novel_add_two_pow (List.mem_range.mp hi) (by omega), List.getD_eq_getElem]
      · rw [List.length_append, List.length_map, hk, ← two_mul, ← pow_succ']

/-- **The novel basis** `novelBasis what count` holds `X_c` at the values `what` at each index
`c < count`, for `count ≤ 2^|what|`, and it has `count` entries. -/
theorem getD_novelBasis {what : List K} {count : Nat} (hcount : count ≤ 2 ^ what.length) :
    (novelBasis what count).length = count ∧
      ∀ c < count, (novelBasis what count).getD c 0 = novel c what := by
  obtain ⟨R, hfold, hR, hlen⟩ := novelBasis_loop what count what.length 0 [1] (by omega)
    (by simp [novel]) (Or.inl (by simp))
  have hRlen : count ≤ R.length := by
    rcases hlen with h | h
    · rw [h]; simpa using hcount
    · exact h
  rw [List.drop_zero, List.take_length] at hfold
  rw [novelBasis, hfold]
  generalize R.length = n at hR hRlen
  subst hR
  refine ⟨by simp; omega, fun c hc ↦ ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hc, show c < n by omega]

/-- **A lane in the weight order** holds at cell `e` the coefficient of index `position e`. -/
private theorem getD_toWeightOrder {A : Type} (level : Level) (xs : List A) (d : A)
    (hxs : xs.length = level.laneLen) {e : Nat} (he : e < level.laneLen) :
    (Prover.toWeightOrder level xs).getD e d = xs.getD (position level e) d := by
  have hS : level.seedMaskLen + 2 ^ level.mainVars ≤ xs.length := by
    rw [hxs]; unfold Level.laneLen Level.seedMaskAuxLen; omega
  have hA : ((xs.drop level.seedMaskLen).take (2 ^ level.mainVars)).length =
      2 ^ level.mainVars := by simp; omega
  have hB : (xs.take level.seedMaskLen).length = level.seedMaskLen := by simp; omega
  simp only [Prover.toWeightOrder, position, List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by omega),
      List.getElem?_take_of_lt h1, List.getElem?_drop]
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega), hA,
      List.getElem?_take_of_lt (by omega)]
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop, List.length_append, hA,
      hB]
    congr 2
    omega

/-- **The novel basis in the weight order**: cell `e` holds `X_(position e)` at the values
`what`, for `laneLen ≤ 2^|what|`. -/
theorem novelBasis_toWeightOrder (level : Level) (what : List K) (e : Nat)
    (he : e < level.laneLen) (hwhat : level.laneLen ≤ 2 ^ what.length) :
    (Prover.toWeightOrder level (novelBasis what level.laneLen)).getD e 0 =
      novel (position level e) what := by
  obtain ⟨hlen, hget⟩ := getD_novelBasis hwhat
  rw [getD_toWeightOrder level _ 0 hlen he, hget]
  unfold position
  unfold Level.laneLen Level.seedMaskAuxLen at he ⊢
  generalize 2 ^ level.mainVars = M at *
  split_ifs <;> omega

/-! ## The out-of-domain weight of the carried cells -/

/-- `d_i < ⌈log₂ laneLen⌉`, as a lane has more than `2^(d_i)` cells. -/
theorem mainVars_lt_logLaneLen (level : Level) : level.mainVars < level.logLaneLen := by
  unfold Level.logLaneLen
  rw [Guest.Value.lt_log2Ceil_iff]
  unfold Level.laneLen Level.seedMaskAuxLen Level.seedMaskLen Level.seedLen
  omega

/-- **The out-of-domain weight of the carried cells** is `λ eq(oodPoint, 2^(d_i) + k)` at carried
cell `k`, for `⌈log₂ seedMaskAuxLen⌉ ≤ d_i`. -/
theorem carriedOodWeight_eq (level : Level) (oodPoint : List E) (lam : E)
    (hlen : oodPoint.length = level.logLaneLen)
    (hlow : log2Ceil level.seedMaskAuxLen ≤ level.mainVars) :
    carriedOodWeight level oodPoint lam = (List.range level.seedMaskAuxLen).map
      fun k ↦ lam * eqAt oodPoint (2 ^ level.mainVars + k) := by
  obtain ⟨low, hlowdef⟩ : ∃ low, low = log2Ceil level.seedMaskAuxLen := ⟨_, rfl⟩
  rw [← hlowdef] at hlow
  have hmain := mainVars_lt_logLaneLen level
  have hsma : level.seedMaskAuxLen ≤ 2 ^ low := by
    rw [hlowdef]; exact Guest.Value.log2Ceil_le_iff.mp le_rfl
  have htake : (oodPoint.take low).length = low := by simp; omega
  have hker : (eqKernel (oodPoint.take low)).length = 2 ^ low := by rw [eqKernel_length, htake]
  simp only [carriedOodWeight, ← hlowdef]
  refine List.ext_getElem (by simp [hker]; omega) fun k h1 h2 ↦ ?_
  have hk : k < level.seedMaskAuxLen := by simpa using h2
  simp only [List.getElem_map, List.getElem_take, List.getElem_range]
  rw [← List.getD_eq_getElem _ 0,
    Whir.Complete.getD_eqKernel _ _ (by rw [htake]; omega), htake, eqAt,
    EndToEnd.Front.selectorPoint_eq_boolPoint, EndToEnd.Front.selectorPoint_eq_boolPoint, hlen,
    Whir.Complete.eqEval_comm oodPoint, Whir.Complete.eqEval_comm (oodPoint.drop low),
    show 2 ^ level.mainVars + k = 2 ^ low * 2 ^ (level.mainVars - low) + k by
      rw [← pow_add, Nat.add_sub_cancel' hlow],
    EndToEnd.Complete.eqEval_boolPoint_aligned (by omega) (by omega) oodPoint hlen]
  ring

/-! ## The query weight on the main cells -/

/-- `eq(point, e)` on the first `b` coordinates of `point`, the bits of `e` lowest first. -/
private def eqPrefix (point : List E) (b e : Nat) : E :=
  ∏ i ∈ range b, if e.testBit i then point.getD i 0 else 1 + point.getD i 0

/-- The step of `inducedWeight` at coordinate `b` on the two accumulators of a query. -/
private def carryStep (start : Nat) : E × E → (E × K) × Nat → E × E :=
  fun ((noCarry, carry) : E × E) ((coordinate, value), b) ↦
    let pNoCarry := coordinate * noCarry
    let pCarry := coordinate * carry
    if start.testBit b then
      ((noCarry + pNoCarry) * ofK value, pNoCarry + carry + pCarry + pCarry * ofK value)
    else
      (noCarry + pNoCarry + (pNoCarry + carry + pCarry) * ofK value, pCarry)

/-- The term of one query in `inducedWeight`, without its weight `w_q`. -/
private def queryValue (start : Nat) (what : List K) (point : List E) : E :=
  let sums := (List.zip point what).zipIdx.foldl (carryStep start) (1, 0)
  sums.1 + sums.2 * ofK (what.getD point.length 0)

/-- `inducedWeight` is the sum over the queries of `w_q` times the term of the query. -/
private theorem inducedWeight_eq_map (start : Nat) (whats : List (List K))
    (queryWeights point : List E) :
    inducedWeight start whats queryWeights point =
      ((List.zip queryWeights whats).map fun x ↦ x.1 * queryValue start x.2 point).sum := by
  rw [← zero_add (List.sum _), ← List.foldl_add_eq_add_sum_map]
  rfl

/-- **The partial sums of one query** after `b` coordinates: the sum of `eq(point, e) X_r` over
`e < 2^b` with `start mod 2^b + e = r + c 2^b` and `r < 2^b`. -/
private def carrySum (start : Nat) (what : List K) (point : List E) (b c : Nat) : E :=
  ∑ e ∈ range (2 ^ b), if (start % 2 ^ b + e) / 2 ^ b = c then
    eqPrefix point b e * ofK (novel ((start % 2 ^ b + e) % 2 ^ b) what) else 0

/-- The coefficient of `carrySum b q` in `carrySum (b + 1) c`, for the bit `σ` of `start` and the
bit `t` of `e` at `b`, with `p = point[b]` and `v = What_b`. -/
private def carryCoef (p : E) (v : K) (σ t q c : Nat) : E :=
  if (q + σ + t) / 2 = c then
    (if t = 1 then p else 1 + p) * ofK (if (q + σ + t) % 2 = 1 then v else 1) else 0

private theorem div_mod_two_mul {r P : Nat} (k : Nat) (hr : r < P) :
    (r + k * P) / (2 * P) = k / 2 ∧ (r + k * P) % (2 * P) = r + k % 2 * P := by
  have hk1 : k % 2 * P ≤ 1 * P := Nat.mul_le_mul_right _ (by omega)
  have hlt : r + k % 2 * P < 2 * P := by omega
  have hsplit : r + k * P = r + k % 2 * P + k / 2 * (2 * P) := by
    conv_lhs => rw [← Nat.mod_add_div k 2]
    ring
  rw [hsplit, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  exact ⟨rfl, rfl⟩

/-- `eq(point, e + t 2^b)` on `b + 1` coordinates, for `e < 2^b` and the bit `t`. -/
private theorem eqPrefix_succ (point : List E) {b e t : Nat} (he : e < 2 ^ b) (ht : t ≤ 1) :
    eqPrefix point (b + 1) (e + t * 2 ^ b) =
      eqPrefix point b e * if t = 1 then point.getD b 0 else 1 + point.getD b 0 := by
  have hbit : ∀ i, (e + t * 2 ^ b).testBit i = if i < b then e.testBit i else t.testBit (i - b) :=
    fun i ↦ by rw [show e + t * 2 ^ b = 2 ^ b * t + e by ring, Nat.testBit_two_pow_mul_add _ he]
  rw [eqPrefix, prod_range_succ, eqPrefix, hbit b]
  simp only [lt_irrefl, ↓reduceIte, Nat.sub_self]
  congr 1
  · exact prod_congr rfl fun i hi ↦ by rw [hbit i]; simp [mem_range.mp hi]
  · interval_cases t <;> simp

/-- `X_(r + j 2^b) = X_r What_b^j` for `r < 2^b` and the bit `j`. -/
private theorem novel_add_mul_two_pow {r b j : Nat} (hr : r < 2 ^ b) (hj : j ≤ 1) {what : List K}
    (hb : b < what.length) :
    novel (r + j * 2 ^ b) what = novel r what * if j = 1 then what.getD b 0 else 1 := by
  interval_cases j
  · simp
  · simpa using novel_add_two_pow hr hb

private theorem ofK_mul' (a b : K) : ofK (a * b) = ofK a * ofK b := map_mul ofKHom a b

private theorem ofK_add' (a b : K) : ofK (a + b) = ofK a + ofK b := map_add ofKHom a b

private theorem ofK_one' : ofK 1 = 1 := map_one ofKHom

private theorem ofK_zero' : ofK 0 = 0 := map_zero ofKHom

/-- The term `e + t 2^b` of `carrySum (b + 1) c` from the terms `e` of `carrySum b`. -/
private theorem carrySum_term (start : Nat) {what : List K} (point : List E) {b : Nat}
    (hb : b < what.length) (c : Nat) {e t : Nat} (he : e < 2 ^ b) (ht : t ≤ 1) :
    (if (start % 2 ^ b + start / 2 ^ b % 2 * 2 ^ b + (e + t * 2 ^ b)) / (2 * 2 ^ b) = c then
      eqPrefix point (b + 1) (e + t * 2 ^ b) * ofK (novel
        ((start % 2 ^ b + start / 2 ^ b % 2 * 2 ^ b + (e + t * 2 ^ b)) % (2 * 2 ^ b)) what)
      else 0) =
      carryCoef (point.getD b 0) (what.getD b 0) (start / 2 ^ b % 2) t 0 c *
          (if (start % 2 ^ b + e) / 2 ^ b = 0 then
            eqPrefix point b e * ofK (novel ((start % 2 ^ b + e) % 2 ^ b) what) else 0) +
        carryCoef (point.getD b 0) (what.getD b 0) (start / 2 ^ b % 2) t 1 c *
          (if (start % 2 ^ b + e) / 2 ^ b = 1 then
            eqPrefix point b e * ofK (novel ((start % 2 ^ b + e) % 2 ^ b) what) else 0) := by
  have hP : 0 < 2 ^ b := Nat.two_pow_pos b
  have hx : (start % 2 ^ b + e) % 2 ^ b + (start % 2 ^ b + e) / 2 ^ b * 2 ^ b =
      start % 2 ^ b + e := by rw [Nat.mul_comm]; exact Nat.mod_add_div _ _
  have hq : (start % 2 ^ b + e) / 2 ^ b < 2 := by
    rw [Nat.div_lt_iff_lt_mul hP]; have := Nat.mod_lt start hP; omega
  have hr : (start % 2 ^ b + e) % 2 ^ b < 2 ^ b := Nat.mod_lt _ hP
  have hσ : start / 2 ^ b % 2 < 2 := Nat.mod_lt _ (by norm_num)
  generalize (start % 2 ^ b + e) % 2 ^ b = r at hx hr
  generalize (start % 2 ^ b + e) / 2 ^ b = q at hx hq
  generalize start / 2 ^ b % 2 = σ at hσ
  have hsum : start % 2 ^ b + σ * 2 ^ b + (e + t * 2 ^ b) = r + (q + σ + t) * 2 ^ b := by
    rw [← add_assoc, add_right_comm _ (σ * 2 ^ b), ← hx]; ring
  obtain ⟨hdiv, hmod⟩ := div_mod_two_mul (q + σ + t) hr
  rw [hsum, hdiv, hmod, eqPrefix_succ point he ht,
    novel_add_mul_two_pow hr (Nat.lt_succ_iff.mp (Nat.mod_lt _ (by norm_num))) hb, ofK_mul']
  unfold carryCoef
  interval_cases q <;> simp only [↓reduceIte, zero_ne_one, one_ne_zero] <;>
    split_ifs <;> ring

/-- **One coordinate of the carry form**: `carrySum (b + 1) c` from `carrySum b 0` and
`carrySum b 1`. -/
private theorem carrySum_succ (start : Nat) {what : List K} (point : List E) {b : Nat}
    (hb : b < what.length) (c : Nat) :
    carrySum start what point (b + 1) c =
      ∑ t ∈ range 2, ∑ q ∈ range 2,
        carryCoef (point.getD b 0) (what.getD b 0) (start / 2 ^ b % 2) t q c *
          carrySum start what point b q := by
  have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := Nat.pow_succ'
  simp only [carrySum, hpow]
  rw [show start % (2 * 2 ^ b) = start % 2 ^ b + start / 2 ^ b % 2 * 2 ^ b by
      rw [← hpow, Nat.mod_pow_succ]; ring,
    show range (2 * 2 ^ b) = range (2 ^ b + 2 ^ b) by rw [two_mul], sum_range_add]
  simp only [sum_range_succ, sum_range_zero, zero_add, mul_sum]
  congr 1 <;> rw [← sum_add_distrib]
  · refine sum_congr rfl fun e he ↦ ?_
    have := carrySum_term start point hb c (mem_range.mp he) (t := 0) (by norm_num)
    simpa using this
  · refine sum_congr rfl fun e he ↦ ?_
    have := carrySum_term start point hb c (mem_range.mp he) (t := 1) le_rfl
    rw [one_mul, add_comm e] at this
    exact this

/-- **The accumulators of a query after `b` coordinates** are `carrySum b 0` and `carrySum b 1`. -/
private theorem foldl_carryStep (start : Nat) (what : List K) (point : List E) :
    ∀ b, b ≤ point.length → b < what.length →
      ((List.zip point what).take b).zipIdx.foldl (carryStep start) (1, 0) =
        (carrySum start what point b 0, carrySum start what point b 1)
  | 0, _, hw => by
    have h0 : novel 0 what = 1 := by rw [novel_eq_prod]; simp
    simp [carrySum, eqPrefix, Nat.mod_one, h0]
  | b + 1, hb, hw => by
    have hlen : ((List.zip point what).take b).length = b := by simp; omega
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), List.getElem_zip,
      Option.toList_some, List.zipIdx_append, hlen, List.foldl_append,
      foldl_carryStep start what point b (by omega) (by omega), carrySum_succ start point
        (by omega), carrySum_succ start point (by omega),
      List.getD_eq_getElem point 0 (by omega), List.getD_eq_getElem what 0 (by omega)]
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, carryStep,
      sum_range_succ, sum_range_zero, zero_add, carryCoef, Nat.testBit_eq_decide_div_mod_eq]
    refine Prod.ext ?_ ?_ <;>
      rcases Nat.mod_two_eq_zero_or_one (start / 2 ^ b) with h | h <;> simp only [h] <;>
        norm_num <;> ring

/-- `eq(point, e)` on all coordinates of `point` is `eqPrefix` on all of them. -/
private theorem eqEval_selectorPoint (point : List E) (e : Nat) :
    eqEval point (selectorPoint e point.length) = eqPrefix point point.length e := by
  rw [EndToEnd.Complete.eqEval_eq_prod_range point _ point.length rfl (by simp [selectorPoint]),
    eqPrefix]
  refine prod_congr rfl fun i hi ↦ ?_
  have hsel : ((List.range point.length).map fun j ↦ if e.testBit j then (1 : E) else 0).getD i 0 =
      if e.testBit i then 1 else 0 := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  rw [EndToEnd.Front.selectorPoint_eq_boolPoint, EndToEnd.boolPoint, hsel]
  split_ifs
  · rw [add_comm, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · rw [add_zero]

/-- **The term of one query** is `Σ_e eq(point, e) X_(start + e)(K(x_q))` over `e < 2^|point|`,
for `start < 2^|point|` and the values `What_b` for `b ≤ |point|`. -/
private theorem queryValue_eq (start : Nat) (what : List K) (point : List E)
    (hstart : start < 2 ^ point.length) (hwhat : point.length < what.length) :
    queryValue start what point = sumE ((List.range (2 ^ point.length)).map fun e ↦
      eqEval point (selectorPoint e point.length) * ofK (novel (start + e) what)) := by
  have hzip : (List.zip point what).take point.length = List.zip point what :=
    List.take_of_length_le (by simp)
  have hfold := foldl_carryStep start what point point.length le_rfl hwhat
  rw [hzip] at hfold
  rw [queryValue, hfold, sumE_eq_sum, sum_map_range, carrySum, carrySum, sum_mul,
    ← sum_add_distrib]
  refine sum_congr rfl fun e he ↦ ?_
  have hP : 0 < 2 ^ point.length := Nat.two_pow_pos _
  have he' := mem_range.mp he
  have hx : (start + e) % 2 ^ point.length + (start + e) / 2 ^ point.length * 2 ^ point.length =
      start + e := by rw [Nat.mul_comm]; exact Nat.mod_add_div _ _
  have hq : (start + e) / 2 ^ point.length < 2 := by
    rw [Nat.div_lt_iff_lt_mul hP]; omega
  have hr : (start + e) % 2 ^ point.length < 2 ^ point.length := Nat.mod_lt _ hP
  rw [Nat.mod_eq_of_lt hstart, eqEval_selectorPoint, ← hx,
    novel_add_mul_two_pow hr (Nat.lt_succ_iff.mp hq) hwhat]
  rw [hx]
  generalize (start + e) / 2 ^ point.length = q at hq
  interval_cases q
  · simp
  · simp only [ofK_mul', ↓reduceIte, one_ne_zero, zero_add, mul_assoc]

/-- **The batched query weight on the main cells** is the plain sum
`Σ_q w_q Σ_e eq(point, e) X_(start + e)(K(x_q))` over `e < 2^|point|`, for `start < 2^|point|`
and the values `What_b` of each query for `b ≤ |point|`. -/
theorem inducedWeight_eq_sum (start : Nat) (whats : List (List K)) (queryWeights point : List E)
    (hstart : start < 2 ^ point.length) (hwhats : ∀ what ∈ whats, point.length < what.length) :
    inducedWeight start whats queryWeights point =
      ((queryWeights.zip whats).map fun (w, what) ↦
        w * sumE ((List.range (2 ^ point.length)).map fun e ↦
          eqEval point (selectorPoint e point.length) * ofK (novel (start + e) what))).sum := by
  rw [inducedWeight_eq_map]
  refine congrArg List.sum (List.map_congr_left fun x hx ↦ ?_)
  rw [queryValue_eq start x.2 point hstart (hwhats x.2 (List.of_mem_zip hx).2)]

/-! ## The query weight on the aux cells -/

/-- `φ_k`, the factor of carried cell `k` of `level` in the weight of a query with the values
`what`: `1` for a seed or mask cell, `What_(d_i)` for an aux cell and `0` for a pad cell. -/
def cellFactor (level : Level) (what : List K) (k : Nat) : K :=
  if k < level.seedMaskLen then 1
  else if k < level.seedMaskAuxLen then what.getD level.mainVars 0 else 0

/-- The term of one query in `inducedAuxWeight`, with its weight `w_q`. -/
private def auxQueryTerm (level : Level) (alphas eqs : List E) (weight : E)
    (what : List K) : List E :=
  let lanes := 2 ^ alphas.length
  let auxLen := (level.seedMaskAuxLen + level.padLen) / lanes
  let sameKind := fun k middle ↦
    (decide (k < level.seedMaskLen) == decide (middle < level.seedMaskLen)) &&
      (decide (k < level.seedMaskAuxLen) == decide (middle < level.seedMaskAuxLen))
  let top := what.getD level.mainVars 0
  let factor := fun k ↦
    if k < level.seedMaskLen then (1 : K) else if k < level.seedMaskAuxLen then top else 0
  let laneSum := (List.zip alphas what).foldl
    (fun product (alpha, value) ↦ product * (1 + alpha * ofK (1 + value))) weight
  let cellBasis := novelBasis (what.drop alphas.length) auxLen
  let laneBasis := novelBasis what lanes
  let cellWeight := fun h ↦
    let middle := h * lanes + lanes / 2
    let corrections := (List.range lanes).filter fun u ↦ !sameKind (h * lanes + u) middle
    ofK (factor middle) * laneSum + sumE (corrections.map fun u ↦
      weight * eqs.getD u 0 * ofK ((factor (h * lanes + u) + factor middle) * laneBasis.getD u 0))
  (List.range auxLen).map fun h ↦ ofK (cellBasis.getD h 0) * cellWeight h

/-- `inducedAuxWeight` adds the terms of the queries entry by entry. -/
private theorem inducedAuxWeight_eq_foldl (level : Level) (whats : List (List K))
    (queryWeights alphas eqs : List E) :
    inducedAuxWeight level whats queryWeights alphas eqs =
      (List.zip queryWeights whats).foldl (fun total x ↦
          List.zipWith (· + ·) total (auxQueryTerm level alphas eqs x.1 x.2))
        (List.replicate ((level.seedMaskAuxLen + level.padLen) / 2 ^ alphas.length) 0) :=
  rfl

/-- Lists of length `A` added entry by entry to `total` give the entrywise sums. -/
private theorem foldl_zipWith_add {α : Type} (g : α → List E) (A : Nat) :
    ∀ (l : List α) (total : List E), total.length = A → (∀ x ∈ l, (g x).length = A) →
      l.foldl (fun total x ↦ List.zipWith (· + ·) total (g x)) total =
        (List.range A).map fun h ↦ total.getD h 0 + (l.map fun x ↦ (g x).getD h 0).sum
  | [], total, ht, _ => by
    refine List.ext_getElem (by simp [ht]) fun i h1 h2 ↦ ?_
    have hi : i < total.length := by simpa using h1
    simp [List.getElem?_eq_getElem hi]
  | x :: l, total, ht, hg => by
    rw [List.foldl_cons, foldl_zipWith_add g A l _ (by simp [ht, hg x List.mem_cons_self])
      fun y hy ↦ hg y (List.mem_cons_of_mem _ hy)]
    refine List.map_congr_left fun h hh ↦ ?_
    have hh' := List.mem_range.mp hh
    rw [List.getD_eq_getElem _ _ (by simp [ht, hg x List.mem_cons_self, hh']),
      List.getElem_zipWith, ← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0,
      List.map_cons, List.sum_cons, add_assoc]

/-- For `start = 0`, there is no carry: `carrySum 0 what point b 1 = 0`. -/
private theorem carrySum_zero_one (what : List K) (point : List E) (b : Nat) :
    carrySum 0 what point b 1 = 0 := by
  refine sum_eq_zero fun e he ↦ ?_
  rw [Nat.zero_mod, zero_add, Nat.div_eq_of_lt (mem_range.mp he)]
  simp

/-- **The lane sum** `w Π_b (1 + α_b (1 + What_b))` is `w Σ_u eq(α, u) X_u` (`carrySum` from `0`):
the induced weight of leanVM with no carry. -/
private theorem foldl_laneSum (what : List K) (alphas : List E) (weight : E) :
    ∀ b, b ≤ alphas.length → b < what.length →
      ((List.zip alphas what).take b).foldl
          (fun product (alpha, value) ↦ product * (1 + alpha * ofK (1 + value))) weight =
        weight * carrySum 0 what alphas b 0
  | 0, _, _ => by
    have h0 : novel 0 what = 1 := by rw [novel_eq_prod]; simp
    simp [carrySum, eqPrefix, h0]
  | b + 1, hb, hw => by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), List.getElem_zip,
      Option.toList_some, List.foldl_append, foldl_laneSum what alphas weight b (by omega)
        (by omega), carrySum_succ 0 alphas (by omega),
      List.getD_eq_getElem alphas 0 (by omega), List.getD_eq_getElem what 0 (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, sum_range_succ, sum_range_zero, zero_add,
      carryCoef, Nat.zero_div, Nat.zero_mod, carrySum_zero_one, ofK_add', ofK_one']
    norm_num
    ring

/-- `carrySum` from `0` after all coordinates is `Σ_u eq(point, u) X_u` over `u < 2^|point|`. -/
private theorem carrySum_zero_zero (what : List K) (point : List E) :
    carrySum 0 what point point.length 0 = ∑ u ∈ range (2 ^ point.length),
      eqEval point (selectorPoint u point.length) * ofK (novel u what) := by
  refine sum_congr rfl fun u hu ↦ ?_
  have hu' := mem_range.mp hu
  rw [Nat.zero_mod, zero_add, Nat.div_eq_of_lt hu', Nat.mod_eq_of_lt hu', eqEval_selectorPoint]
  rfl

/-- **The novel basis splits** at bit `ℓ`: `X_(h 2^ℓ + u) = X_h(What_(ℓ + ·)) X_u` for
`u < 2^ℓ`. -/
private theorem novel_mul_two_pow_add {h u ℓ : Nat} (hu : u < 2 ^ ℓ) {what : List K}
    (hℓ : ℓ ≤ what.length) :
    novel (h * 2 ^ ℓ + u) what = novel h (what.drop ℓ) * novel u what := by
  have hbit : ∀ b, (h * 2 ^ ℓ + u).testBit b = if b < ℓ then u.testBit b else h.testBit (b - ℓ) :=
    fun b ↦ by rw [show h * 2 ^ ℓ + u = 2 ^ ℓ * h + u by ring, Nat.testBit_two_pow_mul_add _ hu]
  obtain ⟨m, hm⟩ : ∃ m, what.length = ℓ + m := ⟨what.length - ℓ, by omega⟩
  rw [novel_eq_prod _ (what.drop ℓ), List.length_drop, novel_eq_prod_range hu hℓ, novel_eq_prod,
    hm, Nat.add_sub_cancel_left, prod_range_add, mul_comm (∏ x ∈ range ℓ, _)]
  congr 1
  · refine prod_congr rfl fun b _ ↦ ?_
    rw [hbit]
    simp only [show ¬ ℓ + b < ℓ by omega, ↓reduceIte, Nat.add_sub_cancel_left,
      List.getD_eq_getElem?_getD, List.getElem?_drop]
  · exact prod_congr rfl fun b hb ↦ by rw [hbit b]; simp [mem_range.mp hb]

/-- Terms that `filter` drops are zero, so the sum over the filtered list is the whole sum. -/
private theorem sum_map_filter {α : Type} (P : α → Bool) (f : α → E) :
    ∀ l : List α, (∀ x ∈ l, P x = false → f x = 0) → ((l.filter P).map f).sum = (l.map f).sum
  | [], _ => rfl
  | x :: l, h => by
    have ih := sum_map_filter P f l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    rw [List.filter_cons]
    split_ifs with hx
    · simp [ih]
    · simp [ih, h x List.mem_cons_self (by simpa using hx)]

/-- **The term of one query on aux cell `h`** is `w_q Σ_u eq(α, u) φ_k X_k` over the cells
`k = h 2^ℓ + u`, for `ℓ < |what|` and the cells' novel basis of at least `auxLen` elements. -/
private theorem getD_auxQueryTerm (level : Level) (alphas : List E) (weight : E) (what : List K)
    {h : Nat}
    (hh : h < (level.seedMaskAuxLen + level.padLen) / 2 ^ alphas.length)
    (hlen : alphas.length < what.length)
    (hcells : (level.seedMaskAuxLen + level.padLen) / 2 ^ alphas.length ≤
      2 ^ (what.length - alphas.length)) :
    (auxQueryTerm level alphas (eqKernel alphas) weight what).getD h 0 =
      weight * sumE ((List.range (2 ^ alphas.length)).map fun u ↦
        eqEval alphas (selectorPoint u alphas.length) *
          ofK (cellFactor level what (h * 2 ^ alphas.length + u) *
            novel (h * 2 ^ alphas.length + u) what)) := by
  obtain ⟨-, hcell⟩ := getD_novelBasis (what := what.drop alphas.length)
    (count := (level.seedMaskAuxLen + level.padLen) / 2 ^ alphas.length) (by simpa using hcells)
  obtain ⟨-, hlane⟩ := getD_novelBasis (what := what) (count := 2 ^ alphas.length)
    (Nat.pow_le_pow_right (by norm_num) hlen.le)
  have hsum := foldl_laneSum what alphas weight alphas.length le_rfl hlen
  rw [List.take_of_length_le (by simp), carrySum_zero_zero] at hsum
  simp only [auxQueryTerm]
  rw [List.getD_eq_getElem _ _ (by simpa using hh), List.getElem_map, List.getElem_range,
    hcell h hh, hsum, sumE_eq_sum, sumE_eq_sum, sum_map_filter, sum_map_range, sum_map_range,
    mul_add, mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  · refine sum_congr rfl fun u hu ↦ ?_
    have hu' := mem_range.mp hu
    rw [hlane u hu', Whir.Complete.getD_eqKernel _ _ hu',
      Whir.Complete.eqEval_comm (EndToEnd.boolPoint alphas.length u) alphas,
      ← EndToEnd.Front.selectorPoint_eq_boolPoint, novel_mul_two_pow_add hu' hlen.le]
    simp only [cellFactor, ofK_mul', ofK_add']
    linear_combination (ofK (novel h (what.drop alphas.length)) * weight *
      eqEval alphas (selectorPoint u alphas.length) * ofK (novel u what) *
      ofK (if h * 2 ^ alphas.length + 2 ^ alphas.length / 2 < level.seedMaskLen then 1
        else if h * 2 ^ alphas.length + 2 ^ alphas.length / 2 < level.seedMaskAuxLen then
          what.getD level.mainVars 0 else 0)) * (CharTwo.two_eq_zero : (2 : E) = 0)
  · intro u _ hP
    simp at hP
    simp only [hP.1, hP.2, CharTwo.add_self_eq_zero, zero_mul, ofK_zero', mul_zero]

/-- **The batched query weight on the aux cells of the next level** is the plain sum
`Σ_q w_q Σ_u eq(α, u) φ_k X_k(K(x_q))` at aux cell `h`, over the cells `k = h 2^ℓ + u` of the
lanes `u < 2^ℓ`, `ℓ = |α|`, with `φ_k = cellFactor`. Each query has `ℓ < |What|`, and the novel
basis of the values `What_(ℓ + ·)` has an element for each aux cell. -/
theorem inducedAuxWeight_eq_sum (level : Level) (whats : List (List K))
    (queryWeights alphas : List E)
    (hwhats : ∀ what ∈ whats, alphas.length < what.length ∧
      (level.seedMaskAuxLen + level.padLen) / 2 ^ alphas.length ≤
        2 ^ (what.length - alphas.length)) :
    inducedAuxWeight level whats queryWeights alphas (eqKernel alphas) =
      (List.range ((level.seedMaskAuxLen + level.padLen) / 2 ^ alphas.length)).map fun h ↦
        ((queryWeights.zip whats).map fun (w, what) ↦
          w * sumE ((List.range (2 ^ alphas.length)).map fun u ↦
            eqEval alphas (selectorPoint u alphas.length) *
              ofK (cellFactor level what (h * 2 ^ alphas.length + u) *
                novel (h * 2 ^ alphas.length + u) what))).sum := by
  rw [inducedAuxWeight_eq_foldl, foldl_zipWith_add _
    ((level.seedMaskAuxLen + level.padLen) / 2 ^ alphas.length) _ _ (by simp)
    fun x _ ↦ by simp [auxQueryTerm]]
  refine List.map_congr_left fun h hh ↦ ?_
  rw [show (List.replicate ((level.seedMaskAuxLen + level.padLen) / 2 ^ alphas.length)
    (0 : E)).getD h 0 = 0 by simp, zero_add]
  refine congrArg List.sum (List.map_congr_left fun x hx ↦ ?_)
  obtain ⟨w, what⟩ := x
  obtain ⟨h1, h2⟩ := hwhats what (List.of_mem_zip hx).2
  exact getD_auxQueryTerm level alphas w what (List.mem_range.mp hh) h1 h2

/-- **`φ_k X_k` is the model's coefficient of the carried cell**: for a seed, mask or aux cell
`k`, `φ_k X_k` at the values `subspaceAtLeaf` of leaf `x` is `X_(position (2^d + k))` at the
values `whatAt` of the model, as cell `2^d + k` of the folded lane is carried cell `k`. -/
private theorem cellFactor_mul_novel (level : Level) (x k : Nat) (hk : k < level.seedMaskAuxLen)
    (hroom : level.seedMaskAuxLen ≤ 2 ^ level.mainVars)
    (hlog : level.logLaneLen ≤ level.logDomain) :
    cellFactor level (subspaceAtLeaf level x) k * novel k (subspaceAtLeaf level x) =
      novel (position level (2 ^ level.mainVars + k)) (whatAt level x) := by
  have hlane : level.laneLen ≤ 2 ^ level.logLaneLen := Guest.Value.log2Ceil_le_iff.mp le_rfl
  have hmain : level.mainVars < level.logLaneLen := by
    unfold Level.logLaneLen
    rw [Guest.Value.lt_log2Ceil_iff]
    unfold Level.laneLen Level.seedMaskAuxLen Level.seedMaskLen Level.seedLen
    omega
  have hlen : (subspaceAtLeaf level x).length = level.logLaneLen - 1 + 1 := by
    simp [subspaceAtLeaf, subspaceAt_eq]
  have hpow : 2 ^ level.mainVars + k < 2 ^ level.logLaneLen := by
    unfold Level.laneLen at hlane; omega
  unfold cellFactor position
  unfold Level.seedMaskAuxLen at hk hroom ⊢
  split_ifs <;> try omega
  · rw [one_mul, show 2 ^ level.mainVars + k - 2 ^ level.mainVars = k by omega]
    exact novel_subspaceAtLeaf level x k (by omega) hlog
  · rw [mul_comm, ← novel_add_two_pow (c := k) (k := level.mainVars) (by omega) (by omega),
      Nat.add_comm k]
    exact novel_subspaceAtLeaf level x _ hpow hlog

/-- `φ_k = 0` on a pad cell `k`. -/
private theorem cellFactor_pad (level : Level) (what : List K) {k : Nat}
    (hk : level.seedMaskAuxLen ≤ k) : cellFactor level what k = 0 := by
  have h1 : ¬ k < level.seedMaskLen := by unfold Level.seedMaskAuxLen at hk; omega
  have h2 : ¬ k < level.seedMaskAuxLen := by omega
  simp only [cellFactor, h1, h2, ↓reduceIte]

/-- **The query weight on aux cell `h` of the next level** as the model's: `λ²` times entry `h`
of `inducedAuxWeight` is the fold at `α` of the query part of `messageWeight` on the cells
`2^d + k` of the folded lane, `k = h 2^ℓ + u`, and zero on a pad cell. -/
theorem inducedAuxWeight_eq_messageWeight (level : Level) (queries : List Nat) (lam : E)
    (alphas : List E) {h : Nat}
    (hh : h < (level.seedMaskAuxLen + level.padLen) / 2 ^ alphas.length)
    (hlen : alphas.length < level.logLaneLen)
    (hcells : (level.seedMaskAuxLen + level.padLen) / 2 ^ alphas.length ≤
      2 ^ (level.logLaneLen - alphas.length))
    (hroom : level.seedMaskAuxLen ≤ 2 ^ level.mainVars)
    (hlog : level.logLaneLen ≤ level.logDomain) :
    lam * lam * (inducedAuxWeight level (queries.map (subspaceAtLeaf level))
        (powers lam queries.length) alphas (eqKernel alphas)).getD h 0 =
      dot (eqKernel alphas) ((List.range (2 ^ alphas.length)).map fun u ↦
        if h * 2 ^ alphas.length + u < level.seedMaskAuxLen then
          sumE (List.zipWith (fun l what ↦ l * ofK (novel
              (position level (2 ^ level.mainVars + (h * 2 ^ alphas.length + u))) what))
            (powersFrom (lam * lam) lam queries.length) (queries.map (whatAt level)))
        else 0) := by
  have hsublen : ∀ x, (subspaceAtLeaf level x).length = level.logLaneLen := fun x ↦ by
    simp [subspaceAtLeaf, subspaceAt_eq]; omega
  have hcell : ∀ x u, (cellFactor level (subspaceAtLeaf level x) (h * 2 ^ alphas.length + u) *
      novel (h * 2 ^ alphas.length + u) (subspaceAtLeaf level x)) =
      if h * 2 ^ alphas.length + u < level.seedMaskAuxLen then
        novel (position level (2 ^ level.mainVars + (h * 2 ^ alphas.length + u))) (whatAt level x)
      else 0 := fun x u ↦ by
    split_ifs with hk
    · exact cellFactor_mul_novel level x _ hk hroom hlog
    · rw [cellFactor_pad level _ (not_lt.mp hk), zero_mul]
  rw [inducedAuxWeight_eq_sum level _ _ alphas fun what hw ↦ by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hw
      rw [hsublen]
      exact ⟨hlen, hcells⟩,
    List.getD_eq_getElem _ _ (by simpa using hh), List.getElem_map, List.getElem_range,
    List.zip_map_right, List.map_map]
  have hleft := Whir.Sound.sum_zip_powers lam queries fun x ↦
    sumE ((List.range (2 ^ alphas.length)).map fun u ↦
      eqEval alphas (selectorPoint u alphas.length) *
        ofK (cellFactor level (subspaceAtLeaf level x) (h * 2 ^ alphas.length + u) *
          novel (h * 2 ^ alphas.length + u) (subspaceAtLeaf level x)))
  have hzip : ∀ u, List.zipWith (fun l what ↦ l * ofK (novel
      (position level (2 ^ level.mainVars + (h * 2 ^ alphas.length + u))) what))
      (powersFrom (lam * lam) lam queries.length) (queries.map (whatAt level)) =
      ((powersFrom (lam * lam) lam queries.length).zip queries).map fun wq ↦ wq.1 * ofK (novel
        (position level (2 ^ level.mainVars + (h * 2 ^ alphas.length + u))) (whatAt level wq.2)) :=
    fun u ↦ by rw [List.zipWith_map_right, List.zip_eq_zipWith, List.map_zipWith]
  have hdot : dot (eqKernel alphas) ((List.range (2 ^ alphas.length)).map fun u ↦
      if h * 2 ^ alphas.length + u < level.seedMaskAuxLen then
        sumE (List.zipWith (fun l what ↦ l * ofK (novel
            (position level (2 ^ level.mainVars + (h * 2 ^ alphas.length + u))) what))
          (powersFrom (lam * lam) lam queries.length) (queries.map (whatAt level)))
      else 0) = ∑ u ∈ range (2 ^ alphas.length), eqEval alphas (selectorPoint u alphas.length) *
        if h * 2 ^ alphas.length + u < level.seedMaskAuxLen then
          ∑ k : Fin queries.length, lam * lam * lam ^ (k : Nat) * ofK (novel
            (position level (2 ^ level.mainVars + (h * 2 ^ alphas.length + u)))
            (whatAt level queries[k]))
        else 0 := by
    rw [dot, ← sumE, sumE_eq_sum, ← sum_map_range]
    have hker := eqKernel_length alphas
    congr 1
    refine List.ext_getElem (by simp [hker]) fun u h1 h2 ↦ ?_
    have hu : u < 2 ^ alphas.length := by simpa using h2
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]
    rw [← List.getD_eq_getElem _ 0, Whir.Complete.getD_eqKernel _ _ hu,
      Whir.Complete.eqEval_comm (EndToEnd.boolPoint alphas.length u) alphas,
      ← EndToEnd.Front.selectorPoint_eq_boolPoint, hzip, sumE_eq_sum,
      Whir.Sound.sum_zip_powersFrom lam (lam * lam) queries fun x ↦ ofK (novel
        (position level (2 ^ level.mainVars + (h * 2 ^ alphas.length + u))) (whatAt level x))]
  rw [hdot]
  refine (congrArg (lam * lam * ·) hleft).trans ?_
  simp only [sumE_eq_sum, sum_map_range, mul_sum, hcell]
  rw [sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  split_ifs
  · rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    ring
  · simp

end LeanPcs.Model

end
