/-
  LeanPcs.Zk.Masks

  The mask polynomial of ZOOK Definition 6.1, its transcript and its uniform law, the rounds of the
  lanes of a level, and the uniform law of the messages of the mask lanes.
-/

module

public import Spec.Schemes.LeanPcsProver
public import LeanPcs.ToVCVio.Uniform
public import Common.Probability
import LeanVM.Protocol.Keccak.Multilinear
import LeanVM.Parameters.Field
import LeanVM.Protocol.Whir.Complete.Tables
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

/-!
# The mask polynomial and the lane rounds

[CFW26] Definition 6.1 and Lemma 6.2 with `d_s = 3`, `X_1` the lowest lane bit. The masks `σ_i`,
`i ≤ l`, of a level of `l` lane bits are pairs of cells of `E`, the cell of weight `1` and the cell
of weight `Σ_j x_j`. The mask polynomial is `U(x) = ŝ_0(x) + (g + Σ_j x_j) ŝ_1(x)` with
`ŝ(x) = Σ_(i ≤ l) σ_i x_i ⋯ x_(l-1)`, `g = 0` at the start. Binding the lowest coordinate to `a`
leaves a mask polynomial of the same form on the other coordinates, with the masks
`σ'_0 = a σ_0 + σ_1`, `σ'_i = σ_(i+1)` and `g + a` (`maskValue_cons`). A round sends `(c_0, c_2)`
of `h(X) = Σ_b U(X, b)`, and the verifier sets `c_1 = τ + c_2` (characteristic two).

* `sum_maskValue`, `roundClaim`: the mask sum and the claim after the rounds.
* `maskTranscript_evalDistEq`: for every `γ`, uniform masks give a uniform mask sum and uniform
  round messages (Lemma 6.2, item 2, by the triangular solve `maskRounds_exists`).

The rounds of the honest prover act on the lanes of a level (`foldLanePairs`, `laneRound`,
`laneRounds`). Lanes that are blocks of cells side by side have the sum of the rounds of each block
(`laneRounds_append`). On the mask block with the weights `sl(u)` (`maskWeights`), mask lanes whose
two parts `maskPair` are `ŝ` at the bits of each lane have the rounds `maskRounds`
(`laneRounds_mask`).

The mask cells of the lanes are `Prover.laneMask` (`maskLanes`), the sum of `σ_l` and the masks
of the mask classes of `u`. The two parts of the mask of lane `u` are `ŝ` at the bits of `u`
(`maskPair_laneMask`). `maskMessages` is the mask sum and
the round messages of the mask lanes.

* `maskMessages_evalDistEq`: at a level after `0`, uniform masks `σ_0, ..., σ_k` of two cells of
  `E` give a uniform mask sum `Σ_u ⟨sl(u), s_u⟩` and uniform round messages of the mask cells, for
  all challenges `γ` ([CFW26] Lemma 6.2, item 2).
* `maskMessages_level0_evalDistEq`: the same at level `0`, with masks of six cells of `K`.
-/

namespace LeanPcs

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanPcs.Prover Finset OracleComp
open LeanVM.Protocol.Whir.Complete (dot_nil_right dot_cons sumE_eq)

@[expose] public section

/-! ## The mask polynomial -/

/-- `ŝ(x) = Σ_(i ≤ k) x_i ⋯ x_(k-1) σ_i` at a point `x` of `k` coordinates, the lowest lane bit
first. -/
def maskPoly (σ : ℕ → E × E) (x : List E) : E × E :=
  ∑ i ∈ range (x.length + 1), (x.drop i).prod • σ i

/-- **The mask polynomial** `U(x) = ŝ_0(x) + (g + Σ_j x_j) ŝ_1(x)`. -/
def maskValue (σ : ℕ → E × E) (g : E) (x : List E) : E :=
  (maskPoly σ x).1 + (g + x.sum) * (maskPoly σ x).2

/-- The masks after the lowest coordinate is bound to `a`: `a σ_0 + σ_1`, then `σ_(i+1)`. -/
def maskShift (σ : ℕ → E × E) (a : E) (i : ℕ) : E × E :=
  if i = 0 then a • σ 0 + σ 1 else σ (i + 1)

/-- **The mask sum** `Σ_(u < 2^k) U(u) = σ_(0,0) + (g + k) σ_(0,1) + σ_(1,1)`, the last term for
`k ≥ 1`. -/
def maskSum (σ : ℕ → E × E) (g : E) (k : ℕ) : E :=
  (σ 0).1 + (g + k) * (σ 0).2 + if k = 0 then 0 else (σ 1).2

/-- **The round message `(c_0, c_2)`** of `Σ_b U(X, b)` over `k` more coordinates `b`. -/
def maskRound (σ : ℕ → E × E) (g : E) (k : ℕ) : E × E :=
  ((σ 1).1 + (g + k) * (σ 1).2 + (if k = 0 then 0 else (σ 2).2), (σ 0).2)

/-- The round messages at the challenges `γ`, the lowest lane bit first. -/
def maskRounds (σ : ℕ → E × E) (g : E) : List E → List (E × E)
  | [] => []
  | a :: γ => maskRound σ g γ.length :: maskRounds (maskShift σ a) (g + a) γ

/-- **The transcript of the mask** at the challenges `γ`: the mask sum and the round messages. -/
def maskTranscript (σ : ℕ → E × E) (g : E) (γ : List E) : E × (Fin γ.length → E × E) :=
  (maskSum σ g γ.length, fun j ↦ (maskRounds σ g γ).getD j 0)

/-- Binding the lowest coordinate to `a` leaves `ŝ` of the masks `maskShift σ a`. -/
theorem maskPoly_cons (σ : ℕ → E × E) (a : E) (x : List E) :
    maskPoly σ (a :: x) = maskPoly (maskShift σ a) x := by
  rw [maskPoly, maskPoly, List.length_cons, sum_range_succ', sum_range_succ',
    sum_range_succ' (fun i ↦ (x.drop i).prod • maskShift σ a i)]
  simp only [List.drop_succ_cons, List.drop_zero, List.prod_cons, maskShift,
    Nat.add_one_ne_zero, ↓reduceIte, smul_add, mul_smul]
  rw [zero_add, smul_comm a, add_assoc, add_comm (x.prod • σ 1)]

/-- Binding the lowest coordinate to `a` leaves the mask polynomial of `maskShift σ a` and
`g + a`. -/
theorem maskValue_cons (σ : ℕ → E × E) (g a : E) (x : List E) :
    maskValue σ g (a :: x) = maskValue (maskShift σ a) (g + a) x := by
  rw [maskValue, maskValue, maskPoly_cons, List.sum_cons, add_assoc]

/-- The bits of `2 u + b` are `b`, then the bits of `u`. -/
theorem selectorPoint_two_mul_add (u b k : ℕ) (hb : b < 2) :
    selectorPoint (2 * u + b) (k + 1) = eOfNat b :: selectorPoint u k := by
  simp only [selectorPoint, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · rw [Nat.shiftRight_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  · refine List.map_congr_left fun bit _ ↦ ?_
    simp only [Function.comp_apply, Nat.shiftRight_succ_inside]
    rw [show (2 * u + b) / 2 = u by omega]

/-- A sum over `2^(k+1)` indices pairs `2 u` and `2 u + 1`. -/
theorem sum_range_two_pow_succ {α : Type} [AddCommMonoid α] (f : ℕ → α) (k : ℕ) :
    ∑ u ∈ range (2 ^ (k + 1)), f u = ∑ u ∈ range (2 ^ k), (f (2 * u) + f (2 * u + 1)) := by
  rw [pow_succ]
  induction 2 ^ k with
  | zero => simp
  | succ m ih =>
    rw [show (m + 1) * 2 = m * 2 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc, mul_comm m 2]

/-- `eOfNat 0` is `0`. -/
theorem eOfNat_zero : eOfNat 0 = 0 := by decide

/-- `eOfNat 1` is `1`. -/
theorem eOfNat_one : eOfNat 1 = 1 := by decide

/-- **The mask sum** is the sum of `U` over the `2^k` lanes. -/
theorem sum_maskValue (σ : ℕ → E × E) (g : E) (k : ℕ) :
    ∑ u ∈ range (2 ^ k), maskValue σ g (selectorPoint u k) = maskSum σ g k := by
  induction k generalizing σ g with
  | zero => simp [maskValue, maskPoly, maskSum, selectorPoint]
  | succ k ih =>
    have h0 : ∀ u, selectorPoint (2 * u) (k + 1) = 0 :: selectorPoint u k := fun u ↦ by
      simpa [eOfNat_zero] using selectorPoint_two_mul_add u 0 k (by norm_num)
    rw [sum_range_two_pow_succ]
    simp only [h0, selectorPoint_two_mul_add _ _ _ (by norm_num : 1 < 2), eOfNat_one,
      maskValue_cons, sum_add_distrib, ih, maskSum, maskShift]
    simp only [zero_smul, zero_add, one_smul, add_zero, Nat.add_one_ne_zero, ↓reduceIte,
      Prod.fst_add, Prod.snd_add, one_ne_zero, Nat.cast_add, Nat.cast_one]
    linear_combination ((σ 1).1 + (g + k) * (σ 1).2 + if k = 0 then 0 else (σ 2).2) *
      CharTwo.two_eq_zero (R := E)

/-- The claim after the rounds, as the verifier computes it: each round `(c_0, c_2)` at the
challenge `a` turns the claim `τ` into `h(a) = c_0 + (τ + c_2) a + c_2 a^2` (`sumcheck`). -/
def roundClaim : E → List (E × E) → List E → E
  | τ, (c0, c2) :: msgs, a :: γ => roundClaim (c0 + (τ + c2) * a + c2 * a ^ 2) msgs γ
  | τ, _, _ => τ

/-- Lanes `2 u` and `2 u + 1` of the kernel of `a :: γ` are `1 + a` and `a` times lane `u` of the
kernel of `γ`. -/
theorem eqKernel_cons_getD (a : E) (γ : List E) {u : ℕ} (hu : u < 2 ^ γ.length) :
    (eqKernel (a :: γ)).getD (2 * u) 0 = (1 + a) * (eqKernel γ).getD u 0 ∧
      (eqKernel (a :: γ)).getD (2 * u + 1) 0 = a * (eqKernel γ).getD u 0 := by
  have hlt : ∀ b < 2, 2 * u + b < 2 ^ (a :: γ).length := fun b hb ↦ by
    rw [List.length_cons, pow_succ]; omega
  have h0 := hlt 0 (by norm_num)
  rw [add_zero] at h0
  rw [KeccakGkr.eqKernel_getD, KeccakGkr.eqKernel_getD, KeccakGkr.eqKernel_getD,
    ite_eq_left h0, ite_eq_left (hlt 1 (by norm_num)), ite_eq_left hu, KeccakGkr.eqAt_cons,
    KeccakGkr.eqAt_cons, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by norm_num),
    show (2 * u + 1) % 2 = 1 by omega, show (2 * u + 1) / 2 = u by omega]
  simp

/-- `ŝ` is affine in the bound coordinate: the fold of `ŝ(0, x)` and `ŝ(1, x)` at `a` is
`ŝ(a, x)`. -/
theorem maskPoly_shift_fold (σ : ℕ → E × E) (a : E) (x : List E) :
    (1 + a) • maskPoly (maskShift σ 0) x + a • maskPoly (maskShift σ 1) x =
      maskPoly (maskShift σ a) x := by
  simp only [maskPoly, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [smul_comm (1 + a), smul_comm a, ← smul_add]
  congr 1
  unfold maskShift
  split_ifs
  · ext <;> simp <;> [linear_combination (a * (σ 1).1) * CharTwo.two_eq_zero (R := E);
      linear_combination (a * (σ 1).2) * CharTwo.two_eq_zero (R := E)]
  · rw [← add_smul, add_assoc, CharTwo.add_self_eq_zero, add_zero, one_smul]

/-! ## The uniform law -/

/-- **Every transcript has masks** ([CFW26] Lemma 6.2, item 2, the triangular solve). For each
mask sum `S` and round messages at the challenges `γ` there are masks `σ_i`, `i ≤ |γ|`, with that
transcript. The first round fixes `σ_(0,1) = c_2`, the masks after the first coordinate are those
of the rest of the transcript with the claim `h(γ_0)`, and `σ_(0,0)` gives `S`. -/
theorem maskRounds_exists (g : E) (γ : List E) (S : E) (msgs : List (E × E))
    (hlen : msgs.length = γ.length) :
    ∃ σ : ℕ → E × E, (∀ i, γ.length < i → σ i = 0) ∧ maskSum σ g γ.length = S ∧
      maskRounds σ g γ = msgs := by
  induction γ generalizing g S msgs with
  | nil =>
    refine ⟨fun i ↦ if i = 0 then (S, 0) else 0, fun i hi ↦ by simp [Nat.pos_iff_ne_zero.1 hi],
      by simp [maskSum], ?_⟩
    rw [List.length_nil, List.length_eq_zero_iff] at hlen
    simp [maskRounds, hlen]
  | cons a γ ih =>
    obtain ⟨⟨c0, c2⟩, msgs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain ⟨σ', hsupp, hsum, hrounds⟩ := ih (g + a) (c0 + (S + c2) * a + c2 * a ^ 2) msgs
      (by simpa using hlen)
    let s00 := S + (g + (γ.length + 1 : ℕ)) * c2 + (σ' 0).2 + a * c2
    let σ : ℕ → E × E := fun i ↦ match i with
      | 0 => (s00, c2)
      | 1 => σ' 0 - a • (s00, c2)
      | i + 2 => σ' (i + 1)
    have hshift : maskShift σ a = σ' := funext fun i ↦ by
      rcases i with _ | i
      · simp [maskShift, σ]
      · simp [maskShift, σ]
    refine ⟨σ, fun i hi ↦ ?_, ?_, ?_⟩
    · rcases i with _ | _ | i
      · simp at hi
      · simp at hi
      · exact hsupp (i + 1) (by simp at hi; omega)
    · simp only [List.length_cons, maskSum, Nat.add_one_ne_zero, ↓reduceIte, σ, s00,
        Prod.snd_sub, Prod.smul_snd, smul_eq_mul, Nat.cast_add, Nat.cast_one]
      linear_combination ((σ' 0).2 + (g + γ.length + 1) * c2) * CharTwo.two_eq_zero (R := E)
    · rw [maskRounds, hshift, hrounds, List.cons.injEq, and_iff_left rfl]
      simp only [maskSum] at hsum
      simp only [maskRound, σ, s00, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Prod.mk.injEq, and_true, Nat.cast_add, Nat.cast_one]
      linear_combination hsum - a * ((g + γ.length) * c2 + (σ' 0).2) * CharTwo.two_eq_zero (R := E)

private theorem maskRounds_add (σ τ : ℕ → E × E) (g : E) (γ : List E) (j : ℕ) :
    (maskRounds (fun i ↦ σ i + τ i) g γ).getD j 0 =
      (maskRounds σ g γ).getD j 0 + (maskRounds τ g γ).getD j 0 := by
  induction γ generalizing σ τ g j with
  | nil => simp [maskRounds]
  | cons a γ ih =>
    have hshift : maskShift (fun i ↦ σ i + τ i) a =
        fun i ↦ maskShift σ a i + maskShift τ a i := funext fun i ↦ by
      unfold maskShift
      split_ifs
      · simp only [smul_add]; abel
      · rfl
    rcases j with _ | j
    · simp only [maskRounds, List.getD_cons_zero, maskRound, Prod.fst_add, Prod.snd_add,
        Prod.mk_add_mk]
      split_ifs <;> ring_nf
    · simp only [maskRounds, List.getD_cons_succ, hshift, ih]

/-- **The transcript of uniform masks is uniform** ([CFW26] Lemma 6.2, item 2). For every `g`
and every challenges `γ`, uniform masks `σ_0, ..., σ_|γ|` of two cells of `E` give a uniform mask
sum and uniform round messages `(c_0, c_2)`. -/
theorem maskTranscript_evalDistEq (g : E) (γ : List E) :
    (fun σ : Fin (γ.length + 1) → E × E ↦
        maskTranscript (fun i ↦ if h : i < γ.length + 1 then σ ⟨i, h⟩ else 0) g γ) <$>
      ($ᵗ (Fin (γ.length + 1) → E × E)) =ᵈ ($ᵗ (E × (Fin γ.length → E × E))) := by
  let ext : (Fin (γ.length + 1) → E × E) → ℕ → E × E := fun σ i ↦
    if h : i < γ.length + 1 then σ ⟨i, h⟩ else 0
  have hext : ∀ σ τ : Fin (γ.length + 1) → E × E, ext (fun i ↦ σ i + τ i) =
      fun i ↦ ext σ i + ext τ i := fun σ τ ↦ funext fun i ↦ by
    simp only [ext]
    split_ifs <;> simp
  let φ : (Fin (γ.length + 1) → E × E) →+ E × (Fin γ.length → E × E) :=
    AddMonoidHom.mk' (fun σ ↦ maskTranscript (ext σ) g γ) fun σ τ ↦ by
      change maskTranscript (ext fun i ↦ σ i + τ i) g γ = _
      simp only [maskTranscript, hext, maskSum, Prod.fst_add, Prod.snd_add,
        Prod.mk_add_mk, Prod.mk.injEq]
      refine ⟨by split_ifs <;> ring, funext fun j ↦ maskRounds_add _ _ g γ j⟩
  have hφ : Function.Surjective φ := fun ⟨S, m⟩ ↦ by
    obtain ⟨σ, hsupp, hsum, hrounds⟩ :=
      maskRounds_exists g γ S (List.ofFn m) (List.length_ofFn)
    have hσ : ext (fun i ↦ σ i) = σ := funext fun i ↦ by
      simp only [ext]
      split_ifs with h
      · rfl
      · exact (hsupp i (by omega)).symm
    refine ⟨fun i ↦ σ i, ?_⟩
    simp only [φ, AddMonoidHom.mk'_apply, maskTranscript, hσ, hsum, hrounds, Prod.mk.injEq,
      true_and]
    funext j
    simp
  have h := Zk.map_uniformSample_evalDistEq_of_affine φ hφ 0
  simp only [zero_add] at h
  exact h

/-! ## The inner product -/

/-- `dot` is the sum of the products of the entries. -/
theorem dot_eq_sum (l r : List E) : dot l r = (List.zipWith (· * ·) l r).sum := by
  rw [dot, List.sum_eq_foldl]

/-- `dot` of two lists of length `p` is the sum of the `p` products. -/
theorem dot_eq_sum_range {p : ℕ} {w l : List E} (hw : w.length = p) (hl : l.length = p) :
    dot w l = ∑ c ∈ range p, w.getD c 0 * l.getD c 0 := by
  subst hw
  rw [dot_eq_sum]
  induction w generalizing l with
  | nil => simp
  | cons a w ih =>
    cases l with
    | nil => simp at hl
    | cons b l =>
      rw [List.zipWith_cons_cons, List.sum_cons, ih (by simpa using hl), List.length_cons,
        sum_range_succ']
      simp [add_comm]

/-- `dot` is symmetric. -/
theorem dot_comm (l r : List E) : dot l r = dot r l := by
  rw [dot_eq_sum, dot_eq_sum, List.zipWith_comm]
  simp only [mul_comm]

/-- `dot` is linear on the right in two lanes of one length. -/
theorem dot_zipWith (x y : E) (w : List E) {m0 m1 : List E} (h : m0.length = m1.length) :
    dot w (List.zipWith (fun a b ↦ x * a + y * b) m0 m1) = x * dot w m0 + y * dot w m1 := by
  induction w generalizing m0 m1 with
  | nil => simp [dot]
  | cons c w ih =>
    cases m0 with
    | nil => cases m1 <;> simp_all [dot_nil_right]
    | cons a m0 =>
      cases m1 with
      | nil => simp at h
      | cons b m1 =>
        rw [List.zipWith_cons_cons, dot_cons, dot_cons, dot_cons,
          ih (by simpa using h)]
        ring

/-- `dot` splits at the end of a left part. -/
theorem dot_append (x y m : List E) :
    dot (x ++ y) m = dot x m + dot y (m.drop x.length) := by
  induction x generalizing m with
  | nil => simp [dot]
  | cons a x ih =>
    cases m with
    | nil => simp [dot_nil_right]
    | cons b m => rw [List.cons_append, dot_cons, dot_cons, ih]; simp [add_assoc]

/-- `dot` of two blocks against two blocks of the same lengths. -/
theorem dot_append_append {a c : List E} (b d : List E) (h : a.length = c.length) :
    dot (a ++ b) (c ++ d) = dot a c + dot b d := by
  have h1 : (c ++ d).drop a.length = d := by rw [h]; exact List.drop_left
  have h2 : dot a (c ++ d) = dot a c := by
    rw [dot_comm, dot_append, ← h, List.drop_length, dot_nil_right, add_zero, dot_comm]
  rw [dot_append, h1, h2]

/-- A weight scaled by `s` scales the inner product. -/
theorem dot_map_mul (s : E) (l m : List E) : dot (l.map (· * s)) m = s * dot l m := by
  induction l generalizing m with
  | nil => simp [dot]
  | cons a l ih =>
    cases m with
    | nil => simp [dot_nil_right]
    | cons b m => rw [List.map_cons, dot_cons, dot_cons, ih]; ring

/-- A zero vector has the inner product zero with every vector. -/
theorem dot_replicate_zero (n : ℕ) (m : List E) : dot (List.replicate n 0) m = 0 := by
  induction n generalizing m with
  | zero => simp [dot]
  | succ n ih =>
    cases m with
    | nil => exact dot_nil_right _
    | cons b m => rw [List.replicate_succ, dot_cons, ih]; simp

/-! ## The rounds on the lanes -/

/-- **The lanes after binding the lowest lane bit to `r`**: lanes `2 u` and `2 u + 1` folded cell by
cell, `a (1 + r) + b r` (`foldPairs`). -/
def foldLanePairs (r : E) (lanes : List (List E)) : List (List E) :=
  (List.range (lanes.length / 2)).map fun u ↦
    List.zipWith (fun a b ↦ a * (1 + r) + b * r) (lanes.getD (2 * u) []) (lanes.getD (2 * u + 1) [])

/-- **The pair `(c_0, c_2)` of a round** on lanes of weights and of cells:
`c_0 = Σ_u ⟨W_2u, M_2u⟩` and `c_2 = Σ_u ⟨W_2u + W_(2u+1), M_2u + M_(2u+1)⟩`. -/
def laneRound (weights lanes : List (List E)) : E × E :=
  (∑ u ∈ range (lanes.length / 2), dot (weights.getD (2 * u) []) (lanes.getD (2 * u) []),
    ∑ u ∈ range (lanes.length / 2),
      dot (List.zipWith (· + ·) (weights.getD (2 * u) []) (weights.getD (2 * u + 1) []))
        (List.zipWith (· + ·) (lanes.getD (2 * u) []) (lanes.getD (2 * u + 1) [])))

/-- **The pairs of the rounds** at the challenges `γ`, the lowest lane bit first. -/
def laneRounds : List E → List (List E) → List (List E) → List (E × E)
  | [], _, _ => []
  | r :: γ, weights, lanes =>
    laneRound weights lanes :: laneRounds γ (foldLanePairs r weights) (foldLanePairs r lanes)

/-- Lane `u` of two blocks side by side is lane `u` of each block, appended. -/
theorem getD_zipWith_append {α : Type} {A B : List (List α)} (h : A.length = B.length) (u : ℕ) :
    (List.zipWith (· ++ ·) A B).getD u [] = A.getD u [] ++ B.getD u [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  by_cases hu : u < A.length
  · simp [List.getElem?_eq_getElem hu, List.getElem?_eq_getElem (h ▸ hu)]
  · simp [List.getElem?_eq_none (Nat.le_of_not_lt hu),
      List.getElem?_eq_none (h ▸ Nat.le_of_not_lt hu : B.length ≤ u)]

/-- A lane of lanes of one length `p` has `p` cells. -/
theorem length_getD_of_forall {α : Type} {lanes : List (List α)} {p : ℕ}
    (h : ∀ lane ∈ lanes, lane.length = p) {u : ℕ} (hu : u < lanes.length) :
    (lanes.getD u []).length = p := by
  rw [List.getD_eq_getElem _ _ hu]
  exact h _ (List.getElem_mem hu)

private theorem foldLanePairs_append (r : E) {A B : List (List E)} {p : ℕ}
    (hA : ∀ lane ∈ A, lane.length = p) (h : A.length = B.length) :
    foldLanePairs r (List.zipWith (· ++ ·) A B) =
      List.zipWith (· ++ ·) (foldLanePairs r A) (foldLanePairs r B) := by
  simp only [foldLanePairs, List.length_zipWith, h, min_self, List.zipWith_map, List.zipWith_self]
  refine List.map_congr_left fun u hu ↦ ?_
  have hu := List.mem_range.1 hu
  rw [getD_zipWith_append h, getD_zipWith_append h, List.zipWith_append]
  rw [length_getD_of_forall hA (by omega), length_getD_of_forall hA (by omega)]

/-- The fold of adjacent lanes keeps the length of a lane. -/
theorem foldLanePairs_length (r : E) {lanes : List (List E)} {p : ℕ}
    (h : ∀ lane ∈ lanes, lane.length = p) : ∀ lane ∈ foldLanePairs r lanes, lane.length = p := by
  simp only [foldLanePairs, List.mem_map, List.mem_range]
  rintro _ ⟨u, hu, rfl⟩
  rw [List.length_zipWith, length_getD_of_forall h (by omega),
    length_getD_of_forall h (by omega), min_self]

/-- **Two blocks of cells**: the rounds on lanes that are the cells `A_u` then `B_u`, with weights
`W_u` then `V_u`, are the sums of the rounds on each block. The lanes of the first block have one
length. -/
theorem laneRounds_append (γ : List E) {W V A B : List (List E)} {p : ℕ}
    (hW : ∀ lane ∈ W, lane.length = p) (hA : ∀ lane ∈ A, lane.length = p)
    (hWV : W.length = V.length) (hAB : A.length = B.length) (hWA : W.length = A.length) :
    laneRounds γ (List.zipWith (· ++ ·) W V) (List.zipWith (· ++ ·) A B) =
      List.zipWith (· + ·) (laneRounds γ W A) (laneRounds γ V B) := by
  induction γ generalizing W V A B with
  | nil => rfl
  | cons r γ ih =>
    simp only [laneRounds, List.zipWith_cons_cons]
    rw [foldLanePairs_append r hW hWV, foldLanePairs_append r hA hAB,
      ih (foldLanePairs_length r hW) (foldLanePairs_length r hA) (by simp [foldLanePairs, hWV])
        (by simp [foldLanePairs, hAB]) (by simp [foldLanePairs, hWA])]
    congr 1
    simp only [laneRound, List.length_zipWith, hAB, min_self, Prod.mk_add_mk, ← sum_add_distrib]
    have hp : ∀ u, u < A.length / 2 → ∀ b < 2, (W.getD (2 * u + b) []).length = p ∧
        (A.getD (2 * u + b) []).length = p := fun u hu b hb ↦
      ⟨length_getD_of_forall hW (by omega), length_getD_of_forall hA (by omega)⟩
    refine Prod.ext ?_ ?_ <;> dsimp only <;> refine sum_congr rfl fun u hu ↦ ?_
    · have hu : u < A.length / 2 := by simpa [hAB] using mem_range.1 hu
      obtain ⟨h1, h2⟩ := hp u hu 0 (by norm_num)
      rw [getD_zipWith_append hWV, getD_zipWith_append hAB]
      exact dot_append_append _ _ (h1.trans h2.symm)
    · have hu : u < A.length / 2 := by simpa [hAB] using mem_range.1 hu
      obtain ⟨h1, h2⟩ := hp u hu 0 (by norm_num)
      obtain ⟨h3, h4⟩ := hp u hu 1 (by norm_num)
      rw [add_zero] at h1 h2
      rw [getD_zipWith_append hWV, getD_zipWith_append hWV, getD_zipWith_append hAB,
        getD_zipWith_append hAB, List.zipWith_append (h1.trans h3.symm),
        List.zipWith_append (h2.trans h4.symm)]
      exact dot_append_append _ _ (by rw [List.length_zipWith, List.length_zipWith, h1, h2, h3, h4])

/-! ## The mask block -/

/-- The weight of the high half of a mask, `y^b` on cell `mask / 2 + b` and zero on the low half.
-/
def maskHigh (mask : ℕ) : List E := List.replicate (mask / 2) 0 ++ generators.take (mask / 2)

/-- **The two parts of a mask lane**, its products with `sl` at a point of sum `0` and with
`maskHigh`. After level `0` they are its two cells, at level `0` the elements `Σ_b y^b c_b` of
its two halves. -/
def maskPair (mask : ℕ) (cells : List E) : E × E :=
  (dot (maskWeight mask 0) cells, dot (maskHigh mask) cells)

private theorem length_basis_take {mask : ℕ} (hmask : mask / 2 ≤ 3) :
    (generators.take (mask / 2)).length = mask / 2 := by
  simp [generators, hmask]

/-- **The mask weight** at a point of sum `s` is `maskPair.1 + s maskPair.2`. -/
theorem dot_maskWeight {mask : ℕ} (hmask : mask / 2 ≤ 3) (s : E) (cells : List E) :
    dot (maskWeight mask s) cells = (maskPair mask cells).1 + s * (maskPair mask cells).2 := by
  simp only [maskPair, maskWeight, maskHigh, dot_append, dot_map_mul, dot_replicate_zero,
    List.length_replicate, length_basis_take hmask, zero_mul, add_zero, zero_add]

/-- `maskPair` is linear in two lanes of one length. -/
theorem maskPair_zipWith (mask : ℕ) (x y : E) {m0 m1 : List E}
    (h : m0.length = m1.length) :
    maskPair mask (List.zipWith (fun a b ↦ x * a + y * b) m0 m1) =
      x • maskPair mask m0 + y • maskPair mask m1 := by
  simp only [maskPair, dot_zipWith x y _ h, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]

/-- The fold of two cells at `r` is a linear combination of them. -/
theorem fold_eq_lin (r : E) :
    (fun a b : E ↦ a * (1 + r) + b * r) = fun a b ↦ (1 + r) * a + r * b := by
  funext a b; ring

private theorem selectorPoint_two_mul (u k : ℕ) :
    selectorPoint (2 * u) (k + 1) = 0 :: selectorPoint u k := by
  simpa [eOfNat_zero] using selectorPoint_two_mul_add u 0 k (by norm_num)

private theorem selectorPoint_two_mul_one (u k : ℕ) :
    selectorPoint (2 * u + 1) (k + 1) = 1 :: selectorPoint u k := by
  simpa [eOfNat_one] using selectorPoint_two_mul_add u 1 k (by norm_num)

/-- The weights `sl` of the `2^k` lanes at the points `(prefix, bits of u)`, the prefix of sum
`g`. -/
def maskWeights (mask : ℕ) (g : E) (k : ℕ) : List (List E) :=
  (List.range (2 ^ k)).map fun u ↦ maskWeight mask (g + sumE (selectorPoint u k))

/-- Lane `u` of the mask weights is `sl` at `g` plus the sum of the bits of `u`. -/
theorem maskWeights_getD (mask : ℕ) (g : E) {k u : ℕ} (hu : u < 2 ^ k) :
    (maskWeights mask g k).getD u [] = maskWeight mask (g + sumE (selectorPoint u k)) := by
  simp [maskWeights, hu]

/-- The mask weight has two entries for each element of `generators.take (mask / 2)`. -/
theorem length_maskWeight_two_mul (mask : ℕ) (s : E) :
    (maskWeight mask s).length = 2 * (generators.take (mask / 2)).length := by
  simp [maskWeight]; ring

/-- **The fold of the weights `sl`** at `r` is `sl` at the prefix extended by `r`. -/
theorem foldLanePairs_maskWeights (mask : ℕ) (g r : E) (k : ℕ) :
    foldLanePairs r (maskWeights mask g (k + 1)) = maskWeights mask (g + r) k := by
  have hlen : (maskWeights mask g (k + 1)).length / 2 = 2 ^ k := by
    simp [maskWeights, pow_succ]
  rw [foldLanePairs, hlen]
  conv_rhs => rw [maskWeights]
  refine List.map_congr_left fun u hu ↦ ?_
  have hu := List.mem_range.1 hu
  rw [maskWeights_getD _ _ (by rw [pow_succ]; omega),
    maskWeights_getD _ _ (by rw [pow_succ]; omega),
    selectorPoint_two_mul, selectorPoint_two_mul_one, maskWeight, maskWeight, maskWeight,
    List.zipWith_append (by simp), List.zipWith_map, List.zipWith_self, List.zipWith_self]
  simp only [sumE_eq, List.sum_cons]
  congr 1
  · refine (List.map_congr_left fun x _ ↦ ?_).trans (List.map_id _)
    show _ = x
    linear_combination (x * r) * CharTwo.two_eq_zero (R := E)
  · refine List.map_congr_left fun x _ ↦ ?_
    linear_combination (x * (g + (selectorPoint u k).sum) * r) * CharTwo.two_eq_zero (R := E)

/-- A pair of `E` added to itself is zero (characteristic two). -/
theorem pair_add_self (p : E × E) : p + p = 0 :=
  Prod.ext (CharTwo.add_self_eq_zero _) (CharTwo.add_self_eq_zero _)

/-- The product of the coordinates `i` to `k - 1` of the bits of `u < 2^k` is `1` if these bits
are all `1`, else `0`. -/
theorem prod_drop_selectorPoint : ∀ {k u i : ℕ}, u < 2 ^ k → i ≤ k →
    ((selectorPoint u k).drop i).prod = if u >>> i = 2 ^ (k - i) - 1 then 1 else 0
  | 0, u, i, hu, hi => by
    obtain rfl : u = 0 := by simpa using hu
    obtain rfl : i = 0 := by omega
    simp [selectorPoint]
  | k + 1, u, i, hu, hi => by
    have hsplit := selectorPoint_two_mul_add (u / 2) (u % 2) k (Nat.mod_lt _ (by norm_num))
    rw [Nat.div_add_mod] at hsplit
    have hu2 : u / 2 < 2 ^ k := by rw [pow_succ] at hu; omega
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rcases i with _ | i
    · have h0 := prod_drop_selectorPoint hu2 (Nat.zero_le k)
      rw [List.drop_zero] at h0
      rw [hsplit, List.drop_zero, List.prod_cons, h0]
      simp only [Nat.shiftRight_zero, Nat.sub_zero, hpow]
      rcases Nat.mod_two_eq_zero_or_one u with h | h
      · rw [h, eOfNat_zero, zero_mul]
        split_ifs <;> first | rfl | omega
      · rw [h, eOfNat_one, one_mul]
        split_ifs <;> first | rfl | omega
    · rw [hsplit, List.drop_succ_cons, prod_drop_selectorPoint hu2 (by omega),
        Nat.shiftRight_succ_inside, Nat.add_sub_add_right]

/-- The two folds of the masks at `0` and at `1` add to the product of the point times `σ_0`. -/
theorem maskPoly_shift_zero_add_one (σ : ℕ → E × E) (x : List E) :
    maskPoly (maskShift σ 0) x + maskPoly (maskShift σ 1) x = x.prod • σ 0 := by
  simp only [maskPoly, ← sum_add_distrib, ← smul_add]
  rw [sum_eq_single 0 (fun i _ hi ↦ by simp [maskShift, hi, pair_add_self])
    (by simp), List.drop_zero]
  simp only [maskShift, ↓reduceIte, zero_smul, zero_add, one_smul]
  rw [add_left_comm, pair_add_self, add_zero]

/-- **The rounds of the mask block** ([CFW26] Lemma 6.2): on the weights `sl` at the points of
sum `g` and on mask lanes whose parts are `ŝ` of the masks `σ` at the bits of each lane, the rounds
at `γ` are `maskRounds σ g γ`. -/
theorem laneRounds_mask {mask : ℕ} (hmask : mask / 2 ≤ 3) (σ : ℕ → E × E) (g : E)
    (γ : List E) (M : List (List E)) (hM : M.length = 2 ^ γ.length)
    (hlen : ∀ lane ∈ M, lane.length = mask)
    (hP : ∀ u < 2 ^ γ.length, maskPair mask (M.getD u []) = maskPoly σ (selectorPoint u γ.length)) :
    laneRounds γ (maskWeights mask g γ.length) M = maskRounds σ g γ := by
  induction γ generalizing σ g M with
  | nil => rfl
  | cons a γ ih =>
    have hk : M.length / 2 = 2 ^ γ.length := by rw [hM, List.length_cons, pow_succ]; omega
    have hlane : ∀ u < 2 ^ γ.length, ∀ b < 2, (M.getD (2 * u + b) []).length = mask ∧
        maskPair mask (M.getD (2 * u + b) []) =
          maskPoly (maskShift σ (eOfNat b)) (selectorPoint u γ.length) := fun u hu b hb ↦
      ⟨length_getD_of_forall hlen (by rw [hM, List.length_cons, pow_succ]; omega), by
        rw [hP _ (by rw [List.length_cons, pow_succ]; omega), List.length_cons,
          selectorPoint_two_mul_add _ _ _ hb, maskPoly_cons]⟩
    rw [List.length_cons, laneRounds, maskRounds, foldLanePairs_maskWeights,
      ih (maskShift σ a) (g + a) _ (by simp [foldLanePairs, hk]) (foldLanePairs_length a hlen) ?_]
    · congr 1
      simp only [laneRound, hk]
      have hw : ∀ u < 2 ^ γ.length, ∀ b < 2,
          (maskWeights mask g (γ.length + 1)).getD (2 * u + b) [] =
          maskWeight mask (g + eOfNat b + sumE (selectorPoint u γ.length)) := fun u hu b hb ↦ by
        rw [maskWeights_getD _ _ (by rw [pow_succ]; omega), selectorPoint_two_mul_add _ _ _ hb,
          sumE_eq, sumE_eq, List.sum_cons, add_assoc]
      refine Prod.ext ?_ ?_ <;> dsimp only
      · rw [show (maskRound σ g γ.length).1 = maskSum (maskShift σ 0) g γ.length by
          simp [maskRound, maskSum, maskShift], ← sum_maskValue]
        refine sum_congr rfl fun u hu ↦ ?_
        have hu := mem_range.1 hu
        obtain ⟨-, h⟩ := hlane u hu 0 (by norm_num)
        rw [add_zero, eOfNat_zero] at h
        have hw0 := hw u hu 0 (by norm_num)
        rw [add_zero] at hw0
        rw [hw0, eOfNat_zero, add_zero,
          dot_maskWeight hmask, h, maskValue, sumE_eq]
      · have hadd : (fun a b : E ↦ a + b) = fun a b ↦ 1 * a + 1 * b := by funext a b; ring
        have hone : ∑ u ∈ range (2 ^ γ.length), (selectorPoint u γ.length).prod = 1 := by
          have h := fun u (hu : u ∈ range (2 ^ γ.length)) ↦
            prod_drop_selectorPoint (mem_range.1 hu) (Nat.zero_le γ.length)
          simp only [List.drop_zero, Nat.shiftRight_zero, Nat.sub_zero] at h
          rw [sum_congr rfl h, sum_ite_eq']
          simp
        rw [show (maskRound σ g γ.length).2 = (σ 0).2 from rfl, ← one_mul (σ 0).2, ← hone,
          sum_mul]
        refine sum_congr rfl fun u hu ↦ ?_
        have hu := mem_range.1 hu
        obtain ⟨l0, h0⟩ := hlane u hu 0 (by norm_num)
        obtain ⟨l1, h1⟩ := hlane u hu 1 (by norm_num)
        rw [add_zero] at l0 h0
        have hw0 := hw u hu 0 (by norm_num)
        rw [add_zero] at hw0
        rw [hw0, hw u hu 1 (by norm_num),
          hadd, dot_comm, dot_zipWith 1 1 _ (by simp [length_maskWeight_two_mul]), dot_comm,
          dot_maskWeight hmask, dot_comm, dot_maskWeight hmask,
          maskPair_zipWith mask 1 1 (by rw [l0, l1]), h0, h1, one_smul, one_smul, eOfNat_zero,
          eOfNat_one, maskPoly_shift_zero_add_one, Prod.smul_snd, smul_eq_mul]
        linear_combination (((selectorPoint u γ.length).prod • σ 0).1 + (g + 0 +
            sumE (selectorPoint u γ.length)) * (selectorPoint u γ.length).prod * (σ 0).2) *
          CharTwo.two_eq_zero (R := E)
    · intro u hu
      obtain ⟨l0, h0⟩ := hlane u hu 0 (by norm_num)
      obtain ⟨l1, h1⟩ := hlane u hu 1 (by norm_num)
      rw [add_zero] at l0 h0
      rw [foldLanePairs, hk, List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_map,
        List.getElem_range, fold_eq_lin, maskPair_zipWith mask _ _ (by rw [l0, l1]), h0, h1,
        eOfNat_zero, eOfNat_one, maskPoly_shift_fold]

/-! ## The mask cells of the lanes -/

/-- **The mask cells of the `2^k` lanes** of a level, `s_u` of `Prover.laneMask`. -/
def maskLanes {α : Type} [Add α] (fold : ℕ) (sigma : List (List α)) :
    List (List α) :=
  (List.range (2 ^ fold)).map fun u ↦ laneMask fold u sigma

/-- The `2^k` lanes of masks. -/
theorem length_maskLanes {α : Type} [Add α] (fold : ℕ)
    (sigma : List (List α)) : (maskLanes fold sigma).length = 2 ^ fold := by
  simp [maskLanes]

private theorem length_foldl_zipWith {α : Type} [Add α] (f : ℕ → List α) {p : ℕ} :
    ∀ (l : List ℕ) (init : List α), init.length = p → (∀ j ∈ l, (f j).length = p) →
      (l.foldl (fun s k ↦ List.zipWith (· + ·) s (f k)) init).length = p
  | [], _, hinit, _ => hinit
  | j :: l, init, hinit, hf => length_foldl_zipWith f l _
      (by rw [List.length_zipWith, hinit, hf j List.mem_cons_self, Nat.min_self])
      fun k hk ↦ hf k (List.mem_cons_of_mem _ hk)

/-- The two parts of a sum of mask lanes are the sums of their two parts. -/
private theorem maskPair_foldl (mask : ℕ) (f : ℕ → List E) {p : ℕ} :
    ∀ (l : List ℕ) (init : List E), init.length = p → (∀ j ∈ l, (f j).length = p) →
      maskPair mask (l.foldl (fun s k ↦ List.zipWith (· + ·) s (f k)) init) =
        maskPair mask init + (l.map fun j ↦ maskPair mask (f j)).sum
  | [], _, _, _ => by simp
  | j :: l, init, hinit, hf => by
    have hj := hf j List.mem_cons_self
    have hz := maskPair_zipWith mask 1 1 (hinit.trans hj.symm)
    simp only [one_mul, one_smul] at hz
    rw [List.foldl_cons, maskPair_foldl mask f l _
      (by rw [List.length_zipWith, hinit, hj, Nat.min_self])
      fun k hk ↦ hf k (List.mem_cons_of_mem _ hk), hz, List.map_cons, List.sum_cons, add_assoc]

private theorem sum_filter_range {α : Type} [AddCommMonoid α] (q : ℕ → Bool) (g : ℕ → α)
    (n : ℕ) :
    (((List.range n).filter q).map g).sum = ∑ i ∈ range n, if q i then g i else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      sum_range_succ]
    cases h : q n <;> simp [h]

/-- The mask of a lane has `p` cells if each mask of the level has. -/
theorem length_laneMask {α : Type} [Add α] {fold p : ℕ} (u : ℕ) {sigma : List (List α)}
    (h : ∀ j ≤ fold, (sigma.getD j []).length = p) : (laneMask fold u sigma).length = p :=
  length_foldl_zipWith _ _ _ (h fold le_rfl) fun j hj ↦
    h j (List.mem_range.1 (List.mem_filter.1 hj).1).le

/-- The masks of the lanes of level `0` in `E` are those of the masks in `K`, mapped to `E`. -/
theorem laneMask_map_ofK (fold u : ℕ) (sigma : List (List K)) :
    (laneMask fold u sigma).map ofK =
      laneMask fold u (sigma.map (·.map ofK)) := by
  have hmap : ∀ i, (sigma.map (·.map ofK)).getD i [] = (sigma.getD i []).map ofK := fun i ↦ by
    rw [← List.map_nil (f := ofK), List.getD_map]
  have hadd : ∀ a b : K, ofK (a + b) = ofK a + ofK b := fun a b ↦ ofKHom.map_add a b
  simp only [laneMask, hmap]
  generalize (List.range fold).filter (fun j ↦ u >>> j == 2 ^ (fold - j) - 1) = classes
  induction classes using List.reverseRecOn with
  | nil => rfl
  | append_singleton l j ih =>
    rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_cons,
      List.foldl_nil, ← ih, List.map_zipWith, List.zipWith_map]
    simp only [hadd]

/-! ## The messages of the mask lanes -/

/-- **The mask messages** of a level of `|γ|` lane bits at the challenges `γ`: the mask sum
`Σ_u ⟨sl(u), s_u⟩` and the round messages of the mask cells `s_u` against the weights `sl(u)`. -/
def maskMessages (mask : ℕ) (γ : List E) (lanes : List (List E)) :
    E × (Fin γ.length → E × E) :=
  (∑ u ∈ range (2 ^ γ.length), dot ((maskWeights mask 0 γ.length).getD u []) (lanes.getD u []),
    fun j ↦ (laneRounds γ (maskWeights mask 0 γ.length) lanes).getD j 0)

/-- **The mask messages are a mask transcript** if the two parts of each mask lane are `ŝ` of the
masks `σ` at the bits of the lane. -/
theorem maskMessages_eq_maskTranscript {mask : ℕ} (hmask : mask / 2 ≤ 3) (σ : ℕ → E × E)
    (γ : List E) (M : List (List E)) (hM : M.length = 2 ^ γ.length)
    (hlen : ∀ lane ∈ M, lane.length = mask)
    (hP : ∀ u < 2 ^ γ.length, maskPair mask (M.getD u []) = maskPoly σ (selectorPoint u γ.length)) :
    maskMessages mask γ M = maskTranscript σ 0 γ := by
  simp only [maskMessages, maskTranscript, laneRounds_mask hmask σ 0 γ M hM hlen hP, Prod.mk.injEq,
    and_true]
  rw [← sum_maskValue]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu := mem_range.1 hu
  rw [maskWeights_getD _ _ hu, dot_maskWeight hmask, maskValue, sumE_eq, zero_add, ← hP u hu]

/-! ## The basis of `E` over `K` -/

/-- A function on `Fin 3` is the list of its three values. -/
theorem ofFn_three {α : Type} (w : Fin 3 → α) : List.ofFn w = [w 0, w 1, w 2] :=
  List.ext_get (by simp) fun i _ h ↦ by
    have hi : i < 3 := by simpa using h
    interval_cases i <;> rfl

/-- `w ↦ Σ_b y^b w_b` is a bijection from `K^3` onto `E`. -/
theorem ofLimbs_bijective :
    Function.Bijective fun w : Fin 3 → K ↦ E.ofLimbs (w 0) (w 1) (w 2) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun w w' h ↦ ?_, ?_⟩
  · obtain ⟨h0, h1, h2⟩ := E.ext_c_iff.1 h
    funext b
    fin_cases b
    exacts [h0, h1, h2]
  · rw [Fintype.card_fun, Fintype.card_fin, K.card, E.card, ← pow_mul]

/-- **The basis of `E` over `K`**: `c ↦ Σ_b y^b c_b` is a bijection from `K^3` onto `E`. -/
theorem dot_basis_bijective :
    Function.Bijective fun c : Fin 3 → K ↦ dot generators ((List.ofFn c).map ofK) := by
  have hbasis : generators = [E.ofLimbs 1 0 0, E.ofLimbs 0 1 0, E.ofLimbs 0 0 1] := by decide
  convert ofLimbs_bijective using 1
  funext c
  rw [ofFn_three, hbasis]
  simp [dot, E.mul_def, E.add_def, E.zero_def, ofK_def]

/-- **The mask weight of level `0`**, `6` cells of `K`:
`⟨sl(x), (lo, hi)⟩ = Σ_b y^b lo_b + s Σ_b y^b hi_b` with `s = Σ_j x_j`. -/
theorem maskPair_six (lo hi : Fin 3 → K) :
    maskPair 6 ((List.ofFn lo ++ List.ofFn hi).map ofK) =
      (dot generators ((List.ofFn lo).map ofK), dot generators ((List.ofFn hi).map ofK)) := by
  have hb : generators.take (6 / 2) = generators := by decide
  have hlo : generators.length = ((List.ofFn lo).map ofK).length := by simp [generators]
  have hz : (List.replicate (6 / 2) (0 : E)).length = ((List.ofFn lo).map ofK).length := by simp
  simp only [maskPair, maskWeight, maskHigh, hb, List.map_append]
  rw [dot_append_append _ _ hlo, dot_append_append _ _ hz, dot_map_mul, dot_replicate_zero]
  simp


/-! ## The masks as pairs -/

/-- `maskPair 2` of two cells is the two cells. -/
theorem maskPair_two (σ : Fin 2 → E) : maskPair 2 (List.ofFn σ) = (σ 0, σ 1) := by
  have hb : generators.take 1 = [1] := by decide
  simp [maskPair, maskWeight, maskHigh, hb, dot_eq_sum, List.ofFn_succ]

/-- The masks of a level after `0` as pairs. -/
def maskPairs {k : ℕ} : (Fin (k + 1) → Fin 2 → E) ≃ (Fin (k + 1) → E × E) :=
  Equiv.piCongrRight fun _ ↦ (finTwoArrowEquiv E)

/-- The masks of level `0` as pairs of elements of `E`. -/
noncomputable def maskPairs0 {k : ℕ} : (Fin (k + 1) → Fin 6 → K) ≃ (Fin (k + 1) → E × E) :=
  Equiv.piCongrRight fun _ ↦ (finSumFinEquiv (m := 3) (n := 3)).arrowCongr (Equiv.refl K) |>.symm
    |>.trans (Equiv.sumArrowEquivProdArrow _ _ _) |>.trans
      ((Equiv.ofBijective _ dot_basis_bijective).prodCongr
        (Equiv.ofBijective _ dot_basis_bijective))

/-- The masks of `ofFn` lists, read with `getD`. -/
theorem getD_ofFn_ofFn {α : Type} {k p : ℕ} (σ : Fin (k + 1) → Fin p → α) (i : ℕ) :
    (List.ofFn fun j ↦ List.ofFn (σ j)).getD i [] =
      if h : i < k + 1 then List.ofFn (σ ⟨i, h⟩) else [] := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]
  · rw [List.getD_eq_default _ _ (by simpa using h)]

/-- `maskPair` of no cells is zero. -/
theorem maskPair_nil (p : ℕ) : maskPair p [] = 0 := by
  simp [maskPair, LeanVM.Protocol.Whir.Complete.dot_nil_right]


/-- **The two parts of the mask of lane `u`** are `ŝ` at the bits of `u` of the two parts of the
masks `σ_i`. -/
theorem maskPair_laneMask (fold : ℕ) {p : ℕ} (sigma : List (List E))
    (hsigma : ∀ i ≤ fold, (sigma.getD i []).length = p) {u : ℕ} (hu : u < 2 ^ fold) :
    maskPair p (laneMask fold u sigma) =
      maskPoly (fun i ↦ maskPair p (sigma.getD i [])) (selectorPoint u fold) := by
  have htop : ((selectorPoint u fold).drop fold).prod = 1 := by
    rw [prod_drop_selectorPoint hu le_rfl]
    simp [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hu]
  rw [laneMask, maskPair_foldl p _ _ _ (hsigma fold le_rfl) fun j hj ↦
      hsigma j (List.mem_range.1 (List.mem_filter.1 hj).1).le, sum_filter_range, maskPoly,
    show (selectorPoint u fold).length = fold by simp [selectorPoint], sum_range_succ, htop,
    one_smul, add_comm]
  refine congrArg (· + _) (sum_congr rfl fun i hi ↦ ?_)
  rw [prod_drop_selectorPoint hu (mem_range.1 hi).le]
  by_cases h : u >>> i = 2 ^ (fold - i) - 1 <;> simp [h]

/-- The uniform law of the mask transcript at masks `τ` of a bijection of uniform masks. -/
private theorem maskTranscript_comp_evalDistEq {S : Type} [SampleableType S] (γ : List E)
    (e : S ≃ (Fin (γ.length + 1) → E × E)) :
    (fun σ ↦ maskTranscript (fun i ↦ if h : i < γ.length + 1 then e σ ⟨i, h⟩ else 0) 0 γ) <$>
      ($ᵗ S) =ᵈ ($ᵗ (E × (Fin γ.length → E × E))) := by
  have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective e.bijective).map
    fun σ : Fin (γ.length + 1) → E × E ↦
      maskTranscript (fun i ↦ if h : i < γ.length + 1 then σ ⟨i, h⟩ else 0) 0 γ
  rw [Functor.map_map] at h
  exact h.trans (maskTranscript_evalDistEq 0 γ)

/-- The mask messages of the lanes of the masks `sigma` of `p` cells whose two parts are `σ`. -/
private theorem maskMessages_eq {p : ℕ} (hp : p / 2 ≤ 3) (γ : List E) (sigma : List (List E))
    (hsigma : ∀ i ≤ γ.length, (sigma.getD i []).length = p) (σ : Fin (γ.length + 1) → E × E)
    (hpair : ∀ i, maskPair p (sigma.getD i []) = if h : i < γ.length + 1 then σ ⟨i, h⟩ else 0) :
    maskMessages p γ (maskLanes γ.length sigma) =
      maskTranscript (fun i ↦ if h : i < γ.length + 1 then σ ⟨i, h⟩ else 0) 0 γ := by
  refine maskMessages_eq_maskTranscript hp _ γ _ (length_maskLanes ..) ?_ fun u hu ↦ ?_
  · intro lane hlane
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hlane
    exact length_laneMask u hsigma
  · rw [maskLanes, List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_map,
      List.getElem_range, maskPair_laneMask γ.length _ hsigma hu]
    exact congrArg (maskPoly · _) (funext hpair)

/-- **Uniform masks of two cells of `E` give uniform mask messages.** -/
theorem maskMessages_evalDistEq (γ : List E) :
    (fun σ : Fin (γ.length + 1) → Fin 2 → E ↦
        maskMessages 2 γ (maskLanes γ.length (List.ofFn fun i ↦ List.ofFn (σ i)))) <$>
      ($ᵗ (Fin (γ.length + 1) → Fin 2 → E)) =ᵈ ($ᵗ (E × (Fin γ.length → E × E))) := by
  convert maskTranscript_comp_evalDistEq γ maskPairs using 2
  funext σ
  refine maskMessages_eq (by decide) γ _ (fun i hi ↦ ?_) _ fun i ↦ ?_
  · rw [getD_ofFn_ofFn, dite_eq_left (by omega), List.length_ofFn]
  rw [getD_ofFn_ofFn]
  split_ifs with h
  · rw [maskPair_two]; rfl
  · exact maskPair_nil 2

/-- **Uniform masks of six cells of `K` give uniform mask messages.** -/
theorem maskMessages_level0_evalDistEq (γ : List E) :
    (fun σ : Fin (γ.length + 1) → Fin 6 → K ↦
        maskMessages 6 γ ((maskLanes γ.length
          (List.ofFn fun i ↦ List.ofFn (σ i))).map (·.map ofK))) <$>
      ($ᵗ (Fin (γ.length + 1) → Fin 6 → K)) =ᵈ ($ᵗ (E × (Fin γ.length → E × E))) := by
  convert maskTranscript_comp_evalDistEq γ maskPairs0 using 2
  funext σ
  set sigma := (List.ofFn fun j ↦ List.ofFn (σ j)).map (·.map ofK) with hsig
  have hlanes : (maskLanes γ.length (List.ofFn fun j ↦ List.ofFn (σ j))).map
      (·.map ofK) = maskLanes γ.length sigma := by
    simp only [maskLanes, List.map_map]
    exact List.map_congr_left fun u _ ↦ laneMask_map_ofK ..
  rw [hlanes]
  refine maskMessages_eq (by decide) γ sigma (fun i hi ↦ ?_) _ fun i ↦ ?_
  · rw [hsig, ← List.map_nil (f := ofK), List.getD_map, getD_ofFn_ofFn, dite_eq_left (by omega)]
    simp
  rw [hsig, ← List.map_nil (f := ofK), List.getD_map, getD_ofFn_ofFn]
  split_ifs with h
  · have hsplit : List.ofFn (σ ⟨i, h⟩) =
        List.ofFn (fun b : Fin 3 ↦ σ ⟨i, h⟩ ⟨b, by omega⟩) ++
          List.ofFn (fun b : Fin 3 ↦ σ ⟨i, h⟩ ⟨3 + b, by omega⟩) := by
      simp only [List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append]
      rfl
    rw [hsplit, maskPair_six]
    rfl
  · exact maskPair_nil 6

end

end LeanPcs
