/-
  LeanPcs.Parameters.Layout

  The layout of a level: ZOOK's lane order `[r | s | f | v]` on the domain `K(v)`, and the message
  cells `c 2^k + u` in lane `u`.
-/

module

public import Spec.Schemes.LeanPcsVerifier
public import LeanVM.Protocol.Whir.NovelBasis
import LeanVM.Parameters.Field
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import LeanPcs.Model.Verifier

/-!
# The layout of a level

A lane is the polynomial `P(x) = Σ_c lane[c] X_(position c)(x)` of degree below `dim_i`, and its
code is `P` at the domain points `K(v)`, so the code is a Reed-Solomon code of the lane dimension
on an injective domain.

* `position_lt`, `position_injective`: the position of main cell `c` is `t + 1 + p + c`, of seed or
  mask cell `2^μ + j` is `j`, and of an aux cell is the cell, a bijection of `[0, dim_i)`.
* `seedPart_surjective`: the seed part `Σ_(c<t+1) r_c X_(position (2^μ_i + c))` of a lane takes
  every value at `s ≤ t_i + 1` distinct domain points, over `K` and over `E` ([CFW26] Lemma 3.29
  with the novel basis). The values of `Σ_(c<t) seed_c X_c` at `t` distinct points are an
  `F`-linear map of the seed. A nonzero seed gives a nonzero polynomial of degree below `t`
  (`natDegree_novel`), which has fewer than `t` roots, so the map is a bijection.
* `Level.cell_lt`: the message cell `c 2^k + u` of main cell `c` of lane `u` is in the message.
-/

namespace LeanPcs

open LeanVM.Parameters LeanVM.Protocol.Whir Polynomial

@[expose] public section

/-! ## The positions -/

/-- The position of a cell, by its block `f`, `[ r | s ]` or `v`. -/
private theorem position_cases (level : Level) (e : ℕ) :
    e < 2 ^ level.mainVars ∧ Model.position level e = level.seedMaskLen + e ∨
      2 ^ level.mainVars ≤ e ∧ e < 2 ^ level.mainVars + level.seedMaskLen ∧
        Model.position level e = e - 2 ^ level.mainVars ∨
      2 ^ level.mainVars + level.seedMaskLen ≤ e ∧ Model.position level e = e := by
  by_cases h1 : e < 2 ^ level.mainVars
  · exact .inl ⟨h1, by rw [Model.position, ite_eq_left h1]⟩
  by_cases h2 : e < 2 ^ level.mainVars + level.seedMaskLen
  · exact .inr (.inl ⟨by omega, h2, by rw [Model.position, ite_eq_right h1, ite_eq_left h2]⟩)
  · exact .inr (.inr ⟨by omega, by rw [Model.position, ite_eq_right h1, ite_eq_right h2]⟩)

/-- A cell of a lane has its position in the lane. -/
theorem position_lt (level : Level) {e : ℕ} (he : e < level.laneLen) :
    Model.position level e < level.laneLen := by
  have := position_cases level e
  simp only [Level.laneLen, Level.seedMaskAuxLen] at he this ⊢
  generalize 2 ^ level.mainVars = mainLen at *
  omega

/-- Two cells have different positions. -/
theorem position_injective (level : Level) : Function.Injective (Model.position level) := by
  intro e e' h
  have := position_cases level e
  have := position_cases level e'
  generalize 2 ^ level.mainVars = mainLen at *
  omega

/-! ## The seeds -/

section Seeds

variable {F : Type} [Field F] [Algebra K F]

/-- The values of the seed part `Σ_(c<t) seed_c X_c` at the points `x b`, `F`-linear. -/
def seedValues (t : ℕ) (x : Fin t → K) : (Fin t → F) →ₗ[F] (Fin t → F) where
  toFun seed b := ∑ c, seed c * algebraMap K F (novelAt c (x b))
  map_add' u v := by funext b; simp [add_mul, Finset.sum_add_distrib]
  map_smul' a u := by funext b; simp [Finset.mul_sum, mul_assoc]

/-- `X_j` over a field `F` over `K` has degree `j`, for `j < 2^64`. -/
theorem degree_novel_map {j : ℕ} (hj : j < 2 ^ 64) :
    ((LeanVM.Protocol.Whir.novel j).map (algebraMap K F)).degree = j := by
  rw [degree_eq_natDegree ((Polynomial.map_ne_zero_iff (algebraMap K F).injective).2
    (novel_ne_zero j)), natDegree_map_eq_of_injective (algebraMap K F).injective,
    natDegree_novel hj]

/-- **The seed map is injective** at `t ≤ 2^64` distinct points. -/
theorem seedValues_injective {t : ℕ} (ht : t ≤ 2 ^ 64) {x : Fin t → K}
    (hx : Function.Injective x) : Function.Injective (seedValues (F := F) t x) := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro seed hseed
  set P : F[X] := ∑ c, seed c • (LeanVM.Protocol.Whir.novel c).map (algebraMap K F) with hP
  have hroot : ∀ b, P.eval (algebraMap K F (x b)) = 0 := fun b ↦ by
    have hb := congrFun hseed b
    simp only [seedValues, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hb
    rw [hP, eval_finsetSum, ← hb]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [smul_eq_C_mul, eval_mul, eval_C, eval_map_algebraMap,
      aeval_algebraMap_apply_eq_algebraMap_eval, eval_novel]
  have hdeg : P ∈ degreeLT F t :=
    Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (mem_degreeLT.2 (by
      rw [degree_novel_map (by have := c.isLt; omega)]
      exact_mod_cast c.isLt))
  have hpts : Function.Injective fun b ↦ algebraMap K F (x b) :=
    (algebraMap K F).injective.comp hx
  have hP0 : P = 0 := by_contra fun hne ↦ hne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
    hpts hroot (by simpa [natDegree_lt_iff_degree_lt hne] using mem_degreeLT.1 hdeg))
  let S : Sequence F :=
    { elems' := fun j ↦
        if j < 2 ^ 64 then (LeanVM.Protocol.Whir.novel j).map (algebraMap K F) else X ^ j
      degree_eq' := fun j ↦ by
        split
        exacts [degree_novel_map ‹_›, by simp] }
  have hS : ∀ c : Fin t, S c = (LeanVM.Protocol.Whir.novel c).map (algebraMap K F) := fun c ↦
    ite_eq_left (by have := c.isLt; omega)
  have hind : LinearIndependent F fun c : Fin t ↦ S c :=
    S.linearIndependent.comp (fun c : Fin t ↦ (c : ℕ)) fun c c' h ↦ Fin.ext h
  exact funext fun c ↦ Fintype.linearIndependent_iff.1 hind seed (by simp only [hS]; exact hP0) c

/-- **The seeds hide `t` values**: at `t ≤ 2^64` distinct points of `K` the map from the seed in
`X_0, ..., X_(t-1)` to its values is a bijection. -/
theorem seedValues_bijective {t : ℕ} (ht : t ≤ 2 ^ 64) {x : Fin t → K}
    (hx : Function.Injective x) : Function.Bijective (seedValues (F := F) t x) :=
  ⟨seedValues_injective ht hx, LinearMap.injective_iff_surjective.1 (seedValues_injective ht hx)⟩

end Seeds

/-- **The seed part of a lane takes every value** at `s ≤ t + 1` distinct domain points, in any
field over `K`: the seed is zero past `X_(s-1)` and `seedValues_bijective` gives the rest. -/
theorem seedPart_surjective (level : Level) (F : Type) [Field F] [Algebra K F] {s : ℕ}
    (x : Fin s → ℕ) (h64 : level.logDomain < 64) (hD : level.laneLen < 2 ^ level.logDomain)
    (hs : s ≤ level.seedLen) (hx : ∀ q, x q < 2 ^ level.logDomain) (hinj : Function.Injective x) :
    Function.Surjective fun seed : Fin level.seedLen → F ↦ fun q ↦ ∑ c, seed c *
      algebraMap K F
        (novelAt (Model.position level (2 ^ level.mainVars + c)) (K.ofBits (x q))) := by
  have hle : 2 ^ level.logDomain ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) h64.le
  have hseeds : level.seedLen ≤ level.laneLen := by
    unfold Level.laneLen Level.seedMaskAuxLen Level.seedMaskLen
    have := Nat.two_pow_pos level.mainVars
    omega
  have hpos : ∀ c : Fin level.seedLen,
      Model.position level (2 ^ level.mainVars + c) = c := fun c ↦ by
    have := c.isLt
    rw [Model.position, ite_eq_right (by omega),
      ite_eq_left (by simp only [Level.seedMaskLen]; omega), Nat.add_sub_cancel_left]
  simp only [hpos]
  intro v
  obtain ⟨seed, hseed⟩ := (seedValues_bijective (F := F) (show s ≤ 2 ^ 64 by omega)
    (x := fun q ↦ K.ofBits (x q)) fun q q' h ↦ hinj (K.ofBits_injOn
      (show x q < 2 ^ 64 by have := hx q; omega) (show x q' < 2 ^ 64 by have := hx q'; omega)
      h)).2 v
  refine ⟨fun c ↦ if h : c.val < s then seed ⟨c, h⟩ else 0, funext fun b ↦ ?_⟩
  rw [← hseed]
  change ∑ c : Fin level.seedLen, _ = ∑ c : Fin s, _
  rw [Fin.sum_univ_eq_sum_range (fun c ↦ (if h : c < s then seed ⟨c, h⟩ else 0) *
      algebraMap K F (novelAt c (K.ofBits (x b)))), ← Finset.sum_range_add_sum_Ico _ hs,
    Finset.sum_eq_zero (s := Finset.Ico s level.seedLen) fun c hc ↦ by
      simp [(Finset.mem_Ico.1 hc).1.not_gt], add_zero,
    ← Fin.sum_univ_eq_sum_range (fun c ↦ (if h : c < s then seed ⟨c, h⟩ else 0) *
      algebraMap K F (novelAt c (K.ofBits (x b))))]
  simp

/-! ## The message cells -/

/-- Main cell `c` of lane `u` holds a message cell. -/
theorem Level.cell_lt (level : Level) {u c : ℕ} (hu : u < 2 ^ level.fold)
    (hc : c < 2 ^ level.mainVars) : level.messageIndex u c < 2 ^ (level.fold + level.mainVars) := by
  rw [Level.messageIndex, pow_add]
  nlinarith

end

end LeanPcs
