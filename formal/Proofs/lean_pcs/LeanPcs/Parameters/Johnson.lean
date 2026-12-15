/-
  LeanPcs.Parameters.Johnson

  ArkLib's Johnson parameters of a level at the slack of a multiplicity, as natural numbers.
-/

module

public import ArkLib.Data.CodingTheory.HiddenDerivative.Parameters.Johnson.FiniteBounds
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The Johnson parameters of a level

A level is a Reed-Solomon code of length `N` whose messages have degree at most `D`. Its slack is
ArkLib's `η = √(D/N) / (2m)` at a multiplicity `m ≥ 3` (`eta`), so ArkLib's multiplicity
`johnsonM` is `m` (`johnsonM_eta`). With `s = (2m + 1)² N` (`square`), ArkLib's parameters are
these natural numbers.

* The threshold is `⌈(√(D/N) + η) N⌉₊ = ⌊√((D s − 1) / (4m²))⌋ + 1` (`ceil_johnsonAgreement`).
* `μ = ⌊√((s − 1) / (4D))⌋` and `h = ⌊(s − 1) / (12D)⌋` (`johnsonMu_eta`, `johnsonH_eta`).
* The exception count at the threshold `A` is
  `⌊B⌋₊ = (2μ − 1) h + ⌊(N − D)(h + μ + 4Dμh) / (A − D)⌋ + (N − D − 1) μ`
  (`floor_johnsonExceptionCount`).
-/

namespace LeanPcs.Params

open ReedSolomon.HiddenDerivative

@[expose] public section

/-- The slack `η = √(D/N) / (2m)` of the multiplicity `m`. -/
noncomputable def eta (N D m : ℕ) : ℝ := √(johnsonRhoMinus N D) / (2 * m)

/-- `s = (2m + 1)² N`. -/
def square (N m : ℕ) : ℕ := (2 * m + 1) ^ 2 * N

/-- The threshold `⌊√((D s − 1) / (4m²))⌋ + 1`. -/
def agreement (N D m : ℕ) : ℕ := Nat.sqrt ((D * square N m - 1) / (4 * m ^ 2)) + 1

/-- `μ = ⌊√((s − 1) / (4D))⌋`. -/
def mu (N D m : ℕ) : ℕ := Nat.sqrt ((square N m - 1) / (4 * D))

/-- `h = ⌊(s − 1) / (12D)⌋`. -/
def height (N D m : ℕ) : ℕ := (square N m - 1) / (12 * D)

/-- The exception count `⌊B⌋₊` at the threshold `A`. -/
def exceptions (N D m A : ℕ) : ℕ :=
  (2 * mu N D m - 1) * height N D m +
    (N - D) * (height N D m + mu N D m + 4 * D * mu N D m * height N D m) / (A - D) +
    (N - D - 1) * mu N D m

/-! ## Rounding -/

/-- `⌈√(p/q)⌉₊ = ⌊√((p − 1)/q)⌋ + 1` for `p, q > 0`. -/
theorem ceil_sqrt_div {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ⌈√((p : ℝ) / q)⌉₊ = Nat.sqrt ((p - 1) / q) + 1 := by
  set k := Nat.sqrt ((p - 1) / q)
  have h1 : k * k * q < p :=
    ((Nat.mul_le_mul_right q (Nat.sqrt_le _)).trans (Nat.div_mul_le_self _ _)).trans_lt
      (by omega)
  have h2 : p ≤ (k + 1) * (k + 1) * q := by
    have : p - 1 < (k + 1) * (k + 1) * q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_sqrt _)
    omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _), Nat.succ_sub_one, Nat.cast_succ]
  constructor
  · rw [Real.lt_sqrt (by positivity), lt_div_iff₀ hq']
    exact_mod_cast (by nlinarith : k ^ 2 * q < p)
  · calc √((p : ℝ) / q) ≤ √(((k : ℝ) + 1) ^ 2) := by
          refine Real.sqrt_le_sqrt ((div_le_iff₀ hq').mpr ?_)
          exact_mod_cast (by nlinarith : p ≤ (k + 1) ^ 2 * q)
      _ = k + 1 := Real.sqrt_sq (by positivity)

/-- `⌈p/q⌉₊ − 1 = ⌊(p − 1)/q⌋` for `p, q > 0`. -/
theorem ceil_div_sub_one {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ⌈(p : ℝ) / q⌉₊ - 1 = (p - 1) / q := by
  set r := (p - 1) / q
  have h1 : r * q < p := (Nat.div_mul_le_self _ _).trans_lt (by omega)
  have h2 : p ≤ (r + 1) * q := by
    have : p - 1 < (r + 1) * q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self r)
    omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  suffices h : ⌈(p : ℝ) / q⌉₊ = r + 1 by rw [h, Nat.add_sub_cancel]
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _), Nat.succ_sub_one, Nat.cast_succ]
  constructor
  · rw [lt_div_iff₀ hq']
    exact_mod_cast h1
  · rw [div_le_iff₀ hq']
    exact_mod_cast h2

/-! ## ArkLib's parameters at the slack -/

variable {N D m : ℕ}

/-- The slack is positive. -/
theorem eta_pos (hD : 1 ≤ D) (hDN : D < N) (hm : 1 ≤ m) : 0 < eta N D m := by
  have := (johnsonSqrt_mem_Ioo hD hDN).1
  unfold eta
  positivity

/-- ArkLib's multiplicity at the slack of `m` is `m`. -/
theorem johnsonM_eta (hD : 1 ≤ D) (hDN : D < N) (hm : 3 ≤ m) : johnsonM N D (eta N D m) = m := by
  have hs := (johnsonSqrt_mem_Ioo hD hDN).1
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h : √(johnsonRhoMinus N D) / (2 * eta N D m) = m := by
    unfold eta
    field_simp
  rw [johnsonM, h, Nat.ceil_natCast, max_eq_left hm]

/-- `t = m + 1/2`. -/
theorem johnsonT_eta (hD : 1 ≤ D) (hDN : D < N) (hm : 3 ≤ m) :
    johnsonT N D (eta N D m) = m + 1 / 2 := by
  rw [johnsonT, johnsonM_eta hD hDN hm]

/-- `s` is positive. -/
theorem square_pos (hDN : D < N) : 0 < square N m := by
  unfold square
  have : 0 < N := by omega
  positivity

/-- `μ = ⌊√((s − 1) / (4D))⌋`. -/
theorem johnsonMu_eta (hD : 1 ≤ D) (hDN : D < N) (hm : 3 ≤ m) :
    johnsonMu N D (eta N D m) = mu N D m := by
  have hρ := johnsonRhoMinus_pos hD hDN
  have hs := (johnsonSqrt_mem_Ioo hD hDN).1
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hX : johnsonT N D (eta N D m) / √(johnsonRhoMinus N D) =
      √((square N m : ℝ) / (4 * D : ℕ)) := by
    rw [johnsonT_eta hD hDN hm]
    have h0 : (0 : ℝ) ≤ (m + 1 / 2) / √(johnsonRhoMinus N D) := by positivity
    rw [← Real.sqrt_sq h0, div_pow, Real.sq_sqrt hρ.le]
    unfold johnsonRhoMinus square
    push_cast
    field_simp
    ring_nf
  rw [johnsonMu, hX, ceil_sqrt_div (square_pos hDN) (by omega), Nat.add_sub_cancel, mu]

/-- `h = ⌊(s − 1) / (12D)⌋`. -/
theorem johnsonH_eta (hD : 1 ≤ D) (hDN : D < N) (hm : 3 ≤ m) :
    johnsonH N D (eta N D m) = height N D m := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hX : johnsonT N D (eta N D m) ^ 2 / (3 * johnsonRhoMinus N D) =
      (square N m : ℝ) / (12 * D : ℕ) := by
    rw [johnsonT_eta hD hDN hm]
    unfold johnsonRhoMinus square
    push_cast
    field_simp
    ring
  rw [johnsonH, hX, ceil_div_sub_one (square_pos hDN) (by omega), height]

/-- **The threshold** at the slack of `m`, `⌈(√(D/N) + η) N⌉₊ = ⌊√((D s − 1) / (4m²))⌋ + 1`. -/
theorem ceil_johnsonAgreement (hD : 1 ≤ D) (hDN : D < N) (hm : 3 ≤ m) :
    ⌈johnsonAgreement N D (eta N D m) * N⌉₊ = agreement N D m := by
  have hρ := johnsonRhoMinus_pos hD hDN
  have hs := (johnsonSqrt_mem_Ioo hD hDN).1
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hX : johnsonAgreement N D (eta N D m) * N = √((D * square N m : ℕ) / (4 * m ^ 2 : ℕ)) := by
    have h0 : (0 : ℝ) ≤ johnsonAgreement N D (eta N D m) * N := by
      unfold johnsonAgreement eta
      positivity
    rw [← Real.sqrt_sq h0]
    congr 1
    unfold johnsonAgreement eta
    rw [show (√(johnsonRhoMinus N D) + √(johnsonRhoMinus N D) / (2 * m)) * N =
      √(johnsonRhoMinus N D) * ((2 * m + 1) * N / (2 * m)) by field_simp, mul_pow,
      Real.sq_sqrt hρ.le]
    unfold johnsonRhoMinus square
    push_cast
    field_simp
    ring
  have hp : 0 < D * square N m := Nat.mul_pos (by omega) (square_pos hDN)
  rw [hX, ceil_sqrt_div hp (by positivity), agreement]

/-- **The exception count** at the slack of `m` and the threshold `A`. -/
theorem floor_johnsonExceptionCount (hD : 1 ≤ D) (hDN : D < N) (hm : 3 ≤ m) (A : ℕ) :
    ⌊johnsonExceptionCount N D A (eta N D m)⌋₊ = exceptions N D m A := by
  simp only [johnsonExceptionCount, johnsonTheta, johnsonMu_eta hD hDN hm,
    johnsonH_eta hD hDN hm]
  rw [exceptions]
  generalize mu N D m = μ
  generalize height N D m = h
  have e : ((2 * μ - 1 : ℕ) : ℝ) * h + ((N - D : ℕ) : ℝ) / (A - D : ℕ) * (h + μ + 4 * D * μ * h) +
      ((N - D - 1 : ℕ) : ℝ) * μ = (((N - D) * (h + μ + 4 * D * μ * h) : ℕ) : ℝ) / (A - D : ℕ) +
        (((2 * μ - 1) * h : ℕ) : ℝ) + (((N - D - 1) * μ : ℕ) : ℝ) := by
    push_cast
    ring
  rw [e, Nat.floor_add_natCast (by positivity), Nat.floor_add_natCast (by positivity),
    Nat.floor_div_eq_div]
  omega

end

end LeanPcs.Params
