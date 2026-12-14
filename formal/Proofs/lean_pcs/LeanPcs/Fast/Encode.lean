import LeanPcs.Fast.Verifier
import Spec.Schemes.LeanPcsProver
import LeanVM.Prover.Ntt
import LeanVM.ToMathlib.Array
import LeanVM.Protocol.Whir.Complete.Levels

/-!
# The code of a lane by the additive NTT

The specification encodes a lane by its formula, its polynomial with the coefficients
`toCoefficientOrder level lane` in the novel basis at each domain point (`LeanPcs.Prover.encode`),
which costs a product for each coefficient and each point. `encode.fast` runs leanVM's additive NTT
(`LeanVM.Prover.ntt`) on each limb of these coefficients, on the `2^(d + ν)` points `K(x)`.
Outside the shapes where this holds it is the formula.

`encode.fast_eq` proves the two equal and is `@[csimp]`: code compiled where it is visible
encodes by the NTT. The proof rests on leanVM's `ntt_getD` (the NTT is the encoder in the novel
basis) and on `novelEval_subspaceAt` (the verifier's `novelEval` is the sum in the novel basis).
-/

namespace LeanPcs.Prover

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Complete
open LeanVM.Prover LeanVM.Prover.Enc Finset

/-- **The code of a lane by the NTT**: the NTT of each limb of the coefficients, read at `x`. -/
def encode.fast (level : Level) (lane : List E) : Array E :=
  let κ := level.logLaneLen
  let m := level.logDomain
  let coefficients := toCoefficientOrder level lane
  if coefficients.length ≤ 2 ^ κ ∧ κ ≤ m ∧ m < 63 then
    let R := m - κ
    let cells := coefficients.toArray
    let code := fun l : Fin 3 ↦ ntt (nttTwiddles (κ + R) κ) κ R
      (Array.ofFn (n := 2 ^ κ) fun j ↦ (cells.getD j.val 0).limb l)
    let c0 := code 0
    let c1 := code 1
    let c2 := code 2
    Array.ofFn (n := 2 ^ m) fun x ↦ E.ofLimbs (c0.getD x 0) (c1.getD x 0) (c2.getD x 0)
  else Array.ofFn (n := 2 ^ m) fun x ↦ novelEval coefficients (subspaceAtLeaf level x)

/-- An element of `E` from the NTTs of the limbs of the coefficients `a`, at the position `p`, is
the encoder at `K(p)`. -/
private theorem ofLimbs_ntt {κ R p : Nat} (hκ : κ ≤ 64) (hp : p < 2 ^ (κ + R)) (a : Nat → E) :
    E.ofLimbs
      ((ntt (nttTwiddles (κ + R) κ) κ R
        (Array.ofFn (n := 2 ^ κ) fun j ↦ (a j.val).limb 0)).getD p 0)
      ((ntt (nttTwiddles (κ + R) κ) κ R
        (Array.ofFn (n := 2 ^ κ) fun j ↦ (a j.val).limb 1)).getD p 0)
      ((ntt (nttTwiddles (κ + R) κ) κ R
        (Array.ofFn (n := 2 ^ κ) fun j ↦ (a j.val).limb 2)).getD p 0)
      = ∑ j ∈ range (2 ^ κ), a j * ofK (novelAt j (K.ofBits p)) := by
  have hlimb : ∀ l : Fin 3,
      (ntt (nttTwiddles (κ + R) κ) κ R (Array.ofFn (n := 2 ^ κ) fun j ↦ (a j.val).limb l)).getD p 0
        = (∑ j ∈ range (2 ^ κ), a j * ofK (novelAt j (K.ofBits p))).limb l := by
    intro l
    rw [ntt_getD hκ _ hp, encKAt, sum_cube_K, limb_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [bitsToNat_testBit (mem_range.mp hj), Array.getD_ofFn _ (mem_range.mp hj), mul_comm (a j),
      limb_ofK_mul, mul_comm]
  rw [hlimb 0, hlimb 1, hlimb 2, LeanVM.Parameters.ofLimbs_limb]

/-- **The NTT form is the formula**: the code of a lane by the NTT is `encode`. -/
@[csimp] theorem encode.fast_eq : @encode = @encode.fast := by
  funext level lane
  simp only [encode.fast]
  split_ifs with h
  swap
  · rfl
  obtain ⟨hlen, hκm, hm⟩ := h
  have hκ : level.logLaneLen ≤ 64 := by omega
  rw [encode]
  refine Array.ext (by simp) fun x hx _ ↦ ?_
  simp only [Array.size_ofFn] at hx
  rw [Array.getElem_ofFn, Array.getElem_ofFn, subspaceAtLeaf, novelEval_subspaceAt (by omega) _
    (hlen.trans (Nat.pow_le_pow_right (by decide) (by omega)))]
  have hsum : ∑ c ∈ range (toCoefficientOrder level lane).length,
      (toCoefficientOrder level lane).getD c 0 * ofK (novelAt c (K.ofBits x)) =
      ∑ j ∈ range (2 ^ level.logLaneLen), (toCoefficientOrder level lane).toArray.getD j 0 *
        ofK (novelAt j (K.ofBits x)) := by
    rw [sum_subset (range_subset_range.mpr hlen) fun c _ hc ↦ by
      rw [mem_range, not_lt] at hc; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hc]
      simp]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]
  rw [hsum]
  have := ofLimbs_ntt (R := level.logDomain - level.logLaneLen) (p := x) hκ
    (by rw [Nat.add_sub_cancel' hκm]; omega)
    fun j ↦ (toCoefficientOrder level lane).toArray.getD j 0
  simpa using this.symm

end LeanPcs.Prover
