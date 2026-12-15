/-
  LeanPcs.Zk.Hvzk.Codes

  The codes of the lanes of a level: an entry of `Model.Prover.encode` is the value of its lane at
  the domain point of the leaf, and the leaves of a level hold these values.
-/

module

public import LeanPcs.Zk.Hvzk.Seeds
public import LeanPcs.Sound.Spec
public import Spec.Schemes.LeanPcsProver
public import LeanPcs.Model.Prover
import LeanVM.Protocol.Whir.Complete.Tables

/-!
# The codes of the lanes

`Model.Prover.encode` evaluates the lane polynomial `P(x) = Σ_c lane[c] X_(position c)(x)` at the
domain point `x_v` of each leaf `v`, with `X_j` from the subspace polynomials (`whatAt`). For `j`
below the domain this is the novel basis polynomial `X_j(x_v)` (`ofK_novel_eq`), so entry `v` of the
code is the value of the lane at `v` (`encode_getD`).

* `ofK_laneValue`: the value of a lane of `K` is the value of the lane in `E`.
* `extRow_levelWord`: the leaf of a later level read as elements of `E` (`extRow`) is the value of
  each code at the leaf.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanPcs LeanPcs.Prover
  Finset
open LeanVM.Protocol.Whir.Complete (sumE_eq)

@[expose] public section

/-- **The verifier's `X_j(x)`** from `What_b(x)` is `X_j(x)` of the novel basis, for `j` below
twice the domain. -/
theorem ofK_novel_eq {m j : ℕ} (hj : j < 2 ^ (m + 1)) (h64 : j < 2 ^ 64) (x : K) :
    ofK (LeanPcs.Model.novel j (subspaceAt m x)) = algebraMap K E (novelAt j x) := by
  rw [Sound.ofK_novel_subspaceAt hj h64, novelE, show ofK x = algebraMap K E x from rfl,
    Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
    eval_novel]

/-- A sum over the cells of a list and their indices. -/
private theorem sum_zipIdx (f : E → ℕ → E) : ∀ (l : List E) (k : ℕ),
    ((l.zipIdx k).map fun p ↦ f p.1 p.2).sum = ∑ c ∈ range l.length, f (l.getD c 0) (k + c)
  | [], _ => by simp
  | a :: l, k => by
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, sum_zipIdx f l (k + 1),
      List.length_cons, sum_range_succ', add_comm]
    simp [Nat.add_assoc, Nat.add_comm 1]

variable {level : Level}

/-- **Entry `v` of the code of a lane** is the value of the lane at `v`, for a lane of at most
`dim_i` cells and a domain of at least `dim_i` leaves in `K`. -/
theorem encode_getD (hm : level.logDomain < 64)
    (hdim : level.laneLen ≤ 2 ^ level.logDomain) {lane : List E}
    (hlane : lane.length ≤ level.laneLen) {v : ℕ} (hv : v < 2 ^ level.logDomain) :
    (Model.Prover.encode level lane).getD v 0 = laneValue level lane v := by
  rw [Model.Prover.encode, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hv,
    Option.getD_some, Model.lanePoly, sumE_eq]
  have h := sum_zipIdx (fun cell c ↦ cell * ofK (LeanPcs.Model.novel (Model.position level c)
    (Model.whatAt level v))) lane 0
  simp only [zero_add] at h
  rw [show (lane.zipIdx.map fun (cell, c) ↦ cell * ofK (LeanPcs.Model.novel (Model.position level c)
      (Model.whatAt level v))) = (lane.zipIdx 0).map fun p ↦ p.1 * ofK (LeanPcs.Model.novel
      (Model.position level p.2) (Model.whatAt level v)) from rfl, h, laneValue]
  refine sum_congr rfl fun c hc ↦ ?_
  have hpos := LeanPcs.position_lt level ((mem_range.1 hc).trans_le hlane)
  have hlt : Model.position level c < 2 ^ level.logDomain := hpos.trans_le hdim
  rw [Model.whatAt, ofK_novel_eq (hlt.trans (Nat.pow_lt_pow_right (by norm_num) (by omega)))
    (hlt.trans (Nat.pow_lt_pow_right (by norm_num) hm))]

/-- **The value of a lane of `K`** in `E` is the value of the lane mapped to `E`. -/
theorem ofK_laneValue (lane : List K) (v : ℕ) :
    ofK (laneValue level lane v) = laneValue level (lane.map ofK) v := by
  simp only [laneValue, List.length_map]
  rw [← algebraMap_apply_eq_ofK, map_sum]
  refine sum_congr rfl fun e he ↦ ?_
  rw [map_mul, Algebra.algebraMap_self, RingHom.id_apply, algebraMap_apply_eq_ofK,
    algebraMap_apply_eq_ofK, ← List.getD_map (f := ofK) lane]
  rw [show (0 : E) = ofK 0 from ofKHom.map_zero.symm]

/-- **The leaf of a later level read as elements**: `extRow` of `levelWord codes v` is entry `v`
of each code. -/
theorem extRow_levelWord (codes : List (Array E)) (v : ℕ) :
    extRow (Model.Prover.levelWord codes v) = codes.map (·.getD v 0) := by
  induction codes with
  | nil => rfl
  | cons code codes ih =>
    simp only [Model.Prover.levelWord, List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
    rw [extRow, ih, List.map_cons]

end

end LeanPcs.Zk
