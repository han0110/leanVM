/-
  LeanPcs.Model.Glued

  The running weight of the glued claims of the leanPCS verifier, as leanVM's `runW`.
-/

module

public import Spec.Schemes.LeanPcsVerifier
import LeanVM.ToMathlib.List
public import Common.FieldLaws
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# The running weight of the glued claims

The verifier keeps the weight on the main cells as glued claims (`WhirState.glued`) and evaluates
them once, at the terminal point `alphas ++ tail` (`baseCase`). `runW s x` is this value at the
point `s.alphas ++ x` of the variables that remain, as leanVM's `runW`
(`LeanVM.Protocol.Whir.Complete.runW`) with no base weight: leanPCS glues the three input claims.

* `runW_eq`: the running weight is the sum of each scalar times its weight.
* `runW_append`: fold challenges appended to the state bind the first remaining variables.
* `runW_fold`: the rounds of a level append their `α` and multiply each scalar by `ε`.
* `runW_glue`: glued claims at the current fold add their weights.
* `terminal_weight`: the terminal evaluation of `baseCase` is the running weight at the tail.
-/

namespace LeanPcs.Model

@[expose] public section

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier

/-- **The running weight** of the state `s` at the point `x` of the remaining variables: each glued
claim's scalar times its weight at the point `s.alphas ++ x` from its fold start on. -/
def runW (s : WhirState) (x : List E) : E :=
  s.glued.foldl (fun weight glued ↦
    weight + glued.scalar * glued.weightAt ((s.alphas ++ x).drop glued.foldStart)) 0

/-- The running weight is the sum of each scalar times its weight. -/
theorem runW_eq (s : WhirState) (x : List E) :
    runW s x = (s.glued.map fun glued ↦
      glued.scalar * glued.weightAt ((s.alphas ++ x).drop glued.foldStart)).sum := by
  rw [runW, List.foldl_add_eq_add_sum_map, zero_add]

/-- **Fold challenges bind the first remaining variables**: the state with `αs` appended to its
challenges has at `x` the running weight of the state at `αs ++ x`. -/
private theorem runW_append (s : WhirState) (c : E) (αs x : List E) :
    runW { s with claim := c, alphas := s.alphas ++ αs } x = runW s (αs ++ x) := by
  simp only [runW, List.append_assoc]

/-- **The rounds of a level**: their `α` bind the first remaining variables, and `ε` multiplies
each scalar, so it multiplies the running weight. -/
theorem runW_fold (s : WhirState) (c ε : E) (αs : List E) (auxWeight : List E)
    (auxQueryWeight : Option (List E → List E → List E)) (x : List E) :
    runW { claim := c, alphas := s.alphas ++ αs
           glued := s.glued.map fun glued ↦ { glued with scalar := ε * glued.scalar }
           auxWeight := auxWeight, auxQueryWeight := auxQueryWeight } x =
      ε * runW s (αs ++ x) := by
  rw [runW_eq, runW_eq, List.map_map, ← List.sum_map_mul_left]
  simp only [Function.comp_def, List.append_assoc, mul_assoc]

/-- **Glued claims at the current fold add their weights**: each new claim starts at the current
fold, so it reads the point `x` of the remaining variables. -/
theorem runW_glue (s : WhirState) (c : E) (new : List GluedClaim) (auxWeight : List E)
    (auxQueryWeight : Option (List E → List E → List E))
    (hnew : ∀ glued ∈ new, glued.foldStart = s.alphas.length) (x : List E) :
    runW { s with claim := c, glued := s.glued ++ new, auxWeight := auxWeight
                  auxQueryWeight := auxQueryWeight } x =
      runW s x + (new.map fun glued ↦ glued.scalar * glued.weightAt x).sum := by
  rw [runW_eq, runW_eq]
  dsimp only
  rw [List.map_append, List.sum_append]
  refine congrArg (_ + ·) (congrArg List.sum (List.map_congr_left fun glued hglued ↦ ?_))
  rw [hnew glued hglued, List.drop_left]

/-- **The verifier's terminal weight is the running weight at the tail**: the evaluation of the
glued claims of `baseCase` at the point `s.alphas ++ tail`. -/
theorem terminal_weight (s : WhirState) (tail : List E) :
    (let point := s.alphas ++ tail
     s.glued.foldl
      (fun weight glued ↦ weight + glued.scalar * glued.weightAt (point.drop glued.foldStart)) 0) =
      runW s tail :=
  rfl

end

end LeanPcs.Model
