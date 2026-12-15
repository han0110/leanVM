/-
  LeanPcs.Bridge.Program

  The stock program of a `PcsProgram`: full leaves and an equality check for each completed leaf.
-/

module

public import Spec.Schemes.LeanPcsVerifier

/-!
# The stock program of a `PcsProgram`

The verifier of leanPCS runs a `PcsProgram`, whose openings complete each leaf before they hash it.
The stock proof engine works on the stock `VerifierProgram`. `PcsProgram.toStock` is the stock
program that commits to the completed leaves. In an opening of `count` levels, only the openings
of the last commitment, `count - 1`, complete a leaf, by three words. That commitment declares
its leaves three words wider, all of them in the proof, and each of its openings checks that each
leaf is the completion of its row (`Completes`). Every other move is the same move.

* `toStock count roots row`: `roots` commitments so far, the newest with rows of `row` words.
* `Fits`, `RootsFit`: the openings of a program and the roots of a run have that form.
* `stockRoots`: the roots of the stock run.
-/

namespace LeanPcs.PcsProgram

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

@[expose] public section

variable {α β : Type}

/-! ## The program -/

/-- **The words that `toStock` adds to commitment `i`** of an opening of `count` levels: the
three words of `g(x)` at the last level, none at the others. -/
def levelExtra (count i : Nat) : Nat :=
  if i + 1 = count then 3 else 0

/-- Each opened leaf is the completion of its first `row` words. -/
def Completes (complete : Nat → List K → List K) (row : Nat) (positions : List Nat)
    (leaves : List (List K)) : Prop :=
  ∀ x ∈ positions.zip leaves, complete x.1 (x.2.take row) = x.2

instance (complete : Nat → List K → List K) (row : Nat) (positions : List Nat)
    (leaves : List (List K)) : Decidable (Completes complete row positions leaves) :=
  inferInstanceAs (Decidable (∀ x ∈ positions.zip leaves, _))

/-- **The stock program of a `PcsProgram`** of `count` levels, after `roots` commitments, the
newest with rows of `row` words. Commitment `i` of `width` words declares `width + levelExtra count
i` words, the whole leaf in the proof. An opening of the last commitment returns the full leaves
and requires that each is the completion of its row. -/
def toStock (count : Nat) : Nat → Nat → PcsProgram α → VerifierProgram α
  | _, _, .ret a => .ret a
  | _, _, .fail => .fail
  | roots, row, .read k => .read fun x ↦ toStock count roots row (k x)
  | roots, row, .sample k => .sample fun x ↦ toStock count roots row (k x)
  | roots, row, .grind bits k => .grind bits (toStock count roots row k)
  | roots, _, .commit height width row k =>
    .commit height (width + levelExtra count roots) (width + levelExtra count roots)
      (toStock count (roots + 1) row k)
  | roots, row, .query i positions complete k => .query i positions fun leaves ↦
    if i + 1 = count then
      (VerifierProgram.require (Completes complete row positions leaves)).bind fun _ ↦
        toStock count roots row (k leaves)
    else toStock count roots row (k leaves)

/-- The roots of the stock run: commitment `i` of `width` words has `width + levelExtra count i`
words, all in the proof. -/
def stockRoots (count : Nat) (roots : List (Digest256 × Nat × Nat × Nat)) :
    List (Digest256 × Nat × Nat × Nat) :=
  roots.zipIdx.map fun ((root, height, width, _), i) ↦
    (root, height, width + levelExtra count i, width + levelExtra count i)

theorem stockRoots_append (count : Nat) (roots : List (Digest256 × Nat × Nat × Nat))
    (root : Digest256) (height width row : Nat) :
    stockRoots count (roots ++ [(root, height, width, row)]) =
      stockRoots count roots ++ [(root, height, width + levelExtra count roots.length,
        width + levelExtra count roots.length)] := by
  simp [stockRoots, List.zipIdx_append]

theorem getElem?_stockRoots (count : Nat) (roots : List (Digest256 × Nat × Nat × Nat))
    (i : Nat) :
    (stockRoots count roots)[i]? =
      roots[i]?.map fun (root, height, width, _) ↦
        (root, height, width + levelExtra count i, width + levelExtra count i) := by
  simp [stockRoots, List.getElem?_zipIdx]
  cases roots[i]? <;> rfl

/-! ## The programs that fit -/

/-- A completion that appends three words to each leaf. -/
def AppendsThree (complete : Nat → List K → List K) : Prop :=
  ∀ q (words : List K), ∃ tail : List K, tail.length = 3 ∧ complete q words = words ++ tail

/-- **The openings of a program fit `toStock`**, after `roots` commitments: each commitment has
its row as wide as its leaf, each opening of the last commitment `count - 1` opens the newest and
appends three words, and every other opening is the identity. -/
def Fits (count : Nat) : Nat → PcsProgram α → Prop
  | _, .ret _ => True
  | _, .fail => True
  | roots, .read k => ∀ x, Fits count roots (k x)
  | roots, .sample k => ∀ x, Fits count roots (k x)
  | roots, .grind _ k => Fits count roots k
  | roots, .commit _ width row k => width = row ∧ Fits count (roots + 1) k
  | roots, .query i _ complete k =>
    (if i + 1 = count then i + 1 = roots ∧ AppendsThree complete
      else complete = fun _ leaf ↦ leaf) ∧ ∀ leaves, Fits count roots (k leaves)

/-- An opening of commitment `i` that fits adds `levelExtra count i` words to each leaf. -/
theorem length_complete {count roots i : Nat} {complete : Nat → List K → List K}
    (h : if i + 1 = count then i + 1 = roots ∧ AppendsThree complete
      else complete = fun _ leaf ↦ leaf) (q : Nat) (words : List K) :
    (complete q words).length = words.length + levelExtra count i := by
  unfold levelExtra
  by_cases hi : i + 1 = count <;> simp only [hi, ↓reduceIte] at h ⊢
  · obtain ⟨tail, htail, hc⟩ := h.2 q words
    rw [hc, List.length_append, htail]
  · simp [h]

/-- **The roots of a run fit `toStock`**: each has its row as wide as its leaf, and the newest has
rows of `row` words. -/
def RootsFit (row : Nat) (roots : List (Digest256 × Nat × Nat × Nat)) : Prop :=
  (∀ r ∈ roots, r.2.2.1 = r.2.2.2) ∧ ∀ r ∈ roots.getLast?, r.2.2.2 = row

theorem RootsFit.append {row : Nat} {roots : List (Digest256 × Nat × Nat × Nat)}
    (h : RootsFit row roots) (root : Digest256) (height width : Nat) :
    RootsFit width (roots ++ [(root, height, width, width)]) :=
  ⟨fun r hr ↦ (List.mem_append.mp hr).elim (h.1 r) fun hr ↦ by simp at hr; simp [hr],
    fun r hr ↦ by simp at hr; simp [← hr]⟩

/-- The newest root has rows of `row` words. -/
theorem RootsFit.last {row : Nat} {roots : List (Digest256 × Nat × Nat × Nat)}
    (h : RootsFit row roots) {i : Nat} {r : Digest256 × Nat × Nat × Nat}
    (hr : roots[i]? = some r) (hi : i + 1 = roots.length) : r.2.2.2 = row :=
  h.2 r (by rw [List.getLast?_eq_getElem?, ← hi, Nat.add_sub_cancel]; exact hr)

end

end LeanPcs.PcsProgram
