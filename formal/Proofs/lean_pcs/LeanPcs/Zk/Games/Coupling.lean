/-
  LeanPcs.Zk.Games.Coupling

  The two-sided coupling of the random permutation in compiled zero knowledge: a game whose tree
  calls are calls of the permutation, against the game whose tree calls are uniform edges kept
  out of the live table until their installation.
-/

module

public import Common.RandomPermutation
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad
import Common.QueryCost
import Common.Sponge

/-!
# The coupling of the permutation

The coupling step of compiled zero knowledge, generic in the protocol. A game
(`OracleComp (edgeSpec S) α`) asks four operations (`EdgeOp`): a coin, an ordinary call of the
permutation `π x` or `π⁻¹ y`, a tree call `reserve x`, and an installation `install x y`. Two
experiments answer them.

* The real game (`realGame`): a tree call is the call `π x` of the lazily sampled random
  permutation (`Common.lazyRandomPermutation`), and an installation succeeds and changes nothing.
* The ideal game (`idealGame`, with its private records): the table (`Table`) holds every
  edge with a mark, live or reserved. An ordinary call is the lazily sampled permutation on the live
  edges. A tree call answers a uniform state and records the edge as reserved. An installation
  makes a reserved edge live, or answers `false` and changes nothing when another live edge has its
  input or its output.

The game's result has any type `α`, and the game stops when it chooses. The coupling
(`prEvent_realGame_idealGame_le`) bounds the difference of the probabilities of each event `p` of
the result by `hitProb g + B² / |S|`, for a game of at most `B` calls and tree calls. `hitProb g` is
the probability of a hit in the ideal game (the flag of `idealFlagImpl`, set by `hitTest`): an
ordinary call that the edges of the table, live and reserved, answer otherwise than the live edges
do, in either direction, or a tree call at an input of the table. A reserved edge that answers where
no live edge does gives such a call, and so does a newer reserved edge in front of a live edge. The
hit holds the causes of a difference that depend on the protocol (two tree inputs, an ordinary
input at a hidden tree input, an ordinary output at a hidden tree output), and a bound on it by
event class gives the coupling at that bound. `B² / |S|` holds the causes that do not depend on the
protocol (two tree outputs, a fresh proposal at a used endpoint).

The proof couples the two games call by call, with one table and two flags. A fresh draw is a
uniform proposal, kept unless it is a used endpoint, and then replaced by a uniform unused state
(`fallback`, `uniformSample_bind_fallback`). Each side, seen alone, is its game: the proposals, the
replaced proposals and the collision tests change nothing it shows. Until a flag is set, the real
table is the table of all edges, live and reserved, and the two sides answer alike. VCVio's
identical-until-bad lemma (`measureETVDist_simulateQ_run'_le_prEvent_bad`) gives the bound. A flag
is set by a hit, by a proposal at a used endpoint, or by a blocked installation, which needs one of
the two first.

In the real game a computation whose result is dropped leaves the law (`realGame_bind_discard`).
Two steps of the lazily sampled permutation commute in law, and the game
reads its edges only through their lookups, so the order of the edges does not matter.
-/

namespace LeanPcs.RpmVcv

open OracleComp OracleSpec Common
open scoped ENNReal

@[expose] public section

variable {S : Type} {α : Type}

/-! ## The games -/

/-- **An operation of a game with delayed installations**: a coin of `n`, an ordinary call of the
permutation, a tree call at `x`, or the installation of the reserved edge `(x, y)`. -/
inductive EdgeOp (S : Type) where
  /-- A coin of `n`, answered in `Fin (n + 1)`. -/
  | coin (n : ℕ)
  /-- An ordinary call `π x` or `π⁻¹ y`. -/
  | call (q : PermutationQuery S)
  /-- A tree call at `x`, answered by a state. -/
  | reserve (x : S)
  /-- The installation of the edge `(x, y)`, answered by its success. -/
  | install (x y : S)

/-- The answers to an operation. -/
@[reducible] def EdgeOp.Answer : EdgeOp S → Type
  | .coin n => Fin (n + 1)
  | .call _ => S
  | .reserve _ => S
  | .install _ _ => Bool

/-- The oracles of a game with delayed installations. -/
abbrev edgeSpec (S : Type) : OracleSpec (EdgeOp S) := EdgeOp.Answer

/-- **The cost of an operation**: a call or a tree call costs one, a coin or an installation
nothing. -/
def EdgeOp.cost : EdgeOp S → ℕ
  | .call _ | .reserve _ => 1
  | .coin _ | .install _ _ => 0

variable [DecidableEq S] [Fintype S] [SampleableType S]

/-- **The real game's oracles**: a call and a tree call are calls of the lazily sampled random
permutation, and an installation succeeds and changes nothing. -/
noncomputable def realImpl : QueryImpl (edgeSpec S) (StateT (PermutationEdges S) ProbComp)
  | .coin n => liftM ($[0..n])
  | .call q => lazyRandomPermutation q
  | .reserve x => lazyRandomPermutation (.forward x)
  | .install _ _ => pure true

/-! ## The fallback law -/

/-- **A fresh draw from a proposal `y`**: `y` itself outside `used`, else a uniform state outside
`used`. -/
noncomputable def fallback (used : List S) (y : S) : ProbComp S :=
  if y ∈ used then uniformAvoiding used else pure y

/-- **The fallback law**: a uniform proposal, replaced on `used` by a uniform state outside `used`,
is a uniform state outside `used`. -/
theorem uniformSample_bind_fallback (used : List S) :
    ($ᵗ S >>= fallback used) =ᵈ uniformAvoiding used := by
  classical
  by_cases h : ∃ y, y ∉ used
  · refine evalDistEq_iff_forall_prEvent_eq_output.mpr fun w ↦ ?_
    set k := (Finset.univ.filter fun y ↦ y ∈ used).card
    set m := (Finset.univ.filter fun y ↦ y ∉ used).card
    have hm : (m : ℝ≥0∞) ≠ 0 := by
      obtain ⟨y, hy⟩ := h
      exact Nat.cast_ne_zero.mpr
        (Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩))
    have hN : (Fintype.card S : ℝ≥0∞) = k + m := by
      rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not, Finset.card_univ]
    set c : ℝ≥0∞ := if w ∈ used then 0 else 1
    have hu : Pr{let z ← uniformAvoiding used}[z = w] = c / m := by
      rw [prEvent_uniformAvoiding h (· = w)]
      congr 1
      by_cases hw : w ∈ used
      · simp only [c, hw, ↓reduceIte, Nat.cast_eq_zero, Finset.card_eq_zero]
        exact Finset.filter_eq_empty_iff.mpr fun y _ hy ↦ hy.1 (hy.2 ▸ hw)
      · simp only [c, hw, ↓reduceIte, Nat.cast_eq_one, Finset.card_eq_one]
        refine ⟨w, Finset.ext fun y ↦ ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨And.right, fun hy ↦ ⟨hy ▸ hw, hy⟩⟩
    rw [prEvent_bind_eq_tsum, tsum_fintype, hu]
    have hterm : ∀ y, Pr{let z ← $ᵗ S}[z = y] * Pr{let z ← fallback used y}[z = w] =
        (Fintype.card S : ℝ≥0∞)⁻¹ * (if y ∈ used then c / m else if y = w then 1 else 0) := by
      intro y
      rw [SampleableType.prEvent_uniformSample_eq_singleton, fallback]
      by_cases hy : y ∈ used
      · simp only [hy, ↓reduceIte, hu]
      · simp only [hy, ↓reduceIte, prEvent_pure]
    have hsum : (∑ y, if y ∈ used then c / m else if y = w then (1 : ℝ≥0∞) else 0) =
        k * (c / m) + c := by
      rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq']
      by_cases hw : w ∈ used <;> simp [c, hw, k]
    simp only [hterm, ← Finset.mul_sum, hsum, hN]
    rw [show (k : ℝ≥0∞) * (c / m) + c = (k + m) * (c / m) by
      rw [add_mul, ENNReal.mul_div_cancel hm (ENNReal.natCast_ne_top m)]]
    rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp [hm]) (by simp), one_mul]
  · have hall : fallback used = fun _ ↦ uniformAvoiding used :=
      funext fun y ↦ by simp [fallback, not_not.mp (not_exists.mp h y)]
    rw [hall]
    exact EvalDistEq.bind_const _ _

/-- The fallback law, followed by a function of the drawn state. -/
private theorem uniformSample_bind_fallback_map {β : Type} (used : List S) (f : S → β) :
    ($ᵗ S >>= fun y₀ ↦ fallback used y₀ >>= fun y ↦ pure (f y)) =ᵈ f <$> uniformAvoiding used := by
  simpa only [map_bind, bind_pure_comp] using (uniformSample_bind_fallback used).map f

/-- **The table of the ideal game**: its edges `(x, y)`, newest first, each live (`true`) or
reserved (`false`). -/
abbrev Table (S : Type) := List ((S × S) × Bool)

/-- All edges of a table, live and reserved. -/
def Table.all (t : Table S) : PermutationEdges S := t.map Prod.fst

/-- The live edges of a table. -/
def Table.live (t : Table S) : PermutationEdges S := (t.filter (·.2)).map Prod.fst

/-- **The installation of `(x, y)` is blocked**: the edge is in the table and another live edge
has the input `x` or the output `y`. -/
def Table.blocked (t : Table S) (x y : S) : Bool :=
  decide ((x, y) ∈ t.all) && t.live.any fun e ↦ decide (e ≠ (x, y) ∧ (e.1 = x ∨ e.2 = y))

/-- The table with every entry of the edge `(x, y)` live. -/
def Table.install (t : Table S) (x y : S) : Table S :=
  t.map fun e ↦ if e.1 = (x, y) then (e.1, true) else e

/-- **The ideal game's oracles**: a call is the lazily sampled permutation on the live edges, the
edge it adds live; a tree call is a uniform state, its edge reserved; an installation makes the
edge live, or answers `false` and changes nothing when it is blocked. -/
noncomputable def idealImpl : QueryImpl (edgeSpec S) (StateT (Table S) ProbComp)
  | .coin n => liftM ($[0..n])
  | .call (.forward x) => StateT.mk fun t ↦
    match forwardLookup t.live x with
    | some y => pure (y, t)
    | none => (fun y ↦ (y, ((x, y), true) :: t)) <$> uniformAvoiding (t.live.map Prod.snd)
  | .call (.inverse y) => StateT.mk fun t ↦
    match inverseLookup t.live y with
    | some x => pure (x, t)
    | none => (fun x ↦ (x, ((x, y), true) :: t)) <$> uniformAvoiding (t.live.map Prod.fst)
  | .reserve x => StateT.mk fun t ↦ (fun y ↦ (y, ((x, y), false) :: t)) <$> ($ᵗ S)
  | .install x y => StateT.mk fun t ↦
    if t.blocked x y then pure (false, t) else pure (true, t.install x y)

/-- **A hit**: the edges of the table, live and reserved, answer the call otherwise than the live
edges do, or a tree call is at an input of the table. -/
def hitTest (t : Table S) : EdgeOp S → Bool
  | .call (.forward x) => decide (forwardLookup t.all x ≠ forwardLookup t.live x)
  | .call (.inverse y) => decide (inverseLookup t.all y ≠ inverseLookup t.live y)
  | .reserve x => (forwardLookup t.all x).isSome
  | .coin _ | .install _ _ => false

/-- **The ideal game with a flag** that records whether a hit (`hitTest`) has happened. -/
noncomputable def idealFlagImpl : QueryImpl (edgeSpec S) (StateT (Table S × Bool) ProbComp) :=
  fun op ↦ StateT.mk fun s ↦ (fun z ↦ (z.1, z.2, s.2 || hitTest s.1 op)) <$> (idealImpl op).run s.1

/-- The real game, from no edge. -/
noncomputable def realGame (g : OracleComp (edgeSpec S) α) : ProbComp α :=
  (simulateQ realImpl g).run' []

/-- The ideal game, from the empty table. -/
noncomputable def idealGame (g : OracleComp (edgeSpec S) α) : ProbComp α :=
  (simulateQ idealImpl g).run' []

/-- **The probability of a hit** in the ideal game. -/
noncomputable def hitProb (g : OracleComp (edgeSpec S) α) : ℝ≥0∞ :=
  Pr{let z ← (simulateQ idealFlagImpl g).run ([], false)}[z.2.2 = true]

/-! ## The joint game -/

omit [Fintype S] [SampleableType S] in
/-- An installation keeps all edges of a table. -/
theorem Table.all_install (t : Table S) (x y : S) : (t.install x y).all = t.all := by
  simp only [Table.all, Table.install, List.map_map]
  exact List.map_congr_left fun e _ ↦ by by_cases h : e.1 = (x, y) <;> simp [h]

omit [DecidableEq S] [Fintype S] [SampleableType S] in
/-- The edges of `p :: t` are the edge of `p` and the edges of `t`. -/
theorem Table.all_cons (p : (S × S) × Bool) (t : Table S) : Table.all (p :: t) = p.1 :: t.all :=
  rfl

omit [DecidableEq S] [Fintype S] [SampleableType S] in
/-- A live entry adds its edge to the live edges. -/
theorem Table.live_cons_true (e : S × S) (t : Table S) :
    Table.live ((e, true) :: t) = e :: t.live := by
  simp [Table.live]

omit [DecidableEq S] [Fintype S] [SampleableType S] in
/-- A reserved entry leaves the live edges. -/
theorem Table.live_cons_false (e : S × S) (t : Table S) :
    Table.live ((e, false) :: t) = t.live := by
  simp [Table.live]

omit [Fintype S] [SampleableType S] in
/-- The live edges after an installation are the live edges before it and the installed edge,
if the table holds it. -/
theorem Table.mem_live_install (t : Table S) (x y : S) (e : S × S) :
    e ∈ (t.install x y).live ↔ e ∈ t.live ∨ (e = (x, y) ∧ (x, y) ∈ t.all) := by
  induction t with
  | nil => simp [Table.live, Table.install, Table.all]
  | cons a t ih =>
    simp only [Table.live, Table.install, Table.all] at ih ⊢
    by_cases ha : a.1 = (x, y) <;> by_cases hb : a.2 = true <;>
      simp [ha, hb, ih] <;> grind

omit [Fintype S] [SampleableType S] in
private theorem Table.length_install (t : Table S) (x y : S) : (t.install x y).length = t.length :=
  List.length_map _

omit [DecidableEq S] [Fintype S] [SampleableType S] in
private theorem Table.mem_all_of_mem_live {t : Table S} {e : S × S} (h : e ∈ t.live) :
    e ∈ t.all := by
  simp only [Table.live, List.mem_map, List.mem_filter] at h
  obtain ⟨a, ⟨ha, -⟩, rfl⟩ := h
  exact List.mem_map_of_mem ha

/-- The state of the coupling: the table, a hit, and a slip (a proposal at a used endpoint, or a
blocked installation). -/
private structure Joint (S : Type) where
  table : Table S
  hit : Bool
  slip : Bool

/-- A state of the coupling is bad once a flag is set. -/
private def Joint.Bad (s : Joint S) : Prop := s.hit = true ∨ s.slip = true

/-- **An answer of the coupling** to `op` at the state `s`: the recorded answer `look`, or a fresh
draw, a uniform proposal `y₀` replaced by `fallback avoid` and recorded as the edge `edge y` with
the mark `live`. The hit flag records a hit, the slip flag a proposal at an endpoint `proj` of the
table. -/
private noncomputable def jointAnswer (s : Joint S) (op : EdgeOp S) (look : Option S)
    (avoid : List S) (proj : S × S → S) (edge : S → S × S) (live : Bool) : ProbComp (S × Joint S) :=
  let hit := s.hit || hitTest s.table op
  match look with
  | some y => pure (y, { s with hit })
  | none => do
    let y₀ ← $ᵗ S
    let y ← fallback avoid y₀
    pure (y, ⟨(edge y, live) :: s.table, hit, s.slip || decide (y₀ ∈ s.table.all.map proj)⟩)

/-- **The coupled oracles**, on the real side (`real`) or the ideal side. Both sides keep the table
of `idealImpl` and the same flags, and draw one proposal for each fresh answer. The real side
answers from all edges and replaces a proposal on the outputs (inputs) of all edges, the ideal
side answers from the live edges and replaces a proposal on theirs. -/
private noncomputable def jointImpl (real : Bool) :
    QueryImpl (edgeSpec S) (StateT (Joint S) ProbComp)
  | .coin n => liftM ($[0..n])
  | .call (.forward x) => StateT.mk fun s ↦ jointAnswer s (.call (.forward x))
    (forwardLookup (if real then s.table.all else s.table.live) x)
    ((if real then s.table.all else s.table.live).map Prod.snd) Prod.snd (x, ·) true
  | .call (.inverse y) => StateT.mk fun s ↦ jointAnswer s (.call (.inverse y))
    (inverseLookup (if real then s.table.all else s.table.live) y)
    ((if real then s.table.all else s.table.live).map Prod.fst) Prod.fst (·, y) true
  | .reserve x => StateT.mk fun s ↦ jointAnswer s (.reserve x)
    (if real then forwardLookup s.table.all x else none)
    (if real then s.table.all.map Prod.snd else []) Prod.snd (x, ·) false
  | .install x y => StateT.mk fun s ↦
    let blocked := s.table.blocked x y
    pure (real || !blocked,
      ⟨if blocked then s.table else s.table.install x y, s.hit, s.slip || blocked⟩)

/-- Each step sets the hit flag exactly at a hit and clears no slip. -/
private theorem jointImpl_flags (real : Bool) (op : EdgeOp S) (s : Joint S) :
    ∀ z ∈ support ((jointImpl real op).run s),
      z.2.hit = (s.hit || hitTest s.table op) ∧ (s.slip = true → z.2.slip = true) := by
  rcases op with n | (x | y) | x | ⟨x, y⟩ <;> cases real <;>
    simp [jointImpl, jointAnswer, hitTest] <;> (try split) <;> aesop

/-- **A fresh draw seen alone** through the table and the hit flag: a uniform state outside
`avoid`. -/
private theorem jointAnswer_map {V : Type} (v : Table S → Bool → V) (s : Joint S) (op : EdgeOp S)
    (look : Option S) (avoid : List S) (proj : S × S → S) (edge : S → S × S) (live : Bool) :
    Prod.map id (fun s : Joint S ↦ v s.table s.hit) <$>
        jointAnswer s op look avoid proj edge live =ᵈ
      match look with
      | some y => pure (y, v s.table (s.hit || hitTest s.table op))
      | none => (fun y ↦ (y, v ((edge y, live) :: s.table) (s.hit || hitTest s.table op))) <$>
        uniformAvoiding avoid := by
  cases look with
  | some y => simp [jointAnswer]
  | none =>
    simpa only [jointAnswer, map_bind, map_pure, Prod.map, id] using
      uniformSample_bind_fallback_map avoid _

/-- **The real marginal**: the real side of the coupling, seen through all edges of its table, is
the real game's step. -/
private theorem jointImpl_true_evalDistEq (op : EdgeOp S) (s : Joint S) :
    Prod.map id (fun s : Joint S ↦ s.table.all) <$> (jointImpl true op).run s =ᵈ
      (realImpl op).run s.table.all := by
  rcases op with n | (x | y) | x | ⟨x, y⟩
  · simp [jointImpl, realImpl]
  iterate 3 exact jointAnswer_map (fun t _ ↦ t.all) _ _ _ _ _ _ _
  · simp only [jointImpl, realImpl, StateT.run_mk, map_pure, Prod.map, id]
    split_ifs <;> simp [Table.all_install]

/-- **The ideal marginal**: the ideal side of the coupling, seen through its table and its hit
flag, is the step of the ideal game with a flag. Its proposals, its replaced proposals and its
slip flag do not change the law of what it shows. -/
private theorem jointImpl_false_evalDistEq (op : EdgeOp S) (s : Joint S) :
    Prod.map id (fun s : Joint S ↦ (s.table, s.hit)) <$> (jointImpl false op).run s =ᵈ
      (idealFlagImpl op).run (s.table, s.hit) := by
  rcases op with n | (x | y) | x | ⟨x, y⟩
  · simp [jointImpl, idealFlagImpl, idealImpl, hitTest]
  iterate 2
    refine (jointAnswer_map (fun t h ↦ (t, h)) _ _ _ _ _ _ _).trans ?_
    simp only [idealFlagImpl, idealImpl, StateT.run_mk, Bool.false_eq_true, ite_false]
    split <;> simp_all [Functor.map_map]
  · simp [jointImpl, jointAnswer, idealFlagImpl, idealImpl, fallback, bind_pure_comp]
  · simp only [jointImpl, idealFlagImpl, idealImpl, StateT.run_mk, hitTest]
    split_ifs <;> simp_all

/-- Continuations that are equal, or both bad on every output, give a bind the same good events. -/
private theorem prEvent_bind_and_not_congr {γ β : Type} (m : ProbComp γ) (f₁ f₂ : γ → ProbComp β)
    (bad q : β → Prop)
    (h : ∀ a, f₁ a = f₂ a ∨ ((∀ z ∈ support (f₁ a), bad z) ∧ ∀ z ∈ support (f₂ a), bad z)) :
    Pr{let z ← m >>= f₁}[q z ∧ ¬bad z] = Pr{let z ← m >>= f₂}[q z ∧ ¬bad z] := by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_congr fun a ↦ ?_
  rcases h a with h | ⟨h₁, h₂⟩
  · rw [h]
  · congr 1
    rw [prEvent_eq_zero_of_forall_mem_support (f₁ a) _ fun z hz hq ↦ hq.2 (h₁ z hz),
      prEvent_eq_zero_of_forall_mem_support (f₂ a) _ fun z hz hq ↦ hq.2 (h₂ z hz)]

/-- **Two fresh draws that replace proposals only at endpoints of the table agree until a flag is
set**: a proposal at an endpoint sets the slip flag on both sides, any other is kept on both. -/
private theorem jointAnswer_agree (s : Joint S) (op : EdgeOp S) (look : Option S)
    {avoid₁ avoid₂ : List S} (proj : S × S → S) (edge : S → S × S) (live : Bool)
    (h₁ : avoid₁ ⊆ s.table.all.map proj) (h₂ : avoid₂ ⊆ s.table.all.map proj)
    (q : S × Joint S → Prop) :
    Pr{let z ← jointAnswer s op look avoid₁ proj edge live}[q z ∧ ¬ z.2.Bad] =
      Pr{let z ← jointAnswer s op look avoid₂ proj edge live}[q z ∧ ¬ z.2.Bad] := by
  cases look with
  | some y => rfl
  | none =>
    refine prEvent_bind_and_not_congr _ _ _ _ _ fun y₀ ↦ ?_
    by_cases hy : y₀ ∈ s.table.all.map proj
    · exact Or.inr ⟨by simp [Joint.Bad, hy], by simp [Joint.Bad, hy]⟩
    · left
      simp only [fallback, show y₀ ∉ avoid₁ from (hy <| h₁ ·), show y₀ ∉ avoid₂ from (hy <| h₂ ·),
        ite_false]

/-- **The two sides agree until a flag is set**: they give every event of a good result the same
probability. -/
private theorem jointImpl_agree (op : EdgeOp S) (s : Joint S)
    (q : (edgeSpec S).Range op × Joint S → Prop) :
    Pr{let z ← (jointImpl true op).run s}[q z ∧ ¬ z.2.Bad] =
      Pr{let z ← (jointImpl false op).run s}[q z ∧ ¬ z.2.Bad] := by
  by_cases hh : hitTest s.table op = true
  · have hbad (real : Bool) : ∀ z ∈ support ((jointImpl real op).run s), z.2.Bad :=
      fun z hz ↦ Or.inl (((jointImpl_flags real op s z hz).1).trans (by rw [hh, Bool.or_true]))
    rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hq ↦ hq.2 (hbad true z hz),
      prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hq ↦ hq.2 (hbad false z hz)]
  have hlive {f : S × S → S} : s.table.live.map f ⊆ s.table.all.map f :=
    List.map_subset _ fun _ ↦ Table.mem_all_of_mem_live
  rcases op with n | (x | y) | x | ⟨x, y⟩
  · rfl
  · have hab : forwardLookup s.table.all x = forwardLookup s.table.live x := by
      simpa [hitTest] using hh
    simp only [jointImpl, StateT.run_mk, ite_true, Bool.false_eq_true, ite_false, hab]
    exact jointAnswer_agree _ _ _ _ _ _ (List.Subset.refl _) hlive q
  · have hab : inverseLookup s.table.all y = inverseLookup s.table.live y := by
      simpa [hitTest] using hh
    simp only [jointImpl, StateT.run_mk, ite_true, Bool.false_eq_true, ite_false, hab]
    exact jointAnswer_agree _ _ _ _ _ _ (List.Subset.refl _) hlive q
  · have hnone : forwardLookup s.table.all x = none := by
      simpa [hitTest] using hh
    simp only [jointImpl, StateT.run_mk, ite_true, Bool.false_eq_true, ite_false, hnone]
    exact jointAnswer_agree _ _ _ _ _ _ (List.Subset.refl _) (List.nil_subset _) q
  · simp only [jointImpl, StateT.run_mk]
    by_cases hb : s.table.blocked x y = true <;> simp [hb, Joint.Bad]

/-! ## The probability of a slip -/

/-- **The edges of a table are injective**: distinct inputs and distinct outputs. -/
def Table.Injective (t : Table S) : Prop :=
  (t.all.map Prod.fst).Nodup ∧ (t.all.map Prod.snd).Nodup

omit [Fintype S] [SampleableType S] in
/-- An installation in a table with injective edges is never blocked. -/
theorem Table.blocked_eq_false {t : Table S} (ht : t.Injective) (x y : S) :
    t.blocked x y = false := by
  simp only [Table.blocked, Bool.and_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false,
    decide_eq_true_eq, not_and, not_or]
  by_contra! h
  obtain ⟨hxy, e, he, hne, hxe⟩ := h
  refine hne ?_
  by_cases hx : e.1 = x
  · exact List.inj_on_of_nodup_map ht.1 (Table.mem_all_of_mem_live he) hxy hx
  · exact List.inj_on_of_nodup_map ht.2 (Table.mem_all_of_mem_live he) hxy (hxe hx)

/-- A uniform state is in a list with probability at most its length over `|S|`. -/
private theorem prEvent_uniformSample_mem_le (l : List S) :
    Pr{let y ← $ᵗ S}[y ∈ l] ≤ (l.length : ℝ≥0∞) / Fintype.card S := by
  rw [SampleableType.prEvent_uniformSample]
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
  calc (Finset.univ.filter (· ∈ l)).card ≤ l.toFinset.card :=
        Finset.card_le_card fun y hy ↦ by simpa using hy
    _ ≤ l.length := List.toFinset_card_le l

/-- A slip set only by a uniform proposal in `L` has probability at most `|L| / |S|`. -/
private theorem prEvent_slip_le {β : Type} (L : List S) (f : S → ProbComp β) (slip : β → Bool)
    (hf : ∀ y₀, y₀ ∉ L → ∀ z ∈ support (f y₀), slip z = false) :
    Pr{let z ← $ᵗ S >>= f}[slip z = true] ≤ (L.length : ℝ≥0∞) / Fintype.card S := by
  refine (prEvent_bind_le_prEvent_mul_of_forall_le _ _ (· ∈ L) _ (fun _ _ ↦ prEvent_le_one _)
    fun y₀ hy ↦ prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h ↦ ?_).trans ?_
  · rw [hf y₀ hy z hz] at h
    exact Bool.false_ne_true h
  · rw [mul_one]
    exact prEvent_uniformSample_mem_le L

/-- **One fresh draw of the ideal side** from a state with no slip and injective edges, when its
replacements stay within the endpoints of the table: the table grows by at most one edge, keeps
its edges injective while no flag is set if each endpoint `y` outside the table gives injective
edges, and the slip flag is set with probability at most the table's length over `|S|`. -/
private theorem jointAnswer_step (s : Joint S) (hslip : s.slip = false) (ht : s.table.Injective)
    (op : EdgeOp S) (hc : op.cost = 1) (look : Option S) {avoid : List S} (proj : S × S → S)
    (edge : S → S × S) (live : Bool) (havoid : avoid ⊆ s.table.all.map proj)
    (hnew : look = none → hitTest s.table op = false → ∀ y, y ∉ s.table.all.map proj →
      Table.Injective ((edge y, live) :: s.table)) :
    (∀ z ∈ support (jointAnswer s op look avoid proj edge live),
      z.2.table.length ≤ s.table.length + op.cost ∧
        (z.2.hit = false → z.2.slip = false → z.2.table.Injective)) ∧
    Pr{let z ← jointAnswer s op look avoid proj edge live}[z.2.slip = true] ≤
      ((op.cost * s.table.length : ℕ) : ℝ≥0∞) / Fintype.card S := by
  rw [hc, one_mul]
  cases look with
  | some y => simpa [jointAnswer, hslip] using fun _ _ ↦ ht
  | none =>
    refine ⟨fun z hz ↦ ?_, ?_⟩
    · simp only [jointAnswer, List.mem_map, Prod.exists, bind_pure_comp,
        MonadAttach.support_bind, support_uniformSample, Set.mem_univ, MonadAttach.support_map,
        Set.iUnion_true, Set.mem_iUnion, Set.mem_image, MonadAttach.mem_support] at hz
      obtain ⟨y₀, y, hy, rfl⟩ := hz
      refine ⟨by simp, fun hh hs' ↦ ?_⟩
      simp only [hslip, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hh hs'
      have hy₀ : y₀ ∉ s.table.all.map proj := by simpa using hs'
      obtain rfl : y = y₀ := by simpa [fallback, show y₀ ∉ avoid from (hy₀ <| havoid ·)] using hy
      exact hnew rfl hh.2 y hy₀
    · refine (prEvent_slip_le (s.table.all.map proj) _ (fun z : S × Joint S ↦ z.2.slip)
        fun y₀ hy₀ z hz ↦ ?_).trans (by simp [Table.all])
      simp only [List.mem_map, Prod.exists, bind_pure_comp, MonadAttach.support_map,
        Set.mem_image, MonadAttach.mem_support] at hz
      obtain ⟨y, -, rfl⟩ := hz
      simpa [hslip] using hy₀

/-- **One step of the ideal side** from a state with no flag and injective edges: the table grows
by at most the cost, keeps its edges injective while no flag is set, and the slip flag is set with
probability at most the cost times the table's length over `|S|`. -/
private theorem jointImpl_false_step (op : EdgeOp S) (s : Joint S) (hslip : s.slip = false)
    (ht : s.table.Injective) :
    (∀ z ∈ support ((jointImpl false op).run s), z.2.table.length ≤ s.table.length + op.cost ∧
      (z.2.hit = false → z.2.slip = false → z.2.table.Injective)) ∧
    Pr{let z ← (jointImpl false op).run s}[z.2.slip = true] ≤
      ((op.cost * s.table.length : ℕ) : ℝ≥0∞) / Fintype.card S := by
  have hlive {f : S × S → S} : s.table.live.map f ⊆ s.table.all.map f :=
    List.map_subset _ fun _ ↦ Table.mem_all_of_mem_live
  rcases op with n | (x | y) | x | ⟨x, y⟩ <;>
    simp only [jointImpl, StateT.run_mk, Bool.false_eq_true, ite_false]
  · refine ⟨fun z hz ↦ ?_, by simp [hslip]⟩
    simp only [liftM, monadLift, MonadLift.monadLift, StateT.run_lift, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact ⟨Nat.le_add_right _ _, fun _ _ ↦ ht⟩
  · refine jointAnswer_step s hslip ht _ rfl _ _ _ _ hlive fun hl hh y hy ↦ ?_
    have hall : forwardLookup s.table.all x = none := by simpa [hitTest, hl] using hh
    exact ⟨List.nodup_cons.2 ⟨fwdLookup_eq_none_iff.mp hall, ht.1⟩, List.nodup_cons.2 ⟨hy, ht.2⟩⟩
  · refine jointAnswer_step s hslip ht _ rfl _ _ _ _ hlive fun hl hh x hx ↦ ?_
    have hall : inverseLookup s.table.all y = none := by simpa [hitTest, hl] using hh
    exact ⟨List.nodup_cons.2 ⟨hx, ht.1⟩, List.nodup_cons.2 ⟨invLookup_eq_none_iff.mp hall, ht.2⟩⟩
  · refine jointAnswer_step s hslip ht _ rfl _ _ _ _ (List.nil_subset _) fun _ hh y hy ↦ ?_
    have hall : forwardLookup s.table.all x = none := by simpa [hitTest] using hh
    exact ⟨List.nodup_cons.2 ⟨fwdLookup_eq_none_iff.mp hall, ht.1⟩, List.nodup_cons.2 ⟨hy, ht.2⟩⟩
  · simp [Table.blocked_eq_false ht, hslip, Table.length_install, Table.Injective,
      Table.all_install, ht.1, ht.2, EdgeOp.cost]

/-- **A slip before a hit** on the ideal side has probability at most `B (ℓ + B) / |S|`, for a game
of cost at most `B` run from a table of length `ℓ` with injective edges and no flag. -/
private theorem prEvent_jointImpl_false_slip_le (g : OracleComp (edgeSpec S) α) (B : ℕ)
    (hg : QueryCostAtMost g EdgeOp.cost B) (s : Joint S)
    (hslip : s.slip = false) (ht : s.table.Injective) :
    Pr{let z ← (simulateQ (jointImpl false) g).run s}[z.2.slip = true ∧ z.2.hit = false] ≤
      ((B * (s.table.length + B) : ℕ) : ℝ≥0∞) / Fintype.card S := by
  induction g using OracleComp.inductionOn generalizing B s with
  | pure a => simp [hslip]
  | query_bind op k ih =>
    obtain ⟨hc, hk⟩ := (isQueryBound_query_bind_iff _ _ _ _ _).mp hg
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    obtain ⟨hsupp, hpr⟩ := jointImpl_false_step op s hslip ht
    set c := op.cost
    set ℓ := s.table.length
    let Good (z : (edgeSpec S).Range op × Joint S) : Prop := z.2.table.length ≤ ℓ + c ∧
      (z.2.hit = false → z.2.slip = false → z.2.table.Injective)
    have hcont : ∀ z, ¬ (z.2.slip = true ∨ ¬ Good z) →
        Pr{let y ← (simulateQ (jointImpl false) (k z.1)).run z.2}[y.2.slip = true ∧ y.2.hit = false]
          ≤ (((B - c) * (ℓ + c + (B - c)) : ℕ) : ℝ≥0∞) / Fintype.card S := by
      intro z hz
      simp only [not_or, not_not, Bool.not_eq_true] at hz
      obtain ⟨hzs, hzl, hzt⟩ := hz
      cases hzh : z.2.hit
      · refine (ih z.1 (B - c) (hk z.1) z.2 hzs (hzt hzh hzs)).trans
          (ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.mul_le_mul_left _ ?_)) _)
        omega
      · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun y hy h ↦ ?_) zero_le
        have := ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad (jointImpl false)
          (fun s ↦ s.hit = true) (fun op s h z hz ↦ by
            rw [(jointImpl_flags false op s z hz).1, h, Bool.true_or]) (k z.1) hzh y hy
        rw [this] at h
        exact absurd h.2 (by decide)
    refine (prEvent_bind_le_prEvent_add_mul_prEvent_not _ _ _ _ hcont).trans ?_
    have hbad : Pr{let z ← (jointImpl false op).run s}[z.2.slip = true ∨ ¬ Good z] ≤
        ((c * ℓ : ℕ) : ℝ≥0∞) / Fintype.card S := by
      refine (prEvent_or_le _ _ _).trans ?_
      rw [prEvent_eq_zero_of_forall_mem_support _ (fun z ↦ ¬ Good z) fun z hz h ↦ h (hsupp z hz),
        add_zero]
      exact hpr
    calc _ ≤ ((c * ℓ : ℕ) : ℝ≥0∞) / Fintype.card S +
          (((B - c) * (ℓ + c + (B - c)) : ℕ) : ℝ≥0∞) / Fintype.card S :=
        add_le_add hbad (mul_le_of_le_one_right zero_le (prEvent_le_one _))
      _ ≤ _ := by
        rw [ENNReal.div_add_div_same, ← Nat.cast_add]
        refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hc
        rw [hd, Nat.add_sub_cancel_left]
        nlinarith

/-! ## The coupling -/

/-- **The coupling of the permutation** (`realGame` to `idealGame`): for a game that makes at most
`B` calls and tree calls, each event `p` of its result, of any type `α`, has, in the real game and
in the ideal game, probabilities within the probability of a hit in the ideal game (`hitProb`) plus
`B² / |S|`. -/
theorem prEvent_realGame_idealGame_le (g : OracleComp (edgeSpec S) α) (B : ℕ)
    (hg : QueryCostAtMost g EdgeOp.cost B) (p : α → Prop) :
    Pr{let a ← realGame g}[p a] ≤
        Pr{let a ← idealGame g}[p a] + (hitProb g + ((B ^ 2 : ℕ) : ℝ≥0∞) / Fintype.card S) ∧
      Pr{let a ← idealGame g}[p a] ≤
        Pr{let a ← realGame g}[p a] + (hitProb g + ((B ^ 2 : ℕ) : ℝ≥0∞) / Fintype.card S) := by
  let s₀ : Joint S := ⟨[], false, false⟩
  have hreal : realGame g =ᵈ (simulateQ (jointImpl true) g).run' s₀ := by
    have h := (evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq (jointImpl true)
      realImpl _ jointImpl_true_evalDistEq g s₀).map Prod.fst
    simp only [Functor.map_map, Prod.map_fst, id] at h
    rw [realGame, StateT.run'_eq, StateT.run'_eq]
    exact h.symm
  have hideal : idealGame g =ᵈ (simulateQ (jointImpl false) g).run' s₀ := by
    have h := (evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq (jointImpl false)
      idealImpl (fun s : Joint S ↦ s.table) (fun op s ↦ by
        simpa [Functor.map_map, idealFlagImpl, Function.comp_def, Prod.map_def] using
          (jointImpl_false_evalDistEq op s).map (Prod.map id Prod.fst)) g s₀).map Prod.fst
    simp only [Functor.map_map, Prod.map_fst, id] at h
    rw [idealGame, StateT.run'_eq, StateT.run'_eq]
    exact h.symm
  have hhit : Pr{let z ← (simulateQ (jointImpl false) g).run s₀}[z.2.hit = true] = hitProb g := by
    have h := evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq (jointImpl false)
      idealFlagImpl _ jointImpl_false_evalDistEq g s₀
    rw [hitProb, ← h.prEvent_eq, prEvent_map]
    rfl
  have hmono (real : Bool) : ∀ (op : EdgeOp S) (s : Joint S), s.Bad →
      ∀ z ∈ support ((jointImpl real op).run s), z.2.Bad := fun op s h z hz ↦
    h.elim (fun h ↦ Or.inl ((jointImpl_flags real op s z hz).1.trans (by rw [h, Bool.true_or])))
      fun h ↦ Or.inr ((jointImpl_flags real op s z hz).2 h)
  have hbad : Pr{let z ← (simulateQ (jointImpl true) g).run s₀}[z.2.Bad] ≤
      hitProb g + ((B ^ 2 : ℕ) : ℝ≥0∞) / Fintype.card S := by
    rw [ProgramLogic.Relational.prEvent_simulateQ_run_bad_eq (jointImpl true) (jointImpl false)
      Joint.Bad (fun op s _ q ↦ jointImpl_agree op s q) _ _ g s₀]
    · refine (prEvent_mono _ _ (fun z ↦ z.2.hit = true ∨ (z.2.slip = true ∧ z.2.hit = false))
        fun z hz ↦ ?_).trans ((prEvent_or_le _ _ _).trans (add_le_add hhit.le ?_))
      · rcases hz with h | h
        · exact Or.inl h
        · cases hh : z.2.hit
          · exact Or.inr ⟨h, rfl⟩
          · exact Or.inl rfl
      · simpa [sq] using
          prEvent_jointImpl_false_slip_le g B hg s₀ rfl ⟨List.nodup_nil, List.nodup_nil⟩
    · exact hmono true
    · exact hmono false
  let : MeasurableSpace α := ⊤
  have htv := (ProgramLogic.Relational.measureETVDist_simulateQ_run'_le_prEvent_bad
    (jointImpl true) (jointImpl false) Joint.Bad (fun op s _ q ↦ jointImpl_agree op s q)
    (hmono true) (hmono false) g s₀).trans hbad
  rw [hreal.prEvent_eq, hideal.prEvent_eq]
  exact ⟨(prEvent_le_prEvent_add_measureETVDist _ _ p measurable_from_top).trans
      (add_le_add le_rfl htv),
    (prEvent_le_prEvent_add_measureETVDist _ _ p measurable_from_top).trans
      (add_le_add le_rfl ((measureETVDist_comm _ _).trans_le htv))⟩

/-! ## Two calls commute -/

/-- The number of states outside the list `l`. -/
def freeCount (l : List S) : ℕ := (Finset.univ.filter fun y ↦ y ∉ l).card

omit [SampleableType S] in
/-- Some state is outside `l` exactly when the number of states outside `l` is positive. -/
theorem freeCount_pos {l : List S} : 0 < freeCount l ↔ ∃ y, y ∉ l := by
  simp [freeCount, Finset.card_pos, Finset.filter_nonempty_iff]

omit [SampleableType S] in
/-- The states outside `a :: l` are the states outside `l` without `a`. -/
theorem freeCount_cons (a : S) (l : List S) :
    freeCount (a :: l) = freeCount l - if a ∈ l then 0 else 1 := by
  have : (Finset.univ.filter fun y ↦ y ∉ a :: l) =
      (Finset.univ.filter fun y ↦ y ∉ l).erase a := by
    ext y; by_cases h : y = a <;> simp [h]
  rw [freeCount, this, Finset.card_erase_eq_ite]
  by_cases h : a ∈ l <;> simp [h, freeCount]

/-- A draw outside `l` is each state outside `l` with probability one over their number. -/
private theorem prEvent_uniformAvoiding_eq {l : List S} (h : 0 < freeCount l) (a : S) :
    Pr{let y ← uniformAvoiding l}[y = a] = if a ∈ l then 0 else ((freeCount l : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [prEvent_uniformAvoiding (freeCount_pos.1 h)]
  by_cases ha : a ∈ l
  · rw [Finset.filter_eq_empty_iff.mpr fun y _ hy ↦ hy.1 (hy.2 ▸ ha)]
    simp [ha]
  · have : (Finset.univ.filter fun y ↦ y ∉ l ∧ y = a) = {a} := by
      ext y; constructor
      · intro hy; simp at hy; simp [hy.2]
      · intro hy; simp at hy; subst hy; simp [ha]
    simp [this, ha, freeCount]

/-- A draw outside `l` is not in `l`. -/
theorem not_mem_of_mem_support_uniformAvoiding {l : List S} (h : 0 < freeCount l)
    {y : S} (hy : y ∈ support (uniformAvoiding l)) : y ∉ l := by
  rw [uniformAvoiding, dite_eq_left (freeCount_pos.1 h)] at hy
  simp only [support_map, Set.mem_image] at hy
  obtain ⟨v, -, rfl⟩ := hy
  exact v.2

/-- A uniform state outside a list depends on the members of the list only. -/
theorem uniformAvoiding_congr {l l' : List S} (h : ∀ y, y ∈ l ↔ y ∈ l') :
    uniformAvoiding l =ᵈ uniformAvoiding l' := by
  by_cases hx : ∃ y, y ∉ l
  · have hx' : ∃ y, y ∉ l' := hx.imp fun y hy ↦ by rwa [← h]
    refine EvalDistEq.of_forall_prEvent_eq fun p ↦ ?_
    classical
    rw [prEvent_uniformAvoiding hx, prEvent_uniformAvoiding hx']
    simp only [h]
  · have hx' : ¬∃ y, y ∉ l' := fun ⟨y, hy⟩ ↦ hx ⟨y, by rwa [h]⟩
    simp only [uniformAvoiding, hx, hx', dite_false]
    exact EvalDistEq.rfl

private theorem prEvent_pair (l : List S) (a b : S) :
    Pr{let z ← uniformAvoiding l >>= fun a' ↦ uniformAvoiding (a' :: l) >>= fun b' ↦
      pure (a', b')}[z = (a, b)] =
      Pr{let y ← uniformAvoiding l}[y = a] * Pr{let y ← uniformAvoiding (a :: l)}[y = b] := by
  rw [prEvent_bind_eq_mul_of_unique _ _ a _ (by simp)]
  simp

/-- **Two fresh outputs in either order.** With at least two states outside `l`, two draws, each
outside `l` and the earlier draw, have a law that does not change when the two are swapped. -/
private theorem uniformAvoiding_pair_comm {l : List S} (h : 1 < freeCount l) :
    (uniformAvoiding l >>= fun a ↦ uniformAvoiding (a :: l) >>= fun b ↦ pure (b, a)) =ᵈ
      (uniformAvoiding l >>= fun a ↦ uniformAvoiding (a :: l) >>= fun b ↦ pure (a, b)) := by
  rw [evalDistEq_iff_forall_prEvent_eq_output]
  rintro ⟨a, b⟩
  have hs : (uniformAvoiding l >>= fun a ↦ uniformAvoiding (a :: l) >>= fun b ↦ pure (b, a)) =
      Prod.swap <$> (uniformAvoiding l >>= fun a ↦ uniformAvoiding (a :: l) >>= fun b ↦
        pure (a, b)) := by
    simp
  have hswap : ∀ z : S × S, (z.swap = (a, b)) = (z = (b, a)) := fun z ↦ by
    rcases z with ⟨u, v⟩; simp [and_comm]
  rw [hs, prEvent_map]
  simp only [hswap, prEvent_pair]
  have h1 : ∀ c, 0 < freeCount (c :: l) := fun c ↦ by rw [freeCount_cons]; split <;> omega
  simp only [prEvent_uniformAvoiding_eq (by omega : 0 < freeCount l),
    prEvent_uniformAvoiding_eq (h1 _), List.mem_cons, freeCount_cons]
  by_cases hab : a = b
  · subst hab; rfl
  by_cases ha : a ∈ l <;> by_cases hb : b ∈ l <;> simp [ha, hb, hab, Ne.symm hab, mul_comm]

/-- **A fresh output and a fresh input in either order.** For a free input `c` and a free output
`y`, with as many free inputs as free outputs, the answer of `π c` and then of `π⁻¹ y`, and the
same two answers in the other order, have the same law. They are `(y, c)` when the two calls meet
on the edge `(c, y)`. -/
private theorem uniformAvoiding_cross_comm {D R : List S} {c y : S} (hc : c ∉ D) (hy : y ∉ R)
    (hm : freeCount D = freeCount R) :
    (uniformAvoiding R >>= fun a ↦ if a = y then pure (y, c) else
      uniformAvoiding (c :: D) >>= fun b ↦ pure (a, b)) =ᵈ
    (uniformAvoiding D >>= fun b ↦ if b = c then pure (y, c) else
      uniformAvoiding (y :: R) >>= fun a ↦ pure (a, b)) := by
  rw [evalDistEq_iff_forall_prEvent_eq_output]
  rintro ⟨a, b⟩
  rw [prEvent_bind_eq_mul_of_unique _ _ a _ (fun a' _ h ↦ by split at h <;> simp_all),
    prEvent_bind_eq_mul_of_unique _ _ b _ (fun b' _ h ↦ by split at h <;> simp_all)]
  have hR : 0 < freeCount R := freeCount_pos.2 ⟨y, hy⟩
  have hD : 0 < freeCount D := hm ▸ hR
  simp only [prEvent_uniformAvoiding_eq hR, prEvent_uniformAvoiding_eq hD, hm]
  by_cases h1 : freeCount R = 1
  · have hall : ∀ (z w : S) (l : List S), w ∉ l → freeCount l = 1 → z = w ∨ z ∈ l := by
      intro z w l hw hl
      have := freeCount_cons w l
      simp only [hw, hl, ite_false] at this
      simpa [or_iff_not_imp_left] using
        not_exists.1 (mt (freeCount_pos (l := w :: l)).2 (by omega)) z
    have hRa := hall a y R hy h1
    have hDb := hall b c D hc (hm.trans h1)
    by_cases hay : a = y <;> by_cases hbc : b = c <;> simp_all [eq_comm]
  · have hcD : 0 < freeCount (c :: D) := by rw [freeCount_cons]; simp [hc]; omega
    have hyR : 0 < freeCount (y :: R) := by rw [freeCount_cons]; simp [hy]; omega
    by_cases hay : a = y <;> by_cases hbc : b = c
    · subst hay hbc; simp [hy, hc]
    all_goals simp [hay, hbc, @eq_comm _ y a, @eq_comm _ c b, prEvent_uniformAvoiding_eq hcD,
      prEvent_uniformAvoiding_eq hyR, freeCount_cons, hc, hy, hm]
    split_ifs <;> rfl

/-- **Balanced edges** have as many states outside the inputs as outside the outputs. The edges of
the real game are balanced, so a free input exists exactly when a free output does. -/
def Balanced (E : PermutationEdges S) : Prop :=
  freeCount (E.map Prod.fst) = freeCount (E.map Prod.snd)

private theorem balanced_lazyRandomPermutation (q : PermutationQuery S) {E : PermutationEdges S}
    (hE : Balanced E) : ∀ z ∈ support ((lazyRandomPermutation q).run E), Balanced z.2 := by
  intro z hz
  cases q with
  | forward x =>
    simp only [lazyRandomPermutation, StateT.run_mk] at hz
    rcases hl : forwardLookup E x with _ | y
    · rw [hl, support_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      have hx := fwdLookup_eq_none_iff.1 hl
      have hy := not_mem_of_mem_support_uniformAvoiding (hE ▸ freeCount_pos.2 ⟨x, hx⟩) hy
      simpa [Balanced, freeCount_cons, hx, hy] using congrArg (· - 1) hE
    · simp only [hl, support_pure, Set.mem_singleton_iff] at hz; exact hz ▸ hE
  | inverse y =>
    simp only [lazyRandomPermutation, StateT.run_mk] at hz
    rcases hl : inverseLookup E y with _ | x
    · rw [hl, support_map] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      have hy := invLookup_eq_none_iff.1 hl
      have hx := not_mem_of_mem_support_uniformAvoiding (hE.symm ▸ freeCount_pos.2 ⟨y, hy⟩) hx
      simpa [Balanced, freeCount_cons, hx, hy] using congrArg (· - 1) hE
    · simp only [hl, support_pure, Set.mem_singleton_iff] at hz; exact hz ▸ hE

/-- Each step of the real game keeps the edges balanced. -/
private theorem balanced_realImpl (op : EdgeOp S) {E : PermutationEdges S}
    (hE : Balanced E) : ∀ z ∈ support ((realImpl op).run E), Balanced z.2 := by
  rcases op with n | q | x | ⟨x, y⟩
  · intro z hz; simp [realImpl] at hz; obtain ⟨_, rfl⟩ := hz; exact hE
  · exact balanced_lazyRandomPermutation q hE
  · exact balanced_lazyRandomPermutation (.forward x) hE
  · intro z hz; simp [realImpl] at hz; subst hz; exact hE

/-- Two lists of edges with the same forward and inverse lookups. -/
private def SameLookup (E E' : PermutationEdges S) : Prop :=
  forwardLookup E = forwardLookup E' ∧ inverseLookup E = inverseLookup E'

omit [Fintype S] [SampleableType S] in
private theorem SameLookup.cons {E E' : PermutationEdges S} (h : SameLookup E E') (x y : S) :
    SameLookup ((x, y) :: E) ((x, y) :: E') :=
  ⟨funext fun z ↦ by simp [forwardLookup, h.1], funext fun z ↦ by simp [inverseLookup, h.2]⟩

omit [Fintype S] [SampleableType S] in
/-- Two newest edges with distinct inputs and distinct outputs can change places. -/
private theorem sameLookup_swap {x x' y y' : S} (hx : x ≠ x') (hy : y ≠ y')
    (E : PermutationEdges S) : SameLookup ((x, y) :: (x', y') :: E) ((x', y') :: (x, y) :: E) := by
  refine ⟨funext fun z ↦ ?_, funext fun z ↦ ?_⟩ <;> simp only [forwardLookup, inverseLookup] <;>
    split_ifs <;> simp_all

private theorem lazyRandomPermutation_congr (q : PermutationQuery S) {E E' : PermutationEdges S}
    (h : SameLookup E E') {γ : Type} (F : S → PermutationEdges S → ProbComp γ)
    (hF : ∀ a {E₁ E₂ : PermutationEdges S}, SameLookup E₁ E₂ → F a E₁ =ᵈ F a E₂) :
    ((lazyRandomPermutation q).run E >>= fun z ↦ F z.1 z.2) =ᵈ
      ((lazyRandomPermutation q).run E' >>= fun z ↦ F z.1 z.2) := by
  have hmem : ∀ (look : PermutationEdges S → S → Option S) (proj : S × S → S),
      (∀ E z, look E z = none ↔ z ∉ E.map proj) → look E = look E' →
      ∀ z, z ∈ E.map proj ↔ z ∈ E'.map proj := fun look proj hl he z ↦ by
    rw [← not_iff_not, ← hl, ← hl, he]
  cases q with
  | forward x =>
    simp only [lazyRandomPermutation, StateT.run_mk, ← h.1]
    rcases forwardLookup E x with _ | y
    · simp only [bind_map_left]
      exact ((uniformAvoiding_congr (hmem _ _ (fun _ _ ↦ invLookup_eq_none_iff) h.2)).bind_left
        _).trans (EvalDistEq.bind_right _ fun y ↦ hF y (h.cons x y))
    · simpa using hF y h
  | inverse y =>
    simp only [lazyRandomPermutation, StateT.run_mk, ← h.2]
    rcases inverseLookup E y with _ | x
    · simp only [bind_map_left]
      exact ((uniformAvoiding_congr (hmem _ _ (fun _ _ ↦ fwdLookup_eq_none_iff) h.1)).bind_left
        _).trans (EvalDistEq.bind_right _ fun x ↦ hF x (h.cons x y))
    · simpa using hF x h

/-- **The real game reads its edges only through their lookups.** -/
private theorem run'_congr (g : OracleComp (edgeSpec S) α) {E E' : PermutationEdges S}
    (h : SameLookup E E') :
    (simulateQ realImpl g).run' E =ᵈ (simulateQ realImpl g).run' E' := by
  induction g using OracleComp.inductionOn generalizing E E' with
  | pure a => simp
  | query_bind op k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run'_eq, StateT.run_bind, map_bind] at ih ⊢
    rcases op with n | q | x | ⟨x, y⟩
    · simpa [realImpl] using EvalDistEq.bind_right _ fun a ↦ ih a h
    · exact lazyRandomPermutation_congr q h _ fun a _ _ h ↦ ih a h
    · exact lazyRandomPermutation_congr (.forward x) h _ fun a _ _ h ↦ ih a h
    · simpa [realImpl] using ih true h

/-- **Two calls of the lazily sampled permutation commute** on balanced edges, for a continuation
that reads the edges only through their lookups. Two fresh forward calls give two distinct fresh
outputs in either order (`uniformAvoiding_pair_comm`). A fresh forward and a fresh inverse call
meet on one edge with the same probability in either order, and else give a fresh output and a
fresh input (`uniformAvoiding_cross_comm`). -/
private theorem lazyRandomPermutation_forward_comm (c : S) (q : PermutationQuery S)
    {E : PermutationEdges S} (hE : Balanced E) {γ : Type}
    (f : S → S → PermutationEdges S → ProbComp γ)
    (hf : ∀ a b {E₁ E₂ : PermutationEdges S}, SameLookup E₁ E₂ → f a b E₁ =ᵈ f a b E₂) :
    ((lazyRandomPermutation (.forward c)).run E >>= fun v ↦
        (lazyRandomPermutation q).run v.2 >>= fun w ↦ f v.1 w.1 w.2) =ᵈ
      ((lazyRandomPermutation q).run E >>= fun w ↦
        (lazyRandomPermutation (.forward c)).run w.2 >>= fun v ↦ f v.1 w.1 v.2) := by
  cases q with
  | forward x =>
    by_cases hcx : c = x
    · subst hcx
      rcases hl : forwardLookup E c with _ | y <;>
        simp [lazyRandomPermutation, hl, forwardLookup]
    rcases hc : forwardLookup E c with _ | y₀ <;> rcases hx : forwardLookup E x with _ | y₁ <;>
      simp [lazyRandomPermutation, hc, hx, forwardLookup, hcx, Ne.symm hcx]
    have hcD : 0 < freeCount (c :: E.map Prod.fst) :=
      freeCount_pos.2 ⟨x, by simpa [Ne.symm hcx] using fwdLookup_eq_none_iff.1 hx⟩
    have hR : 1 < freeCount (E.map Prod.snd) := by
      simp only [freeCount_cons, fwdLookup_eq_none_iff.1 hc, ite_false] at hcD
      rw [← hE]; omega
    have key := (uniformAvoiding_pair_comm hR).bind_left
      fun p ↦ f p.1 p.2 ((c, p.1) :: (x, p.2) :: E)
    simp only [bind_assoc, pure_bind] at key
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun a ↦
      EvalDistEq.bind_congr_of_support _ fun b hb ↦ hf a b (sameLookup_swap (Ne.symm hcx) ?_ E))
      key.symm
    have hb := not_mem_of_mem_support_uniformAvoiding
      (by rw [freeCount_cons]; split <;> omega) hb
    exact fun h ↦ hb (h ▸ List.mem_cons_self)
  | inverse y =>
    rcases hc : forwardLookup E c with _ | y₀ <;> rcases hy : inverseLookup E y with _ | x₀ <;>
      simp [lazyRandomPermutation, hc, hy, forwardLookup, inverseLookup]
    · have hD := fwdLookup_eq_none_iff.1 hc
      have hR := invLookup_eq_none_iff.1 hy
      let G : S × S → ProbComp γ := fun p ↦
        if p.2 = c then f y c ((c, y) :: E) else f p.1 p.2 ((c, p.1) :: (p.2, y) :: E)
      refine EvalDistEq.trans ?_ (((uniformAvoiding_cross_comm hD hR hE).bind_left G).trans ?_)
      · simp only [bind_assoc]
        refine EvalDistEq.bind_congr_of_support _ fun a ha ↦ ?_
        by_cases hay : a = y
        · subst hay; simp [G]
        have ha := not_mem_of_mem_support_uniformAvoiding (freeCount_pos.2 ⟨y, hR⟩) ha
        have hcD : 0 < freeCount (c :: E.map Prod.fst) := by
          have := freeCount_pos.2 (show ∃ z, z ∉ y :: E.map Prod.snd by
            exact ⟨a, by simp [hay, ha]⟩)
          simp only [freeCount_cons, hR, hD, ite_false] at this ⊢
          rw [hE]; omega
        simp only [hay, ite_false, bind_map_left, bind_assoc, pure_bind]
        refine EvalDistEq.bind_congr_of_support _ fun b hb ↦ ?_
        have hbc : b ≠ c := fun h ↦ not_mem_of_mem_support_uniformAvoiding hcD hb
          (h ▸ List.mem_cons_self)
        simpa [G, hbc] using hf a b (sameLookup_swap hbc (Ne.symm hay) E)
      · simp only [bind_assoc]
        refine EvalDistEq.bind_right _ fun b ↦ ?_
        by_cases hbc : b = c
        · subst hbc; simp [G]
        · simp [G, hbc]
    · have hR : 0 < freeCount (E.map Prod.snd) :=
        hE ▸ freeCount_pos.2 ⟨c, fwdLookup_eq_none_iff.1 hc⟩
      refine EvalDistEq.bind_congr_of_support _ fun a ha ↦ ?_
      have hay : a ≠ y := fun h ↦ not_mem_of_mem_support_uniformAvoiding hR ha
        (h ▸ List.mem_map_of_mem (f := Prod.snd) (mem_of_invLookup_eq_some hy))
      simp [hay]
    · have hD : 0 < freeCount (E.map Prod.fst) :=
        hE.symm ▸ freeCount_pos.2 ⟨y, invLookup_eq_none_iff.1 hy⟩
      refine EvalDistEq.bind_congr_of_support _ fun a ha ↦ ?_
      have hac : a ≠ c := fun h ↦ not_mem_of_mem_support_uniformAvoiding hD ha
        (h ▸ List.mem_map_of_mem (f := Prod.fst) (mem_of_fwdLookup_eq_some hc))
      simp [hac]

/-- **The cost of a game with a stage between the two parts of an adversary.** The game runs a
prefix `pre`, a stage `P` of cost at most `B`, then a continuation `k` that reads the stage's
output. If `pre` followed by `k` costs at most `Q` for each output of the stage, the whole costs
at most `Q + B`. The bound on `pre` comes from any one output, so the output type is inhabited. -/
theorem QueryCostAtMost.bind_stage {ι : Type} {spec : OracleSpec ι} {w : ι → ℕ} {γ δ β : Type}
    [Inhabited δ] (pre : OracleComp spec γ) (P : γ → OracleComp spec δ)
    (k : γ → δ → OracleComp spec β) {B Q : ℕ} (hP : ∀ a, QueryCostAtMost (P a) w B)
    (hk : ∀ d, QueryCostAtMost (pre >>= fun a ↦ k a d) w Q) :
    QueryCostAtMost (pre >>= fun a ↦ P a >>= k a) w (Q + B) := by
  induction pre using OracleComp.inductionOn generalizing Q with
  | pure a => simpa [Nat.add_comm] using (hP a).bind fun d ↦ by simpa using hk d
  | query_bind t k' ih =>
    have hd := (isWeightBound_query_bind_iff w t _ Q).1 (by simpa using hk default)
    simp only [bind_assoc] at hk ⊢
    rw [isWeightBound_query_bind_iff]
    refine ⟨by omega, fun u ↦ (ih u (Q := Q - w t) fun d ↦ ?_).mono (by omega)⟩
    exact ((isWeightBound_query_bind_iff w t _ Q).1 (hk d)).2 u

/-! ## A dropped computation vanishes -/

omit [Fintype S] [SampleableType S] in
private theorem inverseLookup_eq_forwardLookup_swap (E : PermutationEdges S) (y : S) :
    inverseLookup E y = forwardLookup (E.map Prod.swap) y := by
  induction E with
  | nil => rfl
  | cons e E ih => simp [inverseLookup, forwardLookup, ih]

omit [Fintype S] [SampleableType S] in
private theorem SameLookup.swap {E E' : PermutationEdges S} (h : SameLookup E E') :
    SameLookup (E.map Prod.swap) (E'.map Prod.swap) := by
  have hf : ∀ E : PermutationEdges S, forwardLookup E = inverseLookup (E.map Prod.swap) :=
    fun E ↦ funext fun x ↦ by simp [inverseLookup_eq_forwardLookup_swap, List.map_map]
  refine ⟨funext fun x ↦ ?_, funext fun y ↦ ?_⟩
  · rw [← inverseLookup_eq_forwardLookup_swap, ← inverseLookup_eq_forwardLookup_swap, h.2]
  · rw [← hf, ← hf, h.1]

/-- **An inverse call is a forward call on the swapped edges.** -/
private theorem lazyRandomPermutation_inverse_run (y : S) (E : PermutationEdges S) :
    (lazyRandomPermutation (.inverse y)).run E = (fun z ↦ (z.1, z.2.map Prod.swap)) <$>
      (lazyRandomPermutation (.forward y)).run (E.map Prod.swap) := by
  simp only [lazyRandomPermutation, StateT.run_mk, ← inverseLookup_eq_forwardLookup_swap]
  rcases inverseLookup E y with _ | x <;> simp [List.map_map, Function.comp_def]

/-- **Two calls of the lazily sampled permutation commute** on balanced edges, for a continuation
that reads the edges only through their lookups. Two inverse calls are two forward calls on the
swapped edges. -/
private theorem lazyRandomPermutation_comm (p q : PermutationQuery S) {E : PermutationEdges S}
    (hE : Balanced E) {γ : Type} (f : S → S → PermutationEdges S → ProbComp γ)
    (hf : ∀ a b {E₁ E₂ : PermutationEdges S}, SameLookup E₁ E₂ → f a b E₁ =ᵈ f a b E₂) :
    ((lazyRandomPermutation p).run E >>= fun v ↦
        (lazyRandomPermutation q).run v.2 >>= fun w ↦ f v.1 w.1 w.2) =ᵈ
      ((lazyRandomPermutation q).run E >>= fun w ↦
        (lazyRandomPermutation p).run w.2 >>= fun v ↦ f v.1 w.1 v.2) := by
  rcases p with c | c
  · exact lazyRandomPermutation_forward_comm c q hE f hf
  rcases q with x | y
  · exact (lazyRandomPermutation_forward_comm x (.inverse c) hE (fun a b ↦ f b a)
      fun a b _ _ h ↦ hf b a h).symm
  have hE' : Balanced (E.map Prod.swap) := by
    simpa [Balanced, List.map_map, Function.comp_def] using hE.symm
  simpa [lazyRandomPermutation_inverse_run, List.map_map] using
    lazyRandomPermutation_forward_comm c (.forward y) hE' (fun a b E' ↦ f a b (E'.map Prod.swap))
      fun a b _ _ h ↦ hf a b h.swap

/-- **Two steps of the real game commute** on balanced edges. -/
private theorem realImpl_comm (o op : EdgeOp S) {E : PermutationEdges S} (hE : Balanced E)
    {γ : Type} (f : o.Answer → op.Answer → PermutationEdges S → ProbComp γ)
    (hf : ∀ a b {E₁ E₂ : PermutationEdges S}, SameLookup E₁ E₂ → f a b E₁ =ᵈ f a b E₂) :
    ((realImpl o).run E >>= fun v ↦ (realImpl op).run v.2 >>= fun w ↦ f v.1 w.1 w.2) =ᵈ
      ((realImpl op).run E >>= fun w ↦ (realImpl o).run w.2 >>= fun v ↦ f v.1 w.1 v.2) := by
  rcases o with n | p | c | ⟨c, d⟩
  · simpa [realImpl] using EvalDistEq.bind_bind_swap _ _ _
  · rcases op with m | q | x | ⟨x, y⟩
    · simpa [realImpl] using EvalDistEq.bind_bind_swap _ _ _
    · exact lazyRandomPermutation_comm p q hE f hf
    · exact lazyRandomPermutation_comm p (.forward x) hE f hf
    · simp [realImpl]
  · rcases op with m | q | x | ⟨x, y⟩
    · simpa [realImpl] using EvalDistEq.bind_bind_swap _ _ _
    · exact lazyRandomPermutation_comm (.forward c) q hE f hf
    · exact lazyRandomPermutation_comm (.forward c) (.forward x) hE f hf
    · simp [realImpl]
  · simp [realImpl]

/-- **A step whose answer is dropped vanishes** from the real game on balanced edges. It moves
past each later step (`realImpl_comm`), and at the end nothing reads it. -/
private theorem run'_discard_step (o : EdgeOp S) (k : OracleComp (edgeSpec S) α)
    {E : PermutationEdges S} (hE : Balanced E) :
    ((realImpl o).run E >>= fun v ↦ (simulateQ realImpl k).run' v.2) =ᵈ
      (simulateQ realImpl k).run' E := by
  induction k using OracleComp.inductionOn generalizing E with
  | pure a =>
    exact EvalDistEq.bind_const ((realImpl o).run E) (pure a)
  | query_bind op k' ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run'_eq, StateT.run_bind, map_bind] at ih ⊢
    refine (realImpl_comm o op hE (fun _ b E₁ ↦ Prod.fst <$> (simulateQ realImpl (k' b)).run E₁)
      fun _ b _ _ h ↦ by simpa [StateT.run'_eq] using run'_congr (k' b) h).trans ?_
    exact EvalDistEq.bind_congr_of_support _ fun w hw ↦ ih w.1 (balanced_realImpl op hE w hw)

/-- **A computation whose result is dropped vanishes** from the real game on balanced edges, one
step at a time (`run'_discard_step`). -/
private theorem run_discard {β : Type} (T : OracleComp (edgeSpec S) β)
    (k : OracleComp (edgeSpec S) α) {E : PermutationEdges S} (hE : Balanced E) :
    ((simulateQ realImpl T).run E >>= fun v ↦ (simulateQ realImpl k).run' v.2) =ᵈ
      (simulateQ realImpl k).run' E := by
  induction T using OracleComp.inductionOn generalizing E with
  | pure t => simp
  | query_bind op T' ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, bind_assoc]
    exact (EvalDistEq.bind_congr_of_support _ fun w hw ↦
      ih w.1 (balanced_realImpl op hE w hw)).trans (run'_discard_step op k hE)

/-- `realGame_bind_discard` from balanced edges, one step of the prefix at a time. -/
private theorem run'_bind_discard {γ β : Type} (pre : OracleComp (edgeSpec S) γ)
    (T : γ → OracleComp (edgeSpec S) β) (k : γ → OracleComp (edgeSpec S) α)
    {E : PermutationEdges S} (hE : Balanced E) :
    (simulateQ realImpl (do let a ← pre; let _ ← T a; k a)).run' E =ᵈ
      (simulateQ realImpl (do let a ← pre; k a)).run' E := by
  induction pre using OracleComp.inductionOn generalizing E with
  | pure a =>
    simpa only [pure_bind, OracleComp.run'_simulateQ_bind] using run_discard (T a) (k a) hE
  | query_bind op k' ih =>
    simp only [bind_assoc]
    rw [OracleComp.run'_simulateQ_bind, OracleComp.run'_simulateQ_bind]
    exact EvalDistEq.bind_congr_of_support _ fun w hw ↦
      ih w.1 (balanced_realImpl op hE w (by simpa [simulateQ_query] using hw))

/-- **A computation whose result is dropped leaves the real game's law.** After the prefix `pre`,
the computation `T a` before `k a` changes nothing that `k a` shows. Each step of `T a` moves past
the rest (`realImpl_comm`, for a coin, a forward or an inverse call and an installation), and at
the end nothing reads it. -/
theorem realGame_bind_discard {γ β : Type} (pre : OracleComp (edgeSpec S) γ)
    (T : γ → OracleComp (edgeSpec S) β) (k : γ → OracleComp (edgeSpec S) α) :
    realGame (do let a ← pre; let _ ← T a; k a) =ᵈ realGame (do let a ← pre; k a) :=
  run'_bind_discard pre T k rfl

end

end LeanPcs.RpmVcv
