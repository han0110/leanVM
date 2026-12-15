/-
  LeanPcs.Zk.Hit.Uniform

  The capacity and inverse estimates: the uniform answer of a tree call that no digest and no live
  edge shows.
-/

module

public import LeanPcs.Zk.Hit.Reduction
import VCVio.ProgramLogic.Relational.Basic
import LeanVM.Protocol.Compile.Rom.Encoding
import LeanPcs.ToMathlib.List

/-!
# The estimates of the uniform answers

A tree call of the ideal game answers a uniform state. The log holds the whole answer, and its
projection `digestRecord` masks the answer to its digest. Before the installation of its leaf, the
live edges do not read the answer. So a shift `δ` of the answer of tree call `M` with zero digest
keeps the record with digests, and the change of the answer determines the shift.

* `shiftState`: the shift of a state by `δ`, lane by lane.
* `Couples`: a coupling of two logged runs that answer tree call `M` with `y` and `y` shifted and
  every other operation alike, until the first run installs the edge of tree call `M`. The walk
  follows the game part by part, as `LogsAs` does.
* `prEvent_label_le`: the shift bound on the label of tree call `M` of a hidden leaf.
* `inverseEstimate`, `capacityEstimate`: the two estimates, by a sum over the shifts of the last
  `21` lanes and of the capacity. The capacity estimate takes the index rule.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanPcs LeanPcs.Prover
  LeanPcs.RpmVcv OracleComp OracleSpec Common OracleComp.ProgramLogic.Relational
open scoped ENNReal

@[expose] public section


/-! ## The shift of a state -/

/-- The state `y` with `δ` XORed into each lane. -/
def shiftState (δ y : KeccakState) : KeccakState := Vector.ofFn fun j ↦ y[j] ^^^ δ[j]

private theorem shiftState_shiftState (δ y : KeccakState) : shiftState δ (shiftState δ y) = y := by
  ext j hj
  simp [shiftState, UInt64.xor_assoc]

private theorem shiftState_bijective (δ : KeccakState) : Function.Bijective (shiftState δ) :=
  Function.Involutive.bijective (shiftState_shiftState δ)

/-! ## The relation of two runs -/

/-- **The live edges of two tables answer alike**: the same lookups both ways and the same live
edges as a set. -/
private def LiveSame (t₁ t₂ : Table KeccakState) : Prop :=
  forwardLookup t₁.live = forwardLookup t₂.live ∧ inverseLookup t₁.live = inverseLookup t₂.live ∧
    ∀ e, e ∈ t₁.live ↔ e ∈ t₂.live

/-- **Two entries alike in the record with digests**: the same public entry up to the digest
part of a label. A coin is alike only to a coin. -/
private def EntryAlike (e₁ e₂ : (op : EdgeOp KeccakState) × op.Answer) : Prop :=
  (publicEntry e₁).map PublicEntry.digestLabel = (publicEntry e₂).map PublicEntry.digestLabel

/-- The tree calls of a log are edges of the table. -/
private def TreeCallsIn (s : Table KeccakState × ZkLog) : Prop := ∀ e ∈ treeCalls s.2, e ∈ s.1.all

variable (M : ℕ) (δ : KeccakState)

/-- **Tree call `M` of the two logs**: answered `y` in the first and `y` shifted in the second. -/
private def ShiftedAt (L₁ L₂ : ZkLog) : Prop :=
  ∃ x₁ x₂ y, (treeCalls L₁)[M]? = some (x₁, y) ∧ (treeCalls L₂)[M]? = some (x₂, shiftState δ y)

/-- **Two states of the coupled runs**: the tree calls are edges of each table, the live edges
answer alike, the logs are alike entry by entry, and tree call `M` is not made yet or is shifted.
-/
private def CoupledState (s₁ s₂ : Table KeccakState × ZkLog) : Prop :=
  TreeCallsIn s₁ ∧ TreeCallsIn s₂ ∧ LiveSame s₁.1 s₂.1 ∧ List.Forall₂ EntryAlike s₁.2 s₂.2 ∧
    ((treeCalls s₁.2).length ≤ M ∨ ShiftedAt M δ s₁.2 s₂.2)

/-- **The coupled runs part**: the first log installs the edge of tree call `M` with its answer
`y`, after a prefix alike to a prefix of the second log, with tree call `M` shifted. -/
private def Parted (L₁ L₂ : ZkLog) : Prop :=
  ∃ P₁ P₂ x₁ x y b e, (P₁ ++ [⟨.install x y, b⟩]) <+: L₁ ∧ (P₂ ++ [e]) <+: L₂ ∧
    List.Forall₂ EntryAlike P₁ P₂ ∧ (treeCalls P₁)[M]? = some (x₁, y) ∧
    ShiftedAt M δ P₁ P₂

/-- The outcome of two coupled runs: parted, or coupled with `Q` on the values and the logs. -/
private def CoupledOut {α β : Type} (Q : α → β → ZkLog → ZkLog → Prop)
    (z₁ : α × Table KeccakState × ZkLog) (z₂ : β × Table KeccakState × ZkLog) : Prop :=
  Parted M δ z₁.2.2 z₂.2.2 ∨ (Q z₁.1 z₂.1 z₁.2.2 z₂.2.2 ∧ CoupledState M δ z₁.2 z₂.2)

/-- **A coupling of two parts of the game**: from coupled states whose logs satisfy `P`, the two
logged runs are coupled, parted or with `Q`. -/
private def Couples {α β : Type} (P : ZkLog → ZkLog → Prop) (g₁ : ZkComp α) (g₂ : ZkComp β)
    (Q : α → β → ZkLog → ZkLog → Prop) : Prop :=
  ∀ s₁ s₂, CoupledState M δ s₁ s₂ → P s₁.2 s₂.2 →
    RelTriple ((simulateQ logImpl g₁).run s₁) ((simulateQ logImpl g₂).run s₂) (CoupledOut M δ Q)

/-! ## The rules of the coupling -/

/-- A coupling also holds the supports. -/
private theorem relTriple_and_support {α β : Type} {oa : ProbComp α} {ob : ProbComp β}
    {R : α → β → Prop} (h : RelTriple oa ob R) :
    RelTriple oa ob fun a b ↦ R a b ∧ a ∈ support oa ∧ b ∈ support ob := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  obtain ⟨c, hc⟩ := relTriple_iff_relWP.1 h
  exact relTriple_iff_relWP.2 ⟨c, (hc.and (ae_mem_support_prod c)).mono fun _ h ↦ h⟩

private theorem Parted.mono {M : ℕ} {δ : KeccakState} {L₁ L₂ L₁' L₂' : ZkLog}
    (h : Parted M δ L₁ L₂) (h₁ : L₁ <+: L₁')
    (h₂ : L₂ <+: L₂') : Parted M δ L₁' L₂' := by
  obtain ⟨P₁, P₂, x₁, x, y, b, e, hp₁, hp₂, rest⟩ := h
  exact ⟨P₁, P₂, x₁, x, y, b, e, hp₁.trans h₁, hp₂.trans h₂, rest⟩

namespace Couples

variable {M δ} {α β γ ε : Type}

private theorem mono {P P' : ZkLog → ZkLog → Prop} {g₁ : ZkComp α} {g₂ : ZkComp β}
    {Q Q' : α → β → ZkLog → ZkLog → Prop} (h : Couples M δ P g₁ g₂ Q)
    (hP : ∀ L₁ L₂, P' L₁ L₂ → P L₁ L₂) (hQ : ∀ a b L₁ L₂, Q a b L₁ L₂ → Q' a b L₁ L₂) :
    Couples M δ P' g₁ g₂ Q' := fun s₁ s₂ hs hp ↦
  relTriple_post_mono (h s₁ s₂ hs (hP _ _ hp)) fun _ _ h ↦ h.imp_right fun h ↦ ⟨hQ _ _ _ _ h.1, h.2⟩

private theorem bind {P : ZkLog → ZkLog → Prop} {g₁ : ZkComp α} {g₂ : ZkComp β}
    {f₁ : α → ZkComp γ} {f₂ : β → ZkComp ε} {Q : α → β → ZkLog → ZkLog → Prop}
    {R : γ → ε → ZkLog → ZkLog → Prop} (hg : Couples M δ P g₁ g₂ Q)
    (hf : ∀ a b, Couples M δ (Q a b) (f₁ a) (f₂ b) R) :
    Couples M δ P (g₁ >>= f₁) (g₂ >>= f₂) R := fun s₁ s₂ hs hp ↦ by
  simp only [simulateQ_bind, StateT.run_bind]
  refine relTriple_bind (hg s₁ s₂ hs hp) fun z₁ z₂ hz ↦ ?_
  rcases hz with hz | ⟨hq, hz⟩
  · exact relTriple_post_mono (relTriple_prod (fun w hw ↦ prefix_of_mem_support _ _ hw)
      fun w hw ↦ prefix_of_mem_support _ _ hw) fun _ _ h ↦ .inl (hz.mono h.1 h.2)
  · exact hf z₁.1 z₂.1 z₁.2 z₂.2 hz hq

private theorem pure {P : ZkLog → ZkLog → Prop} {a : α} {b : β} {Q : α → β → ZkLog → ZkLog → Prop}
    (h : ∀ L₁ L₂, P L₁ L₂ → Q a b L₁ L₂) :
    Couples M δ P (Pure.pure a : ZkComp α) (Pure.pure b : ZkComp β) Q := fun s₁ s₂ hs hp ↦ by
  simp only [simulateQ_pure, StateT.run_pure]
  exact relTriple_pure_pure (.inr ⟨h _ _ hp, hs⟩)

private theorem map {P : ZkLog → ZkLog → Prop} {g₁ : ZkComp α} {g₂ : ZkComp β}
    {Q : α → β → ZkLog → ZkLog → Prop} (h : Couples M δ P g₁ g₂ Q) (f₁ : α → γ) (f₂ : β → ε) :
    Couples M δ P (f₁ <$> g₁) (f₂ <$> g₂) fun c d L₁ L₂ ↦
      ∃ a b, c = f₁ a ∧ d = f₂ b ∧ Q a b L₁ L₂ := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact h.bind fun a b ↦ pure fun _ _ hq ↦ ⟨a, b, rfl, rfl, hq⟩

end Couples

/-! ## The tables of the coupled runs -/

private theorem install_cons (d : KeccakState × KeccakState) (fl : Bool) (t : Table KeccakState)
    (x y : KeccakState) : Table.install ((d, fl) :: t) x y =
      (if d = (x, y) then (d, true) else (d, fl)) :: Table.install t x y := by
  simp [Table.install]

/-- The forward lookup after an installation with no other live edge at its input. -/
private theorem forwardLookup_live_install (t : Table KeccakState) (x y : KeccakState)
    (h : ∀ e ∈ t.live, e = (x, y) ∨ e.1 ≠ x) (x' : KeccakState) :
    forwardLookup (t.install x y).live x' =
      if x' = x ∧ (x, y) ∈ t.all then some y else forwardLookup t.live x' := by
  induction t with
  | nil => simp [Table.install, Table.live, Table.all, forwardLookup]
  | cons d rest ih =>
    obtain ⟨⟨a, b⟩, fl⟩ := d
    have hrest : ∀ e ∈ Table.live rest, e = (x, y) ∨ e.1 ≠ x := fun e he ↦
      h e (by cases fl <;> simp [Table.live_cons_true, Table.live_cons_false, he])
    have ih := ih hrest
    rw [install_cons, Table.all_cons]
    by_cases hd : (a, b) = (x, y)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hd
      by_cases hx : x' = a
      · subst hx
        cases fl <;> simp [Table.live_cons_true, forwardLookup]
      · have hx' : a ≠ x' := Ne.symm hx
        cases fl <;> simp [Table.live_cons_true, Table.live_cons_false, forwardLookup, hx, hx', ih]
    · have hd' : (x, y) ≠ (a, b) := Ne.symm hd
      simp only [hd, ite_false, List.mem_cons, hd', false_or]
      cases fl
      · simpa [Table.live_cons_false] using ih
      · have ha : a ≠ x := by
          rcases h (a, b) (by simp [Table.live_cons_true]) with h' | h'
          · exact absurd h' hd
          · exact h'
        simp only [Table.live_cons_true, forwardLookup, ih]
        by_cases hx : x' = x
        · subst hx
          simp [ha]
        · simp [hx]

/-- The inverse lookup after an installation with no other live edge at its output. -/
private theorem inverseLookup_live_install (t : Table KeccakState) (x y : KeccakState)
    (h : ∀ e ∈ t.live, e = (x, y) ∨ e.2 ≠ y) (y' : KeccakState) :
    inverseLookup (t.install x y).live y' =
      if y' = y ∧ (x, y) ∈ t.all then some x else inverseLookup t.live y' := by
  induction t with
  | nil => simp [Table.install, Table.live, Table.all, inverseLookup]
  | cons d rest ih =>
    obtain ⟨⟨a, b⟩, fl⟩ := d
    have hrest : ∀ e ∈ Table.live rest, e = (x, y) ∨ e.2 ≠ y := fun e he ↦
      h e (by cases fl <;> simp [Table.live_cons_true, Table.live_cons_false, he])
    have ih := ih hrest
    rw [install_cons, Table.all_cons]
    by_cases hd : (a, b) = (x, y)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hd
      by_cases hy : y' = b
      · subst hy
        cases fl <;> simp [Table.live_cons_true, inverseLookup]
      · have hy' : b ≠ y' := Ne.symm hy
        cases fl <;> simp [Table.live_cons_true, Table.live_cons_false, inverseLookup, hy, hy', ih]
    · have hd' : (x, y) ≠ (a, b) := Ne.symm hd
      simp only [hd, ite_false, List.mem_cons, hd', false_or]
      cases fl
      · simpa [Table.live_cons_false] using ih
      · have hb : b ≠ y := by
          rcases h (a, b) (by simp [Table.live_cons_true]) with h' | h'
          · exact absurd h' hd
          · exact h'
        simp only [Table.live_cons_true, inverseLookup, ih]
        by_cases hy : y' = y
        · subst hy
          simp [hb]
        · simp [hy]

/-- One operation of the logged game. -/
private theorem run_zkAsk (op : EdgeOp KeccakState) (s : Table KeccakState × ZkLog) :
    (simulateQ logImpl (zkAsk op)).run s =
      (fun a ↦ (a, tableStep s.1 ⟨op, a⟩, s.2 ++ [⟨op, a⟩])) <$> (idealImpl op).run' s.1 := by
  simp only [zkAsk, simulateQ_query, logImpl, OracleQuery.cont_query, OracleQuery.input_query,
    id_map, StateT.run_mk]
  rw [run_idealImpl]
  simp only [StateT.run'_eq, Functor.map_map]
  rfl

/-- An operation that is a coin or an ordinary call. -/
private def PlainOp : EdgeOp KeccakState → Prop
  | .coin _ | .call _ => True
  | .reserve _ | .install _ _ => False

private theorem liveSame_cons {t₁ t₂ : Table KeccakState} (h : LiveSame t₁ t₂)
    (e : KeccakState × KeccakState) : LiveSame ((e, true) :: t₁) ((e, true) :: t₂) := by
  obtain ⟨hf, hi, hm⟩ := h
  refine ⟨?_, ?_, fun d ↦ ?_⟩ <;> simp only [Table.live_cons_true]
  · funext x
    simp [forwardLookup, hf]
  · funext x
    simp [inverseLookup, hi]
  · simp [hm]

private theorem mem_live_map_snd {t₁ t₂ : Table KeccakState} (h : LiveSame t₁ t₂)
    (y : KeccakState) :
    y ∈ t₁.live.map Prod.snd ↔ y ∈ t₂.live.map Prod.snd := by
  simp only [List.mem_map]
  exact exists_congr fun e ↦ and_congr_left' (h.2.2 e)

private theorem mem_live_map_fst {t₁ t₂ : Table KeccakState} (h : LiveSame t₁ t₂)
    (x : KeccakState) :
    x ∈ t₁.live.map Prod.fst ↔ x ∈ t₂.live.map Prod.fst := by
  simp only [List.mem_map]
  exact exists_congr fun e ↦ and_congr_left' (h.2.2 e)

private theorem blocked_eq {t₁ t₂ : Table KeccakState} (h : LiveSame t₁ t₂) {x y : KeccakState}
    (hall : (x, y) ∈ t₁.all ↔ (x, y) ∈ t₂.all) : t₁.blocked x y = t₂.blocked x y := by
  have hany : ∀ f : KeccakState × KeccakState → Bool, t₁.live.any f = t₂.live.any f := by
    intro f
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact exists_congr fun e ↦ and_congr_left' (h.2.2 e)
  rw [Bool.eq_iff_iff]
  simp only [Table.blocked, Bool.and_eq_true, decide_eq_true_eq, hall, hany]

/-- **The answers of a coin or an ordinary call** on live edges that answer alike. -/
private theorem run'_idealImpl_evalDistEq {op : EdgeOp KeccakState} (hop : PlainOp op)
    {t₁ t₂ : Table KeccakState} (h : LiveSame t₁ t₂) :
    (idealImpl op).run' t₁ =ᵈ (idealImpl op).run' t₂ := by
  rcases op with n | (x | y) | x | ⟨x, y⟩
  · simp [idealImpl]
  · simp only [idealImpl, StateT.run'_eq, StateT.run_mk, h.1]
    split
    · simp
    · simp only [Functor.map_map]
      exact (uniformAvoiding_congr (mem_live_map_snd h)).map _
  · simp only [idealImpl, StateT.run'_eq, StateT.run_mk, h.2.1]
    split
    · simp
    · simp only [Functor.map_map]
      exact (uniformAvoiding_congr (mem_live_map_fst h)).map _
  · exact hop.elim
  · exact hop.elim

/-- **The answer of an installation** of an edge that both tables hold or both lack. -/
private theorem run'_idealImpl_install {t₁ t₂ : Table KeccakState} (h : LiveSame t₁ t₂)
    {x y : KeccakState} (hall : (x, y) ∈ t₁.all ↔ (x, y) ∈ t₂.all) :
    (idealImpl (.install x y)).run' t₁ = (idealImpl (.install x y)).run' t₂ := by
  simp only [idealImpl, StateT.run'_eq, StateT.run_mk, blocked_eq h hall]
  split <;> simp

/-- **A step keeps live edges that answer alike**, at the same coin or call. -/
private theorem liveSame_tableStep_plain {t₁ t₂ : Table KeccakState} (h : LiveSame t₁ t₂)
    {op : EdgeOp KeccakState} (hop : PlainOp op) (a : op.Answer) :
    LiveSame (tableStep t₁ ⟨op, a⟩) (tableStep t₂ ⟨op, a⟩) := by
  rcases op with n | (x | y) | x | ⟨x, y⟩
  · exact h
  · simp only [tableStep, h.1]
    split
    · exact h
    · exact liveSame_cons h _
  · simp only [tableStep, h.2.1]
    split
    · exact h
    · exact liveSame_cons h _
  · exact hop.elim
  · exact hop.elim

/-- **Tree calls keep live edges that answer alike**, at any inputs and answers. -/
private theorem liveSame_tableStep_reserve {t₁ t₂ : Table KeccakState} (h : LiveSame t₁ t₂)
    (x₁ x₂ a₁ a₂ : KeccakState) :
    LiveSame (tableStep t₁ ⟨.reserve x₁, a₁⟩) (tableStep t₂ ⟨.reserve x₂, a₂⟩) := by
  simpa [tableStep, LiveSame, Table.live_cons_false] using h

/-- **An installation keeps live edges that answer alike**, of an edge of both tables. -/
private theorem liveSame_tableStep_install {t₁ t₂ : Table KeccakState} (h : LiveSame t₁ t₂)
    {x y : KeccakState} (h₁ : (x, y) ∈ t₁.all) (h₂ : (x, y) ∈ t₂.all) (b₁ b₂ : Bool) :
    LiveSame (tableStep t₁ ⟨.install x y, b₁⟩) (tableStep t₂ ⟨.install x y, b₂⟩) := by
  have hb := blocked_eq h (iff_of_true h₁ h₂)
  simp only [tableStep, ← hb]
  split
  · exact h
  · next hn =>
    have free : ∀ t : Table KeccakState, t.blocked x y = false → (x, y) ∈ t.all →
        ∀ e ∈ t.live, e = (x, y) ∨ (e.1 ≠ x ∧ e.2 ≠ y) := by
      intro t hb ht e he
      have hany : (t.live.any fun e ↦ decide (e ≠ (x, y) ∧ (e.1 = x ∨ e.2 = y))) = false := by
        simpa [Table.blocked, ht] using hb
      have := List.any_eq_false.mp hany e he
      by_cases hex : e = (x, y)
      · exact .inl hex
      · exact .inr (by simp only [decide_eq_true_eq, not_and, not_or] at this; exact this hex)
    have f₁ := free t₁ (by simpa using hn) h₁
    have f₂ := free t₂ (by simpa [hb] using hn) h₂
    refine ⟨?_, ?_, fun e ↦ ?_⟩
    · funext x'
      rw [forwardLookup_live_install _ _ _ (fun e he ↦ (f₁ e he).imp_right And.left),
        forwardLookup_live_install _ _ _ (fun e he ↦ (f₂ e he).imp_right And.left), h.1]
      simp [h₁, h₂]
    · funext y'
      rw [inverseLookup_live_install _ _ _ (fun e he ↦ (f₁ e he).imp_right And.right),
        inverseLookup_live_install _ _ _ (fun e he ↦ (f₂ e he).imp_right And.right), h.2.1]
      simp [h₁, h₂]
    · rw [Table.mem_live_install, Table.mem_live_install, h.2.2 e]
      simp [h₁, h₂]

/-! ## One step of the coupled runs -/

private theorem mem_all_tableStep {t : Table KeccakState} {d : KeccakState × KeccakState}
    (hd : d ∈ t.all) (e : (op : EdgeOp KeccakState) × op.Answer) : d ∈ (tableStep t e).all := by
  obtain ⟨op, a⟩ := e
  rcases op with n | (x | y) | x | ⟨x, y⟩
  · exact hd
  · simp only [tableStep]
    split
    · exact hd
    · exact List.mem_cons_of_mem _ hd
  · simp only [tableStep]
    split
    · exact hd
    · exact List.mem_cons_of_mem _ hd
  · exact List.mem_cons_of_mem _ hd
  · simp only [tableStep]
    split
    · exact hd
    · rwa [Table.all_install]

private theorem treeCallsIn_step {s : Table KeccakState × ZkLog} (h : TreeCallsIn s)
    (e : (op : EdgeOp KeccakState) × op.Answer) : TreeCallsIn (tableStep s.1 e, s.2 ++ [e]) := by
  intro d hd
  rw [treeCalls_append] at hd
  rcases List.mem_append.mp hd with hd | hd
  · exact mem_all_tableStep (h d hd) e
  · obtain ⟨op, a⟩ := e
    rcases op with n | (x | y) | x | ⟨x, y⟩ <;>
      simp only [treeCalls, Option.some.injEq, List.filterMap_cons_none, List.filterMap_cons_some,
        List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    exact List.mem_cons_self

private theorem ShiftedAt.append {M : ℕ} {δ : KeccakState} {L₁ L₂ : ZkLog} (h : ShiftedAt M δ L₁ L₂)
    (l₁ l₂ : ZkLog) : ShiftedAt M δ (L₁ ++ l₁) (L₂ ++ l₂) := by
  obtain ⟨x₁, x₂, y, h₁, h₂⟩ := h
  refine ⟨x₁, x₂, y, ?_, ?_⟩ <;> rw [treeCalls_append, List.getElem?_append_left]
  exacts [h₁, (List.getElem?_eq_some_iff.mp h₁).1, h₂, (List.getElem?_eq_some_iff.mp h₂).1]

private theorem length_treeCalls_eq {L₁ L₂ : ZkLog} (h : List.Forall₂ EntryAlike L₁ L₂) :
    (treeCalls L₁).length = (treeCalls L₂).length := by
  induction h with
  | nil => rfl
  | @cons e₁ e₂ _ _ he _ ih =>
    obtain ⟨op₁, a₁⟩ := e₁
    obtain ⟨op₂, a₂⟩ := e₂
    rcases op₁ with _ | (_ | _) | _ | _ <;> rcases op₂ with _ | (_ | _) | _ | _ <;>
      simp_all [EntryAlike, publicEntry, PublicEntry.digestLabel, treeCalls]

/-- **One coin or call from coupled states**: one answer, coupled states, the same entry. -/
private theorem relTriple_step_plain {op : EdgeOp KeccakState} (hop : PlainOp op)
    {s₁ s₂ : Table KeccakState × ZkLog} (hs : CoupledState M δ s₁ s₂) :
    RelTriple ((simulateQ logImpl (zkAsk op)).run s₁) ((simulateQ logImpl (zkAsk op)).run s₂)
      fun z₁ z₂ ↦ z₁.1 = z₂.1 ∧ CoupledState M δ z₁.2 z₂.2 ∧ z₁.2.2 = s₁.2 ++ [⟨op, z₁.1⟩] ∧
        z₂.2.2 = s₂.2 ++ [⟨op, z₁.1⟩] := by
  obtain ⟨hc₁, hc₂, hl, hf, hm⟩ := hs
  rw [run_zkAsk, run_zkAsk]
  refine relTriple_map (relTriple_post_mono
    (relTriple_eqRel_of_evalDistEq (run'_idealImpl_evalDistEq hop hl)) ?_)
  rintro a _ rfl
  have hnil : treeCalls [⟨op, a⟩] = [] := by
    rcases op with _ | _ | _ | _ <;> first | exact hop.elim | rfl
  refine ⟨rfl, ⟨treeCallsIn_step hc₁ _, treeCallsIn_step hc₂ _,
    liveSame_tableStep_plain hl hop a, List.rel_append hf (.cons rfl .nil), ?_⟩, rfl, rfl⟩
  rw [treeCalls_append, hnil, List.append_nil]
  exact hm.imp_right fun h ↦ h.append _ _

/-- **A part with coins and calls only**, from coupled states: one value, coupled states, the
same entries. -/
private theorem relTriple_plain {α : Type} (g : ZkComp α) : ∀ (s₁ s₂ : Table KeccakState × ZkLog),
    CoupledState M δ s₁ s₂ →
    (∀ z ∈ support ((simulateQ logImpl g).run s₁), ∃ new, z.2.2 = s₁.2 ++ new ∧ Plain new) →
    RelTriple ((simulateQ logImpl g).run s₁) ((simulateQ logImpl g).run s₂)
      fun z₁ z₂ ↦ z₁.1 = z₂.1 ∧ CoupledState M δ z₁.2 z₂.2 ∧
        ∃ l, Plain l ∧ z₁.2.2 = s₁.2 ++ l ∧ z₂.2.2 = s₂.2 ++ l := by
  induction g using OracleComp.inductionOn with
  | pure a =>
    intro s₁ s₂ hs _
    simp only [simulateQ_pure, StateT.run_pure]
    exact relTriple_pure_pure ⟨rfl, hs, [], ⟨rfl, rfl⟩, by simp, by simp⟩
  | query_bind op k ih =>
    intro s₁ s₂ hs hplain
    change ∀ z ∈ support ((simulateQ logImpl (zkAsk op >>= k)).run s₁), _ at hplain
    change RelTriple ((simulateQ logImpl (zkAsk op >>= k)).run s₁)
      ((simulateQ logImpl (zkAsk op >>= k)).run s₂) _
    rw [simulateQ_bind, StateT.run_bind] at hplain ⊢
    rw [StateT.run_bind]
    have hstep : ∀ p ∈ support ((simulateQ logImpl (zkAsk op)).run s₁),
        ∀ z ∈ support ((simulateQ logImpl (k p.1)).run p.2),
          ∃ new, z.2.2 = p.2.2 ++ new ∧ Plain new ∧ p.2.2 = s₁.2 ++ [⟨op, p.1⟩] ∧
            Plain [⟨op, p.1⟩] := by
      intro p hp z hz
      have hp' : p.2.2 = s₁.2 ++ [⟨op, p.1⟩] := by
        rw [run_zkAsk, support_map] at hp
        obtain ⟨a, -, rfl⟩ := hp
        rfl
      obtain ⟨new, hnew, hpl⟩ := hplain z
        (by simp only [support_bind, Set.mem_iUnion]; exact ⟨p, hp, hz⟩)
      obtain ⟨rest, hrest⟩ := prefix_of_mem_support _ _ hz
      rw [← hrest, hp', List.append_assoc] at hnew
      have hn := List.append_cancel_left hnew
      rw [← hn, ← List.singleton_append, plain_append] at hpl
      exact ⟨rest, hrest.symm, hpl.2, hp', hpl.1⟩
    have hop : PlainOp op := by
      obtain ⟨p, hp⟩ := support_nonempty ((simulateQ logImpl (zkAsk op)).run s₁)
      obtain ⟨z, hz⟩ := support_nonempty ((simulateQ logImpl (k p.1)).run p.2)
      obtain ⟨-, -, -, -, hpl⟩ := hstep p hp z hz
      rcases op with _ | _ | x | ⟨x, y⟩
      · trivial
      · trivial
      · simp [Plain, treeCalls] at hpl
      · simp [Plain, installs] at hpl
    refine relTriple_bind (relTriple_and_support (relTriple_step_plain M δ hop hs))
      fun p₁ p₂ ⟨⟨heq, hs', h₁, h₂⟩, hp₁, _⟩ ↦ ?_
    obtain ⟨p₁a, p₁s⟩ := p₁
    obtain ⟨p₂a, p₂s⟩ := p₂
    dsimp only at heq hs' h₁ h₂ ⊢
    subst heq
    refine relTriple_post_mono (ih p₁a p₁s p₂s hs' fun z hz ↦ ?_) ?_
    · obtain ⟨new, hnew, hpl, -⟩ := hstep _ hp₁ z hz
      exact ⟨new, hnew, hpl⟩
    · rintro z₁ z₂ ⟨he, hz, l, hl, hl₁, hl₂⟩
      obtain ⟨z₀, -⟩ := support_nonempty ((simulateQ logImpl (k p₁a)).run p₁s)
      refine ⟨he, hz, ⟨op, p₁a⟩ :: l, ?_, ?_, ?_⟩
      · rw [← List.singleton_append, plain_append]
        refine ⟨?_, hl⟩
        rcases op with _ | _ | _ | _ <;> first | exact hop.elim | exact ⟨rfl, rfl⟩
      · rw [hl₁, h₁]
        simp
      · rw [hl₂, h₂]
        simp

private theorem run'_idealImpl_reserve (x : KeccakState) (t : Table KeccakState) :
    (idealImpl (.reserve x)).run' t = $ᵗ KeccakState := by
  simp [idealImpl]

private theorem digestPart_shiftState {δ : KeccakState} (hδ : ∀ j (hj : j < 25), j < 4 → δ[j] = 0)
    (a : KeccakState) : digestPart (shiftState δ a) = digestPart a :=
  digestPart_eq fun j hj ↦ by simp [shiftState, hδ j.val j.isLt hj]

namespace Couples

variable {M δ} {α β γ ε : Type}

/-- **A part with coins and calls only** keeps a condition that such entries keep. -/
private theorem of_plain {P : ZkLog → ZkLog → Prop} {g : ZkComp α} (hg : LogsAs g fun _ ↦ Plain)
    (hP : ∀ L₁ L₂ l, P L₁ L₂ → Plain l → P (L₁ ++ l) (L₂ ++ l)) :
    Couples M δ P g g fun a b L₁ L₂ ↦ a = b ∧ P L₁ L₂ := fun s₁ s₂ hs hp ↦
  relTriple_post_mono (relTriple_plain M δ g s₁ s₂ hs fun z hz ↦ hg s₁.1 s₁.2 z hz)
    fun _ _ ⟨he, hz, _, hl, h₁, h₂⟩ ↦ .inr ⟨⟨he, h₁ ▸ h₂ ▸ hP _ _ _ hp hl⟩, hz⟩

/-- **Two tree calls**: tree call `M` answered `a` and `a` shifted, every other one answered
alike. -/
private theorem reserve (hδ : ∀ j (hj : j < 25), j < 4 → δ[j] = 0) (x₁ x₂ : KeccakState)
    {P : ZkLog → ZkLog → Prop} :
    Couples M δ P (zkAsk (.reserve x₁)) (zkAsk (.reserve x₂)) fun a₁ a₂ L₁ L₂ ↦
      ∃ L₁₀ L₂₀, P L₁₀ L₂₀ ∧ L₁ = L₁₀ ++ [⟨.reserve x₁, a₁⟩] ∧
        L₂ = L₂₀ ++ [⟨.reserve x₂, a₂⟩] ∧
        ((treeCalls L₁₀).length ≠ M ∧ a₂ = a₁ ∨
          (treeCalls L₁₀).length = M ∧ a₂ = shiftState δ a₁) := fun s₁ s₂ hs hp ↦ by
  obtain ⟨hc₁, hc₂, hl, hf, hm⟩ := hs
  rw [run_zkAsk, run_zkAsk, run'_idealImpl_reserve, run'_idealImpl_reserve]
  have hlen := length_treeCalls_eq hf
  have key : ∀ a₁ a₂, ((treeCalls s₁.2).length ≠ M ∧ a₂ = a₁ ∨
      (treeCalls s₁.2).length = M ∧ a₂ = shiftState δ a₁) →
      CoupledOut M δ (fun (a₁ a₂ : KeccakState) L₁ L₂ ↦
        ∃ L₁₀ L₂₀, P L₁₀ L₂₀ ∧ L₁ = L₁₀ ++ [⟨.reserve x₁, a₁⟩] ∧
          L₂ = L₂₀ ++ [⟨.reserve x₂, a₂⟩] ∧
          ((treeCalls L₁₀).length ≠ M ∧ a₂ = a₁ ∨
            (treeCalls L₁₀).length = M ∧ a₂ = shiftState δ a₁))
        (a₁, tableStep s₁.1 ⟨.reserve x₁, a₁⟩, s₁.2 ++ [⟨.reserve x₁, a₁⟩])
        (a₂, tableStep s₂.1 ⟨.reserve x₂, a₂⟩, s₂.2 ++ [⟨.reserve x₂, a₂⟩]) := by
    intro a₁ a₂ ha
    refine .inr ⟨⟨s₁.2, s₂.2, hp, rfl, rfl, ha⟩, treeCallsIn_step hc₁ _, treeCallsIn_step hc₂ _,
      liveSame_tableStep_reserve hl _ _ _ _, List.rel_append hf (.cons ?_ .nil), ?_⟩
    · rcases ha with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · rfl
      · simp [EntryAlike, publicEntry, PublicEntry.digestLabel, digestPart_shiftState hδ]
    · have h1 : treeCalls [(⟨.reserve x₁, a₁⟩ : (op : EdgeOp KeccakState) × op.Answer)] =
          [(x₁, a₁)] := rfl
      have h2 : treeCalls [(⟨.reserve x₂, a₂⟩ : (op : EdgeOp KeccakState) × op.Answer)] =
          [(x₂, a₂)] := rfl
      rcases Nat.lt_trichotomy (treeCalls s₁.2).length M with hlt | heq | hgt
      · left
        rw [treeCalls_append, h1, List.length_append, List.length_singleton]
        omega
      · right
        refine ⟨x₁, x₂, a₁, ?_, ?_⟩
        · rw [treeCalls_append, h1, List.getElem?_append_right (by omega), heq]
          simp
        · obtain ⟨-, rfl⟩ := ha.resolve_left fun h ↦ h.1 heq
          rw [treeCalls_append, h2, List.getElem?_append_right (by omega), ← hlen, heq]
          simp
      · right
        exact (hm.resolve_left (by omega)).append _ _
  refine relTriple_map ?_
  by_cases hM : (treeCalls s₁.2).length = M
  · exact relTriple_uniformSample_bij (shiftState_bijective δ) _ fun a ↦ key _ _ (.inr ⟨hM, rfl⟩)
  · exact relTriple_post_mono relTriple_uniformSample_refl fun a b h ↦ key _ _ (.inl ⟨hM, h.symm⟩)

/-- **One installation of an edge of tree calls of both logs**: one answer. -/
private theorem install (x y : KeccakState) {P : ZkLog → ZkLog → Prop}
    (hP : ∀ L₁ L₂, P L₁ L₂ → (x, y) ∈ treeCalls L₁ ∧ (x, y) ∈ treeCalls L₂) :
    Couples M δ P (zkAsk (.install x y)) (zkAsk (.install x y)) fun a₁ a₂ L₁ L₂ ↦
      a₁ = a₂ ∧ ∃ L₁₀ L₂₀, P L₁₀ L₂₀ ∧ L₁ = L₁₀ ++ [⟨.install x y, a₁⟩] ∧
        L₂ = L₂₀ ++ [⟨.install x y, a₂⟩] := fun s₁ s₂ hs hp ↦ by
  obtain ⟨hc₁, hc₂, hl, hf, hm⟩ := hs
  have h₁ := hc₁ _ (hP _ _ hp).1
  have h₂ := hc₂ _ (hP _ _ hp).2
  rw [run_zkAsk, run_zkAsk, run'_idealImpl_install hl (iff_of_true h₁ h₂)]
  refine relTriple_map (relTriple_post_mono (relTriple_refl _) ?_)
  rintro a _ rfl
  have hnil : treeCalls [⟨.install x y, a⟩] = [] := rfl
  refine .inr ⟨⟨rfl, s₁.2, s₂.2, hp, rfl, rfl⟩, treeCallsIn_step hc₁ _, treeCallsIn_step hc₂ _,
    liveSame_tableStep_install hl h₁ h₂ a a, List.rel_append hf (.cons rfl .nil), ?_⟩
  simp only [treeCalls_append, hnil, List.append_nil]
  exact hm.imp_right fun h ↦ h.append _ _

/-- **The installation of the edge of tree call `M`** in the first run parts the runs. -/
private theorem install_parted {x₁ x₂ y y₂ : KeccakState} {P : ZkLog → ZkLog → Prop}
    {Q : Bool → Bool → ZkLog → ZkLog → Prop}
    (hP : ∀ L₁ L₂, P L₁ L₂ → ∃ x, (treeCalls L₁)[M]? = some (x, y)) :
    Couples M δ P (zkAsk (.install x₁ y)) (zkAsk (.install x₂ y₂)) Q := fun s₁ s₂ hs hp ↦ by
  obtain ⟨-, -, -, hf, hm⟩ := hs
  obtain ⟨x, hx⟩ := hP _ _ hp
  have hlt : M < (treeCalls s₁.2).length := (List.getElem?_eq_some_iff.mp hx).1
  have hsh := hm.resolve_left (by omega)
  rw [run_zkAsk, run_zkAsk]
  refine relTriple_map (relTriple_post_const fun b₁ b₂ ↦ .inl ?_)
  exact ⟨s₁.2, s₂.2, x, x₁, y, b₁, ⟨.install x₂ y₂, b₂⟩, List.prefix_refl _, List.prefix_refl _,
    hf, hx, hsh⟩

end Couples

/-! ## The leaves -/

/-- **Edges that both logs hold** as tree calls. -/
private def EdgesHeld (L₁ L₂ : ZkLog) (A : List (KeccakState × KeccakState)) : Prop :=
  ∀ d ∈ A, d ∈ treeCalls L₁ ∧ d ∈ treeCalls L₂

/-- **The edges of a leaf in the two runs**, newest first: the same edges that both logs hold,
or the edge of tree call `M` with its answer and its shifted answer after the same held edges.
-/
private def EdgesAlike (L₁ L₂ : ZkLog) (e₁ e₂ : List (KeccakState × KeccakState)) : Prop :=
  (e₁ = e₂ ∧ EdgesHeld L₁ L₂ e₁) ∨ ∃ A B₁ B₂ x₁ x₂ y, e₁ = B₁ ++ (x₁, y) :: A ∧
    e₂ = B₂ ++ (x₂, shiftState δ y) :: A ∧ EdgesHeld L₁ L₂ A ∧ (treeCalls L₁)[M]? = some (x₁, y)

/-- **The state of the hash of a leaf in the two runs**: the same state and edges before tree call
`M`, the state equal or shifted after it. -/
private def AbsorbAlike (L₁ L₂ : ZkLog) (s₁ s₂ : KeccakState)
    (e₁ e₂ : List (KeccakState × KeccakState)) :
    Prop :=
  (s₁ = s₂ ∧ e₁ = e₂ ∧ EdgesHeld L₁ L₂ e₁) ∨ ((s₂ = s₁ ∨ s₂ = shiftState δ s₁) ∧
    ∃ A B₁ B₂ x₁ x₂ y, e₁ = B₁ ++ (x₁, y) :: A ∧ e₂ = B₂ ++ (x₂, shiftState δ y) :: A ∧
      EdgesHeld L₁ L₂ A ∧ (treeCalls L₁)[M]? = some (x₁, y))

/-- **A condition on two logs that every extension keeps.** -/
private def LogMono (F : ZkLog → ZkLog → Prop) : Prop :=
  ∀ L₁ L₂ L₁' L₂', F L₁ L₂ → L₁ <+: L₁' → L₂ <+: L₂' → F L₁' L₂'

private theorem getElem?_treeCalls_mono {L L' : ZkLog} (h : L <+: L') {m : ℕ}
    {e : KeccakState × KeccakState} (he : (treeCalls L)[m]? = some e) :
    (treeCalls L')[m]? = some e := by
  obtain ⟨l, rfl⟩ := h
  rw [treeCalls_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1, he]

private theorem mem_treeCalls_mono {L L' : ZkLog} (h : L <+: L') {e : KeccakState × KeccakState}
    (he : e ∈ treeCalls L) : e ∈ treeCalls L' := by
  obtain ⟨l, rfl⟩ := h
  rw [treeCalls_append]
  exact List.mem_append_left _ he

private theorem logMono_edgesHeld (A : List (KeccakState × KeccakState)) :
    LogMono fun L₁ L₂ ↦ EdgesHeld L₁ L₂ A := fun _ _ _ _ h h₁ h₂ d hd ↦
  ⟨mem_treeCalls_mono h₁ (h d hd).1, mem_treeCalls_mono h₂ (h d hd).2⟩

private theorem logMono_edgesAlike (e₁ e₂ : List (KeccakState × KeccakState)) :
    LogMono fun L₁ L₂ ↦ EdgesAlike M δ L₁ L₂ e₁ e₂ := by
  rintro L₁ L₂ L₁' L₂' (⟨he, hh⟩ | ⟨A, B₁, B₂, x₁, x₂, y, h₁, h₂, hh, hm⟩) p₁ p₂
  · exact .inl ⟨he, logMono_edgesHeld _ _ _ _ _ hh p₁ p₂⟩
  · exact .inr ⟨A, B₁, B₂, x₁, x₂, y, h₁, h₂, logMono_edgesHeld _ _ _ _ _ hh p₁ p₂,
      getElem?_treeCalls_mono p₁ hm⟩

private theorem lane_shiftState {δ : KeccakState} (hδ : ∀ j (hj : j < 25), j < 4 → δ[j] = 0)
    (s : KeccakState) {i : ℕ} (hi : i < 4) : Keccak.lane (shiftState δ s) i = Keccak.lane s i := by
  simp only [Keccak.lane, Vector.toArray_ofFn, shiftState]
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [show i < 25 by omega, hδ i (by omega) hi]

namespace Couples

variable {M δ} {α β γ ε : Type}

/-- **A coupling that also keeps a condition that every extension keeps.** -/
private theorem frame {P F : ZkLog → ZkLog → Prop} {g₁ : ZkComp α} {g₂ : ZkComp β}
    {Q : α → β → ZkLog → ZkLog → Prop} (h : Couples M δ P g₁ g₂ Q) (hF : LogMono F) :
    Couples M δ (fun L₁ L₂ ↦ P L₁ L₂ ∧ F L₁ L₂) g₁ g₂ fun a b L₁ L₂ ↦ Q a b L₁ L₂ ∧ F L₁ L₂ :=
  fun s₁ s₂ hs hp ↦ relTriple_post_mono (relTriple_and_support (h s₁ s₂ hs hp.1))
    fun _ _ ⟨h', hz₁, hz₂⟩ ↦ h'.imp_right fun h' ↦ ⟨⟨h'.1, hF _ _ _ _ hp.2
      (prefix_of_mem_support _ _ hz₁) (prefix_of_mem_support _ _ hz₂)⟩, h'.2⟩

private theorem of_false {g₁ : ZkComp α} {g₂ : ZkComp β} {Q : α → β → ZkLog → ZkLog → Prop} :
    Couples M δ (fun _ _ ↦ False) g₁ g₂ Q := fun _ _ _ h ↦ h.elim

/-- **One block of the hash of a leaf.** -/
private theorem reserveLogged (hδ : ∀ j (hj : j < 25), j < 4 → δ[j] = 0) (x₁ x₂ : KeccakState)
    (s₁ s₂ : KeccakState) (e₁ e₂ : List (KeccakState × KeccakState))
    (hx : s₁ = s₂ → x₁ = x₂) :
    Couples M δ (fun L₁ L₂ ↦ AbsorbAlike M δ L₁ L₂ s₁ s₂ e₁ e₂)
      ((Zk.reserveLogged x₁).run e₁) ((Zk.reserveLogged x₂).run e₂)
      fun r₁ r₂ L₁ L₂ ↦ AbsorbAlike M δ L₁ L₂ r₁.1 r₂.1 r₁.2 r₂.2 := by
  have hrun : ∀ (x : KeccakState) (l : List (KeccakState × KeccakState)),
      (Zk.reserveLogged x).run l = (fun y ↦ (y, (x, y) :: l)) <$> zkAsk (.reserve x) := by
    intro x l
    simp [Zk.reserveLogged]
  rw [hrun, hrun]
  refine ((Couples.reserve hδ x₁ x₂).map _ _).mono (fun _ _ h ↦ h) ?_
  rintro _ _ L₁ L₂ ⟨a₁, a₂, rfl, rfl, L₁₀, L₂₀, hp, rfl, rfl, ha⟩
  have p₁ : L₁₀ <+: L₁₀ ++ [⟨.reserve x₁, a₁⟩] := List.prefix_append _ _
  have p₂ : L₂₀ <+: L₂₀ ++ [⟨.reserve x₂, a₂⟩] := List.prefix_append _ _
  have m₁ : (x₁, a₁) ∈ treeCalls (L₁₀ ++ [⟨.reserve x₁, a₁⟩]) := by
    rw [treeCalls_append]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have m₂ : (x₂, a₂) ∈ treeCalls (L₂₀ ++ [⟨.reserve x₂, a₂⟩]) := by
    rw [treeCalls_append]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hlast : (treeCalls (L₁₀ ++ [⟨.reserve x₁, a₁⟩]))[(treeCalls L₁₀).length]? =
      some (x₁, a₁) := by
    rw [treeCalls_append, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  rcases hp with ⟨rfl, rfl, hh⟩ | ⟨-, A, B₁, B₂, y₁, y₂, y, rfl, rfl, hh, hm⟩
  · obtain rfl := hx rfl
    rcases ha with ⟨-, rfl⟩ | ⟨hM, rfl⟩
    · refine .inl ⟨rfl, rfl, fun d hd ↦ ?_⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨m₁, m₂⟩
      · exact logMono_edgesHeld _ _ _ _ _ hh p₁ p₂ d hd
    · refine .inr ⟨.inr rfl, e₁, [], [], x₁, x₁, a₁, rfl, rfl,
        logMono_edgesHeld _ _ _ _ _ hh p₁ p₂, ?_⟩
      rw [← hM]
      exact hlast
  · have hlt : M < (treeCalls L₁₀).length := (List.getElem?_eq_some_iff.mp hm).1
    obtain ⟨-, rfl⟩ := ha.resolve_right fun h ↦ by omega
    exact .inr ⟨.inl rfl, A, _ :: B₁, _ :: B₂, y₁, y₂, y, rfl, rfl,
      logMono_edgesHeld _ _ _ _ _ hh p₁ p₂, getElem?_treeCalls_mono p₁ hm⟩

end Couples

namespace Couples

variable {M δ}

/-- **The blocks of the hash of a leaf.** -/
private theorem absorbWith (hδ : ∀ j (hj : j < 25), j < 4 → δ[j] = 0) :
    ∀ (n : ℕ) (s₁ s₂ : KeccakState) (d : List UInt8) (e₁ e₂ : List (KeccakState × KeccakState)),
      Couples M δ (fun L₁ L₂ ↦ AbsorbAlike M δ L₁ L₂ s₁ s₂ e₁ e₂)
        ((KeccakHash.absorbWith Zk.reserveLogged n s₁ d).run e₁)
        ((KeccakHash.absorbWith Zk.reserveLogged n s₂ d).run e₂)
        fun r₁ r₂ L₁ L₂ ↦ AbsorbAlike M δ L₁ L₂ r₁.1 r₂.1 r₁.2 r₂.2
  | 0, s₁, s₂, d, e₁, e₂ => reserveLogged hδ _ _ s₁ s₂ e₁ e₂ fun h ↦ by subst h; rfl
  | n + 1, s₁, s₂, d, e₁, e₂ => by
    simp only [KeccakHash.absorbWith, absorbBlockWith, StateT.run_bind]
    exact (reserveLogged hδ _ _ s₁ s₂ e₁ e₂ fun h ↦ by subst h; rfl).bind fun r₁ r₂ ↦
      absorbWith hδ n r₁.1 r₂.1 _ r₁.2 r₂.2

/-- **The hash of a leaf**: one digest, the edges alike. -/
private theorem leaf (hδ : ∀ j (hj : j < 25), j < 4 → δ[j] = 0) (d : List UInt8) :
    Couples M δ (fun _ _ ↦ True) ((KeccakHash.keccak256With Zk.reserveLogged d).run [])
      ((KeccakHash.keccak256With Zk.reserveLogged d).run [])
      fun r₁ r₂ L₁ L₂ ↦ r₁.1 = r₂.1 ∧ EdgesAlike M δ L₁ L₂ r₁.2 r₂.2 := by
  simp only [KeccakHash.keccak256With, StateT.run_bind, StateT.run_pure]
  refine ((absorbWith hδ _ _ _ d [] []).mono (fun _ _ _ ↦ .inl ⟨rfl, rfl, by simp [EdgesHeld]⟩)
    fun _ _ _ _ h ↦ h).bind fun r₁ r₂ ↦ pure fun L₁ L₂ h ↦ ?_
  rcases h with ⟨h, he, hh⟩ | ⟨hs, A, B₁, B₂, x₁, x₂, y, h₁, h₂, hh, hm⟩
  · exact ⟨by rw [h], .inl ⟨he, hh⟩⟩
  · refine ⟨?_, .inr ⟨A, B₁, B₂, x₁, x₂, y, h₁, h₂, hh, hm⟩⟩
    rcases hs with h | h
    · rw [h]
    · simp only [h, lane_shiftState hδ _ (show 0 < 4 by omega),
        lane_shiftState hδ _ (show 1 < 4 by omega), lane_shiftState hδ _ (show 2 < 4 by omega),
        lane_shiftState hδ _ (show 3 < 4 by omega)]

end Couples

private theorem logMono_forall₂_edgesAlike (e₁ e₂ : List (List (KeccakState × KeccakState))) :
    LogMono fun L₁ L₂ ↦ List.Forall₂ (EdgesAlike M δ L₁ L₂) e₁ e₂ :=
  fun _ _ _ _ h p₁ p₂ ↦ h.imp fun _ _ h ↦ logMono_edgesAlike M δ _ _ _ _ _ _ h p₁ p₂

namespace Couples

variable {M δ} {α β γ ε : Type}

private theorem of_imp {P : ZkLog → ZkLog → Prop} {c : Prop} {g₁ : ZkComp α} {g₂ : ZkComp β}
    {Q : α → β → ZkLog → ZkLog → Prop} (hc : ∀ L₁ L₂, P L₁ L₂ → c)
    (h : c → Couples M δ P g₁ g₂ Q) : Couples M δ P g₁ g₂ Q :=
  fun s₁ s₂ hs hp ↦ h (hc _ _ hp) s₁ s₂ hs hp

private theorem or {P₁ P₂ : ZkLog → ZkLog → Prop} {g₁ : ZkComp α} {g₂ : ZkComp β}
    {Q : α → β → ZkLog → ZkLog → Prop} (h₁ : Couples M δ P₁ g₁ g₂ Q)
    (h₂ : Couples M δ P₂ g₁ g₂ Q) : Couples M δ (fun L₁ L₂ ↦ P₁ L₁ L₂ ∨ P₂ L₁ L₂) g₁ g₂ Q :=
  fun s₁ s₂ hs hp ↦ hp.elim (h₁ s₁ s₂ hs) (h₂ s₁ s₂ hs)

private theorem «exists» {W : Type} {P : W → ZkLog → ZkLog → Prop} {g₁ : ZkComp α} {g₂ : ZkComp β}
    {Q : α → β → ZkLog → ZkLog → Prop} (h : ∀ w, Couples M δ (P w) g₁ g₂ Q) :
    Couples M δ (fun L₁ L₂ ↦ ∃ w, P w L₁ L₂) g₁ g₂ Q :=
  fun s₁ s₂ hs ⟨w, hp⟩ ↦ h w s₁ s₂ hs hp

/-- **The same list mapped by coupled parts.** -/
private theorem mapM {f : γ → ZkComp α} {R : α → α → ZkLog → ZkLog → Prop}
    (hR : ∀ a b, LogMono (R a b))
    (hf : ∀ c, Couples M δ (fun _ _ ↦ True) (f c) (f c) R) :
    ∀ l : List γ, Couples M δ (fun _ _ ↦ True) (l.mapM f) (l.mapM f)
      fun as bs L₁ L₂ ↦ List.Forall₂ (fun a b ↦ R a b L₁ L₂) as bs
  | [] => pure fun _ _ _ ↦ .nil
  | c :: l => by
    rw [List.mapM_cons]
    exact (hf c).bind fun a b ↦ ((((mapM hR hf l).frame (hR a b)).mono
      (fun _ _ h ↦ ⟨trivial, h⟩) fun _ _ _ _ h ↦ h).bind fun as bs ↦
        pure fun _ _ h ↦ .cons h.2 h.1)

/-- **The same list with coupled parts for each element.** -/
private theorem forM {f₁ f₂ : γ → ZkComp Unit} {P : ZkLog → ZkLog → Prop}
    (hf : ∀ c, Couples M δ P (f₁ c) (f₂ c) fun _ _ ↦ P) :
    ∀ l : List γ, Couples M δ P (l.forM f₁) (l.forM f₂) fun _ _ ↦ P
  | [] => pure fun _ _ h ↦ h
  | c :: l => (hf c).bind fun _ _ ↦ forM hf l

private theorem discard_install (x y : KeccakState) :
    discard (zkAsk (.install x y)) = (fun _ ↦ ()) <$> zkAsk (.install x y) := by
  simp [discard, Functor.mapConst]

private theorem forM_cons (a : γ) (l : List γ) (f : γ → ZkComp Unit) :
    (a :: l).forM f = f a >>= fun _ ↦ l.forM f := rfl

private theorem forM_append (l₁ l₂ : List γ) (f : γ → ZkComp Unit) :
    (l₁ ++ l₂).forM f = l₁.forM f >>= fun _ ↦ l₂.forM f := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp [List.forM_cons]

/-- **The installations of edges that both logs hold.** -/
private theorem forM_held {F : ZkLog → ZkLog → Prop} (hF : LogMono F) :
    ∀ l : List (KeccakState × KeccakState),
      Couples M δ (fun L₁ L₂ ↦ EdgesHeld L₁ L₂ l ∧ F L₁ L₂)
        (l.forM fun (x, y) ↦ discard (zkAsk (.install x y)))
        (l.forM fun (x, y) ↦ discard (zkAsk (.install x y))) fun _ _ ↦ F
  | [] => pure fun _ _ h ↦ h.2
  | (x, y) :: l => by
    change Couples M δ _ (discard (zkAsk (.install x y)) >>= fun _ ↦ _)
      (discard (zkAsk (.install x y)) >>= fun _ ↦ _) _
    rw [discard_install]
    refine ((install x y (P := fun L₁ L₂ ↦ EdgesHeld L₁ L₂ ((x, y) :: l) ∧ F L₁ L₂)
      fun _ _ h ↦ h.1 _ List.mem_cons_self).map (fun _ ↦ ()) (fun _ ↦ ())).bind fun _ _ ↦
      (forM_held hF l).mono ?_ fun _ _ _ _ h ↦ h
    rintro L₁ L₂ ⟨_, _, -, -, -, L₁₀, L₂₀, ⟨hh, hf⟩, rfl, rfl⟩
    exact ⟨logMono_edgesHeld _ _ _ _ _ (fun d hd ↦ hh d (List.mem_cons_of_mem _ hd))
      (List.prefix_append _ _) (List.prefix_append _ _),
      hF _ _ _ _ hf (List.prefix_append _ _) (List.prefix_append _ _)⟩

/-- **The installation of a leaf** with edges alike: the same installations, or the runs part at
the edge of tree call `M`. -/
private theorem installLeaf {F : ZkLog → ZkLog → Prop} (hF : LogMono F)
    (e₁ e₂ : List (KeccakState × KeccakState)) :
    Couples M δ (fun L₁ L₂ ↦ EdgesAlike M δ L₁ L₂ e₁ e₂ ∧ F L₁ L₂)
      (e₁.reverse.forM fun (x, y) ↦ discard (zkAsk (.install x y)))
      (e₂.reverse.forM fun (x, y) ↦ discard (zkAsk (.install x y))) fun _ _ ↦ F := by
  refine (or (P₁ := fun L₁ L₂ ↦ (e₁ = e₂ ∧ EdgesHeld L₁ L₂ e₁) ∧ F L₁ L₂)
    (P₂ := fun L₁ L₂ ↦ ∃ A B₁ B₂ x₁ x₂ y, (e₁ = B₁ ++ (x₁, y) :: A ∧
      e₂ = B₂ ++ (x₂, shiftState δ y) :: A ∧ EdgesHeld L₁ L₂ A ∧
      (treeCalls L₁)[M]? = some (x₁, y)) ∧ F L₁ L₂) ?_ ?_).mono
    (fun _ _ h ↦ h.1.imp (fun h' ↦ ⟨h', h.2⟩)
      fun ⟨A, B₁, B₂, x₁, x₂, y, h'⟩ ↦ ⟨A, B₁, B₂, x₁, x₂, y, h', h.2⟩) fun _ _ _ _ h ↦ h
  · refine of_imp (fun _ _ h ↦ h.1.1) fun he ↦ ?_
    subst he
    exact (forM_held hF _).mono (fun _ _ h ↦ ⟨fun d hd ↦ h.1.2 d (List.mem_reverse.mp hd), h.2⟩)
      fun _ _ _ _ h ↦ h
  · refine Couples.exists fun A ↦ Couples.exists fun B₁ ↦ Couples.exists fun B₂ ↦
      Couples.exists fun x₁ ↦ Couples.exists fun x₂ ↦ Couples.exists fun y ↦ ?_
    refine of_imp (fun _ _ h ↦ h.1.1) fun h₁ ↦ of_imp (fun _ _ h ↦ h.1.2.1) fun h₂ ↦ ?_
    subst h₁ h₂
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [forM_append, forM_append]
    have hM : LogMono fun L₁ (_ : ZkLog) ↦ (treeCalls L₁)[M]? = some (x₁, y) :=
      fun _ _ _ _ h p₁ _ ↦ getElem?_treeCalls_mono p₁ h
    refine ((forM_held hM _).mono (fun _ _ h ↦ ⟨fun d hd ↦ h.1.2.2.1 d (List.mem_reverse.mp hd),
      h.1.2.2.2⟩) fun _ _ _ _ h ↦ h).bind fun _ _ ↦ ?_
    rw [forM_cons, forM_cons, discard_install, discard_install]
    exact ((install_parted (Q := fun _ _ _ _ ↦ False) fun _ _ h ↦ ⟨x₁, h⟩).map _ _).bind
      fun _ _ ↦ of_false.mono (fun _ _ ⟨_, _, _, _, h⟩ ↦ h) fun _ _ _ _ h ↦ h

/-- **The installation of the opened leaves** of edges alike. -/
private theorem zkInstall (height : ℕ) (positions : List ℕ)
    (edges₁ edges₂ : List (List (KeccakState × KeccakState))) :
    Couples M δ (fun L₁ L₂ ↦ List.Forall₂ (EdgesAlike M δ L₁ L₂) edges₁ edges₂)
      (Zk.zkInstall height edges₁ positions) (Zk.zkInstall height edges₂ positions)
      fun _ _ L₁ L₂ ↦ List.Forall₂ (EdgesAlike M δ L₁ L₂) edges₁ edges₂ := by
  unfold Zk.zkInstall
  refine forM (fun v ↦ (installLeaf (logMono_forall₂_edgesAlike M δ edges₁ edges₂) _ _).mono
    (fun L₁ L₂ h ↦ ⟨?_, h⟩) fun _ _ _ _ h ↦ h) _
  have hnil : EdgesAlike M δ L₁ L₂ [] [] := .inl ⟨rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
  induction h generalizing v with
  | nil => exact hnil
  | cons hab _ ih =>
    cases v with
    | zero => exact hab
    | succ v => exact ih v

private theorem forall₂_fst_snd {α : Type} {R : List (KeccakState × KeccakState) →
    List (KeccakState × KeccakState) → Prop} {l₁ l₂ : List (α × List (KeccakState × KeccakState))}
    (h : List.Forall₂ (fun a b ↦ a.1 = b.1 ∧ R a.2 b.2) l₁ l₂) :
    l₁.map (·.1) = l₂.map (·.1) ∧ List.Forall₂ R (l₁.map (·.2)) (l₂.map (·.2)) := by
  induction h with
  | nil => exact ⟨rfl, .nil⟩
  | cons hab _ ih => exact ⟨by simp [hab.1, ih.1], .cons hab.2 ih.2⟩

/-- **A tree**: the same tree, the edges of its leaves alike. -/
private theorem reservedTree (hδ : ∀ j (hj : j < 25), j < 4 → δ[j] = 0) (height : ℕ) (word : Word) :
    Couples M δ (fun _ _ ↦ True) (Zk.reservedTree height word) (Zk.reservedTree height word)
      fun r₁ r₂ L₁ L₂ ↦ r₁.1 = r₂.1 ∧ List.Forall₂ (EdgesAlike M δ L₁ L₂) r₁.2 r₂.2 := by
  unfold Zk.reservedTree
  refine (mapM (R := fun (a b : Digest256 × List (KeccakState × KeccakState)) L₁ L₂ ↦
      a.1 = b.1 ∧ EdgesAlike M δ L₁ L₂ a.2 b.2)
    (fun a b _ _ _ _ h p₁ p₂ ↦ ⟨h.1, logMono_edgesAlike M δ _ _ _ _ _ _ h.2 p₁ p₂⟩)
    (fun _ ↦ leaf hδ _) _).bind fun leaves₁ leaves₂ ↦ ?_
  refine of_imp (fun _ _ h ↦ (forall₂_fst_snd h).1) fun heq ↦ ?_
  rw [heq]
  have hF : LogMono fun L₁ L₂ ↦ List.Forall₂ (fun a b ↦ a.1 = b.1 ∧
      EdgesAlike M δ L₁ L₂ a.2 b.2) leaves₁ leaves₂ :=
    fun _ _ _ _ h p₁ p₂ ↦ h.imp fun _ _ h ↦ ⟨h.1, logMono_edgesAlike M δ _ _ _ _ _ _ h.2 p₁ p₂⟩
  exact (((of_plain (P := fun _ _ ↦ True) (LogsAs.levelsM_zkCall _ _)
    fun _ _ _ _ _ ↦ trivial).frame hF).mono (fun _ _ h ↦ ⟨trivial, h⟩) fun _ _ _ _ h ↦ h).bind
    fun _ _ ↦ pure fun _ _ h ↦ ⟨by rw [h.1.1], (forall₂_fst_snd h.2).2⟩

/-- **A part with coins and calls only, then coupled parts.** -/
private theorem plain_bind {P : ZkLog → ZkLog → Prop} (hP : LogMono P) {g : ZkComp α}
    (hg : LogsAs g fun _ ↦ Plain) {f₁ : α → ZkComp β} {f₂ : α → ZkComp γ}
    {Q : β → γ → ZkLog → ZkLog → Prop} (hf : ∀ a, Couples M δ P (f₁ a) (f₂ a) Q) :
    Couples M δ P (g >>= f₁) (g >>= f₂) Q :=
  (of_plain hg fun _ _ _ h _ ↦ hP _ _ _ _ h (List.prefix_append _ _)
    (List.prefix_append _ _)).bind fun a _ ↦
    of_imp (fun _ _ h ↦ h.1) fun hab ↦ hab ▸ (hf a).mono (fun _ _ h ↦ h.2) fun _ _ _ _ h ↦ h

/-- **Equal values, then a function of them.** -/
private theorem bind_pure_eq {P : ZkLog → ZkLog → Prop} {g₁ g₂ : ZkComp α} (k : α → β)
    (h : Couples M δ P g₁ g₂ fun a b _ _ ↦ a = b) :
    Couples M δ P (g₁ >>= fun r ↦ Pure.pure (k r)) (g₂ >>= fun r ↦ Pure.pure (k r))
      fun a b _ _ ↦ a = b :=
  h.bind fun _ _ ↦ pure fun _ _ h ↦ h ▸ rfl

private theorem option_rel_imp {α β : Type} {R R' : α → β → Prop} {a : Option α} {b : Option β}
    (h : Option.Rel R a b) (hR : ∀ x y, R x y → R' x y) : Option.Rel R' a b := by
  cases h with
  | none => exact .none
  | some h => exact .some (hR _ _ h)

private theorem option_rel_some {α β : Type} {R : α → β → Prop} {a : α} {b : β}
    (h : Option.Rel R (some a) (some b)) : R a b := by
  cases h with
  | some h => exact h

end Couples

/-- **The committed trees of the two runs**: the same trees and rows, the edges alike. -/
private def CommitsAlike (L₁ L₂ : ZkLog)
    (cs₁ cs₂ : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ)) : Prop :=
  List.Forall₂ (fun c₁ c₂ ↦ c₁.1.1 = c₂.1.1 ∧ c₁.2 = c₂.2 ∧
    List.Forall₂ (EdgesAlike M δ L₁ L₂) c₁.1.2 c₂.1.2) cs₁ cs₂

private theorem logMono_commitsAlike
    (cs₁ cs₂ : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ)) :
    LogMono fun L₁ L₂ ↦ CommitsAlike M δ L₁ L₂ cs₁ cs₂ :=
  fun _ _ _ _ h p₁ p₂ ↦ h.imp fun _ _ h ↦ ⟨h.1, h.2.1,
    logMono_forall₂_edgesAlike M δ _ _ _ _ _ _ h.2.2 p₁ p₂⟩

namespace Couples

variable {M δ}

/-- **The run of the honest program** from committed trees alike: one transcript. -/
private theorem zkRunFrom (hδ : ∀ j (hj : j < 25), j < 4 → δ[j] = 0) (stop : List E → Bool)
    (fuel : ℕ) {α β : Type} : ∀ (P : PcsProgram α) (S : Option (Script β)) (sp : Sponge)
      (samples : List E) (cs₁ cs₂ : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ)),
      Couples M δ (fun L₁ L₂ ↦ CommitsAlike M δ L₁ L₂ cs₁ cs₂)
        (Zk.zkRunFrom stop fuel P S sp samples cs₁) (Zk.zkRunFrom stop fuel P S sp samples cs₂)
        fun r₁ r₂ _ _ ↦ r₁ = r₂
  | .ret _, _, _, _, _, _ => pure fun _ _ _ ↦ rfl
  | .fail, _, _, _, _, _ => pure fun _ _ _ ↦ rfl
  | .read k, S, sp, samples, cs₁, cs₂ =>
    plain_bind (logMono_commitsAlike M δ _ _) (LogsAs.absorb_zkCall _ _ _) fun _ ↦
      bind_pure_eq _ (zkRunFrom hδ stop fuel _ _ _ _ _ _)
  | .sample k, S, sp, samples, cs₁, cs₂ => by
    refine plain_bind (logMono_commitsAlike M δ _ _) (LogsAs.squeeze_zkCall _) fun r ↦ ?_
    split
    · exact pure fun _ _ _ ↦ rfl
    · exact zkRunFrom hδ stop fuel _ _ _ _ _ _
  | .grind bits k, S, sp, samples, cs₁, cs₂ => by
    refine plain_bind (logMono_commitsAlike M δ _ _) (LogsAs.findNonceM_zkCall _ _ _)
      fun o ↦ ?_
    rcases o with _ | n
    · exact pure fun _ _ _ ↦ rfl
    · exact plain_bind (logMono_commitsAlike M δ _ _) (LogsAs.absorbNonce_zkCall _ _) fun _ ↦
        bind_pure_eq _ (zkRunFrom hδ stop fuel _ _ _ _ _ _)
  | .commit ht _ row k, S, sp, samples, cs₁, cs₂ => by
    simp only [Zk.zkRunFrom]
    refine (((reservedTree hδ ht (Script.wordOf S)).frame (logMono_commitsAlike M δ cs₁ cs₂)).mono
      (fun _ _ h ↦ ⟨trivial, h⟩) fun _ _ _ _ h ↦ h).bind fun p₁ p₂ ↦ ?_
    refine of_imp (fun _ _ h ↦ h.1.1) fun htree ↦ ?_
    obtain ⟨tree, edges₁⟩ := p₁
    obtain ⟨tree₂, edges₂⟩ := p₂
    dsimp only at htree ⊢
    subst htree
    have hP : LogMono fun L₁ L₂ ↦ CommitsAlike M δ L₁ L₂ (cs₁ ++ [((tree, edges₁), row)])
        (cs₂ ++ [((tree, edges₂), row)]) := logMono_commitsAlike M δ _ _
    refine (plain_bind hP (LogsAs.absorb_zkCall _ _ _) fun _ ↦
      plain_bind hP (LogsAs.absorb_zkCall _ _ _) fun _ ↦
        bind_pure_eq _ (zkRunFrom hδ stop fuel _ _ _ _ _ _)).mono ?_ fun _ _ _ _ h ↦ h
    rintro L₁ L₂ ⟨⟨-, he⟩, hc⟩
    exact List.rel_append hc (.cons ⟨rfl, rfl, he⟩ .nil)
  | .query i ps _ k, S, sp, samples, cs₁, cs₂ => by
    simp only [Zk.zkRunFrom]
    refine of_imp (c := Option.Rel (fun c₁ c₂ ↦ c₁.1.1 = c₂.1.1 ∧ c₁.2 = c₂.2) cs₁[i]? cs₂[i]?)
      (fun _ _ h ↦ option_rel_imp (h.getElem? i) fun _ _ h ↦ ⟨h.1, h.2.1⟩) fun hi ↦ ?_
    have hedges : ∀ c₁ c₂, cs₁[i]? = some c₁ → cs₂[i]? = some c₂ → ∀ L₁ L₂,
        CommitsAlike M δ L₁ L₂ cs₁ cs₂ → List.Forall₂ (EdgesAlike M δ L₁ L₂) c₁.1.2 c₂.1.2 := by
      intro c₁ c₂ h₁ h₂ L₁ L₂ h
      have := h.getElem? i
      rw [h₁, h₂] at this
      exact option_rel_some this |>.2.2
    revert hi hedges
    cases cs₁[i]? with
    | none =>
      cases cs₂[i]? with
      | none => exact fun _ _ ↦ pure fun _ _ _ ↦ rfl
      | some _ => exact fun hi ↦ by cases hi
    | some c₁ =>
      cases cs₂[i]? with
      | none => exact fun hi ↦ by cases hi
      | some c₂ =>
      intro hi hedges
      obtain ⟨⟨tree₁, edges₁⟩, row₁⟩ := c₁
      obtain ⟨⟨tree₂, edges₂⟩, row₂⟩ := c₂
      obtain ⟨htree, hrow⟩ := option_rel_some hi
      dsimp only at htree hrow
      subst htree hrow
      exact (((zkInstall _ _ edges₁ edges₂).frame (logMono_commitsAlike M δ cs₁ cs₂)).mono
        (fun L₁ L₂ h ↦ ⟨hedges _ _ rfl rfl L₁ L₂ h, h⟩) fun _ _ _ _ h ↦ h).bind fun _ _ ↦
        bind_pure_eq _ ((zkRunFrom hδ stop fuel _ _ _ _ _ _).mono (fun _ _ h ↦ h.2)
          fun _ _ _ _ h ↦ h)

end Couples

namespace Couples

variable {M δ}

private theorem logMono_true : LogMono fun _ _ ↦ True := fun _ _ _ _ _ _ _ ↦ trivial

/-- **The commitment**: the same committed state, the edges alike. -/
private theorem zkCommit (hδ : ∀ j (hj : j < 25), j < 4 → δ[j] = 0) (shape : Shape)
    (words : Vector K (2 ^ shape.n)) (r : LaneRandomness K) :
    Couples M δ (fun _ _ ↦ True) (Zk.zkCommit shape words r)
      (Zk.zkCommit shape words r)
      fun c₁ c₂ L₁ L₂ ↦ Option.Rel (fun a b ↦ a.1 = b.1 ∧
        List.Forall₂ (EdgesAlike M δ L₁ L₂) a.2 b.2) c₁ c₂ := by
  unfold Zk.zkCommit
  split
  · split
    · exact pure fun _ _ _ ↦ .none
    · refine (reservedTree hδ _ _).bind fun p₁ p₂ ↦ ?_
      refine of_imp (fun _ _ h ↦ h.1) fun htree ↦ ?_
      obtain ⟨tree, edges₁⟩ := p₁
      obtain ⟨tree₂, edges₂⟩ := p₂
      dsimp only at htree ⊢
      subst htree
      refine (plain_bind (logMono_forall₂_edgesAlike M δ edges₁ edges₂)
        (LogsAs.oodPointsWith_zkCall _ _) fun q ↦ ?_).mono (fun _ _ h ↦ h.2)
          fun _ _ _ _ h ↦ h
      obtain ⟨z0, z1⟩ := q
      exact pure fun _ _ h ↦ .some ⟨rfl, h⟩
  · exact pure fun _ _ _ ↦ .none

/-- **The opening** from the same committed words and edges alike: one proof. -/
private theorem zkOpen (hδ : ∀ j (hj : j < 25), j < 4 → δ[j] = 0) {shape : Shape}
    (s : Committed shape) (edges₁ edges₂ : List (List (KeccakState × KeccakState)))
    (point : Vector E shape.n) (coins : List SwitchRandomness) (fuel : ℕ) :
    Couples M δ (fun L₁ L₂ ↦ List.Forall₂ (EdgesAlike M δ L₁ L₂) edges₁ edges₂)
      (Zk.zkOpen s edges₁ point coins fuel) (Zk.zkOpen s edges₂ point coins fuel)
      fun a b _ _ ↦ a = b := by
  unfold Zk.zkOpen
  split
  · split
    · exact pure fun _ _ _ ↦ rfl
    · have hP := logMono_forall₂_edgesAlike M δ edges₁ edges₂
      refine plain_bind hP (LogsAs.oodPointsWith_zkCall _ _) fun q ↦ ?_
      obtain ⟨z0, z1⟩ := q
      refine plain_bind hP (LogsAs.claimSeedWith_zkCall _ _ _) fun seed ↦ ?_
      refine ((zkRunFrom hδ _ _ _ _ _ _ [((s.tree, edges₁), _)] [((s.tree, edges₂), _)]).mono
        (fun _ _ h ↦ .cons ⟨rfl, rfl, h⟩ .nil)
        fun _ _ _ _ h ↦ h).bind fun r₁ r₂ ↦ of_imp (fun _ _ h ↦ h) fun hr ↦ ?_
      subst hr
      rcases r₁ with _ | proof
      · exact pure fun _ _ _ ↦ rfl
      · refine (plain_bind (P := fun _ _ ↦ True) logMono_true (LogsAs.run_zkCall _ _)
          fun o ↦ ?_).mono (fun _ _ _ ↦ trivial) fun _ _ _ _ h ↦ h
        rcases o with _ | ⟨betas, _⟩
        · exact pure fun _ _ _ ↦ rfl
        · exact pure fun _ _ _ ↦ rfl
  · exact pure fun _ _ _ ↦ rfl

/-- **The real game after the words of the adversary**: one bit and shape. -/
private theorem sizedTail (hδ : ∀ j (hj : j < 25), j < 4 → δ[j] = 0)
    (adversary : ZeroKnowledgeAdversary) (choice : CompletenessChoice)
    (state : adversary.State) :
    Couples M δ (fun _ _ ↦ True) (sizedTail adversary choice state)
      (sizedTail adversary choice state)
      fun a b _ _ ↦ a = b := by
  unfold Zk.sizedTail
  refine plain_bind logMono_true (LogsAs.toZkComp _) fun r ↦ ?_
  refine (zkCommit hδ _ _ _).bind fun c₁ c₂ ↦ ?_
  refine of_imp (fun _ _ h ↦ (option_rel_imp h fun a b h ↦ h.1)) fun hc ↦ ?_
  have hmap : c₁.map (·.1.commitment) = c₂.map (·.1.commitment) := by
    cases hc with
    | none => rfl
    | some h => simp [h]
  dsimp only
  rw [hmap]
  have hP : LogMono fun L₁ L₂ ↦ Option.Rel (fun a b ↦ a.1 = b.1 ∧
      List.Forall₂ (EdgesAlike M δ L₁ L₂) a.2 b.2) c₁ c₂ := by
    intro L₁ L₂ L₁' L₂' h p₁ p₂
    exact option_rel_imp h fun a b h ↦ ⟨h.1,
      logMono_forall₂_edgesAlike M δ _ _ _ _ _ _ h.2 p₁ p₂⟩
  refine plain_bind hP (LogsAs.toZkComp _) fun q ↦ ?_
  obtain ⟨point, state⟩ := q
  dsimp only
  have hend : ∀ (P : ZkLog → ZkLog → Prop) proof, Couples M δ P
      (toZkComp (adversary.distinguish state proof) >>= fun bit ↦ Pure.pure (bit, choice.shape))
      (toZkComp (adversary.distinguish state proof) >>= fun bit ↦ Pure.pure (bit, choice.shape))
      fun a b _ _ ↦ a = b := fun P proof ↦
    (plain_bind (P := fun _ _ ↦ True) logMono_true (LogsAs.toZkComp _)
      fun _ ↦ pure fun _ _ _ ↦ rfl).mono (fun _ _ _ ↦ trivial) fun _ _ _ _ h ↦ h
  revert hc hP
  cases c₁ with
  | none =>
    cases c₂ with
    | none => exact fun _ _ ↦ by simpa using hend _ none
    | some _ => exact fun hc ↦ by cases hc
  | some a₁ =>
    cases c₂ with
    | none => exact fun hc ↦ by cases hc
    | some a₂ =>
    intro _ hP
    obtain ⟨committed, edges₁⟩ := a₁
    obtain ⟨committed₂, edges₂⟩ := a₂
    refine of_imp (fun _ _ h ↦ (option_rel_some h).1) fun hcom ↦ ?_
    dsimp only at hcom ⊢
    subst hcom
    refine plain_bind hP (LogsAs.toZkComp _) fun _ ↦ ((zkOpen hδ _ _ _ _ _ _).mono
      (fun _ _ h ↦ (option_rel_some h).2) fun _ _ _ _ h ↦ h).bind fun p₁ p₂ ↦ ?_
    refine of_imp (fun _ _ h ↦ h) fun hp ↦ ?_
    subst hp
    exact hend _ p₁
end Couples

/-! ## The coupled logs of the game -/

private theorem coupledState_nil : CoupledState M δ ([], []) ([], []) :=
  ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil,
    ⟨rfl, rfl, fun _ ↦ Iff.rfl⟩, .nil, .inl (Nat.zero_le _)⟩

/-- **Two coupled logs of the game**: one shape, and the logs part or stay alike, with tree call
`M` not made or shifted. -/
private theorem relTriple_loggedZkRun (hδ : ∀ j (hj : j < 25), j < 4 → δ[j] = 0)
    (adversary : ZeroKnowledgeAdversary) :
    RelTriple (loggedZkRun adversary) (loggedZkRun adversary) fun z₁ z₂ ↦ z₁.1.2 = z₂.1.2 ∧
      (Parted M δ z₁.2 z₂.2 ∨ (List.Forall₂ EntryAlike z₁.2 z₂.2 ∧
        ((treeCalls z₁.2).length ≤ M ∨ ShiftedAt M δ z₁.2 z₂.2))) := by
  rw [loggedZkRun, loggedIdealRun, sizedZkGame, simulateQ_bind, StateT.run_bind]
  refine relTriple_map (relTriple_bind (relTriple_and_support (relTriple_plain M δ _ _ _
    (coupledState_nil M δ) fun z hz ↦ LogsAs.toZkComp _ _ _ z hz)) fun p₁ p₂ hp ↦ ?_)
  obtain ⟨⟨heq, hs, -⟩, -, -⟩ := hp
  obtain ⟨a, s₁⟩ := p₁
  obtain ⟨a₂, s₂⟩ := p₂
  dsimp only at heq hs ⊢
  subst heq
  refine relTriple_post_mono (relTriple_and_support
    (Couples.sizedTail hδ adversary a.1.1 a.2 s₁ s₂ hs trivial)) ?_
  rintro z₁ z₂ ⟨h, hz₁, hz₂⟩
  refine ⟨(shape_of_mem_support _ _ _ hz₁).trans (shape_of_mem_support _ _ _ hz₂).symm, ?_⟩
  rcases h with h | ⟨-, -, -, -, hf, hm⟩
  · exact .inl h
  · exact .inr ⟨hf, hm⟩

private theorem digestRecord_visiblePrefix (L : ZkLog) (k : ℕ) :
    digestRecord (visiblePrefix L k) = ((publicRecord L).map PublicEntry.digestLabel).take k := by
  rw [digestRecord, publicRecord_visiblePrefix, List.map_take]

private theorem map_digestLabel_eq {L₁ L₂ : ZkLog} (h : List.Forall₂ EntryAlike L₁ L₂) :
    (publicRecord L₁).map PublicEntry.digestLabel =
      (publicRecord L₂).map PublicEntry.digestLabel := by
  induction h with
  | nil => rfl
  | @cons e₁ e₂ L₁ L₂ he _ ih =>
    simp only [publicRecord, List.filterMap_cons] at ih ⊢
    unfold EntryAlike at he
    cases h₁ : publicEntry e₁ <;> cases h₂ : publicEntry e₂ <;> simp_all

private theorem take_of_prefix {α : Type} {A B : List α} (h : A <+: B) {k : ℕ} (hk : k ≤ A.length) :
    B.take k = A.take k := by
  rw [List.prefix_iff_eq_take.mp h, List.take_take, min_eq_left hk]

private theorem prefix_take_of_prefix {α : Type} {A B : List α} (h : A <+: B) {k : ℕ}
    (hk : A.length ≤ k) : A <+: B.take k := by
  obtain ⟨C, rfl⟩ := h
  rw [List.take_append, List.take_of_length_le hk]
  exact List.prefix_append _ _

private theorem publicRecord_prefix {A B : ZkLog} (h : A <+: B) :
    publicRecord A <+: publicRecord B :=
  h.filterMap _

/-- **The second log of a coupling** has the record with digests of the first and its label `M`
shifted, at a prefix that leaves the leaf of tree call `M` hidden. -/
private theorem shifted_of_coupled {shape : Shape} {k i v b height count : ℕ}
    (hS : (treeShapes shape)[i]? = some (height, count)) (hv : v < 2 ^ height) (hb : b < count)
    {L₁ L₂ : ZkLog} {h : List PublicEntry} {y : KeccakState}
    (hc : Parted (treeCallIndex shape i v b) δ L₁ L₂ ∨ (List.Forall₂ EntryAlike L₁ L₂ ∧
      ((treeCalls L₁).length ≤ treeCallIndex shape i v b ∨
        ShiftedAt (treeCallIndex shape i v b) δ L₁ L₂)))
    (hD : digestRecord (visiblePrefix L₁ k) = h)
    (hhid : LeafHidden shape (publicRecord (visiblePrefix L₁ k)) i v)
    (hy : ((treeCalls L₁)[treeCallIndex shape i v b]?).map Prod.snd = some y) :
    digestRecord (visiblePrefix L₂ k) = h ∧
      ((treeCalls L₂)[treeCallIndex shape i v b]?).map Prod.snd = some (shiftState δ y) := by
  set m := treeCallIndex shape i v b
  obtain ⟨⟨x₀, y₀⟩, hy₀, rfl⟩ := Option.map_eq_some_iff.mp hy
  have hlt : m < (treeCalls L₁).length := (List.getElem?_eq_some_iff.mp hy₀).1
  rcases hc with ⟨P₁, P₂, x₁, x, y', b', e, hp₁, hp₂, hf, hm, hsh⟩ | ⟨hf, hm⟩
  · have hy' : y' = y₀ := by
      have := getElem?_treeCalls_mono ((List.prefix_append _ _).trans hp₁) hm
      rw [hy₀] at this
      cases this
      rfl
    subst hy'
    have hk : k ≤ (publicRecord P₁).length := by
      by_contra hk
      have hpre : publicRecord P₁ ++ [.install x y'] <+: (publicRecord L₁).take k := by
        have h₁ := publicRecord_prefix hp₁
        simp only [publicRecord, List.filterMap_append, List.filterMap_cons, publicEntry,
          List.filterMap_nil] at h₁
        refine prefix_take_of_prefix h₁ ?_
        simp only [List.length_append, List.length_singleton]
        exact Nat.lt_of_not_le hk
      rw [publicRecord_visiblePrefix] at hhid
      have hmem : PublicEntry.install x y' ∈ (publicRecord L₁).take k :=
        hpre.subset (List.mem_append_right _ (List.mem_singleton_self _))
      have hlab : treeCallAt shape (recordLabels ((publicRecord L₁).take k)) i v b = some y' := by
        have h₁ : (recordLabels (publicRecord P₁))[m]? = some y' := by
          rw [recordLabels_publicRecord, List.getElem?_map, hm]
          rfl
        have h₂ : recordLabels (publicRecord P₁) <+: recordLabels ((publicRecord L₁).take k) :=
          ((List.prefix_append _ _).trans hpre).filterMap _
        simp only [treeCallAt, hS, hv, hb, and_self, ite_true]
        obtain ⟨t, ht⟩ := h₂
        rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h₁).1]
        exact h₁
      exact hhid b y' hlab x hmem
    have hmap := map_digestLabel_eq hf
    have hlen : (publicRecord P₁).length = (publicRecord P₂).length := by
      simpa using congrArg List.length hmap
    refine ⟨?_, ?_⟩
    · rw [← hD, digestRecord_visiblePrefix, digestRecord_visiblePrefix,
        take_of_prefix ((publicRecord_prefix ((List.prefix_append _ _).trans hp₁)).map _)
          (by simpa using hk),
        take_of_prefix ((publicRecord_prefix ((List.prefix_append _ _).trans hp₂)).map _)
          (by simpa [← hlen] using hk), hmap]
    · obtain ⟨x₁', x₂', y'', h₁, h₂⟩ := hsh
      rw [hm] at h₁
      cases h₁
      rw [getElem?_treeCalls_mono ((List.prefix_append _ _).trans hp₂) h₂]
      rfl
  · refine ⟨by rw [← hD, digestRecord_visiblePrefix, digestRecord_visiblePrefix,
      map_digestLabel_eq hf], ?_⟩
    obtain ⟨x₁, x₂, y', h₁, h₂⟩ := hm.resolve_left (by omega)
    rw [hy₀] at h₁
    cases h₁
    rw [h₂]
    rfl

/-! ## The bound -/

/-- **The shift bound on the label of tree call `M`** of a hidden leaf: the event `φ` on the label
has at most the probability of the record with `φ` on the label shifted by `δ`. -/
theorem prEvent_label_le (hδ : ∀ j (hj : j < 25), j < 4 → δ[j] = 0)
    (adversary : ZeroKnowledgeAdversary) {shape : Shape} {k i v b height count : ℕ}
    (hS : (treeShapes shape)[i]? = some (height, count)) (hv : v < 2 ^ height) (hb : b < count)
    (h : List PublicEntry) (φ : KeccakState → Prop) :
    Pr{let z ← loggedZkRun adversary}[z.1.2 = shape ∧ digestRecord (visiblePrefix z.2 k) = h ∧
        LeafHidden shape (publicRecord (visiblePrefix z.2 k)) i v ∧
        ∃ y, ((treeCalls z.2)[treeCallIndex shape i v b]?).map Prod.snd = some y ∧ φ y] ≤
      Pr{let z ← loggedZkRun adversary}[z.1.2 = shape ∧ digestRecord (visiblePrefix z.2 k) = h ∧
        ∃ y, ((treeCalls z.2)[treeCallIndex shape i v b]?).map Prod.snd = some y ∧
          φ (shiftState δ y)] :=
  prEvent_le_of_relTriple (relTriple_loggedZkRun (treeCallIndex shape i v b) δ hδ adversary)
    fun _ _ ⟨hn, hc⟩ ⟨h₁, hD, hhid, y, hy, hφ⟩ ↦ by
      obtain ⟨hD', hy'⟩ := shifted_of_coupled δ hS hv hb hc hD hhid hy
      exact ⟨hn ▸ h₁, hD', _, hy', by rwa [shiftState_shiftState]⟩

/-- **Disjoint events within `A`** have at most the probability of `A` together. -/
private theorem sum_prEvent_le {X Z : Type} [Fintype Z] (mx : ProbComp X) (A : X → Prop)
    (P : Z → X → Prop) (hP : ∀ x z z', P z x → P z' x → z = z') :
    ∑ z, Pr{let x ← mx}[A x ∧ P z x] ≤ Pr{let x ← mx}[A x] := by
  classical
  calc _ = ∑' x, ∑ z : Z, if A x ∧ P z x then Pr{let y ← mx}[y = x] else 0 :=
        (Finset.sum_congr rfl fun z _ ↦ prEvent_eq_tsum_ite mx _).trans
          (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
    _ ≤ ∑' x, if A x then Pr{let y ← mx}[y = x] else 0 := by
        refine tsum_le_tsum fun x ↦ ?_
        by_cases hz : ∃ z, A x ∧ P z x
        · obtain ⟨z, hA, hz⟩ := hz
          rw [Finset.sum_eq_single z (fun z' _ hz' ↦ by
            simp only [ite_eq_right_iff]
            exact fun h ↦ absurd (hP x z' z h.2 hz) hz') (by simp)]
          simp [hA, hz]
        · simp only [not_exists] at hz
          simp [hz]
    _ = Pr{let x ← mx}[A x] := (prEvent_eq_tsum_ite mx A).symm

/-- **The shift of the last `w` lanes** by `d`, the other lanes zero. -/
private def laneShift (w : ℕ) (d : Fin w → UInt64) : KeccakState :=
  Vector.ofFn fun j ↦ if h : 25 - w ≤ j.val then d ⟨j.val - (25 - w), by omega⟩ else 0

private theorem getElem_laneShift {w : ℕ} (d : Fin w → UInt64) {j : ℕ} (hj : j < 25) :
    (laneShift w d)[j] = if h : 25 - w ≤ j then d ⟨j - (25 - w), by omega⟩ else 0 := by
  simp [laneShift]

private theorem getElem_shiftState (δ y : KeccakState) {j : ℕ} (hj : j < 25) :
    (shiftState δ y)[j] = y[j] ^^^ δ[j] := by
  simp [shiftState]

private theorem laneShift_digest {w : ℕ} (hw : w ≤ 21) (d : Fin w → UInt64) :
    ∀ j (hj : j < 25), j < 4 → (laneShift w d)[j] = 0 := by
  intro j hj h4
  rw [getElem_laneShift, dite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- **Distinct shifts of the last lanes give distinct states** on those lanes. -/
private theorem laneShift_inj {w : ℕ} (hw : w ≤ 25) {d d' : Fin w → UInt64} {y : KeccakState}
    (h : ∀ j (hj : j < 25), 25 - w ≤ j →
      (shiftState (laneShift w d) y)[j] = (shiftState (laneShift w d') y)[j]) : d = d' := by
  funext t
  have hj : 25 - w + t.val < 25 := by omega
  have := congrArg (y[25 - w + t.val] ^^^ ·) (h _ hj (Nat.le_add_right _ _))
  simp only [getElem_shiftState _ _ hj, getElem_laneShift _ hj, ← UInt64.xor_assoc,
    UInt64.xor_self, UInt64.zero_xor] at this
  rw [dite_eq_left_of_eq_true (eq_true (by omega)), dite_eq_left_of_eq_true (eq_true (by omega))]
    at this
  have ht : (⟨25 - w + t.val - (25 - w), by omega⟩ : Fin w) = t :=
    Fin.ext (Nat.add_sub_cancel_left ..)
  simpa [ht] using this

private theorem card_laneShift (w : ℕ) : (Fintype.card (Fin w → UInt64) : ℝ≥0∞) = 2 ^ (64 * w) := by
  rw [Fintype.card_fun, Fintype.card_fin, Rom.card_uint64, ← pow_mul]
  push_cast
  rfl

/-- **The estimate at a label** of a hidden leaf. -/
theorem inverseEstimate (adversary : ZeroKnowledgeAdversary) :
    InverseEstimate adversary := by
  intro shape k i v b h y
  by_cases hg : ∃ height count, (treeShapes shape)[i]? = some (height, count) ∧ v < 2 ^ height ∧
      b < count
  · obtain ⟨height, count, hS, hv, hb⟩ := hg
    have hout : ∀ L : ZkLog, blockOutput shape L i v b =
        ((treeCalls L)[treeCallIndex shape i v b]?).map Prod.snd := fun L ↦ by
      simp [blockOutput, treeCallAt, hS, hv, hb]
    have hcard := card_laneShift 21
    rw [show (64 * 21 : ℕ) = 1344 from rfl] at hcard
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), ← hcard, mul_comm, ← nsmul_eq_mul,
      ← Finset.card_univ, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun d _ ↦ ?_).trans (sum_prEvent_le _ _
      (fun d z ↦ ∃ y', ((treeCalls z.2)[treeCallIndex shape i v b]?).map Prod.snd = some y' ∧
        shiftState (laneShift 21 d) y' = y) fun z d d' ⟨y₁, h₁, e₁⟩ ⟨y₂, h₂, e₂⟩ ↦ by
          rw [h₁] at h₂
          cases h₂
          exact laneShift_inj (by omega) fun j hj _ ↦ by rw [e₁, e₂])
    calc _ = Pr{let z ← loggedZkRun adversary}[z.1.2 = shape ∧
            digestRecord (visiblePrefix z.2 k) = h ∧
            LeafHidden shape (publicRecord (visiblePrefix z.2 k)) i v ∧
            ∃ y', ((treeCalls z.2)[treeCallIndex shape i v b]?).map Prod.snd = some y' ∧
              y' = y] := by
          simp only [hout, exists_eq_right]
      _ ≤ _ := prEvent_label_le _ (laneShift_digest (by omega) d) adversary hS hv hb h (· = y)
      _ = _ := by simp only [and_assoc]
  · have hnone : ∀ L : ZkLog, blockOutput shape L i v b = none := fun L ↦ by
      simp only [blockOutput, treeCallAt, Option.map_eq_none_iff]
      split
      · next height count hS =>
        exact ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hg ⟨height, count, hS, h⟩)
      · rfl
    simp [hnone]

/-- **The estimate at a later block** of a hidden leaf, from the capacity of each later block:
the capacity of the answer of the call before. -/
private theorem capacityEstimate_of_capacity (adversary : ZeroKnowledgeAdversary)
    (hcap : ∀ z ∈ support (loggedZkRun adversary), ∀ i v b x height count,
      (treeShapes z.1.2)[i]? = some (height, count) → v < 2 ^ height → b + 1 < count →
      blockInput z.1.2 z.2 i v (b + 1) = some x → ∃ y,
        ((treeCalls z.2)[treeCallIndex z.1.2 i v b]?).map Prod.snd = some y ∧
        ∀ j (hj : j < 25), 17 ≤ j → y[j] = x[j]) :
    CapacityEstimate adversary := by
  intro shape k i v b' h x hb'
  obtain ⟨b, rfl⟩ : ∃ b, b' = b + 1 := ⟨b' - 1, by omega⟩
  by_cases hg : ∃ height count, (treeShapes shape)[i]? = some (height, count) ∧ v < 2 ^ height ∧
      b + 1 < count
  · obtain ⟨height, count, hS, hv, hb⟩ := hg
    have hcard := card_laneShift 8
    rw [show (64 * 8 : ℕ) = 512 from rfl] at hcard
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), ← hcard, mul_comm, ← nsmul_eq_mul,
      ← Finset.card_univ, ← Finset.sum_const]
    let P : (Fin 8 → UInt64) → (Bool × Shape) × ZkLog → Prop := fun d z ↦
      ∃ y', ((treeCalls z.2)[treeCallIndex shape i v b]?).map Prod.snd = some y' ∧
        ∀ j (hj : j < 25), 17 ≤ j → (shiftState (laneShift 8 d) y')[j] = x[j]
    have hP : ∀ z d d', P d z → P d' z → d = d' := by
      rintro z d d' ⟨y₁, h₁, e₁⟩ ⟨y₂, h₂, e₂⟩
      rw [h₁] at h₂
      cases h₂
      exact laneShift_inj (w := 8) (by omega) fun j hj h17 ↦ by
        rw [e₁ j hj (by omega), e₂ j hj (by omega)]
    refine (Finset.sum_le_sum fun d _ ↦ ?_).trans (sum_prEvent_le _ _ P hP)
    calc _ ≤ Pr{let z ← loggedZkRun adversary}[z.1.2 = shape ∧
            digestRecord (visiblePrefix z.2 k) = h ∧
            LeafHidden shape (publicRecord (visiblePrefix z.2 k)) i v ∧
            ∃ y', ((treeCalls z.2)[treeCallIndex shape i v b]?).map Prod.snd = some y' ∧
              ∀ j (hj : j < 25), 17 ≤ j → y'[j] = x[j]] :=
          prEvent_mono_of_support _ _ _ fun z hz ⟨hn, hD, hhid, hx⟩ ↦
            ⟨hn, hD, hhid, hcap z hz i v b x height count (hn ▸ hS) hv hb (hn ▸ hx)
              |>.imp fun _ h ↦ hn ▸ h⟩
      _ ≤ _ := prEvent_label_le _ (laneShift_digest (by omega) d) adversary hS hv (by omega) h
          fun y' ↦ ∀ j (hj : j < 25), 17 ≤ j → y'[j] = x[j]
      _ = _ := by simp only [and_assoc, P]
  · have hnone : ∀ L : ZkLog, blockInput shape L i v (b + 1) = none := fun L ↦ by
      simp only [blockInput, treeCallAt, Option.map_eq_none_iff]
      split
      · next height count hS =>
        exact ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hg ⟨height, count, hS, h⟩)
      · rfl
    simp [hnone]

/-- **The estimate at a later block** of a hidden leaf: by the index rule, the capacity of a later
block is that of the answer of the call before. -/
theorem capacityEstimate {adversary : ZeroKnowledgeAdversary}
    (hrule : TreeIndexRule adversary) :
    CapacityEstimate adversary := by
  refine capacityEstimate_of_capacity adversary fun z hz i v b x height count hS hv hb hx ↦ ?_
  obtain ⟨trees, hseg, hshape⟩ := hrule z hz
  obtain ⟨T, hT, htc, hleaf⟩ := hseg.treeCalls_eq
  rw [List.nil_append] at hT
  subst hT
  have hsh : Shaped trees (treeShapes z.1.2) := hshape
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hx
  rw [treeCallAt_eq _ hS hv hb, htc] at he
  obtain ⟨i', v', b', h', c', hi', hS', hv', hb', heq⟩ :=
    hsh.exists_index (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨rfl, rfl, rfl⟩ := index_inj hS hv hb hS' hv' hb' heq
  obtain ⟨hv₁, hb₁, h₁⟩ := hsh.getElem?_flatten hi' hS hv hb
  obtain ⟨_, _, h₀⟩ := hsh.getElem?_flatten hi' hS hv (show b < count by omega)
  have hcap := (hleaf _ (List.getElem_mem hi') _ (List.getElem_mem hv₁)).capacity.2 b hb₁
  rw [h₁] at he
  cases he
  refine ⟨(trees[i][v][b]).2, ?_, fun j hj h17 ↦ (hcap j hj h17).symm⟩
  rw [htc, show treeCallIndex z.1.2 i v b = shapeOffset (treeShapes z.1.2) i + v * count + b by
    simp [treeCallIndex, shapeOffset, hS], h₀]
  rfl

end

end LeanPcs.Zk
