/-
  LeanPcs.Zk.Games.Exchange

  The exchange of the adversary's words for the dummy words of the claim inside the programmable
  game.
-/

module

public import LeanPcs.Zk.Games.Experiment
public import LeanPcs.Zk.Machine.Simulator
import VCVio.OracleComp.EvalDist.Sum
import LeanPcs.Parameters.Shape

/-!
# The exchange of the words

The hybrid `wordsExperiment` runs the simulator's opening on the adversary's words, the ideal
experiment on the dummy words of the three claims: the claim and the two out-of-domain values of
the commitment. Both have one law of the adversary's bit.

The opening of the simulator runs against the programmable permutation. The probability of an
outcome of its run on a prover's program is the probability of the outcome in the run driven by its
history, which reads no program of the prover, times the indicator that the history is a prefix of
the run of the prover's program on the tape of the history (`prEvent_labelRunHist_eq`). The driven
run makes the calls of the labels, the leaves and the nonce searches again, and it stops at the
first all-zero group of pad weights. So the indicator is an event of the stopped opening on a public
machine, whose law does not depend on the words (`openRun_stopped_evalDistEq`).

* `progRun`: the run of a computation of the programmable model from given edges.
* `Holds`, `progRun_holds`: each run keeps balanced edges (`RpmVcv.Balanced`) and their forward
  lookups.
* `CallComp`, `progRun_calls_support`, `progRun_calls_eq`, `oodPoints_stay`: the out-of-domain
  points of the root are forward calls that the edges answer from then on.
* `labelRunHist`, `labelRunFrom_eq`: `labelRunFrom` with its history.
* `drivenRun`, `prEvent_labelRunHist_eq`: the run driven by a history, and the factorization.
* `NoStopBefore`, `noStopBefore_drivenRun`, `prefix_cutAt_iff`: the driven run stops at its first
  stop, so a prefix of its history is one of the stopped opening.
* `OpenMeets`, `openMeets`: the honest opening meets the program on every tape at each valid
  shape.
* `openHist`, `openHist_evalDistEq`: the law of the run on two word vectors with the same claims.
* `labelOpenOn_evalDistEq`: the law of the simulator's opening.
* `progGame_words_dummy`: the exchange in the programmable game.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.Complete LeanVM.Prover LeanPcs LeanPcs.Prover LeanPcs.RpmVcv OracleComp
  OracleSpec Common
open scoped ENNReal

@[expose] public section

/-! ## The run from given edges -/

/-- **The run of `c` from the edges `E`** against the programmable permutation. -/
noncomputable def progRun {α : Type} (c : Rpm.ProgrammingComp α)
    (E : PermutationEdges KeccakState) : ProbComp (α × PermutationEdges KeccakState) :=
  (simulateQ progImpl (toProgOracle c)).run E

/-- The run of `pure a` gives `a` and leaves the edges. -/
theorem progRun_pure {α : Type} (a : α) (E : PermutationEdges KeccakState) :
    progRun (pure a) E = pure (a, E) := rfl

private theorem progRun_query {α : Type} (q : Rpm.ProgrammingQuery)
    (k : q.Answer → Rpm.ProgrammingComp α) (E : PermutationEdges KeccakState) :
    progRun (Rpm.Free.query q k) E = (progImpl q).run E >>= fun z ↦ progRun (k z.1) z.2 := by
  simp [progRun, toProgOracle]

/-- The run of a bind is the run of its first part, then the run of the continuation. -/
theorem progRun_bind {α β : Type} (c : Rpm.ProgrammingComp α) (f : α → Rpm.ProgrammingComp β)
    (E : PermutationEdges KeccakState) :
    progRun (c >>= f) E = progRun c E >>= fun z ↦ progRun (f z.1) z.2 := by
  simp [progRun, toProgOracle]

private theorem progRun_map {α β : Type} (f : α → β) (c : Rpm.ProgrammingComp α)
    (E : PermutationEdges KeccakState) :
    progRun (f <$> c) E = (fun z ↦ (f z.1, z.2)) <$> progRun c E := by
  simp [progRun, toProgOracle]

/-! ## Injective edges -/

/-- **Edges with distinct inputs and distinct outputs**, as a set. -/
def EdgesInj (E : PermutationEdges KeccakState) : Prop :=
  ∀ e ∈ E, ∀ e' ∈ E, (e.1 = e'.1 ∨ e.2 = e'.2) → e = e'

/-- On injective edges, the forward lookup of `x` is `y` exactly when `(x, y)` is an edge. -/
theorem forwardLookup_eq_some_iff_of_inj {E : PermutationEdges KeccakState} (h : EdgesInj E)
    (x y : KeccakState) : forwardLookup E x = some y ↔ (x, y) ∈ E := by
  refine ⟨mem_of_fwdLookup_eq_some, fun hxy ↦ ?_⟩
  obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.mp fun hn ↦
    fwdLookup_eq_none_iff.mp hn (List.mem_map_of_mem (f := Prod.fst) hxy)
  dsimp only at hy'
  have := h _ (mem_of_fwdLookup_eq_some hy') _ hxy (.inl rfl)
  simp only [Prod.mk.injEq, true_and] at this
  rw [hy', this]

/-- On injective edges, the inverse lookup of `y` is `x` exactly when `(x, y)` is an edge. -/
theorem inverseLookup_eq_some_iff_of_inj {E : PermutationEdges KeccakState} (h : EdgesInj E)
    (x y : KeccakState) : inverseLookup E y = some x ↔ (x, y) ∈ E := by
  refine ⟨mem_of_invLookup_eq_some, fun hxy ↦ ?_⟩
  obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.mp fun hn ↦
    invLookup_eq_none_iff.mp hn (List.mem_map_of_mem (f := Prod.snd) hxy)
  dsimp only at hx'
  have := h _ (mem_of_invLookup_eq_some hx') _ hxy (.inr rfl)
  simp only [Prod.mk.injEq, and_true] at this
  rw [hx', this]

/-- **Injective edges with every output have every input**: a fresh input leaves a free output. -/
theorem EdgesInj.exists_not_mem_snd {E : PermutationEdges KeccakState} (h : EdgesInj E)
    {x : KeccakState} (hx : x ∉ E.map Prod.fst) : ∃ y, y ∉ E.map Prod.snd := by
  by_contra! hall
  choose g hg using fun y ↦ List.mem_map.mp (hall y)
  have hinj : Function.Injective fun y ↦ (g y).1 := fun y y' hyy ↦ by
    rw [← (hg y).2, ← (hg y').2, h _ (hg y).1 _ (hg y').1 (.inl hyy)]
  obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.mp hinj) x
  exact hx (List.mem_map.mpr ⟨g y, (hg y).1, hy⟩)

/-- A fresh output leaves a free input. -/
theorem EdgesInj.exists_not_mem_fst {E : PermutationEdges KeccakState} (h : EdgesInj E)
    {y : KeccakState} (hy : y ∉ E.map Prod.snd) : ∃ x, x ∉ E.map Prod.fst := by
  by_contra! hall
  choose g hg using fun x ↦ List.mem_map.mp (hall x)
  have hinj : Function.Injective fun x ↦ (g x).2 := fun x x' hxx ↦ by
    rw [← (hg x).2, ← (hg x').2, h _ (hg x).1 _ (hg x').1 (.inr hxx)]
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hinj) y
  exact hy (List.mem_map.mpr ⟨g x, (hg x).1, hx⟩)

/-- An added edge with a fresh input and a fresh output keeps the edges injective. -/
theorem EdgesInj.cons {E : PermutationEdges KeccakState} (h : EdgesInj E)
    {x y : KeccakState}
    (hx : x ∉ E.map Prod.fst) (hy : y ∉ E.map Prod.snd) : EdgesInj ((x, y) :: E) := by
  intro e he e' he' hc
  simp only [List.mem_cons] at he he'
  rcases he with rfl | he <;> rcases he' with rfl | he'
  · rfl
  · rcases hc with hc | hc
    · exact absurd (List.mem_map.mpr ⟨e', he', hc.symm⟩) hx
    · exact absurd (List.mem_map.mpr ⟨e', he', hc.symm⟩) hy
  · rcases hc with hc | hc
    · exact absurd (List.mem_map.mpr ⟨e, he, hc⟩) hx
    · exact absurd (List.mem_map.mpr ⟨e, he, hc⟩) hy
  · exact h e he e' he' hc

/-! ## Edges that the runs keep -/

/-- Every forward lookup of `E` is one of `E'`. -/
def Holds (E E' : PermutationEdges KeccakState) : Prop :=
  ∀ x y, forwardLookup E x = some y → forwardLookup E' x = some y

/-- `Holds` is transitive. -/
theorem Holds.trans {E E' E'' : PermutationEdges KeccakState} (h : Holds E E')
    (h' : Holds E' E'') : Holds E E'' := fun x y e ↦ h' x y (h x y e)

private theorem holds_cons {E : PermutationEdges KeccakState} {x : KeccakState}
    (hx : x ∉ E.map Prod.fst) (y : KeccakState) : Holds E ((x, y) :: E) := fun x' y' e ↦ by
  have hne : x ≠ x' := fun h ↦ by
    subst h
    rw [fwdLookup_eq_none_iff.2 hx] at e
    exact absurd e (by simp)
  simp [forwardLookup, hne, e]

/-- **Each operation of the programmable permutation keeps balanced edges and their lookups.** -/
theorem progImpl_holds (q : Rpm.ProgrammingQuery) {E : PermutationEdges KeccakState}
    (hE : Balanced E) : ∀ z ∈ support ((progImpl q).run E), Balanced z.2 ∧ Holds E z.2 := by
  intro z hz
  rcases q with (n | x | y) | ⟨x, y⟩
  · simp only [progImpl, StateT.run_monadLift, monadLift_self, bind_pure_comp,
      MonadAttach.support_map, ProbComp.support_uniformFin, Set.image_univ, Set.mem_range] at hz
    obtain ⟨_, rfl⟩ := hz
    exact ⟨hE, fun _ _ ↦ id⟩
  · simp only [progImpl, lazyRandomPermutation, StateT.run_mk] at hz
    rcases hl : forwardLookup E x with _ | y
    · rw [hl, support_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      have hx := fwdLookup_eq_none_iff.1 hl
      have hfree : ∃ y, y ∉ E.map Prod.snd := freeCount_pos.1 (hE ▸ freeCount_pos.2 ⟨x, hx⟩)
      simp only [uniformAvoiding, hfree, dite_true, support_map, Set.mem_image] at hy
      obtain ⟨v, -, rfl⟩ := hy
      refine ⟨?_, holds_cons hx _⟩
      simpa [RpmVcv.Balanced, freeCount_cons, hx, v.2] using congrArg (· - 1) hE
    · simp only [hl, support_pure, Set.mem_singleton_iff] at hz
      exact hz ▸ ⟨hE, fun _ _ ↦ id⟩
  · simp only [progImpl, lazyRandomPermutation, StateT.run_mk] at hz
    rcases hl : inverseLookup E y with _ | x
    · rw [hl, support_map] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      have hy := invLookup_eq_none_iff.1 hl
      have hfree : ∃ x, x ∉ E.map Prod.fst := freeCount_pos.1 (hE.symm ▸ freeCount_pos.2 ⟨y, hy⟩)
      simp only [uniformAvoiding, hfree, dite_true, support_map, Set.mem_image] at hx
      obtain ⟨v, -, rfl⟩ := hx
      refine ⟨?_, holds_cons v.2 _⟩
      simpa [RpmVcv.Balanced, freeCount_cons, hy, v.2] using congrArg (· - 1) hE
    · simp only [hl, support_pure, Set.mem_singleton_iff] at hz
      exact hz ▸ ⟨hE, fun _ _ ↦ id⟩
  · simp only [progImpl, StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    split_ifs with h
    · exact ⟨hE, fun _ _ ↦ id⟩
    · simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and, not_or] at h
      have hx : x ∉ E.map Prod.fst := by simpa using fun b hb ↦ (h _ hb).1 rfl
      have hy : y ∉ E.map Prod.snd := by simpa using fun a hb ↦ (h _ hb).2 rfl
      refine ⟨?_, holds_cons hx _⟩
      simpa [RpmVcv.Balanced, freeCount_cons, hx, hy] using congrArg (· - 1) hE

/-- **A run keeps balanced edges and their lookups.** -/
theorem progRun_holds {α : Type} (c : Rpm.ProgrammingComp α) :
    ∀ {E : PermutationEdges KeccakState}, Balanced E →
      ∀ z ∈ support (progRun c E), Balanced z.2 ∧ Holds E z.2 := by
  induction c with
  | pure a =>
    intro E hE z hz
    rw [show progRun (Rpm.Free.pure a) E = pure (a, E) from rfl, support_pure,
      Set.mem_singleton_iff] at hz
    exact hz ▸ ⟨hE, fun _ _ ↦ id⟩
  | query q k ih =>
    intro E hE z hz
    simp only [progRun_query, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    obtain ⟨hw₁, hw₂⟩ := progImpl_holds q hE w hw
    obtain ⟨hz₁, hz₂⟩ := ih w.1 hw₁ z hz
    exact ⟨hz₁, hw₂.trans hz₂⟩

/-! ## Coins and forward calls -/

/-- **Coins leave the edges.** -/
theorem progRun_coins {α : Type} (c : Rpm.Coins α) (E : PermutationEdges KeccakState) :
    progRun c.toComp.toProgrammingComp E = (·, E) <$> c.toProbComp := by
  induction c with
  | pure a => rfl
  | query n k ih =>
    have h : (Rpm.Coins.toComp (Rpm.Free.query n k)).toProgrammingComp =
        Rpm.Free.query (Rpm.ProgrammingQuery.model (.coin n)) fun i ↦
          (Rpm.Coins.toComp (k i)).toProgrammingComp := rfl
    rw [h, progRun_query, Rpm.Coins.toProbComp_query]
    simp [progImpl, ih]

/-- A forward call of `π` as the programmable model asks it. -/
private theorem progRun_progCall (x : KeccakState) (E : PermutationEdges KeccakState) :
    progRun (progCall x) E = (lazyRandomPermutation (.forward x)).run E := by
  simp [progRun, progCall, Rpm.queryPermutation, Rpm.Comp.toProgrammingComp, toProgOracle,
    progImpl]
  rfl

/-- **A forward call records its answer** and keeps the lookups. -/
theorem forward_support {x : KeccakState} {E : PermutationEdges KeccakState}
    {z : KeccakState × PermutationEdges KeccakState}
    (hz : z ∈ support ((lazyRandomPermutation (.forward x)).run E)) :
    forwardLookup z.2 x = some z.1 ∧ Holds E z.2 := by
  simp only [lazyRandomPermutation, StateT.run_mk] at hz
  rcases hl : forwardLookup E x with _ | y
  · rw [hl, support_map] at hz
    obtain ⟨y, -, rfl⟩ := hz
    exact ⟨by simp [forwardLookup], holds_cons (fwdLookup_eq_none_iff.1 hl) y⟩
  · simp only [hl, support_pure, Set.mem_singleton_iff] at hz
    exact hz ▸ ⟨hl, fun _ _ ↦ id⟩

/-- A computation of forward calls of `π` only. -/
abbrev CallComp := Rpm.Free KeccakState fun _ ↦ KeccakState

/-- **The edges of a run of forward calls answer it.** The calls of `c` read from the edges after
the run give its value, and those edges hold the edges before. -/
theorem progRun_calls_support {α : Type} (c : CallComp α) :
    ∀ {E : PermutationEdges KeccakState}, ∀ z ∈ support (progRun (c.interp progCall) E),
      c.interp (fun x ↦ forwardLookup z.2 x) = some z.1 ∧ Holds E z.2 := by
  induction c with
  | pure a =>
    intro E z hz
    rw [show progRun ((Rpm.Free.pure a : CallComp α).interp progCall) E = pure (a, E) from rfl,
      support_pure, Set.mem_singleton_iff] at hz
    exact hz ▸ ⟨rfl, fun _ _ ↦ id⟩
  | query x k ih =>
    intro E z hz
    rw [Rpm.Free.interp_query, progRun_bind, progRun_progCall, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    obtain ⟨hw₁, hw₂⟩ := forward_support hw
    obtain ⟨hz₁, hz₂⟩ := ih w.1 z hz
    refine ⟨?_, hw₂.trans hz₂⟩
    simp [Rpm.Free.interp_query, hz₂ _ _ hw₁, hz₁]

/-- **A run of forward calls that the edges answer** leaves them and gives the answer. -/
theorem progRun_calls_eq {α : Type} (c : CallComp α) :
    ∀ {E E' : PermutationEdges KeccakState} {v : α},
      c.interp (fun x ↦ forwardLookup E x) = some v → Holds E E' →
      progRun (c.interp progCall) E' = pure (v, E') := by
  induction c with
  | pure a =>
    intro E E' v hv _
    cases Option.some.inj hv
    rfl
  | query x k ih =>
    intro E E' v hv hE
    rw [Rpm.Free.interp_query, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨y, hy, hv⟩ := hv
    rw [Rpm.Free.interp_query, progRun_bind, progRun_progCall]
    simp [lazyRandomPermutation, hE _ _ hy, ih y hv hE]

/-- The out-of-domain points over `π` are forward calls. -/
theorem oodPointsWith_progCall (shape : Shape) (root : Digest256) :
    oodPointsWith progCall shape root =
      (oodPointsWith (fun x ↦ (Rpm.Free.ask x : CallComp KeccakState)) shape root).interp
        progCall := by
  have hpure : ∀ {α : Type} (a : α), (pure a : CallComp α).interp progCall = pure a :=
    fun _ ↦ rfl
  have hbind : ∀ {α β : Type} (x : CallComp α) (f : α → CallComp β),
      (x >>= f).interp progCall = x.interp progCall >>= fun a ↦ (f a).interp progCall :=
    fun x f ↦ Rpm.Free.interp_bind _ x f
  simp only [oodPointsWith, hbind, hpure,
    HashSig.OverPermutation.mapM_natural (fun c ↦ Rpm.Free.interp progCall c) hpure hbind,
    keccak256With_natural (fun c ↦ Rpm.Free.interp progCall c) hpure hbind, Rpm.Free.interp_ask]

/-- The statement's out-of-domain points in the programmable model are those over `progCall`. -/
theorem toProgrammingComp_oodPointsWith (shape : Shape) (root : Digest256) :
    (oodPointsWith Rpm.queryPermutation shape root).toProgrammingComp =
      oodPointsWith progCall shape root :=
  oodPointsWith_natural (fun c ↦ Rpm.Comp.toProgrammingComp c) (fun _ ↦ rfl)
    (fun x f ↦ Rpm.Free.interp_bind _ x f) Rpm.queryPermutation shape root

/-- A list of `Option` maps has the length of the list. -/
private theorem length_of_mapM_eq_some {α β : Type} (f : α → Option β) :
    ∀ (l : List α) {r : List β}, l.mapM f = some r → r.length = l.length
  | [], r, h => by simp at h; simp [← h]
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, -, bs, hbs, rfl⟩ := h
    simp [length_of_mapM_eq_some f l hbs]

/-- **The out-of-domain points of a root** have `n` coordinates, from any answers. -/
theorem length_oodPoints {shape : Shape} {root : Digest256}
    {edges : PermutationEdges KeccakState} {v : List E × List E}
    (h : (oodPointsWith (fun x ↦ (Rpm.Free.ask x : CallComp KeccakState)) shape root).interp
      (fun x ↦ forwardLookup edges x) = some v) : v.1.length = shape.n ∧ v.2.length = shape.n := by
  have hpure : ∀ {α : Type} (a : α),
      (pure a : CallComp α).interp (fun x ↦ forwardLookup edges x) = pure a := fun _ ↦ rfl
  have hbind : ∀ {α β : Type} (x : CallComp α) (f : α → CallComp β),
      (x >>= f).interp (fun x ↦ forwardLookup edges x) =
        x.interp (fun x ↦ forwardLookup edges x) >>= fun a ↦
          (f a).interp fun x ↦ forwardLookup edges x :=
    fun x f ↦ Rpm.Free.interp_bind _ x f
  simp only [oodPointsWith, hbind, hpure,
    HashSig.OverPermutation.mapM_natural (fun c ↦ Rpm.Free.interp (fun x ↦ forwardLookup edges x) c)
      hpure hbind,
    keccak256With_natural (fun c ↦ Rpm.Free.interp (fun x ↦ forwardLookup edges x) c) hpure hbind,
    Rpm.Free.interp_ask, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨z0, h0, z1, h1, rfl⟩ := h
  exact ⟨by simpa using length_of_mapM_eq_some _ _ h0, by simpa using length_of_mapM_eq_some _ _ h1⟩

/-- **The out-of-domain points stay on the edges.** A run of `oodPointsWith` gives points with `n`
coordinates, and from all edges that hold the edges after it, it gives them again and leaves the
edges. -/
theorem oodPoints_stay {shape : Shape} {root : Digest256}
    {E₀ : PermutationEdges KeccakState} {w : (List E × List E) × PermutationEdges KeccakState}
    (hw : w ∈ support (progRun (oodPointsWith progCall shape root) E₀)) :
    w.1.1.length = shape.n ∧ w.1.2.length = shape.n ∧ ∀ E', Holds w.2 E' →
      progRun (oodPointsWith progCall shape root) E' = pure (w.1, E') := by
  rw [oodPointsWith_progCall] at hw
  obtain ⟨hv, -⟩ := progRun_calls_support _ w hw
  obtain ⟨h0, h1⟩ := length_oodPoints hv
  refine ⟨h0, h1, fun E' hE' ↦ ?_⟩
  rw [oodPointsWith_progCall]
  exact progRun_calls_eq _ hv hE'

/-! ## The run with its history -/

/-- **`labelRunFrom` with its history.** The run also gives the scalars read, the challenges and
the opened rows, in order, as `causalRun` lists them. -/
noncomputable def labelRunHist (stop : List E → Bool) (fuel : ℕ) {α β : Type} :
    PcsProgram α → Option (Script β) → Sponge → List E →
      List ((Tree × List KeccakState) × ℕ) → Rpm.ProgrammingComp (Option Bytes × List Ev)
  | .ret _, _, _, _, _ => pure (some [], [])
  | .fail, _, _, _, _ => pure (some [], [])
  | .read k, S, sp, samples, cs => do
    let sp' ← absorb progCall sp (Script.msgOf S) dsObserve
    let r ← labelRunHist stop fuel (k (Script.msgOf S)) (Script.afterSend S) sp' samples cs
    pure (r.1.map ((Script.msgOf S).toBytes ++ ·), Ev.read (Script.msgOf S) :: r.2)
  | .sample k, S, sp, samples, cs => do
    let r ← squeeze progCall sp
    if stop (samples ++ [r.1]) then pure (none, [Ev.sample r.1])
    else do
      let t ← labelRunHist stop fuel (k r.1) (Script.afterSample r.1 S) r.2 (samples ++ [r.1]) cs
      pure (t.1, Ev.sample r.1 :: t.2)
  | .grind bits k, S, sp, samples, cs => do
    match ← findNonceM progCall bits sp fuel with
    | none => pure (none, [])
    | some n => do
      let r ← absorbNonce progCall sp n
      let t ← labelRunHist stop fuel k (Script.afterGrind S) r.2 samples cs
      pure (t.1.map (n.toBytes ++ ·), t.2)
  | .commit ht _ row k, S, sp, samples, cs => do
    let labels ← (draws (2 ^ ht) (Rpm.freshState [])).toComp.toProgrammingComp
    let digests := (labels.map fun y ↦
      (#v[Keccak.lane y 0, Keccak.lane y 1, Keccak.lane y 2, Keccak.lane y 3] : Digest256)).toArray
    let levels ← levelsM progCall ht digests
    let tree : Tree := ⟨ht, Script.wordOf S, levels.toArray⟩
    let sp0 ← absorb progCall sp (digestHalves tree.root).1 dsObserve
    let sp1 ← absorb progCall sp0 (digestHalves tree.root).2 dsObserve
    let r ← labelRunHist stop fuel k (Script.afterCommit S) sp1 samples
      (cs ++ [((tree, labels), row)])
    pure (r.1.map (digestBytes tree.root ++ ·), r.2)
  | .query i ps _ k, S, sp, samples, cs => match cs[i]? with
    | none => pure (some [], [])
    | some ((tree, labels), row) => do
      labelLeaves tree labels ps
      let rows := ps.map fun q ↦ tree.word (q % 2 ^ tree.height)
      let r ← labelRunHist stop fuel (k rows) (Script.afterQuery rows S) sp samples cs
      let rowTree := { tree with word := fun q ↦ (tree.word q).take row }
      pure (r.1.map (· ++ rowTree.openingBytes row ps), Ev.query rows :: r.2)

/-- `labelRunFrom` is the proof of `labelRunHist`. -/
theorem labelRunFrom_eq (stop : List E → Bool) (fuel : ℕ) {α β : Type} :
    ∀ (P : PcsProgram α) (S : Option (Script β)) (sp : Sponge) (samples : List E)
      (cs : List ((Tree × List KeccakState) × ℕ)),
    labelRunFrom stop fuel P S sp samples cs =
      Prod.fst <$> labelRunHist stop fuel P S sp samples cs
  | .ret _, _, _, _, _ | .fail, _, _, _, _ => rfl
  | .read k, S, sp, samples, cs => by
    simp only [labelRunFrom, labelRunHist, map_bind, map_pure,
      labelRunFrom_eq stop fuel (k _), bind_map_left]
  | .sample k, S, sp, samples, cs => by
    simp only [labelRunFrom, labelRunHist, map_bind, apply_ite, map_pure,
      labelRunFrom_eq stop fuel (k _), bind_pure_comp, Functor.map_map]
  | .grind bits k, S, sp, samples, cs => by
    simp only [labelRunFrom, labelRunHist, map_bind]
    refine bind_congr fun o ↦ ?_
    rcases o with _ | n
    · rfl
    · simp only [map_bind, map_pure, labelRunFrom_eq stop fuel k, bind_map_left]
  | .commit ht w row k, S, sp, samples, cs => by
    simp only [labelRunFrom, labelRunHist, map_bind, map_pure, labelRunFrom_eq stop fuel k,
      bind_map_left]
  | .query i ps c k, S, sp, samples, cs => by
    rcases h : cs[i]? with _ | ⟨⟨tree, labels⟩, row⟩
    · simp only [labelRunFrom, labelRunHist, h]
      rfl
    · simp only [labelRunFrom, labelRunHist, h, map_bind, map_pure,
        labelRunFrom_eq stop fuel (k _), bind_map_left]

/-! ## The run driven by a history -/

/-- The scalar of the first event of a history, `0` if it is not a scalar. -/
def readOf : List Ev → E
  | Ev.read x :: _ => x
  | _ => 0

/-- The rows of the first event of a history, none if it is not an opening. -/
def rowsOf : List Ev → List (List K)
  | Ev.query rows :: _ => rows
  | _ => []

/-- A word with the rows `rows` at the positions `ps` of a tree of height `h`, the empty row
elsewhere. -/
def wordOfRows (h : ℕ) (ps : List ℕ) (rows : List (List K)) : Word := fun y ↦
  (((ps.zip rows).find? fun e ↦ e.1 % 2 ^ h = y).map Prod.snd).getD []

/-- The tree with the same height and levels and no word. -/
def eraseWord (e : (Tree × List KeccakState) × ℕ) : (Tree × List KeccakState) × ℕ :=
  ((⟨e.1.1.height, fun _ ↦ [], e.1.1.levels⟩, e.1.2), e.2)

/-- **The run driven by the history `H`.** It is `labelRunHist` with the scalars and the rows read
from `H`, no word in the trees, the opened leaves and the opening written from the rows. It reads no
prover's program. -/
noncomputable def drivenRun (stop : List E → Bool) (fuel : ℕ) {α : Type} :
    PcsProgram α → List Ev → Sponge → List E →
      List ((Tree × List KeccakState) × ℕ) → Rpm.ProgrammingComp (Option Bytes × List Ev)
  | .ret _, _, _, _, _ => pure (some [], [])
  | .fail, _, _, _, _ => pure (some [], [])
  | .read k, H, sp, samples, cs => do
    let sp' ← absorb progCall sp (readOf H) dsObserve
    let r ← drivenRun stop fuel (k (readOf H)) H.tail sp' samples cs
    pure (r.1.map ((readOf H).toBytes ++ ·), Ev.read (readOf H) :: r.2)
  | .sample k, H, sp, samples, cs => do
    let r ← squeeze progCall sp
    if stop (samples ++ [r.1]) then pure (none, [Ev.sample r.1])
    else do
      let t ← drivenRun stop fuel (k r.1) H.tail r.2 (samples ++ [r.1]) cs
      pure (t.1, Ev.sample r.1 :: t.2)
  | .grind bits k, H, sp, samples, cs => do
    match ← findNonceM progCall bits sp fuel with
    | none => pure (none, [])
    | some n => do
      let r ← absorbNonce progCall sp n
      let t ← drivenRun stop fuel k H r.2 samples cs
      pure (t.1.map (n.toBytes ++ ·), t.2)
  | .commit ht _ row k, H, sp, samples, cs => do
    let labels ← (draws (2 ^ ht) (Rpm.freshState [])).toComp.toProgrammingComp
    let digests := (labels.map fun y ↦
      (#v[Keccak.lane y 0, Keccak.lane y 1, Keccak.lane y 2, Keccak.lane y 3] : Digest256)).toArray
    let levels ← levelsM progCall ht digests
    let tree : Tree := ⟨ht, fun _ ↦ [], levels.toArray⟩
    let sp0 ← absorb progCall sp (digestHalves tree.root).1 dsObserve
    let sp1 ← absorb progCall sp0 (digestHalves tree.root).2 dsObserve
    let r ← drivenRun stop fuel k H sp1 samples (cs ++ [((tree, labels), row)])
    pure (r.1.map (digestBytes tree.root ++ ·), r.2)
  | .query i ps _ k, H, sp, samples, cs => match cs[i]? with
    | none => pure (some [], [])
    | some ((tree, labels), row) => do
      let opened : Tree := ⟨tree.height, wordOfRows tree.height ps (rowsOf H), tree.levels⟩
      labelLeaves opened labels ps
      let r ← drivenRun stop fuel (k (rowsOf H)) H.tail sp samples cs
      let rowTree := { opened with word := fun q ↦ (opened.word q).take row }
      pure (r.1.map (· ++ rowTree.openingBytes row ps), Ev.query (rowsOf H) :: r.2)

/-- `wordOfRows` holds the rows at their positions. -/
private theorem wordOfRows_map (W : Word) (h : ℕ) : ∀ (ps : List ℕ) {q : ℕ}, q ∈ ps →
    wordOfRows h ps (ps.map fun q ↦ W (q % 2 ^ h)) (q % 2 ^ h) = W (q % 2 ^ h)
  | p :: ps, q, hq => by
    by_cases hpq : p % 2 ^ h = q % 2 ^ h
    · simp [wordOfRows, hpq]
    · have hq' : q ∈ ps := (List.mem_cons.mp hq).resolve_left fun h' ↦ hpq (h' ▸ rfl)
      simpa [wordOfRows, hpq] using wordOfRows_map W h ps hq'

/-- The opening reads the word only at its positions, so the rows give it. -/
private theorem openingBytes_wordOfRows (t : Tree) (row : ℕ) (ps : List ℕ) :
    (⟨t.height, fun q ↦ (wordOfRows t.height ps (ps.map fun q ↦ t.word (q % 2 ^ t.height)) q).take
      row, t.levels⟩ : Tree).openingBytes row ps =
      ({ t with word := fun q ↦ (t.word q).take row } : Tree).openingBytes row ps := by
  simp only [Tree.openingBytes, Tree.openingTokens]
  congr 3
  refine List.map_congr_left fun q hq ↦ ?_
  rw [wordOfRows_map _ _ _ (List.mem_eraseDups.mp (List.mem_mergeSort.mp hq))]

/-- The programming of the opened leaves reads the word only at its positions. -/
private theorem labelLeaves_wordOfRows (t : Tree) (labels : List KeccakState) (ps : List ℕ) :
    labelLeaves ⟨t.height, wordOfRows t.height ps (ps.map fun q ↦ t.word (q % 2 ^ t.height)),
      t.levels⟩ labels ps = labelLeaves t labels ps := by
  have key : ∀ (l : List ℕ) (f g : ℕ → Rpm.ProgrammingComp PUnit), (∀ v ∈ l, f v = g v) →
      l.forM f = l.forM g := by
    intro l f g hfg
    induction l with
    | nil => rfl
    | cons v l ih =>
      show f v >>= (fun _ ↦ l.forM f) = g v >>= fun _ ↦ l.forM g
      rw [hfg v List.mem_cons_self, ih fun v hv ↦ hfg v (List.mem_cons_of_mem _ hv)]
  refine key _ _ _ fun v hv ↦ ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hv)
  simp only [wordOfRows_map _ _ _ hq]

/-- The trees give the rows of the commitments. -/
private theorem answerOf_of_forall₂ {cs : List ((Tree × List KeccakState) × ℕ)} {csE : Commits}
    (h : List.Forall₂ (fun e c ↦ e.1.1.height = c.1 ∧ e.1.1.word = c.2.2) cs csE) (i : ℕ)
    (ps : List ℕ) :
    answerOf csE i ps = cs[i]?.map fun e ↦ ps.map fun q ↦ e.1.1.word (q % 2 ^ e.1.1.height) := by
  induction h generalizing i with
  | nil => simp [answerOf]
  | cons hab _ ih => cases i <;> simp_all [answerOf]

/-! ## The factorization of the run -/

/-- **The tape of a history.** Challenge number `q` is the `q`-th challenge of `H`. -/
def historyTape (H : List Ev) (q : ℕ) : E := (sampleValues H).getD q 0

/-- A history has one challenge value for each challenge event. -/
theorem length_sampleValues : ∀ h : List Ev, (sampleValues h).length = sampleCount h
  | [] => rfl
  | e :: h => by
    cases e <;> simpa [sampleValues, sampleCount] using length_sampleValues h

/-- The tape of a history gives each challenge of the history at its index. -/
theorem historyTape_sample (h H : List Ev) (c : E) :
    historyTape (h ++ Ev.sample c :: H) (sampleCount h) = c := by
  simp [historyTape, sampleValues, List.filterMap_append, ← length_sampleValues h]

/-- A bind with the same first step and continuations in the ratio `c`. -/
theorem prEvent_bind_eq_mul {γ δ : Type} (X : ProbComp γ) (Y Y' : γ → ProbComp δ) (z : δ)
    (c : ℝ≥0∞) (h : ∀ v, Pr{let y ← Y v}[y = z] = Pr{let y ← Y' v}[y = z] * c) :
    Pr{let y ← X >>= Y}[y = z] = Pr{let y ← X >>= Y'}[y = z] * c := by
  simp only [prEvent_bind_eq_tsum, h, ← mul_assoc, ENNReal.tsum_mul_right]

/-- A map whose preimages of `z` have their probabilities in the ratio `c`. -/
theorem prEvent_bind_pure_eq_mul {γ δ : Type} (X X' : ProbComp γ) (g : γ → δ) (z : δ)
    (c : ℝ≥0∞) (h : ∀ a, g a = z → Pr{let y ← X}[y = a] = Pr{let y ← X'}[y = a] * c) :
    Pr{let y ← X >>= fun a ↦ pure (g a)}[y = z] =
      Pr{let y ← X' >>= fun a ↦ pure (g a)}[y = z] * c := by
  simp only [prEvent_bind_eq_tsum, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : g a = z
  · rw [h a ha, mul_right_comm]
  · simp [ha]

/-- Two steps and a map that never gives `z`. -/
theorem prEvent_bind_bind_pure_eq_zero {γ δ ε : Type} (X : ProbComp γ) (Y : γ → ProbComp δ)
    (g : δ → ε) (z : ε) (h : ∀ a, g a ≠ z) :
    Pr{let y ← X >>= fun v ↦ Y v >>= fun a ↦ pure (g a)}[y = z] = 0 :=
  (prEvent_bind_eq_mul X _ _ z 0 fun v ↦ by
    rw [prEvent_bind_pure_eq_mul (Y v) (Y v) g z 0 fun a ha ↦ absurd ha (h a)]; simp).trans
      (mul_zero _)

/-- A sure outcome, with a ratio `c` that is `1` where it is `z`. -/
theorem prEvent_pure_eq_mul {δ : Type} (x z : δ) (c : ℝ≥0∞) (h : x = z → c = 1) :
    Pr{let y ← (pure x : ProbComp δ)}[y = z] = Pr{let y ← (pure x : ProbComp δ)}[y = z] * c := by
  by_cases hx : x = z <;> simp [hx, h]

/-- A map that never gives `z`. -/
theorem prEvent_bind_pure_eq_zero {γ δ : Type} (X : ProbComp γ) (g : γ → δ) (z : δ)
    (h : ∀ a, g a ≠ z) : Pr{let y ← X >>= fun a ↦ pure (g a)}[y = z] = 0 := by
  simp [h]

/-- A history that leaves the run at its next event is no prefix of it. -/
theorem not_prefix_of_ne {h H R : List Ev} {e e' : Ev} (hne : e ≠ e') (hR : h ++ [e'] <+: R) :
    ¬ h ++ e :: H <+: R := fun hp ↦ by
  obtain ⟨t, rfl⟩ := hR
  obtain ⟨t', ht'⟩ := hp
  simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq, List.nil_append,
    List.cons.injEq] at ht'
  exact hne ht'.1

open Classical in
/-- **The factorization of the run.** For a prover's program that meets the verifier's program on
the tape of the history of an outcome `z`, whose trees hold the words of the commitments `csE`, the
probability of `z` is the probability of `z` in the run driven by its history, which reads no
prover's program, times the indicator that its history is a prefix of the run of the prover's
program on that tape. -/
theorem prEvent_labelRunHist_eq (stop : List E → Bool) (fuel : ℕ) {α β : Type} :
    ∀ (P : PcsProgram α) (S : Script β) (csE : Commits) (sp : Sponge) (samples : List E)
      (cs : List ((Tree × List KeccakState) × ℕ)) (h : List Ev)
      (E₀ : PermutationEdges KeccakState)
      (z : (Option Bytes × List Ev) × PermutationEdges KeccakState),
    Meets (onTape (historyTape (h ++ z.1.2))) S P csE h →
    List.Forall₂ (fun e c ↦ e.1.1.height = c.1 ∧ e.1.1.word = c.2.2) cs csE →
    Pr{let y ← progRun (labelRunHist stop fuel P (some S) sp samples cs) E₀}[y = z] =
      Pr{let y ← progRun (drivenRun stop fuel P z.1.2 sp samples (cs.map eraseWord)) E₀}[y = z] *
        if h ++ z.1.2 <+: (causalRun (onTape (historyTape (h ++ z.1.2))) S P csE h).1 then 1
        else 0
  | .ret _, S, _, _, _, _, h, E₀, z, _, _ | .fail, S, _, _, _, _, h, E₀, z, _, _ => by
    simp only [labelRunHist, drivenRun, progRun_pure]
    refine prEvent_pure_eq_mul _ _ _ fun hx ↦ ?_
    subst hx
    cases S <;> simp [causalRun]
  | .read k', S, csE, sp, samples, cs, h, E₀, ⟨⟨b, H⟩, Ef⟩, hm, hcs => by
    cases S with
    | send x k =>
      simp only [labelRunHist, drivenRun, progRun_bind, progRun_pure, Script.msgOf,
        Script.afterSend, causalRun]
      simp only [Meets] at hm
      rcases H with _ | ⟨e, H⟩
      · rw [prEvent_bind_bind_pure_eq_zero _ _ _ _ fun _ ↦ by simp,
          prEvent_bind_bind_pure_eq_zero _ _ _ _ fun _ ↦ by simp, zero_mul]
      by_cases he : e = Ev.read x
      · subst he
        rw [show h ++ Ev.read x :: H = (h ++ [Ev.read x]) ++ H by simp] at hm
        simp only [show h ++ Ev.read x :: H = (h ++ [Ev.read x]) ++ H by simp]
        simp only [readOf, List.tail_cons]
        refine prEvent_bind_eq_mul _ _ _ _ _ fun v ↦
          prEvent_bind_pure_eq_mul _ _ _ _ _ fun ⟨⟨b', H'⟩, Ef'⟩ ha ↦ ?_
        simp only [Prod.mk.injEq, List.cons.injEq, true_and] at ha
        obtain ⟨⟨-, rfl⟩, rfl⟩ := ha
        exact prEvent_labelRunHist_eq stop fuel (k' x) k csE v.1 samples cs (h ++ [Ev.read x])
          v.2 _ hm hcs
      · rw [prEvent_bind_bind_pure_eq_zero _ _ _ _ fun _ ↦ by simp [Ne.symm he],
          zero_eq_mul]
        exact .inr (by simp [not_prefix_of_ne he (prefix_causalRun _ _ _ _ _)])
    | _ => simp [Meets] at hm
  | .sample k', S, csE, sp, samples, cs, h, E₀, ⟨⟨b, H⟩, Ef⟩, hm, hcs => by
    cases S with
    | sample k =>
      simp only [labelRunHist, drivenRun, progRun_bind, Script.afterSample, causalRun]
      simp only [Meets] at hm
      refine prEvent_bind_eq_mul _ _ _ _ _ fun v ↦ ?_
      by_cases hv : ∃ H', H = Ev.sample v.1.1 :: H'
      · obtain ⟨H, rfl⟩ := hv
        have hc : onTape (historyTape (h ++ Ev.sample v.1.1 :: H)) h = v.1.1 :=
          historyTape_sample h H v.1.1
        rw [hc] at hm
        simp only [hc]
        by_cases hs : stop (samples ++ [v.1.1]) = true
        · simp only [hs, ↓reduceIte, progRun_pure]
          refine prEvent_pure_eq_mul _ _ _ fun hx ↦ ?_
          simp only [Prod.mk.injEq, List.cons.injEq, true_and] at hx
          obtain ⟨⟨-, rfl⟩, -⟩ := hx
          simp [prefix_causalRun]
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, progRun_bind, progRun_pure]
          refine prEvent_bind_pure_eq_mul _ _ _ _ _ fun ⟨⟨b', H'⟩, Ef'⟩ ha ↦ ?_
          simp only [Prod.mk.injEq, List.cons.injEq, true_and] at ha
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
          rw [show h ++ Ev.sample v.1.1 :: H' = (h ++ [Ev.sample v.1.1]) ++ H' by simp] at hm
          simp only [show h ++ Ev.sample v.1.1 :: H' = (h ++ [Ev.sample v.1.1]) ++ H' by simp]
          exact prEvent_labelRunHist_eq stop fuel (k' v.1.1) (k v.1.1) csE v.1.2
            (samples ++ [v.1.1]) cs (h ++ [Ev.sample v.1.1]) v.2 _ hm hcs
      · have hne : ∀ (o : Option Bytes) (t : List Ev) (E' : PermutationEdges KeccakState),
            ((o, Ev.sample v.1.1 :: t), E') ≠ ((b, H), Ef) := fun o t E' he ↦
          hv ⟨t, by simp only [Prod.mk.injEq] at he; exact he.1.2.symm⟩
        by_cases hs : stop (samples ++ [v.1.1]) = true
        · simp only [hs, ↓reduceIte, progRun_pure]
          simp [hne]
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, progRun_bind, progRun_pure]
          rw [prEvent_bind_pure_eq_zero _ _ _ fun _ ↦ hne _ _ _,
            prEvent_bind_pure_eq_zero _ _ _ fun _ ↦ hne _ _ _, zero_mul]
    | _ => simp [Meets] at hm
  | .grind bits k', S, csE, sp, samples, cs, h, E₀, z, hm, hcs => by
    cases S with
    | grind k =>
      simp only [Meets] at hm
      simp only [labelRunHist, drivenRun, progRun_bind, Script.afterGrind, causalRun]
      refine prEvent_bind_eq_mul _ _ _ _ _ fun ⟨on, E₁⟩ ↦ ?_
      rcases on with _ | n
      · simp only [progRun_pure]
        refine prEvent_pure_eq_mul _ _ _ fun hx ↦ ?_
        subst hx
        simp [prefix_causalRun]
      · simp only [progRun_bind, progRun_pure]
        refine prEvent_bind_eq_mul _ _ _ _ _ fun v ↦
          prEvent_bind_pure_eq_mul _ _ _ _ _ fun ⟨⟨b', H'⟩, Ef'⟩ ha ↦ ?_
        subst ha
        exact prEvent_labelRunHist_eq stop fuel k' k csE v.1.2 samples cs h v.2 _ hm hcs
    | _ => simp [Meets] at hm
  | .commit ht w row k', S, csE, sp, samples, cs, h, E₀, z, hm, hcs => by
    cases S with
    | commit W k =>
      simp only [Meets] at hm
      simp only [labelRunHist, drivenRun, progRun_bind, progRun_pure, Script.wordOf,
        Script.afterCommit, causalRun]
      refine prEvent_bind_eq_mul _ _ _ _ _ fun L ↦ prEvent_bind_eq_mul _ _ _ _ _ fun lv ↦
        prEvent_bind_eq_mul _ _ _ _ _ fun v₀ ↦ prEvent_bind_eq_mul _ _ _ _ _ fun v₁ ↦
          prEvent_bind_pure_eq_mul _ _ _ _ _ fun ⟨⟨b', H'⟩, Ef'⟩ ha ↦ ?_
      subst ha
      rw [prEvent_labelRunHist_eq stop fuel k' k _ v₁.1 samples
        (cs ++ [((⟨ht, W, lv.1.toArray⟩, L.1), row)]) h v₁.2 ((b', H'), Ef') hm
        (List.rel_append hcs (.cons ⟨rfl, rfl⟩ .nil)), List.map_append]
      rfl
    | _ => simp [Meets] at hm
  | .query i ps c k', S, csE, sp, samples, cs, h, E₀, ⟨⟨b, H⟩, Ef⟩, hm, hcs => by
    cases S with
    | query k =>
      have hans := answerOf_of_forall₂ hcs i ps
      simp only [Meets, hans] at hm
      simp only [labelRunHist, drivenRun, List.getElem?_map, causalRun, hans]
      rcases hi : cs[i]? with _ | ⟨⟨tree, labels⟩, row⟩
      · simp only [Option.map_none, progRun_pure]
        refine prEvent_pure_eq_mul _ _ _ fun hx ↦ ?_
        simp only [Prod.mk.injEq] at hx
        obtain ⟨⟨-, rfl⟩, -⟩ := hx
        simp
      simp only [hi, Option.map_some, eraseWord, progRun_bind, progRun_pure] at hm ⊢
      rcases H with _ | ⟨e, H⟩
      · rw [prEvent_bind_bind_pure_eq_zero _ _ _ _ fun _ ↦ by simp,
          prEvent_bind_bind_pure_eq_zero _ _ _ _ fun _ ↦ by simp, zero_mul]
      by_cases he : e = Ev.query (ps.map fun q ↦ tree.word (q % 2 ^ tree.height))
      · subst he
        simp only [rowsOf, List.tail_cons, labelLeaves_wordOfRows, openingBytes_wordOfRows,
          Script.afterQuery]
        have hH : h ++ Ev.query (ps.map fun q ↦ tree.word (q % 2 ^ tree.height)) :: H =
            (h ++ [Ev.query (ps.map fun q ↦ tree.word (q % 2 ^ tree.height))]) ++ H := by simp
        rw [hH] at hm
        simp only [hH]
        refine prEvent_bind_eq_mul _ _ _ _ _ fun v ↦
          prEvent_bind_pure_eq_mul _ _ _ _ _ fun ⟨⟨b', H'⟩, Ef'⟩ ha ↦ ?_
        simp only [Prod.mk.injEq, List.cons.injEq, true_and] at ha
        obtain ⟨⟨-, rfl⟩, rfl⟩ := ha
        exact prEvent_labelRunHist_eq stop fuel _ _ csE sp samples cs _ v.2 _ (hm _ rfl) hcs
      · rw [prEvent_bind_bind_pure_eq_zero _ _ _ _ fun _ ↦ by simp [Ne.symm he],
          zero_eq_mul]
        exact .inr (by simp [not_prefix_of_ne he (prefix_causalRun _ _ _ _ _)])
    | _ => simp [Meets] at hm

/-! ## The stop of the driven run -/

/-- **No stop before the end of `H`.** `stop` does not hold at the challenges `samples` and those
of any proper prefix of `H`. -/
def NoStopBefore (stop : List E → Bool) (samples : List E) (H : List Ev) : Prop :=
  ∀ g, g <+: H → g ≠ H → stop (samples ++ sampleValues g) = false

private theorem noStopBefore_nil (stop : List E → Bool) (samples : List E) :
    NoStopBefore stop samples [] := fun _ hg hne ↦ absurd (List.prefix_nil.1 hg) hne

private theorem noStopBefore_cons {stop : List E → Bool} {samples : List E} {e : Ev} {H : List Ev}
    (h0 : stop samples = false) (h : NoStopBefore stop (samples ++ sampleValues [e]) H) :
    NoStopBefore stop samples (e :: H) := by
  intro g hg hne
  rcases g with _ | ⟨e', g⟩
  · simpa [sampleValues] using h0
  obtain ⟨rfl, hg'⟩ := List.cons_prefix_cons.1 hg
  have := h g hg' (by simpa using hne)
  rw [List.append_assoc] at this
  convert this using 2
  cases e' <;> simp [sampleValues]

/-- **The driven run stops at its first stop.** No proper prefix of its history stops. -/
theorem noStopBefore_drivenRun (stop : List E → Bool) (fuel : ℕ) {α : Type} :
    ∀ (P : PcsProgram α) (H : List Ev) (sp : Sponge) (samples : List E)
      (cs : List ((Tree × List KeccakState) × ℕ)) (E₀ : PermutationEdges KeccakState),
    stop samples = false → ∀ z ∈ support (progRun (drivenRun stop fuel P H sp samples cs) E₀),
      NoStopBefore stop samples z.1.2
  | .ret _, _, _, _, _, _, _, z, hz | .fail, _, _, _, _, _, _, z, hz => by
    simp only [drivenRun, progRun_pure, support_pure, Set.mem_singleton_iff] at hz
    exact hz ▸ noStopBefore_nil _ _
  | .read k, H, sp, samples, cs, E₀, h0, z, hz => by
    simp only [drivenRun, progRun_bind, progRun_pure, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨v, -, t, ht, rfl⟩ := hz
    exact noStopBefore_cons h0 (by
      simpa [sampleValues] using noStopBefore_drivenRun stop fuel _ _ _ _ cs _ h0 t ht)
  | .sample k, H, sp, samples, cs, E₀, h0, z, hz => by
    simp only [drivenRun, progRun_bind, mem_support_bind_iff] at hz
    obtain ⟨v, -, hz⟩ := hz
    by_cases hs : stop (samples ++ [v.1.1]) = true
    · simp only [hs, ↓reduceIte, progRun_pure, support_pure, Set.mem_singleton_iff] at hz
      exact hz ▸ noStopBefore_cons h0 (noStopBefore_nil _ _)
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, progRun_bind, progRun_pure,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      exact noStopBefore_cons h0 (by
        simpa [sampleValues] using noStopBefore_drivenRun stop fuel _ _ _ _ cs _
          (Bool.eq_false_iff.2 hs) t ht)
  | .grind bits k, H, sp, samples, cs, E₀, h0, z, hz => by
    simp only [drivenRun, progRun_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨_ | n, E₁⟩, -, hz⟩ := hz
    · simp only [progRun_pure, support_pure, Set.mem_singleton_iff] at hz
      exact hz ▸ noStopBefore_nil _ _
    · simp only [progRun_bind, progRun_pure, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨v, -, t, ht, rfl⟩ := hz
      exact noStopBefore_drivenRun stop fuel _ _ _ _ cs _ h0 t ht
  | .commit ht w row k, H, sp, samples, cs, E₀, h0, z, hz => by
    simp only [drivenRun, progRun_bind, progRun_pure, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, _, _, _, _, _, _, _, t, htz, rfl⟩ := hz
    exact noStopBefore_drivenRun stop fuel _ _ _ _ _ _ h0 t htz
  | .query i ps c k, H, sp, samples, cs, E₀, h0, z, hz => by
    simp only [drivenRun] at hz
    split at hz
    · simp only [progRun_pure, support_pure, Set.mem_singleton_iff] at hz
      exact hz ▸ noStopBefore_nil _ _
    · simp only [progRun_bind, progRun_pure, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨_, _, t, htz, rfl⟩ := hz
      exact noStopBefore_cons h0 (by
        simpa [sampleValues] using noStopBefore_drivenRun stop fuel _ _ _ _ cs _ h0 t htz)

/-- **A history with no proper prefix at the stop** is a prefix of a history exactly when it is a
prefix of its cut. -/
theorem prefix_cutAt_iff (bad : List Ev → Prop) [DecidablePred bad] :
    ∀ {G H : List Ev}, (∀ g, g <+: G → g ≠ G → ¬ bad g) → (G <+: H ↔ G <+: cutAt bad H)
  | [], _, _ => ⟨fun _ ↦ List.nil_prefix, fun _ ↦ List.nil_prefix⟩
  | e :: G, H, hG => by
    refine ⟨fun hp ↦ ?_, fun hp ↦ hp.trans (cutAt_prefix bad H)⟩
    obtain ⟨t, rfl⟩ := hp
    have hb : ¬ bad [] := hG [] List.nil_prefix (by simp)
    simp only [List.cons_append, cutAt, hb, ↓reduceIte, List.cons_prefix_cons, true_and]
    exact (prefix_cutAt_iff (fun g ↦ bad (e :: g)) fun g hg hne ↦
      hG (e :: g) (List.cons_prefix_cons.2 ⟨rfl, hg⟩) (by simpa using hne)).1
        (List.prefix_append _ _)

/-! ## The law of the opening on the words -/

/-- **The claims of an opening**: the claim and the two out-of-domain values of the commitment at
the points `oodPoints`, in the order of `verifyWhir`. -/
abbrev openClaims {n : ℕ} (commitment : Commitment) (claim : PcsClaim n)
    (oodPoints : List E × List E) : List (List E × E) :=
  [(claim.point.toList, claim.value), (oodPoints.1, commitment.oodValues.1),
    (oodPoints.2, commitment.oodValues.2)]

/-- **The honest opening meets the program on every tape**, at each coins of the honest prover:
`Model.Prover.proveWhir` on the lanes of level `0` against `whirLevels` from level `0`, commitment
`0` the leaves of `Prover.commit`. -/
def OpenMeets (shape : Shape) : Prop :=
  ∀ (first : Level) (rest : List Level), Model.zkLevels shape.n shape.logInvRate = first :: rest →
    ∀ (τ : ℕ → E) (claims : List (List E × E)) (words : Vector K (2 ^ shape.n))
      (x : LaneRandomness K × List SwitchRandomness), x ∈ support (honestCoins shape) →
      Meets (onTape τ)
        (Model.Prover.proveWhir (first :: rest)
          (Model.Prover.levelLanes first words.toArray x.1) claims x.2)
        (Model.whirLevels 0 (first :: rest) (Model.inputClaim first claims))
        [level0Commit shape first (Model.Prover.levelLanes first words.toArray x.1)] []

/-- **The honest opening meets the program on every tape** at each valid shape (`meets_open` with
the lengths of the coins, `honestCoins_fit`). -/
theorem openMeets {shape : Shape} (hvalid : shape.Valid) :
    OpenMeets shape := fun _ _ hl τ claims words x hx ↦
  meets_open τ hvalid hl claims words x.1 x.2 (honestCoins_fit hvalid hl hx).1
    (honestCoins_fit hvalid hl hx).2

/-- **The simulator's run of the opening at the coins `x`**, with its history. It is
`labelRunHist` of `Model.Prover.proveWhir` on the lanes of `words`, beside `verifyWhir`, from the
tree of level `0` with the levels `treeLevels` and the labels `labels`. -/
noncomputable def openHist (shape : Shape) (first : Level)
    (rest : List Level) (commitment : Commitment) (claim : PcsClaim shape.n)
    (oodPoints : List E × List E) (words : Vector K (2 ^ shape.n))
    (treeLevels : List (Array Digest256)) (labels : List KeccakState) (sp : Sponge)
    (x : LaneRandomness K × List SwitchRandomness) :
    Rpm.ProgrammingComp (Option Bytes × List Ev) :=
  let lanes := Model.Prover.levelLanes first words.toArray x.1
  let codes := lanes.map fun lane ↦ Model.Prover.encode first (lane.map ofK)
  labelRunHist (badBetas (first :: rest)) (2 ^ 25)
    (Model.verifyWhir shape commitment claim oodPoints)
    (some (Model.Prover.proveWhir (first :: rest) lanes
      (openClaims commitment claim oodPoints) x.2))
    sp [] [((⟨first.logDomain, Model.Prover.firstWord codes, treeLevels.toArray⟩, labels),
      shape.lanes)]

open Classical in
/-- **The simulator's runs on two word vectors with the same claims have one law** of their
proofs, histories and edges ([CFW26] Theorem 4.7 in the programmable game). The run on the words of
an outcome is the run driven by its history times the probability that the history is a prefix of
the opening on the tape of the history (`prEvent_labelRunHist_eq`). That history stops at its first
all-zero group of pad weights, so the prefix is one of the stopped opening, whose law does not
depend on the words (`openRun_stopped_evalDistEq`). -/
theorem openHist_evalDistEq
    {shape : Shape} (hvalid : shape.Valid)
    {first : Level} {rest : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = first :: rest)
    (words₁ words₂ : Vector K (2 ^ shape.n))
    (commitment : Commitment) (claim : PcsClaim shape.n) (oodPoints : List E × List E)
    (hclaims₁ : ∀ p ∈ openClaims commitment claim oodPoints, p.1.length = shape.n ∧
      multilinearEval (words₁.toList.map ofK) p.1 = p.2)
    (hclaims₂ : ∀ p ∈ openClaims commitment claim oodPoints, p.1.length = shape.n ∧
      multilinearEval (words₂.toList.map ofK) p.1 = p.2)
    (treeLevels : List (Array Digest256)) (labels : List KeccakState) (sp : Sponge)
    (E₀ : PermutationEdges KeccakState) :
    (honestCoins shape >>= fun x ↦ progRun (openHist shape first rest commitment claim
      oodPoints words₁ treeLevels labels sp x) E₀) =ᵈ
    (honestCoins shape >>= fun x ↦ progRun (openHist shape first rest commitment claim
      oodPoints words₂ treeLevels labels sp x) E₀) := by
  refine evalDistEq_of_forall_prEvent_eq_output fun o ↦ ?_
  have hP : Model.verifyWhir shape commitment claim oodPoints =
      Model.whirLevels 0 (first :: rest)
        (Model.inputClaim first (openClaims commitment claim oodPoints)) := by
    simp only [Model.verifyWhir, hl]
  have hfac : ∀ words : Vector K (2 ^ shape.n), Pr{let y ← (honestCoins shape >>= fun x ↦
      progRun (openHist shape first rest commitment claim oodPoints words treeLevels
        labels sp x) E₀)}[y = o] =
      Pr{let y ← progRun (drivenRun (badBetas (first :: rest)) (2 ^ 25)
        (Model.verifyWhir shape commitment claim oodPoints) o.1.2 sp []
        [((⟨first.logDomain, fun _ ↦ [], treeLevels.toArray⟩, labels), shape.lanes)])
          E₀}[y = o] *
      Pr{let x ← honestCoins shape}[o.1.2 <+: (openRun (onTape (historyTape o.1.2))
        shape (openClaims commitment claim oodPoints) words x.1 x.2).1] := by
    intro words
    rw [prEvent_bind_eq_tsum, prEvent_eq_tsum_ite (honestCoins shape), ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ support (honestCoins shape)
    · rw [openHist, hP, prEvent_labelRunHist_eq _ _ _ _ _ _ _ _ [] E₀ o
        (openMeets hvalid first rest hl _ _ words x hx) (.cons ⟨rfl, rfl⟩ .nil)]
      simp only [openRun_eq hl, List.map_cons, List.map_nil, eraseWord, List.nil_append]
      split_ifs with hp <;> simp [mul_comm]
    · have h0 : Pr{let z ← honestCoins shape}[z = x] = 0 :=
        not_not.1 ((mem_support_iff_prEvent_ne_zero _ _).not.mp hx)
      simp [h0]
  rw [hfac words₁, hfac words₂]
  by_cases hD : Pr{let y ← (progRun (drivenRun (badBetas (first :: rest)) (2 ^ 25)
      (Model.verifyWhir shape commitment claim oodPoints) o.1.2 sp []
      [((⟨first.logDomain, fun _ ↦ [], treeLevels.toArray⟩, labels), shape.lanes)])
        E₀)}[y = o] = 0
  · rw [hD, zero_mul, zero_mul]
  congr 1
  have hns := noStopBefore_drivenRun _ _ _ _ _ [] _ E₀ (badBetas_nil _) o
    ((mem_support_iff_prEvent_ne_zero _ _).2 hD)
  have hiff : ∀ R : List Ev × Option (List (List E)),
      o.1.2 <+: R.1 ↔ o.1.2 <+: (stopOpen (first :: rest) R).1 := fun R ↦
    prefix_cutAt_iff (BadHistory (first :: rest)) fun g hg hne ↦ by
      simpa [BadHistory] using hns g hg hne
  have key := (openRun_stopped_evalDistEq hvalid words₁ words₂
    hclaims₁ hclaims₂ (onTape (historyTape o.1.2))).prEvent_eq (fun R ↦ o.1.2 <+: R.1)
  simp only [prEvent_map, hl, ← hiff] at key
  exact key

/-! ## The opening of the simulator on the words -/

/-- The coins of the honest prover before an independent draw `Y`, compared after it. -/
private theorem coins_bind_evalDistEq {shape : Shape} {δ ε : Type} (Y : ProbComp δ)
    {G₁ G₂ : LaneRandomness K → List SwitchRandomness → δ → ProbComp ε}
    (h : ∀ z, (honestCoins shape >>= fun x ↦ G₁ x.1 x.2 z) =ᵈ
      (honestCoins shape >>= fun x ↦ G₂ x.1 x.2 z)) :
    ((Model.Prover.sampleCommitRandomness shape).toProbComp >>= fun r ↦
      (Model.Prover.sampleProveRandomness shape).toProbComp >>= fun coins ↦
        Y >>= fun z ↦ G₁ r coins z) =ᵈ
    ((Model.Prover.sampleCommitRandomness shape).toProbComp >>= fun r ↦
      (Model.Prover.sampleProveRandomness shape).toProbComp >>= fun coins ↦
        Y >>= fun z ↦ G₂ r coins z) := by
  have hform : ∀ G : LaneRandomness K → List SwitchRandomness → δ → ProbComp ε,
      ((Model.Prover.sampleCommitRandomness shape).toProbComp >>= fun r ↦
        (Model.Prover.sampleProveRandomness shape).toProbComp >>= fun coins ↦
          Y >>= fun z ↦ G r coins z) =
      (honestCoins shape >>= fun x ↦ Y >>= fun z ↦ G x.1 x.2 z) := fun G ↦ by
    simp [honestCoins, bind_assoc]
  rw [hform, hform]
  exact (EvalDistEq.bind_bind_swap _ _ _).trans
    ((EvalDistEq.bind_right _ h).trans (EvalDistEq.bind_bind_swap _ _ _))

/-- Two computations with one law after `X` have one law whatever follows. -/
private theorem hist_bind_evalDistEq {γ σ ε : Type} {X : ProbComp γ}
    {H₁ H₂ : γ → ProbComp σ} (R : σ → ProbComp ε) (h : (X >>= H₁) =ᵈ (X >>= H₂)) :
    (X >>= fun x ↦ H₁ x >>= R) =ᵈ (X >>= fun x ↦ H₂ x >>= R) := by
  simpa only [bind_assoc] using h.bind_left R

/-- **The simulator's openings on two word maps have one law** of their proofs and edges, from
edges on which the out-of-domain points of the root are `v`, if the words of the claims of the
opening at `v` are in scope and have their values. -/
theorem labelOpenOn_evalDistEq
    {shape : Shape}
    (wordsOf₁ wordsOf₂ : List (List E × E) → Vector K (2 ^ shape.n)) (s : LabelState)
    (commitment : Commitment) (claim : PcsClaim shape.n) {E₀ : PermutationEdges KeccakState}
    {v : List E × List E}
    (hood : progRun (oodPointsWith progCall shape commitment.root) E₀ = pure (v, E₀))
    (hclaims₁ : ∀ p ∈ openClaims commitment claim v, p.1.length = shape.n ∧
      multilinearEval ((wordsOf₁ (openClaims commitment claim v)).toList.map ofK) p.1 = p.2)
    (hclaims₂ : ∀ p ∈ openClaims commitment claim v, p.1.length = shape.n ∧
      multilinearEval ((wordsOf₂ (openClaims commitment claim v)).toList.map ofK) p.1 = p.2) :
    progRun (labelOpenOn shape wordsOf₁ s commitment claim) E₀ =ᵈ
      progRun (labelOpenOn shape wordsOf₂ s commitment claim) E₀ := by
  obtain ⟨z0, z1⟩ := v
  unfold labelOpenOn
  split
  · rename_i hvalid
    split
    · exact EvalDistEq.rfl
    · rename_i levels first rest hl
      simp only [progRun_bind, progRun_coins, bind_map_left, hood, pure_bind]
      refine coins_bind_evalDistEq _ fun z ↦ ?_
      simp only [labelRunFrom_eq, progRun_map, bind_map_left]
      exact hist_bind_evalDistEq _ (openHist_evalDistEq hvalid hl _ _
        commitment claim (z0, z1) hclaims₁ hclaims₂ s.levels s.labels _ z.2)
  · exact EvalDistEq.rfl

/-! ## The exchange in the programmable game -/

/-- **`H_3 = H_4`.** The opening on the words and on the dummy words of the three claims have one
law of the adversary's bit (`labelOpenOn_evalDistEq` at each state that the game reaches). -/
theorem progGame_words_dummy
    (adversary : ZeroKnowledgeAdversary) (p : Bool → Prop) :
    Pr{let a ← progGame (toProgOracle (wordsExperiment adversary))}[p a] =
      Pr{let a ← progGame (toProgOracle
        (zeroKnowledgeIdealExperiment labelSimulator adversary))}[p a] := by
  have h : progRun (wordsExperiment adversary) [] =ᵈ
      progRun (zeroKnowledgeIdealExperiment labelSimulator adversary) [] := by
    simp only [wordsExperiment, zeroKnowledgeIdealExperiment, labelSimulator,
      toProgrammingComp_oodPointsWith, progRun_bind]
    refine EvalDistEq.bind_congr_of_support _ fun w₁ hw₁ ↦ ?_
    have hB₁ := (progRun_holds _ (by simp [RpmVcv.Balanced]) w₁ hw₁).1
    rcases w₁ with ⟨⟨⟨choice, hv⟩, state⟩, E₁⟩
    refine EvalDistEq.bind_congr_of_support _ fun w₂ hw₂ ↦ ?_
    have hB₂ := (progRun_holds _ hB₁ w₂ hw₂).1
    rcases w₂ with ⟨⟨root, st⟩, E₂⟩
    refine EvalDistEq.bind_congr_of_support _ fun w₃ hw₃ ↦ ?_
    have hB₃ := (progRun_holds _ hB₂ w₃ hw₃).1
    obtain ⟨hlen0, hlen1, hstay⟩ := oodPoints_stay hw₃
    rcases w₃ with ⟨⟨z0, z1⟩, E₃⟩
    refine EvalDistEq.bind_congr_of_support _ fun w₄ hw₄ ↦ ?_
    have hH₄ := (progRun_holds _ hB₃ w₄ hw₄).2
    rcases w₄ with ⟨⟨point, state'⟩, E₄⟩
    have hwords : ∀ c ∈ openClaims ⟨root, multilinearEval (choice.words.toList.map ofK) z0,
        multilinearEval (choice.words.toList.map ofK) z1⟩ (choice.claimAt point) (z0, z1),
        c.1.length = choice.shape.n ∧ multilinearEval (choice.words.toList.map ofK) c.1 = c.2 := by
      simp only at hlen0 hlen1
      simp [openClaims, CompletenessChoice.claimAt, hlen0, hlen1]
    have hdummy := dummyWords_spec choice.words fun c hc ↦ (hwords c hc).2
    have hopen := labelOpenOn_evalDistEq (fun _ ↦ choice.words)
      (dummyWords choice.shape.n) st ⟨root, multilinearEval (choice.words.toList.map ofK) z0,
        multilinearEval (choice.words.toList.map ofK) z1⟩ (choice.claimAt point) (hstay _ hH₄)
      hwords fun c hc ↦ ⟨(hwords c hc).1, hdummy c hc⟩
    exact EvalDistEq.bind_left hopen _
  have hg : ∀ c : Rpm.ProgrammingComp Bool,
      progGame (toProgOracle c) = Prod.fst <$> progRun c [] := fun c ↦ by
    simp [progGame, progRun, StateT.run'_eq]
  rw [hg, hg]
  exact (h.map Prod.fst).prEvent_eq p

end

end LeanPcs.Zk
