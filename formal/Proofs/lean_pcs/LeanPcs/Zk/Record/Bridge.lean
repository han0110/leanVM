/-
  LeanPcs.Zk.Record.Bridge

  The bridge from the log of the ideal game to the algebra of the hidden leaves: the public record
  of a run does not read the inputs of the tree calls that are never installed.
-/

module

public import LeanPcs.Zk.Hit.TreeIndex
public import LeanPcs.Zk.Hidden.Levels
public import LeanPcs.Zk.Hit.Level0
import LeanPcs.Parameters.Shape

/-!
# The bridge from the log to the algebra

* `TabRel`: two tables with the same live edges by membership, each live set injective, and a list
  of edges in both tables.
* `TabCouples`, `couples_step`, `couples_reserve`: one operation of the ideal game on two such
  tables gives one answer and two such tables again, in a coupling.
* `PubSim`: two computations that make the same operations, except the inputs of tree calls, and
  that install only edges of tree calls with one input in both.
* `PubSim.evalDistEq`: two such computations, run from two tables related by `TabRel` and two logs
  with one public record, have one law of their public records and of their results through two
  maps `f₁`, `f₂` that agree on each pair of related results.
* `CallsOnly`, `pubSim_reservedTree`, `pubSim_zkInstall`: the walks of the game. Coins and
  ordinary calls relate to themselves; two trees of words of one length are related, with the
  edges of each leaf where the words agree in the list of edges; their installations at such
  leaves are the same.
* `leafWord`, `LeafAlgebraRowsAllTapes`: the word of tree `i` as a function of the honest coins,
  and the algebra bound on its first block given a prefix of the history of the honest opening.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Prover LeanPcs
  LeanPcs.Prover LeanPcs.RpmVcv OracleComp OracleSpec Common
open scoped ENNReal

@[expose] public section

/-! ## Two tables that the public record does not tell apart -/

/-- **Two tables that the public record does not tell apart**: the same live edges by
membership, each live set injective, and every edge of `I` in both tables. The live lists can
differ: `Table.install` makes every copy of an edge live, a reserved copy with a hidden input
too. -/
structure TabRel (I : List (KeccakState × KeccakState)) (t₁ t₂ : Table KeccakState) : Prop where
  live_iff : ∀ e, e ∈ t₁.live ↔ e ∈ t₂.live
  inj : EdgesInj t₁.live
  mem : ∀ e ∈ I, e ∈ t₁.all ∧ e ∈ t₂.all

private theorem TabRel.inj₂ {I : List (KeccakState × KeccakState)} {t₁ t₂ : Table KeccakState}
    (h : TabRel I t₁ t₂) : EdgesInj t₂.live := fun e he e' he' hc ↦
  h.inj e ((h.live_iff e).2 he) e' ((h.live_iff e').2 he') hc

/-- Two related tables give one forward lookup of every input. -/
theorem TabRel.forward {I : List (KeccakState × KeccakState)} {t₁ t₂ : Table KeccakState}
    (h : TabRel I t₁ t₂) (x : KeccakState) :
    forwardLookup t₁.live x = forwardLookup t₂.live x := by
  refine Option.ext fun y ↦ ?_
  rw [forwardLookup_eq_some_iff_of_inj h.inj, forwardLookup_eq_some_iff_of_inj h.inj₂,
    h.live_iff]

/-- Two related tables give one inverse lookup of every output. -/
theorem TabRel.inverse {I : List (KeccakState × KeccakState)} {t₁ t₂ : Table KeccakState}
    (h : TabRel I t₁ t₂) (y : KeccakState) :
    inverseLookup t₁.live y = inverseLookup t₂.live y := by
  refine Option.ext fun x ↦ ?_
  rw [inverseLookup_eq_some_iff_of_inj h.inj, inverseLookup_eq_some_iff_of_inj h.inj₂,
    h.live_iff]

private theorem TabRel.map_snd {I : List (KeccakState × KeccakState)} {t₁ t₂ : Table KeccakState}
    (h : TabRel I t₁ t₂) (y : KeccakState) :
    y ∈ t₁.live.map Prod.snd ↔ y ∈ t₂.live.map Prod.snd := by
  simp only [List.mem_map]
  exact ⟨fun ⟨e, he, hy⟩ ↦ ⟨e, (h.live_iff e).1 he, hy⟩,
    fun ⟨e, he, hy⟩ ↦ ⟨e, (h.live_iff e).2 he, hy⟩⟩

/-- Two related tables have the same inputs of live edges. -/
theorem TabRel.map_fst {I : List (KeccakState × KeccakState)} {t₁ t₂ : Table KeccakState}
    (h : TabRel I t₁ t₂) (x : KeccakState) :
    x ∈ t₁.live.map Prod.fst ↔ x ∈ t₂.live.map Prod.fst := by
  simp only [List.mem_map]
  exact ⟨fun ⟨e, he, hx⟩ ↦ ⟨e, (h.live_iff e).1 he, hx⟩,
    fun ⟨e, he, hx⟩ ↦ ⟨e, (h.live_iff e).2 he, hx⟩⟩

/-- A live edge at a fresh input and a fresh output, added to both tables. -/
theorem TabRel.cons_live {I : List (KeccakState × KeccakState)} {t₁ t₂ : Table KeccakState}
    (h : TabRel I t₁ t₂) {x y : KeccakState} (hx : x ∉ t₁.live.map Prod.fst)
    (hy : y ∉ t₁.live.map Prod.snd) :
    TabRel I (((x, y), true) :: t₁) (((x, y), true) :: t₂) where
  live_iff e := by simp only [Table.live_cons_true, List.mem_cons, h.live_iff]
  inj := by rw [Table.live_cons_true]; exact h.inj.cons hx hy
  mem e he := by
    simp only [Table.all_cons, List.mem_cons]
    exact ⟨.inr (h.mem e he).1, .inr (h.mem e he).2⟩

/-- **A tree call in both tables**: a reserved edge each, and one more edge of `I` when the inputs
agree. -/
theorem TabRel.cons_reserve {I : List (KeccakState × KeccakState)} {t₁ t₂ : Table KeccakState}
    (h : TabRel I t₁ t₂) (x₁ x₂ y : KeccakState) :
    TabRel (if x₁ = x₂ then (x₁, y) :: I else I) (((x₁, y), false) :: t₁)
      (((x₂, y), false) :: t₂) where
  live_iff e := by simp only [Table.live_cons_false, h.live_iff]
  inj := by rw [Table.live_cons_false]; exact h.inj
  mem e he := by
    simp only [Table.all_cons, List.mem_cons]
    split at he
    · next hx =>
      subst hx
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨.inl rfl, .inl rfl⟩
      · exact ⟨.inr (h.mem e he).1, .inr (h.mem e he).2⟩
    · exact ⟨.inr (h.mem e he).1, .inr (h.mem e he).2⟩

/-- Two related tables block the installation of an edge of `I` alike. -/
theorem TabRel.blocked {I : List (KeccakState × KeccakState)} {t₁ t₂ : Table KeccakState}
    (h : TabRel I t₁ t₂) {x y : KeccakState} (hxy : (x, y) ∈ I) :
    t₁.blocked x y = t₂.blocked x y := by
  simp only [Table.blocked, (h.mem _ hxy).1, (h.mem _ hxy).2, decide_true, Bool.true_and]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [List.any_eq_true]
  exact ⟨fun ⟨e, he, hp⟩ ↦ ⟨e, (h.live_iff e).1 he, hp⟩,
    fun ⟨e, he, hp⟩ ↦ ⟨e, (h.live_iff e).2 he, hp⟩⟩

/-- **An installation that is not blocked**, of an edge of `I`, in both tables. -/
theorem TabRel.install {I : List (KeccakState × KeccakState)} {t₁ t₂ : Table KeccakState}
    (h : TabRel I t₁ t₂) {x y : KeccakState} (hxy : (x, y) ∈ I)
    (hb : t₁.blocked x y = false) : TabRel I (t₁.install x y) (t₂.install x y) where
  live_iff e := by
    rw [Table.mem_live_install, Table.mem_live_install, h.live_iff]
    simp only [(h.mem _ hxy).1, (h.mem _ hxy).2]
  inj := by
    have hfree : ∀ e ∈ t₁.live, e ≠ (x, y) → ¬ (e.1 = x ∨ e.2 = y) := fun e he hne hc ↦ by
      simp only [Table.blocked, (h.mem _ hxy).1, decide_true, Bool.true_and,
        List.any_eq_false] at hb
      exact hb e he (decide_eq_true ⟨hne, hc⟩)
    intro e he e' he' hc
    rw [Table.mem_live_install] at he he'
    rcases he with he | ⟨rfl, -⟩ <;> rcases he' with he' | ⟨rfl, -⟩
    · exact h.inj e he e' he' hc
    · by_contra hne
      exact hfree e he hne hc
    · by_contra hne
      exact hfree e' he' (Ne.symm hne) (hc.imp Eq.symm Eq.symm)
    · rfl
  mem e he := by rw [Table.all_install, Table.all_install]; exact h.mem e he

/-! ## Couplings -/

/-- **A coupling of two laws along `R`**: continuations that agree in law on every pair of `R`
give binds that agree in law. -/
def TabCouples {γ₁ γ₂ : Type} (R : γ₁ → γ₂ → Prop) (p₁ : ProbComp γ₁) (p₂ : ProbComp γ₂) : Prop :=
  ∀ (δ : Type) (K₁ : γ₁ → ProbComp δ) (K₂ : γ₂ → ProbComp δ), (∀ a b, R a b → K₁ a =ᵈ K₂ b) →
    p₁ >>= K₁ =ᵈ p₂ >>= K₂

private theorem couples_pure {γ₁ γ₂ : Type} {R : γ₁ → γ₂ → Prop} {a : γ₁} {b : γ₂} (h : R a b) :
    TabCouples R (pure a) (pure b) := fun _ K₁ K₂ hK ↦ by
  simpa only [pure_bind] using hK a b h

/-- Maps that send `R` into `R'` turn a coupling along `R` into one along `R'`. -/
theorem TabCouples.map {γ₁ γ₂ ε₁ ε₂ : Type} {R : γ₁ → γ₂ → Prop} {R' : ε₁ → ε₂ → Prop}
    {p₁ : ProbComp γ₁} {p₂ : ProbComp γ₂} (h : TabCouples R p₁ p₂) (φ₁ : γ₁ → ε₁) (φ₂ : γ₂ → ε₂)
    (hφ : ∀ a b, R a b → R' (φ₁ a) (φ₂ b)) : TabCouples R' (φ₁ <$> p₁) (φ₂ <$> p₂) :=
  fun _ K₁ K₂ hK ↦ by
    simpa only [bind_map_left] using h _ (fun a ↦ K₁ (φ₁ a)) (fun b ↦ K₂ (φ₂ b))
      fun a b hab ↦ hK _ _ (hφ a b hab)

/-- Two laws that agree couple along equality on the support. -/
private theorem couples_of_evalDistEq {γ : Type} {p₁ p₂ : ProbComp γ} (h : p₁ =ᵈ p₂) :
    TabCouples (fun a b ↦ a = b ∧ a ∈ support p₁) p₁ p₂ := fun _ _ K₂ hK ↦
  (EvalDistEq.bind_congr_of_support p₁ fun a ha ↦ hK a a ⟨rfl, ha⟩).trans (h.bind_left K₂)

/-! ## One operation on two tables -/

/-- **One operation that is not a tree call**, on two tables that the public record does not
tell apart, installing only an edge of `I`: one answer, and two such tables. -/
theorem couples_step {I : List (KeccakState × KeccakState)} {t₁ t₂ : Table KeccakState}
    (ht : TabRel I t₁ t₂) (op : EdgeOp KeccakState) (hres : ∀ x, op ≠ .reserve x)
    (hins : ∀ x y, op = .install x y → (x, y) ∈ I) :
    TabCouples (fun z₁ z₂ ↦ z₁.1 = z₂.1 ∧ TabRel I z₁.2 z₂.2) ((RpmVcv.idealImpl op).run t₁)
      ((RpmVcv.idealImpl op).run t₂) := by
  rcases op with n | (x | y) | x | ⟨x, y⟩
  · have h := TabCouples.map (couples_of_evalDistEq (EvalDistEq.refl ($[0..n])))
      (fun i ↦ (i, t₁)) (fun i ↦ (i, t₂))
      (R' := fun z₁ z₂ ↦ z₁.1 = z₂.1 ∧ TabRel I z₁.2 z₂.2) fun a b hab ↦ ⟨hab.1, ht⟩
    simpa [RpmVcv.idealImpl] using h
  · simp only [RpmVcv.idealImpl, StateT.run_mk, ← ht.forward x]
    rcases hl : forwardLookup t₁.live x with _ | y
    · dsimp only
      have hx : x ∉ t₁.live.map Prod.fst := fun hx ↦ fwdLookup_eq_none_iff.mp hl hx
      have hfree := ht.inj.exists_not_mem_snd hx
      refine TabCouples.map
        (couples_of_evalDistEq (uniformAvoiding_congr ht.map_snd)) _ _
        fun a b ⟨hab, ha⟩ ↦ ⟨hab, ?_⟩
      subst hab
      exact ht.cons_live hx (not_mem_of_mem_support_uniformAvoiding (freeCount_pos.mpr hfree) ha)
    · exact couples_pure ⟨rfl, ht⟩
  · simp only [RpmVcv.idealImpl, StateT.run_mk, ← ht.inverse y]
    rcases hl : inverseLookup t₁.live y with _ | x
    · dsimp only
      have hy : y ∉ t₁.live.map Prod.snd := fun hy ↦ invLookup_eq_none_iff.mp hl hy
      have hfree := ht.inj.exists_not_mem_fst hy
      refine TabCouples.map
        (couples_of_evalDistEq (uniformAvoiding_congr ht.map_fst)) _ _
        fun a b ⟨hab, ha⟩ ↦ ⟨hab, ?_⟩
      subst hab
      exact ht.cons_live (not_mem_of_mem_support_uniformAvoiding (freeCount_pos.mpr hfree) ha) hy
    · exact couples_pure ⟨rfl, ht⟩
  · exact absurd rfl (hres x)
  · have hxy := hins x y rfl
    simp only [RpmVcv.idealImpl, StateT.run_mk, ← ht.blocked hxy]
    by_cases hb : t₁.blocked x y = true
    · simp only [hb, ↓reduceIte]
      exact couples_pure ⟨rfl, ht⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact couples_pure ⟨rfl, ht.install hxy (by simpa using hb)⟩

/-- **A tree call on two tables** at two inputs: one uniform answer, and two such tables, the
edge in `I` when the inputs agree. -/
theorem couples_reserve {I : List (KeccakState × KeccakState)} {t₁ t₂ : Table KeccakState}
    (ht : TabRel I t₁ t₂) (x₁ x₂ : KeccakState) :
    TabCouples (fun (z₁ z₂ : KeccakState × Table KeccakState) ↦ z₁.1 = z₂.1 ∧
        TabRel (if x₁ = x₂ then (x₁, z₁.1) :: I else I) z₁.2 z₂.2)
      ((RpmVcv.idealImpl (.reserve x₁)).run t₁) ((RpmVcv.idealImpl (.reserve x₂)).run t₂) := by
  simp only [RpmVcv.idealImpl, StateT.run_mk]
  refine TabCouples.map (couples_of_evalDistEq (EvalDistEq.refl ($ᵗ KeccakState))) _ _
    fun a b ⟨hab, _⟩ ↦ ⟨hab, ?_⟩
  subst hab
  exact ht.cons_reserve x₁ x₂ a

/-! ## Two computations with hidden inputs of tree calls -/

/-- **Two computations that the public record does not tell apart**: they make the same
operations in the same order, except the inputs of tree calls, and they install only edges of
`I`, the tree calls so far with one input in both. `I` grows by each tree call whose inputs
agree. At the end, `R I` relates the two results. -/
inductive PubSim {α β : Type} (R : List (KeccakState × KeccakState) → α → β → Prop) :
    List (KeccakState × KeccakState) → ZkComp α → ZkComp β → Prop
  | pure {I : List (KeccakState × KeccakState)} {a : α} {b : β} : R I a b →
      PubSim R I (Pure.pure a) (Pure.pure b)
  | step {I : List (KeccakState × KeccakState)} (op : EdgeOp KeccakState)
      {k₁ : op.Answer → ZkComp α} {k₂ : op.Answer → ZkComp β} :
      (∀ x, op ≠ .reserve x) → (∀ x y, op = .install x y → (x, y) ∈ I) →
      (∀ a, PubSim R I (k₁ a) (k₂ a)) → PubSim R I (zkAsk op >>= k₁) (zkAsk op >>= k₂)
  | reserve {I : List (KeccakState × KeccakState)} (x₁ x₂ : KeccakState)
      {k₁ : KeccakState → ZkComp α} {k₂ : KeccakState → ZkComp β} :
      (∀ y, PubSim R (if x₁ = x₂ then (x₁, y) :: I else I) (k₁ y) (k₂ y)) →
      PubSim R I (zkAsk (.reserve x₁) >>= k₁) (zkAsk (.reserve x₂) >>= k₂)

namespace PubSim

variable {α β γ δ : Type}

/-- A simulation along `R` is one along every relation that `R` implies. -/
theorem mono {R R' : List (KeccakState × KeccakState) → α → β → Prop}
    {I : List (KeccakState × KeccakState)} {g₁ : ZkComp α} {g₂ : ZkComp β}
    (h : PubSim R I g₁ g₂) (hR : ∀ I a b, R I a b → R' I a b) : PubSim R' I g₁ g₂ := by
  induction h with
  | pure hr => exact .pure (hR _ _ _ hr)
  | step op hres hins _ ih => exact .step op hres hins ih
  | reserve x₁ x₂ _ ih => exact .reserve x₁ x₂ ih

/-- **Two related binds**: related first parts, then related continuations at related results. -/
theorem bind {R : List (KeccakState × KeccakState) → α → β → Prop}
    {R' : List (KeccakState × KeccakState) → γ → δ → Prop}
    {I : List (KeccakState × KeccakState)} {g₁ : ZkComp α} {g₂ : ZkComp β}
    (h : PubSim R I g₁ g₂) {f₁ : α → ZkComp γ} {f₂ : β → ZkComp δ}
    (hf : ∀ I' a b, R I' a b → PubSim R' I' (f₁ a) (f₂ b)) :
    PubSim R' I (g₁ >>= f₁) (g₂ >>= f₂) := by
  induction h with
  | pure hr => simpa only [pure_bind] using hf _ _ _ hr
  | step op hres hins _ ih =>
    rw [bind_assoc, bind_assoc]
    exact .step op hres hins fun a ↦ ih a
  | reserve x₁ x₂ _ ih =>
    rw [bind_assoc, bind_assoc]
    exact .reserve x₁ x₂ fun y ↦ ih y

end PubSim

/-- **One operation of the logged game, then a continuation.** -/
theorem run_zkAsk_bind {α : Type} (op : EdgeOp KeccakState) (k : op.Answer → ZkComp α)
    (s : Table KeccakState × ZkLog) :
    (simulateQ logImpl (zkAsk op >>= k)).run s = (RpmVcv.idealImpl op).run s.1 >>= fun z ↦
      (simulateQ logImpl (k z.1)).run (z.2, s.2 ++ [⟨op, z.1⟩]) := by
  simp only [simulateQ_bind, StateT.run_bind, zkAsk, simulateQ_query, logImpl,
    OracleQuery.cont_query, OracleQuery.input_query, id_map, StateT.run_mk, bind_map_left]
  rfl

/-- One entry more on two logs with one public record. -/
theorem publicRecord_append_singleton {L₁ L₂ : ZkLog}
    {e₁ e₂ : (op : EdgeOp KeccakState) × op.Answer} (hL : publicRecord L₁ = publicRecord L₂)
    (he : publicEntry e₁ = publicEntry e₂) :
    publicRecord (L₁ ++ [e₁]) = publicRecord (L₂ ++ [e₂]) := by
  simp only [publicRecord, List.filterMap_append] at hL ⊢
  rw [hL, List.filterMap_cons, List.filterMap_cons, he]

/-- **The core**: two computations related by `PubSim R I`, run from two tables related by
`TabRel I` and two logs with one public record, have one law of their public records and of their
results through `f₁` and `f₂`, if `f₁ a = f₂ b` whenever `R` relates `a` and `b`. -/
theorem PubSim.evalDistEq {α β γ : Type} {R : List (KeccakState × KeccakState) → α → β → Prop}
    {I : List (KeccakState × KeccakState)} {g₁ : ZkComp α} {g₂ : ZkComp β}
    (h : PubSim R I g₁ g₂) (f₁ : α → γ) (f₂ : β → γ) (hf : ∀ I a b, R I a b → f₁ a = f₂ b) :
    ∀ {t₁ t₂ : Table KeccakState} {L₁ L₂ : ZkLog}, TabRel I t₁ t₂ →
      publicRecord L₁ = publicRecord L₂ →
      (fun z ↦ (f₁ z.1, publicRecord z.2.2)) <$> (simulateQ logImpl g₁).run (t₁, L₁) =ᵈ
        (fun z ↦ (f₂ z.1, publicRecord z.2.2)) <$> (simulateQ logImpl g₂).run (t₂, L₂) := by
  induction h with
  | pure hr =>
    intro t₁ t₂ L₁ L₂ _ hL
    simp only [simulateQ_pure, StateT.run_pure, map_pure, hf _ _ _ hr, hL]
    exact EvalDistEq.rfl
  | step op hres hins _ ih =>
    intro t₁ t₂ L₁ L₂ ht hL
    rw [run_zkAsk_bind, run_zkAsk_bind, map_bind, map_bind]
    refine couples_step ht op hres hins _ _ _ fun z₁ z₂ ⟨hz, ht'⟩ ↦ ?_
    obtain ⟨a, t₁'⟩ := z₁
    obtain ⟨b, t₂'⟩ := z₂
    dsimp only at hz ht' ⊢
    subst hz
    exact ih a ht' (publicRecord_append_singleton hL rfl)
  | reserve x₁ x₂ _ ih =>
    intro t₁ t₂ L₁ L₂ ht hL
    rw [run_zkAsk_bind, run_zkAsk_bind, map_bind, map_bind]
    refine couples_reserve ht x₁ x₂ _ _ _ fun z₁ z₂ ⟨hz, ht'⟩ ↦ ?_
    obtain ⟨a, t₁'⟩ := z₁
    obtain ⟨b, t₂'⟩ := z₂
    dsimp only at hz ht' ⊢
    subst hz
    exact ih a ht' (publicRecord_append_singleton hL rfl)

/-! ## Walks of the game -/

/-- **A computation of coins and ordinary calls only**: from every list of edges it is related to
itself, with one result and the same list at the end. -/
def CallsOnly {α : Type} (g : ZkComp α) : Prop :=
  ∀ I, PubSim (fun I' a b ↦ I' = I ∧ a = b) I g g

namespace CallsOnly

variable {α β γ : Type}

/-- A `pure` makes no operation. -/
theorem pure (a : α) : CallsOnly (Pure.pure a : ZkComp α) := fun _ ↦ .pure ⟨rfl, rfl⟩

/-- One operation that is neither a tree call nor an installation, a coin or an ordinary call. -/
theorem zkAsk (op : EdgeOp KeccakState) (hres : ∀ x, op ≠ .reserve x)
    (hins : ∀ x y, op ≠ .install x y) : CallsOnly (Zk.zkAsk op) := fun I ↦ by
  rw [← bind_pure (Zk.zkAsk op)]
  exact .step op hres (fun x y h ↦ absurd h (hins x y)) fun _ ↦ .pure ⟨rfl, rfl⟩

/-- A bind of computations of coins and ordinary calls only is one. -/
theorem bind {g : ZkComp α} {f : α → ZkComp β} (hg : CallsOnly g) (hf : ∀ a, CallsOnly (f a)) :
    CallsOnly (g >>= f) := fun I ↦
  (hg I).bind fun I' a b ⟨hI, hab⟩ ↦ by subst hI hab; exact hf a _

/-- A map of a computation of coins and ordinary calls only is one. -/
theorem map {g : ZkComp α} (hg : CallsOnly g) (f : α → β) : CallsOnly (f <$> g) := by
  rw [map_eq_bind_pure_comp]
  exact hg.bind fun _ ↦ pure _

/-- `List.mapM` of computations of coins and ordinary calls only is one. -/
theorem mapM {f : γ → ZkComp β} (hf : ∀ a, CallsOnly (f a)) :
    ∀ l : List γ, CallsOnly (l.mapM f)
  | [] => pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact (hf a).bind fun _ ↦ (mapM hf l).bind fun _ ↦ pure _

/-- An ordinary call `π x` is a computation of calls only. -/
theorem zkCall (x : KeccakState) : CallsOnly (Zk.zkCall x) :=
  zkAsk _ (fun _ h ↦ by cases h) fun _ _ h ↦ by cases h

/-- **The adversary and the coins make coins and calls only.** -/
theorem toZkComp (c : Rpm.Comp α) : CallsOnly (Zk.toZkComp c) := by
  induction c with
  | pure a => exact pure a
  | query q k ih =>
    simp only [Zk.toZkComp, Rpm.Free.interp_query] at ih ⊢
    refine bind ?_ ih
    rcases q with n | x | y <;> exact zkAsk _ (fun _ h ↦ by cases h) fun _ _ h ↦ by cases h

/-- The absorption of Keccak-256 over ordinary calls makes ordinary calls only. -/
theorem absorbWith_zkCall : ∀ (n : ℕ) (s : KeccakState) (d : List UInt8),
    CallsOnly (absorbWith Zk.zkCall n s d)
  | 0, _, _ => zkCall _
  | n + 1, _, _ => (zkCall _).bind fun _ ↦ absorbWith_zkCall n _ _

/-- Keccak-256 over ordinary calls makes ordinary calls only. -/
theorem keccak256With_zkCall (d : List UInt8) : CallsOnly (keccak256With Zk.zkCall d) :=
  (absorbWith_zkCall _ _ _).bind fun _ ↦ pure _

/-- The levels of a Merkle tree over ordinary calls make ordinary calls only. -/
theorem levelsM_zkCall : ∀ (k : ℕ) (level : Array Digest256),
    CallsOnly (levelsM Zk.zkCall k level)
  | 0, _ => pure _
  | k + 1, level => by
    refine CallsOnly.bind ?_ fun _ ↦ (levelsM_zkCall k _).bind fun _ ↦ pure _
    unfold parentsM
    rw [Array.mapM_eq_mapM_toList]
    exact (mapM (fun _ ↦ keccak256With_zkCall _) _).map _

/-- A duplex step of the sponge over ordinary calls makes ordinary calls only. -/
theorem duplex_zkCall (sp : Sponge) : CallsOnly (Compile.duplex Zk.zkCall sp) :=
  (zkCall _).bind fun _ ↦ pure _

/-- An absorption into the sponge over ordinary calls makes ordinary calls only. -/
theorem absorb_zkCall (sp : Sponge) (x : E) (tag : ℕ) :
    CallsOnly (Compile.absorb Zk.zkCall sp x tag) := by
  unfold Compile.absorb
  split
  · exact (duplex_zkCall _).bind fun _ ↦ pure _
  · exact (pure _).bind fun _ ↦ pure _

/-- A squeeze of the sponge over ordinary calls makes ordinary calls only. -/
theorem squeeze_zkCall (sp : Sponge) : CallsOnly (Compile.squeeze Zk.zkCall sp) := by
  unfold Compile.squeeze
  split
  · exact pure _
  · exact (duplex_zkCall _).bind fun _ ↦ pure _

/-- The absorption of a nonce over ordinary calls makes ordinary calls only. -/
theorem absorbNonce_zkCall (sp : Sponge) (nonce : E) :
    CallsOnly (Compile.absorbNonce Zk.zkCall sp nonce) :=
  (absorb_zkCall _ _ _).bind fun _ ↦ (duplex_zkCall _).bind fun _ ↦ pure _

/-- The search of a nonce over ordinary calls makes ordinary calls only. -/
theorem findNonceM_zkCall (bits : ℕ) (sp : Sponge) (fuel : ℕ) :
    CallsOnly (findNonceM Zk.zkCall bits sp fuel) := by
  unfold findNonceM
  generalize 0 = n
  induction fuel generalizing n with
  | zero => exact pure _
  | succ count ih =>
    refine (absorbNonce_zkCall _ _).bind fun _ ↦ ?_
    split
    · exact pure _
    · exact ih _

/-- The out-of-domain points over ordinary calls make ordinary calls only. -/
theorem oodPointsWith_zkCall (shape : Shape) (root : Digest256) :
    CallsOnly (oodPointsWith Zk.zkCall shape root) := by
  have hs : ∀ (l : List ℕ) (f : ℕ → List UInt8), CallsOnly (l.mapM fun j ↦ do
      let digest ← KeccakHash.keccak256With Zk.zkCall (f j)
      Pure.pure (elementOfBytes ((digestBytes digest).drop (32 - 24))))
      := fun l _ ↦ mapM (fun _ ↦ (keccak256With_zkCall _).bind fun _ ↦ pure _) l
  exact (hs _ _).bind fun _ ↦ (hs _ _).bind fun _ ↦ pure _

/-- The seed of a claim over ordinary calls makes ordinary calls only. -/
theorem claimSeedWith_zkCall (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) :
    CallsOnly (claimSeedWith Zk.zkCall shape commitment claim) :=
  (keccak256With_zkCall _).bind fun _ ↦ zkCall _

/-- The climb of a Merkle opening over ordinary calls makes ordinary calls only. -/
private theorem climbLevels_zkCall : ∀ (height : ℕ) (nodes : List (ℕ × Digest256)) (bytes : Bytes),
    CallsOnly (climbLevels Zk.zkCall height nodes bytes)
  | 0, _, _ => pure _
  | height + 1, nodes, bytes => by
    simp only [climbLevels]
    split
    · exact pure _
    · refine (mapM (fun _ ↦ (keccak256With_zkCall _).bind fun _ ↦ pure _) _).bind fun _ ↦
        (climbLevels_zkCall height _ _).bind fun r ↦ ?_
      split <;> exact pure _

/-- The opening of a commitment from the bytes over ordinary calls makes ordinary calls only. -/
theorem openWith_zkCall (root : Digest256) (height width row : ℕ)
    (complete : ℕ → List K → List K) (ps : List ℕ) (bytes : Bytes) :
    CallsOnly (LeanPcs.openWith Zk.zkCall root height width row complete ps bytes) := by
  simp only [LeanPcs.openWith]
  split
  · exact pure _
  · refine (mapM (fun _ ↦ (keccak256With_zkCall _).bind fun _ ↦ pure _) _).bind fun _ ↦
      (climbLevels_zkCall _ _ _).bind fun r ↦ ?_
    split
    · exact pure _
    · split <;> exact pure _

/-- **The replay makes coins and calls only.** -/
theorem run_zkCall {α : Type} :
    ∀ (P : PcsProgram α) (s : VerifierProgramState), CallsOnly (LeanPcs.run Zk.zkCall P s)
  | .ret _, _ => pure _
  | .fail, _ => pure _
  | .read k, s => by
    simp only [LeanPcs.run]
    split
    · exact (absorb_zkCall _ _ _).bind fun _ ↦ run_zkCall _ _
    · exact pure _
  | .sample k, s => by
    simp only [LeanPcs.run]
    exact (squeeze_zkCall _).bind fun _ ↦ run_zkCall _ _
  | .grind bits k, s => by
    simp only [LeanPcs.run]
    split
    · refine (absorbNonce_zkCall _ _).bind fun _ ↦ ?_
      split
      · exact run_zkCall _ _
      · exact pure _
    · exact pure _
  | .commit ht v r k, s => by
    simp only [LeanPcs.run]
    split
    · exact (absorb_zkCall _ _ _).bind fun _ ↦ (absorb_zkCall _ _ _).bind fun _ ↦
        run_zkCall _ _
    · exact pure _
  | .query i ps _ k, s => by
    simp only [LeanPcs.run]
    split
    · refine (openWith_zkCall _ _ _ _ _ _ _).bind fun o ↦ ?_
      split
      · exact run_zkCall _ _
      · exact pure _
    · exact pure _

end CallsOnly

/-- **The list of edges only grows** along two related computations. -/
theorem PubSim.grow {α β : Type} {R : List (KeccakState × KeccakState) → α → β → Prop}
    {I : List (KeccakState × KeccakState)} {g₁ : ZkComp α} {g₂ : ZkComp β}
    (h : PubSim R I g₁ g₂) : PubSim (fun I' a b ↦ R I' a b ∧ ∀ e ∈ I, e ∈ I') I g₁ g₂ := by
  suffices key : ∀ J : List (KeccakState × KeccakState), (∀ e ∈ J, e ∈ I) →
      PubSim (fun I' a b ↦ R I' a b ∧ ∀ e ∈ J, e ∈ I') I g₁ g₂ from key I fun _ he ↦ he
  induction h with
  | pure hr => exact fun J hJ ↦ .pure ⟨hr, hJ⟩
  | step op hres hins _ ih => exact fun J hJ ↦ .step op hres hins fun a ↦ ih a J hJ
  | reserve x₁ x₂ _ ih =>
    refine fun J hJ ↦ .reserve x₁ x₂ fun y ↦ ih y J fun e he ↦ ?_
    split
    · exact List.mem_cons_of_mem _ (hJ e he)
    · exact hJ e he

/-- A logged tree call reserves an edge at `x` and adds it to the list. -/
theorem run_reserveLogged_eq (x : KeccakState) (l : List (KeccakState × KeccakState)) :
    (reserveLogged x).run l = Zk.zkAsk (.reserve x) >>= fun y ↦ Pure.pure (y, (x, y) :: l) := by
  simp [reserveLogged, map_eq_bind_pure_comp]

/-- **One block of two leaf hashes**: one answer; with one input, the added edge in `I`. -/
private theorem pubSim_reserveLogged (x₁ x₂ : KeccakState)
    (l₁ l₂ I : List (KeccakState × KeccakState)) :
    PubSim (fun I' p₁ p₂ ↦ p₁.1 = p₂.1 ∧ (x₁ = x₂ → l₁ = l₂ → p₁.2 = p₂.2 ∧
        ∀ e ∈ p₁.2, e ∈ l₁ ∨ e ∈ I')) I ((reserveLogged x₁).run l₁)
      ((reserveLogged x₂).run l₂) := by
  rw [run_reserveLogged_eq, run_reserveLogged_eq]
  refine .reserve x₁ x₂ fun y ↦ .pure ⟨rfl, fun hx hl ↦ ⟨by rw [hx, hl], fun e he ↦ ?_⟩⟩
  rcases List.mem_cons.mp he with rfl | he
  · exact .inr (by simp [hx])
  · exact .inl he

/-- **Two absorptions of data of one length**: one state at the end; with one data and one list
of edges before, one list after, its added edges in `I`. -/
private theorem pubSim_absorbWith : ∀ (n : ℕ) (s : KeccakState) (d₁ d₂ : List UInt8)
    (l₁ l₂ I : List (KeccakState × KeccakState)),
    PubSim (fun I' r₁ r₂ ↦ r₁.1 = r₂.1 ∧ (d₁ = d₂ → l₁ = l₂ → r₁.2 = r₂.2 ∧
        ∀ e ∈ r₁.2, e ∈ l₁ ∨ e ∈ I')) I ((absorbWith reserveLogged n s d₁).run l₁)
      ((absorbWith reserveLogged n s d₂).run l₂)
  | 0, s, d₁, d₂, l₁, l₂, I => by
    simp only [absorbWith, absorbBlockWith]
    exact (pubSim_reserveLogged _ _ l₁ l₂ I).mono fun I' p₁ p₂ ⟨h1, h2⟩ ↦
      ⟨h1, fun hd hl ↦ h2 (by rw [hd]) hl⟩
  | n + 1, s, d₁, d₂, l₁, l₂, I => by
    simp only [absorbWith, absorbBlockWith, StateT.run_bind]
    refine (pubSim_reserveLogged _ _ l₁ l₂ I).bind fun I' p₁ p₂ ⟨h1, h2⟩ ↦ ?_
    rw [h1]
    refine (pubSim_absorbWith n p₂.1 _ _ p₁.2 p₂.2 I').grow.mono fun I'' r₁ r₂ ⟨⟨h3, h4⟩, h5⟩ ↦
      ⟨h3, fun hd hl ↦ ?_⟩
    obtain ⟨hp, hin⟩ := h2 (by rw [hd]) hl
    obtain ⟨hr, hin'⟩ := h4 (by rw [hd]) hp
    refine ⟨hr, fun e he ↦ ?_⟩
    rcases hin' e he with he | he
    · exact (hin e he).imp id (h5 e)
    · exact .inr he

/-- **Two leaf hashes of data of one length**, from no edge: one digest; with one data, one list
of edges, all in `I`. -/
private theorem pubSim_leafHash {d₁ d₂ : List UInt8} (hd : d₁.length = d₂.length)
    (I : List (KeccakState × KeccakState)) :
    PubSim (fun I' r₁ r₂ ↦ r₁.1 = r₂.1 ∧ (d₁ = d₂ → r₁.2 = r₂.2 ∧ ∀ e ∈ r₁.2, e ∈ I')) I
      ((KeccakHash.keccak256With reserveLogged d₁).run [])
      ((KeccakHash.keccak256With reserveLogged d₂).run []) := by
  simp only [KeccakHash.keccak256With, StateT.run_bind, StateT.run_pure, hd]
  refine (pubSim_absorbWith _ _ d₁ d₂ [] [] I).bind fun I' r₁ r₂ ⟨h1, h2⟩ ↦ .pure ⟨by rw [h1],
    fun hd' ↦ ?_⟩
  obtain ⟨hr, hin⟩ := h2 hd' rfl
  exact ⟨hr, fun e he ↦ (hin e he).resolve_left (List.not_mem_nil)⟩

/-- **The leaves of two trees** at the positions `l`, words of one length. -/
private theorem pubSim_leaves {W₁ W₂ : Word} (hW : ∀ v, (W₁ v).length = (W₂ v).length) :
    ∀ (l : List ℕ) (I : List (KeccakState × KeccakState)),
    PubSim (fun I' (bs₁ bs₂ : List (Digest256 × List (KeccakState × KeccakState))) ↦
        bs₁.map Prod.fst = bs₂.map Prod.fst ∧ bs₁.length = l.length ∧ bs₂.length = l.length ∧
        ∀ j (hj : j < l.length), W₁ l[j] = W₂ l[j] →
          (bs₁.getD j default).2 = (bs₂.getD j default).2 ∧
          ∀ e ∈ (bs₁.getD j default).2, e ∈ I') I
      (l.mapM fun v ↦ (KeccakHash.keccak256With reserveLogged ((W₁ v).flatMap K.toBytes)).run [])
      (l.mapM fun v ↦ (KeccakHash.keccak256With reserveLogged ((W₂ v).flatMap K.toBytes)).run [])
  | [], I => .pure ⟨rfl, rfl, rfl, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | v :: l, I => by
    rw [List.mapM_cons, List.mapM_cons]
    have hd : ((W₁ v).flatMap K.toBytes).length = ((W₂ v).flatMap K.toBytes).length := by
      rw [length_flatMap_toBytes, length_flatMap_toBytes, hW]
    refine (pubSim_leafHash hd I).bind fun I' r₁ r₂ ⟨h1, h2⟩ ↦
      (pubSim_leaves hW l I').grow.bind fun I'' bs₁ bs₂ ⟨⟨h3, h4, h5, h6⟩, h7⟩ ↦
        .pure ⟨by simp [h1, h3], by simp [h4], by simp [h5], fun j hj hWj ↦ ?_⟩
    rcases j with _ | j
    · obtain ⟨hr, hin⟩ := h2 (by simp only [List.getElem_cons_zero] at hWj; rw [hWj])
      exact ⟨by simpa using hr, fun e he ↦ h7 e (hin e (by simpa using he))⟩
    · simpa using h6 j (by simpa using hj) (by simpa using hWj)

/-- **The trees of two words of one length**: one height and one list of levels; the edges of a
leaf where the words agree are one list, all in `I` at the end. -/
def TreeRel (height : ℕ) (W₁ W₂ : Word) (I : List (KeccakState × KeccakState))
    (p₁ p₂ : Tree × List (List (KeccakState × KeccakState))) : Prop :=
  p₁.1.height = height ∧ p₂.1.height = height ∧ p₁.1.levels = p₂.1.levels ∧ p₁.1.word = W₁ ∧
    p₂.1.word = W₂ ∧ ∀ v < 2 ^ height, W₁ v = W₂ v →
      p₁.2.getD v [] = p₂.2.getD v [] ∧ ∀ e ∈ p₁.2.getD v [], e ∈ I

/-- Two related trees stay related for a list of edges that holds `I`. -/
theorem TreeRel.mono {height : ℕ} {W₁ W₂ : Word} {I I' : List (KeccakState × KeccakState)}
    {p₁ p₂ : Tree × List (List (KeccakState × KeccakState))} (h : TreeRel height W₁ W₂ I p₁ p₂)
    (hI : ∀ e ∈ I, e ∈ I') : TreeRel height W₁ W₂ I' p₁ p₂ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun v hv hW ↦
    ⟨(h.2.2.2.2.2 v hv hW).1, fun e he ↦ hI e ((h.2.2.2.2.2 v hv hW).2 e he)⟩⟩

/-- **Two trees of words of one length** are related. -/
theorem pubSim_reservedTree (height : ℕ) {W₁ W₂ : Word} (hW : ∀ v, (W₁ v).length = (W₂ v).length)
    (I : List (KeccakState × KeccakState)) :
    PubSim (TreeRel height W₁ W₂) I (reservedTree height W₁) (reservedTree height W₂) := by
  unfold reservedTree
  refine (pubSim_leaves hW _ I).bind fun I' bs₁ bs₂ ⟨h1, h2, h3, h4⟩ ↦ ?_
  rw [h1]
  refine (CallsOnly.levelsM_zkCall _ _ I').bind fun I'' a b ⟨hI, hab⟩ ↦ ?_
  subst hI hab
  refine .pure ⟨rfl, rfl, rfl, rfl, rfl, fun v hv hWv ↦ ?_⟩
  have hl : v < (List.range (2 ^ height)).length := by simpa using hv
  have h := h4 v hl (by simpa using hWv)
  have e1 : (bs₁.map Prod.snd).getD v [] = (bs₁.getD v default).2 := by
    rw [List.getD_eq_getElem _ _ (by simpa [h2] using hv),
      List.getD_eq_getElem _ _ (by simpa [h2] using hv)]
    simp
  have e2 : (bs₂.map Prod.snd).getD v [] = (bs₂.getD v default).2 := by
    rw [List.getD_eq_getElem _ _ (by simpa [h3] using hv),
      List.getD_eq_getElem _ _ (by simpa [h3] using hv)]
    simp
  exact ⟨by rw [e1, e2, h.1], fun e he ↦ h.2 e (by rwa [e1] at he)⟩

/-- The installation of an edge of `I` is related to itself at `I` and keeps it. -/
theorem pubSim_install {I : List (KeccakState × KeccakState)} {e : KeccakState × KeccakState}
    (he : e ∈ I) :
    PubSim (fun I' _ _ ↦ I' = I) I (discard (Zk.zkAsk (.install e.1 e.2)))
      (discard (Zk.zkAsk (.install e.1 e.2))) := by
  have hd : discard (Zk.zkAsk (.install e.1 e.2)) =
      Zk.zkAsk (.install e.1 e.2) >>= fun _ ↦ (Pure.pure () : ZkComp Unit) := by
    simp only [discard, Functor.mapConst, PFunctor.FreeM.map_eq_map, Function.comp_apply,
      map_eq_bind_pure_comp, Function.comp_const, bind_pure_comp]
    rfl
  simp only [hd]
  exact .step _ (fun _ h ↦ by cases h) (fun x' y' h ↦ by cases h; exact he) fun _ ↦ .pure rfl

/-- Two loops over one list whose steps are related at `I` and keep it are related. -/
theorem pubSim_forM {γ : Type} {I : List (KeccakState × KeccakState)}
    {f₁ f₂ : γ → ZkComp Unit} :
    ∀ (l : List γ), (∀ c ∈ l, PubSim (fun I' _ _ ↦ I' = I) I (f₁ c) (f₂ c)) →
      PubSim (fun I' _ _ ↦ I' = I) I (l.forM f₁) (l.forM f₂)
  | [], _ => .pure rfl
  | c :: l, hf => (hf c List.mem_cons_self).bind fun I' _ _ hI ↦ by
      subst hI
      exact pubSim_forM l fun c hc ↦ hf c (List.mem_cons_of_mem _ hc)

/-- **The installations of two trees** at positions where the words agree: the same
installations, each of an edge of `I`. -/
theorem pubSim_zkInstall (height : ℕ) {W₁ W₂ : Word} {I : List (KeccakState × KeccakState)}
    {E₁ E₂ : List (List (KeccakState × KeccakState))}
    (hE : ∀ v < 2 ^ height, W₁ v = W₂ v → E₁.getD v [] = E₂.getD v [] ∧ ∀ e ∈ E₁.getD v [], e ∈ I)
    {ps : List ℕ} (hps : ∀ p ∈ ps, W₁ (p % 2 ^ height) = W₂ (p % 2 ^ height)) :
    PubSim (fun I' _ _ ↦ I' = I) I (zkInstall height E₁ ps) (zkInstall height E₂ ps) := by
  unfold zkInstall
  refine pubSim_forM _ fun v hv ↦ ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hv)
  obtain ⟨heq, hin⟩ := hE _ (Nat.mod_lt _ (by positivity)) (hps p hp)
  rw [← heq]
  exact pubSim_forM _ fun e he ↦ pubSim_install (hin _ (List.mem_reverse.mp he))

/-! ## The algebra hypothesis -/

/-- **The word of tree `i`** of the honest prover on the levels `levels`, the words `words`, the
coins `x` and the tape `τ`: `level0Word` at tree `0`, at tree `j + 1` the values of the lanes of
the oracle of level `j + 1` (`tailLeaf`), each as its words. -/
def leafWord (shape : Shape) (levels : List Level) (τ : ℕ → E)
    (words : Vector K (2 ^ shape.n)) (x : LaneRandomness K × List SwitchRandomness) :
    ℕ → ℕ → List K
  | 0, v => match levels with
    | level :: _ => level0Word shape level words x.1 v
    | [] => []
  | j + 1, v => match levels.tail[j]? with
    | some L => (tailLeaf shape levels (tailAt τ levels 0) words x j L v).flatMap toWords
    | none => []

/-- **The algebra hypothesis at tree `i` with opened leaves.** For honest coins, a tape `τ` and a
history `g` that does not hold the opened rows of tree `i` (`queryCount g ≤ i`), with leaves `us`
of the positions of tree `i` other than `v`, or whose tape does not open leaf `v` of tree `i`, with
no leaves, `g` is a prefix of the honest opening together with the words `w` of the leaves `us` and
a value `x` of the first block of leaf `v` with at most the probability of the prefix and the
leaves times `|K|^-6`. The leaf is in the tree of level `i`, `v < 2 ^ L.logDomain`. The tape is
any tape: the tape of a history is zero after the history, so the pad weights of a later code
switch can all be zero. -/
def LeafAlgebraRowsAllTapes (i : ℕ) : Prop :=
  ∀ (shape : Shape), shape.Valid → ∀ (level next : Level) (more : List Level),
    Model.zkLevels shape.n shape.logInvRate = level :: next :: more →
    ∀ (L : Level), (level :: next :: more)[i]? = some L →
    ∀ (words : Vector K (2 ^ shape.n)) (claims : List (List E × E)) (τ : ℕ → E)
      (g : List Ev) (us : List ℕ) (w : ℕ → List K) (v : ℕ) (x : KeccakState),
      v < 2 ^ L.logDomain →
      ((queryCount g ≤ i ∧ (∀ u ∈ us, u ∈ positionsOf (tailAt τ (level :: next :: more) 0).1
          (tailAt τ (level :: next :: more) 0).2 i) ∧ v ∉ us) ∨
        (us = [] ∧ v ∉ positionsOf (tailAt τ (level :: next :: more) 0).1
          (tailAt τ (level :: next :: more) 0).2 i)) →
      Pr{let c ← honestCoins shape}[g <+: (openRun (onTape τ) shape claims words c.1
          c.2).1 ∧
        (∀ u ∈ us, (leafWord shape (level :: next :: more) τ words c i u) = w u) ∧
        firstFeed ((leafWord shape (level :: next :: more) τ words c i v).flatMap
          K.toBytes) = x] ≤
      Pr{let c ← honestCoins shape}[g <+: (openRun (onTape τ) shape claims words c.1
          c.2).1 ∧
        (∀ u ∈ us, (leafWord shape (level :: next :: more) τ words c i u) = w u)] *
      ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹

/-- **The pair algebra at tree `i`**: for honest coins, a tape and a history `g` that does not hold
the opened rows of tree `i`, `g` is a prefix of the honest opening together with one first block
of two leaves `v ≠ w` of the tree with at most the probability of the prefix times `|K|^-6`. Tree
`0` has `pairEstimate_zero`, so only `i ≥ 1` is needed. The tape is any tape, as in
`LeafAlgebraRowsAllTapes`. -/
def PairAlgebraAllTapes (i : ℕ) : Prop :=
  ∀ (shape : Shape), shape.Valid → ∀ (level next : Level) (more : List Level),
    Model.zkLevels shape.n shape.logInvRate = level :: next :: more →
    ∀ (L : Level), (level :: next :: more)[i]? = some L →
    ∀ (words : Vector K (2 ^ shape.n)) (claims : List (List E × E)) (τ : ℕ → E)
      (g : List Ev) (v w : ℕ), v ≠ w → v < 2 ^ L.logDomain → w < 2 ^ L.logDomain →
      queryCount g ≤ i →
      Pr{let c ← honestCoins shape}[g <+: (openRun (onTape τ) shape claims words c.1
          c.2).1 ∧
        firstFeed ((leafWord shape (level :: next :: more) τ words c i v).flatMap
          K.toBytes) =
        firstFeed ((leafWord shape (level :: next :: more) τ words c i w).flatMap
          K.toBytes)] ≤
      Pr{let c ← honestCoins shape}[g <+: (openRun (onTape τ) shape claims words c.1
          c.2).1] *
      ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹

/-- **The birth algebra at tree `i`**: the algebra at tree `i` with no opened leaves, with the
event that the leaves of the earlier trees have the words `w`. The log before the birth of tree `i`
holds those leaves as the inputs of its tree calls. The shift of tree `i` moves only the coins of
level `i`, so it keeps them. At `i = 0` the condition on the earlier trees is empty. The tape is
any tape, as in `LeafAlgebraRowsAllTapes`. -/
def BirthAlgebraAllTapes (i : ℕ) : Prop :=
  ∀ (shape : Shape), shape.Valid → ∀ (level next : Level) (more : List Level),
    Model.zkLevels shape.n shape.logInvRate = level :: next :: more →
    ∀ (L : Level), (level :: next :: more)[i]? = some L →
    ∀ (words : Vector K (2 ^ shape.n)) (claims : List (List E × E)) (τ : ℕ → E)
      (g : List Ev) (w : ℕ → ℕ → List K) (v : ℕ) (x : KeccakState), v < 2 ^ L.logDomain →
      queryCount g ≤ i →
      Pr{let c ← honestCoins shape}[g <+: (openRun (onTape τ) shape claims words c.1
          c.2).1 ∧
        (∀ j < i, ∀ Lj : Level, (level :: next :: more)[j]? = some Lj → ∀ u < 2 ^ Lj.logDomain,
          (leafWord shape (level :: next :: more) τ words c j u) = w j u) ∧
        firstFeed ((leafWord shape (level :: next :: more) τ words c i v).flatMap
          K.toBytes) = x] ≤
      Pr{let c ← honestCoins shape}[g <+: (openRun (onTape τ) shape claims words c.1
          c.2).1 ∧
        (∀ j < i, ∀ Lj : Level, (level :: next :: more)[j]? = some Lj → ∀ u < 2 ^ Lj.logDomain,
          (leafWord shape (level :: next :: more) τ words c j u) = w j u)] *
      ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹

end

end LeanPcs.Zk
