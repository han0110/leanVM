/-
  LeanPcs.Zk.Hit.Log

  The structure of the logged ideal game: the table and the hit read from the log, and the order
  of the tree calls and the installations of a run.
-/

module

public import LeanPcs.Zk.Hit.Defs
import LeanVM.Protocol.OpenWithHash
import LeanVM.Protocol.WithHashBridge

/-!
# The log of the ideal game

* `tableStep`, `logTable`: the table of the ideal game after a log, a function of the log without
  its coins (`logTable_birthLog`).
* `HitIn`: an entry of a log has `hitTest` true on the table of the entries before it.
  `hitProb_eq` reads `hitProb` from the log of `loggedIdealRun`.
* `LogsAs`: the entries that every run of a part of the game appends to the log. The adversary,
  the transcript, the parents and the replay append coins and ordinary calls only (`Plain`).
  `LogsAs.reservedTree` gives the entries of a tree.
* `Segments`: a log as coins and calls, the tree calls of whole trees leaf by leaf, and the
  installations of all tree calls of one leaf in a row. `zkInstall_segments` gives them for the
  installations of a query.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanPcs LeanPcs.Prover
  LeanPcs.RpmVcv OracleComp OracleSpec Common
open scoped ENNReal

@[expose] public section


/-! ## The table of a log -/

/-- **The table after one more entry** of a log: a call that the live edges do not answer adds
its live edge, a tree call adds its reserved edge, an installation that is not blocked makes its
edge live. -/
def tableStep (t : Table KeccakState) :
    ((op : EdgeOp KeccakState) × op.Answer) → Table KeccakState
  | ⟨.coin _, _⟩ => t
  | ⟨.call (.forward x), y⟩ => match forwardLookup t.live x with
    | some _ => t
    | none => ((x, y), true) :: t
  | ⟨.call (.inverse y), x⟩ => match inverseLookup t.live y with
    | some _ => t
    | none => ((x, y), true) :: t
  | ⟨.reserve x, y⟩ => ((x, y), false) :: t
  | ⟨.install x y, _⟩ => if t.blocked x y then t else t.install x y

/-- **The table of a log**, from the empty table. -/
def logTable (log : ZkLog) : Table KeccakState := log.foldl tableStep []

/-- **A hit in a log**: an entry has `hitTest` true on the table of the entries before it. -/
def HitIn (log : ZkLog) : Prop :=
  ∃ k, ∃ hk : k < log.length, hitTest (logTable (log.take k)) log[k].1 = true

/-- The table of a log with one more entry is one more `tableStep`. -/
theorem logTable_append_singleton (log : ZkLog) (e : (op : EdgeOp KeccakState) × op.Answer) :
    logTable (log ++ [e]) = tableStep (logTable log) e := by
  simp [logTable]

/-- **Dropping the coins keeps the table**: the table is a function of the log without coins. -/
theorem logTable_birthLog (log : ZkLog) : logTable (birthLog log) = logTable log := by
  rw [logTable, logTable]
  generalize ([] : Table KeccakState) = t
  induction log generalizing t with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨op, a⟩ := e
    cases op <;> simp_all [birthLog, tableStep]

/-- **A hit in a log with one more entry**: a hit before it, or a hit at the last entry. -/
theorem hitIn_append_singleton (log : ZkLog) (e : (op : EdgeOp KeccakState) × op.Answer) :
    HitIn (log ++ [e]) ↔ HitIn log ∨ hitTest (logTable log) e.1 = true := by
  constructor
  · rintro ⟨k, hk, hit⟩
    rw [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · refine .inl ⟨k, hk, ?_⟩
      rwa [List.take_append_of_le_length hk.le, List.getElem_append_left hk] at hit
    · right
      simpa using hit
  · rintro (⟨k, hk, hit⟩ | hit)
    · refine ⟨k, by simp; omega, ?_⟩
      rwa [List.take_append_of_le_length hk.le, List.getElem_append_left hk]
    · exact ⟨log.length, by simp, by simpa using hit⟩

/-! ## The table of a run -/

/-- **An operation of the ideal game** moves the table by `tableStep` of its entry. -/
theorem run_idealImpl (op : EdgeOp KeccakState) (t : Table KeccakState) :
    (idealImpl op).run t = (fun a ↦ (a, tableStep t ⟨op, a⟩)) <$> (idealImpl op).run' t := by
  rcases op with n | (x | y) | x | ⟨x, y⟩
  · simp [idealImpl, tableStep]
  · simp only [idealImpl, tableStep, StateT.run_mk, StateT.run'_eq]
    split <;> simp_all
  · simp only [idealImpl, tableStep, StateT.run_mk, StateT.run'_eq]
    split <;> simp_all
  · simp [idealImpl, tableStep]
  · simp only [idealImpl, tableStep, StateT.run_mk, StateT.run'_eq]
    split <;> simp

/-- The ideal game with the log as its only state, the table rebuilt from the log. -/
private noncomputable def logOnlyImpl :
    QueryImpl (edgeSpec KeccakState) (StateT ZkLog ProbComp) :=
  fun op ↦ StateT.mk fun L ↦ (fun a ↦ (a, L ++ [⟨op, a⟩])) <$> (idealImpl op).run' (logTable L)

/-- A map of states that commutes with each operation commutes with the run. -/
private theorem map_run_simulateQ {σ σ' : Type}
    {impl : QueryImpl (edgeSpec KeccakState) (StateT σ ProbComp)}
    {impl' : QueryImpl (edgeSpec KeccakState) (StateT σ' ProbComp)} (f : σ → σ')
    (h : ∀ op s, (fun z ↦ (z.1, f z.2)) <$> (impl op).run s = (impl' op).run (f s))
    {α : Type} (g : ZkComp α) (s : σ) :
    (fun z ↦ (z.1, f z.2)) <$> (simulateQ impl g).run s = (simulateQ impl' g).run (f s) := by
  induction g using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind op mx ih =>
    rw [simulateQ_query_bind, StateT.run_bind, simulateQ_query_bind, StateT.run_bind]
    simp only [OracleQuery.input_query, monadLift_self]
    change (fun z ↦ (z.1, f z.2)) <$>
        ((impl op).run s >>= fun p ↦ (simulateQ impl (mx p.1)).run p.2) =
      (impl' op).run (f s) >>= fun p ↦ (simulateQ impl' (mx p.1)).run p.2
    rw [← h op s, map_bind, bind_map_left]
    simp only [ih]

private theorem map_run_logOnlyImpl {α : Type} (g : ZkComp α) (L : ZkLog) :
    (fun z ↦ (z.1, (logTable z.2, z.2))) <$> (simulateQ logOnlyImpl g).run L =
      (simulateQ logImpl g).run (logTable L, L) := by
  refine map_run_simulateQ (fun L ↦ (logTable L, L)) (fun op L ↦ ?_) g L
  simp only [logOnlyImpl, logImpl, StateT.run_mk, run_idealImpl, Functor.map_map,
    logTable_append_singleton]

open Classical in
private theorem map_run_logOnlyImpl_flag {α : Type} (g : ZkComp α) (L : ZkLog) :
    (fun z ↦ (z.1, (logTable z.2, decide (HitIn z.2)))) <$> (simulateQ logOnlyImpl g).run L =
      (simulateQ idealFlagImpl g).run (logTable L, decide (HitIn L)) := by
  refine map_run_simulateQ (fun L ↦ (logTable L, decide (HitIn L))) (fun op L ↦ ?_) g L
  simp only [logOnlyImpl, idealFlagImpl, StateT.run_mk, run_idealImpl, Functor.map_map,
    logTable_append_singleton]
  congr 1
  funext a
  simp [hitIn_append_singleton]

/-- **The hit probability from the log**: `hitProb g` is the probability that some entry of
the log of `loggedIdealRun g` has `hitTest` true on the table of the entries before it. -/
theorem hitProb_eq {α : Type} (g : ZkComp α) :
    hitProb g = Pr{let z ← loggedIdealRun g}[HitIn z.2] := by
  classical
  have hflag := map_run_logOnlyImpl_flag g []
  have hlog := map_run_logOnlyImpl g []
  have hnil : ¬ HitIn [] := fun ⟨_, hk, _⟩ ↦ by simp at hk
  simp only [hnil, decide_false] at hflag
  rw [hitProb, show (([], false) : Table KeccakState × Bool) = (logTable [], false) from rfl,
    ← hflag, loggedIdealRun,
    show (([], []) : Table KeccakState × ZkLog) = (logTable [], []) from rfl, ← hlog,
    prEvent_map, Functor.map_map, prEvent_map]
  simp

/-! ## The entries that a part of the game appends -/

/-- **Every run of `g` appends entries that satisfy `P`** with its value: from every table and log,
each outcome of the logged ideal game of `g` has the log `L ++ new` with `P a new`. -/
def LogsAs {α : Type} (g : ZkComp α) (P : α → ZkLog → Prop) : Prop :=
  ∀ (t : Table KeccakState) (L : ZkLog) (z : α × Table KeccakState × ZkLog),
    z ∈ support ((simulateQ logImpl g).run (t, L)) → ∃ new, z.2.2 = L ++ new ∧ P z.1 new

namespace LogsAs

variable {α β : Type}

/-- A weaker predicate of the appended entries holds too. -/
theorem mono {g : ZkComp α} {P Q : α → ZkLog → Prop} (h : LogsAs g P)
    (hPQ : ∀ a new, P a new → Q a new) : LogsAs g Q := fun t L z hz ↦ by
  obtain ⟨new, hnew, hp⟩ := h t L z hz
  exact ⟨new, hnew, hPQ _ _ hp⟩

/-- `pure a` returns `a` and appends nothing. -/
theorem pure (a : α) : LogsAs (Pure.pure a : ZkComp α) fun b new ↦ b = a ∧ new = [] :=
  fun t L z hz ↦ by
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨[], by simp, rfl, rfl⟩

/-- One operation appends its entry with its answer. -/
theorem zkAsk (op : EdgeOp KeccakState) : LogsAs (Zk.zkAsk op) fun a new ↦ new = [⟨op, a⟩] :=
  fun t L z hz ↦ by
    simp only [Zk.zkAsk, simulateQ_query, logImpl] at hz
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_mk,
      MonadAttach.support_map, Set.mem_image, MonadAttach.mem_support, Prod.exists] at hz
    obtain ⟨a, b, -, rfl⟩ := hz
    exact ⟨_, rfl, rfl⟩

/-- A bind appends the entries of its first part, then those of the continuation. -/
theorem bind {g : ZkComp α} {f : α → ZkComp β} {P : α → ZkLog → Prop}
    {Q : α → β → ZkLog → Prop} (hg : LogsAs g P) (hf : ∀ a, LogsAs (f a) (Q a)) :
    LogsAs (g >>= f) fun b new ↦ ∃ a l₁ l₂, new = l₁ ++ l₂ ∧ P a l₁ ∧ Q a b l₂ :=
  fun t L z hz ↦ by
    simp only [simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨p, hp, hz⟩ := hz
    obtain ⟨l₁, h₁, hP⟩ := hg t L p hp
    obtain ⟨l₂, h₂, hQ⟩ := hf p.1 p.2.1 p.2.2 z hz
    exact ⟨l₁ ++ l₂, by rw [h₂, h₁, List.append_assoc], p.1, l₁, l₂, rfl, hP, hQ⟩

/-- A map of the value appends the entries of the part. -/
theorem map {g : ZkComp α} {P : α → ZkLog → Prop} (h : LogsAs g P) (f : α → β) :
    LogsAs (f <$> g) fun b new ↦ ∃ a, b = f a ∧ P a new := fun t L z hz ↦ by
  simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨new, hnew, hp⟩ := h t L w hw
  exact ⟨new, hnew, w.1, rfl, hp⟩

/-- Every run of a game appends to the log. -/
theorem all (g : ZkComp α) : LogsAs g fun _ _ ↦ True := by
  induction g using OracleComp.inductionOn with
  | pure a => exact (LogsAs.pure a).mono fun _ _ _ ↦ trivial
  | query_bind op k ih => exact ((LogsAs.zkAsk op).bind ih).mono fun _ _ _ ↦ trivial

/-- A property of the value of each continuation holds of the value of the bind. -/
private theorem bind_value {g : ZkComp α} {f : α → ZkComp β} {Q : β → Prop}
    (hf : ∀ a, LogsAs (f a) fun b _ ↦ Q b) : LogsAs (g >>= f) fun b _ ↦ Q b :=
  ((all g).bind hf).mono fun _ _ ⟨_, _, _, _, _, h⟩ ↦ h

end LogsAs

/-- **The shape of a run of `sizedZkGame`** after the first stage is the shape of the words. -/
theorem shape_of_mem_support (adversary : ZeroKnowledgeAdversary)
    (choice : CompletenessChoice) (state : adversary.State) {s : Table KeccakState × ZkLog}
    {z : (Bool × Shape) × Table KeccakState × ZkLog}
    (hz : z ∈ support ((simulateQ logImpl (sizedTail adversary choice state)).run s)) :
    z.1.2 = choice.shape := by
  have h := (LogsAs.bind_value (Q := fun b : Bool × Shape ↦ b.2 = choice.shape) fun r ↦
    LogsAs.bind_value fun commit ↦ LogsAs.bind_value fun ps ↦ ?_) s.1 s.2 z hz
  · obtain ⟨_, -, h⟩ := h
    exact h
  obtain ⟨point, state⟩ := ps
  rcases commit with _ | ⟨committed, edges⟩
  · exact LogsAs.bind_value fun _ ↦ LogsAs.bind_value fun bit ↦
      (LogsAs.pure _).mono fun b _ h ↦ by rw [h.1]
  · exact LogsAs.bind_value fun _ ↦ LogsAs.bind_value fun _ ↦ LogsAs.bind_value fun bit ↦
      (LogsAs.pure _).mono fun b _ h ↦ by rw [h.1]

/-- The edges of the installations of a log, in order. -/
def installs (log : ZkLog) : List (KeccakState × KeccakState) :=
  log.filterMap fun
    | ⟨.install x y, _⟩ => some (x, y)
    | _ => none

/-- **No tree call and no installation** in a log. -/
def Plain (log : ZkLog) : Prop := treeCalls log = [] ∧ installs log = []

/-- A joined log has no tree call and no installation if and only if each part has none. -/
theorem plain_append {l₁ l₂ : ZkLog} : Plain (l₁ ++ l₂) ↔ Plain l₁ ∧ Plain l₂ := by
  simp only [Plain, treeCalls, installs, List.filterMap_append, List.append_eq_nil_iff]
  tauto

namespace LogsAs

variable {α β γ : Type}

/-- A bind of two parts that make ordinary calls only makes ordinary calls only. -/
theorem plain_bind {g : ZkComp α} {f : α → ZkComp β} (hg : LogsAs g fun _ ↦ Plain)
    (hf : ∀ a, LogsAs (f a) fun _ ↦ Plain) : LogsAs (g >>= f) fun _ ↦ Plain :=
  (hg.bind hf).mono fun _ _ ⟨_, _, _, h, h₁, h₂⟩ ↦ h ▸ plain_append.mpr ⟨h₁, h₂⟩

/-- `pure a` makes ordinary calls only. -/
theorem plain_pure (a : α) : LogsAs (Pure.pure a : ZkComp α) fun _ ↦ Plain :=
  (pure a).mono fun _ _ h ↦ h.2 ▸ ⟨rfl, rfl⟩

private theorem plain_map {g : ZkComp α} (hg : LogsAs g fun _ ↦ Plain) (f : α → β) :
    LogsAs (f <$> g) fun _ ↦ Plain :=
  (hg.map f).mono fun _ _ ⟨_, _, h⟩ ↦ h

private theorem plain_mapM {f : γ → ZkComp β} (hf : ∀ a, LogsAs (f a) fun _ ↦ Plain) :
    ∀ l : List γ, LogsAs (l.mapM f) fun _ ↦ Plain
  | [] => plain_pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact plain_bind (hf a) fun _ ↦ plain_bind (plain_mapM hf l) fun _ ↦ plain_pure _

/-- An ordinary call makes ordinary calls only. -/
theorem zkCall (x : KeccakState) : LogsAs (Zk.zkCall x) fun _ ↦ Plain :=
  (zkAsk _).mono fun _ _ h ↦ h ▸ ⟨rfl, rfl⟩

/-- **The adversary and the coins make no tree call and no installation.** -/
theorem toZkComp (c : Rpm.Comp α) : LogsAs (Zk.toZkComp c) fun _ ↦ Plain := by
  induction c with
  | pure a => exact plain_pure a
  | query q k ih =>
    simp only [Zk.toZkComp, Rpm.Free.interp_query] at ih ⊢
    refine plain_bind ?_ ih
    rcases q with n | x | y <;> exact (zkAsk _).mono fun _ _ h ↦ h ▸ ⟨rfl, rfl⟩

/-- Absorbing blocks with ordinary calls makes ordinary calls only. -/
theorem absorbWith_zkCall : ∀ (n : ℕ) (s : KeccakState) (d : List UInt8),
    LogsAs (absorbWith Zk.zkCall n s d) fun _ ↦ Plain
  | 0, _, _ => zkCall _
  | n + 1, _, _ => plain_bind (zkCall _) fun _ ↦ absorbWith_zkCall n _ _

/-- A hash with ordinary calls makes ordinary calls only. -/
theorem keccak256With_zkCall (d : List UInt8) :
    LogsAs (keccak256With Zk.zkCall d) fun _ ↦ Plain :=
  plain_bind (absorbWith_zkCall _ _ _) fun _ ↦ plain_pure _

/-- **The parents of a tree make ordinary calls only.** -/
theorem levelsM_zkCall : ∀ (k : ℕ) (level : Array Digest256),
    LogsAs (levelsM Zk.zkCall k level) fun _ ↦ Plain
  | 0, _ => plain_pure _
  | k + 1, level => by
    refine plain_bind ?_ fun _ ↦ plain_bind (levelsM_zkCall k _) fun _ ↦ plain_pure _
    unfold parentsM
    rw [Array.mapM_eq_mapM_toList]
    exact plain_map (plain_mapM (fun _ ↦ keccak256With_zkCall _) _) _

end LogsAs

/-! ## The tree calls of a leaf -/

/-- The entry of a tree call of a log. -/
def reserveEntry (e : KeccakState × KeccakState) : (op : EdgeOp KeccakState) × op.Answer :=
  ⟨.reserve e.1, e.2⟩

/-- **The input of a Keccak call that absorbs `block` into `state`**: the bytes of the block XOR
the first `17` lanes, the last `8` lanes, the capacity, of `state` kept. -/
def blockFeed (state : KeccakState) (block : List UInt8) : KeccakState :=
  Vector.ofFn fun i ↦
    if i.val < 17 then Keccak.lane state i ^^^ littleEndianLane block i else Keccak.lane state i

/-- **A Keccak call keeps the capacity** of the state that it absorbs into: lanes `17` to `24`.
A first block has capacity zero, a later block the capacity of the answer before it. -/
theorem getElem_blockFeed_of_le (state : KeccakState) (block : List UInt8) {j : ℕ}
    (hj : j < 25) (h17 : 17 ≤ j) : (blockFeed state block)[j] = state[j] := by
  simp [blockFeed, Keccak.lane, show ¬ j < 17 by omega]

/-- **The calls of `absorbWith`** of `wholeBlockCount` whole blocks of `data` and its padded last
block into `state`, with the answers `ys`: the input of each call is its block fed into the answer
of the call before. -/
def absorbCalls : (wholeBlockCount : ℕ) → KeccakState → List UInt8 → List KeccakState →
    List (KeccakState × KeccakState)
  | 0, state, data, y :: _ => [(blockFeed state (padBlock data), y)]
  | n + 1, state, data, y :: ys =>
    (blockFeed state (data.take rate), y) :: absorbCalls n y (data.drop rate) ys
  | _, _, _, [] => []

/-- **The tree calls of the hash of a leaf** of bytes `data`, with the answers `ys`. -/
def leafCalls (data : List UInt8) (ys : List KeccakState) : List (KeccakState × KeccakState) :=
  absorbCalls (data.length / rate) (Vector.replicate 25 0) data ys

/-- **The input of the first Keccak call** of the hash of `data`, its first block fed into the
zero state. The block is padded if it is the last. -/
def firstFeed (data : List UInt8) : KeccakState :=
  blockFeed (Vector.replicate 25 0)
    (if data.length / rate = 0 then padBlock data else data.take rate)

/-- **The first tree call of a leaf** has the input `firstFeed` of its bytes, whatever the
answers. -/
theorem getElem?_zero_leafCalls (data : List UInt8) {ys : List KeccakState} (hys : ys ≠ []) :
    ((leafCalls data ys)[0]?).map Prod.fst = some (firstFeed data) := by
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hys
  unfold leafCalls firstFeed
  cases h : data.length / rate <;> simp [absorbCalls]

/-- The hash of a leaf makes one call a block. -/
theorem length_absorbCalls : ∀ (m : ℕ) (state : KeccakState) (data : List UInt8)
    (ys : List KeccakState), ys.length = m + 1 → (absorbCalls m state data ys).length = m + 1
  | 0, _, _, [_], _ => rfl
  | m + 1, _, _, _ :: ys, h => by
    simp only [absorbCalls, List.length_cons]
    rw [length_absorbCalls m _ _ ys (by simpa using h)]

/-- The tree calls of the entries of a list of tree calls are that list. -/
theorem treeCalls_map_reserveEntry (calls : List (KeccakState × KeccakState)) :
    treeCalls (calls.map reserveEntry) = calls := by
  induction calls with
  | nil => rfl
  | cons e calls ih => simpa [treeCalls, reserveEntry] using ih

namespace LogsAs

/-- One tree call appends its entry and puts its edge first in the list of edges. -/
theorem run_reserveLogged (x : KeccakState) (l : List (KeccakState × KeccakState)) :
    LogsAs ((reserveLogged x).run l) fun r new ↦ new = [reserveEntry (x, r.1)] ∧
      r.2 = (x, r.1) :: l := by
  rw [Zk.run_reserveLogged]
  exact ((zkAsk _).map _).mono fun _ _ ⟨a, ha, hn⟩ ↦ by subst ha; exact ⟨hn, rfl⟩

private theorem absorbWith_reserveLogged : ∀ (n : ℕ) (s : KeccakState) (d : List UInt8)
    (l : List (KeccakState × KeccakState)),
    LogsAs ((absorbWith reserveLogged n s d).run l) fun r new ↦ ∃ ys, ys.length = n + 1 ∧
      new = (absorbCalls n s d ys).map reserveEntry ∧ r.2 = (absorbCalls n s d ys).reverse ++ l
  | 0, s, d, l => (run_reserveLogged _ l).mono fun r _ ⟨hn, hr⟩ ↦
      ⟨[r.1], rfl, by rw [hn]; rfl, by rw [hr]; rfl⟩
  | n + 1, s, d, l => by
    simp only [absorbWith, absorbBlockWith, StateT.run_bind]
    refine ((run_reserveLogged _ l).bind fun p ↦
      absorbWith_reserveLogged n p.1 (d.drop rate) p.2).mono ?_
    rintro r _ ⟨p, l₁, l₂, rfl, ⟨rfl, hp⟩, ys, hys, rfl, hr⟩
    refine ⟨p.1 :: ys, by simp [hys], rfl, ?_⟩
    rw [hr, hp]
    simp [absorbCalls, blockFeed]

private theorem keccak256With_reserveLogged (d : List UInt8)
    (l : List (KeccakState × KeccakState)) :
    LogsAs ((KeccakHash.keccak256With reserveLogged d).run l) fun r new ↦ ∃ ys,
      ys.length = d.length / rate + 1 ∧ new = (leafCalls d ys).map reserveEntry ∧
      r.2 = (leafCalls d ys).reverse ++ l := by
  simp only [KeccakHash.keccak256With, StateT.run_bind, StateT.run_pure]
  exact ((absorbWith_reserveLogged _ _ _ l).bind fun _ ↦ pure _).mono
    fun _ _ ⟨_, _, _, h, hp, hr, hn⟩ ↦ by
      obtain ⟨ys, hys, rfl, hl⟩ := hp
      subst hr hn
      exact ⟨ys, hys, by simp [h, leafCalls], hl⟩

/-- The leaves of a tree on the positions `l`. -/
private theorem leaves (word : Word) : ∀ l : List ℕ,
    LogsAs (l.mapM fun i ↦
      (KeccakHash.keccak256With reserveLogged ((word i).flatMap K.toBytes)).run [])
      fun bs new ↦ ∃ calls : List (List (KeccakState × KeccakState)),
        bs.map Prod.snd = calls.map List.reverse ∧ new = calls.flatten.map reserveEntry ∧
        List.Forall₂ (fun v c ↦ ∃ ys,
          ys.length = ((word v).flatMap K.toBytes).length / rate + 1 ∧
          c = leafCalls ((word v).flatMap K.toBytes) ys) l calls
  | [] => (pure _).mono fun _ _ ⟨hb, hn⟩ ↦ ⟨[], by simp [hb], by simp [hn], .nil⟩
  | a :: l => by
    rw [List.mapM_cons]
    refine ((keccak256With_reserveLogged _ []).bind fun _ ↦
      (leaves word l).bind fun _ ↦ pure _).mono ?_
    rintro _ _ ⟨b, l₁, _, rfl, ⟨ys, hys, rfl, hb⟩, bs, l₂, l₃, rfl, ⟨calls, hc, rfl, hf⟩,
      rfl, rfl⟩
    exact ⟨leafCalls _ ys :: calls, by simp [hb, hc], by simp, .cons ⟨ys, hys, rfl⟩ hf⟩

/-- **The tree calls of a tree**: the tree calls of its leaves in order, each the calls of the
hash of the bytes of the leaf, then the ordinary calls of the parents. The edges of each leaf come
back in reverse order. -/
theorem reservedTree (height : ℕ) (word : Word) :
    LogsAs (Zk.reservedTree height word) fun r new ↦ r.1.height = height ∧ r.1.word = word ∧
      ∃ (calls : List (List (KeccakState × KeccakState))) (parents : ZkLog),
        r.2 = calls.map List.reverse ∧ new = calls.flatten.map reserveEntry ++ parents ∧
        Plain parents ∧ List.Forall₂ (fun v c ↦ ∃ ys,
          ys.length = ((word v).flatMap K.toBytes).length / rate + 1 ∧
          c = leafCalls ((word v).flatMap K.toBytes) ys) (List.range (2 ^ height)) calls := by
  unfold Zk.reservedTree
  refine ((leaves word _).bind fun _ ↦ (levelsM_zkCall _ _).bind fun _ ↦ pure _).mono ?_
  rintro _ _ ⟨bs, l₁, _, rfl, ⟨calls, hc, rfl, hf⟩, _, l₂, l₃, rfl, hp, rfl, rfl⟩
  exact ⟨rfl, rfl, calls, l₂, hc, by simp, hp, hf⟩

/-- The installations of the edges of a leaf. -/
theorem installLeaf (es : List (KeccakState × KeccakState)) :
    LogsAs (es.forM fun (x, y) ↦ discard (Zk.zkAsk (.install x y))) fun _ new ↦
      new.map Sigma.fst = es.map fun e ↦ .install e.1 e.2 := by
  induction es with
  | nil => exact (pure _).mono fun _ _ ⟨_, hn⟩ ↦ by simp [hn]
  | cons e es ih =>
    obtain ⟨x, y⟩ := e
    change LogsAs (discard (Zk.zkAsk (.install x y)) >>= fun _ ↦ _) _
    have h : discard (Zk.zkAsk (.install x y)) = (fun _ ↦ ()) <$> Zk.zkAsk (.install x y) := by
      simp [discard, Functor.mapConst]
    rw [h]
    exact (((zkAsk _).map _).bind fun _ ↦ ih).mono fun _ _ ⟨_, l₁, l₂, hl, ⟨_, _, h₁⟩, h₂⟩ ↦ by
      simp [hl, h₁, h₂]

/-- The operations of a loop are those of each element in order. -/
theorem forM_ops {γ : Type} {f : γ → ZkComp Unit} {ops : γ → List (EdgeOp KeccakState)}
    (hf : ∀ a, LogsAs (f a) fun _ new ↦ new.map Sigma.fst = ops a) :
    ∀ l : List γ, LogsAs (l.forM f) fun _ new ↦ new.map Sigma.fst = l.flatMap ops
  | [] => (pure _).mono fun _ _ ⟨_, hn⟩ ↦ by simp [hn]
  | a :: l => by
    change LogsAs (f a >>= fun _ ↦ l.forM f) _
    exact ((hf a).bind fun _ ↦ forM_ops hf l).mono fun _ _ ⟨_, l₁, l₂, h, h₁, h₂⟩ ↦ by
      simp [h, h₁, h₂]

end LogsAs

/-! ## The transcript and the replay make ordinary calls only -/

namespace LogsAs

/-- A duplex of the sponge makes ordinary calls only. -/
theorem duplex_zkCall (sp : Sponge) : LogsAs (Compile.duplex Zk.zkCall sp) fun _ ↦ Plain :=
  plain_bind (zkCall _) fun _ ↦ plain_pure _

/-- Absorbing a scalar makes ordinary calls only. -/
theorem absorb_zkCall (sp : Sponge) (x : E) (tag : ℕ) :
    LogsAs (Compile.absorb Zk.zkCall sp x tag) fun _ ↦ Plain := by
  unfold Compile.absorb
  split
  · exact plain_bind (duplex_zkCall _) fun _ ↦ plain_pure _
  · exact plain_bind (plain_pure _) fun _ ↦ plain_pure _

/-- A squeeze makes ordinary calls only. -/
theorem squeeze_zkCall (sp : Sponge) : LogsAs (Compile.squeeze Zk.zkCall sp) fun _ ↦ Plain := by
  unfold Compile.squeeze
  split
  · exact plain_pure _
  · exact plain_bind (duplex_zkCall _) fun _ ↦ plain_pure _

/-- Absorbing a nonce makes ordinary calls only. -/
theorem absorbNonce_zkCall (sp : Sponge) (nonce : E) :
    LogsAs (Compile.absorbNonce Zk.zkCall sp nonce) fun _ ↦ Plain :=
  plain_bind (absorb_zkCall _ _ _) fun _ ↦ plain_bind (duplex_zkCall _) fun _ ↦ plain_pure _

/-- The search for a nonce makes ordinary calls only. -/
theorem findNonceM_zkCall (bits : ℕ) (sp : Sponge) (fuel : ℕ) :
    LogsAs (findNonceM Zk.zkCall bits sp fuel) fun _ ↦ Plain := by
  unfold findNonceM
  generalize 0 = n
  induction fuel generalizing n with
  | zero => exact plain_pure _
  | succ count ih =>
    refine plain_bind (absorbNonce_zkCall _ _) fun _ ↦ ?_
    split
    · exact plain_pure _
    · exact ih _

/-- The out-of-domain points make ordinary calls only. -/
theorem oodPointsWith_zkCall (shape : Shape) (root : Digest256) :
    LogsAs (oodPointsWith Zk.zkCall shape root) fun _ ↦ Plain := by
  have hs : ∀ (l : List ℕ) (f : ℕ → List UInt8), LogsAs (l.mapM fun j ↦ do
      let digest ← KeccakHash.keccak256With Zk.zkCall (f j)
      Pure.pure (elementOfBytes ((digestBytes digest).drop (32 - 24))))
      fun _ ↦ Plain := fun l _ ↦
    plain_mapM (fun _ ↦ plain_bind (keccak256With_zkCall _) fun _ ↦ plain_pure _) l
  exact plain_bind (hs _ _) fun _ ↦ plain_bind (hs _ _) fun _ ↦ plain_pure _

/-- The seed of a claim makes ordinary calls only. -/
theorem claimSeedWith_zkCall (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) :
    LogsAs (claimSeedWith Zk.zkCall shape commitment claim) fun _ ↦ Plain :=
  plain_bind (keccak256With_zkCall _) fun _ ↦ zkCall _

/-- The climb of a Merkle opening makes ordinary calls only. -/
private theorem climbLevels_zkCall : ∀ (height : ℕ) (nodes : List (ℕ × Digest256)) (bytes : Bytes),
    LogsAs (climbLevels Zk.zkCall height nodes bytes) fun _ ↦ Plain
  | 0, _, _ => plain_pure _
  | height + 1, nodes, bytes => by
    simp only [climbLevels]
    split
    · exact plain_pure _
    · refine plain_bind (plain_mapM (fun _ ↦ plain_bind (keccak256With_zkCall _) fun _ ↦
        plain_pure _) _) fun _ ↦ plain_bind (climbLevels_zkCall height _ _) fun r ↦ ?_
      split <;> exact plain_pure _

/-- The check of an opening makes ordinary calls only. -/
theorem openWith_zkCall (root : Digest256) (height width row : ℕ)
    (complete : ℕ → List K → List K) (ps : List ℕ) (bytes : Bytes) :
    LogsAs (LeanPcs.openWith Zk.zkCall root height width row complete ps bytes)
      fun _ ↦ Plain := by
  simp only [LeanPcs.openWith]
  split
  · exact plain_pure _
  · refine plain_bind (plain_mapM (fun _ ↦ plain_bind (keccak256With_zkCall _) fun _ ↦
      plain_pure _) _) fun _ ↦ plain_bind (climbLevels_zkCall _ _ _) fun r ↦ ?_
    split
    · exact plain_pure _
    · split <;> exact plain_pure _

/-- **The replay makes ordinary calls only.** -/
theorem run_zkCall {α : Type} :
    ∀ (P : PcsProgram α) (s : VerifierProgramState),
      LogsAs (LeanPcs.run Zk.zkCall P s) fun _ ↦ Plain
  | .ret _, _ => plain_pure _
  | .fail, _ => plain_pure _
  | .read k, s => by
    simp only [LeanPcs.run]
    split
    · exact plain_bind (absorb_zkCall _ _ _) fun _ ↦ run_zkCall _ _
    · exact plain_pure _
  | .sample k, s => by
    simp only [LeanPcs.run]
    exact plain_bind (squeeze_zkCall _) fun _ ↦ run_zkCall _ _
  | .grind bits k, s => by
    simp only [LeanPcs.run]
    split
    · refine plain_bind (absorbNonce_zkCall _ _) fun _ ↦ ?_
      split
      · exact run_zkCall _ _
      · exact plain_pure _
    · exact plain_pure _
  | .commit ht v r k, s => by
    simp only [LeanPcs.run]
    split
    · exact plain_bind (absorb_zkCall _ _ _) fun _ ↦ plain_bind (absorb_zkCall _ _ _) fun _ ↦
        run_zkCall _ _
    · exact plain_pure _
  | .query i ps _ k, s => by
    simp only [LeanPcs.run]
    split
    · refine plain_bind (openWith_zkCall _ _ _ _ _ _ _) fun o ↦ ?_
      split
      · exact run_zkCall _ _
      · exact plain_pure _
    · exact plain_pure _

end LogsAs

/-! ## The segments of a log -/

/-- A coin or an ordinary call. -/
def PlainEntry (e : (op : EdgeOp KeccakState) × op.Answer) : Prop :=
  match e.1 with
  | .coin _ | .call _ => True
  | .reserve _ | .install _ _ => False

/-- **The tree calls of the hash of a leaf**, of some bytes with some answers. -/
def IsLeafCalls (c : List (KeccakState × KeccakState)) : Prop :=
  ∃ (data : List UInt8) (ys : List KeccakState), ys.length = data.length / rate + 1 ∧
    c = leafCalls data ys

/-- The edges of the leaves of the trees of a run, each tree a list of the tree calls of its
leaves. -/
abbrev Trees := List (List (List (KeccakState × KeccakState)))

/-- **The segments of a log**, from the trees `a` committed before it to the trees `b` after it:
coins and ordinary calls; the tree calls of a whole tree that the log commits, leaf by leaf, each
leaf the tree calls of its hash in order; the installations of all tree calls of one leaf of a
committed tree, in a row and in the order of the tree calls. -/
inductive Segments : Trees → ZkLog → Trees → Prop
  | nil (a : Trees) : Segments a [] a
  | plain {a b : Trees} {e : (op : EdgeOp KeccakState) × op.Answer} {rest : ZkLog} :
      PlainEntry e → Segments a rest b → Segments a (e :: rest) b
  | tree {a b : Trees} {rest : ZkLog} (t : List (List (KeccakState × KeccakState))) :
      (∀ c ∈ t, IsLeafCalls c) → Segments (a ++ [t]) rest b →
        Segments a (t.flatten.map reserveEntry ++ rest) b
  | install {a b : Trees} {rest : ZkLog} {t : List (List (KeccakState × KeccakState))}
      {c : List (KeccakState × KeccakState)} (l : ZkLog) : t ∈ a → c ∈ t →
      l.map Sigma.fst = c.map (fun e ↦ .install e.1 e.2) → Segments a rest b →
        Segments a (l ++ rest) b

namespace Segments

/-- Segments of two logs in a row are segments of the joined log. -/
theorem append {a b c : Trees} {l₁ l₂ : ZkLog} (h₁ : Segments a l₁ b) (h₂ : Segments b l₂ c) :
    Segments a (l₁ ++ l₂) c := by
  induction h₁ with
  | nil => exact h₂
  | plain he _ ih => exact .plain he (ih h₂)
  | tree t ht _ ih => rw [List.append_assoc]; exact .tree t ht (ih h₂)
  | install l hb hc hl _ ih => rw [List.append_assoc]; exact .install l hb hc hl (ih h₂)

/-- A log with no tree call and no installation is segments that commit no tree. -/
theorem of_plain {a : Trees} : ∀ {l : ZkLog}, Plain l → Segments a l a
  | [], _ => .nil a
  | ⟨op, x⟩ :: rest, h => by
    have hr : Plain rest := (plain_append (l₁ := [⟨op, x⟩])).mp h |>.2
    cases op with
    | coin n => exact .plain trivial (of_plain hr)
    | call q => exact .plain trivial (of_plain hr)
    | reserve y => simp [Plain, treeCalls] at h
    | install y w => simp [Plain, installs] at h

/-- **The tree calls of a log with segments** are those of the trees that it adds, in order. -/
theorem treeCalls_eq {a b : Trees} {l : ZkLog} (h : Segments a l b) :
    ∃ T : Trees, b = a ++ T ∧ treeCalls l = (T.map List.flatten).flatten ∧
      ∀ t ∈ T, ∀ c ∈ t, IsLeafCalls c := by
  induction h with
  | nil a => exact ⟨[], by simp, rfl, by simp⟩
  | plain he _ ih =>
    obtain ⟨T, hb, ht, hc⟩ := ih
    refine ⟨T, hb, ?_, hc⟩
    rename_i e _ _
    obtain ⟨op, x⟩ := e
    cases op <;> simp_all [PlainEntry, treeCalls]
  | tree t ht _ ih =>
    obtain ⟨T, hb, hT, hc⟩ := ih
    refine ⟨t :: T, by simp [hb], ?_, ?_⟩
    · simp only [treeCalls, List.filterMap_append] at hT ⊢
      rw [hT, ← treeCalls, treeCalls_map_reserveEntry]
      simp
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨ht, hc⟩
  | install l _ _ hl _ ih =>
    obtain ⟨T, hb, hT, hc⟩ := ih
    refine ⟨T, hb, ?_, hc⟩
    have : treeCalls l = [] := by
      refine List.filterMap_eq_nil_iff.mpr fun e he ↦ ?_
      have hm : e.1 ∈ _ := hl ▸ List.mem_map_of_mem (f := Sigma.fst) he
      obtain ⟨d, -, hd⟩ := List.mem_map.mp hm
      obtain ⟨op, x⟩ := e
      dsimp only at hd
      subst hd
      rfl
    simp only [treeCalls, List.filterMap_append] at hT ⊢
    rw [hT, ← treeCalls, this, List.nil_append]

end Segments

/-! ## The segments of the run -/

/-- **The edges of committed trees are leaves of `a`**, reversed. -/
def EdgesIn (a : Trees) (edges : List (List (KeccakState × KeccakState))) : Prop :=
  ∀ e ∈ edges, ∃ t ∈ a, e.reverse ∈ t

/-- Each list of calls of the hash of a leaf is the tree calls of a leaf. -/
theorem isLeafCalls_of_forall₂ {l : List ℕ} {calls : List (List (KeccakState × KeccakState))}
    {f : ℕ → List UInt8}
    (h : List.Forall₂ (fun v c ↦ ∃ ys, ys.length = (f v).length / rate + 1 ∧
      c = leafCalls (f v) ys) l calls) : ∀ c ∈ calls, IsLeafCalls c := by
  induction h with
  | nil => simp
  | cons hr _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · obtain ⟨ys, hys, rfl⟩ := hr
      exact ⟨_, ys, hys, rfl⟩
    · exact ih c hc

namespace LogsAs

variable {α β : Type}

private theorem seg_forM {γ : Type} {H : Trees → Prop} {f : γ → ZkComp Unit}
    (hf : ∀ x, LogsAs (f x) fun _ new ↦ ∀ a, H a → Segments a new a) :
    ∀ l : List γ, LogsAs (l.forM f) fun _ new ↦ ∀ a, H a → Segments a new a
  | [] => (pure _).mono fun _ _ ⟨_, hn⟩ a _ ↦ hn ▸ .nil a
  | x :: l => by
    change LogsAs (f x >>= fun _ ↦ l.forM f) _
    exact ((hf x).bind fun _ ↦ seg_forM hf l).mono fun _ _ ⟨_, _, _, h, h₁, h₂⟩ a ha ↦
      h ▸ (h₁ a ha).append (h₂ a ha)

/-- **The installations of a query are segments**: each distinct leaf, all its tree calls in a
row. -/
theorem zkInstall_segments (height : ℕ) (edges : List (List (KeccakState × KeccakState)))
    (positions : List ℕ) :
    LogsAs (Zk.zkInstall height edges positions) fun _ new ↦ ∀ a, EdgesIn a edges →
      Segments a new a := by
  refine seg_forM (fun v ↦ (installLeaf _).mono fun _ new hn a ha ↦ ?_) _
  by_cases hv : v < edges.length
  · obtain ⟨t, ht, hc⟩ := ha _ (List.getElem_mem hv)
    have : edges.getD v [] = edges[v] := by simp [hv]
    rw [this] at hn
    rw [← List.append_nil new]
    exact .install new ht hc (by simpa using hn) (.nil a)
  · have : edges.getD v [] = [] := by simp [hv]
    rw [this, List.reverse_nil, List.map_nil, List.map_eq_nil_iff] at hn
    exact hn ▸ .nil a

end LogsAs

end

end LeanPcs.Zk
