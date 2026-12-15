/-
  LeanPcs.Zk.Record.Assembly

  The assembly of the record, birth and pair estimates: the cut of the logged game, the coins as
  values, and the composition of the public walks.
-/

module

public import LeanPcs.Zk.Record.Factor
import LeanPcs.Parameters.Shape

/-!
# The assembly of the estimates

* `sizedTailCut`: the cut of the logged game after the choice of the words (`sizedTail`) before
  the installations of commitment `i` (`zkOpenCut`). `sizedZkGame` splits the game there.
* `cutSim_sizedTailCut`: the tail and its cut make the same operations until the cut stops.
* `run_log_append`: the logged run from a log is the run from the empty log after that log.
* `logView_sizedTailCut`: without the coins of the log, the cut tail is a draw of the honest coins,
  then `cutTailOn` on them.
* `PubSim.evalDistEq_bind`: related computations, then continuations with one law from related
  states, have one law.
* `firstBlock_eq_of_prefix`, `pairEvent_of_cutRel`: the first blocks of trees `0` to `i` in a
  stopped cut that holds their tree calls, and the pair event across the cut.
* `histRun`, `histDrivenRun`, `HistPrefix`: the cut game up to the end of the run of
  the opening with its public data and history, its run driven by a history, and the prefix
  indicator. `hist_cutTailOn_evalDistEq` (the history of the cut game is that of `histRun`),
  `prEvent_histRun_eq` (`HistoryFactorization`), `prEvent_histDrivenRun_eq_of_ne` (two coins, by
  `DrivenPublicLaw` and `OpenedWordsAgree`). The commitment reads the coins only through the root.
* `prEvent_cutTailOn_history_le`: the history lemma.
* `pairEstimate_of_bridge`: the pair estimate.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Prover LeanPcs
  LeanPcs.Prover LeanPcs.RpmVcv OracleComp OracleSpec Common
open scoped ENNReal

@[expose] public section


/-! ## The cut game -/

/-- **The cut of `sizedTail`** before the installations of commitment `i` (`zkOpenCut`). A
stopped cut skips `distinguish` and gives the bit `false`. The result also holds the history of
the opening and whether the cut stopped. -/
def sizedTailCut (adversary : ZeroKnowledgeAdversary) (i : ℕ) (vo : Option ℕ)
    (choice : CompletenessChoice) (state : adversary.State) :
    ZkComp ((Bool × Shape) × List Ev × Bool) := do
  let r ← toZkComp (Model.Prover.sampleCommitRandomness choice.shape).toComp
  let commit ← zkCommit choice.shape choice.words r
  let (point, state) ← toZkComp (adversary.choosePoint choice state (commit.map (·.1.commitment)))
  let t ← match commit with
    | none => pure (none, [], false)
    | some (committed, edges) => do
      let levels ← toZkComp (Model.Prover.sampleProveRandomness choice.shape).toComp
      zkOpenCut i vo committed edges point levels (2 ^ 25)
  if t.2.2 then pure ((false, choice.shape), t.2.1, true)
  else do
    let bit ← toZkComp (adversary.distinguish state t.1)
    pure ((bit, choice.shape), t.2.1, false)

/-- **`sizedTail` and its cut**: the same operations until the cut stops; where both end, the
same bit and size. A stopped cut has the size of the words. -/
theorem cutSim_sizedTailCut (adversary : ZeroKnowledgeAdversary) (i : ℕ) (vo : Option ℕ)
    (choice : CompletenessChoice) (state : adversary.State) :
    CutSim (fun b t ↦ t.2.2 = false ∧ b = t.1) (fun t ↦ t.2.2 = true ∧ t.1.2 = choice.shape)
      (sizedTail adversary choice state) (sizedTailCut adversary i vo choice state) := by
  unfold sizedTail sizedTailCut
  refine CutSim.bind_refl _ fun r ↦ CutSim.bind_refl _ fun commit ↦ CutSim.bind_refl _ fun ps ↦ ?_
  obtain ⟨point, state'⟩ := ps
  have post : ∀ p : Option Proof, CutSim (fun b t ↦ t.2.2 = false ∧ b = t.1)
      (fun t ↦ t.2.2 = true ∧ t.1.2 = choice.shape)
      (toZkComp (adversary.distinguish state' p) >>= fun bit ↦ Pure.pure (bit, choice.shape))
      (toZkComp (adversary.distinguish state' p) >>= fun bit ↦
        Pure.pure ((bit, choice.shape), (([] : List Ev), false).1, false)) := fun p ↦
    CutSim.bind_refl _ fun _ ↦ .pure ⟨rfl, rfl⟩
  rcases commit with _ | ⟨committed, edges⟩
  · simpa only [pure_bind, Bool.false_eq_true, ↓reduceIte] using post none
  · refine CutSim.bind_refl _ fun levels ↦ ?_
    refine (cutSim_zkOpenCut i vo committed edges point levels (2 ^ 25)).bind
      (fun p t ⟨h1, h2⟩ ↦ ?_) fun t ht ↦
      ⟨((false, choice.shape), t.2.1, true), ⟨rfl, rfl⟩, by simp only [ht, ↓reduceIte]⟩
    simp only [h1, Bool.false_eq_true, ↓reduceIte, ← h2]
    exact CutSim.bind_refl _ fun _ ↦ .pure ⟨rfl, rfl⟩

/-! ## Logs -/

/-- **The logged run from a log** is the run from the empty log, after that log. -/
theorem run_log_append {α : Type} (g : ZkComp α) (t : Table KeccakState) (L : ZkLog) :
    (simulateQ logImpl g).run (t, L) =
      (fun z ↦ (z.1, z.2.1, L ++ z.2.2)) <$> (simulateQ logImpl g).run (t, []) := by
  induction g using OracleComp.inductionOn generalizing t L with
  | pure a => simp
  | query_bind op k ih =>
    simp only [simulateQ_query_bind, StateT.run_bind, OracleQuery.input_query, monadLift_self,
      logImpl, StateT.run_mk, bind_map_left, map_bind]
    refine bind_congr fun z ↦ ?_
    rw [ih _ z.2 (L ++ _), ih _ z.2 ([] ++ _), Functor.map_map]
    simp

/-- **An outcome of the logged game without the coins of its log.** -/
def logView {α : Type} (z : α × Table KeccakState × ZkLog) : α × Table KeccakState × ZkLog :=
  (z.1, z.2.1, birthLog z.2.2)

/-- The outcome without coins of a run from a log reads that log only without its coins. -/
private theorem logView_run {α : Type} (g : ZkComp α) (s : Table KeccakState × ZkLog) :
    logView <$> (simulateQ logImpl g).run s =
      (fun z ↦ (z.1, z.2.1, birthLog s.2 ++ birthLog z.2.2)) <$>
        (simulateQ logImpl g).run (s.1, []) := by
  rw [show s = (s.1, s.2) from rfl, run_log_append, Functor.map_map]
  simp only [logView, birthLog_append]

/-- **The coins first**: without the coins of the log, a draw of coins in the logged game, then a
continuation, is the draw as a value, then the continuation. -/
theorem logView_run_coins_bind {ρ β : Type} (c : Rpm.Coins ρ) (k : ρ → ZkComp β)
    (s : Table KeccakState × ZkLog) :
    logView <$> (simulateQ logImpl (toZkComp c.toComp >>= k)).run s =
      c.toProbComp >>= fun a ↦ logView <$> (simulateQ logImpl (k a)).run s := by
  let F : ρ × Table KeccakState × ZkLog → ProbComp (β × Table KeccakState × ZkLog) := fun w ↦
    (fun z ↦ (z.1, z.2.1, w.2.2 ++ birthLog z.2.2)) <$> (simulateQ logImpl (k w.1)).run (w.2.1, [])
  calc _ = (simulateQ logImpl (toZkComp c.toComp)).run s >>= fun q ↦ F (logView q) := by
        rw [simulateQ_bind, StateT.run_bind, map_bind]
        refine bind_congr fun q ↦ ?_
        rw [logView_run]
        rfl
    _ = (logView <$> (simulateQ logImpl (toZkComp c.toComp)).run s) >>= F := by
        rw [bind_map_left]
    _ = _ := by
        rw [show logView <$> (simulateQ logImpl (toZkComp c.toComp)).run s =
          (fun a ↦ (a, s.1, birthLog s.2)) <$> c.toProbComp from run_toZkComp_coins c s,
          bind_map_left]
        refine bind_congr fun a ↦ ?_
        rw [logView_run]

/-- **A draw of coins moves to the front**: without the coins of the log, a computation then a
continuation that draws coins first has the law of the draw as a value, then the computation and
the continuation. -/
theorem logView_run_bind_coins {γ ρ β : Type} (g : ZkComp γ) (c : Rpm.Coins ρ)
    {k : γ → ZkComp β} {h : γ → ρ → ZkComp β}
    (hk : ∀ x s', logView <$> (simulateQ logImpl (k x)).run s' =ᵈ
      c.toProbComp >>= fun a ↦ logView <$> (simulateQ logImpl (h x a)).run s')
    (s : Table KeccakState × ZkLog) :
    logView <$> (simulateQ logImpl (g >>= k)).run s =ᵈ
      c.toProbComp >>= fun a ↦ logView <$> (simulateQ logImpl (g >>= fun x ↦ h x a)).run s := by
  simp only [simulateQ_bind, StateT.run_bind, map_bind]
  exact (EvalDistEq.bind_right _ fun (q : γ × Table KeccakState × ZkLog) ↦ hk q.1 q.2).trans
    (EvalDistEq.bind_bind_swap _ _ _)

/-- **The coins as values**: without the coins of the log, the cut tail is a draw of the honest
coins, then `cutTailOn` on them. -/
theorem logView_sizedTailCut (adversary : ZeroKnowledgeAdversary) (i : ℕ) (vo : Option ℕ)
    (choice : CompletenessChoice) (state : adversary.State) (s : Table KeccakState × ZkLog) :
    logView <$> (simulateQ logImpl (sizedTailCut adversary i vo choice state)).run s =ᵈ
      honestCoins choice.shape >>= fun c ↦
        logView <$> (simulateQ logImpl (cutTailOn adversary i vo choice state c)).run s := by
  unfold sizedTailCut
  rw [logView_run_coins_bind]
  simp only [honestCoins, bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun r ↦ logView_run_bind_coins _ _ (fun commit s' ↦
    logView_run_bind_coins _ _ (fun ps s'' ↦ ?_) s') s
  obtain ⟨point, state'⟩ := ps
  rcases commit with _ | ⟨committed, edges⟩
  · exact (EvalDistEq.bind_const _ _).symm
  · dsimp only
    rw [logView_run_coins_bind]

/-- **An event of the cut tail that the coins of the log do not change** is the sum over the honest
coins of the event of `cutTailOn` (`logView_sizedTailCut`). -/
theorem prEvent_sizedTailCut_eq_tsum (adversary : ZeroKnowledgeAdversary) (i : ℕ)
    (vo : Option ℕ) (choice : CompletenessChoice) (state : adversary.State)
    (s : Table KeccakState × ZkLog)
    (P : ((Bool × Shape) × List Ev × Bool) × Table KeccakState × ZkLog → Prop)
    (hP : ∀ z, P (logView z) ↔ P z) :
    Pr{let z ← (simulateQ logImpl (sizedTailCut adversary i vo choice state)).run s}[P z] =
      ∑' c, Pr{let y ← honestCoins choice.shape}[y = c] *
        Pr{let z ← (simulateQ logImpl (cutTailOn adversary i vo choice state c)).run s}[P z] := by
  calc _ = Pr{let z ← logView <$> (simulateQ logImpl (sizedTailCut adversary i vo choice
          state)).run s}[P z] := by
        rw [prEvent_map]
        exact prEvent_congr_of_support _ _ _ fun z _ ↦ (hP z).symm
    _ = _ := by
        rw [(logView_sizedTailCut adversary i vo choice state s).prEvent_eq, prEvent_bind_eq_tsum]
        refine tsum_congr fun c ↦ congrArg _ ?_
        rw [prEvent_map]
        exact prEvent_congr_of_support _ _ _ fun z _ ↦ hP z

/-! ## The composition of the public walks -/

/-- **Two related computations, then continuations with one law** from related states: the two
binds have one law. The continuations may read their whole outcome, as `π₁` and `π₂` project it,
as long as related results from tables related by `TabRel` and logs with one public record give
one law. -/
theorem PubSim.evalDistEq_bind {α β γ δ ε : Type}
    {R : List (KeccakState × KeccakState) → α → β → Prop} {I : List (KeccakState × KeccakState)}
    {g₁ : ZkComp α} {g₂ : ZkComp β} (h : PubSim R I g₁ g₂) {f₁ : α → ZkComp γ}
    {f₂ : β → ZkComp δ} (π₁ : γ × Table KeccakState × ZkLog → ε)
    (π₂ : δ × Table KeccakState × ZkLog → ε)
    (hf : ∀ I a b, R I a b → ∀ (t₁ t₂ : Table KeccakState) (L₁ L₂ : ZkLog), TabRel I t₁ t₂ →
      publicRecord L₁ = publicRecord L₂ →
      π₁ <$> (simulateQ logImpl (f₁ a)).run (t₁, L₁) =ᵈ
        π₂ <$> (simulateQ logImpl (f₂ b)).run (t₂, L₂)) :
    ∀ {t₁ t₂ : Table KeccakState} {L₁ L₂ : ZkLog}, TabRel I t₁ t₂ →
      publicRecord L₁ = publicRecord L₂ →
      π₁ <$> (simulateQ logImpl (g₁ >>= f₁)).run (t₁, L₁) =ᵈ
        π₂ <$> (simulateQ logImpl (g₂ >>= f₂)).run (t₂, L₂) := by
  induction h with
  | pure hr =>
    intro t₁ t₂ L₁ L₂ ht hL
    simpa only [pure_bind] using hf _ _ _ hr t₁ t₂ L₁ L₂ ht hL
  | step op hres hins _ ih =>
    intro t₁ t₂ L₁ L₂ ht hL
    rw [bind_assoc, bind_assoc, run_zkAsk_bind, run_zkAsk_bind, map_bind,
      map_bind]
    refine couples_step ht op hres hins _ _ _ fun z₁ z₂ ⟨hz, ht'⟩ ↦ ?_
    obtain ⟨a, t₁'⟩ := z₁
    obtain ⟨b, t₂'⟩ := z₂
    dsimp only at hz ht' ⊢
    subst hz
    exact ih a ht' (publicRecord_append_singleton hL rfl)
  | reserve x₁ x₂ _ ih =>
    intro t₁ t₂ L₁ L₂ ht hL
    rw [bind_assoc, bind_assoc, run_zkAsk_bind, run_zkAsk_bind, map_bind,
      map_bind]
    refine couples_reserve ht x₁ x₂ _ _ _ fun z₁ z₂ ⟨hz, ht'⟩ ↦ ?_
    obtain ⟨a, t₁'⟩ := z₁
    obtain ⟨b, t₂'⟩ := z₂
    dsimp only at hz ht' ⊢
    subst hz
    exact ih a ht' (publicRecord_append_singleton hL rfl)

/-! ## The move of the events across the cut -/

/-- **A call of tree `i` comes before the first call of tree `i + 1`.** -/
theorem treeCallIndex_lt_succ {shape : Shape} {i v b height count : ℕ}
    (hi : (treeShapes shape)[i]? = some (height, count)) (hv : v < 2 ^ height) (hb : b < count) :
    treeCallIndex shape i v b < treeCallIndex shape (i + 1) 0 0 := by
  simp only [treeCallIndex, List.take_add_one, hi, Option.toList_some, List.map_append,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.getD_eq_getElem?_getD, Option.getD_some, zero_mul, add_zero]
  have : (v + 1) * count ≤ 2 ^ height * count := Nat.mul_le_mul_right _ hv
  rw [Nat.succ_mul] at this
  omega

/-- **The first blocks of trees `0` to `i`** agree in a log and in a prefix of it that holds all
the tree calls of those trees. -/
theorem firstBlock_eq_of_prefix {shape : Shape} {i v : ℕ} {log₁ log₂ : ZkLog} (hp : log₂ <+: log₁)
    (hlen : treeCallIndex shape (i + 1) 0 0 ≤ (treeCalls log₂).length) :
    firstBlock shape log₁ i v = firstBlock shape log₂ i v := by
  unfold firstBlock blockInput treeCallAt
  rcases hi : (treeShapes shape)[i]? with _ | ⟨height, count⟩
  · rfl
  · dsimp only
    split_ifs with hc
    · have hlt := treeCallIndex_lt_succ hi hc.1 hc.2
      obtain ⟨T, rfl⟩ := hp
      rw [show treeCalls (log₂ ++ T) = treeCalls log₂ ++ treeCalls T from List.filterMap_append,
        List.getElem?_append_left (by omega)]
    · rfl

/-- **The pair event across the cut**: an outcome of `sizedTail` with one first block
of leaves `v` and `w` of tree `i` gives a coupled outcome of its cut with the same event, or a
stopped cut that does not hold all the tree calls of trees `0` to `i`. -/
theorem pairEvent_of_cutRel {choice : CompletenessChoice} {i v w : ℕ}
    {z₁ : (Bool × Shape) × Table KeccakState × ZkLog}
    {z₂ : ((Bool × Shape) × List Ev × Bool) × Table KeccakState × ZkLog}
    (hrel : CutRel (fun b t ↦ t.2.2 = false ∧ b = t.1) (fun t ↦ t.2.2 = true ∧ t.1.2 = choice.shape)
      z₁ z₂)
    (hE : z₁.1.2 = choice.shape ∧ (firstBlock choice.shape z₁.2.2 i v).isSome ∧
      firstBlock choice.shape z₁.2.2 i v = firstBlock choice.shape z₁.2.2 i w) :
    z₂.1.1.2 = choice.shape ∧ (((firstBlock choice.shape z₂.2.2 i v).isSome ∧
      firstBlock choice.shape z₂.2.2 i v = firstBlock choice.shape z₂.2.2 i w) ∨
      (z₂.1.2.2 = true ∧ (treeCalls z₂.2.2).length < treeCallIndex choice.shape (i + 1) 0 0)) := by
  rcases hrel with ⟨⟨-, hb⟩, hs⟩ | ⟨⟨hst, hn⟩, hp⟩
  · rw [← hb, ← hs]
    exact ⟨hE.1, .inl hE.2⟩
  · refine ⟨hn, ?_⟩
    by_cases hlen : treeCallIndex choice.shape (i + 1) 0 0 ≤ (treeCalls z₂.2.2).length
    · rw [← firstBlock_eq_of_prefix hp hlen, ← firstBlock_eq_of_prefix hp hlen]
      exact .inl hE.2
    · exact .inr ⟨hst, by omega⟩

/-! ## The history lemma -/

/-- **The commitment of the words** with the root `root` and the out-of-domain points `o`. -/
def histCommitment (choice : CompletenessChoice) (root : Digest256) (o : List E × List E) :
    Commitment :=
  ⟨root, multilinearEval (choice.words.toList.map ofK) o.1,
    multilinearEval (choice.words.toList.map ofK) o.2⟩

/-- **The public data before the run of the opening**: the out-of-domain points of the commitment,
the root, the point, the out-of-domain points of the opening and the seed. -/
abbrev HistData (shape : Shape) : Type :=
  (List E × List E) × Digest256 × Vector E shape.n × (List E × List E) × KeccakState

/-- **The claims of the opening at the data `d`**: the claim at the point, then the two claims of
the commitment at the out-of-domain points of the opening. -/
def histClaims (choice : CompletenessChoice) (d : HistData choice.shape) : List (List E × E) :=
  [(d.2.2.1.toList, (choice.claimAt d.2.2.1).value),
    (d.2.2.2.1.1, (histCommitment choice d.2.1 d.1).oodValues.1),
    (d.2.2.2.1.2, (histCommitment choice d.2.1 d.1).oodValues.2)]

/-- **The cut game from the root of tree `0` to the run of the opening**: the out-of-domain points
of the commitment, the point, the out-of-domain points of the opening and the seed. -/
def histData (adversary : ZeroKnowledgeAdversary) (choice : CompletenessChoice)
    (state : adversary.State) (root : Digest256) : ZkComp (HistData choice.shape) := do
  let o ← oodPointsWith zkCall choice.shape root
  let ps ← toZkComp (adversary.choosePoint choice state (some (histCommitment choice root o)))
  let o' ← oodPointsWith zkCall choice.shape root
  let seed ← claimSeedWith zkCall choice.shape (histCommitment choice root o)
    (choice.claimAt ps.1)
  pure (o, root, ps.1, o', seed)

/-- **The cut game up to the run of the opening** on the coins `x`: tree `0`, then `histData`. -/
def histPre (adversary : ZeroKnowledgeAdversary) (choice : CompletenessChoice)
    (state : adversary.State) (level : Level) (x : LaneRandomness K × List SwitchRandomness) :
    ZkComp (HistData choice.shape × (Tree × List (List (KeccakState × KeccakState)))) :=
  reservedTree level.logDomain (level0Word choice.shape level choice.words x.1) >>=
    fun p ↦ (fun d ↦ (d, p)) <$> histData adversary choice state p.1.root

/-- **The run of the opening after `histPre`** on the coins `x`, cut before the installations of
commitment `i`: the data and the history. -/
def histReal (i : ℕ) (choice : CompletenessChoice) (level : Level)
    (rest : List Level) (x : LaneRandomness K × List SwitchRandomness)
    (dp : HistData choice.shape × (Tree × List (List (KeccakState × KeccakState)))) :
    ZkComp (HistData choice.shape × List Ev) := do
  let t ← zkRunCut i none (badBetas (level :: rest)) (2 ^ 25)
    (Model.whirLevels 0 (level :: rest)
      (Model.inputClaim level (histClaims choice dp.1)))
    (some (Model.Prover.proveWhir (level :: rest)
      (Model.Prover.levelLanes level choice.words.toArray x.1) (histClaims choice dp.1) x.2))
    ⟨dp.1.2.2.2.2, [], none⟩ [] [(dp.2, choice.shape.lanes)]
  pure (dp.1, t.2.1)

/-- **The cut game up to the end of the run of the opening**, with the data and the history. -/
def histRun (adversary : ZeroKnowledgeAdversary) (i : ℕ) (choice : CompletenessChoice)
    (state : adversary.State) (level : Level) (rest : List Level)
    (x : LaneRandomness K × List SwitchRandomness) : ZkComp (HistData choice.shape × List Ev) :=
  histPre adversary choice state level x >>= histReal i choice level rest x

/-- The hist of a run of the post part of the cut game is the history of its opening. -/
private theorem hist_of_mem_support_post (adversary : ZeroKnowledgeAdversary)
    (choice : CompletenessChoice) (state : adversary.State) (t : Option Proof × List Ev × Bool)
    (s : Table KeccakState × ZkLog)
    {z : ((Bool × Shape) × List Ev × Bool) × Table KeccakState × ZkLog}
    (hz : z ∈ support ((simulateQ logImpl (if t.2.2 then pure ((false, choice.shape), t.2.1, true)
      else do
        let bit ← toZkComp (adversary.distinguish state t.1)
        pure ((bit, choice.shape), t.2.1, false) :
          ZkComp ((Bool × Shape) × List Ev × Bool))).run s)) :
    z.1.2.1 = t.2.1 := by
  split at hz
  · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  · simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, support_bind,
      support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    rfl

/-- A map of a computation is the constant if it is on its support. -/
theorem map_evalDistEq_pure_of_support {α β : Type} {m : ProbComp α} {f : α → β} {b : β}
    (h : ∀ a ∈ support m, f a = b) : f <$> m =ᵈ (pure b : ProbComp β) := by
  rw [map_eq_bind_pure_comp]
  refine (EvalDistEq.bind_congr_of_support m fun a ha ↦ ?_).trans (EvalDistEq.bind_const m _)
  rw [Function.comp_apply, h a ha]

/-- Two continuations after one computation, with one law of their projections. -/
theorem proj_bind_refl {α β γ δ : Type} (m : ZkComp γ) {f₁ : γ → ZkComp α}
    {f₂ : γ → ZkComp β} (π₁ : α × Table KeccakState × ZkLog → δ)
    (π₂ : β × Table KeccakState × ZkLog → δ)
    (h : ∀ a s, π₁ <$> (simulateQ logImpl (f₁ a)).run s =ᵈ π₂ <$> (simulateQ logImpl (f₂ a)).run s)
    (s : Table KeccakState × ZkLog) :
    π₁ <$> (simulateQ logImpl (m >>= f₁)).run s =ᵈ π₂ <$> (simulateQ logImpl (m >>= f₂)).run s := by
  simp only [simulateQ_bind, StateT.run_bind, map_bind]
  exact EvalDistEq.bind_right _ fun a ↦ h a.1 a.2

/-- **The history of the cut game** is the history of `histRun`. -/
theorem hist_cutTailOn_evalDistEq (adversary : ZeroKnowledgeAdversary) (i : ℕ)
    (choice : CompletenessChoice) (state : adversary.State) (hv : choice.Valid)
    {level next : Level} {more : List Level}
    (hl : Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more)
    (c : LaneRandomness K × List SwitchRandomness) (s : Table KeccakState × ZkLog) :
    (fun z ↦ z.1.2.1) <$> (simulateQ logImpl (cutTailOn adversary i none choice state c)).run s =ᵈ
      (fun z ↦ z.1.2) <$>
        (simulateQ logImpl (histRun adversary i choice state level (next :: more) c)).run s := by
  unfold cutTailOn histRun histPre histData
  simp only [zkCommit, show choice.shape.Valid from hv, ↓reduceIte, hl, bind_assoc]
  refine proj_bind_refl _ _ _ (fun p s₁ ↦ ?_) s
  obtain ⟨tree, edges⟩ := p
  simp only [map_bind, bind_assoc, bind_map_left, pure_bind, Option.map_some]
  refine proj_bind_refl _ _ _ (fun o s₂ ↦ ?_) s₁
  obtain ⟨z0, z1⟩ := o
  refine proj_bind_refl _ _ _ (fun ps s₃ ↦ ?_) s₂
  obtain ⟨point, state'⟩ := ps
  simp only [zkOpenCut, show choice.shape.Valid from hv, ↓reduceIte, hl, Model.verifyWhir,
    bind_assoc]
  refine proj_bind_refl _ _ _ (fun o' s₄ ↦ ?_) s₃
  obtain ⟨z0', z1'⟩ := o'
  refine proj_bind_refl _ _ _ (fun seed s₅ ↦ ?_) s₄
  simp only [histReal]
  refine proj_bind_refl _ _ _ (fun t s₆ ↦ ?_) s₅
  refine (map_evalDistEq_pure_of_support (b := t.2.1) fun z hz ↦ ?_).trans ?_
  · simp only [simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨y, hy, hz⟩ := hz
    rw [hist_of_mem_support_post adversary choice state' y.1 y.2 hz]
    split at hy
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
      rw [hy]
    · split at hy
      · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
        rw [hy]
      · simp only [simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion] at hy
        obtain ⟨w, -, hy⟩ := hy
        split at hy <;>
          simp only [simulateQ_pure, StateT.run_pure, support_pure,
            Set.mem_singleton_iff] at hy <;>
          rw [hy]
  · simp only [simulateQ_pure, StateT.run_pure, map_pure]
    exact EvalDistEq.rfl

/-- **The run of the opening after `histPre` driven by the history `g`**, with the words of the
causal run of the coins `x` on the tape of `g`. -/
def histDriven (i : ℕ) (choice : CompletenessChoice) (level : Level)
    (rest : List Level) (x : LaneRandomness K × List SwitchRandomness) (g : List Ev)
    (dp : HistData choice.shape × (Tree × List (List (KeccakState × KeccakState)))) :
    ZkComp (HistData choice.shape × List Ev) := do
  let t ← zkDrivenRun i none (badBetas (level :: rest)) (2 ^ 25)
    (openWords choice.shape level rest choice.words (histClaims choice dp.1)
      (historyTape g) x)
    (Model.whirLevels 0 (level :: rest)
      (Model.inputClaim level (histClaims choice dp.1))) g
    ⟨dp.1.2.2.2.2, [], none⟩ [] [(dp.2, choice.shape.lanes)]
  pure (dp.1, t.2.1)

/-- **`histRun` with the run of the opening driven by the history `g`.** -/
def histDrivenRun (adversary : ZeroKnowledgeAdversary) (i : ℕ)
    (choice : CompletenessChoice) (state : adversary.State) (level : Level)
    (rest : List Level) (x : LaneRandomness K × List SwitchRandomness) (g : List Ev) :
    ZkComp (HistData choice.shape × List Ev) :=
  histPre adversary choice state level x >>= histDriven i choice level rest x g

/-- **The history `g` is a prefix of the honest opening** of the coins `x` at the data `d`. -/
def HistPrefix (choice : CompletenessChoice)
    (x : LaneRandomness K × List SwitchRandomness) (d : HistData choice.shape) (g : List Ev) :
    Prop :=
  g <+: (openRun (onTape (historyTape g)) choice.shape (histClaims choice d) choice.words
    x.1 x.2).1

/-- The tree of `histPre` is tree `0` of the coins. -/
theorem histPre_tree {adversary : ZeroKnowledgeAdversary} {choice : CompletenessChoice}
    {state : adversary.State} {level : Level} {x : LaneRandomness K × List SwitchRandomness}
    {s : Table KeccakState × ZkLog}
    {y : (HistData choice.shape × (Tree × List (List (KeccakState × KeccakState)))) ×
      Table KeccakState × ZkLog}
    (hy : y ∈ support ((simulateQ logImpl (histPre adversary choice state level x)).run s)) :
    y.1.2.1.height = level.logDomain ∧
      y.1.2.1.word = level0Word choice.shape level choice.words x.1 := by
  unfold histPre at hy
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_map, StateT.run_map, support_bind,
    support_map, Set.mem_iUnion, Set.mem_image] at hy
  obtain ⟨q, hq, w, -, rfl⟩ := hy
  exact reservedTree_height_word _ _ _ hq

/-- The data of `histReal` is that of its input. -/
theorem histReal_fst {i : ℕ} {choice : CompletenessChoice} {level : Level}
    {rest : List Level} {x : LaneRandomness K × List SwitchRandomness}
    {dp : HistData choice.shape × (Tree × List (List (KeccakState × KeccakState)))}
    {s : Table KeccakState × ZkLog}
    {z : (HistData choice.shape × List Ev) × Table KeccakState × ZkLog}
    (hz : z ∈ support ((simulateQ logImpl (histReal i choice level rest x dp)).run s)) :
    z.1.1 = dp.1 := by
  unfold histReal at hz
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨_, _, rfl⟩ := hz
  rfl

/-- The data of `histDriven` is that of its input. -/
private theorem histDriven_fst {i : ℕ} {choice : CompletenessChoice}
    {level : Level} {rest : List Level} {x : LaneRandomness K × List SwitchRandomness}
    {g : List Ev} {dp : HistData choice.shape × (Tree × List (List (KeccakState × KeccakState)))}
    {s : Table KeccakState × ZkLog}
    {z : (HistData choice.shape × List Ev) × Table KeccakState × ZkLog}
    (hz : z ∈ support ((simulateQ logImpl (histDriven i choice level rest x g dp)).run s)) :
    z.1.1 = dp.1 := by
  unfold histDriven at hz
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨_, _, rfl⟩ := hz
  rfl

open Classical in
/-- **The factorization of `histRun` by its history** (`HistoryFactorization`): the probability of
the data `d` and the history `g` is that of the driven run times the indicator that `g` is a
prefix of the honest opening. -/
theorem prEvent_histRun_eq (adversary : ZeroKnowledgeAdversary) (i : ℕ)
    (choice : CompletenessChoice) (state : adversary.State) (hv : choice.Valid)
    {level next : Level} {more : List Level}
    (hl : Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more)
    (hH : HistoryFactorization) {x : LaneRandomness K × List SwitchRandomness}
    (hx : x ∈ support (honestCoins choice.shape)) (d : HistData choice.shape) (g : List Ev)
    (s : Table KeccakState × ZkLog) :
    Pr{let z ← (simulateQ logImpl (histRun adversary i choice state level (next :: more)
        x)).run s}[z.1 = (d, g)] =
      Pr{let z ← (simulateQ logImpl (histDrivenRun adversary i choice state level (next :: more)
        x g)).run s}[z.1 = (d, g)] * if HistPrefix choice x d g then 1 else 0 := by
  unfold histRun histDrivenRun
  simp only [simulateQ_bind, StateT.run_bind, prEvent_bind_eq_tsum, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y ↦ ?_
  by_cases hy : y ∈ support ((simulateQ logImpl (histPre adversary choice state level x)).run s)
  swap
  · simp [prEvent_eq_zero_of_not_mem_support _ hy]
  rw [mul_assoc]
  congr 1
  obtain ⟨hh, hw⟩ := histPre_tree hy
  obtain ⟨⟨d', p⟩, s'⟩ := y
  dsimp only at hh hw ⊢
  by_cases hd : d' = d
  swap
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h ↦ hd ((histReal_fst hz).symm.trans
      (congrArg Prod.fst h)), prEvent_eq_zero_of_forall_mem_support _ _
      fun z hz h ↦ hd ((histDriven_fst hz).symm.trans (congrArg Prod.fst h)), zero_mul]
  subst hd
  simp only [histReal, histDriven, HistPrefix, openRun, hl]
  simp only [bind_pure_comp, simulateQ_map, StateT.run_map, prEvent_map, Prod.mk.injEq, true_and]
  rw [prEvent_eq_tsum_ite, prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun w ↦ ?_
  by_cases hwg : w.1.2.1 = g
  swap
  · simp only [hwg, ↓reduceIte, zero_mul]
  simp only [hwg, ↓reduceIte]
  have hfit := honestCoins_fit hv hl hx
  have key := hH i none (badBetas (level :: next :: more)) (2 ^ 25)
    (Model.whirLevels 0 (level :: next :: more)
      (Model.inputClaim level (histClaims choice d')))
    (Model.Prover.proveWhir (level :: next :: more)
      (Model.Prover.levelLanes level choice.words.toArray x.1) (histClaims choice d') x.2)
    [level0Commit choice.shape level
      (Model.Prover.levelLanes level choice.words.toArray x.1)]
    ⟨d'.2.2.2.2, [], none⟩ [] [(p, choice.shape.lanes)] []
    (openWords choice.shape level (next :: more) choice.words (histClaims choice d')
      (historyTape g) x) s' w ?_ (.cons ⟨hh, hw⟩ .nil) ?_
  · simp only [List.nil_append, hwg] at key
    rw [key]
  · rw [List.nil_append, hwg]
    exact meets_open (historyTape g) hv hl _ choice.words x.1 x.2 hfit.1 hfit.2
  · intro m g' Wd hm
    rw [List.nil_append, hwg] at hm
    simp only [openWords, List.length_singleton, Nat.add_eq_zero_iff, one_ne_zero, false_and,
      ↓reduceIte, Nat.add_sub_cancel_left, hm, Option.map_some, Option.getD_some]

/-- Two continuations after one computation with one probability of an event. -/
theorem prEvent_run_bind_congr {α γ : Type} (m : ZkComp γ) {f f' : γ → ZkComp α}
    (P : α × Table KeccakState × ZkLog → Prop)
    (h : ∀ a s', Pr{let z ← (simulateQ logImpl (f a)).run s'}[P z] =
      Pr{let z ← (simulateQ logImpl (f' a)).run s'}[P z]) (s : Table KeccakState × ZkLog) :
    Pr{let z ← (simulateQ logImpl (m >>= f)).run s}[P z] =
      Pr{let z ← (simulateQ logImpl (m >>= f')).run s}[P z] := by
  simp only [simulateQ_bind, StateT.run_bind, prEvent_bind_eq_tsum]
  exact tsum_congr fun a ↦ by rw [h a.1 a.2]

/-- `histData` makes coins and calls only. -/
theorem callsOnly_histData (adversary : ZeroKnowledgeAdversary)
    (choice : CompletenessChoice) (state : adversary.State) (root : Digest256) :
    CallsOnly (histData adversary choice state root) :=
  (CallsOnly.oodPointsWith_zkCall _ _).bind fun _ ↦ (CallsOnly.toZkComp _).bind fun _ ↦
    (CallsOnly.oodPointsWith_zkCall _ _).bind fun _ ↦
      (CallsOnly.claimSeedWith_zkCall _ _ _).bind fun _ ↦ CallsOnly.pure _

/-- **`histPre` of two coins**: one data, and trees of the two leaves of level `0`. -/
theorem pubSim_histPre (adversary : ZeroKnowledgeAdversary) (choice : CompletenessChoice)
    (state : adversary.State) (level : Level) (x₁ x₂ : LaneRandomness K × List SwitchRandomness)
    (I : List (KeccakState × KeccakState)) :
    PubSim (fun I' a b ↦ a.1 = b.1 ∧ TreeRel level.logDomain
        (level0Word choice.shape level choice.words x₁.1)
        (level0Word choice.shape level choice.words x₂.1) I' a.2 b.2) I
      (histPre adversary choice state level x₁) (histPre adversary choice state level x₂) := by
  unfold histPre
  refine (pubSim_reservedTree _ (fun v ↦ by rw [length_level0Word, length_level0Word]) I).bind
    fun I' p₁ p₂ hT ↦ ?_
  have hroot : p₁.1.root = p₂.1.root := by simp only [Tree.root, hT.1, hT.2.1, hT.2.2.1]
  rw [hroot, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact (callsOnly_histData adversary choice state _ I').bind fun I'' a b ⟨hI, hab⟩ ↦ by
    subst hI hab
    exact .pure ⟨rfl, hT⟩

/-- **The words of a causal run have the rows of the prover's program**: commitment `j` of a
prover's program whose commitments have rows of the lengths `rows` has rows of length `rows[j]`. -/
theorem length_causalCommits {α β : Type} (chal : List Ev → E) :
    ∀ (S : Script α) (P : PcsProgram β) (cs : Whir.Complete.Commits) (h : List Ev)
      (rows : List ℕ),
    CommitRows rows S → ∀ j e, (causalCommits chal S P cs h)[j]? = some e →
      ∀ v, (e.2 v).length = rows.getD j 0
  | .ret _, P, _, _, _, _, j, e, he => by cases P <;> simp [causalCommits] at he
  | .send x k, P, cs, h, rows, hR, j, e, he => by
    cases P <;> simp only [causalCommits, List.getElem?_nil, reduceCtorEq] at he
    exact length_causalCommits chal k _ cs _ rows hR j e he
  | .sample k, P, cs, h, rows, hR, j, e, he => by
    cases P <;> simp only [causalCommits, List.getElem?_nil, reduceCtorEq] at he
    exact length_causalCommits chal _ _ cs _ rows (hR _) j e he
  | .grind k, P, cs, h, rows, hR, j, e, he => by
    cases P <;> simp only [causalCommits, List.getElem?_nil, reduceCtorEq] at he
    exact length_causalCommits chal k _ cs h rows hR j e he
  | .commit W k, P, cs, h, rows, hR, j, e, he => by
    cases P <;> simp only [causalCommits, List.getElem?_nil, reduceCtorEq] at he
    rcases rows with _ | ⟨w, rows⟩
    · exact hR.elim
    · rcases j with _ | j
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at he
        subst he
        exact hR.1
      · simp only [List.getElem?_cons_succ] at he
        exact length_causalCommits chal k _ _ h rows hR.2 j e he
  | .query k, P, cs, h, rows, hR, j, e, he => by
    cases P <;> simp only [causalCommits, List.getElem?_nil, reduceCtorEq] at he
    split at he
    · exact length_causalCommits chal _ _ cs _ rows (hR _) j e he
    · simp at he

/-- **The words of the honest opening of honest coins** have the rows of their levels. -/
theorem length_openWords {shape : Shape} {level : Level} {rest : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: rest) (words : Vector K (2 ^ shape.n))
    (claims : List (List E × E)) (τ : ℕ → E) {x : LaneRandomness K × List SwitchRandomness}
    (hx : x ∈ support (honestCoins shape)) (m v : ℕ) :
    (openWords shape level rest words claims τ x m v).length =
      if m = 0 then 2 ^ level.fold else ((levelShapes rest).map Prod.snd).getD (m - 1) 0 := by
  have hc := coinsShaped_of_mem_support hx
  rw [hl] at hc
  unfold openWords
  split_ifs with hm
  · exact length_level0Word _ _ _ _ _
  · rcases he : (causalCommits (onTape τ) (Model.Prover.proveWhir (level :: rest)
      (Model.Prover.levelLanes level words.toArray x.1) claims x.2)
      (Model.whirLevels 0 (level :: rest) (Model.inputClaim level claims))
      [level0Commit shape level (Model.Prover.levelLanes level words.toArray x.1)]
      [])[m - 1]? with _ | e
    · simp
    · simp only [Option.map_some, Option.getD_some]
      exact length_causalCommits _ _ _ _ _ _ (commitRows_proveWhir _ _ _ _ _ hc) _ _ he v

/-- **The driven runs of two honest coins** have one probability of the data `d` and the history
`g`, if the words of their causal runs agree at the positions that the run on `g` installs. -/
theorem prEvent_histDrivenRun_congr (adversary : ZeroKnowledgeAdversary) (i : ℕ)
    (choice : CompletenessChoice) (state : adversary.State) {level next : Level}
    {more : List Level}
    (hl : Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more)
    (hD : DrivenPublicLaw) {x₁ x₂ : LaneRandomness K × List SwitchRandomness}
    (hx₁ : x₁ ∈ support (honestCoins choice.shape))
    (hx₂ : x₂ ∈ support (honestCoins choice.shape)) (d : HistData choice.shape) (g : List Ev)
    (hagree : ∀ p ∈ openedAlong (badBetas (level :: next :: more)) i none
        (Model.whirLevels 0 (level :: next :: more)
          (Model.inputClaim level (histClaims choice d))) g [] [level.logDomain], ∀ q ∈ p.2,
      openWords choice.shape level (next :: more) choice.words (histClaims choice d)
          (historyTape g) x₁ p.1 q =
        openWords choice.shape level (next :: more) choice.words (histClaims choice d)
          (historyTape g) x₂ p.1 q)
    (s : Table KeccakState × ZkLog) (hinj : EdgesInj s.1.live) :
    Pr{let z ← (simulateQ logImpl (histDrivenRun adversary i choice state level (next :: more) x₁
        g)).run s}[z.1 = (d, g)] =
      Pr{let z ← (simulateQ logImpl (histDrivenRun adversary i choice state level (next :: more)
        x₂ g)).run s}[z.1 = (d, g)] := by
  have key := PubSim.evalDistEq_bind (pubSim_histPre adversary choice state level x₁ x₂ [])
    (f₁ := histDriven i choice level (next :: more) x₁ g)
    (f₂ := histDriven i choice level (next :: more) x₂ g) (fun z ↦ z.1 = (d, g))
    (fun z ↦ z.1 = (d, g)) ?_ (t₁ := s.1) (t₂ := s.1) (L₁ := s.2) (L₂ := s.2)
    ⟨fun _ ↦ Iff.rfl, hinj, by simp⟩ rfl
  · unfold histDrivenRun
    have h := key.prEvent_eq id
    simp only [prEvent_map, id] at h
    exact h
  intro I a b ⟨hab, hT⟩ t₁ t₂ L₁ L₂ ht hL
  obtain ⟨d', p₁⟩ := a
  obtain ⟨d'', p₂⟩ := b
  dsimp only at hab hT
  subst hab
  by_cases hd : d' = d
  swap
  · refine (map_evalDistEq_pure_of_support (b := False) fun z hz ↦ ?_).trans
      (map_evalDistEq_pure_of_support fun z hz ↦ ?_).symm
    · exact propext (iff_false_intro fun h ↦ hd ((histDriven_fst hz).symm.trans
        (congrArg Prod.fst h)))
    · exact propext (iff_false_intro fun h ↦ hd ((histDriven_fst hz).symm.trans
        (congrArg Prod.fst h)))
  subst hd
  simp only [histDriven]
  simp only [bind_pure_comp, simulateQ_map, StateT.run_map, Functor.map_map]
  have h := hD i none (badBetas (level :: next :: more)) (2 ^ 25)
    (Model.whirLevels 0 (level :: next :: more)
      (Model.inputClaim level (histClaims choice d'))) g
    ⟨d'.2.2.2.2, [], none⟩ [] [(p₁, choice.shape.lanes)] [(p₂, choice.shape.lanes)]
    (openWords choice.shape level (next :: more) choice.words (histClaims choice d')
      (historyTape g) x₁)
    (openWords choice.shape level (next :: more) choice.words (histClaims choice d')
      (historyTape g) x₂) I t₁ t₂ L₁ L₂
    (fun m v ↦ by rw [length_openWords hl _ _ _ hx₁, length_openWords hl _ _ _ hx₂])
    rfl ?_ ?_ ht hL
  · simpa only [Functor.map_map] using h.map fun q ↦ (d', q.1.1) = (d', g)
  · intro m c₁ c₂ h₁ h₂
    rcases m with _ | m
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at h₁ h₂
      subst h₁ h₂
      refine ⟨rfl, ?_⟩
      rw [hT.1]
      exact hT
    · simp at h₁
  · simp only [List.map_cons, List.map_nil, hT.1]
    exact hagree

/-- **The words of two honest coins agree at the installed positions** (`OpenedWordsAgree`), if
`histRun` of the first gives the data `d` and the history `g`, and `g` is a prefix of the honest
openings of both. -/
theorem openWords_agree (adversary : ZeroKnowledgeAdversary) (i : ℕ)
    (choice : CompletenessChoice) (state : adversary.State) {level next : Level}
    {more : List Level}
    (hl : Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more)
    (hA : OpenedWordsAgree) {x₁ x₂ : LaneRandomness K × List SwitchRandomness}
    (d : HistData choice.shape) (g : List Ev)
    (s : Table KeccakState × ZkLog)
    (hreal : ∃ z ∈ support ((simulateQ logImpl (histRun adversary i choice state level
      (next :: more) x₁)).run s), z.1 = (d, g))
    (hpre₁ : HistPrefix choice x₁ d g) (hpre₂ : HistPrefix choice x₂ d g) :
    ∀ p ∈ openedAlong (badBetas (level :: next :: more)) i none
        (Model.whirLevels 0 (level :: next :: more)
          (Model.inputClaim level (histClaims choice d))) g [] [level.logDomain], ∀ q ∈ p.2,
      openWords choice.shape level (next :: more) choice.words (histClaims choice d)
          (historyTape g) x₁ p.1 q =
        openWords choice.shape level (next :: more) choice.words (histClaims choice d)
          (historyTape g) x₂ p.1 q := by
  intro p hp q hq
  obtain ⟨z, hz, hzd⟩ := hreal
  unfold histRun at hz
  simp only [simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion] at hz
  obtain ⟨y, hy, hz⟩ := hz
  obtain ⟨hh, -⟩ := histPre_tree hy
  have hyd : y.1.1 = d := (histReal_fst hz).symm.trans (congrArg Prod.fst hzd)
  unfold histReal at hz
  rw [hyd] at hz
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨w, hw', rfl⟩ := hz
  have hwg : w.1.2.1 = g := congrArg Prod.snd hzd
  subst hwg
  exact hA choice.shape level next more hl choice.words (histClaims choice d) x₁ x₂ i
    (2 ^ 25) ⟨d.2.2.2.2, [], none⟩ y.1.2.1 y.1.2.2 y.2 hh w hw'
    (by simpa [HistPrefix] using ⟨hpre₁, hpre₂⟩) p hp q hq

open Classical in
/-- **The driven runs of two honest coins** have one probability of the data `d` and the history
`g`, if the real run of the first gives them and `g` is a prefix of the honest opening of the
second. -/
theorem prEvent_histDrivenRun_eq_of_ne (adversary : ZeroKnowledgeAdversary) (i : ℕ)
    (choice : CompletenessChoice) (state : adversary.State) (hv : choice.Valid)
    {level next : Level} {more : List Level}
    (hl : Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more)
    (hH : HistoryFactorization) (hD : DrivenPublicLaw) (hA : OpenedWordsAgree)
    {x₁ x₂ : LaneRandomness K × List SwitchRandomness}
    (hx₁ : x₁ ∈ support (honestCoins choice.shape))
    (hx₂ : x₂ ∈ support (honestCoins choice.shape)) (d : HistData choice.shape) (g : List Ev)
    (s : Table KeccakState × ZkLog) (hinj : EdgesInj s.1.live)
    (hreal : Pr{let z ← (simulateQ logImpl (histRun adversary i choice state level
                  (next :: more) x₁)).run s}[z.1 = (d, g)] ≠ 0)
    (hpre₂ : HistPrefix choice x₂ d g) :
    Pr{let z ← (simulateQ logImpl (histDrivenRun adversary i choice state level (next :: more)
        x₂ g)).run s}[z.1 = (d, g)] =
      Pr{let z ← (simulateQ logImpl (histDrivenRun adversary i choice state level (next :: more)
        x₁ g)).run s}[z.1 = (d, g)] := by
  have hpre₁ : HistPrefix choice x₁ d g := by
    by_contra hn
    rw [prEvent_histRun_eq adversary i choice state hv hl hH hx₁ d g s, ite_eq_right hn,
      mul_zero] at hreal
    exact hreal rfl
  obtain ⟨z, hz, hzd⟩ : ∃ z ∈ support ((simulateQ logImpl (histRun adversary i choice state level
      (next :: more) x₁)).run s), z.1 = (d, g) := by
    by_contra! hn
    exact hreal (prEvent_eq_zero_of_forall_mem_support _ _ hn)
  exact (prEvent_histDrivenRun_congr adversary i choice state hl hD hx₁ hx₂ d g
    (openWords_agree adversary i choice state hl hA d g s ⟨z, hz, hzd⟩ hpre₁ hpre₂) s
    hinj).symm

/-- **A history of `histRun` on honest coins** holds at most `i` query events (`QueriesByTree`). -/
theorem queryCount_le_of_histRun (adversary : ZeroKnowledgeAdversary) (i : ℕ)
    (choice : CompletenessChoice) (state : adversary.State) (hv : choice.Valid)
    {level next : Level} {more : List Level}
    (hl : Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more)
    (hQ : QueriesByTree) (c : LaneRandomness K × List SwitchRandomness)
    (d : HistData choice.shape) (g : List Ev)
    (s : Table KeccakState × ZkLog)
    (h : Pr{let z ← (simulateQ logImpl (histRun adversary i choice state level (next :: more)
      c)).run s}[z.1 = (d, g)] ≠ 0) : queryCount g ≤ i := by
  obtain ⟨z, hz, hzd⟩ : ∃ z ∈ support ((simulateQ logImpl (histRun adversary i choice state level
      (next :: more) c)).run s), z.1 = (d, g) := by
    by_contra! hn
    exact h (prEvent_eq_zero_of_forall_mem_support _ _ hn)
  have hg : z.1.2 = g := congrArg Prod.snd hzd
  rw [← hg]
  unfold histRun at hz
  simp only [simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion] at hz
  obtain ⟨y, -, hz⟩ := hz
  unfold histReal at hz
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact hQ choice.shape hv level next more hl choice.words _ c i none (2 ^ 25) _ _ _ _ w hw
    (.inr rfl)

/-- **The probability of the data `d` and the history `g`** in `histRun` on the coins `x`. -/
noncomputable def histProb (adversary : ZeroKnowledgeAdversary) (i : ℕ)
    (choice : CompletenessChoice) (state : adversary.State) (level : Level) (rest : List Level)
    (s : Table KeccakState × ZkLog) (d : HistData choice.shape) (g : List Ev)
    (x : LaneRandomness K × List SwitchRandomness) : ℝ≥0∞ :=
  Pr{let z ← (simulateQ logImpl (histRun adversary i choice state level rest x)).run s}[
    z.1 = (d, g)]

open Classical in
/-- **The history lemma at one data and one history**: the honest coins with the event `F` of the
history and the coins, against those without it, at most `ε`. -/
theorem tsum_histRun_le (adversary : ZeroKnowledgeAdversary) (i : ℕ)
    (choice : CompletenessChoice) (state : adversary.State) (hv : choice.Valid)
    {level next : Level} {more : List Level}
    (hl : Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more)
    (hH : HistoryFactorization) (hQ : QueriesByTree) (hD : DrivenPublicLaw)
    (hA : OpenedWordsAgree) (F : List Ev → LaneRandomness K × List SwitchRandomness → Prop)
    (ε : ℝ≥0∞)
    (hF : ∀ (claims : List (List E × E)) (g : List Ev), queryCount g ≤ i →
      Pr{let c ← honestCoins choice.shape}[g <+: (openRun (onTape (historyTape g))
          choice.shape claims choice.words c.1 c.2).1 ∧ F g c] ≤
        Pr{let c ← honestCoins choice.shape}[g <+: (openRun (onTape (historyTape g))
          choice.shape claims choice.words c.1 c.2).1] * ε)
    (s : Table KeccakState × ZkLog) (hinj : EdgesInj s.1.live) (d : HistData choice.shape)
    (g : List Ev) :
    ∑' c, Pr{let y ← honestCoins choice.shape}[y = c] *
        Pr{let z ← (simulateQ logImpl (histRun adversary i choice state level (next :: more)
          c)).run s}[z.1 = (d, g) ∧ F g c] ≤
      ε * ∑' c, Pr{let y ← honestCoins choice.shape}[y = c] *
        Pr{let z ← (simulateQ logImpl (histRun adversary i choice state level (next :: more)
          c)).run s}[z.1 = (d, g)] := by
  have hRF : ∀ c, Pr{let z ← (simulateQ logImpl (histRun adversary i choice state level
      (next :: more) c)).run s}[z.1 = (d, g) ∧ F g c] =
        if F g c then histProb adversary i choice state level (next :: more) s d g c else 0 := by
    intro c
    by_cases hFc : F g c
    · simp only [hFc, and_true, ↓reduceIte]
      rfl
    · simp only [hFc, and_false, ↓reduceIte]
      exact prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h ↦ h
  rw [tsum_congr fun c ↦ congrArg _ (hRF c)]
  change _ ≤ ε * ∑' c, Pr{let y ← honestCoins choice.shape}[y = c] *
    histProb adversary i choice state level (next :: more) s d g c
  by_cases hex : ∃ x₁ ∈ support (honestCoins choice.shape),
      histProb adversary i choice state level (next :: more) s d g x₁ ≠ 0
  swap
  · push Not at hex
    refine le_of_eq_of_le (tsum_eq_zero_iff.mpr fun x ↦ ?_) zero_le
    by_cases hx : x ∈ support (honestCoins choice.shape)
    · rw [hex x hx]
      simp
    · rw [prEvent_eq_zero_of_not_mem_support _ hx, zero_mul]
  obtain ⟨x₁, hx₁, hR1⟩ := hex
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Pr{let z ← (simulateQ logImpl (histDrivenRun adversary i choice state level
      (next :: more) x₁ g)).run s}[z.1 = (d, g)] = Ψ := ⟨_, rfl⟩
  have hRx : ∀ x ∈ support (honestCoins choice.shape),
      histProb adversary i choice state level (next :: more) s d g x =
        Ψ * if HistPrefix choice x d g then 1 else 0 := by
    intro x hx
    unfold histProb
    rw [prEvent_histRun_eq adversary i choice state hv hl hH hx d g s]
    by_cases hp : HistPrefix choice x d g
    · simp only [hp, ↓reduceIte, mul_one, ← hΨ]
      exact prEvent_histDrivenRun_eq_of_ne adversary i choice state hv hl hH hD hA hx₁ hx d g s
        hinj hR1 hp
    · simp only [hp, ↓reduceIte, mul_zero]
  have hsum : ∀ Q : LaneRandomness K × List SwitchRandomness → Prop,
      ∑' x, Pr{let v ← honestCoins choice.shape}[v = x] *
        (if Q x then histProb adversary i choice state level (next :: more) s d g x else 0) =
      Ψ * Pr{let x ← honestCoins choice.shape}[HistPrefix choice x d g ∧ Q x] := by
    intro Q
    rw [prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ support (honestCoins choice.shape)
    · rw [hRx x hx]
      by_cases hp : HistPrefix choice x d g <;>
        by_cases hq : Q x <;> simp [hp, hq, mul_comm]
    · simp [prEvent_eq_zero_of_not_mem_support _ hx]
  have e2 := hsum fun _ ↦ True
  simp only [↓reduceIte, and_true] at e2
  rw [hsum fun x ↦ F g x, e2]
  have halg : Pr{let x ← honestCoins choice.shape}[HistPrefix choice x d g ∧ F g x] ≤
      Pr{let x ← honestCoins choice.shape}[HistPrefix choice x d g] * ε :=
    hF (histClaims choice d) g
      (queryCount_le_of_histRun adversary i choice state hv hl hQ x₁ d g s hR1)
  calc _ ≤ Ψ * (Pr{let x ← honestCoins choice.shape}[HistPrefix choice x d g] * ε) := by
        gcongr
    _ = _ := by ring

/-- **The history lemma**: on the honest coins, the cut game with a cut before all installations
of commitment `i` gives an event `F` of its history and the coins with at most `ε`, if the
algebra bounds `F` at each history with at most `i` query events by `ε` times the
probability of the prefix, for all claims. -/
theorem prEvent_cutTailOn_history_le (adversary : ZeroKnowledgeAdversary) (i : ℕ)
    (choice : CompletenessChoice) (state : adversary.State) (hv : choice.Valid)
    {level next : Level} {more : List Level}
    (hl : Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more)
    (hH : HistoryFactorization) (hQ : QueriesByTree) (hD : DrivenPublicLaw)
    (hA : OpenedWordsAgree) (F : List Ev → LaneRandomness K × List SwitchRandomness → Prop)
    (ε : ℝ≥0∞)
    (hF : ∀ (claims : List (List E × E)) (g : List Ev), queryCount g ≤ i →
      Pr{let c ← honestCoins choice.shape}[g <+: (openRun (onTape (historyTape g))
          choice.shape claims choice.words c.1 c.2).1 ∧ F g c] ≤
        Pr{let c ← honestCoins choice.shape}[g <+: (openRun (onTape (historyTape g))
          choice.shape claims choice.words c.1 c.2).1] * ε)
    (s : Table KeccakState × ZkLog) (hinj : EdgesInj s.1.live) :
    ∑' c, Pr{let y ← honestCoins choice.shape}[y = c] *
        Pr{let z ← (simulateQ logImpl (cutTailOn adversary i none choice state c)).run s}[
          F z.1.2.1 c] ≤ ε := by
  have hfib : ∀ c : LaneRandomness K × List SwitchRandomness,
      Pr{let z ← (simulateQ logImpl (cutTailOn adversary i none choice state c)).run s}[
        F z.1.2.1 c] = ∑' q : HistData choice.shape × List Ev,
        Pr{let z ← (simulateQ logImpl (histRun adversary i choice state level (next :: more)
          c)).run s}[z.1 = (q.1, q.2) ∧ F q.2 c] := by
    intro c
    have h := (hist_cutTailOn_evalDistEq adversary i choice state hv hl c s).prEvent_eq (F · c)
    rw [prEvent_map, prEvent_map] at h
    rw [h, prEvent_eq_tsum_fiber _ (·.1)]
    refine tsum_congr fun q ↦ prEvent_congr_of_support _ _ _ fun z _ ↦ ?_
    exact ⟨fun ⟨hq, hF⟩ ↦ ⟨hq, hq ▸ hF⟩, fun ⟨hq, hF⟩ ↦ ⟨hq, hq ▸ hF⟩⟩
  have hone : ∀ c : LaneRandomness K × List SwitchRandomness,
      ∑' q : HistData choice.shape × List Ev,
        Pr{let z ← (simulateQ logImpl (histRun adversary i choice state level (next :: more)
          c)).run s}[z.1 = (q.1, q.2)] = 1 := by
    intro c
    have h := prEvent_eq_tsum_fiber ((simulateQ logImpl (histRun adversary i choice state level
      (next :: more) c)).run s) (·.1) fun _ ↦ True
    simp only [and_true, prEvent_true_eq_one] at h
    exact h.symm
  have hsum : ∑' c, Pr{let y ← honestCoins choice.shape}[y = c] = 1 := by
    have h := prEvent_eq_tsum_fiber (honestCoins choice.shape) id fun _ ↦ True
    simp only [and_true, prEvent_true_eq_one, id] at h
    exact h.symm
  simp_rw [hfib, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  calc _ ≤ ∑' q : HistData choice.shape × List Ev,
        ε * ∑' c, Pr{let y ← honestCoins choice.shape}[y = c] *
          Pr{let z ← (simulateQ logImpl (histRun adversary i choice state level (next :: more)
            c)).run s}[z.1 = (q.1, q.2)] :=
        tsum_le_tsum fun q ↦ tsum_histRun_le adversary i choice state hv hl hH hQ hD hA F ε hF s
          hinj q.1 q.2
    _ = ε := by
        rw [ENNReal.tsum_mul_left, tsum_comm]
        simp_rw [ENNReal.tsum_mul_left, hone, mul_one, hsum, mul_one]

/-! ## The pair estimate -/

/-- **The adversary and the coins keep the live edges injective.** -/
theorem edgesInj_of_mem_support_toZkComp {α : Type} (c : Rpm.Comp α) :
    ∀ (t : Table KeccakState) (L : ZkLog), EdgesInj t.live →
      ∀ z ∈ support ((simulateQ logImpl (toZkComp c)).run (t, L)), EdgesInj z.2.1.live := by
  induction c with
  | pure a =>
    intro t L ht z hz
    simp only [toZkComp, Rpm.Free.interp_pure, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    rw [hz]
    exact ht
  | query q k ih =>
    intro t L ht z hz
    simp only [toZkComp, Rpm.Free.interp_query] at hz ih
    rcases q with n | x | y <;> simp only [zkOfQuery] at hz <;>
      rw [run_zkAsk_bind] at hz <;>
      simp only [support_bind, Set.mem_iUnion] at hz <;> obtain ⟨a, ha, hz⟩ := hz <;>
      refine ih a.1 a.2 _ ?_ z hz
    · simp only [RpmVcv.idealImpl, liftM, monadLift, MonadLift.monadLift, StateT.run_lift,
        support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at ha
      obtain ⟨_, _, rfl⟩ := ha
      exact ht
    · simp only [RpmVcv.idealImpl, StateT.run_mk] at ha
      rcases hl : forwardLookup t.live x with _ | y
      · rw [hl] at ha
        simp only [support_map, Set.mem_image] at ha
        obtain ⟨y, hy, rfl⟩ := ha
        have hx : x ∉ t.live.map Prod.fst := fun hx ↦ fwdLookup_eq_none_iff.mp hl hx
        exact (TabRel.cons_live (I := []) ⟨fun _ ↦ Iff.rfl, ht, by simp⟩ hx
          (not_mem_of_mem_support_uniformAvoiding
            (freeCount_pos.mpr (ht.exists_not_mem_snd hx)) hy)).inj
      · rw [hl] at ha
        simp only [support_pure, Set.mem_singleton_iff] at ha
        rw [ha]
        exact ht
    · simp only [RpmVcv.idealImpl, StateT.run_mk] at ha
      rcases hl : inverseLookup t.live y with _ | x
      · rw [hl] at ha
        simp only [support_map, Set.mem_image] at ha
        obtain ⟨x, hx, rfl⟩ := ha
        have hy : y ∉ t.live.map Prod.snd := fun hy ↦ invLookup_eq_none_iff.mp hl hy
        exact (TabRel.cons_live (I := []) ⟨fun _ ↦ Iff.rfl, ht, by simp⟩
          (not_mem_of_mem_support_uniformAvoiding
            (freeCount_pos.mpr (ht.exists_not_mem_fst hy)) hx) hy).inj
      · rw [hl] at ha
        simp only [support_pure, Set.mem_singleton_iff] at ha
        rw [ha]
        exact ht

/-- The first block of a leaf is the same in the log without coins. -/
theorem firstBlock_birthLog (shape : Shape) (log : ZkLog) (i v : ℕ) :
    firstBlock shape (birthLog log) i v = firstBlock shape log i v := by
  simp only [firstBlock, blockInput, treeCalls_birthLog]

/-- **The pair estimate from the bridge statements.** Tree `0` is `pairEstimate_zero`. At a later
tree, the game is cut before the installations of the tree, the first blocks are those of the words
(`FirstBlockOfWords`), a stopped cut holds the tree (`CutHoldsTree`), and the history lemma with
`PairAlgebraAllTapes` bounds the event. -/
theorem pairEstimate_of_bridge (adversary : ZeroKnowledgeAdversary)
    (i : ℕ)
    (hH : HistoryFactorization) (hQ : QueriesByTree) (hD : DrivenPublicLaw)
    (hA : OpenedWordsAgree) (hB : FirstBlockOfWords) (hC : CutHoldsTree)
    (hP : PairAlgebraAllTapes i) :
    PairEstimate adversary i := by
  rcases Nat.eq_zero_or_pos i with rfl | -
  · exact pairEstimate_zero adversary
  intro shape v w hvw
  unfold loggedZkRun loggedIdealRun
  rw [prEvent_map, prEvent_map, sizedZkGame, simulateQ_bind, StateT.run_bind]
  refine le_trans (prEvent_bind_le_prEvent_mul_of_forall_le_of_support
    ((simulateQ logImpl (toZkComp adversary.chooseWords)).run ([], [])) _
    (fun p ↦ p.1.1.1.shape = shape) _ (ε := ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹) ?_ ?_) ?_
  rotate_left 2
  · refine mul_le_mul_left (prEvent_le_prEvent_bind_of_support _ _ _ _ ?_) _
    intro p hp he
    obtain ⟨⟨⟨choice, hvalid⟩, state⟩, s⟩ := p
    exact prEvent_eq_one_of_forall_mem_support _ _ fun z hz ↦
      (shape_of_mem_support adversary choice state hz).trans he
  all_goals intro p hp he
  all_goals obtain ⟨⟨⟨choice, hvalid⟩, state⟩, s⟩ := p
  all_goals dsimp only at he ⊢
  swap
  · exact prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hE ↦
      he ((shape_of_mem_support adversary choice state hz).symm.trans hE.1)
  subst he
  have hlog1 : treeCalls s.2 = [] := treeCalls_of_mem_support hp
  have hinj : EdgesInj s.1.live :=
    edgesInj_of_mem_support_toZkComp _ [] [] (fun e he ↦ by simp [Table.live] at he) _ hp
  obtain ⟨level, next, more, hl⟩ := exists_zkLevels_cons hvalid
  refine (CutSim.prEvent_le (cutSim_sizedTailCut adversary i none choice state)
    (E₂ := fun z ↦ z.1.1.2 = choice.shape ∧ (((firstBlock choice.shape z.2.2 i v).isSome ∧
      firstBlock choice.shape z.2.2 i v = firstBlock choice.shape z.2.2 i w) ∨
      (z.1.2.2 = true ∧ (treeCalls z.2.2).length < treeCallIndex choice.shape (i + 1) 0 0)))
    (fun z₁ z₂ hrel hE ↦ pairEvent_of_cutRel hrel hE) s).trans ?_
  have hview :
      Pr{let z ← (simulateQ logImpl (sizedTailCut adversary i none choice state)).run s}[
        z.1.1.2 = choice.shape ∧ (((firstBlock choice.shape z.2.2 i v).isSome ∧
        firstBlock choice.shape z.2.2 i v = firstBlock choice.shape z.2.2 i w) ∨
        (z.1.2.2 = true ∧ (treeCalls z.2.2).length < treeCallIndex choice.shape (i + 1) 0 0))] =
      Pr{let z ← logView <$> (simulateQ logImpl (sizedTailCut adversary i none choice
          state)).run s}[z.1.1.2 = choice.shape ∧ (((firstBlock choice.shape z.2.2 i v).isSome ∧
        firstBlock choice.shape z.2.2 i v = firstBlock choice.shape z.2.2 i w) ∨
        (z.1.2.2 = true ∧ (treeCalls z.2.2).length < treeCallIndex choice.shape (i + 1) 0 0))] := by
    rw [prEvent_map]
    simp only [logView, firstBlock_birthLog, treeCalls_birthLog]
  rw [hview, (logView_sizedTailCut adversary i none choice state s).prEvent_eq,
    prEvent_bind_eq_tsum]
  refine le_trans (tsum_le_tsum fun c ↦ ?_) (prEvent_cutTailOn_history_le adversary i choice
    state hvalid hl hH hQ hD hA (fun g c ↦ ∃ L, (level :: next :: more)[i]? = some L ∧
      v < 2 ^ L.logDomain ∧ w < 2 ^ L.logDomain ∧
      firstFeed ((leafWord choice.shape (level :: next :: more) (historyTape g)
        choice.words c i v).flatMap K.toBytes) =
      firstFeed ((leafWord choice.shape (level :: next :: more) (historyTape g)
        choice.words c i w).flatMap K.toBytes)) _ ?_ s hinj)
  · by_cases hc : c ∈ support (honestCoins choice.shape)
    swap
    · rw [prEvent_eq_zero_of_not_mem_support _ hc, zero_mul, zero_mul]
    gcongr
    rw [prEvent_map]
    refine prEvent_mono_of_support _ _ _ fun z hz hE ↦ ?_
    simp only [logView, firstBlock_birthLog, treeCalls_birthLog] at hE
    obtain ⟨-, ⟨hsome, heq⟩ | ⟨hst, hlt⟩⟩ := hE
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨L, hL, hvL, hxv⟩ := hB adversary i none choice state level next more hl c hc
        s hlog1 hvalid z hz i v x hx
      obtain ⟨L', hL', hwL, hxw⟩ := hB adversary i none choice state level next more hl c hc
        s hlog1 hvalid z hz i w x (heq ▸ hx)
      rw [hL, Option.some.injEq] at hL'
      subst hL'
      exact ⟨L, hL, hvL, hwL, hxv.trans hxw.symm⟩
    · exact absurd (hC adversary i none choice state level next more hl c hc s hlog1 hvalid z
        hz hst) (not_le.mpr hlt)
  · intro claims g hq
    by_cases hLv : ∃ L, (level :: next :: more)[i]? = some L ∧ v < 2 ^ L.logDomain ∧
        w < 2 ^ L.logDomain
    · obtain ⟨L, hL, hvL, hwL⟩ := hLv
      refine (prEvent_mono _ _ _ fun c ⟨hpre, L', hL', _, _, he⟩ ↦ ⟨hpre, ?_⟩).trans
        (hP choice.shape hvalid level next more hl L hL choice.words claims (historyTape g) g
          v w hvw hvL hwL hq)
      rw [hL, Option.some.injEq] at hL'
      subst hL'
      exact he
    · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun c _ ⟨_, L, hL, hvL, hwL, _⟩ ↦
        hLv ⟨L, hL, hvL, hwL⟩).trans_le zero_le

end

end LeanPcs.Zk
