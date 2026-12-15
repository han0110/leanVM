/-
  LeanPcs.Zk.Record.Estimate

  The record estimate from the bridge statements: the cut before leaf `v` of tree `i`, the
  move of the record event across it, and the record history lemma.
-/

module

public import LeanPcs.Zk.Record.Assembly

/-!
# The record estimate

* `RecordOk`: the record event of the cut game. A stopped cut must hold the first `k` entries of
  the record.
* `le_length_of_leafHidden`: the installation of an edge of leaf `v` right after a log puts a
  hidden prefix inside that log.
* `recordEvent_of_cutRel`, `recordOk_of_cutRel`: the record event across the cut before leaf `v`
  of tree `i`, in both directions.
* `recordEstimate_of_history`: the record estimate from the bound of the record history lemma for
  each choice of the words.
* `recRun`, `recDrivenRun`: the cut game on the coins as values, and its run driven by a history.
  `rec_cutTailOn_evalDistEq` (the record of the cut game is that of `recRun`),
  `prEvent_recRun_eq` (`HistoryFactorization`), `prEvent_recDrivenRun_eq_of_ne` (two coins with
  one class of the words of the cut entry, by `DrivenProofSim` and `OpenedWordsAgreeCut`),
  `recBranch_of_real` (the branch of `LeafAlgebraRowsAllTapes`).
* `tsum_recProb_le`, `recordHistoryBound_of_bridge`: the record history
  lemma, a sum over the outcomes and the classes.
* `recordEstimate_of_bridge`: the record estimate.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Prover LeanPcs
  LeanPcs.Prover LeanPcs.RpmVcv OracleComp OracleSpec Common
open scoped ENNReal

@[expose] public section


/-! ## The record across the cut -/

/-- The public record of two logs one after the other. -/
private theorem publicRecord_append (L₁ L₂ : ZkLog) :
    publicRecord (L₁ ++ L₂) = publicRecord L₁ ++ publicRecord L₂ :=
  List.filterMap_append

/-- **An entry of the tree calls stays** in a longer list. -/
theorem treeCallAt_append_of_eq_some {α : Type} {shape : Shape} {i v b : ℕ} {l : List α} {a : α}
    (h : treeCallAt shape l i v b = some a) (l' : List α) :
    treeCallAt shape (l ++ l') i v b = some a := by
  unfold treeCallAt at h ⊢
  rcases hi : (treeShapes shape)[i]? with _ | ⟨height, count⟩
  · simp [hi] at h
  · simp only [hi] at h ⊢
    by_cases hc : v < 2 ^ height ∧ b < count
    · simp only [hc, and_self, ↓reduceIte] at h ⊢
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]
    · simp [hc] at h

/-- The entries of the tree calls of a map. -/
private theorem treeCallAt_map {α β : Type} (shape : Shape) (f : α → β) (l : List α) (i v b : ℕ) :
    treeCallAt shape (l.map f) i v b = (treeCallAt shape l i v b).map f := by
  unfold treeCallAt
  rcases (treeShapes shape)[i]? with _ | ⟨height, count⟩
  · rfl
  · dsimp only
    split_ifs <;> simp [List.getElem?_map]

/-- **A hidden prefix ends inside a log** that the installation of an edge of leaf `v` follows: the
record of the longer log, up to `k`, would hold that installation and the label of the edge. -/
theorem le_length_of_leafHidden {shape : Shape} {i v k b : ℕ} {L rest : ZkLog} {x y : KeccakState}
    {u : Bool}
    (hcall : treeCallAt shape (treeCalls L) i v b = some (x, y))
    (hhid : LeafHidden shape ((publicRecord (L ++ ⟨.install x y, u⟩ :: rest)).take k) i v) :
    k ≤ (publicRecord L).length := by
  by_contra hk
  push Not at hk
  obtain ⟨m, rfl⟩ : ∃ m, k = (publicRecord L).length + (m + 1) :=
    ⟨k - (publicRecord L).length - 1, by omega⟩
  have hrec : (publicRecord (L ++ ⟨.install x y, u⟩ :: rest)).take
      ((publicRecord L).length + (m + 1)) =
      publicRecord L ++ PublicEntry.install x y :: (publicRecord rest).take m := by
    rw [publicRecord_append, List.take_length_add_append]
    simp [publicRecord, publicEntry]
  rw [hrec] at hhid
  refine hhid b y ?_ x (List.mem_append_right _ List.mem_cons_self)
  rw [recordLabels, List.filterMap_append, ← recordLabels, recordLabels_publicRecord]
  refine treeCallAt_append_of_eq_some ?_ _
  rw [treeCallAt_map, hcall]
  rfl

/-- **The record event of the cut game**: the first `k` entries of the record are `h`, and a
stopped cut holds them all. -/
def RecordOk (k : ℕ) (h rec : List PublicEntry) (stopped : Bool) : Prop :=
  rec.take k = h ∧ (stopped = false ∨ k ≤ rec.length)

/-- **The record event across the cut** before leaf `v` of tree `i`: an outcome of `sizedTail`
with the record `h` up to `k`, which leaves leaf `v` hidden, and the first block `x` of the leaf
gives a coupled outcome of its cut with `RecordOk` and the same first block, or a stopped cut that
does not hold all the tree calls of trees `0` to `i`. -/
theorem recordEvent_of_cutRel (hN : CutNextInstall)
    {adversary : ZeroKnowledgeAdversary} {i v : ℕ} {choice : CompletenessChoice}
    {state : adversary.State} {level next : Level} {more : List Level}
    (hl : Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more)
    (hvalid : choice.Valid) {s : Table KeccakState × ZkLog} (hs : treeCalls s.2 = [])
    {k : ℕ} {h : List PublicEntry}
    {x : KeccakState} (hhid : LeafHidden choice.shape h i v)
    {z₁ : (Bool × Shape) × Table KeccakState × ZkLog}
    {z₂ : ((Bool × Shape) × List Ev × Bool) × Table KeccakState × ZkLog}
    (hz₁ : z₁ ∈ support ((simulateQ logImpl (sizedTail adversary choice state)).run s))
    (hz₂ : z₂ ∈ support ((simulateQ logImpl (sizedTailCut adversary i (some v) choice
      state)).run s))
    (hrel : CutRel (fun b t ↦ t.2.2 = false ∧ b = t.1) (fun t ↦ t.2.2 = true ∧ t.1.2 = choice.shape)
      z₁ z₂)
    (hE : (publicRecord z₁.2.2).take k = h ∧ firstBlock choice.shape z₁.2.2 i v = some x) :
    RecordOk k h (publicRecord z₂.2.2) z₂.1.2.2 ∧ (firstBlock choice.shape z₂.2.2 i v = some x ∨
      (z₂.1.2.2 = true ∧ (treeCalls z₂.2.2).length < treeCallIndex choice.shape (i + 1) 0 0)) := by
  rcases hrel with ⟨⟨hst, -⟩, hzs⟩ | ⟨⟨hst, -⟩, hp⟩
  · rw [← hzs]
    exact ⟨⟨hE.1, .inl hst⟩, .inl hE.2⟩
  · obtain ⟨x', y, u, rest, b, hlog, hcall⟩ :=
      hN adversary i v choice state level next more hl hvalid s hs z₁ hz₁ z₂ hz₂ hst hp
    have hk : k ≤ (publicRecord z₂.2.2).length :=
      le_length_of_leafHidden hcall (by rw [← hlog, hE.1]; exact hhid)
    refine ⟨⟨?_, .inr hk⟩, ?_⟩
    · rw [← hE.1, hlog, publicRecord_append, List.take_append_of_le_length hk]
    · by_cases hlen : treeCallIndex choice.shape (i + 1) 0 0 ≤ (treeCalls z₂.2.2).length
      · rw [← firstBlock_eq_of_prefix hp hlen]
        exact .inl hE.2
      · exact .inr ⟨hst, by omega⟩

/-- **The record event back across the cut**: an outcome of the cut with `RecordOk` gives a
coupled outcome of `sizedTail` with the record `h` up to `k`. -/
theorem recordOk_of_cutRel {choice : CompletenessChoice} {k : ℕ} {h : List PublicEntry}
    {z₁ : (Bool × Shape) × Table KeccakState × ZkLog}
    {z₂ : ((Bool × Shape) × List Ev × Bool) × Table KeccakState × ZkLog}
    (hrel : CutRel (fun b t ↦ t.2.2 = false ∧ b = t.1) (fun t ↦ t.2.2 = true ∧ t.1.2 = choice.shape)
      z₁ z₂)
    (hE : RecordOk k h (publicRecord z₂.2.2) z₂.1.2.2) : (publicRecord z₁.2.2).take k = h := by
  rcases hrel with ⟨-, hzs⟩ | ⟨⟨hst, -⟩, ⟨T, hT⟩⟩
  · rw [hzs]
    exact hE.1
  · have hk : k ≤ (publicRecord z₂.2.2).length := by
      rcases hE.2 with h0 | hk
      · rw [hst] at h0
        exact absurd h0 (by decide)
      · exact hk
    rw [← hT, publicRecord_append, List.take_append_of_le_length hk]
    exact hE.1

/-! ## The split at the choice of the words -/

/-- **The first block event of the record estimate** on the history `g` and the coins `c`: leaf
`v` is in tree `i` and its first block is `x`. -/
def RecordBlockEvent {shape : Shape} (levels : List Level)
    (words : Vector K (2 ^ shape.n)) (i v : ℕ) (x : KeccakState) (g : List Ev)
    (c : LaneRandomness K × List SwitchRandomness) : Prop :=
  ∃ L, levels[i]? = some L ∧ v < 2 ^ L.logDomain ∧
    firstFeed ((leafWord shape levels (historyTape g) words c i v).flatMap K.toBytes) = x

/-- **The bound of the record history lemma** for one valid choice of the words: on the honest
coins from `s`, the cut game before leaf `v` of tree `i` gives an event `Q` of its record and its
flag with the first block `x` at most `|K|^-6` times `Q`. -/
def RecordHistoryBound (adversary : ZeroKnowledgeAdversary) (i : ℕ) : Prop :=
  ∀ (choice : CompletenessChoice) (state : adversary.State), choice.Valid →
    ∀ (level next : Level) (more : List Level),
    Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more →
    ∀ s : Table KeccakState × ZkLog, EdgesInj s.1.live → treeCalls s.2 = [] →
    ∀ (v : ℕ) (x : KeccakState) (Q : List PublicEntry → Bool → Prop),
      ∑' c, Pr{let y ← honestCoins choice.shape}[y = c] *
          Pr{let z ← (simulateQ logImpl (cutTailOn adversary i (some v) choice state c)).run s}[
            Q (publicRecord z.2.2) z.1.2.2 ∧
              RecordBlockEvent (level :: next :: more) choice.words i v x z.1.2.1 c] ≤
        ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹ * ∑' c, Pr{let y ← honestCoins choice.shape}[y = c] *
          Pr{let z ← (simulateQ logImpl (cutTailOn adversary i (some v) choice state c)).run s}[
            Q (publicRecord z.2.2) z.1.2.2]

/-- **The record estimate from the record history lemma.** The game is split at the choice of
the words and cut before leaf `v` of tree `i`. A prefix that passes the cut would hold the
installation of an edge of the leaf (`CutNextInstall`), which `LeafHidden` forbids. The first
blocks are those of the words (`FirstBlockOfWords`), and a stopped cut holds the tree
(`CutHoldsTree`). -/
theorem recordEstimate_of_history (adversary : ZeroKnowledgeAdversary) (i : ℕ)
    (hN : CutNextInstall) (hB : FirstBlockOfWords) (hC : CutHoldsTree)
    (hR : RecordHistoryBound adversary i) : RecordEstimate adversary i := by
  intro shape k v h x hhid
  unfold loggedZkRun loggedIdealRun
  simp only [prEvent_map, publicRecord_visiblePrefix]
  rw [sizedZkGame, simulateQ_bind, StateT.run_bind, prEvent_bind_eq_tsum,
    prEvent_bind_eq_tsum, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun p ↦ ?_
  rw [mul_assoc]
  by_cases hp : p ∈ support ((simulateQ logImpl (toZkComp adversary.chooseWords)).run ([], []))
  swap
  · rw [prEvent_eq_zero_of_not_mem_support _ hp, zero_mul, zero_mul]
  gcongr
  obtain ⟨⟨⟨choice, hvalid⟩, state⟩, s⟩ := p
  dsimp only
  change Pr{let z ← (simulateQ logImpl (sizedTail adversary choice state)).run s}[_] ≤
    Pr{let z ← (simulateQ logImpl (sizedTail adversary choice state)).run s}[_] * _
  by_cases hn : choice.shape = shape
  swap
  · refine (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hE ↦ hn ?_).trans_le zero_le
    exact (shape_of_mem_support adversary choice state hz).symm.trans hE.1
  subst hn
  have hs : treeCalls s.2 = [] := treeCalls_of_mem_support hp
  have hinj : EdgesInj s.1.live :=
    edgesInj_of_mem_support_toZkComp _ [] [] (fun e he ↦ by simp [Table.live] at he) _ hp
  have hsize : ∀ R : (Bool × Shape) × Table KeccakState × ZkLog → Prop,
      Pr{let z ← (simulateQ logImpl (sizedTail adversary choice state)).run s}[
        z.1.2 = choice.shape ∧ R z] =
      Pr{let z ← (simulateQ logImpl (sizedTail adversary choice state)).run s}[R z] := fun R ↦
    prEvent_congr_of_support _ _ _ fun z hz ↦
      ⟨fun h ↦ h.2, fun h ↦ ⟨shape_of_mem_support adversary choice state hz, h⟩⟩
  rw [hsize, hsize]
  obtain ⟨level, next, more, hl⟩ := exists_zkLevels_cons hvalid
  have hcut := cutSim_sizedTailCut adversary i (some v) choice state
  calc _ ≤ Pr{let z ← (simulateQ logImpl
          (sizedTailCut adversary i (some v) choice state)).run s}[
            RecordOk k h (publicRecord z.2.2) z.1.2.2 ∧
          (firstBlock choice.shape z.2.2 i v = some x ∨ (z.1.2.2 = true ∧
            (treeCalls z.2.2).length < treeCallIndex choice.shape (i + 1) 0 0))] := by
        refine (prEvent_congr_of_support _ _ (fun z ↦ z ∈ support ((simulateQ logImpl
          (sizedTail adversary choice state)).run s) ∧ _) fun z hz ↦
            ⟨fun h ↦ ⟨hz, h⟩, fun h ↦ h.2⟩).trans_le ?_
        refine (CutSim.prEvent_le hcut (E₂ := fun z ↦ z ∈ support ((simulateQ logImpl
          (sizedTailCut adversary i (some v) choice state)).run s) → _)
          (fun z₁ z₂ hrel ⟨hz₁, hE⟩ hz₂ ↦
            recordEvent_of_cutRel hN hl hvalid hs hhid hz₁ hz₂ hrel hE) s).trans_eq ?_
        exact prEvent_congr_of_support _ _ _ fun z hz ↦ ⟨fun h ↦ h hz, fun h _ ↦ h⟩
    _ ≤ ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹ *
        Pr{let z ← (simulateQ logImpl
          (sizedTailCut adversary i (some v) choice state)).run s}[
            RecordOk k h (publicRecord z.2.2) z.1.2.2] := by
        have hinv : ∀ z : ((Bool × Shape) × List Ev × Bool) × Table KeccakState × ZkLog,
            logView z = (z.1, z.2.1, birthLog z.2.2) := fun _ ↦ rfl
        rw [prEvent_sizedTailCut_eq_tsum _ _ _ _ _ _ _ fun z ↦ by
            simp only [hinv, publicRecord_birthLog, firstBlock_birthLog, treeCalls_birthLog],
          prEvent_sizedTailCut_eq_tsum _ _ _ _ _ _ _ fun z ↦ by
            simp only [hinv, publicRecord_birthLog]]
        refine le_trans (tsum_le_tsum fun c ↦ ?_)
          (hR choice state hvalid level next more hl s hinj hs v x fun rec st ↦ RecordOk k h rec st)
        by_cases hc : c ∈ support (honestCoins choice.shape)
        swap
        · rw [prEvent_eq_zero_of_not_mem_support _ hc, zero_mul, zero_mul]
        gcongr
        refine prEvent_mono_of_support _ _ _ fun z hz ⟨hok, hE⟩ ↦ ⟨hok, ?_⟩
        rcases hE with hfb | ⟨hst, hlt⟩
        · exact hB adversary i (some v) choice state level next more hl c hc s hs hvalid z hz i v x
            hfb
        · exact absurd (hC adversary i (some v) choice state level next more hl c hc s hs hvalid z
            hz hst) (not_le.mpr hlt)
    _ ≤ ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹ *
        Pr{let z ← (simulateQ logImpl (sizedTail adversary choice state)).run s}[
          (publicRecord z.2.2).take k = h] := by
        gcongr
        exact CutSim.prEvent_ge hcut (fun z₁ z₂ hrel hE ↦ recordOk_of_cutRel hrel hE) s
    _ = _ := mul_comm _ _

/-! ## The record run -/

/-- **The cut game from the root of tree `0` to the run of the opening**: the data and the state
of the adversary after `choosePoint` (`histData` with the state). -/
def recData (adversary : ZeroKnowledgeAdversary) (choice : CompletenessChoice)
    (state : adversary.State) (root : Digest256) :
    ZkComp (HistData choice.shape × adversary.State) := do
  let o ← oodPointsWith zkCall choice.shape root
  let ps ← toZkComp (adversary.choosePoint choice state (some (histCommitment choice root o)))
  let o' ← oodPointsWith zkCall choice.shape root
  let seed ← claimSeedWith zkCall choice.shape (histCommitment choice root o)
    (choice.claimAt ps.1)
  pure ((o, root, ps.1, o', seed), ps.2)

/-- **The cut game up to the run of the opening** on the coins `x`: tree `0`, then `recData`. -/
def recPre (adversary : ZeroKnowledgeAdversary) (choice : CompletenessChoice)
    (state : adversary.State) (level : Level) (x : LaneRandomness K × List SwitchRandomness) :
    ZkComp ((HistData choice.shape × adversary.State) ×
      (Tree × List (List (KeccakState × KeccakState)))) :=
  reservedTree level.logDomain (level0Word choice.shape level choice.words x.1) >>=
    fun p ↦ (fun d ↦ (d, p)) <$> recData adversary choice state p.1.root

/-- **The cut game after the run of the opening** `t`: if it did not stop, the replay of the
proof and `distinguish` on the state `st`. The history and the flag of `t`. -/
def recPost (adversary : ZeroKnowledgeAdversary) (st : adversary.State)
    (program : PcsProgram (List (List E))) (seed : KeccakState)
    (roots : List (Digest256 × ℕ × ℕ × ℕ)) (t : Option Bytes × List Ev × Bool) :
    ZkComp (List Ev × Bool) :=
  (if t.2.2 then pure (none, t.2.1, true) else match t.1 with
    | none => pure (none, t.2.1, false)
    | some proof => do
      match ← LeanPcs.run zkCall program ⟨⟨seed, [], none⟩, proof, roots, {}⟩ with
      | some (betas, _) =>
        pure (if betas.all (·.any (· ≠ 0)) then some proof else none, t.2.1, false)
      | none => pure (none, t.2.1, false) : ZkComp (Option Proof × List Ev × Bool)) >>= fun t' ↦
  if t'.2.2 then pure (t'.2.1, true)
  else do
    let _ ← toZkComp (adversary.distinguish st t'.1)
    pure (t'.2.1, false)

/-- **The cut game from the run of the opening to the end**, cut before leaf `v` of commitment
`i`: the data, the history and the flag. -/
def recReal (adversary : ZeroKnowledgeAdversary) (i v : ℕ) (choice : CompletenessChoice)
    (level : Level) (rest : List Level) (x : LaneRandomness K × List SwitchRandomness)
    (dp : (HistData choice.shape × adversary.State) ×
      (Tree × List (List (KeccakState × KeccakState)))) :
    ZkComp (HistData choice.shape × List Ev × Bool) :=
  (fun r ↦ (dp.1.1, r)) <$> (zkRunCut i (some v) (badBetas (level :: rest)) (2 ^ 25)
    (Model.whirLevels 0 (level :: rest)
      (Model.inputClaim level (histClaims choice dp.1.1)))
    (some (Model.Prover.proveWhir (level :: rest)
      (Model.Prover.levelLanes level choice.words.toArray x.1) (histClaims choice dp.1.1) x.2))
    ⟨dp.1.1.2.2.2.2, [], none⟩ [] [(dp.2, choice.shape.lanes)] >>=
    recPost adversary dp.1.2 (Model.whirLevels 0 (level :: rest)
      (Model.inputClaim level (histClaims choice dp.1.1))) dp.1.1.2.2.2.2
      [(dp.1.1.2.1, level.logDomain, choice.shape.lanes, choice.shape.lanes)])

/-- **The cut game before leaf `v` of commitment `i`** on the coins `x`: the data, the history and
the flag. -/
def recRun (adversary : ZeroKnowledgeAdversary) (i v : ℕ) (choice : CompletenessChoice)
    (state : adversary.State) (level : Level) (rest : List Level)
    (x : LaneRandomness K × List SwitchRandomness) :
    ZkComp (HistData choice.shape × List Ev × Bool) :=
  recPre adversary choice state level x >>= recReal adversary i v choice level rest x

/-- **The record of the cut game** is that of `recRun`: one law of the history, the flag and the
public record. -/
theorem rec_cutTailOn_evalDistEq (adversary : ZeroKnowledgeAdversary) (i v : ℕ)
    (choice : CompletenessChoice) (state : adversary.State) (hvalid : choice.Valid)
    {level next : Level} {more : List Level}
    (hl : Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more)
    (c : LaneRandomness K × List SwitchRandomness) (s : Table KeccakState × ZkLog) :
    (fun z ↦ (z.1.2.1, z.1.2.2, publicRecord z.2.2)) <$>
        (simulateQ logImpl (cutTailOn adversary i (some v) choice state c)).run s =ᵈ
      (fun z ↦ (z.1.2.1, z.1.2.2, publicRecord z.2.2)) <$>
        (simulateQ logImpl (recRun adversary i v choice state level (next :: more) c)).run s := by
  unfold cutTailOn recRun recPre recData
  simp only [zkCommit, show choice.shape.Valid from hvalid, ↓reduceIte, hl, bind_assoc]
  refine proj_bind_refl _ _ _ (fun p s₁ ↦ ?_) s
  obtain ⟨tree, edges⟩ := p
  simp only [map_bind, bind_assoc, bind_map_left, pure_bind, Option.map_some]
  refine proj_bind_refl _ _ _ (fun o s₂ ↦ ?_) s₁
  obtain ⟨z0, z1⟩ := o
  refine proj_bind_refl _ _ _ (fun ps s₃ ↦ ?_) s₂
  obtain ⟨point, state'⟩ := ps
  simp only [zkOpenCut, show choice.shape.Valid from hvalid, ↓reduceIte, hl, Model.verifyWhir,
    bind_assoc]
  refine proj_bind_refl _ _ _ (fun o' s₄ ↦ ?_) s₃
  obtain ⟨z0', z1'⟩ := o'
  refine proj_bind_refl _ _ _ (fun seed s₅ ↦ ?_) s₄
  simp only [recReal, map_bind]
  refine proj_bind_refl _ _ _ (fun t s₆ ↦ ?_) s₅
  simp only [recPost, map_bind]
  refine proj_bind_refl _ _ _ (fun t' s₇ ↦ ?_) s₆
  split
  · simp only [simulateQ_pure, StateT.run_pure, map_pure]
    exact EvalDistEq.rfl
  · simp only [map_bind]
    refine proj_bind_refl _ _ _ (fun _ s₈ ↦ ?_) s₇
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    exact EvalDistEq.rfl

/-- **The run of the opening after `recPre` driven by the history `g`**, then the post part, with
the words of the causal run of the coins `x` on the tape of `g`. -/
def recDriven (adversary : ZeroKnowledgeAdversary) (i v : ℕ) (choice : CompletenessChoice)
    (level : Level) (rest : List Level) (x : LaneRandomness K × List SwitchRandomness)
    (g : List Ev) (dp : (HistData choice.shape × adversary.State) ×
      (Tree × List (List (KeccakState × KeccakState)))) :
    ZkComp (HistData choice.shape × List Ev × Bool) :=
  (fun r ↦ (dp.1.1, r)) <$> (zkDrivenRun i (some v) (badBetas (level :: rest)) (2 ^ 25)
    (openWords choice.shape level rest choice.words (histClaims choice dp.1.1)
      (historyTape g) x)
    (Model.whirLevels 0 (level :: rest)
      (Model.inputClaim level (histClaims choice dp.1.1))) g
    ⟨dp.1.1.2.2.2.2, [], none⟩ [] [(dp.2, choice.shape.lanes)] >>=
    recPost adversary dp.1.2 (Model.whirLevels 0 (level :: rest)
      (Model.inputClaim level (histClaims choice dp.1.1))) dp.1.1.2.2.2.2
      [(dp.1.1.2.1, level.logDomain, choice.shape.lanes, choice.shape.lanes)])

/-- **`recRun` with the run of the opening driven by the history `g`.** -/
def recDrivenRun (adversary : ZeroKnowledgeAdversary) (i v : ℕ)
    (choice : CompletenessChoice) (state : adversary.State) (level : Level)
    (rest : List Level) (x : LaneRandomness K × List SwitchRandomness) (g : List Ev) :
    ZkComp (HistData choice.shape × List Ev × Bool) :=
  recPre adversary choice state level x >>= recDriven adversary i v choice level rest x g

/-- The tree of `recPre` is tree `0` of the coins. -/
private theorem recPre_tree {adversary : ZeroKnowledgeAdversary}
    {choice : CompletenessChoice} {state : adversary.State} {level : Level}
    {x : LaneRandomness K × List SwitchRandomness} {s : Table KeccakState × ZkLog}
    {y : ((HistData choice.shape × adversary.State) ×
      (Tree × List (List (KeccakState × KeccakState)))) × Table KeccakState × ZkLog}
    (hy : y ∈ support ((simulateQ logImpl (recPre adversary choice state level x)).run s)) :
    y.1.2.1.height = level.logDomain ∧
      y.1.2.1.word = level0Word choice.shape level choice.words x.1 := by
  unfold recPre at hy
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_map, StateT.run_map, support_bind,
    support_map, Set.mem_iUnion, Set.mem_image] at hy
  obtain ⟨q, hq, w, -, rfl⟩ := hy
  exact reservedTree_height_word _ _ _ hq

/-- The history and the flag of `recPost` are those of the run of the opening. -/
private theorem recPost_fst {adversary : ZeroKnowledgeAdversary} {st : adversary.State}
    {program : PcsProgram (List (List E))} {seed : KeccakState}
    {roots : List (Digest256 × ℕ × ℕ × ℕ)} {t : Option Bytes × List Ev × Bool}
    {s : Table KeccakState × ZkLog} {z : (List Ev × Bool) × Table KeccakState × ZkLog}
    (hz : z ∈ support ((simulateQ logImpl (recPost adversary st program seed roots t)).run s)) :
    z.1 = t.2 := by
  obtain ⟨b, g, fl⟩ := t
  unfold recPost at hz
  simp only [simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion] at hz
  obtain ⟨y, hy, hz⟩ := hz
  have hy' : y.1.2 = (g, fl) := by
    split at hy
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
      rw [hy]
      simp_all
    · split at hy
      · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
        rw [hy]
        simp_all
      · simp only [simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion] at hy
        obtain ⟨w, -, hy⟩ := hy
        split at hy <;>
          simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy <;>
          rw [hy] <;> simp_all
  rw [← hy']
  split at hz
  · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    simp_all
  · simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, support_bind,
      support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    simp_all

/-- The data of `recReal` is that of its input. -/
private theorem recReal_fst {adversary : ZeroKnowledgeAdversary} {i v : ℕ}
    {choice : CompletenessChoice} {level : Level} {rest : List Level}
    {x : LaneRandomness K × List SwitchRandomness}
    {dp : (HistData choice.shape × adversary.State) ×
      (Tree × List (List (KeccakState × KeccakState)))}
    {s : Table KeccakState × ZkLog}
    {z : (HistData choice.shape × List Ev × Bool) × Table KeccakState × ZkLog}
    (hz : z ∈ support ((simulateQ logImpl (recReal adversary i v choice level rest x dp)).run
      s)) : z.1.1 = dp.1.1 := by
  unfold recReal at hz
  simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hz
  obtain ⟨_, _, rfl⟩ := hz
  rfl

/-- The data of `recDriven` is that of its input. -/
private theorem recDriven_fst {adversary : ZeroKnowledgeAdversary} {i v : ℕ}
    {choice : CompletenessChoice} {level : Level} {rest : List Level}
    {x : LaneRandomness K × List SwitchRandomness} {g : List Ev}
    {dp : (HistData choice.shape × adversary.State) ×
      (Tree × List (List (KeccakState × KeccakState)))}
    {s : Table KeccakState × ZkLog}
    {z : (HistData choice.shape × List Ev × Bool) × Table KeccakState × ZkLog}
    (hz : z ∈ support ((simulateQ logImpl (recDriven adversary i v choice level rest x g
      dp)).run s)) : z.1.1 = dp.1.1 := by
  unfold recDriven at hz
  simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hz
  obtain ⟨_, _, rfl⟩ := hz
  rfl

open Classical in
/-- **The factorization of `recRun` by its history** (`HistoryFactorization`): the probability of
the outcome `q` (data, history, flag) and an event of the record is that of the driven run times
the indicator that the history is a prefix of the honest opening. -/
theorem prEvent_recRun_eq (adversary : ZeroKnowledgeAdversary) (i v : ℕ)
    (choice : CompletenessChoice) (state : adversary.State) (hvalid : choice.Valid)
    {level next : Level} {more : List Level}
    (hl : Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more)
    (hH : HistoryFactorization) {x : LaneRandomness K × List SwitchRandomness}
    (hx : x ∈ support (honestCoins choice.shape))
    (q : HistData choice.shape × List Ev × Bool) (Q : List PublicEntry → Prop)
    (s : Table KeccakState × ZkLog) :
    Pr{let z ← (simulateQ logImpl (recRun adversary i v choice state level (next :: more)
        x)).run s}[z.1 = q ∧ Q (publicRecord z.2.2)] =
      Pr{let z ← (simulateQ logImpl (recDrivenRun adversary i v choice state level (next :: more)
        x q.2.1)).run s}[z.1 = q ∧ Q (publicRecord z.2.2)] *
        if HistPrefix choice x q.1 q.2.1 then 1 else 0 := by
  obtain ⟨d, g, fl⟩ := q
  unfold recRun recDrivenRun
  simp only [simulateQ_bind, StateT.run_bind, prEvent_bind_eq_tsum, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y ↦ ?_
  by_cases hy : y ∈ support ((simulateQ logImpl (recPre adversary choice state level x)).run s)
  swap
  · simp [prEvent_eq_zero_of_not_mem_support _ hy]
  rw [mul_assoc]
  congr 1
  obtain ⟨hh, hw⟩ := recPre_tree hy
  obtain ⟨⟨⟨d', st⟩, p⟩, s'⟩ := y
  dsimp only at hh hw ⊢
  by_cases hd : d' = d
  swap
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h ↦ hd ((recReal_fst hz).symm.trans
      (congrArg (·.1) h.1)), prEvent_eq_zero_of_forall_mem_support _ _
      fun z hz h ↦ hd ((recDriven_fst hz).symm.trans (congrArg (·.1) h.1)), zero_mul]
  subst hd
  simp only [recReal, recDriven, HistPrefix, openRun, hl]
  simp only [simulateQ_map, StateT.run_map, prEvent_map, simulateQ_bind, StateT.run_bind,
    prEvent_bind_eq_tsum, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun w ↦ ?_
  by_cases hwg : w.1.2 = (g, fl)
  swap
  · have h0 : ∀ P : (List Ev × Bool) × Table KeccakState × ZkLog → Prop,
        (∀ z, P z → z.1 = (g, fl)) →
        Pr{let z ← (simulateQ logImpl (recPost adversary st
          (Model.whirLevels 0 (level :: next :: more)
            (Model.inputClaim level (histClaims choice d'))) d'.2.2.2.2
          [(d'.2.1, level.logDomain, choice.shape.lanes, choice.shape.lanes)]
          w.1)).run w.2}[P z] = 0 := fun P hP ↦
      prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h ↦
        hwg ((recPost_fst hz).symm.trans (hP z h))
    rw [h0 _ fun z h ↦ congrArg (·.2) h.1]
    simp
  have hwg₁ : w.1.2.1 = g := congrArg Prod.fst hwg
  have hfit := honestCoins_fit hvalid hl hx
  have key := hH i (some v) (badBetas (level :: next :: more)) (2 ^ 25)
    (Model.whirLevels 0 (level :: next :: more)
      (Model.inputClaim level (histClaims choice d')))
    (Model.Prover.proveWhir (level :: next :: more)
      (Model.Prover.levelLanes level choice.words.toArray x.1) (histClaims choice d') x.2)
    [level0Commit choice.shape level
      (Model.Prover.levelLanes level choice.words.toArray x.1)]
    ⟨d'.2.2.2.2, [], none⟩ [] [(p, choice.shape.lanes)] []
    (openWords choice.shape level (next :: more) choice.words (histClaims choice d')
      (historyTape g) x) s' w ?_ (.cons ⟨hh, hw⟩ .nil) ?_
  · simp only [List.nil_append, hwg₁] at key
    rw [key, mul_right_comm]
  · rw [List.nil_append, hwg₁]
    exact meets_open (historyTape g) hvalid hl _ choice.words x.1 x.2 hfit.1 hfit.2
  · intro m g' Wd hm
    rw [List.nil_append, hwg₁] at hm
    simp only [openWords, List.length_singleton, Nat.add_eq_zero_iff, one_ne_zero, false_and,
      ↓reduceIte, Nat.add_sub_cancel_left, hm, Option.map_some, Option.getD_some]

/-- `recData` makes coins and calls only. -/
private theorem callsOnly_recData (adversary : ZeroKnowledgeAdversary)
    (choice : CompletenessChoice) (state : adversary.State) (root : Digest256) :
    CallsOnly (recData adversary choice state root) :=
  (CallsOnly.oodPointsWith_zkCall _ _).bind fun _ ↦ (CallsOnly.toZkComp _).bind fun _ ↦
    (CallsOnly.oodPointsWith_zkCall _ _).bind fun _ ↦
      (CallsOnly.claimSeedWith_zkCall _ _ _).bind fun _ ↦ CallsOnly.pure _

/-- `recPost` makes coins and calls only. -/
private theorem callsOnly_recPost (adversary : ZeroKnowledgeAdversary)
    (st : adversary.State) (program : PcsProgram (List (List E))) (seed : KeccakState)
    (roots : List (Digest256 × ℕ × ℕ × ℕ)) (t : Option Bytes × List Ev × Bool) :
    CallsOnly (recPost adversary st program seed roots t) := by
  unfold recPost
  refine CallsOnly.bind ?_ fun t' ↦ ?_
  · split
    · exact CallsOnly.pure _
    · split
      · exact CallsOnly.pure _
      · exact (CallsOnly.run_zkCall _ _).bind fun r ↦ by
          split
          · exact CallsOnly.pure _
          · exact CallsOnly.pure _
  · split
    · exact CallsOnly.pure _
    · exact (CallsOnly.toZkComp _).bind fun _ ↦ CallsOnly.pure _

/-- **`recPre` of two coins**: one data and state, and trees of the two leaves of level `0`. -/
theorem pubSim_recPre (adversary : ZeroKnowledgeAdversary) (choice : CompletenessChoice)
    (state : adversary.State) (level : Level) (x₁ x₂ : LaneRandomness K × List SwitchRandomness)
    (I : List (KeccakState × KeccakState)) :
    PubSim (fun I' a b ↦ a.1 = b.1 ∧ TreeRel level.logDomain
        (level0Word choice.shape level choice.words x₁.1)
        (level0Word choice.shape level choice.words x₂.1) I' a.2 b.2) I
      (recPre adversary choice state level x₁) (recPre adversary choice state level x₂) := by
  unfold recPre
  refine (pubSim_reservedTree _ (fun v ↦ by rw [length_level0Word, length_level0Word]) I).bind
    fun I' p₁ p₂ hT ↦ ?_
  have hroot : p₁.1.root = p₂.1.root := by simp only [Tree.root, hT.1, hT.2.1, hT.2.2.1]
  rw [hroot, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact (callsOnly_recData adversary choice state _ I').bind fun I'' a b ⟨hI, hab⟩ ↦ by
    subst hI hab
    exact .pure ⟨rfl, hT⟩

/-- **The driven record runs of two honest coins** have one probability of the outcome `q` and an
event of the record, if the words of their causal runs agree at the positions that the run on the
history of `q` installs. -/
theorem prEvent_recDrivenRun_congr (adversary : ZeroKnowledgeAdversary) (i v : ℕ)
    (choice : CompletenessChoice) (state : adversary.State) {level next : Level}
    {more : List Level}
    (hl : Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more)
    (hS : DrivenProofSim) {x₁ x₂ : LaneRandomness K × List SwitchRandomness}
    (hx₁ : x₁ ∈ support (honestCoins choice.shape))
    (hx₂ : x₂ ∈ support (honestCoins choice.shape))
    (q : HistData choice.shape × List Ev × Bool) (Q : List PublicEntry → Prop)
    (hagree : ∀ p ∈ openedAlong (badBetas (level :: next :: more)) i (some v)
        (Model.whirLevels 0 (level :: next :: more)
          (Model.inputClaim level (histClaims choice q.1))) q.2.1 [] [level.logDomain],
      ∀ r ∈ p.2,
        openWords choice.shape level (next :: more) choice.words (histClaims choice q.1)
            (historyTape q.2.1) x₁ p.1 r =
          openWords choice.shape level (next :: more) choice.words (histClaims choice q.1)
            (historyTape q.2.1) x₂ p.1 r)
    (s : Table KeccakState × ZkLog) (hinj : EdgesInj s.1.live) :
    Pr{let z ← (simulateQ logImpl (recDrivenRun adversary i v choice state level (next :: more) x₁
        q.2.1)).run s}[z.1 = q ∧ Q (publicRecord z.2.2)] =
      Pr{let z ← (simulateQ logImpl (recDrivenRun adversary i v choice state level (next :: more)
        x₂ q.2.1)).run s}[z.1 = q ∧ Q (publicRecord z.2.2)] := by
  have key := PubSim.evalDistEq_bind (pubSim_recPre adversary choice state level x₁ x₂ [])
    (f₁ := recDriven adversary i v choice level (next :: more) x₁ q.2.1)
    (f₂ := recDriven adversary i v choice level (next :: more) x₂ q.2.1)
    (fun z ↦ z.1 = q ∧ Q (publicRecord z.2.2)) (fun z ↦ z.1 = q ∧ Q (publicRecord z.2.2)) ?_
    (t₁ := s.1) (t₂ := s.1) (L₁ := s.2) (L₂ := s.2) ⟨fun _ ↦ Iff.rfl, hinj, by simp⟩ rfl
  · unfold recDrivenRun
    have h := key.prEvent_eq id
    simp only [prEvent_map, id] at h
    exact h
  intro I a b ⟨hab, hT⟩ t₁ t₂ L₁ L₂ ht hL
  obtain ⟨d', p₁⟩ := a
  obtain ⟨d'', p₂⟩ := b
  dsimp only at hab hT
  subst hab
  by_cases hd : d'.1 = q.1
  swap
  · refine (map_evalDistEq_pure_of_support (b := False) fun z hz ↦ ?_).trans
      (map_evalDistEq_pure_of_support fun z hz ↦ ?_).symm
    all_goals exact propext (iff_false_intro fun h ↦ hd ((recDriven_fst hz).symm.trans
      (congrArg (·.1) h.1)))
  unfold recDriven
  rw [simulateQ_map, StateT.run_map, simulateQ_map, StateT.run_map, Functor.map_map,
    Functor.map_map]
  have hP := (hS i (some v) (badBetas (level :: next :: more)) (2 ^ 25)
    (Model.whirLevels 0 (level :: next :: more)
      (Model.inputClaim level (histClaims choice d'.1))) q.2.1
    ⟨d'.1.2.2.2.2, [], none⟩ [] [(p₁, choice.shape.lanes)]
    [(p₂, choice.shape.lanes)]
    (openWords choice.shape level (next :: more) choice.words (histClaims choice d'.1)
      (historyTape q.2.1) x₁)
    (openWords choice.shape level (next :: more) choice.words (histClaims choice d'.1)
      (historyTape q.2.1) x₂) I
    (fun m v ↦ by rw [length_openWords hl _ _ _ hx₁, length_openWords hl _ _ _ hx₂])
    rfl ?_ ?_).bind (R' := fun _ a b ↦ a = b)
    (f₁ := recPost adversary d'.2 (Model.whirLevels 0 (level :: next :: more)
      (Model.inputClaim level (histClaims choice d'.1))) d'.1.2.2.2.2
      [(d'.1.2.1, level.logDomain, choice.shape.lanes, choice.shape.lanes)])
    (f₂ := recPost adversary d'.2 (Model.whirLevels 0 (level :: next :: more)
      (Model.inputClaim level (histClaims choice d'.1))) d'.1.2.2.2.2
      [(d'.1.2.1, level.logDomain, choice.shape.lanes, choice.shape.lanes)])
    fun I' a b hab ↦ by
      subst hab
      exact (callsOnly_recPost _ _ _ _ _ a I').mono fun _ _ _ h ↦ h.2
  · have h := hP.evalDistEq (fun r ↦ (d'.1, r)) (fun r ↦ (d'.1, r)) (fun _ a b hab ↦ by rw [hab])
      ht hL
    simpa only [Functor.map_map] using h.map fun r ↦ r.1 = q ∧ Q r.2
  · intro m c₁ c₂ h₁ h₂
    rcases m with _ | m
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at h₁ h₂
      subst h₁ h₂
      refine ⟨rfl, ?_⟩
      rw [hT.1]
      exact hT
    · simp at h₁
  · simp only [List.map_cons, List.map_nil, hT.1]
    rw [hd]
    exact hagree

/-- **The positions of the cut entry** of the outcome `q`: if the run stopped at the cut, the
positions that the entries of commitment `i` of `openedAlong` list on the history, else none. -/
def recCutPositions (choice : CompletenessChoice) (level : Level)
    (rest : List Level) (i v : ℕ) (q : HistData choice.shape × List Ev × Bool) : List ℕ :=
  if q.2.2 then ((openedAlong (badBetas (level :: rest)) i (some v)
    (Model.whirLevels 0 (level :: rest)
      (Model.inputClaim level (histClaims choice q.1))) q.2.1 []
    [level.logDomain]).filter (·.1 = i)).flatMap (·.2)
  else []

/-- **An outcome of `recRun`**: a run of the opening after an outcome of `recPre` with the history
and the flag of the outcome. -/
theorem recRun_support (adversary : ZeroKnowledgeAdversary) (i v : ℕ)
    (choice : CompletenessChoice) (state : adversary.State) (level : Level) (rest : List Level)
    (x : LaneRandomness K × List SwitchRandomness) (s : Table KeccakState × ZkLog)
    {z : (HistData choice.shape × List Ev × Bool) × Table KeccakState × ZkLog}
    (hz : z ∈ support ((simulateQ logImpl (recRun adversary i v choice state level rest x)).run
      s)) :
    ∃ y ∈ support ((simulateQ logImpl (recPre adversary choice state level x)).run s),
        y.1.1.1 = z.1.1 ∧
      ∃ w ∈ support ((simulateQ logImpl (zkRunCut i (some v) (badBetas (level :: rest)) (2 ^ 25)
          (Model.whirLevels 0 (level :: rest)
            (Model.inputClaim level (histClaims choice z.1.1)))
          (some (Model.Prover.proveWhir (level :: rest)
            (Model.Prover.levelLanes level choice.words.toArray x.1) (histClaims choice z.1.1)
            x.2)) ⟨z.1.1.2.2.2.2, [], none⟩ [] [(y.1.2, choice.shape.lanes)])).run y.2),
        w.1.2 = z.1.2 := by
  unfold recRun at hz
  simp only [simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion] at hz
  obtain ⟨y, hy, hz⟩ := hz
  have hyd : y.1.1.1 = z.1.1 := (recReal_fst hz).symm
  unfold recReal at hz
  simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image, simulateQ_bind,
    StateT.run_bind, support_bind, Set.mem_iUnion] at hz
  obtain ⟨r, ⟨w, hw, hr'⟩, rfl⟩ := hz
  exact ⟨y, hy, rfl, w, hw, (recPost_fst hr').symm⟩

open Classical in
/-- **The driven record runs of two honest coins** have one probability of the outcome `q` and an
event of the record, if the real run of the first gives them, the history of `q` is a prefix of the
honest opening of the second, and the leaves of the cut entry have one word in both. -/
theorem prEvent_recDrivenRun_eq_of_ne (adversary : ZeroKnowledgeAdversary) (i v : ℕ)
    (choice : CompletenessChoice) (state : adversary.State) (hvalid : choice.Valid)
    {level next : Level} {more : List Level}
    (hl : Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more)
    (hH : HistoryFactorization) (hS : DrivenProofSim) (hA : OpenedWordsAgreeCut)
    {x₁ x₂ : LaneRandomness K × List SwitchRandomness}
    (hx₁ : x₁ ∈ support (honestCoins choice.shape))
    (hx₂ : x₂ ∈ support (honestCoins choice.shape))
    (q : HistData choice.shape × List Ev × Bool) (Q : List PublicEntry → Prop)
    (s : Table KeccakState × ZkLog) (hinj : EdgesInj s.1.live)
    (hreal : Pr{let z ← (simulateQ logImpl (recRun adversary i v choice state level
      (next :: more) x₁)).run s}[z.1 = q ∧ Q (publicRecord z.2.2)] ≠ 0)
    (hpre₂ : HistPrefix choice x₂ q.1 q.2.1)
    (hclass : ∀ r ∈ recCutPositions choice level (next :: more) i v q,
      leafWord choice.shape (level :: next :: more) (historyTape q.2.1) choice.words x₁ i
          r =
        leafWord choice.shape (level :: next :: more) (historyTape q.2.1) choice.words x₂ i
          r) :
    Pr{let z ← (simulateQ logImpl (recDrivenRun adversary i v choice state level (next :: more)
        x₂ q.2.1)).run s}[z.1 = q ∧ Q (publicRecord z.2.2)] =
      Pr{let z ← (simulateQ logImpl (recDrivenRun adversary i v choice state level (next :: more)
        x₁ q.2.1)).run s}[z.1 = q ∧ Q (publicRecord z.2.2)] := by
  have hpre₁ : HistPrefix choice x₁ q.1 q.2.1 := by
    by_contra hn
    rw [prEvent_recRun_eq adversary i v choice state hvalid hl hH hx₁ q Q s, ite_eq_right_iff.mpr
      fun h ↦ absurd h hn, mul_zero] at hreal
    exact hreal rfl
  obtain ⟨d, g, fl⟩ := q
  refine (prEvent_recDrivenRun_congr adversary i v choice state hl hS hx₁ hx₂
    (d, g, fl) Q (fun p hp r hr' ↦ ?_) s hinj).symm
  obtain ⟨z, hz, hzd, -⟩ : ∃ z ∈ support ((simulateQ logImpl (recRun adversary i v choice state
      level (next :: more) x₁)).run s), z.1 = (d, g, fl) ∧ Q (publicRecord z.2.2) := by
    by_contra! hn
    exact hreal (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h ↦ hn z hz h.1 h.2)
  obtain ⟨y, hy, hyd, w, hw, hwz⟩ := recRun_support adversary i v choice state level
    (next :: more) _ s hz
  rw [hzd] at hwz hyd hw
  dsimp only at hw
  obtain ⟨hh, -⟩ := recPre_tree hy
  have hwg : w.1.2.1 = g := congrArg Prod.fst hwz
  have hwf : w.1.2.2 = fl := congrArg Prod.snd hwz
  subst hwg hwf
  obtain ⟨ha, hb⟩ := hA choice.shape hvalid level next more hl choice.words (histClaims choice d)
    x₁ hx₁
    x₂ hx₂ i v (2 ^ 25) ⟨d.2.2.2.2, [], none⟩ y.1.2.1 y.1.2.2 y.2 hh w hw
    (by simpa [HistPrefix] using ⟨hpre₁, hpre₂⟩) p hp r hr'
  by_cases hc : w.1.2.2 = true ∧ p.1 = i
  · obtain ⟨-, -, hlw⟩ := hb hc.1 hc.2
    have hmem : r ∈ recCutPositions choice level (next :: more) i v
        (d, w.1.2.1, w.1.2.2) := by
      simp only [recCutPositions, hc.1, ↓reduceIte, List.mem_flatMap, List.mem_filter,
        decide_eq_true_eq]
      exact ⟨p, ⟨hp, hc.2⟩, hr'⟩
    rw [hc.2]
    exact (hlw _ List.mem_cons_self).trans ((hclass r hmem).trans
      (hlw _ (List.mem_cons_of_mem _ List.mem_cons_self)).symm)
  · exact ha fun hst hpi ↦ hc ⟨hst, hpi⟩

open Classical in
/-- **The branch of `LeafAlgebraRowsAllTapes`** at an outcome `q` of a real run on honest coins:
the history holds at most `i` query events, the leaves of the cut entry are positions of the query
of tree `i` other than `v`; or there is no cut entry and `v` is not a position of that query. -/
theorem recBranch_of_real (adversary : ZeroKnowledgeAdversary) (i v : ℕ)
    (choice : CompletenessChoice) (state : adversary.State) (hvalid : choice.Valid)
    {level next : Level} {more : List Level}
    (hl : Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more)
    (hH : HistoryFactorization) (hQ : QueriesByTree) (hP : QueryPositions)
    (hA : OpenedWordsAgreeCut) {x : LaneRandomness K × List SwitchRandomness}
    (hx : x ∈ support (honestCoins choice.shape))
    (q : HistData choice.shape × List Ev × Bool) (Q : List PublicEntry → Prop)
    (s : Table KeccakState × ZkLog)
    (hreal : Pr{let z ← (simulateQ logImpl (recRun adversary i v choice state level
      (next :: more) x)).run s}[z.1 = q ∧ Q (publicRecord z.2.2)] ≠ 0) :
    (queryCount q.2.1 ≤ i ∧ (∀ r ∈ recCutPositions choice level (next :: more) i v q,
        r ∈ positionsOf (tailAt (historyTape q.2.1) (level :: next :: more) 0).1
          (tailAt (historyTape q.2.1) (level :: next :: more) 0).2 i) ∧
        v ∉ recCutPositions choice level (next :: more) i v q) ∨
      (recCutPositions choice level (next :: more) i v q = [] ∧
        v ∉ positionsOf (tailAt (historyTape q.2.1) (level :: next :: more) 0).1
          (tailAt (historyTape q.2.1) (level :: next :: more) 0).2 i) := by
  have hpre : HistPrefix choice x q.1 q.2.1 := by
    by_contra hn
    rw [prEvent_recRun_eq adversary i v choice state hvalid hl hH hx q Q s, ite_eq_right_iff.mpr
      fun h ↦ absurd h hn, mul_zero] at hreal
    exact hreal rfl
  obtain ⟨d, g, fl⟩ := q
  obtain ⟨z, hz, hzd, -⟩ : ∃ z ∈ support ((simulateQ logImpl (recRun adversary i v choice state
      level (next :: more) x)).run s), z.1 = (d, g, fl) ∧ Q (publicRecord z.2.2) := by
    by_contra! hn
    exact hreal (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h ↦ hn z hz h.1 h.2)
  obtain ⟨y, hy, hyd, w, hw, hwz⟩ := recRun_support adversary i v choice state level
    (next :: more) _ s hz
  rw [hzd] at hwz hw
  dsimp only at hwz hw
  obtain ⟨hh, -⟩ := recPre_tree hy
  have hwg : w.1.2.1 = g := congrArg Prod.fst hwz
  have hwf : w.1.2.2 = fl := congrArg Prod.snd hwz
  subst hwg hwf
  dsimp only
  by_cases hst : w.1.2.2 = true
  · have hcut : ∀ r ∈ recCutPositions choice level (next :: more) i v
        (d, w.1.2.1, w.1.2.2), r ≠ v ∧
          r ∈ positionsOf (tailAt (historyTape w.1.2.1) (level :: next :: more) 0).1
            (tailAt (historyTape w.1.2.1) (level :: next :: more) 0).2 i := by
      intro r hr'
      simp only [recCutPositions, hst, ↓reduceIte, List.mem_flatMap, List.mem_filter,
        decide_eq_true_eq] at hr'
      obtain ⟨p, ⟨hp, hpi⟩, hrp⟩ := hr'
      obtain ⟨hne, hpos, -⟩ := (hA choice.shape hvalid level next more hl choice.words
        (histClaims choice d) x hx x hx i v (2 ^ 25) ⟨d.2.2.2.2, [], none⟩ y.1.2.1 y.1.2.2 y.2 hh
        w hw (by simpa [HistPrefix] using hpre) p hp r hrp).2 hst hpi
      exact ⟨hne, hpos⟩
    refine .inl ⟨hQ choice.shape hvalid level next more hl choice.words (histClaims choice d) x
      i (some v) (2 ^ 25) _ y.1.2.1 y.1.2.2 y.2 w hw (.inl hst),
      fun r hr' ↦ (hcut r hr').2, fun hv ↦ (hcut v hv).1 rfl⟩
  · have hnil : recCutPositions choice level (next :: more) i v
        (d, w.1.2.1, w.1.2.2) = [] := by
      simp [recCutPositions, hst]
    rw [hnil]
    rcases hP choice.shape hvalid level next more hl choice.words (histClaims choice d) x i v
      (2 ^ 25) _ y.1.2.1 y.1.2.2 hh y.2 w hw (by simpa using hst) with hq | hv
    · exact .inl ⟨hq, by simp, by simp⟩
    · exact .inr ⟨rfl, hv⟩

/-- **The probability of the outcome `q` and an event of the record** in `recRun`. -/
noncomputable def recProb (adversary : ZeroKnowledgeAdversary) (i v : ℕ)
    (choice : CompletenessChoice) (state : adversary.State) (level : Level)
    (rest : List Level) (s : Table KeccakState × ZkLog)
    (q : HistData choice.shape × List Ev × Bool) (Q : List PublicEntry → Prop)
    (x : LaneRandomness K × List SwitchRandomness) : ℝ≥0∞ :=
  Pr{let z ← (simulateQ logImpl (recRun adversary i v choice state level rest x)).run s}[
    z.1 = q ∧ Q (publicRecord z.2.2)]

open Classical in
/-- **A sum over the classes**: the weighted sum of `Ψ` of the class of `x` on the event `A ∧ F`
is the sum over the classes `w` of `Ψ w` times the probability of `A`, the class `w` and `F`. -/
private theorem tsum_class_mul {X W : Type} (mx : ProbComp X) (cls : X → W) (Ψ : W → ℝ≥0∞)
    (A F : X → Prop) :
    ∑' x, Pr{let y ← mx}[y = x] * (if F x then Ψ (cls x) * (if A x then 1 else 0) else 0) =
      ∑' w, Ψ w * Pr{let x ← mx}[A x ∧ cls x = w ∧ F x] := by
  simp_rw [prEvent_eq_tsum_ite mx (fun x ↦ A x ∧ cls x = _ ∧ F x), ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun x ↦ ?_
  rw [tsum_eq_single (cls x) fun w hw ↦ by simp [Ne.symm hw]]
  by_cases hF : F x <;> by_cases hA : A x <;> simp [hF, hA, mul_comm]

open Classical in
/-- **The record history lemma at one outcome**: the coins with the first block `xb`, against all,
at most `|K|^-6`. The sum goes over the classes of the words of the leaves of the cut entry, where
the driven probability is one (`prEvent_recDrivenRun_eq_of_ne`), and `LeafAlgebraRowsAllTapes`
bounds each class. -/
theorem tsum_recProb_le (adversary : ZeroKnowledgeAdversary) (i v : ℕ)
    (choice : CompletenessChoice) (state : adversary.State) (hvalid : choice.Valid)
    {level next : Level} {more : List Level}
    (hl : Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more)
    (hH : HistoryFactorization) (hQ : QueriesByTree) (hP : QueryPositions)
    (hS : DrivenProofSim) (hA : OpenedWordsAgreeCut)
    (hR : LeafAlgebraRowsAllTapes i) (xb : KeccakState) (s : Table KeccakState × ZkLog)
    (hinj : EdgesInj s.1.live) (q : HistData choice.shape × List Ev × Bool)
    (Q : List PublicEntry → Prop) :
    ∑' x, Pr{let y ← honestCoins choice.shape}[y = x] *
        (if RecordBlockEvent (level :: next :: more) choice.words i v xb q.2.1 x then
          recProb adversary i v choice state level (next :: more) s q Q x
        else 0) ≤
      ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹ * ∑' x, Pr{let y ← honestCoins choice.shape}[y = x] *
        recProb adversary i v choice state level (next :: more) s q Q x := by
  by_cases hex : ∃ x₁ ∈ support (honestCoins choice.shape),
      recProb adversary i v choice state level (next :: more) s q Q x₁ ≠ 0
  swap
  · push Not at hex
    refine le_of_eq_of_le (tsum_eq_zero_iff.mpr fun x ↦ ?_) zero_le
    by_cases hx : x ∈ support (honestCoins choice.shape)
    · rw [hex x hx]
      simp
    · rw [prEvent_eq_zero_of_not_mem_support _ hx, zero_mul]
  obtain ⟨x₁, hx₁, hR1⟩ := hex
  have hbranch := recBranch_of_real adversary i v choice state hvalid hl hH hQ hP hA hx₁ q Q s hR1
  set us := recCutPositions choice level (next :: more) i v q with hus
  let cls : LaneRandomness K × List SwitchRandomness → ℕ → List K := fun x r ↦
    if r ∈ us then
      leafWord choice.shape (level :: next :: more) (historyTape q.2.1) choice.words x i r
    else []
  let Dr : LaneRandomness K × List SwitchRandomness → ℝ≥0∞ := fun x ↦
    Pr{let z ← (simulateQ logImpl (recDrivenRun adversary i v choice state level (next :: more)
      x q.2.1)).run s}[z.1 = q ∧ Q (publicRecord z.2.2)]
  let A : LaneRandomness K × List SwitchRandomness → Prop := fun x ↦
    HistPrefix choice x q.1 q.2.1
  let Ψ : (ℕ → List K) → ℝ≥0∞ := fun w ↦
    if h : ∃ x₂ ∈ support (honestCoins choice.shape), cls x₂ = w ∧
      recProb adversary i v choice state level (next :: more) s q Q x₂ ≠ 0
    then Dr h.choose else 0
  have hRx : ∀ x ∈ support (honestCoins choice.shape),
      recProb adversary i v choice state level (next :: more) s q Q x =
        Ψ (cls x) * if A x then 1 else 0 := by
    intro x hx
    by_cases h : ∃ x₂ ∈ support (honestCoins choice.shape), cls x₂ = cls x ∧
        recProb adversary i v choice state level (next :: more) s q Q x₂ ≠ 0
    · have hΨ : Ψ (cls x) = Dr h.choose := dite_eq_left_of_eq_true (eq_true h)
      obtain ⟨hx₂, hcls, hne⟩ := h.choose_spec
      rw [hΨ]
      unfold recProb
      rw [prEvent_recRun_eq adversary i v choice state hvalid hl hH hx q Q s]
      by_cases hA' : A x
      · simp only [A] at hA'
        simp only [hA', ↓reduceIte, mul_one, A]
        refine prEvent_recDrivenRun_eq_of_ne adversary i v choice state hvalid hl hH hS hA hx₂ hx
          q Q s hinj hne hA' fun r hr ↦ ?_
        have hr' : r ∈ us := hr
        have := congrFun hcls r
        simp only [cls, hr', ↓reduceIte] at this
        exact this
      · simp only [A] at hA'
        simp only [hA', ↓reduceIte, mul_zero, A]
    · have hΨ : Ψ (cls x) = 0 := dite_eq_right_of_eq_false (eq_false h)
      rw [hΨ, zero_mul]
      by_contra hne
      exact h ⟨x, hx, rfl, hne⟩
  have hsum : ∀ F : LaneRandomness K × List SwitchRandomness → Prop,
      ∑' x, Pr{let y ← honestCoins choice.shape}[y = x] *
        (if F x then recProb adversary i v choice state level (next :: more) s q Q x else 0) =
      ∑' w, Ψ w * Pr{let x ← honestCoins choice.shape}[A x ∧ cls x = w ∧ F x] := by
    intro F
    rw [← tsum_class_mul]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ support (honestCoins choice.shape)
    · rw [hRx x hx]
    · simp [prEvent_eq_zero_of_not_mem_support _ hx]
  have e2 := hsum fun _ ↦ True
  simp only [↓reduceIte, and_true] at e2
  rw [hsum, e2, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun w ↦ ?_
  rw [mul_left_comm]
  gcongr
  by_cases hw : ∃ x₀, cls x₀ = w
  swap
  · push Not at hw
    exact (prEvent_eq_zero_of_forall_mem_support _ _ fun x _ h ↦ hw x h.2.1).trans_le zero_le
  obtain ⟨x₀, rfl⟩ := hw
  have hcls : ∀ x, cls x = cls x₀ ↔ ∀ r ∈ us,
      leafWord choice.shape (level :: next :: more) (historyTape q.2.1) choice.words x i
        r = cls x₀ r := by
    intro x
    refine ⟨fun h r hr ↦ by rw [← h]; simp only [cls, hr, ↓reduceIte], fun h ↦ funext fun r ↦ ?_⟩
    by_cases hr : r ∈ us
    · rw [← h r hr]
      simp only [cls, hr, ↓reduceIte]
    · simp only [cls, hr, ↓reduceIte]
  by_cases hLv : ∃ L, (level :: next :: more)[i]? = some L ∧ v < 2 ^ L.logDomain
  swap
  · refine (prEvent_eq_zero_of_forall_mem_support _ _ fun x _ h ↦ ?_).trans_le zero_le
    obtain ⟨L, hL, hvL, -⟩ := h.2.2
    exact hLv ⟨L, hL, hvL⟩
  obtain ⟨L, hL, hvL⟩ := hLv
  have hF : ∀ x, RecordBlockEvent (level :: next :: more) choice.words i v xb q.2.1 x ↔
      firstFeed ((leafWord choice.shape (level :: next :: more) (historyTape q.2.1)
        choice.words x i v).flatMap K.toBytes) = xb := by
    intro x
    refine ⟨fun ⟨L', _, _, h⟩ ↦ h, fun h ↦ ⟨L, hL, hvL, h⟩⟩
  rw [prEvent_congr_of_support _ (fun x ↦ A x ∧ cls x = cls x₀) (fun x ↦ A x ∧ ∀ r ∈ us,
      leafWord choice.shape (level :: next :: more) (historyTape q.2.1) choice.words x i
        r = cls x₀ r) fun x _ ↦ by rw [hcls],
    prEvent_congr_of_support _ _ (fun x ↦ A x ∧ (∀ r ∈ us, leafWord choice.shape
      (level :: next :: more) (historyTape q.2.1) choice.words x i r = cls x₀ r) ∧
      firstFeed ((leafWord choice.shape (level :: next :: more) (historyTape q.2.1)
        choice.words x i v).flatMap K.toBytes) = xb)
      fun x _ ↦ by rw [hcls, hF], mul_comm]
  simp only [A, HistPrefix]
  exact hR choice.shape hvalid level next more hl L hL choice.words (histClaims choice q.1)
    (historyTape q.2.1) q.2.1 us (cls x₀) v xb hvL hbranch

/-- **The record history lemma** (`RecordHistoryBound`) from the bridge statements: the record and
the flag of the cut game have the law of those of `recRun`, the sum over the honest coins goes over
the outcomes, and each outcome is bounded by `tsum_recProb_le`. -/
theorem recordHistoryBound_of_bridge (adversary : ZeroKnowledgeAdversary) (i : ℕ)
    (hH : HistoryFactorization) (hQ : QueriesByTree) (hP : QueryPositions)
    (hS : DrivenProofSim) (hA : OpenedWordsAgreeCut)
    (hR : LeafAlgebraRowsAllTapes i) : RecordHistoryBound adversary i := by
  classical
  intro choice state hvalid level next more hl s hinj _ v xb Q
  let R : LaneRandomness K × List SwitchRandomness →
      ZkComp (HistData choice.shape × List Ev × Bool) :=
    fun c ↦ recRun adversary i v choice state level (next :: more) c
  have hfib : ∀ (c : LaneRandomness K × List SwitchRandomness) (F : List Ev → Prop),
      Pr{let z ← (simulateQ logImpl (cutTailOn adversary i (some v) choice state c)).run s}[
        Q (publicRecord z.2.2) z.1.2.2 ∧ F z.1.2.1] =
      ∑' q : HistData choice.shape × List Ev × Bool, (if F q.2.1 then
        Pr{let z ← (simulateQ logImpl (R c)).run s}[z.1 = q ∧
          (fun rec ↦ Q rec q.2.2) (publicRecord z.2.2)] else 0) := by
    intro c F
    have h := (rec_cutTailOn_evalDistEq adversary i v choice state hvalid hl c s).prEvent_eq
      fun t ↦ Q t.2.2 t.2.1 ∧ F t.1
    rw [prEvent_map, prEvent_map] at h
    rw [h, prEvent_eq_tsum_fiber _ (·.1)]
    refine tsum_congr fun q ↦ ?_
    by_cases hF : F q.2.1
    · simp only [hF, ↓reduceIte]
      refine prEvent_congr_of_support _ _ _ fun z _ ↦ ?_
      exact ⟨fun ⟨hq, hQ', _⟩ ↦ ⟨hq, hq ▸ hQ'⟩, fun ⟨hq, hQ'⟩ ↦ ⟨hq, hq ▸ hQ', hq ▸ hF⟩⟩
    · simp only [hF, ↓reduceIte]
      exact prEvent_eq_zero_of_forall_mem_support _ _ fun z _ ⟨hq, _, hF'⟩ ↦ hF (hq ▸ hF')
  have hfib₀ : ∀ c, Pr{let z ← (simulateQ logImpl
      (cutTailOn adversary i (some v) choice state c)).run s}[Q (publicRecord z.2.2) z.1.2.2] =
      ∑' q : HistData choice.shape × List Ev × Bool, Pr{let z ← (simulateQ logImpl (R c)).run s}[
        z.1 = q ∧ (fun rec ↦ Q rec q.2.2) (publicRecord z.2.2)] := fun c ↦ by
    simpa using hfib c fun _ ↦ True
  calc _ = ∑' q : HistData choice.shape × List Ev × Bool, ∑' c,
        Pr{let y ← honestCoins choice.shape}[y = c] *
          (if RecordBlockEvent (level :: next :: more) choice.words i v xb q.2.1 c then
            Pr{let z ← (simulateQ logImpl (R c)).run s}[z.1 = q ∧
              (fun rec ↦ Q rec q.2.2) (publicRecord z.2.2)] else 0) := by
        rw [← tsum_comm]
        refine tsum_congr fun c ↦ ?_
        rw [ENNReal.tsum_mul_left]
        exact congrArg _ (hfib c fun g ↦
          RecordBlockEvent (level :: next :: more) choice.words i v xb g c)
    _ ≤ ∑' q : HistData choice.shape × List Ev × Bool, ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹ *
        ∑' c, Pr{let y ← honestCoins choice.shape}[y = c] *
          Pr{let z ← (simulateQ logImpl (R c)).run s}[z.1 = q ∧
            (fun rec ↦ Q rec q.2.2) (publicRecord z.2.2)] :=
        tsum_le_tsum fun q ↦ tsum_recProb_le adversary i v choice state hvalid hl hH hQ hP hS hA
          hR xb s hinj q fun rec ↦ Q rec q.2.2
    _ = _ := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        rw [← tsum_comm]
        refine tsum_congr fun c ↦ ?_
        rw [ENNReal.tsum_mul_left, hfib₀]

/-- **The record estimate from the bridge statements** and the algebra at tree `i`. -/
theorem recordEstimate_of_bridge (adversary : ZeroKnowledgeAdversary) (i : ℕ)
    (hH : HistoryFactorization) (hQ : QueriesByTree) (hP : QueryPositions)
    (hS : DrivenProofSim) (hA : OpenedWordsAgreeCut) (hB : FirstBlockOfWords)
    (hC : CutHoldsTree) (hN : CutNextInstall)
    (h : LeafAlgebraRowsAllTapes i) : RecordEstimate adversary i :=
  recordEstimate_of_history adversary i hN hB hC
    (recordHistoryBound_of_bridge adversary i hH hQ hP hS hA h)

end

end LeanPcs.Zk
