/-
  LeanPcs.Zk.Record.Block

  The first block of a leaf of the cut game as a function of the words and the coins.
-/

module

public import LeanPcs.Zk.Record.Factor
import LeanPcs.ToMathlib.List

/-!
# The first block of a leaf of the cut game

* `firstBlockOfWords`. On the support of the cut game on honest coins, from a log with no tree
  call, the first block of leaf `v` of tree `j` is in a tree of the levels, below its size, and is
  `firstFeed` of the bytes of `leafWord` on the tape of the history.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Prover LeanPcs
  LeanPcs.Prover LeanPcs.RpmVcv OracleComp OracleSpec Common
open scoped ENNReal

@[expose] public section


/-! ## The trees of the cut run -/

/-- **The tree calls of the added entries `new`** are trees of the shapes `shapes`, tree `m` the
calls of the leaf hashes of the word of `commits[m]`, committed at a prefix of `H`. -/
private def CutTrees (shapes : List (ℕ × ℕ)) (H : List Ev) (commits : List (List Ev × Word))
    (new : ZkLog) : Prop :=
  ∃ T : Trees, treeCalls new = (T.map List.flatten).flatten ∧ ShapedTrees T shapes ∧
    List.Forall₂ (fun t c ↦ c.1 <+: H ∧ ∀ v leaf, t[v]? = some leaf →
      ∃ ys, ys ≠ [] ∧ leaf = leafCalls ((c.2 v).flatMap K.toBytes) ys) T
      (commits.take T.length)

private theorem treeCalls_append_of_plain {l₁ : ZkLog} (h : Plain l₁) (l₂ : ZkLog) :
    treeCalls (l₁ ++ l₂) = treeCalls l₂ := by
  rw [show treeCalls (l₁ ++ l₂) = treeCalls l₁ ++ treeCalls l₂ from List.filterMap_append, h.1,
    List.nil_append]

private theorem cutTrees_of_treeCalls {shapes : List (ℕ × ℕ)} {H : List Ev}
    {commits : List (List Ev × Word)} {new : ZkLog} (h : treeCalls new = []) :
    CutTrees shapes H commits new :=
  ⟨[], h, .nil, .nil⟩

private theorem cutTrees_plain_append {shapes : List (ℕ × ℕ)} {H : List Ev}
    {commits : List (List Ev × Word)} {l₁ l₂ : ZkLog} (h₁ : Plain l₁)
    (h₂ : CutTrees shapes H commits l₂) : CutTrees shapes H commits (l₁ ++ l₂) := by
  obtain ⟨T, hT, h⟩ := h₂
  exact ⟨T, by rw [treeCalls_append_of_plain h₁, hT], h⟩

private theorem cutTrees_append_plain {shapes : List (ℕ × ℕ)} {H : List Ev}
    {commits : List (List Ev × Word)} {l₁ l₂ : ZkLog} (h₁ : CutTrees shapes H commits l₁)
    (h₂ : Plain l₂) : CutTrees shapes H commits (l₁ ++ l₂) := by
  obtain ⟨T, hT, h⟩ := h₁
  refine ⟨T, ?_, h⟩
  rw [show treeCalls (l₁ ++ l₂) = treeCalls l₁ ++ treeCalls l₂ from List.filterMap_append, hT,
    h₂.1, List.append_nil]

/-- A log whose operations are installations has no tree call. -/
private theorem treeCalls_eq_nil_of_forall_install {l : ZkLog}
    (h : ∀ op ∈ l.map Sigma.fst, ∃ x y, op = .install x y) : treeCalls l = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun e he ↦ ?_
  obtain ⟨x, y, hxy⟩ := h _ (List.mem_map_of_mem he)
  obtain ⟨op, a⟩ := e
  dsimp only at hxy
  subst hxy
  rfl

namespace LogsAs

variable {γ δ : Type}

/-- The installations of leaves make no tree call. -/
theorem installs_treeCalls (edges : List (List (KeccakState × KeccakState)))
    (l : List ℕ) :
    LogsAs (l.forM fun w ↦ (edges.getD w []).reverse.forM fun (x, y) ↦
      discard (Zk.zkAsk (.install x y))) fun _ new ↦ treeCalls new = [] :=
  (forM_ops (fun v ↦ installLeaf _) l).mono fun _ _ h ↦
    treeCalls_eq_nil_of_forall_install fun op hop ↦ by
      rw [h] at hop
      simp only [List.mem_flatMap, List.mem_map, List.mem_reverse] at hop
      obtain ⟨_, _, e, _, rfl⟩ := hop
      exact ⟨_, _, rfl⟩

private theorem cut_plain_bind {g : ZkComp γ} {f : γ → ZkComp δ}
    {shapes : List (ℕ × ℕ)} {H : δ → List Ev} {C : δ → List (List Ev × Word)}
    (hg : LogsAs g fun _ ↦ Plain) (hf : ∀ x, LogsAs (f x) fun r ↦ CutTrees shapes (H r) (C r)) :
    LogsAs (g >>= f) fun r ↦ CutTrees shapes (H r) (C r) :=
  (hg.bind hf).mono fun _ _ ⟨_, _, _, h, h₁, h₂⟩ ↦ h ▸ cutTrees_plain_append h₁ h₂

end LogsAs

/-- The leaves of a tree of the word `W`. -/
private theorem leaf_of_forall₂ {W : Word} {height : ℕ}
    {calls : List (List (KeccakState × KeccakState))}
    (hf : List.Forall₂ (fun v c ↦ ∃ ys, ys.length = ((W v).flatMap K.toBytes).length / rate + 1 ∧
      c = leafCalls ((W v).flatMap K.toBytes) ys) (List.range (2 ^ height)) calls)
    {v : ℕ} {leaf : List (KeccakState × KeccakState)} (h : calls[v]? = some leaf) :
    ∃ ys, ys ≠ [] ∧ leaf = leafCalls ((W v).flatMap K.toBytes) ys := by
  have hlen : calls.length = 2 ^ height := by simpa using hf.length_eq.symm
  obtain ⟨hv, rfl⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨ys, hys, hc⟩ := (List.forall₂_iff_get.mp hf).2 v (by simpa [hlen] using hv) hv
  simp only [List.get_eq_getElem, List.getElem_range] at hc
  exact ⟨ys, List.ne_nil_of_length_pos (by rw [hys]; exact Nat.succ_pos _), hc⟩

namespace LogsAs

variable {α β : Type}

/-- **The trees of the cut run of the prover's program `S` against the verifier's program `P`** have
the shapes of the commitments of `P`, and tree `m` holds the word of commitment `m` of
`causalCommits` on the tape of the history of the run, committed at a prefix of it. -/
private theorem zkRunCut_cutTrees (i : ℕ) (vo : Option ℕ) (stop : List E → Bool) (fuel : ℕ) :
    ∀ (P : PcsProgram α) (S : Script β) (sp : Sponge) (samples : List E)
      (cs : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ)) (csE : Complete.Commits)
      (h : List Ev) (shapes : List (ℕ × ℕ)),
      CommitShapes shapes P → CommitRows (shapes.map Prod.snd) S →
      (∀ τ, AgreesWith τ samples → Meets (onTape τ) S P csE h) →
      sampleCount h = samples.length →
      List.Forall₂ (fun e c ↦ e.1.1.height = c.1 ∧ e.1.1.word = c.2.2) cs csE →
      LogsAs (zkRunCut i vo stop fuel P (some S) sp samples cs) fun r ↦ CutTrees shapes
        (h ++ r.2.1) (causalCommits (onTape (historyTape (h ++ r.2.1))) S P csE h)
  | .ret _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    (pure _).mono fun _ _ ⟨_, hn⟩ ↦ cutTrees_of_treeCalls (by rw [hn]; rfl)
  | .fail, _, _, _, _, _, _, _, _, _, _, _, _ =>
    (pure _).mono fun _ _ ⟨_, hn⟩ ↦ cutTrees_of_treeCalls (by rw [hn]; rfl)
  | .read k, S, sp, samples, cs, csE, h, shapes, hP, hS, hM, hh, hcs => by
    have hM0 := hM _ (agreesWith_getD samples)
    cases S with
    | send x k₀ =>
      refine cut_plain_bind (absorb_zkCall _ _ _) fun sp' ↦ ((zkRunCut_cutTrees i vo stop fuel
        (k x) k₀ sp' samples cs csE (h ++ [Ev.read x]) shapes (hP x) hS (fun τ hτ ↦ hM τ hτ)
        (by rw [sampleCount_append_single]; simpa [sampleCount] using hh) hcs).bind
          fun _ ↦ pure _).mono ?_
      rintro _ _ ⟨r, l₁, _, rfl, h₁, rfl, rfl⟩
      simpa [causalCommits, Script.msgOf] using h₁
    | _ => simp [Meets] at hM0
  | .sample k, S, sp, samples, cs, csE, h, shapes, hP, hS, hM, hh, hcs => by
    have hM0 := hM _ (agreesWith_getD samples)
    cases S with
    | sample k₀ =>
      refine cut_plain_bind (squeeze_zkCall _) fun r ↦ ?_
      split
      · exact (pure _).mono fun _ _ ⟨_, hn⟩ ↦ cutTrees_of_treeCalls (by rw [hn]; rfl)
      · have ih := zkRunCut_cutTrees i vo stop fuel (k r.1) (k₀ r.1) r.2 (samples ++ [r.1]) cs
          csE (h ++ [Ev.sample r.1]) shapes (hP _) (hS _) (fun τ hτ ↦ ?_) (by
            rw [sampleCount_append_single]; simp [sampleCount, hh]) hcs
        · refine (ih.bind fun _ ↦ pure _).mono ?_
          rintro _ _ ⟨t, l₁, _, rfl, h₁, rfl, rfl⟩
          have hc : onTape (historyTape (h ++ Ev.sample r.1 :: t.2.1)) h = r.1 :=
            historyTape_sample h t.2.1 r.1
          simp only [List.append_nil, causalCommits, hc]
          simpa using h₁
        · have hτ' : AgreesWith τ samples := fun q hq ↦ by
            rw [hτ q (by simp; omega)]
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hq]
          have hc : onTape τ h = r.1 := by
            rw [onTape, hh, hτ _ (by simp)]
            simp [List.getD_eq_getElem?_getD]
          have := hM τ hτ'
          simp only [Meets, hc] at this
          exact this
    | _ => simp [Meets] at hM0
  | .grind bits k, S, sp, samples, cs, csE, h, shapes, hP, hS, hM, hh, hcs => by
    have hM0 := hM _ (agreesWith_getD samples)
    cases S with
    | grind k₀ =>
      refine cut_plain_bind (findNonceM_zkCall _ _ _) fun on ↦ ?_
      rcases on with _ | n
      · exact (pure _).mono fun _ _ ⟨_, hn⟩ ↦ cutTrees_of_treeCalls (by rw [hn]; rfl)
      · refine cut_plain_bind (absorbNonce_zkCall _ _) fun r ↦ ((zkRunCut_cutTrees i vo stop fuel
          k k₀ r.2 samples cs csE h shapes hP hS hM hh hcs).bind
            fun _ ↦ pure _).mono ?_
        rintro _ _ ⟨t, l₁, _, rfl, h₁, rfl, rfl⟩
        simpa [causalCommits] using h₁
    | _ => simp [Meets] at hM0
  | .commit ht w row k, S, sp, samples, cs, csE, h, shapes, hP, hS, hM, hh, hcs => by
    have hM0 := hM _ (agreesWith_getD samples)
    cases S with
    | commit W k₀ =>
      rcases shapes with _ | ⟨⟨sh, sw⟩, shapes⟩
      · exact hP.elim
      obtain ⟨hsh, hP⟩ := hP
      dsimp only at hsh
      subst sh
      obtain ⟨hrows, hS⟩ := hS
      simp only [zkRunCut, Script.wordOf, Script.afterCommit]
      refine ((reservedTree _ _).bind fun p ↦ (?_ : LogsAs _ fun r new ↦
        p.1.height = ht ∧ p.1.word = W → CutTrees shapes (h ++ r.2.1)
          (causalCommits (onTape (historyTape (h ++ r.2.1))) k₀ k (csE ++ [(ht, w, W)]) h)
            new)).mono ?_
      · by_cases hp : p.1.height = ht ∧ p.1.word = W
        · have ih := fun sp1 ↦ zkRunCut_cutTrees i vo stop fuel k k₀ sp1 samples (cs ++ [(p, row)])
            (csE ++ [(ht, w, W)]) h shapes hP hS (fun τ hτ ↦ hM τ hτ) hh
            (List.rel_append hcs (.cons hp .nil))
          exact (cut_plain_bind (absorb_zkCall _ _ _) fun _ ↦ cut_plain_bind
            (absorb_zkCall _ _ _) fun sp1 ↦ ((ih sp1).bind fun _ ↦ pure _).mono
              fun _ _ ⟨_, _, _, h', h₁, hb, hn⟩ ↦ by rw [h', hn, hb, List.append_nil]; exact h₁
            ).mono fun _ _ hn _ ↦ hn
        · exact (LogsAs.all _).mono fun _ _ _ hp' ↦ absurd hp' hp
      · rintro r _ ⟨p, _, l₂, rfl, ⟨hph, hpw, calls, parents, hp, rfl, hplain, hf⟩, h₂⟩
        obtain ⟨T, hT, hsh, hw⟩ := h₂ ⟨hph, hpw⟩
        refine ⟨calls :: T, ?_, ?_, ?_⟩
        · rw [List.append_assoc, show treeCalls (calls.flatten.map reserveEntry ++
            (parents ++ l₂)) = treeCalls (calls.flatten.map reserveEntry) ++
              treeCalls (parents ++ l₂) from List.filterMap_append,
            treeCalls_map_reserveEntry, treeCalls_append_of_plain hplain, hT]
          simp
        · simp only [ShapedTrees, List.length_cons, List.take_succ_cons]
          refine .cons ⟨by simpa using hf.length_eq.symm, fun c hc ↦ ?_⟩ hsh
          obtain ⟨v, -, ys, hys, rfl⟩ := List.exists_of_forall₂_mem hf hc
          rw [leafCalls, length_absorbCalls _ _ _ _ hys, length_flatMap_toBytes, hrows]
        · simp only [causalCommits, List.length_cons, List.take_succ_cons]
          exact .cons ⟨List.prefix_append _ _, fun v leaf hv ↦ leaf_of_forall₂ hf hv⟩ hw
    | _ => simp [Meets] at hM0
  | .query j ps _ k, S, sp, samples, cs, csE, h, shapes, hP, hS, hM, hh, hcs => by
    have hM0 := hM _ (agreesWith_getD samples)
    cases S with
    | query k₀ =>
      simp only [zkRunCut]
      split
      · exact (pure _).mono fun _ _ ⟨_, hn⟩ ↦ cutTrees_of_treeCalls (by rw [hn]; rfl)
      · next tree edges row hj =>
        split
        · exact ((installs_treeCalls _ _).bind fun _ ↦ pure _).mono
            fun _ _ ⟨_, _, _, h', h₁, _, h₂⟩ ↦ cutTrees_of_treeCalls (by
              rw [h', h₂, List.append_nil, h₁])
        · have hans := answerOf_of_getElem? hcs hj ps
          have ih := zkRunCut_cutTrees i vo stop fuel _ (k₀ _) sp samples cs csE
            (h ++ [Ev.query (ps.map fun q ↦ tree.word (q % 2 ^ tree.height))]) shapes (hP _)
            (hS _) (fun τ hτ ↦ hM τ hτ _ hans) (by
              rw [sampleCount_append_single]; simpa [sampleCount] using hh) hcs
          refine ((installs_treeCalls _ _).bind fun _ ↦ ih.bind fun _ ↦ pure _).mono ?_
          rintro _ _ ⟨_, l₁, _, rfl, h₁, t, l₂, _, rfl, h₂, rfl, rfl⟩
          obtain ⟨T, hT, h₂⟩ := h₂
          refine ⟨T, by rw [List.append_nil, show treeCalls (l₁ ++ l₂) = treeCalls l₁ ++
            treeCalls l₂ from List.filterMap_append, h₁, List.nil_append, hT], ?_⟩
          simpa [causalCommits, hans] using h₂
    | _ => simp [Meets] at hM0

/-- **The trees of the cut opening** have the shapes of the levels after `0`, and tree `m` holds
the word of commitment `m` of the honest opening on the tape of the history, for claims of the
run. -/
private theorem zkOpenCut_cutTrees {shape : Shape} {level next : Level}
    {more : List Level} (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: more)
    (i : ℕ) (vo : Option ℕ)
    (s : Committed shape) (edges : List (List (KeccakState × KeccakState)))
    (point : Vector E shape.n) (coins : List SwitchRandomness) (fuel : ℕ)
    (hheight : s.tree.height = level.logDomain)
    (hword : s.tree.word = level0Word shape level s.words s.randomness)
    (hx : (s.randomness, coins) ∈ support (honestCoins shape)) :
    LogsAs (zkOpenCut i vo s edges point coins fuel) fun r new ↦
      ∃ claims : List (List E × E), CutTrees (levelShapes (next :: more)) r.2.1
      (causalCommits (onTape (historyTape r.2.1))
        (Model.Prover.proveWhir (level :: next :: more)
          (Model.Prover.levelLanes level s.words.toArray s.randomness) claims coins)
        (Model.whirLevels 0 (level :: next :: more) (Model.inputClaim level claims))
        [level0Commit shape level (Model.Prover.levelLanes level s.words.toArray s.randomness)]
        []) new := by
  have hcoins : CoinsShaped (level :: next :: more) coins := hl ▸ coinsShaped_of_mem_support hx
  unfold zkOpenCut
  split
  · next hvalid =>
    have hprog : ∀ q, Model.verifyWhir shape s.commitment (s.claimAt point) q =
        Model.whirLevels 0 (level :: next :: more) (Model.inputClaim level
          [(point.toList, (s.claimAt point).value), (q.1, s.commitment.oodValues.1),
            (q.2, s.commitment.oodValues.2)]) := fun q ↦ by
      unfold Model.verifyWhir
      rw [hl]
      rfl
    rw [hl]
    refine ((oodPointsWith_zkCall _ _).bind fun q ↦ (?_ : LogsAs _ fun r new ↦
      CutTrees (levelShapes (next :: more)) r.2.1 (causalCommits (onTape (historyTape r.2.1))
        (Model.Prover.proveWhir (level :: next :: more)
          (Model.Prover.levelLanes level s.words.toArray s.randomness)
          [(point.toList, (s.claimAt point).value), (q.1, s.commitment.oodValues.1),
            (q.2, s.commitment.oodValues.2)] coins)
        (Model.verifyWhir shape s.commitment (s.claimAt point) q)
        [level0Commit shape level (Model.Prover.levelLanes level s.words.toArray s.randomness)]
        []) new)).mono fun _ _ ⟨q, _, _, h, h₁, h₂⟩ ↦ ⟨_, by
          rw [← hprog q]
          exact h ▸ cutTrees_plain_append h₁ h₂⟩
    obtain ⟨z0, z1⟩ := q
    refine cut_plain_bind (claimSeedWith_zkCall _ _ _) fun seed ↦ ?_
    have hrun := zkRunCut_cutTrees i vo (badBetas (level :: next :: more)) fuel
      (Model.verifyWhir shape s.commitment (s.claimAt point) (z0, z1))
      (Model.Prover.proveWhir (level :: next :: more)
        (Model.Prover.levelLanes level s.words.toArray s.randomness)
        [(point.toList, (s.claimAt point).value), (z0, s.commitment.oodValues.1),
          (z1, s.commitment.oodValues.2)] coins) ⟨seed, [], none⟩ []
      [((s.tree, edges), shape.lanes)]
      [level0Commit shape level (Model.Prover.levelLanes level s.words.toArray s.randomness)] []
      (levelShapes (next :: more)) (commitShapes_verifyWhir hl _ _ _)
      (commitRows_proveWhir _ _ _ _ _ hcoins)
      (fun τ _ ↦ by
        unfold Model.verifyWhir
        rw [hl]
        exact openMeets hvalid level (next :: more) hl τ _ s.words (s.randomness, coins) hx) rfl
      (.cons ⟨hheight, hword⟩ .nil)
    refine (hrun.bind fun t ↦ (?_ : LogsAs _ fun r new ↦ r.2.1 = t.2.1 ∧ Plain new)).mono ?_
    · split
      · exact (pure _).mono fun _ _ ⟨hb, hn⟩ ↦ ⟨by rw [hb], hn ▸ ⟨rfl, rfl⟩⟩
      · split
        · exact (pure _).mono fun _ _ ⟨hb, hn⟩ ↦ ⟨by rw [hb], hn ▸ ⟨rfl, rfl⟩⟩
        · refine ((run_zkCall _ _).bind fun r' ↦ (?_ : LogsAs _ fun r new ↦
            r.2.1 = t.2.1 ∧ Plain new)).mono fun _ _ ⟨_, _, _, h, h₁, hb, h₂⟩ ↦
              ⟨hb, h ▸ plain_append.mpr ⟨h₁, h₂⟩⟩
          rcases r' with _ | ⟨betas, _⟩
          · exact (pure _).mono fun _ _ ⟨hb, hn⟩ ↦ ⟨by rw [hb], hn ▸ ⟨rfl, rfl⟩⟩
          · exact (pure _).mono fun _ _ ⟨hb, hn⟩ ↦ ⟨by rw [hb], hn ▸ ⟨rfl, rfl⟩⟩
    · rintro _ _ ⟨t, l₁, l₂, rfl, h₁, h₂, h₃⟩
      rw [h₂]
      simpa using cutTrees_append_plain h₁ h₃
  · exact (pure _).mono fun _ _ ⟨_, hn⟩ ↦ ⟨[], cutTrees_of_treeCalls (by rw [hn]; rfl)⟩

/-- **The words of the honest opening of the cut game** along the history `H`. They are none, or
the words of `causalCommits` on the tape of `H` for claims. -/
private def OpenCommits (shape : Shape) (level next : Level)
    (more : List Level) (words : Vector K (2 ^ shape.n))
    (c : LaneRandomness K × List SwitchRandomness) (H : List Ev)
    (commits : List (List Ev × Word)) : Prop :=
  commits = [] ∨ ∃ claims : List (List E × E), commits = causalCommits (onTape (historyTape H))
      (Model.Prover.proveWhir (level :: next :: more)
        (Model.Prover.levelLanes level words.toArray c.1) claims c.2)
      (Model.whirLevels 0 (level :: next :: more) (Model.inputClaim level claims))
      [level0Commit shape level (Model.Prover.levelLanes level words.toArray c.1)] []

/-- **The trees of the cut game on the coins `c`** are the tree of level `0`, then trees of the
shapes of the levels after it that hold the words of the honest opening. -/
private theorem cutTailOn_cutTrees (adversary : ZeroKnowledgeAdversary) (i : ℕ)
    (vo : Option ℕ) (choice : CompletenessChoice) (state : adversary.State) {level next : Level}
    {more : List Level}
    (hl : Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more)
    (hgood : choice.shape.Valid)
    {c : LaneRandomness K × List SwitchRandomness} (hc : c ∈ support (honestCoins choice.shape)) :
    LogsAs (cutTailOn adversary i vo choice state c) fun r new ↦
      ∃ (t₀ : List (List (KeccakState × KeccakState))) (l : ZkLog), treeCalls new =
      t₀.flatten ++ treeCalls l ∧ (t₀.length = 2 ^ level.logDomain ∧
        ∀ leaf ∈ t₀, leaf.length = 8 * 2 ^ level.fold / rate + 1) ∧ ∃ commits,
      CutTrees (levelShapes (next :: more)) r.2.1 commits l ∧
        OpenCommits choice.shape level next more choice.words c r.2.1 commits := by
  unfold cutTailOn
  refine (bind_cond (A := fun commit ↦ ∀ x ∈ commit, x.1.words = choice.words ∧
      x.1.randomness = c.1 ∧ x.1.tree.height = level.logDomain ∧
        x.1.tree.word = level0Word choice.shape level choice.words c.1)
    (R := fun l ↦ ∃ t₀ : List (List (KeccakState × KeccakState)), treeCalls l = t₀.flatten ∧
      t₀.length = 2 ^ level.logDomain ∧ ∀ leaf ∈ t₀, leaf.length = 8 * 2 ^ level.fold / rate + 1)
    ((zkCommit_shapedTree hl _ _ hgood).mono fun _ _ ⟨h₁, h₂⟩ ↦ ⟨h₁, ?_⟩)
      fun commit hcommit ↦
      (?_ : LogsAs _ fun (r : (Bool × Shape) × List Ev × Bool) new ↦ ∃ commits,
        CutTrees (levelShapes (next :: more)) r.2.1 commits new ∧
          OpenCommits choice.shape level next more choice.words c r.2.1 commits)).mono
    fun _ _ ⟨l₁, l₂, h, ⟨t₀, h₀, hs₀⟩, h₂⟩ ↦ ⟨t₀, l₂, by
      rw [h, show treeCalls (l₁ ++ l₂) = treeCalls l₁ ++ treeCalls l₂ from List.filterMap_append,
        h₀], hs₀, h₂⟩
  · obtain ⟨t, hs, hshape, -⟩ := h₂ []
    obtain ⟨T, hT, htc, -⟩ := hs.treeCalls_eq
    obtain rfl : T = [t] := by simpa using hT.symm
    exact ⟨t, by simpa using htc, hshape⟩
  refine ((toZkComp _).bind fun ps ↦ (?_ : LogsAs _ fun (r : (Bool × Shape) × List Ev × Bool) new ↦
    ∃ commits, CutTrees (levelShapes (next :: more)) r.2.1 commits new ∧
      OpenCommits choice.shape level next more choice.words c r.2.1 commits)).mono
    fun _ _ ⟨_, _, _, h, h₁, commits, h₂, h₃⟩ ↦ ⟨commits, h ▸ cutTrees_plain_append h₁ h₂, h₃⟩
  obtain ⟨point, state'⟩ := ps
  dsimp only
  have hend : ∀ t : Option Proof × List Ev × Bool,
      LogsAs (if t.2.2 then (Pure.pure ((false, choice.shape), t.2.1, true) :
        ZkComp ((Bool × Shape) × List Ev × Bool)) else do
          let bit ← Zk.toZkComp (adversary.distinguish state' t.1)
          Pure.pure ((bit, choice.shape), t.2.1, false))
        fun r new ↦ r.2.1 = t.2.1 ∧ Plain new := fun t ↦ by
    split
    · exact (pure _).mono fun _ _ ⟨hb, hn⟩ ↦ ⟨by rw [hb], hn ▸ ⟨rfl, rfl⟩⟩
    · exact ((toZkComp _).bind fun _ ↦ pure _).mono fun _ _ ⟨_, _, _, h, h₁, hb, h₂⟩ ↦
        ⟨by rw [hb], by rw [h, h₂, List.append_nil]; exact h₁⟩
  rcases commit with _ | ⟨committed, edges⟩
  · refine ((pure _).bind hend).mono fun _ _ ⟨_, _, _, h, ⟨hb, h₁⟩, h₂, h₃⟩ ↦ ⟨[], ?_, .inl rfl⟩
    exact cutTrees_of_treeCalls (by rw [h, h₁, List.nil_append]; exact h₃.1)
  · obtain ⟨hw, hr, hheight, hword⟩ := hcommit _ rfl
    refine ((zkOpenCut_cutTrees hl i vo committed edges point c.2 _ hheight
      (by rw [hword, hw, hr]) (by rw [hr]; exact hc)).bind hend).mono ?_
    rintro _ _ ⟨t, l₁, l₂, rfl, ⟨claims, h₁⟩, h₂, h₃⟩
    refine ⟨_, cutTrees_append_plain (h₂ ▸ h₁) h₃, .inr ⟨claims, ?_⟩⟩
    rw [h₂, hw, hr]

end LogsAs

/-! ## The first block of a leaf -/

/-- A first block of leaf `v` of tree `j` is in a tree of the levels, below its size. -/
private theorem level_of_firstBlock {shape : Shape} {levels : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = levels)
    {log : ZkLog} {j v : ℕ} {x : KeccakState}
    (hx : firstBlock shape log j v = some x) : ∃ L, levels[j]? = some L ∧ v < 2 ^ L.logDomain := by
  simp only [firstBlock, blockInput, treeCallAt, treeShapes, hl, List.getElem?_map,
    List.getElem?_zipIdx] at hx
  rcases hL : levels[j]? with _ | L
  · simp [hL] at hx
  · refine ⟨L, rfl, ?_⟩
    by_contra hv
    simp [hL, hv] at hx

/-- **The first block of a leaf is that of its word** (`FirstBlockOfWords`). Tree `0` follows
from `tree0_of_mem_support`, a later tree from the walk of the cut game and `tailLeaf_of_commit`
on the tape of the history. -/
theorem firstBlockOfWords : FirstBlockOfWords := by
  intro adversary i vo choice state level next more hl c hc s hs hgood z hz j v x hx
  obtain ⟨L, hL, hv⟩ := level_of_firstBlock hl hx
  refine ⟨L, hL, hv, ?_⟩
  rcases j with _ | m
  · obtain rfl : level = L := by simpa using hL
    have h0 := (tree0_of_mem_support hl choice.words c.1 hgood hs hz v).2
    simp only [h0, hv, ↓reduceIte] at hx
    exact Option.some.inj hx
  obtain ⟨new, hnew, t₀, l, htc, hs₀, commits, ⟨T, hT, hsh, hw⟩, hcm⟩ :=
    LogsAs.cutTailOn_cutTrees adversary i vo choice state hl hgood hc s.1 s.2 z hz
  have hcalls : treeCalls z.2.2 = ((t₀ :: T).map List.flatten).flatten := by
    rw [hnew, show treeCalls (s.2 ++ new) = treeCalls s.2 ++ treeCalls new from
      List.filterMap_append, hs, htc, hT]
    simp
  have hshape : List.Forall₂ (fun t s ↦ t.length = 2 ^ s.1 ∧ ∀ c ∈ t, c.length = s.2) (t₀ :: T)
      ((treeShapes choice.shape).take (t₀ :: T).length) := by
    rw [treeShapes_eq, ← List.map_take]
    refine List.forall₂_map_right_iff.mpr ?_
    simp only [gameShapes, hl, List.length_cons, List.take_succ_cons]
    exact .cons hs₀ hsh
  rw [firstBlock, blockInput, hcalls, treeCallAt_flatten hshape] at hx
  simp only [List.getElem?_cons_succ] at hx
  rcases ht : T[m]? with _ | t
  · simp [ht] at hx
  rcases hleaf : t[v]? with _ | leaf
  · simp [ht, hleaf] at hx
  obtain ⟨cm, hcm', hg, hcontent⟩ := List.Forall₂.exists_getElem? hw ht
  obtain ⟨ys, hys, rfl⟩ := hcontent v leaf hleaf
  have hx' : firstFeed ((cm.2 v).flatMap K.toBytes) = x := by
    have h := getElem?_zero_leafCalls ((cm.2 v).flatMap K.toBytes) hys
    simp only [ht, hleaf, Option.bind_some] at hx
    rw [h] at hx
    exact Option.some.inj hx
  simp only [List.getElem?_take] at hcm'
  split_ifs at hcm'
  rcases hcm with rfl | ⟨claims, rfl⟩
  · simp at hcm'
  have hL' : (next :: more)[m]? = some L := by simpa using hL
  have hW := tailLeaf_of_commit hgood hl claims choice.words
    (onTape (historyTape z.1.2.1)) (fun τ _ _ _ htape ↦ honestCoins_shaped hl hc τ htape)
    (j := m) (g := cm.1) (W := cm.2) hcm' hg hL' hv
  rw [tapeAlong_historyTape_of_prefix (List.prefix_refl _)] at hW
  simp only [leafWord, List.tail_cons, hL']
  rw [← hW, hx']

end

end LeanPcs.Zk
