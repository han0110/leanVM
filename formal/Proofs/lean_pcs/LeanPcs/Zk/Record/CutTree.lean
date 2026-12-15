/-
  LeanPcs.Zk.Record.CutTree

  A stopped cut of the cut game holds the tree calls of the trees up to the cut.
-/

module

public import LeanPcs.Zk.Record.Block
import LeanPcs.ToMathlib.List

/-!
# A stopped cut holds its trees

* `cutHoldsTree`. On the support of the cut game on honest coins, from a log with no tree call,
  a run that stopped at the cut of commitment `i` has made every tree call of trees `0` to `i`.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Prover LeanPcs
  LeanPcs.Prover LeanPcs.RpmVcv OracleComp OracleSpec Common
open scoped ENNReal

@[expose] public section


/-! ## The trees of a stopped cut -/

/-- **The tree calls of the added entries `new`** are trees of the shapes `shapes`, more than
`i - k` of them. -/
private def StopTrees (i k : ℕ) (shapes : List (ℕ × ℕ)) (new : ZkLog) : Prop :=
  ∃ T : Trees, treeCalls new = (T.map List.flatten).flatten ∧ ShapedTrees T shapes ∧
    i < k + T.length

private theorem stopTrees_nil_append {i k : ℕ} {shapes : List (ℕ × ℕ)} {l₁ l₂ : ZkLog}
    (h₁ : treeCalls l₁ = []) (h₂ : StopTrees i k shapes l₂) : StopTrees i k shapes (l₁ ++ l₂) := by
  obtain ⟨T, hT, h⟩ := h₂
  refine ⟨T, ?_, h⟩
  rw [show treeCalls (l₁ ++ l₂) = treeCalls l₁ ++ treeCalls l₂ from List.filterMap_append, h₁,
    List.nil_append, hT]

private theorem stopTrees_append_nil {i k : ℕ} {shapes : List (ℕ × ℕ)} {l₁ l₂ : ZkLog}
    (h₁ : StopTrees i k shapes l₁) (h₂ : treeCalls l₂ = []) :
    StopTrees i k shapes (l₁ ++ l₂) := by
  obtain ⟨T, hT, h⟩ := h₁
  refine ⟨T, ?_, h⟩
  rw [show treeCalls (l₁ ++ l₂) = treeCalls l₁ ++ treeCalls l₂ from List.filterMap_append, hT,
    h₂, List.append_nil]

namespace LogsAs

variable {α β γ δ : Type}

private theorem stop_plain_bind {g : ZkComp γ} {f : γ → ZkComp δ} {Q : δ → ZkLog → Prop}
    (hg : LogsAs g fun _ ↦ Plain) (hf : ∀ x, LogsAs (f x) Q)
    (hQ : ∀ {r l₁ l₂}, Plain l₁ → Q r l₂ → Q r (l₁ ++ l₂)) : LogsAs (g >>= f) Q :=
  (hg.bind hf).mono fun _ _ ⟨_, _, _, h, h₁, h₂⟩ ↦ h ▸ hQ h₁ h₂

/-- **A stopped cut run of the prover's program `S` against the verifier's program `P`** has made
trees of the shapes of the commitments of `P`, more than `i` with the trees `cs`. -/
private theorem zkRunCut_stopTrees (i : ℕ) (vo : Option ℕ) (stop : List E → Bool) (fuel : ℕ) :
    ∀ (P : PcsProgram α) (S : Script β) (sp : Sponge) (samples : List E)
      (cs : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ)) (csE : Complete.Commits)
      (h : List Ev) (shapes : List (ℕ × ℕ)),
      CommitShapes shapes P → CommitRows (shapes.map Prod.snd) S →
      (∀ τ, AgreesWith τ samples → Meets (onTape τ) S P csE h) →
      sampleCount h = samples.length →
      List.Forall₂ (fun e c ↦ e.1.1.height = c.1 ∧ e.1.1.word = c.2.2) cs csE →
      LogsAs (zkRunCut i vo stop fuel P (some S) sp samples cs) fun r new ↦
        r.2.2 = true → StopTrees i cs.length shapes new
  | .ret _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    (pure _).mono fun _ _ ⟨hb, _⟩ hs ↦ by simp [hb] at hs
  | .fail, _, _, _, _, _, _, _, _, _, _, _, _ =>
    (pure _).mono fun _ _ ⟨hb, _⟩ hs ↦ by simp [hb] at hs
  | .read k, S, sp, samples, cs, csE, h, shapes, hP, hS, hM, hh, hcs => by
    have hM0 := hM _ (agreesWith_getD samples)
    cases S with
    | send x k₀ =>
      refine stop_plain_bind (absorb_zkCall _ _ _) (fun sp' ↦ ((zkRunCut_stopTrees i vo stop fuel
        (k x) k₀ sp' samples cs csE (h ++ [Ev.read x]) shapes (hP x) hS (fun τ hτ ↦ hM τ hτ)
        (by rw [sampleCount_append_single]; simpa [sampleCount] using hh) hcs).bind
          fun _ ↦ pure _).mono ?_) fun h₁ h₂ hs ↦ stopTrees_nil_append h₁.1 (h₂ hs)
      rintro _ _ ⟨r, l₁, _, rfl, h₁, rfl, rfl⟩ hs
      simpa using h₁ hs
    | _ => simp [Meets] at hM0
  | .sample k, S, sp, samples, cs, csE, h, shapes, hP, hS, hM, hh, hcs => by
    have hM0 := hM _ (agreesWith_getD samples)
    cases S with
    | sample k₀ =>
      refine stop_plain_bind (squeeze_zkCall _) (fun r ↦ ?_) fun h₁ h₂ hs ↦
        stopTrees_nil_append h₁.1 (h₂ hs)
      split
      · exact (pure _).mono fun _ _ ⟨hb, _⟩ hs ↦ by simp [hb] at hs
      · have ih := zkRunCut_stopTrees i vo stop fuel (k r.1) (k₀ r.1) r.2 (samples ++ [r.1]) cs
          csE (h ++ [Ev.sample r.1]) shapes (hP _) (hS _) (fun τ hτ ↦ ?_) (by
            rw [sampleCount_append_single]; simp [sampleCount, hh]) hcs
        · refine (ih.bind fun _ ↦ pure _).mono ?_
          rintro _ _ ⟨t, l₁, _, rfl, h₁, rfl, rfl⟩ hs
          simpa using h₁ hs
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
      refine stop_plain_bind (findNonceM_zkCall _ _ _) (fun on ↦ ?_) fun h₁ h₂ hs ↦
        stopTrees_nil_append h₁.1 (h₂ hs)
      rcases on with _ | n
      · exact (pure _).mono fun _ _ ⟨hb, _⟩ hs ↦ by simp [hb] at hs
      · refine stop_plain_bind (absorbNonce_zkCall _ _) (fun r ↦ ((zkRunCut_stopTrees i vo stop
          fuel k k₀ r.2 samples cs csE h shapes hP hS hM hh hcs).bind
            fun _ ↦ pure _).mono ?_) fun h₁ h₂ hs ↦ stopTrees_nil_append h₁.1 (h₂ hs)
        rintro _ _ ⟨t, l₁, _, rfl, h₁, rfl, rfl⟩ hs
        simpa using h₁ hs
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
        p.1.height = ht ∧ p.1.word = W → r.2.2 = true →
          StopTrees i (cs.length + 1) shapes new)).mono ?_
      · by_cases hp : p.1.height = ht ∧ p.1.word = W
        · have ih := fun sp1 ↦ zkRunCut_stopTrees i vo stop fuel k k₀ sp1 samples
            (cs ++ [(p, row)]) (csE ++ [(ht, w, W)]) h shapes hP hS (fun τ hτ ↦ hM τ hτ) hh
            (List.rel_append hcs (.cons hp .nil))
          refine (stop_plain_bind (absorb_zkCall _ _ _) (fun _ ↦ stop_plain_bind
            (absorb_zkCall _ _ _) (fun sp1 ↦ ((ih sp1).bind fun _ ↦ pure _).mono ?_)
              fun h₁ h₂ hs ↦ stopTrees_nil_append h₁.1 (h₂ hs))
            fun h₁ h₂ hs ↦ stopTrees_nil_append h₁.1 (h₂ hs)).mono fun _ _ hn _ ↦ hn
          rintro _ _ ⟨_, _, _, h', h₁, hb, hn⟩ hs
          rw [h', hn, List.append_nil]
          rw [hb] at hs
          simpa using h₁ hs
        · exact (LogsAs.all _).mono fun _ _ _ hp' ↦ absurd hp' hp
      · rintro r _ ⟨p, _, l₂, rfl, ⟨hph, hpw, calls, parents, hp, rfl, hplain, hf⟩, h₂⟩ hs
        obtain ⟨T, hT, hsh, hi⟩ := h₂ ⟨hph, hpw⟩ hs
        refine ⟨calls :: T, ?_, ?_, by simp; omega⟩
        · rw [List.append_assoc, show treeCalls (calls.flatten.map reserveEntry ++
            (parents ++ l₂)) = treeCalls (calls.flatten.map reserveEntry) ++
              treeCalls (parents ++ l₂) from List.filterMap_append,
            treeCalls_map_reserveEntry, show treeCalls (parents ++ l₂) = treeCalls parents ++
              treeCalls l₂ from List.filterMap_append, hplain.1, List.nil_append, hT]
          simp
        · simp only [ShapedTrees, List.length_cons, List.take_succ_cons]
          refine .cons ⟨by simpa using hf.length_eq.symm, fun c hc ↦ ?_⟩ hsh
          obtain ⟨v, -, ys, hys, rfl⟩ := List.exists_of_forall₂_mem hf hc
          rw [leafCalls, length_absorbCalls _ _ _ _ hys, length_flatMap_toBytes, hrows]
    | _ => simp [Meets] at hM0
  | .query j ps _ k, S, sp, samples, cs, csE, h, shapes, hP, hS, hM, hh, hcs => by
    have hM0 := hM _ (agreesWith_getD samples)
    cases S with
    | query k₀ =>
      simp only [zkRunCut]
      split
      · exact (pure _).mono fun _ _ ⟨hb, _⟩ hs ↦ by simp [hb] at hs
      · next tree edges row hj =>
        split
        · next hc =>
          refine ((installs_treeCalls _ _).bind fun _ ↦ pure _).mono
            fun _ _ ⟨_, _, _, h', h₁, _, h₂⟩ _ ↦ ⟨[], ?_, .nil, ?_⟩
          · rw [h', h₂, List.append_nil, h₁]
            rfl
          · rw [← hc.1]
            simpa using (List.getElem?_eq_some_iff.mp hj).1
        · have hans := answerOf_of_getElem? hcs hj ps
          have ih := zkRunCut_stopTrees i vo stop fuel _ (k₀ _) sp samples cs csE
            (h ++ [Ev.query (ps.map fun q ↦ tree.word (q % 2 ^ tree.height))]) shapes (hP _)
            (hS _) (fun τ hτ ↦ hM τ hτ _ hans) (by
              rw [sampleCount_append_single]; simpa [sampleCount] using hh) hcs
          refine ((installs_treeCalls _ _).bind fun _ ↦ ih.bind fun _ ↦ pure _).mono ?_
          rintro _ _ ⟨_, l₁, _, rfl, h₁, t, l₂, _, rfl, h₂, rfl, rfl⟩ hs
          rw [List.append_nil]
          exact stopTrees_nil_append h₁ (h₂ hs)
    | _ => simp [Meets] at hM0

/-- **A stopped cut opening** has made at least `i` trees after tree `0`, of the shapes of the
levels after it. -/
private theorem zkOpenCut_stopTrees {shape : Shape} {level next : Level}
    {more : List Level} (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: more)
    (hvalid : shape.Valid) (i : ℕ) (vo : Option ℕ)
    (s : Committed shape) (edges : List (List (KeccakState × KeccakState)))
    (point : Vector E shape.n) (coins : List SwitchRandomness) (fuel : ℕ)
    (hheight : s.tree.height = level.logDomain)
    (hword : s.tree.word = level0Word shape level s.words s.randomness)
    (hx : (s.randomness, coins) ∈ support (honestCoins shape)) :
    LogsAs (zkOpenCut i vo s edges point coins fuel) fun r new ↦
      r.2.2 = true → StopTrees i 1 (levelShapes (next :: more)) new := by
  have hcoins : CoinsShaped (level :: next :: more) coins := hl ▸ coinsShaped_of_mem_support hx
  unfold zkOpenCut
  simp only [hvalid, ↓reduceIte]
  rw [hl]
  refine stop_plain_bind (oodPointsWith_zkCall _ _) (fun q ↦ ?_) fun h₁ h₂ hs ↦
    stopTrees_nil_append h₁.1 (h₂ hs)
  obtain ⟨z0, z1⟩ := q
  refine stop_plain_bind (claimSeedWith_zkCall _ _ _) (fun seed ↦ ?_) fun h₁ h₂ hs ↦
    stopTrees_nil_append h₁.1 (h₂ hs)
  have hrun := zkRunCut_stopTrees i vo (badBetas (level :: next :: more)) fuel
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
  refine (hrun.bind fun t ↦ (?_ : LogsAs _ fun r new ↦
    (r.2.2 = true → t.2.2 = true) ∧ Plain new)).mono ?_
  · split
    · next ht => exact (pure _).mono fun _ _ ⟨_, hn⟩ ↦ ⟨fun _ ↦ ht, hn ▸ ⟨rfl, rfl⟩⟩
    · split
      · exact (pure _).mono fun _ _ ⟨hb, hn⟩ ↦ ⟨fun hs ↦ by simp [hb] at hs, hn ▸ ⟨rfl, rfl⟩⟩
      · refine ((run_zkCall _ _).bind fun r' ↦ (?_ : LogsAs _ fun r new ↦
          r.2.2 = false ∧ Plain new)).mono fun _ _ ⟨_, _, _, h, h₁, hb, h₂⟩ ↦
            ⟨fun hs ↦ by simp [hb] at hs, h ▸ plain_append.mpr ⟨h₁, h₂⟩⟩
        rcases r' with _ | ⟨betas, _⟩
        · exact (pure _).mono fun _ _ ⟨hb, hn⟩ ↦ ⟨by rw [hb], hn ▸ ⟨rfl, rfl⟩⟩
        · exact (pure _).mono fun _ _ ⟨hb, hn⟩ ↦ ⟨by rw [hb], hn ▸ ⟨rfl, rfl⟩⟩
  · rintro _ _ ⟨t, l₁, l₂, rfl, h₁, h₂, h₃⟩ hs
    exact stopTrees_append_nil (h₁ (h₂ hs)) h₃.1

/-- **A stopped cut game on the coins `c`** has made the tree of level `0`, then at least `i`
trees of the shapes of the levels after it. -/
private theorem cutTailOn_stopTrees (adversary : ZeroKnowledgeAdversary) (i : ℕ)
    (vo : Option ℕ) (choice : CompletenessChoice) (state : adversary.State) {level next : Level}
    {more : List Level}
    (hl : Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more)
    (hgood : choice.shape.Valid)
    {c : LaneRandomness K × List SwitchRandomness} (hc : c ∈ support (honestCoins choice.shape)) :
    LogsAs (cutTailOn adversary i vo choice state c) fun r new ↦ r.2.2 = true →
      ∃ (t₀ : List (List (KeccakState × KeccakState))) (l : ZkLog), treeCalls new =
      t₀.flatten ++ treeCalls l ∧ (t₀.length = 2 ^ level.logDomain ∧
        ∀ leaf ∈ t₀, leaf.length = 8 * 2 ^ level.fold / rate + 1) ∧
      StopTrees i 1 (levelShapes (next :: more)) l := by
  unfold cutTailOn
  refine (bind_cond (A := fun commit ↦ ∀ x ∈ commit, x.1.words = choice.words ∧
      x.1.randomness = c.1 ∧ x.1.tree.height = level.logDomain ∧
        x.1.tree.word = level0Word choice.shape level choice.words c.1)
    (R := fun l ↦ ∃ t₀ : List (List (KeccakState × KeccakState)), treeCalls l = t₀.flatten ∧
      t₀.length = 2 ^ level.logDomain ∧ ∀ leaf ∈ t₀, leaf.length = 8 * 2 ^ level.fold / rate + 1)
    ((zkCommit_shapedTree hl _ _ hgood).mono fun _ _ ⟨h₁, h₂⟩ ↦ ⟨h₁, ?_⟩)
      fun commit hcommit ↦
      (?_ : LogsAs _ fun (r : (Bool × Shape) × List Ev × Bool) new ↦
        r.2.2 = true → StopTrees i 1 (levelShapes (next :: more)) new)).mono
    fun _ _ ⟨l₁, l₂, h, ⟨t₀, h₀, hs₀⟩, h₂⟩ hs ↦ ⟨t₀, l₂, by
      rw [h, show treeCalls (l₁ ++ l₂) = treeCalls l₁ ++ treeCalls l₂ from List.filterMap_append,
        h₀], hs₀, h₂ hs⟩
  · obtain ⟨t, hs, hshape, -⟩ := h₂ []
    obtain ⟨T, hT, htc, -⟩ := hs.treeCalls_eq
    obtain rfl : T = [t] := by simpa using hT.symm
    exact ⟨t, by simpa using htc, hshape⟩
  refine stop_plain_bind (toZkComp _) (fun ps ↦ ?_) fun h₁ h₂ hs ↦
    stopTrees_nil_append h₁.1 (h₂ hs)
  obtain ⟨point, state'⟩ := ps
  dsimp only
  have hend : ∀ t : Option Proof × List Ev × Bool,
      LogsAs (if t.2.2 then (Pure.pure ((false, choice.shape), t.2.1, true) :
        ZkComp ((Bool × Shape) × List Ev × Bool)) else do
          let bit ← Zk.toZkComp (adversary.distinguish state' t.1)
          Pure.pure ((bit, choice.shape), t.2.1, false))
        fun r new ↦ (r.2.2 = true → t.2.2 = true) ∧ Plain new := fun t ↦ by
    split
    · next ht => exact (pure _).mono fun _ _ ⟨_, hn⟩ ↦ ⟨fun _ ↦ ht, hn ▸ ⟨rfl, rfl⟩⟩
    · exact ((toZkComp _).bind fun _ ↦ pure _).mono fun _ _ ⟨_, _, _, h, h₁, hb, h₂⟩ ↦
        ⟨fun hs ↦ by simp [hb] at hs, by rw [h, h₂, List.append_nil]; exact h₁⟩
  rcases commit with _ | ⟨committed, edges⟩
  · exact ((pure _).bind hend).mono fun _ _ ⟨_, _, _, _, ⟨hb, _⟩, h₂, _⟩ hs ↦
      absurd (h₂ hs) (by simp [hb])
  · obtain ⟨hw, hr, hheight, hword⟩ := hcommit _ rfl
    refine ((zkOpenCut_stopTrees hl hgood i vo committed edges point c.2 _ hheight
      (by rw [hword, hw, hr]) (by rw [hr]; exact hc)).bind hend).mono ?_
    rintro _ _ ⟨t, l₁, l₂, rfl, h₁, h₂, h₃⟩ hs
    exact stopTrees_append_nil (h₁ (h₂ hs)) h₃.1

end LogsAs

/-! ## The tree calls up to the cut -/

/-- The number of tree calls of trees of the shapes `shapes`. -/
private theorem length_flatten_trees : ∀ {T : Trees} {shapes : List (ℕ × ℕ)},
    List.Forall₂ (fun t s ↦ t.length = 2 ^ s.1 ∧ ∀ c ∈ t, c.length = s.2) T shapes →
    ((T.map List.flatten).flatten).length =
      (shapes.map fun (height, calls) ↦ 2 ^ height * calls).sum
  | _, _, .nil => rfl
  | t :: _, _ :: _, .cons ⟨hlen, hc⟩ h => by
    rw [List.map_cons, List.flatten_cons, List.length_append, length_flatten_trees h,
      List.length_flatten, List.map_congr_left hc, List.map_const', List.sum_replicate, hlen]
    simp

/-- **A stopped cut holds the tree calls of trees `0` to `i`** (`CutHoldsTree`). The walk of the
cut game gives the tree of level `0` and at least `i` trees after it. -/
theorem cutHoldsTree : CutHoldsTree := by
  intro adversary i vo choice state level next more hl c hc s hs hgood z hz hstop
  obtain ⟨new, hnew, h⟩ :=
    LogsAs.cutTailOn_stopTrees adversary i vo choice state hl hgood hc s.1 s.2 z hz
  obtain ⟨t₀, l, htc, hs₀, T, hT, hsh, hi⟩ := h hstop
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
  rw [hcalls, length_flatten_trees hshape, treeCallIndex, zero_mul, add_zero, add_zero]
  exact List.Sublist.sum_le_sum ((List.take_prefix_take_left (by simp; omega)).sublist.map _)
    fun _ _ ↦ Nat.zero_le _

end

end LeanPcs.Zk
