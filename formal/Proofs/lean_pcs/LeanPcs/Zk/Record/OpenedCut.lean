/-
  LeanPcs.Zk.Record.OpenedCut

  The words of two honest openings agree at the positions that the history of a run cut before a
  leaf opens, except at the installations of the cut.
-/

module

public import LeanPcs.Zk.Record.Queries
import LeanPcs.Zk.Record.Birth
import LeanPcs.ToMathlib.List

/-!
# The opened words of two honest openings, cut before a leaf

* `openedWordsAgreeCut`: the statement `OpenedWordsAgreeCut`. The history of the real run holds
  the rows of each query that `openedAlong` lists before the cut, and a causal run of which it is a
  prefix opens the same rows. The query of commitment `k` is the query number `k` (`QueryWalk`), so
  the installations of the cut are the only ones of commitment `i` in a stopped run. They are
  positions of the query of tree `i` on the tape, and the causal run commits a word for tree `i`,
  which is its leaf there (`tailLeaf_of_commit`).
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.Complete LeanVM.Prover LeanPcs LeanPcs.Prover LeanPcs.RpmVcv OracleComp
  OracleSpec Common
open scoped ENNReal

@[expose] public section


/-! ## The opened rows of a run cut before a leaf -/

section Causal

variable {γ : Type} (chal : List Ev → E)

private theorem causalRun_read_of_meets {f : E → PcsProgram γ} {β : Type} {S : Script β}
    {cs : Commits} {h r : List Ev} {m : E} (hm : Meets chal S (.read f) cs h)
    (hp : h ++ Ev.read m :: r <+: (causalRun chal S (.read f) cs h).1) :
    ∃ S' : Script β, Meets chal S' (f m) cs (h ++ [Ev.read m]) ∧
      causalRun chal S (.read f) cs h = causalRun chal S' (f m) cs (h ++ [Ev.read m]) ∧
      causalWords chal S (.read f) cs h = causalWords chal S' (f m) cs (h ++ [Ev.read m]) := by
  cases S with
  | send x k =>
    simp only [causalRun] at hp
    cases eq_of_prefix_cons hp (prefix_causalRun _ _ _ _ _)
    exact ⟨k, hm, rfl, by simp [causalWords, causalCommits]⟩
  | _ => exact absurd hp (by simp [causalRun, not_prefix_cons])

private theorem causalRun_sample_of_meets {f : E → PcsProgram γ} {β : Type} {S : Script β}
    {cs : Commits} {h r : List Ev} {c : E} (hm : Meets chal S (.sample f) cs h)
    (hp : h ++ Ev.sample c :: r <+: (causalRun chal S (.sample f) cs h).1) :
    ∃ S' : Script β, Meets chal S' (f c) cs (h ++ [Ev.sample c]) ∧
      causalRun chal S (.sample f) cs h = causalRun chal S' (f c) cs (h ++ [Ev.sample c]) ∧
      causalWords chal S (.sample f) cs h = causalWords chal S' (f c) cs (h ++ [Ev.sample c]) := by
  cases S with
  | sample k =>
    simp only [causalRun] at hp
    cases eq_of_prefix_cons hp (prefix_causalRun _ _ _ _ _)
    exact ⟨k (chal h), hm, rfl, by simp [causalWords, causalCommits]⟩
  | _ => exact absurd hp (by simp [causalRun, not_prefix_cons])

private theorem causalRun_query_of_meets {f : List (List K) → PcsProgram γ} {β : Type}
    {S : Script β} {c : ℕ → List K → List K} {cs : Commits} {h r : List Ev} {j : ℕ} {ps : List ℕ}
    {rows : List (List K)}
    (hm : Meets chal S (.query j ps c f) cs h)
    (hp : h ++ Ev.query rows :: r <+: (causalRun chal S (.query j ps c f) cs h).1) :
    ∃ S' : Script β, answerOf cs j ps = some rows ∧
      Meets chal S' (f rows) cs (h ++ [Ev.query rows]) ∧
      causalRun chal S (.query j ps c f) cs h =
        causalRun chal S' (f rows) cs (h ++ [Ev.query rows]) ∧
      causalWords chal S (.query j ps c f) cs h =
        causalWords chal S' (f rows) cs (h ++ [Ev.query rows]) := by
  cases S with
  | query k =>
    simp only [causalRun] at hp
    split at hp
    · next rows' hrows =>
      cases eq_of_prefix_cons hp (prefix_causalRun _ _ _ _ _)
      exact ⟨k rows, hrows, hm rows hrows, by simp [causalRun, hrows],
        by simp [causalWords, causalCommits, hrows]⟩
    · exact absurd hp not_prefix_cons
  | _ => exact absurd hp (by simp [causalRun, not_prefix_cons])

private theorem causalRun_grind_of_meets {f : PcsProgram γ} {β : Type} {S : Script β}
    {bits : ℕ} {cs : Commits} {h : List Ev} (hm : Meets chal S (.grind bits f) cs h) :
    ∃ S' : Script β, Meets chal S' f cs h ∧
      causalRun chal S (.grind bits f) cs h = causalRun chal S' f cs h ∧
      causalWords chal S (.grind bits f) cs h = causalWords chal S' f cs h := by
  cases S with
  | grind k => exact ⟨k, hm, rfl, by simp [causalWords, causalCommits]⟩
  | _ => simp [Meets] at hm

private theorem causalRun_commit_of_meets {f : PcsProgram γ} {β : Type} {S : Script β}
    {ht w row : ℕ} {cs : Commits} {h : List Ev} (hm : Meets chal S (.commit ht w row f) cs h) :
    ∃ (S' : Script β) (W : Word), Meets chal S' f (cs ++ [(ht, w, W)]) h ∧
      causalRun chal S (.commit ht w row f) cs h = causalRun chal S' f (cs ++ [(ht, w, W)]) h ∧
      causalWords chal S (.commit ht w row f) cs h =
        causalWords chal S' f (cs ++ [(ht, w, W)]) h := by
  cases S with
  | commit W k => exact ⟨k, W, hm, rfl, by simp [causalWords, causalCommits]⟩
  | _ => simp [Meets] at hm

/-- **The opened words along a run cut before leaf `v`**: for two causal runs that meet the
program and of which the history of the run is a prefix, the committed words agree at each
position that the run installs along its history, except at the installations of the cut. Those
are positions of query `i` other than `v`, and both causal runs commit a word for commitment `i`.
A run past query `i` does not stop at the cut. -/
private theorem openedAlong_words_cut (i v : ℕ) (stop : List E → Bool) (fuel : ℕ) (τ : ℕ → E)
    (pos : ℕ → List ℕ) {α β γ₁ γ₂ : Type} {post : α → Bool → Prop}
    {post' : α → ℕ → ℕ → List ℕ → Prop} :
    ∀ (P : PcsProgram α) (S : Option (Script β)) (sp : Sponge) (samples : List E)
    (cs : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ)) (b : Bool) (p k : ℕ)
    (hs : List ℕ), GrindWalk post b P → QueryWalk τ pos post' p k hs P →
    cs.map (·.1.1.height) = hs →
    ∀ z ∈ support (zkRunCut i (some v) stop fuel P S sp samples cs),
    (∀ q, τ (p + q) = historyTape z.2.1 q) →
    ∀ (S₁ : Script γ₁) (S₂ : Script γ₂) (cs₁ cs₂ : Commits) (h : List Ev),
    List.Forall₂ (fun c e ↦ c.1.1.height = e.1) cs cs₁ →
    List.Forall₂ (fun c e ↦ c.1.1.height = e.1) cs cs₂ →
    Meets chal S₁ P cs₁ h → Meets chal S₂ P cs₂ h →
    h ++ z.2.1 <+: (causalRun chal S₁ P cs₁ h).1 → h ++ z.2.1 <+: (causalRun chal S₂ P cs₂ h).1 →
    (i < k → z.2.2 = false) ∧
    ∀ e ∈ openedAlong stop i (some v) P z.2.1 samples hs, ∀ q ∈ e.2,
      ((z.2.2 = true → e.1 ≠ i) → (causalWords chal S₁ P cs₁ h)[e.1]?.map (· q) =
        (causalWords chal S₂ P cs₂ h)[e.1]?.map (· q)) ∧
      (z.2.2 = true → e.1 = i → q ≠ v ∧ q ∈ pos i ∧
        ((causalWords chal S₁ P cs₁ h)[i]?).isSome ∧
          ((causalWords chal S₂ P cs₂ h)[i]?).isSome) := by
  intro P
  induction P with
  | ret a =>
    intro S sp samples cs b p k hs _ _ _ z hz
    simp only [zkRunCut, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp [openedAlong]
  | fail =>
    intro S sp samples cs b p k hs _ _ _ z hz
    simp only [zkRunCut, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp [openedAlong]
  | read f ih =>
    intro S sp samples cs b p k hs hw hq hhs z hz hτ S₁ S₂ cs₁ cs₂ h hF₁ hF₂ hm₁ hm₂ hp₁ hp₂
    simp only [zkRunCut, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨sp', -, r, hr, rfl⟩ := hz
    dsimp only at hp₁ hp₂ hτ ⊢
    obtain ⟨S₁', hm₁', hr₁, hw₁⟩ := causalRun_read_of_meets chal hm₁ hp₁
    obtain ⟨S₂', hm₂', hr₂, hw₂⟩ := causalRun_read_of_meets chal hm₂ hp₂
    rw [hr₁, List.append_cons] at hp₁
    rw [hr₂, List.append_cons] at hp₂
    rw [hw₁, hw₂]
    exact ih _ _ _ _ _ b p k hs (hw _) (hq _) hhs r hr
      (fun q ↦ by rw [hτ q]; simp [historyTape, sampleValues]) _ _ _ _ _ hF₁ hF₂ hm₁' hm₂' hp₁
      hp₂
  | sample f ih =>
    intro S sp samples cs b p k hs hw hq hhs z hz hτ S₁ S₂ cs₁ cs₂ h hF₁ hF₂ hm₁ hm₂ hp₁ hp₂
    simp only [zkRunCut, mem_support_bind_iff] at hz
    obtain ⟨r, -, hz⟩ := hz
    split_ifs at hz with hs'
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp [openedAlong, hs']
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      dsimp only at hp₁ hp₂ hτ ⊢
      have hr : τ p = r.1 := by simpa [historyTape, sampleValues] using hτ 0
      change QueryWalk τ pos post' (p + 1) k hs (f (τ p)) at hq
      rw [hr] at hq
      obtain ⟨S₁', hm₁', hr₁, hw₁⟩ := causalRun_sample_of_meets chal hm₁ hp₁
      obtain ⟨S₂', hm₂', hr₂, hw₂⟩ := causalRun_sample_of_meets chal hm₂ hp₂
      rw [hr₁, List.append_cons] at hp₁
      rw [hr₂, List.append_cons] at hp₂
      rw [hw₁, hw₂]
      simp only [openedAlong, hs', Bool.false_eq_true, ↓reduceIte]
      exact ih _ _ _ _ _ _ (p + 1) k hs (hw _) hq hhs t ht
        (fun q ↦ by
          rw [Nat.add_right_comm, Nat.add_assoc, hτ (q + 1)]
          simp [historyTape, sampleValues]) _ _ _ _ _ hF₁ hF₂ hm₁' hm₂' hp₁ hp₂
  | grind bits f ih =>
    intro S sp samples cs b p k hs hw hq hhs z hz hτ S₁ S₂ cs₁ cs₂ h hF₁ hF₂ hm₁ hm₂ hp₁ hp₂
    simp only [zkRunCut, mem_support_bind_iff] at hz
    obtain ⟨o, -, hz⟩ := hz
    rcases o with _ | n
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      refine ⟨fun _ ↦ rfl, fun e he q hq' ↦ ?_⟩
      simp [openedAlong_nil_of_grindWalk stop i (some v) f samples _ hw e he] at hq'
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨_, -, t, ht, rfl⟩ := hz
      dsimp only at hp₁ hp₂ hτ ⊢
      obtain ⟨S₁', hm₁', hr₁, hw₁⟩ := causalRun_grind_of_meets chal hm₁
      obtain ⟨S₂', hm₂', hr₂, hw₂⟩ := causalRun_grind_of_meets chal hm₂
      rw [hr₁] at hp₁
      rw [hr₂] at hp₂
      rw [hw₁, hw₂]
      exact ih _ _ _ _ true p k hs hw hq hhs t ht hτ _ _ _ _ _ hF₁ hF₂ hm₁' hm₂' hp₁ hp₂
  | commit ht w row f ih =>
    intro S sp samples cs b p k hs hw hq hhs z hz hτ S₁ S₂ cs₁ cs₂ h hF₁ hF₂ hm₁ hm₂ hp₁ hp₂
    simp only [zkRunCut, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨te, hte, _, -, _, -, r, hr, rfl⟩ := hz
    dsimp only at hp₁ hp₂ hτ ⊢
    have hh := height_of_mem_reservedTree hte
    obtain ⟨S₁', W₁, hm₁', hr₁, hw₁⟩ := causalRun_commit_of_meets chal hm₁
    obtain ⟨S₂', W₂, hm₂', hr₂, hw₂⟩ := causalRun_commit_of_meets chal hm₂
    rw [hr₁] at hp₁
    rw [hr₂] at hp₂
    rw [hw₁, hw₂]
    exact ih _ _ _ _ b p k (hs ++ [ht]) hw hq (by simp [← hhs, hh]) r hr hτ _ _ _ _ _
      (List.rel_append hF₁ (.cons hh .nil)) (List.rel_append hF₂ (.cons hh .nil)) hm₁' hm₂' hp₁
      hp₂
  | query j ps c f ih =>
    intro S sp samples cs b p k hs hw hq hhs z hz hτ S₁ S₂ cs₁ cs₂ h hF₁ hF₂ hm₁ hm₂ hp₁ hp₂
    obtain ⟨rfl, rfl, hb, hq⟩ := hq
    cases hc : cs[j]? with
    | none =>
      simp only [zkRunCut, hc, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp [openedAlong, ← hhs, hc]
    | some c =>
      obtain ⟨⟨tree, edges⟩, row⟩ := c
      have hhj : hs[j]? = some tree.height := by simp [← hhs, hc]
      simp only [zkRunCut, hc] at hz
      split_ifs at hz with hcut
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, -, rfl⟩ := hz
        obtain ⟨rfl, hv⟩ := hcut
        simp only [openedAlong, hhj, Option.all_some] at hv ⊢
        simp only [hv, and_self, ↓reduceIte, List.mem_singleton]
        refine ⟨fun h ↦ absurd h (lt_irrefl _), ?_⟩
        rintro e rfl q hq'
        refine ⟨fun h ↦ by simp at h, fun _ _ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
        · simpa using List.all_eq_true.1 List.all_takeWhile q hq'
        · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1
            (List.takeWhile_subset _ hq'))
          rwa [Nat.mod_eq_of_lt (hb _ hhj q₀ hq₀)]
        · obtain ⟨e₁, he₁, -⟩ := List.Forall₂.exists_getElem? hF₁ hc
          simp [causalWords_getElem? chal he₁]
        · obtain ⟨e₂, he₂, -⟩ := List.Forall₂.exists_getElem? hF₂ hc
          simp [causalWords_getElem? chal he₂]
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, -, r, hr, rfl⟩ := hz
        dsimp only at hp₁ hp₂ hτ ⊢
        obtain ⟨S₁', ha₁, hm₁', hr₁, hw₁⟩ := causalRun_query_of_meets chal hm₁ hp₁
        obtain ⟨S₂', ha₂, hm₂', hr₂, hw₂⟩ := causalRun_query_of_meets chal hm₂ hp₂
        rw [hr₁, List.append_cons] at hp₁
        rw [hr₂, List.append_cons] at hp₂
        have := ih _ _ _ _ _ b p (j + 1) hs (hw.2 _) (hq _) hhs r hr
          (fun q ↦ by rw [hτ q]; simp [historyTape, sampleValues]) _ _ _ _ _ hF₁ hF₂ hm₁' hm₂'
          hp₁ hp₂
        rw [← hw₁, ← hw₂] at this
        simp only [openedAlong, hhj, hcut, ↓reduceIte, rowsOf, List.tail_cons]
        refine ⟨fun hk ↦ this.1 (by omega), ?_⟩
        intro e he q hq'
        rcases List.mem_cons.1 he with rfl | he
        · refine ⟨fun _ ↦ ?_, fun hf hj ↦ absurd (this.1 (by omega)) (by simp [hf])⟩
          obtain ⟨e₁, he₁, hh₁⟩ := List.Forall₂.exists_getElem? hF₁ hc
          obtain ⟨e₂, he₂, hh₂⟩ := List.Forall₂.exists_getElem? hF₂ hc
          simp only [answerOf, he₁, he₂, Option.map_some, Option.some.injEq] at ha₁ ha₂
          obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.1 hq'
          rw [causalWords_getElem? chal he₁, causalWords_getElem? chal he₂, Option.map_some,
            Option.map_some, Option.some.injEq]
          have := List.map_inj_left.1 (ha₁.trans ha₂.symm) q₀ hq₀
          rwa [← hh₁, ← hh₂] at this
        · exact this.2 e he q hq'

end Causal

/-! ## The words at the installations of the cut -/

private theorem positionsOf_tailAt_eq_nil (τ : ℕ → E) :
    ∀ (levels : List Level) (p j : ℕ), levels[j]? = none →
      positionsOf (tailAt τ levels p).1 (tailAt τ levels p).2 j = []
  | [], _, j, _ => by rcases j with _ | j <;> simp [tailAt, positionsOf]
  | [_], _, j, hj => by
    rcases j with _ | j
    · simp at hj
    · simp [tailAt, positionsOf]
  | _ :: _ :: _, _, 0, hj => by simp at hj
  | level :: next :: more, p, j + 1, hj => by
    have := positionsOf_tailAt_eq_nil τ (next :: more) (switchAt τ level p).2 j (by simpa using hj)
    simpa [tailAt, positionsOf] using this

/-- A position of depth `j` on a tape is below the size of the domain of level `j`. -/
private theorem exists_level_of_mem_positionsOf {shape : Shape} (hs : shape.Valid)
    {levels : List Level} (hl : Model.zkLevels shape.n shape.logInvRate = levels)
    (τ : ℕ → E) {j q : ℕ}
    (hq : q ∈ positionsOf (tailAt τ levels 0).1 (tailAt τ levels 0).2 j) :
    ∃ L, levels[j]? = some L ∧ q < 2 ^ L.logDomain := by
  rcases hL : levels[j]? with _ | L
  · simp [positionsOf_tailAt_eq_nil τ levels 0 j hL] at hq
  obtain ⟨p', hp'⟩ := positionsOf_tailAt τ levels 0 j hL
  obtain ⟨h1, h128⟩ := domain_of_zkLevels hs (hl ▸ List.mem_of_getElem? hL)
  exact ⟨L, rfl, lt_of_mem_positionsAt τ L h1 h128 p' q (hp' ▸ hq)⟩

/-- **The word that the causal run commits for tree `m + 1`** is the leaf of the tree at each
position of its query on the tape of the history (`tailLeaf_of_commit`). -/
private theorem causalWord_eq_leafWord {shape : Shape}
    (hvalid : shape.Valid) {level next : Level} {more : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: more)
    (words : Vector K (2 ^ shape.n))
    (claims : List (List E × E)) (g : List Ev) {x : LaneRandomness K × List SwitchRandomness}
    (hx : x ∈ support (honestCoins shape))
    (hpre : g <+: (openRun (onTape (historyTape g)) shape claims words x.1 x.2).1)
    {m : ℕ} {g' : List Ev} {W : Word}
    (hj : (causalCommits (onTape (historyTape g)) (Model.Prover.proveWhir (level :: next :: more)
      (Model.Prover.levelLanes level words.toArray x.1) claims x.2)
      (Model.whirLevels 0 (level :: next :: more) (Model.inputClaim level claims))
      [level0Commit shape level (Model.Prover.levelLanes level words.toArray x.1)] [])[m]? =
        some (g', W))
    {q : ℕ} (hq : q ∈ positionsOf (tailAt (historyTape g) (level :: next :: more) 0).1
      (tailAt (historyTape g) (level :: next :: more) 0).2 (m + 1)) :
    W q = leafWord shape (level :: next :: more) (historyTape g) words x (m + 1) q := by
  obtain ⟨L, hL, hv⟩ := exists_level_of_mem_positionsOf hvalid hl _ hq
  have hL' : (next :: more)[m]? = some L := by simpa using hL
  have hshaped := fun τ (ch : SwitchChallenges) (cs : List SwitchChallenges)
    (c : LastChallenges) (htape : tailAt τ (level :: next :: more) 0 = (ch :: cs, c)) ↦
    honestCoins_shaped hl hx τ htape
  have hP := (prefix_of_mem_causalCommits _ _ _ _ _ (List.mem_of_getElem? hj)).2
  rcases List.prefix_or_prefix_of_prefix hP (by simpa [openRun, hl] using hpre) with hg | hg
  · rw [tailLeaf_of_commit hvalid hl claims words _ hshaped hj hg hL' hv,
      tapeAlong_historyTape_of_prefix (List.prefix_refl g)]
    simp [leafWord, hL']
  · rw [tailLeaf_of_commit hvalid hl claims words _ hshaped hj
      (List.prefix_refl g') hL' hv, tapeAlong_historyTape_of_prefix hg]
    simp [leafWord, hL']

/-- **Two honest openings agree at the installed positions, up to the cut before leaf `v`**,
`OpenedWordsAgreeCut`. -/
theorem openedWordsAgreeCut : OpenedWordsAgreeCut := by
  intro shape hvalid level next more hl words claims x₁ hx₁ x₂ hx₂ i v fuel sp tree edges s htree z
    hz hpre e he q hq
  have hpre₁ := hpre _ List.mem_cons_self
  have hpre₂ := hpre _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hfit₁ := honestCoins_fit hvalid hl hx₁
  have hfit₂ := honestCoins_fit hvalid hl hx₂
  have key := (openedAlong_words_cut (onTape (historyTape z.1.2.1)) i v _ fuel
    (historyTape z.1.2.1) _ _ _ sp [] _ false 0 0 _
    (grindWalk_whirLevels (fun _ _ ↦ trivial) _ _ _ false)
    (queryWalk_whirLevels _ _ _ 0 level _ 0 [level.logDomain]
      (fun l h ↦ domain_of_zkLevels hvalid (hl ▸ h)) rfl rfl fun j ↦ by rw [Nat.zero_add])
    (by simp [htree]) z.1 (mem_support_of_mem_support_simulateQ_run logImpl _ s hz)
    (fun q ↦ by rw [Nat.zero_add])
    (Model.Prover.proveWhir (level :: next :: more)
      (Model.Prover.levelLanes level words.toArray x₁.1) claims x₁.2)
    (Model.Prover.proveWhir (level :: next :: more)
      (Model.Prover.levelLanes level words.toArray x₂.1) claims x₂.2)
    [level0Commit shape level (Model.Prover.levelLanes level words.toArray x₁.1)]
    [level0Commit shape level (Model.Prover.levelLanes level words.toArray x₂.1)] []
    (.cons htree .nil) (.cons htree .nil)
    (meets_open _ hvalid hl claims words x₁.1 x₁.2 hfit₁.1 hfit₁.2)
    (meets_open _ hvalid hl claims words x₂.1 x₂.2 hfit₂.1 hfit₂.2)
    (by simpa [openRun, hl] using hpre₁) (by simpa [openRun, hl] using hpre₂)).2 e he q hq
  refine ⟨fun ha ↦ ?_, fun hs hi ↦ ?_⟩
  · have key := key.1 ha
    rcases e with ⟨_ | m, ps⟩
    · simpa [openWords, causalWords, level0Word] using key
    · simp only [causalWords, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.getElem?_cons_succ, List.getElem?_map] at key
      simp only [openWords, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      cases h₁ : (causalCommits _ _ _ _ _)[m]? <;> cases h₂ : (causalCommits _ _ _ _ _)[m]? <;>
        simp_all
  obtain ⟨hne, hpos, hs₁, hs₂⟩ := key.2 hs hi
  subst hi
  refine ⟨hne, hpos, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro y (rfl | rfl)
  all_goals
    rcases e with ⟨_ | m, ps⟩
    · simp [openWords, leafWord]
    simp only [causalWords, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.getElem?_cons_succ, List.getElem?_map, Option.isSome_map] at hs₁ hs₂
    simp only [openWords, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  · obtain ⟨⟨g', W⟩, hj⟩ := Option.isSome_iff_exists.1 hs₁
    rw [hj, Option.map_some, Option.getD_some]
    exact causalWord_eq_leafWord hvalid hl words claims _ hx₁ hpre₁ hj hpos
  · obtain ⟨⟨g', W⟩, hj⟩ := Option.isSome_iff_exists.1 hs₂
    rw [hj, Option.map_some, Option.getD_some]
    exact causalWord_eq_leafWord hvalid hl words claims _ hx₂ hpre₂ hj hpos

end

end LeanPcs.Zk
