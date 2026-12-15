/-
  LeanPcs.Zk.Record.Opened

  The words of two honest openings agree at the positions that the history of a cut run opens.
-/

module

public import LeanPcs.Zk.Record.Factor
import LeanPcs.ToMathlib.List

/-!
# The opened words of two honest openings

* `openedWordsAgree`: the statement `OpenedWordsAgree`. The history of the real run holds the
  rows of each query that `openedAlong` lists, and a causal run of which it is a prefix opens the
  same rows. In `whirLevels` a query after a grind with no challenge between them opens no
  position (`GrindWalk`), so a history that ends at a grind lists no more positions.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.Complete LeanVM.Prover LeanPcs LeanPcs.Prover LeanPcs.RpmVcv OracleComp
  OracleSpec Common
open scoped ENNReal

@[expose] public section

/-! ## The opened rows of a cut run -/

private theorem takeWhile_false : ∀ l : List ℕ, l.takeWhile (fun _ ↦ false) = []
  | [] => rfl
  | _ :: _ => rfl

/-- A cut run with an empty history installs no position along it. -/
private theorem openedAlong_nil_of_zkRunCut (i : ℕ) (stop : List E → Bool) (fuel : ℕ)
    {α β : Type} {post : α → Bool → Prop} :
    ∀ (P : PcsProgram α) (S : Option (Script β)) (sp : Sponge) (samples : List E)
    (cs : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ)) (b : Bool),
    GrindWalk post b P → ∀ z ∈ support (zkRunCut i none stop fuel P S sp samples cs),
    z.2.1 = [] → ∀ p ∈ openedAlong stop i none P [] samples (cs.map (·.1.1.height)), p.2 = [] := by
  intro P
  induction P with
  | ret a => simp [openedAlong]
  | fail => simp [openedAlong]
  | read f ih =>
    intro S sp samples cs b _ z hz hz0
    simp only [zkRunCut, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨sp', -, r, hr, rfl⟩ := hz
    simp at hz0
  | sample f ih =>
    intro S sp samples cs b _ z hz hz0
    simp only [zkRunCut, mem_support_bind_iff] at hz
    obtain ⟨r, -, hz⟩ := hz
    split_ifs at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp at hz0
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      simp at hz0
  | grind bits f ih =>
    intro S sp samples cs b hw z hz hz0
    simp only [zkRunCut, mem_support_bind_iff] at hz
    obtain ⟨o, -, hz⟩ := hz
    rcases o with _ | n
    · exact openedAlong_nil_of_grindWalk stop i none f samples _ hw
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨_, -, t, ht, rfl⟩ := hz
      exact ih _ _ _ _ true hw t ht hz0
  | commit ht w row f ih =>
    intro S sp samples cs b hw z hz hz0
    simp only [zkRunCut, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨te, hte, _, -, _, -, r, hr, rfl⟩ := hz
    have := ih _ _ _ _ b hw r hr hz0
    rwa [List.map_append, List.map_singleton, height_of_mem_reservedTree hte] at this
  | query j ps c f ih =>
    intro S sp samples cs b hw z hz hz0 p hp
    cases hc : cs[j]? with
    | none => simp [openedAlong, hc] at hp
    | some c =>
      obtain ⟨⟨tree, edges⟩, row⟩ := c
      simp only [zkRunCut, hc] at hz
      split_ifs at hz with hcut
      · simp only [openedAlong, List.getElem?_map, hc, Option.map_some] at hp
        clear ih
        simp_all [takeWhile_false]
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, -, r, hr, rfl⟩ := hz
        simp at hz0

section Causal

variable {γ : Type} (chal : List Ev → E)

private theorem causalRun_read {f : E → PcsProgram γ} {β : Type} {S : Script β}
    {cs : Commits} {h r : List Ev} {m : E}
    (hp : h ++ Ev.read m :: r <+: (causalRun chal S (.read f) cs h).1) :
    ∃ S' : Script β,
      causalRun chal S (.read f) cs h = causalRun chal S' (f m) cs (h ++ [Ev.read m]) ∧
      causalWords chal S (.read f) cs h = causalWords chal S' (f m) cs (h ++ [Ev.read m]) := by
  cases S with
  | send x k =>
    simp only [causalRun] at hp
    cases eq_of_prefix_cons hp (prefix_causalRun _ _ _ _ _)
    exact ⟨k, rfl, by simp [causalWords, causalCommits]⟩
  | _ => exact absurd hp (by simp [causalRun, not_prefix_cons])

private theorem causalRun_sample {f : E → PcsProgram γ} {β : Type} {S : Script β}
    {cs : Commits} {h r : List Ev} {c : E}
    (hp : h ++ Ev.sample c :: r <+: (causalRun chal S (.sample f) cs h).1) :
    ∃ S' : Script β, chal h = c ∧
      causalRun chal S (.sample f) cs h = causalRun chal S' (f c) cs (h ++ [Ev.sample c]) ∧
      causalWords chal S (.sample f) cs h = causalWords chal S' (f c) cs (h ++ [Ev.sample c]) := by
  cases S with
  | sample k =>
    simp only [causalRun] at hp
    cases eq_of_prefix_cons hp (prefix_causalRun _ _ _ _ _)
    exact ⟨k (chal h), rfl, rfl, by simp [causalWords, causalCommits]⟩
  | _ => exact absurd hp (by simp [causalRun, not_prefix_cons])

private theorem causalRun_query {f : List (List K) → PcsProgram γ} {β : Type} {S : Script β}
    {c : ℕ → List K → List K} {cs : Commits} {h r : List Ev} {j : ℕ} {ps : List ℕ}
    {rows : List (List K)}
    (hp : h ++ Ev.query rows :: r <+: (causalRun chal S (.query j ps c f) cs h).1) :
    ∃ S' : Script β, answerOf cs j ps = some rows ∧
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
      exact ⟨k rows, hrows, by simp [causalRun, hrows],
        by simp [causalWords, causalCommits, hrows]⟩
    · exact absurd hp not_prefix_cons
  | _ => exact absurd hp (by simp [causalRun, not_prefix_cons])

private theorem causalRun_grind {f : PcsProgram γ} {β : Type} {S : Script β} {bits : ℕ}
    {cs : Commits} {h r : List Ev} (hr : r ≠ [])
    (hp : h ++ r <+: (causalRun chal S (.grind bits f) cs h).1) :
    ∃ S' : Script β, causalRun chal S (.grind bits f) cs h = causalRun chal S' f cs h ∧
      causalWords chal S (.grind bits f) cs h = causalWords chal S' f cs h := by
  cases S with
  | grind k => exact ⟨k, rfl, by simp [causalWords, causalCommits]⟩
  | _ =>
    obtain ⟨e, r, rfl⟩ := List.exists_cons_of_ne_nil hr
    exact absurd hp (by simp [causalRun, not_prefix_cons])

private theorem causalRun_commit {f : PcsProgram γ} {β : Type} {S : Script β}
    {ht w row : ℕ} {cs : Commits} {h r : List Ev} (hr : r ≠ [])
    (hp : h ++ r <+: (causalRun chal S (.commit ht w row f) cs h).1) :
    ∃ (S' : Script β) (W : Word), causalRun chal S (.commit ht w row f) cs h =
        causalRun chal S' f (cs ++ [(ht, w, W)]) h ∧
      causalWords chal S (.commit ht w row f) cs h =
        causalWords chal S' f (cs ++ [(ht, w, W)]) h := by
  cases S with
  | commit W k => exact ⟨k, W, rfl, by simp [causalWords, causalCommits]⟩
  | _ =>
    obtain ⟨e, r, rfl⟩ := List.exists_cons_of_ne_nil hr
    exact absurd hp (by simp [causalRun, not_prefix_cons])

/-- **The opened words along a cut run**: for two causal runs of which the history of the run is
a prefix, the committed words agree at each position that the run installs along its history. -/
private theorem openedAlong_words_eq (i : ℕ) (stop : List E → Bool) (fuel : ℕ)
    {α β γ₁ γ₂ : Type} {post : α → Bool → Prop} :
    ∀ (P : PcsProgram α) (S : Option (Script β)) (sp : Sponge) (samples : List E)
    (cs : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ)) (b : Bool),
    GrindWalk post b P → ∀ z ∈ support (zkRunCut i none stop fuel P S sp samples cs),
    ∀ (S₁ : Script γ₁) (S₂ : Script γ₂) (cs₁ cs₂ : Commits) (h : List Ev),
    List.Forall₂ (fun c e ↦ c.1.1.height = e.1) cs cs₁ →
    List.Forall₂ (fun c e ↦ c.1.1.height = e.1) cs cs₂ →
    h ++ z.2.1 <+: (causalRun chal S₁ P cs₁ h).1 → h ++ z.2.1 <+: (causalRun chal S₂ P cs₂ h).1 →
    ∀ p ∈ openedAlong stop i none P z.2.1 samples (cs.map (·.1.1.height)), ∀ q ∈ p.2,
      (causalWords chal S₁ P cs₁ h)[p.1]?.map (· q) =
        (causalWords chal S₂ P cs₂ h)[p.1]?.map (· q) := by
  intro P
  induction P with
  | ret a => simp [openedAlong]
  | fail => simp [openedAlong]
  | read f ih =>
    intro S sp samples cs b hw z hz S₁ S₂ cs₁ cs₂ h hF₁ hF₂ hp₁ hp₂ p hp
    simp only [zkRunCut, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨sp', -, r, hr, rfl⟩ := hz
    dsimp only at hp₁ hp₂ hp
    obtain ⟨S₁', hr₁, hw₁⟩ := causalRun_read chal hp₁
    obtain ⟨S₂', hr₂, hw₂⟩ := causalRun_read chal hp₂
    rw [hr₁, List.append_cons] at hp₁
    rw [hr₂, List.append_cons] at hp₂
    rw [hw₁, hw₂]
    exact ih _ _ _ _ _ b (hw _) r hr _ _ _ _ _ hF₁ hF₂ hp₁ hp₂ p hp
  | sample f ih =>
    intro S sp samples cs b hw z hz S₁ S₂ cs₁ cs₂ h hF₁ hF₂ hp₁ hp₂ p hp
    simp only [zkRunCut, mem_support_bind_iff] at hz
    obtain ⟨r, -, hz⟩ := hz
    split_ifs at hz with hs
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp [openedAlong, hs] at hp
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      dsimp only at hp₁ hp₂ hp
      obtain ⟨S₁', -, hr₁, hw₁⟩ := causalRun_sample chal hp₁
      obtain ⟨S₂', -, hr₂, hw₂⟩ := causalRun_sample chal hp₂
      rw [hr₁, List.append_cons] at hp₁
      rw [hr₂, List.append_cons] at hp₂
      rw [hw₁, hw₂]
      simp only [openedAlong, hs, Bool.false_eq_true, ↓reduceIte] at hp
      exact ih _ _ _ _ _ _ (hw _) t ht _ _ _ _ _ hF₁ hF₂ hp₁ hp₂ p hp
  | grind bits f ih =>
    intro S sp samples cs b hw z hz S₁ S₂ cs₁ cs₂ h hF₁ hF₂ hp₁ hp₂ p hp q hq
    simp only [zkRunCut, mem_support_bind_iff] at hz
    obtain ⟨o, -, hz⟩ := hz
    rcases o with _ | n
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp [openedAlong_nil_of_grindWalk stop i none f samples _ hw p hp] at hq
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨_, -, t, ht, rfl⟩ := hz
      dsimp only at hp₁ hp₂ hp
      by_cases ht0 : t.2.1 = []
      · rw [ht0] at hp
        simp [openedAlong_nil_of_zkRunCut i stop fuel f _ _ _ _ true hw t ht ht0 p hp] at hq
      obtain ⟨S₁', hr₁, hw₁⟩ := causalRun_grind chal ht0 hp₁
      obtain ⟨S₂', hr₂, hw₂⟩ := causalRun_grind chal ht0 hp₂
      rw [hr₁] at hp₁
      rw [hr₂] at hp₂
      rw [hw₁, hw₂]
      exact ih _ _ _ _ true hw t ht _ _ _ _ _ hF₁ hF₂ hp₁ hp₂ p hp q hq
  | commit ht w row f ih =>
    intro S sp samples cs b hw z hz S₁ S₂ cs₁ cs₂ h hF₁ hF₂ hp₁ hp₂ p hp q hq
    simp only [zkRunCut, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨te, hte, _, -, _, -, r, hr, rfl⟩ := hz
    dsimp only at hp₁ hp₂ hp
    have hhs : cs.map (·.1.1.height) ++ [ht] = (cs ++ [(te, row)]).map (·.1.1.height) := by
      rw [List.map_append, List.map_singleton, height_of_mem_reservedTree hte]
    simp only [openedAlong, hhs] at hp
    by_cases hr0 : r.2.1 = []
    · rw [hr0] at hp
      simp [openedAlong_nil_of_zkRunCut i stop fuel f _ _ _ _ b hw r hr hr0 p hp] at hq
    obtain ⟨S₁', W₁, hr₁, hw₁⟩ := causalRun_commit chal hr0 hp₁
    obtain ⟨S₂', W₂, hr₂, hw₂⟩ := causalRun_commit chal hr0 hp₂
    rw [hr₁] at hp₁
    rw [hr₂] at hp₂
    rw [hw₁, hw₂]
    have hh := height_of_mem_reservedTree hte
    exact ih _ _ _ _ b hw r hr _ _ _ _ _ (List.rel_append hF₁ (.cons hh .nil))
      (List.rel_append hF₂ (.cons hh .nil)) hp₁ hp₂ p hp q hq
  | query j ps c f ih =>
    intro S sp samples cs b hw z hz S₁ S₂ cs₁ cs₂ h hF₁ hF₂ hp₁ hp₂ p hp q hq
    cases hc : cs[j]? with
    | none => simp [openedAlong, hc] at hp
    | some c =>
      obtain ⟨⟨tree, edges⟩, row⟩ := c
      simp only [zkRunCut, hc] at hz
      split_ifs at hz with hcut
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, -, rfl⟩ := hz
        simp only [openedAlong, List.getElem?_map, hc, Option.map_some] at hp
        clear ih
        simp_all [takeWhile_false]
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, -, r, hr, rfl⟩ := hz
        dsimp only at hp₁ hp₂ hp
        obtain ⟨S₁', ha₁, hr₁, hw₁⟩ := causalRun_query chal hp₁
        obtain ⟨S₂', ha₂, hr₂, hw₂⟩ := causalRun_query chal hp₂
        simp only [openedAlong, List.getElem?_map, hc, Option.map_some, hcut, ↓reduceIte, rowsOf,
          List.tail_cons] at hp
        rcases List.mem_cons.1 hp with rfl | hp
        · obtain ⟨e₁, he₁, hh₁⟩ := List.Forall₂.exists_getElem? hF₁ hc
          obtain ⟨e₂, he₂, hh₂⟩ := List.Forall₂.exists_getElem? hF₂ hc
          simp only [answerOf, he₁, he₂, Option.map_some, Option.some.injEq] at ha₁ ha₂
          obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.1 hq
          rw [causalWords_getElem? chal he₁, causalWords_getElem? chal he₂, Option.map_some,
            Option.map_some, Option.some.injEq]
          have := List.map_inj_left.1 (ha₁.trans ha₂.symm) q₀ hq₀
          rwa [← hh₁, ← hh₂] at this
        · rw [hr₁, List.append_cons] at hp₁
          rw [hr₂, List.append_cons] at hp₂
          rw [hw₁, hw₂]
          exact ih _ _ _ _ _ _ (hw.2 _) r hr _ _ _ _ _ hF₁ hF₂ hp₁ hp₂ p hp q hq

end Causal

private theorem getD_apply_eq {δ : Type} {o₁ o₂ : Option (δ × Word)} {d : Word} {q : ℕ}
    (h : (o₁.map Prod.snd).map (· q) = (o₂.map Prod.snd).map (· q)) :
    (o₁.map Prod.snd).getD d q = (o₂.map Prod.snd).getD d q := by
  cases o₁ <;> cases o₂ <;> simp_all

/-- **Two honest openings agree at the installed positions**, `OpenedWordsAgree`. -/
theorem openedWordsAgree : OpenedWordsAgree := by
  intro shape level next more hl words claims x₁ x₂ i fuel sp tree edges s htree z hz hpre p hp q
    hq
  have key := openedAlong_words_eq (onTape (historyTape z.1.2.1)) i _ fuel _ _ sp [] _ false
    (grindWalk_whirLevels (fun _ _ ↦ trivial) _ _ _ false) z.1
    (mem_support_of_mem_support_simulateQ_run logImpl _ s hz) _ _ _ _ [] (.cons htree .nil)
    (.cons htree .nil)
    (by simpa [openRun, hl] using hpre _ List.mem_cons_self)
    (by simpa [openRun, hl] using hpre _ (List.mem_cons_of_mem _ List.mem_cons_self)) p
    (by simpa [htree] using hp) q hq
  rcases p with ⟨_ | m, ps⟩
  · simpa [openWords, causalWords, level0Word] using key
  · simp only [causalWords, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.getElem?_cons_succ, List.getElem?_map] at key
    simp only [openWords, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact getD_apply_eq key

end

end LeanPcs.Zk
