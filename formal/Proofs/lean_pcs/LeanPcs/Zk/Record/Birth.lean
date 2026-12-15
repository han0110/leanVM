/-
  LeanPcs.Zk.Record.Birth

  The birth estimate at a tree after the first, from the bridge statements.
-/

module

public import LeanPcs.Zk.Record.Assembly
import LeanPcs.Zk.Record.DrivenBirth
import LeanVM.Prover.Ntt
import LeanVM.Protocol.Verifier.Cost

/-!
# The birth estimate

* `BirthEvent`, `birthEvent_append`: the log before the birth of tree `i` and the birth, which a
  tail of the log with no tree call keeps.
* `birthHist_cutTailOn_evalDistEq`: the history and the birth event of the cut game are those of
  `histRun`.
* `birthDrivenRun`, `prEvent_histRun_birth_eq`: the run of the opening driven by a history with
  any words that the causal run commits, and the factorization of `histRun` by it.
* `prEvent_birthDrivenRun_congr`: two coins with the same words before tree `i` have one
  probability of the data, the history and the birth event in the driven run (`BirthSim`).
* `causalWord_eq`, `level0Word_eq_of_lt`: two honest openings with the same leaves before tree `i`
  commit the same words there.
* `prEvent_histRun_birth_eq_of_class`: the probability of a history in a class of the
  leaves before tree `i` is one constant times the prefix indicator.
* `earlierWords`, `prEvent_cutTailOn_birth_le`: the history lemma with the birth event, summed by
  the class of the leaves before tree `i` (`BirthAlgebraAllTapes`).
* `birthEstimate_of_bridge`: the birth estimate.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Prover LeanPcs
  LeanPcs.Prover LeanPcs.RpmVcv OracleComp OracleSpec Common
open scoped ENNReal

@[expose] public section


/-! ## The birth event -/

private theorem birthLog_birthLog (log : ZkLog) : birthLog (birthLog log) = birthLog log := by
  simp only [birthLog, List.filter_filter, Bool.and_self]

/-- **The log before the birth of a born tree** does not change after the birth. -/
theorem beforeTree_append_of_lt {shape : Shape} {i : ℕ} {l : ZkLog} (T : ZkLog)
    (h : treeCallIndex shape i 0 0 < (treeCalls l).length) :
    beforeTree shape i (l ++ T) = beforeTree shape i l := by
  unfold beforeTree
  rw [birthLog_append, beforeReserve_append, treeCalls_birthLog, ite_eq_left h]

/-- **The birth event** of tree `i`: the log before its birth is `L`, and the log holds its first
tree call. -/
def BirthEvent (shape : Shape) (i : ℕ) (L log : ZkLog) : Prop :=
  beforeTree shape i log = L ∧ treeCallIndex shape i 0 0 < (treeCalls log).length

/-- A tail of the log with no tree call keeps the birth event. -/
theorem birthEvent_append (shape : Shape) (i : ℕ) (L l T : ZkLog) (hT : treeCalls T = []) :
    BirthEvent shape i L (l ++ T) = BirthEvent shape i L l := by
  have hc : treeCalls (l ++ T) = treeCalls l := by
    rw [show treeCalls (l ++ T) = treeCalls l ++ treeCalls T from List.filterMap_append, hT,
      List.append_nil]
  refine propext ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rw [hc] at h2
    exact ⟨(beforeTree_append_of_lt T h2).symm.trans h1, h2⟩
  · exact ⟨(beforeTree_append_of_lt T h2).trans h1, by rw [hc]; exact h2⟩

/-- The post part of the cut game: its hist is the history of the opening, and its log extends
the log before by entries with no tree call. -/
private theorem post_of_mem_support (adversary : ZeroKnowledgeAdversary)
    (choice : CompletenessChoice) (state : adversary.State) (t : Option Proof × List Ev × Bool)
    (s : Table KeccakState × ZkLog)
    {z : ((Bool × Shape) × List Ev × Bool) × Table KeccakState × ZkLog}
    (hz : z ∈ support ((simulateQ logImpl (if t.2.2 then pure ((false, choice.shape), t.2.1, true)
      else do
        let bit ← toZkComp (adversary.distinguish state t.1)
        pure ((bit, choice.shape), t.2.1, false) :
          ZkComp ((Bool × Shape) × List Ev × Bool))).run s)) :
    z.1.2.1 = t.2.1 ∧ ∃ T, z.2.2 = s.2 ++ T ∧ treeCalls T = [] := by
  split at hz
  · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact ⟨rfl, [], by rw [List.append_nil], rfl⟩
  · simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, support_bind,
      support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨T, hT, hTc, -⟩ := LogsAs.toZkComp _ s.1 s.2 y hy
    exact ⟨rfl, T, hT, hTc⟩

/-- **The history and the birth event of the cut game** are those of `histRun`. The post part
makes no tree call. -/
theorem birthHist_cutTailOn_evalDistEq (adversary : ZeroKnowledgeAdversary) (i : ℕ)
    (choice : CompletenessChoice) (state : adversary.State) (hvalid : choice.Valid)
    {level next : Level} {more : List Level}
    (hl : Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more)
    (c : LaneRandomness K × List SwitchRandomness) (s : Table KeccakState × ZkLog) (L : ZkLog) :
    (fun z ↦ (z.1.2.1, BirthEvent choice.shape i L z.2.2)) <$>
        (simulateQ logImpl (cutTailOn adversary i none choice state c)).run s =ᵈ
      (fun z ↦ (z.1.2, BirthEvent choice.shape i L z.2.2)) <$>
        (simulateQ logImpl (histRun adversary i choice state level (next :: more) c)).run s := by
  have hpost : ∀ (state' : adversary.State) (t : Option Proof × List Ev × Bool)
      (s' : Table KeccakState × ZkLog) (z : ((Bool × Shape) × List Ev × Bool) × Table KeccakState ×
        ZkLog), z ∈ support ((simulateQ logImpl (if t.2.2 then
          pure ((false, choice.shape), t.2.1, true)
          else do
            let bit ← toZkComp (adversary.distinguish state' t.1)
            pure ((bit, choice.shape), t.2.1, false) :
              ZkComp ((Bool × Shape) × List Ev × Bool))).run s') →
        (z.1.2.1, BirthEvent choice.shape i L z.2.2) =
          (t.2.1, BirthEvent choice.shape i L s'.2) := by
    intro state' t s' z hz
    obtain ⟨h1, T, hT, hTc⟩ := post_of_mem_support adversary choice state' t s' hz
    rw [h1, hT, birthEvent_append _ _ _ _ _ hTc]
  unfold cutTailOn histRun histPre histData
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
  simp only [histReal]
  refine proj_bind_refl _ _ _ (fun t s₆ ↦ ?_) s₅
  refine (map_evalDistEq_pure_of_support (b := (t.2.1, BirthEvent choice.shape i L s₆.2))
    fun z hz ↦ ?_).trans ?_
  · simp only [simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨y, hy, hz⟩ := hz
    rw [hpost state' y.1 y.2 z hz]
    obtain ⟨hy1, T, hT, hTc⟩ : y.1.2.1 = t.2.1 ∧ ∃ T, y.2.2 = s₆.2 ++ T ∧ treeCalls T = [] := by
      split at hy
      · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
        rw [hy]
        exact ⟨rfl, [], by rw [List.append_nil], rfl⟩
      · split at hy
        · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
          rw [hy]
          exact ⟨rfl, [], by rw [List.append_nil], rfl⟩
        · simp only [simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion] at hy
          obtain ⟨w, hw, hy⟩ := hy
          obtain ⟨T, hT, hTc, -⟩ := LogsAs.run_zkCall _ _ s₆.1 s₆.2 w hw
          split at hy <;>
            simp only [simulateQ_pure, StateT.run_pure, support_pure,
              Set.mem_singleton_iff] at hy <;>
            rw [hy] <;> exact ⟨rfl, T, hT, hTc⟩
    rw [hy1, hT, birthEvent_append _ _ _ _ _ hTc]
  · simp only [simulateQ_pure, StateT.run_pure, map_pure]
    exact EvalDistEq.rfl

/-! ## The run driven by a history with free words -/

/-- **The run of the opening after `histPre` driven by the history `g`** with the words `W`. -/
def birthDriven (i : ℕ) (choice : CompletenessChoice) (level : Level)
    (rest : List Level) (W : ℕ → Word) (g : List Ev)
    (dp : HistData choice.shape × (Tree × List (List (KeccakState × KeccakState)))) :
    ZkComp (HistData choice.shape × List Ev) := do
  let t ← zkDrivenRun i none (badBetas (level :: rest)) (2 ^ 25) W
    (Model.whirLevels 0 (level :: rest)
      (Model.inputClaim level (histClaims choice dp.1))) g
    ⟨dp.1.2.2.2.2, [], none⟩ [] [(dp.2, choice.shape.lanes)]
  pure (dp.1, t.2.1)

/-- **`histRun` with the run of the opening driven by the history `g`** and the words `W`. -/
def birthDrivenRun (adversary : ZeroKnowledgeAdversary) (i : ℕ)
    (choice : CompletenessChoice) (state : adversary.State) (level : Level)
    (rest : List Level) (x : LaneRandomness K × List SwitchRandomness) (W : ℕ → Word)
    (g : List Ev) : ZkComp (HistData choice.shape × List Ev) :=
  histPre adversary choice state level x >>= birthDriven i choice level rest W g

/-- The data of `birthDriven` is that of its input. -/
private theorem birthDriven_fst {i : ℕ} {choice : CompletenessChoice}
    {level : Level} {rest : List Level} {W : ℕ → Word} {g : List Ev}
    {dp : HistData choice.shape × (Tree × List (List (KeccakState × KeccakState)))}
    {s : Table KeccakState × ZkLog}
    {z : (HistData choice.shape × List Ev) × Table KeccakState × ZkLog}
    (hz : z ∈ support
      ((simulateQ logImpl (birthDriven i choice level rest W g dp)).run s)) :
    z.1.1 = dp.1 := by
  unfold birthDriven at hz
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨_, _, rfl⟩ := hz
  rfl

open Classical in
/-- **The factorization of `histRun` by its history** with an event `Φ` of the log
(`HistoryFactorization`): for words `W` that the causal run commits, the probability of the data
`d`, the history `g` and `Φ` is that of the driven run times the indicator that `g` is a prefix of
the honest opening. -/
theorem prEvent_histRun_birth_eq (adversary : ZeroKnowledgeAdversary) (i : ℕ)
    (choice : CompletenessChoice) (state : adversary.State) (hvalid : choice.Valid)
    {level next : Level} {more : List Level}
    (hl : Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more)
    (hH : HistoryFactorization) {x : LaneRandomness K × List SwitchRandomness}
    (hx : x ∈ support (honestCoins choice.shape)) (d : HistData choice.shape) (g : List Ev)
    (s : Table KeccakState × ZkLog) (Φ : ZkLog → Prop) (W : ℕ → Word)
    (hW : ∀ m g' Wd, (causalCommits (onTape (historyTape g)) (Model.Prover.proveWhir
      (level :: next :: more) (Model.Prover.levelLanes level choice.words.toArray x.1)
      (histClaims choice d) x.2) (Model.whirLevels 0 (level :: next :: more)
        (Model.inputClaim level (histClaims choice d)))
      [level0Commit choice.shape level
        (Model.Prover.levelLanes level choice.words.toArray x.1)] [])[m]? = some (g', Wd) →
      W (1 + m) = Wd) :
    Pr{let z ← (simulateQ logImpl (histRun adversary i choice state level (next :: more)
        x)).run s}[z.1 = (d, g) ∧ Φ z.2.2] =
      Pr{let z ← (simulateQ logImpl (birthDrivenRun adversary i choice state level (next :: more)
        x W g)).run s}[z.1 = (d, g) ∧ Φ z.2.2] *
        if HistPrefix choice x d g then 1 else 0 := by
  unfold histRun birthDrivenRun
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
      (congrArg Prod.fst h.1)), prEvent_eq_zero_of_forall_mem_support _ _
      fun z hz h ↦ hd ((birthDriven_fst hz).symm.trans (congrArg Prod.fst h.1)), zero_mul]
  subst hd
  simp only [histReal, birthDriven, HistPrefix, openRun, hl]
  simp only [bind_pure_comp, simulateQ_map, StateT.run_map, prEvent_map, Prod.mk.injEq, true_and]
  rw [prEvent_eq_tsum_ite, prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun w ↦ ?_
  by_cases hwg : w.1.2.1 = g ∧ Φ w.2.2
  swap
  · simp only [hwg, ↓reduceIte, zero_mul]
  simp only [hwg, and_self, ↓reduceIte]
  have hfit := honestCoins_fit hvalid hl hx
  have key := hH i none (badBetas (level :: next :: more)) (2 ^ 25)
    (Model.whirLevels 0 (level :: next :: more)
      (Model.inputClaim level (histClaims choice d')))
    (Model.Prover.proveWhir (level :: next :: more)
      (Model.Prover.levelLanes level choice.words.toArray x.1) (histClaims choice d') x.2)
    [level0Commit choice.shape level
      (Model.Prover.levelLanes level choice.words.toArray x.1)]
    ⟨d'.2.2.2.2, [], none⟩ [] [(p, choice.shape.lanes)] [] W s' w ?_ (.cons ⟨hh, hw⟩ .nil) ?_
  · simp only [List.nil_append, hwg.1] at key
    rw [key]
  · rw [List.nil_append, hwg.1]
    exact meets_open (historyTape g) hvalid hl _ choice.words x.1 x.2 hfit.1 hfit.2
  · intro m g' Wd hm
    rw [List.nil_append, hwg.1] at hm
    simpa only [List.length_singleton] using hW m g' Wd hm

/-! ## Two coins with the same words before tree `i` -/

/-- The tree calls of tree `0`. -/
private theorem treeCallIndex_one {shape : Shape} {level : Level} {rest : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: rest) :
    treeCallIndex shape 1 0 0 = 2 ^ level.logDomain * (8 * 2 ^ level.fold / rate + 1) := by
  simp [treeCallIndex, treeShapes, hl, leafWords]

open Classical in
/-- **The driven runs of two coins with the same words before tree `i`** have one probability of
the data `d`, the history `g` and the birth event of tree `i`, if their words agree at the
positions that the run on `g` installs. Before the birth of tree `i` the two runs make the same
calls (`birthSim_zkDrivenRun`), and `BirthSim.evalDistEq` gives the law. -/
theorem prEvent_birthDrivenRun_congr (adversary : ZeroKnowledgeAdversary) {i : ℕ}
    (hi : 1 ≤ i) (choice : CompletenessChoice) (state : adversary.State) {level next : Level}
    {more : List Level}
    (hl : Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more)
    {x₁ x₂ : LaneRandomness K × List SwitchRandomness}
    (hx : level0Word choice.shape level choice.words x₁.1 =
      level0Word choice.shape level choice.words x₂.1)
    (d : HistData choice.shape) (g : List Ev) {W₁ W₂ : ℕ → Word}
    (hW : ∀ m v, (W₁ m v).length = (W₂ m v).length)
    (hshape : ∀ m (Lm : Level), (level :: next :: more)[m]? = some Lm →
      ∀ v < 2 ^ Lm.logDomain, (W₁ m v).length = leafWords (level :: next :: more) m Lm)
    (heq : ∀ m < i, W₁ m = W₂ m)
    (h0 : W₁ 0 = level0Word choice.shape level choice.words x₁.1)
    (hagree : ∀ p ∈ openedAlong (badBetas (level :: next :: more)) i none
        (Model.whirLevels 0 (level :: next :: more)
          (Model.inputClaim level (histClaims choice d))) g [] [level.logDomain],
      ∀ q ∈ p.2, W₁ p.1 q = W₂ p.1 q)
    (L : ZkLog) (s : Table KeccakState × ZkLog) (hinj : EdgesInj s.1.live)
    (hs : treeCalls s.2 = []) :
    Pr{let z ← (simulateQ logImpl (birthDrivenRun adversary i choice state level (next :: more)
        x₁ W₁ g)).run s}[z.1 = (d, g) ∧ BirthEvent choice.shape i L z.2.2] =
      Pr{let z ← (simulateQ logImpl (birthDrivenRun adversary i choice state level (next :: more)
        x₂ W₂ g)).run s}[z.1 = (d, g) ∧ BirthEvent choice.shape i L z.2.2] := by
  have hpre :
      histPre adversary choice state level x₂ = histPre adversary choice state level x₁ := by
    unfold histPre
    rw [hx]
  have hsim : BirthSim (treeCallIndex choice.shape i 0 0) (fun _ _ a b ↦ a = b) 0 []
      (histPre adversary choice state level x₁ >>=
        birthDriven i choice level (next :: more) W₁ g)
      (histPre adversary choice state level x₁ >>= fun dp ↦
        birthDriven i choice level (next :: more) (if dp.1 = d then W₂ else W₁) g dp) := by
    unfold histPre
    rw [bind_assoc, bind_assoc]
    refine (birthSim_reservedTree level.logDomain (8 * 2 ^ level.fold / rate + 1) _
      (fun v _ ↦ by rw [length_level0Word]) [] 0).bind
      fun c' I' p₁ p₂ ⟨hp, hc, _, hh, hw, hE⟩ ↦ ?_
    subst hp
    rw [Nat.zero_add, ← treeCallIndex_one hl] at hc
    subst hc
    rw [map_eq_bind_pure_comp, bind_assoc, bind_assoc]
    refine (BirthSim.of_callsOnly (callsOnly_histData adversary choice state _) _ I').bind
      fun c'' I'' a b ⟨hc', hI, hab⟩ ↦ ?_
    subst hc' hI hab
    simp only [Function.comp_apply, pure_bind, birthDriven]
    have hW' : ∀ m v, (W₁ m v).length = ((if a = d then W₂ else W₁) m v).length := by
      split_ifs
      exacts [hW, fun _ _ ↦ rfl]
    have heq' : ∀ m < i, W₁ m = (if a = d then W₂ else W₁) m := by
      split_ifs
      exacts [heq, fun _ _ ↦ rfl]
    have hagree' : ∀ p ∈ openedAlong (badBetas (level :: next :: more)) i none
        (Model.whirLevels 0 (level :: next :: more)
          (Model.inputClaim level (histClaims choice a))) g [] [level.logDomain],
        ∀ q ∈ p.2, W₁ p.1 q = (if a = d then W₂ else W₁) p.1 q := by
      split_ifs with had
      · subst had
        exact hagree
      · exact fun _ _ _ _ ↦ rfl
    refine (birthSim_zkDrivenRun hl _ _ hW' hshape heq' _ g _ []
      [(p₁, choice.shape.lanes)] [(p₁, choice.shape.lanes)] _ rfl (by simpa using hi)
      (commitShapes_whirLevels 0 level (next :: more) _)
      (fun m c₁ c₂ h₁ h₂ ↦ ?_) ?_).bind fun _ _ r t h ↦ by exact .pure (by rw [h])
    · rcases m with _ | m
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at h₁ h₂
        subst h₁ h₂
        exact ⟨rfl, rfl, rfl, rfl, hw.trans h0.symm, hw.trans (h0.symm.trans (heq' 0 hi)),
          fun v _ _ ↦ ⟨rfl, hE v⟩⟩
      · simp at h₁
    · simpa only [List.map_cons, List.map_nil, hh] using hagree'
  have h := hsim.evalDistEq id id (fun _ _ _ _ h ↦ h) (t₁ := s.1) (t₂ := s.1) (L₁ := s.2)
    (L₂ := s.2) ⟨fun _ ↦ Iff.rfl, hinj, by simp⟩ (by rw [hs]; rfl) (by rw [hs]; rfl)
    (fun _ ↦ rfl) rfl
  have he := h.prEvent_eq fun q ↦ q.1 = (d, g) ∧ q.2.1 = L ∧
    treeCallIndex choice.shape i 0 0 < q.2.2
  simp only [prEvent_map, id] at he
  unfold birthDrivenRun
  rw [hpre]
  refine he.trans (prEvent_run_bind_congr _ _ (fun dp s' ↦ ?_) s)
  by_cases hd : dp.1 = d
  · rw [ite_eq_left hd]
  · rw [ite_eq_right hd, prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h ↦ hd
      ((birthDriven_fst hz).symm.trans (congrArg Prod.fst h.1)),
      prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h ↦ hd
      ((birthDriven_fst hz).symm.trans (congrArg Prod.fst h.1))]

/-! ## The words of two coins with the same leaves before tree `i` -/

/-- **A code is zero past the domain.** -/
theorem getD_encode_of_le (L : Level) (lane : List E) {v : ℕ}
    (hv : 2 ^ L.logDomain ≤ v) : (Model.Prover.encode L lane).getD v 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simpa [Model.Prover.encode] using hv)]
  rfl

/-- **The word of a commitment of the causal run is zero past the domain** of its level. -/
theorem causalWord_zero_of_le {shape : Shape} (hvalid : shape.Valid)
    {level next : Level} {more : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: more)
    (words : Vector K (2 ^ shape.n))
    (claims : List (List E × E)) (τ : ℕ → E) {x : LaneRandomness K × List SwitchRandomness}
    (hx : x ∈ support (honestCoins shape)) {j : ℕ} {g : List Ev} {W : Word}
    (hj : (causalCommits (onTape τ) (Model.Prover.proveWhir (level :: next :: more)
      (Model.Prover.levelLanes level words.toArray x.1) claims x.2)
      (Model.whirLevels 0 (level :: next :: more) (Model.inputClaim level claims))
      [level0Commit shape level (Model.Prover.levelLanes level words.toArray x.1)] [])[j]? =
        some (g, W))
    {L : Level} (hL : (next :: more)[j]? = some L) {v : ℕ} (hv : 2 ^ L.logDomain ≤ v) :
    ∀ y ∈ W v, y = 0 := by
  obtain ⟨ch, cs, c, htape⟩ : ∃ ch cs c,
      tailAt τ (level :: next :: more) 0 = (ch :: cs, c) := ⟨_, _, _, rfl⟩
  obtain ⟨r, t, rfl⟩ := honestCoins_shaped hl hx τ htape
  obtain ⟨hW, -⟩ := commits_open τ hvalid hl claims htape words r t j hj hL
  rw [hW]
  intro e he
  simp only [Model.Prover.levelWord, List.mem_flatMap, List.mem_map] at he
  obtain ⟨_, ⟨a, -, rfl⟩, he⟩ := he
  rw [getD_encode_of_le L a hv] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> rfl

/-- **Two leaves of level `0` that agree on the domain** are one word. -/
theorem level0Word_eq_of_lt {shape : Shape} (words : Vector K (2 ^ shape.n)) {level : Level}
    {r₁ r₂ : LaneRandomness K}
    (h : ∀ v < 2 ^ level.logDomain,
      level0Word shape level words r₁ v = level0Word shape level words r₂ v) :
    level0Word shape level words r₁ = level0Word shape level words r₂ := by
  funext v
  by_cases hv : v < 2 ^ level.logDomain
  · exact h v hv
  · simp only [level0Word, level0Commit, Model.Prover.firstWord, List.map_map]
    refine List.ext_getElem (by simp [Model.Prover.levelLanes]) fun j h₁ h₂ ↦ ?_
    simp only [List.getElem_map, Function.comp_apply, getD_encode_of_le level _ (not_lt.mp hv)]

/-- **The words of a commitment before tree `i` of two honest openings** with one history prefix
are one word if their leaves agree on the domain: there they are the leaves
(`tailLeaf_of_commit`), past it zero. -/
theorem causalWord_eq {shape : Shape} (hvalid : shape.Valid)
    {level next : Level} {more : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: more)
    (words : Vector K (2 ^ shape.n))
    (claims : List (List E × E)) (g : List Ev) {x₁ x₂ : LaneRandomness K × List SwitchRandomness}
    (hx₁ : x₁ ∈ support (honestCoins shape)) (hx₂ : x₂ ∈ support (honestCoins shape))
    (hpre₁ : g <+: (openRun (onTape (historyTape g)) shape claims words x₁.1 x₁.2).1)
    (hpre₂ : g <+: (openRun (onTape (historyTape g)) shape claims words x₂.1 x₂.2).1)
    {m : ℕ} {L : Level} (hL : (next :: more)[m]? = some L)
    (hleaf : ∀ v < 2 ^ L.logDomain,
      leafWord shape (level :: next :: more) (historyTape g) words x₁ (m + 1) v =
        leafWord shape (level :: next :: more) (historyTape g) words x₂ (m + 1) v)
    {g₁ g₂ : List Ev} {W₁ W₂ : Word}
    (h₁ : (causalCommits (onTape (historyTape g)) (Model.Prover.proveWhir (level :: next :: more)
      (Model.Prover.levelLanes level words.toArray x₁.1) claims x₁.2)
      (Model.whirLevels 0 (level :: next :: more) (Model.inputClaim level claims))
      [level0Commit shape level (Model.Prover.levelLanes level words.toArray x₁.1)] [])[m]? =
        some (g₁, W₁))
    (h₂ : (causalCommits (onTape (historyTape g)) (Model.Prover.proveWhir (level :: next :: more)
      (Model.Prover.levelLanes level words.toArray x₂.1) claims x₂.2)
      (Model.whirLevels 0 (level :: next :: more) (Model.inputClaim level claims))
      [level0Commit shape level (Model.Prover.levelLanes level words.toArray x₂.1)] [])[m]? =
        some (g₂, W₂)) :
    W₁ = W₂ := by
  have hin : ∀ {x : LaneRandomness K × List SwitchRandomness}, x ∈ support (honestCoins shape) →
      g <+: (openRun (onTape (historyTape g)) shape claims words x.1 x.2).1 →
      ∀ {g' : List Ev} {W : Word},
      (causalCommits (onTape (historyTape g)) (Model.Prover.proveWhir (level :: next :: more)
        (Model.Prover.levelLanes level words.toArray x.1) claims x.2)
        (Model.whirLevels 0 (level :: next :: more) (Model.inputClaim level claims))
        [level0Commit shape level (Model.Prover.levelLanes level words.toArray x.1)] [])[m]? =
          some (g', W) → ∀ v < 2 ^ L.logDomain,
      W v = leafWord shape (level :: next :: more) (historyTape g) words x (m + 1) v := by
    intro x hx hpre g' W hj v hv
    simp only [openRun, hl] at hpre
    have hshaped := fun τ (ch : SwitchChallenges) (cs : List SwitchChallenges)
      (c : LastChallenges) (htape : tailAt τ (level :: next :: more) 0 = (ch :: cs, c)) ↦
      honestCoins_shaped hl hx τ htape
    have hP := (prefix_of_mem_causalCommits _ _ _ _ _ (List.mem_of_getElem? hj)).2
    rcases List.prefix_or_prefix_of_prefix hP hpre with hg | hg
    · rw [tailLeaf_of_commit hvalid hl claims words _ hshaped hj hg hL hv,
        tapeAlong_historyTape_of_prefix (List.prefix_refl g)]
      simp [leafWord, hL]
    · rw [tailLeaf_of_commit hvalid hl claims words _ hshaped hj
        (List.prefix_refl g') hL hv, tapeAlong_historyTape_of_prefix hg]
      simp [leafWord, hL]
  funext v
  by_cases hv : v < 2 ^ L.logDomain
  · rw [hin hx₁ hpre₁ h₁ v hv, hin hx₂ hpre₂ h₂ v hv, hleaf v hv]
  have hz₁ := causalWord_zero_of_le hvalid hl words claims _ hx₁ h₁ hL (not_lt.mp hv)
  have hz₂ := causalWord_zero_of_le hvalid hl words claims _ hx₂ h₂ hL (not_lt.mp hv)
  have hc₁ := coinsShaped_of_mem_support hx₁
  have hc₂ := coinsShaped_of_mem_support hx₂
  rw [hl] at hc₁ hc₂
  have hlen₁ := length_causalCommits _ _ _ _ _ _ (commitRows_proveWhir _ _ _ _ _ hc₁) _ _ h₁ v
  have hlen₂ := length_causalCommits _ _ _ _ _ _ (commitRows_proveWhir _ _ _ _ _ hc₂) _ _ h₂ v
  refine List.ext_getElem (by rw [hlen₁, hlen₂]) fun j hj₁ hj₂ ↦ ?_
  rw [hz₁ _ (List.getElem_mem hj₁), hz₂ _ (List.getElem_mem hj₂)]

/-! ## The words of a coin at a data -/

/-- The widths of the levels after the first. -/
private theorem levelShapes_getD : ∀ (rest : List Level) (j : ℕ) (L : Level),
    rest[j]? = some L → ((levelShapes rest).map Prod.snd).getD j 0 =
      3 * (2 ^ L.fold + if j + 1 = rest.length then 1 else 0)
  | [], _, _, h => by simp at h
  | a :: more, 0, L, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    cases more <;> simp [levelShapes]
  | a :: more, j + 1, L, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [levelShapes, List.map_cons, List.getD_cons_succ, levelShapes_getD more j L h,
      List.length_cons, Nat.add_right_cancel_iff]

private theorem length_levelShapes : ∀ rest : List Level, (levelShapes rest).length = rest.length
  | [] => rfl
  | _ :: more => by simp [levelShapes, length_levelShapes more]

/-- **The words of an honest opening have the leaf widths** of their trees. -/
theorem length_openWords_leafWords {shape : Shape} {level : Level} {rest : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: rest) (words : Vector K (2 ^ shape.n))
    (claims : List (List E × E)) (τ : ℕ → E) {x : LaneRandomness K × List SwitchRandomness}
    (hx : x ∈ support (honestCoins shape)) (m : ℕ) (Lm : Level)
    (hm : (level :: rest)[m]? = some Lm) (v : ℕ) :
    (openWords shape level rest words claims τ x m v).length =
      leafWords (level :: rest) m Lm := by
  rw [length_openWords hl words claims τ hx]
  rcases m with _ | m
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hm
    subst hm
    simp only [↓reduceIte, leafWords]
  · simp only [List.getElem?_cons_succ] at hm
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, levelShapes_getD rest m Lm hm,
      leafWords, List.length_cons, Nat.add_right_cancel_iff]

open Classical in
/-- **Two honest coins with the same leaves before tree `i`** at the history `g`: the probability
of the data `d`, the history `g` and the birth event of the second is that of the first if `g` is
a prefix of its honest opening, else zero. The driven runs of the two take the words of the
first where its causal run commits before tree `i`, those of the second elsewhere before it. -/
theorem prEvent_histRun_birth_eq_of_class
    (adversary : ZeroKnowledgeAdversary) {i : ℕ} (hi : 1 ≤ i)
    (choice : CompletenessChoice) (state : adversary.State) (hvalid : choice.Valid)
    {level next : Level} {more : List Level}
    (hl : Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more)
    (hH : HistoryFactorization) (hA : OpenedWordsAgree)
    {x₁ x : LaneRandomness K × List SwitchRandomness}
    (hx₁ : x₁ ∈ support (honestCoins choice.shape)) (hx : x ∈ support (honestCoins choice.shape))
    (d : HistData choice.shape) (g : List Ev) (L : ZkLog) (s : Table KeccakState × ZkLog)
    (hinj : EdgesInj s.1.live) (hs : treeCalls s.2 = [])
    (hR1 : Pr{let z ← (simulateQ logImpl (histRun adversary i choice state level (next :: more)
      x₁)).run s}[z.1 = (d, g) ∧ BirthEvent choice.shape i L z.2.2] ≠ 0)
    (hclass : ∀ j < i, ∀ Lj : Level, (level :: next :: more)[j]? = some Lj →
      ∀ v < 2 ^ Lj.logDomain,
        leafWord choice.shape (level :: next :: more) (historyTape g) choice.words x j v =
          leafWord choice.shape (level :: next :: more) (historyTape g) choice.words x₁
            j v) :
    Pr{let z ← (simulateQ logImpl (histRun adversary i choice state level (next :: more)
        x)).run s}[z.1 = (d, g) ∧ BirthEvent choice.shape i L z.2.2] =
      Pr{let z ← (simulateQ logImpl (histRun adversary i choice state level (next :: more)
        x₁)).run s}[z.1 = (d, g) ∧ BirthEvent choice.shape i L z.2.2] *
        if HistPrefix choice x d g then 1 else 0 := by
  have hadm : ∀ y : LaneRandomness K × List SwitchRandomness, ∀ m g' Wd,
      (causalCommits (onTape (historyTape g)) (Model.Prover.proveWhir (level :: next :: more)
        (Model.Prover.levelLanes level choice.words.toArray y.1) (histClaims choice d) y.2)
        (Model.whirLevels 0 (level :: next :: more)
          (Model.inputClaim level (histClaims choice d)))
        [level0Commit choice.shape level
          (Model.Prover.levelLanes level choice.words.toArray y.1)] [])[m]? = some (g', Wd) →
      openWords choice.shape level (next :: more) choice.words (histClaims choice d)
        (historyTape g) y (1 + m) = Wd := by
    intro y m g' Wd hm
    simp [openWords, hm]
  have hpre₁ : HistPrefix choice x₁ d g := by
    by_contra hn
    rw [prEvent_histRun_birth_eq adversary i choice state hvalid hl hH hx₁ d g s _ _ (hadm x₁),
      ite_eq_right hn, mul_zero] at hR1
    exact hR1 rfl
  by_cases hp : HistPrefix choice x d g
  swap
  · rw [prEvent_histRun_birth_eq adversary i choice state hvalid hl hH hx d g s _ _ (hadm x),
      ite_eq_right hp, mul_zero, mul_zero]
  rw [ite_eq_left hp, mul_one]
  set A := openWords choice.shape level (next :: more) choice.words (histClaims choice d)
    (historyTape g) x₁ with hA_def
  set B := openWords choice.shape level (next :: more) choice.words (histClaims choice d)
    (historyTape g) x with hB_def
  set C₁ := causalCommits (onTape (historyTape g)) (Model.Prover.proveWhir (level :: next :: more)
    (Model.Prover.levelLanes level choice.words.toArray x₁.1) (histClaims choice d) x₁.2)
    (Model.whirLevels 0 (level :: next :: more)
      (Model.inputClaim level (histClaims choice d)))
    [level0Commit choice.shape level
      (Model.Prover.levelLanes level choice.words.toArray x₁.1)] [] with hC₁
  obtain ⟨Wa, hWa⟩ : ∃ Wa : ℕ → Word, ∀ m,
      Wa m = if m < i ∧ m ≠ 0 ∧ C₁[m - 1]? = none then B m else A m := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨Wb, hWb⟩ : ∃ Wb : ℕ → Word, ∀ m,
      Wb m = if m < i ∧ (m = 0 ∨ C₁[m - 1]? ≠ none) then A m else B m := ⟨_, fun _ ↦ rfl⟩
  have hheq : ∀ m < i, Wa m = Wb m := by
    intro m hm
    rw [hWa, hWb]
    by_cases h0 : m = 0
    · subst h0
      simp [hm]
    · by_cases hc : C₁[m - 1]? = none <;> simp [hm, h0, hc]
  have hlen : ∀ m v, (A m v).length = (B m v).length := fun m v ↦ by
    rw [hA_def, hB_def, length_openWords hl _ _ _ hx₁, length_openWords hl _ _ _ hx]
  have hx0 : level0Word choice.shape level choice.words x₁.1 =
      level0Word choice.shape level choice.words x.1 :=
    level0Word_eq_of_lt choice.words fun v hv ↦ by
      simpa [leafWord] using (hclass 0 hi level rfl v hv).symm
  have hadmA : ∀ m g' Wd,
      (causalCommits (onTape (historyTape g)) (Model.Prover.proveWhir (level :: next :: more)
        (Model.Prover.levelLanes level choice.words.toArray x₁.1) (histClaims choice d) x₁.2)
        (Model.whirLevels 0 (level :: next :: more)
          (Model.inputClaim level (histClaims choice d)))
        [level0Commit choice.shape level
          (Model.Prover.levelLanes level choice.words.toArray x₁.1)] [])[m]? = some (g', Wd) →
      Wa (1 + m) = Wd := by
    intro m g' Wd hm
    have hc : C₁[1 + m - 1]? ≠ none := by
      simp [hC₁, hm]
    rw [hWa, ite_eq_right fun h ↦ hc h.2.2]
    exact hadm _ m g' Wd hm
  have hadmB : ∀ m g' Wd,
      (causalCommits (onTape (historyTape g)) (Model.Prover.proveWhir (level :: next :: more)
        (Model.Prover.levelLanes level choice.words.toArray x.1) (histClaims choice d) x.2)
        (Model.whirLevels 0 (level :: next :: more)
          (Model.inputClaim level (histClaims choice d)))
        [level0Commit choice.shape level
          (Model.Prover.levelLanes level choice.words.toArray x.1)] [])[m]? = some (g', Wd) →
      Wb (1 + m) = Wd := by
    intro m g' Wd hm
    rw [hWb]
    split_ifs with hc
    · obtain ⟨hmi, hc⟩ := hc
      have hc : C₁[m]? ≠ none := by simpa using hc
      obtain ⟨⟨g₁, W₁⟩, h₁⟩ := Option.ne_none_iff_exists'.mp hc
      rw [show A (1 + m) = W₁ by simp [hA_def, openWords, ← hC₁, h₁]]
      rcases hLm : (next :: more)[m]? with _ | Lm
      · have hz : ∀ (W : Word) (g'' : List Ev) (y : LaneRandomness K × List SwitchRandomness),
            y ∈ support (honestCoins choice.shape) →
            (causalCommits (onTape (historyTape g)) (Model.Prover.proveWhir (level :: next :: more)
              (Model.Prover.levelLanes level choice.words.toArray y.1) (histClaims choice d) y.2)
              (Model.whirLevels 0 (level :: next :: more)
                (Model.inputClaim level (histClaims choice d)))
              [level0Commit choice.shape level
                (Model.Prover.levelLanes level choice.words.toArray y.1)] [])[m]? =
              some (g'', W) → ∀ v, W v = [] := by
          intro W g'' y hy hW v
          have hcs := coinsShaped_of_mem_support hy
          rw [hl] at hcs
          have hlenW := length_causalCommits _ _ _ _ _ _ (commitRows_proveWhir _ _ _ _ _ hcs) _
            _ hW v
          rw [List.getD_eq_default _ _ (by
            rw [List.length_map, length_levelShapes]
            exact List.getElem?_eq_none_iff.mp hLm)] at hlenW
          exact List.eq_nil_of_length_eq_zero hlenW
        funext v
        rw [hz _ _ _ hx₁ h₁ v, hz _ _ _ hx hm v]
      · exact causalWord_eq hvalid hl choice.words _ g hx₁ hx hpre₁ hp hLm
          (fun v hv ↦ (hclass (m + 1) (by omega) Lm (by simpa using hLm) v hv).symm) h₁ hm
    · exact hadm _ m g' Wd hm
  rw [prEvent_histRun_birth_eq adversary i choice state hvalid hl hH hx d g s _ Wb hadmB,
    ite_eq_left hp, mul_one, prEvent_histRun_birth_eq adversary i choice state hvalid hl hH hx₁ d
    g s _ Wa hadmA, ite_eq_left hpre₁, mul_one]
  refine (prEvent_birthDrivenRun_congr adversary hi choice state hl hx0 d g (fun m v ↦ ?_)
    (fun m Lm hm v _ ↦ ?_) hheq ?_ (fun p hpm q hq ↦ ?_) L s hinj hs).symm
  · rw [hWa, hWb]
    split_ifs <;> simp only [hlen]
  · rw [hWa]
    split_ifs
    · exact length_openWords_leafWords hl _ _ _ hx m Lm hm v
    · exact length_openWords_leafWords hl _ _ _ hx₁ m Lm hm v
  · rw [hWa, ite_eq_right fun h ↦ h.2.1 rfl]
    simp [hA_def, openWords]
  · by_cases hpi : p.1 < i
    · rw [hheq p.1 hpi]
    rw [hWa, hWb, ite_eq_right fun h ↦ hpi h.1, ite_eq_right fun h ↦ hpi h.1]
    obtain ⟨z, hz, hzd⟩ : ∃ z ∈ support ((simulateQ logImpl (histRun adversary i choice state
        level (next :: more) x₁)).run s), z.1 = (d, g) := by
      by_contra! hn
      exact hR1 (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h ↦ hn z hz h.1)
    exact openWords_agree adversary i choice state hl hA d g s ⟨z, hz, hzd⟩ hpre₁ hp p hpm q hq

/-! ## The history lemma with the birth event -/

open Classical in
/-- **The leaves of the trees before tree `i`** of the coins `c` on the tape `τ`, empty off the
trees. -/
noncomputable def earlierWords {shape : Shape} (levels : List Level)
    (τ : ℕ → E) (words : Vector K (2 ^ shape.n)) (i : ℕ)
    (c : LaneRandomness K × List SwitchRandomness) : ℕ → ℕ → List K := fun j u ↦
  if j < i ∧ ∃ Lj : Level, levels[j]? = some Lj ∧ u < 2 ^ Lj.logDomain then
    leafWord shape levels τ words c j u
  else []

/-- Two coins have the same leaves before tree `i` exactly when `earlierWords` agree. -/
private theorem forall_leafWord_iff_earlierWords {shape : Shape} (levels : List Level)
    (τ : ℕ → E) (words : Vector K (2 ^ shape.n)) (i : ℕ)
    (c c₁ : LaneRandomness K × List SwitchRandomness) :
    (∀ j < i, ∀ Lj : Level, levels[j]? = some Lj → ∀ u < 2 ^ Lj.logDomain,
      leafWord shape levels τ words c j u = earlierWords levels τ words i c₁ j u) ↔
      earlierWords levels τ words i c₁ = earlierWords levels τ words i c := by
  refine ⟨fun h ↦ funext₂ fun j u ↦ ?_, fun h j hj Lj hLj u hu ↦ ?_⟩
  · unfold earlierWords
    split_ifs with hg
    · obtain ⟨hj, Lj, hLj, hu⟩ := hg
      have := h j hj Lj hLj u hu
      unfold earlierWords at this
      rw [ite_eq_left ⟨hj, Lj, hLj, hu⟩] at this
      exact this.symm
    · rfl
  · have := congrFun₂ h j u
    unfold earlierWords at this ⊢
    rw [ite_eq_left ⟨hj, Lj, hLj, hu⟩, ite_eq_left ⟨hj, Lj, hLj, hu⟩] at this
    rw [ite_eq_left ⟨hj, Lj, hLj, hu⟩]
    exact this.symm

/-- **The first block of leaf `v` of tree `i` is `xb`** for the coins `c` on the tape of `g`. -/
def BirthBlock (levels : List Level) {shape : Shape}
    (words : Vector K (2 ^ shape.n)) (g : List Ev) (i v : ℕ) (xb : KeccakState)
    (c : LaneRandomness K × List SwitchRandomness) : Prop :=
  ∃ L, levels[i]? = some L ∧ v < 2 ^ L.logDomain ∧
    firstFeed ((leafWord shape levels (historyTape g) words c i v).flatMap K.toBytes) = xb

open Classical in
/-- **The history lemma at one data, one history and one class of the leaves before tree `i`**
(`BirthAlgebraAllTapes`): the coins of the class with the first block `xb`, against those of the
class, at most `|K|^-6`. -/
theorem tsum_birthProb_class_le (adversary : ZeroKnowledgeAdversary)
    {i : ℕ} (hi : 1 ≤ i) (choice : CompletenessChoice) (state : adversary.State)
    (hvalid : choice.Valid) {level next : Level} {more : List Level}
    (hl : Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more)
    (hH : HistoryFactorization) (hQ : QueriesByTree) (hA : OpenedWordsAgree)
    (hBA : BirthAlgebraAllTapes i) (s : Table KeccakState × ZkLog)
    (hinj : EdgesInj s.1.live) (hs : treeCalls s.2 = []) (d : HistData choice.shape)
    (g : List Ev) (L : ZkLog) (v : ℕ) (xb : KeccakState) (w : ℕ → ℕ → List K) :
    ∑' x, Pr{let y ← honestCoins choice.shape}[y = x] *
        (if w = earlierWords (level :: next :: more) (historyTape g) choice.words i x then
          (if BirthBlock (level :: next :: more) choice.words g i v xb x then
            Pr{let z ← (simulateQ logImpl (histRun adversary i choice state level (next :: more)
              x)).run s}[z.1 = (d, g) ∧ BirthEvent choice.shape i L z.2.2]
          else 0)
        else 0) ≤
      ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹ * ∑' x, Pr{let y ← honestCoins choice.shape}[y = x] *
        (if w = earlierWords (level :: next :: more) (historyTape g) choice.words i x then
          Pr{let z ← (simulateQ logImpl (histRun adversary i choice state level (next :: more)
            x)).run s}[z.1 = (d, g) ∧ BirthEvent choice.shape i L z.2.2]
        else 0) := by
  set P : LaneRandomness K × List SwitchRandomness → ℝ≥0∞ := fun c ↦
    Pr{let z ← (simulateQ logImpl (histRun adversary i choice state level (next :: more)
      c)).run s}[z.1 = (d, g) ∧ BirthEvent choice.shape i L z.2.2] with hP
  set κ := fun c ↦ earlierWords (level :: next :: more) (historyTape g) choice.words i c
    with hκ
  by_cases hex : ∃ x₁ ∈ support (honestCoins choice.shape), w = κ x₁ ∧ P x₁ ≠ 0
  swap
  · push Not at hex
    refine le_of_eq_of_le (tsum_eq_zero_iff.mpr fun x ↦ ?_) zero_le
    by_cases hx : x ∈ support (honestCoins choice.shape)
    · split_ifs with h1 h2
      · have h0 := hex x hx h1
        simp only [hP] at h0
        rw [h0, mul_zero]
      · rw [mul_zero]
      · rw [mul_zero]
    · rw [prEvent_eq_zero_of_not_mem_support _ hx, zero_mul]
  obtain ⟨x₁, hx₁, rfl, hR1⟩ := hex
  have hRx : ∀ x ∈ support (honestCoins choice.shape), κ x₁ = κ x →
      P x = P x₁ * if HistPrefix choice x d g then 1 else 0 := by
    intro x hx hw
    refine prEvent_histRun_birth_eq_of_class adversary hi choice state hvalid hl hH hA hx₁ hx
      d g L s hinj hs hR1 fun j hj Lj hLj v' hv' ↦ ?_
    have h := (forall_leafWord_iff_earlierWords _ _ _ _ _ _).mpr hw j hj Lj hLj v' hv'
    unfold earlierWords at h
    rw [ite_eq_left ⟨hj, Lj, hLj, hv'⟩] at h
    exact h
  have hsum : ∀ Q : LaneRandomness K × List SwitchRandomness → Prop,
      ∑' x, Pr{let y ← honestCoins choice.shape}[y = x] *
        (if κ x₁ = κ x then (if Q x then P x else 0) else 0) =
      P x₁ * Pr{let x ← honestCoins choice.shape}[HistPrefix choice x d g ∧
        κ x₁ = κ x ∧ Q x] := by
    intro Q
    rw [prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ support (honestCoins choice.shape)
    · by_cases hw : κ x₁ = κ x
      · rw [hRx x hx hw]
        by_cases hp : HistPrefix choice x d g <;>
          by_cases hq : Q x <;> simp [hp, hq, hw, mul_comm]
      · simp [hw]
    · simp [prEvent_eq_zero_of_not_mem_support _ hx]
  have e2 := hsum fun _ ↦ True
  simp only [↓reduceIte, and_true] at e2
  rw [hsum fun x ↦ BirthBlock (level :: next :: more) choice.words g i v xb x, e2]
  have hcl : ∀ c, (∀ j < i, ∀ Lj : Level, (level :: next :: more)[j]? = some Lj →
      ∀ u' < 2 ^ Lj.logDomain,
        leafWord choice.shape (level :: next :: more) (historyTape g) choice.words c j u' =
          κ x₁ j u') ↔ κ x₁ = κ c :=
    fun c ↦ forall_leafWord_iff_earlierWords _ _ _ _ _ _
  have halg : Pr{let x ← honestCoins choice.shape}[HistPrefix choice x d g ∧
      κ x₁ = κ x ∧ BirthBlock (level :: next :: more) choice.words g i v xb x] ≤
      Pr{let x ← honestCoins choice.shape}[HistPrefix choice x d g ∧ κ x₁ = κ x] *
        ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹ := by
    by_cases hLv : ∃ L', (level :: next :: more)[i]? = some L' ∧ v < 2 ^ L'.logDomain
    swap
    · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun c _ ⟨_, _, L', hL', hv, _⟩ ↦
        hLv ⟨L', hL', hv⟩).trans_le zero_le
    obtain ⟨L', hL', hv⟩ := hLv
    have hq : queryCount g ≤ i := by
      refine queryCount_le_of_histRun adversary i choice state hvalid hl hQ x₁ d g s
        fun h0 ↦ hR1 ?_
      exact le_antisymm ((prEvent_mono _ _ _ fun _ h ↦ h.1).trans h0.le) zero_le
    refine (prEvent_mono _ _ _ fun c ⟨hpre, hw, L'', hL'', _, hb⟩ ↦
      ⟨hpre, (hcl _).mpr hw, by rw [hL', Option.some.injEq] at hL''; subst hL''; exact hb⟩).trans
      ((hBA choice.shape hvalid level next more hl L' hL' choice.words (histClaims choice d)
      (historyTape g) g (κ x₁) v xb hv hq).trans ?_)
    gcongr
    exact prEvent_mono _ _ _ fun c ⟨hpre, hw⟩ ↦ ⟨hpre, (hcl _).mp hw⟩
  calc _ ≤ P x₁ * (Pr{let x ← honestCoins choice.shape}[HistPrefix choice x d g ∧
          κ x₁ = κ x] * ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹) := by gcongr
    _ = _ := by ring

open Classical in
/-- **The history lemma with the birth event at one data and one history**: the honest coins with
the first block `xb`, against all, at most `|K|^-6`. The coins are summed by the class of their
leaves before tree `i`. -/
theorem tsum_histRun_birth_le (adversary : ZeroKnowledgeAdversary)
    {i : ℕ} (hi : 1 ≤ i) (choice : CompletenessChoice) (state : adversary.State)
    (hvalid : choice.Valid) {level next : Level} {more : List Level}
    (hl : Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more)
    (hH : HistoryFactorization) (hQ : QueriesByTree) (hA : OpenedWordsAgree)
    (hBA : BirthAlgebraAllTapes i) (s : Table KeccakState × ZkLog)
    (hinj : EdgesInj s.1.live) (hs : treeCalls s.2 = []) (L : ZkLog) (v : ℕ) (xb : KeccakState)
    (d : HistData choice.shape) (g : List Ev) :
    ∑' c, Pr{let y ← honestCoins choice.shape}[y = c] *
        Pr{let z ← (simulateQ logImpl (histRun adversary i choice state level (next :: more)
          c)).run s}[z.1 = (d, g) ∧ BirthEvent choice.shape i L z.2.2 ∧
          BirthBlock (level :: next :: more) choice.words g i v xb c] ≤
      ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹ * ∑' c, Pr{let y ← honestCoins choice.shape}[y = c] *
        Pr{let z ← (simulateQ logImpl (histRun adversary i choice state level (next :: more)
          c)).run s}[z.1 = (d, g) ∧ BirthEvent choice.shape i L z.2.2] := by
  have hRF : ∀ c, Pr{let z ← (simulateQ logImpl (histRun adversary i choice state level
      (next :: more) c)).run s}[z.1 = (d, g) ∧ BirthEvent choice.shape i L z.2.2 ∧
        BirthBlock (level :: next :: more) choice.words g i v xb c] =
      if BirthBlock (level :: next :: more) choice.words g i v xb c then
        Pr{let z ← (simulateQ logImpl (histRun adversary i choice state level (next :: more)
          c)).run s}[z.1 = (d, g) ∧ BirthEvent choice.shape i L z.2.2] else 0 := by
    intro c
    by_cases hF : BirthBlock (level :: next :: more) choice.words g i v xb c
    · simp only [hF, and_true, ↓reduceIte]
    · simp only [hF, and_false, ↓reduceIte]
      exact prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h ↦ h
  have hdec : ∀ a : LaneRandomness K × List SwitchRandomness → ℝ≥0∞,
      ∑' x, Pr{let y ← honestCoins choice.shape}[y = x] * a x =
        ∑' w : ℕ → ℕ → List K, ∑' x, Pr{let y ← honestCoins choice.shape}[y = x] *
          (if w = earlierWords (level :: next :: more) (historyTape g) choice.words i x
            then a x else 0) := by
    intro a
    rw [tsum_comm]
    refine tsum_congr fun x ↦ ?_
    simp_rw [mul_ite, mul_zero]
    rw [tsum_ite_eq]
  rw [tsum_congr fun c ↦ congrArg _ (hRF c), hdec, hdec, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun w ↦ tsum_birthProb_class_le adversary hi choice state hvalid hl hH
    hQ hA hBA s hinj hs d g L v xb w

/-- **The history lemma with the birth event**: on the honest coins, the cut game with a cut
before all installations of commitment `i` gives the birth event of tree `i` and the first block
`xb` of leaf `v` of the tree with at most `|K|^-6` times the birth event. -/
theorem prEvent_cutTailOn_birth_le
    (adversary : ZeroKnowledgeAdversary) {i : ℕ} (hi : 1 ≤ i) (choice : CompletenessChoice)
    (state : adversary.State)
    (hvalid : choice.Valid) {level next : Level} {more : List Level}
    (hl : Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more)
    (hH : HistoryFactorization) (hQ : QueriesByTree) (hA : OpenedWordsAgree)
    (hBA : BirthAlgebraAllTapes i) (s : Table KeccakState × ZkLog)
    (hinj : EdgesInj s.1.live) (hs : treeCalls s.2 = []) (L : ZkLog) (v : ℕ) (xb : KeccakState) :
    ∑' c, Pr{let y ← honestCoins choice.shape}[y = c] *
        Pr{let z ← (simulateQ logImpl (cutTailOn adversary i none choice state c)).run s}[
          BirthEvent choice.shape i L z.2.2 ∧
          BirthBlock (level :: next :: more) choice.words z.1.2.1 i v xb c] ≤
      ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹ * ∑' c, Pr{let y ← honestCoins choice.shape}[y = c] *
        Pr{let z ← (simulateQ logImpl (cutTailOn adversary i none choice state c)).run s}[
          BirthEvent choice.shape i L z.2.2] := by
  have hfib : ∀ (c : LaneRandomness K × List SwitchRandomness) (F : List Ev → Prop),
      Pr{let z ← (simulateQ logImpl (cutTailOn adversary i none choice state c)).run s}[
        BirthEvent choice.shape i L z.2.2 ∧ F z.1.2.1] = ∑' q : HistData choice.shape × List Ev,
        Pr{let z ← (simulateQ logImpl (histRun adversary i choice state level (next :: more)
          c)).run s}[z.1 = (q.1, q.2) ∧ BirthEvent choice.shape i L z.2.2 ∧ F q.2] := by
    intro c F
    have h := (birthHist_cutTailOn_evalDistEq adversary i choice state hvalid hl c s L).prEvent_eq
      fun p ↦ p.2 ∧ F p.1
    rw [prEvent_map, prEvent_map] at h
    rw [h, prEvent_eq_tsum_fiber _ (·.1)]
    refine tsum_congr fun q ↦ prEvent_congr_of_support _ _ _ fun z _ ↦ ?_
    exact ⟨fun ⟨hq, hB, hF⟩ ↦ ⟨hq, hB, hq ▸ hF⟩, fun ⟨hq, hB, hF⟩ ↦ ⟨hq, hB, hq ▸ hF⟩⟩
  have hfib' : ∀ c : LaneRandomness K × List SwitchRandomness,
      Pr{let z ← (simulateQ logImpl (cutTailOn adversary i none choice state c)).run s}[
        BirthEvent choice.shape i L z.2.2] = ∑' q : HistData choice.shape × List Ev,
        Pr{let z ← (simulateQ logImpl (histRun adversary i choice state level (next :: more)
          c)).run s}[z.1 = (q.1, q.2) ∧ BirthEvent choice.shape i L z.2.2] := by
    intro c
    have h := hfib c fun _ ↦ True
    simp only [and_true] at h
    exact h
  rw [tsum_congr fun c ↦ by rw [hfib c fun g ↦ BirthBlock (level :: next :: more)
    choice.words g i v xb c]]
  conv_rhs => rw [tsum_congr fun c ↦ by rw [hfib' c]]
  calc _ = ∑' q : HistData choice.shape × List Ev,
        ∑' c, Pr{let y ← honestCoins choice.shape}[y = c] *
        Pr{let z ← (simulateQ logImpl (histRun adversary i choice state level (next :: more)
          c)).run s}[z.1 = (q.1, q.2) ∧ BirthEvent choice.shape i L z.2.2 ∧
          BirthBlock (level :: next :: more) choice.words q.2 i v xb c] := by
        simp_rw [← ENNReal.tsum_mul_left]
        exact tsum_comm
    _ ≤ ∑' q : HistData choice.shape × List Ev, ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹ *
        ∑' c, Pr{let y ← honestCoins choice.shape}[y = c] *
        Pr{let z ← (simulateQ logImpl (histRun adversary i choice state level (next :: more)
          c)).run s}[z.1 = (q.1, q.2) ∧ BirthEvent choice.shape i L z.2.2] :=
        tsum_le_tsum fun q ↦ tsum_histRun_birth_le adversary hi choice state hvalid hl hH hQ
          hA hBA s hinj hs L v xb q.1 q.2
    _ = _ := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        simp_rw [← ENNReal.tsum_mul_left]
        exact tsum_comm

/-! ## The birth estimate -/

/-- The birth event is the same in the log without coins. -/
private theorem birthEvent_birthLog (shape : Shape) (i : ℕ) (L log : ZkLog) :
    BirthEvent shape i L (birthLog log) ↔ BirthEvent shape i L log := by
  simp only [BirthEvent, beforeTree, birthLog_birthLog, treeCalls_birthLog]

/-- **A first block of leaf `v` of tree `i`** is in the tree: the log holds its first tree call, and
that call comes before tree `i + 1`. -/
theorem lt_of_firstBlock {shape : Shape} {i v : ℕ} {log : ZkLog} {x : KeccakState}
    (h : firstBlock shape log i v = some x) :
    treeCallIndex shape i 0 0 < (treeCalls log).length ∧
      treeCallIndex shape i 0 0 < treeCallIndex shape (i + 1) 0 0 := by
  unfold firstBlock blockInput treeCallAt at h
  rcases hi : (treeShapes shape)[i]? with _ | ⟨height, count⟩
  · simp [hi] at h
  simp only [hi] at h
  split_ifs at h with hc
  swap
  · simp at h
  obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.mp h
  have hle : treeCallIndex shape i 0 0 ≤ treeCallIndex shape i v 0 := by
    simp only [treeCallIndex, zero_mul, add_zero]
    omega
  exact ⟨lt_of_le_of_lt hle (List.getElem?_eq_some_iff.mp hy).1,
    lt_of_le_of_lt hle (treeCallIndex_lt_succ hi hc.1 hc.2)⟩

/-- **The birth estimate from the bridge statements.** Tree `0` is `birthEstimate_zero`. At a later
tree, the game is cut before the installations of the tree, the first blocks are those of the
words (`FirstBlockOfWords`), a stopped cut holds the tree (`CutHoldsTree`), and the history lemma
with the birth event and `BirthAlgebraAllTapes` bounds the event by the runs where the tree is
born. -/
theorem birthEstimate_of_bridge (adversary : ZeroKnowledgeAdversary)
    (i : ℕ) (hH : HistoryFactorization) (hQ : QueriesByTree)
    (hA : OpenedWordsAgree) (hB : FirstBlockOfWords) (hC : CutHoldsTree)
    (h : BirthAlgebraAllTapes i) :
    BirthEstimate adversary i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact birthEstimate_zero adversary
  intro shape v L xb
  unfold loggedZkRun loggedIdealRun
  rw [prEvent_map, prEvent_map, sizedZkGame, simulateQ_bind, StateT.run_bind,
    prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun p ↦ ?_
  rw [mul_assoc]
  by_cases hp : p ∈ support ((simulateQ logImpl (toZkComp adversary.chooseWords)).run ([], []))
  swap
  · simp [prEvent_eq_zero_of_not_mem_support _ hp]
  gcongr
  obtain ⟨⟨⟨choice, hvalid⟩, state⟩, s⟩ := p
  dsimp only
  by_cases hn : choice.shape = shape
  swap
  · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hE ↦
      hn ((shape_of_mem_support adversary choice state hz).symm.trans hE.1)).trans_le zero_le
  subst hn
  have hs : treeCalls s.2 = [] := treeCalls_of_mem_support hp
  have hinj : EdgesInj s.1.live :=
    edgesInj_of_mem_support_toZkComp _ [] [] (fun e he ↦ by simp [Table.live] at he) _ hp
  obtain ⟨level, next, more, hl⟩ := exists_zkLevels_cons hvalid
  have hleft := CutSim.prEvent_le (cutSim_sizedTailCut adversary i none choice state)
    (E₁ := fun z ↦ z.1.2 = choice.shape ∧ beforeTree choice.shape i z.2.2 = L ∧
      firstBlock choice.shape z.2.2 i v = some xb)
    (E₂ := fun z ↦
      (BirthEvent choice.shape i L z.2.2 ∧ firstBlock choice.shape z.2.2 i v = some xb) ∨
      (z.1.2.2 = true ∧ (treeCalls z.2.2).length < treeCallIndex choice.shape (i + 1) 0 0))
    (fun z₁ z₂ hrel hE ↦ ?_) s
  swap
  · obtain ⟨-, hL, hx⟩ := hE
    obtain ⟨hborn, hlt⟩ := lt_of_firstBlock hx
    rcases hrel with ⟨-, hs'⟩ | ⟨⟨hst, -⟩, ⟨T, hT⟩⟩
    · rw [← hs']
      exact .inl ⟨⟨hL, hborn⟩, hx⟩
    · by_cases hlen : treeCallIndex choice.shape (i + 1) 0 0 ≤ (treeCalls z₂.2.2).length
      · have hb : treeCallIndex choice.shape i 0 0 < (treeCalls z₂.2.2).length := by omega
        refine .inl ⟨⟨?_, hb⟩, ?_⟩
        · rw [← beforeTree_append_of_lt T hb, hT, hL]
        · rw [← firstBlock_eq_of_prefix ⟨T, hT⟩ hlen, hx]
      · exact .inr ⟨hst, by omega⟩
  have hright := CutSim.prEvent_ge (cutSim_sizedTailCut adversary i none choice state)
    (E₁ := fun z ↦ beforeTree choice.shape i z.2.2 = L)
    (E₂ := fun z ↦ BirthEvent choice.shape i L z.2.2) (fun z₁ z₂ hrel hE ↦ ?_) s
  swap
  · rcases hrel with ⟨-, hs'⟩ | ⟨-, ⟨T, hT⟩⟩
    · rw [hs']
      exact hE.1
    · rw [← hT, beforeTree_append_of_lt T hE.2]
      exact hE.1
  have hsize : Pr{let z ← (simulateQ logImpl (sizedTail adversary choice state)).run s}[
      z.1.2 = choice.shape ∧ beforeTree choice.shape i z.2.2 = L] =
      Pr{let z ← (simulateQ logImpl (sizedTail adversary choice state)).run s}[
        beforeTree choice.shape i z.2.2 = L] :=
    prEvent_congr_of_support _ _ _ fun z hz ↦
      ⟨fun h ↦ h.2, fun h ↦ ⟨shape_of_mem_support adversary choice state hz, h⟩⟩
  calc _ ≤ _ := hleft
    _ = _ := prEvent_sizedTailCut_eq_tsum adversary i none choice state s _ fun z ↦ by
          simp only [logView, birthEvent_birthLog, firstBlock_birthLog, treeCalls_birthLog]
    _ ≤ ∑' c, Pr{let y ← honestCoins choice.shape}[y = c] *
          Pr{let z ← (simulateQ logImpl (cutTailOn adversary i none choice state c)).run s}[
            BirthEvent choice.shape i L z.2.2 ∧
            BirthBlock (level :: next :: more) choice.words z.1.2.1 i v xb c] := by
        refine tsum_le_tsum fun c ↦ ?_
        by_cases hc : c ∈ support (honestCoins choice.shape)
        swap
        · rw [prEvent_eq_zero_of_not_mem_support _ hc, zero_mul, zero_mul]
        gcongr
        refine prEvent_mono_of_support _ _ _ fun z hz hE ↦ ?_
        rcases hE with ⟨hBE, hx⟩ | ⟨hst, hlt⟩
        · exact ⟨hBE, hB adversary i none choice state level next more hl c hc s hs hvalid z hz i v
            xb hx⟩
        · exact absurd (hC adversary i none choice state level next more hl c hc s hs hvalid z hz
            hst)
            (not_le.mpr hlt)
    _ ≤ _ := prEvent_cutTailOn_birth_le adversary hi choice state hvalid hl hH hQ hA h s
          hinj hs L v xb
    _ = ((Fintype.card K ^ 6 : ℕ) : ℝ≥0∞)⁻¹ *
          Pr{let z ← (simulateQ logImpl (sizedTailCut adversary i none choice state)).run s}[
            BirthEvent choice.shape i L z.2.2] := by
        rw [prEvent_sizedTailCut_eq_tsum adversary i none choice state s _ fun z ↦
          birthEvent_birthLog _ _ _ _]
    _ ≤ _ := by
        rw [hsize, mul_comm]
        gcongr

end

end LeanPcs.Zk
