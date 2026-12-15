/-
  LeanPcs.Zk.Record.Factor

  The factorization of the logged game for the record estimate: a game and its cut before the
  installation of a leaf.
-/

module

public import LeanPcs.Zk.Record.Bridge

/-!
# The factorization of the record estimate

* `CutSim`: a computation and its cut. The cut makes the same operations until it stops, at a
  result in `H`.
* `CutSim.prEvent_le`, `CutSim.prEvent_ge`: the events of the two logged runs, compared through
  `CutRel`. The log of the cut is the log of the computation, or a prefix of it if the cut
  stopped.
* `zkRunCut`, `zkOpenCut`: the run and the opening with their history and the cut.
* `zkDrivenRun`, `openedAlong`, `cutTailOn` and the statements `HistoryFactorization`,
  `DrivenPublicLaw`, `FirstBlockOfWords`, `QueriesByTree`, `QueryPositions`: the statements of
  the rest of the bridge.
* `GrindWalk`: along each branch of a program, a query after a grind with no challenge between
  them opens no position. A branch can end with a grind and no challenge after it.
* `openedAlong_nil_of_grindWalk`: after such a grind, the run on an empty history installs no
  position.
* `causalWords`: the words of the commitments of a causal run.
* `openWords`: the words of the commitments of the honest opening on a tape.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Prover LeanPcs
  LeanPcs.Prover LeanPcs.RpmVcv OracleComp OracleSpec Common
open scoped ENNReal

@[expose] public section


/-! ## A computation and its cut -/

/-- **A computation and its cut**: the same operations in the same order, until the cut stops
at a result in `H`. Where both end, `R` relates the results. -/
inductive CutSim {α β : Type} (R : α → β → Prop) (H : β → Prop) : ZkComp α → ZkComp β → Prop
  | pure {a : α} {b : β} : R a b → CutSim R H (Pure.pure a) (Pure.pure b)
  | cut (g : ZkComp α) {b : β} : H b → CutSim R H g (Pure.pure b)
  | step (op : EdgeOp KeccakState) {k₁ : op.Answer → ZkComp α} {k₂ : op.Answer → ZkComp β} :
      (∀ a, CutSim R H (k₁ a) (k₂ a)) → CutSim R H (zkAsk op >>= k₁) (zkAsk op >>= k₂)

/-- **The outcomes of a computation and its cut** in one coupling: the same table and log and
related results, or a stopped cut whose log is a prefix. -/
def CutRel {α β : Type} (R : α → β → Prop) (H : β → Prop)
    (z₁ : α × Table KeccakState × ZkLog) (z₂ : β × Table KeccakState × ZkLog) : Prop :=
  (R z₁.1 z₂.1 ∧ z₁.2 = z₂.2) ∨ (H z₂.1 ∧ z₂.2.2 <+: z₁.2.2)

namespace CutSim

variable {α β γ δ : Type}

/-- **Two related binds**: the continuation of the cut keeps a stopped result stopped. -/
theorem bind {R : α → β → Prop} {H : β → Prop} {R' : γ → δ → Prop} {H' : δ → Prop}
    {g₁ : ZkComp α} {g₂ : ZkComp β} (h : CutSim R H g₁ g₂) {f₁ : α → ZkComp γ}
    {f₂ : β → ZkComp δ} (hf : ∀ a b, R a b → CutSim R' H' (f₁ a) (f₂ b))
    (hH : ∀ b, H b → ∃ b', H' b' ∧ f₂ b = Pure.pure b') :
    CutSim R' H' (g₁ >>= f₁) (g₂ >>= f₂) := by
  induction h with
  | pure hr => simpa only [pure_bind] using hf _ _ hr
  | cut g hb =>
    obtain ⟨b', hb', hf₂⟩ := hH _ hb
    rw [pure_bind, hf₂]
    exact .cut _ hb'
  | step op _ ih =>
    rw [bind_assoc, bind_assoc]
    exact .step op ih

/-- **A computation is its own cut** that never stops. -/
theorem refl : ∀ (g : ZkComp α), CutSim (fun a b ↦ a = b) (fun _ ↦ False) g g := by
  intro g
  induction g using OracleComp.inductionOn with
  | pure a => exact .pure rfl
  | query_bind op k ih => exact .step op ih

end CutSim

/-- **An event of a computation bounds by an event of its cut** that its coupled outcomes
imply. -/
theorem CutSim.prEvent_le {α β : Type} {R : α → β → Prop} {H : β → Prop} {g₁ : ZkComp α}
    {g₂ : ZkComp β} (h : CutSim R H g₁ g₂) {E₁ : α × Table KeccakState × ZkLog → Prop}
    {E₂ : β × Table KeccakState × ZkLog → Prop}
    (hE : ∀ z₁ z₂, CutRel R H z₁ z₂ → E₁ z₁ → E₂ z₂) :
    ∀ s, Pr{let z ← (simulateQ logImpl g₁).run s}[E₁ z] ≤
      Pr{let z ← (simulateQ logImpl g₂).run s}[E₂ z] := by
  classical
  induction h with
  | pure hr =>
    intro s
    simp only [simulateQ_pure, StateT.run_pure]
    exact prEvent_pure_mono (hE _ _ (.inl ⟨hr, rfl⟩))
  | @cut g b hb =>
    intro s
    simp only [simulateQ_pure, StateT.run_pure]
    by_cases h₂ : E₂ (b, s)
    · rw [prEvent_eq_one_of_forall_mem_support (Pure.pure (b, s) : ProbComp _) _ fun z hz ↦ by
        rw [support_pure, Set.mem_singleton_iff] at hz
        exact hz ▸ h₂]
      exact prEvent_le_one _
    · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hE₁ ↦
        h₂ (hE z _ (.inr ⟨hb, prefix_of_mem_support g s hz⟩) hE₁)).le.trans zero_le
  | step op _ ih =>
    intro s
    rw [run_zkAsk_bind, run_zkAsk_bind, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
    refine tsum_le_tsum fun z ↦ ?_
    gcongr
    exact ih z.1 _

/-- **An event of the cut bounds by an event of the computation** that its coupled outcomes
imply. -/
theorem CutSim.prEvent_ge {α β : Type} {R : α → β → Prop} {H : β → Prop} {g₁ : ZkComp α}
    {g₂ : ZkComp β} (h : CutSim R H g₁ g₂) {E₁ : α × Table KeccakState × ZkLog → Prop}
    {E₂ : β × Table KeccakState × ZkLog → Prop}
    (hE : ∀ z₁ z₂, CutRel R H z₁ z₂ → E₂ z₂ → E₁ z₁) :
    ∀ s, Pr{let z ← (simulateQ logImpl g₂).run s}[E₂ z] ≤
      Pr{let z ← (simulateQ logImpl g₁).run s}[E₁ z] := by
  classical
  induction h with
  | pure hr =>
    intro s
    simp only [simulateQ_pure, StateT.run_pure]
    exact prEvent_pure_mono (hE _ _ (.inl ⟨hr, rfl⟩))
  | @cut g b hb =>
    intro s
    simp only [simulateQ_pure, StateT.run_pure]
    by_cases h₂ : E₂ (b, s)
    · exact (prEvent_eq_one_of_forall_mem_support _ _ fun z hz ↦
        hE z _ (.inr ⟨hb, prefix_of_mem_support g s hz⟩) h₂).ge.trans' (prEvent_le_one _)
    · rw [prEvent_eq_zero_of_forall_mem_support (Pure.pure (b, s) : ProbComp _) _ fun z hz ↦ by
        rw [support_pure, Set.mem_singleton_iff] at hz
        exact hz ▸ h₂]
      exact zero_le
  | step op _ ih =>
    intro s
    rw [run_zkAsk_bind, run_zkAsk_bind, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
    refine tsum_le_tsum fun z ↦ ?_
    gcongr
    exact ih z.1 _

/-- **A computation then two continuations, one the cut of the other.** -/
theorem CutSim.bind_refl {α β γ : Type} {R : β → γ → Prop} {H : γ → Prop} (g : ZkComp α)
    {f₁ : α → ZkComp β} {f₂ : α → ZkComp γ} (hf : ∀ a, CutSim R H (f₁ a) (f₂ a)) :
    CutSim R H (g >>= f₁) (g >>= f₂) :=
  (CutSim.refl g).bind (fun a _ hab ↦ hab ▸ hf a) fun _ h ↦ h.elim

/-- **The installations of the opened leaves before leaf `v`**, in the order of `zkInstall`,
none for no leaf (`vo = none`). -/
def zkInstallBefore (height : ℕ) (edges : List (List (KeccakState × KeccakState)))
    (positions : List ℕ) (vo : Option ℕ) : ZkComp Unit :=
  ((positions.map (· % 2 ^ height)).eraseDups.takeWhile fun w ↦ vo.any (w ≠ ·)).forM fun w ↦
    (edges.getD w []).reverse.forM fun (x, y) ↦ discard (zkAsk (.install x y))

/-- **`zkRunFrom` with its history and a cut** before the installation of leaf `v` of
commitment `i` (`vo = some v`), or before the installations of commitment `i` (`vo = none`). A
query of commitment `i` that opens leaf `v` installs the leaves before it, in the order of
`zkInstall`, and stops. The run also gives its history, as `causalRun` lists it, and whether it
stopped at the cut. -/
def zkRunCut (i : ℕ) (vo : Option ℕ) (stop : List E → Bool) (fuel : ℕ) {α β : Type} :
    PcsProgram α → Option (Script β) → Sponge → List E →
      List ((Tree × List (List (KeccakState × KeccakState))) × ℕ) →
        ZkComp (Option Bytes × List Ev × Bool)
  | .ret _, _, _, _, _ => pure (some [], [], false)
  | .fail, _, _, _, _ => pure (some [], [], false)
  | .read k, S, sp, samples, cs => do
    let sp' ← absorb zkCall sp (Script.msgOf S) dsObserve
    let r ← zkRunCut i vo stop fuel (k (Script.msgOf S)) (Script.afterSend S) sp' samples cs
    pure (r.1.map ((Script.msgOf S).toBytes ++ ·), Ev.read (Script.msgOf S) :: r.2.1, r.2.2)
  | .sample k, S, sp, samples, cs => do
    let r ← squeeze zkCall sp
    if stop (samples ++ [r.1]) then pure (none, [Ev.sample r.1], false)
    else do
      let t ← zkRunCut i vo stop fuel (k r.1) (Script.afterSample r.1 S) r.2 (samples ++ [r.1])
        cs
      pure (t.1, Ev.sample r.1 :: t.2.1, t.2.2)
  | .grind bits k, S, sp, samples, cs => do
    match ← findNonceM zkCall bits sp fuel with
    | none => pure (none, [], false)
    | some n => do
      let r ← absorbNonce zkCall sp n
      let t ← zkRunCut i vo stop fuel k (Script.afterGrind S) r.2 samples cs
      pure (t.1.map (n.toBytes ++ ·), t.2)
  | .commit ht _ row k, S, sp, samples, cs => do
    let (tree, edges) ← reservedTree ht (Script.wordOf S)
    let sp0 ← absorb zkCall sp (digestHalves tree.root).1 dsObserve
    let sp1 ← absorb zkCall sp0 (digestHalves tree.root).2 dsObserve
    let r ← zkRunCut i vo stop fuel k (Script.afterCommit S) sp1 samples
      (cs ++ [((tree, edges), row)])
    pure (r.1.map (digestBytes tree.root ++ ·), r.2)
  | .query j ps _ k, S, sp, samples, cs => match cs[j]? with
    | none => pure (some [], [], false)
    | some ((tree, edges), row) =>
      if j = i ∧ vo.all (· ∈ ps.map (· % 2 ^ tree.height)) then do
        zkInstallBefore tree.height edges ps vo
        pure (none, [], true)
      else do
        zkInstall tree.height edges ps
        let rows := ps.map fun q ↦ tree.word (q % 2 ^ tree.height)
        let r ← zkRunCut i vo stop fuel (k rows) (Script.afterQuery rows S) sp samples cs
        let rowTree := { tree with word := fun q ↦ (tree.word q).take row }
        pure (r.1.map (· ++ rowTree.openingBytes row ps), Ev.query rows :: r.2.1, r.2.2)

/-- `zkInstall` is the installations before leaf `v`, then the rest, from `v` on. -/
theorem zkInstall_eq_before (height : ℕ) (edges : List (List (KeccakState × KeccakState)))
    (positions : List ℕ) (vo : Option ℕ) :
    zkInstall height edges positions = zkInstallBefore height edges positions vo >>= fun _ ↦
      ((positions.map (· % 2 ^ height)).eraseDups.dropWhile fun w ↦ vo.any (w ≠ ·)).forM fun w ↦
        (edges.getD w []).reverse.forM fun (x, y) ↦ discard (zkAsk (.install x y)) := by
  unfold zkInstall zkInstallBefore
  conv_lhs => rw [← List.takeWhile_append_dropWhile
    (l := (positions.map (· % 2 ^ height)).eraseDups) (p := fun w ↦ vo.any (w ≠ ·))]
  rw [List.forM_eq_forM, List.forM_append]

/-- **`zkRunFrom` and its cut**: the same operations until the cut stops; where both end, the
same proof bytes. -/
theorem cutSim_zkRunCut (i : ℕ) (vo : Option ℕ) (stop : List E → Bool) (fuel : ℕ) {α β : Type} :
    ∀ (P : PcsProgram α) (S : Option (Script β)) (sp : Sponge) (samples : List E)
      (cs : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ)),
      CutSim (fun r t ↦ t.2.2 = false ∧ r = t.1) (fun t ↦ t.2.2 = true)
        (zkRunFrom stop fuel P S sp samples cs) (zkRunCut i vo stop fuel P S sp samples cs)
  | .ret _, _, _, _, _ => .pure ⟨rfl, rfl⟩
  | .fail, _, _, _, _ => .pure ⟨rfl, rfl⟩
  | .read k, S, sp, samples, cs => by
    simp only [zkRunFrom, zkRunCut]
    refine CutSim.bind_refl _ fun sp' ↦ (cutSim_zkRunCut i vo stop fuel _ _ _ _ _).bind
      (fun r t ⟨h1, h2⟩ ↦ .pure ⟨h1, by rw [h2]⟩) fun t ht ↦ ⟨_, by exact ht, rfl⟩
  | .sample k, S, sp, samples, cs => by
    simp only [zkRunFrom, zkRunCut]
    refine CutSim.bind_refl _ fun r ↦ ?_
    split
    · exact .pure ⟨rfl, rfl⟩
    · have h := (cutSim_zkRunCut i vo stop fuel (k r.1) (Script.afterSample r.1 S) r.2
        (samples ++ [r.1]) cs).bind (f₁ := Pure.pure)
        (f₂ := fun t ↦ Pure.pure (t.1, Ev.sample r.1 :: t.2.1, t.2.2))
        (R' := fun r t ↦ t.2.2 = false ∧ r = t.1) (H' := fun t ↦ t.2.2 = true)
        (fun r t ⟨h1, h2⟩ ↦ .pure ⟨h1, h2⟩) fun t ht ↦ ⟨_, by exact ht, rfl⟩
      rwa [bind_pure] at h
  | .grind bits k, S, sp, samples, cs => by
    simp only [zkRunFrom, zkRunCut]
    refine CutSim.bind_refl _ fun o ↦ ?_
    rcases o with _ | n
    · exact .pure ⟨rfl, rfl⟩
    · exact CutSim.bind_refl _ fun r ↦ (cutSim_zkRunCut i vo stop fuel _ _ _ _ _).bind
        (fun r t ⟨h1, h2⟩ ↦ .pure ⟨h1, by rw [h2]⟩) fun t ht ↦ ⟨_, by exact ht, rfl⟩
  | .commit ht _ row k, S, sp, samples, cs => by
    simp only [zkRunFrom, zkRunCut]
    exact CutSim.bind_refl _ fun p ↦ CutSim.bind_refl _ fun sp0 ↦ CutSim.bind_refl _ fun sp1 ↦
      (cutSim_zkRunCut i vo stop fuel _ _ _ _ _).bind
        (fun r t ⟨h1, h2⟩ ↦ .pure ⟨h1, by rw [h2]⟩) fun t ht ↦ ⟨_, by exact ht, rfl⟩
  | .query j ps _ k, S, sp, samples, cs => by
    rcases hj : cs[j]? with _ | ⟨⟨tree, edges⟩, row⟩
    · simp only [zkRunFrom, zkRunCut, hj]
      exact .pure ⟨rfl, rfl⟩
    · by_cases hc : j = i ∧ vo.all (· ∈ ps.map (· % 2 ^ tree.height))
      · simp only [zkRunFrom, zkRunCut, hj]
        rw [ite_eq_left hc, zkInstall_eq_before _ _ _ vo, bind_assoc]
        exact CutSim.bind_refl _ fun _ ↦ .cut _ rfl
      · simp only [zkRunFrom, zkRunCut, hj]
        rw [ite_eq_right hc]
        exact CutSim.bind_refl _ fun _ ↦ (cutSim_zkRunCut i vo stop fuel _ _ _ _ _).bind
          (fun r t ⟨h1, h2⟩ ↦ .pure ⟨h1, by rw [h2]⟩) fun t ht ↦ ⟨_, by exact ht, rfl⟩

/-- **`zkOpen` with its history and the cut of `zkRunCut`.** The replay runs only if the run did
not stop at the cut. -/
def zkOpenCut (i : ℕ) (vo : Option ℕ) {shape : Shape} (s : Committed shape)
    (edges : List (List (KeccakState × KeccakState))) (point : Vector E shape.n)
    (coins : List SwitchRandomness) (fuel : ℕ) : ZkComp (Option Proof × List Ev × Bool) :=
  if shape.Valid then
    match Model.zkLevels shape.n shape.logInvRate with
    | [] => pure (none, [], false)
    | levels@(first :: _) => do
      let claim := s.claimAt point
      let (z0, z1) ← oodPointsWith zkCall shape s.commitment.root
      let seed ← claimSeedWith zkCall shape s.commitment claim
      let verifier := Model.verifyWhir shape s.commitment claim (z0, z1)
      let claims := [(point.toList, claim.value), (z0, s.commitment.oodValues.1),
        (z1, s.commitment.oodValues.2)]
      let prover := Model.Prover.proveWhir levels
        (Model.Prover.levelLanes first s.words.toArray s.randomness) claims coins
      let t ← zkRunCut i vo (badBetas levels) fuel verifier (some prover) ⟨seed, [], none⟩ []
        [((s.tree, edges), shape.lanes)]
      if t.2.2 then pure (none, t.2.1, true)
      else match t.1 with
        | none => pure (none, t.2.1, false)
        | some proof => do
          let roots := [(s.commitment.root, first.logDomain, shape.lanes, shape.lanes)]
          match ← LeanPcs.run zkCall verifier ⟨⟨seed, [], none⟩, proof, roots, {}⟩ with
          | some (betas, _) =>
            pure (if betas.all (·.any (· ≠ 0)) then some proof else none, t.2.1, false)
          | none => pure (none, t.2.1, false)
  else pure (none, [], false)

/-- **`zkOpen` and its cut**: the same operations until the cut stops; where both end, the same
proof. -/
theorem cutSim_zkOpenCut (i : ℕ) (vo : Option ℕ) {shape : Shape}
    (s : Committed shape) (edges : List (List (KeccakState × KeccakState)))
    (point : Vector E shape.n) (coins : List SwitchRandomness) (fuel : ℕ) :
    CutSim (fun p t ↦ t.2.2 = false ∧ p = t.1) (fun t ↦ t.2.2 = true)
      (zkOpen s edges point coins fuel)
      (zkOpenCut i vo s edges point coins fuel) := by
  unfold zkOpen zkOpenCut
  split_ifs with hvalid
  · rcases hl : Model.zkLevels shape.n shape.logInvRate with _ | ⟨level, rest⟩
    · exact .pure ⟨rfl, rfl⟩
    · refine CutSim.bind_refl _ fun q ↦ ?_
      obtain ⟨z0, z1⟩ := q
      refine CutSim.bind_refl _ fun seed ↦ ?_
      refine (cutSim_zkRunCut i vo _ fuel _ _ _ _ _).bind (fun r t ⟨h1, h2⟩ ↦ ?_) fun t ht ↦
        ⟨(none, t.2.1, true), rfl, by simp only [ht, ↓reduceIte]⟩
      simp only [h1, Bool.false_eq_true, ↓reduceIte, ← h2]
      rcases r with _ | proof
      · exact .pure ⟨rfl, rfl⟩
      · refine CutSim.bind_refl _ fun o ↦ ?_
        rcases o with _ | ⟨betas, _⟩
        · exact .pure ⟨rfl, rfl⟩
        · exact .pure ⟨rfl, rfl⟩
  · exact .pure ⟨rfl, rfl⟩

/-! ## The bridge statements -/

/-- **The run driven by the history `H`**, for the ideal game: `zkRunCut` with the scalars and
the rows read from `H`, the word `W m` at the commitment of index `m`, and a stop at the first
challenge that is not the next challenge of `H`. It reads no program of the prover. -/
def zkDrivenRun (i : ℕ) (vo : Option ℕ) (stop : List E → Bool) (fuel : ℕ) (W : ℕ → Word)
    {α : Type} : PcsProgram α → List Ev → Sponge → List E →
      List ((Tree × List (List (KeccakState × KeccakState))) × ℕ) →
        ZkComp (Option Bytes × List Ev × Bool)
  | .ret _, _, _, _, _ => pure (some [], [], false)
  | .fail, _, _, _, _ => pure (some [], [], false)
  | .read k, H, sp, samples, cs => do
    let sp' ← absorb zkCall sp (readOf H) dsObserve
    let r ← zkDrivenRun i vo stop fuel W (k (readOf H)) H.tail sp' samples cs
    pure (r.1.map ((readOf H).toBytes ++ ·), Ev.read (readOf H) :: r.2.1, r.2.2)
  | .sample k, H, sp, samples, cs => do
    let r ← squeeze zkCall sp
    if stop (samples ++ [r.1]) then pure (none, [Ev.sample r.1], false)
    else match H with
      | Ev.sample c :: H' =>
        if c = r.1 then do
          let t ← zkDrivenRun i vo stop fuel W (k r.1) H' r.2 (samples ++ [r.1]) cs
          pure (t.1, Ev.sample r.1 :: t.2.1, t.2.2)
        else pure (none, [Ev.sample r.1], false)
      | _ => pure (none, [Ev.sample r.1], false)
  | .grind bits k, H, sp, samples, cs => do
    match ← findNonceM zkCall bits sp fuel with
    | none => pure (none, [], false)
    | some n => do
      let r ← absorbNonce zkCall sp n
      let t ← zkDrivenRun i vo stop fuel W k H r.2 samples cs
      pure (t.1.map (n.toBytes ++ ·), t.2)
  | .commit ht _ row k, H, sp, samples, cs => do
    let (tree, edges) ← reservedTree ht (W cs.length)
    let sp0 ← absorb zkCall sp (digestHalves tree.root).1 dsObserve
    let sp1 ← absorb zkCall sp0 (digestHalves tree.root).2 dsObserve
    let r ← zkDrivenRun i vo stop fuel W k H sp1 samples (cs ++ [((tree, edges), row)])
    pure (r.1.map (digestBytes tree.root ++ ·), r.2)
  | .query j ps _ k, H, sp, samples, cs => match cs[j]? with
    | none => pure (some [], [], false)
    | some ((tree, edges), row) =>
      if j = i ∧ vo.all (· ∈ ps.map (· % 2 ^ tree.height)) then do
        zkInstallBefore tree.height edges ps vo
        pure (none, [], true)
      else do
        zkInstall tree.height edges ps
        let r ← zkDrivenRun i vo stop fuel W (k (rowsOf H)) H.tail sp samples cs
        let rowTree := { tree with word := fun q ↦ (tree.word q).take row }
        pure (r.1.map (· ++ rowTree.openingBytes row ps), Ev.query (rowsOf H) :: r.2.1, r.2.2)

/-- **The installed positions along the history `H`**: for each query of the program on `H`,
with `hs` the heights of the commitments, the index of its commitment and the positions it
installs, reduced to the tree, up to the cut. -/
def openedAlong (stop : List E → Bool) (i : ℕ) (vo : Option ℕ) {α : Type} :
    PcsProgram α → List Ev → List E → List ℕ → List (ℕ × List ℕ)
  | .ret _, _, _, _ => []
  | .fail, _, _, _ => []
  | .read k, H, samples, hs => openedAlong stop i vo (k (readOf H)) H.tail samples hs
  | .sample k, H, samples, hs => match H with
    | Ev.sample c :: H' =>
      if stop (samples ++ [c]) then [] else openedAlong stop i vo (k c) H' (samples ++ [c]) hs
    | _ => []
  | .grind _ k, H, samples, hs => openedAlong stop i vo k H samples hs
  | .commit ht _ _ k, H, samples, hs => openedAlong stop i vo k H samples (hs ++ [ht])
  | .query j ps _ k, H, samples, hs => match hs[j]? with
    | none => []
    | some h =>
      if j = i ∧ vo.all (· ∈ ps.map (· % 2 ^ h)) then
        [(j, (ps.map (· % 2 ^ h)).eraseDups.takeWhile fun w ↦ vo.any (w ≠ ·))]
      else (j, ps.map (· % 2 ^ h)) :: openedAlong stop i vo (k (rowsOf H)) H.tail samples hs

/-- **The cut game after the choice of the words, on the coins `c` as values**: `sizedTail`
with `zkOpenCut`; a stopped cut skips `distinguish` and gives the bit `false`, the history and the
flag. -/
def cutTailOn (adversary : ZeroKnowledgeAdversary) (i : ℕ) (vo : Option ℕ)
    (choice : CompletenessChoice) (state : adversary.State)
    (c : LaneRandomness K × List SwitchRandomness) :
    ZkComp ((Bool × Shape) × List Ev × Bool) := do
  let commit ← zkCommit choice.shape choice.words c.1
  let (point, state) ←
    toZkComp (adversary.choosePoint choice state (commit.map (·.1.commitment)))
  let t ← match commit with
    | none => pure (none, [], false)
    | some (committed, edges) => zkOpenCut i vo committed edges point c.2 (2 ^ 25)
  if t.2.2 then pure ((false, choice.shape), t.2.1, true)
  else do
    let bit ← toZkComp (adversary.distinguish state t.1)
    pure ((bit, choice.shape), t.2.1, false)

open Classical in
/-- **The factorization of the cut run by its history**, twin of `prEvent_labelRunHist_eq`: for a
prover's program that meets the verifier's program on the tape of the history of `z`, trees that
hold the words of `csE`, and words `W` that are those of the commitments of the causal run, the
probability of `z` is its probability in the run driven by its history times the indicator that its
history is a prefix of the causal run. -/
def HistoryFactorization : Prop :=
  ∀ (i : ℕ) (vo : Option ℕ) (stop : List E → Bool) (fuel : ℕ) {α β : Type}
    (P : PcsProgram α) (S : Script β) (csE : Whir.Complete.Commits) (sp : Sponge)
    (samples : List E)
    (cs : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ)) (h : List Ev)
    (W : ℕ → Word) (s : Table KeccakState × ZkLog)
    (z : (Option Bytes × List Ev × Bool) × Table KeccakState × ZkLog),
    Meets (onTape (historyTape (h ++ z.1.2.1))) S P csE h →
    List.Forall₂ (fun e c ↦ e.1.1.height = c.1 ∧ e.1.1.word = c.2.2) cs csE →
    (∀ m g' Wd, (causalCommits (onTape (historyTape (h ++ z.1.2.1))) S P csE h)[m]? =
      some (g', Wd) → W (csE.length + m) = Wd) →
    let real := (simulateQ logImpl (zkRunCut i vo stop fuel P (some S) sp samples cs)).run s
    let driven := (simulateQ logImpl (zkDrivenRun i vo stop fuel W P z.1.2.1 sp samples cs)).run s
    Pr{let y ← real}[y = z] = Pr{let y ← driven}[y = z] *
        if h ++ z.1.2.1 <+: (causalRun (onTape (historyTape (h ++ z.1.2.1))) S P csE h).1 then 1
        else 0

/-- **The public law of the driven run reads the words only at the installed positions**: two word
families of one length that agree at each position that the run on `H` installs, on trees related
by `TreeRel` with equal rows, tables related by `TabRel` and logs with one public record, give one
law of the history, the flag and the public record. -/
def DrivenPublicLaw : Prop :=
  ∀ (i : ℕ) (vo : Option ℕ) (stop : List E → Bool) (fuel : ℕ) {α : Type}
    (P : PcsProgram α) (H : List Ev) (sp : Sponge) (samples : List E)
    (cs₁ cs₂ : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ)) (W₁ W₂ : ℕ → Word)
    (I : List (KeccakState × KeccakState)) (t₁ t₂ : Table KeccakState) (L₁ L₂ : ZkLog),
    (∀ m v, (W₁ m v).length = (W₂ m v).length) → cs₁.length = cs₂.length →
    (∀ m c₁ c₂, cs₁[m]? = some c₁ → cs₂[m]? = some c₂ →
      c₁.2 = c₂.2 ∧ TreeRel c₁.1.1.height (W₁ m) (W₂ m) I c₁.1 c₂.1) →
    (∀ p ∈ openedAlong stop i vo P H samples (cs₁.map (·.1.1.height)), ∀ q ∈ p.2,
      W₁ p.1 q = W₂ p.1 q) →
    TabRel I t₁ t₂ → publicRecord L₁ = publicRecord L₂ →
    (fun z ↦ (z.1.2, publicRecord z.2.2)) <$>
        (simulateQ logImpl (zkDrivenRun i vo stop fuel W₁ P H sp samples cs₁)).run (t₁, L₁) =ᵈ
      (fun z ↦ (z.1.2, publicRecord z.2.2)) <$>
        (simulateQ logImpl (zkDrivenRun i vo stop fuel W₂ P H sp samples cs₂)).run (t₂, L₂)

/-- **The first block of a leaf is that of its word**: on the support of the cut game
on honest coins as values, from a log with no tree call, a first block of leaf `v` of tree `j`
is in a tree of the levels, below its size, and is `firstFeed` of the bytes of `leafWord` on the
tape of the history. -/
def FirstBlockOfWords : Prop :=
  ∀ (adversary : ZeroKnowledgeAdversary) (i : ℕ) (vo : Option ℕ)
    (choice : CompletenessChoice) (state : adversary.State) (level next : Level)
    (more : List Level),
    Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more →
    ∀ c ∈ support (honestCoins choice.shape), ∀ s : Table KeccakState × ZkLog,
    treeCalls s.2 = [] →
    choice.shape.Valid →
    ∀ z ∈ support ((simulateQ logImpl (cutTailOn adversary i vo choice state c)).run s),
    ∀ (j v : ℕ) (x : KeccakState), firstBlock choice.shape z.2.2 j v = some x →
      ∃ L, (level :: next :: more)[j]? = some L ∧ v < 2 ^ L.logDomain ∧
        firstFeed ((leafWord choice.shape (level :: next :: more) (historyTape z.1.2.1)
          choice.words c j v).flatMap K.toBytes) = x

/-- **The queries come tree by tree**: a run of the honest opening cut at commitment `i` that
stopped at the cut, or a run with a cut before all installations, holds at most `i` query events
in its history. -/
def QueriesByTree : Prop :=
  ∀ (shape : Shape), shape.Valid → ∀ (level next : Level) (more : List Level),
    Model.zkLevels shape.n shape.logInvRate = level :: next :: more →
    ∀ (words : Vector K (2 ^ shape.n)) (claims : List (List E × E)),
    ∀ c : LaneRandomness K × List SwitchRandomness,
    ∀ (i : ℕ) (vo : Option ℕ) (fuel : ℕ) (sp : Sponge) (tree : Tree)
      (edges : List (List (KeccakState × KeccakState))) (s : Table KeccakState × ZkLog),
    ∀ z ∈ support ((simulateQ logImpl (zkRunCut i vo (badBetas (level :: next :: more)) fuel
        (Model.whirLevels 0 (level :: next :: more) (Model.inputClaim level claims))
        (some (Model.Prover.proveWhir (level :: next :: more)
          (Model.Prover.levelLanes level words.toArray c.1) claims c.2)) sp []
        [((tree, edges), shape.lanes)])).run s),
      (z.1.2.2 = true ∨ vo = none) → queryCount z.1.2.1 ≤ i

/-- **The positions of the query of tree `i`**: a run of the honest opening with a cut before leaf
`v` that did not stop at the cut holds at most `i` query events, or the positions of depth `i` on
the tape of its history do not hold `v`. -/
def QueryPositions : Prop :=
  ∀ (shape : Shape), shape.Valid → ∀ (level next : Level) (more : List Level),
    Model.zkLevels shape.n shape.logInvRate = level :: next :: more →
    ∀ (words : Vector K (2 ^ shape.n)) (claims : List (List E × E)),
    ∀ c : LaneRandomness K × List SwitchRandomness,
    ∀ (i v : ℕ) (fuel : ℕ) (sp : Sponge) (tree : Tree)
      (edges : List (List (KeccakState × KeccakState))), tree.height = level.logDomain →
    ∀ (s : Table KeccakState × ZkLog),
    ∀ z ∈ support ((simulateQ logImpl (zkRunCut i (some v) (badBetas (level :: next :: more)) fuel
        (Model.whirLevels 0 (level :: next :: more) (Model.inputClaim level claims))
        (some (Model.Prover.proveWhir (level :: next :: more)
          (Model.Prover.levelLanes level words.toArray c.1) claims c.2)) sp []
        [((tree, edges), shape.lanes)])).run s),
      z.1.2.2 = false → queryCount z.1.2.1 ≤ i ∨
        v ∉ positionsOf (tailAt (historyTape z.1.2.1) (level :: next :: more) 0).1
          (tailAt (historyTape z.1.2.1) (level :: next :: more) 0).2 i

/-- **A stopped cut holds the tree calls of trees `0` to `i`**: on the support of the cut game on
honest coins as values, from a log with no tree call, a run that stopped at the cut of commitment
`i` has made every tree call of trees `0` to `i`. -/
def CutHoldsTree : Prop :=
  ∀ (adversary : ZeroKnowledgeAdversary) (i : ℕ) (vo : Option ℕ)
    (choice : CompletenessChoice) (state : adversary.State) (level next : Level)
    (more : List Level),
    Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more →
    ∀ c ∈ support (honestCoins choice.shape), ∀ s : Table KeccakState × ZkLog,
    treeCalls s.2 = [] →
    choice.shape.Valid →
    ∀ z ∈ support ((simulateQ logImpl (cutTailOn adversary i vo choice state c)).run s),
      z.1.2.2 = true → treeCallIndex choice.shape (i + 1) 0 0 ≤ (treeCalls z.2.2).length

/-- **The words of the commitments of the honest opening** on the coins `y` and the tape `τ`:
word `0` is the leaf of level `0`, word `m + 1` that of commitment `m` of the causal run, zero rows
of the width of its level if the causal run does not reach it. -/
def openWords (shape : Shape) (level : Level) (rest : List Level)
    (words : Vector K (2 ^ shape.n)) (claims : List (List E × E)) (τ : ℕ → E)
    (y : LaneRandomness K × List SwitchRandomness) : ℕ → Word := fun m ↦
  if m = 0 then level0Word shape level words y.1 else
    (((causalCommits (onTape τ) (Model.Prover.proveWhir (level :: rest)
      (Model.Prover.levelLanes level words.toArray y.1) claims y.2)
      (Model.whirLevels 0 (level :: rest) (Model.inputClaim level claims))
      [level0Commit shape level (Model.Prover.levelLanes level words.toArray y.1)]
      [])[m - 1]?).map Prod.snd).getD fun _ ↦
        List.replicate (((levelShapes rest).map Prod.snd).getD (m - 1) 0) 0

/-- **The tape along an extension of a history** of the machine of its tape is that tape. -/
theorem tapeAlong_historyTape_of_prefix {g P : List Ev} (h : g <+: P) :
    tapeAlong (onTape (historyTape g)) P = historyTape g := by
  obtain ⟨t, rfl⟩ := h
  funext q
  rw [tapeAlong, onTape, sampleCount_beforeSample, sampleCount_append]
  rcases le_total q (sampleCount g + sampleCount t) with hq | hq
  · rw [min_eq_left hq]
  · rw [min_eq_right hq, historyTape, historyTape, List.getD_eq_default _ _
      (by rw [length_sampleValues]; omega), List.getD_eq_default _ _
      (by rw [length_sampleValues]; omega)]

/-- **Two honest openings agree at the installed positions** (the history lemma): a history `g`
of a run of the honest opening with a cut before all installations of commitment `i`, which is a
prefix of the causal runs of two honest coins, opens the same rows of the two word families at
each position that the run on `g` installs. Word `0` is the leaf of level `0`, word `m + 1` the
word of commitment `m` of the causal run, or zero rows of the width of the level if the causal run
does not reach it. -/
def OpenedWordsAgree : Prop :=
  ∀ (shape : Shape) (level next : Level) (more : List Level),
    Model.zkLevels shape.n shape.logInvRate = level :: next :: more →
    ∀ (words : Vector K (2 ^ shape.n)) (claims : List (List E × E)),
    ∀ (x₁ x₂ : LaneRandomness K × List SwitchRandomness),
    ∀ (i fuel : ℕ) (sp : Sponge) (tree : Tree) (edges : List (List (KeccakState × KeccakState)))
      (s : Table KeccakState × ZkLog), tree.height = level.logDomain →
    ∀ z ∈ support ((simulateQ logImpl (zkRunCut i none (badBetas (level :: next :: more)) fuel
        (Model.whirLevels 0 (level :: next :: more) (Model.inputClaim level claims))
        (some (Model.Prover.proveWhir (level :: next :: more)
          (Model.Prover.levelLanes level words.toArray x₁.1) claims x₁.2)) sp []
        [((tree, edges), shape.lanes)])).run s),
    (∀ y ∈ [x₁, x₂], z.1.2.1 <+:
      (openRun (onTape (historyTape z.1.2.1)) shape claims words y.1 y.2).1) →
    ∀ p ∈ openedAlong (badBetas (level :: next :: more)) i none
        (Model.whirLevels 0 (level :: next :: more) (Model.inputClaim level claims))
        z.1.2.1 [] [level.logDomain], ∀ q ∈ p.2,
      openWords shape level (next :: more) words claims (historyTape z.1.2.1) x₁ p.1 q =
        openWords shape level (next :: more) words claims (historyTape z.1.2.1) x₂ p.1 q

/-- **Two driven runs give one result** (the record estimate): `DrivenPublicLaw`'s hypotheses give
two driven runs that make the same operations and give one result, the proof bytes with the
history and the flag. The bytes read the words only at the installed positions, the roots, the
nonces and the scalars of `H`. -/
def DrivenProofSim : Prop :=
  ∀ (i : ℕ) (vo : Option ℕ) (stop : List E → Bool) (fuel : ℕ) {α : Type}
    (P : PcsProgram α) (H : List Ev) (sp : Sponge) (samples : List E)
    (cs₁ cs₂ : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ)) (W₁ W₂ : ℕ → Word)
    (I : List (KeccakState × KeccakState)),
    (∀ m v, (W₁ m v).length = (W₂ m v).length) → cs₁.length = cs₂.length →
    (∀ m c₁ c₂, cs₁[m]? = some c₁ → cs₂[m]? = some c₂ →
      c₁.2 = c₂.2 ∧ TreeRel c₁.1.1.height (W₁ m) (W₂ m) I c₁.1 c₂.1) →
    (∀ p ∈ openedAlong stop i vo P H samples (cs₁.map (·.1.1.height)), ∀ q ∈ p.2,
      W₁ p.1 q = W₂ p.1 q) →
    PubSim (fun _ a b ↦ a = b) I (zkDrivenRun i vo stop fuel W₁ P H sp samples cs₁)
      (zkDrivenRun i vo stop fuel W₂ P H sp samples cs₂)

/-- **The next entry after a stopped cut is an installation of leaf `v`** (the record estimate):
from a log with no tree call, an outcome of the game after the choice of the words (`sizedTail`)
whose log extends the log of a stopped outcome of its cut before leaf `v` of
tree `i` (`sizedTailCut`) has, right after that log, the installation of an edge `(x, y)` that is
the tree call of index `b` of leaf `v` of tree `i` in that log, for some `b`. The game installs
the edges of the leaf in the order of their hash calls from block zero, and the edges of the tree
of commitment `i` are its tree calls in the log. -/
def CutNextInstall : Prop :=
  ∀ (adversary : ZeroKnowledgeAdversary) (i v : ℕ) (choice : CompletenessChoice)
    (state : adversary.State) (level next : Level) (more : List Level),
    Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more →
    choice.shape.Valid →
    ∀ s : Table KeccakState × ZkLog, treeCalls s.2 = [] →
    ∀ z₁ ∈ support ((simulateQ logImpl (sizedTail adversary choice state)).run s),
    ∀ z₂ ∈ support ((simulateQ logImpl (do
        let r ← toZkComp (Model.Prover.sampleCommitRandomness choice.shape).toComp
        let commit ← zkCommit choice.shape choice.words r
        let (point, state) ←
          toZkComp (adversary.choosePoint choice state (commit.map (·.1.commitment)))
        let t ← match commit with
          | none => pure (none, [], false)
          | some (committed, edges) => do
            let coins ← toZkComp (Model.Prover.sampleProveRandomness choice.shape).toComp
            zkOpenCut i (some v) committed edges point coins (2 ^ 25)
        if t.2.2 then pure ((false, choice.shape), t.2.1, true)
        else do
          let bit ← toZkComp (adversary.distinguish state t.1)
          pure ((bit, choice.shape), t.2.1, false) :
          ZkComp ((Bool × Shape) × List Ev × Bool))).run s),
    z₂.1.2.2 = true → z₂.2.2 <+: z₁.2.2 →
    ∃ (x y : KeccakState) (u : Bool) (rest : ZkLog) (b : ℕ),
      z₁.2.2 = z₂.2.2 ++ ⟨.install x y, u⟩ :: rest ∧
        treeCallAt choice.shape (treeCalls z₂.2.2) i v b = some (x, y)

/-- **Two honest openings agree at the installed positions, up to the cut before leaf `v`** (the
record estimate): `OpenedWordsAgree` for the cut before leaf `v` of commitment `i`. The words of
the two coins agree at each position that the run on the history `g` installs, except at the
installations of the cut when the run stopped there. Those are positions of the query of tree `i`
on the tape of `g`, other than `v`, and there the word of each coin is its `leafWord`. -/
def OpenedWordsAgreeCut : Prop :=
  ∀ (shape : Shape), shape.Valid → ∀ (level next : Level) (more : List Level),
    Model.zkLevels shape.n shape.logInvRate = level :: next :: more →
    ∀ (words : Vector K (2 ^ shape.n)) (claims : List (List E × E)),
    ∀ x₁ ∈ support (honestCoins shape), ∀ x₂ ∈ support (honestCoins shape),
    ∀ (i v fuel : ℕ) (sp : Sponge) (tree : Tree)
      (edges : List (List (KeccakState × KeccakState))) (s : Table KeccakState × ZkLog),
    tree.height = level.logDomain →
    ∀ z ∈ support ((simulateQ logImpl (zkRunCut i (some v) (badBetas (level :: next :: more)) fuel
        (Model.whirLevels 0 (level :: next :: more) (Model.inputClaim level claims))
        (some (Model.Prover.proveWhir (level :: next :: more)
          (Model.Prover.levelLanes level words.toArray x₁.1) claims x₁.2)) sp []
        [((tree, edges), shape.lanes)])).run s),
    (∀ y ∈ [x₁, x₂], z.1.2.1 <+:
      (openRun (onTape (historyTape z.1.2.1)) shape claims words y.1 y.2).1) →
    ∀ p ∈ openedAlong (badBetas (level :: next :: more)) i (some v)
        (Model.whirLevels 0 (level :: next :: more) (Model.inputClaim level claims))
        z.1.2.1 [] [level.logDomain], ∀ q ∈ p.2,
      ((z.1.2.2 = true → p.1 ≠ i) →
        openWords shape level (next :: more) words claims (historyTape z.1.2.1) x₁ p.1 q =
          openWords shape level (next :: more) words claims (historyTape z.1.2.1) x₂ p.1 q) ∧
      (z.1.2.2 = true → p.1 = i → q ≠ v ∧
        q ∈ positionsOf (tailAt (historyTape z.1.2.1) (level :: next :: more) 0).1
          (tailAt (historyTape z.1.2.1) (level :: next :: more) 0).2 i ∧
        ∀ y ∈ [x₁, x₂],
          openWords shape level (next :: more) words claims (historyTape z.1.2.1) y i q =
            leafWord shape (level :: next :: more) (historyTape z.1.2.1) words y i q)

/-! ## The grinds of a program -/

/-- **The walk of the grinds of a stock program**: `b` says that a grind came with no challenge
after it, and a query there opens no position. The result satisfies `post` with the flag. -/
def StockGrindWalk {α : Type} (post : α → Bool → Prop) : Bool → VerifierProgram α → Prop
  | b, .ret a => post a b
  | _, .fail => True
  | b, .read f => ∀ x, StockGrindWalk post b (f x)
  | _, .sample f => ∀ c, StockGrindWalk post false (f c)
  | _, .grind _ f => StockGrindWalk post true f
  | b, .commit _ _ _ f => StockGrindWalk post b f
  | b, .query _ ps f => (b = true → ps = []) ∧ ∀ rows, StockGrindWalk post b (f rows)

/-- **The walk of the grinds of a program**: `StockGrindWalk` on `PcsProgram`. -/
def GrindWalk {α : Type} (post : α → Bool → Prop) : Bool → PcsProgram α → Prop
  | b, .ret a => post a b
  | _, .fail => True
  | b, .read f => ∀ x, GrindWalk post b (f x)
  | _, .sample f => ∀ c, GrindWalk post false (f c)
  | _, .grind _ f => GrindWalk post true f
  | b, .commit _ _ _ f => GrindWalk post b f
  | b, .query _ ps _ f => (b = true → ps = []) ∧ ∀ rows, GrindWalk post b (f rows)

section Walk

variable {α β : Type}

private theorem stockGrindWalk_bind {post : β → Bool → Prop} {F : α → VerifierProgram β} :
    ∀ {P : VerifierProgram α} {b : Bool},
    StockGrindWalk (fun a b ↦ StockGrindWalk post b (F a)) b P → StockGrindWalk post b (P >>= F)
  | .ret _, _, h => h
  | .fail, _, _ => trivial
  | .read f, _, h => fun x ↦ stockGrindWalk_bind (P := f x) (h x)
  | .sample f, _, h => fun c ↦ stockGrindWalk_bind (P := f c) (h c)
  | .grind _ f, _, h => stockGrindWalk_bind (P := f) h
  | .commit _ _ _ f, _, h => stockGrindWalk_bind (P := f) h
  | .query _ _ f, _, h => ⟨h.1, fun rows ↦ stockGrindWalk_bind (P := f rows) (h.2 rows)⟩

private theorem grindWalk_bind {post : β → Bool → Prop} {F : α → PcsProgram β} :
    ∀ {P : PcsProgram α} {b : Bool},
    GrindWalk (fun a b ↦ GrindWalk post b (F a)) b P → GrindWalk post b (P >>= F)
  | .ret _, _, h => h
  | .fail, _, _ => trivial
  | .read f, _, h => fun x ↦ grindWalk_bind (P := f x) (h x)
  | .sample f, _, h => fun c ↦ grindWalk_bind (P := f c) (h c)
  | .grind _ f, _, h => grindWalk_bind (P := f) h
  | .commit _ _ _ f, _, h => grindWalk_bind (P := f) h
  | .query _ _ _ f, _, h => ⟨h.1, fun rows ↦ grindWalk_bind (P := f rows) (h.2 rows)⟩

/-- A stock program walks as its lift. -/
private theorem grindWalk_lift {post : α → Bool → Prop} :
    ∀ {V : VerifierProgram α} {b : Bool}, StockGrindWalk post b V →
      GrindWalk post b (PcsProgram.lift V)
  | .ret _, _, h => h
  | .fail, _, _ => trivial
  | .read _, _, h => fun x ↦ grindWalk_lift (h x)
  | .sample _, _, h => fun c ↦ grindWalk_lift (h c)
  | .grind _ f, _, h => grindWalk_lift (V := f) h
  | .commit _ _ _ f, _, h => grindWalk_lift (V := f) h
  | .query _ _ f, _, h => ⟨h.1, fun rows ↦ grindWalk_lift (V := f rows) (h.2 rows)⟩

private theorem grindWalk_readScalar {post : E → Bool → Prop} {b : Bool} (h : ∀ x, post x b) :
    StockGrindWalk post b VerifierProgram.readScalar := h

private theorem grindWalk_sampleChallenge {post : E → Bool → Prop} {b : Bool}
    (h : ∀ x, post x false) : StockGrindWalk post b VerifierProgram.sampleChallenge := h

private theorem grindWalk_readCommitment {post : Unit → Bool → Prop} {b : Bool} (h : post () b)
    (height width row : ℕ) :
    StockGrindWalk post b (VerifierProgram.readCommitment height width row) := h

private theorem grindWalk_readScalars {post : List E → Bool → Prop} (h : ∀ xs b, post xs b) :
    ∀ (m : ℕ) (b : Bool), StockGrindWalk post b (VerifierProgram.readScalars m)
  | 0, b => h [] b
  | m + 1, _ => stockGrindWalk_bind fun x ↦ stockGrindWalk_bind
      (grindWalk_readScalars (post := fun xs b ↦ StockGrindWalk post b (.ret (x :: xs)))
        (fun xs ↦ h (x :: xs)) m _)

private theorem grindWalk_sampleChallenges {post : List E → Bool → Prop}
    (h : ∀ xs b, post xs b) : ∀ (m : ℕ) (b : Bool),
    StockGrindWalk post b (VerifierProgram.sampleChallenges m)
  | 0, b => h [] b
  | m + 1, _ => stockGrindWalk_bind fun x ↦ stockGrindWalk_bind
      (grindWalk_sampleChallenges (post := fun xs b ↦ StockGrindWalk post b (.ret (x :: xs)))
        (fun xs ↦ h (x :: xs)) m _)

private theorem grindWalk_grindProofOfWork {post : Unit → Bool → Prop} (h : ∀ b, post () b)
    (bits : ℕ) (b : Bool) : StockGrindWalk post b (VerifierProgram.grindProofOfWork bits) := by
  rw [grindProofOfWork_eq]
  split
  · exact h b
  · exact h true

private theorem grindWalk_require {post : Unit → Bool → Prop} {b : Bool} (h : post () b)
    (c : Prop) [Decidable c] : StockGrindWalk post b (VerifierProgram.require c) := by
  unfold VerifierProgram.require
  split
  · exact h
  · trivial

/-- A sumcheck keeps the flag, or clears it with its first challenge. -/
private theorem grindWalk_sumcheck {post : List E × E → Bool → Prop} {b : Bool}
    (h : ∀ a, post a b) (hf : ∀ a, post a false) (count : ℕ) :
    ∀ (claim : E) (equalities : List (Option E)),
    StockGrindWalk post b (sumcheck claim count equalities)
  | _, [] => h _
  | claim, equality :: equalities => by
    refine stockGrindWalk_bind ?_
    rcases equality with _ | e
    · refine stockGrindWalk_bind fun _ ↦ ?_
      refine stockGrindWalk_bind (grindWalk_readScalars (fun _ _ ↦ ?_) _ _)
      refine stockGrindWalk_bind fun _ ↦ ?_
      exact stockGrindWalk_bind (grindWalk_sumcheck (fun _ ↦ hf _) (fun _ ↦ hf _) count _
        equalities)
    · refine stockGrindWalk_bind (grindWalk_readScalars (fun _ _ ↦ ?_) _ _)
      refine stockGrindWalk_bind fun _ ↦ ?_
      exact stockGrindWalk_bind (grindWalk_sumcheck (fun _ ↦ hf _) (fun _ ↦ hf _) count _
        equalities)

private theorem grindWalk_sampleQueriesAux {post : List ℕ → Bool → Prop} (depth : ℕ) :
    ∀ (fuel remaining : ℕ) (b : Bool), post [] b → (∀ qs, post qs false) →
    StockGrindWalk post b (sampleQueriesAux depth fuel remaining)
  | 0, _, _, h0, _ => h0
  | fuel + 1, remaining, b, h0, h1 => by
    unfold sampleQueriesAux
    split
    · exact h0
    · exact stockGrindWalk_bind fun _ ↦ stockGrindWalk_bind
        (grindWalk_sampleQueriesAux depth fuel _ false (h1 _) fun _ ↦ h1 _)

private theorem grindWalk_sampleQueries {post : List ℕ → Bool → Prop} (depth count : ℕ)
    {b : Bool} (h0 : post [] b) (h1 : ∀ qs, post qs false) :
    StockGrindWalk post b (sampleQueries depth count) :=
  grindWalk_sampleQueriesAux depth count count b h0 h1

end Walk

/-- **The grinds of the rounds of a level**: a challenge before their result. -/
private theorem grindWalk_rounds {post : Model.Folded → Bool → Prop} (h : ∀ a, post a false)
    (level : Level) (claimOf : E → Model.Claim) (b : Bool) :
    GrindWalk post b (LeanPcs.Model.rounds level claimOf) := by
  unfold LeanPcs.Model.rounds
  refine grindWalk_bind (grindWalk_lift (grindWalk_readScalar fun _ ↦ ?_))
  refine grindWalk_bind (grindWalk_lift (grindWalk_sampleChallenge fun _ ↦ ?_))
  refine grindWalk_bind (grindWalk_lift
    (grindWalk_sumcheck (fun a ↦ ?_) (fun a ↦ ?_) _ _ _)) <;>
  · obtain ⟨_, _⟩ := a
    exact h _

/-- **The grinds of a code switch**: a challenge after the grind and before the opening. -/
private theorem grindWalk_codeSwitch {post : Model.Claim × List E → Bool → Prop}
    (h : ∀ a, post a false)
    (index : ℕ) (level next : Level) (folded : Model.Folded) (b : Bool) :
    GrindWalk post b (LeanPcs.Model.codeSwitch index level next folded) := by
  unfold LeanPcs.Model.codeSwitch
  refine grindWalk_bind (grindWalk_lift (grindWalk_readCommitment ?_ _ _ _))
  refine grindWalk_bind (grindWalk_lift (grindWalk_sampleChallenges (fun _ _ ↦ ?_) _ _))
  refine grindWalk_bind (grindWalk_lift (grindWalk_sampleChallenges (fun _ _ ↦ ?_) _ _))
  refine grindWalk_bind (grindWalk_lift (grindWalk_readScalar fun _ ↦ ?_))
  refine grindWalk_bind (grindWalk_lift (grindWalk_grindProofOfWork (fun _ ↦ ?_) _ _))
  refine grindWalk_bind (grindWalk_lift (grindWalk_sampleQueries _ _ ?_ fun _ ↦ ?_))
  all_goals
    refine grindWalk_bind (grindWalk_lift (grindWalk_sampleChallenge fun _ ↦ ?_))
    exact grindWalk_bind ⟨by simp, fun _ ↦ h _⟩

/-- **The grinds of the base case**: its opening has no position, or a challenge after the grind
before it. -/
private theorem grindWalk_baseCase {post : Unit → Bool → Prop} (h : ∀ b, post () b)
    (index : ℕ) (level : Level) (folded : Model.Folded) (b : Bool) :
    GrindWalk post b (LeanPcs.Model.baseCase index level folded) := by
  unfold LeanPcs.Model.baseCase
  refine grindWalk_bind (grindWalk_lift (grindWalk_readScalar fun _ ↦ ?_))
  refine grindWalk_bind (grindWalk_lift (grindWalk_sampleChallenge fun _ ↦ ?_))
  refine grindWalk_bind (grindWalk_lift (grindWalk_readScalars (fun _ _ ↦ ?_) _ _))
  refine grindWalk_bind (grindWalk_lift (grindWalk_grindProofOfWork (fun _ ↦ ?_) _ _))
  refine grindWalk_bind (grindWalk_lift (grindWalk_sampleQueries _ _ ?_ fun _ ↦ ?_))
  · refine grindWalk_bind (grindWalk_lift (grindWalk_sumcheck (fun a ↦ ?_) (fun a ↦ ?_) _ _ _))
      <;>
    · obtain ⟨_, _⟩ := a
      refine grindWalk_bind (grindWalk_lift (grindWalk_require ?_ _))
      exact grindWalk_bind ⟨fun _ ↦ rfl, fun _ ↦ h _⟩
  · refine grindWalk_bind (grindWalk_lift (grindWalk_sumcheck (fun a ↦ ?_) (fun a ↦ ?_) _ _ _))
      <;>
    · obtain ⟨_, _⟩ := a
      refine grindWalk_bind (grindWalk_lift (grindWalk_require ?_ _))
      exact grindWalk_bind ⟨by simp, fun _ ↦ h _⟩

/-- **The grinds of `whirLevels`**: a query that follows a grind with no challenge between them
opens no position. -/
theorem grindWalk_whirLevels {post : List (List E) → Bool → Prop} (h : ∀ a b, post a b) :
    ∀ (index : ℕ) (levels : List Level) (claimOf : E → Model.Claim) (b : Bool),
    GrindWalk post b (Model.whirLevels index levels claimOf)
  | _, [], _, _ => by
    unfold Model.whirLevels
    trivial
  | index, [level], claimOf, b => by
    unfold Model.whirLevels
    dsimp only
    exact grindWalk_bind (grindWalk_rounds (fun _ ↦ grindWalk_bind
      (grindWalk_baseCase (fun _ ↦ h _ _) _ _ _ _)) _ _ _)
  | index, level :: next :: more, claimOf, b => by
    unfold Model.whirLevels
    dsimp only
    refine grindWalk_bind (grindWalk_rounds (fun _ ↦ grindWalk_bind
      (grindWalk_codeSwitch (fun p ↦ ?_) _ _ _ _ _)) _ _ _)
    obtain ⟨_, _⟩ := p
    exact grindWalk_bind (grindWalk_whirLevels (fun _ _ ↦ h _ _) _ _ _ _)

/-- After a grind with no challenge after it, the run on an empty history installs no position. -/
theorem openedAlong_nil_of_grindWalk (stop : List E → Bool) (i : ℕ) (vo : Option ℕ) {α : Type}
    {post : α → Bool → Prop} :
    ∀ (P : PcsProgram α) (samples : List E) (hs : List ℕ), GrindWalk post true P →
    ∀ p ∈ openedAlong stop i vo P [] samples hs, p.2 = []
  | .ret _, _, _, _ => by simp [openedAlong]
  | .fail, _, _, _ => by simp [openedAlong]
  | .read f, samples, hs, hw => fun p hp ↦
    openedAlong_nil_of_grindWalk stop i vo (f (readOf [])) samples hs (hw _) p hp
  | .sample _, _, _, _ => by simp [openedAlong]
  | .grind _ f, samples, hs, hw => openedAlong_nil_of_grindWalk stop i vo f samples hs hw
  | .commit ht _ _ f, samples, hs, hw =>
    openedAlong_nil_of_grindWalk stop i vo f samples (hs ++ [ht]) hw
  | .query j ps _ f, samples, hs, hw => by
    obtain ⟨hps, hw⟩ := hw
    cases hps rfl
    intro p hp
    simp only [openedAlong] at hp
    split at hp
    · simp at hp
    · split_ifs at hp
      · simp_all
      · rcases List.mem_cons.1 hp with rfl | hp
        · simp
        · exact openedAlong_nil_of_grindWalk stop i vo _ samples hs (hw _) p hp

/-! ## The words of a causal run -/

section Causal

open LeanVM.Protocol.Whir.Complete

/-- **The words of a causal run**: those of the commitments so far, then those that the run
commits. -/
def causalWords {α β : Type} (chal : List Ev → E) (S : Script α) (P : PcsProgram β)
    (cs : Commits) (h : List Ev) : List Word :=
  cs.map (·.2.2) ++ (causalCommits chal S P cs h).map Prod.snd

/-- A list with one more entry after `h` is not a prefix of `h`. -/
theorem not_prefix_cons {h r : List Ev} {e : Ev} : ¬ h ++ e :: r <+: h := fun hp ↦ by
  simpa using hp.length_le

/-- Two prefixes `h ++ e :: r` and `h ++ [e']` of `R` have the same entry after `h`, `e = e'`. -/
theorem eq_of_prefix_cons {h r R : List Ev} {e e' : Ev} (hp : h ++ e :: r <+: R)
    (hR : h ++ [e'] <+: R) : e = e' := by
  by_contra hne
  exact not_prefix_of_ne hne hR hp

variable {γ : Type} (chal : List Ev → E)

/-- If `cs[j]? = some e`, the word of index `j` of a causal run is the word of `e`. -/
theorem causalWords_getElem? {β : Type} {S : Script β} {P : PcsProgram γ}
    {cs : Commits} {h : List Ev} {j : ℕ} {e : ℕ × ℕ × Word} (he : cs[j]? = some e) :
    (causalWords chal S P cs h)[j]? = some e.2.2 := by
  obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.1 he
  rw [causalWords, List.getElem?_append_left (by simpa using hj), List.getElem?_map, he,
    Option.map_some]

end Causal

end

end LeanPcs.Zk
