/-
  LeanPcs.Zk.Record.CutNext

  After a stopped cut the full game installs leaf `v`: the entry of the full log right after the
  log of the cut.
-/

module

public import LeanPcs.Zk.Record.CutTree
import LeanPcs.ToMathlib.List

/-!
# After a stopped cut the full game installs the leaf

* `cutNextInstall`. A run of the full game and a stopped run of the cut game before leaf `v` of
  tree `i`, from one state, with the log of the cut a prefix of the full log: the full log goes
  on with the installation of the first tree call of leaf `v` of tree `i`.

Each operation is logged with its answer, and the table moves by the entry. So two runs of one
computation from one state, with logs that are prefixes of one log, are one run
(`eq_of_mem_support_of_prefix`). The proof walks the full run and the cut run together.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Prover LeanPcs
  LeanPcs.Prover LeanPcs.RpmVcv OracleComp OracleSpec Common
open scoped ENNReal

@[expose] public section


/-! ## Two runs of one computation -/

/-- The log of a run extends the log before it. -/
private theorem log_eq_append_of_mem_support {α : Type} (g : ZkComp α)
    (s : Table KeccakState × ZkLog) {z : α × Table KeccakState × ZkLog}
    (hz : z ∈ support ((simulateQ logImpl g).run s)) : ∃ new, z.2.2 = s.2 ++ new := by
  obtain ⟨new, h, -⟩ := LogsAs.all g s.1 s.2 z hz
  exact ⟨new, h⟩

/-- **Two runs of one computation from one state are one run** when their logs are prefixes of
one log: each entry holds the answer of its operation, and the table moves by the entry. -/
private theorem eq_of_mem_support_of_prefix {α : Type} (g : ZkComp α) :
    ∀ (s : Table KeccakState × ZkLog) {w₁ w₂ : α × Table KeccakState × ZkLog} {l : ZkLog},
      w₁ ∈ support ((simulateQ logImpl g).run s) →
      w₂ ∈ support ((simulateQ logImpl g).run s) → w₁.2.2 <+: l → w₂.2.2 <+: l → w₁ = w₂ := by
  induction g using OracleComp.inductionOn with
  | pure a =>
    intro s w₁ w₂ l h₁ h₂ _ _
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h₁ h₂
    rw [h₁, h₂]
  | query_bind op k ih =>
    intro s w₁ w₂ l h₁ h₂ hp₁ hp₂
    have h₁' : w₁ ∈ support ((simulateQ logImpl (zkAsk op >>= k)).run s) := h₁
    have h₂' : w₂ ∈ support ((simulateQ logImpl (zkAsk op >>= k)).run s) := h₂
    rw [run_zkAsk_bind] at h₁' h₂'
    rw [show (RpmVcv.idealImpl op).run s.1 = _ from run_idealImpl op s.1] at h₁' h₂'
    simp only [support_bind, support_map, Set.mem_iUnion, Set.mem_image] at h₁' h₂'
    obtain ⟨_, ⟨a₁, -, rfl⟩, h₁'⟩ := h₁'
    obtain ⟨_, ⟨a₂, -, rfl⟩, h₂'⟩ := h₂'
    obtain ⟨n₁, hn₁⟩ := log_eq_append_of_mem_support _ _ h₁'
    obtain ⟨n₂, hn₂⟩ := log_eq_append_of_mem_support _ _ h₂'
    have hq₁ : s.2 ++ [⟨op, a₁⟩] <+: l := (hn₁ ▸ List.prefix_append _ _).trans hp₁
    have hq₂ : s.2 ++ [⟨op, a₂⟩] <+: l := (hn₂ ▸ List.prefix_append _ _).trans hp₂
    have he : (s.2 ++ [⟨op, a₁⟩] : ZkLog) = s.2 ++ [⟨op, a₂⟩] :=
      List.prefix_of_prefix_length_le hq₁ hq₂ (by simp) |>.eq_of_length (by simp)
    have ha : a₁ = a₂ := by
      simpa using he
    subst ha
    exact ih a₁ _ h₁' h₂' hp₁ hp₂

/-- **A computation and its cut, run from one state**: for a run of each, the run of the cut
with a result in `H`, and logs that are prefixes of one log, the added entries of the cut are `n₂`
and the full run goes on with `n₁`, with `Q n₂ n₁`. -/
private def CutNextRuns {α β : Type} (g₁ : ZkComp α) (g₂ : ZkComp β) (H : β → Prop)
    (Q : ZkLog → ZkLog → Prop) : Prop :=
  ∀ (s : Table KeccakState × ZkLog) (z₁ : α × Table KeccakState × ZkLog)
    (z₂ : β × Table KeccakState × ZkLog), z₁ ∈ support ((simulateQ logImpl g₁).run s) →
    z₂ ∈ support ((simulateQ logImpl g₂).run s) → H z₂.1 →
    (∃ l, z₁.2.2 <+: l ∧ z₂.2.2 <+: l) →
    ∃ n₂ n₁, z₂.2.2 = s.2 ++ n₂ ∧ z₁.2.2 = s.2 ++ n₂ ++ n₁ ∧ Q n₂ n₁

namespace CutNextRuns

variable {α β γ δ : Type}

private theorem mono {g₁ : ZkComp α} {g₂ : ZkComp β} {H : β → Prop} {Q Q' : ZkLog → ZkLog → Prop}
    (h : CutNextRuns g₁ g₂ H Q) (hQ : ∀ n₂ n₁, Q n₂ n₁ → Q' n₂ n₁) : CutNextRuns g₁ g₂ H Q' :=
  fun s z₁ z₂ h₁ h₂ hH hl ↦ by
    obtain ⟨n₂, n₁, e₂, e₁, hq⟩ := h s z₁ z₂ h₁ h₂ hH hl
    exact ⟨n₂, n₁, e₂, e₁, hQ _ _ hq⟩

/-- **A cut with no result in `H`** gives nothing to show. -/
private theorem of_not {g₁ : ZkComp α} {g₂ : ZkComp β} {H : β → Prop} (Q : ZkLog → ZkLog → Prop)
    (h : LogsAs g₂ fun b _ ↦ ¬ H b) : CutNextRuns g₁ g₂ H Q :=
  fun s _ z₂ _ h₂ hH _ ↦ by
    obtain ⟨_, -, hb⟩ := h s.1 s.2 z₂ h₂
    exact absurd hH hb

/-- **One computation, then a computation and its cut.** Both runs of the shared part are one run
(`eq_of_mem_support_of_prefix`). -/
private theorem shared {g : ZkComp γ} {f₁ : γ → ZkComp α} {f₂ : γ → ZkComp β} {H : β → Prop}
    {Q : ZkLog → ZkLog → Prop} {P : γ → ZkLog → Prop} (hg : LogsAs g P)
    (hf : ∀ a new, P a new → CutNextRuns (f₁ a) (f₂ a) H fun n₂ n₁ ↦ Q (new ++ n₂) n₁) :
    CutNextRuns (g >>= f₁) (g >>= f₂) H Q := fun s z₁ z₂ h₁ h₂ hH ⟨l, hl₁, hl₂⟩ ↦ by
  simp only [simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion] at h₁ h₂
  obtain ⟨w₁, hw₁, h₁⟩ := h₁
  obtain ⟨w₂, hw₂, h₂⟩ := h₂
  obtain ⟨m₁, hm₁⟩ := log_eq_append_of_mem_support _ _ h₁
  obtain ⟨m₂, hm₂⟩ := log_eq_append_of_mem_support _ _ h₂
  obtain rfl : w₁ = w₂ := eq_of_mem_support_of_prefix g s hw₁ hw₂
    ((hm₁ ▸ List.prefix_append _ _).trans hl₁) ((hm₂ ▸ List.prefix_append _ _).trans hl₂)
  obtain ⟨new, hnew, hP⟩ := hg s.1 s.2 w₁ hw₁
  obtain ⟨n₂, n₁, e₂, e₁, hq⟩ := hf w₁.1 new hP w₁.2 z₁ z₂ h₁ h₂ hH ⟨l, hl₁, hl₂⟩
  refine ⟨new ++ n₂, n₁, ?_, ?_, hq⟩
  · rw [e₂, hnew, List.append_assoc]
  · simp only [e₁, hnew, List.append_assoc]

/-- **A computation and its cut, then a continuation of each**: the continuation of the cut
keeps the log and a result in `H` only after a result in `H'`. -/
private theorem post {g₁ : ZkComp α} {g₂ : ZkComp β} {H' : β → Prop} {H : δ → Prop}
    {Q : ZkLog → ZkLog → Prop} (h : CutNextRuns g₁ g₂ H' Q) (f₁ : α → ZkComp γ)
    {f₂ : β → ZkComp δ} (hf₂ : ∀ b, LogsAs (f₂ b) fun c new ↦ H c → H' b ∧ new = [])
    (hQ : ∀ n₂ n₁ m, Q n₂ n₁ → Q n₂ (n₁ ++ m)) : CutNextRuns (g₁ >>= f₁) (g₂ >>= f₂) H Q :=
  fun s z₁ z₂ h₁ h₂ hH ⟨l, hl₁, hl₂⟩ ↦ by
    simp only [simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion] at h₁ h₂
    obtain ⟨w₁, hw₁, h₁⟩ := h₁
    obtain ⟨w₂, hw₂, h₂⟩ := h₂
    obtain ⟨m₁, hm₁⟩ := log_eq_append_of_mem_support _ _ h₁
    obtain ⟨m₂, hm₂, hf⟩ := hf₂ w₂.1 w₂.2.1 w₂.2.2 z₂ h₂
    obtain ⟨hH', rfl⟩ := hf hH
    rw [List.append_nil] at hm₂
    obtain ⟨n₂, n₁, e₂, e₁, hq⟩ := h s w₁ w₂ hw₁ hw₂ hH'
      ⟨l, (hm₁ ▸ List.prefix_append _ _).trans hl₁, hm₂ ▸ hl₂⟩
    refine ⟨n₂, n₁ ++ m₁, by rw [hm₂, e₂], by rw [hm₁, e₁, List.append_assoc], hQ _ _ _ hq⟩

/-- **A cut that stops at once**: it adds no entry. -/
private theorem of_pure {g₁ : ZkComp α} {b : β} {H : β → Prop} {Q : ZkLog → ZkLog → Prop}
    (h : LogsAs g₁ fun _ new ↦ Q [] new) : CutNextRuns g₁ (Pure.pure b) H Q :=
  fun s z₁ z₂ h₁ h₂ _ _ ↦ by
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h₂
    obtain ⟨new, hnew, hq⟩ := h s.1 s.2 z₁ h₁
    exact ⟨[], new, by rw [h₂, List.append_nil], by rw [hnew, List.append_nil], hq⟩

end CutNextRuns

/-! ## The cut run -/

/-- A list that holds `v` is `v` and more once the entries other than `v` are dropped. -/
private theorem dropWhile_ne_of_mem {v : ℕ} :
    ∀ {l : List ℕ}, v ∈ l → ∃ tl, l.dropWhile (fun w ↦ (some v).any (w ≠ ·)) = v :: tl
  | w :: l, h => by
    by_cases hw : w = v
    · subst hw
      exact ⟨l, by simp⟩
    · have h' : v ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hw
        · exact h
      obtain ⟨tl, htl⟩ := dropWhile_ne_of_mem h'
      simp only [Option.any_some, ne_eq, decide_not] at htl
      exact ⟨tl, by simp [hw, htl]⟩

/-- The trees of the commitments `cs`, the edges of each leaf in the order of its tree calls. -/
private def treesOfCommits (cs : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ)) :
    Trees :=
  cs.map fun e ↦ e.1.2.map List.reverse

/-- **The full run installs leaf `v` of tree `i` next**: the added entries `n₂` of the cut make
trees `T` of the shapes, and the full run goes on with the installation of the first tree call
of leaf `v` of tree `i` of the trees of `cs` and `T`. -/
private def NextInstall (i v : ℕ)
    (cs : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ))
    (shapes : List (ℕ × ℕ)) (n₂ n₁ : ZkLog) : Prop :=
  ∃ (T : Trees) (x y : KeccakState) (u : Bool) (rest : ZkLog),
    treeCalls n₂ = (T.map List.flatten).flatten ∧ ShapedTrees T shapes ∧
      ((treesOfCommits cs ++ T)[i]?.bind (·[v]?)).bind (·[0]?) = some (x, y) ∧
      n₁ = ⟨.install x y, u⟩ :: rest

section NextInstall

variable {i v : ℕ} {cs : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ)}
  {shapes : List (ℕ × ℕ)} {α β γ : Type}

private theorem nextInstall_plain_append {new n₂ n₁ : ZkLog} (h : treeCalls new = [])
    (hn : NextInstall i v cs shapes n₂ n₁) : NextInstall i v cs shapes (new ++ n₂) n₁ := by
  obtain ⟨T, x, y, u, rest, hT, hsh, hxy, rfl⟩ := hn
  refine ⟨T, x, y, u, rest, ?_, hsh, hxy, rfl⟩
  rw [show treeCalls (new ++ n₂) = treeCalls new ++ treeCalls n₂ from List.filterMap_append, h,
    List.nil_append, hT]

private theorem nextInstall_append {n₂ n₁ : ZkLog} (m : ZkLog)
    (hn : NextInstall i v cs shapes n₂ n₁) : NextInstall i v cs shapes n₂ (n₁ ++ m) := by
  obtain ⟨T, x, y, u, rest, hT, hsh, hxy, rfl⟩ := hn
  exact ⟨T, x, y, u, rest ++ m, hT, hsh, hxy, rfl⟩

/-- A shared part with no tree call, then a computation and its cut. -/
private theorem CutNextRuns.plain_bind {g : ZkComp γ} {f₁ : γ → ZkComp α} {f₂ : γ → ZkComp β}
    {H : β → Prop} (hg : LogsAs g fun _ new ↦ treeCalls new = [])
    (hf : ∀ a, CutNextRuns (f₁ a) (f₂ a) H (NextInstall i v cs shapes)) :
    CutNextRuns (g >>= f₁) (g >>= f₂) H (NextInstall i v cs shapes) :=
  CutNextRuns.shared hg fun a _ hnew ↦ (hf a).mono fun _ _ ↦ nextInstall_plain_append hnew

/-- A run and its cut, then a continuation of the run and a result of the cut with its flag. -/
private theorem CutNextRuns.post_flag {g₁ : ZkComp α} {g₂ : ZkComp (Option Bytes × List Ev × Bool)}
    (h : CutNextRuns g₁ g₂ (fun t ↦ t.2.2 = true) (NextInstall i v cs shapes))
    (f₁ : α → ZkComp γ) (φ : Option Bytes × List Ev × Bool → Option Bytes × List Ev × Bool)
    (hφ : ∀ t, (φ t).2.2 = t.2.2) :
    CutNextRuns (g₁ >>= f₁) (g₂ >>= fun t ↦ Pure.pure (φ t)) (fun t ↦ t.2.2 = true)
      (NextInstall i v cs shapes) :=
  h.post f₁ (fun t ↦ (LogsAs.pure _).mono fun _ _ ⟨hc, hn⟩ hH ↦
    ⟨by rw [hc, hφ] at hH; exact hH, hn⟩) fun _ _ m hn ↦ nextInstall_append m hn

private theorem CutNextRuns.post_flag_pure {g₁ : ZkComp α}
    {g₂ : ZkComp (Option Bytes × List Ev × Bool)}
    (h : CutNextRuns g₁ g₂ (fun t ↦ t.2.2 = true) (NextInstall i v cs shapes))
    (φ : Option Bytes × List Ev × Bool → Option Bytes × List Ev × Bool)
    (hφ : ∀ t, (φ t).2.2 = t.2.2) :
    CutNextRuns g₁ (g₂ >>= fun t ↦ Pure.pure (φ t)) (fun t ↦ t.2.2 = true)
      (NextInstall i v cs shapes) := by
  simpa only [bind_pure] using h.post_flag Pure.pure φ hφ

private theorem CutNextRuns.of_unstopped {g₁ : ZkComp α} (b : Option Bytes × List Ev × Bool)
    (hb : b.2.2 = false) :
    CutNextRuns g₁ (Pure.pure b) (fun t ↦ t.2.2 = true) (NextInstall i v cs shapes) :=
  CutNextRuns.of_not _ ((LogsAs.pure _).mono fun _ _ ⟨hc, _⟩ ↦ by simp [hc, hb])

end NextInstall

/-- **The installations of a leaf with a first tree call `(x, y)`, then more**, begin with the
installation of `(x, y)`. -/
private theorem logsAs_install_first {γ : Type} {l : List ℕ} {v : ℕ} {tl : List ℕ}
    {edges : List (List (KeccakState × KeccakState))} {x y : KeccakState}
    {c : List (KeccakState × KeccakState)} (hl : l = v :: tl)
    (hc : (edges.getD v []).reverse = (x, y) :: c) (f : Unit → ZkComp γ) :
    LogsAs ((l.forM fun w ↦ (edges.getD w []).reverse.forM fun (x, y) ↦
        discard (zkAsk (.install x y))) >>= f)
      fun _ new ↦ ∃ (u : Bool) (rest : ZkLog), new = ⟨.install x y, u⟩ :: rest := by
  have h : discard (zkAsk (.install x y)) = (fun _ ↦ ()) <$> zkAsk (.install x y) := by
    simp [discard, Functor.mapConst]
  rw [hl]
  simp only [List.forM]
  rw [hc]
  simp only [List.forM, h, bind_assoc]
  refine (((LogsAs.zkAsk _).map _).bind fun _ ↦ LogsAs.all _).mono ?_
  rintro _ _ ⟨_, l₁, l₂, rfl, ⟨u, -, rfl⟩, -⟩
  exact ⟨u, l₂, rfl⟩

/-- **A run and its cut before leaf `v` of commitment `i`**, of the prover's program `S` against the
program `P`: after a stopped cut, the run installs the first tree call of leaf `v` of tree `i`. -/
private theorem cutNextRuns_zkRunCut (i v : ℕ) (stop : List E → Bool) (fuel : ℕ) {α β : Type} :
    ∀ (P : PcsProgram α) (S : Script β) (sp : Sponge) (samples : List E)
      (cs : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ)) (csE : Complete.Commits)
      (h : List Ev) (shapes : List (ℕ × ℕ)),
      CommitShapes shapes P → CommitRows (shapes.map Prod.snd) S →
      (∀ τ, AgreesWith τ samples → Meets (onTape τ) S P csE h) →
      sampleCount h = samples.length →
      List.Forall₂ (fun e c ↦ e.1.1.height = c.1 ∧ e.1.1.word = c.2.2) cs csE →
      (∀ e ∈ cs, e.1.2.length = 2 ^ e.1.1.height ∧ ∀ c ∈ e.1.2, c ≠ []) →
      CutNextRuns (zkRunFrom stop fuel P (some S) sp samples cs)
        (zkRunCut i (some v) stop fuel P (some S) sp samples cs) (fun t ↦ t.2.2 = true)
        (NextInstall i v cs shapes)
  | .ret _, _, _, _, _, _, _, _, _, _, _, _, _, _ => CutNextRuns.of_unstopped _ rfl
  | .fail, _, _, _, _, _, _, _, _, _, _, _, _, _ => CutNextRuns.of_unstopped _ rfl
  | .read k, S, sp, samples, cs, csE, h, shapes, hP, hS, hM, hh, hcs, hE => by
    have hM0 := hM _ (agreesWith_getD samples)
    cases S with
    | send x k₀ =>
      exact CutNextRuns.plain_bind ((LogsAs.absorb_zkCall _ _ _).mono fun _ _ h ↦ h.1)
        fun sp' ↦ (cutNextRuns_zkRunCut i v stop fuel (k x) k₀ sp' samples cs csE
          (h ++ [Ev.read x]) shapes (hP x) hS (fun τ hτ ↦ hM τ hτ)
          (by rw [sampleCount_append_single]; simpa [sampleCount] using hh) hcs hE).post_flag
            _ _ fun _ ↦ rfl
    | _ => simp [Meets] at hM0
  | .sample k, S, sp, samples, cs, csE, h, shapes, hP, hS, hM, hh, hcs, hE => by
    have hM0 := hM _ (agreesWith_getD samples)
    cases S with
    | sample k₀ =>
      refine CutNextRuns.plain_bind ((LogsAs.squeeze_zkCall _).mono fun _ _ h ↦ h.1)
        fun r ↦ ?_
      by_cases hc : stop (samples ++ [r.1]) = true
      · simp only [hc, ite_true]
        exact CutNextRuns.of_unstopped _ rfl
      · simp only [hc, Bool.false_eq_true, ite_false]
        refine (cutNextRuns_zkRunCut i v stop fuel (k r.1) (k₀ r.1) r.2 (samples ++ [r.1]) cs
          csE (h ++ [Ev.sample r.1]) shapes (hP _) (hS _) (fun τ hτ ↦ ?_) (by
            rw [sampleCount_append_single]; simp [sampleCount, hh]) hcs hE).post_flag_pure
              _ fun _ ↦ rfl
        have hτ' : AgreesWith τ samples := fun q hq ↦ by
          rw [hτ q (by simp; omega)]
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hq]
        have hc : onTape τ h = r.1 := by
          rw [onTape, hh, hτ _ (by simp)]
          simp [List.getD_eq_getElem?_getD]
        have := hM τ hτ'
        simp only [Meets, hc] at this
        exact this
    | _ => simp [Meets] at hM0
  | .grind bits k, S, sp, samples, cs, csE, h, shapes, hP, hS, hM, hh, hcs, hE => by
    have hM0 := hM _ (agreesWith_getD samples)
    cases S with
    | grind k₀ =>
      refine CutNextRuns.plain_bind ((LogsAs.findNonceM_zkCall _ _ _).mono fun _ _ h ↦ h.1)
        fun on ↦ ?_
      rcases on with _ | n
      · exact CutNextRuns.of_unstopped _ rfl
      · exact CutNextRuns.plain_bind ((LogsAs.absorbNonce_zkCall _ _).mono fun _ _ h ↦ h.1)
          fun r ↦ (cutNextRuns_zkRunCut i v stop fuel k k₀ r.2 samples cs csE h shapes hP hS
            hM hh hcs hE).post_flag _ _ fun _ ↦ rfl
    | _ => simp [Meets] at hM0
  | .commit ht w row k, S, sp, samples, cs, csE, h, shapes, hP, hS, hM, hh, hcs, hE => by
    have hM0 := hM _ (agreesWith_getD samples)
    cases S with
    | commit W k₀ =>
      rcases shapes with _ | ⟨⟨sh, sw⟩, shapes⟩
      · exact hP.elim
      obtain ⟨hsh, hP⟩ := hP
      dsimp only at hsh
      subst sh
      obtain ⟨hrows, hS⟩ := hS
      simp only [zkRunFrom, zkRunCut, Script.wordOf, Script.afterCommit]
      refine CutNextRuns.shared (LogsAs.reservedTree _ _) fun p new hp ↦ ?_
      obtain ⟨hph, hpw, calls, parents, hp, rfl, hplain, hf⟩ := hp
      have hE' : ∀ e ∈ cs ++ [(p, row)], e.1.2.length = 2 ^ e.1.1.height ∧
          ∀ c ∈ e.1.2, c ≠ [] := by
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact hE e he
        · obtain rfl := List.mem_singleton.mp he
          refine ⟨by rw [hp, hph, List.length_map, ← hf.length_eq, List.length_range],
            fun c hc ↦ ?_⟩
          rw [hp] at hc
          obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
          obtain ⟨u, -, ys, hys, rfl⟩ := List.exists_of_forall₂_mem hf hc'
          rw [ne_eq, List.reverse_eq_nil_iff, ← List.length_eq_zero_iff, leafCalls,
            length_absorbCalls _ _ _ _ hys]
          exact Nat.succ_ne_zero _
      have ih := fun sp1 ↦ cutNextRuns_zkRunCut i v stop fuel k k₀ sp1 samples
        (cs ++ [(p, row)]) (csE ++ [(ht, w, W)]) h shapes hP hS (fun τ hτ ↦ hM τ hτ) hh
        (List.rel_append hcs (.cons ⟨hph, hpw⟩ .nil)) hE'
      refine CutNextRuns.mono (Q := NextInstall i v (cs ++ [(p, row)]) shapes) ?_ ?_
      · exact CutNextRuns.plain_bind ((LogsAs.absorb_zkCall _ _ _).mono fun _ _ h ↦ h.1)
          fun _ ↦ CutNextRuns.plain_bind ((LogsAs.absorb_zkCall _ _ _).mono fun _ _ h ↦ h.1)
            fun sp1 ↦ (ih sp1).post_flag _ _ fun _ ↦ rfl
      rintro n₂ n₁ ⟨T, x, y, u, rest, hT, hsh, hxy, rfl⟩
      refine ⟨calls :: T, x, y, u, rest, ?_, ?_, ?_, rfl⟩
      · rw [List.append_assoc, show treeCalls (calls.flatten.map reserveEntry ++
          (parents ++ n₂)) = treeCalls (calls.flatten.map reserveEntry) ++
            treeCalls (parents ++ n₂) from List.filterMap_append,
          treeCalls_map_reserveEntry, show treeCalls (parents ++ n₂) = treeCalls parents ++
            treeCalls n₂ from List.filterMap_append, hplain.1, List.nil_append, hT]
        simp
      · simp only [ShapedTrees, List.length_cons, List.take_succ_cons]
        refine .cons ⟨by simpa using hf.length_eq.symm, fun c hc ↦ ?_⟩ hsh
        obtain ⟨u, -, ys, hys, rfl⟩ := List.exists_of_forall₂_mem hf hc
        rw [leafCalls, length_absorbCalls _ _ _ _ hys, length_flatMap_toBytes, hrows]
      · rw [← hxy]
        simp [treesOfCommits, hp]
    | _ => simp [Meets] at hM0
  | .query j ps _ k, S, sp, samples, cs, csE, h, shapes, hP, hS, hM, hh, hcs, hE => by
    have hM0 := hM _ (agreesWith_getD samples)
    cases S with
    | query k₀ =>
      rcases hj : cs[j]? with _ | ⟨⟨tree, edges⟩, row⟩
      · simp only [zkRunFrom, zkRunCut, hj]
        exact CutNextRuns.of_unstopped _ rfl
      by_cases hc : j = i ∧ (some v).all (· ∈ ps.map (· % 2 ^ tree.height))
      · simp only [zkRunFrom, zkRunCut, hj]
        rw [ite_eq_left hc, zkInstall_eq_before _ _ _ (some v), bind_assoc]
        refine CutNextRuns.shared (LogsAs.installs_treeCalls _ _) fun _ new hnew ↦
          CutNextRuns.of_pure ?_
        obtain ⟨rfl, hv⟩ := hc
        have hv : v ∈ (ps.map (· % 2 ^ tree.height)).eraseDups := by
          simpa [List.mem_eraseDups] using hv
        obtain ⟨tl, htl⟩ := dropWhile_ne_of_mem hv
        have hmem : ((tree, edges), row) ∈ cs := List.mem_of_getElem? hj
        obtain ⟨hlen, hne⟩ := hE _ hmem
        have hvl : v < edges.length := by
          rw [hlen]
          obtain ⟨q, -, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hv)
          exact Nat.mod_lt _ (by positivity)
        obtain ⟨⟨x, y⟩, c, hcons⟩ : ∃ e c, (edges.getD v []).reverse = e :: c := by
          rw [List.getD_eq_getElem _ _ hvl]
          exact List.exists_cons_of_ne_nil
            (by simpa using hne _ (List.getElem_mem hvl))
        refine (logsAs_install_first htl hcons _).mono ?_
        rintro _ _ ⟨u, rest, rfl⟩
        refine ⟨[], x, y, u, rest, by rw [List.append_nil, hnew]; rfl, .nil, ?_, rfl⟩
        rw [List.append_nil, treesOfCommits, List.getElem?_map, hj]
        simp only [Option.map_some, Option.bind_some, List.getElem?_map,
          List.getElem?_eq_getElem hvl]
        rw [List.getD_eq_getElem _ _ hvl] at hcons
        simp [hcons]
      · simp only [zkRunFrom, zkRunCut, hj]
        rw [ite_eq_right hc]
        have hans := answerOf_of_getElem? hcs hj ps
        exact CutNextRuns.plain_bind (LogsAs.installs_treeCalls _ _) fun _ ↦
          (cutNextRuns_zkRunCut i v stop fuel _ (k₀ _) sp samples cs csE
            (h ++ [Ev.query (ps.map fun q ↦ tree.word (q % 2 ^ tree.height))]) shapes (hP _)
            (hS _) (fun τ hτ ↦ hM τ hτ _ hans) (by
              rw [sampleCount_append_single]; simpa [sampleCount] using hh) hcs hE).post_flag
                _ _ fun _ ↦ rfl
    | _ => simp [Meets] at hM0


/-- **A run and its cut before leaf `v` of commitment `i`, in the opening.** -/
private theorem cutNextRuns_zkOpenCut {shape : Shape} {level next : Level}
    {more : List Level} (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: more)
    (hvalid : shape.Valid) (i v : ℕ) (s : Committed shape)
    (edges : List (List (KeccakState × KeccakState))) (point : Vector E shape.n)
    (coins : List SwitchRandomness) (fuel : ℕ) (hheight : s.tree.height = level.logDomain)
    (hword : s.tree.word = level0Word shape level s.words s.randomness)
    (hx : (s.randomness, coins) ∈ support (honestCoins shape))
    (hE : edges.length = 2 ^ s.tree.height ∧ ∀ c ∈ edges, c ≠ []) :
    CutNextRuns (zkOpen s edges point coins fuel)
      (zkOpenCut i (some v) s edges point coins fuel) (fun t ↦ t.2.2 = true)
      (NextInstall i v [((s.tree, edges), shape.lanes)] (levelShapes (next :: more))) := by
  have hcoins : CoinsShaped (level :: next :: more) coins := hl ▸ coinsShaped_of_mem_support hx
  unfold zkOpen zkOpenCut
  simp only [hvalid, ↓reduceIte]
  rw [hl]
  refine CutNextRuns.plain_bind ((LogsAs.oodPointsWith_zkCall _ _).mono fun _ _ h ↦ h.1)
    fun q ↦ ?_
  obtain ⟨z0, z1⟩ := q
  refine CutNextRuns.plain_bind ((LogsAs.claimSeedWith_zkCall _ _ _).mono fun _ _ h ↦ h.1)
    fun seed ↦ ?_
  have hrun := cutNextRuns_zkRunCut i v (badBetas (level :: next :: more)) fuel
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
    (.cons ⟨hheight, hword⟩ .nil) (by simpa using hE)
  refine hrun.post _ (fun t ↦ ?_) fun _ _ m hn ↦ nextInstall_append m hn
  split
  · next ht => exact (LogsAs.pure _).mono fun _ _ ⟨_, hn⟩ _ ↦ ⟨ht, hn⟩
  · split
    · exact (LogsAs.pure _).mono fun _ _ ⟨hb, _⟩ hs ↦ by simp [hb] at hs
    · refine ((LogsAs.run_zkCall _ _).bind fun r' ↦ (?_ : LogsAs _ fun r _ ↦
        r.2.2 = false)).mono fun _ _ ⟨_, _, _, _, _, hb⟩ hs ↦ by simp [hb] at hs
      rcases r' with _ | ⟨betas, _⟩
      · exact (LogsAs.pure _).mono fun _ _ ⟨hb, _⟩ ↦ by rw [hb]
      · exact (LogsAs.pure _).mono fun _ _ ⟨hb, _⟩ ↦ by rw [hb]

/-- **The tree of the commitment and its edges**: the tree calls of `zkCommit` are the calls of
the leaf hashes of the tree, and the edges that it gives are those calls, each leaf reversed. -/
private theorem zkCommit_edges {shape : Shape} {level : Level}
    {rest : List Level} (hl : Model.zkLevels shape.n shape.logInvRate = level :: rest)
    (words : Vector K (2 ^ shape.n)) (r : LaneRandomness K)
    (hgood : shape.Valid) :
    LogsAs (zkCommit shape words r) fun res new ↦
      ∃ calls : List (List (KeccakState × KeccakState)),
      treeCalls new = calls.flatten ∧ (calls.length = 2 ^ level.logDomain ∧
        ∀ c ∈ calls, c.length = 8 * 2 ^ level.fold / rate + 1) ∧
      ∀ x ∈ res, x.1.words = words ∧ x.1.randomness = r ∧
        x.1.tree.height = level.logDomain ∧
          x.1.tree.word = level0Word shape level words r ∧
          x.2 = calls.map List.reverse := by
  unfold zkCommit
  simp only [hgood, ↓reduceIte, hl]
  refine ((LogsAs.reservedTree _ _).bind fun p ↦ (?_ : LogsAs _ fun res new ↦ Plain new ∧
      ∀ x ∈ res, x.1.words = words ∧ x.1.randomness = r ∧ x.1.tree = p.1 ∧
        x.2 = p.2)).mono ?_
  · obtain ⟨tree, edges⟩ := p
    refine ((LogsAs.oodPointsWith_zkCall _ _).bind fun q ↦ (?_ : LogsAs _ fun res new ↦
      Plain new ∧ ∀ x ∈ res, x.1.words = words ∧ x.1.randomness = r ∧
        x.1.tree = tree ∧ x.2 = edges)).mono fun _ _ ⟨_, _, _, h, h₁, h₂, h₃⟩ ↦
          ⟨h ▸ plain_append.mpr ⟨h₁, h₂⟩, h₃⟩
    obtain ⟨z0, z1⟩ := q
    exact (LogsAs.pure _).mono fun _ _ ⟨hb, hn⟩ ↦ ⟨hn ▸ ⟨rfl, rfl⟩, by simp [hb]⟩
  · rintro res _ ⟨p, _, l₂, rfl, ⟨hph, hpw, calls, parents, hp, rfl, hplain, hf⟩, h₂, h₃⟩
    refine ⟨calls, ?_, ⟨by simpa using hf.length_eq.symm, fun c hc ↦ ?_⟩, fun x hx ↦ ?_⟩
    · rw [List.append_assoc, show treeCalls (calls.flatten.map reserveEntry ++
        (parents ++ l₂)) = treeCalls (calls.flatten.map reserveEntry) ++
          treeCalls (parents ++ l₂) from List.filterMap_append, treeCalls_map_reserveEntry,
        (plain_append.mpr ⟨hplain, h₂⟩).1, List.append_nil]
    · obtain ⟨v, -, ys, hys, rfl⟩ := List.exists_of_forall₂_mem hf hc
      rw [leafCalls, length_absorbCalls _ _ _ _ hys, length_flatMap_toBytes, length_firstWord]
    · obtain ⟨hw, hr, ht, he⟩ := h₃ x hx
      exact ⟨hw, hr, by rw [ht, hph], by rw [ht, hpw]; rfl, by rw [he, hp]⟩

/-- **The full game installs leaf `v` of tree `i` next**: the added entries `n₂` of the cut and the
calls `pre` before them hold call `b` of leaf `v` of tree `i`, which the full game installs next. -/
private def GameNext (shape : Shape) (i v : ℕ) (pre : List (KeccakState × KeccakState))
    (n₂ n₁ : ZkLog) : Prop :=
  ∃ (x y : KeccakState) (u : Bool) (rest : ZkLog) (b : ℕ),
    n₁ = ⟨.install x y, u⟩ :: rest ∧ treeCallAt shape (pre ++ treeCalls n₂) i v b = some (x, y)

private theorem gameNext_append {shape : Shape} {i v : ℕ} {pre : List (KeccakState × KeccakState)}
    {new n₂ n₁ : ZkLog} (h : GameNext shape i v (pre ++ treeCalls new) n₂ n₁) :
    GameNext shape i v pre (new ++ n₂) n₁ := by
  obtain ⟨x, y, u, rest, b, h₁, h₂⟩ := h
  refine ⟨x, y, u, rest, b, h₁, ?_⟩
  rwa [show treeCalls (new ++ n₂) = treeCalls new ++ treeCalls n₂ from List.filterMap_append,
    ← List.append_assoc]

private theorem logsAs_and {α : Type} {g : ZkComp α} {P Q : α → ZkLog → Prop} (hP : LogsAs g P)
    (hQ : LogsAs g Q) : LogsAs g fun a new ↦ P a new ∧ Q a new := fun t L z hz ↦ by
  obtain ⟨n₁, h₁, hp⟩ := hP t L z hz
  obtain ⟨n₂, h₂, hq⟩ := hQ t L z hz
  obtain rfl : n₁ = n₂ := List.append_cancel_left (h₁.symm.trans h₂)
  exact ⟨n₁, h₁, hp, hq⟩

/-- **The full game and its cut before leaf `v` of tree `i`**, the games of `CutNextInstall`. -/
private theorem cutNextRuns_game (adversary : ZeroKnowledgeAdversary) (i v : ℕ)
    (choice : CompletenessChoice) (state : adversary.State) {level next : Level}
    {more : List Level}
    (hl : Model.zkLevels choice.shape.n choice.shape.logInvRate = level :: next :: more)
    (hgood : choice.shape.Valid) :
    CutNextRuns (do
        let r ← toZkComp (Model.Prover.sampleCommitRandomness choice.shape).toComp
        let commit ← zkCommit choice.shape choice.words r
        let (point, state) ←
          toZkComp (adversary.choosePoint choice state (commit.map (·.1.commitment)))
        let proof ← match commit with
          | none => pure none
          | some (committed, edges) => do
            let coins ← toZkComp (Model.Prover.sampleProveRandomness choice.shape).toComp
            zkOpen committed edges point coins (2 ^ 25)
        let bit ← toZkComp (adversary.distinguish state proof)
        pure (bit, choice.shape) : ZkComp (Bool × Shape))
      (do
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
          ZkComp ((Bool × Shape) × List Ev × Bool))
      (fun t ↦ t.2.2 = true) (GameNext choice.shape i v []) := by
  refine CutNextRuns.shared (logsAs_and (LogsAs.toZkComp_coins _) (LogsAs.toZkComp _))
    fun r new₀ ⟨hr, h₀⟩ ↦ ?_
  refine CutNextRuns.shared (zkCommit_edges (rest := next :: more) hl _ _ hgood)
    fun commit new₁ ⟨calls, h₁, hshape, hcommit⟩ ↦ ?_
  refine CutNextRuns.mono (Q := GameNext choice.shape i v calls.flatten) ?_ fun n₂ n₁ h ↦
    gameNext_append (by rw [h₀.1, List.nil_append]; exact gameNext_append (by rwa [h₁]))
  refine CutNextRuns.shared (LogsAs.toZkComp _) fun ps new₂ h₂ ↦
    (?_ : CutNextRuns _ _ _ _).mono fun n₂ n₁ h ↦ gameNext_append (by rwa [h₂.1, List.append_nil])
  obtain ⟨point, state'⟩ := ps
  dsimp only
  rcases commit with _ | ⟨committed, edges⟩
  · simp only [pure_bind, Bool.false_eq_true, ite_false]
    exact CutNextRuns.of_not _ (((LogsAs.toZkComp _).bind fun _ ↦ LogsAs.pure _).mono
      fun _ _ ⟨_, _, _, _, _, hb, _⟩ ↦ by simp [hb])
  obtain ⟨hw, hrand, hheight, hword, hedges⟩ := hcommit _ rfl
  dsimp only at hw hrand hheight hword hedges
  refine CutNextRuns.shared (logsAs_and (LogsAs.toZkComp_coins _) (LogsAs.toZkComp _))
    fun levels new₃ ⟨hlev, h₃⟩ ↦ ?_
  have hx : (committed.randomness, levels) ∈ support (honestCoins choice.shape) := by
    simp only [honestCoins, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff]
    exact ⟨r, hrand ▸ hr, levels, hlev, by rw [hrand]⟩
  have hopen := cutNextRuns_zkOpenCut hl hgood i v committed edges point levels (2 ^ 25)
    hheight
    (by rw [hword, hw, hrand]) hx ⟨by rw [hedges, List.length_map, hshape.1, hheight],
      fun c hc ↦ ?_⟩
  · refine (hopen.post _ (fun t ↦ ?_)
      fun _ _ m hn ↦ nextInstall_append m hn).mono ?_
    · split
      · next ht => exact (LogsAs.pure _).mono fun _ _ ⟨_, hn⟩ _ ↦ ⟨ht, hn⟩
      · exact ((LogsAs.toZkComp _).bind fun _ ↦ LogsAs.pure _).mono
          fun _ _ ⟨_, _, _, _, _, hb, _⟩ hs ↦ by simp [hb] at hs
    rintro n₂ n₁ ⟨T, x, y, u, rest, hT, hsh, hxy, rfl⟩
    refine gameNext_append ⟨x, y, u, rest, 0, rfl, ?_⟩
    have hshape' : List.Forall₂ (fun t s ↦ t.length = 2 ^ s.1 ∧ ∀ c ∈ t, c.length = s.2)
        (calls :: T) ((treeShapes choice.shape).take (calls :: T).length) := by
      rw [treeShapes_eq, ← List.map_take]
      refine List.forall₂_map_right_iff.mpr ?_
      simp only [gameShapes, hl, List.length_cons, List.take_succ_cons]
      exact .cons hshape hsh
    rw [h₃.1, List.append_nil, hT, show calls.flatten ++ (T.map List.flatten).flatten =
      ((calls :: T).map List.flatten).flatten by simp, treeCallAt_flatten hshape', ← hxy]
    simp [treesOfCommits, hedges]
  · rw [hedges] at hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    rw [ne_eq, List.reverse_eq_nil_iff, ← List.length_eq_zero_iff, hshape.2 c' hc']
    exact Nat.succ_ne_zero _

/-- **After a stopped cut the full game installs leaf `v`** (`CutNextInstall`). -/
theorem cutNextInstall : CutNextInstall := by
  intro adversary i v choice state level next more hl hgood s hs z₁ hz₁ z₂ hz₂ hstop hpre
  obtain ⟨n₂, n₁, e₂, e₁, x, y, u, rest, b, rfl, hb⟩ := cutNextRuns_game adversary i v choice
    state hl hgood s z₁ z₂ hz₁ hz₂ hstop ⟨z₁.2.2, List.prefix_refl _, hpre⟩
  refine ⟨x, y, u, rest, b, by rw [e₁, e₂], ?_⟩
  rwa [e₂, show treeCalls (s.2 ++ n₂) = treeCalls s.2 ++ treeCalls n₂ from
    List.filterMap_append, hs]

end

end LeanPcs.Zk
