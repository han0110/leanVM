/-
  LeanPcs.Zk.Record.DrivenBirth

  The law of the log before the birth of a tree in the run driven by a history.
-/

module

public import LeanPcs.Zk.Record.Driven

/-!
# The log before the birth of a tree in the driven run

* `BirthSim`: `PubSim` with the count of the tree calls so far. Two tree calls with two inputs
  come only from the tree call of index `k` on.
* `BirthSim.evalDistEq`: two such computations give one law of their results, of the log
  without coins up to the tree call of index `k` and of the count of the tree calls.
* `birthSim_zkDrivenRun`: before the commitment of index `i`, the two driven runs commit the same
  words, with the tree calls of `treeShapes`. From the commitment of index `i` on, `PubSim`.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Prover LeanPcs
  LeanPcs.Prover LeanPcs.RpmVcv OracleComp OracleSpec Common
open scoped ENNReal

@[expose] public section


/-! ## The log before a tree call -/

/-- **The log before tree call `m` of a log `B ++ l`**: that of `B` if `B` holds tree call `m`,
else `B` and the log of `l` before its remaining tree calls. -/
theorem beforeReserve_append : ∀ (m : ℕ) (B l : ZkLog),
    beforeReserve m (B ++ l) = if m < (treeCalls B).length then beforeReserve m B
      else B ++ beforeReserve (m - (treeCalls B).length) l
  | m, [], l => by simp [treeCalls]
  | m, ⟨op, a⟩ :: B, l => by
    have ih := beforeReserve_append m B l
    rcases op with _ | _ | x | _
    · rw [show treeCalls (⟨.coin _, a⟩ :: B) = treeCalls B from rfl]
      simp only [List.cons_append, beforeReserve, ih]
      split <;> rfl
    · rw [show treeCalls (⟨.call _, a⟩ :: B) = treeCalls B from rfl]
      simp only [List.cons_append, beforeReserve, ih]
      split <;> rfl
    · rw [show treeCalls (⟨.reserve x, a⟩ :: B) = (x, a) :: treeCalls B from rfl]
      rcases m with _ | m
      · simp [beforeReserve]
      · simp only [List.cons_append, beforeReserve, Nat.add_one_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, beforeReserve_append m B l, List.length_cons,
          Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
        split <;> rfl
    · rw [show treeCalls (⟨.install _ _, a⟩ :: B) = treeCalls B from rfl]
      simp only [List.cons_append, beforeReserve, ih]
      split <;> rfl

/-! ## Two computations with hidden inputs from a tree call on -/

/-- **Two computations that the log before tree call `k` does not tell apart**: `PubSim` with
the count `c` of the tree calls so far, where two tree calls have one input before tree call
`k`. At the end, `R c I` relates the two results. -/
inductive BirthSim {α β : Type} (k : ℕ)
    (R : ℕ → List (KeccakState × KeccakState) → α → β → Prop) :
    ℕ → List (KeccakState × KeccakState) → ZkComp α → ZkComp β → Prop
  | pure {c : ℕ} {I : List (KeccakState × KeccakState)} {a : α} {b : β} : R c I a b →
      BirthSim k R c I (Pure.pure a) (Pure.pure b)
  | step {c : ℕ} {I : List (KeccakState × KeccakState)} (op : EdgeOp KeccakState)
      {k₁ : op.Answer → ZkComp α} {k₂ : op.Answer → ZkComp β} :
      (∀ x, op ≠ .reserve x) → (∀ x y, op = .install x y → (x, y) ∈ I) →
      (∀ a, BirthSim k R c I (k₁ a) (k₂ a)) →
        BirthSim k R c I (zkAsk op >>= k₁) (zkAsk op >>= k₂)
  | reserve {c : ℕ} {I : List (KeccakState × KeccakState)} (x₁ x₂ : KeccakState)
      {k₁ : KeccakState → ZkComp α} {k₂ : KeccakState → ZkComp β} : (c < k → x₁ = x₂) →
      (∀ y, BirthSim k R (c + 1) (if x₁ = x₂ then (x₁, y) :: I else I) (k₁ y) (k₂ y)) →
      BirthSim k R c I (zkAsk (.reserve x₁) >>= k₁) (zkAsk (.reserve x₂) >>= k₂)

namespace BirthSim

variable {α β γ δ : Type} {k : ℕ}

/-- **Two related binds**: related first parts, then related continuations at related results. -/
theorem bind {R : ℕ → List (KeccakState × KeccakState) → α → β → Prop}
    {R' : ℕ → List (KeccakState × KeccakState) → γ → δ → Prop} {c : ℕ}
    {I : List (KeccakState × KeccakState)} {g₁ : ZkComp α} {g₂ : ZkComp β}
    (h : BirthSim k R c I g₁ g₂) {f₁ : α → ZkComp γ} {f₂ : β → ZkComp δ}
    (hf : ∀ c' I' a b, R c' I' a b → BirthSim k R' c' I' (f₁ a) (f₂ b)) :
    BirthSim k R' c I (g₁ >>= f₁) (g₂ >>= f₂) := by
  induction h with
  | pure hr => simpa only [pure_bind] using hf _ _ _ _ hr
  | step op hres hins _ ih =>
    rw [bind_assoc, bind_assoc]
    exact .step op hres hins fun a ↦ ih a
  | reserve x₁ x₂ hx _ ih =>
    rw [bind_assoc, bind_assoc]
    exact .reserve x₁ x₂ hx fun y ↦ ih y

/-- A simulation along `R` is one along every relation that `R` implies. -/
theorem mono {R R' : ℕ → List (KeccakState × KeccakState) → α → β → Prop} {c : ℕ}
    {I : List (KeccakState × KeccakState)} {g₁ : ZkComp α} {g₂ : ZkComp β}
    (h : BirthSim k R c I g₁ g₂) (hR : ∀ c I a b, R c I a b → R' c I a b) :
    BirthSim k R' c I g₁ g₂ := by
  induction h with
  | pure hr => exact .pure (hR _ _ _ _ hr)
  | step op hres hins _ ih => exact .step op hres hins ih
  | reserve x₁ x₂ hx _ ih => exact .reserve x₁ x₂ hx ih

/-- **`PubSim` from tree call `k` on.** -/
theorem of_pubSim {R : List (KeccakState × KeccakState) → α → β → Prop}
    {I : List (KeccakState × KeccakState)} {g₁ : ZkComp α} {g₂ : ZkComp β}
    (h : PubSim R I g₁ g₂) : ∀ {c : ℕ}, k ≤ c → BirthSim k (fun _ I' a b ↦ R I' a b) c I g₁ g₂ := by
  induction h with
  | pure hr => exact fun _ ↦ .pure hr
  | step op hres hins _ ih => exact fun hc ↦ .step op hres hins fun a ↦ ih a hc
  | reserve x₁ x₂ _ ih =>
    exact fun hc ↦ .reserve x₁ x₂ (fun _ ↦ by omega) fun y ↦ ih y (by omega)

/-- One operation and a continuation determine both. -/
private theorem zkAsk_bind_inj {op₁ op₂ : EdgeOp KeccakState} {k₁ : op₁.Answer → ZkComp α}
    {k₂ : op₂.Answer → ZkComp α} (h : zkAsk op₁ >>= k₁ = zkAsk op₂ >>= k₂) :
    op₁ = op₂ ∧ k₁ ≍ k₂ := by
  change OracleComp.queryBind (spec := edgeSpec KeccakState) op₁ k₁ =
    OracleComp.queryBind (spec := edgeSpec KeccakState) op₂ k₂ at h
  unfold OracleComp.queryBind at h
  injection h with h1 h2
  exact ⟨h1, h2⟩

/-- **`PubSim` of a computation and itself**: each tree call has one input, so the count grows
with the list of edges. -/
theorem of_eq {R : List (KeccakState × KeccakState) → α → α → Prop} {c₀ : ℕ}
    {I₀ I : List (KeccakState × KeccakState)} {g₁ g₂ : ZkComp α} (h : PubSim R I g₁ g₂) :
    ∀ {c : ℕ}, c + I₀.length = c₀ + I.length → g₁ = g₂ →
      BirthSim k (fun c' I' a b ↦ R I' a b ∧ c' + I₀.length = c₀ + I'.length) c I g₁ g₂ := by
  induction h with
  | pure hr => exact fun hc _ ↦ .pure ⟨hr, hc⟩
  | step op hres hins _ ih =>
    intro c hc hg
    obtain ⟨-, hk⟩ := zkAsk_bind_inj hg
    exact .step op hres hins fun a ↦ ih a hc (congrFun (eq_of_heq hk) a)
  | reserve x₁ x₂ _ ih =>
    intro c hc hg
    obtain ⟨hx, hk⟩ := zkAsk_bind_inj hg
    cases hx
    refine .reserve x₁ x₁ (fun _ ↦ rfl) fun y ↦ ?_
    have := ih y (c := c + 1) (by simp only [↓reduceIte, List.length_cons]; omega)
      (congrFun (eq_of_heq hk) y)
    simpa only [↓reduceIte] using this

/-- **A computation of coins and ordinary calls** and itself, with no tree call. -/
theorem of_callsOnly {g : ZkComp α} (h : CallsOnly g) (c : ℕ)
    (I : List (KeccakState × KeccakState)) :
    BirthSim k (fun c' I' a b ↦ c' = c ∧ I' = I ∧ a = b) c I g g :=
  (BirthSim.of_eq (h I) (c₀ := c) (I₀ := I) rfl rfl).mono fun c' I' a b ⟨⟨hI, hab⟩, hc⟩ ↦
    ⟨by subst hI; omega, hI, hab⟩

/-- **The core**: two computations that the log before tree call `k` does not tell apart, run
from two such tables, two logs of `c` tree calls with one log without coins up to tree call `k`,
and one log without coins while `c ≤ k`, have one law of their results (through `f₁`, `f₂`), of
the log without coins up to tree call `k` and of the count of the tree calls. -/
theorem evalDistEq {R : ℕ → List (KeccakState × KeccakState) → α → β → Prop} {c : ℕ}
    {I : List (KeccakState × KeccakState)} {g₁ : ZkComp α} {g₂ : ZkComp β}
    (h : BirthSim k R c I g₁ g₂) (f₁ : α → γ) (f₂ : β → γ)
    (hf : ∀ c I a b, R c I a b → f₁ a = f₂ b) :
    ∀ {t₁ t₂ : Table KeccakState} {L₁ L₂ : ZkLog}, TabRel I t₁ t₂ →
      (treeCalls L₁).length = c → (treeCalls L₂).length = c →
      (c ≤ k → birthLog L₁ = birthLog L₂) →
      beforeReserve k (birthLog L₁) = beforeReserve k (birthLog L₂) →
      (fun z ↦ (f₁ z.1, beforeReserve k (birthLog z.2.2), (treeCalls z.2.2).length)) <$>
          (simulateQ logImpl g₁).run (t₁, L₁) =ᵈ
        (fun z ↦ (f₂ z.1, beforeReserve k (birthLog z.2.2), (treeCalls z.2.2).length)) <$>
          (simulateQ logImpl g₂).run (t₂, L₂) := by
  induction h with
  | pure hr =>
    intro t₁ t₂ L₁ L₂ _ hc₁ hc₂ _ hL
    simp only [simulateQ_pure, StateT.run_pure, map_pure, hf _ _ _ _ hr, hL, hc₁, hc₂]
    exact EvalDistEq.rfl
  | @step c I op k₁ k₂ hres hins _ ih =>
    intro t₁ t₂ L₁ L₂ ht hc₁ hc₂ hle hL
    rw [run_zkAsk_bind, run_zkAsk_bind, map_bind, map_bind]
    refine couples_step ht op hres hins _ _ _ fun z₁ z₂ ⟨hz, ht'⟩ ↦ ?_
    obtain ⟨a, t₁'⟩ := z₁
    obtain ⟨b, t₂'⟩ := z₂
    dsimp only at hz ht' ⊢
    subst hz
    have hn : treeCalls [(⟨op, a⟩ : (op : EdgeOp KeccakState) × op.Answer)] = [] := by
      rcases op with _ | _ | x | _
      · rfl
      · rfl
      · exact absurd rfl (hres x)
      · rfl
    have hcount : ∀ L : ZkLog, (treeCalls (L ++ [⟨op, a⟩])).length = (treeCalls L).length :=
      fun L ↦ by
        simp only [treeCalls, List.filterMap_eq_nil_iff, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq, List.filterMap_append, List.length_append, Nat.add_eq_left,
          List.length_eq_zero_iff] at hn ⊢
        simp [hn]
    refine ih a ht' (by rw [hcount, hc₁]) (by rw [hcount, hc₂]) (fun hck ↦ by
      rw [birthLog_append, birthLog_append, hle hck]) ?_
    rw [birthLog_append, birthLog_append]
    by_cases hck : c ≤ k
    · rw [hle hck]
    · rw [beforeReserve_append, beforeReserve_append, treeCalls_birthLog, treeCalls_birthLog,
        hc₁, hc₂, ite_eq_left (by omega), ite_eq_left (by omega), hL]
  | @reserve c I x₁ x₂ k₁ k₂ hx _ ih =>
    intro t₁ t₂ L₁ L₂ ht hc₁ hc₂ hle hL
    rw [run_zkAsk_bind, run_zkAsk_bind, map_bind, map_bind]
    refine couples_reserve ht x₁ x₂ _ _ _ fun z₁ z₂ ⟨hz, ht'⟩ ↦ ?_
    obtain ⟨a, t₁'⟩ := z₁
    obtain ⟨b, t₂'⟩ := z₂
    dsimp only at hz ht' ⊢
    subst hz
    have hcount : ∀ (L : ZkLog) (x : KeccakState),
        (treeCalls (L ++ [⟨.reserve x, a⟩])).length = (treeCalls L).length + 1 :=
      fun L x ↦ by simp [treeCalls, List.filterMap_append]
    refine ih a ht' (by rw [hcount, hc₁]) (by rw [hcount, hc₂]) (fun hck ↦ ?_) ?_
    · rw [birthLog_append, birthLog_append, hle (by omega), hx (by omega)]
    · rw [birthLog_append, birthLog_append, beforeReserve_append, beforeReserve_append,
        treeCalls_birthLog, treeCalls_birthLog, hc₁, hc₂]
      rcases Nat.lt_trichotomy c k with hck | rfl | hck
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), hle hck.le, hx hck]
      · simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, birthLog, List.filter_cons,
          List.filter_nil, beforeReserve, List.append_nil]
        exact hle le_rfl
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), hL]

end BirthSim

/-! ## The tree of the same word -/

/-- **The absorption of one data**: `n + 1` tree calls, each with one input. -/
private theorem birthSim_absorbWith {k : ℕ} : ∀ (n : ℕ) (s : KeccakState) (d : List UInt8)
    (l I : List (KeccakState × KeccakState)) (c : ℕ),
    BirthSim k (fun c' I' r₁ r₂ ↦ r₁ = r₂ ∧ c' = c + (n + 1) ∧ (∀ e ∈ I, e ∈ I') ∧
        ∀ e ∈ r₁.2, e ∈ l ∨ e ∈ I') c I ((absorbWith reserveLogged n s d).run l)
      ((absorbWith reserveLogged n s d).run l)
  | 0, s, d, l, I, c => by
    simp only [absorbWith, absorbBlockWith, run_reserveLogged_eq]
    refine .reserve _ _ (fun _ ↦ rfl) fun y ↦ ?_
    simp only [↓reduceIte]
    exact .pure ⟨rfl, rfl, fun e he ↦ List.mem_cons_of_mem _ he, fun e he ↦ by
      rcases List.mem_cons.mp he with rfl | he
      · exact .inr List.mem_cons_self
      · exact .inl he⟩
  | n + 1, s, d, l, I, c => by
    simp only [absorbWith, absorbBlockWith, StateT.run_bind, run_reserveLogged_eq,
      bind_assoc, pure_bind]
    refine .reserve _ _ (fun _ ↦ rfl) fun y ↦ ?_
    simp only [↓reduceIte]
    refine (birthSim_absorbWith n _ (d.drop rate) _ _ (c + 1)).mono
      fun c' I' r₁ r₂ ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, by omega, fun e he ↦
        h3 e (List.mem_cons_of_mem _ he), fun e he ↦ ?_⟩
    rcases h4 e he with he | he
    · rcases List.mem_cons.mp he with rfl | he
      · exact .inr (h3 _ List.mem_cons_self)
      · exact .inl he
    · exact .inr he

/-- **The leaves of one word** at the positions `l`, `N` tree calls each. -/
private theorem birthSim_leaves {k : ℕ} (word : Word) (N : ℕ) : ∀ (l : List ℕ),
    (∀ v ∈ l, ((word v).flatMap K.toBytes).length / rate + 1 = N) →
    ∀ (I : List (KeccakState × KeccakState)) (c : ℕ),
    BirthSim k (fun c' I' (bs₁ bs₂ : List (Digest256 × List (KeccakState × KeccakState))) ↦
        bs₁ = bs₂ ∧ c' = c + l.length * N ∧ (∀ e ∈ I, e ∈ I') ∧
        ∀ b ∈ bs₁, ∀ e ∈ b.2, e ∈ I') c I
      (l.mapM fun v ↦ (KeccakHash.keccak256With reserveLogged ((word v).flatMap K.toBytes)).run [])
      (l.mapM fun v ↦ (KeccakHash.keccak256With reserveLogged ((word v).flatMap K.toBytes)).run [])
  | [], _, I, c => .pure ⟨rfl, by simp, fun _ h ↦ h, by simp⟩
  | v :: l, hN, I, c => by
    rw [List.mapM_cons]
    simp only [KeccakHash.keccak256With, StateT.run_bind, StateT.run_pure, bind_assoc]
    refine (birthSim_absorbWith _ _ _ [] I c).bind fun c' I' r₁ r₂ ⟨h1, h2, h3, h4⟩ ↦ ?_
    subst h1
    simp only [pure_bind]
    refine (birthSim_leaves word N l (fun v hv ↦ hN v (List.mem_cons_of_mem _ hv)) I' c').bind
      fun c'' I'' bs₁ bs₂ ⟨h5, h6, h7, h8⟩ ↦ .pure ⟨by rw [h5], ?_, fun e he ↦ h7 e (h3 e he), ?_⟩
    · rw [h6, h2, ← hN v List.mem_cons_self, List.length_cons]
      ring
    · intro b hb e he
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h7 e ((h4 e he).resolve_left List.not_mem_nil)
      · exact h8 b hb e he

/-- **The tree of one word**, `2 ^ height` leaves of `N` tree calls each, with one input. -/
theorem birthSim_reservedTree {k : ℕ} (height N : ℕ) (word : Word)
    (hN : ∀ v < 2 ^ height, 8 * (word v).length / rate + 1 = N)
    (I : List (KeccakState × KeccakState)) (c : ℕ) :
    BirthSim k (fun c' I' p₁ p₂ ↦ p₁ = p₂ ∧ c' = c + 2 ^ height * N ∧ (∀ e ∈ I, e ∈ I') ∧
        p₁.1.height = height ∧ p₁.1.word = word ∧ ∀ v, ∀ e ∈ p₁.2.getD v [], e ∈ I') c I
      (reservedTree height word) (reservedTree height word) := by
  unfold reservedTree
  refine (birthSim_leaves word N _ (fun v hv ↦ by
    rw [length_flatMap_toBytes]; exact hN v (List.mem_range.mp hv)) I c).bind
    fun c' I' bs₁ bs₂ ⟨h1, h2, h3, h4⟩ ↦ ?_
  subst h1
  refine (BirthSim.of_callsOnly (CallsOnly.levelsM_zkCall _ _) c' I').bind
    fun c'' I'' a b ⟨hc, hI, hab⟩ ↦ ?_
  subst hc hI hab
  refine .pure ⟨rfl, by rw [h2, List.length_range], h3, rfl, rfl, fun v e he ↦ ?_⟩
  rcases Nat.lt_or_ge v (bs₁.map Prod.snd).length with hv | hv
  · rw [List.getD_eq_getElem _ _ hv, List.getElem_map] at he
    exact h4 _ (List.getElem_mem _) e he
  · rw [List.getD_eq_default _ _ hv] at he
    simp at he

/-! ## The driven run before the birth of tree `i` -/

/-- The first tree call of tree `m + 1` comes after the `2 ^ height` leaves of tree `m`. -/
private theorem treeCallIndex_succ {shape : Shape} {m : ℕ} {levels : List Level}
    (hlev : Model.zkLevels shape.n shape.logInvRate = levels)
    {L : Level} (hm : levels[m]? = some L) :
    treeCallIndex shape (m + 1) 0 0 =
      treeCallIndex shape m 0 0 + 2 ^ L.logDomain * (8 * leafWords levels m L / rate + 1) := by
  have hi : (treeShapes shape)[m]? = some (L.logDomain, 8 * leafWords levels m L / rate + 1) := by
    simp [treeShapes, hlev, List.getElem?_zipIdx, hm]
  simp only [treeCallIndex, List.take_add_one, hi, Option.toList_some, List.map_append,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_mul,
    add_zero]

/-- `zkInstall` reads the edges of the leaves below the tree size only. -/
private theorem zkInstall_congr (height : ℕ) {E₁ E₂ : List (List (KeccakState × KeccakState))}
    (hE : ∀ v < 2 ^ height, E₁.getD v [] = E₂.getD v []) (ps : List ℕ) :
    zkInstall height E₂ ps = zkInstall height E₁ ps := by
  unfold zkInstall
  have key : ∀ l : List ℕ, (∀ v ∈ l, v < 2 ^ height) →
      (l.forM fun v ↦ (E₂.getD v []).reverse.forM fun (x, y) ↦ discard (zkAsk (.install x y))) =
        l.forM fun v ↦ (E₁.getD v []).reverse.forM fun (x, y) ↦ discard (zkAsk (.install x y)) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons v l ih =>
      simp only [List.forM, hE v (hl v List.mem_cons_self),
        ih fun w hw ↦ hl w (List.mem_cons_of_mem _ hw)]
  refine key _ fun v hv ↦ ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hv)
  exact Nat.mod_lt _ (by positivity)

/-- **Two driven runs before the commitment of index `i`**: the same words on the trees before
it, so the same tree calls, as many as `treeShapes` gives; from it on, `PubSim`. -/
theorem birthSim_zkDrivenRun {shape : Shape} {i : ℕ} {levels : List Level}
    (hlev : Model.zkLevels shape.n shape.logInvRate = levels) (stop : List E → Bool) (fuel : ℕ)
    {W₁ W₂ : ℕ → Word} (hW : ∀ m v, (W₁ m v).length = (W₂ m v).length)
    (hshape : ∀ m (Lm : Level), levels[m]? = some Lm → ∀ v < 2 ^ Lm.logDomain,
      (W₁ m v).length = leafWords levels m Lm)
    (heq : ∀ m < i, W₁ m = W₂ m) {α : Type} :
    ∀ (P : PcsProgram α) (H : List Ev) (sp : Sponge) (samples : List E)
      (cs₁ cs₂ : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ))
      (I : List (KeccakState × KeccakState)), cs₁.length = cs₂.length → cs₁.length ≤ i →
      CommitShapes (levelShapes (levels.drop cs₁.length)) P →
      (∀ m c₁ c₂, cs₁[m]? = some c₁ → cs₂[m]? = some c₂ →
        c₁.2 = c₂.2 ∧ TreeRel c₁.1.1.height (W₁ m) (W₂ m) I c₁.1 c₂.1) →
      (∀ p ∈ openedAlong stop i none P H samples (cs₁.map (·.1.1.height)), ∀ q ∈ p.2,
        W₁ p.1 q = W₂ p.1 q) →
      BirthSim (treeCallIndex shape i 0 0) (fun _ _ a b ↦ a.2 = b.2)
        (treeCallIndex shape cs₁.length 0 0) I (zkDrivenRun i none stop fuel W₁ P H sp samples cs₁)
        (zkDrivenRun i none stop fuel W₂ P H sp samples cs₂)
  | .ret _, _, _, _, _, _, _, _, _, _, _, _ => .pure rfl
  | .fail, _, _, _, _, _, _, _, _, _, _, _ => .pure rfl
  | .read k, H, sp, samples, cs₁, cs₂, I, hlen, hi, hsh, hcs, hopen => by
    simp only [zkDrivenRun]
    refine (BirthSim.of_callsOnly (CallsOnly.absorb_zkCall _ _ _) _ I).bind
      fun c' I' a b ⟨hc, hI, hab⟩ ↦ ?_
    subst c' I' b
    exact (birthSim_zkDrivenRun hlev stop fuel hW hshape heq (k (readOf H)) H.tail a samples
      cs₁ cs₂ I hlen hi (hsh _) hcs hopen).bind fun _ _ r t h ↦ .pure (by rw [h])
  | .sample k, H, sp, samples, cs₁, cs₂, I, hlen, hi, hsh, hcs, hopen => by
    simp only [zkDrivenRun]
    refine (BirthSim.of_callsOnly (CallsOnly.squeeze_zkCall _) _ I).bind
      fun c' I' a b ⟨hc, hI, hab⟩ ↦ ?_
    subst c' I' b
    split
    · exact .pure rfl
    · rename_i hstop
      split
      · rename_i c H'
        split
        · rename_i hc
          subst hc
          simp only [openedAlong, hstop, Bool.false_eq_true, ↓reduceIte] at hopen
          exact (birthSim_zkDrivenRun hlev stop fuel hW hshape heq (k a.1) H' a.2
            (samples ++ [a.1]) cs₁ cs₂ I hlen hi (hsh _) hcs hopen).bind
            fun _ _ r t h ↦ .pure (by rw [h])
        · exact .pure rfl
      · exact .pure rfl
  | .grind bits k, H, sp, samples, cs₁, cs₂, I, hlen, hi, hsh, hcs, hopen => by
    simp only [zkDrivenRun]
    refine (BirthSim.of_callsOnly (CallsOnly.findNonceM_zkCall _ _ _) _ I).bind
      fun c' I' a b ⟨hc, hI, hab⟩ ↦ ?_
    subst c' I' b
    rcases a with _ | n
    · exact .pure rfl
    · refine (BirthSim.of_callsOnly (CallsOnly.absorbNonce_zkCall _ _) _ I).bind
        fun c' I' a b ⟨hc, hI, hab⟩ ↦ ?_
      subst c' I' b
      exact (birthSim_zkDrivenRun hlev stop fuel hW hshape heq k H a.2 samples cs₁ cs₂ I hlen
        hi hsh hcs hopen).bind fun _ _ r t h ↦ .pure (by rw [h])
  | .commit ht x row k, H, sp, samples, cs₁, cs₂, I, hlen, hi, hsh, hcs, hopen => by
    rcases Nat.lt_or_ge cs₁.length i with hlt | hge
    swap
    · have hci : cs₁.length = i := le_antisymm hi hge
      rw [hci]
      exact BirthSim.of_pubSim (pubSim_zkDrivenRun i none stop fuel hW (.commit ht x row k) H sp
        samples cs₁ cs₂ I hlen hcs hopen) le_rfl
    rcases hd : levels.drop cs₁.length with _ | ⟨L, rest⟩
    · rw [hd] at hsh
      exact hsh.elim
    rw [hd] at hsh
    obtain ⟨hs, hsh⟩ := hsh
    have hht : L.logDomain = ht := hs
    have hL : levels[cs₁.length]? = some L := by
      rw [← List.head?_drop, hd]
      rfl
    have hrest : levels.drop (cs₁.length + 1) = rest := by
      rw [← List.drop_drop, hd]
      rfl
    have hw : W₂ cs₁.length = W₁ cs₁.length := (heq _ hlt).symm
    simp only [zkDrivenRun, ← hlen, hw]
    refine (birthSim_reservedTree ht (8 * leafWords levels cs₁.length L / rate + 1)
      (W₁ cs₁.length) (fun v hv ↦ by rw [hshape _ L hL v (by rw [hht]; exact hv)]) I _).bind
      fun c' I' p₁ p₂ ⟨hp, hc, hI, hh, hword, hE⟩ ↦ ?_
    subst hp
    refine (BirthSim.of_callsOnly (CallsOnly.absorb_zkCall _ _ _) _ I').bind
      fun c'' I'' a b ⟨hc', hI', hab⟩ ↦ ?_
    subst c'' I'' b
    refine (BirthSim.of_callsOnly (CallsOnly.absorb_zkCall _ _ _) _ I').bind
      fun c'' I'' a' b ⟨hc', hI', hab⟩ ↦ ?_
    subst c'' I'' b
    have hc'' : c' = treeCallIndex shape (cs₁ ++ [(p₁, row)]).length 0 0 := by
      rw [hc, List.length_append, List.length_singleton, treeCallIndex_succ hlev hL, hht]
    rw [hc'']
    refine (birthSim_zkDrivenRun hlev stop fuel hW hshape heq k H a' samples
      (cs₁ ++ [(p₁, row)]) (cs₂ ++ [(p₁, row)]) I' (by simp [hlen]) (by simp; omega)
      (by rwa [List.length_append, List.length_singleton, hrest]) (fun m c₁ c₂ h₁ h₂ ↦ ?_)
      ?_).bind fun _ _ r t h ↦ .pure (by rw [h])
    · rcases Nat.lt_or_ge m cs₁.length with hm | hm
      · rw [List.getElem?_append_left hm] at h₁
        rw [List.getElem?_append_left (hlen ▸ hm)] at h₂
        obtain ⟨hrow, hrel⟩ := hcs m c₁ c₂ h₁ h₂
        exact ⟨hrow, hrel.mono hI⟩
      · rw [List.getElem?_append_right hm] at h₁
        rw [List.getElem?_append_right (hlen ▸ hm)] at h₂
        obtain ⟨hm', -⟩ := List.getElem?_eq_some_iff.mp h₁
        have hm'' : m = cs₁.length := by simp at hm'; omega
        subst hm''
        simp only [Nat.sub_self, ← hlen, List.getElem?_cons_zero, Option.some.injEq] at h₁ h₂
        subst h₁ h₂
        exact ⟨rfl, hh.symm ▸ ⟨hh, hh, rfl, hword, hword.trans (heq _ hlt), fun v _ _ ↦
          ⟨rfl, hE v⟩⟩⟩
    · simpa only [openedAlong, List.map_append, List.map_cons, List.map_nil, hh] using hopen
  | .query j ps _ k, H, sp, samples, cs₁, cs₂, I, hlen, hi, hsh, hcs, hopen => by
    rcases h₁ : cs₁[j]? with _ | ⟨⟨tree₁, edges₁⟩, row₁⟩
    · have h₂ : cs₂[j]? = none := by
        rw [List.getElem?_eq_none_iff, ← hlen]
        exact List.getElem?_eq_none_iff.mp h₁
      simp only [zkDrivenRun, h₁, h₂]
      exact .pure rfl
    · have hj₁ : j < cs₁.length := (List.getElem?_eq_some_iff.mp h₁).1
      obtain ⟨⟨⟨tree₂, edges₂⟩, row₂⟩, h₂⟩ : ∃ c₂, cs₂[j]? = some c₂ :=
        ⟨_, List.getElem?_eq_getElem (hlen ▸ hj₁)⟩
      obtain ⟨-, hT⟩ := hcs j _ _ h₁ h₂
      have hh : tree₂.height = tree₁.height := hT.2.1.trans hT.1.symm
      have hWj : W₁ j = W₂ j := heq j (by omega)
      have hE : ∀ v < 2 ^ tree₁.height, edges₁.getD v [] = edges₂.getD v [] ∧
          ∀ e ∈ edges₁.getD v [], e ∈ I := fun v hv ↦ hT.2.2.2.2.2 v hv (congrFun hWj v)
      have hs : (cs₁.map (·.1.1.height))[j]? = some tree₁.height := by simp [h₁]
      have hc : ¬(j = i ∧ (none : Option ℕ).all (· ∈ ps.map (· % 2 ^ tree₁.height))) :=
        fun h ↦ by omega
      simp only [openedAlong, hs] at hopen
      rw [ite_eq_right hc] at hopen
      simp only [zkDrivenRun, h₁, h₂, hh]
      rw [ite_eq_right hc, ite_eq_right hc, zkInstall_congr _ (fun v hv ↦ (hE v hv).1)]
      refine (BirthSim.of_eq (pubSim_zkInstall (W₁ := W₁ j) (W₂ := W₁ j) _
        (fun v hv _ ↦ ⟨rfl, (hE v hv).2⟩) (ps := ps) fun _ _ ↦ rfl) (c₀ := _) (I₀ := I) rfl
        rfl).bind fun c' I' _ _ ⟨hI, hc'⟩ ↦ ?_
      subst I'
      obtain rfl : c' = treeCallIndex shape cs₁.length 0 0 := by omega
      exact (birthSim_zkDrivenRun hlev stop fuel hW hshape heq (k (rowsOf H)) H.tail sp samples
        cs₁ cs₂ I hlen hi (hsh _) hcs fun p hp ↦ hopen p (List.mem_cons_of_mem _ hp)).bind
        fun _ _ r t h ↦ .pure (by rw [h])


end

end LeanPcs.Zk
