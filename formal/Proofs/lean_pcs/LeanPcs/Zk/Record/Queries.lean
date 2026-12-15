/-
  LeanPcs.Zk.Record.Queries

  The order and the positions of the queries of a cut run of the honest opening.
-/

module

public import LeanPcs.Zk.Record.Factor
import LeanPcs.ToMathlib.List

/-!
# The queries of a cut run

* `QueryWalk`: on a tape of challenges, a program opens commitment `k` as its opening number `k`,
  at the positions `pos k`, each below the size of its tree.
* `queryWalk_whirLevels`: `whirLevels` on every tape, at the positions of `tailAt`.
* `queryWalk_zkRunCut`: a run of `zkRunCut` on a program with that walk, on the tape of its
  history, holds at most `i` query events if it stopped at the cut, and does not open leaf `v` at
  the query of commitment `i` if it did not.
* `queriesByTree`, `queryPositions`: the two statements on the honest opening.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Prover LeanPcs
  LeanPcs.Prover LeanPcs.RpmVcv OracleComp OracleSpec Common
open scoped ENNReal

@[expose] public section

/-! ## The queries of a program on a tape -/

section Walk

variable (τ : ℕ → E) (pos : ℕ → List ℕ)

/-- **The walk of the queries of a stock program** on the tape `τ` from challenge `p`. Query
number `k` opens commitment `k` at the positions `pos k`, each below `2 ^ h` for the height `h` of
the commitment in `hs`. The result satisfies `post` with the next challenge, query and heights. -/
def StockQueryWalk {α : Type} (post : α → ℕ → ℕ → List ℕ → Prop) :
    ℕ → ℕ → List ℕ → VerifierProgram α → Prop
  | p, k, hs, .ret a => post a p k hs
  | _, _, _, .fail => True
  | p, k, hs, .read f => ∀ x, StockQueryWalk post p k hs (f x)
  | p, k, hs, .sample f => StockQueryWalk post (p + 1) k hs (f (τ p))
  | p, k, hs, .grind _ f => StockQueryWalk post p k hs f
  | p, k, hs, .commit ht _ _ f => StockQueryWalk post p k (hs ++ [ht]) f
  | p, k, hs, .query j ps f => j = k ∧ ps = pos k ∧ (∀ h, hs[j]? = some h → ∀ q ∈ ps, q < 2 ^ h) ∧
      ∀ rows, StockQueryWalk post p (k + 1) hs (f rows)

/-- **The walk of the queries of a program**: `StockQueryWalk` on `PcsProgram`. -/
def QueryWalk {α : Type} (post : α → ℕ → ℕ → List ℕ → Prop) :
    ℕ → ℕ → List ℕ → PcsProgram α → Prop
  | p, k, hs, .ret a => post a p k hs
  | _, _, _, .fail => True
  | p, k, hs, .read f => ∀ x, QueryWalk post p k hs (f x)
  | p, k, hs, .sample f => QueryWalk post (p + 1) k hs (f (τ p))
  | p, k, hs, .grind _ f => QueryWalk post p k hs f
  | p, k, hs, .commit ht _ _ f => QueryWalk post p k (hs ++ [ht]) f
  | p, k, hs, .query j ps _ f => j = k ∧ ps = pos k ∧
      (∀ h, hs[j]? = some h → ∀ q ∈ ps, q < 2 ^ h) ∧ ∀ rows, QueryWalk post p (k + 1) hs (f rows)

variable {τ pos} {α β : Type}

/-- The walk of a bind is the walk of its first part to results where the continuation walks. -/
theorem StockQueryWalk.bind {post : β → ℕ → ℕ → List ℕ → Prop} {F : α → VerifierProgram β} :
    ∀ {P : VerifierProgram α} {p k : ℕ} {hs : List ℕ},
    StockQueryWalk τ pos (fun a p k hs ↦ StockQueryWalk τ pos post p k hs (F a)) p k hs P →
      StockQueryWalk τ pos post p k hs (P >>= F)
  | .ret _, _, _, _, h => h
  | .fail, _, _, _, _ => trivial
  | .read f, _, _, _, h => fun x ↦ StockQueryWalk.bind (P := f x) (h x)
  | .sample f, p, _, _, h => StockQueryWalk.bind (P := f (τ p)) h
  | .grind _ f, _, _, _, h => StockQueryWalk.bind (P := f) h
  | .commit _ _ _ f, _, _, _, h => StockQueryWalk.bind (P := f) h
  | .query _ _ f, _, _, _, h => ⟨h.1, h.2.1, h.2.2.1, fun rows ↦ StockQueryWalk.bind (P := f rows)
      (h.2.2.2 rows)⟩

/-- The walk of a bind is the walk of its first part to results where the continuation walks. -/
theorem QueryWalk.bind {post : β → ℕ → ℕ → List ℕ → Prop} {F : α → PcsProgram β} :
    ∀ {P : PcsProgram α} {p k : ℕ} {hs : List ℕ},
    QueryWalk τ pos (fun a p k hs ↦ QueryWalk τ pos post p k hs (F a)) p k hs P →
      QueryWalk τ pos post p k hs (P >>= F)
  | .ret _, _, _, _, h => h
  | .fail, _, _, _, _ => trivial
  | .read f, _, _, _, h => fun x ↦ QueryWalk.bind (P := f x) (h x)
  | .sample f, p, _, _, h => QueryWalk.bind (P := f (τ p)) h
  | .grind _ f, _, _, _, h => QueryWalk.bind (P := f) h
  | .commit _ _ _ f, _, _, _, h => QueryWalk.bind (P := f) h
  | .query _ _ _ f, _, _, _, h => ⟨h.1, h.2.1, h.2.2.1, fun rows ↦ QueryWalk.bind (P := f rows)
      (h.2.2.2 rows)⟩

/-- A stock program walks as its lift. -/
theorem queryWalk_lift {post : α → ℕ → ℕ → List ℕ → Prop} :
    ∀ {V : VerifierProgram α} {p k : ℕ} {hs : List ℕ}, StockQueryWalk τ pos post p k hs V →
      QueryWalk τ pos post p k hs (PcsProgram.lift V)
  | .ret _, _, _, _, h => h
  | .fail, _, _, _, _ => trivial
  | .read f, _, _, _, h => fun x ↦ queryWalk_lift (V := f x) (h x)
  | .sample f, p, _, _, h => queryWalk_lift (V := f (τ p)) h
  | .grind _ f, _, _, _, h => queryWalk_lift (V := f) h
  | .commit _ _ _ f, _, _, _, h => queryWalk_lift (V := f) h
  | .query _ _ f, _, _, _, h => ⟨h.1, h.2.1, h.2.2.1, fun rows ↦ queryWalk_lift (V := f rows)
      (h.2.2.2 rows)⟩

private theorem queryWalk_of_onCoins {post : α → ℕ → ℕ → List ℕ → Prop} :
    ∀ {P : VerifierProgram α} {p k : ℕ} {hs : List ℕ} {b : α} {m : ℕ},
    onCoins τ P p = some (b, m) → post b (p + m) k hs → StockQueryWalk τ pos post p k hs P
  | .ret _, _, _, _, _, _, h, hp => by
    simp only [onCoins, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hp
  | .sample f, p, _, _, _, _, h, hp => by
    simp only [onCoins, Option.map_eq_some_iff] at h
    obtain ⟨⟨b', m'⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact queryWalk_of_onCoins (P := f (τ p)) h' (by rwa [Nat.add_right_comm, Nat.add_assoc])
  | .grind _ f, _, _, _, _, _, h, hp => queryWalk_of_onCoins (P := f) h hp
  | .fail, _, _, _, _, _, h, _ | .read _, _, _, _, _, _, h, _ | .commit _ _ _ _, _, _, _, _, _, h, _
  | .query _ _ _, _, _, _, _, _, h, _ => by simp [onCoins] at h

private theorem queryWalk_readScalar {post : E → ℕ → ℕ → List ℕ → Prop} {p k : ℕ} {hs : List ℕ}
    (h : ∀ x, post x p k hs) : StockQueryWalk τ pos post p k hs VerifierProgram.readScalar := h

private theorem queryWalk_sampleChallenge {post : E → ℕ → ℕ → List ℕ → Prop} {p k : ℕ}
    {hs : List ℕ} (h : post (τ p) (p + 1) k hs) :
    StockQueryWalk τ pos post p k hs VerifierProgram.sampleChallenge := h

private theorem queryWalk_readCommitment {post : Unit → ℕ → ℕ → List ℕ → Prop} {p k : ℕ}
    {hs : List ℕ} {height width row : ℕ} (h : post () p k (hs ++ [height])) :
    StockQueryWalk τ pos post p k hs (VerifierProgram.readCommitment height width row) := h

private theorem queryWalk_readScalars {post : List E → ℕ → ℕ → List ℕ → Prop} {p k : ℕ}
    {hs : List ℕ} (h : ∀ xs, post xs p k hs) :
    ∀ m, StockQueryWalk τ pos post p k hs (VerifierProgram.readScalars m)
  | 0 => h []
  | m + 1 => StockQueryWalk.bind (queryWalk_readScalar fun x ↦ StockQueryWalk.bind
      (queryWalk_readScalars (post := fun xs p k hs ↦ StockQueryWalk τ pos post p k hs
        (.ret (x :: xs))) (fun xs ↦ h (x :: xs)) m))

private theorem queryWalk_sampleChallenges {post : List E → ℕ → ℕ → List ℕ → Prop} {k : ℕ}
    {hs : List ℕ} : ∀ (m p : ℕ), (∀ xs, post xs (p + m) k hs) →
    StockQueryWalk τ pos post p k hs (VerifierProgram.sampleChallenges m)
  | 0, _, h => h []
  | m + 1, p, h => StockQueryWalk.bind (StockQueryWalk.bind (queryWalk_sampleChallenges m (p + 1)
      fun xs ↦ by rw [Nat.add_right_comm, Nat.add_assoc]; exact h (τ p :: xs)))

private theorem queryWalk_grindProofOfWork {post : Unit → ℕ → ℕ → List ℕ → Prop} {p k : ℕ}
    {hs : List ℕ} (bits : ℕ) (h : post () p k hs) :
    StockQueryWalk τ pos post p k hs (VerifierProgram.grindProofOfWork bits) := by
  rw [grindProofOfWork_eq]
  split <;> exact h

private theorem queryWalk_require {post : Unit → ℕ → ℕ → List ℕ → Prop} {p k : ℕ} {hs : List ℕ}
    (c : Prop) [Decidable c] (h : post () p k hs) :
    StockQueryWalk τ pos post p k hs (VerifierProgram.require c) := by
  unfold VerifierProgram.require
  split
  · exact h
  · trivial

private theorem queryWalk_sumcheck {post : List E × E → ℕ → ℕ → List ℕ → Prop} {k : ℕ} {hs : List ℕ}
    (count : ℕ) : ∀ (claim : E) (equalities : List (Option E)) (p : ℕ),
    (∀ a, post a (p + equalities.length) k hs) →
    StockQueryWalk τ pos post p k hs (sumcheck claim count equalities)
  | _, [], _, h => h _
  | claim, equality :: equalities, p, h => by
    refine StockQueryWalk.bind ?_
    rcases equality with _ | e
    · exact StockQueryWalk.bind (queryWalk_readScalar fun _ ↦ StockQueryWalk.bind
        (queryWalk_readScalars (fun _ ↦ StockQueryWalk.bind (queryWalk_sumcheck count _ equalities
          (p + 1) fun a ↦ by rw [Nat.add_right_comm, Nat.add_assoc]; exact h _)) _))
    · exact StockQueryWalk.bind (queryWalk_readScalars (fun _ ↦ StockQueryWalk.bind
        (queryWalk_sumcheck count _ equalities (p + 1) fun a ↦ by
          rw [Nat.add_right_comm, Nat.add_assoc]; exact h _)) _)

private theorem queryWalk_sampleQueries {post : List ℕ → ℕ → ℕ → List ℕ → Prop} {p k : ℕ}
    {hs : List ℕ} (level : Level)
    (h : post (positionsAt τ level p) (p + queryCoins level.logDomain level.queries
      level.queries) k hs) :
    StockQueryWalk τ pos post p k hs (sampleQueries level.logDomain level.queries) := by
  obtain ⟨qs, hqs⟩ := onCoins_sampleQueries_count τ level.logDomain level.queries p
  have hp : positionsAt τ level p = qs := by simp [positionsAt, hqs]
  exact queryWalk_of_onCoins hqs (hp ▸ h)

end Walk

/-- The positions of a level on the tape are below the size of its domain. -/
theorem lt_of_mem_positionsAt (τ : ℕ → E) (level : Level) (h1 : 1 ≤ level.logDomain)
    (h128 : level.logDomain ≤ 128) (p : ℕ) : ∀ q ∈ positionsAt τ level p,
    q < 2 ^ level.logDomain := fun q hq ↦ by
  obtain ⟨qs, hqs, -, hb⟩ := onCoins_sampleQueries τ h1 h128 level.queries p
  simp only [positionsAt, hqs, Option.map_some, Option.getD_some] at hq
  exact hb q hq

section Levels

variable {τ : ℕ → E} {pos : ℕ → List ℕ}

/-- **The queries of the rounds of a level**: none, and `1 + k` challenges from `p`. -/
private theorem queryWalk_rounds {post : Model.Folded → ℕ → ℕ → List ℕ → Prop} {p k : ℕ}
    {hs : List ℕ} (level : Level) (claimOf : E → Model.Claim)
    (h : ∀ a, post a (p + 1 + level.fold) k hs) :
    QueryWalk τ pos post p k hs (LeanPcs.Model.rounds level claimOf) := by
  unfold LeanPcs.Model.rounds
  refine QueryWalk.bind (queryWalk_lift (queryWalk_readScalar fun _ ↦ ?_))
  refine QueryWalk.bind (queryWalk_lift (queryWalk_sampleChallenge ?_))
  refine QueryWalk.bind (queryWalk_lift (queryWalk_sumcheck _ _ _ _ fun a ↦ ?_))
  obtain ⟨_, _⟩ := a
  rw [List.length_replicate]
  exact h _

/-- **The query of a code switch** opens commitment `k` at the positions after the challenges
`z` and `β` of the level. -/
private theorem queryWalk_codeSwitch {post : Model.Claim × List E → ℕ → ℕ → List ℕ → Prop} {p k : ℕ}
    {hs : List ℕ} (level next : Level) (folded : Model.Folded) (hk : hs[k]? = some level.logDomain)
    (hpos : pos k = positionsAt τ level (p + level.logLaneLen + level.padLen))
    (hb : ∀ q ∈ positionsAt τ level (p + level.logLaneLen + level.padLen),
      q < 2 ^ level.logDomain)
    (h : ∀ a, post a (p + level.logLaneLen + level.padLen +
      queryCoins level.logDomain level.queries level.queries + 1) (k + 1)
      (hs ++ [next.logDomain])) :
    QueryWalk τ pos post p k hs (LeanPcs.Model.codeSwitch k level next folded) := by
  have hlt : k < hs.length := (List.getElem?_eq_some_iff.1 hk).1
  unfold LeanPcs.Model.codeSwitch
  refine QueryWalk.bind (queryWalk_lift (queryWalk_readCommitment ?_))
  refine QueryWalk.bind (queryWalk_lift (queryWalk_sampleChallenges _ _ fun _ ↦ ?_))
  refine QueryWalk.bind (queryWalk_lift (queryWalk_sampleChallenges _ _ fun _ ↦ ?_))
  refine QueryWalk.bind (queryWalk_lift (queryWalk_readScalar fun _ ↦ ?_))
  refine QueryWalk.bind (queryWalk_lift (queryWalk_grindProofOfWork _ ?_))
  refine QueryWalk.bind (queryWalk_lift (queryWalk_sampleQueries level ?_))
  refine QueryWalk.bind (queryWalk_lift (queryWalk_sampleChallenge ?_))
  refine QueryWalk.bind ⟨rfl, hpos.symm, fun h' hh' ↦ ?_, fun _ ↦ h _⟩
  rw [List.getElem?_append_left hlt, hk] at hh'
  cases hh'
  exact hb

/-- **The query of the base case** opens commitment `k` at the positions after the challenge
`γ*`. -/
private theorem queryWalk_baseCase {post : Unit → ℕ → ℕ → List ℕ → Prop} {p k : ℕ}
    {hs : List ℕ} (level : Level) (folded : Model.Folded)
    (hk : hs[k]? = some level.logDomain) (hpos : pos k = positionsAt τ level (p + 1))
    (hb : ∀ q ∈ positionsAt τ level (p + 1), q < 2 ^ level.logDomain)
    (h : ∀ p', post () p' (k + 1) hs) :
    QueryWalk τ pos post p k hs (LeanPcs.Model.baseCase k level folded) := by
  unfold LeanPcs.Model.baseCase
  refine QueryWalk.bind (queryWalk_lift (queryWalk_readScalar fun _ ↦ ?_))
  refine QueryWalk.bind (queryWalk_lift (queryWalk_sampleChallenge ?_))
  refine QueryWalk.bind (queryWalk_lift (queryWalk_readScalars (fun _ ↦ ?_) _))
  refine QueryWalk.bind (queryWalk_lift (queryWalk_grindProofOfWork _ ?_))
  refine QueryWalk.bind (queryWalk_lift (queryWalk_sampleQueries level ?_))
  refine QueryWalk.bind (queryWalk_lift (queryWalk_sumcheck _ _ _ _ fun a ↦ ?_))
  obtain ⟨_, _⟩ := a
  refine QueryWalk.bind (queryWalk_lift (queryWalk_require _ ?_))
  refine QueryWalk.bind ⟨rfl, hpos.symm, fun h' hh' ↦ ?_, fun _ ↦ h _⟩
  rw [hk] at hh'
  cases hh'
  exact hb

end Levels

/-- **The queries of `whirLevels`** on the tape from challenge `p`. The query of the level
`index + j` is at the positions of depth `j` of `tailAt`. -/
theorem queryWalk_whirLevels (τ : ℕ → E) (pos : ℕ → List ℕ) :
    ∀ (rest : List Level) (index : ℕ) (level : Level) (claimOf : E → Model.Claim) (p : ℕ)
    (hs : List ℕ), (∀ l ∈ level :: rest, 1 ≤ l.logDomain ∧ l.logDomain ≤ 128) →
    hs.length = index + 1 → hs[index]? = some level.logDomain →
    (∀ j, pos (index + j) = positionsOf (tailAt τ (level :: rest) p).1
      (tailAt τ (level :: rest) p).2 j) →
    QueryWalk τ pos (fun _ _ _ _ ↦ True) p index hs
      (Model.whirLevels index (level :: rest) claimOf)
  | rest, index, level, claimOf, p, hs, hd, hlen, hh, hpos => by
    have hb := lt_of_mem_positionsAt τ level (hd level List.mem_cons_self).1
      (hd level List.mem_cons_self).2
    rcases rest with _ | ⟨next, more⟩
    · unfold Model.whirLevels
      dsimp only
      refine QueryWalk.bind (queryWalk_rounds level claimOf fun _ ↦ QueryWalk.bind
        (queryWalk_baseCase level _ hh ?_ (hb _) fun _ ↦ trivial))
      simpa [tailAt, lastAt, positionsOf] using hpos 0
    · unfold Model.whirLevels
      dsimp only
      refine QueryWalk.bind (queryWalk_rounds level claimOf fun _ ↦ QueryWalk.bind
        (queryWalk_codeSwitch level next _ hh ?_ (hb _) fun a ↦ ?_))
      · simpa [tailAt, switchAt, positionsOf, Nat.add_assoc] using hpos 0
      · obtain ⟨_, _⟩ := a
        refine QueryWalk.bind (queryWalk_whirLevels τ pos more (index + 1) next _ _ _
          (fun l hl ↦ hd l (List.mem_cons_of_mem _ hl)) (by simp [hlen]) (by simp [hlen])
          fun j ↦ ?_)
        rw [show index + 1 + j = index + (j + 1) by omega, hpos (j + 1)]
        simp [tailAt, switchAt, positionsOf, Nat.add_assoc]

/-! ## The queries of a cut run -/

/-- **The queries of a cut run** of a program with a walk, on the tape of its history from `p`.
A run that stopped at the cut, or a run with a cut before all installations that starts at most
at query `i`, holds at most `i - k` openings. A run with a cut before leaf `v` that did not stop
at the cut, on trees of the heights `hs`, holds at most `i - k` openings, or leaf `v` is not in
the positions of query `i`. -/
theorem queryWalk_zkRunCut (τ : ℕ → E) (pos : ℕ → List ℕ) (i : ℕ) (vo : Option ℕ)
    (stop : List E → Bool) (fuel : ℕ) {α β : Type} {post : α → ℕ → ℕ → List ℕ → Prop} :
    ∀ (P : PcsProgram α) (S : Option (Script β)) (sp : Sponge) (samples : List E)
    (cs : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ)) (p k : ℕ)
    (hs : List ℕ), QueryWalk τ pos post p k hs P →
    ∀ z ∈ support (zkRunCut i vo stop fuel P S sp samples cs),
    (∀ q, τ (p + q) = historyTape z.2.1 q) →
    ((z.2.2 = true ∨ vo = none ∧ k ≤ i) → k + queryCount z.2.1 ≤ i) ∧
    (List.Forall₂ (fun c h ↦ c.1.1.height = h) cs hs → ∀ v, vo = some v → z.2.2 = false →
      k ≤ i → k + queryCount z.2.1 ≤ i ∨ v ∉ pos i) := by
  intro P
  induction P with
  | ret a =>
    intro S sp samples cs p k hs _ z hz _
    simp only [zkRunCut, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp only [Bool.false_eq_true, false_or, queryCount, add_zero, and_imp, imp_self, implies_true,
      forall_const, true_and]
    omega
  | fail =>
    intro S sp samples cs p k hs _ z hz _
    simp only [zkRunCut, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp only [Bool.false_eq_true, false_or, queryCount, add_zero, and_imp, imp_self, implies_true,
      forall_const, true_and]
    omega
  | read f ih =>
    intro S sp samples cs p k hs hw z hz hτ
    simp only [zkRunCut, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨sp', -, r, hr, rfl⟩ := hz
    have := ih _ _ _ _ _ p k hs (hw _) r hr fun q ↦ by
      rw [hτ q]
      simp [historyTape, sampleValues]
    simpa [queryCount] using this
  | sample f ih =>
    intro S sp samples cs p k hs hw z hz hτ
    simp only [zkRunCut, mem_support_bind_iff] at hz
    obtain ⟨r, -, hz⟩ := hz
    split_ifs at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp only [Bool.false_eq_true, false_or, queryCount, add_zero, and_imp, imp_self,
        implies_true, forall_const, true_and]
      omega
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      have hr : τ p = r.1 := by simpa [historyTape, sampleValues] using hτ 0
      change QueryWalk τ pos post (p + 1) k hs (f (τ p)) at hw
      rw [hr] at hw
      have := ih r.1 _ _ _ _ (p + 1) k hs hw t ht fun q ↦ by
        rw [Nat.add_right_comm, Nat.add_assoc, hτ (q + 1)]
        simp [historyTape, sampleValues]
      simpa [queryCount] using this
  | grind bits f ih =>
    intro S sp samples cs p k hs hw z hz hτ
    simp only [zkRunCut, mem_support_bind_iff] at hz
    obtain ⟨o, -, hz⟩ := hz
    rcases o with _ | n
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp only [Bool.false_eq_true, false_or, queryCount, add_zero, and_imp, imp_self,
        implies_true, forall_const, true_and]
      omega
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨_, -, t, ht, rfl⟩ := hz
      exact ih _ _ _ _ p k hs hw t ht hτ
  | commit ht w row f ih =>
    intro S sp samples cs p k hs hw z hz hτ
    simp only [zkRunCut, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨te, hte, _, -, _, -, r, hr, rfl⟩ := hz
    have := ih _ _ _ _ p k (hs ++ [ht]) hw r hr hτ
    refine ⟨this.1, fun hF ↦ this.2 (List.rel_append hF (.cons ?_ .nil))⟩
    exact height_of_mem_reservedTree hte
  | query j ps c f ih =>
    intro S sp samples cs p k hs hw z hz hτ
    obtain ⟨rfl, rfl, hb, hw⟩ := hw
    cases hc : cs[j]? with
    | none =>
      simp only [zkRunCut, hc, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp only [Bool.false_eq_true, false_or, queryCount, add_zero, and_imp, imp_self,
        implies_true, forall_const, true_and]
      omega
    | some c =>
      obtain ⟨⟨tree, edges⟩, row⟩ := c
      simp only [zkRunCut, hc] at hz
      split_ifs at hz with hcut
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, -, rfl⟩ := hz
        simp only [true_or, queryCount, add_zero, forall_const, Bool.true_eq_false,
          IsEmpty.forall_iff, implies_true, and_true]
        omega
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, -, r, hr, rfl⟩ := hz
        have := ih _ _ _ _ _ p (j + 1) hs (hw _) r hr fun q ↦ by
          rw [hτ q]
          simp [historyTape, sampleValues]
        simp only [queryCount]
        refine ⟨fun h ↦ ?_, fun hF v hv hf hki ↦ ?_⟩
        · by_cases hk : j + 1 ≤ i
          · have := this.1 (h.imp id fun h' ↦ ⟨h'.1, hk⟩)
            omega
          · rcases h with h | ⟨rfl, hki⟩
            · have := this.1 (Or.inl h)
              omega
            · exact absurd ⟨by omega, rfl⟩ hcut
        · by_cases hk : j + 1 ≤ i
          · rcases this.2 hF v hv hf hk with h | h
            · exact Or.inl (by omega)
            · exact Or.inr h
          · refine Or.inr fun hvp ↦ hcut ⟨by omega, ?_⟩
            obtain ⟨h, hh, rfl⟩ := List.Forall₂.exists_getElem? hF hc
            subst hv
            have hj : j = i := by omega
            subst hj
            simp only [Option.all_some, decide_eq_true_eq]
            exact List.mem_map.2 ⟨v, hvp, Nat.mod_eq_of_lt (hb _ hh v hvp)⟩

/-! ## The queries of the honest opening -/

/-- **The queries come tree by tree**, `QueriesByTree`. -/
theorem queriesByTree : QueriesByTree := by
  intro shape hvalid level next more hl words claims c i vo fuel sp tree edges s z hz hcut
  have := (queryWalk_zkRunCut (historyTape z.1.2.1) _ i vo _ fuel _ _ sp [] _ 0 0 _
    (queryWalk_whirLevels _ _ _ 0 level _ 0 [level.logDomain]
      (fun l h ↦ domain_of_zkLevels hvalid (hl ▸ h)) rfl rfl fun j ↦ by
        rw [Nat.zero_add]) z.1
    (mem_support_of_mem_support_simulateQ_run logImpl _ s hz)
    fun q ↦ by rw [Nat.zero_add]).1 (hcut.imp id fun h ↦ ⟨h, Nat.zero_le i⟩)
  omega

/-- **The positions of the query of tree `i`**, `QueryPositions`. -/
theorem queryPositions : QueryPositions := by
  intro shape hvalid level next more hl words claims c i v fuel sp tree edges htree s z hz hf
  have := (queryWalk_zkRunCut (historyTape z.1.2.1) _ i (some v) _ fuel _ _ sp [] _ 0 0 _
    (queryWalk_whirLevels _ _ _ 0 level _ 0 [level.logDomain]
      (fun l h ↦ domain_of_zkLevels hvalid (hl ▸ h)) rfl rfl fun j ↦ by
        rw [Nat.zero_add]) z.1
    (mem_support_of_mem_support_simulateQ_run logImpl _ s hz)
    fun q ↦ by rw [Nat.zero_add]).2 (.cons htree .nil) v rfl hf (Nat.zero_le i)
  rwa [Nat.zero_add] at this

end

end LeanPcs.Zk
