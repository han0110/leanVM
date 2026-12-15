/-
  LeanPcs.Zk.Hit.TreeIndex

  The index rule of the trees: the owner of each tree call of a run of the logged ideal game by its
  index.
-/

module

public import LeanPcs.Zk.Hit.Log
public import LeanPcs.Zk.Games.Exchange
import LeanPcs.ToMathlib.List
import LeanPcs.Parameters.Shape

/-!
# The index rule of the trees

* `CommitShapes`: the height of each commitment of a program, in order.
  `commitShapes_verifyWhir`: those of `verifyWhir` are the levels after `0`.
* `CommitRows`: the length of the rows of each word that a prover's program commits, in order.
  `commitRows_proveWhir`: those of `Model.Prover.proveWhir`, with `g` at the last level for coins of
  the honest prover (`coinsShaped_of_mem_support`).
* `TreesIn`, `LogsAs.zkRunFrom_treesIn`, `LogsAs.sizedZkGame_treesIn`: the entries that a run
  appends are segments whose trees have the shapes `gameShapes`. The walk of the opening carries
  that the prover's program meets the verifier's program on every tape that agrees with the
  challenges so far (`openMeets`), so the game commits the words of the prover's program.
* `treeIndexRule_segments`: every log of `loggedZkRun` has segments whose trees have the shapes of
  `treeShapes`, so that `treeCallAt_flatten` reads call `b` of leaf `v` of tree `i` at its index.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Prover LeanPcs
  LeanPcs.Prover LeanPcs.RpmVcv OracleComp OracleSpec Common
open scoped ENNReal

@[expose] public section


/-! ## The commitments of a program -/

/-- **A stock program with no commitment** on any path. -/
def StockNoCommit {α : Type} : VerifierProgram α → Prop
  | .ret _ | .fail => True
  | .read k | .sample k => ∀ x, StockNoCommit (k x)
  | .grind _ k => StockNoCommit k
  | .commit _ _ _ _ => False
  | .query _ _ k => ∀ rows, StockNoCommit (k rows)

/-- **A program with no commitment** on any path. -/
def NoCommit {α : Type} : PcsProgram α → Prop
  | .ret _ | .fail => True
  | .read k | .sample k => ∀ x, NoCommit (k x)
  | .grind _ k => NoCommit k
  | .commit _ _ _ _ => False
  | .query _ _ _ k => ∀ rows, NoCommit (k rows)

/-- **The commitments of a program have the heights of** `shapes`, in order on every path:
commitment number `m` has the height `shapes[m].1`. The second part of a shape is the row width of
the words that the prover's program commits. -/
def CommitShapes {α : Type} : List (ℕ × ℕ) → PcsProgram α → Prop
  | _, .ret _ | _, .fail => True
  | s, .read k | s, .sample k => ∀ x, CommitShapes s (k x)
  | s, .grind _ k => CommitShapes s k
  | s :: shapes, .commit ht _ _ k => s.1 = ht ∧ CommitShapes shapes k
  | [], .commit _ _ _ _ => False
  | s, .query _ _ _ k => ∀ rows, CommitShapes s (k rows)

private theorem stockNoCommit_bind {α β : Type} {P : VerifierProgram α}
    {F : α → VerifierProgram β} (hP : StockNoCommit P) (hF : ∀ a, StockNoCommit (F a)) :
    StockNoCommit (P >>= F) := by
  induction P with
  | ret a => exact hF a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hP x)
  | sample k ih => exact fun x ↦ ih x (hP x)
  | grind b k ih => exact ih hP
  | commit _ _ _ k _ => exact hP.elim
  | query i ps k ih => exact fun rows ↦ ih rows (hP rows)

private theorem noCommit_bind {α β : Type} {P : PcsProgram α} {F : α → PcsProgram β}
    (hP : NoCommit P) (hF : ∀ a, NoCommit (F a)) : NoCommit (P >>= F) := by
  induction P with
  | ret a => exact hF a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hP x)
  | sample k ih => exact fun x ↦ ih x (hP x)
  | grind b k ih => exact ih hP
  | commit _ _ _ k _ => exact hP.elim
  | query i ps c k ih => exact fun rows ↦ ih rows (hP rows)

private theorem noCommit_ret {α : Type} (a : α) : NoCommit (PcsProgram.ret a) := trivial

/-- **A stock program with no commitment** is a program with no commitment. -/
private theorem noCommit_lift {α : Type} :
    ∀ {V : VerifierProgram α}, StockNoCommit V → NoCommit (PcsProgram.lift V)
  | .ret _, _ => trivial
  | .fail, _ => trivial
  | .read _, h => fun x ↦ noCommit_lift (h x)
  | .sample _, h => fun x ↦ noCommit_lift (h x)
  | .grind _ k, h => noCommit_lift (V := k) h
  | .commit _ _ _ _, h => h.elim
  | .query _ _ _, h => fun rows ↦ noCommit_lift (h rows)

private theorem commitShapes_bind {α β : Type} {s : List (ℕ × ℕ)} {P : PcsProgram α}
    {F : α → PcsProgram β} (hP : NoCommit P) (hF : ∀ a, CommitShapes s (F a)) :
    CommitShapes s (P >>= F) := by
  induction P with
  | ret a => exact hF a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hP x)
  | sample k ih => exact fun x ↦ ih x (hP x)
  | grind b k ih => exact ih hP
  | commit _ _ _ k _ => exact hP.elim
  | query i ps c k ih => exact fun rows ↦ ih rows (hP rows)

private theorem commitShapes_of_noCommit {α : Type} {s : List (ℕ × ℕ)} {Q : PcsProgram α}
    (hQ : NoCommit Q) : CommitShapes s Q := by
  induction Q generalizing s with
  | ret a => trivial
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hQ x)
  | sample k ih => exact fun x ↦ ih x (hQ x)
  | grind b k ih => exact ih hQ
  | commit _ _ _ k _ => exact hQ.elim
  | query i ps c k ih => exact fun rows ↦ ih rows (hQ rows)

private theorem commitShapes_bind_noCommit {α β : Type} :
    ∀ {s : List (ℕ × ℕ)} {P : PcsProgram α} {F : α → PcsProgram β},
    CommitShapes s P → (∀ a, NoCommit (F a)) → CommitShapes s (P >>= F)
  | _, .ret a, _, _, hF => commitShapes_of_noCommit (hF a)
  | _, .fail, _, _, _ => trivial
  | _, .read k, _, hP, hF => fun x ↦ commitShapes_bind_noCommit (P := k x) (hP x) hF
  | _, .sample k, _, hP, hF => fun x ↦ commitShapes_bind_noCommit (P := k x) (hP x) hF
  | _, .grind _ k, _, hP, hF => commitShapes_bind_noCommit (P := k) hP hF
  | _ :: _, .commit _ _ _ k, _, hP, hF => ⟨hP.1, commitShapes_bind_noCommit (P := k) hP.2 hF⟩
  | [], .commit _ _ _ _, _, hP, _ => hP.elim
  | _, .query _ _ _ k, _, hP, hF => fun rows ↦
    commitShapes_bind_noCommit (P := k rows) (hP rows) hF

private theorem stockNoCommit_readScalar : StockNoCommit VerifierProgram.readScalar :=
  fun _ ↦ trivial

private theorem stockNoCommit_sampleChallenge : StockNoCommit VerifierProgram.sampleChallenge :=
  fun _ ↦ trivial

private theorem stockNoCommit_readScalars : ∀ m, StockNoCommit (VerifierProgram.readScalars m)
  | 0 => trivial
  | m + 1 => stockNoCommit_bind stockNoCommit_readScalar fun _ ↦
      stockNoCommit_bind (stockNoCommit_readScalars m) fun _ ↦ trivial

private theorem stockNoCommit_sampleChallenges :
    ∀ m, StockNoCommit (VerifierProgram.sampleChallenges m)
  | 0 => trivial
  | m + 1 => stockNoCommit_bind stockNoCommit_sampleChallenge fun _ ↦
      stockNoCommit_bind (stockNoCommit_sampleChallenges m) fun _ ↦ trivial

private theorem stockNoCommit_grindProofOfWork (bits : ℕ) :
    StockNoCommit (VerifierProgram.grindProofOfWork bits) := by
  rw [grindProofOfWork_eq]
  split <;> trivial

private theorem stockNoCommit_require (c : Prop) [Decidable c] :
    StockNoCommit (VerifierProgram.require c) := by
  unfold VerifierProgram.require
  split <;> trivial

private theorem stockNoCommit_sampleQueriesAux (depth : ℕ) :
    ∀ fuel remaining, StockNoCommit (sampleQueriesAux depth fuel remaining)
  | 0, _ => trivial
  | fuel + 1, remaining => by
    unfold sampleQueriesAux
    split
    · trivial
    · exact stockNoCommit_bind stockNoCommit_sampleChallenge fun _ ↦
        stockNoCommit_bind (stockNoCommit_sampleQueriesAux depth fuel _) fun _ ↦ trivial

private theorem stockNoCommit_sampleQueries (depth count : ℕ) :
    StockNoCommit (sampleQueries depth count) :=
  stockNoCommit_sampleQueriesAux depth count count

private theorem stockNoCommit_sumcheckRoundPoly (count : ℕ) (claim : E) (equality : Option E) :
    StockNoCommit (sumcheckRoundPoly count claim equality) := by
  cases equality
  · exact stockNoCommit_bind stockNoCommit_readScalar fun _ ↦
      stockNoCommit_bind (stockNoCommit_readScalars _) fun _ ↦ trivial
  · exact stockNoCommit_bind (stockNoCommit_readScalars _) fun _ ↦ trivial

private theorem stockNoCommit_sumcheck (count : ℕ) :
    ∀ (claim : E) (equalities : List (Option E)), StockNoCommit (sumcheck claim count equalities)
  | _, [] => trivial
  | _, _ :: equalities => stockNoCommit_bind (stockNoCommit_sumcheckRoundPoly _ _ _) fun _ ↦
      stockNoCommit_bind stockNoCommit_sampleChallenge fun _ ↦
        stockNoCommit_bind (stockNoCommit_sumcheck count _ equalities) fun _ ↦ trivial

/-- The rounds of a level commit nothing. -/
private theorem noCommit_rounds (level : Level) (claimOf : E → Model.Claim) :
    NoCommit (LeanPcs.Model.rounds level claimOf) := by
  unfold LeanPcs.Model.rounds
  exact noCommit_bind (noCommit_lift stockNoCommit_readScalar) fun _ ↦
    noCommit_bind (noCommit_lift stockNoCommit_sampleChallenge) fun _ ↦
    noCommit_bind (noCommit_lift (stockNoCommit_sumcheck _ _ _)) fun ⟨_, _⟩ ↦ noCommit_ret _

/-- The base case commits nothing. -/
private theorem noCommit_baseCase (index : ℕ) (level : Level)
    (folded : Model.Folded) : NoCommit (LeanPcs.Model.baseCase index level folded) := by
  unfold LeanPcs.Model.baseCase
  exact noCommit_bind (noCommit_lift stockNoCommit_readScalar) fun _ ↦
    noCommit_bind (noCommit_lift stockNoCommit_sampleChallenge) fun _ ↦
    noCommit_bind (noCommit_lift (stockNoCommit_readScalars _)) fun _ ↦
    noCommit_bind (noCommit_lift (stockNoCommit_grindProofOfWork _)) fun _ ↦
    noCommit_bind (noCommit_lift (stockNoCommit_sampleQueries _ _)) fun _ ↦
    noCommit_bind (noCommit_lift (stockNoCommit_sumcheck _ _ _)) fun ⟨_, _⟩ ↦
    noCommit_bind (noCommit_lift (stockNoCommit_require _)) fun _ ↦ fun _ ↦ trivial

/-- **A code switch commits once, at the height of the next level.** -/
private theorem commitShapes_codeSwitch_bind {β : Type} (index : ℕ)
    (level next : Level) (folded : Model.Folded)
    {F : Model.Claim × List E → PcsProgram β} {s : ℕ × ℕ} {shapes : List (ℕ × ℕ)}
    (hs : s.1 = next.logDomain) (hF : ∀ a, CommitShapes shapes (F a)) :
    CommitShapes (s :: shapes) (Model.codeSwitch index level next folded >>= F) := by
  unfold Model.codeSwitch
  exact ⟨hs, commitShapes_bind (noCommit_bind (noCommit_lift (V := .ret ()) trivial) fun _ ↦
    noCommit_bind (noCommit_lift (stockNoCommit_sampleChallenges _)) fun _ ↦
    noCommit_bind (noCommit_lift (stockNoCommit_sampleChallenges _)) fun _ ↦
    noCommit_bind (noCommit_lift stockNoCommit_readScalar) fun _ ↦
    noCommit_bind (noCommit_lift (stockNoCommit_grindProofOfWork _)) fun _ ↦
    noCommit_bind (noCommit_lift (stockNoCommit_sampleQueries _ _)) fun _ ↦
    noCommit_bind (noCommit_lift stockNoCommit_sampleChallenge) fun _ ↦
    noCommit_bind (fun _ ↦ trivial) fun _ ↦ noCommit_ret _) hF⟩

/-- **The heights and row widths of the commitments** of the levels after a level: the three
words of each lane, with `g` at the last level. -/
def levelShapes : List Level → List (ℕ × ℕ)
  | [] => []
  | next :: more =>
    (next.logDomain, 3 * (2 ^ next.fold + if more = [] then 1 else 0)) :: levelShapes more

/-- **The commitments of `whirLevels`** have the heights of the levels after the first. -/
theorem commitShapes_whirLevels :
    ∀ (index : ℕ) (level : Level) (rest : List Level) (claimOf : E → Model.Claim),
    CommitShapes (levelShapes rest) (Model.whirLevels index (level :: rest) claimOf)
  | index, level, [], claimOf => by
    rw [Model.whirLevels]
    exact commitShapes_of_noCommit (noCommit_bind (noCommit_rounds level claimOf) fun _ ↦
      noCommit_bind (noCommit_baseCase _ _ _) fun _ ↦ noCommit_ret _)
  | index, level, next :: more, claimOf => by
    rw [Model.whirLevels]
    refine commitShapes_bind (noCommit_rounds level claimOf) fun folded ↦
      commitShapes_codeSwitch_bind index level next folded rfl fun p ↦ ?_
    obtain ⟨claim, betas⟩ := p
    exact commitShapes_bind_noCommit (commitShapes_whirLevels (index + 1) next more _)
      fun _ ↦ trivial

/-- **The commitments of `verifyWhir`** have the heights of the levels after the first. -/
theorem commitShapes_verifyWhir {shape : Shape} {level : Level}
    {rest : List Level} (hl : Model.zkLevels shape.n shape.logInvRate = level :: rest)
    (commitment : Commitment) (claim : PcsClaim shape.n) (oodPoints : List E × List E) :
    CommitShapes (levelShapes rest) (Model.verifyWhir shape commitment claim oodPoints) := by
  unfold Model.verifyWhir
  rw [hl]
  exact commitShapes_whirLevels 0 level rest _

/-! ## The commitments of a prover's program -/

/-- **A prover's program with no commitment** on any path. -/
def NoCommitS {α : Type} : Script α → Prop
  | .ret _ => True
  | .send _ k | .grind k => NoCommitS k
  | .sample k => ∀ c, NoCommitS (k c)
  | .commit _ _ => False
  | .query k => ∀ rows, NoCommitS (k rows)

/-- **The words that a prover's program commits have rows of the lengths** `rows`, in order on every
path: each row of word number `m` has `rows[m]` words. -/
def CommitRows {α : Type} : List ℕ → Script α → Prop
  | _, .ret _ => True
  | s, .send _ k | s, .grind k => CommitRows s k
  | s, .sample k => ∀ c, CommitRows s (k c)
  | w :: rows, .commit W k => (∀ v, (W v).length = w) ∧ CommitRows rows k
  | [], .commit _ _ => False
  | s, .query k => ∀ rows, CommitRows s (k rows)

private theorem noCommitS_bind {α β : Type} {S : Script α} {F : α → Script β} (hS : NoCommitS S)
    (hF : ∀ a, NoCommitS (F a)) : NoCommitS (S >>= F) := by
  induction S with
  | ret a => exact hF a
  | send _ k ih => exact ih hS
  | sample k ih => exact fun c ↦ ih c (hS c)
  | grind k ih => exact ih hS
  | commit _ k _ => exact hS.elim
  | query k ih => exact fun rows ↦ ih rows (hS rows)

private theorem commitRows_bind {α β : Type} {s : List ℕ} {S : Script α} {F : α → Script β}
    (hS : NoCommitS S) (hF : ∀ a, CommitRows s (F a)) : CommitRows s (S >>= F) := by
  induction S with
  | ret a => exact hF a
  | send _ k ih => exact ih hS
  | sample k ih => exact fun c ↦ ih c (hS c)
  | grind k ih => exact ih hS
  | commit _ k _ => exact hS.elim
  | query k ih => exact fun rows ↦ ih rows (hS rows)

private theorem commitRows_of_noCommitS {α : Type} {s : List ℕ} {S : Script α} (hS : NoCommitS S) :
    CommitRows s S := by
  induction S generalizing s with
  | ret a => trivial
  | send _ k ih => exact ih hS
  | sample k ih => exact fun c ↦ ih c (hS c)
  | grind k ih => exact ih hS
  | commit _ k _ => exact hS.elim
  | query k ih => exact fun rows ↦ ih rows (hS rows)

private theorem noCommitS_sendE (x : E) : NoCommitS (Script.sendE x) := trivial

private theorem noCommitS_sampleE : NoCommitS Script.sampleE := fun _ ↦ trivial

private theorem noCommitS_queryS : NoCommitS Script.queryS := fun _ ↦ trivial

private theorem noCommitS_sendList : ∀ xs : List E, NoCommitS (Script.sendList xs)
  | [] => trivial
  | _ :: xs => noCommitS_sendList xs

private theorem noCommitS_sampleN : ∀ m, NoCommitS (Script.sampleN m)
  | 0 => trivial
  | m + 1 => noCommitS_bind noCommitS_sampleE fun _ ↦
      noCommitS_bind (noCommitS_sampleN m) fun _ ↦ trivial

private theorem noCommitS_grindBits (bits : ℕ) : NoCommitS (Script.grindBits bits) := by
  unfold Script.grindBits
  split <;> trivial

private theorem noCommitS_follow {α : Type} [Inhabited α] :
    ∀ P : VerifierProgram α, NoCommitS (Script.follow P)
  | .ret _ | .fail | .read _ | .commit _ _ _ _ | .query _ _ _ => trivial
  | .sample k => fun c ↦ noCommitS_follow (k c)
  | .grind _ k => noCommitS_follow k

private theorem noCommitS_sumcheckBy {σ : Type} (round : σ → List E) (fold : σ → E → σ) :
    ∀ (modes : List (Option E)) (st : σ), NoCommitS (sumcheckBy round fold modes st)
  | [], _ => trivial
  | _ :: modes, _ => noCommitS_bind (noCommitS_sendList _) fun _ ↦
      noCommitS_bind noCommitS_sampleE fun _ ↦
        noCommitS_bind (noCommitS_sumcheckBy round fold modes _) fun _ ↦ trivial

private theorem noCommitS_foldRoundsA (k : ℕ) (w p : Array E) : NoCommitS (foldRoundsA k w p) :=
  noCommitS_bind (noCommitS_sumcheckBy _ _ _ _) fun _ ↦ trivial

private theorem noCommitS_rounds (level : Level) (lanes : List (List E))
    (weightsOf : E → List (List E)) :
    NoCommitS (LeanPcs.Prover.sumcheckRounds level lanes weightsOf) :=
  noCommitS_bind (noCommitS_sendE _) fun _ ↦ noCommitS_bind noCommitS_sampleE fun _ ↦
    noCommitS_foldRoundsA _ _ _

private theorem noCommitS_baseCase (level : Level) (folded : Array E × Array E) (g : List E) :
    NoCommitS (LeanPcs.Prover.baseCase level folded g) := by
  obtain ⟨weight, lane⟩ := folded
  exact noCommitS_bind (noCommitS_sendE _) fun _ ↦ noCommitS_bind noCommitS_sampleE fun _ ↦
    noCommitS_bind (noCommitS_sendList _) fun _ ↦ noCommitS_bind (noCommitS_grindBits _) fun _ ↦
      noCommitS_bind (noCommitS_follow _) fun _ ↦ noCommitS_bind (noCommitS_foldRoundsA _ _ _)
        fun _ ↦ noCommitS_bind noCommitS_queryS fun _ ↦ trivial

/-- **The coins of the code switches have the mask lane `g` exactly at the last level**: the
record of the switch into `next` has `g` if and only if `next` is the last level. -/
def CoinsShaped : List Level → List SwitchRandomness → Prop
  | _ :: next :: more, r :: coins => (r.baseCaseMask = [] ↔ more ≠ []) ∧
    CoinsShaped (next :: more) coins
  | _, _ => True

/-- The words of a leaf of a later level, three for each code. -/
private theorem length_levelWord (codes : List (Array E)) (v : ℕ) :
    (Model.Prover.levelWord codes v).length = 3 * codes.length := by
  induction codes with
  | nil => rfl
  | cons c cs ih =>
    simp only [Model.Prover.levelWord] at ih ⊢
    rw [List.flatMap_cons, List.length_append, ih]
    simp only [List.length_cons, List.length_nil]
    ring

/-- **A code switch commits the words of the next level**, three a lane, with `g` when its coins
have it. -/
private theorem commitRows_codeSwitch_bind {β : Type} (level next : Level)
    (folded : Array E × Array E) (r : SwitchRandomness)
    {F : List (List E) × List (List E) → Script β} {w : ℕ} {rows : List ℕ}
    (hw : w = 3 * (2 ^ next.fold + if r.baseCaseMask = [] then 0 else 1))
    (hF : ∀ a, CommitRows rows (F a)) :
    CommitRows (w :: rows) (Model.Prover.codeSwitch level next folded r >>= F) := by
  obtain ⟨weight, lane⟩ := folded
  refine ⟨fun v ↦ ?_, commitRows_bind (noCommitS_bind (S := Script.ret ()) trivial fun _ ↦
    noCommitS_bind (noCommitS_sampleN _) fun _ ↦
    noCommitS_bind (noCommitS_sampleN _) fun _ ↦ noCommitS_bind (noCommitS_sendE _) fun _ ↦
    noCommitS_bind (noCommitS_grindBits _) fun _ ↦ noCommitS_bind (noCommitS_follow _) fun _ ↦
    noCommitS_bind noCommitS_sampleE fun _ ↦ noCommitS_bind noCommitS_queryS fun _ ↦ trivial) hF⟩
  rw [hw, length_levelWord, List.length_map, List.length_append]
  split <;> simp [Model.Prover.levelLanes]

/-- **The words of `Model.Prover.whirLevels`** have the row widths of the levels after the first. -/
theorem commitRows_whirLevels : ∀ (level : Level) (rest : List Level)
    (coins : List SwitchRandomness) (lanes : List (List E)) (g : List E)
    (weightsOf : E → List (List E)), CoinsShaped (level :: rest) coins →
    CommitRows ((levelShapes rest).map Prod.snd)
      (Model.Prover.whirLevels (level :: rest) coins lanes g weightsOf)
  | level, [], coins, lanes, g, weightsOf, _ => by
    rw [Model.Prover.whirLevels]
    exact commitRows_of_noCommitS (noCommitS_bind (noCommitS_rounds _ _ _) fun _ ↦
      noCommitS_baseCase _ _ _)
  | level, next :: more, r :: coins, lanes, g, weightsOf, hcoins => by
    rw [Model.Prover.whirLevels]
    refine commitRows_bind (noCommitS_rounds _ _ _) fun folded ↦
      commitRows_codeSwitch_bind level next folded r ?_ fun p ↦ ?_
    · by_cases hm : more = [] <;> simp [hm, hcoins.1]
    · obtain ⟨nextLanes, weights⟩ := p
      exact commitRows_whirLevels next more coins _ _ _ hcoins.2
  | _, _ :: _, [], _, _, _, _ => by
    rw [Model.Prover.whirLevels]
    trivial

/-- **The words of `Model.Prover.proveWhir`** have the row widths of the levels after the first. -/
theorem commitRows_proveWhir (level : Level) (rest : List Level)
    (lanes : List (List K)) (claims : List (List E × E)) (coins : List SwitchRandomness)
    (hcoins : CoinsShaped (level :: rest) coins) :
    CommitRows ((levelShapes rest).map Prod.snd)
      (Model.Prover.proveWhir (level :: rest) lanes claims coins) :=
  commitRows_whirLevels level rest coins _ _ _ hcoins

/-! ## The coins of the code switches -/

private theorem toProbComp_bind {α β : Type} (c : Rpm.Coins α) (f : α → Rpm.Coins β) :
    Rpm.Coins.toProbComp (c >>= f) = c.toProbComp >>= fun a ↦ (f a).toProbComp := by
  simp only [Rpm.Coins.toProbComp, Rpm.Free.bind_def, Rpm.Free.interp_bind]

private theorem length_of_mem_draws {α : Type} (draw : Rpm.Coins α) :
    ∀ (count : ℕ) {xs : List α}, xs ∈ support (draws count draw).toProbComp → xs.length = count
  | 0, xs, h => by
    simp only [draws, List.replicate_zero, List.mapM_nil] at h
    simpa [Rpm.Coins.toProbComp] using h
  | count + 1, xs, h => by
    rw [toProbComp_draws_succ, mem_support_bind_iff] at h
    obtain ⟨_, -, h⟩ := h
    rw [support_map] at h
    obtain ⟨ys, hys, rfl⟩ := h
    simp [length_of_mem_draws draw count hys]

private theorem forall₂_of_mem_mapM {α β : Type} {f : α → Rpm.Coins β} {P : α → β → Prop}
    (hf : ∀ a, ∀ b ∈ support (f a).toProbComp, P a b) :
    ∀ (l : List α) {xs : List β}, xs ∈ support (l.mapM f).toProbComp → List.Forall₂ P l xs
  | [], xs, h => by
    simp only [List.mapM_nil] at h
    obtain rfl : xs = [] := by simpa [Rpm.Coins.toProbComp] using h
    exact .nil
  | a :: l, xs, h => by
    rw [List.mapM_cons, toProbComp_bind, mem_support_bind_iff] at h
    obtain ⟨b, hb, h⟩ := h
    rw [toProbComp_bind, mem_support_bind_iff] at h
    obtain ⟨ys, hys, h⟩ := h
    obtain rfl : xs = b :: ys := by simpa [Rpm.Coins.toProbComp] using h
    exact .cons (hf a b hb) (forall₂_of_mem_mapM hf l hys)

private theorem coinsShaped_of_forall₂ (N : ℕ) : ∀ (levels : List Level) (i : ℕ)
    (coins : List SwitchRandomness), i + levels.length = N →
    List.Forall₂ (fun (p : (Level × Level) × ℕ) (r : SwitchRandomness) ↦
      (r.baseCaseMask = [] ↔ p.2 + 2 ≠ N)) ((levels.zip levels.tail).zipIdx i) coins →
    CoinsShaped levels coins
  | _ :: next :: more, i, r :: coins, hN, h => by
    simp only [List.tail_cons, List.zip_cons_cons, List.zipIdx_cons, List.forall₂_cons] at h
    simp only [List.length_cons] at hN
    refine ⟨h.1.trans ?_, coinsShaped_of_forall₂ N (next :: more) (i + 1) coins
      (by simp only [List.length_cons]; omega) h.2⟩
    rw [Ne, Ne, ← List.length_eq_zero_iff]
    omega
  | [], _, _, _, _ | [_], _, _, _, _ | _ :: _ :: _, _, [], _, _ => trivial

/-- **The coins of the honest prover have `g` exactly at the last code switch.** -/
theorem coinsShaped_of_mem_support {shape : Shape} {x : LaneRandomness K × List SwitchRandomness}
    (hx : x ∈ support (honestCoins shape)) :
    CoinsShaped (Model.zkLevels shape.n shape.logInvRate) x.2 := by
  simp only [honestCoins, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
  obtain ⟨r, -, coins, hcoins, rfl⟩ := hx
  refine coinsShaped_of_forall₂ _ _ 0 coins (Nat.zero_add _)
    (forall₂_of_mem_mapM (fun p b hb ↦ ?_) _ hcoins)
  obtain ⟨⟨level, next⟩, i⟩ := p
  dsimp only
  by_cases hi : i + 2 = (Model.zkLevels shape.n shape.logInvRate).length
  · simp only [hi, ↓reduceIte, toProbComp_bind, mem_support_bind_iff] at hb
    obtain ⟨pad, -, lanes, -, bcm, hbcm, hb⟩ := hb
    obtain rfl : b = ⟨pad, lanes, bcm⟩ := by simpa [Rpm.Coins.toProbComp] using hb
    have hlen := length_of_mem_draws _ _ hbcm
    have : 0 < next.laneLen := by unfold Level.laneLen; positivity
    refine ⟨fun h ↦ ?_, fun h ↦ absurd hi h⟩
    subst h
    simp only [List.length_nil] at hlen
    omega
  · simp only [hi, ↓reduceIte, toProbComp_bind, mem_support_bind_iff] at hb
    obtain ⟨pad, -, lanes, -, hb⟩ := hb
    obtain rfl : b = ⟨pad, lanes, []⟩ := by simpa [Rpm.Coins.toProbComp] using hb
    simpa using hi

/-! ## The trees of a run -/

/-- **Trees of the shapes** `shapes`: tree number `j` has `2^height` leaves of
`8 width / rate + 1` tree calls each, `(height, width) = shapes[j]`. -/
def ShapedTrees (T : Trees) (shapes : List (ℕ × ℕ)) : Prop :=
  List.Forall₂ (fun t s ↦ t.length = 2 ^ s.1 ∧ ∀ c ∈ t, c.length = 8 * s.2 / rate + 1) T
    (shapes.take T.length)

/-- **The appended entries `new` are segments with trees of the shapes** `shapes`, from every list
of committed trees `a` with `H a`: the trees `T` that the segments add have the shapes. -/
def TreesIn (H : Trees → Prop) (shapes : List (ℕ × ℕ)) (new : ZkLog) : Prop :=
  ∀ a, H a → ∃ T : Trees, Segments a new (a ++ T) ∧ ShapedTrees T shapes

private theorem treesIn_nil (H : Trees → Prop) (shapes : List (ℕ × ℕ)) : TreesIn H shapes [] :=
  fun a _ ↦ ⟨[], by rw [List.append_nil]; exact .nil a, .nil⟩

private theorem treesIn_of_plain (H : Trees → Prop) (shapes : List (ℕ × ℕ)) {l : ZkLog}
    (h : Plain l) : TreesIn H shapes l :=
  fun a _ ↦ ⟨[], by rw [List.append_nil]; exact Segments.of_plain h, .nil⟩

/-- `TreesIn` holds for a stronger condition on the committed trees. -/
theorem TreesIn.mono {H H' : Trees → Prop} {shapes : List (ℕ × ℕ)} {l : ZkLog}
    (h : TreesIn H shapes l) (hH : ∀ a, H' a → H a) : TreesIn H' shapes l :=
  fun a ha ↦ h a (hH a ha)

private theorem treesIn_plain_append {H : Trees → Prop} {shapes : List (ℕ × ℕ)} {l₁ l₂ : ZkLog}
    (h₁ : Plain l₁) (h₂ : TreesIn H shapes l₂) : TreesIn H shapes (l₁ ++ l₂) :=
  fun a ha ↦ (h₂ a ha).imp fun _ ⟨hs, ht⟩ ↦ ⟨(Segments.of_plain h₁).append hs, ht⟩

private theorem treesIn_append_plain {H : Trees → Prop} {shapes : List (ℕ × ℕ)} {l₁ l₂ : ZkLog}
    (h₁ : TreesIn H shapes l₁) (h₂ : Plain l₂) : TreesIn H shapes (l₁ ++ l₂) :=
  fun a ha ↦ (h₁ a ha).imp fun _ ⟨hs, ht⟩ ↦ ⟨hs.append (Segments.of_plain h₂), ht⟩

private theorem treesIn_tree_append {H H' : Trees → Prop} {s : ℕ × ℕ} {shapes : List (ℕ × ℕ)}
    {l : ZkLog} (t : List (List (KeccakState × KeccakState))) (hleaf : ∀ c ∈ t, IsLeafCalls c)
    (ht : t.length = 2 ^ s.1 ∧ ∀ c ∈ t, c.length = 8 * s.2 / rate + 1)
    (hH : ∀ a, H a → H' (a ++ [t])) (h : TreesIn H' shapes l) :
    TreesIn H (s :: shapes) (t.flatten.map reserveEntry ++ l) := fun a ha ↦ by
  obtain ⟨T, hs, hT⟩ := h _ (hH a ha)
  refine ⟨t :: T, ?_, ?_⟩
  · have := Segments.tree t hleaf hs
    simpa using this
  · simp only [ShapedTrees, List.length_cons, List.take_succ_cons]
    exact .cons ht hT

/-- The tape `τ` has the values `samples` at their indices. -/
def AgreesWith (τ : ℕ → E) (samples : List E) : Prop := ∀ q < samples.length, τ q = samples.getD q 0

/-- The tape of the challenges agrees with them. -/
theorem agreesWith_getD (samples : List E) : AgreesWith (fun q ↦ samples.getD q 0) samples :=
  fun _ _ ↦ rfl

/-- The challenges of a history with one more event are those of each part. -/
theorem sampleCount_append_single (h : List Ev) (e : Ev) :
    sampleCount (h ++ [e]) = sampleCount h + sampleCount [e] := by
  induction h with
  | nil => simp [sampleCount]
  | cons a h ih => cases a <;> simp [sampleCount, ih, Nat.add_right_comm]

/-- The trees give the rows of the commitments. -/
theorem answerOf_of_trees {γ : Type} {cs : List ((Tree × γ) × ℕ)} {csE : Complete.Commits}
    (h : List.Forall₂ (fun e c ↦ e.1.1.height = c.1 ∧ e.1.1.word = c.2.2) cs csE) {i : ℕ}
    {ps : List ℕ} :
    Complete.answerOf csE i ps =
      cs[i]?.map fun e ↦ ps.map fun q ↦ e.1.1.word (q % 2 ^ e.1.1.height) := by
  induction h generalizing i with
  | nil => simp [Complete.answerOf]
  | cons hab _ ih => cases i <;> simp_all [Complete.answerOf]

/-- The rows of commitment `i` are the words of its tree at the positions. -/
theorem answerOf_of_getElem? {γ : Type} {cs : List ((Tree × γ) × ℕ)} {csE : Complete.Commits}
    (h : List.Forall₂ (fun e c ↦ e.1.1.height = c.1 ∧ e.1.1.word = c.2.2) cs csE) {i : ℕ}
    {tree : Tree} {edges : γ} {row : ℕ} (hi : cs[i]? = some ((tree, edges), row)) (ps : List ℕ) :
    Complete.answerOf csE i ps = some (ps.map fun q ↦ tree.word (q % 2 ^ tree.height)) := by
  rw [answerOf_of_trees h, hi, Option.map_some]

namespace LogsAs

variable {α β : Type}

/-- **Coins of the model give values of their law.** -/
theorem toZkComp_coins (c : Rpm.Coins α) :
    LogsAs (Zk.toZkComp c.toComp) fun a _ ↦ a ∈ support c.toProbComp := by
  induction c with
  | pure a =>
    exact (pure a).mono fun _ _ ⟨hb, _⟩ ↦ by
      rw [hb]
      simp [Rpm.Coins.toProbComp]
  | query n k ih =>
    have h : Zk.toZkComp (Rpm.Coins.toComp (Rpm.Free.query n k)) =
        Zk.zkAsk (.coin n) >>= fun i ↦ Zk.toZkComp (Rpm.Coins.toComp (k i)) := rfl
    rw [h]
    refine ((zkAsk _).bind ih).mono fun _ _ ⟨i, _, _, _, _, hi⟩ ↦ ?_
    rw [Rpm.Coins.toProbComp_query, mem_support_bind_iff]
    exact ⟨i, by simp, hi⟩

/-- **A bind whose continuation holds where the first part gives `A`.** -/
theorem bind_cond {g : ZkComp α} {f : α → ZkComp β} {A : α → Prop} {R : ZkLog → Prop}
    {Q : β → ZkLog → Prop} (hg : LogsAs g fun a l ↦ A a ∧ R l)
    (hf : ∀ a, A a → LogsAs (f a) Q) :
    LogsAs (g >>= f) fun b new ↦ ∃ l₁ l₂, new = l₁ ++ l₂ ∧ R l₁ ∧ Q b l₂ := by
  refine (hg.bind fun a ↦ (?_ : LogsAs (f a) fun b l ↦ A a → Q b l)).mono
    fun _ _ ⟨_, l₁, l₂, hn, ⟨hA, hR⟩, hQ⟩ ↦ ⟨l₁, l₂, hn, hR, hQ hA⟩
  by_cases hA : A a
  · exact (hf a hA).mono fun _ _ hq _ ↦ hq
  · exact (LogsAs.all _).mono fun _ _ _ ha ↦ absurd ha hA

/-- Two predicates of the entries that a part appends hold together. -/
theorem and {g : ZkComp α} {P Q : α → ZkLog → Prop} (hP : LogsAs g P) (hQ : LogsAs g Q) :
    LogsAs g fun a l ↦ P a l ∧ Q a l := fun t L z hz ↦ by
  obtain ⟨l₁, h₁, hp⟩ := hP t L z hz
  obtain ⟨l₂, h₂, hq⟩ := hQ t L z hz
  obtain rfl : l₁ = l₂ := List.append_cancel_left (h₁.symm.trans h₂)
  exact ⟨l₁, h₁, hp, hq⟩

private theorem tr_pure {H : Trees → Prop} {s : List (ℕ × ℕ)} (x : α) :
    LogsAs (Pure.pure x : ZkComp α) fun _ new ↦ TreesIn H s new :=
  (pure x).mono fun _ _ ⟨_, hn⟩ ↦ hn ▸ treesIn_nil H s

private theorem tr_plain_bind {H : Trees → Prop} {s : List (ℕ × ℕ)} {g : ZkComp α}
    {f : α → ZkComp β} (hg : LogsAs g fun _ ↦ Plain)
    (hf : ∀ x, LogsAs (f x) fun _ new ↦ TreesIn H s new) :
    LogsAs (g >>= f) fun _ new ↦ TreesIn H s new :=
  (hg.bind hf).mono fun _ _ ⟨_, _, _, h, h₁, h₂⟩ ↦ h ▸ treesIn_plain_append h₁ h₂

private theorem tr_bind_pure {H : Trees → Prop} {s : List (ℕ × ℕ)} {g : ZkComp α} (k : α → β)
    (hg : LogsAs g fun _ new ↦ TreesIn H s new) :
    LogsAs (g >>= fun r ↦ Pure.pure (k r)) fun _ new ↦ TreesIn H s new :=
  (hg.bind fun _ ↦ pure _).mono fun _ _ ⟨_, _, _, h, h₁, _, h₂⟩ ↦ by
    rw [h, h₂, List.append_nil]
    exact h₁

private theorem tr_bind_plain {H : Trees → Prop} {s : List (ℕ × ℕ)} {g : ZkComp α}
    {f : α → ZkComp β} (hg : LogsAs g fun _ new ↦ TreesIn H s new)
    (hf : ∀ x, LogsAs (f x) fun _ ↦ Plain) :
    LogsAs (g >>= f) fun _ new ↦ TreesIn H s new :=
  (hg.bind hf).mono fun _ _ ⟨_, _, _, h, h₁, h₂⟩ ↦ h ▸ treesIn_append_plain h₁ h₂

/-- **The trees of a run of the prover's program `S` against the verifier's program `P`** have the
shapes of the commitments of `P`, when `S` meets `P` on every tape that agrees with the challenges
so far, the words of `S` have the rows of those shapes, and the trees `cs` hold the commitments
`csE`. -/
theorem zkRunFrom_treesIn (stop : List E → Bool) (fuel : ℕ) :
    ∀ (P : PcsProgram α) (S : Script β) (sp : Sponge) (samples : List E)
      (cs : List ((Tree × List (List (KeccakState × KeccakState))) × ℕ)) (csE : Complete.Commits)
      (h : List Ev) (shapes : List (ℕ × ℕ)),
      CommitShapes shapes P → CommitRows (shapes.map Prod.snd) S →
      (∀ τ, AgreesWith τ samples → Meets (onTape τ) S P csE h) →
      sampleCount h = samples.length →
      List.Forall₂ (fun e c ↦ e.1.1.height = c.1 ∧ e.1.1.word = c.2.2) cs csE →
      LogsAs (zkRunFrom stop fuel P (some S) sp samples cs) fun _ new ↦
        TreesIn (fun a ↦ ∀ c ∈ cs, EdgesIn a c.1.2) shapes new
  | .ret _, _, _, _, _, _, _, _, _, _, _, _, _ => tr_pure _
  | .fail, _, _, _, _, _, _, _, _, _, _, _, _ => tr_pure _
  | .read k, S, sp, samples, cs, csE, h, shapes, hP, hS, hM, hh, hcs => by
    have hM0 := hM _ (agreesWith_getD samples)
    cases S with
    | send x k₀ =>
      exact tr_plain_bind (absorb_zkCall _ _ _) fun _ ↦ tr_bind_pure _
        (zkRunFrom_treesIn stop fuel (k x) k₀ _ samples cs csE (h ++ [Ev.read x]) shapes (hP x) hS
          (fun τ hτ ↦ hM τ hτ) (by rw [sampleCount_append_single]; simpa [sampleCount] using hh)
          hcs)
    | _ => simp [Meets] at hM0
  | .sample k, S, sp, samples, cs, csE, h, shapes, hP, hS, hM, hh, hcs => by
    have hM0 := hM _ (agreesWith_getD samples)
    cases S with
    | sample k₀ =>
      refine tr_plain_bind (squeeze_zkCall _) fun r ↦ ?_
      split
      · exact tr_pure _
      · refine zkRunFrom_treesIn stop fuel (k r.1) (k₀ r.1) _ _ cs csE (h ++ [Ev.sample r.1])
          shapes (hP _) (hS _) (fun τ hτ ↦ ?_) (by
            rw [sampleCount_append_single]; simp [sampleCount, hh]) hcs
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
  | .grind bits k, S, sp, samples, cs, csE, h, shapes, hP, hS, hM, hh, hcs => by
    have hM0 := hM _ (agreesWith_getD samples)
    cases S with
    | grind k₀ =>
      refine tr_plain_bind (findNonceM_zkCall _ _ _) fun on ↦ ?_
      rcases on with _ | n
      · exact tr_pure _
      · exact tr_plain_bind (absorbNonce_zkCall _ _) fun _ ↦ tr_bind_pure _
          (zkRunFrom_treesIn stop fuel k k₀ _ samples cs csE h shapes hP hS
            hM hh hcs)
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
      simp only [zkRunFrom, Script.wordOf, Script.afterCommit]
      refine ((reservedTree _ _).bind fun p ↦ (?_ : LogsAs _ fun _ new ↦
        p.1.height = ht ∧ p.1.word = W →
          TreesIn (fun a ↦ ∀ c ∈ cs ++ [(p, row)], EdgesIn a c.1.2) shapes new)).mono ?_
      · by_cases hp : p.1.height = ht ∧ p.1.word = W
        · refine (tr_plain_bind (absorb_zkCall _ _ _) fun _ ↦
            tr_plain_bind (absorb_zkCall _ _ _) fun _ ↦ tr_bind_pure _
              (zkRunFrom_treesIn stop fuel k k₀ _ samples (cs ++ [(p, row)])
                (csE ++ [(ht, w, W)]) h shapes hP hS (fun τ hτ ↦ hM τ hτ) hh
                (List.rel_append hcs (.cons hp .nil)))).mono fun _ _ hn _ ↦ hn
        · exact (LogsAs.all _).mono fun _ _ _ hp' ↦ absurd hp' hp
      · rintro _ _ ⟨p, _, l₂, rfl, ⟨hph, hpw, calls, parents, hp, rfl, hplain, hf⟩, h₂⟩
        rw [List.append_assoc]
        refine treesIn_tree_append calls (isLeafCalls_of_forall₂ hf)
          ⟨by simpa using hf.length_eq.symm, fun c hc ↦ ?_⟩ (fun a ha c hc ↦ ?_)
          (treesIn_plain_append hplain (h₂ ⟨hph, hpw⟩))
        · obtain ⟨v, -, ys, hys, rfl⟩ := List.exists_of_forall₂_mem hf hc
          rw [leafCalls, length_absorbCalls _ _ _ _ hys, length_flatMap_toBytes, hrows]
        · rcases List.mem_append.mp hc with hc | hc
          · exact fun e he ↦ (ha c hc e he).imp fun t ⟨ht, he⟩ ↦ ⟨List.mem_append_left _ ht, he⟩
          · rw [List.mem_singleton.mp hc, hp]
            intro e he
            obtain ⟨c', hc', rfl⟩ := List.mem_map.mp he
            exact ⟨calls, by simp, by simpa using hc'⟩
    | _ => simp [Meets] at hM0
  | .query i ps _ k, S, sp, samples, cs, csE, h, shapes, hP, hS, hM, hh, hcs => by
    have hM0 := hM _ (agreesWith_getD samples)
    cases S with
    | query k₀ =>
      simp only [zkRunFrom]
      split
      · exact tr_pure _
      · next tree edges row hi =>
        have hans := answerOf_of_getElem? hcs hi ps
        refine ((zkInstall_segments _ _ _).bind fun _ ↦ tr_bind_pure _
          (zkRunFrom_treesIn stop fuel _ (k₀ _) sp samples cs csE _ shapes (hP _) (hS _)
            (fun τ hτ ↦ hM τ hτ _ hans) (by
              rw [sampleCount_append_single]; simpa [sampleCount] using hh) hcs)).mono ?_
        rintro _ _ ⟨_, l₁, l₂, rfl, h₁, h₂⟩ a ha
        obtain ⟨T, hs, hT⟩ := h₂ a ha
        exact ⟨T, (h₁ a (ha _ (List.mem_of_getElem? hi))).append hs, hT⟩
    | _ => simp [Meets] at hM0

end LogsAs

namespace LogsAs

/-- **The trees of the opening** have the shapes of the levels after `0`, for a committed state
of the honest commitment and coins of the honest prover (the honest opening meets the program,
`openMeets`). -/
theorem zkOpen_treesIn {shape : Shape} {level : Level}
    {rest : List Level} (hl : Model.zkLevels shape.n shape.logInvRate = level :: rest)
    (s : Committed shape)
    (edges : List (List (KeccakState × KeccakState))) (point : Vector E shape.n)
    (coins : List SwitchRandomness) (fuel : ℕ) (hheight : s.tree.height = level.logDomain)
    (hword : s.tree.word = (level0Commit shape level
      (Model.Prover.levelLanes level s.words.toArray s.randomness)).2.2)
    (hx : (s.randomness, coins) ∈ support (honestCoins shape)) :
    LogsAs (zkOpen s edges point coins fuel) fun _ new ↦
      TreesIn (fun a ↦ EdgesIn a edges) (levelShapes rest) new := by
  have hcoins : CoinsShaped (level :: rest) coins := hl ▸ coinsShaped_of_mem_support hx
  unfold zkOpen
  split
  · next hvalid =>
    rw [hl]
    refine tr_plain_bind (oodPointsWith_zkCall _ _) fun q ↦ ?_
    obtain ⟨z0, z1⟩ := q
    refine tr_plain_bind (claimSeedWith_zkCall _ _ _) fun seed ↦ ?_
    have hrun := zkRunFrom_treesIn (badBetas (level :: rest)) fuel
      (Model.verifyWhir shape s.commitment (s.claimAt point) (z0, z1))
      (Model.Prover.proveWhir (level :: rest)
        (Model.Prover.levelLanes level s.words.toArray s.randomness)
        [(point.toList, (s.claimAt point).value), (z0, s.commitment.oodValues.1),
          (z1, s.commitment.oodValues.2)] coins) ⟨seed, [], none⟩ []
      [((s.tree, edges), shape.lanes)]
      [level0Commit shape level (Model.Prover.levelLanes level s.words.toArray s.randomness)] []
      (levelShapes rest) (commitShapes_verifyWhir hl _ _ _)
      (commitRows_proveWhir _ _ _ _ _ hcoins)
      (fun τ _ ↦ by
        unfold Model.verifyWhir
        rw [hl]
        exact openMeets hvalid level rest hl τ _ s.words (s.randomness, coins) hx) rfl
      (.cons ⟨hheight, hword⟩ .nil)
    refine tr_bind_plain (hrun.mono fun _ _ h ↦ h.mono fun a ha c hc ↦ by
      rw [List.mem_singleton.mp hc]
      exact ha) fun r ↦ ?_
    rcases r with _ | proof
    · exact plain_pure _
    · refine plain_bind (run_zkCall _ _) fun r' ↦ ?_
      rcases r' with _ | ⟨betas, _⟩
      · exact plain_pure _
      · exact plain_pure _
  · exact tr_pure _

/-- **The tree of the commitment**: `2^logDomain` leaves of `8 2^fold / rate + 1` tree calls each,
the word of `level0Commit` of the lanes of the words and the coins, in one segment whose tree
holds the edges that it returns. -/
theorem zkCommit_shapedTree {shape : Shape} {level : Level}
    {rest : List Level} (hl : Model.zkLevels shape.n shape.logInvRate = level :: rest)
    (words : Vector K (2 ^ shape.n)) (r : LaneRandomness K)
    (hvalid : shape.Valid) :
    LogsAs (zkCommit shape words r) fun res new ↦ (∀ x ∈ res, x.1.words = words ∧
      x.1.randomness = r ∧ x.1.tree.height = level.logDomain ∧
        x.1.tree.word = (level0Commit shape level
          (Model.Prover.levelLanes level words.toArray r)).2.2) ∧
      ∀ a : Trees, ∃ t, Segments a new (a ++ [t]) ∧ (t.length = 2 ^ level.logDomain ∧
        ∀ c ∈ t, c.length = 8 * 2 ^ level.fold / rate + 1) ∧
          ∀ x ∈ res, EdgesIn (a ++ [t]) x.2 := by
  unfold zkCommit
  simp only [hvalid, ↓reduceIte, hl]
  refine ((reservedTree _ _).bind fun p ↦ (?_ : LogsAs _ fun res new ↦ Plain new ∧
      ∀ x ∈ res, x.1.words = words ∧ x.1.randomness = r ∧ x.1.tree = p.1 ∧
        x.2 = p.2)).mono ?_
  · obtain ⟨tree, edges⟩ := p
    refine ((oodPointsWith_zkCall _ _).bind fun q ↦ (?_ : LogsAs _ fun res new ↦
      Plain new ∧ ∀ x ∈ res, x.1.words = words ∧ x.1.randomness = r ∧
        x.1.tree = tree ∧ x.2 = edges)).mono fun _ _ ⟨_, _, _, h, h₁, h₂, h₃⟩ ↦
          ⟨h ▸ plain_append.mpr ⟨h₁, h₂⟩, h₃⟩
    obtain ⟨z0, z1⟩ := q
    exact (pure _).mono fun _ _ ⟨hb, hn⟩ ↦ ⟨hn ▸ ⟨rfl, rfl⟩, by simp [hb]⟩
  · rintro res _ ⟨p, _, l₂, rfl, ⟨hph, hpw, calls, parents, hp, rfl, hplain, hf⟩, h₂, h₃⟩
    refine ⟨fun x hx ↦ ?_, fun a ↦ ⟨calls, ?_, ⟨by simpa using hf.length_eq.symm,
      fun c hc ↦ ?_⟩, fun x hx e he ↦ ?_⟩⟩
    · obtain ⟨hw, hr, ht, -⟩ := h₃ x hx
      exact ⟨hw, hr, by rw [ht, hph], by rw [ht, hpw]; rfl⟩
    · rw [List.append_assoc]
      exact .tree calls (isLeafCalls_of_forall₂ hf)
        (Segments.of_plain (plain_append.mpr ⟨hplain, h₂⟩))
    · obtain ⟨v, -, ys, hys, rfl⟩ := List.exists_of_forall₂_mem hf hc
      rw [leafCalls, length_absorbCalls _ _ _ _ hys, length_flatMap_toBytes, length_firstWord]
    · rw [(h₃ x hx).2.2.2, hp] at he
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
      exact ⟨calls, by simp, by simpa using hc⟩

/-- **A tree, then trees of the shapes** `shapes` from the trees that hold what the first part
returns. -/
theorem tr_bind_tree {α β : Type} {g : ZkComp α} {f : α → ZkComp β} {A : α → Prop}
    {E : α → Trees → Prop} {H : Trees → Prop} {s : ℕ × ℕ} {shapes : List (ℕ × ℕ)}
    {Q : β → Prop}
    (hg : LogsAs g fun x new ↦ A x ∧ ∀ a : Trees, ∃ t, Segments a new (a ++ [t]) ∧
      (t.length = 2 ^ s.1 ∧ ∀ c ∈ t, c.length = 8 * s.2 / rate + 1) ∧ E x (a ++ [t]))
    (hf : ∀ x, A x → LogsAs (f x) fun r new ↦ Q r ∧ TreesIn (E x) shapes new) :
    LogsAs (g >>= f) fun r new ↦ Q r ∧ TreesIn H (s :: shapes) new := by
  refine (hg.bind fun x ↦ (?_ : LogsAs (f x) fun r new ↦
    A x → Q r ∧ TreesIn (E x) shapes new)).mono fun _ _ ⟨x, l₁, l₂, hn, ⟨hA, hseg⟩, hf₂⟩ ↦ ?_
  · by_cases hA : A x
    · exact (hf x hA).mono fun _ _ h _ ↦ h
    · exact (LogsAs.all _).mono fun _ _ _ h ↦ absurd h hA
  · obtain ⟨hQ, hT⟩ := hf₂ hA
    refine ⟨hQ, fun a _ ↦ ?_⟩
    obtain ⟨t, hs, hshape, he⟩ := hseg a
    obtain ⟨T, hs₂, hT₂⟩ := hT _ he
    refine ⟨t :: T, ?_, ?_⟩
    · rw [hn]
      simpa using hs.append hs₂
    · simp only [ShapedTrees, List.length_cons, List.take_succ_cons]
      exact .cons hshape hT₂

end LogsAs

/-- **The shapes of the trees of a run of shape `shape`**: the tree of level `0`, then those of the
levels after it. -/
def gameShapes (shape : Shape) : List (ℕ × ℕ) :=
  match Model.zkLevels shape.n shape.logInvRate with
  | level :: rest => (level.logDomain, 2 ^ level.fold) :: levelShapes rest
  | [] => []

namespace LogsAs

/-- The end of the game: the bit of the adversary and the shape. -/
theorem final (c : Rpm.Comp Bool) (shape : Shape) :
    LogsAs (Zk.toZkComp c >>= fun bit ↦ (Pure.pure (bit, shape) : ZkComp (Bool × Shape)))
      fun res new ↦ res.2 = shape ∧ Plain new :=
  ((toZkComp c).bind fun _ ↦ pure _).mono fun _ _ ⟨_, _, _, h, h₁, hb, h₂⟩ ↦
    ⟨by rw [hb], by rw [h, h₂, List.append_nil]; exact h₁⟩

/-- **The trees of the real game** have the shapes `gameShapes` of its shape. -/
theorem sizedZkGame_treesIn (adversary : ZeroKnowledgeAdversary) :
    LogsAs (sizedZkGame adversary) fun res new ↦
      TreesIn (fun _ ↦ True) (gameShapes res.2) new := by
  unfold sizedZkGame
  refine ((toZkComp _).bind fun p ↦ (?_ : LogsAs _ fun (res : Bool × Shape) new ↦
    TreesIn (fun _ ↦ True) (gameShapes res.2) new)).mono fun _ _ ⟨_, _, _, h, h₁, h₂⟩ ↦
      h ▸ treesIn_plain_append h₁ h₂
  obtain ⟨⟨choice, hvalid⟩, state⟩ := p
  dsimp only
  refine (bind_cond
    (A := fun r ↦ r ∈ support (Model.Prover.sampleCommitRandomness choice.shape).toProbComp)
    (R := Plain) ((toZkComp_coins _).and (toZkComp _)) fun r hr ↦ (?_ : LogsAs _
      fun (res : Bool × Shape) new ↦ TreesIn (fun _ ↦ True) (gameShapes res.2) new)).mono
        fun _ _ ⟨_, _, h, h₁, h₂⟩ ↦ h ▸ treesIn_plain_append h₁ h₂
  obtain ⟨level, next, more, hlev⟩ := exists_zkLevels_cons hvalid
  generalize next :: more = rest at hlev
  refine (tr_bind_tree (A := fun commit ↦ ∀ x ∈ commit, x.1.words = choice.words ∧
      x.1.randomness = r ∧ x.1.tree.height = level.logDomain ∧
        x.1.tree.word = (level0Commit choice.shape level
          (Model.Prover.levelLanes level choice.words.toArray r)).2.2)
    (E := fun commit a ↦ ∀ x ∈ commit, EdgesIn a x.2) (H := fun _ ↦ True)
    (s := (level.logDomain, 2 ^ level.fold)) (Q := fun (res : Bool × Shape) ↦ res.2 = choice.shape)
    (zkCommit_shapedTree hlev _ _ hvalid) fun commit hc ↦ (?_ : LogsAs _
      fun (res : Bool × Shape) new ↦ res.2 = choice.shape ∧
        TreesIn (fun a ↦ ∀ x ∈ commit, EdgesIn a x.2) (levelShapes rest) new)).mono
          fun res _ ⟨h₂, h₃⟩ ↦ by
        rw [h₂, gameShapes, hlev]
        exact h₃
  refine ((toZkComp _).bind fun q ↦ (?_ : LogsAs _ fun (res : Bool × Shape) new ↦
    res.2 = choice.shape ∧ TreesIn (fun a ↦ ∀ x ∈ commit, EdgesIn a x.2) (levelShapes rest)
      new)).mono fun _ _ ⟨_, _, _, h, h₁, h₂, h₃⟩ ↦ ⟨h₂, h ▸ treesIn_plain_append h₁ h₃⟩
  obtain ⟨point, state⟩ := q
  dsimp only
  rcases commit with _ | ⟨committed, edges⟩
  · refine ((pure _).bind fun _ ↦ final _ _).mono
      fun _ _ ⟨_, _, _, h, ⟨_, h₁⟩, h₂, h₃⟩ ↦ ⟨h₂, ?_⟩
    rw [h, h₁, List.nil_append]
    exact treesIn_of_plain _ _ h₃
  · obtain ⟨hw, hr', hheight, hword⟩ := hc _ rfl
    refine (bind_cond
      (A := fun coins ↦ coins ∈
        support (Model.Prover.sampleProveRandomness choice.shape).toProbComp)
      (R := Plain) ((toZkComp_coins _).and (toZkComp _)) fun coins hcoins ↦
        ((zkOpen_treesIn hlev committed edges point coins _
          hheight (by rw [hword, hw, hr']) (by
            rw [hr']
            simp only [honestCoins, mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
            exact ⟨r, hr, coins, hcoins, rfl⟩)).bind fun _ ↦ final _ _)).mono
      fun _ _ ⟨_, _, h, hp, _, _, _, h', ht, hb, hpl⟩ ↦ ⟨hb, ?_⟩
    rw [h, h']
    exact treesIn_plain_append hp (treesIn_append_plain (ht.mono fun a ha ↦ ha _ rfl) hpl)

end LogsAs

/-! ## The index rule -/

private theorem zipIdx_leafWords : ∀ (pre rest : List Level), pre ≠ [] →
    (rest.zipIdx pre.length).map (fun (l, i) ↦ (l.logDomain, 8 * leafWords (pre ++ rest) i l /
      rate + 1)) = (levelShapes rest).map fun s ↦ (s.1, 8 * s.2 / rate + 1)
  | _, [], _ => rfl
  | pre, next :: more, hpre => by
    have hk : pre.length ≠ 0 := by simpa using hpre
    have ih := zipIdx_leafWords (pre ++ [next]) more (by simp)
    simp only [List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append] at ih
    rw [List.zipIdx_cons, List.map_cons, ih, levelShapes, List.map_cons]
    simp only [leafWords, hk, ↓reduceIte, List.length_append, List.length_cons]
    by_cases hm : more = []
    · simp [hm]
    · have : more.length ≠ 0 := by simpa using hm
      simp only [hm, ↓reduceIte]
      simp only [show pre.length + 1 ≠ pre.length + (more.length + 1) by omega, ↓reduceIte]

/-- **The trees of a run** in `treeShapes` are those of `gameShapes`, with the tree calls of a leaf
for its width. -/
theorem treeShapes_eq (shape : Shape) :
    treeShapes shape = (gameShapes shape).map fun s ↦ (s.1, 8 * s.2 / rate + 1) := by
  unfold treeShapes gameShapes
  rcases Model.zkLevels shape.n shape.logInvRate with _ | ⟨level, rest⟩
  · rfl
  · have h := zipIdx_leafWords [level] rest (by simp)
    simp only [List.length_singleton, List.singleton_append] at h
    dsimp only
    rw [List.zipIdx_cons, List.map_cons, Nat.zero_add, h, List.map_cons]
    simp [leafWords]

/-- **The index rule**: every log of `loggedZkRun` has segments whose trees have the shapes of
`treeShapes` of its shape, tree `i` with `2^height` leaves of `count` tree calls each,
`(treeShapes shape)[i]? = some (height, count)`. So call `b` of leaf `v` of tree `i` is the tree
call of index `treeCallIndex shape i v b` (`treeCallAt_flatten`). -/
theorem treeIndexRule_segments (adversary : ZeroKnowledgeAdversary) :
    ∀ z ∈ support (loggedZkRun adversary), ∃ trees, Segments [] z.2 trees ∧
      List.Forall₂ (fun t s ↦ t.length = 2 ^ s.1 ∧ ∀ c ∈ t, c.length = s.2) trees
        ((treeShapes z.1.2).take trees.length) := by
  intro z hz
  rw [loggedZkRun, loggedIdealRun, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨new, hnew, hT⟩ := LogsAs.sizedZkGame_treesIn adversary [] [] w hw
  rw [List.nil_append] at hnew
  obtain ⟨T, hs, hT⟩ := hT [] trivial
  refine ⟨T, by rw [hnew]; simpa using hs, ?_⟩
  rw [treeShapes_eq, ← List.map_take]
  exact List.forall₂_map_right_iff.mpr hT

/-- The entry of call `b` of leaf `v` of tree `i` in a list of calls of trees of the shapes `S`,
`treeCallAt` at the shapes `S`. -/
def callAt {γ : Type} (S : List (ℕ × ℕ)) (calls : List γ) (i v b : ℕ) : Option γ :=
  match S[i]? with
  | some (height, count) =>
    if v < 2 ^ height ∧ b < count then
      calls[((S.take i).map fun (height, calls) ↦ 2 ^ height * calls).sum + v * (S.getD i (0, 0)).2
        + b]?
    else none
  | none => none

private theorem getElem?_flatten_of_length {γ : Type} {c : ℕ} :
    ∀ (t : List (List γ)), (∀ l ∈ t, l.length = c) → ∀ {v b : ℕ}, b < c →
      t.flatten[v * c + b]? = (t[v]?).bind (·[b]?)
  | [], _, _, _, _ => by simp
  | l :: t, ht, v, b, hb => by
    have hl : l.length = c := ht l List.mem_cons_self
    rcases v with _ | v
    · simp [List.getElem?_append_left (hl ▸ hb : b < l.length), hl ▸ hb]
    · rw [List.flatten_cons, show (v + 1) * c + b = l.length + (v * c + b) by rw [hl]; ring,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        getElem?_flatten_of_length t (fun l' hl' ↦ ht l' (List.mem_cons_of_mem _ hl')) hb]
      simp

private theorem callAt_flatten {γ : Type} : ∀ (T : List (List (List γ))) (S : List (ℕ × ℕ)),
    List.Forall₂ (fun t s ↦ t.length = 2 ^ s.1 ∧ ∀ c ∈ t, c.length = s.2) T (S.take T.length) →
    ∀ i v b, callAt S (T.map List.flatten).flatten i v b = (T[i]?.bind (·[v]?)).bind (·[b]?)
  | [], S, _, i, v, b => by
    simp only [callAt, List.map_nil, List.flatten_nil, List.getElem?_nil]
    split <;> simp
  | t :: T, [], h, _, _, _ => by simp at h
  | t :: T, s :: S, h, i, v, b => by
    simp only [List.length_cons, List.take_succ_cons, List.forall₂_cons] at h
    obtain ⟨⟨ht, hc⟩, h⟩ := h
    have hlen : (t.flatten).length = 2 ^ s.1 * s.2 := by
      rw [List.length_flatten, List.map_congr_left hc]
      simp [ht]
    rcases i with _ | i
    · simp only [callAt, List.getElem?_cons_zero, List.take_zero, List.map_nil, List.sum_nil,
        List.getD_cons_zero, zero_add, List.map_cons, List.flatten_cons]
      by_cases hvb : v < 2 ^ s.1 ∧ b < s.2
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hvb h), List.getElem?_append_left (by
          rw [hlen]; nlinarith [hvb.1, hvb.2]), getElem?_flatten_of_length t hc hvb.2]
        simp
      · simp only [hvb, ↓reduceIte]
        by_cases hv : v < 2 ^ s.1
        · have hb : ¬ b < s.2 := fun hb ↦ hvb ⟨hv, hb⟩
          have hv' : v < t.length := ht ▸ hv
          rw [Option.bind_some, List.getElem?_eq_getElem hv', Option.bind_some,
            List.getElem?_eq_none (by rw [hc _ (List.getElem_mem hv')]; omega)]
        · simp [List.getElem?_eq_none (by rw [ht]; omega : t.length ≤ v)]
    · have ih := callAt_flatten T S h i v b
      simp only [List.getElem?_cons_succ] at ih ⊢
      rw [← ih]
      simp only [callAt, List.getElem?_cons_succ, List.take_succ_cons, List.map_cons,
        List.sum_cons, List.getD_cons_succ, List.flatten_cons]
      split
      · split
        · rw [List.getElem?_append_right (by omega), hlen]
          congr 1
          omega
        · rfl
      · rfl

/-- **Call `b` of leaf `v` of tree `i`** of trees of the shapes `treeShapes shape` is the tree
call of the run at its index. -/
theorem treeCallAt_flatten {shape : Shape} {trees : Trees}
    (h : List.Forall₂ (fun t s ↦ t.length = 2 ^ s.1 ∧ ∀ c ∈ t, c.length = s.2) trees
      ((treeShapes shape).take trees.length)) (i v b : ℕ) :
    treeCallAt shape ((trees.map List.flatten).flatten) i v b =
      (trees[i]?.bind (·[v]?)).bind (·[b]?) :=
  callAt_flatten trees (treeShapes shape) h i v b

end

end LeanPcs.Zk
