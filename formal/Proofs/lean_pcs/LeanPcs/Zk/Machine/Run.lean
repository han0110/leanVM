/-
  LeanPcs.Zk.Machine.Run

  The steps of the run of the honest opening against the verifier program on a fixed tape of
  challenges.
-/

module

public import LeanPcs.Zk.Machine.Causal
public import LeanPcs.Zk.Hvzk.Honest
import LeanVM.Prover.Corr
import LeanPcs.Sound.Chain
import LeanPcs.Parameters.Shape

/-!
# The run on a tape

On the machine `onTape τ` the challenge number `q` is `τ q`. The run of a prover's program against a
`PcsProgram` then reads its challenges from the tape in sample order. A step of the verifier is a
lifted stock program (`PcsProgram.lift`), and the steps below run it beside the matching step of
the prover's program.

* `lift_bind`, `pcsBind_assoc`: a lifted program then more, and the order of binds.
* `causalRun_sendList`, `causalRun_sampleN`, `causalRun_grindBits`, `causalRun_commitS`,
  `causalRun_queryS`, `causalRun_follow`: the steps of the run, the challenges read from the tape.
* `meets_sendList`, `meets_sampleN`, `meets_follow`, `meets_sumcheckBy`: the same steps for
  `Meets`.
* `roundEvents`, `sampleCount_roundEvents`, `answerOf_append`, `causalRun_bind_ret`: the events
  of the rounds, and a program that returns `f` of its value.
* `TailFit`, `fit_tailAt`, `run_open`: the challenges of a tape fit the levels, and two honest
  openings with equal views on a tape are alike, with no condition on the pad weights.
  `run_open_words` is the same against other commitments with the same answers.
* `LanesFit`, `CoinsFit`, `runsAlike_whirLevels`, `meets_open`: the honest opening meets the
  program on every tape if its coins have the lengths of the levels, with no condition on the pad
  weights.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.Complete LeanVM.Prover LeanPcs LeanPcs.Prover OracleComp

@[expose] public section

/-- The challenges of two histories add. -/
theorem sampleCount_append (h g : List Ev) :
    sampleCount (h ++ g) = sampleCount h + sampleCount g := by
  induction h with
  | nil => simp [sampleCount]
  | cons e h ih => cases e <;> simp only [sampleCount, List.cons_append, ih]; omega

/-- A lifted stock program then more is the lift of its moves then more. -/
theorem lift_bind {α β : Type} (p : VerifierProgram α) (f : α → VerifierProgram β) :
    PcsProgram.lift (p.bind f) = (PcsProgram.lift p).bind fun a ↦ PcsProgram.lift (f a) := by
  induction p with
  | ret a => rfl
  | fail => rfl
  | read k ih => simp only [VerifierProgram.bind, PcsProgram.lift, PcsProgram.bind, ih]
  | sample k ih => simp only [VerifierProgram.bind, PcsProgram.lift, PcsProgram.bind, ih]
  | grind b k ih => simp only [VerifierProgram.bind, PcsProgram.lift, PcsProgram.bind, ih]
  | commit h w r k ih => simp only [VerifierProgram.bind, PcsProgram.lift, PcsProgram.bind, ih]
  | query i ps k ih => simp only [VerifierProgram.bind, PcsProgram.lift, PcsProgram.bind, ih]

/-- `PcsProgram.bind` is associative. -/
theorem pcsBind_assoc {α β γ : Type} (p : PcsProgram α) (f : α → PcsProgram β)
    (g : β → PcsProgram γ) : (p.bind f).bind g = p.bind fun a ↦ (f a).bind g := by
  induction p with
  | ret a => rfl
  | fail => rfl
  | read k ih => simp only [PcsProgram.bind, ih]
  | sample k ih => simp only [PcsProgram.bind, ih]
  | grind b k ih => simp only [PcsProgram.bind, ih]
  | commit h w r k ih => simp only [PcsProgram.bind, ih]
  | query i ps c k ih => simp only [PcsProgram.bind, ih]

section Steps

variable (τ : ℕ → E) {γ δ : Type}

/-- The challenges of a program that only samples and grinds, read from the tape `τ` from
challenge `p`, and the next challenge. `none` at another move. -/
def onCoins {β : Type} : VerifierProgram β → ℕ → Option (β × ℕ)
  | .ret b, _ => some (b, 0)
  | .sample k, p => (onCoins (k (τ p)) (p + 1)).map fun x ↦ (x.1, x.2 + 1)
  | .grind _ k, p => onCoins k p
  | _, _ => none

/-- The `m` samples `τ p`, `τ (p + 1)`, ... as events. -/
def tapeEvents (p m : ℕ) : List Ev := (List.range m).map fun i ↦ Ev.sample (τ (p + i))

/-- The `m` samples `τ p`, `τ (p + 1)`, ... -/
def tapeValues (p m : ℕ) : List E := (List.range m).map fun i ↦ τ (p + i)

/-- The first of `m + 1` events from `p` is the sample `τ p`. -/
theorem tapeEvents_succ (p m : ℕ) :
    tapeEvents τ p (m + 1) = Ev.sample (τ p) :: tapeEvents τ (p + 1) m := by
  simp [tapeEvents, List.range_succ_eq_map, Nat.add_assoc, Nat.add_comm 1]

/-- The first of `m + 1` samples from `p` is `τ p`. -/
theorem tapeValues_succ (p m : ℕ) : tapeValues τ p (m + 1) = τ p :: tapeValues τ (p + 1) m := by
  simp [tapeValues, List.range_succ_eq_map, Nat.add_assoc, Nat.add_comm 1]

/-- **The run of `sendList`** against `readScalars` reads the scalars in order. -/
theorem causalRun_sendList (F : Unit → Script γ) (G : List E → PcsProgram δ) (cs : Commits) :
    ∀ (xs : List E) (h : List Ev),
    causalRun (onTape τ) ((Script.sendList xs).bind F)
      ((PcsProgram.lift (VerifierProgram.readScalars xs.length)).bind G) cs h =
      causalRun (onTape τ) (F ()) (G xs) cs (h ++ xs.map Ev.read)
  | [], h => by
    simp [Script.sendList, VerifierProgram.readScalars, PcsProgram.lift, PcsProgram.bind]
  | x :: xs, h => by
    have ih := causalRun_sendList (fun _ ↦ F ()) (fun ys ↦ G (x :: ys)) cs xs (h ++ [Ev.read x])
    simp only [Script.sendList, List.length_cons, VerifierProgram.readScalars,
      VerifierProgram.readScalar, VerifierProgram.bind_eq, VerifierProgram.pure_eq,
      VerifierProgram.bind, Script.bind, causalRun, lift_bind,
      pcsBind_assoc, PcsProgram.lift, PcsProgram.bind] at ih ⊢
    rw [ih]
    simp

private theorem causalRun_sendList_of_length (F : Unit → Script γ) (G : List E → PcsProgram δ)
    (cs : Commits) {xs : List E} {n : ℕ} (hn : xs.length = n) (h : List Ev) :
    causalRun (onTape τ) ((Script.sendList xs).bind F)
      ((PcsProgram.lift (VerifierProgram.readScalars n)).bind G) cs h =
      causalRun (onTape τ) (F ()) (G xs) cs (h ++ xs.map Ev.read) := by
  subst hn
  exact causalRun_sendList τ F G cs xs h

/-- The run of `sendE` against `readScalar`. -/
theorem causalRun_sendE (x : E) (F : Unit → Script γ) (G : E → PcsProgram δ) (cs : Commits)
    (h : List Ev) :
    causalRun (onTape τ) ((Script.sendE x).bind F)
      ((PcsProgram.lift VerifierProgram.readScalar).bind G) cs h =
      causalRun (onTape τ) (F ()) (G x) cs (h ++ [Ev.read x]) := rfl

/-- The run of `sampleE` against `sampleChallenge` reads the next challenge of the tape. -/
theorem causalRun_sampleE (F : E → Script γ) (G : E → PcsProgram δ) (cs : Commits)
    (h : List Ev) :
    causalRun (onTape τ) (Script.sampleE.bind F)
      ((PcsProgram.lift VerifierProgram.sampleChallenge).bind G) cs h =
      causalRun (onTape τ) (F (τ (sampleCount h))) (G (τ (sampleCount h))) cs
        (h ++ [Ev.sample (τ (sampleCount h))]) := rfl

/-- **The run of `sampleN`** reads the next `n` challenges of the tape. -/
theorem causalRun_sampleN (cs : Commits) : ∀ (n : ℕ) (h : List Ev) (F : List E → Script γ)
    (G : List E → PcsProgram δ),
    causalRun (onTape τ) ((Script.sampleN n).bind F)
      ((PcsProgram.lift (VerifierProgram.sampleChallenges n)).bind G) cs h =
      causalRun (onTape τ) (F (tapeValues τ (sampleCount h) n))
        (G (tapeValues τ (sampleCount h) n)) cs
        (h ++ tapeEvents τ (sampleCount h) n)
  | 0, h, _, _ => by
    simp only [tapeValues, List.range_zero, List.map_nil, tapeEvents, List.append_nil]
    rfl
  | n + 1, h, F, G => by
    simp only [Script.sampleN, VerifierProgram.sampleChallenges, Script.bind_eq,
      VerifierProgram.bind_eq, Script.bind_assoc, Script.sampleE,
      VerifierProgram.sampleChallenge, Script.bind, PcsProgram.bind, causalRun,
      Script.pure_eq, VerifierProgram.pure_eq, lift_bind, pcsBind_assoc, PcsProgram.lift]
    rw [causalRun_sampleN cs n]
    simp only [onTape, sampleCount_append, sampleCount, tapeEvents_succ, tapeValues_succ,
      List.append_assoc, List.cons_append, List.nil_append, Nat.zero_add]

/-- A grind is not in the history. -/
theorem causalRun_grindBits (bits : ℕ) (F : Unit → Script γ) (G : Unit → PcsProgram δ)
    (cs : Commits) (h : List Ev) :
    causalRun (onTape τ) ((Script.grindBits bits).bind F)
      ((PcsProgram.lift (VerifierProgram.grindProofOfWork bits)).bind G) cs h =
      causalRun (onTape τ) (F ()) (G ()) cs h := by
  by_cases hb : bits = 0 <;>
    simp [Script.grindBits, VerifierProgram.grindProofOfWork, hb, Script.bind,
      PcsProgram.bind, causalRun, PcsProgram.lift]

/-- A commitment adds its word to the commitments, not to the history. -/
theorem causalRun_commitS (W : Word) (ht w r : ℕ) (F : Unit → Script γ)
    (G : Unit → PcsProgram δ) (cs : Commits) (h : List Ev) :
    causalRun (onTape τ) ((Script.commitS W).bind F)
      ((PcsProgram.lift (VerifierProgram.readCommitment ht w r)).bind G) cs h =
      causalRun (onTape τ) (F ()) (G ()) (cs ++ [(ht, w, W)]) h := rfl

/-- **An opening** adds the rows that the commitments answer to the history. -/
theorem causalRun_queryS {cs : Commits} {i : ℕ} {ps : List ℕ} {rows : List (List K)}
    (hrows : answerOf cs i ps = some rows) (F : List (List K) → Script γ)
    (c : ℕ → List K → List K) (G : List (List K) → PcsProgram δ) (h : List Ev) :
    causalRun (onTape τ) (Script.queryS.bind F) ((PcsProgram.queryOpenings i ps c).bind G) cs
      h = causalRun (onTape τ) (F rows) (G rows) cs (h ++ [Ev.query rows]) := by
  simp [Script.queryS, PcsProgram.queryOpenings, Script.bind, PcsProgram.bind,
    causalRun, hrows]

/-- **The run of `Script.follow Q`** against `Q` reads the challenges of `onCoins`. -/
theorem causalRun_follow {β : Type} [Inhabited β] (F : β → Script γ)
    (G : β → PcsProgram δ) (cs : Commits) : ∀ (Q : VerifierProgram β) (h : List Ev)
    {b : β} {m : ℕ}, onCoins τ Q (sampleCount h) = some (b, m) →
    causalRun (onTape τ) ((Script.follow Q).bind F) ((PcsProgram.lift Q).bind G) cs h =
      causalRun (onTape τ) (F b) (G b) cs (h ++ tapeEvents τ (sampleCount h) m)
  | .ret _, h, _, _, e => by
    simp only [onCoins, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simp only [PcsProgram.lift, tapeEvents, List.range_zero, List.map_nil, List.append_nil]
    rfl
  | .sample k, h, _, _, e => by
    simp only [onCoins, Option.map_eq_some_iff] at e
    obtain ⟨⟨b, m⟩, e, he⟩ := e
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have ih := causalRun_follow F G cs (k (τ (sampleCount h)))
      (h ++ [Ev.sample (τ (sampleCount h))]) (by simpa [sampleCount_append, sampleCount] using e)
    simp only [Script.follow, Script.bind, PcsProgram.lift, PcsProgram.bind, causalRun, onTape]
    rw [ih]
    simp [sampleCount_append, sampleCount, tapeEvents_succ]
  | .grind _ k, h, _, _, e => causalRun_follow F G cs k h e
  | .fail, _, _, _, e | .read _, _, _, _, e | .commit _ _ _ _, _, _, _, e
  | .query _ _ _, _, _, _, e => by simp [onCoins] at e

/-- `causalRun_follow` with the count of challenges of the history given as `p`. -/
theorem causalRun_follow' {β : Type} [Inhabited β] (F : β → Script γ)
    (G : β → PcsProgram δ) (cs : Commits) (Q : VerifierProgram β) (h : List Ev) {p : ℕ}
    (hp : sampleCount h = p) {b : β} {m : ℕ} (e : onCoins τ Q p = some (b, m)) :
    causalRun (onTape τ) ((Script.follow Q).bind F) ((PcsProgram.lift Q).bind G) cs h =
      causalRun (onTape τ) (F b) (G b) cs (h ++ tapeEvents τ p m) := by
  subst hp
  exact causalRun_follow τ F G cs Q h e

/-- **The prover's program meets the verifier's program** through the steps above, as their runs
say. -/
theorem meets_sendList (F : Unit → Script γ) (G : List E → PcsProgram δ) (cs : Commits) :
    ∀ (xs : List E) (h : List Ev),
    Meets (onTape τ) ((Script.sendList xs).bind F)
      ((PcsProgram.lift (VerifierProgram.readScalars xs.length)).bind G) cs h ↔
      Meets (onTape τ) (F ()) (G xs) cs (h ++ xs.map Ev.read)
  | [], h => by
    simp [Script.sendList, VerifierProgram.readScalars, PcsProgram.lift, PcsProgram.bind]
  | x :: xs, h => by
    have ih := meets_sendList (fun _ ↦ F ()) (fun ys ↦ G (x :: ys)) cs xs (h ++ [Ev.read x])
    simp only [Script.sendList, List.length_cons, VerifierProgram.readScalars,
      VerifierProgram.readScalar, VerifierProgram.bind_eq, VerifierProgram.pure_eq,
      VerifierProgram.bind, Script.bind, Meets, lift_bind,
      pcsBind_assoc, PcsProgram.lift, PcsProgram.bind] at ih ⊢
    rw [ih]
    simp

private theorem meets_sendList_of_length (F : Unit → Script γ) (G : List E → PcsProgram δ)
    (cs : Commits) {xs : List E} {n : ℕ} (hn : xs.length = n) (h : List Ev) :
    Meets (onTape τ) ((Script.sendList xs).bind F)
      ((PcsProgram.lift (VerifierProgram.readScalars n)).bind G) cs h ↔
      Meets (onTape τ) (F ()) (G xs) cs (h ++ xs.map Ev.read) := by
  subst hn
  exact meets_sendList τ F G cs xs h

private theorem meets_sendE (x : E) (F : Unit → Script γ) (G : E → PcsProgram δ) (cs : Commits)
    (h : List Ev) :
    Meets (onTape τ) ((Script.sendE x).bind F)
      ((PcsProgram.lift VerifierProgram.readScalar).bind G) cs h ↔
      Meets (onTape τ) (F ()) (G x) cs (h ++ [Ev.read x]) := Iff.rfl

private theorem meets_sampleE (F : E → Script γ) (G : E → PcsProgram δ) (cs : Commits)
    (h : List Ev) :
    Meets (onTape τ) (Script.sampleE.bind F)
      ((PcsProgram.lift VerifierProgram.sampleChallenge).bind G) cs h ↔
      Meets (onTape τ) (F (τ (sampleCount h))) (G (τ (sampleCount h))) cs
        (h ++ [Ev.sample (τ (sampleCount h))]) := Iff.rfl

/-- **The prover's program meets the verifier's program along `sampleN n`** exactly when it meets it
after the `n` samples of the tape. -/
theorem meets_sampleN (cs : Commits) : ∀ (n : ℕ) (h : List Ev) (F : List E → Script γ)
    (G : List E → PcsProgram δ),
    Meets (onTape τ) ((Script.sampleN n).bind F)
      ((PcsProgram.lift (VerifierProgram.sampleChallenges n)).bind G) cs h ↔
      Meets (onTape τ) (F (tapeValues τ (sampleCount h) n))
        (G (tapeValues τ (sampleCount h) n)) cs (h ++ tapeEvents τ (sampleCount h) n)
  | 0, h, _, _ => by
    simp only [tapeValues, List.range_zero, List.map_nil, tapeEvents, List.append_nil]
    rfl
  | n + 1, h, F, G => by
    simp only [Script.sampleN, VerifierProgram.sampleChallenges, Script.bind_eq,
      VerifierProgram.bind_eq, Script.bind_assoc, Script.sampleE,
      VerifierProgram.sampleChallenge, Script.bind, PcsProgram.bind, Meets,
      Script.pure_eq, VerifierProgram.pure_eq, lift_bind, pcsBind_assoc, PcsProgram.lift]
    rw [meets_sampleN cs n]
    simp only [onTape, sampleCount_append, sampleCount, tapeEvents_succ, tapeValues_succ,
      List.append_assoc, List.cons_append, List.nil_append, Nat.zero_add]

private theorem meets_grindBits (bits : ℕ) (F : Unit → Script γ) (G : Unit → PcsProgram δ)
    (cs : Commits) (h : List Ev) :
    Meets (onTape τ) ((Script.grindBits bits).bind F)
      ((PcsProgram.lift (VerifierProgram.grindProofOfWork bits)).bind G) cs h ↔
      Meets (onTape τ) (F ()) (G ()) cs h := by
  by_cases hb : bits = 0 <;>
    simp [Script.grindBits, VerifierProgram.grindProofOfWork, hb, Script.bind,
      PcsProgram.bind, Meets, PcsProgram.lift]

private theorem meets_queryS {cs : Commits} {i : ℕ} {ps : List ℕ} {rows : List (List K)}
    (hrows : answerOf cs i ps = some rows) (F : List (List K) → Script γ)
    (c : ℕ → List K → List K) (G : List (List K) → PcsProgram δ) (h : List Ev) :
    Meets (onTape τ) (Script.queryS.bind F) ((PcsProgram.queryOpenings i ps c).bind G) cs h ↔
      Meets (onTape τ) (F rows) (G rows) cs (h ++ [Ev.query rows]) := by
  simp [Script.queryS, PcsProgram.queryOpenings, Script.bind, PcsProgram.bind, Meets,
    hrows]

/-- **The prover's program meets the verifier's program along `Script.follow Q`** exactly when it
meets it after the challenges of `onCoins`. -/
theorem meets_follow {β : Type} [Inhabited β] (F : β → Script γ)
    (G : β → PcsProgram δ) (cs : Commits) : ∀ (Q : VerifierProgram β) (h : List Ev)
    {b : β} {m : ℕ}, onCoins τ Q (sampleCount h) = some (b, m) →
    (Meets (onTape τ) ((Script.follow Q).bind F) ((PcsProgram.lift Q).bind G) cs h ↔
      Meets (onTape τ) (F b) (G b) cs (h ++ tapeEvents τ (sampleCount h) m))
  | .ret _, h, _, _, e => by
    simp only [onCoins, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simp only [PcsProgram.lift, tapeEvents, List.range_zero, List.map_nil, List.append_nil]
    rfl
  | .sample k, h, _, _, e => by
    simp only [onCoins, Option.map_eq_some_iff] at e
    obtain ⟨⟨b, m⟩, e, he⟩ := e
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have ih := meets_follow F G cs (k (τ (sampleCount h)))
      (h ++ [Ev.sample (τ (sampleCount h))]) (by simpa [sampleCount_append, sampleCount] using e)
    simp only [Script.follow, Script.bind, PcsProgram.lift, PcsProgram.bind, Meets, onTape]
    rw [ih]
    simp [sampleCount_append, sampleCount, tapeEvents_succ]
  | .grind _ k, h, _, _, e => by
    simp only [Script.follow, Script.bind, PcsProgram.lift, PcsProgram.bind, Meets]
    exact meets_follow F G cs k h e
  | .fail, _, _, _, e | .read _, _, _, _, e | .commit _ _ _ _, _, _, _, e
  | .query _ _ _, _, _, _, e => by simp [onCoins] at e

private theorem meets_follow' {β : Type} [Inhabited β] (F : β → Script γ)
    (G : β → PcsProgram δ) (cs : Commits) (Q : VerifierProgram β) (h : List Ev) {p : ℕ}
    (hp : sampleCount h = p) {b : β} {m : ℕ} (e : onCoins τ Q p = some (b, m)) :
    Meets (onTape τ) ((Script.follow Q).bind F) ((PcsProgram.lift Q).bind G) cs h ↔
      Meets (onTape τ) (F b) (G b) cs (h ++ tapeEvents τ p m) := by
  subst hp
  exact meets_follow τ F G cs Q h e

/-- The events of the rounds, the pair `(c_0, c_2)` of each round, then its challenge. -/
def roundEvents (msgs : List (E × E)) (γ : List E) : List Ev :=
  (msgs.zip γ).flatMap fun ((a, b), c) ↦ [Ev.read a, Ev.read b, Ev.sample c]

/-- The `m` samples from `p` are `m` values. -/
theorem length_tapeValues (p m : ℕ) : (tapeValues τ p m).length = m := by simp [tapeValues]

/-- The events of the rounds hold one challenge for each round. -/
theorem sampleCount_roundEvents : ∀ (γ' : List E) (W M : List (List E)),
    sampleCount (roundEvents (laneRounds γ' W M) γ') = γ'.length
  | [], _, _ => rfl
  | r :: γ', W, M => by
    simp only [laneRounds, roundEvents, List.zip_cons_cons, List.flatMap_cons] at *
    simp only [List.cons_append, sampleCount, List.nil_append, List.length_cons]
    rw [← roundEvents, sampleCount_roundEvents]

private theorem sampleCount_map_read (xs : List E) : sampleCount (xs.map Ev.read) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

/-- The `m` events from `p` hold `m` challenges. -/
theorem sampleCount_tapeEvents (p m : ℕ) : sampleCount (tapeEvents τ p m) = m := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih => rw [tapeEvents_succ, sampleCount, ih]

/-- Commitments appended after the commitment number `i` keep its answer. -/
theorem answerOf_append {cs : Commits} {i : ℕ} (hi : i < cs.length) (l : Commits)
    (ps : List ℕ) : answerOf (cs ++ l) i ps = answerOf cs i ps := by
  simp [answerOf, List.getElem?_append_left hi]

/-- **The run of the rounds** (`laneSumcheck` against `sumcheck`) gives the round messages of
`laneRounds` at the challenges of the tape, the final claim `roundClaim`, and the folded tables. -/
private theorem causalRun_laneSumcheck (cs : Commits) : ∀ (k : ℕ) (W M : List (List E)) (claim : E)
    (h : List Ev) (F : List E × Array E × Array E → Script γ) (G : List E × E → PcsProgram δ),
    causalRun (onTape τ) ((laneSumcheck k W M).bind F)
      ((PcsProgram.lift (sumcheck claim 3 (List.replicate k none))).bind G) cs h =
      causalRun (onTape τ)
        (F (tapeValues τ (sampleCount h) k, cellMajor (foldAll (tapeValues τ (sampleCount h) k) W),
          cellMajor (foldAll (tapeValues τ (sampleCount h) k) M)))
        (G (tapeValues τ (sampleCount h) k, roundClaim claim
          (laneRounds (tapeValues τ (sampleCount h) k) W M) (tapeValues τ (sampleCount h) k))) cs
        (h ++ roundEvents (laneRounds (tapeValues τ (sampleCount h) k) W M)
          (tapeValues τ (sampleCount h) k))
  | 0, W, M, claim, h, F, G => by
    simp [laneSumcheck, sumcheck, tapeValues, roundEvents, foldAll, laneRounds, roundClaim,
      PcsProgram.lift, PcsProgram.bind]
  | k + 1, W, M, claim, h, F, G => by
    simp only [laneSumcheck, sumcheck, List.replicate_succ, Script.bind_assoc,
      VerifierProgram.bind_eq, VerifierProgram.pure_eq,
      sumcheckRoundPoly, VerifierProgram.readScalars, VerifierProgram.readScalar,
      VerifierProgram.sampleChallenge, Script.sendList, Script.sampleE, Script.bind,
      PcsProgram.bind, causalRun, lift_bind,
      pcsBind_assoc, PcsProgram.lift, PcsProgram.bind]
    have hp : polyEval [(laneRound W M).1, claim + sumE [(laneRound W M).2], (laneRound W M).2]
        (τ (sampleCount h)) = (laneRound W M).1 + (claim + (laneRound W M).2) * τ (sampleCount h) +
          (laneRound W M).2 * τ (sampleCount h) ^ 2 := by
      simp only [polyEval, sumE, List.foldr, List.foldl]
      ring
    simp only [onTape, sampleCount_append, sampleCount]
    rw [causalRun_laneSumcheck cs k]
    simp only [tapeValues_succ, foldAll, laneRounds, roundClaim, roundEvents, List.zip_cons_cons,
      List.flatMap_cons, sampleCount_append, sampleCount, List.append_assoc, List.cons_append,
      List.nil_append, List.foldl_cons, Nat.add_zero, Nat.zero_add, hp]

private theorem meets_laneSumcheck (cs : Commits) : ∀ (k : ℕ) (W M : List (List E)) (claim : E)
    (h : List Ev) (F : List E × Array E × Array E → Script γ) (G : List E × E → PcsProgram δ),
    Meets (onTape τ) ((laneSumcheck k W M).bind F)
      ((PcsProgram.lift (sumcheck claim 3 (List.replicate k none))).bind G) cs h ↔
      Meets (onTape τ)
        (F (tapeValues τ (sampleCount h) k, cellMajor (foldAll (tapeValues τ (sampleCount h) k) W),
          cellMajor (foldAll (tapeValues τ (sampleCount h) k) M)))
        (G (tapeValues τ (sampleCount h) k, roundClaim claim
          (laneRounds (tapeValues τ (sampleCount h) k) W M) (tapeValues τ (sampleCount h) k))) cs
        (h ++ roundEvents (laneRounds (tapeValues τ (sampleCount h) k) W M)
          (tapeValues τ (sampleCount h) k))
  | 0, W, M, claim, h, F, G => by
    simp [laneSumcheck, sumcheck, tapeValues, roundEvents, foldAll, laneRounds, roundClaim,
      PcsProgram.lift, PcsProgram.bind]
  | k + 1, W, M, claim, h, F, G => by
    simp only [laneSumcheck, sumcheck, List.replicate_succ, Script.bind_assoc,
      VerifierProgram.bind_eq, VerifierProgram.pure_eq,
      sumcheckRoundPoly, VerifierProgram.readScalars, VerifierProgram.readScalar,
      VerifierProgram.sampleChallenge, Script.sendList, Script.sampleE, Script.bind,
      VerifierProgram.bind, Meets, lift_bind,
      pcsBind_assoc, PcsProgram.lift, PcsProgram.bind]
    have hp : polyEval [(laneRound W M).1, claim + sumE [(laneRound W M).2], (laneRound W M).2]
        (τ (sampleCount h)) = (laneRound W M).1 + (claim + (laneRound W M).2) * τ (sampleCount h) +
          (laneRound W M).2 * τ (sampleCount h) ^ 2 := by
      simp only [polyEval, sumE, List.foldr, List.foldl]
      ring
    simp only [onTape, sampleCount_append, sampleCount]
    rw [meets_laneSumcheck cs k]
    simp only [tapeValues_succ, foldAll, laneRounds, roundClaim, roundEvents, List.zip_cons_cons,
      List.flatMap_cons, sampleCount_append, sampleCount, List.append_assoc, List.cons_append,
      List.nil_append, List.foldl_cons, Nat.add_zero, Nat.zero_add, hp]

/-- **The rounds of `sumcheckBy` on two tables meet the sumcheck of as many rounds**, whatever
continuations that always meet follow them. -/
theorem meets_sumcheckBy (cs : Commits) :
    ∀ (k : ℕ) (st : Array E × Array E) (claim : E) (h : List Ev)
    (F : List E × (Array E × Array E) → Script γ) (G : List E × E → PcsProgram δ),
    (∀ x y h, Meets (onTape τ) (F x) (G y) cs h) →
    Meets (onTape τ) ((sumcheckBy prodRound prodFold (List.replicate k none) st).bind F)
      ((PcsProgram.lift (sumcheck claim 3 (List.replicate k none))).bind G) cs h
  | 0, st, claim, h, F, G, hFG => hFG _ _ _
  | k + 1, st, claim, h, F, G, hFG => by
    obtain ⟨a, b, c, hst⟩ : ∃ a b c, prodRound st = [a, b, c] := by
      match prodRound st, length_prodRound st with
      | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
    simp only [sumcheckBy, sumcheck, List.replicate_succ, Script.bind_assoc,
      VerifierProgram.bind_eq, VerifierProgram.pure_eq,
      sumcheckRoundPoly, VerifierProgram.readScalars, VerifierProgram.readScalar,
      VerifierProgram.sampleChallenge, Script.sampleE, hst, wire, List.headD_cons,
      List.drop_succ_cons, List.drop_zero, Script.sendList, Script.bind, VerifierProgram.bind,
      Meets, lift_bind,
      pcsBind_assoc, PcsProgram.lift, PcsProgram.bind]
    exact meets_sumcheckBy cs k _ _ _ _ _ fun _ _ ↦ hFG _ _

variable {α β : Type} (chal : List Ev → E) in
/-- A program that returns `f` of its value gives the run with `f` of its result. -/
theorem causalRun_bind_ret (f : β → γ) : ∀ (S : Script α) (P : PcsProgram β) (cs : Commits)
    (h : List Ev), causalRun chal S (P.bind fun b ↦ PcsProgram.ret (f b)) cs h =
      ((causalRun chal S P cs h).1, (causalRun chal S P cs h).2.map f)
  | .ret _, P, _, _ => by cases P <;> rfl
  | .send x k, P, cs, h => by
    cases P <;> simp only [PcsProgram.bind, causalRun, Option.map_none]
    exact causalRun_bind_ret f k _ cs _
  | .sample k, P, cs, h => by
    cases P <;> simp only [PcsProgram.bind, causalRun, Option.map_none]
    exact causalRun_bind_ret f _ _ cs _
  | .grind k, P, cs, h => by
    cases P <;> simp only [PcsProgram.bind, causalRun, Option.map_none]
    exact causalRun_bind_ret f k _ cs _
  | .commit _ k, P, cs, h => by
    cases P <;> simp only [PcsProgram.bind, causalRun, Option.map_none]
    exact causalRun_bind_ret f k _ _ _
  | .query k, P, cs, h => by
    cases P <;> simp only [PcsProgram.bind, causalRun, Option.map_none]
    split
    · exact causalRun_bind_ret f _ _ cs _
    · rfl

/-- The weights of the lanes of a level as `Prover.sumcheckRounds` builds them at `ε`: `ε` times the
claim weight plus the mask weight on the mask cells. -/
def roundWeights (level : Level) (weightsOf : E → List (List E)) (epsilon : E) :
    List (List E) :=
  (weightsOf epsilon).zipIdx.map fun (weight, u) ↦
    List.zipWith (fun w s ↦ epsilon * w + s) weight
      (List.replicate (2 ^ level.mainVars + level.seedLen) 0 ++ laneMaskWeight level u ++
        List.replicate level.auxLen 0)

/-- The mask sum that `Prover.sumcheckRounds` sends. -/
def roundMaskSum (level : Level) (lanes : List (List E)) : E :=
  sumE (lanes.zipIdx.map fun (lane, u) ↦
    dot (laneMaskWeight level u)
      ((lane.drop (2 ^ level.mainVars + level.seedLen)).take level.maskLen))

/-- **The run of `Prover.sumcheckRounds`** against the start of a level gives the mask sum, `ε` and
the rounds on the weights `roundWeights`, all challenges from the tape. -/
theorem causalRun_rounds (level : Level) {lanes : List (List E)} {L : ℕ}
    (hlanes : ∀ lane ∈ lanes, lane.length = L) (hcount : lanes.length = 2 ^ level.fold)
    (weightsOf : E → List (List E)) (claim : E → E) (F : Array E × Array E → Script γ)
    (G : E → E → List E × E → PcsProgram δ) (cs : Commits) (h : List Ev)
    (hW : ∀ lane ∈ roundWeights level weightsOf (τ (sampleCount h)), lane.length = L)
    (hWc : (roundWeights level weightsOf (τ (sampleCount h))).length = 2 ^ level.fold) :
    causalRun (onTape τ) ((Prover.sumcheckRounds level lanes weightsOf).bind F)
      ((PcsProgram.lift VerifierProgram.readScalar).bind fun m ↦
        (PcsProgram.lift VerifierProgram.sampleChallenge).bind fun e ↦
          (PcsProgram.lift (sumcheck (m + e * claim e) 3 (List.replicate level.fold none))).bind
            (G m e)) cs h =
      causalRun (onTape τ)
        (F (cellMajor (foldAll (tapeValues τ (sampleCount h + 1) level.fold)
            (roundWeights level weightsOf (τ (sampleCount h)))),
          cellMajor (foldAll (tapeValues τ (sampleCount h + 1) level.fold) lanes)))
        (G (roundMaskSum level lanes) (τ (sampleCount h))
          (tapeValues τ (sampleCount h + 1) level.fold,
            roundClaim (roundMaskSum level lanes + τ (sampleCount h) * claim (τ (sampleCount h)))
              (laneRounds (tapeValues τ (sampleCount h + 1) level.fold)
                (roundWeights level weightsOf (τ (sampleCount h))) lanes)
              (tapeValues τ (sampleCount h + 1) level.fold))) cs
        (h ++ [Ev.read (roundMaskSum level lanes), Ev.sample (τ (sampleCount h))] ++
          roundEvents (laneRounds (tapeValues τ (sampleCount h + 1) level.fold)
            (roundWeights level weightsOf (τ (sampleCount h))) lanes)
            (tapeValues τ (sampleCount h + 1) level.fold)) := by
  simp only [Prover.sumcheckRounds, foldRoundsA, Script.bind_eq, Script.bind_assoc]
  rw [causalRun_sendE, ← roundMaskSum, causalRun_sampleE]
  have hc : sampleCount (h ++ [Ev.read (roundMaskSum level lanes)]) = sampleCount h := by
    simp [sampleCount_append, sampleCount]
  have hs := sumcheckBy_cellMajor level.fold hW hlanes hWc hcount
  simp only [roundWeights] at hs
  simp only [hc, hs, causalRun_laneSumcheck]
  simp [sampleCount_append, sampleCount, roundWeights, Script.bind]

/-- **The prover's program meets the verifier's program along the rounds** of
`Prover.sumcheckRounds` exactly when it meets it after the mask sum, `ε` and the round messages of
`laneRounds` at the challenges of the tape. -/
theorem meets_rounds (level : Level) {lanes : List (List E)} {L : ℕ}
    (hlanes : ∀ lane ∈ lanes, lane.length = L) (hcount : lanes.length = 2 ^ level.fold)
    (weightsOf : E → List (List E)) (claim : E → E) (F : Array E × Array E → Script γ)
    (G : E → E → List E × E → PcsProgram δ) (cs : Commits) (h : List Ev)
    (hW : ∀ lane ∈ roundWeights level weightsOf (τ (sampleCount h)), lane.length = L)
    (hWc : (roundWeights level weightsOf (τ (sampleCount h))).length = 2 ^ level.fold) :
    Meets (onTape τ) ((Prover.sumcheckRounds level lanes weightsOf).bind F)
      ((PcsProgram.lift VerifierProgram.readScalar).bind fun m ↦
        (PcsProgram.lift VerifierProgram.sampleChallenge).bind fun e ↦
          (PcsProgram.lift (sumcheck (m + e * claim e) 3 (List.replicate level.fold none))).bind
            (G m e)) cs h ↔
      Meets (onTape τ)
        (F (cellMajor (foldAll (tapeValues τ (sampleCount h + 1) level.fold)
            (roundWeights level weightsOf (τ (sampleCount h)))),
          cellMajor (foldAll (tapeValues τ (sampleCount h + 1) level.fold) lanes)))
        (G (roundMaskSum level lanes) (τ (sampleCount h))
          (tapeValues τ (sampleCount h + 1) level.fold,
            roundClaim (roundMaskSum level lanes + τ (sampleCount h) * claim (τ (sampleCount h)))
              (laneRounds (tapeValues τ (sampleCount h + 1) level.fold)
                (roundWeights level weightsOf (τ (sampleCount h))) lanes)
              (tapeValues τ (sampleCount h + 1) level.fold))) cs
        (h ++ [Ev.read (roundMaskSum level lanes), Ev.sample (τ (sampleCount h))] ++
          roundEvents (laneRounds (tapeValues τ (sampleCount h + 1) level.fold)
            (roundWeights level weightsOf (τ (sampleCount h))) lanes)
            (tapeValues τ (sampleCount h + 1) level.fold)) := by
  simp only [Prover.sumcheckRounds, foldRoundsA, Script.bind_eq, Script.bind_assoc]
  rw [meets_sendE, ← roundMaskSum, meets_sampleE]
  have hc : sampleCount (h ++ [Ev.read (roundMaskSum level lanes)]) = sampleCount h := by
    simp [sampleCount_append, sampleCount]
  have hs := sumcheckBy_cellMajor level.fold hW hlanes hWc hcount
  simp only [roundWeights] at hs
  simp only [hc, hs, meets_laneSumcheck]
  simp [sampleCount_append, sampleCount, roundWeights, Script.bind]

/-- **The verifier's rounds then more**, as the lifted moves of `causalRun_rounds`. -/
theorem rounds_bind (level : Level) (claimOf : E → Model.Claim) (G : Model.Folded → PcsProgram δ) :
    (LeanPcs.Model.rounds level claimOf).bind G =
      (PcsProgram.lift VerifierProgram.readScalar).bind fun m ↦
        (PcsProgram.lift VerifierProgram.sampleChallenge).bind fun e ↦
          (PcsProgram.lift (sumcheck (m + e * (claimOf e).value) 3
            (List.replicate level.fold none))).bind fun x ↦
              G ⟨x.1, x.2, Model.foldedWeight level (claimOf e) e x.1⟩ := by
  simp only [LeanPcs.Model.rounds, bind, pure, pcsBind_assoc, PcsProgram.bind]
  rfl

/-- **The runs of two programs of the prover against one verifier's program are alike**: the same
history and result, the result none or `b`, and the first prover's program meets the verifier's
program. -/
def RunsAlike {α α' β : Type} (S₁ : Script α) (S₂ : Script α') (P : PcsProgram β)
    (cs₁ cs₂ : Commits) (h : List Ev) (b : β) : Prop :=
  causalRun (onTape τ) S₁ P cs₁ h = causalRun (onTape τ) S₂ P cs₂ h ∧
    ((causalRun (onTape τ) S₁ P cs₁ h).2 = none ∨ (causalRun (onTape τ) S₁ P cs₁ h).2 = some b) ∧
    Meets (onTape τ) S₁ P cs₁ h

/-- **The run of `sumcheckBy` against the sumcheck** gives a value to each continuation and
events that do not depend on the commitments. -/
theorem causalRun_sumcheckBy : ∀ (k : ℕ) (st : Array E × Array E) (claim : E) (h : List Ev),
    ∃ x y ev, ∀ (cs : Commits) (F : List E × (Array E × Array E) → Script γ)
      (G : List E × E → PcsProgram δ),
      causalRun (onTape τ) ((sumcheckBy prodRound prodFold (List.replicate k none) st).bind F)
        ((PcsProgram.lift (sumcheck claim 3 (List.replicate k none))).bind G) cs h =
      causalRun (onTape τ) (F x) (G y) cs (h ++ ev)
  | 0, st, claim, h => ⟨([], st), ([], claim), [], fun cs F G ↦ by
      simp [sumcheckBy, sumcheck, PcsProgram.lift, PcsProgram.bind]⟩
  | k + 1, st, claim, h => by
    obtain ⟨a, b, c, hst⟩ : ∃ a b c, prodRound st = [a, b, c] := by
      match prodRound st, length_prodRound st with
      | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
    obtain ⟨x, y, ev, hX⟩ := causalRun_sumcheckBy k (prodFold st (τ (sampleCount h)))
      (polyEval [a, claim + sumE [c], c] (τ (sampleCount h)))
      (h ++ [Ev.read a, Ev.read c, Ev.sample (τ (sampleCount h))])
    refine ⟨(τ (sampleCount h) :: x.1, x.2), (τ (sampleCount h) :: y.1, y.2),
      [Ev.read a, Ev.read c, Ev.sample (τ (sampleCount h))] ++ ev, fun cs F G ↦ ?_⟩
    simp only [sumcheckBy, sumcheck, List.replicate_succ, Script.bind_assoc,
      VerifierProgram.bind_eq, VerifierProgram.pure_eq,
      sumcheckRoundPoly, VerifierProgram.readScalars, VerifierProgram.readScalar,
      VerifierProgram.sampleChallenge, Script.sampleE, hst, wire, List.headD_cons,
      List.drop_succ_cons, List.drop_zero, Script.sendList, Script.bind, VerifierProgram.bind,
      causalRun, lift_bind, pcsBind_assoc, PcsProgram.lift, PcsProgram.bind]
    simp only [onTape, sampleCount_append, sampleCount, Nat.add_zero]
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hX ⊢
    exact hX cs _ _

/-- The positions of the queries of `level` read from the tape from challenge `p`. -/
def positionsAt (level : Level) (p : ℕ) : List ℕ :=
  ((onCoins τ (sampleQueries level.logDomain level.queries) p).map Prod.fst).getD []

/-- **The challenges of a code switch** of `level` read from the tape from challenge `p`, and the
next challenge, in the order of `whirLevels`. -/
def switchAt (level : Level) (p : ℕ) : SwitchChallenges × ℕ :=
  let p₁ := p + 1 + level.fold + level.logLaneLen + level.padLen
  let m := queryCoins level.logDomain level.queries level.queries
  (⟨τ p, tapeValues τ (p + 1) level.fold, tapeValues τ (p + 1 + level.fold) level.logLaneLen,
    tapeValues τ (p + 1 + level.fold + level.logLaneLen) level.padLen, positionsAt τ level p₁,
    τ (p₁ + m)⟩, p₁ + m + 1)

/-- **The challenges of the last level** read from the tape from challenge `p`. -/
def lastAt (level : Level) (p : ℕ) : LastChallenges :=
  ⟨τ p, tapeValues τ (p + 1) level.fold, τ (p + 1 + level.fold),
    positionsAt τ level (p + 1 + level.fold + 1)⟩

/-- **The challenges of the levels** read from the tape from challenge `p`. -/
def tailAt : List Level → ℕ → List SwitchChallenges × LastChallenges
  | [last], p => ([], lastAt τ last p)
  | level :: next :: more, p => ((switchAt τ level p).1 :: (tailAt (next :: more)
      (switchAt τ level p).2).1, (tailAt (next :: more) (switchAt τ level p).2).2)
  | [], _ => ([], ⟨0, [], 0, []⟩)

private theorem onCoins_bind {β : Type} (f : β → VerifierProgram γ) :
    ∀ (Q : VerifierProgram β) (p : ℕ), onCoins τ (Q.bind f) p = (onCoins τ Q p).bind fun x ↦
      (onCoins τ (f x.1) (p + x.2)).map fun y ↦ (y.1, x.2 + y.2)
  | .ret _, p => by simp [onCoins, VerifierProgram.bind]
  | .sample k, p => by
    simp only [VerifierProgram.bind, onCoins, onCoins_bind f (k (τ p)) (p + 1)]
    cases onCoins τ (k (τ p)) (p + 1) <;> simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
  | .grind _ k, p => onCoins_bind f k p
  | .fail, _ | .read _, _ | .commit _ _ _ _, _ | .query _ _ _, _ => rfl

/-- **The positions of `sampleQueries`** ([CFW26] the queries of a level). From every challenge,
`sampleQueries` of a depth `1 ≤ d ≤ 128` reads `queryCoins` challenges and gives `count`
positions, each below `2^d`. -/
theorem onCoins_sampleQueries {d : ℕ} (h1 : 1 ≤ d) (h128 : d ≤ 128) (count p : ℕ) :
    ∃ qs, onCoins τ (sampleQueries d count) p = some (qs, queryCoins d count count) ∧
      qs.length = count ∧ ∀ q ∈ qs, q < 2 ^ d := by
  suffices h : ∀ fuel rem p, rem ≤ fuel → ∃ qs, onCoins τ (sampleQueriesAux d fuel rem) p =
      some (qs, queryCoins d fuel rem) ∧ qs.length = rem ∧ ∀ q ∈ qs, q < 2 ^ d from
    h count count p le_rfl
  intro fuel
  induction fuel with
  | zero => exact fun rem p h ↦ ⟨[], rfl, by simp only [List.length_nil]; omega, by simp⟩
  | succ fuel ih =>
    intro rem p h
    by_cases h0 : rem = 0
    · subst h0
      exact ⟨[], by simp [sampleQueriesAux, onCoins, queryCoins], rfl, by simp⟩
    have hn : 1 ≤ min (192 / d) rem := le_min (by rw [Nat.le_div_iff_mul_le (by omega)]; omega)
      (by omega)
    obtain ⟨qs, hq, hl, hb⟩ := ih (rem - min (192 / d) rem) (p + 1) (by omega)
    refine ⟨(List.range (min (192 / d) rem)).map (fun c ↦ (eToNat (τ p) >>> (c * d)) % 2 ^ d) ++
      qs, ?_, ?_, ?_⟩
    · simp only [sampleQueriesAux, h0, ↓reduceIte, VerifierProgram.bind_eq,
        VerifierProgram.pure_eq, VerifierProgram.sampleChallenge, VerifierProgram.bind, onCoins,
        onCoins_bind, hq, queryCoins]
      simp [Nat.add_comm]
    · simp only [List.length_append, List.length_map, List.length_range, hl]
      omega
    · simp only [List.mem_append, List.mem_map]
      rintro q (⟨c, -, rfl⟩ | hq')
      exacts [Nat.mod_lt _ (Nat.two_pow_pos _), hb q hq']

/-- The positions of a level on the tape are those of `onCoins`. -/
theorem positionsAt_eq {level : Level} {p : ℕ} {qs : List ℕ} {m : ℕ}
    (h : onCoins τ (sampleQueries level.logDomain level.queries) p = some (qs, m)) :
    positionsAt τ level p = qs := by
  simp [positionsAt, h]

/-- `sampleQueries` reads `queryCoins` challenges from every challenge. -/
theorem onCoins_sampleQueries_count (d count p : ℕ) :
    ∃ qs, onCoins τ (sampleQueries d count) p = some (qs, queryCoins d count count) := by
  suffices h : ∀ fuel rem p, ∃ qs, onCoins τ (sampleQueriesAux d fuel rem) p =
      some (qs, queryCoins d fuel rem) from h count count p
  intro fuel
  induction fuel with
  | zero => exact fun _ _ ↦ ⟨[], rfl⟩
  | succ fuel ih =>
    intro rem p
    by_cases h0 : rem = 0
    · exact ⟨[], by simp [sampleQueriesAux, onCoins, queryCoins, h0]⟩
    obtain ⟨qs, hq⟩ := ih (rem - min (192 / d) rem) (p + 1)
    simp only [sampleQueriesAux, h0, ↓reduceIte, VerifierProgram.bind_eq, VerifierProgram.pure_eq,
      VerifierProgram.sampleChallenge, VerifierProgram.bind, onCoins, onCoins_bind, hq,
      queryCoins]
    simp [Nat.add_comm]

/-! ### Two runs step by step -/

section Alike

variable {F₁ F₂ : Unit → Script γ} {cs₁ cs₂ : Commits} {h : List Ev} {b : δ}

theorem alike_sendE (x : E) (G : E → PcsProgram δ) :
    RunsAlike τ ((Script.sendE x).bind F₁) ((Script.sendE x).bind F₂)
      ((PcsProgram.lift VerifierProgram.readScalar).bind G) cs₁ cs₂ h b ↔
      RunsAlike τ (F₁ ()) (F₂ ()) (G x) cs₁ cs₂ (h ++ [Ev.read x]) b := Iff.rfl

theorem alike_sampleE {F₁ F₂ : E → Script γ} (G : E → PcsProgram δ) :
    RunsAlike τ (Script.sampleE.bind F₁) (Script.sampleE.bind F₂)
      ((PcsProgram.lift VerifierProgram.sampleChallenge).bind G) cs₁ cs₂ h b ↔
      RunsAlike τ (F₁ (τ (sampleCount h))) (F₂ (τ (sampleCount h))) (G (τ (sampleCount h)))
        cs₁ cs₂ (h ++ [Ev.sample (τ (sampleCount h))]) b := Iff.rfl

theorem alike_sampleN {F₁ F₂ : List E → Script γ} (n : ℕ) (G : List E → PcsProgram δ) :
    RunsAlike τ ((Script.sampleN n).bind F₁) ((Script.sampleN n).bind F₂)
      ((PcsProgram.lift (VerifierProgram.sampleChallenges n)).bind G) cs₁ cs₂ h b ↔
      RunsAlike τ (F₁ (tapeValues τ (sampleCount h) n)) (F₂ (tapeValues τ (sampleCount h) n))
        (G (tapeValues τ (sampleCount h) n)) cs₁ cs₂ (h ++ tapeEvents τ (sampleCount h) n) b := by
  simp only [RunsAlike, causalRun_sampleN, meets_sampleN]

theorem alike_sendList {xs : List E} {n : ℕ} (hn : xs.length = n) (G : List E → PcsProgram δ) :
    RunsAlike τ ((Script.sendList xs).bind F₁) ((Script.sendList xs).bind F₂)
      ((PcsProgram.lift (VerifierProgram.readScalars n)).bind G) cs₁ cs₂ h b ↔
      RunsAlike τ (F₁ ()) (F₂ ()) (G xs) cs₁ cs₂ (h ++ xs.map Ev.read) b := by
  simp only [RunsAlike, causalRun_sendList_of_length τ _ _ _ hn,
    meets_sendList_of_length τ _ _ _ hn]

theorem alike_grindBits (bits : ℕ) (G : Unit → PcsProgram δ) :
    RunsAlike τ ((Script.grindBits bits).bind F₁) ((Script.grindBits bits).bind F₂)
      ((PcsProgram.lift (VerifierProgram.grindProofOfWork bits)).bind G) cs₁ cs₂ h b ↔
      RunsAlike τ (F₁ ()) (F₂ ()) (G ()) cs₁ cs₂ h b := by
  simp only [RunsAlike, causalRun_grindBits, meets_grindBits]

theorem alike_commitS (W₁ W₂ : Word) (ht w r : ℕ) (G : Unit → PcsProgram δ) :
    RunsAlike τ ((Script.commitS W₁).bind F₁) ((Script.commitS W₂).bind F₂)
      ((PcsProgram.lift (VerifierProgram.readCommitment ht w r)).bind G) cs₁ cs₂ h b ↔
      RunsAlike τ (F₁ ()) (F₂ ()) (G ()) (cs₁ ++ [(ht, w, W₁)]) (cs₂ ++ [(ht, w, W₂)]) h b :=
  Iff.rfl

theorem alike_follow {β : Type} [Inhabited β] {F₁ F₂ : β → Script γ} (G : β → PcsProgram δ)
    (Q : VerifierProgram β) {p : ℕ} (hp : sampleCount h = p) {a : β} {m : ℕ}
    (e : onCoins τ Q p = some (a, m)) :
    RunsAlike τ ((Script.follow Q).bind F₁) ((Script.follow Q).bind F₂)
      ((PcsProgram.lift Q).bind G) cs₁ cs₂ h b ↔
      RunsAlike τ (F₁ a) (F₂ a) (G a) cs₁ cs₂ (h ++ tapeEvents τ p m) b := by
  simp only [RunsAlike, causalRun_follow' τ _ _ _ Q h hp e, meets_follow' τ _ _ _ Q h hp e]

theorem alike_queryS {F₁ F₂ : List (List K) → Script γ} {i : ℕ} {ps : List ℕ}
    (ha : answerOf cs₁ i ps = answerOf cs₂ i ps) (c : ℕ → List K → List K)
    (G : List (List K) → PcsProgram δ)
    (hk : ∀ rows, answerOf cs₁ i ps = some rows →
      RunsAlike τ (F₁ rows) (F₂ rows) (G rows) cs₁ cs₂ (h ++ [Ev.query rows]) b) :
    RunsAlike τ (Script.queryS.bind F₁) (Script.queryS.bind F₂)
      ((PcsProgram.queryOpenings i ps c).bind G) cs₁ cs₂ h b := by
  cases hq : answerOf cs₁ i ps with
  | none =>
    simp only [RunsAlike, Script.queryS, PcsProgram.queryOpenings, Script.bind, PcsProgram.bind,
      causalRun, Meets, hq, ← ha]
    simp
  | some rows =>
    rw [RunsAlike, causalRun_queryS τ hq, causalRun_queryS τ (ha ▸ hq), meets_queryS τ hq]
    exact hk rows hq

theorem alike_fail {α α' : Type} (S₁ : Script α) (S₂ : Script α') :
    RunsAlike τ S₁ S₂ (PcsProgram.fail : PcsProgram δ) cs₁ cs₂ h b := by
  cases S₁ <;> cases S₂ <;> exact ⟨rfl, Or.inl rfl, trivial⟩

theorem alike_ret {α α' : Type} (a₁ : α) (a₂ : α') :
    RunsAlike τ (.ret a₁) (.ret a₂) (PcsProgram.ret b) cs₁ cs₂ h b :=
  ⟨rfl, Or.inr rfl, trivial⟩

theorem RunsAlike.bind_ret {α α' δ' : Type} {S₁ : Script α} {S₂ : Script α'} {P : PcsProgram δ}
    (f : δ → δ') (hr : RunsAlike τ S₁ S₂ P cs₁ cs₂ h b) :
    RunsAlike τ S₁ S₂ (P.bind fun x ↦ PcsProgram.ret (f x)) cs₁ cs₂ h (f b) := by
  simp only [RunsAlike, causalRun_bind_ret, meets_bind_ret]
  refine ⟨by rw [hr.1], hr.2.1.imp (fun e ↦ by rw [e]; rfl) (fun e ↦ by rw [e]; rfl), hr.2.2⟩

/-- **Two runs along the rounds** with the same mask sum and round messages. -/
theorem alike_rounds (level : Level) {lanes₁ lanes₂ : List (List E)} {L : ℕ}
    (hlanes₁ : ∀ lane ∈ lanes₁, lane.length = L) (hlanes₂ : ∀ lane ∈ lanes₂, lane.length = L)
    (hcount₁ : lanes₁.length = 2 ^ level.fold) (hcount₂ : lanes₂.length = 2 ^ level.fold)
    (weightsOf : E → List (List E)) (claim : E → E) {F₁ F₂ : Array E × Array E → Script γ}
    (G : E → E → List E × E → PcsProgram δ)
    (hW : ∀ lane ∈ roundWeights level weightsOf (τ (sampleCount h)), lane.length = L)
    (hWc : (roundWeights level weightsOf (τ (sampleCount h))).length = 2 ^ level.fold)
    (hm : roundMaskSum level lanes₁ = roundMaskSum level lanes₂)
    (hr : laneRounds (tapeValues τ (sampleCount h + 1) level.fold)
        (roundWeights level weightsOf (τ (sampleCount h))) lanes₁ =
      laneRounds (tapeValues τ (sampleCount h + 1) level.fold)
        (roundWeights level weightsOf (τ (sampleCount h))) lanes₂) :
    RunsAlike τ ((Prover.sumcheckRounds level lanes₁ weightsOf).bind F₁)
      ((Prover.sumcheckRounds level lanes₂ weightsOf).bind F₂)
      ((PcsProgram.lift VerifierProgram.readScalar).bind fun m ↦
        (PcsProgram.lift VerifierProgram.sampleChallenge).bind fun e ↦
          (PcsProgram.lift (sumcheck (m + e * claim e) 3 (List.replicate level.fold none))).bind
            (G m e)) cs₁ cs₂ h b ↔
      RunsAlike τ
        (F₁ (cellMajor (foldAll (tapeValues τ (sampleCount h + 1) level.fold)
            (roundWeights level weightsOf (τ (sampleCount h)))),
          cellMajor (foldAll (tapeValues τ (sampleCount h + 1) level.fold) lanes₁)))
        (F₂ (cellMajor (foldAll (tapeValues τ (sampleCount h + 1) level.fold)
            (roundWeights level weightsOf (τ (sampleCount h)))),
          cellMajor (foldAll (tapeValues τ (sampleCount h + 1) level.fold) lanes₂)))
        (G (roundMaskSum level lanes₁) (τ (sampleCount h))
          (tapeValues τ (sampleCount h + 1) level.fold,
            roundClaim (roundMaskSum level lanes₁ + τ (sampleCount h) * claim (τ (sampleCount h)))
              (laneRounds (tapeValues τ (sampleCount h + 1) level.fold)
                (roundWeights level weightsOf (τ (sampleCount h))) lanes₁)
              (tapeValues τ (sampleCount h + 1) level.fold))) cs₁ cs₂
        (h ++ [Ev.read (roundMaskSum level lanes₁), Ev.sample (τ (sampleCount h))] ++
          roundEvents (laneRounds (tapeValues τ (sampleCount h + 1) level.fold)
            (roundWeights level weightsOf (τ (sampleCount h))) lanes₁)
            (tapeValues τ (sampleCount h + 1) level.fold)) b := by
  simp only [RunsAlike]
  rw [causalRun_rounds τ level hlanes₁ hcount₁ weightsOf claim _ G _ _ hW hWc,
    causalRun_rounds τ level hlanes₂ hcount₂ weightsOf claim _ G _ _ hW hWc,
    meets_rounds τ level hlanes₁ hcount₁ weightsOf claim _ G _ _ hW hWc, ← hm, ← hr]

/-- **Two runs along `sumcheckBy`** from one state against the sumcheck, whose continuations are
alike at every value. -/
theorem alike_sumcheckBy (k : ℕ) (st : Array E × Array E) (claim : E)
    {F₁ F₂ : List E × (Array E × Array E) → Script γ} (G : List E × E → PcsProgram δ)
    (hk : ∀ x y h', RunsAlike τ (F₁ x) (F₂ x) (G y) cs₁ cs₂ h' b) :
    RunsAlike τ ((sumcheckBy prodRound prodFold (List.replicate k none) st).bind F₁)
      ((sumcheckBy prodRound prodFold (List.replicate k none) st).bind F₂)
      ((PcsProgram.lift (sumcheck claim 3 (List.replicate k none))).bind G) cs₁ cs₂ h b := by
  obtain ⟨x, y, ev, hx⟩ := causalRun_sumcheckBy τ k st claim h
  refine ⟨by rw [hx, hx]; exact (hk x y _).1, by rw [hx]; exact (hk x y _).2.1,
    meets_sumcheckBy τ cs₁ k st claim h F₁ G fun x y h ↦ (hk x y h).2.2⟩

end Alike

/-- `discard` of an opening is the opening then `()`. -/
private theorem discard_queryS : (discard Script.queryS : Script Unit) =
    Script.queryS.bind fun _ ↦ .ret () := rfl

/-- **The runs of the last level** (ZOOK Construction 11.1 step 5) on the lanes `lanes₁`,
`lanes₂` and the mask lanes `g₁`, `g₂` are alike, with no pad weights, if the mask sums, the
round messages, `μ*`, the answers and the opened rows are equal. -/
theorem run_last (last : Level) (index : ℕ)
    (claimOf : E → Model.Claim) (h : List Ev) (cs₁ cs₂ : Commits) (weightsOf : E → List (List E))
    {lanes₁ lanes₂ : List (List E)} (coins₁ coins₂ : List SwitchRandomness) {g₁ g₂ : List E}
    {L : ℕ} (hlanes₁ : ∀ lane ∈ lanes₁, lane.length = L)
    (hlanes₂ : ∀ lane ∈ lanes₂, lane.length = L)
    (hcount₁ : lanes₁.length = 2 ^ last.fold) (hcount₂ : lanes₂.length = 2 ^ last.fold)
    (hW : ∀ lane ∈ roundWeights last weightsOf (τ (sampleCount h)), lane.length = L)
    (hWc : (roundWeights last weightsOf (τ (sampleCount h))).length = 2 ^ last.fold)
    (hm : roundMaskSum last lanes₁ = roundMaskSum last lanes₂)
    (hr : laneRounds (tapeValues τ (sampleCount h + 1) last.fold)
        (roundWeights last weightsOf (τ (sampleCount h))) lanes₁ =
      laneRounds (tapeValues τ (sampleCount h + 1) last.fold)
        (roundWeights last weightsOf (τ (sampleCount h))) lanes₂)
    (hμ : dot (cellMajor (foldAll (tapeValues τ (sampleCount h + 1) last.fold)
        (roundWeights last weightsOf (τ (sampleCount h))))).toList g₁ =
      dot (cellMajor (foldAll (tapeValues τ (sampleCount h + 1) last.fold)
        (roundWeights last weightsOf (τ (sampleCount h))))).toList g₂)
    (hR : List.zipWith (fun s f ↦ s + τ (sampleCount h + 1 + last.fold) * f) g₁
        (cellMajor (foldAll (tapeValues τ (sampleCount h + 1) last.fold) lanes₁)).toList =
      List.zipWith (fun s f ↦ s + τ (sampleCount h + 1 + last.fold) * f) g₂
        (cellMajor (foldAll (tapeValues τ (sampleCount h + 1) last.fold) lanes₂)).toList)
    (hRlen : (List.zipWith (fun s f ↦ s + τ (sampleCount h + 1 + last.fold) * f) g₁
        (cellMajor (foldAll (tapeValues τ (sampleCount h + 1) last.fold) lanes₁)).toList).length =
      last.laneLen)
    (ha : answerOf cs₁ index (positionsAt τ last (sampleCount h + 1 + last.fold + 1)) =
      answerOf cs₂ index (positionsAt τ last (sampleCount h + 1 + last.fold + 1))) :
    RunsAlike τ (Model.Prover.whirLevels [last] coins₁ lanes₁ g₁ weightsOf)
      (Model.Prover.whirLevels [last] coins₂ lanes₂ g₂ weightsOf)
      (Model.whirLevels index [last] claimOf) cs₁ cs₂ h [] := by
  obtain ⟨qs, hqs⟩ := onCoins_sampleQueries_count τ last.logDomain last.queries
    (sampleCount h + 1 + last.fold + 1)
  rw [positionsAt_eq τ hqs] at ha
  simp only [Model.Prover.whirLevels, Model.whirLevels, bind, pure]
  rw [rounds_bind, alike_rounds τ last hlanes₁ hlanes₂ hcount₁ hcount₂ weightsOf
    (fun e ↦ (claimOf e).value) _ hW hWc hm hr]
  simp only [Prover.baseCase, LeanPcs.Model.baseCase, Script.bind_assoc, bind, pure,
    pcsBind_assoc, PcsProgram.bind, MonadLift.monadLift, MonadLiftT.monadLift, liftM, monadLift,
    discard_queryS, foldRoundsA]
  rw [hμ, alike_sendE, alike_sampleE]
  simp only [sampleCount_append, sampleCount, sampleCount_roundEvents, length_tapeValues,
    Nat.zero_add, add_zero]
  rw [hR, alike_sendList τ (hR ▸ hRlen), alike_grindBits]
  rw [alike_follow τ _ _ (by simp only [sampleCount_append, sampleCount,
      sampleCount_roundEvents, length_tapeValues, sampleCount_map_read, Nat.zero_add,
      add_zero]) hqs]
  refine alike_sumcheckBy τ _ _ _ _ fun x y h' ↦ ?_
  simp only [VerifierProgram.require]
  split
  · refine alike_queryS τ ha _ _ fun _ _ ↦ ?_
    exact alike_ret τ _ _
  · exact alike_fail τ _ _

/-- The commitment that `Model.Prover.codeSwitch` adds into `next` from the folded lane `lane` and
the coins `r`: the leaves of the next lanes, and of `g` before the last level. -/
def switchCommit (next : Level) (r : SwitchRandomness) (lane : List E) :
    ℕ × ℕ × Word :=
  (next.logDomain, 3 * 2 ^ next.fold,
    Model.Prover.levelWord
      ((Model.Prover.levelLanes next (lane ++ r.pad).toArray r.nextRandomness ++
        if r.baseCaseMask = [] then [] else [r.baseCaseMask]).map (Model.Prover.encode next)))

/-- **The runs of a code switch** (ZOOK Construction 11.1 step 4) of `level` on the lanes
`lanes₁`, `lanes₂` are alike, with the pad weights of the tape first, if the mask sums, the round
messages, the answers `y` and the opened rows are equal and the runs of the next levels are
alike. -/
theorem run_codeSwitch (level next : Level)
    (more : List Level) (index : ℕ) (claimOf : E → Model.Claim) (h : List Ev) (cs₁ cs₂ : Commits)
    (weightsOf : E → List (List E)) {lanes₁ lanes₂ : List (List E)} (r₁ r₂ : SwitchRandomness)
    (coins₁ coins₂ : List SwitchRandomness) (g₁ g₂ : List E) {L : ℕ} (B : List (List E))
    (hlanes₁ : ∀ lane ∈ lanes₁, lane.length = L) (hlanes₂ : ∀ lane ∈ lanes₂, lane.length = L)
    (hcount₁ : lanes₁.length = 2 ^ level.fold) (hcount₂ : lanes₂.length = 2 ^ level.fold)
    (hW : ∀ lane ∈ roundWeights level weightsOf (τ (sampleCount h)), lane.length = L)
    (hWc : (roundWeights level weightsOf (τ (sampleCount h))).length = 2 ^ level.fold)
    (hm : roundMaskSum level lanes₁ = roundMaskSum level lanes₂)
    (hr : laneRounds (switchAt τ level (sampleCount h)).1.γ
        (roundWeights level weightsOf (τ (sampleCount h))) lanes₁ =
      laneRounds (switchAt τ level (sampleCount h)).1.γ
        (roundWeights level weightsOf (τ (sampleCount h))) lanes₂)
    (hood : dot (eqKernel (switchAt τ level (sampleCount h)).1.z)
        (cellMajor (foldAll (switchAt τ level (sampleCount h)).1.γ lanes₁)).toList +
        dot (switchAt τ level (sampleCount h)).1.betas r₁.pad =
      dot (eqKernel (switchAt τ level (sampleCount h)).1.z)
        (cellMajor (foldAll (switchAt τ level (sampleCount h)).1.γ lanes₂)).toList +
        dot (switchAt τ level (sampleCount h)).1.betas r₂.pad)
    (hi₁ : index < cs₁.length) (hi₂ : index < cs₂.length)
    (ha : answerOf cs₁ index (switchAt τ level (sampleCount h)).1.queries =
      answerOf cs₂ index (switchAt τ level (sampleCount h)).1.queries)
    (hnext : ∀ (claim : Model.Claim) (h' : List Ev),
      sampleCount h' = (switchAt τ level (sampleCount h)).2 →
      RunsAlike τ
        (Model.Prover.whirLevels (next :: more) coins₁ (Model.Prover.levelLanes next
          ((cellMajor (foldAll (switchAt τ level (sampleCount h)).1.γ lanes₁)).toList ++
            r₁.pad).toArray r₁.nextRandomness) r₁.baseCaseMask fun _ ↦ Model.laneWeights next
            (Model.messageWeight level (cellMajor (foldAll (switchAt τ level (sampleCount h)).1.γ
              (roundWeights level weightsOf (τ (sampleCount h))))).toList
              (switchAt τ level (sampleCount h)).1.z (switchAt τ level (sampleCount h)).1.betas
              (switchAt τ level (sampleCount h)).1.lam
              (switchAt τ level (sampleCount h)).1.queries))
        (Model.Prover.whirLevels (next :: more) coins₂ (Model.Prover.levelLanes next
          ((cellMajor (foldAll (switchAt τ level (sampleCount h)).1.γ lanes₂)).toList ++
            r₂.pad).toArray r₂.nextRandomness) r₂.baseCaseMask fun _ ↦ Model.laneWeights next
            (Model.messageWeight level (cellMajor (foldAll (switchAt τ level (sampleCount h)).1.γ
              (roundWeights level weightsOf (τ (sampleCount h))))).toList
              (switchAt τ level (sampleCount h)).1.z (switchAt τ level (sampleCount h)).1.betas
              (switchAt τ level (sampleCount h)).1.lam
              (switchAt τ level (sampleCount h)).1.queries))
        (Model.whirLevels (index + 1) (next :: more) fun _ ↦ claim)
        (cs₁ ++ [switchCommit next r₁
          (cellMajor (foldAll (switchAt τ level (sampleCount h)).1.γ lanes₁)).toList])
        (cs₂ ++ [switchCommit next r₂
          (cellMajor (foldAll (switchAt τ level (sampleCount h)).1.γ lanes₂)).toList]) h' B) :
    RunsAlike τ (Model.Prover.whirLevels (level :: next :: more) (r₁ :: coins₁) lanes₁ g₁ weightsOf)
      (Model.Prover.whirLevels (level :: next :: more) (r₂ :: coins₂) lanes₂ g₂ weightsOf)
      (Model.whirLevels index (level :: next :: more) claimOf) cs₁ cs₂ h
      ((switchAt τ level (sampleCount h)).1.betas :: B) := by
  obtain ⟨qs, hqs⟩ := onCoins_sampleQueries_count τ level.logDomain level.queries
    (sampleCount h + 1 + level.fold + level.logLaneLen + level.padLen)
  simp only [switchAt, positionsAt_eq τ hqs] at hr hood ha hnext ⊢
  rw [Model.whirLevels]
  simp only [Model.Prover.whirLevels, bind, pure]
  rw [rounds_bind, alike_rounds τ level hlanes₁ hlanes₂ hcount₁ hcount₂ weightsOf
    (fun e ↦ (claimOf e).value) _ hW hWc hm hr]
  simp only [Model.Prover.codeSwitch, LeanPcs.Model.codeSwitch, Script.bind_assoc, bind, pure,
    pcsBind_assoc, PcsProgram.bind, MonadLift.monadLift, MonadLiftT.monadLift, liftM, monadLift]
  rw [alike_commitS, alike_sampleN, alike_sampleN]
  simp only [sampleCount_append, sampleCount, sampleCount_roundEvents, length_tapeValues,
    sampleCount_tapeEvents, Nat.zero_add]
  rw [hood, alike_sendE, alike_grindBits]
  rw [alike_follow τ _ _ (by simp only [sampleCount_append, sampleCount,
      sampleCount_roundEvents, length_tapeValues, sampleCount_tapeEvents, Nat.zero_add,
      add_zero]) hqs, alike_sampleE]
  simp only [sampleCount_append, sampleCount, sampleCount_roundEvents, length_tapeValues,
    sampleCount_tapeEvents, Nat.zero_add, add_zero]
  refine alike_queryS τ (by rw [answerOf_append hi₁, answerOf_append hi₂]; exact ha) _ _
    fun rows _ ↦ ?_
  simp only [Script.bind]
  refine RunsAlike.bind_ret τ (fun bs ↦ tapeValues τ
    (sampleCount h + 1 + level.fold + level.logLaneLen) level.padLen :: bs) (hnext _ _ ?_)
  simp only [sampleCount_append, sampleCount, sampleCount_roundEvents, length_tapeValues,
    sampleCount_tapeEvents, Nat.zero_add, add_zero]

/-! ### The prover's program of a level as the view -/

/-- Two lists of lanes of one length with the same lanes are equal. -/
theorem ext_getD {A B : List (List E)} (hl : A.length = B.length)
    (h : ∀ u < A.length, A.getD u [] = B.getD u []) : A = B :=
  List.ext_getElem hl fun u h1 h2 ↦ by
    have := h u h1
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

private theorem zipWith_replicate_left (ε : E) :
    ∀ S : List E, List.zipWith (fun w s ↦ ε * w + s) (List.replicate S.length 0) S = S
  | [] => rfl
  | s :: S => by simp [List.replicate_succ, zipWith_replicate_left ε S]

private theorem zipWith_replicate_right (ε : E) :
    ∀ A : List E, List.zipWith (fun w s ↦ ε * w + s) A (List.replicate A.length 0) =
      A.map (ε * ·)
  | [] => rfl
  | a :: A => by simp [List.replicate_succ, zipWith_replicate_right ε A]

private theorem zipWith_blocks (ε : E) (A B S : List E) :
    List.zipWith (fun w s ↦ ε * w + s) (A ++ List.replicate S.length 0 ++ B)
      (List.replicate A.length 0 ++ S ++ List.replicate B.length 0) =
      A.map (ε * ·) ++ S ++ B.map (ε * ·) := by
  rw [List.zipWith_append (by simp), List.zipWith_append (by simp), zipWith_replicate_left,
    zipWith_replicate_right, zipWith_replicate_right]

/-- **The weights of `Prover.sumcheckRounds`** on the lane weights `laneWeights` of a message are
`levelWeights` of the scaled lanes of its cells (`cutLanes`). -/
theorem roundWeights_laneWeights (level : Level) (hmask : level.maskLen = 2 ∨ level.maskLen = 6)
    (message : List E) (epsilon : E) :
    roundWeights level (fun _ ↦ Model.laneWeights level message) epsilon =
      levelWeights level (scaleLanes epsilon (cutLanes level message)) := by
  refine ext_getD (by simp [roundWeights, levelWeights, packLanes, scaleLanes, cutLanes,
    Model.laneWeights, maskWeights]) fun u hu ↦ ?_
  have hu' : u < 2 ^ level.fold := by simpa [roundWeights, Model.laneWeights] using hu
  rw [levelWeights, getD_packLanes level (by simp [scaleLanes, cutLanes])
    (by simp [scaleLanes, cutLanes, maskWeights]), maskWeights_getD _ _ hu', zero_add]
  have hL : (roundWeights level (fun _ ↦ Model.laneWeights level message) epsilon).getD u [] =
      List.zipWith (fun w s ↦ epsilon * w + s)
        ((List.range (2 ^ level.mainVars)).map (fun c ↦
            message.toArray.getD (level.messageIndex u c) 0) ++
          List.replicate level.seedMaskLen 0 ++
          (List.range level.auxLen).map fun e ↦
            message.toArray.getD (level.messageIndex u (2 ^ level.mainVars + e)) 0)
        (List.replicate (2 ^ level.mainVars + level.seedLen) 0 ++
          maskWeight level.maskLen (sumE (selectorPoint u level.fold)) ++
            List.replicate level.auxLen 0) := by
    simp [roundWeights, Model.laneWeights, List.getD_eq_getElem?_getD, hu', laneMaskWeight]
  have hR : (scaleLanes epsilon (cutLanes level message)).getD u [] =
      ((List.range (2 ^ level.mainVars)).map (fun c ↦
          message.toArray.getD (level.messageIndex u c) 0) ++
        (List.range level.auxLen).map fun e ↦
          message.toArray.getD (level.messageIndex u (2 ^ level.mainVars + e)) 0).map
            (epsilon * ·) := by
    simp [scaleLanes, cutLanes, List.getD_eq_getElem?_getD, hu', List.range_add,
      Function.comp_def, Level.messageIndex, Array.getD_eq_getD_getElem?]
  have hS : (List.replicate level.seedLen (0 : E) ++
      maskWeight level.maskLen (sumE (selectorPoint u level.fold))).length = level.seedMaskLen := by
    rcases hmask with hmask | hmask <;> simp [Level.seedMaskLen, maskWeight, hmask, generators]
  rw [hL, hR, show List.replicate (2 ^ level.mainVars + level.seedLen) (0 : E) ++
      maskWeight level.maskLen (sumE (selectorPoint u level.fold)) ++
      List.replicate level.auxLen 0 =
      List.replicate ((List.range (2 ^ level.mainVars)).map fun c ↦
        message.toArray.getD (level.messageIndex u c) 0).length 0 ++
        (List.replicate level.seedLen 0 ++
          maskWeight level.maskLen (sumE (selectorPoint u level.fold))) ++
        List.replicate ((List.range level.auxLen).map fun e ↦
          message.toArray.getD (level.messageIndex u (2 ^ level.mainVars + e)) 0).length 0 by
    simp only [List.length_map, List.length_range, List.replicate_add, List.append_assoc],
    ← hS, zipWith_blocks]
  simp [hu']

/-- **The weights of `Prover.sumcheckRounds` at level `0`** are `levelWeights` of the scaled weights
of the main cells (`firstWeights`). -/
theorem roundWeights_inputClaim (level : Level) (hmask : level.maskLen = 6)
    (haux : level.auxLen = 0)
    (claims : List (List E × E)) (epsilon : E) :
    roundWeights level (fun ε ↦ (Model.inputClaim level claims ε).weights) epsilon =
      levelWeights level (scaleLanes epsilon (firstWeights level claims epsilon)) := by
  have hcell : cutLanes level (Prover.linearCombination (powers epsilon claims.length)
      (claims.map (eqKernel ·.1)) (2 ^ (level.fold + level.mainVars))) =
      firstWeights level claims epsilon := by
    simp [cutLanes, firstWeights, haux, Level.messageIndex, Array.getD_eq_getD_getElem?,
      List.getD_eq_getElem?_getD]
  rw [← hcell, ← roundWeights_laneWeights level (Or.inr hmask)]
  simp only [roundWeights, Model.inputClaim]

/-- **The lanes of the next level** that `Model.Prover.codeSwitch` cuts from the next message are
`levelLanes` of the lanes of its cells. -/
theorem levelLanes_eq (next : Level) {γ : List E} (hγ : γ.length = next.fold)
    (message : List E) (σ : Fin (γ.length + 1) → Fin 2 → E)
    (seeds : Fin (2 ^ next.fold) → Fin next.seedLen → E) :
    Model.Prover.levelLanes next message.toArray ⟨seedLists seeds, maskLists σ⟩ =
      levelLanes next (cutLanes next message) σ seeds := by
  refine ext_getD (by simp [Model.Prover.levelLanes, levelLanes, packLanes, cutLanes,
    length_maskLanes, hγ]) fun u hu ↦ ?_
  have hu' : u < 2 ^ next.fold := by simpa [Model.Prover.levelLanes] using hu
  rw [levelLanes, getD_packLanes next (by simp [cutLanes])
    (by simp [cutLanes, length_maskLanes, hγ])]
  simp [Model.Prover.levelLanes, Level.messageIndex, cutLanes, maskLanes, hu', hγ,
    List.getD_eq_getElem?_getD, seedLists, List.range_add, Function.comp_def]

/-- **The value of `g + c F`** at a leaf is the value of `g` plus `c` times the value of `F`. -/
theorem laneValue_zipWith (level : Level) (c : E) {g F : List E}
    (hl : g.length = F.length) (v : ℕ) :
    laneValue level (List.zipWith (fun s f ↦ s + c * f) g F) v =
      laneValue level g v + c * laneValue level F v := by
  simp only [laneValue, List.length_zipWith, hl, min_self, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have he := Finset.mem_range.1 he
  rw [getD_zipWith _ (hl ▸ he) he]
  ring

/-- An opening of a commitment appended at position `i` reads its word. -/
theorem answerOf_append_self {cs : Commits} {i : ℕ} (hi : cs.length = i) (c : ℕ × ℕ × Word)
    (ps : List ℕ) : answerOf (cs ++ [c]) i ps = some (ps.map fun p ↦ c.2.2 (p % 2 ^ c.1)) := by
  subst hi
  simp [answerOf]

/-- **The openings of two commitments of codes** of the lanes `O₁`, `O₂` at positions in the
domain agree if the lanes have the same values at those positions. -/
theorem answerOf_levelWord_congr {level : Level}
    (hm : level.logDomain < 64) (hdim : level.laneLen ≤ 2 ^ level.logDomain) {cs₁ cs₂ : Commits}
    {i : ℕ} (h₁ : cs₁.length = i) (h₂ : cs₂.length = i) (w : ℕ) {O₁ O₂ : List (List E)}
    (hO₁ : ∀ l ∈ O₁, l.length ≤ level.laneLen) (hO₂ : ∀ l ∈ O₂, l.length ≤ level.laneLen)
    {qs : List ℕ} (hq : ∀ p ∈ qs, p < 2 ^ level.logDomain)
    (hv : ∀ p ∈ qs, O₁.map (laneValue level · p) = O₂.map (laneValue level · p)) :
    answerOf (cs₁ ++
        [(level.logDomain, w, Model.Prover.levelWord (O₁.map (Model.Prover.encode level)))]) i qs =
      answerOf (cs₂ ++
        [(level.logDomain, w, Model.Prover.levelWord (O₂.map (Model.Prover.encode level)))])
        i qs := by
  rw [answerOf_append_self h₁, answerOf_append_self h₂]
  refine congrArg some (List.map_congr_left fun p hp ↦ ?_)
  have hp' := hq p hp
  simp only [Nat.mod_eq_of_lt hp', Model.Prover.levelWord, List.flatMap_map]
  have key : ∀ (O : List (List E)), (∀ l ∈ O, l.length ≤ level.laneLen) →
      O.flatMap (fun l ↦ [((Model.Prover.encode level l).getD p 0).c0,
        ((Model.Prover.encode level l).getD p 0).c1, ((Model.Prover.encode level l).getD p 0).c2]) =
      (O.map (laneValue level · p)).flatMap fun x ↦ [x.c0, x.c1, x.c2] := by
    intro O hO
    rw [List.flatMap_map]
    exact List.flatMap_congr fun l hl ↦ by rw [encode_getD hm hdim (hO l hl) hp']
  rw [key O₁ hO₁, key O₂ hO₂, hv p hp]

/-- Two lists of length `n` with the same entries at each `j < n` are equal. -/
theorem eq_of_getD_fin {α : Type} {n : ℕ} {l₁ l₂ : List α} (d : α) (h₁ : l₁.length = n)
    (h₂ : l₂.length = n) (h : (fun j : Fin n ↦ l₁.getD j.val d) = fun j ↦ l₂.getD j.val d) :
    l₁ = l₂ :=
  List.ext_getElem (h₁.trans h₂.symm) fun j hj₁ hj₂ ↦ by
    have := congrFun h ⟨j, by omega⟩
    simp only at this
    rwa [List.getD_eq_getElem _ _ hj₁, List.getD_eq_getElem _ _ hj₂] at this

/-- `zipWith` of a function on `Fin n` and a list of length `n`. -/
theorem zipWith_ofFn {n : ℕ} (f : E → E → E) (a : Fin n → E) {lane : List E}
    (hlane : lane.length = n) :
    List.zipWith f (List.ofFn a) lane = List.ofFn fun e ↦ f (a e) (lane.getD e 0) :=
  List.ext_getElem (by simp [hlane]) fun j h₁ h₂ ↦ by
    have hj : j < lane.length := by simp at h₂; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

end Steps

/-! ## The view at its coins -/

section Tail

variable (τ : ℕ → E)

/-- The type of the coins of the levels after `0`, as `tailView` draws them: the masks, the seeds
and the pad of each level, the masks, the seeds and the lane `g` of the last. -/
def TailCoins : List Level → List SwitchChallenges → LastChallenges → Type
  | [last], [], c => (Fin (c.γ.length + 1) → Fin 2 → E) ×
      (Fin (2 ^ last.fold) → Fin last.seedLen → E) × (Fin last.laneLen → E)
  | level :: next :: more, ch :: cs, c => ((Fin (ch.γ.length + 1) → Fin 2 → E) ×
      (Fin (2 ^ level.fold) → Fin level.seedLen → E) × (Fin ch.betas.length → E)) ×
      TailCoins (next :: more) cs c
  | _, _, _ => PUnit

/-- **The view of the levels after `0` at its coins** `t`, the value of `tailView`. -/
def tailViewAt : (levels : List Level) → (cs : List SwitchChallenges) → (c : LastChallenges) →
    List (List E) → List (List E) → TailCoins levels cs c → TailView levels cs c
  | [last], [], c, weights, data, r =>
    lastView last data (scaleLanes c.epsilon weights) c.γ c.combination c.queries r
  | level :: next :: more, ch :: cs, c, weights, data, (r, t) =>
    (levelView level data (scaleLanes ch.epsilon weights) ch.γ (eqKernel ch.z) ch.betas
      ch.queries r, tailViewAt (next :: more) cs c
        (nextWeights level next weights ch.epsilon ch.γ ch.z ch.betas ch.lam ch.queries)
        (nextData level next data ch.γ ch.betas r) t)
  | [], _, _, _, _, _ | [_], _ :: _, _, _, _, _ | _ :: _ :: _, [], _, _, _, _ => PUnit.unit

/-- The coins of the levels after `0` drawn in the order of `tailView`. -/
def tailCoins : (levels : List Level) → (cs : List SwitchChallenges) → (c : LastChallenges) →
    ProbComp (TailCoins levels cs c)
  | [last], [], c => $ᵗ ((Fin (c.γ.length + 1) → Fin 2 → E) ×
      (Fin (2 ^ last.fold) → Fin last.seedLen → E) × (Fin last.laneLen → E))
  | level :: next :: more, ch :: cs, c => do
    let r ← $ᵗ ((Fin (ch.γ.length + 1) → Fin 2 → E) ×
      (Fin (2 ^ level.fold) → Fin level.seedLen → E) × (Fin ch.betas.length → E))
    let t ← tailCoins (next :: more) cs c
    return (r, t)
  | [], _, _ | [_], _ :: _, _ | _ :: _ :: _, [], _ => pure PUnit.unit

/-- A function of the coins of two or more levels is a function of the coins of the first level
and of the coins of the rest. -/
theorem map_tailCoins_cons_cons {α : Type} (level next : Level) (more : List Level)
    (ch : SwitchChallenges) (cs : List SwitchChallenges) (c : LastChallenges)
    (f : TailCoins (level :: next :: more) (ch :: cs) c → α) :
    f <$> tailCoins (level :: next :: more) (ch :: cs) c =
      ($ᵗ ((Fin (ch.γ.length + 1) → Fin 2 → E) × (Fin (2 ^ level.fold) → Fin level.seedLen → E) ×
        (Fin ch.betas.length → E))) >>= fun r ↦
          (fun t ↦ f (r, t)) <$> tailCoins (next :: more) cs c := by
  refine (map_bind f _ _).trans (congrArg _ (funext fun r ↦ ?_))
  exact (map_bind f _ _).trans
    ((congrArg _ (funext fun t ↦ map_pure f (r, t))).trans (bind_pure_comp _ _))

/-- **`tailView` at uniform coins.** -/
theorem tailView_eq : ∀ (levels : List Level) (cs : List SwitchChallenges) (c : LastChallenges)
    (weights data : List (List E)),
    tailView levels cs c weights data =
      tailViewAt levels cs c weights data <$> tailCoins levels cs c
  | [last], [], c, weights, data => rfl
  | level :: next :: more, ch :: cs, c, weights, data => by
    rw [tailView, map_tailCoins_cons_cons]
    congr 1
    funext r
    rw [tailView_eq (next :: more) cs c]
    exact Functor.map_map _ _ _
  | [], _, _, _, _ | [_], _ :: _, _, _, _ | _ :: _ :: _, [], _, _, _ => rfl

/-- **The coins of the code switches** into the levels from their coins `t`, as
`Model.Prover.sampleProveRandomness` lists them: `r_ood` the pad `θ` of the level before, the seeds
and the masks of the level, and `g` at the last level. -/
def levelsCoins : (levels : List Level) → (cs : List SwitchChallenges) →
    (c : LastChallenges) → List E → TailCoins levels cs c → List SwitchRandomness
  | [_], [], _, θ, r => [⟨θ, ⟨seedLists r.2.1, maskLists r.1⟩, List.ofFn r.2.2⟩]
  | _ :: next :: more, _ :: cs, c, θ, (r, t) =>
    ⟨θ, ⟨seedLists r.2.1, maskLists r.1⟩, []⟩ :: levelsCoins (next :: more) cs c (List.ofFn r.2.2) t
  | [], _, _, _, _ | [_], _ :: _, _, _, _ | _ :: _ :: _, [], _, _, _ => []

/-- **The honest program of the levels after `0`** on the data cells `data` of the first, with the
weights `weightsOf` and the coins `t`. -/
def tailScript : (levels : List Level) → (cs : List SwitchChallenges) → (c : LastChallenges) →
    List (List E) → (E → List (List E)) → TailCoins levels cs c → Script Unit
  | [last], [], _, data, weightsOf, r =>
    Model.Prover.whirLevels [last] [] (levelLanes last data r.1 r.2.1) (List.ofFn r.2.2)
      weightsOf
  | level :: next :: more, _ :: cs, c, data, weightsOf, (r, t) =>
    Model.Prover.whirLevels (level :: next :: more)
      (levelsCoins (next :: more) cs c (List.ofFn r.2.2) t)
      (levelLanes level data r.1 r.2.1)
      [] weightsOf
  | [], _, _, _, _, _ | [_], _ :: _, _, _, _, _ | _ :: _ :: _, [], _, _, _, _ => .ret ()

/-- The positions of the first of the levels. -/
def headPositions : List Level → List SwitchChallenges → LastChallenges → List ℕ
  | [_], [], c => c.queries
  | _ :: _ :: _, ch :: _, _ => ch.queries
  | _, _, _ => []

/-- The lanes that the first of the levels commits from its data cells and its coins: its lanes,
and `g` at the last level. -/
def headOracle : (levels : List Level) → (cs : List SwitchChallenges) → (c : LastChallenges) →
    List (List E) → TailCoins levels cs c → List (List E)
  | [last], [], _, data, r => levelLanes last data r.1 r.2.1 ++ [List.ofFn r.2.2]
  | level :: _ :: _, _ :: _, _, data, (r, _) => levelLanes level data r.1 r.2.1
  | [], _, _, _, _ | [_], _ :: _, _, _, _ | _ :: _ :: _, [], _, _, _ => []

/-- **The shape and the challenges of the levels after `0` for a run**: `TailOk` with no condition
on the values of the pad weights. -/
def TailFit : List Level → List SwitchChallenges → LastChallenges → Prop
  | [last], [], c => last.maskLen = 2 ∧ last.logDomain < 64 ∧
      last.laneLen < 2 ^ last.logDomain ∧ c.γ.length = last.fold ∧ PositionsOk last c.queries
  | level :: next :: more, ch :: cs, c => level.maskLen = 2 ∧ level.logDomain < 64 ∧
      level.laneLen < 2 ^ level.logDomain ∧ level.mainVars = next.fold + next.mainVars ∧
      level.seedMaskAuxLen + level.padLen = 2 ^ next.fold * next.auxLen ∧ ch.γ.length = level.fold ∧
      ch.z.length = level.logLaneLen ∧ ch.betas.length = level.padLen ∧
      PositionsOk level ch.queries ∧ TailFit (next :: more) cs c
  | _, _, _ => False

/-- **The code switch into the levels** from their coins: its next lanes and the rest of the run
are `tailScript` on the cells of the next message. -/
theorem whirLevels_levelsCoins {next : Level} : ∀ {more : List Level}
    {cs : List SwitchChallenges} {c : LastChallenges}, TailFit (next :: more) cs c →
    ∀ (θ message : List E) (weightsOf : E → List (List E)) (t : TailCoins (next :: more) cs c),
    ∃ r coins, levelsCoins (next :: more) cs c θ t = r :: coins ∧ r.pad = θ ∧
      Model.Prover.whirLevels (next :: more) coins
        (Model.Prover.levelLanes next message.toArray r.nextRandomness)
        r.baseCaseMask weightsOf = tailScript (next :: more) cs c (cutLanes next message)
          weightsOf t ∧
      Model.Prover.levelLanes next message.toArray r.nextRandomness ++
        (if r.baseCaseMask = [] then [] else [r.baseCaseMask]) =
        headOracle (next :: more) cs c (cutLanes next message) t
  | [], [], c, hok, θ, message, weightsOf, r =>
    ⟨_, _, rfl, rfl, by simp only [tailScript]; rw [levelLanes_eq next hok.2.2.2.1], by
      have hd : next.laneLen ≠ 0 := by simp [Level.laneLen]
      simp only [headOracle, List.ofFn_eq_nil_iff, hd, ↓reduceIte]
      rw [levelLanes_eq next hok.2.2.2.1]⟩
  | _ :: _, _ :: _, _, hok, θ, message, weightsOf, (r, t) =>
    ⟨_, _, rfl, rfl, by simp only [tailScript]; rw [levelLanes_eq next hok.2.2.2.2.2.1], by
      simp only [headOracle, ↓reduceIte, List.append_nil]
      rw [levelLanes_eq next hok.2.2.2.2.2.1]⟩
  | [], _ :: _, _, hok, _, _, _, _ | _ :: _, [], _, hok, _, _, _, _ => hok.elim

/-- **The mask sum of the lanes of a view** is the mask sum of `Prover.sumcheckRounds`. -/
theorem roundMaskSum_levelLanes {level : Level} {data : List (List E)}
    (hdata : data.length = 2 ^ level.fold)
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen) {γ : List E}
    (hγ : γ.length = level.fold) (σ : Fin (γ.length + 1) → Fin 2 → E)
    (seeds : Fin (2 ^ level.fold) → Fin level.seedLen → E) (hmask : level.maskLen = 2) :
    roundMaskSum level (levelLanes level data σ seeds) =
      ∑ u ∈ Finset.range (2 ^ level.fold), dot ((maskWeights level.maskLen 0 level.fold).getD u [])
        ((maskLanes γ.length (maskLists σ)).getD u []) :=
  levelRounds_maskSum level hdata hdataLen (by rw [length_maskLanes, hγ])
    (fun l hl ↦ (length_mem_maskLanes σ l hl).trans hmask.symm) (by simp) (by simp)

/-- The lanes of a view are `2^k` lanes of `dim` cells. -/
theorem levelLanes_lengths {level : Level} {data : List (List E)}
    (hdata : data.length = 2 ^ level.fold)
    (hdataLen : ∀ lane ∈ data, lane.length = 2 ^ level.mainVars + level.auxLen) {γ : List E}
    (hγ : γ.length = level.fold) (σ : Fin (γ.length + 1) → Fin 2 → E)
    (seeds : Fin (2 ^ level.fold) → Fin level.seedLen → E) (hmask : level.maskLen = 2) :
    (levelLanes level data σ seeds).length = 2 ^ γ.length ∧
      ∀ lane ∈ levelLanes level data σ seeds, lane.length = level.laneLen :=
  ⟨by simp [levelLanes, packLanes, hdata, length_maskLanes, hγ],
    length_mem_levelLanes hmask hdataLen σ seeds⟩

/-- **The runs of the last level from two equal views** are alike. -/
theorem run_tail_last (last : Level)
    {c : LastChallenges} (hok : TailFit [last] [] c) (index : ℕ) (claimOf : E → Model.Claim)
    (h : List Ev) (htape : tailAt τ [last] (sampleCount h) = ([], c)) (cs₁ cs₂ : Commits)
    {weights data₁ data₂ : List (List E)} (weightsOf : E → List (List E))
    (hdata₁ : data₁.length = 2 ^ last.fold)
    (hdataLen₁ : ∀ lane ∈ data₁, lane.length = 2 ^ last.mainVars + last.auxLen)
    (hdata₂ : data₂.length = 2 ^ last.fold)
    (hdataLen₂ : ∀ lane ∈ data₂, lane.length = 2 ^ last.mainVars + last.auxLen)
    (hweights : weights.length = 2 ^ last.fold)
    (hweightsLen : ∀ lane ∈ weights, lane.length = 2 ^ last.mainVars + last.auxLen)
    (hweight : ∀ ε, roundWeights last weightsOf ε = levelWeights last (scaleLanes ε weights))
    (t₁ t₂ : TailCoins [last] [] c)
    (ha : answerOf cs₁ index (headPositions [last] [] c) =
      answerOf cs₂ index (headPositions [last] [] c))
    (hview : tailViewAt [last] [] c weights data₁ t₁ =
      tailViewAt [last] [] c weights data₂ t₂) :
    RunsAlike τ (tailScript [last] [] c data₁ weightsOf t₁)
      (tailScript [last] [] c data₂ weightsOf t₂)
      (Model.whirLevels index [last] claimOf) cs₁ cs₂ h [] := by
  obtain ⟨hmask, -, -, hγ, -⟩ := hok
  obtain rfl : c = lastAt τ last (sampleCount h) := (congrArg Prod.snd htape).symm
  simp only [lastAt] at hγ t₁ t₂ ha hview ⊢
  obtain ⟨hcount₁, hlanes₁⟩ := levelLanes_lengths hdata₁ hdataLen₁ hγ t₁.1 t₁.2.1 hmask
  obtain ⟨hcount₂, hlanes₂⟩ := levelLanes_lengths hdata₂ hdataLen₂ hγ t₂.1 t₂.2.1 hmask
  have hWlen := length_mem_levelWeights (.inl hmask) (length_mem_scaleLanes (τ (sampleCount h))
    hweightsLen)
  have hWc : (levelWeights last (scaleLanes (τ (sampleCount h)) weights)).length =
      2 ^ last.fold := by
    simp [levelWeights, packLanes, scaleLanes, hweights, maskWeights]
  have hm := congrArg (·.1.1) hview
  have hr := congrArg (·.1.2) hview
  have hμ := congrArg (·.2.1) hview
  have hR := congrArg (·.2.2.1) hview
  simp only [tailViewAt, lastView, levelView] at hm hr hμ hR
  have hF : ∀ (lanes : List (List E)), lanes.length = 2 ^ last.fold →
      (∀ lane ∈ lanes, lane.length = last.laneLen) →
      (cellMajor (foldAll (tapeValues τ (sampleCount h + 1) last.fold) lanes)).toList =
        (foldAll (tapeValues τ (sampleCount h + 1) last.fold) lanes).getD 0 [] ∧
      ((foldAll (tapeValues τ (sampleCount h + 1) last.fold) lanes).getD 0 []).length =
        last.laneLen := fun lanes hc hl ↦
    ⟨toList_cellMajor (length_foldAll _ (by rw [hγ]; exact hc)),
      length_getD_of_forall (foldAll_length _ hl) (by
        rw [length_foldAll _ (by rw [hγ]; exact hc)]; exact Nat.one_pos)⟩
  obtain ⟨hF₁, hF₁l⟩ := hF _ (hcount₁.trans (by rw [hγ])) hlanes₁
  obtain ⟨hF₂, hF₂l⟩ := hF _ (hcount₂.trans (by rw [hγ])) hlanes₂
  obtain ⟨hFW, -⟩ := hF _ hWc hWlen
  simp only [tailScript]
  refine run_last τ last index claimOf h cs₁ cs₂ weightsOf [] [] hlanes₁ hlanes₂
    (hcount₁.trans (by rw [hγ])) (hcount₂.trans (by rw [hγ])) (by rw [hweight]; exact hWlen)
    (by rw [hweight]; exact hWc)
    ?_ ?_ ?_ ?_ ?_ ha
  · rw [roundMaskSum_levelLanes hdata₁ hdataLen₁ hγ _ _ hmask,
      roundMaskSum_levelLanes hdata₂ hdataLen₂ hγ _ _ hmask]
    exact hm
  · rw [hweight]
    exact eq_of_getD_fin 0 (length_laneRounds _ _ _) (length_laneRounds _ _ _) hr
  · rw [hweight, hFW]
    exact hμ
  · rw [hF₁, hF₂, zipWith_ofFn _ _ hF₁l, zipWith_ofFn _ _ hF₂l]
    exact congrArg List.ofFn hR
  · rw [List.length_zipWith, hF₁, hF₁l]
    simp

/-- Two lists of `n` lanes with the same values at a point have the same values there. -/
theorem map_laneValue_eq (level : Level) {F : Type} [Field F] [Algebra K F] {A B : List (List F)}
    {n : ℕ} (hA : A.length = n)
    (hB : B.length = n) {p : ℕ}
    (h : ∀ u < n,
      laneValue level (A.getD u []) p = laneValue level (B.getD u []) p) :
    A.map (laneValue level · p) = B.map (laneValue level · p) :=
  List.ext_getElem (by simp [hA, hB]) fun u h1 h2 ↦ by
    have hu : u < n := by simpa [hA] using h1
    have := h u hu
    rw [List.getD_eq_getElem _ _ (hA ▸ hu), List.getD_eq_getElem _ _ (hB ▸ hu)] at this
    simpa using this

/-- **The rows of the first of the levels** at its positions are a function of the view: two
equal views give the lanes of `headOracle` the same values there, `g` at the last level from the
answer and the rows. -/
theorem headOracle_congr {next : Level} : ∀ {more : List Level} {cs : List SwitchChallenges}
    {c : LastChallenges}, TailFit (next :: more) cs c → ∀ {weights data₁ data₂ : List (List E)},
    data₁.length = 2 ^ next.fold →
    (∀ lane ∈ data₁, lane.length = 2 ^ next.mainVars + next.auxLen) →
    data₂.length = 2 ^ next.fold →
    (∀ lane ∈ data₂, lane.length = 2 ^ next.mainVars + next.auxLen) →
    ∀ (t₁ t₂ : TailCoins (next :: more) cs c),
    tailViewAt (next :: more) cs c weights data₁ t₁ =
      tailViewAt (next :: more) cs c weights data₂ t₂ →
    ∀ p ∈ headPositions (next :: more) cs c,
    (headOracle (next :: more) cs c data₁ t₁).map (laneValue next · p) =
      (headOracle (next :: more) cs c data₂ t₂).map (laneValue next · p)
  | [], [], c, ⟨hmask, _, _, hγ, _⟩, weights, data₁, data₂, hd₁, hl₁, hd₂, hl₂, r₁, r₂, hview,
      p, hp => by
    simp only [headPositions] at hp
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨hc₁, hL₁⟩ := levelLanes_lengths hd₁ hl₁ hγ r₁.1 r₁.2.1 hmask
    obtain ⟨hc₂, hL₂⟩ := levelLanes_lengths hd₂ hl₂ hγ r₂.1 r₂.2.1 hmask
    have hrows := congrFun (congrFun (congrArg (·.2.2.2) hview) ⟨q, hq⟩)
    have hans := congrArg (·.2.2.1) hview
    simp only [tailViewAt, lastView, levelView] at hrows hans
    have hlanes : (levelLanes next data₁ r₁.1 r₁.2.1).map
        (laneValue next · c.queries[q]) = (levelLanes next data₂ r₂.1 r₂.2.1).map
        (laneValue next · c.queries[q]) :=
      map_laneValue_eq next (hc₁.trans (by rw [hγ])) (hc₂.trans (by rw [hγ]))
        fun u hu ↦ hrows ⟨u, hu⟩
    have hF : ∀ (lanes : List (List E)), lanes.length = 2 ^ c.γ.length →
        (∀ lane ∈ lanes, lane.length = next.laneLen) →
        ((foldAll c.γ lanes).getD 0 []).length = next.laneLen := fun lanes hc hl ↦
      length_getD_of_forall (foldAll_length _ hl) (by rw [length_foldAll _ hc]; exact Nat.one_pos)
    have hg : ∀ (g : Fin next.laneLen → E) (lanes : List (List E)),
        lanes.length = 2 ^ c.γ.length → (∀ lane ∈ lanes, lane.length = next.laneLen) →
        laneValue next (List.ofFn fun e ↦ g e + c.combination *
          ((foldAll c.γ lanes).getD 0 []).getD e 0) c.queries[q] =
        laneValue next (List.ofFn g) c.queries[q] + c.combination *
          ∑ u ∈ Finset.range (2 ^ c.γ.length), (eqKernel c.γ).getD u 0 *
            laneValue next (lanes.getD u []) c.queries[q] := fun g lanes hc hl ↦ by
      have hz : (List.ofFn fun e ↦ g e + c.combination * ((foldAll c.γ lanes).getD 0 []).getD e 0) =
          List.zipWith (fun s f ↦ s + c.combination * f) (List.ofFn g)
            ((foldAll c.γ lanes).getD 0 []) :=
      (zipWith_ofFn (fun s f ↦ s + c.combination * f) g (hF lanes hc hl)).symm
      rw [hz, laneValue_zipWith next _ (by rw [List.length_ofFn, hF lanes hc hl]),
        laneValue_foldAll next c.γ hl hc]
    have h₁ := hg r₁.2.2 _ hc₁ hL₁
    have h₂ := hg r₂.2.2 _ hc₂ hL₂
    rw [show (List.ofFn fun e ↦ r₁.2.2 e + c.combination * _) =
      List.ofFn fun e ↦ r₂.2.2 e + c.combination * _ from congrArg List.ofFn hans, h₂] at h₁
    have hsum : ∑ u ∈ Finset.range (2 ^ c.γ.length), (eqKernel c.γ).getD u 0 *
        laneValue next ((levelLanes next data₁ r₁.1 r₁.2.1).getD u [])
          c.queries[q] = ∑ u ∈ Finset.range (2 ^ c.γ.length), (eqKernel c.γ).getD u 0 *
        laneValue next ((levelLanes next data₂ r₂.1 r₂.2.1).getD u [])
          c.queries[q] :=
      Finset.sum_congr rfl fun u hu ↦
        congrArg _ (hrows ⟨u, by rw [← hγ]; exact Finset.mem_range.1 hu⟩)
    rw [hsum] at h₁
    simp only [headOracle, List.map_append, List.map_cons, List.map_nil]
    rw [hlanes, add_right_cancel h₁]
  | _ :: _, _ :: _, _, ⟨hmask, _, _, _, _, hγ, _⟩, weights, data₁, data₂, hd₁, hl₁, hd₂, hl₂,
      (r₁, t₁), (r₂, t₂), hview, p, hp => by
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨hc₁, -⟩ := levelLanes_lengths hd₁ hl₁ hγ r₁.1 r₁.2.1 hmask
    obtain ⟨hc₂, -⟩ := levelLanes_lengths hd₂ hl₂ hγ r₂.1 r₂.2.1 hmask
    have hrows := congrFun (congrFun (congrArg (·.1.2.2) hview) ⟨q, hq⟩)
    simp only [tailViewAt, levelView] at hrows
    exact map_laneValue_eq next (hc₁.trans (by rw [hγ])) (hc₂.trans (by rw [hγ]))
      fun u hu ↦ hrows ⟨u, hu⟩
  | [], _ :: _, _, hok, _, _, _, _, _, _, _, _, _, _, _, _ | _ :: _, [], _, hok, _, _, _, _, _, _,
      _, _, _, _, _, _ => hok.elim

/-- The first of the levels has two mask cells and a domain in `K` longer than a lane. -/
theorem TailFit.head {next : Level} : ∀ {more : List Level} {cs : List SwitchChallenges}
    {c : LastChallenges}, TailFit (next :: more) cs c →
    next.maskLen = 2 ∧ next.logDomain < 64 ∧ next.laneLen < 2 ^ next.logDomain ∧
      ∀ p ∈ headPositions (next :: more) cs c, p < 2 ^ next.logDomain
  | [], [], _, ⟨hmask, hm, hdim, _, hpos, _⟩ => ⟨hmask, hm, hdim, hpos⟩
  | _ :: _, _ :: _, _, ⟨hmask, hm, hdim, _, _, _, _, _, ⟨hpos, _⟩, _⟩ => ⟨hmask, hm, hdim, hpos⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => h.elim

/-- The lanes that the first of the levels commits have at most `dim` cells. -/
theorem length_mem_headOracle {next : Level} : ∀ {more : List Level}
    {cs : List SwitchChallenges} {c : LastChallenges}, TailFit (next :: more) cs c →
    ∀ {data : List (List E)}, (∀ lane ∈ data, lane.length = 2 ^ next.mainVars + next.auxLen) →
    ∀ (t : TailCoins (next :: more) cs c),
    ∀ lane ∈ headOracle (next :: more) cs c data t, lane.length ≤ next.laneLen
  | [], [], _, ⟨hmask, _⟩, data, hl, r, lane, hlane => by
    simp only [headOracle, List.mem_append, List.mem_singleton] at hlane
    rcases hlane with hlane | rfl
    · exact (length_mem_levelLanes hmask hl r.1 r.2.1 lane hlane).le
    · simp
  | _ :: _, _ :: _, _, ⟨hmask, _⟩, data, hl, (r, _), lane, hlane =>
    (length_mem_levelLanes hmask hl r.1 r.2.1 lane hlane).le
  | [], _ :: _, _, h, _, _, _, _, _ | _ :: _, [], _, h, _, _, _, _, _ => h.elim

/-- **The runs of the levels** from two data of their first level with equal views at the
challenges of the tape are alike, with the pad weights of the tape. -/
def TailRuns (levels : List Level) (cs : List SwitchChallenges)
    (c : LastChallenges) : Prop :=
  ∀ {level : Level}, levels.head? = some level → ∀ (index : ℕ) (claimOf : E → Model.Claim)
    (h : List Ev), tailAt τ levels (sampleCount h) = (cs, c) → ∀ (cs₁ cs₂ : Commits),
    cs₁.length = index + 1 → cs₂.length = index + 1 →
    ∀ {weights data₁ data₂ : List (List E)} (weightsOf : E → List (List E)),
    data₁.length = 2 ^ level.fold →
    (∀ lane ∈ data₁, lane.length = 2 ^ level.mainVars + level.auxLen) →
    data₂.length = 2 ^ level.fold →
    (∀ lane ∈ data₂, lane.length = 2 ^ level.mainVars + level.auxLen) →
    weights.length = 2 ^ level.fold →
    (∀ lane ∈ weights, lane.length = 2 ^ level.mainVars + level.auxLen) →
    (∀ ε, roundWeights level weightsOf ε = levelWeights level (scaleLanes ε weights)) →
    ∀ (t₁ t₂ : TailCoins levels cs c),
    answerOf cs₁ index (headPositions levels cs c) =
      answerOf cs₂ index (headPositions levels cs c) →
    tailViewAt levels cs c weights data₁ t₁ =
      tailViewAt levels cs c weights data₂ t₂ →
    RunsAlike τ (tailScript levels cs c data₁ weightsOf t₁)
      (tailScript levels cs c data₂ weightsOf t₂)
      (Model.whirLevels index levels claimOf)
      cs₁ cs₂ h (cs.map (·.betas))

/-- **The runs of the last level** (`TailRuns`). -/
theorem tailRuns_last (last : Level)
    {c : LastChallenges} (hok : TailFit [last] [] c) : TailRuns τ [last] [] c := by
  intro level hhead index claimOf h htape cs₁ cs₂ _ _ weights data₁ data₂ weightsOf hd₁ hl₁ hd₂
    hl₂ hw hwl hweight t₁ t₂ ha hview
  cases Option.some.inj hhead
  exact run_tail_last τ last hok index claimOf h htape cs₁ cs₂ weightsOf hd₁ hl₁
    hd₂ hl₂ hw hwl hweight t₁ t₂ ha hview

/-- **The runs of a code switch and the levels after it** (`TailRuns`) from those of the levels
after it. -/
theorem tailRuns_codeSwitch (level next : Level)
    (more : List Level) {ch : SwitchChallenges} {cs : List SwitchChallenges} {c : LastChallenges}
    (hok : TailFit (level :: next :: more) (ch :: cs) c)
    (ih : TailRuns τ (next :: more) cs c) :
    TailRuns τ (level :: next :: more) (ch :: cs) c := by
  intro lvl hhead index claimOf h htape cs₁ cs₂ hlen₁ hlen₂ weights data₁ data₂ weightsOf hd₁ hl₁
    hd₂ hl₂ hw hwl hweight t₁ t₂ ha hview
  cases Option.some.inj hhead
  obtain ⟨hmask, -, -, hmainVars, hpad, hγ, -, -, -, hok'⟩ := hok
  obtain ⟨hmask', hm', hdim', hq'⟩ := hok'.head
  simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape
  obtain ⟨⟨rfl, htail₁⟩, htail₂⟩ := htape
  obtain ⟨r₁, u₁⟩ := t₁
  obtain ⟨r₂, u₂⟩ := t₂
  obtain ⟨hcount₁, hlanes₁⟩ := levelLanes_lengths hd₁ hl₁ hγ r₁.1 r₁.2.1 hmask
  obtain ⟨hcount₂, hlanes₂⟩ := levelLanes_lengths hd₂ hl₂ hγ r₂.1 r₂.2.1 hmask
  have hWlen := length_mem_levelWeights (.inl hmask) (length_mem_scaleLanes (τ (sampleCount h)) hwl)
  have hWc : (levelWeights level (scaleLanes (τ (sampleCount h)) weights)).length =
      2 ^ level.fold := by
    simp [levelWeights, packLanes, scaleLanes, hw, maskWeights]
  have hm := congrArg (·.1.1.1) hview
  have hr := congrArg (·.1.1.2) hview
  have hy := congrArg (·.1.2.1) hview
  have htv := congrArg (·.2) hview
  simp only [tailViewAt, levelView] at hm hr hy htv
  have hF : ∀ (lanes : List (List E)), lanes.length = 2 ^ level.fold →
      (cellMajor (foldAll (switchAt τ level (sampleCount h)).1.γ lanes)).toList =
        (foldAll (switchAt τ level (sampleCount h)).1.γ lanes).getD 0 [] := fun lanes hc ↦
    toList_cellMajor (length_foldAll _ (by rw [hγ]; exact hc))
  have hF₁ := hF _ (hcount₁.trans (by rw [hγ]))
  have hF₂ := hF _ (hcount₂.trans (by rw [hγ]))
  have hFW := hF _ hWc
  simp only [tailScript]
  obtain ⟨rr₁, coins₁, hco₁, hpad₁, hscript₁, horacle₁⟩ := whirLevels_levelsCoins hok'
    (List.ofFn r₁.2.2) ((foldAll (switchAt τ level (sampleCount h)).1.γ
      (levelLanes level data₁ r₁.1 r₁.2.1)).getD 0 [] ++ List.ofFn r₁.2.2)
    (fun _ ↦ Model.laneWeights next
      (Model.messageWeight level (cellMajor (foldAll (switchAt τ level (sampleCount h)).1.γ
        (roundWeights level weightsOf (τ (sampleCount h))))).toList
        (switchAt τ level (sampleCount h)).1.z (switchAt τ level (sampleCount h)).1.betas
        (switchAt τ level (sampleCount h)).1.lam (switchAt τ level (sampleCount h)).1.queries)) u₁
  obtain ⟨rr₂, coins₂, hco₂, hpad₂, hscript₂, horacle₂⟩ := whirLevels_levelsCoins hok'
    (List.ofFn r₂.2.2) ((foldAll (switchAt τ level (sampleCount h)).1.γ
      (levelLanes level data₂ r₂.1 r₂.2.1)).getD 0 [] ++ List.ofFn r₂.2.2)
    (fun _ ↦ Model.laneWeights next
      (Model.messageWeight level (cellMajor (foldAll (switchAt τ level (sampleCount h)).1.γ
        (roundWeights level weightsOf (τ (sampleCount h))))).toList
        (switchAt τ level (sampleCount h)).1.z (switchAt τ level (sampleCount h)).1.betas
        (switchAt τ level (sampleCount h)).1.lam (switchAt τ level (sampleCount h)).1.queries)) u₂
  rw [hco₁, hco₂]
  refine run_codeSwitch τ level next more index claimOf h cs₁ cs₂ weightsOf rr₁ rr₂
    coins₁ coins₂ [] [] (cs.map (·.betas)) hlanes₁ hlanes₂ (hcount₁.trans (by rw [hγ]))
    (hcount₂.trans (by rw [hγ])) (by rw [hweight]; exact hWlen) (by rw [hweight]; exact hWc) ?_ ?_
    ?_ (by omega) (by omega) ha ?_
  · rw [roundMaskSum_levelLanes hd₁ hl₁ hγ _ _ hmask,
      roundMaskSum_levelLanes hd₂ hl₂ hγ _ _ hmask]
    exact hm
  · rw [hweight]
    exact eq_of_getD_fin 0 (length_laneRounds _ _ _) (length_laneRounds _ _ _) hr
  · rw [hF₁, hF₂, hpad₁, hpad₂]
    exact hy
  · intro claim h' hh'
    simp only [switchCommit]
    rw [hF₁, hF₂, hpad₁, hpad₂, hscript₁, hscript₂, horacle₁, horacle₂]
    refine ih rfl (index + 1) (fun _ ↦ claim) h' (by rw [hh']; exact Prod.ext htail₁ htail₂) _ _
      (by simp [hlen₁]) (by simp [hlen₂]) _ (length_cutLanes _ _) (length_mem_cutLanes _ _)
      (length_cutLanes _ _) (length_mem_cutLanes _ _) (length_cutLanes _ _)
      (length_mem_cutLanes _ _) (fun ε ↦ ?_) u₁ u₂ ?_ htv
    · rw [roundWeights_laneWeights next (Or.inl hmask'), hweight, hFW]
      rfl
    · exact answerOf_levelWord_congr hm' hdim'.le (by simp [hlen₁]) (by simp [hlen₂]) _
        (length_mem_headOracle hok' (length_mem_cutLanes _ _) u₁)
        (length_mem_headOracle hok' (length_mem_cutLanes _ _) u₂) hq'
        (headOracle_congr hok' (length_cutLanes _ _) (length_mem_cutLanes _ _)
          (length_cutLanes _ _) (length_mem_cutLanes _ _) u₁ u₂ htv)

/-- **The runs of the levels after `0`** (`TailRuns`) for levels and challenges with `TailFit`. -/
theorem run_tail : ∀ (levels : List Level)
    (cs : List SwitchChallenges) (c : LastChallenges), TailFit levels cs c →
    TailRuns τ levels cs c
  | [last], [], _, hok => tailRuns_last τ last hok
  | level :: next :: more, _ :: cs, c, hok => tailRuns_codeSwitch τ level next more
      hok (run_tail (next :: more) cs c hok.2.2.2.2.2.2.2.2.2)
  | [], _, _, hok | [_], _ :: _, _, hok | _ :: _ :: _, [], _, hok => hok.elim

end Tail

/-! ## The opening -/

section Open

variable (τ : ℕ → E)

/-- The type of the coins of level `0`, as `openView` draws them: the masks, the seeds of the
lanes and the pad. -/
abbrev Level0Coins (level : Level) (ch : SwitchChallenges) : Type :=
  (Fin (ch.γ.length + 1) → Fin 6 → K) × (Fin (2 ^ level.fold) → Fin level.seedLen → K) ×
    (Fin ch.betas.length → E)

/-- **The view of the opening at its coins** `r` and `t`, the value of `openView`. -/
def openViewAt (shape : Shape) (words : Vector K (2 ^ shape.n)) (claims : List (List E × E))
    (level next : Level) (more : List Level) (ch : SwitchChallenges)
    (cs : List SwitchChallenges) (c : LastChallenges) (r : Level0Coins level ch)
    (t : TailCoins (next :: more) cs c) : OpenView (level :: next :: more) (ch :: cs) c :=
  (level0View level (firstData level words)
      (scaleLanes ch.epsilon (firstWeights level claims ch.epsilon))
      ch.γ (eqKernel ch.z) ch.betas ch.queries r,
    tailViewAt (next :: more) cs c
      (nextWeights level next (firstWeights level claims ch.epsilon) ch.epsilon
        ch.γ ch.z ch.betas ch.lam ch.queries)
      (level0NextData level next (firstData level words) ch.γ ch.betas r) t)

/-- **The view of the opening at uniform coins**, the coins of level `0` first. -/
theorem openView_eq (shape : Shape) (words : Vector K (2 ^ shape.n)) (claims : List (List E × E))
    (level next : Level) (more : List Level) (ch : SwitchChallenges)
    (cs : List SwitchChallenges) (c : LastChallenges) :
    openView shape words claims (level :: next :: more) (ch :: cs) c =
      (do let r ← $ᵗ (Level0Coins level ch); let t ← tailCoins (next :: more) cs c
          return openViewAt shape words claims level next more ch cs c r t) := by
  simp only [openView, tailView_eq]
  exact congrArg _ (funext fun r ↦ (Functor.map_map _ _ _).trans (map_eq_bind_pure_comp _ _ _))

/-- The commitment of level `0` that `Model.Prover.commit` builds from its lanes. -/
def level0Commit (shape : Shape) (first : Level) (lanes : List (List K)) : ℕ × ℕ × Word :=
  (first.logDomain, shape.lanes,
    Model.Prover.firstWord (lanes.map fun lane ↦ Model.Prover.encode first (lane.map ofK)))

/-- **The run of the honest opening** on the machine `chal`: `Model.Prover.proveWhir` on the lanes
of level `0` of the words with the coins `r` and `coins`, against the levels of `whirLevels` from
level `0` with the claims `claims` batched, commitment `0` the leaves of `Model.Prover.commit`. -/
def openRun (chal : List Ev → E) (shape : Shape) (claims : List (List E × E))
    (words : Vector K (2 ^ shape.n)) (r : LaneRandomness K) (coins : List SwitchRandomness) :
    List Ev × Option (List (List E)) :=
  match Model.zkLevels shape.n shape.logInvRate with
  | [] => ([], none)
  | levels@(first :: _) =>
    causalRun chal
      (Model.Prover.proveWhir levels (Model.Prover.levelLanes first words.toArray r) claims coins)
      (Model.whirLevels 0 levels (Model.inputClaim first claims))
      [level0Commit shape first (Model.Prover.levelLanes first words.toArray r)] []

/-- **The openings of two commitments of level `0`** at positions in the domain agree if the
lanes have the same values at those positions. -/
theorem answerOf_level0Commit_congr {shape : Shape} {level : Level}
    (hm : level.logDomain < 64) (hdim : level.laneLen ≤ 2 ^ level.logDomain)
    {L₁ L₂ : List (List K)} (hL₁ : ∀ l ∈ L₁, l.length ≤ level.laneLen)
    (hL₂ : ∀ l ∈ L₂, l.length ≤ level.laneLen) {qs : List ℕ}
    (hq : ∀ p ∈ qs, p < 2 ^ level.logDomain)
    (hv : ∀ p ∈ qs, L₁.map (laneValue level · p) = L₂.map (laneValue level · p)) :
    answerOf [level0Commit shape level L₁] 0 qs =
      answerOf [level0Commit shape level L₂] 0 qs := by
  rw [← List.nil_append [level0Commit shape level L₁],
    ← List.nil_append [level0Commit shape level L₂],
    answerOf_append_self (cs := []) (i := 0) rfl, answerOf_append_self (cs := []) (i := 0) rfl]
  refine congrArg some (List.map_congr_left fun p hp ↦ ?_)
  simp only [level0Commit, Model.Prover.firstWord, Nat.mod_eq_of_lt (hq p hp)]
  have key : ∀ L : List (List K), (∀ l ∈ L, l.length ≤ level.laneLen) →
      (L.map fun lane ↦ Model.Prover.encode level (lane.map ofK)).map
        (fun code ↦ (code.getD p 0).c0) =
      L.map (laneValue level · p) := by
    intro L hL
    rw [List.map_map]
    refine List.map_congr_left fun l hl ↦ ?_
    simp only [Function.comp_apply]
    rw [encode_getD hm hdim (by simpa using hL l hl) (hq p hp),
      ← ofK_laneValue]
    rfl
  rw [key L₁ hL₁, key L₂ hL₂, hv p hp]

/-- **The positions of a level on the tape** satisfy `QueriesOk`. -/
theorem queriesOk_positionsAt (level : Level) (h1 : 1 ≤ level.logDomain)
    (h128 : level.logDomain ≤ 128) (p : ℕ) : QueriesOk level (positionsAt τ level p) := by
  obtain ⟨qs, hqs, hlen, hb⟩ := onCoins_sampleQueries τ h1 h128 level.queries p
  simp only [positionsAt, hqs, Option.map_some, Option.getD_some]
  exact ⟨hlen, hb⟩

/-- The positions of a level on the tape satisfy `PositionsOk`. -/
private theorem positionsOk_positionsAt (level : Level) (h1 : 1 ≤ level.logDomain)
    (hm : level.logDomain < 64) (p : ℕ) : PositionsOk level (positionsAt τ level p) := by
  obtain ⟨hlen, hb⟩ := queriesOk_positionsAt τ level h1 (by omega) p
  have := (List.dedup_sublist (positionsAt τ level p)).length_le
  exact ⟨hb, by simp only [Level.seedLen]; omega⟩

/-- The challenges that a tape gives levels with two mask cells, a domain of `1` to `63`
variables longer than a lane and the shape relations satisfy `TailFit`. -/
private theorem tailFit_tailAt : ∀ (level : Level) (more : List Level) (p : ℕ),
    (∀ l ∈ level :: more, l.maskLen = 2 ∧ 1 ≤ l.logDomain ∧ l.logDomain < 64 ∧
      l.laneLen < 2 ^ l.logDomain) → ShapeChain (level :: more) →
    TailFit (level :: more) (tailAt τ (level :: more) p).1 (tailAt τ (level :: more) p).2
  | level, [], _, hall, _ => by
    obtain ⟨hmask, h1, hm, hdim⟩ := hall level List.mem_cons_self
    exact ⟨hmask, hm, hdim, length_tapeValues τ _ _, positionsOk_positionsAt τ level h1 hm _⟩
  | level, next :: more, _, hall, ⟨hmainVars, hpad, hchain⟩ => by
    obtain ⟨hmask, h1, hm, hdim⟩ := hall level List.mem_cons_self
    exact ⟨hmask, hm, hdim, hmainVars, hpad, length_tapeValues τ _ _, length_tapeValues τ _ _,
      length_tapeValues τ _ _, positionsOk_positionsAt τ level h1 hm _,
      tailFit_tailAt next more _ (fun l hl ↦ hall l (List.mem_cons_of_mem _ hl)) hchain⟩

/-- **The challenges of a tape fit the levels of a shape in scope**: the fold challenges and the
positions of level `0`, and `TailFit` for the levels after it, whatever the pad weights. -/
theorem fit_tailAt {shape : Shape} (hs : shape.Valid) {level next : Level}
    {more : List Level} (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: more)
    {ch : SwitchChallenges} {cs : List SwitchChallenges} {c : LastChallenges}
    (htape : tailAt τ (level :: next :: more) 0 = (ch :: cs, c)) :
    ch.γ.length = level.fold ∧ QueriesOk level ch.queries ∧ TailFit (next :: more) cs c := by
  have hall : ∀ l ∈ level :: next :: more,
      1 ≤ l.logDomain ∧ l.logDomain < 64 ∧ l.laneLen < 2 ^ l.logDomain := fun l hm ↦ by
    rw [← hl] at hm
    have h := dimension_lt_of_zkLevels hs hm
    refine ⟨Nat.one_le_iff_ne_zero.2 fun h0 ↦ ?_, logDomain_lt_of_zkLevels hs hm, h⟩
    have h2 := Nat.one_le_two_pow (n := l.mainVars)
    simp only [Level.laneLen, h0, pow_zero] at h
    omega
  have hchain := shapeChain_zkLevels hs
  rw [hl] at hchain
  have hmasks := (zkLevels_masks hl).2.2
  simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape
  obtain ⟨⟨rfl, htail₁⟩, htail₂⟩ := htape
  obtain ⟨h1, hm, -⟩ := hall level List.mem_cons_self
  have h := tailFit_tailAt τ next more (switchAt τ level 0).2
    (fun l hm' ↦ ⟨hmasks l hm', hall l (List.mem_cons_of_mem _ hm')⟩) hchain.2.2
  rw [htail₁, htail₂] at h
  exact ⟨length_tapeValues τ _ _, queriesOk_positionsAt τ level h1 (by omega) _, h⟩

/-- The lanes of level `0` and the weights of its rounds: `2^k` lanes and weights of `dim`
cells. -/
theorem openLanes_lengths {shape : Shape}
    (hvalid : shape.Valid) {level : Level} {rest : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: rest) (claims : List (List E × E))
    (words : Vector K (2 ^ shape.n)) {γ : List E} (hγ : γ.length = level.fold)
    (σ : Fin (γ.length + 1) → Fin 6 → K) (seeds : Fin (2 ^ level.fold) → Fin level.seedLen → K) :
    ((level0Lanes level (firstData level words) σ
      seeds).map (·.map ofK)).length = 2 ^ level.fold ∧
    (∀ lane ∈ (level0Lanes level (firstData level words)
      σ seeds).map (·.map ofK), lane.length = level.laneLen) ∧
    (∀ ε, roundWeights level (fun ε ↦ (Model.inputClaim level claims ε).weights) ε =
      levelWeights level (scaleLanes ε (firstWeights level claims ε))) ∧
    (∀ ε, ∀ lane ∈ levelWeights level (scaleLanes ε (firstWeights level claims ε)),
      lane.length = level.laneLen) ∧
    ∀ ε, (levelWeights level (scaleLanes ε (firstWeights level claims ε))).length =
      2 ^ level.fold := by
  have hs := hvalid
  obtain ⟨-, hmask, -⟩ := zkLevels_masks hl
  obtain ⟨-, haux⟩ := zkLevels_head hs hl
  have hd : (firstData level words).length = 2 ^ level.fold := by simp [firstData]
  have hdl : ∀ lane ∈ (firstData level words).map (·.map ofK),
      lane.length = 2 ^ level.mainVars + level.auxLen := by simp [firstData, haux]
  refine ⟨?_, ?_, fun ε ↦ ?_, fun ε ↦ ?_, fun ε ↦ ?_⟩
  · rw [level0Lanes, packLanes_map]
    simp [packLanes, hd, length_maskLanes, hγ, seedLists]
  · rw [level0Lanes, packLanes_map]
    refine length_mem_packLanes level hdl ?_ ?_
    · intro lane hlane
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hlane
      rw [seedLists, List.mem_ofFn] at hl
      obtain ⟨u, rfl⟩ := hl
      rw [List.length_map, List.length_ofFn]
    · intro lane hlane
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hlane
      rw [List.length_map, length_mem_maskLanes σ l hl, hmask]
  · exact roundWeights_inputClaim level hmask haux claims ε
  · exact length_mem_levelWeights (.inr hmask)
      (length_mem_scaleLanes _ (by simp [firstWeights, haux]))
  · simp [levelWeights, packLanes, scaleLanes, firstWeights, maskWeights]

/-- **The runs of the opening on a tape with other commitments** ([CFW26] Theorem 4.7, the view as
the transcript). Two honest openings of `words₁`, `words₂` with equal views of the opening except
the opened rows of level `0`, against commitments `W₁`, `W₂` of level `0` with the same answers at
the positions of the tape, are alike, with the pad weights of the tape, whatever their values. -/
theorem run_open_words {shape : Shape} (hvalid : shape.Valid)
    {level next : Level} {more : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: more)
    (claims : List (List E × E))
    {ch : SwitchChallenges} {cs : List SwitchChallenges} {c : LastChallenges}
    (htape : tailAt τ (level :: next :: more) 0 = (ch :: cs, c))
    (words₁ words₂ : Vector K (2 ^ shape.n))
    (r₁ r₂ : Level0Coins level ch) (t₁ t₂ : TailCoins (next :: more) cs c)
    (W₁ W₂ : ℕ × ℕ × Word) (ha : answerOf [W₁] 0 ch.queries = answerOf [W₂] 0 ch.queries)
    (hview : ((openViewAt shape words₁ claims level next more ch cs c r₁ t₁).1.1,
        (openViewAt shape words₁ claims level next more ch cs c r₁ t₁).1.2.1,
        (openViewAt shape words₁ claims level next more ch cs c r₁ t₁).2) =
      ((openViewAt shape words₂ claims level next more ch cs c r₂ t₂).1.1,
        (openViewAt shape words₂ claims level next more ch cs c r₂ t₂).1.2.1,
        (openViewAt shape words₂ claims level next more ch cs c r₂ t₂).2)) :
    RunsAlike τ
      (Model.Prover.proveWhir (level :: next :: more)
        (Model.Prover.levelLanes level words₁.toArray ⟨seedLists r₁.2.1, maskLists r₁.1⟩) claims
        (levelsCoins (next :: more) cs c (List.ofFn r₁.2.2) t₁))
      (Model.Prover.proveWhir (level :: next :: more)
        (Model.Prover.levelLanes level words₂.toArray ⟨seedLists r₂.2.1, maskLists r₂.1⟩) claims
        (levelsCoins (next :: more) cs c (List.ofFn r₂.2.2) t₂))
      (Model.whirLevels 0 (level :: next :: more) (Model.inputClaim level claims)) [W₁] [W₂] []
      ((ch :: cs).map (·.betas)) := by
  have hs := hvalid
  obtain ⟨-, hmask, -⟩ := zkLevels_masks hl
  obtain ⟨-, haux⟩ := zkLevels_head hs hl
  obtain ⟨hγ, -, hok'⟩ := fit_tailAt τ hs hl htape
  obtain ⟨hmask', hm', hdim', hq'⟩ := hok'.head
  simp only [tailAt, Prod.mk.injEq, List.cons.injEq] at htape
  obtain ⟨⟨rfl, htail₁⟩, htail₂⟩ := htape
  rw [← level0Lanes_eq_levelLanes words₁ haux hγ, ← level0Lanes_eq_levelLanes words₂ haux hγ]
  obtain ⟨hc₁, hlanes₁, hweight0, hWlen, hWc⟩ :=
    openLanes_lengths hvalid hl claims words₁ hγ r₁.1 r₁.2.1
  obtain ⟨hc₂, hlanes₂, -⟩ := openLanes_lengths hvalid hl claims words₂ hγ r₂.1 r₂.2.1
  have hms := congrArg (·.1.1) hview
  have hrr := congrArg (·.1.2) hview
  have hyy := congrArg (·.2.1) hview
  have htv := congrArg (·.2.2) hview
  simp only [openViewAt, level0View] at hms hrr hyy htv
  have hF : ∀ (lanes : List (List E)), lanes.length = 2 ^ level.fold →
      (cellMajor (foldAll (switchAt τ level 0).1.γ lanes)).toList =
        (foldAll (switchAt τ level 0).1.γ lanes).getD 0 [] := fun lanes hc ↦
    toList_cellMajor (length_foldAll _ (by rw [hγ]; exact hc))
  have hF₁ := hF _ hc₁
  have hF₂ := hF _ hc₂
  have hFW := hF _ (hWc (τ 0))
  have hmsum : ∀ (words : Vector K (2 ^ shape.n)) (r : Level0Coins level
      (switchAt τ level 0).1), roundMaskSum level ((level0Lanes level
        (firstData level words) r.1 r.2.1).map (·.map ofK)) =
      ∑ u ∈ Finset.range (2 ^ level.fold), dot ((maskWeights level.maskLen 0 level.fold).getD u [])
        (((maskLanes (switchAt τ level 0).1.γ.length (maskLists r.1)).map
          (·.map ofK)).getD u []) := by
    intro words r
    rw [level0Lanes, packLanes_map]
    exact levelRounds_maskSum level (by simp [firstData]) (by simp [firstData, haux])
      (by simp [length_maskLanes, hγ])
      (fun x hx ↦ by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        rw [List.length_map, length_mem_maskLanes r.1 y hy, hmask])
      (by simp [seedLists]) (fun l hl ↦ by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
        rw [seedLists, List.mem_ofFn] at hx
        obtain ⟨u, rfl⟩ := hx
        rw [List.length_map, List.length_ofFn])
  simp only [Model.Prover.proveWhir]
  obtain ⟨rr₁, coins₁, hco₁, hpad₁, hscript₁, horacle₁⟩ := whirLevels_levelsCoins hok'
    (List.ofFn r₁.2.2) ((foldAll (switchAt τ level 0).1.γ ((level0Lanes level
      (firstData level words₁) r₁.1 r₁.2.1).map (·.map ofK))).getD
      0 [] ++
      List.ofFn r₁.2.2) (fun _ ↦ Model.laneWeights next
      (Model.messageWeight level (cellMajor (foldAll (switchAt τ level 0).1.γ
        (roundWeights level (fun ε ↦ (Model.inputClaim level claims ε).weights) (τ 0)))).toList
        (switchAt τ level 0).1.z (switchAt τ level 0).1.betas (switchAt τ level 0).1.lam
        (switchAt τ level 0).1.queries)) t₁
  obtain ⟨rr₂, coins₂, hco₂, hpad₂, hscript₂, horacle₂⟩ := whirLevels_levelsCoins hok'
    (List.ofFn r₂.2.2) ((foldAll (switchAt τ level 0).1.γ ((level0Lanes level
      (firstData level words₂) r₂.1 r₂.2.1).map (·.map ofK))).getD
      0 [] ++
      List.ofFn r₂.2.2) (fun _ ↦ Model.laneWeights next
      (Model.messageWeight level (cellMajor (foldAll (switchAt τ level 0).1.γ
        (roundWeights level (fun ε ↦ (Model.inputClaim level claims ε).weights) (τ 0)))).toList
        (switchAt τ level 0).1.z (switchAt τ level 0).1.betas (switchAt τ level 0).1.lam
        (switchAt τ level 0).1.queries)) t₂
  rw [hco₁, hco₂]
  refine run_codeSwitch τ level next more 0 (Model.inputClaim level claims) [] [W₁] [W₂]
    (fun ε ↦ (Model.inputClaim level claims ε).weights) rr₁ rr₂ coins₁ coins₂ [] []
    (cs.map (·.betas)) hlanes₁ hlanes₂ hc₁ hc₂ (by rw [hweight0]; exact hWlen _)
    (by rw [hweight0]; exact hWc _) ?_ ?_ ?_ Nat.one_pos Nat.one_pos ha ?_ <;>
    try simp only [show sampleCount ([] : List Ev) = 0 from rfl]
  · rw [hmsum, hmsum]
    exact hms
  · rw [hweight0]
    exact eq_of_getD_fin 0 (length_laneRounds _ _ _) (length_laneRounds _ _ _) hrr
  · rw [hF₁, hF₂, hpad₁, hpad₂]
    exact hyy
  · intro claim h' hh'
    simp only [switchCommit]
    rw [hF₁, hF₂, hpad₁, hpad₂, hscript₁, hscript₂, horacle₁, horacle₂]
    refine run_tail τ (next :: more) cs c hok' rfl 1 (fun _ ↦ claim)
      h' (by rw [hh']; exact Prod.ext htail₁ htail₂) _ _ (by simp) (by simp) _ (length_cutLanes _ _)
      (length_mem_cutLanes _ _) (length_cutLanes _ _) (length_mem_cutLanes _ _)
      (length_cutLanes _ _) (length_mem_cutLanes _ _) (fun ε ↦ ?_) t₁ t₂ ?_ htv
    · rw [roundWeights_laneWeights next (Or.inl hmask'), hweight0, hFW]
      rfl
    · exact answerOf_levelWord_congr hm' hdim'.le (by simp) (by simp) _
        (length_mem_headOracle hok' (length_mem_cutLanes _ _) t₁)
        (length_mem_headOracle hok' (length_mem_cutLanes _ _) t₂) hq'
        (headOracle_congr hok' (length_cutLanes _ _) (length_mem_cutLanes _ _)
          (length_cutLanes _ _) (length_mem_cutLanes _ _) t₁ t₂ htv)


/-- **The runs of the opening on a tape** ([CFW26] Theorem 4.7, the view as the transcript). Two
honest openings of `words₁`, `words₂` with equal views of the opening at the challenges of the tape
are alike, with the pad weights of the tape, whatever their values. -/
theorem run_open {shape : Shape} (hvalid : shape.Valid)
    {level next : Level} {more : List Level}
    (hl : Model.zkLevels shape.n shape.logInvRate = level :: next :: more)
    (claims : List (List E × E))
    {ch : SwitchChallenges} {cs : List SwitchChallenges} {c : LastChallenges}
    (htape : tailAt τ (level :: next :: more) 0 = (ch :: cs, c))
    (words₁ words₂ : Vector K (2 ^ shape.n))
    (r₁ r₂ : Level0Coins level ch) (t₁ t₂ : TailCoins (next :: more) cs c)
    (hview : openViewAt shape words₁ claims level next more ch cs c r₁ t₁ =
      openViewAt shape words₂ claims level next more ch cs c r₂ t₂) :
    RunsAlike τ
      (Model.Prover.proveWhir (level :: next :: more)
        (Model.Prover.levelLanes level words₁.toArray ⟨seedLists r₁.2.1, maskLists r₁.1⟩) claims
        (levelsCoins (next :: more) cs c (List.ofFn r₁.2.2) t₁))
      (Model.Prover.proveWhir (level :: next :: more)
        (Model.Prover.levelLanes level words₂.toArray ⟨seedLists r₂.2.1, maskLists r₂.1⟩) claims
        (levelsCoins (next :: more) cs c (List.ofFn r₂.2.2) t₂))
      (Model.whirLevels 0 (level :: next :: more) (Model.inputClaim level claims))
      [level0Commit shape level
        (Model.Prover.levelLanes level words₁.toArray ⟨seedLists r₁.2.1, maskLists r₁.1⟩)]
      [level0Commit shape level
        (Model.Prover.levelLanes level words₂.toArray ⟨seedLists r₂.2.1, maskLists r₂.1⟩)] []
      ((ch :: cs).map (·.betas)) := by
  have hs := hvalid
  have hmem : level ∈ Model.zkLevels shape.n shape.logInvRate := by
    rw [hl]; exact List.mem_cons_self
  obtain ⟨-, haux⟩ := zkLevels_head hs hl
  obtain ⟨hγ, ⟨-, hq⟩, -⟩ := fit_tailAt τ hs hl htape
  refine run_open_words τ hvalid hl claims htape words₁ words₂ r₁ r₂ t₁ t₂ _ _ ?_
    (by rw [hview])
  have hrows := congrArg (·.1.2.2) hview
  simp only [openViewAt, level0View] at hrows
  have hL := fun (words : Vector K (2 ^ shape.n)) (r : Level0Coins level ch) ↦
    openLanes_lengths hvalid hl claims words hγ r.1 r.2.1
  have hK : ∀ (words : Vector K (2 ^ shape.n)) (r : Level0Coins level ch),
      ∀ l ∈ level0Lanes level (firstData level words) r.1 r.2.1, l.length ≤ level.laneLen :=
    fun words r l hl' ↦ by
      rw [← List.length_map (f := ofK)]
      exact ((hL words r).2.1 _ (List.mem_map_of_mem hl')).le
  rw [← level0Lanes_eq_levelLanes words₁ haux hγ, ← level0Lanes_eq_levelLanes words₂ haux hγ]
  refine answerOf_level0Commit_congr (logDomain_lt_of_zkLevels hs hmem)
    (dimension_lt_of_zkLevels hs hmem).le (hK words₁ r₁) (hK words₂ r₂) hq fun p hp ↦ ?_
  obtain ⟨q, hqi, rfl⟩ := List.getElem_of_mem hp
  exact map_laneValue_eq level (by simpa using (hL words₁ r₁).1)
    (by simpa using (hL words₂ r₂).1) fun u hu ↦ congrFun (congrFun hrows ⟨q, hqi⟩) ⟨u, hu⟩

end Open

/-! ## The challenges of a tape -/

/-- **The challenges of a tape satisfy `ChallengesOk`** if the pad weights of each code switch are
not all zero. -/
theorem challengesOk_tailAt (τ : ℕ → E) : ∀ (level : Level) (more : List Level) (p : ℕ),
    (∀ l ∈ level :: more, 1 ≤ l.logDomain ∧ l.logDomain ≤ 128) →
    (∀ ch ∈ (tailAt τ (level :: more) p).1, ∃ β ∈ ch.betas, β ≠ 0) →
    ChallengesOk (level :: more) (tailAt τ (level :: more) p).1 (tailAt τ (level :: more) p).2
  | level, [], _, hd, _ => ⟨length_tapeValues τ _ _,
      queriesOk_positionsAt τ level (hd level List.mem_cons_self).1
        (hd level List.mem_cons_self).2 _⟩
  | level, next :: more, _, hd, hb => ⟨length_tapeValues τ _ _, length_tapeValues τ _ _,
      length_tapeValues τ _ _, hb _ List.mem_cons_self,
      queriesOk_positionsAt τ level (hd level List.mem_cons_self).1
        (hd level List.mem_cons_self).2 _,
      challengesOk_tailAt τ next more _ (fun l hl ↦ hd l (List.mem_cons_of_mem _ hl))
        fun ch hch ↦ hb ch (List.mem_cons_of_mem _ hch)⟩


/-! ## The honest opening on every tape -/

section Meets

variable (τ : ℕ → E)

/-- **The seeds and the masks of a level fit its lanes**: a seed of `t + 1` cells for each of the
`2^k` lanes, and `k + 1` masks of `p` cells. -/
def LanesFit {α : Type} (level : Level) (r : LaneRandomness α) : Prop :=
  (∀ u < 2 ^ level.fold, (r.seeds.getD u []).length = level.seedLen) ∧
    ∀ j ≤ level.fold, (r.sigma.getD j []).length = level.maskLen

/-- **The coins of the code switches fit the levels**: the pad of each level, the seeds and the
masks of the next level, and the mask lane `g` of the last level, none before. -/
def CoinsFit : List Level → List SwitchRandomness → Prop
  | level :: next :: more, r :: coins => r.pad.length = level.padLen ∧
      LanesFit next r.nextRandomness ∧ (more = [] → r.baseCaseMask.length = next.laneLen) ∧
      (more ≠ [] → r.baseCaseMask = []) ∧ CoinsFit (next :: more) coins
  | [_], _ => True
  | _, _ => False

/-- The seeds and the masks of the uniform coins of a level fit its lanes. -/
theorem lanesFit_lists {α : Type} {level : Level} {k p : ℕ} (hk : k = level.fold)
    (hp : p = level.maskLen) (σ : Fin (k + 1) → Fin p → α)
    (seeds : Fin (2 ^ level.fold) → Fin level.seedLen → α) :
    LanesFit level ⟨seedLists seeds, maskLists σ⟩ :=
  ⟨fun u hu ↦ by simp [seedLists, List.getD_eq_getElem?_getD, hu],
    fun j hj ↦ by
      rw [List.getD_eq_getElem _ _ (by simp only [maskLists, List.length_ofFn]; omega)]
      simp only [maskLists, List.getElem_ofFn, List.length_ofFn, hp]⟩

/-- **The coins `levelsCoins` of the code switches fit the levels** if the challenges have the
lengths of the levels: the pad of each level has `|β|` cells. -/
theorem coinsFit_levelsCoins : ∀ (level next : Level) (more : List Level)
    (ch : SwitchChallenges) (cs : List SwitchChallenges) (c : LastChallenges)
    (θ : Fin ch.betas.length → E) (t : TailCoins (next :: more) cs c),
    (∀ l ∈ next :: more, l.maskLen = 2) → ChallengesOk (level :: next :: more) (ch :: cs) c →
    CoinsFit (level :: next :: more) (levelsCoins (next :: more) cs c (List.ofFn θ) t)
  | _, next, [], _, [], _, _, r, hmask, hc =>
    ⟨by rw [List.length_ofFn, hc.2.2.1],
      lanesFit_lists hc.2.2.2.2.2.1 (hmask next List.mem_cons_self).symm r.1 r.2.1,
      fun _ ↦ List.length_ofFn, fun h ↦ absurd rfl h, trivial⟩
  | _, next, m :: more, _, ch :: cs, c, _, (r, t), hmask, hc =>
    ⟨by rw [List.length_ofFn, hc.2.2.1],
      lanesFit_lists hc.2.2.2.2.2.1 (hmask next List.mem_cons_self).symm r.1 r.2.1,
      fun h ↦ absurd h (List.cons_ne_nil _ _), fun _ ↦ rfl,
      coinsFit_levelsCoins next m more ch cs c r.2.2 t
        (fun l hl ↦ hmask l (List.mem_cons_of_mem _ hl)) hc.2.2.2.2.2⟩
  | _, _, [], _, _ :: _, _, _, _, _, hc | _, _, _ :: _, _, [], _, _, _, _, hc =>
    hc.2.2.2.2.2.elim

/-- **The lanes of the next level** are `2^k` lanes of `dim` cells if its coins fit. -/
theorem levelLanes_lengths_of_lanesFit {next : Level} (message : List E) {r : LaneRandomness E}
    (hr : LanesFit next r) :
    (Model.Prover.levelLanes next message.toArray r).length = 2 ^ next.fold ∧
      ∀ lane ∈ Model.Prover.levelLanes next message.toArray r, lane.length = next.laneLen := by
  refine ⟨by simp [Model.Prover.levelLanes], fun lane hlane ↦ ?_⟩
  simp only [Model.Prover.levelLanes, List.mem_map, List.mem_range] at hlane
  obtain ⟨u, hu, rfl⟩ := hlane
  simp only [List.length_append, List.length_map, List.length_range, hr.1 u hu,
    length_laneMask u hr.2, Level.laneLen, Level.seedMaskAuxLen, Level.seedMaskLen]
  omega

/-- **The honest levels are alike with themselves on every tape**, with the pad weights of the
tape, if the lanes, the weights and the coins fit the levels: their run meets the program. -/
theorem runsAlike_whirLevels : ∀ (level : Level) (more : List Level)
    (index : ℕ) (claimOf : E → Model.Claim) (h : List Ev) (cs : Commits)
    (coins : List SwitchRandomness) (lanes : List (List E)) (g : List E)
    (weightsOf : E → List (List E)),
    (∀ l ∈ more, l.maskLen = 2) → index < cs.length → CoinsFit (level :: more) coins →
    (more = [] → g.length = level.laneLen) → lanes.length = 2 ^ level.fold →
    (∀ lane ∈ lanes, lane.length = level.laneLen) →
    (∀ ε, (roundWeights level weightsOf ε).length = 2 ^ level.fold) →
    (∀ ε, ∀ lane ∈ roundWeights level weightsOf ε, lane.length = level.laneLen) →
    RunsAlike τ (Model.Prover.whirLevels (level :: more) coins lanes g weightsOf)
      (Model.Prover.whirLevels (level :: more) coins lanes g weightsOf)
      (Model.whirLevels index (level :: more) claimOf) cs cs h
      ((tailAt τ (level :: more) (sampleCount h)).1.map (·.betas))
  | last, [], index, claimOf, h, cs, coins, lanes, g, weightsOf, _, _, _, hg, hcount, hlanes,
      hWc, hW => by
    have hc : lanes.length = 2 ^ (tapeValues τ (sampleCount h + 1) last.fold).length := by
      rw [length_tapeValues]
      exact hcount
    have hF : (List.zipWith (fun s f ↦ s + τ (sampleCount h + 1 + last.fold) * f) g
        (cellMajor (foldAll (tapeValues τ (sampleCount h + 1) last.fold) lanes)).toList).length =
        last.laneLen := by
      rw [List.length_zipWith, toList_cellMajor (length_foldAll _ hc),
        length_getD_of_forall (foldAll_length _ hlanes) (by rw [length_foldAll _ hc]; exact
          Nat.one_pos), hg rfl, Nat.min_self]
    exact run_last τ last index claimOf h cs cs weightsOf coins coins hlanes hlanes
      hcount hcount (hW _) (hWc _) rfl rfl rfl rfl hF rfl
  | level, next :: more, index, claimOf, h, cs, r :: coins, lanes, g, weightsOf, hmask, hi,
      hcoins, _, hcount, hlanes, hWc, hW => by
    obtain ⟨-, hr, hg, -, hcoins'⟩ := hcoins
    have hmask' := hmask next List.mem_cons_self
    obtain ⟨hcount', hlanes'⟩ := levelLanes_lengths_of_lanesFit
      ((cellMajor (foldAll (switchAt τ level (sampleCount h)).1.γ lanes)).toList ++ r.pad) hr
    simp only [tailAt, List.map_cons]
    refine run_codeSwitch τ level next more index claimOf h cs cs weightsOf r r coins
      coins g g _ hlanes hlanes hcount hcount (hW _) (hWc _) rfl rfl rfl hi hi rfl
      fun claim h' hh' ↦ ?_
    rw [← hh']
    refine runsAlike_whirLevels next more (index + 1) (fun _ ↦ claim) h' _ coins _
      r.baseCaseMask _ (fun l hl ↦ hmask l (List.mem_cons_of_mem _ hl))
      (by simp only [List.length_append, List.length_singleton]; omega) hcoins' hg hcount'
      hlanes' (fun ε ↦ ?_) (fun ε ↦ ?_)
    · rw [roundWeights_laneWeights next (Or.inl hmask')]
      simp [levelWeights, packLanes, scaleLanes, length_cutLanes, maskWeights]
    · rw [roundWeights_laneWeights next (Or.inl hmask')]
      exact length_mem_levelWeights (.inl hmask')
        (length_mem_scaleLanes ε (length_mem_cutLanes next _))
  | _, _ :: _, _, _, _, _, [], _, _, _, _, _, hcoins, _, _, _, _, _ => hcoins.elim

/-- **The honest opening meets the program on every tape** (`Meets`), with no condition on the
pad weights, if its coins fit the levels. -/
theorem meets_open {shape : Shape} (hvalid : shape.Valid) {first : Level}
    {rest : List Level} (hl : Model.zkLevels shape.n shape.logInvRate = first :: rest)
    (claims : List (List E × E)) (words : Vector K (2 ^ shape.n)) (r : LaneRandomness K)
    (coins : List SwitchRandomness) (hr : LanesFit first r)
    (hcoins : CoinsFit (first :: rest) coins) :
    Meets (onTape τ)
      (Model.Prover.proveWhir (first :: rest)
        (Model.Prover.levelLanes first words.toArray r) claims coins)
      (Model.whirLevels 0 (first :: rest) (Model.inputClaim first claims))
      [level0Commit shape first (Model.Prover.levelLanes first words.toArray r)] [] := by
  have hs := hvalid
  obtain ⟨-, hmask, hmasks⟩ := zkLevels_masks hl
  obtain ⟨-, haux⟩ := zkLevels_head hs hl
  have hweight0 := roundWeights_inputClaim first hmask haux claims
  simp only [Model.Prover.proveWhir]
  refine (runsAlike_whirLevels τ first rest 0 (Model.inputClaim first claims) []
    [level0Commit shape first (Model.Prover.levelLanes first words.toArray r)] coins
    ((Model.Prover.levelLanes first words.toArray r).map (·.map ofK)) []
    (fun ε ↦ (Model.inputClaim first claims ε).weights) hmasks Nat.one_pos hcoins (fun h ↦ ?_)
    (by simp [Model.Prover.levelLanes]) (fun lane hlane ↦ ?_) (fun ε ↦ ?_) (fun ε ↦ ?_)).2.2
  · obtain ⟨_, _, _, hl'⟩ := exists_zkLevels_cons hs
    rw [hl, h] at hl'
    exact absurd (List.cons.inj hl').2 (List.cons_ne_nil _ _).symm
  · simp only [Model.Prover.levelLanes, List.map_map, List.mem_map, List.mem_range,
      Function.comp_def] at hlane
    obtain ⟨u, hu, rfl⟩ := hlane
    simp only [List.length_map, List.length_append, List.length_range, hr.1 _ hu,
      length_laneMask u hr.2, Level.laneLen, Level.seedMaskAuxLen, Level.seedMaskLen,
      haux]
    omega
  · rw [hweight0]
    simp [levelWeights, packLanes, scaleLanes, firstWeights, maskWeights]
  · rw [hweight0]
    exact length_mem_levelWeights (.inr hmask)
      (length_mem_scaleLanes _ (by simp [firstWeights, haux]))

end Meets

end

end LeanPcs.Zk
