/-
  LeanPcs.Zk.Machine.Causal

  The opening against challenges that are functions of the history before them.
-/

module

public import LeanPcs.Zk.Hvzk.Open
public import LeanVM.Protocol.Whir.Complete.Script
import VCVio.OracleComp.EvalDist.Sum

/-!
# The opening against a public machine

In the compiled opening each challenge is a function of the bytes before it. With the coins of the
public machine fixed, it is a function `chal h` of the events `h` of the run so far. A simulator
must send each message before the challenges after it. The simulator is the honest opening of
other words with the same claims, so it is a prover's program in the order of the wire.

* `causalRun`: the run of a prover's program against a verifier's program, each challenge `chal h`.
  Its history holds the sent scalars, the challenges and the opened rows.
* `Meets`, `meets_bind_ret`: the prover's program meets each move of the verifier's program along
  the run.
* `Causal`, `causal_causalRun`: a run reads `chal` only at the prefixes of its own history.
* `PrefixCausal`, `prefix_causalRun_iff`, `prefixCausal_causalRun`: a prefix of the history of a
  run reads `chal` only at its own prefixes.
* `onTape`, `tapeAlong`: the challenges of a fixed tape, and the tape along a history.
* `cutAt`, `stopAt`, `stopAt_eq_of_agree`: the history up to the first prefix that a stop rule
  holds on, the output stopped there, and its fiber on two machines that agree along the cut.
-/

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.Complete LeanVM.Prover LeanPcs LeanPcs.Prover OracleComp
open scoped ENNReal

@[expose] public section

/-! ## The run against a public machine -/

section Causal

variable (chal : List Ev → E)

/-- **The run of the prover's program `S` against the verifier's program `P` on the public machine
`chal`**, from the commitments `cs` and the history `h`: the history with the events `Ev.read x`,
`Ev.sample c` and `Ev.query rows` in order, the challenge after the history `h'` being `chal h'`,
and the result of `P`. A move of one that the other does not meet, a `fail` of `P` and an opening
that the commitments do not answer end the run with no result. -/
def causalRun {α β : Type} :
    Script α → PcsProgram β → Commits → List Ev → List Ev × Option β
  | .ret _, .ret b, _, h => (h, some b)
  | .send x k, .read k', cs, h => causalRun k (k' x) cs (h ++ [Ev.read x])
  | .sample k, .sample k', cs, h =>
    causalRun (k (chal h)) (k' (chal h)) cs (h ++ [Ev.sample (chal h)])
  | .grind k, .grind _ k', cs, h => causalRun k k' cs h
  | .commit W k, .commit ht w _ k', cs, h => causalRun k k' (cs ++ [(ht, w, W)]) h
  | .query k, .query i ps _ k', cs, h => match answerOf cs i ps with
    | some rows => causalRun (k rows) (k' rows) cs (h ++ [Ev.query rows])
    | none => (h, none)
  | _, _, _, h => (h, none)

/-- The run extends its history. -/
theorem prefix_causalRun {α β : Type} :
    ∀ (S : Script α) (P : PcsProgram β) (cs : Commits) (h : List Ev),
    h <+: (causalRun chal S P cs h).1
  | .ret _, P, _, _ => by cases P <;> simp [causalRun]
  | .send x k, P, cs, h => by
    cases P <;> simp only [causalRun, List.prefix_refl]
    exact (List.prefix_append _ _).trans (prefix_causalRun k _ cs _)
  | .sample k, P, cs, h => by
    cases P <;> simp only [causalRun, List.prefix_refl]
    exact (List.prefix_append _ _).trans (prefix_causalRun _ _ cs _)
  | .grind k, P, cs, h => by
    cases P <;> simp only [causalRun, List.prefix_refl]
    exact prefix_causalRun k _ cs h
  | .commit _ k, P, cs, h => by
    cases P <;> simp only [causalRun, List.prefix_refl]
    exact prefix_causalRun k _ _ h
  | .query k, P, cs, h => by
    cases P <;> simp only [causalRun, List.prefix_refl]
    split
    · exact (List.prefix_append _ _).trans (prefix_causalRun _ _ cs _)
    · exact List.prefix_refl h

/-- **The prover's program `S` meets the verifier's program `P`** on the machine `chal`. Along the
run each move of `P` meets a move of `S` of the same kind, until `P` returns or fails or opens rows
that the commitments do not answer. -/
def Meets {α β : Type} : Script α → PcsProgram β → Commits → List Ev → Prop
  | _, .ret _, _, _ | _, .fail, _, _ => True
  | .send x k, .read k', cs, h => Meets k (k' x) cs (h ++ [Ev.read x])
  | .sample k, .sample k', cs, h =>
    Meets (k (chal h)) (k' (chal h)) cs (h ++ [Ev.sample (chal h)])
  | .grind k, .grind _ k', cs, h => Meets k k' cs h
  | .commit W k, .commit ht w _ k', cs, h => Meets k k' (cs ++ [(ht, w, W)]) h
  | .query k, .query i ps _ k', cs, h => ∀ rows, answerOf cs i ps = some rows →
    Meets (k rows) (k' rows) cs (h ++ [Ev.query rows])
  | _, _, _, _ => False

/-- A program that returns `f` of its value is met where the program is met. -/
theorem meets_bind_ret {α β γ : Type} (f : β → γ) :
    ∀ (S : Script α) (P : PcsProgram β) (cs : Commits) (h : List Ev),
    Meets chal S (P.bind fun b ↦ .ret (f b)) cs h ↔ Meets chal S P cs h
  | .ret _, P, _, _ => by cases P <;> exact Iff.rfl
  | .send x k, P, cs, h => by
    cases P <;> simp only [PcsProgram.bind, Meets]
    exact meets_bind_ret f k _ cs _
  | .sample k, P, cs, h => by
    cases P <;> simp only [PcsProgram.bind, Meets]
    exact meets_bind_ret f _ _ cs _
  | .grind k, P, cs, h => by
    cases P <;> simp only [PcsProgram.bind, Meets]
    exact meets_bind_ret f k _ cs h
  | .commit _ k, P, cs, h => by
    cases P <;> simp only [PcsProgram.bind, Meets]
    exact meets_bind_ret f k _ _ h
  | .query k, P, cs, h => by
    cases P <;> simp only [PcsProgram.bind, Meets]
    exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ meets_bind_ret f _ _ cs _

end Causal

/-- **A causal run**: a run on public machines that reads the machine only at the prefixes `g` of
its history that a challenge follows. Two machines that agree there give the same run. -/
def Causal {O : Type} (run : (List Ev → E) → List Ev × O) : Prop :=
  ∀ chal chal' : List Ev → E, (∀ g c, g ++ [Ev.sample c] <+: (run chal).1 → chal g = chal' g) →
    run chal = run chal'

/-- **The run of a prover's program is causal.** -/
theorem causal_causalRun {α β : Type} :
    ∀ (S : Script α) (P : PcsProgram β) (cs : Commits) (h : List Ev),
    Causal fun chal ↦ causalRun chal S P cs h
  | .ret _, P, _, _, _, _, _ => by cases P <;> rfl
  | .send x k, P, cs, h, chal, chal', hc => by
    cases P <;> simp only [causalRun]
    exact causal_causalRun k _ cs _ chal chal' hc
  | .sample k, P, cs, h, chal, chal', hc => by
    cases P with
    | sample k' =>
      have e : chal h = chal' h := hc h (chal h) (prefix_causalRun chal _ _ cs _)
      simp only [causalRun]
      rw [← e]
      exact causal_causalRun _ _ cs _ chal chal' hc
    | _ => rfl
  | .grind k, P, cs, h, chal, chal', hc => by
    cases P <;> simp only [causalRun]
    exact causal_causalRun k _ cs h chal chal' hc
  | .commit _ k, P, cs, h, chal, chal', hc => by
    cases P <;> simp only [causalRun]
    exact causal_causalRun k _ _ h chal chal' hc
  | .query k, P, cs, h, chal, chal', hc => by
    cases P with
    | query i ps _ k' =>
      simp only [causalRun] at hc ⊢
      split
      · next lanes hlanes =>
        simp only [hlanes] at hc
        exact causal_causalRun _ _ cs _ chal chal' hc
      · rfl
    | _ => rfl

/-- **The fiber of a prefix**: two machines that agree at the prefixes of `P` that a challenge
follows give runs of which `P` is a prefix together. -/
theorem prefix_causalRun_iff {α β : Type} (chal chal' : List Ev → E) (P : List Ev)
    (hc : ∀ g c, g ++ [Ev.sample c] <+: P → chal g = chal' g) :
    ∀ (S : Script α) (Prog : PcsProgram β) (cs : Commits) (h : List Ev),
    P <+: (causalRun chal S Prog cs h).1 ↔ P <+: (causalRun chal' S Prog cs h).1
  | .ret _, Prog, _, _ => by cases Prog <;> rfl
  | .send x k, Prog, cs, h => by
    cases Prog <;> simp only [causalRun]
    exact prefix_causalRun_iff chal chal' P hc k _ cs _
  | .sample k, Prog, cs, h => by
    cases Prog with
    | sample k' =>
      simp only [causalRun]
      by_cases e : chal h = chal' h
      · rw [e]
        exact prefix_causalRun_iff chal chal' P hc _ _ cs _
      · have key : ∀ c, ¬ h ++ [Ev.sample c] <+: P → ∀ R, h ++ [Ev.sample c] <+: R →
            (P <+: R ↔ P <+: h) := fun c hn R hR ↦ ⟨fun hP ↦ ?_,
              fun hP ↦ hP.trans ((List.prefix_append _ _).trans hR)⟩
        · rw [key (chal h) (fun hp ↦ e (hc h _ hp)) _ (prefix_causalRun chal _ _ cs _),
            key (chal' h) (fun hp ↦ e (hc h _ hp)) _ (prefix_causalRun chal' _ _ cs _)]
        · rcases List.prefix_or_prefix_of_prefix hP hR with h1 | h1
          · rcases List.prefix_concat_iff.1 h1 with h2 | h2
            · exact absurd (h2 ▸ List.prefix_refl _) hn
            · exact h2
          · exact absurd h1 hn
    | _ => rfl
  | .grind k, Prog, cs, h => by
    cases Prog <;> simp only [causalRun]
    exact prefix_causalRun_iff chal chal' P hc k _ cs h
  | .commit _ k, Prog, cs, h => by
    cases Prog <;> simp only [causalRun]
    exact prefix_causalRun_iff chal chal' P hc k _ _ h
  | .query k, Prog, cs, h => by
    cases Prog with
    | query i ps _ k' =>
      simp only [causalRun]
      split
      · exact prefix_causalRun_iff chal chal' P hc _ _ cs _
      · rfl
    | _ => rfl

/-- **A prefix-causal run**: two machines that agree at the prefixes of `g` that a challenge follows
give runs of which `g` is a prefix together. -/
def PrefixCausal {O : Type} (run : (List Ev → E) → List Ev × O) : Prop :=
  ∀ chal chal' : List Ev → E, ∀ g, (∀ g' c, g' ++ [Ev.sample c] <+: g → chal g' = chal' g') →
    g <+: (run chal).1 → g <+: (run chal').1

/-- **The run of a prover's program is prefix-causal.** -/
theorem prefixCausal_causalRun {α β : Type} (S : Script α) (P : PcsProgram β)
    (cs : Commits) (h : List Ev) : PrefixCausal fun chal ↦ causalRun chal S P cs h :=
  fun chal chal' g hc ↦ (prefix_causalRun_iff chal chal' g hc S P cs h).1

/-! ## Fixed tapes -/

/-- The number of challenges in a history. -/
def sampleCount : List Ev → ℕ
  | [] => 0
  | Ev.sample _ :: h => sampleCount h + 1
  | _ :: h => sampleCount h

/-- The history `H` before its challenge number `q`, or all of `H` if it has fewer challenges. -/
def beforeSample : List Ev → ℕ → List Ev
  | [], _ => []
  | Ev.sample _ :: _, 0 => []
  | Ev.sample c :: H, q + 1 => Ev.sample c :: beforeSample H q
  | e :: H, q => e :: beforeSample H q

/-- The challenges before challenge `q` of a history. -/
theorem sampleCount_beforeSample : ∀ (H : List Ev) (q : ℕ),
    sampleCount (beforeSample H q) = min q (sampleCount H)
  | [], q => by simp [beforeSample, sampleCount]
  | e :: H, q => by
    cases e with
    | sample c =>
      rcases q with _ | q
      · simp [beforeSample, sampleCount]
      · simp [beforeSample, sampleCount, sampleCount_beforeSample H q]
    | _ => simp [beforeSample, sampleCount, sampleCount_beforeSample H q]

/-- The history `H` before its challenge number `sampleCount g` is `g`, for each prefix
`g ++ [Ev.sample c]` of `H`. -/
theorem beforeSample_sampleCount : ∀ (g H : List Ev) (c : E), g ++ [Ev.sample c] <+: H →
    beforeSample H (sampleCount g) = g
  | [], H, c, hg => by
    obtain ⟨t, rfl⟩ := hg
    rfl
  | e :: g, H, c, hg => by
    obtain ⟨t, rfl⟩ := hg
    have ih := beforeSample_sampleCount g (g ++ [Ev.sample c] ++ t) c (List.prefix_append _ _)
    cases e <;> simp_all [beforeSample, sampleCount]

/-- **The machine of a fixed tape** `τ`: the challenge number `q` is `τ q`. -/
def onTape (τ : ℕ → E) (h : List Ev) : E := τ (sampleCount h)

/-- **The tape along the history `H`** of the machine `chal`: challenge number `q` is `chal` at the
history before challenge number `q` of `H`. -/
def tapeAlong (chal : List Ev → E) (H : List Ev) (q : ℕ) : E := chal (beforeSample H q)

/-! ## The stopped run -/

/-- **The cut of a history** at the stop rule `bad`: its shortest prefix on which `bad` holds, or
all of it. -/
def cutAt (bad : List Ev → Prop) [DecidablePred bad] : List Ev → List Ev
  | [] => []
  | e :: H => if bad [] then [] else e :: cutAt (fun g ↦ bad (e :: g)) H

/-- The cut of a history is a prefix of it. -/
theorem cutAt_prefix (bad : List Ev → Prop) [DecidablePred bad] :
    ∀ H : List Ev, cutAt bad H <+: H
  | [] => List.prefix_refl _
  | e :: H => by
    unfold cutAt
    split_ifs
    · exact List.nil_prefix
    · exact List.cons_prefix_cons.2 ⟨rfl, cutAt_prefix _ H⟩

/-- A cut that stops before the end of `H` is the cut of every history that extends it. -/
private theorem cutAt_eq_of_prefix (bad : List Ev → Prop) [DecidablePred bad] :
    ∀ {H H' : List Ev}, cutAt bad H ≠ H → cutAt bad H <+: H' → cutAt bad H' = cutAt bad H
  | [], _, hne, _ => absurd rfl hne
  | e :: H, H', hne, hpre => by
    by_cases hb : bad []
    · cases H' <;> simp [cutAt, hb]
    · simp only [cutAt, hb, ↓reduceIte, ne_eq, List.cons.injEq, true_and] at hne hpre ⊢
      obtain ⟨t', rfl⟩ := hpre
      simp only [List.cons_append, cutAt, hb, ↓reduceIte]
      rw [cutAt_eq_of_prefix _ hne (List.prefix_append _ t')]

open Classical in
/-- **The output of a run stopped at `bad`**: the cut of its history, and its result if the cut is
all of the history, else none. -/
noncomputable def stopAt (bad : List Ev → Prop) [DecidablePred bad] {X : Type}
    (o : List Ev × Option X) : List Ev × Option X :=
  (cutAt bad o.1, if cutAt bad o.1 = o.1 then o.2 else none)

/-- **The fiber of a stopped output**: on two machines that agree along the cut history of a
stopped output, a causal and prefix-causal run gives it on both or on neither. -/
theorem stopAt_eq_of_agree {X : Type} {run : (List Ev → E) → List Ev × Option X}
    (hrun : Causal run) (hpre : PrefixCausal run) (bad : List Ev → Prop) [DecidablePred bad]
    {chal chal' : List Ev → E} {s : List Ev × Option X}
    (hc : ∀ g c, g ++ [Ev.sample c] <+: s.1 → chal g = chal' g)
    (e : stopAt bad (run chal) = s) : stopAt bad (run chal') = s := by
  have hg : cutAt bad (run chal).1 = s.1 := congrArg Prod.fst e
  have hH : s.1 <+: (run chal).1 := hg ▸ cutAt_prefix bad _
  have hH' : s.1 <+: (run chal').1 := hpre chal chal' s.1 hc hH
  by_cases hs : s.1 = (run chal).1 ∨ s.1 = (run chal').1
  · have hsame : run chal = run chal' := by
      rcases hs with hs | hs
      · exact hrun chal chal' fun g c hgc ↦ hc g c (by rw [hs]; exact hgc)
      · exact (hrun chal' chal fun g c hgc ↦ (hc g c (by rw [hs]; exact hgc)).symm).symm
    rw [← hsame]
    exact e
  · obtain ⟨hs₁, hs₂⟩ := not_or.1 hs
    have hcut : cutAt bad (run chal').1 = s.1 :=
      (cutAt_eq_of_prefix bad (hg ▸ hs₁) (hg ▸ hH')).trans hg
    simp only [stopAt, hg, hs₁, ↓reduceIte] at e
    simpa only [stopAt, hcut, hs₂, ↓reduceIte] using e

end

end LeanPcs.Zk
