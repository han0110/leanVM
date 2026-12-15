/-
  LeanPcs.Sound.EndToEnd.Preloaded

  The decoder of leanVM's random-oracle theorem for runs that start from a preloaded root. It
  follows `Proofs/lean_vm/LeanVM/Protocol/Compile/Rom/` (`Potential.lean`, `Step.lean`,
  `Final.lean`, `History.lean`, `Bridge.lean`, `Sound.lean`) and
  `Proofs/lean_vm/LeanVM/Protocol/Compile/Cost.lean`, with the same names. A run of `x` starts at
  the history `σ.history H x` from the roots `[σ.pre x]`, in place of the root history of a
  statement. This history is the root history and the commitment of the preloaded root, with its
  word under the hash answers `H`. So a start history is `StartOk` in place of `RootOk`, and
  `final_ineq` bounds `termSum` in place of `pot`.
-/

module

public import LeanVM.Protocol.Compile.Rom.Final
public import LeanVM.Protocol.Compile.Rom.Step
public import LeanVM.Protocol.Compile.Rom.Bridge
public import LeanVM.Protocol.Compile.Cost
import LeanVM.Protocol.KeccakHash

/-!
# The run from a preloaded root

leanVM's random-oracle theorem reads the log as moves of the verifier program from each seed, at
the root history of its statement, with no commitment (`RootOk`). The leanPCS verifier starts with
the root of level `0` among its commitments, not absorbed. Its sponge starts at the seed, which
hashes the claim's bytes, and the bytes hold the root. Here the run of `x` starts past the
commitment at its root history, from the root `σ.pre x` (`PreSeeds`). The decoder records the
seed at the history `σ.history (lookH ℓ) x`, the commitment with the word extracted from the
entries `ℓ` before the seed's permutation entry.

* **The binding.** A hash step of the seeding carries the root, so without failure its word from
  those entries is its word from the whole log (`history_take_eq`). In leanVM's run the absorption
  of a commitment gives this binding.
* **The final inequality** (`final_ineq`) is leanVM's, from the start history and the roots
  `[σ.pre x]`.
-/

namespace LeanPcs.Sound

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol (Digest256)
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/-! ## Seedings with a preloaded root -/

/-- **A family of seedings whose runs start from a preloaded root.** The run of `x` starts at a
commitment of the program at `root x`, past it, with its root `pre x` (root, height, leaf width
and row width) given and not absorbed. A hash step of the seeding carries the root, at an offset
among `offs`. -/
structure PreSeeds (X : Type) extends Seeds X where
  /-- The preloaded root of a statement. -/
  pre : X → Digest256 × ℕ × ℕ × ℕ
  /-- A hash step of the seeding carries the preloaded root. -/
  preRef : ∀ x (ds : List Digest256), ds.length = (seed x).hs.length → ∃ i f, i < ds.length ∧
    (seed x).hs[i]? = some f ∧ ∃ o ∈ offs, chunkAt o (f (ds.take i)) = digestBytes (pre x).1

variable {X : Type}

/-- **The history at which the run of `x` starts** under the hash answers `H` is its root, then
the commitment of the preloaded root with the word extracted for it. -/
noncomputable def PreSeeds.history (σ : PreSeeds X) (H : Bytes → Option Digest256) (x : X) :
    List Ev :=
  σ.root x ++ [Ev.commit (σ.pre x).2.1 (σ.pre x).2.2.1
    (extract H (σ.pre x).1 (σ.pre x).2.1 (σ.pre x).2.2.1)]

/-- A history at which a run can start is reachable, a boundary without proof of work, and at a
node of the program (`RootOk` without its condition on commitments). -/
def StartOk (P : VerifierProgram Bool) (h : List Ev) : Prop :=
  P.Reachable h ∧ Boundary h ∧ grindBits h = 0 ∧ (P.after h).isSome

theorem after_nodeAt {P : VerifierProgram Bool} {h : List Ev} (hr : StartOk P h) :
    P.after h = some (nodeAt P h) := by
  obtain ⟨-, -, -, hs⟩ := hr
  rcases ha : P.after h with _ | p
  · rw [ha] at hs; cases hs
  · simp [nodeAt, ha]

/-- **A run can start at the history of `x`** if its root is a root of the program, at the
commitment of the preloaded root. The program then continues with `k`. -/
theorem startOk_history {σ : PreSeeds X} {P : VerifierProgram Bool} {x : X}
    (hroot : RootOk P (σ.root x)) {k : VerifierProgram Bool}
    (hk : P.after (σ.root x) = some (.commit (σ.pre x).2.1 (σ.pre x).2.2.1 (σ.pre x).2.2.2 k))
    (H : Bytes → Option Digest256) :
    StartOk P (σ.history H x) ∧ P.after (σ.history H x) = some k :=
  ⟨⟨.commit _ hroot.1 hk (wellShaped_extract _ _ _ _), boundary_append_commit _ _ _ _,
    grindBits_append_commit _ _ _ _, by simp [PreSeeds.history, after_commit_step hk]⟩,
    after_commit_step hk _⟩

/-! ## The seeded verifier from roots -/

/-- The verifier of the random-oracle theorem seeds the sponge by `σ`, then runs `P` on the proof
from the roots `roots`. -/
def verify {m : Type → Type} [Monad m] (H : Bytes → m Digest256)
    (F : KeccakState → m KeccakState) (σ : Seed) (roots : List (Digest256 × ℕ × ℕ × ℕ))
    (P : VerifierProgram Bool) (π : Proof) : m Bool := do
  let seed ← σ.run H F
  match ← runWithHash H F P ⟨⟨seed, [], none⟩, π, roots, {}⟩ with
  | some (true, s) => pure s.proof.isEmpty
  | _ => pure false

/-- The extracted history of the seeded verifier's run of the node `p` on `π` from the history
`h₀` and the roots `roots`, under the answers `H` and `F`; `[]` if the run stops before a
verdict. -/
noncomputable def extractedFrom (H : Bytes → Option Digest256)
    (F : KeccakState → Option KeccakState) (σ : Seed) (roots : List (Digest256 × ℕ × ℕ × ℕ))
    (p : VerifierProgram Bool) (h₀ : List Ev) (π : Proof) : List Ev :=
  match σ.run H F with
  | some seed => match xrun H F p ⟨⟨seed, [], none⟩, π, roots, {}⟩ h₀ with
    | some (_, _, hist) => hist
    | none => []
  | none => []

/-- An accepting seeded run has an extracted history from any history, at the seed. -/
theorem xrun_of_verify_from {H : Bytes → Option Digest256}
    {F : KeccakState → Option KeccakState} {σ : Seed} {roots : List (Digest256 × ℕ × ℕ × ℕ)}
    {p : VerifierProgram Bool} {π : Proof} (h₀ : List Ev)
    (hv : verify H F σ roots p π = some true) :
    ∃ seed s, σ.run H F = some seed ∧
      xrun H F p ⟨⟨seed, [], none⟩, π, roots, {}⟩ h₀ =
        some (true, s, extractedFrom H F σ roots p h₀ π) := by
  simp only [verify, bind, Option.bind_eq_some_iff] at hv
  obtain ⟨seed, hseed, r, hr, hv⟩ := hv
  rcases r with _ | ⟨_ | _, s⟩
  · simp [pure] at hv
  · simp [pure] at hv
  · obtain ⟨hist, hh⟩ := xrun_of_run H F p _ h₀ hr
    refine ⟨seed, s, hseed, ?_⟩
    simp only [extractedFrom, hseed, hh]

/-! ## The decoder -/

section Step

variable (σ : PreSeeds X) (P : VerifierProgram Bool)


open Classical in
/-- The seed of a statement: a state at its start history, if a run can start there. -/
noncomputable def rootStep (h : List Ev) : Shape × (KeccakState → Option Info) :=
  if StartOk P h then (.st h (nodeAt P h) none, fun _ ↦ some (h, .node (nodeAt P h)))
  else (.none, fun _ ↦ none)

/-- Reading a permutation entry with input `t` after the entries `ℓ`, decoded as `δ`: the
record, and the decoding of the output as a function of the output. -/
noncomputable def stepF (ℓ : Log) (δ : Dec) (t : KeccakState) :
    Shape × (KeccakState → Option Info) :=
  match rootAt σ.toSeeds ℓ t with
  | some x => rootStep P (σ.history (lookH ℓ) x)
  | none => match δ.info (capOf t) with
    | some (h, pos) =>
      decodeAt (consume (extract (lookH ℓ)) h pos (parsePending t)) (parsePending t)
    | none => (.none, fun _ ↦ none)


/-- The decoder after an entry, read after the entries `ℓ`. -/
noncomputable def decStep (ℓ : Log) (δ : Dec) : Entry → Dec
  | .inl _ => δ
  | .inr (t, u) =>
    { info := setInfo δ.info (capOf u) ((stepF σ P ℓ δ t).2 u)
      kinds := δ.kinds ++ [((stepF σ P ℓ δ t).1, u)] }

/-- The decoder with the log read so far. -/
noncomputable def decodeAux (ℓ : Log) : Log × Dec :=
  ℓ.foldl (fun acc e ↦ (acc.1 ++ [e], decStep σ P acc.1 acc.2 e)) ([], Dec.init)

/-- **The decoding of a log**: the fold of `decStep` over its entries. -/
noncomputable def decode (ℓ : Log) : Dec := (decodeAux σ P ℓ).2

theorem decodeAux_append (ℓ : Log) (e : Entry) :
    decodeAux σ P (ℓ ++ [e]) =
      ((decodeAux σ P ℓ).1 ++ [e], decStep σ P (decodeAux σ P ℓ).1 (decodeAux σ P ℓ).2 e) := by
  simp [decodeAux, List.foldl_append]

theorem decodeAux_fst (ℓ : Log) : (decodeAux σ P ℓ).1 = ℓ := by
  induction ℓ using List.reverseRecOn with
  | nil => rfl
  | append_singleton ℓ e ih => rw [decodeAux_append, ih]

@[simp] theorem decode_nil : decode σ P [] = Dec.init := rfl

/-- Decoding one more entry. -/
theorem decode_append (ℓ : Log) (e : Entry) :
    decode σ P (ℓ ++ [e]) = decStep σ P ℓ (decode σ P ℓ) e := by
  rw [decode, decodeAux_append, decodeAux_fst]
  rfl

theorem decode_append_inl (ℓ : Log) (p : Bytes × Digest256) :
    decode σ P (ℓ ++ [.inl p]) = decode σ P ℓ := by
  rw [decode_append]; rfl

theorem kinds_decode_append_inr (ℓ : Log) (t u : KeccakState) :
    (decode σ P (ℓ ++ [.inr (t, u)])).kinds =
      (decode σ P ℓ).kinds ++ [((stepF σ P ℓ (decode σ P ℓ) t).1, u)] := by
  rw [decode_append]; rfl

theorem info_decode_append_inr (ℓ : Log) (t u : KeccakState) :
    (decode σ P (ℓ ++ [.inr (t, u)])).info =
      setInfo (decode σ P ℓ).info (capOf u) ((stepF σ P ℓ (decode σ P ℓ) t).2 u) := by
  rw [decode_append]; rfl


end Step

/-! ## Invariants -/

section Invariants

variable {σ : PreSeeds X} {P : VerifierProgram Bool}


/-- A permutation step from a decoder whose decoded states satisfy the invariant keeps it. -/
theorem stepF_ok_of (ℓ : Log) (δ : Dec) (t : KeccakState)
    (hδ : ∀ c i, δ.info c = some i → InfoOk P i) :
    ShapeOk P (stepF σ P ℓ δ t).1 ∧ ∀ u i, (stepF σ P ℓ δ t).2 u = some i → InfoOk P i := by
  unfold stepF
  split
  · rename_i x _
    unfold rootStep
    split
    · rename_i hr
      exact ⟨⟨hr.1, hr.2.1, after_nodeAt hr, by simpa using hr.2.2.1⟩,
        fun _ i hi ↦ by cases hi; exact ⟨hr.1, after_nodeAt hr⟩⟩
    · exact ⟨trivial, fun _ _ hi ↦ by simp at hi⟩
  · split
    · rename_i h pos hinfo
      exact decodeAt_ok (consume_ok (fun r ht w ↦ wellShaped_extract _ r ht w) _ h pos
        (hδ _ _ hinfo))
    · exact ⟨trivial, fun _ _ hi ↦ by simp at hi⟩

/-- **The decoder's invariants**: every decoded state and every record is at a reachable history
at which the program is at the recorded position. -/
theorem decode_ok (ℓ : Log) :
    (∀ c i, (decode σ P ℓ).info c = some i → InfoOk P i) ∧
      ∀ k ∈ (decode σ P ℓ).kinds, ShapeOk P k.1 := by
  induction ℓ using List.reverseRecOn with
  | nil => exact ⟨fun _ _ h ↦ by simp [Dec.init] at h, fun _ h ↦ by simp [Dec.init] at h⟩
  | append_singleton ℓ e ih =>
    rcases e with p | ⟨t, u⟩
    · rw [decode_append_inl]; exact ih
    have hstep := stepF_ok_of (σ := σ) (P := P) ℓ (decode σ P ℓ) t ih.1
    refine ⟨?_, ?_⟩
    · rw [info_decode_append_inr]
      exact setInfo_ok ih.1 (hstep.2 u)
    · rw [kinds_decode_append_inr]
      intro k hk
      rcases List.mem_append.mp hk with hk | hk
      · exact ih.2 k hk
      · rw [List.mem_singleton] at hk
        subst hk
        exact hstep.1

/-- The record of the next permutation entry satisfies the invariant. -/
theorem stepF_shapeOk (ℓ : Log) (t : KeccakState) : ShapeOk P (stepF σ P ℓ (decode σ P ℓ) t).1 :=
  (stepF_ok_of ℓ (decode σ P ℓ) t (decode_ok ℓ).1).1

end Invariants

/-! ## Terms -/

section Terms

variable (D : List Ev → Prop) (σ : PreSeeds X) (P : VerifierProgram Bool)

/-- The sum of the terms of the records of a log. -/
noncomputable def termSum (ℓ : Log) : ℝ≥0∞ := ((decode σ P ℓ).kinds.map (term D ℓ)).sum

theorem termSum_append_inl (ℓ : Log) (e : Bytes × Digest256) :
    termSum D σ P (ℓ ++ [.inl e]) = termSum D σ P ℓ := by
  simp only [termSum, decode_append_inl]
  congr 1
  exact List.map_congr_left fun κ _ ↦ term_append_inl D ℓ e κ

end Terms

/-! ## The new record -/

section NewRecord

/- The enumerations of `Digest256` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

variable {σ : PreSeeds X} {P : VerifierProgram Bool}


/-- **The new record averages to at most `εmax`.** -/
theorem term_step_new {G : List Ev → Prop} (C : CertG P G) {εmax : ℝ≥0∞}
    (hε : ∀ h, 2⁻¹ ^ min (grindBits h) 64 * C.ε h ≤ εmax) (ℓ : Log) (t : KeccakState) :
    (∑ u, ind (Fresh (ℓ ++ [.inr (t, u)]) u) *
        term C.D (ℓ ++ [.inr (t, u)]) ((stepF σ P ℓ (decode σ P ℓ) t).1, u)) /
          Fintype.card KeccakState ≤ εmax := by
  have hok := stepF_shapeOk (σ := σ) (P := P) ℓ t
  generalize (stepF σ P ℓ (decode σ P ℓ) t).1 = s at hok ⊢
  cases s with
  | none =>
    simp only [term, mul_zero, Finset.sum_const_zero, ENNReal.zero_div]
    exact bot_le
  | st h p pw =>
    obtain ⟨hr, hb, ha, hg⟩ := hok
    have hcert := ind_mul_esc_le C hε hr hb ha
    rw [hg] at hcert
    rcases pw with _ | ⟨b, n⟩
    · -- after the seed: the group's squeezes are later permutations
      simp only [Option.map_none, Option.getD_none, Nat.zero_min, pow_zero, one_mul] at hcert
      refine le_trans (avg_le_of_le fun u ↦ ?_) hcert
      simp only [term, powF, stGv, one_mul]
      by_cases hf : Fresh (ℓ ++ [.inr (t, u)]) u
      · rw [ind_of hf, one_mul, gv_fresh C.D hf]
      · rw [ind_of_not hf, zero_mul]; exact bot_le
    · -- after a nonce: the permutation draws the proof of work and the first challenge
      simp only [Option.map_some, Option.getD_some] at hcert
      have h1 : (∑ u, ind (Fresh (ℓ ++ [.inr (t, u)]) u) *
          term C.D (ℓ ++ [.inr (t, u)]) (Shape.st h p (some (b, n)), u)) /
            Fintype.card KeccakState ≤
          ind (C.D h) * ((∑ u, ind (powOk b (Keccak.lane u 3) = true) *
            escAt C.D (challengeOf u) h p) / Fintype.card KeccakState) := by
        rw [← mul_div_assoc, Finset.mul_sum]
        refine ENNReal.div_le_div_right (Finset.sum_le_sum fun u _ ↦ ?_) _
        simp only [term, powF, stGv]
        by_cases hf : Fresh (ℓ ++ [.inr (t, u)]) u
        · rw [ind_of hf, one_mul, gv1_fresh C.D hf]
        · rw [ind_of_not hf, zero_mul]; exact bot_le
      have h2 := sum_powOk_mul_challengeOf_div_le b fun c ↦ escAt C.D c h p
      rw [avg_escAt] at h2
      exact h1.trans ((mul_le_mul_right h2 _).trans hcert)
  | sq h p =>
    obtain ⟨hr, hb, ha, hg⟩ := hok
    have hcert := ind_mul_esc_le C hε hr hb ha
    rw [hg, min_eq_left (Nat.zero_le _), pow_zero, one_mul] at hcert
    have heq : (∑ u, ind (Fresh (ℓ ++ [.inr (t, u)]) u) *
        term C.D (ℓ ++ [.inr (t, u)]) (Shape.sq h p, u)) / Fintype.card KeccakState =
          ind (C.D h) * ((∑ u, ind (Fresh (ℓ ++ [.inr (t, u)]) u) *
            gv1 C.D (ℓ ++ [.inr (t, u)]) u h p) / Fintype.card KeccakState) := by
      simp only [term]
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ by ring
    rw [heq]
    exact (mul_le_mul_right (gv1_new C.D h p) _).trans hcert


end NewRecord

/-! ## Stability of the decoding without failure -/

section Known

variable {σ : PreSeeds X} {P : VerifierProgram Bool}


theorem decode_take_succ (σ : PreSeeds X) (P : VerifierProgram Bool) (ℓ : Log) {j : ℕ} (hj : j <
    ℓ.length) :
    decode σ P (ℓ.take (j + 1)) = decStep σ P (ℓ.take j) (decode σ P (ℓ.take j)) ℓ[j] := by
  rw [← List.take_append_getElem hj]
  exact decode_append σ P _ ℓ[j]

/-- The records of a log extend the records of every prefix. -/
theorem kinds_prefix (σ : PreSeeds X) (P : VerifierProgram Bool) (l r : Log) :
    (decode σ P l).kinds <+: (decode σ P (l ++ r)).kinds := by
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton r e ih =>
    rw [← List.append_assoc]
    rcases e with p | ⟨t, u⟩
    · rw [decode_append_inl]; exact ih
    · rw [kinds_decode_append_inr]
      exact ih.trans (List.prefix_append _ _)

theorem kinds_mem_of_take (σ : PreSeeds X) (P : VerifierProgram Bool) (ℓ : Log) (j : ℕ)
    {κ : Shape × KeccakState} (h : κ ∈ (decode σ P (ℓ.take j)).kinds) :
    κ ∈ (decode σ P ℓ).kinds := by
  have := kinds_prefix σ P (ℓ.take j) (ℓ.drop j)
  rw [List.take_append_drop] at this
  exact this.subset h

/-- The capacity `c` is the capacity of the output of the permutation entry `m` of `ℓ`, and every
prefix of `ℓ` past that entry decodes it as `inf`. -/
def Known (σ : PreSeeds X) (P : VerifierProgram Bool) (ℓ : Log) (c : Fin 9 → UInt64) (inf : Info) :
    Prop :=
  ∃ (m : ℕ) (hm : m < ℓ.length) (s u : KeccakState), ℓ[m] = .inr (s, u) ∧ capOf u = c ∧
    HalfOk s inf ∧ ∀ j, m < j → j ≤ ℓ.length → (decode σ P (ℓ.take j)).info c = some inf

/-- **Decodings are stable without failure.** -/
theorem known_of_set {ℓ : Log} (hf : ¬ Fail σ.toSeeds ℓ) {m : ℕ} (hm : m < ℓ.length)
    {s u : KeccakState}
    (hem : ℓ[m] = .inr (s, u)) {inf : Info} (hh : HalfOk s inf)
    (h : (decode σ P (ℓ.take (m + 1))).info (capOf u) = some inf) :
    Known σ P ℓ (capOf u) inf := by
  refine ⟨m, hm, s, u, hem, rfl, hh, fun j hj hjl ↦ ?_⟩
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j hmj ih =>
    have hjl' : j < ℓ.length := by omega
    rw [decode_take_succ σ P ℓ hjl']
    rcases hej : ℓ[j] with p | ⟨t', u'⟩
    · exact ih (by omega)
    · show setInfo _ (capOf u') _ (capOf u) = some inf
      rw [setInfo_of_ne _ (fCap_ne hf hm hjl' (by omega) hem hej), ih (by omega)]

/-! ### The waiting scalars of a permutation input -/


/-- Every decoding in the middle of a commitment comes from an input whose last slot is the
root's first half. -/
theorem halfOk_stepF (ℓ : Log) (δ : Dec) (t u : KeccakState) {inf : Info}
    (h : (stepF σ P ℓ δ t).2 u = some inf) : HalfOk t inf := by
  intro ht w r k x₀ hinf
  obtain ⟨hh, hpos⟩ := inf
  simp only at hinf
  subst hinf
  unfold stepF at h
  split at h
  · unfold rootStep at h
    split at h <;> simp at h
  · split at h
    · rename_i h0 pos0 _
      generalize hc : consume (extract (lookH ℓ)) h0 pos0 (parsePending t) = c at h
      rcases c with ⟨h1, ⟨p1⟩ | ⟨ht1, w1, r1, k1, x1⟩⟩ | ⟨h1, b, k1, n⟩ | _
      · simp only [decodeAt] at h
        split at h
        · simp at h
        · simp only [forced] at h; split at h <;> simp at h
        · simp only [forced] at h; split at h <;> simp at h
        · simp only [forced] at h; split at h <;> simp at h
        · simp at h
      · simp only [decodeAt] at h
        split at h
        · rename_i hlen
          simp only [Option.some.injEq, Prod.mk.injEq, Pos.half.injEq] at h
          obtain ⟨-, -, -, -, -, rfl⟩ := h
          rcases consume_done_half _ _ _ hc with h0 | hl
          · rw [h0] at hlen; simp at hlen
          · have h3 : 3 < (parsePending t).length := by omega
            obtain ⟨he, htg⟩ := slot_of_parsePending h3
            have hlast : (parsePending t)[3] = (x1, 1) := by
              rw [List.getLast?_eq_getElem?, hlen] at hl
              have hl' : (parsePending t)[3]? = some (x1, 1) := by simpa using hl
              exact Option.some.inj ((List.getElem?_eq_getElem h3).symm.trans hl')
            rw [hlast] at he htg
            refine ⟨he, ?_⟩
            apply UInt64.toNat_inj.mp
            simpa using htg
        · simp at h
      · simp only [decodeAt] at h
        split at h <;> simp at h
      · simp [decodeAt] at h
    · simp at h

/-- **A permutation from a known state is read at its entry.** If the state's capacity `c` is
known at `(h₀, pos₀)` and the log answers the permutation input of the valid waiting scalars
`ps`, the entry is read by consuming `ps` from `(h₀, pos₀)`, with the words of the whole log:
its record is among the log's records, and the output's decoding is known. -/
theorem duplex_read {ℓ : Log} (hf : ¬ Fail σ.toSeeds ℓ) {c : Fin 9 → UInt64} {h₀ : List Ev}
    {pos₀ : Pos}
    (hk : Known σ P ℓ c (h₀, pos₀)) {ps : List (E × ℕ)} (hv : ValidPending ps) {v : KeccakState}
    (hl : lookF ℓ (duplexOf c ps) = some v) :
    ((decodeAt (consume (extract (lookH ℓ)) h₀ pos₀ ps) ps).1, v) ∈ (decode σ P ℓ).kinds ∧
      ∀ inf, (decodeAt (consume (extract (lookH ℓ)) h₀ pos₀ ps) ps).2 v = some inf →
        Known σ P ℓ (capOf v) inf := by
  obtain ⟨m, hm, s, u, hem, hcu, hhalf, hall⟩ := hk
  obtain ⟨j, hj, hej, hn⟩ := (lookF_eq_some_iff ℓ _ v).mp hl
  have hmj : m < j := lt_of_cap hf hm hj hem hej (by rw [capOf_duplexOf, hcu])
  have hinfo : (decode σ P (ℓ.take j)).info c = some (h₀, pos₀) := hall j hmj hj.le
  have hfj := not_fail_take hf j
  -- not a seed: a seed's input has the zero capacity
  have hroot : rootAt σ.toSeeds (ℓ.take j) (duplexOf c ps) = none := by
    unfold rootAt
    split
    · rename_i hex
      exfalso
      obtain ⟨x, ds, -, hfin⟩ := hex
      have h0 := σ.cap0 x ds
      rw [hfin, capOf_duplexOf] at h0
      exact fCap_ne_zero hf hm hem (hcu.trans h0)
    · rfl
  have hcap0 : capOf (duplexOf c ps) ≠ 0 := by
    rw [capOf_duplexOf, ← hcu]
    exact fCap_ne_zero hf hm hem
  -- the words the entry's commitments read are the whole log's
  have hW : ∀ r ∈ rootsList (prePos pos₀ ++ ps), ∀ ht w,
      extract (lookH (ℓ.take j)) r ht w = extract (lookH ℓ) r ht w := by
    intro r hr ht w
    refine extract_take_eq hf (fun i hi x hei ↦ lt_of_rootOf hf hi hj hei hej hcap0 ?_) ht w
    refine rootOf_of_mem_rootsList hv (fun ht' w' r' k' x₀ hpos ↦ ?_) hr
    refine ⟨s, predIn_take hf hm hmj hem (by rw [capOf_duplexOf, hcu]), ?_⟩
    exact hhalf ht' w' r' k' x₀ (by rw [hpos])
  have hstep : stepF σ P (ℓ.take j) (decode σ P (ℓ.take j)) (duplexOf c ps) =
      decodeAt (consume (extract (lookH ℓ)) h₀ pos₀ ps) ps := by
    unfold stepF
    rw [hroot, capOf_duplexOf, hinfo, parsePending_duplexOf c hv]
    simp only
    rw [consume_congr ps h₀ pos₀ hW]
  have hdec := decode_take_succ σ P ℓ hj
  rw [hej] at hdec
  refine ⟨?_, fun inf hi ↦ ?_⟩
  · refine kinds_mem_of_take σ P ℓ (j + 1) ?_
    rw [hdec]
    show _ ∈ (decode σ P (ℓ.take j)).kinds ++
      [((stepF σ P (ℓ.take j) (decode σ P (ℓ.take j)) (duplexOf c ps)).1, v)]
    rw [hstep]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  · have hi' : (stepF σ P (ℓ.take j) (decode σ P (ℓ.take j)) (duplexOf c ps)).2 v = some inf := by
      rw [hstep]; exact hi
    refine known_of_set hf hj hej (halfOk_stepF _ _ _ _ hi') ?_
    rw [hdec]
    show setInfo _ (capOf v) ((stepF σ P _ _ (duplexOf c ps)).2 v) (capOf v) = some inf
    rw [hi', setInfo_self]

/-! ### The seed -/

/-- **The seeding binds the preloaded root.** Without failure, the start history from the entries
before the seed's permutation entry is the start history from the whole log: a hash step of the
seeding carries the root, before that entry (`seed_order`), so every entry its word reads comes
before too (`lt_of_chunk`). -/
theorem history_take_eq {ℓ : Log} (hf : ¬ Fail σ.toSeeds ℓ) {x : X} {ds : List Digest256}
    (hans : Answered (lookH ℓ) (σ.seed x) ds) {j : ℕ} (hj : j < ℓ.length) {v : KeccakState}
    (hej : ℓ[j] = .inr ((σ.seed x).fin ds, v)) :
    σ.history (lookH (ℓ.take j)) x = σ.history (lookH ℓ) x := by
  obtain ⟨i, f, hi, hfi, o, ho, hr⟩ := σ.preRef x ds hans.1
  obtain ⟨f', hf', hH⟩ := (seed_order hf hans hj hej).2 i hi
  rw [hfi, Option.some.injEq] at hf'
  subst hf'
  obtain ⟨k, hk, hek, -⟩ := (lookH_eq_some_iff _ _ _).mp hH
  have hkj : k < j := by simp only [List.length_take] at hk; omega
  have hek' : ℓ[k] = .inl (f (ds.take i), ds[i]) := by simpa using hek
  rw [PreSeeds.history, PreSeeds.history, extract_take_eq hf (fun i' hi' y hy ↦
    (lt_of_chunk hf hi' (by omega) hy hek' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ho))
      hr).trans hkj)]


/-- **The seed is decoded.** If the seeding of `x` computes `s₀` through the log's answers and
a run can start at its history `h`, the record `st h` of `s₀` is among the log's records and
`s₀`'s decoding is known. -/
theorem seed_known {ℓ : Log} (hf : ¬ Fail σ.toSeeds ℓ) {x : X} {s₀ : KeccakState}
    (hs : (σ.seed x).run (lookH ℓ) (lookF ℓ) = some s₀) (hr : StartOk P (σ.history (lookH ℓ) x)) :
    (Shape.st (σ.history (lookH ℓ) x) (nodeAt P (σ.history (lookH ℓ) x)) none, s₀) ∈
        (decode σ P ℓ).kinds ∧
      Known σ P ℓ (capOf s₀)
        (σ.history (lookH ℓ) x, .node (nodeAt P (σ.history (lookH ℓ) x))) := by
  obtain ⟨ds, hans, hF⟩ := seedRun_option hs
  obtain ⟨j, hj, hej, -⟩ := (lookF_eq_some_iff ℓ _ s₀).mp hF
  have hat := history_take_eq hf hans hj hej
  have hans' := seed_order hf hans hj hej
  have hfj := not_fail_take hf j
  have hroot : rootAt σ.toSeeds (ℓ.take j) ((σ.seed x).fin ds) = some x := by
    unfold rootAt
    have hex : ∃ x' ds', Answered (lookH (ℓ.take j)) (σ.seed x') ds' ∧
        (σ.seed x').fin ds' = (σ.seed x).fin ds := ⟨x, ds, hans', rfl⟩
    simp only [hex, ↓reduceDIte]
    obtain ⟨ds', hans'', hfin⟩ := hex.choose_spec
    rw [σ.inj _ (answersInj_lookH hfj) _ _ _ _ hans'' hans' hfin]
  have hstep : stepF σ P (ℓ.take j) (decode σ P (ℓ.take j)) ((σ.seed x).fin ds) =
      (.st (σ.history (lookH ℓ) x) (nodeAt P (σ.history (lookH ℓ) x)) none,
        fun _ ↦ some (σ.history (lookH ℓ) x, .node (nodeAt P (σ.history (lookH ℓ) x)))) := by
    unfold stepF
    rw [hroot]
    simp only [hat, rootStep, hr, ↓reduceIte]
  have hdec := decode_take_succ σ P ℓ hj
  rw [hej] at hdec
  refine ⟨?_, ?_⟩
  · refine kinds_mem_of_take σ P ℓ (j + 1) ?_
    rw [hdec]
    show _ ∈ (decode σ P (ℓ.take j)).kinds ++
      [((stepF σ P (ℓ.take j) (decode σ P (ℓ.take j)) ((σ.seed x).fin ds)).1, s₀)]
    rw [hstep]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  · refine known_of_set hf hj hej (fun _ _ _ _ _ h ↦ by cases h) ?_
    rw [hdec]
    show setInfo _ (capOf s₀) ((stepF σ P _ _ ((σ.seed x).fin ds)).2 s₀) (capOf s₀) = _
    rw [hstep, setInfo_self]

end Known

/-! ## The final inequality -/

section Run

/- The enumerations of `Digest256` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

variable {σ : PreSeeds X} {P : VerifierProgram Bool}



/-- **The sponge at a point of the run.** Its waiting scalars are as the verifier keeps them; its
state's capacity is known at `(h₀, pos₀)`; consuming the waiting scalars from there, with the
whole log's words, reaches `(h₁, p₁)`, from which openings reach the run's `(h, p)`. -/
def SpInv (σ : PreSeeds X) (P : VerifierProgram Bool) (ℓ : Log) (sp : Sponge) (h : List Ev) (p :
    VerifierProgram Bool) :
    Prop :=
  ValidPending sp.pending ∧ sp.ground = none ∧
    ∃ h₀ pos₀ h₁ p₁, Known σ P ℓ (capOf sp.state) (h₀, pos₀) ∧
    consume (extract (lookH ℓ)) h₀ pos₀ sp.pending = .done h₁ (.node p₁) ∧ QSteps h₁ p₁ h p

theorem SpInv.snoc {ℓ : Log} {sp : Sponge} {h : List Ev} {i : ℕ} {ps : List ℕ}
    {k : List (List K) → VerifierProgram Bool} {rows : List (List K)}
    (hs : SpInv σ P ℓ sp h (.query i ps k)) (ha : answer h i ps = some rows) :
    SpInv σ P ℓ sp (h ++ [Ev.query rows]) (k rows) := by
  obtain ⟨hv, hg, h₀, pos₀, h₁, p₁, hk, hc, hq⟩ := hs
  exact ⟨hv, hg, h₀, pos₀, h₁, p₁, hk, hc, hq.snoc ha⟩

/-- **An absorption under the invariant.** Absorbing one scalar, when the program absorbs next,
keeps the state known, a forced permutation being read by the decoder, and the waiting scalars
consume as before, then the new one. -/
theorem absorb_step {ℓ : Log} (hf : ¬ Fail σ.toSeeds ℓ) {sp : Sponge} {h₀ h₁ : List Ev}
    {pos₀ pos₁ : Pos}
    (hk : Known σ P ℓ (capOf sp.state) (h₀, pos₀)) (hv : ValidPending sp.pending)
    (hc : consume (extract (lookH ℓ)) h₀ pos₀ sp.pending = .done h₁ pos₁)
    (habs : ∀ p₁, pos₁ = .node p₁ → ∃ h' q, settle h₁ p₁ = some (h', q) ∧ Absorbs q)
    {x : E} {tag : ℕ} (htag : tag = 1 ∨ tag = 4) {sp' : Sponge}
    (ha : LeanVM.Protocol.Compile.absorb (m := Option) (lookF ℓ) sp x tag = some sp') :
    ValidPending sp'.pending ∧ sp'.pending ≠ [] ∧ sp'.ground = sp.ground ∧
      ∃ h₀' pos₀', Known σ P ℓ (capOf sp'.state) (h₀', pos₀') ∧
        consume (extract (lookH ℓ)) h₀' pos₀' sp'.pending =
          consume (extract (lookH ℓ)) h₁ pos₁ [(x, tag)] := by
  rw [absorb_option] at ha
  split at ha
  · rename_i h4
    obtain ⟨v, hl, rfl⟩ := ha
    refine ⟨⟨by simp, by simpa using htag⟩, by simp, rfl, ?_⟩
    rw [duplexInput_eq] at hl
    obtain ⟨-, hkn⟩ := duplex_read hf hk hv hl
    rw [hc] at hkn
    rcases pos₁ with p₁ | ⟨ht, w, r, k, x₀⟩
    · obtain ⟨h', q, hs, habq⟩ := habs p₁ rfl
      have hq : ∀ i ps k, q ≠ .query i ps k := by rintro i ps k rfl; exact habq
      have hcons : consume (extract (lookH ℓ)) h' (.node q) [(x, tag)] =
          consume (extract (lookH ℓ)) h₁ (.node p₁) [(x, tag)] := by
        simp only [consume, settle_self hq, hs]
      cases q with
      | read k =>
        refine ⟨h', .node (.read k), hkn _ ?_, hcons⟩
        simp [decodeAt, hs, forced, h4]
      | commit ht w r k =>
        refine ⟨h', .node (.commit ht w r k), hkn _ ?_, hcons⟩
        simp [decodeAt, hs, forced, h4]
      | grind b k =>
        refine ⟨h', .node (.grind b k), hkn _ ?_, hcons⟩
        simp [decodeAt, hs, forced, h4]
      | _ => exact absurd habq id
    · exact ⟨h₁, .half ht w r k x₀, hkn _ (by simp [decodeAt, h4]), rfl⟩
  · rename_i h4
    subst ha
    refine ⟨⟨by have := hv.1; simp; omega, ?_⟩, by simp, rfl, h₀, pos₀, hk, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact hv.2 e he
      · rw [List.mem_singleton] at he; subst he; exact htag
    · exact consume_append_done _ _ _ _ hc

/-- What the decoder knows of the state a grind's permutation left at `(h, p)`, its challenge
waiting: after the openings, at the squeeze that returns that challenge. -/
def GroundKnown (σ : PreSeeds X) (P : VerifierProgram Bool) (ℓ : Log) (u : KeccakState)
    (h : List Ev) (p : VerifierProgram Bool) : Prop :=
  ∀ h₁ k, settle h p = some (h₁, .sample k) →
    Known σ P ℓ (capOf u) (h₁ ++ [Ev.sample (challengeOf u)], .node (k (challengeOf u)))



section Follow

variable {G : List Ev → Prop} (C : CertG P G) {ℓ : Log}

/-- **Following a group with no scalar waiting.** From a state the decoder knows, the run's
squeezes and openings up to the next prover move or the verdict are those `gv` follows. -/
theorem follow (hf : ¬ Fail σ.toSeeds ℓ) :
    ∀ (p : VerifierProgram Bool) (s : VerifierProgramState) (h : List Ev) {s_f :
        VerifierProgramState} {hist : List Ev},
      RootsInv (lookH ℓ) s.roots h → P.Reachable h → P.after h = some p →
      s.sponge.pending = [] → SpInv σ P ℓ s.sponge h p →
      xrun (lookH ℓ) (lookF ℓ) p s h = some (true, s_f, hist) →
      ∃ (p_e : VerifierProgram Bool) (s_e : VerifierProgramState) (h_e : List Ev),
        gv C.D ℓ s.sponge.state h p = esc C.D h_e p_e ∧
        xrun (lookH ℓ) (lookF ℓ) p_e s_e h_e = some (true, s_f, hist) ∧
        RootsInv (lookH ℓ) s_e.roots h_e ∧ P.Reachable h_e ∧ P.after h_e = some p_e ∧
        SpInv σ P ℓ s_e.sponge h_e p_e ∧ Move p_e ∧ h <+: h_e ∧ NoBnd h h_e ∧
        s_e.proof.length ≤ s.proof.length
  | .ret true, s, h, _, _, hR, hr, ha, _, hsp, hx =>
    ⟨.ret true, s, h, rfl, hx, hR, hr, ha, hsp, trivial, List.prefix_refl _, noBnd_refl h, le_rfl⟩
  | .ret false, s, h, _, _, _, _, _, _, _, hx => by simp [xrun] at hx
  | .fail, s, h, _, _, _, _, _, _, _, hx => by simp [xrun] at hx
  | .read k, s, h, _, _, hR, hr, ha, _, hsp, hx =>
    ⟨.read k, s, h, rfl, hx, hR, hr, ha, hsp, trivial, List.prefix_refl _, noBnd_refl h, le_rfl⟩
  | .grind b k, s, h, _, _, hR, hr, ha, _, hsp, hx =>
    ⟨.grind b k, s, h, rfl, hx, hR, hr, ha, hsp, trivial, List.prefix_refl _, noBnd_refl h,
      le_rfl⟩
  | .commit ht w r k, s, h, _, _, hR, hr, ha, _, hsp, hx =>
    ⟨.commit ht w r k, s, h, rfl, hx, hR, hr, ha, hsp, trivial, List.prefix_refl _, noBnd_refl h,
      le_rfl⟩
  | .sample k, s, h, s_f, hist, hR, hr, ha, hpe, hsp, hx => by
    simp only [xrun, Option.bind_eq_some_iff] at hx
    obtain ⟨r, hr0, hx⟩ := hx
    obtain ⟨hv, hg0, h₀, pos₀, h₁, p₁, hk, hc, hq⟩ := hsp
    obtain ⟨u, hu, rfl⟩ := (squeeze_option _ hg0 _).mp hr0
    rw [duplexInput_eq, hpe] at hu
    rw [hpe] at hc
    simp only [consume, Cons.done.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    have hsq : settle h₀ p₁ = some (h, .sample k) := by
      rw [settle_eq_of_qsteps hq]; rfl
    obtain ⟨-, hkn⟩ := duplex_read hf hk (ps := []) ⟨by simp, by simp⟩ hu
    have hk' : Known σ P ℓ (capOf u)
        (h ++ [Ev.sample (challengeOf u)], .node (k (challengeOf u))) :=
      hkn _ (by simp [consume, decodeAt, hsq])
    have hr' := VerifierProgram.Reachable.sample (challengeOf u) hr ha
    have ha' := after_sample_step ha (challengeOf u)
    obtain ⟨p_e, s_e, h_e, hg, hx', hR', hre, hae, hse, hm, hp, hnb, hst⟩ :=
      follow hf (k (challengeOf u)) { s with sponge := ⟨u, [], none⟩ } _
        (rootsInv_append_sample hR _) hr' ha' rfl
        ⟨⟨by simp, by simp⟩, rfl, _, _, _, _, hk', rfl, .refl _ _⟩ hx
    refine ⟨p_e, s_e, h_e, ?_, hx', hR', hre, hae, hse, hm,
      (List.prefix_append _ _).trans hp, ?_, hst⟩
    · have hsqIn : sqIn s.sponge.state = duplexOf (capOf s.sponge.state) [] := rfl
      simp only [gv, hsqIn, hu]
      exact hg
    · exact noBnd_trans (noBnd_append_single (not_boundary_append_sample h _)) hnb hp
  | .query i ps k, s, h, s_f, hist, hR, hr, ha, hpe, hsp, hx => by
    simp only [xrun] at hx
    split at hx
    · next root ht w row hroot =>
      split at hx
      · next openings rest ho =>
        have hans := answer_of_openWithHash (answersInj_lookH hf) hR hroot ho
        have hr' := VerifierProgram.Reachable.query hr ha hans
        have ha' := after_query_step ha (openings.map (·.leaf))
        obtain ⟨p_e, s_e, h_e, hg, hx', hR', hre, hae, hse, hm, hp, hnb, hst⟩ :=
          follow hf (k (openings.map (·.leaf)))
            { s with proof := rest,
                     read := { s.read with openings := s.read.openings ++ [openings] } } _
            (rootsInv_append_query hR _)
            hr' ha' hpe (hsp.snoc hans) hx
        refine ⟨p_e, s_e, h_e, ?_, hx', hR', hre, hae, hse, hm,
          (List.prefix_append _ _).trans hp, ?_, hst.trans (length_le_of_openWithHash ho)⟩
        · simp only [gv, hans]
          exact hg
        · exact noBnd_trans (noBnd_append_single (not_boundary_append_query h _)) hnb hp
      · simp at hx
    · simp at hx

/-- **Walking a group's openings with scalars waiting.** From a boundary `(h, p)` at which the
waiting scalars, consumed, end, the run's openings lead either to the group's first squeeze, a
permutation of the waiting scalars decoded as the record `sq h p`, and the rest of the group, or
to a prover move or the verdict with no squeeze at all. -/
theorem walk (hf : ¬ Fail σ.toSeeds ℓ) {h : List Ev} {p : VerifierProgram Bool} {h₀ : List Ev} {pos₀
    : Pos} :
    ∀ (p' : VerifierProgram Bool) (s : VerifierProgramState) (h' : List Ev) {s_f :
        VerifierProgramState} {hist : List Ev},
      Known σ P ℓ (capOf s.sponge.state) (h₀, pos₀) → ValidPending s.sponge.pending →
      s.sponge.ground = none → s.sponge.pending ≠ [] →
      consume (extract (lookH ℓ)) h₀ pos₀ s.sponge.pending = .done h (.node p) →
      QSteps h p h' p' →
      RootsInv (lookH ℓ) s.roots h' → P.Reachable h' → P.after h' = some p' →
      xrun (lookH ℓ) (lookF ℓ) p' s h' = some (true, s_f, hist) →
      ∃ (p_e : VerifierProgram Bool) (s_e : VerifierProgramState) (h_e : List Ev),
        xrun (lookH ℓ) (lookF ℓ) p_e s_e h_e = some (true, s_f, hist) ∧
        RootsInv (lookH ℓ) s_e.roots h_e ∧ P.Reachable h_e ∧ P.after h_e = some p_e ∧
        (p_e ≠ .ret true → SpInv σ P ℓ s_e.sponge h_e p_e) ∧ Move p_e ∧ h' <+: h_e ∧
        NoBnd h' h_e ∧ s_e.proof.length ≤ s.proof.length ∧
        ((∃ κ ∈ (decode σ P ℓ).kinds, ind (C.D h) * esc C.D h_e p_e ≤ term C.D ℓ κ) ∨
          esc C.D h p = esc C.D h_e p_e)
  | .sample k, s, h', s_f, hist, hk, hv, hg0, hne, hc, hq, hR, hr, ha, hx => by
    simp only [xrun, Option.bind_eq_some_iff] at hx
    obtain ⟨r, hr0, hx⟩ := hx
    obtain ⟨u, hu, rfl⟩ := (squeeze_option _ hg0 _).mp hr0
    rw [duplexInput_eq] at hu
    obtain ⟨hkind, hkn⟩ := duplex_read hf hk hv hu
    rw [hc] at hkind hkn
    have hsq : settle h p = some (h', .sample k) := by
      rw [settle_eq_of_qsteps hq]; rfl
    have hdec : decodeAt (.done h (.node p)) s.sponge.pending =
        (.sq h p, fun u ↦ some (h' ++ [Ev.sample (challengeOf u)], .node (k (challengeOf u)))) := by
      simp [decodeAt, hsq, hne]
    rw [hdec] at hkind hkn
    have hk' := hkn _ rfl
    have hr' := VerifierProgram.Reachable.sample (challengeOf u) hr ha
    have ha' := after_sample_step ha (challengeOf u)
    obtain ⟨p_e, s_e, h_e, hg, hx', hR', hre, hae, hse, hm, hp, hnb, hst⟩ :=
      follow C hf (k (challengeOf u)) { s with sponge := ⟨u, [], none⟩ } _
        (rootsInv_append_sample hR _) hr' ha' rfl
        ⟨⟨by simp, by simp⟩, rfl, _, _, _, _, hk', rfl, .refl _ _⟩ hx
    refine ⟨p_e, s_e, h_e, hx', hR', hre, hae, fun _ ↦ hse, hm, (List.prefix_append _ _).trans hp,
      noBnd_trans (noBnd_append_single (not_boundary_append_sample h' _)) hnb hp, hst,
      Or.inl ⟨_, hkind, ?_⟩⟩
    simp only [term, gv1_eq_of_qsteps C.D ℓ u hq]
    rw [← hg]
  | .query i ps k, s, h', s_f, hist, hk, hv, hg0, hne, hc, hq, hR, hr, ha, hx => by
    simp only [xrun] at hx
    split at hx
    · next root ht w row hroot =>
      split at hx
      · next openings rest ho =>
        have hans := answer_of_openWithHash (answersInj_lookH hf) hR hroot ho
        have hr' := VerifierProgram.Reachable.query hr ha hans
        have ha' := after_query_step ha (openings.map (·.leaf))
        obtain ⟨p_e, s_e, h_e, hx', hR', hre, hae, hse, hm, hp, hnb, hst, hres⟩ :=
          walk hf (k (openings.map (·.leaf)))
            { s with proof := rest,
                     read := { s.read with openings := s.read.openings ++ [openings] } } _
            hk hv hg0 hne hc (hq.snoc hans)
            (rootsInv_append_query hR _) hr' ha' hx
        exact ⟨p_e, s_e, h_e, hx', hR', hre, hae, hse, hm, (List.prefix_append _ _).trans hp,
          noBnd_trans (noBnd_append_single (not_boundary_append_query h' _)) hnb hp,
          hst.trans (length_le_of_openWithHash ho), hres⟩
      · simp at hx
    · simp at hx
  | .ret true, s, h', _, _, hk, hv, hg0, _, hc, hq, hR, hr, ha, hx =>
    ⟨.ret true, s, h', hx, hR, hr, ha, fun _ ↦ ⟨hv, hg0, _, _, _, _, hk, hc, hq⟩, trivial,
      List.prefix_refl _, noBnd_refl _, le_rfl, Or.inr (esc_eq_of_qsteps C.D hq)⟩
  | .ret false, s, h', _, _, _, _, _, _, _, _, _, _, _, hx => by simp [xrun] at hx
  | .fail, s, h', _, _, _, _, _, _, _, _, _, _, _, hx => by simp [xrun] at hx
  | .read k', s, h', _, _, hk, hv, hg0, _, hc, hq, hR, hr, ha, hx =>
    ⟨.read k', s, h', hx, hR, hr, ha, fun _ ↦ ⟨hv, hg0, _, _, _, _, hk, hc, hq⟩, trivial,
      List.prefix_refl _, noBnd_refl _, le_rfl, Or.inr (esc_eq_of_qsteps C.D hq)⟩
  | .grind b k', s, h', _, _, hk, hv, hg0, _, hc, hq, hR, hr, ha, hx =>
    ⟨.grind b k', s, h', hx, hR, hr, ha, fun _ ↦ ⟨hv, hg0, _, _, _, _, hk, hc, hq⟩, trivial,
      List.prefix_refl _, noBnd_refl _, le_rfl, Or.inr (esc_eq_of_qsteps C.D hq)⟩
  | .commit ht w r k', s, h', _, _, hk, hv, hg0, _, hc, hq, hR, hr, ha, hx =>
    ⟨.commit ht w r k', s, h', hx, hR, hr, ha, fun _ ↦ ⟨hv, hg0, _, _, _, _, hk, hc, hq⟩, trivial,
      List.prefix_refl _, noBnd_refl _, le_rfl, Or.inr (esc_eq_of_qsteps C.D hq)⟩

/-- **Following a group whose first challenge a grind drew.** From the state a grind's
permutation left, its challenge waiting, the run's openings lead to the squeeze that returns that
challenge, and from there the group is followed as `gv` follows it; or to the verdict with no
squeeze. -/
theorem followGround (hf : ¬ Fail σ.toSeeds ℓ) {h : List Ev} {p : VerifierProgram Bool} :
    ∀ (p' : VerifierProgram Bool) (s : VerifierProgramState) (h' : List Ev) {s_f :
        VerifierProgramState} {hist : List Ev},
      s.sponge.pending = [] → s.sponge.ground = some (challengeOf s.sponge.state) →
      GroundKnown σ P ℓ s.sponge.state h p → QSteps h p h' p' →
      RootsInv (lookH ℓ) s.roots h' → P.Reachable h' → P.after h' = some p' →
      xrun (lookH ℓ) (lookF ℓ) p' s h' = some (true, s_f, hist) →
      ∃ (p_e : VerifierProgram Bool) (s_e : VerifierProgramState) (h_e : List Ev),
        gv1 C.D ℓ s.sponge.state h p = esc C.D h_e p_e ∧
        xrun (lookH ℓ) (lookF ℓ) p_e s_e h_e = some (true, s_f, hist) ∧
        RootsInv (lookH ℓ) s_e.roots h_e ∧ P.Reachable h_e ∧ P.after h_e = some p_e ∧
        (p_e ≠ .ret true → SpInv σ P ℓ s_e.sponge h_e p_e) ∧ Move p_e ∧ h' <+: h_e ∧
        NoBnd h' h_e ∧ s_e.proof.length ≤ s.proof.length
  | .sample k, s, h', s_f, hist, hpe, hg, hgk, hq, hR, hr, ha, hx => by
    simp only [xrun, squeeze_ground _ hg, Option.bind_some] at hx
    have hsq : settle h p = some (h', .sample k) := by
      rw [settle_eq_of_qsteps hq]; rfl
    have hk' := hgk _ _ hsq
    have hr' := VerifierProgram.Reachable.sample (challengeOf s.sponge.state) hr ha
    have ha' := after_sample_step ha (challengeOf s.sponge.state)
    obtain ⟨p_e, s_e, h_e, hgv, hx', hR', hre, hae, hse, hm, hp, hnb, hst⟩ :=
      follow C hf (k (challengeOf s.sponge.state))
        { s with sponge := { s.sponge with ground := none } } _
        (rootsInv_append_sample hR _) hr' ha' hpe
        ⟨⟨by simp [hpe], by simp [hpe]⟩, rfl, _, _, _, _, hk', by simp [hpe, consume],
          .refl _ _⟩ hx
    refine ⟨p_e, s_e, h_e, ?_, hx', hR', hre, hae, fun _ ↦ hse, hm,
      (List.prefix_append _ _).trans hp,
      noBnd_trans (noBnd_append_single (not_boundary_append_sample h' _)) hnb hp, hst⟩
    rw [gv1_eq_of_qsteps C.D ℓ _ hq]
    exact hgv
  | .query i ps k, s, h', s_f, hist, hpe, hg, hgk, hq, hR, hr, ha, hx => by
    simp only [xrun] at hx
    split at hx
    · next root ht w row hroot =>
      split at hx
      · next openings rest ho =>
        have hans := answer_of_openWithHash (answersInj_lookH hf) hR hroot ho
        have hr' := VerifierProgram.Reachable.query hr ha hans
        have ha' := after_query_step ha (openings.map (·.leaf))
        obtain ⟨p_e, s_e, h_e, hgv, hx', hR', hre, hae, hse, hm, hp, hnb, hst⟩ :=
          followGround hf (k (openings.map (·.leaf)))
            { s with proof := rest,
                     read := { s.read with openings := s.read.openings ++ [openings] } } _
            hpe hg hgk (hq.snoc hans)
            (rootsInv_append_query hR _) hr' ha' hx
        exact ⟨p_e, s_e, h_e, hgv, hx', hR', hre, hae, hse, hm,
          (List.prefix_append _ _).trans hp,
          noBnd_trans (noBnd_append_single (not_boundary_append_query h' _)) hnb hp,
          hst.trans (length_le_of_openWithHash ho)⟩
      · simp at hx
    · simp at hx
  | .ret true, s, h', _, _, _, _, _, hq, hR, hr, ha, hx =>
    ⟨.ret true, s, h', by rw [gv1_eq_of_qsteps' C.D ℓ _ hq]; rfl, hx, hR, hr, ha,
      fun hne ↦ absurd rfl hne, trivial, List.prefix_refl _, noBnd_refl _, le_rfl⟩
  | .ret false, s, h', _, _, _, _, _, _, _, _, _, hx => by simp [xrun] at hx
  | .fail, s, h', _, _, _, _, _, _, _, _, _, hx => by simp [xrun] at hx
  | .read k', s, h', _, _, _, hg, _, _, _, _, _, hx => by
    simp only [xrun, hg] at hx
    split at hx <;> simp_all
  | .grind b k', s, h', _, _, _, hg, _, _, _, _, _, hx => by
    simp only [xrun, hg] at hx
    split at hx <;> simp_all
  | .commit ht w r k', s, h', _, _, _, hg, _, _, _, _, _, hx => by
    simp only [xrun, hg] at hx
    split at hx <;> simp_all

/-- The group at a boundary is carried: after the seed, with no scalar waiting, by the state's
record; after a scalar or a commitment, with scalars waiting, at a history without proof of work,
by the record of the group's first squeeze. -/
def Carried {G : List Ev → Prop} (C : CertG P G) (ℓ : Log) (s : VerifierProgramState)
    (h : List Ev) (p : VerifierProgram Bool) : Prop :=
  (s.sponge.pending = [] ∧ ∃ κ ∈ (decode σ P ℓ).kinds,
    ind (C.D h) * gv C.D ℓ s.sponge.state h p ≤ term C.D ℓ κ) ∨
  (s.sponge.pending ≠ [] ∧ grindBits h = 0)

/-- **The run at a boundary.** Either no challenge waits, the sponge's state is known at a
history and position from which its waiting scalars lead to `(h, p)`, and the group is carried;
or a grind's permutation left the state, its challenge waiting, and the group is carried by the
grind's record. -/
def BInv {G : List Ev → Prop} (C : CertG P G) (ℓ : Log) (s : VerifierProgramState) (h : List Ev)
    (p : VerifierProgram Bool) : Prop :=
  (s.sponge.ground = none ∧ ValidPending s.sponge.pending ∧
    (∃ h₀ pos₀, Known σ P ℓ (capOf s.sponge.state) (h₀, pos₀) ∧
      consume (extract (lookH ℓ)) h₀ pos₀ s.sponge.pending = .done h (.node p)) ∧
    Carried (σ := σ) C ℓ s h p) ∨
  (s.sponge.pending = [] ∧ s.sponge.ground = some (challengeOf s.sponge.state) ∧
    GroundKnown σ P ℓ s.sponge.state h p ∧
    ∃ κ ∈ (decode σ P ℓ).kinds, ind (C.D h) * gv1 C.D ℓ s.sponge.state h p ≤ term C.D ℓ κ)

/-- **A group.** From a boundary whose group is carried, the run reaches the next prover move or
the verdict; either a record bounds `[D h]` times the escape probability there, or the group has
no squeeze and its escape probability is the one at its start. -/
theorem group (hf : ¬ Fail σ.toSeeds ℓ) {p : VerifierProgram Bool} {s : VerifierProgramState}
    {h : List Ev}
    {s_f : VerifierProgramState}
    {hist : List Ev} (hR : RootsInv (lookH ℓ) s.roots h) (hr : P.Reachable h)
    (ha : P.after h = some p) (hB : BInv (σ := σ) C ℓ s h p)
    (hx : xrun (lookH ℓ) (lookF ℓ) p s h = some (true, s_f, hist)) :
    ∃ (p_e : VerifierProgram Bool) (s_e : VerifierProgramState) (h_e : List Ev),
      xrun (lookH ℓ) (lookF ℓ) p_e s_e h_e = some (true, s_f, hist) ∧
      RootsInv (lookH ℓ) s_e.roots h_e ∧ P.Reachable h_e ∧ P.after h_e = some p_e ∧
      (p_e ≠ .ret true → SpInv σ P ℓ s_e.sponge h_e p_e) ∧ Move p_e ∧ h <+: h_e ∧
      NoBnd h h_e ∧ s_e.proof.length ≤ s.proof.length ∧
      ((∃ κ ∈ (decode σ P ℓ).kinds, ind (C.D h) * esc C.D h_e p_e ≤ term C.D ℓ κ) ∨
        (esc C.D h p = esc C.D h_e p_e ∧ grindBits h = 0)) := by
  rcases hB with ⟨hg0, hv, ⟨h₀, pos₀, hk, hc⟩, hcar⟩ | ⟨hpe, hg, hgk, κ, hκ, hterm⟩
  · rcases hcar with ⟨hpe, κ, hκ, hterm⟩ | ⟨hne, hg⟩
    · obtain ⟨p_e, s_e, h_e, hgv, hx', hR', hre, hae, hse, hm, hp, hnb, hst⟩ :=
        follow C hf p s h hR hr ha hpe ⟨hv, hg0, h₀, pos₀, h, p, hk, hc, .refl _ _⟩ hx
      exact ⟨p_e, s_e, h_e, hx', hR', hre, hae, fun _ ↦ hse, hm, hp, hnb, hst,
        Or.inl ⟨κ, hκ, by rw [← hgv]; exact hterm⟩⟩
    · obtain ⟨p_e, s_e, h_e, hx', hR', hre, hae, hse, hm, hp, hnb, hst, hres⟩ :=
        walk C hf p s h hk hv hg0 hne hc (.refl _ _) hR hr ha hx
      exact ⟨p_e, s_e, h_e, hx', hR', hre, hae, hse, hm, hp, hnb, hst,
        hres.imp id fun he ↦ ⟨he, hg⟩⟩
  · obtain ⟨p_e, s_e, h_e, hgv, hx', hR', hre, hae, hse, hm, hp, hnb, hst⟩ :=
      followGround C hf p s h hpe hg hgk (.refl _ _) hR hr ha hx
    exact ⟨p_e, s_e, h_e, hx', hR', hre, hae, hse, hm, hp, hnb, hst,
      Or.inl ⟨κ, hκ, by rw [← hgv]; exact hterm⟩⟩

end Follow

/-! ### Prover moves -/

section Move

variable {G : List Ev → Prop} (C : CertG P G) {ℓ : Log}

/-- **A prover move.** From the run at a prover move, with the sponge's invariant, the run
reaches the next boundary, where the run's invariant holds and the group is carried; doom is
kept. -/
theorem move (hf : ¬ Fail σ.toSeeds ℓ) (hfit : RowsFit P) {p : VerifierProgram Bool} (hm : Move p)
    (hp : ∀ a, p ≠ .ret a) {s : VerifierProgramState}
    {h : List Ev} {s_f : VerifierProgramState} {hist : List Ev} (hR : RootsInv (lookH ℓ) s.roots h)
    (hr : P.Reachable h) (ha : P.after h = some p) (hsp : SpInv σ P ℓ s.sponge h p)
    (hx : xrun (lookH ℓ) (lookF ℓ) p s h = some (true, s_f, hist)) :
    ∃ (s' : VerifierProgramState) (h' : List Ev) (p' : VerifierProgram Bool),
      s'.proof.length < s.proof.length ∧ RootsInv (lookH ℓ) s'.roots h' ∧ P.Reachable h' ∧
      Boundary h' ∧ P.after h' = some p' ∧ BInv (σ := σ) C ℓ s' h' p' ∧
      xrun (lookH ℓ) (lookF ℓ) p' s' h' = some (true, s_f, hist) ∧
      (C.D h → C.D h') ∧ h <+: h' ∧ h'.length = h.length + 1 := by
  obtain ⟨hv, hg0, h₀, pos₀, h₁, p₁, hk, hc, hq⟩ := hsp
  have hset : settle h₁ p₁ = some (h, p) := by
    rw [settle_eq_of_qsteps hq, settle_self (not_query_of_move hm)]
  cases p with
  | ret a => exact absurd rfl (hp a)
  | sample _ => exact absurd hm id
  | query _ _ _ => exact absurd hm id
  | fail => exact absurd hm id
  | read k =>
    rcases hs : takeScalar s.proof with _ | ⟨x, rest⟩
    · simp [xrun, hs] at hx
    · simp only [xrun, hs, hg0, Option.bind_eq_some_iff] at hx
      obtain ⟨sp', hab, hx⟩ := hx
      obtain ⟨hv', hne', hg', h₀', pos₀', hk', hc'⟩ := absorb_step hf hk hv hc
        (fun p₁' he ↦ by cases he; exact ⟨h, _, hset, trivial⟩) (Or.inl rfl) hab
      have hr' := VerifierProgram.Reachable.read x hr ha
      have ha' := after_read_step ha x
      refine ⟨{ s with sponge := sp', proof := rest,
                       read := { s.read with scalars := s.read.scalars ++ [x] } },
        h ++ [Ev.read x], k x, length_lt_of_takeScalar hs, rootsInv_append_read hR x, hr',
        boundary_append_read h x, ha', Or.inl ⟨hg'.trans hg0, hv', ⟨h₀', pos₀', hk', ?_⟩,
        Or.inr ⟨hne', grindBits_append_read h x⟩⟩, hx, fun hD ↦ C.read x hr ha hD,
        List.prefix_append _ _, by simp⟩
      rw [hc']
      simp [consume, hset]
  | grind b k =>
    rcases hs : takeScalar s.proof with _ | ⟨n, rest⟩
    · simp [xrun, hs] at hx
    · simp only [xrun, hs, hg0, Option.bind_eq_some_iff] at hx
      obtain ⟨r, hr0, hx⟩ := hx
      obtain ⟨sp1, hab, u, hu, rfl⟩ := (absorbNonce_option _ _ _ _).mp hr0
      obtain ⟨hv', -, -, h₀', pos₀', hk', hc'⟩ := absorb_step hf hk hv hc
        (fun p₁' he ↦ by cases he; exact ⟨h, _, hset, trivial⟩) (Or.inr rfl) hab
      have hgrd : consume (extract (lookH ℓ)) h₀' pos₀' sp1.pending = .grd h b k n := by
        rw [hc']
        simp [consume, hset]
      split at hx
      · rename_i hpow
        rw [duplexInput_eq] at hu
        obtain ⟨hkind, hkn⟩ := duplex_read hf hk' hv' hu
        rw [hgrd] at hkind hkn
        simp only [decodeAt] at hkind hkn
        have hgk : GroundKnown σ P ℓ u (h ++ [Ev.grind b]) k := by
          intro h₁' k' hs'
          exact hkn _ (by rw [hs'])
        have hr' := VerifierProgram.Reachable.grind hr ha
        have ha' := after_grind_step ha
        refine ⟨{ s with sponge := ⟨u, [], some (challengeOf u)⟩, proof := rest,
                         read := { s.read with scalars := s.read.scalars ++ [n] } },
          h ++ [Ev.grind b], k, length_lt_of_takeScalar hs, rootsInv_append_grind hR b, hr',
          boundary_append_grind h b, ha', Or.inr ⟨rfl, rfl, hgk, _, hkind, ?_⟩, hx,
          fun hD ↦ C.grind hr ha hD, List.prefix_append _ _, by simp⟩
        simp only [term, powF, stGv, ind_of hpow, one_mul, le_refl]
      · simp at hx
  | commit ht w row k =>
    rcases hs : takeDigest s.proof with _ | ⟨root, rest⟩
    · simp [xrun, hs] at hx
    · simp only [xrun, hs, hg0, Option.bind_eq_some_iff] at hx
      obtain ⟨sp0, h0, sp1, h1, hx⟩ := hx
      obtain ⟨hv0, -, hg0', h₀', pos₀', hk0, hc0⟩ := absorb_step hf hk hv hc
        (fun p₁' he ↦ by cases he; exact ⟨h, _, hset, trivial⟩) (Or.inl rfl) h0
      have hc0' : consume (extract (lookH ℓ)) h₀' pos₀' sp0.pending =
          .done h (.half ht w row k (digestHalves root).1) := by
        rw [hc0]
        simp [consume, hset]
      obtain ⟨hv1, hne1, hg1, h₀'', pos₀'', hk1, hc1⟩ := absorb_step hf hk0 hv0 hc0'
        (fun p₁' he ↦ by cases he) (Or.inl rfl) h1
      have hr' := VerifierProgram.Reachable.commit (extract (lookH ℓ) root ht w) hr ha
        (wellShaped_extract _ _ _ _)
      have ha' := after_commit_step ha (extract (lookH ℓ) root ht w)
      refine ⟨{ s with sponge := sp1, proof := rest, roots := s.roots ++ [(root, ht, w, row)],
                       read := { s.read with scalars := s.read.scalars ++
                         [(digestHalves root).1, (digestHalves root).2] } },
        _, k, length_lt_of_takeDigest hs,
        rootsInv_append_commit hR root ht (hfit h ht w row k ha), hr',
        boundary_append_commit _ _ _ _, ha',
        Or.inl ⟨hg1.trans (hg0'.trans hg0), hv1, ⟨h₀'', pos₀'', hk1, ?_⟩,
          Or.inr ⟨hne1, grindBits_append_commit _ _ _ _⟩⟩, hx,
        fun hD ↦ C.commit _ hr ha (wellShaped_extract _ _ _ _) hD,
        List.prefix_append _ _, by simp⟩
      rw [hc1]
      simp [consume, digestOfScalars_digestScalars]

end Move

/-! ### The final inequality -/

section Final

variable {G : List Ev → Prop} (C : CertG P G) {ℓ : Log}

theorem term_le_termSum {κ : Shape × KeccakState} (hκ : κ ∈ (decode σ P ℓ).kinds) :
    term C.D ℓ κ ≤ termSum C.D σ P ℓ :=
  List.single_le_sum (fun _ _ ↦ bot_le) _ (List.mem_map_of_mem hκ)

/-- **The run from a boundary.** From a boundary of an accepting run whose group is carried, if a
boundary at least as long on the extracted history is doomed, the records' terms sum to at least
one. -/
theorem from_boundary (hf : ¬ Fail σ.toSeeds ℓ) (hfit : RowsFit P)
    (hε1 : ∀ h, grindBits h = 0 → C.ε h < 1) {s_f : VerifierProgramState}
    {hist : List Ev} (hG : ¬ G hist) :
    ∀ (n : ℕ) (s : VerifierProgramState) (h : List Ev) (p : VerifierProgram Bool),
        s.proof.length < n →
      RootsInv (lookH ℓ) s.roots h → P.Reachable h → P.after h = some p → Boundary h →
      BInv (σ := σ) C ℓ s h p → xrun (lookH ℓ) (lookF ℓ) p s h = some (true, s_f, hist) →
      (∃ h₀, h₀ <+: hist ∧ h.length ≤ h₀.length ∧ Boundary h₀ ∧ C.D h₀) →
      1 ≤ termSum C.D σ P ℓ
  | 0, _, _, _, hn, _, _, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, s, h, p, hn, hR, hr, ha, hb, hB, hx, hbad => by
    obtain ⟨p_e, s_e, h_e, hx', hR', hre, hae, hse, hm, hpre, hnb, hst, hres⟩ :=
      group C hf hR hr ha hB hx
    have hhist : h <+: hist := xrun_prefix _ _ _ _ _ hx
    have hehist : h_e <+: hist := xrun_prefix _ _ _ _ _ hx'
    by_cases hesc : C.D h ∧ ¬ C.D h_e
    · -- the group leaves doom
      rcases hres with ⟨κ, hκ, hterm⟩ | ⟨heq, hg⟩
      · calc (1 : ℝ≥0∞) = ind (C.D h) * esc C.D h_e p_e := by
              rw [ind_of hesc.1, one_mul, esc_move hm hesc.2]
          _ ≤ term C.D ℓ κ := hterm
          _ ≤ termSum C.D σ P ℓ := term_le_termSum C hκ
      · -- a group of openings only escapes with probability `0` or `1`; the certificate makes
        -- it `0`
        exfalso
        have h1 : esc C.D h p = 1 := by rw [heq, esc_move hm hesc.2]
        have h2 := esc_le_eps C hr hb ha hesc.1
        rw [h1] at h2
        exact absurd (hε1 h hg) (not_lt.mpr h2)
    have hcase : C.D h_e ∨ ¬ C.D h := by tauto
    -- a doomed boundary past `h` is past the group
    have hpast : ¬ C.D h → ∀ h₀, h₀ <+: hist → h.length ≤ h₀.length → Boundary h₀ → C.D h₀ →
        h_e.length < h₀.length := by
      intro hD h₀ hh₀ hl hb₀ hD₀
      by_contra hle
      rw [not_lt] at hle
      rcases Nat.lt_or_eq_of_le hl with hlt | heq
      · rw [eq_take_of_prefix hh₀ hehist hle] at hb₀
        exact hnb _ hlt hle hb₀
      · have : h₀ = h := by
          rw [eq_take_of_prefix hh₀ hhist (by omega), ← heq, List.take_length]
        exact hD (this ▸ hD₀)
    by_cases hret : p_e = .ret true
    · subst hret
      simp only [xrun, Option.some.injEq, Prod.mk.injEq] at hx'
      obtain ⟨-, -, rfl⟩ := hx'
      rcases hcase with hD | hD
      · exact absurd (C.final hre hae hD) hG
      · obtain ⟨h₀, hh₀, hl, hb₀, hD₀⟩ := hbad
        have := hpast hD h₀ hh₀ hl hb₀ hD₀
        have := hh₀.length_le
        omega
    have hpm : ∀ a, p_e ≠ .ret a := by
      intro a hpa
      subst hpa
      cases a
      · exact hm
      · exact hret rfl
    obtain ⟨s', h', p', hlt, hR'', hr'', hb'', ha'', hB'', hx'', hDD, -, hlen'⟩ :=
      move C hf hfit hm hpm hR' hre hae (hse hret) hx'
    refine from_boundary hf hfit hε1 hG n s' h' p' (by omega) hR'' hr'' ha'' hb''
      hB'' hx'' ?_
    rcases hcase with hD | hD
    · exact ⟨h', xrun_prefix _ _ _ _ _ hx'', le_rfl, hb'', hDD hD⟩
    · obtain ⟨h₀, hh₀, hl, hb₀, hD₀⟩ := hbad
      exact ⟨h₀, hh₀, by have := hpast hD h₀ hh₀ hl hb₀ hD₀; omega, hb₀, hD₀⟩

/-- **The final inequality.** If the seeded verifier of the statement `x`, whose root is a root
of the program at the commitment of the preloaded root, accepts `π` from the history of `x` with
every query answered by a log without failure, and some boundary prefix of the extracted history
past that history is doomed, while the extracted history fails `G`, the terms of the log sum to
at least one. The certificate's escape bounds are below one at histories without proof of
work. -/
theorem final_ineq (hf : ¬ Fail σ.toSeeds ℓ) (hfit : RowsFit P)
    (hε1 : ∀ h, grindBits h = 0 → C.ε h < 1) {x : X} {π : Proof} (hroot : RootOk P (σ.root x))
    {k : VerifierProgram Bool}
    (hk : P.after (σ.root x) = some (.commit (σ.pre x).2.1 (σ.pre x).2.2.1 (σ.pre x).2.2.2 k))
    (hv : verify (lookH ℓ) (lookF ℓ) (σ.seed x) [σ.pre x] (nodeAt P (σ.history (lookH ℓ) x)) π =
      some true)
    (hG : ¬ G (extractedFrom (lookH ℓ) (lookF ℓ) (σ.seed x) [σ.pre x]
      (nodeAt P (σ.history (lookH ℓ) x)) (σ.history (lookH ℓ) x) π))
    (hbad : ∃ h₀, h₀ <+: extractedFrom (lookH ℓ) (lookF ℓ) (σ.seed x) [σ.pre x]
      (nodeAt P (σ.history (lookH ℓ) x)) (σ.history (lookH ℓ) x) π ∧
        (σ.history (lookH ℓ) x).length ≤ h₀.length ∧ Boundary h₀ ∧ C.D h₀) :
    1 ≤ termSum C.D σ P ℓ := by
  have hstart := (startOk_history hroot hk (lookH ℓ)).1
  obtain ⟨seed, s, hseed, hx⟩ := xrun_of_verify_from (σ.history (lookH ℓ) x) hv
  obtain ⟨hkind, hknown⟩ := seed_known (P := P) hf hseed hstart
  refine from_boundary C hf hfit hε1 hG (π.length + 1)
    ⟨⟨seed, [], none⟩, π, [σ.pre x], {}⟩ (σ.history (lookH ℓ) x)
    (nodeAt P (σ.history (lookH ℓ) x)) (Nat.lt_succ_self _)
    ⟨?_, fun r hr ↦ ?_⟩ hstart.1 (after_nodeAt hstart) hstart.2.1
    (Or.inl ⟨rfl, ⟨by simp, by simp⟩, ⟨_, _, hknown, rfl⟩, Or.inl ⟨rfl, _, hkind, ?_⟩⟩) hx hbad
  · rw [PreSeeds.history, commits_append, hroot.2.2.2.1]
    rfl
  · rw [List.mem_singleton] at hr
    subst hr
    exact hfit _ _ _ _ _ hk
  · simp only [term, powF, stGv, one_mul, le_refl]

end Final

end Run

/-! ## A doomed run -/

/-- Some boundary prefix, past the statement's start history, of the extracted history of the
verifier's run on the statement and proof `z`, under the answers of the cache `c`, is doomed. -/
def Doomed {P : VerifierProgram Bool} {G : List Ev → Prop} (C : CertG P G) (σ : PreSeeds X)
    (z : X × Proof) (c : KeccakCalls.QueryCache) : Prop :=
  ∃ h₀, h₀ <+: extractedFrom (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s)) (σ.seed z.1) [σ.pre z.1]
      (nodeAt P (σ.history (fun x ↦ c (.inl x)) z.1)) (σ.history (fun x ↦ c (.inl x)) z.1) z.2 ∧
    (σ.history (fun x ↦ c (.inl x)) z.1).length ≤ h₀.length ∧ Boundary h₀ ∧ C.D h₀

end

end LeanPcs.Sound
