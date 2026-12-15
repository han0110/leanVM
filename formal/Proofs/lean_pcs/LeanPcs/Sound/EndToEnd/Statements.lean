/-
  LeanPcs.Sound.EndToEnd.Statements

  Knowledge soundness of the leanPCS verifier against an adversary that chooses the claim, at a
  fixed table of the out-of-domain points.
-/

module

public import LeanPcs.Sound.EndToEnd.Assemble
public import LeanPcs.Sound.EndToEnd.Preloaded
public import LeanVM.Protocol.EndToEnd.Sound.Statements
public import LeanVM.Protocol.Compile.Rom.Sound
public import LeanVM.Protocol.Verifier.Cost
public import LeanPcs.ToVCVio.Eager
public import Common.Prob
import LeanVM.Protocol.EndToEnd.Sound.Runs
import LeanVM.Protocol.KeccakHash
import LeanVM.Protocol.OpenPruned

/-!
# Soundness for adversarially chosen claims at a fixed table

The leanPCS verifier draws the out-of-domain points `z^(0)`, `z^(1)` of a root from Keccak-256 on
the labels of `oodPointsWith`, outside the sponge. Here the answers on those labels are a fixed
table `B`. Then the points are a function of the statement (`oodPointAt`), and the verifier is a
family of programs as leanVM's random-oracle theorem takes it, from a preloaded root
(`PreSeeds`). The rate exponent `logInvRate` is fixed, and a statement is a valid shape at
`logInvRate`, a commitment and a claim.

* **The program of every statement** (`anyProgram B`) reads `n`, the root, `y_0`, `y_1`, the
  point and the value, as scalars, then runs `zkVerifierProgram` at the claim and the
  points of the root. The root of a statement is its history of reads (`stmtHistory`), at which
  `anyProgram B` is the statement's program (`after_stmtHistory`).
* **The seedings** (`leanPcsSeeds`) hash the claim's bytes, then permute the digest and the zero
  public input (`claimSeedWith`). The bytes name the statement (`claimBytes_injective`) and carry
  the root after the version and `n` (`chunkAt_claimBytes`). The run of a statement starts
  past the commitment of its program, from the root preloaded (`PreSeeds`), at the opening
  (`openProgram`).
* **The certificate** (`anyCert`) is, past a statement's root, the doom of `zkVerifierCert` of
  that statement. Roots are prefix-free (`stmt_eq_of_prefix`).
* **The doom event** (`BadAt`) is that the word of the root is separated at the two points and the
  claim is false for the table that `(y_0, y_1)` picks from it. An accepted proof with it is doomed
  at the start history (`doomed_of_bad`).

In the random-oracle model the answers on a finite part `P` of the inputs, the labels of the
out-of-domain points (`OodInput`) here, may be sampled first as a uniform table `g`
(`map_run_randomOracle_evalDistEq_eager`, leanVM's `Common.run'_romImpl_evalDistEq_eager` with
the cache off `P` kept). The same holds for the logged random oracle, with the log off `P` kept
(`map_run_loggedRO_evalDistEq_eager`). The logged run with the table is the logged run of the
computation with its `P`-queries answered by `g` (`run_eagerLog_eq`), which makes no more queries
(`isTotalQueryBound_tableImpl`). So a bound at every table holds for the logged random oracle
(`prEvent_le_of_forall_table_log`). A log fails if its part off `P` fails (`fail_of_offLog`).
-/

namespace LeanPcs.Sound

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open LeanVM.Protocol.EndToEnd.Sound (kNat kNat_ofBits reachable_of_after_reads boundary_map_read
  grindBits_map_read commits_map_read reachable_drop after_drop esc_drop boundary_drop Rows)
open LeanVM.Protocol (Digest256)
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/-! ## The byte of `n` and the out-of-domain labels -/

/-- The byte of `n` of a valid shape is `n`. -/
theorem toNat_toUInt8_n {shape : Shape} (h : shape.Valid) : shape.n.toUInt8.toNat = shape.n := by
  have hn := h.2.1
  simp only [maxVariables] at hn
  simp [Nat.toUInt8, Nat.mod_eq_of_lt (show shape.n < 256 by omega)]

/-- **The out-of-domain label** of coordinate `j` of `z^(k)` of a root (`oodPointsWith`). -/
def oodLabel (shape : Shape) (root : Digest256) (k j : ℕ) : Bytes :=
  "leanPCS-ood".toUTF8.toList ++ [version.toUInt8, shape.n.toUInt8] ++ digestBytes root ++
    [k.toUInt8, j.toUInt8]

/-- The length of an out-of-domain label: the tag, the version, `n`, the root, `k` and `j`. -/
def oodLabelLength : ℕ := 47

theorem length_oodLabel (shape : Shape) (root : Digest256) (k j : ℕ) :
    (oodLabel shape root k j).length = oodLabelLength := by
  simp only [oodLabel, List.length_append, digestBytes_length, List.length_cons, List.length_nil,
    oodLabelLength]
  rw [show "leanPCS-ood".toUTF8.toList.length = 11 by decide +kernel]

/-- **Point `k`** of the out-of-domain points of a root at the table `B` (`oodPointsWith`). -/
def oodPointAt (B : Bytes → Digest256) (shape : Shape) (root : Digest256)
    (k : ℕ) : Vector E shape.n :=
  Vector.ofFn fun j ↦ elementOfBytes ((digestBytes (B (oodLabel shape root k j))).drop
    (32 - 24))

/-! ## The statements and their program -/

/-- A statement at the rate exponent `logInvRate` is a valid shape at `logInvRate`, a commitment to
`2^n` words and a claim on them. -/
abbrev Statement (logInvRate : ℕ) : Type :=
  {x : (shape : Shape) × Commitment × PcsClaim shape.n // x.1.Valid ∧ x.1.logInvRate = logInvRate}

variable {logInvRate : ℕ}

/-- Level `0` of a valid shape has `n` variables. -/
theorem fold_add_mainVars {shape : Shape} (h : shape.Valid) :
    (code0 shape).level.fold + (code0 shape).level.mainVars = shape.n := by
  obtain ⟨first, next, rest, hl⟩ := exists_zkLevels_cons h
  rw [Params.zkCodes_level h (by simp [hl])]
  simp only [hl, List.getElem_cons_zero]
  exact (zkLevels_head h hl).1

/-- The levels of a statement begin with level `0` and have more than one level. -/
theorem zkLevels_eq_cons (x : Statement logInvRate) :
    ∃ next rest, Model.zkLevels x.1.1.n x.1.1.logInvRate = (code0 x.1.1).level :: next :: rest := by
  obtain ⟨first, next, rest, hl⟩ := exists_zkLevels_cons x.2.1
  rw [Params.zkCodes_level x.2.1 (by simp [hl])]
  exact ⟨next, rest, by simp [hl]⟩

/-- The words of a stock leaf of level `0`: `2^k_0`. -/
theorem lanes_add_extra (x : Statement logInvRate) :
    x.1.1.lanes +
        PcsProgram.levelExtra (Model.zkLevels x.1.1.n x.1.1.logInvRate).length 0 =
      2 ^ (code0 x.1.1).level.fold := by
  obtain ⟨next, rest, hl⟩ := zkLevels_eq_cons x
  simp only [PcsProgram.levelExtra, hl, List.length_cons, Shape.lanes, fold_of_zkLevels hl]
  simp only [show ¬ (0 + 1 = rest.length + 1 + 1) by omega, ↓reduceIte]
  omega

/-- The claim of a statement on the variables of level `0`. -/
def stmtClaim (x : Statement logInvRate) :
    PcsClaim ((code0 x.1.1).level.fold + (code0 x.1.1).level.mainVars) :=
  ⟨x.1.2.2.point.cast (fold_add_mainVars x.2.1).symm, x.1.2.2.value⟩

/-- The out-of-domain points of a statement's root at the table `B`, on the variables of level
`0`. -/
def stmtPoints (B : Bytes → Digest256) (x : Statement logInvRate) :
    Vector E ((code0 x.1.1).level.fold + (code0 x.1.1).level.mainVars) ×
      Vector E ((code0 x.1.1).level.fold + (code0 x.1.1).level.mainVars) :=
  ((oodPointAt B x.1.1 x.1.2.1.root 0).cast (fold_add_mainVars x.2.1).symm,
    (oodPointAt B x.1.1 x.1.2.1.root 1).cast (fold_add_mainVars x.2.1).symm)

/-- **The program of a statement** at the table `B` is `zkVerifierProgram` at the claim and the
out-of-domain points of the root. -/
def stmtProgram (B : Bytes → Digest256) (x : Statement logInvRate) : VerifierProgram Bool :=
  zkVerifierProgram x.1.1 (code0 x.1.1).level
    (stmtClaim x).point.toList (stmtPoints B x).1.toList (stmtPoints B x).2.toList
    (stmtClaim x).value x.1.2.1.oodValues.1 x.1.2.1.oodValues.2

/-- **The opening of a statement** at the out-of-domain points `oodPoints` is the stock program of
`verifyWhir` (`PcsProgram.stockClaimProgram`), accepting at its end. -/
def openProgram (x : Statement logInvRate) (oodPoints : List E × List E) : VerifierProgram Bool :=
  (PcsProgram.stockClaimProgram x.1.1 x.1.2.1 x.1.2.2 oodPoints).bind fun _ ↦ .ret true

/-- The scalars of a statement are `n`, the root's lanes, `y_0`, `y_1`, the point and the
value. -/
def stmtScalars (x : Statement logInvRate) : List E :=
  ofK (K.ofBits x.1.1.n) ::
    (x.1.2.1.root.toList.map (ofK ∘ K.ofLane) ++
      x.1.2.1.oodValues.1 :: x.1.2.1.oodValues.2 :: (x.1.2.2.point.toList ++ [x.1.2.2.value]))

/-- **The root of a statement** is the history of its reads. -/
def stmtHistory (x : Statement logInvRate) : List Ev := (stmtScalars x).map Ev.read

/-- Read `n` scalars, then continue with them (leanVM's `readWords`). -/
def readScalarsThen : ℕ → (List E → VerifierProgram Bool) → VerifierProgram Bool
  | 0, k => k []
  | n + 1, k => .read fun e ↦ readScalarsThen n fun es ↦ k (e :: es)

open Classical in
/-- **The verifier program of every statement** at the table `B`. It reads `n` and the other
scalars of a statement, then runs the program of the statement that they are. -/
noncomputable def anyProgram (B : Bytes → Digest256) : VerifierProgram Bool :=
  .read fun e ↦ readScalarsThen (kNat (e.limb 0) + 7) fun es ↦
    if h : ∃ x : Statement logInvRate, stmtScalars x = e :: es then stmtProgram B h.choose
    else .fail

theorem after_readScalarsThen (k : List E → VerifierProgram Bool) :
    ∀ (es : List E) (rest : List Ev),
      (readScalarsThen es.length k).after (es.map Ev.read ++ rest) = (k es).after rest
  | [], rest => rfl
  | e :: es, rest => by
    simp only [List.length_cons, readScalarsThen, List.map_cons, List.cons_append,
      VerifierProgram.after]
    exact after_readScalarsThen (fun es' ↦ k (e :: es')) es rest

theorem length_stmtScalars (x : Statement logInvRate) : (stmtScalars x).length = x.1.1.n + 8 := by
  simp [stmtScalars]
  omega

theorem n_lt (x : Statement logInvRate) : x.1.1.n < 2 ^ 64 :=
  lt_of_le_of_lt x.2.1.2.1 (by decide)

theorem kNat_head (x : Statement logInvRate) :
    kNat ((ofK (K.ofBits x.1.1.n)).limb 0) = x.1.1.n := by
  simp [kNat_ofBits (n_lt x)]

theorem stmtScalars_injective : Function.Injective (stmtScalars (logInvRate := logInvRate)) := by
  rintro ⟨⟨⟨n, ρ₀⟩, ⟨root, ood0, ood1⟩, ⟨point, value⟩⟩, hs⟩
    ⟨⟨⟨n', ρ₀'⟩, ⟨root', ood0', ood1'⟩, ⟨point', value'⟩⟩, hs'⟩ h
  have hρ : ρ₀ = ρ₀' := hs.2.trans hs'.2.symm
  subst hρ
  have hl := congrArg List.length h
  rw [length_stmtScalars, length_stmtScalars] at hl
  obtain rfl : n = n' := by simpa using hl
  simp only [stmtScalars, List.cons.injEq] at h
  obtain ⟨-, h⟩ := h
  obtain ⟨hr, h⟩ := List.append_inj h (by simp)
  simp only [List.cons.injEq] at h
  obtain ⟨ho0, ho1, h⟩ := h
  obtain ⟨hp, hv⟩ := List.append_inj h (by simp)
  have hr' : root = root' := Vector.toList_inj.mp (List.map_injective_iff.mpr
    (fun a b h ↦ by simpa [K.ofLane] using congrArg K.lane (ofK_injective h)) hr)
  simp only [List.cons.injEq, and_true] at hv
  subst hr' ho0 ho1 hv
  rw [Vector.toList_inj.mp hp]

theorem after_stmtHistory (B : Bytes → Digest256) (x : Statement logInvRate) :
    (anyProgram B (logInvRate := logInvRate)).after (stmtHistory x) = some (stmtProgram B x) := by
  obtain ⟨e, es, he⟩ : ∃ e es, stmtScalars x = e :: es := ⟨_, _, rfl⟩
  have hl : es.length = kNat (e.limb 0) + 7 := by
    have h1 := length_stmtScalars x
    have h2 := kNat_head x
    rw [he, List.length_cons] at h1
    simp only [stmtScalars, List.cons.injEq] at he
    rw [he.1] at h2
    omega
  have hex : ∃ x' : Statement logInvRate, stmtScalars x' = e :: es := ⟨x, he⟩
  have hc : hex.choose = x := stmtScalars_injective (hex.choose_spec.trans he.symm)
  rw [stmtHistory, he, List.map_cons, anyProgram, VerifierProgram.after, ← hl,
    ← List.append_nil (es.map Ev.read), after_readScalarsThen]
  simp only [hex, ↓reduceDIte, hc, VerifierProgram.after]

theorem commits_stmtHistory (x : Statement logInvRate) : commits (stmtHistory x) = [] :=
  commits_map_read _

/-- A statement's root is a root of `anyProgram B`. -/
theorem rootOk_stmtHistory (B : Bytes → Digest256) (x : Statement logInvRate) :
    RootOk (anyProgram B (logInvRate := logInvRate)) (stmtHistory x) := by
  have ha := after_stmtHistory B x
  exact ⟨reachable_of_after_reads _ ha, boundary_map_read (by simp [stmtScalars]),
    grindBits_map_read _, commits_map_read _, by simp [ha]⟩

theorem length_stmtHistory (x : Statement logInvRate) : (stmtHistory x).length = x.1.1.n + 8 := by
  rw [stmtHistory, List.length_map, length_stmtScalars]

/-- **Roots are prefix-free.** Two roots on one history are one statement's. -/
theorem stmt_eq_of_prefix {x x' : Statement logInvRate} {h : List Ev} (hx : stmtHistory x <+: h)
    (hx' : stmtHistory x' <+: h) : x = x' := by
  -- The first read gives `n`, so the roots have one length.
  have hhead : ∀ {y y' : Statement logInvRate}, stmtHistory y <+: stmtHistory y' →
      y.1.1.n = y'.1.1.n := by
    intro y y' hp
    have h0 := hp.getElem (i := 0) (by simp [length_stmtHistory])
    simp only [stmtHistory, stmtScalars, List.map_cons, List.getElem_cons_zero,
      Ev.read.injEq] at h0
    rw [← kNat_head y, ← kNat_head y', h0]
  have heq : stmtHistory x = stmtHistory x' := by
    rcases List.prefix_or_prefix_of_prefix hx hx' with hp | hp
    · exact hp.eq_of_length (by rw [length_stmtHistory, length_stmtHistory, hhead hp])
    · exact (hp.eq_of_length (by rw [length_stmtHistory, length_stmtHistory, hhead hp])).symm
  exact stmtScalars_injective
    (List.map_injective_iff.mpr (fun a b h ↦ Ev.read.inj h) heq)

/-! ## The rows of the commitments -/

section Rows

/-- **The commitments of a stock program carry whole leaves** (leanVM's `rows_whirLevels`): each
commitment of `toStock` has its row as wide as its leaf. -/
theorem rows_toStock {α : Type} (count : ℕ) :
    ∀ (p : PcsProgram α) (roots row : ℕ),
      Rows (fun _ ↦ True) (PcsProgram.toStock count roots row p)
  | .ret _, _, _ => trivial
  | .fail, _, _ => trivial
  | .read k, roots, row => fun x ↦ rows_toStock count (k x) roots row
  | .sample k, roots, row => fun x ↦ rows_toStock count (k x) roots row
  | .grind _ k, roots, row => rows_toStock count k roots row
  | .commit _ _ _ k, _, _ => ⟨le_rfl, rows_toStock count k _ _⟩
  | .query _ _ _ k, roots, row => fun leaves ↦ by
    dsimp only [PcsProgram.toStock, VerifierProgram.require]
    split
    · split
      · exact rows_toStock count (k leaves) roots row
      · trivial
    · exact rows_toStock count (k leaves) roots row

/-- The leanPCS verifier program's commitments carry rows that fit. -/
theorem rows_zkVerifierProgram (shape : Shape)
    (level : Level) (z z0 z1 : List E) (value ood0 ood1 : E) :
    Rows (fun _ ↦ True) (zkVerifierProgram shape level z z0 z1 value ood0 ood1) :=
  Rows.bind (Rows.commitP le_rfl) fun _ _ ↦
    Rows.bind (rows_toStock _ _ _ _) fun _ _ ↦ Rows.ret trivial

/-- Reading scalars, then a program whose commitments carry rows that fit. -/
theorem rows_readScalarsThen {Q : Bool → Prop} : ∀ (n : ℕ) (k : List E → VerifierProgram Bool),
    (∀ es, Rows Q (k es)) → Rows Q (readScalarsThen n k)
  | 0, _, h => h []
  | n + 1, _, h => fun _ ↦ rows_readScalarsThen n _ fun _ ↦ h _

/-- **The rows of `anyProgram B`'s commitments fit their leaves.** -/
theorem rowsFit_anyProgram (B : Bytes → Digest256) :
    RowsFit (anyProgram B (logInvRate := logInvRate)) :=
  Rows.rowsFit (Q := fun _ ↦ True) fun _ ↦ rows_readScalarsThen _ _ fun _ ↦ by
    split
    · exact rows_zkVerifierProgram _ _ _ _ _ _ _ _
    · trivial

end Rows

/-! ## The query bound -/

section Cost

open VerifierProgram (Costs openCost)

/-- **The cost of the levels**, in quarters of a query (leanVM's `whirCost`). -/
def zkCost (height : ℕ) : List Level → ℕ
  | [] => 0
  | [level] => 5 + level.fold * roundCost 3 + 5 + level.laneLen + 5 +
      4 * queryRounds level.logDomain level.queries + openCost height level.queries +
      level.mainVars * roundCost 3
  | level :: next :: rest => 5 + level.fold * roundCost 3 + 2 + 4 * level.logLaneLen +
      4 * level.padLen + 1 + 5 + 4 * queryRounds level.logDomain level.queries + 4 +
      openCost height level.queries + zkCost height (next :: rest)

/-- The levels sample positions of at most `64` bits, and commit to trees of at most `height`
levels and rows of at most `64` words, with `3` extra words (leanVM's `whirHeightsLE`,
`queryDepthsLE`). -/
def zkCostOK (height : ℕ) : List Level → Bool
  | [] => true
  | [level] => decide (1 ≤ level.logDomain ∧ level.logDomain ≤ 64)
  | level :: next :: rest => decide (1 ≤ level.logDomain ∧ level.logDomain ≤ 64 ∧
      next.logDomain ≤ height ∧ 3 * 2 ^ next.fold + 3 ≤ 64) &&
      zkCostOK height (next :: rest)

/-- A commitment of the stock program, then a cost. -/
theorem costs_commit {α : Type} {height h w n : ℕ} {Q : α → Prop} {k : VerifierProgram α}
    (hh : h ≤ height) (hw : w ≤ 64) (hk : Costs height k n Q) :
    Costs height (.commit h w w k) (n + 2) Q :=
  ⟨hh, hw, by omega, by simpa using hk⟩

/-- **The levels cost `zkCost`** (leanVM's `costs_whirLevels`). -/
theorem costs_whirLevels {count height : ℕ} :
    ∀ (levels : List Level) (index roots row : ℕ) (claimOf : E → Model.Claim),
      index + levels.length = count → zkCostOK height levels = true →
      Costs height (PcsProgram.toStock count roots row (Model.whirLevels index levels
        claimOf)) (zkCost height levels) fun _ ↦ True
  | [], _, _, _, _, _, _ => by rw [Model.whirLevels]; trivial
  | [level], index, roots, row, claimOf, hcount, hD => by
    simp only [zkCostOK, decide_eq_true_eq] at hD
    simp only [zkCost]
    rw [PcsProgram.whirLevels_base, PcsProgram.toStock_rounds]
    rw [← List.length_replicate (n := level.fold) (a := (none : Option E))]
    refine Costs.seq Costs.readE (fun _ _ ↦ Costs.seq Costs.sampleE (fun _ _ ↦
      Costs.seq (costs_sumcheck 3 _ _) (fun r _ ↦ ?_) ?_) ?_) ?_
    · obtain ⟨gammas, target⟩ := r
      dsimp only
      rw [PcsProgram.toStock_baseCase _ _ _ _ _ _ _ (by simpa using hcount)]
      refine Costs.seq Costs.readE (fun _ _ ↦ Costs.seq Costs.sampleE (fun _ _ ↦
        Costs.seq (Costs.readN _) (fun _ _ ↦ Costs.seq (Costs.grindP _) (fun _ _ ↦
          Costs.seq (costs_sampleQueries _ level.queries hD) (fun queries hq ↦ ?_) ?_)
            ?_) ?_) ?_) ?_
      · have hqm := openCost_mono (height := height) hq
        refine Costs.seq (costs_sumcheck 3 _ _) (fun r _ ↦ ?_) ?_
        · obtain ⟨point, claim⟩ := r
          refine Costs.seq (Costs.require (n := 0) _) (fun _ _ ↦ ?_) (Nat.zero_le _)
          refine Costs.seq (Costs.queryP index queries) (fun _ _ ↦ ?_) ?_
          · exact Costs.seq (Costs.require (n := 0) _) (fun _ _ ↦ trivial) (Nat.zero_le _)
          · simp only [List.length_replicate] at *
            omega
        simp only [List.length_replicate] at *
        omega
      all_goals (simp only [List.length_replicate] at *); omega
    all_goals (simp only [List.length_replicate] at *); omega
  | level :: next :: rest, index, roots, row, claimOf, hcount, hD => by
    rw [zkCostOK, Bool.and_eq_true, decide_eq_true_eq] at hD
    simp only [zkCost]
    rw [PcsProgram.whirLevels_codeSwitch, PcsProgram.toStock_rounds]
    rw [← List.length_replicate (n := level.fold) (a := (none : Option E))]
    refine Costs.seq Costs.readE (fun _ _ ↦ Costs.seq Costs.sampleE (fun _ _ ↦
      Costs.seq (costs_sumcheck 3 _ _) (fun r _ ↦ ?_) ?_) ?_) ?_
    · obtain ⟨gammas, target⟩ := r
      dsimp only
      rw [PcsProgram.toStock_codeSwitch _ _ _ _ _ _ _ _ (by simp at hcount; omega)]
      have hw : 3 * 2 ^ next.fold + PcsProgram.levelExtra count roots ≤ 64 := by
        unfold PcsProgram.levelExtra
        split <;> omega
      refine (costs_commit (n := 4 * level.logLaneLen + 4 * level.padLen + 1 + 5 +
        4 * queryRounds level.logDomain level.queries + 4 + openCost height level.queries +
        zkCost height (next :: rest)) hD.1.2.2.1 hw ?_).mono
        (by simp only [List.length_replicate] at *; omega) fun _ h ↦ h
      refine Costs.seq (Costs.sampleN _) (fun _ _ ↦ Costs.seq (Costs.sampleN _) (fun _ _ ↦
        Costs.seq Costs.readE (fun _ _ ↦ Costs.seq (Costs.grindP _) (fun _ _ ↦
          Costs.seq (costs_sampleQueries _ level.queries ⟨hD.1.1, hD.1.2.1⟩)
            (fun queries hq ↦ ?_) ?_) ?_) ?_) ?_) ?_
      · have hqm := openCost_mono (height := height) hq
        refine Costs.seq Costs.sampleE (fun _ _ ↦
          Costs.seq (Costs.queryP index queries) (fun _ _ ↦ by
            rw [toStock_bind_ret]
            refine (Costs.bind (m := 0) (R := fun _ ↦ True) (costs_whirLevels
              (next :: rest) (index + 1) _ _ _ ?_ hD.2) fun _ _ ↦ by exact trivial).mono ?_
              fun _ h ↦ h
            · simp at hcount ⊢
              omega
            · simp only [List.length_replicate] at *
              omega) ?_) ?_
        all_goals (simp only [List.length_replicate] at *); omega
      all_goals (simp only [List.length_replicate] at *); omega
    all_goals (simp only [List.length_replicate] at *); omega

/-- The cost of the leanPCS verifier program of a table of `2^n` words at the rate exponent
`logInvRate`, in quarters, its trees at most as high as the first. -/
def zkVerifierCost (n logInvRate : ℕ) : ℕ :=
  2 + zkCost (((Model.zkLevels n logInvRate).head?.map Level.logDomain).getD 0)
    (Model.zkLevels n logInvRate)

/-- **The query bound of the leanPCS verifier** (leanVM's `leanVmQueryBound`) is the claim's hash,
the seed's permutation, and the program's cost in quarters, at the costliest shape. -/
def zkQueryBound : ℕ :=
  1 + 1 + ((List.range (maxVariables + 1)).flatMap fun n ↦
    (List.range 5).map fun logInvRate ↦ zkVerifierCost n logInvRate).foldr max 0 / 4

/-- **Every shape in scope passes the cost's conditions**, its query bound within
`zkQueryBound`. -/
theorem zkCostOK_all : ∀ n < maxVariables + 1, ∀ logInvRate < 5, Shape.Valid ⟨n, logInvRate⟩ →
    ((Model.zkLevels n logInvRate).head?.map fun l ↦ decide (2 ^ l.fold ≤ 64) &&
      zkCostOK l.logDomain (Model.zkLevels n logInvRate)) = some true ∧
      1 + 1 + zkVerifierCost n logInvRate / 4 ≤ zkQueryBound := by
  decide +kernel

end Cost

/-! ## The seedings -/

theorem length_elementBytes (x : E) : (elementBytes x).length = 24 := by
  simp [elementBytes, E.toBytes, K.toBytes, wordBytes_length]

theorem elementBytes_injective : Function.Injective elementBytes := by
  intro a b h
  have h' : a.toBytes = b.toBytes := List.reverse_injective h
  have ha := takeScalar_toBytes_append a []
  rw [h', takeScalar_toBytes_append] at ha
  exact (Prod.mk.inj (Option.some.inj ha)).1.symm

theorem length_flatMap_elementBytes (l : List E) :
    (l.flatMap elementBytes).length = 24 * l.length := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [List.flatMap_cons, length_elementBytes, ih]; ring

/-- **The bytes of a claim name its `n`, its commitment and its claim**: at one rate exponent, they
are one claim. -/
theorem claimBytes_eq {shape shape' : Shape} {c c' : Commitment} {claim : PcsClaim shape.n}
    {claim' : PcsClaim shape'.n} (h : claimBytes shape c claim = claimBytes shape' c' claim') :
    (⟨{ shape with logInvRate := logInvRate }, c, claim⟩ :
        (shape : Shape) × Commitment × PcsClaim shape.n) =
      ⟨{ shape' with logInvRate := logInvRate }, c', claim'⟩ := by
  obtain ⟨n, ρ₀⟩ := shape
  obtain ⟨n', ρ₀'⟩ := shape'
  obtain ⟨root, ood0, ood1⟩ := c
  obtain ⟨root', ood0', ood1'⟩ := c'
  obtain ⟨point, value⟩ := claim
  obtain ⟨point', value'⟩ := claim'
  simp only [claimBytes, Commitment.bytes, List.append_assoc, List.cons_append, List.nil_append,
    List.cons.injEq, true_and] at h
  obtain ⟨-, h⟩ := h
  obtain ⟨hr, h⟩ := List.append_inj h (by simp [digestBytes_length])
  obtain ⟨h0, h⟩ := List.append_inj h (by simp [length_elementBytes])
  obtain ⟨h1, h⟩ := List.append_inj h (by simp [length_elementBytes])
  obtain rfl : n = n' := by
    have hl := congrArg List.length h
    simp only [List.length_append, length_flatMap_elementBytes, Vector.length_toList,
      length_elementBytes] at hl
    omega
  obtain ⟨hp, hv⟩ := List.append_inj h
    (by simp only [length_flatMap_elementBytes, Vector.length_toList])
  obtain rfl := digestBytes_injective hr
  obtain rfl := elementBytes_injective h0
  obtain rfl := elementBytes_injective h1
  obtain rfl := elementBytes_injective hv
  obtain rfl := Vector.toList_inj.mp (flatMap_inj_of_length length_elementBytes
    elementBytes_injective (by simp) hp)
  rfl

/-- **The bytes of a claim name the statement.** -/
theorem claimBytes_injective {x x' : Statement logInvRate}
    (h : claimBytes x.1.1 x.1.2.1 x.1.2.2 = claimBytes x'.1.1 x'.1.2.1 x'.1.2.2) :
    x = x' := by
  obtain ⟨⟨⟨n, ρ₀⟩, c, claim⟩, hs, hρ⟩ := x
  obtain ⟨⟨⟨n', ρ₀'⟩, c', claim'⟩, hs', hρ'⟩ := x'
  obtain rfl : ρ₀' = ρ₀ := hρ'.trans hρ.symm
  exact Subtype.ext (claimBytes_eq h)

/-- The offset of the root in the claim's bytes: after the version and `n`. -/
def rootOffset : ℕ := 2

/-- The claim's bytes carry the root at `rootOffset`. -/
theorem chunkAt_claimBytes (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    chunkAt rootOffset (claimBytes shape commitment claim) =
      digestBytes commitment.root := by
  simp only [chunkAt, claimBytes, Commitment.bytes, List.append_assoc, rootOffset]
  rw [List.drop_left' (l₁ := [version.toUInt8, shape.n.toUInt8]) (i := 2) rfl]
  exact List.take_left' (digestBytes_length _)

/-- The leanPCS seeding has one hash step, the claim's. -/
def leanPcsSeed (x : Statement logInvRate) : Seed where
  hs := [fun _ ↦ claimBytes x.1.1 x.1.2.1 x.1.2.2]
  fin ds := seedInput (ds.getD 0 default) (Vector.replicate 4 0)

theorem length_leanPcsSeed_hs (x : Statement logInvRate) : (leanPcsSeed x).hs.length = 1 := rfl

/-- **The seedings of the statements** are the statement's seeding (the IV, the hash of the claim's
bytes, then the permutation of the IV and the zero public input, `claimSeedWith`), root and
preloaded root, the root of level `0` with leaves of `2^k_0` words. The IV is the permutation
input's first four lanes. The claim's bytes carry the root at `rootOffset`. -/
def leanPcsSeeds : PreSeeds (Statement logInvRate) where
  seed := leanPcsSeed
  root := stmtHistory
  offs := [rootOffset]
  refs x ds hds i hi := by
    rw [length_leanPcsSeed_hs] at hds
    have hd0 : ds.getD 0 default = ds[0] := by simp [List.getD_eq_getElem?_getD, hds]
    rw [hds] at hi
    interval_cases i
    left
    show laneDigest (seedInput (ds.getD 0 default) (Vector.replicate 4 0)) = ds[0]
    rw [laneDigest_seedInput, hd0]
  cap0 x ds := capOf_seedInput _ _
  inj H hH x x' ds ds' ha ha' he := by
    have hl : ds.length = 1 := ha.1
    have hl' : ds'.length = 1 := ha'.1
    have hiv : ds.getD 0 default = ds'.getD 0 default := by
      have := congrArg laneDigest he
      simpa [leanPcsSeed, laneDigest_seedInput] using this
    obtain ⟨f0, hf0, hH0⟩ := ha.2 0 (by omega)
    obtain ⟨f0', hf0', hH0'⟩ := ha'.2 0 (by omega)
    simp only [leanPcsSeed, List.getElem?_cons_zero, Option.some.injEq] at hf0 hf0'
    subst hf0 hf0'
    have e0 : ds[0] = ds'[0] := by
      simpa [List.getD_eq_getElem?_getD, hl, hl'] using hiv
    rw [e0] at hH0
    exact claimBytes_injective (hH _ _ _ hH0 hH0')
  pre x := (x.1.2.1.root, (code0 x.1.1).level.logDomain, 2 ^ (code0 x.1.1).level.fold,
    2 ^ (code0 x.1.1).level.fold)
  preRef x ds hds := ⟨0, fun _ ↦ claimBytes x.1.1 x.1.2.1 x.1.2.2,
    by rw [hds, length_leanPcsSeed_hs]; exact Nat.one_pos, rfl, rootOffset,
    List.mem_singleton_self _, chunkAt_claimBytes _ _ _⟩

/-- The program of the levels of a statement is `verifyWhir`'s. -/
theorem whirLevels_eq_verifyWhir (x : Statement logInvRate) (z0 z1 : List E) :
    Model.whirLevels 0 (Model.zkLevels x.1.1.n x.1.1.logInvRate) (fun ε ↦
        Model.inputClaim (code0 x.1.1).level
          [((stmtClaim x).point.toList, (stmtClaim x).value), (z0, x.1.2.1.oodValues.1),
            (z1, x.1.2.1.oodValues.2)] ε) =
      Model.verifyWhir x.1.1 x.1.2.1 x.1.2.2 (z0, z1) := by
  obtain ⟨next, rest, hl⟩ := zkLevels_eq_cons x
  unfold Model.verifyWhir
  simp only [hl, stmtClaim, Vector.toList_cast]

/-- **The program of a statement** commits to the preloaded root, then opens at the out-of-domain
points of the root. -/
theorem stmtProgram_eq_commit (B : Bytes → Digest256) (x : Statement logInvRate) :
    stmtProgram B x = .commit (leanPcsSeeds.pre x).2.1 (leanPcsSeeds.pre x).2.2.1
      (leanPcsSeeds.pre x).2.2.2 (openProgram x
        ((oodPointAt B x.1.1 x.1.2.1.root 0).toList,
          (oodPointAt B x.1.1 x.1.2.1.root 1).toList)) := by
  rw [stmtProgram, zkVerifierProgram, whirLevels_eq_verifyWhir]
  simp only [stmtPoints, Vector.toList_cast, VerifierProgram.readCommitment,
    VerifierProgram.bind, openProgram, PcsProgram.stockClaimProgram, leanPcsSeeds]

/-! ## The certificate -/

variable (B : Bytes → Digest256)

/-- **The certificate of a statement** at the table `B` is `zkVerifierCert` at the claim and the
out-of-domain points of the root. -/
noncomputable def stmtCert (x : Statement logInvRate) : Cert (stmtProgram B x) :=
  zkVerifierCert x.2.1 (stmtClaim x).point (stmtPoints B x).1
    (stmtPoints B x).2 (stmtClaim x).value x.1.2.1.oodValues.1 x.1.2.1.oodValues.2

/-- **Doom for every statement** is, past a statement's root, its certificate's doom on the rest. -/
def anyD (h : List Ev) : Prop :=
  ∃ x : Statement logInvRate, stmtHistory x <+: h ∧
    (stmtCert B x).D (h.drop (stmtHistory x).length)

open Classical in
/-- The escape bound for every statement is its certificate's past its root, `0` elsewhere. -/
noncomputable def anyε (h : List Ev) : ℝ≥0∞ :=
  if hx : ∃ x : Statement logInvRate, stmtHistory x <+: h then
    (stmtCert B hx.choose).ε (h.drop (stmtHistory hx.choose).length)
  else 0

theorem anyD_iff (x : Statement logInvRate) (h' : List Ev) :
    anyD B (logInvRate := logInvRate) (stmtHistory x ++ h') ↔ (stmtCert B x).D h' := by
  constructor
  · rintro ⟨x', hx', hD⟩
    obtain rfl := stmt_eq_of_prefix hx' (List.prefix_append _ _)
    simpa using hD
  · intro hD
    exact ⟨x, List.prefix_append _ _, by simpa using hD⟩

theorem anyε_eq (x : Statement logInvRate) (h' : List Ev) :
    anyε B (logInvRate := logInvRate) (stmtHistory x ++ h') = (stmtCert B x).ε h' := by
  unfold anyε
  split
  · rename_i hx
    rw [stmt_eq_of_prefix hx.choose_spec (List.prefix_append _ _)]
    simp
  · rename_i hx
    exact absurd ⟨x, List.prefix_append _ _⟩ hx

/-- A doomed history is past a root. -/
theorem anyD_split {h : List Ev} (hD : anyD B (logInvRate := logInvRate) h) :
    ∃ (x : Statement logInvRate) (h' : List Ev), h = stmtHistory x ++ h' ∧
      (stmtCert B x).D h' := by
  obtain ⟨x, ⟨h', rfl⟩, hD⟩ := hD
  exact ⟨x, h', rfl, by simpa using hD⟩

/-- **The certificate of every statement.** -/
noncomputable def anyCert : Cert (anyProgram B (logInvRate := logInvRate)) where
  D := anyD B (logInvRate := logInvRate)
  ε := anyε B (logInvRate := logInvRate)
  read := by
    intro h k e hr ha hD
    obtain ⟨x, h', rfl, hDx⟩ := anyD_split B hD
    have hax := after_stmtHistory B x
    rw [List.append_assoc, anyD_iff]
    exact (stmtCert B x).read e
      (reachable_drop hax (commits_stmtHistory x) hr h' rfl) (by rwa [after_drop hax] at ha) hDx
  grind := by
    intro h b k hr ha hD
    obtain ⟨x, h', rfl, hDx⟩ := anyD_split B hD
    have hax := after_stmtHistory B x
    rw [List.append_assoc, anyD_iff]
    exact (stmtCert B x).grind
      (reachable_drop hax (commits_stmtHistory x) hr h' rfl) (by rwa [after_drop hax] at ha) hDx
  commit := by
    intro h ht w r k word hr ha hw hD
    obtain ⟨x, h', rfl, hDx⟩ := anyD_split B hD
    have hax := after_stmtHistory B x
    rw [List.append_assoc, anyD_iff]
    exact (stmtCert B x).commit word
      (reachable_drop hax (commits_stmtHistory x) hr h' rfl) (by rwa [after_drop hax] at ha) hw hDx
  group := by
    intro h p hr hb ha hp hD
    obtain ⟨x, h', rfl, hDx⟩ := anyD_split B hD
    have hax := after_stmtHistory B x
    rw [esc_drop (h₀ := stmtHistory x) (commits_stmtHistory x) (anyD_iff B x), anyε_eq]
    exact (stmtCert B x).group (reachable_drop hax (commits_stmtHistory x) hr h' rfl)
      (boundary_drop hb) (by rwa [after_drop hax] at ha) hp hDx
  final := by
    intro h hr ha hD
    obtain ⟨x, h', rfl, hDx⟩ := anyD_split B hD
    have hax := after_stmtHistory B x
    exact (stmtCert B x).final
      (reachable_drop hax (commits_stmtHistory x) hr h' rfl) (by rwa [after_drop hax] at ha) hDx

theorem grindBits_stmt (x : Statement logInvRate) (h' : List Ev) :
    grindBits (stmtHistory x ++ h') = grindBits h' := by
  rcases List.eq_nil_or_concat h' with rfl | ⟨h'', e, rfl⟩
  · rw [List.append_nil]; exact grindBits_map_read _
  · rw [List.concat_eq_append, ← List.append_assoc]
    simp [grindBits]

/-- **The certificate's bound.** Every escape bound, discounted by the proof of work before its
group, is at most `2^-securityBits`. -/
theorem anyCert_bound (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (anyCert B (logInvRate := logInvRate)).ε h ≤
      2⁻¹ ^ securityBits := by
  by_cases hx : ∃ x : Statement logInvRate, stmtHistory x <+: h
  · obtain ⟨x, h', rfl⟩ : ∃ x h', h = stmtHistory x ++ h' := by
      obtain ⟨x, h', he⟩ := hx
      exact ⟨x, h', he.symm⟩
    show _ * anyε B (logInvRate := logInvRate) _ ≤ _
    rw [anyε_eq, grindBits_stmt]
    exact zkVerifierCert_bound _ _ _ _ _ _ _ h'
  · show _ * anyε B (logInvRate := logInvRate) _ ≤ _
    simp only [anyε, hx, ↓reduceDIte, mul_zero, zero_le]

/-! ## The verifier of every statement -/

/-- At its root the program of every statement commits to the preloaded root. -/
theorem after_root (x : Statement logInvRate) :
    (anyProgram B (logInvRate := logInvRate)).after (leanPcsSeeds.root x) =
      some (.commit (leanPcsSeeds.pre x).2.1 (leanPcsSeeds.pre x).2.2.1
        (leanPcsSeeds.pre x).2.2.2 (openProgram x
          ((oodPointAt B x.1.1 x.1.2.1.root 0).toList,
            (oodPointAt B x.1.1 x.1.2.1.root 1).toList))) :=
  (after_stmtHistory B x).trans (by rw [stmtProgram_eq_commit])

/-- The run of a statement starts at its opening. -/
theorem nodeAt_history_leanPcs (x : Statement logInvRate) (H : Bytes → Option Digest256) :
    nodeAt (anyProgram B (logInvRate := logInvRate)) (leanPcsSeeds.history H x) = openProgram x
      ((oodPointAt B x.1.1 x.1.2.1.root 0).toList,
        (oodPointAt B x.1.1 x.1.2.1.root 1).toList) := by
  simp [nodeAt, (startOk_history (rootOk_stmtHistory B x) (after_root B x) H).2]

/-! ## The doom at the root of level `0` -/

/-- **The word of the root** of level `0` under the hash answers of the cache. -/
noncomputable def rootWord (x : Statement logInvRate) (c : KeccakCalls.QueryCache) : Word :=
  extract (fun y ↦ c (.inl y)) x.1.2.1.root (code0 x.1.1).level.logDomain
    (2 ^ (code0 x.1.1).level.fold)

/-- **The doom event at the table `B`** (leanVM's `¬ Extracted`). The word of the root is
separated at the out-of-domain points of the root, and the claim is false for the table that
`(y_0, y_1)` picks from it. -/
def BadAt (x : Statement logInvRate) (c : KeccakCalls.QueryCache) : Prop :=
  (code0 x.1.1).OodSep (rowsOf (code0 x.1.1).level.fold
      (zkLaneO 0 [((code0 x.1.1).level.logDomain, 2 ^ (code0 x.1.1).level.fold,
        rootWord x c)] (code0 x.1.1).n)) (stmtPoints B x) ∧
    ∀ f, (code0 x.1.1).pick (rootWord x c) (stmtPoints B x)
      (x.1.2.1.oodValues.1, x.1.2.1.oodValues.2) = some f → ¬ (stmtClaim x).Holds f

/-- **An accepted proof with the doom event is doomed** at its start history, the root of level
`0` committed with its word. -/
theorem doomed_of_bad {x : Statement logInvRate} {π : Proof} {c : KeccakCalls.QueryCache}
    (hv : verify (fun y ↦ c (.inl y)) (fun t ↦ c (.inr t)) (leanPcsSeed x)
      [leanPcsSeeds.pre x]
      (nodeAt (anyProgram B (logInvRate := logInvRate))
        (leanPcsSeeds.history (fun y ↦ c (.inl y)) x))
      π = some true)
    (hb : BadAt B x c) : Doomed (anyCert B (logInvRate := logInvRate)) leanPcsSeeds (x, π) c := by
  obtain ⟨hsep, hx⟩ := hb
  obtain ⟨_, _, -, hxr⟩ := xrun_of_verify_from
    (leanPcsSeeds.history (fun y ↦ c (.inl y)) x) hv
  refine ⟨_, xrun_prefix _ _ _ _ _ hxr, le_rfl, boundary_append_commit _ _ _ _,
    (anyD_iff B x _).mpr ?_⟩
  exact zkVerifierCert_D x.2.1 (wellShaped_extract _ _ _ _) hsep hx

/-! ## The table in the random-oracle model -/

section Table

/-- An input of the out-of-domain points has `oodLabelLength` bytes (`oodPointsWith`). -/
def OodInput (b : Bytes) : Prop := b.length = oodLabelLength

instance : DecidablePred OodInput :=
  fun b ↦ inferInstanceAs (Decidable (b.length = oodLabelLength))

noncomputable instance : Fintype {b : Bytes // OodInput b} :=
  inferInstanceAs (Fintype (List.Vector UInt8 oodLabelLength))

variable (P : Bytes → Prop) [DecidablePred P] [Fintype {b // P b}]

/-- The cache without its `P`-part. -/
def offTable (c : KeccakCalls.QueryCache) : KeccakCalls.QueryCache :=
  .ofFn fun
    | .inl b => if P b then none else c (.inl b)
    | .inr s => c (.inr s)

omit [Fintype {b // P b}] in
theorem offTable_cacheQuery {b : Bytes} (hb : P b) (c : KeccakCalls.QueryCache)
    (u : Digest256) : offTable P (c.cacheQuery (.inl b) u) = offTable P c := by
  ext t : 1
  rcases t with b' | s
  · by_cases hb' : P b'
    · simp [offTable, hb']
    · simp only [offTable, QueryCache.ofFn_apply, hb', ↓reduceIte]
      rw [QueryCache.cacheQuery_of_ne _ _ (by rintro ⟨⟩; exact hb' hb)]
  · simp only [offTable, QueryCache.ofFn_apply]
    rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]

/-- **The random oracle with its `P`-part a table `g`** (`Common.eagerImpl`). A `P`-input is
answered from the cache if cached, else by `g`, and never cached. Every other query is the lazy
random oracle. -/
noncomputable def eagerImpl (g : {b // P b} → Digest256) :
    QueryImpl KeccakCalls (StateT KeccakCalls.QueryCache ProbComp)
  | .inl b => if h : P b then StateT.mk fun c ↦ pure ((c (.inl b)).getD (g ⟨b, h⟩), c)
    else KeccakCalls.randomOracle (.inl b)
  | .inr s => KeccakCalls.randomOracle (.inr s)

omit [Fintype {b // P b}] in
/-- **Moving a cached `P`-answer into the table** (`Common.run'_eagerImpl_cacheQuery`), the cache
kept off the `P`-part. -/
theorem map_run_eagerImpl_cacheQuery (g : {b // P b} → Digest256) (b : Bytes) (hb : P b)
    (u : Digest256) {α : Type} (Y : OracleComp KeccakCalls α) (c : KeccakCalls.QueryCache)
    (hc : c (.inl b) = none) :
    Prod.map id (offTable P) <$> (simulateQ (eagerImpl P g) Y).run (c.cacheQuery (.inl b) u) =ᵈ
      Prod.map id (offTable P) <$>
        (simulateQ (eagerImpl P (Function.update g ⟨b, hb⟩ u)) Y).run c := by
  have h := Common.map_run_simulateQ_evalDistEq_of_inv (eagerImpl P (Function.update g ⟨b, hb⟩ u))
    (eagerImpl P g) (fun c ↦ c (.inl b) = none) (fun c ↦ c.cacheQuery (.inl b) u)
    ?_ ?_ Y c hc
  · have h' := h.symm.map (Prod.map id (offTable P))
    rw [Functor.map_map] at h'
    convert h' using 2
    funext z
    obtain ⟨a, c'⟩ := z
    simp [offTable_cacheQuery P hb]
  · intro t s hsd z hz
    rcases t with b' | s'
    · simp only [eagerImpl] at hz
      split at hz
      · simp only [StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact hsd
      · next hb' =>
        rcases Common.mem_support_randomOracle_run hz with h | ⟨v, h⟩
        · rw [h]; exact hsd
        · rw [h, QueryCache.cacheQuery_of_ne _ _ (by rintro ⟨⟩; exact hb' hb)]; exact hsd
    · rcases Common.mem_support_randomOracle_run hz with h | ⟨v, h⟩
      · rw [h]; exact hsd
      · rw [h, QueryCache.cacheQuery_of_ne _ _ (by simp)]; exact hsd
  · intro t s hsd
    rcases t with b' | s'
    · simp only [eagerImpl]
      split
      · next hb' =>
        simp only [StateT.run_mk, map_pure, Prod.map_apply, id_eq]
        by_cases hbb : b' = b
        · subst hbb
          simp [hsd]
        · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hbb)]
          have : (⟨b', hb'⟩ : {b // P b}) ≠ ⟨b, hb⟩ := fun h ↦ hbb (congrArg Subtype.val h)
          simp [Function.update_of_ne this]
      · next hb' =>
        exact (Common.randomOracle_run_comm (O := KeccakCalls) (.inl b') (.inl b)
          (by rintro ⟨⟩; exact hb' hb) s u) ▸ EvalDistEq.rfl
    · exact (Common.randomOracle_run_comm (O := KeccakCalls) (.inr s') (.inl b) (by simp) s u) ▸
        EvalDistEq.rfl

/-- **Eager sampling of the `P`-part of the random oracle**
(`Common.run'_romImpl_evalDistEq_eager`), the output and the cache off the `P`-part kept. -/
theorem map_run_randomOracle_evalDistEq_eager {α : Type} (X : OracleComp KeccakCalls α)
    (c : KeccakCalls.QueryCache) :
    Prod.map id (offTable P) <$> (simulateQ KeccakCalls.randomOracle X).run c =ᵈ
      (($ᵗ ({b // P b} → Digest256) : ProbComp _) >>= fun g ↦
        Prod.map id (offTable P) <$> (simulateQ (eagerImpl P g) X).run c) := by
  induction X using OracleComp.inductionOn generalizing c with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    exact (EvalDistEq.bind_const _ _).symm
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
    rcases t with b | s
    · by_cases hb : P b
      · have h1 : ∀ g, (eagerImpl P g (.inl b)).run c =
            pure ((c (.inl b)).getD (g ⟨b, hb⟩), c) := fun g ↦ by simp [eagerImpl, hb]
        simp only [h1, pure_bind]
        rw [randomOracle.run_eq]
        rcases hc : c (.inl b) with _ | v
        · simp only [bind_assoc, pure_bind, Option.getD_none]
          let ψ : ({b // P b} → Digest256) → ProbComp (α × KeccakCalls.QueryCache) := fun g ↦
            Prod.map id (offTable P) <$> (simulateQ (eagerImpl P g) (k (g ⟨b, hb⟩))).run c
          refine (EvalDistEq.bind_right _ fun u ↦ (ih u _).trans (EvalDistEq.bind_right _
            fun g ↦ map_run_eagerImpl_cacheQuery P g b hb u (k u) c hc)).trans ?_
          have h2 : ∀ (u : Digest256) (g : {b // P b} → Digest256),
              Prod.map id (offTable P) <$>
                (simulateQ (eagerImpl P (Function.update g ⟨b, hb⟩ u)) (k u)).run c =
                ψ (Function.update g ⟨b, hb⟩ u) := fun u g ↦ by simp [ψ]
          simp only [h2]
          exact Common.uniform_update_evalDistEq P ⟨b, hb⟩ ψ
        · simp only [pure_bind, Option.getD_some]
          exact ih v c
      · have h1 : ∀ g, eagerImpl P g (.inl b) = KeccakCalls.randomOracle (.inl b) :=
          fun g ↦ by simp [eagerImpl, hb]
        simp only [h1]
        exact Common.common_step_evalDistEq P ((KeccakCalls.randomOracle (.inl b)).run c) _ _
          fun a ↦ ih a.1 a.2
    · exact Common.common_step_evalDistEq P ((KeccakCalls.randomOracle (.inr s)).run c) _ _
        fun a ↦ ih a.1 a.2

/-- **The table as an adversary's oracle.** A `P`-input is answered by `g`, every other query is
passed on. -/
def tableImpl (g : {b // P b} → Digest256) : QueryImpl KeccakCalls (OracleComp KeccakCalls)
  | .inl b => if h : P b then pure (g ⟨b, h⟩) else callKeccak256 b
  | .inr s => callKeccakF1600 s

omit [Fintype {b // P b}] in
/-- **The tabled computation makes at most the queries of the computation.** -/
theorem isTotalQueryBound_tableImpl (g : {b // P b} → Digest256) {α : Type} :
    ∀ {X : OracleComp KeccakCalls α} {Q : ℕ}, IsTotalQueryBound X Q →
      IsTotalQueryBound (simulateQ (tableImpl P g) X) Q := by
  intro X
  induction X using OracleComp.inductionOn with
  | pure a => intro Q _; trivial
  | query_bind t k ih =>
    intro Q hX
    obtain ⟨hQ, hk⟩ := isTotalQueryBound_query_bind_iff.mp hX
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    rcases t with b | s
    · by_cases hb : P b
      · simp only [tableImpl, hb, ↓reduceDIte, pure_bind]
        exact (ih _ (hk _)).mono (by omega)
      · simp only [tableImpl, hb, ↓reduceDIte, callKeccak256]
        exact isTotalQueryBound_query_bind_iff.mpr ⟨hQ, fun u ↦ ih u (hk u)⟩
    · exact isTotalQueryBound_query_bind_iff.mpr ⟨hQ, fun u ↦ ih u (hk u)⟩

/-- The log without its hash entries at `P`-inputs (`offTable`'s). -/
def offLog (ℓ : Log) : Log :=
  ℓ.filter fun e ↦ match e with
    | .inl p => !decide (P p.1)
    | .inr _ => true

omit [Fintype {b // P b}] in
theorem offLog_append (ℓ ℓ' : Log) : offLog P (ℓ ++ ℓ') = offLog P ℓ ++ offLog P ℓ' :=
  List.filter_append ..

omit [Fintype {b // P b}] in
theorem offLog_inl {b : Bytes} (hb : P b) (u : Digest256) : offLog P [.inl (b, u)] = [] := by
  simp [offLog, hb]

omit [Fintype {b // P b}] in
theorem offLog_inl_of_not {b : Bytes} (hb : ¬ P b) (u : Digest256) :
    offLog P [.inl (b, u)] = [.inl (b, u)] := by
  simp [offLog, hb]

omit [Fintype {b // P b}] in
theorem offLog_inr (p : KeccakState × KeccakState) : offLog P [.inr p] = [.inr p] := rfl

omit [Fintype {b // P b}] in
theorem rightOf_offLog (ℓ : Log) : rightOf (offLog P ℓ) = rightOf ℓ := by
  induction ℓ with
  | nil => rfl
  | cons e ℓ ih =>
    rw [← List.singleton_append, offLog_append, rightOf_append, rightOf_append, ih]
    rcases e with ⟨b, u⟩ | p
    · by_cases hb : P b <;> simp [offLog_inl, offLog_inl_of_not, hb]
    · rfl

omit [Fintype {b // P b}] in
theorem leftOf_offLog_sublist (ℓ : Log) : (leftOf (offLog P ℓ)).Sublist (leftOf ℓ) := by
  induction ℓ with
  | nil => exact List.Sublist.slnil
  | cons e ℓ ih =>
    rw [← List.singleton_append, offLog_append, leftOf_append, leftOf_append]
    rcases e with ⟨b, u⟩ | p
    · by_cases hb : P b
      · rw [offLog_inl P hb, leftOf_nil, List.nil_append]
        exact ih.trans (List.sublist_append_right _ _)
      · rw [offLog_inl_of_not P hb]
        exact ih.cons_cons _
    · rw [offLog_inr]
      exact ih

omit [Fintype {b // P b}] in
theorem lookH_offLog (ℓ : Log) (x : Bytes) :
    lookH (offLog P ℓ) x = if P x then none else lookH ℓ x := by
  induction ℓ with
  | nil => simp [offLog]
  | cons e ℓ ih =>
    rw [← List.singleton_append, offLog_append]
    simp only [lookH, lookL_append] at ih ⊢
    rcases e with ⟨b, u⟩ | p
    · by_cases hb : P b
      · rw [offLog_inl P hb, lookL_nil, Option.none_or, ih, lookL_inl]
        by_cases hbx : b = x
        · subst hbx; simp [hb]
        · simp [hbx]
      · rw [offLog_inl_of_not P hb, ih, lookL_inl]
        by_cases hbx : b = x
        · subst hbx; simp [hb]
        · simp [hbx]
    · rw [offLog_inr, lookL_inr, Option.none_or, Option.none_or, ih]

omit [Fintype {b // P b}] in
/-- The cache of the log off `P` is the cache off `P`. -/
theorem cacheOf_offLog (ℓ : Log) : cacheOf (offLog P ℓ) = offTable P (cacheOf ℓ) := by
  refine QueryCache.ext fun t ↦ ?_
  rcases t with x | s
  · change lookH (offLog P ℓ) x = _
    rw [lookH_offLog]
    by_cases hx : P x
    · simp [offTable, hx]
    · simp [offTable, hx]; rfl
  · change lookR (offLog P ℓ) s = lookR ℓ s
    rw [lookR, lookR, rightOf_offLog]

omit [Fintype {b // P b}] in
/-- An entry off `P` keeps a `P`-input unanswered. -/
theorem lookH_append_eq_none {s : Log} {e : Entry} (he : offLog P [e] = [e]) {b : Bytes}
    (hb : P b) (hs : lookH s b = none) : lookH (s ++ [e]) b = none := by
  have h1 : lookH [e] b = none := by
    rw [← he, lookH_offLog]
    simp [hb]
  simp only [lookH, lookL_append] at hs h1 ⊢
  rw [hs, h1]
  rfl

section Fail

variable {X Y : Type} {σ₁ : Seeds X} {σ₂ : Seeds Y}

omit [Fintype {b // P b}] in
/-- A fresh entry that fails after a log fails after a log with more hash entries, the same
permutation entries, and more offsets. -/
theorem badEntry_mono (ho : σ₁.offs ⊆ σ₂.offs) {ℓ₁ ℓ₂ : Log}
    (hl : (leftOf ℓ₁).Sublist (leftOf ℓ₂)) (hr : rightOf ℓ₁ = rightOf ℓ₂) {e : Entry}
    (h : BadEntry σ₁ ℓ₁ e) : BadEntry σ₂ ℓ₂ e := by
  rcases e with ⟨x, u⟩ | ⟨s, u⟩
  · have hR : ∀ t, RootOf ℓ₁ t u ↔ RootOf ℓ₂ t u := fun t ↦ by
      simp only [RootOf, straddleRoot, predIn, hr]
    rcases h with h | ⟨y, hy, o, ho', hc⟩ | ⟨t, ht, h⟩
    · exact .inl ((hl.map Prod.snd).subset h)
    · refine .inr (.inl ⟨y, ?_, o, ?_, hc⟩)
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ ((hl.map Prod.fst).subset hy)
      · rcases List.mem_cons.mp ho' with rfl | ho'
        · exact List.mem_cons_self
        rcases List.mem_cons.mp ho' with rfl | ho'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ho ho'))
    · refine .inr (.inr ⟨t, ?_, ?_⟩)
      · rwa [fIns, ← hr]
      · unfold RefOf at h ⊢
        split at h
        · simp only [‹capOf t = 0›, ↓reduceIte]
          exact h
        · simp only [‹¬capOf t = 0›, ↓reduceIte]
          exact (hR t).mp h
  · simpa only [BadEntry, BadF, fOuts, fIns, hr] using h

omit [Fintype {b // P b}] in
/-- **A log fails if its part off `P` fails**, with more offsets. -/
theorem fail_of_offLog (ho : σ₁.offs ⊆ σ₂.offs) {ℓ : Log} (h : Fail σ₁ (offLog P ℓ)) :
    Fail σ₂ ℓ := by
  induction ℓ using List.reverseRecOn with
  | nil => exact absurd h (not_fail_nil σ₁)
  | append_singleton ℓ e ih =>
    rw [fail_append]
    rw [offLog_append] at h
    have hcases : offLog P [e] = [] ∨ offLog P [e] = [e] := by
      rcases e with ⟨b, u⟩ | p
      · by_cases hb : P b
        · exact .inl (offLog_inl P hb u)
        · exact .inr (offLog_inl_of_not P hb u)
      · exact .inr (offLog_inr P p)
    rcases hcases with he | he
    · rw [he, List.append_nil] at h
      exact .inl (ih h)
    · rw [he, fail_append] at h
      exact h.imp ih (badEntry_mono ho (leftOf_offLog_sublist P ℓ) (rightOf_offLog P ℓ))

end Fail

/-- **The logged random oracle with its `P`-part a table `g`** (`eagerImpl`'s). A `P`-input is
answered from the log if logged, else by `g`, and never logged. -/
noncomputable def eagerLog (g : {b // P b} → Digest256) :
    QueryImpl KeccakCalls (StateT Log ProbComp)
  | .inl b => if h : P b then StateT.mk fun ℓ ↦ pure ((lookH ℓ b).getD (g ⟨b, h⟩), ℓ)
    else loggedRO (.inl b)
  | .inr s => loggedRO (.inr s)

omit [Fintype {b // P b}] in
/-- A map of logs that keeps the answer at `t` and commutes with recording at `t` commutes with
the logged random oracle at `t`. -/
theorem map_run_loggedRO_of {f : Log → Log} {t : Bytes ⊕ KeccakState} {s : Log}
    (hl : logLookup (f s) t = logLookup s t) (hr : ∀ u, logRecord (f s) t u = f (logRecord s t u)) :
    Prod.map id f <$> (loggedRO t).run s = (loggedRO t).run (f s) := by
  simp only [loggedRO, StateT.run_mk, hl]
  split <;> simp [hr]

omit [Fintype {b // P b}] in
/-- A query of `eagerLog` keeps the log or appends an entry off `P`. -/
theorem mem_support_eagerLog {g : {b // P b} → Digest256} {t : Bytes ⊕ KeccakState} {s : Log}
    {z : KeccakCalls.Range t × Log} (hz : z ∈ support ((eagerLog P g t).run s)) :
    z.2 = s ∨ ∃ e, z.2 = s ++ [e] ∧ offLog P [e] = [e] := by
  rcases t with x | t
  · by_cases hx : P x
    · simp only [eagerLog, hx, ↓reduceDIte, StateT.run_mk, support_pure,
        Set.mem_singleton_iff] at hz
      exact .inl (hz ▸ rfl)
    · simp only [eagerLog, hx, ↓reduceDIte, loggedRO, StateT.run_mk] at hz
      split at hz
      · simp only [support_pure, Set.mem_singleton_iff] at hz
        exact .inl (hz ▸ rfl)
      · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
        obtain ⟨v, -, rfl⟩ := hz
        exact .inr ⟨_, rfl, offLog_inl_of_not P hx _⟩
  · simp only [eagerLog, loggedRO, StateT.run_mk] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      exact .inl (hz ▸ rfl)
    · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
      obtain ⟨v, -, rfl⟩ := hz
      exact .inr ⟨_, rfl, offLog_inr P _⟩

omit [Fintype {b // P b}] in
/-- **Moving a logged `P`-answer into the table** (`map_run_eagerImpl_cacheQuery`'s), the log
kept off the `P`-part. -/
theorem map_run_eagerLog_append (g : {b // P b} → Digest256) {b : Bytes} (hb : P b)
    (u : Digest256) {α : Type} (Y : OracleComp KeccakCalls α) (ℓ : Log) (hℓ : lookH ℓ b = none) :
    Prod.map id (offLog P) <$> (simulateQ (eagerLog P g) Y).run (ℓ ++ [.inl (b, u)]) =ᵈ
      Prod.map id (offLog P) <$>
        (simulateQ (eagerLog P (Function.update g ⟨b, hb⟩ u)) Y).run ℓ := by
  set k := ℓ.length
  let ins : Log → Log := fun s ↦ s.take k ++ [.inl (b, u)] ++ s.drop k
  have hins : ∀ s, offLog P (ins s) = offLog P s := fun s ↦ by
    simp only [ins, offLog_append, offLog_inl P hb, List.append_nil]
    rw [← offLog_append, List.take_append_drop]
  have hlook : ∀ s : Log, lookH s b = none → ∀ x, lookH (ins s) x =
      if b = x then some u else lookH s x := fun s hs x ↦ by
    rw [← List.take_append_drop k s, lookH, lookL_append, Option.or_eq_none_iff] at hs
    conv_rhs => rw [← List.take_append_drop k s]
    simp only [ins, lookH, lookL_append, lookL_inl]
    split_ifs with hbx
    · subst hbx; simp [hs.1]
    · simp
  have hrec : ∀ s : Log, k ≤ s.length → ∀ e : Entry, ins (s ++ [e]) = ins s ++ [e] :=
    fun s hs e ↦ by simp [ins, List.take_append_of_le_length hs, List.drop_append_of_le_length hs]
  have h := Common.map_run_simulateQ_evalDistEq_of_inv (eagerLog P (Function.update g ⟨b, hb⟩ u))
    (eagerLog P g) (fun s ↦ k ≤ s.length ∧ lookH s b = none) ins ?_ ?_ Y ℓ ⟨le_rfl, hℓ⟩
  · have hℓ' : ins ℓ = ℓ ++ [.inl (b, u)] := by simp [ins, k]
    rw [hℓ'] at h
    have h' := h.symm.map (Prod.map id (offLog P))
    rw [Functor.map_map] at h'
    convert h' using 2
    funext z
    simp only [Prod.map, id_eq, hins]
  · intro t s hs z hz
    rcases mem_support_eagerLog P hz with h | ⟨e, h, he⟩
    · exact h ▸ hs
    · rw [h]
      exact ⟨by simp only [List.length_append]; omega, lookH_append_eq_none P he hb hs.2⟩
  · intro t s hs
    rcases t with x | t
    · by_cases hx : P x
      · have ha : (lookH s x).getD (Function.update g ⟨b, hb⟩ u ⟨x, hx⟩) =
            (lookH (ins s) x).getD (g ⟨x, hx⟩) := by
          rw [hlook s hs.2 x]
          split_ifs with hbx
          · subst hbx; simp [hs.2]
          · rw [Function.update_of_ne fun h ↦ hbx (congrArg Subtype.val h).symm]
        simp only [eagerLog, hx, ↓reduceDIte, StateT.run_mk, map_pure, Prod.map_apply, id_eq, ha]
        exact EvalDistEq.rfl
      · simp only [eagerLog, hx, ↓reduceDIte]
        rw [map_run_loggedRO_of (by
          change lookH (ins s) x = lookH s x
          rw [hlook s hs.2 x]
          exact ite_eq_right_iff.2 fun h ↦ absurd (h ▸ hb) hx) fun v ↦ (hrec s hs.1 _).symm]
    · change Prod.map id ins <$> (loggedRO (.inr t)).run s =ᵈ (loggedRO (.inr t)).run (ins s)
      rw [map_run_loggedRO_of (by
        change lookR (ins s) t = lookR s t
        simp only [ins, lookR_append, lookR_inl, Option.or_none]
        rw [← lookR_append, List.take_append_drop]) fun v ↦ (hrec s hs.1 _).symm]

/-- **Eager sampling of the `P`-part of the logged random oracle**
(`map_run_randomOracle_evalDistEq_eager`'s), the output and the log off the `P`-part kept. -/
theorem map_run_loggedRO_evalDistEq_eager {α : Type} (X : OracleComp KeccakCalls α) (ℓ : Log) :
    Prod.map id (offLog P) <$> (simulateQ loggedRO X).run ℓ =ᵈ
      (($ᵗ ({b // P b} → Digest256) : ProbComp _) >>= fun g ↦
        Prod.map id (offLog P) <$> (simulateQ (eagerLog P g) X).run ℓ) := by
  induction X using OracleComp.inductionOn generalizing ℓ with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    exact (EvalDistEq.bind_const _ _).symm
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
    rcases t with b | s
    · by_cases hb : P b
      · have h1 : ∀ g, (eagerLog P g (.inl b)).run ℓ = pure ((lookH ℓ b).getD (g ⟨b, hb⟩), ℓ) :=
          fun g ↦ by simp [eagerLog, hb]
        simp only [h1, pure_bind]
        rcases hc : lookH ℓ b with _ | v
        · have h2 : (loggedRO (.inl b)).run ℓ =
              ($ᵗ Digest256 >>= fun u ↦ pure (u, ℓ ++ [.inl (b, u)]) : ProbComp _) := by
            simp only [loggedRO, StateT.run_mk]
            rw [show logLookup ℓ (.inl b) = none from hc]
            rfl
          simp only [h2, bind_assoc, pure_bind, Option.getD_none]
          let ψ : ({b // P b} → Digest256) → ProbComp (α × Log) := fun g ↦
            Prod.map id (offLog P) <$> (simulateQ (eagerLog P g) (k (g ⟨b, hb⟩))).run ℓ
          refine (EvalDistEq.bind_right _ fun u ↦ (ih u _).trans (EvalDistEq.bind_right _
            fun g ↦ map_run_eagerLog_append P g hb u (k u) ℓ hc)).trans ?_
          have h3 : ∀ (u : Digest256) (g : {b // P b} → Digest256),
              Prod.map id (offLog P) <$>
                (simulateQ (eagerLog P (Function.update g ⟨b, hb⟩ u)) (k u)).run ℓ =
                ψ (Function.update g ⟨b, hb⟩ u) := fun u g ↦ by simp [ψ]
          simp only [h3]
          exact Common.uniform_update_evalDistEq P ⟨b, hb⟩ ψ
        · have h2 : (loggedRO (.inl b)).run ℓ = (pure (v, ℓ) : ProbComp _) := by
            simp only [loggedRO, StateT.run_mk]
            rw [show logLookup ℓ (.inl b) = some v from hc]
          simp only [h2, pure_bind, Option.getD_some]
          exact ih v ℓ
      · have h1 : ∀ g, eagerLog P g (.inl b) = loggedRO (.inl b) := fun g ↦ by simp [eagerLog, hb]
        simp only [h1]
        exact Common.common_step_evalDistEq P ((loggedRO (.inl b)).run ℓ) _ _
          fun a ↦ ih a.1 a.2
    · exact Common.common_step_evalDistEq P ((loggedRO (.inr s)).run ℓ) _ _ fun a ↦ ih a.1 a.2

omit [Fintype {b // P b}] in
/-- **The eager run is the logged run of the tabled computation**, from a log with no
`P`-entry. -/
theorem run_eagerLog_eq (g : {b // P b} → Digest256) {α : Type} (X : OracleComp KeccakCalls α)
    (ℓ : Log) (hℓ : ∀ b, P b → lookH ℓ b = none) :
    (simulateQ (eagerLog P g) X).run ℓ =
      (simulateQ loggedRO (simulateQ (tableImpl P g) X)).run ℓ := by
  induction X using OracleComp.inductionOn generalizing ℓ with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind]
    have hrec : ∀ z ∈ support ((eagerLog P g t).run ℓ), ∀ b, P b → lookH z.2 b = none :=
      fun z hz b hb ↦ by
        rcases mem_support_eagerLog P hz with h | ⟨e, h, he⟩
        · rw [h]; exact hℓ b hb
        · rw [h]
          exact lookH_append_eq_none P he hb (hℓ b hb)
    rcases t with b | s
    · by_cases hb : P b
      · simp [eagerLog, tableImpl, hb, hℓ b hb, ih _ ℓ hℓ]
      · simp only [tableImpl, hb, ↓reduceDIte, callKeccak256, simulateQ_query,
          OracleQuery.input_query, OracleQuery.cont_query, id_map]
        have he : eagerLog P g (.inl b) = loggedRO (.inl b) := by simp [eagerLog, hb]
        rw [← he]
        exact bind_congr_of_forall_mem_support _ fun z hz ↦ ih z.1 z.2 (hrec z hz)
    · simp only [tableImpl, callKeccakF1600, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map]
      exact bind_congr_of_forall_mem_support _ fun z hz ↦ ih z.1 z.2 (hrec z hz)

omit [Fintype {b // P b}] in
/-- The eager run from a log off `P` stays off `P`. -/
theorem map_offLog_run_eagerLog (g : {b // P b} → Digest256) {α : Type}
    (X : OracleComp KeccakCalls α) (ℓ : Log) (hℓ : offLog P ℓ = ℓ) :
    Prod.map id (offLog P) <$> (simulateQ (eagerLog P g) X).run ℓ =ᵈ
      (simulateQ (eagerLog P g) X).run ℓ := by
  have hoff : ∀ t s, offLog P s = s → ∀ z ∈ support ((eagerLog P g t).run s), offLog P z.2 = z.2 :=
    fun t s hs z hz ↦ by
      rcases mem_support_eagerLog P hz with h | ⟨e, h, he⟩
      · rw [h, hs]
      · rw [h, offLog_append, hs, he]
  have h := Common.map_run_simulateQ_evalDistEq_of_inv (eagerLog P g) (eagerLog P g)
    (fun s ↦ offLog P s = s) (offLog P) (fun t s hs z hz ↦ hoff t s hs z hz) (fun t s hs ↦ ?_) X
    ℓ hℓ
  · rwa [hℓ] at h
  · rw [hs]
    conv_rhs => rw [← bind_pure ((eagerLog P g t).run s)]
    rw [map_eq_bind_pure_comp, bind_congr_of_forall_mem_support _ fun z hz ↦ by
      rw [Function.comp_apply, Prod.map_apply, id_eq, hoff t s hs z hz]]

/-- **A bound at every table holds for the logged random oracle.** An event of the output and the
log that has probability at most `ε` in the logged run of the computation tabled at every `g` has
probability at most `ε`, read off `P`, in its logged run. -/
theorem prEvent_le_of_forall_table_log {α : Type} (X : OracleComp KeccakCalls α)
    (ev : α → Log → Prop) {ε : ℝ≥0∞}
    (h : ∀ g, Pr{let z ← (simulateQ loggedRO (simulateQ (tableImpl P g) X)).run []}[
      ev z.1 z.2] ≤ ε) :
    Pr{let z ← (simulateQ loggedRO X).run []}[ev z.1 (offLog P z.2)] ≤ ε := by
  have he := (map_run_loggedRO_evalDistEq_eager P X []).prEvent_eq (fun z ↦ ev z.1 z.2)
  rw [prEvent_map] at he
  refine (le_of_eq he).trans (prEvent_bind_le_of_forall_le _ _ _ fun g ↦ ?_)
  rw [(map_offLog_run_eagerLog P g X [] rfl).prEvent_eq, run_eagerLog_eq P g X [] fun _ _ ↦ rfl]
  exact h g

end Table

end

end LeanPcs.Sound
