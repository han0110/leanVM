module

public import LeanPcs.Model.ProverEq
public import LeanPcs.Model.Glued
import LeanPcs.Bridge.Steps
import LeanPcs.Sound.Chain
import Common.Log2Ceil
import Common.Probability
import LeanVM.Guest.Value.Bits
import LeanVM.Protocol.EndToEnd.Front.LayoutArith
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.Protocol.Whir.SubspaceAt
import LeanVM.ToMathlib.List

/-!
# The verifier of the statement against the whole-vector verifier

The verifier of the statement (`Spec/Schemes/LeanPcsVerifier.lean`) and the whole-vector verifier
(`LeanPcs/Model/Verifier.lean`) read the same proof items in the same order and make the same
checks. They hold the weights in two forms: the statement keeps the glued claims, the weight on the
cells after the main cells and the deferred query weight on the aux cells (`WhirState`), the model
keeps the whole weight of each lane (`Claim`, `Folded`).

* `roundsState`, `switchState`: the states that `sumcheckRounds` and `codeSwitch` return, as
  functions of the values that the program reads and samples.
* `FoldRel`: after the rounds of a level, the state of the statement holds the claim of the model,
  the cells of the folded weight after the main cells, and, as its running weight (`runW`), the
  multilinear extension of the main cells.
* `Agrees`: before the rounds, for each `α`, the state after the rounds is in `FoldRel` with the
  model's folded weight.
* `agrees_input`: level `0` agrees (`mle_foldedWeight`, `foldedWeight_drop`, `runW_inputState`).
* `agrees_switch`: the next level agrees after a code switch (`SwitchAgrees`): the claim
  (`switchState_claim`), the aux cells (`switch_aux`) and the running weight (`runW_switchState`).
* `baseCase_eq`, `whirLevels_agree`, `whirAgrees`: the programs are equal, by induction on the
  levels, with the lengths of what a program reads (`lift_bind_congr`).
* `bind_oodPointsWith_congr`, `verifierAgrees`: the verdicts on bytes are equal in each lawful
  monad, as the out-of-domain points have `n` coordinates.
* `zeroKnowledgeRealExperiment_eq`, `completenessExperiment_eq`: the experiments of the statement
  are those of the model (`honestCommit_eq`, `honestOpen_eq`), with the verdict of the
  completeness experiment from `verifierAgrees`.
-/

@[expose] public section

namespace LeanPcs.Model

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open LeanVM.Protocol.Compile LeanVM.Semantics LeanVM.Protocol.KeccakHash
open Finset
open LeanVM.Protocol.Whir.Sound (sumE_eq_sum)
open LeanVM.Protocol.KeccakGkr (sum_map_range)

/-! ## Programs under the values they return -/

/-- **Two continuations that agree on each value a stock program returns** make one program after
its lift. -/
private theorem lift_bind_congr {A B : Type} {P : A → Prop} {p : VerifierProgram A}
    (hp : Claims.AllRet p P) {f g : A → PcsProgram B} (h : ∀ a, P a → f a = g a) :
    (PcsProgram.lift p).bind f = (PcsProgram.lift p).bind g := by
  induction hp with
  | ret ha => exact h _ ha
  | fail => rfl
  | read _ ih => exact congrArg PcsProgram.read (funext ih)
  | sample _ ih => exact congrArg PcsProgram.sample (funext ih)
  | grind _ ih => exact congrArg (PcsProgram.grind _) ih
  | commit _ ih => exact congrArg (PcsProgram.commit _ _ _) ih
  | query _ ih => exact congrArg (PcsProgram.query _ _ _) (funext ih)

/-- `sampleChallenges n` returns `n` challenges. -/
private theorem allRet_sampleChallenges : ∀ n : Nat,
    Claims.AllRet (VerifierProgram.sampleChallenges n) fun xs ↦ xs.length = n
  | 0 => .ret rfl
  | n + 1 => by
    simp only [VerifierProgram.sampleChallenges, VerifierProgram.bind_eq,
      VerifierProgram.pure_eq]
    exact Claims.AllRet.bind (fun _ _ ↦ Claims.AllRet.bind (fun xs hxs ↦ .ret (by simp [hxs])) _
      (allRet_sampleChallenges n)) _ (Claims.allRet_true _)

/-- A sumcheck returns one challenge for each round. -/
private theorem allRet_sumcheck (count : Nat) : ∀ (equalities : List (Option E)) (claim : E),
    Claims.AllRet (sumcheck claim count equalities) fun r ↦ r.1.length = equalities.length
  | [], _ => .ret rfl
  | _ :: equalities, claim => by
    simp only [sumcheck, VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    refine Claims.AllRet.bind (fun _ _ ↦ Claims.AllRet.bind (fun _ _ ↦ Claims.AllRet.bind
      (fun r hr ↦ ?_) _ (allRet_sumcheck count equalities _)) _ (Claims.allRet_true _)) _
      (Claims.allRet_true _)
    obtain ⟨point, final⟩ := r
    exact .ret (by simpa using hr)

/-! ## The states of the steps -/

/-- **The state after the rounds of a level**, which `sumcheckRounds` returns: the claim `μ'`, the
challenges `α` appended, each glued scalar times `ε`, and on the cells `[r̄ | s̄ | v̄]` the zero
seed weight, the mask weight `sl_U(α, m)` and `ε` times the aux weight folded at `α`. -/
private def roundsState (level : Level) (s : WhirState) (epsilon : E) (alphas : List E)
    (claim : E) :
    WhirState :=
  let lanes := 2 ^ level.fold
  let eqs := eqKernel alphas
  let carried := (List.range level.auxLen).map fun h ↦
    dot eqs ((s.auxWeight.drop (h * lanes)).take lanes)
  let foldedQueryWeight := match s.auxQueryWeight with
    | some auxQueryWeight => auxQueryWeight alphas eqs
    | none => List.replicate level.auxLen 0
  let aux := List.zipWith (· + ·) carried foldedQueryWeight
  { claim := claim
    alphas := s.alphas ++ alphas
    glued := s.glued.map fun glued ↦ { glued with scalar := epsilon * glued.scalar }
    auxWeight := List.replicate level.seedLen 0 ++ maskWeight level.maskLen (sumE alphas) ++
      aux.map (epsilon * ·)
    auxQueryWeight := none }

/-- `sumcheckRounds` reads `μ̃`, samples `ε`, runs the sumcheck and returns `eqKernel α` and
`roundsState`. -/
private theorem sumcheckRounds_eq (level : Level) (stateOf : E → WhirState) :
    sumcheckRounds level stateOf =
      (PcsProgram.lift VerifierProgram.readScalar).bind fun maskSum ↦
      (PcsProgram.lift VerifierProgram.sampleChallenge).bind fun epsilon ↦
      (PcsProgram.lift (sumcheck (maskSum + epsilon * (stateOf epsilon).claim) 3
        (List.replicate level.fold none))).bind fun r ↦
      PcsProgram.ret (eqKernel r.1, roundsState level (stateOf epsilon) epsilon r.1 r.2) :=
  rfl

/-- The rounds of the model read `μ̃`, sample `ε`, run the sumcheck and return the folded
weight. -/
private theorem rounds_eq (level : Level) (claimOf : E → Claim) :
    rounds level claimOf =
      (PcsProgram.lift VerifierProgram.readScalar).bind fun maskSum ↦
      (PcsProgram.lift VerifierProgram.sampleChallenge).bind fun epsilon ↦
      (PcsProgram.lift (sumcheck (maskSum + epsilon * (claimOf epsilon).value) 3
        (List.replicate level.fold none))).bind fun r ↦
      PcsProgram.ret ⟨r.1, r.2, foldedWeight level (claimOf epsilon) epsilon r.1⟩ :=
  rfl

/-- **The state after the code switch** from `level`, which `codeSwitch` returns, from the
out-of-domain point and value, the pad weights `β`, the queries, `λ` and the opened leaves. -/
private def switchState (index : Nat) (level : Level) (eqs : List E) (s : WhirState)
    (oodPoint betas : List E) (oodValue : E) (queries : List Nat) (lam : E)
    (leaves : List (List K)) : WhirState :=
  let queryWeights := powers lam queries.length
  let whats := queries.map (subspaceAtLeaf level)
  let lanesOf : List K → List E := fun leaf ↦ if index = 0 then leaf.map ofK else extRow leaf
  let batched := sumE (List.zipWith (fun leaf queryWeight ↦
    queryWeight * dot eqs (lanesOf leaf)) leaves queryWeights)
  let oodWeight := fun point ↦
    eqEval oodPoint (point ++ List.replicate (level.logLaneLen - level.mainVars) 0)
  { s with
    claim := s.claim + lam * oodValue + lam * lam * batched
    glued := s.glued ++ [⟨lam, s.alphas.length, oodWeight⟩,
      ⟨lam * lam, s.alphas.length, inducedWeight level.seedMaskLen whats queryWeights⟩]
    auxWeight := List.zipWith (· + ·) s.auxWeight (carriedOodWeight level oodPoint lam) ++
      betas.map (lam * ·)
    auxQueryWeight := some fun alphas eqs ↦
      (inducedAuxWeight level whats queryWeights alphas eqs).map (lam * lam * ·) }

/-- **The claim after the code switch of the model** from `level` to `next`. -/
private def switchClaim (index : Nat) (level next : Level) (f : Folded) (oodPoint betas : List E)
    (oodValue : E) (queries : List Nat) (lam : E) (leaves : List (List K)) : Claim :=
  let folds := leaves.map fun leaf ↦ dot (eqKernel f.gammas) (leafLanes index leaf)
  ⟨f.value + lam * oodValue + dot (powersFrom (lam * lam) lam queries.length) folds,
    laneWeights next (messageWeight level f.weight oodPoint betas lam queries)⟩

/-- `codeSwitch` returns `switchState` and `β`. -/
private theorem codeSwitch_eq_switchState (index : Nat) (level next : Level) (eqs : List E)
    (s : WhirState) :
    LeanPcs.codeSwitch index level next eqs s =
      (PcsProgram.lift (VerifierProgram.readCommitment next.logDomain (3 * 2 ^ next.fold)
        (3 * 2 ^ next.fold))).bind fun _ ↦
      (PcsProgram.lift (VerifierProgram.sampleChallenges level.logLaneLen)).bind fun oodPoint ↦
      (PcsProgram.lift (VerifierProgram.sampleChallenges level.padLen)).bind fun betas ↦
      (PcsProgram.lift VerifierProgram.readScalar).bind fun oodValue ↦
      (PcsProgram.lift (VerifierProgram.grindProofOfWork Whir.queryGrindingBits)).bind fun _ ↦
      (PcsProgram.lift (sampleQueries level.logDomain level.queries)).bind fun queries ↦
      (PcsProgram.lift VerifierProgram.sampleChallenge).bind fun lam ↦
      (PcsProgram.lift (VerifierProgram.queryOpenings index queries)).bind fun leaves ↦
      PcsProgram.ret
        (switchState index level eqs s oodPoint betas oodValue queries lam leaves, betas) :=
  rfl

/-- The code switch of the model returns `switchClaim` and `β`. -/
private theorem codeSwitch_eq_switchClaim (index : Nat) (level next : Level) (f : Folded) :
    Model.codeSwitch index level next f =
      (PcsProgram.lift (VerifierProgram.readCommitment next.logDomain (3 * 2 ^ next.fold)
        (3 * 2 ^ next.fold))).bind fun _ ↦
      (PcsProgram.lift (VerifierProgram.sampleChallenges level.logLaneLen)).bind fun oodPoint ↦
      (PcsProgram.lift (VerifierProgram.sampleChallenges level.padLen)).bind fun betas ↦
      (PcsProgram.lift VerifierProgram.readScalar).bind fun oodValue ↦
      (PcsProgram.lift (VerifierProgram.grindProofOfWork Whir.queryGrindingBits)).bind fun _ ↦
      (PcsProgram.lift (sampleQueries level.logDomain level.queries)).bind fun queries ↦
      (PcsProgram.lift VerifierProgram.sampleChallenge).bind fun lam ↦
      (PcsProgram.lift (VerifierProgram.queryOpenings index queries)).bind fun leaves ↦
      PcsProgram.ret
        (switchClaim index level next f oodPoint betas oodValue queries lam leaves, betas) :=
  rfl

/-! ## The invariant -/

/-- **The state after the rounds of a level holds the model's folded weight** `f.weight` of
`laneLen` cells: the same claim, the cells after the main cells as `auxWeight`, and the
multilinear extension of the main cells as the running weight at each tail point. -/
private def FoldRel (level : Level) (f : Folded) (s : WhirState) : Prop :=
  s.claim = f.value ∧ f.weight.length = level.laneLen ∧
    s.auxWeight = f.weight.drop (2 ^ level.mainVars) ∧
    ∀ x : List E, x.length = level.mainVars →
      runW s x = multilinearEval (f.weight.take (2 ^ level.mainVars)) x

/-- **A state before the rounds of a level agrees with a claim of the model** at the batching
challenge `ε`: the same claim, and for all fold challenges `α` and claims `μ'`, the state after
the rounds holds the folded weight of the model (`FoldRel`). -/
private def Agrees (level : Level) (claim : Claim) (s : WhirState) (epsilon : E) : Prop :=
  s.claim = claim.value ∧ ∀ (alphas : List E) (value : E), alphas.length = level.fold →
    FoldRel level ⟨alphas, value, foldedWeight level claim epsilon alphas⟩
      (roundsState level s epsilon alphas value)

/-! ## The folded weight of the model -/

/-- **Cell `c` of lane `u` of the model's lane weights**: the message at `messageIndex u c` on a
main cell, zero on a seed or mask cell, and the message at `messageIndex u (c - seedMaskLen)` on an
aux cell. -/
private theorem getD_laneWeights (level : Level) (T : List E) {u : Nat} (hu : u < 2 ^ level.fold)
    (c : Nat) :
    ((laneWeights level T).getD u []).getD c 0 =
      if c < 2 ^ level.mainVars then T.getD (level.messageIndex u c) 0
      else if c < 2 ^ level.mainVars + level.seedMaskLen then 0
      else if c < level.laneLen then T.getD (level.messageIndex u (c - level.seedMaskLen)) 0
      else 0 := by
  simp only [laneWeights, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu,
    Option.map_some, Option.getD_some, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  unfold Level.laneLen Level.seedMaskAuxLen
  generalize 2 ^ level.mainVars = P
  split_ifs with h1 h2 h3
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
    simp only [List.getElem?_map, List.getElem?_range h1, Option.map_some, Option.getD_some]
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_replicate, ite_eq_left (by simp; omega)]
    rfl
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append, List.length_map, List.length_range, List.length_replicate,
      List.getElem?_map]
    rw [List.getElem?_range (by omega), Option.map_some, Option.getD_some,
      show P + (c - (P + level.seedMaskLen)) = c - level.seedMaskLen by omega]
  · rw [List.getElem?_eq_none (by simp; omega)]
    rfl

/-- Entry `e` of `zipWith`, `e` below both lengths. -/
private theorem getD_zipWith {f : E → E → E} {a b : List E} {e : ℕ} (ha : e < a.length)
    (hb : e < b.length) : (List.zipWith f a b).getD e 0 = f (a.getD e 0) (b.getD e 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem ha,
    List.getElem?_eq_getElem hb]

/-- The masks of `foldedWeight`: zero on the main and seed cells, `sl_U(α, m)` on the mask cells,
zero on the aux cells. -/
private def foldMasks (level : Level) (alphas : List E) : List E :=
  List.replicate (2 ^ level.mainVars + level.seedLen) 0 ++
    maskWeight level.maskLen (sumE alphas) ++ List.replicate level.auxLen 0

/-- **The folded weight of the model** has `laneLen` cells, and cell `c` is `ε Σ_u eq(α, u) W_u[c]`
plus the mask weight. -/
private theorem foldedWeight_getD (level : Level) (T : List E) (value epsilon : E) (alphas : List E)
    (halphas : alphas.length = level.fold)
    (hmask : ∀ sum, (maskWeight level.maskLen sum).length = level.maskLen) :
    (foldedWeight level ⟨value, laneWeights level T⟩ epsilon alphas).length = level.laneLen ∧
    ∀ c < level.laneLen,
      (foldedWeight level ⟨value, laneWeights level T⟩ epsilon alphas).getD c 0 =
        epsilon * (∑ u ∈ range (2 ^ level.fold), eqEval (EndToEnd.boolPoint level.fold u) alphas *
          ((laneWeights level T).getD u []).getD c 0) + (foldMasks level alphas).getD c 0 := by
  have hlanes : ∀ v ∈ laneWeights level T, level.laneLen ≤ v.length := fun v hv ↦ by
    simp only [laneWeights, List.mem_map, List.mem_range] at hv
    obtain ⟨u, -, rfl⟩ := hv
    simp only [List.length_append, List.length_map, List.length_range, List.length_replicate,
      Level.laneLen, Level.seedMaskAuxLen]
    omega
  have hmasks : (foldMasks level alphas).length = level.laneLen := by
    simp only [foldMasks, List.length_append, List.length_replicate, hmask, Level.laneLen,
      Level.seedMaskAuxLen, Level.seedMaskLen]
    omega
  have hcomb := fun c (hc : c < level.laneLen) ↦
    Sound.getD_combine hc (eqKernel alphas) (laneWeights level T) hlanes
  have hpos : 0 < level.laneLen := by unfold Level.laneLen; positivity
  have hlen : (Prover.linearCombination (eqKernel alphas) (laneWeights level T)
      level.laneLen).length = level.laneLen := (hcomb 0 hpos).1
  refine ⟨?_, fun c hc ↦ ?_⟩
  · rw [foldedWeight, List.length_zipWith, hlen, ← foldMasks, hmasks, min_self]
  · rw [foldedWeight, ← foldMasks, getD_zipWith (by rw [hlen]; exact hc)
      (by rw [hmasks]; exact hc), (hcomb c hc).2, eqKernel_length, halphas]
    congr 2
    refine sum_congr rfl fun u hu ↦ ?_
    rw [Complete.getD_eqKernel _ _ (by rw [halphas]; exact mem_range.1 hu), halphas]

/-- **The main cells of the folded weight** of a level whose lane weights come from the message
`T`: their multilinear extension at `x` is `ε` times that of the message at `α ++ x`. -/
private theorem mle_foldedWeight (level : Level) (T : List E) (value epsilon : E)
    (alphas x : List E)
    (halphas : alphas.length = level.fold) (hx : x.length = level.mainVars)
    (hT : 2 ^ (level.fold + level.mainVars) ≤ T.length)
    (hmask : ∀ sum, (maskWeight level.maskLen sum).length = level.maskLen) :
    multilinearEval ((foldedWeight level ⟨value, laneWeights level T⟩ epsilon alphas).take
        (2 ^ level.mainVars)) x =
      epsilon * multilinearEval (T.take (2 ^ (level.fold + level.mainVars))) (alphas ++ x) := by
  obtain ⟨hlen, hget⟩ := foldedWeight_getD level T value epsilon alphas halphas hmask
  have hlane : 2 ^ level.mainVars ≤ level.laneLen := by unfold Level.laneLen; omega
  have hT' : (T.take (2 ^ (level.fold + level.mainVars))).length =
      2 ^ (alphas.length + level.mainVars) := by
    rw [List.length_take, halphas]; omega
  rw [show multilinearEval (T.take (2 ^ (level.fold + level.mainVars))) (alphas ++ x) =
      multilinearEval (Complete.foldAll (T.take (2 ^ (level.fold + level.mainVars))) alphas) x by
      rw [Complete.multilinearEval_eq_foldAll, Complete.foldAll_append]; rfl,
    Complete.multilinearEval_eq_sum level.mainVars _ x (by simp; omega) hx,
    Complete.multilinearEval_eq_sum level.mainVars _ x (Complete.length_foldAll _ _ _ hT') hx,
    Finset.mul_sum]
  refine sum_congr rfl fun c hc ↦ ?_
  have hc := mem_range.1 hc
  have hmain : (foldMasks level alphas).getD c 0 = 0 := by
    rw [foldMasks, List.getD_append _ _ _ _ (by simp [hmask]; omega),
      List.getD_append _ _ _ _ (by simp; omega)]
    simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hc, ← List.getD_eq_getElem?_getD,
    hget c (by omega), hmain, add_zero, Complete.getD_foldAll _ _ _ _ hT' hc, halphas, mul_assoc]
  congr 2
  refine sum_congr rfl fun u hu ↦ ?_
  have hu := mem_range.1 hu
  have hidx : u + 2 ^ level.fold * c < 2 ^ (level.fold + level.mainVars) := by
    rw [pow_add]; exact Complete.add_mul_lt hu hc
  rw [getD_laneWeights level T hu, ite_eq_left hc, Level.messageIndex,
    show c * 2 ^ level.fold + u = u + 2 ^ level.fold * c by ring, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hidx]

/-- **The cells after the main cells of the folded weight**: zero on the seed cells, `sl_U(α, m)`
on the mask cells, and on aux cell `h` the fold `ε Σ_u eq(α, u) T[messageIndex u (2^d + h)]`. -/
private theorem foldedWeight_drop (level : Level) (T : List E) (value epsilon : E) (alphas : List E)
    (halphas : alphas.length = level.fold)
    (hmask : ∀ sum, (maskWeight level.maskLen sum).length = level.maskLen) :
    (foldedWeight level ⟨value, laneWeights level T⟩ epsilon alphas).drop (2 ^ level.mainVars) =
      List.replicate level.seedLen 0 ++ maskWeight level.maskLen (sumE alphas) ++
        (List.range level.auxLen).map fun h ↦ epsilon * ∑ u ∈ range (2 ^ level.fold),
          eqEval (EndToEnd.boolPoint level.fold u) alphas *
            T.getD (level.messageIndex u (2 ^ level.mainVars + h)) 0 := by
  obtain ⟨hlen, hget⟩ := foldedWeight_getD level T value epsilon alphas halphas hmask
  refine List.ext_getElem (by
    simp only [List.length_drop, hlen, List.length_append, List.length_replicate, hmask,
      List.length_map, List.length_range, Level.laneLen, Level.seedMaskAuxLen, Level.seedMaskLen]
    omega) fun j h1 h2 ↦ ?_
  have hj : j < level.seedMaskAuxLen := by
    rw [List.length_drop, hlen] at h1
    unfold Level.laneLen at h1
    generalize 2 ^ level.mainVars = P at *
    omega
  rw [List.getElem_drop, ← List.getD_eq_getElem _ 0, hget _ (by unfold Level.laneLen; omega),
    ← List.getD_eq_getElem _ 0]
  unfold Level.seedMaskAuxLen Level.seedMaskLen at hj
  by_cases hs : j < level.seedLen
  · have hz : ∀ u ∈ range (2 ^ level.fold), eqEval (EndToEnd.boolPoint level.fold u) alphas *
        ((laneWeights level T).getD u []).getD (2 ^ level.mainVars + j) 0 = 0 := fun u hu ↦ by
      rw [getD_laneWeights level T (mem_range.1 hu), ite_eq_right (by omega),
        ite_eq_left (by unfold Level.seedMaskLen; omega), mul_zero]
    rw [sum_eq_zero hz, mul_zero, zero_add, foldMasks,
      List.getD_append _ _ _ _ (by simp [hmask]; omega),
      List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp [hmask]; omega),
      List.getD_append _ _ _ _ (by simp; omega)]
    simp
  by_cases hm : j < level.seedLen + level.maskLen
  · have hz : ∀ u ∈ range (2 ^ level.fold), eqEval (EndToEnd.boolPoint level.fold u) alphas *
        ((laneWeights level T).getD u []).getD (2 ^ level.mainVars + j) 0 = 0 := fun u hu ↦ by
      rw [getD_laneWeights level T (mem_range.1 hu), ite_eq_right (by omega),
        ite_eq_left (by unfold Level.seedMaskLen; omega), mul_zero]
    rw [sum_eq_zero hz, mul_zero, zero_add, foldMasks,
      List.getD_append _ _ _ _ (by simp [hmask]; omega),
      List.getD_append_right _ _ _ _ (by simp; omega),
      List.getD_append _ _ _ _ (by simp [hmask]; omega),
      List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_replicate]
    congr 1
    omega
  · have hmasks : (foldMasks level alphas).getD (2 ^ level.mainVars + j) 0 = 0 := by
      rw [foldMasks, List.getD_append_right _ _ _ _ (by simp [hmask]; omega)]
      simp
    rw [hmasks, add_zero, List.getD_append_right _ _ _ _ (by simp [hmask]; omega)]
    simp only [List.length_append, List.length_replicate, hmask]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega),
      Option.map_some, Option.getD_some]
    congr 1
    refine sum_congr rfl fun u hu ↦ ?_
    rw [getD_laneWeights level T (mem_range.1 hu), ite_eq_right (by omega),
      ite_eq_right (by unfold Level.seedMaskLen; omega), ite_eq_left (by
        unfold Level.laneLen Level.seedMaskAuxLen Level.seedMaskLen; omega)]
    congr 3
    unfold Level.seedMaskLen
    generalize 2 ^ level.mainVars = P at *
    omega

/-! ## The steps -/

/-- **The base case of the statement is that of the model** when the state holds the folded
weight. -/
private theorem baseCase_eq (index : Nat) (level : Level) (f : Folded) (s : WhirState)
    (hrel : FoldRel level f s) (hlog : level.logLaneLen ≤ level.logDomain) :
    LeanPcs.baseCase index level (eqKernel f.gammas) s = Model.baseCase index level f := by
  obtain ⟨hclaim, hlen, haux, hmain⟩ := hrel
  unfold LeanPcs.baseCase Model.baseCase
  simp only [PcsProgram.bind_eq, PcsProgram.pure_eq, PcsProgram.lift_eq, hclaim, haux]
  refine lift_bind_congr (Claims.allRet_true _) fun muStar _ ↦ ?_
  refine lift_bind_congr (Claims.allRet_true _) fun gammaStar _ ↦ ?_
  refine lift_bind_congr (Claims.allRet_readN _) fun answer hanswer ↦ ?_
  refine lift_bind_congr (Claims.allRet_true _) fun _ _ ↦ ?_
  refine lift_bind_congr (Claims.allRet_true _) fun queries _ ↦ ?_
  refine lift_bind_congr (allRet_sumcheck _ _ _) fun r hr ↦ ?_
  rw [terminal_weight, hmain r.1 (by simpa using hr)]
  simp only [novelEval_toCoefficientOrder level answer hanswer hlog]

/-- **The state of level `0`** at its batching challenge `ε`, as `verifyWhir` makes it: the claims
batched by the powers of `ε`, each glued with the weight `eq(point, ·)`. -/
private def inputState (claims : List (List E × E)) (epsilon : E) : WhirState :=
  let scalars := powers epsilon claims.length
  { claim := dot scalars (claims.map (·.2))
    alphas := []
    glued := List.zipWith (fun scalar (point, _) ↦ ⟨scalar, 0, eqEval point⟩) scalars claims
    auxWeight := []
    auxQueryWeight := none }

/-- **The word weights of level `0`**, `Σ_j ε^j eq(point_j, ·)` on `count` words, as
`inputClaim` makes them. -/
private def inputWords (claims : List (List E × E)) (epsilon : E) (count : Nat) : List E :=
  Prover.linearCombination (powers epsilon claims.length) (claims.map (eqKernel ·.1)) count

/-- `Σ_e eq(p, e) eq(e, y) = eq(p, y)`, the multilinear extension of the equality table. -/
private theorem sum_eqKernel_mul (p y : List E) (hy : y.length = p.length) :
    ∑ e ∈ range (2 ^ p.length),
      (eqKernel p).getD e 0 * eqEval (EndToEnd.boolPoint p.length e) y = eqEval p y := by
  rw [← Complete.multilinearEval_tableOf (Complete.isMultilinearFn_eqEval p) y hy,
    Complete.multilinearEval_eq_sum p.length _ y (Complete.length_tableOf _ _) hy]
  refine sum_congr rfl fun e he ↦ ?_
  rw [Complete.getD_eqKernel p e (mem_range.1 he), Complete.getD_tableOf _ _ _ (mem_range.1 he),
    Complete.eqEval_comm]

/-- **The running weight of level `0`** at a point `y` is the multilinear extension of the word
weights `Σ_j ε^j eq(point_j, ·)`, for claims at points of `|y|` coordinates. -/
private theorem runW_inputState (claims : List (List E × E)) (epsilon : E) (y : List E)
    (hclaims : ∀ c ∈ claims, c.1.length = y.length) :
    runW (inputState claims epsilon) y =
      multilinearEval (inputWords claims epsilon (2 ^ y.length)) y := by
  have hvs : ∀ v ∈ claims.map (eqKernel ·.1), 2 ^ y.length ≤ v.length := fun v hv ↦ by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
    rw [eqKernel_length, hclaims c hc]
  have hcomb : ∀ e < 2 ^ y.length,
      (inputWords claims epsilon (2 ^ y.length)).length = 2 ^ y.length ∧
        (inputWords claims epsilon (2 ^ y.length)).getD e 0 =
          ∑ i ∈ range (powers epsilon claims.length).length,
            (powers epsilon claims.length).getD i 0 *
              ((claims.map (eqKernel ·.1)).getD i []).getD e 0 := fun e he ↦ by
    unfold inputWords
    exact Sound.getD_combine he _ _ hvs
  rw [Complete.multilinearEval_eq_sum y.length _ y (hcomb 0 (Nat.two_pow_pos _)).1 rfl,
    show ∑ e ∈ range (2 ^ y.length), (inputWords claims epsilon (2 ^ y.length)).getD e 0 *
        eqEval (EndToEnd.boolPoint y.length e) y =
      ∑ e ∈ range (2 ^ y.length), ∑ i ∈ range claims.length,
        (powers epsilon claims.length).getD i 0 *
          ((claims.map (eqKernel ·.1)).getD i []).getD e 0 *
            eqEval (EndToEnd.boolPoint y.length e) y from
      sum_congr rfl fun e he ↦ by
        rw [(hcomb e (mem_range.1 he)).2, Finset.sum_mul, Whir.Sound.length_powers],
    Finset.sum_comm, runW_eq]
  simp only [inputState, List.nil_append, List.drop_zero, List.map_zipWith]
  rw [← sumE_eq_sum, sumE_zipWith _ (([] : List E), (0 : E)) (Whir.Sound.length_powers _ _) rfl]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi := mem_range.1 hi
  have hmap : (claims.map (eqKernel ·.1)).getD i [] = eqKernel (claims.getD i ([], 0)).1 := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
      List.getD_eq_getElem _ _ hi]
  have hlen : (claims.getD i ([], 0)).1.length = y.length :=
    hclaims _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
  rw [hmap]
  rcases hci : claims.getD i (([] : List E), (0 : E)) with ⟨point, value⟩
  rw [hci] at hlen
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [← hlen, sum_eqKernel_mul point y hlen.symm]

/-- **Level `0` agrees with the model's input claim** for claims at points of `ℓ_0 + d_0`
coordinates, no aux cell and a mask weight on each mask cell. -/
private theorem agrees_input (first : Level) (claims : List (List E × E))
    (hclaims : ∀ c ∈ claims, c.1.length = first.fold + first.mainVars) (haux : first.auxLen = 0)
    (hmask : ∀ sum, (maskWeight first.maskLen sum).length = first.maskLen) (epsilon : E) :
    Agrees first (inputClaim first claims epsilon) (inputState claims epsilon) epsilon := by
  have hlenW : (inputWords claims epsilon (2 ^ (first.fold + first.mainVars))).length =
      2 ^ (first.fold + first.mainVars) :=
    (Sound.getD_combine (Nat.two_pow_pos _) _ _ fun v hv ↦ by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
      rw [eqKernel_length, hclaims c hc]).1
  refine ⟨rfl, fun alphas value halphas ↦ ?_⟩
  have hclaim : inputClaim first claims epsilon =
      ⟨dot (powers epsilon claims.length) (claims.map (·.2)),
        laneWeights first (inputWords claims epsilon (2 ^ (first.fold + first.mainVars)))⟩ := rfl
  obtain ⟨hlen, -⟩ := foldedWeight_getD first
    (inputWords claims epsilon (2 ^ (first.fold + first.mainVars)))
    (dot (powers epsilon claims.length) (claims.map (·.2))) epsilon alphas halphas hmask
  refine ⟨rfl, hlen, ?_, fun x hx ↦ ?_⟩
  · rw [hclaim, foldedWeight_drop first _ _ epsilon alphas halphas hmask]
    simp [roundsState, inputState, haux]
  · rw [hclaim, mle_foldedWeight first _ _ epsilon alphas x halphas hx hlenW.ge hmask,
      List.take_of_length_le hlenW.le]
    refine (runW_fold (inputState claims epsilon) value epsilon alphas _ _ x).trans ?_
    congr 1
    have hy : (alphas ++ x).length = first.fold + first.mainVars := by simp [halphas, hx]
    rw [runW_inputState claims epsilon (alphas ++ x) fun c hc ↦ (hclaims c hc).trans hy.symm, hy]

/-! ## The code switch -/

/-- **The query weight of cell `e`** of the folded lane in the next message,
`Σ_q λ^(q+2) X_(position e)(x_q)`, the part of the queries in `messageWeight`. -/
def queryWeightAt (level : Level) (lam : E) (queries : List Nat) (e : Nat) : E :=
  sumE (List.zipWith (fun l what ↦ l * ofK (novel (position level e) what))
    (powersFrom (lam * lam) lam queries.length) (queries.map (whatAt level)))

/-- **Cell `e` of the next message of the model**:
`w[e] + λ eq(z, e) + Σ_q λ^(q+2) X_(position e)(x_q)` on a cell of the folded lane, and
`λ β_(e - |w|)` after it. -/
theorem getD_messageWeight (level : Level) (weight z betas : List E) (lam : E)
    (queries : List Nat) (e : Nat) :
    (messageWeight level weight z betas lam queries).getD e 0 =
      if e < weight.length then
        weight.getD e 0 + lam * eqAt z e + queryWeightAt level lam queries e
      else lam * betas.getD (e - weight.length) 0 := by
  simp only [messageWeight]
  split_ifs with he
  · rw [List.getD_append _ _ _ _ (by simpa using he)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
      List.getElem?_eq_getElem he, Option.map_some, Option.getD_some, zero_add]
    rfl
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_map, List.length_zipIdx, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases betas[e - weight.length]? <;> simp

/-- **Cell `k` of the aux weight after the code switch**: `w[2^d + k] + λ eq(z, 2^d + k)` on a
carried cell, and `λ β_(k - seedMaskAuxLen)` on a pad cell. -/
private theorem getD_switchAux (level : Level) (f : Folded) (z betas : List E) (lam : E)
    (hlen : f.weight.length = level.laneLen) (hz : z.length = level.logLaneLen)
    (hlow : log2Ceil level.seedMaskAuxLen ≤ level.mainVars) (k : Nat) :
    (List.zipWith (· + ·) (f.weight.drop (2 ^ level.mainVars)) (carriedOodWeight level z lam) ++
        betas.map (lam * ·)).getD k 0 =
      if k < level.seedMaskAuxLen then
        f.weight.getD (2 ^ level.mainVars + k) 0 + lam * eqAt z (2 ^ level.mainVars + k)
      else lam * betas.getD (k - level.seedMaskAuxLen) 0 := by
  have hdrop : (f.weight.drop (2 ^ level.mainVars)).length = level.seedMaskAuxLen := by
    simp [hlen, Level.laneLen]
  rw [carriedOodWeight_eq level z lam hz hlow]
  have hzip : (List.zipWith (· + ·) (f.weight.drop (2 ^ level.mainVars))
      ((List.range level.seedMaskAuxLen).map fun k ↦
        lam * eqAt z (2 ^ level.mainVars + k))).length = level.seedMaskAuxLen := by simp [hdrop]
  split_ifs with hk
  · rw [List.getD_append _ _ _ _ (by rw [hzip]; exact hk),
      getD_zipWith (by rw [hdrop]; exact hk) (by simpa using hk)]
    congr 1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
    · simp [List.getD_eq_getElem?_getD, hk]
  · rw [List.getD_append_right _ _ _ _ (by rw [hzip]; omega), hzip]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases betas[k - level.seedMaskAuxLen]? <;> simp

/-- **A carried cell with its query part is the cell of the next message**:
`aux[k] + [k < seedMaskAuxLen] Σ_q λ^(q+2) X_(position (2^d + k))(x_q) = W[2^d + k]`. -/
private theorem switchAux_add_query (level : Level) (f : Folded) (z betas : List E) (lam : E)
    (queries : List Nat) (hlen : f.weight.length = level.laneLen)
    (hz : z.length = level.logLaneLen) (hlow : log2Ceil level.seedMaskAuxLen ≤ level.mainVars)
    (k : Nat) :
    (List.zipWith (· + ·) (f.weight.drop (2 ^ level.mainVars)) (carriedOodWeight level z lam) ++
        betas.map (lam * ·)).getD k 0 +
      (if k < level.seedMaskAuxLen then
        queryWeightAt level lam queries (2 ^ level.mainVars + k) else 0) =
      (messageWeight level f.weight z betas lam queries).getD (2 ^ level.mainVars + k) 0 := by
  rw [getD_switchAux level f z betas lam hlen hz hlow, getD_messageWeight, hlen]
  unfold Level.laneLen
  split_ifs with h1 h2 h2
  · rfl
  · omega
  · omega
  · rw [add_zero, show 2 ^ level.mainVars + k - (2 ^ level.mainVars + level.seedMaskAuxLen) =
      k - level.seedMaskAuxLen by omega]

/-- `⟨eqKernel α, v⟩ = Σ_u eq(u, α) v[u]` for `v` of `2^|α|` cells. -/
private theorem dot_eqKernel (alphas v : List E) (hv : v.length = 2 ^ alphas.length) :
    dot (eqKernel alphas) v = ∑ u ∈ range (2 ^ alphas.length),
      eqEval (EndToEnd.boolPoint alphas.length u) alphas * v.getD u 0 := by
  rw [dot, ← sumE, sumE_zipWith _ 0 (eqKernel_length alphas) hv]
  refine sum_congr rfl fun u hu ↦ ?_
  rw [Complete.getD_eqKernel _ _ (mem_range.1 hu)]

/-- Cell `u` of the `n` cells of `xs` from `m` on is cell `m + u` of `xs`. -/
private theorem getD_take_drop (xs : List E) (m n u : Nat) (hu : u < n) :
    ((xs.drop m).take n).getD u 0 = xs.getD (m + u) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hu, List.getElem?_drop,
    ← List.getD_eq_getElem?_getD]

/-- Cell `u` of `(F 0, ..., F (n - 1))` is `F u`. -/
private theorem getD_map_range (F : Nat → E) {n u : Nat} (hu : u < n) :
    ((List.range n).map F).getD u 0 = F u := by
  rw [List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_map, List.getElem_range]

/-- **The facts of the aux cells of the next level**:
`(seedMaskAuxLen + padLen) / 2^(ℓ_(i+1)) = a_(i+1)`, `ℓ_(i+1) < ⌈log₂ laneLen⌉` and
`a_(i+1) ≤ 2^(⌈log₂ laneLen⌉ - ℓ_(i+1))`. -/
private theorem LadderRoom.auxCells {level next : Level} {rest : List Level}
    (h : LadderRoom (level :: next :: rest)) :
    (level.seedMaskAuxLen + level.padLen) / 2 ^ next.fold = next.auxLen ∧
      next.fold < level.logLaneLen ∧ next.auxLen ≤ 2 ^ (level.logLaneLen - next.fold) := by
  obtain ⟨hfold, hpad, hle, -, -⟩ := h.step
  have hmain := mainVars_lt_logLaneLen level
  refine ⟨by rw [hpad, Nat.mul_div_cancel _ (Nat.two_pow_pos _)], by omega, ?_⟩
  have hmul : 2 ^ next.fold * next.auxLen ≤ 2 ^ next.fold * 2 ^ next.mainVars := by
    rw [← pow_add, hfold, mul_comm, ← hpad]
    exact hle
  exact (Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos _)).trans
    (Nat.pow_le_pow_right two_pos (by omega))

/-- The weight of the queries on the aux cells of the next level has `a_(i+1)` cells. -/
private theorem length_inducedAuxWeight {level next : Level} {rest : List Level}
    (hroom : LadderRoom (level :: next :: rest)) (queries : List Nat) (lam : E)
    (alphas : List E) (halphas : alphas.length = next.fold) :
    (inducedAuxWeight level (queries.map (subspaceAtLeaf level)) (powers lam queries.length)
      alphas (eqKernel alphas)).length = next.auxLen := by
  obtain ⟨hdiv, hlt, hcells⟩ := hroom.auxCells
  have hmain := mainVars_lt_logLaneLen level
  rw [inducedAuxWeight_eq_sum level _ _ alphas fun what hw ↦ by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hw
    have hsub : (subspaceAtLeaf level x).length = level.logLaneLen := by
      simp [subspaceAtLeaf, subspaceAt_eq]; omega
    rw [hsub, halphas, hdiv]
    exact ⟨hlt, hcells⟩]
  simp [halphas, hdiv]

/-- **Aux cell `h` of the next level after its rounds**, before `ε`: the carried cells
`h 2^ℓ + u` folded at `α` plus `λ²` times `inducedAuxWeight` is
`Σ_u eq(u, α) W[messageIndex u (2^(d_(i+1)) + h)]`, with `W` the next message of the model. -/
private theorem carried_add_query (level next : Level) (rest : List Level)
    (hroom : LadderRoom (level :: next :: rest)) (f : Folded) (z betas : List E) (lam : E)
    (queries : List Nat) (alphas : List E) (halphas : alphas.length = next.fold)
    (hlen : f.weight.length = level.laneLen) (hz : z.length = level.logLaneLen)
    (hbetas : betas.length = level.padLen) {h : Nat} (hh : h < next.auxLen) :
    dot (eqKernel alphas) (((List.zipWith (· + ·) (f.weight.drop (2 ^ level.mainVars))
        (carriedOodWeight level z lam) ++ betas.map (lam * ·)).drop (h * 2 ^ next.fold)).take
          (2 ^ next.fold)) +
      lam * lam * (inducedAuxWeight level (queries.map (subspaceAtLeaf level))
        (powers lam queries.length) alphas (eqKernel alphas)).getD h 0 =
    ∑ u ∈ range (2 ^ next.fold), eqEval (EndToEnd.boolPoint next.fold u) alphas *
      (messageWeight level f.weight z betas lam queries).getD
        (next.messageIndex u (2 ^ next.mainVars + h)) 0 := by
  obtain ⟨hfold, hpad, hle, -, hlow⟩ := hroom.step
  obtain ⟨hdiv, hlt, hcells⟩ := hroom.auxCells
  have hlog := (hroom.mem (List.mem_cons_self ..)).2.2
  have hA : (List.zipWith (· + ·) (f.weight.drop (2 ^ level.mainVars))
      (carriedOodWeight level z lam) ++ betas.map (lam * ·)).length =
      next.auxLen * 2 ^ next.fold := by
    rw [← hpad, carriedOodWeight_eq level z lam hz hlow]
    simp [hlen, hbetas, Level.laneLen]
  have hrow : h * 2 ^ next.fold + 2 ^ next.fold ≤ next.auxLen * 2 ^ next.fold := by
    have := Nat.mul_le_mul_right (2 ^ next.fold) hh
    rwa [Nat.succ_mul] at this
  have hidx : ∀ u, next.messageIndex u (2 ^ next.mainVars + h) =
      2 ^ level.mainVars + (h * 2 ^ next.fold + u) := fun u ↦ by
    rw [Level.messageIndex, ← hfold, pow_add]
    ring
  simp only [hidx]
  rw [← halphas] at hdiv hlt hcells hA hrow ⊢
  rw [inducedAuxWeight_eq_messageWeight level queries lam alphas (by rw [hdiv]; exact hh) hlt
      (by rw [hdiv]; exact hcells) (by omega) hlog,
    dot_eqKernel _ _ (by rw [List.length_take, List.length_drop, hA]; omega),
    dot_eqKernel _ _ (by simp), ← sum_add_distrib]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu := mem_range.1 hu
  rw [← mul_add, getD_take_drop _ _ _ _ hu, getD_map_range _ hu]
  exact congrArg _ (switchAux_add_query level f z betas lam queries hlen hz hlow _)

/-- **The aux weight after the rounds of the next level is the model's**: the cells after the
main cells of the folded weight of the next message. -/
private theorem switch_aux (index : Nat) (level next : Level) (rest : List Level)
    (hroom : LadderRoom (level :: next :: rest))
    (hmask : ∀ sum, (maskWeight next.maskLen sum).length = next.maskLen)
    (f : Folded) (s : WhirState) (hrel : FoldRel level f s) (z betas : List E)
    (hz : z.length = level.logLaneLen) (hbetas : betas.length = level.padLen) (oodValue : E)
    (queries : List Nat) (lam : E) (leaves : List (List K)) (epsilon value c : E)
    (alphas : List E) (halphas : alphas.length = next.fold) :
    (roundsState next (switchState index level (eqKernel f.gammas) s z betas oodValue queries lam
        leaves) epsilon alphas value).auxWeight =
      (foldedWeight next ⟨c, laneWeights next (messageWeight level f.weight z betas lam queries)⟩
        epsilon alphas).drop (2 ^ next.mainVars) := by
  obtain ⟨-, hlen, haux, -⟩ := hrel
  have hind := length_inducedAuxWeight hroom queries lam alphas halphas
  rw [foldedWeight_drop next _ c epsilon alphas halphas hmask]
  simp only [roundsState, switchState, haux]
  congr 1
  refine List.ext_getElem (by simp [hind]) fun h h1 h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_zipWith, List.getElem_range]
  congr 1
  rw [← List.getD_eq_getElem _ (0 : E)]
  exact carried_add_query level next rest hroom f z betas lam queries alphas halphas hlen hz hbetas
    (by simpa using h2)

/-- **The out-of-domain weight on the main cells**:
`Σ_(e < 2^d) eq(z, e) eq(e, y) = eq(z, y ++ 0)` for `y` of `d < |z|` coordinates. -/
private theorem sum_eqAt_mul (z y : List E) (d : Nat) (hy : y.length = d) (hd : d < z.length) :
    ∑ e ∈ range (2 ^ d), eqAt z e * eqEval (EndToEnd.boolPoint d e) y =
      eqEval z (y ++ List.replicate (z.length - d) 0) := by
  have htake : (z.take d).length = d := by simp; omega
  have hzero : EndToEnd.boolPoint (z.length - d) 0 = List.replicate (z.length - d) (0 : E) := by
    simp [EndToEnd.boolPoint]
  have hsplit := Complete.eqEval_append (z.take d) (z.drop d) y
    (List.replicate (z.length - d) 0) (by rw [htake, hy])
  rw [List.take_append_drop] at hsplit
  rw [hsplit, ← sum_eqKernel_mul (z.take d) y (by rw [htake, hy]), htake, sum_mul]
  refine sum_congr rfl fun e he ↦ ?_
  have he := mem_range.1 he
  have halign := EndToEnd.Complete.eqEval_boolPoint_aligned (m := 0) (le_of_lt hd) he z rfl
  rw [mul_zero, zero_add] at halign
  rw [eqAt, EndToEnd.Front.selectorPoint_eq_boolPoint, Complete.eqEval_comm z, halign, hzero,
    Complete.getD_eqKernel _ _ (by rw [htake]; exact he), htake,
    Complete.eqEval_comm (EndToEnd.boolPoint d e) (z.take d),
    Complete.eqEval_comm (List.replicate (z.length - d) 0) (z.drop d)]
  ring

/-- **The query weight on the main cells**: `λ²` times `inducedWeight` from `seedMaskLen` at `y`
is `Σ_(e < 2^d) (Σ_q λ^(q+2) X_(position e)(x_q)) eq(e, y)`. -/
private theorem induced_eq_sum (level : Level) (lam : E) (queries : List Nat) (y : List E)
    (hy : y.length = level.mainVars) (hsml : level.seedMaskLen < 2 ^ level.mainVars)
    (hlog : level.logLaneLen ≤ level.logDomain) :
    lam * lam * inducedWeight level.seedMaskLen (queries.map (subspaceAtLeaf level))
        (powers lam queries.length) y =
      ∑ e ∈ range (2 ^ level.mainVars),
        queryWeightAt level lam queries e * eqEval (EndToEnd.boolPoint level.mainVars e) y := by
  have hd := mainVars_lt_logLaneLen level
  have hlane := laneLen_le level
  rw [inducedWeight_eq_sum _ _ _ y (by rw [hy]; exact hsml) fun what hw ↦ by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hw
      have hsub : (subspaceAtLeaf level x).length = level.logLaneLen := by
        simp [subspaceAtLeaf, subspaceAt_eq]; omega
      rw [hsub, hy]
      exact hd,
    List.zip_map_right, List.map_map, hy]
  have hleft := Whir.Sound.sum_zip_powers lam queries fun x ↦
    sumE ((List.range (2 ^ level.mainVars)).map fun e ↦
      eqEval y (selectorPoint e level.mainVars) *
        ofK (novel (level.seedMaskLen + e) (subspaceAtLeaf level x)))
  refine (congrArg (lam * lam * ·) hleft).trans ?_
  have hq : ∀ e, queryWeightAt level lam queries e = ∑ k : Fin queries.length,
      lam * lam * lam ^ (k : Nat) * ofK (novel (position level e) (whatAt level queries[k])) :=
    fun e ↦ by
      have hzip : List.zipWith (fun l what ↦ l * ofK (novel (position level e) what))
          (powersFrom (lam * lam) lam queries.length) (queries.map (whatAt level)) =
          ((powersFrom (lam * lam) lam queries.length).zip queries).map fun wq ↦
            wq.1 * ofK (novel (position level e) (whatAt level wq.2)) := by
        rw [List.zipWith_map_right, List.zip_eq_zipWith, List.map_zipWith]
      rw [queryWeightAt, hzip, sumE_eq_sum, Whir.Sound.sum_zip_powersFrom lam (lam * lam) queries
        fun x ↦ ofK (novel (position level e) (whatAt level x))]
  simp only [hq, sumE_eq_sum, sum_map_range, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e he ↦ sum_congr rfl fun k _ ↦ ?_
  have he := mem_range.1 he
  have hpos : position level e = level.seedMaskLen + e := by simp [position, he]
  rw [hpos, novel_subspaceAtLeaf level _ _ (by
      unfold Level.laneLen Level.seedMaskAuxLen at hlane; omega) hlog,
    EndToEnd.Front.selectorPoint_eq_boolPoint, Complete.eqEval_comm y]
  ring

/-- **The running weight after the code switch** at a point `y` of `d_i` coordinates is the
multilinear extension of the main cells of the next message of the model. -/
private theorem runW_switchState (index : Nat) (level next : Level) (rest : List Level)
    (hroom : LadderRoom (level :: next :: rest)) (f : Folded) (s : WhirState)
    (hrel : FoldRel level f s) (z betas : List E) (hz : z.length = level.logLaneLen)
    (oodValue : E) (queries : List Nat) (lam : E) (leaves : List (List K)) (y : List E)
    (hy : y.length = level.mainVars) :
    runW (switchState index level (eqKernel f.gammas) s z betas oodValue queries lam leaves) y =
      multilinearEval ((messageWeight level f.weight z betas lam queries).take
        (2 ^ level.mainVars)) y := by
  obtain ⟨-, hlen, -, hmain⟩ := hrel
  obtain ⟨-, -, -, hsml, -⟩ := hroom.step
  have hlog := (hroom.mem (List.mem_cons_self ..)).2.2
  have hd := mainVars_lt_logLaneLen level
  have hW : (messageWeight level f.weight z betas lam queries).length =
      level.laneLen + betas.length := by simp [messageWeight, hlen]
  simp only [switchState]
  rw [runW_glue s _ _ _ _ (by simp) y, hmain y hy,
    Complete.multilinearEval_eq_sum level.mainVars _ y (by simp [hlen, Level.laneLen]) hy,
    Complete.multilinearEval_eq_sum level.mainVars _ y
      (by simp only [List.length_take, hW, Level.laneLen]; omega) hy]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [show level.logLaneLen - level.mainVars = z.length - level.mainVars by rw [hz],
    ← sum_eqAt_mul z y level.mainVars hy (by omega),
    induced_eq_sum level lam queries y hy hsml hlog,
    mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e he ↦ ?_
  have he := mem_range.1 he
  have he' : e < f.weight.length := by rw [hlen]; unfold Level.laneLen; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt he]
  rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, getD_messageWeight,
    ite_eq_left he']
  ring

/-- `c Σ_j w_j g(leaf_j)` with the powers `w_j = acc λ^j` is `⟨(c acc λ^j)_j, (g(leaf_j))_j⟩`. -/
private theorem mul_sumE_zipWith_powersFrom (c lam : E) (g : List K → E) :
    ∀ (leaves : List (List K)) (n : Nat) (acc : E),
      c * sumE (List.zipWith (fun leaf w ↦ w * g leaf) leaves (powersFrom acc lam n)) =
        dot (powersFrom (c * acc) lam n) (leaves.map g)
  | [], n, acc => by cases n <;> simp [sumE, dot, powersFrom]
  | _ :: _, 0, acc => by simp [sumE, dot, powersFrom]
  | leaf :: leaves, n + 1, acc => by
    have ih := mul_sumE_zipWith_powersFrom c lam g leaves n (acc * lam)
    have hdot : ∀ a b : List E, dot a b = (List.zipWith (· * ·) a b).sum := fun a b ↦ by
      rw [dot, List.foldl_add_eq_add_sum, zero_add]
    rw [sumE_eq_sum, hdot] at ih ⊢
    simp only [powersFrom, List.zipWith_cons_cons, List.map_cons, List.sum_cons]
    rw [mul_add, ih, ← mul_assoc c acc lam, mul_assoc c acc (g leaf)]

/-- **The claim after the code switch is the model's**: `μ' + λ y + λ² Σ_q λ^q fold_q`. -/
private theorem switchState_claim (index : Nat) (level next : Level) (f : Folded) (s : WhirState)
    (hclaim : s.claim = f.value) (z betas : List E) (oodValue : E) (queries : List Nat) (lam : E)
    (leaves : List (List K)) :
    (switchState index level (eqKernel f.gammas) s z betas oodValue queries lam leaves).claim =
      (switchClaim index level next f z betas oodValue queries lam leaves).value := by
  have h := mul_sumE_zipWith_powersFrom (lam * lam) lam
    (fun leaf ↦ dot (eqKernel f.gammas) (leafLanes index leaf)) leaves queries.length 1
  rw [mul_one] at h
  simp only [switchState, switchClaim, hclaim]
  rw [← h]
  rfl

/-- **After a code switch, the next level agrees with the model's switch claim**, for the facts of
the two levels and an out-of-domain point and pad weights of the right lengths. -/
private def SwitchAgrees : Prop :=
  ∀ (index : Nat) (level next : Level) (rest : List Level), LadderRoom (level :: next :: rest) →
    (∀ sum, (maskWeight next.maskLen sum).length = next.maskLen) →
    ∀ (f : Folded) (s : WhirState), FoldRel level f s →
    ∀ (oodPoint betas : List E), oodPoint.length = level.logLaneLen →
    betas.length = level.padLen → ∀ (oodValue : E) (queries : List Nat) (lam : E)
    (leaves : List (List K)) (epsilon : E),
    Agrees next (switchClaim index level next f oodPoint betas oodValue queries lam leaves)
      (switchState index level (eqKernel f.gammas) s oodPoint betas oodValue queries lam leaves)
      epsilon

/-- **The code switch**: the next level agrees with the model's switch claim (`switchState_claim`,
`switch_aux`, `runW_switchState`, with `runW_fold` and `mle_foldedWeight` for the rounds). -/
private theorem agrees_switch : SwitchAgrees := by
  intro index level next rest hroom hmask f s hrel z betas hz hbetas oodValue queries lam leaves
    epsilon
  refine ⟨switchState_claim index level next f s hrel.1 z betas oodValue queries lam leaves,
    fun alphas value halphas ↦ ?_⟩
  obtain ⟨hfold, -, -, -, -⟩ := hroom.step
  have hW : (messageWeight level f.weight z betas lam queries).length =
      level.laneLen + level.padLen := by simp [messageWeight, hrel.2.1, hbetas]
  have hC : switchClaim index level next f z betas oodValue queries lam leaves =
      ⟨(switchClaim index level next f z betas oodValue queries lam leaves).value,
        laneWeights next (messageWeight level f.weight z betas lam queries)⟩ := rfl
  rw [hC]
  refine ⟨rfl, (foldedWeight_getD next _ _ epsilon alphas halphas hmask).1,
    switch_aux index level next rest hroom hmask f s hrel z betas hz hbetas oodValue queries lam
      leaves epsilon value _ alphas halphas, fun x hx ↦ ?_⟩
  rw [mle_foldedWeight next _ _ epsilon alphas x halphas hx
      (by rw [hW, hfold]; unfold Level.laneLen; omega) hmask, hfold]
  refine (runW_fold (switchState index level (eqKernel f.gammas) s z betas oodValue queries lam
    leaves) value epsilon alphas _ _ x).trans ?_
  rw [runW_switchState index level next rest hroom f s hrel z betas hz oodValue queries lam leaves
    (alphas ++ x) (by rw [List.length_append, halphas, hx, hfold])]

/-! ## The programs -/

/-- **A level and every level after it**: the program of the statement is that of the model when
the state agrees with the claim at each `ε`, for levels with the facts of `LadderRoom` and mask
weights of `p` cells, given the step `SwitchAgrees`. -/
private theorem whirLevels_agree (hswitch : SwitchAgrees) :
    ∀ (rest : List Level) (index : Nat) (level : Level) (stateOf : E → WhirState)
      (claimOf : E → Claim), LadderRoom (level :: rest) →
    (∀ l ∈ level :: rest, ∀ sum, (maskWeight l.maskLen sum).length = l.maskLen) →
    (∀ epsilon, Agrees level (claimOf epsilon) (stateOf epsilon) epsilon) →
    LeanPcs.whirLevels index (level :: rest) stateOf =
      Model.whirLevels index (level :: rest) claimOf
  | rest, index, level, stateOf, claimOf, hroom, hmask, hagrees => by
    simp only [LeanPcs.whirLevels, Model.whirLevels, sumcheckRounds_eq, rounds_eq,
      PcsProgram.bind_eq, PcsProgram.pure_eq, PcsProgram.bind_assoc, PcsProgram.ret_bind]
    refine lift_bind_congr (Claims.allRet_true _) fun maskSum _ ↦ ?_
    refine lift_bind_congr (Claims.allRet_true _) fun epsilon _ ↦ ?_
    obtain ⟨hclaim, hfold⟩ := hagrees epsilon
    rw [hclaim]
    refine lift_bind_congr (allRet_sumcheck _ _ _) fun r hr ↦ ?_
    have hrel := hfold r.1 r.2 (by simpa using hr)
    have hlog := ((hroom.mem (List.mem_cons_self ..)).2.2)
    match rest, hroom, hmask with
    | [], _, _ =>
      simp only
      rw [baseCase_eq index level _ _ hrel hlog]
    | next :: rest, hroom, hmask =>
      simp only
      rw [codeSwitch_eq_switchState, codeSwitch_eq_switchClaim]
      simp only [PcsProgram.bind_assoc, PcsProgram.ret_bind]
      refine lift_bind_congr (Claims.allRet_true _) fun _ _ ↦ ?_
      refine lift_bind_congr (allRet_sampleChallenges _) fun oodPoint hood ↦ ?_
      refine lift_bind_congr (allRet_sampleChallenges _) fun betas hbetas ↦ ?_
      refine lift_bind_congr (Claims.allRet_true _) fun oodValue _ ↦ ?_
      refine lift_bind_congr (Claims.allRet_true _) fun _ _ ↦ ?_
      refine lift_bind_congr (Claims.allRet_true _) fun queries _ ↦ ?_
      refine lift_bind_congr (Claims.allRet_true _) fun lam _ ↦ ?_
      refine lift_bind_congr (Claims.allRet_true _) fun leaves _ ↦ ?_
      rw [whirLevels_agree hswitch rest (index + 1) next _ _ hroom.tail
        (fun l hl ↦ hmask l (List.mem_cons_of_mem _ hl))
        (hswitch index level next rest hroom (hmask next (by simp)) _ _ hrel oodPoint betas
          hood hbetas oodValue queries lam leaves)]

/-! ## The entry -/

/-- **The WHIR programs agree** on a valid shape at out-of-domain points of `n` coordinates,
given the step `SwitchAgrees`. -/
private theorem whirAgrees_of (hswitch : SwitchAgrees) : WhirAgrees := by
  intro shape levels hladder commitment claim oodPoints h1 h2
  obtain ⟨hthree, hroom⟩ := ladder_room hladder
  have hv : Shape.Valid ⟨shape.n, shape.logInvRate⟩ := by
    by_contra hv
    simp only [ladder_eq, hv, ↓reduceIte, reduceCtorEq] at hladder
  have hz : zkLevels shape.n shape.logInvRate = levels := by
    simpa only [ladder_eq, hv, ↓reduceIte, Option.some.injEq] using hladder
  subst hz
  rcases hz : zkLevels shape.n shape.logInvRate with _ | ⟨first, rest⟩
  · rw [hz] at hthree
    simp at hthree
  obtain ⟨hn, haux⟩ := zkLevels_head hv hz
  have hmask : ∀ l ∈ first :: rest, ∀ sum, (maskWeight l.maskLen sum).length = l.maskLen :=
    fun l hl sum ↦ length_maskWeight_of_zkLevels hv (hz ▸ hl) sum
  have hclaims : ∀ c ∈ inputClaims commitment claim oodPoints,
      c.1.length = first.fold + first.mainVars := by
    intro c hc
    simp only [inputClaims, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp [hn, h1, h2]
  rw [hz] at hroom
  simp only [Model.verifyWhir, hz]
  exact whirLevels_agree hswitch rest 0 first _ _ hroom hmask fun epsilon ↦
    agrees_input first _ hclaims haux (hmask first (by simp)) epsilon

/-- **Two continuations that agree on lists of the length of the list mapped** make one
computation after a `mapM`, in a lawful monad. -/
private theorem mapM_bind_congr {M : Type → Type} [Monad M] [LawfulMonad M] {α β γ : Type}
    (g : α → M β) : ∀ (l : List α) {f f' : List β → M γ},
    (∀ xs : List β, xs.length = l.length → f xs = f' xs) → (l.mapM g >>= f) = (l.mapM g >>= f')
  | [], f, f', h => by simp [h [] rfl]
  | a :: l, f, f', h => by
    simp only [List.mapM_cons, bind_assoc, pure_bind]
    refine congrArg (g a >>= ·) (funext fun b ↦ ?_)
    exact mapM_bind_congr g l fun xs hxs ↦ h (b :: xs) (by simp [hxs])

/-- **Two continuations that agree on points of `n` coordinates** make one computation after
`oodPointsWith`, in a lawful monad. -/
private theorem bind_oodPointsWith_congr {M : Type → Type} [Monad M] [LawfulMonad M]
    (π : KeccakState → M KeccakState) (shape : Shape) (root : Digest256) {A : Type}
    {f g : List E × List E → M A}
    (h : ∀ points : List E × List E, points.1.length = shape.n → points.2.length = shape.n →
      f points = g points) :
    (oodPointsWith π shape root >>= f) = (oodPointsWith π shape root >>= g) := by
  simp only [oodPointsWith, bind_assoc, pure_bind]
  exact mapM_bind_congr _ _ fun first hfirst ↦ mapM_bind_congr _ _ fun second hsecond ↦
    h _ (by simpa using hfirst) (by simpa using hsecond)

/-- **The verifiers of an opening agree** in each lawful monad, given `WhirAgrees`. -/
private theorem verifyWith_agree (hwhir : WhirAgrees) {M : Type → Type} [Monad M] [LawfulMonad M]
    (π : KeccakState → M KeccakState) (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (proof : Proof) :
    LeanPcs.verifyWith π shape commitment claim proof =
      Model.verifyWith π shape commitment claim proof := by
  obtain ⟨n, logInvRate⟩ := shape
  have hladder := ladder_eq n logInvRate
  unfold LeanPcs.verifyWith Model.verifyWith
  by_cases hv : Shape.Valid ⟨n, logInvRate⟩
  · simp only [hv, ↓reduceIte] at hladder
    simp only [hladder, hv, ↓reduceIte]
    rcases hz : zkLevels n logInvRate with _ | ⟨first, rest⟩
    · rfl
    · rw [hz] at hladder
      dsimp only
      refine bind_oodPointsWith_congr π _ commitment.root fun oodPoints h1 h2 ↦ ?_
      rw [hwhir ⟨n, logInvRate⟩ (first :: rest) hladder commitment claim oodPoints h1 h2]
      rfl
  · simp only [hv, ↓reduceIte] at hladder
    simp only [hladder, hv, ↓reduceIte]

/-- **The two verifiers agree** on bytes, in each lawful monad, given `WhirAgrees`. -/
private theorem verifierAgrees_of (hwhir : WhirAgrees) : VerifierAgrees := by
  intro M _ _ π logInvRate claimBytes proof
  unfold LeanPcs.verifyBytesWith Model.verifyBytesWith
  cases decodeClaim logInvRate claimBytes with
  | none => rfl
  | some x =>
    obtain ⟨shape, commitment, claim⟩ := x
    exact verifyWith_agree hwhir π shape commitment claim proof

/-- **The WHIR programs agree** on a valid shape at out-of-domain points of `n` coordinates. -/
private theorem whirAgrees : WhirAgrees := whirAgrees_of agrees_switch

/-- **The two verifiers agree** on bytes, in each lawful monad. -/
theorem verifierAgrees : VerifierAgrees := verifierAgrees_of whirAgrees

/-- **The real experiment of zero knowledge** of the statement is that of the model. -/
theorem zeroKnowledgeRealExperiment_eq (adversary : ZeroKnowledgeAdversary) :
    zeroKnowledgeRealExperiment adversary = Model.Prover.zeroKnowledgeRealExperiment adversary := by
  simp only [zeroKnowledgeRealExperiment, Model.Prover.zeroKnowledgeRealExperiment,
    honestCommit_eq, honestOpen_eq whirAgrees]

/-- **The completeness experiment** of the statement is that of the model. -/
theorem completenessExperiment_eq (adversary : CompletenessAdversary) :
    completenessExperiment adversary = Model.Prover.completenessExperiment adversary := by
  have hverify : (LeanPcs.verifyBytesWith Rpm.queryPermutation : Nat → Bytes → Bytes → _) =
      Model.verifyBytesWith Rpm.queryPermutation :=
    funext fun logInvRate ↦ funext fun claimBytes ↦ funext fun proof ↦
      verifierAgrees Rpm.Comp Rpm.queryPermutation logInvRate claimBytes proof
  simp only [completenessExperiment, Model.Prover.completenessExperiment, honestCommit_eq,
    honestOpen_eq whirAgrees, proveAndVerify, Model.Prover.proveAndVerify, leanPcsVerifier]
  rw [hverify]
  rfl

end LeanPcs.Model

end
