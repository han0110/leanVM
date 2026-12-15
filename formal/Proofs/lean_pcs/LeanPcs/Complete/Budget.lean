/-
  LeanPcs.Complete.Budget

  The calls of the honest commitment and of the guards of the honest opening.
-/

module

public import LeanPcs.Zk.Games.Budget
public import LeanPcs.Complete.Rom
import LeanPcs.ToVCVio.QueryCost
import LeanVM.Protocol.KeccakHash
import LeanVM.Protocol.OpenPruned
import LeanVM.Protocol.OpenWithHash
import LeanVM.Protocol.WithHashBridge

/-!
# The call budget of completeness

`Zk/Games/Budget.lean` counts the calls of the honest commitment and opening over the calls of
the zero-knowledge game (`commitCalls`, `openCalls`). Here the same counts hold over a hash `H`
and a permutation `F` of their own, at any weights where a hash of `b` bytes weighs at most
`b / rate + 1` and a call of `F` at most one. The moves and the replay
(`Zk.queryCostAtMost_runWithHash`) come from `Zk/Games/Budget.lean`.

* `queryCostAtMost_runFromWithHash`: the run of the honest program weighs at most the verifier's
  program's weight (`PcsCalls`).
* `queryCostAtMost_openCheck`: the guards of the honest opening weigh at most `openCalls`.
* `queryCostAtMost_commit`: the honest commitment weighs at most `commitCalls`.
-/

namespace LeanPcs.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanPcs LeanPcs.Prover
  LeanPcs.Zk OracleComp OracleSpec Common

@[expose] public section

/-! ## The calls over a hash and a permutation of their own -/

private theorem length_elementBytes (x : E) : (elementBytes x).length = 24 := by
  simp [elementBytes, E.toBytes, kBytes_length]

section Moves

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → ℕ}
  (H : Bytes → OracleComp spec Digest256) (F : KeccakState → OracleComp spec KeccakState)
  (hH : ∀ d, QueryCostAtMost (H d) w (d.length / rate + 1))
  (hF : ∀ x, QueryCostAtMost (F x) w 1)

section Hash

include hH

/-- **A tree of `2^h` leaves of at most `W` words** hashes each leaf in `8 W / rate + 1` calls and
each parent in one. -/
theorem queryCostAtMost_buildTreeWithHash (h W : ℕ) (word : Word)
    (hw : ∀ i, (word i).length ≤ W) :
    QueryCostAtMost (buildTreeWithHash H h word) w (2 ^ h * (8 * W / rate + 2)) := by
  have hleaf : ∀ i, QueryCostAtMost (H ((word i).flatMap K.toBytes)) w (8 * W / rate + 1) :=
    fun i ↦ (hH _).mono (by
      rw [length_flatMap_toBytes]
      have := Nat.div_le_div_right (c := rate) (Nat.mul_le_mul_left 8 (hw i))
      omega)
  unfold buildTreeWithHash leafDigestsWithHash
  rw [Array.mapM_eq_mapM_toList, Array.toList_range]
  have hl := mapM_cost _ _ hleaf (List.range (2 ^ h))
  rw [List.length_range] at hl
  exact (((isWeightBound_map _ hl).bind fun _ ↦ (queryCostAtMost_levelsWithHash H hH h _).bind
    fun _ ↦ isWeightBound_pure _ _ 0).mono (by rw [Nat.mul_add, Nat.mul_add]; omega))

/-- The out-of-domain points make `2 n` calls, one for each hash. -/
theorem queryCostAtMost_oodPointsWithHash (shape : Shape) (root : Digest256) :
    QueryCostAtMost (Sound.oodPointsWithHash H shape root) w (2 * shape.n) := by
  have hs : ∀ k j : ℕ, QueryCostAtMost (do
      let digest ← H ("leanPCS-ood".toUTF8.toList ++
        [version.toUInt8, shape.n.toUInt8] ++ digestBytes root ++ [k.toUInt8, j.toUInt8])
      pure (elementOfBytes ((digestBytes digest).drop (32 - 24)))) w 1 := fun k j ↦ by
    have hlabel : ("leanPCS-ood".toUTF8.toList).length = 11 := by decide +kernel
    refine ((hH _).bind (b := 0) fun _ ↦ isWeightBound_pure _ _ _).mono ?_
    simp only [List.length_append, hlabel, List.length_cons, List.length_nil, digestBytes_length,
      rate]
    omega
  have h0 := mapM_cost _ 1 (hs 0) (List.range shape.n)
  have h1 := mapM_cost _ 1 (hs 1) (List.range shape.n)
  rw [List.length_range, Nat.mul_one] at h0 h1
  exact (h0.bind fun _ ↦ h1.bind (b := 0) fun _ ↦ isWeightBound_pure _ _ _).mono (by omega)

include hF in
/-- The seed hashes the bytes of the claim, at most `106 + 24 n`, and makes one more call. -/
theorem queryCostAtMost_claimSeedWithHash (shape : Shape)
    (commitment : Commitment) (claim : PcsClaim shape.n) :
    QueryCostAtMost (Sound.claimSeedWithHash H F shape commitment claim) w
      ((106 + 24 * shape.n) / rate + 2) := by
  refine ((hH _).bind fun _ ↦ hF _).mono ?_
  have hl : ∀ l : List E, (l.flatMap elementBytes).length = 24 * l.length := fun l ↦ by
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.flatMap_cons, length_elementBytes, ih]; ring
  simp only [claimBytes, Commitment.bytes, List.length_append, hl, length_elementBytes,
    digestBytes_length, Vector.length_toList, List.length_cons, List.length_nil, rate]
  omega

include hF in
/-- **The calls of the run of the honest program** (`Zk.queryCostAtMost_zkRunFrom` over a hash
and a permutation of their own) are at most the program's weight at `runWeights`, against a
prover's program whose commitments have rows of at most `W` words. -/
theorem queryCostAtMost_runFromWithHash (fuel height width W : ℕ) {α β : Type} :
    ∀ (P : PcsProgram α) (S : Option (Script β)) (sp : Sponge) (cs : List (Tree × ℕ)) (n : ℕ)
      (Q : α → Prop),
      PcsCalls (runWeights fuel W) height width P n Q → (∀ s ∈ S, WordsLE W s) →
      QueryCostAtMost (Prover.runFromWithHash H F fuel P S sp cs) w n
  | .ret _, _, _, _, _, _, _, _ => isWeightBound_pure _ _ _
  | .fail, _, _, _, _, _, _, _ => isWeightBound_pure _ _ _
  | .read k, S, sp, cs, n, Q, hp, hS =>
    ((queryCostAtMost_absorb F hF _ _ _).bind fun _ ↦
      (queryCostAtMost_runFromWithHash fuel height width W _ _ _ _ _ Q (hp.2 _)
        (wordsLE_after hS).1).bind (b := 0) fun _ ↦ isWeightBound_pure _ _ _).mono
      (by have := hp.1; omega)
  | .sample k, S, sp, cs, n, Q, hp, hS =>
    ((queryCostAtMost_squeeze F hF _).bind (b := n - 1) fun _ ↦
      queryCostAtMost_runFromWithHash fuel height width W _ _ _ _ _ Q (hp.2 _)
        ((wordsLE_after hS).2.1 _)).mono (by have := hp.1; omega)
  | .grind bits k, S, sp, cs, n, Q, hp, hS => by
    have h1 := hp.1
    simp only [runWeights] at h1
    refine ((queryCostAtMost_findNonceM F hF _ _ _).bind
      (b := 2 + (n - (2 * fuel + 2))) fun o ↦ ?_).mono (by omega)
    rcases o with _ | m
    · exact isWeightBound_pure _ _ _
    · exact (queryCostAtMost_absorbNonce F hF _ _).bind fun _ ↦
        (queryCostAtMost_runFromWithHash fuel height width W _ _ _ _ _ Q hp.2
          (wordsLE_after hS).2.2.1).bind (b := 0) fun _ ↦ isWeightBound_pure _ _ _
  | .commit ht _ row k, S, sp, cs, n, Q, hp, hS => by
    have h1 := hp.2.2.2.1
    simp only [runWeights] at h1
    exact ((queryCostAtMost_buildTreeWithHash H hH ht W _ (wordsLE_after hS).2.2.2.2.2).bind
      fun _ ↦ (queryCostAtMost_absorb F hF _ _ _).bind fun _ ↦
      (queryCostAtMost_absorb F hF _ _ _).bind fun _ ↦
      (queryCostAtMost_runFromWithHash fuel height width W _ _ _ _ _ Q hp.2.2.2.2
        (wordsLE_after hS).2.2.2.1).bind (b := 0) fun _ ↦ isWeightBound_pure _ _ _).mono
      (by simp only [runWeights]; omega)
  | .query i ps c k, S, sp, cs, n, Q, hp, hS => by
    simp only [Prover.runFromWithHash]
    split
    · exact isWeightBound_pure _ _ _
    · refine ((queryCostAtMost_runFromWithHash fuel height width W _ _ _ _ _ Q (hp.2.2 _)
        ((wordsLE_after hS).2.2.2.2.1 _)).bind (b := 0) fun _ ↦ isWeightBound_pure _ _ _).mono ?_
      simp [runWeights]

include hF in
/-- **The guards of the honest opening make at most `openCalls` calls** (`openCheck`, as
`Zk.queryCostAtMost_zkOpen`), where the levels fit (`openFits`). -/
theorem queryCostAtMost_openCheck {shape : Shape} (s : Committed shape)
    (point : Vector E shape.n) (coins : List SwitchRandomness) (fuel : ℕ)
    (hfits : openFits shape.n shape.logInvRate = true) :
    QueryCostAtMost (openCheck H F s point coins fuel) w
      (openCalls shape.n shape.logInvRate fuel) := by
  unfold openCheck openCalls
  unfold openFits at hfits
  split
  swap
  · exact isWeightBound_pure _ _ _
  rcases hl : Model.zkLevels shape.n shape.logInvRate with _ | ⟨first, rest⟩
  · exact isWeightBound_pure _ _ _
  rw [hl] at hfits
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfits
  dsimp only
  have hlanes : shape.lanes ≤ openWidth shape.n (first :: rest) := le_max_left _ _
  have hcalls : ∀ (w : Weights) (z : List E × List E), PcsCalls w first.logDomain
      (openWidth shape.n (first :: rest))
      (Model.verifyWhir shape s.commitment (s.claimAt point) z)
      (levelsCalls w (first :: rest)) fun _ ↦ True := fun w z ↦ by
    unfold Model.verifyWhir
    rw [hl]
    exact calls_whirLevels 0 (first :: rest) _ hfits.1
  refine QueryCostAtMost.mono ?_ (Nat.add_assoc _ _ _).ge
  refine QueryCostAtMost.mono ?_ (Nat.add_assoc _ _ _).ge
  refine (queryCostAtMost_oodPointsWithHash H hH _ _).bind fun z ↦ ?_
  refine (queryCostAtMost_claimSeedWithHash H F hH hF _ _ _).bind fun seed ↦ ?_
  refine (queryCostAtMost_runFromWithHash H F hH hF fuel _ _ _ _ _ _ _ _ _ (hcalls _ _)
    ?_).bind fun o ↦ ?_
  · rintro _ ⟨⟩
    exact wordsLE_proveWhir _ _ _ _ hfits.2
  rcases o with _ | proof
  · exact isWeightBound_pure _ _ _
  refine ((queryCostAtMost_runWithHash H F hH hF _ _ _ _ _ _ (hcalls _ _) ?_).bind (b := 0)
    fun o ↦ ?_).mono le_rfl
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨le_rfl, hlanes, hlanes⟩
  · rcases o with _ | ⟨_, _⟩ <;> exact isWeightBound_pure _ _ _

end Hash

include hF in
/-- **The honest commitment makes at most `commitCalls` calls** over a permutation `F` of one
call each (`Zk.queryCostAtMost_zkCommit`). -/
theorem queryCostAtMost_commit (shape : Shape)
    (words : Vector K (2 ^ shape.n)) (r : LaneRandomness K) :
    QueryCostAtMost (Model.Prover.commit F shape words r) w
      (commitCalls shape.n shape.logInvRate) := by
  have hH := queryCostAtMost_keccak256With F hF
  unfold Model.Prover.commit commitCalls
  split
  · rcases hl : Model.zkLevels shape.n shape.logInvRate with _ | ⟨first, rest⟩
    · exact isWeightBound_pure _ _ _
    · simp only [LeanVM.Prover.buildTreeM_eq_withHash]
      refine (queryCostAtMost_buildTreeWithHash _ hH _ (2 ^ firstFold shape.n) _
        (fun v ↦ ?_)).bind fun _ ↦
          (queryCostAtMost_oodPointsWithHash _ hH shape _).bind (b := 0) fun _ ↦
            isWeightBound_pure _ _ _
      simp only [Model.Prover.firstWord, Model.Prover.levelLanes, List.length_map,
        List.length_range, fold_of_zkLevels hl, le_refl]
  · exact isWeightBound_pure _ _ _

end Moves

end

end LeanPcs.Complete
