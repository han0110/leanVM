/-
  LeanPcs.Bridge.Verifier

  The verifier relation of the bridge: a proof that the verifier of a `PcsProgram` accepts, with
  each opened row replaced by its completed leaf, is accepted by the stock run of `toStock`, with a
  hash of its own beside the permutation.
-/

module

public import LeanPcs.Bridge.Steps
public import LeanVM.Protocol.RunWithHash
import LeanVM.Protocol.OpenPruned
import LeanVM.Protocol.OpenWithHash
import LeanVM.Protocol.WithHashBridge

/-!
# The verifier relation

`runWithHash` is `run` of a `PcsProgram` with a hash `H` of its own beside the permutation `F`,
as the stock `Compile.runWithHash`: `run π` is `runWithHash` at Keccak-256 over `π`
(`run_eq_withHash`).

* **`runWithHash_toStock`**: over a partial hash and a partial permutation (`Option`), if
  `runWithHash` of `P` accepts a proof up to the bytes `t.proof`, then the stock `runWithHash` of
  `toStock count s.roots.length row P` on a proof from the stock roots returns the same value and
  the same state: the same sponge, the same reads and the same bytes left. The proof has each
  opening with its rows replaced by the completed leaves. A query cache of the random-oracle
  model, with Keccak-256 and Keccak-f as two oracles, is such a pair.
  `runWithHash_verifyWhir_toStock` is its form for an opening, from the root of level `0`, with
  `fits_verifyWhir`.
* `climbLevelsWithHash_frame`, `afterLeaves_frame`: the back of the proof that an opening reads
  does not depend on the bytes before it.
-/

namespace LeanPcs.PcsProgram

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

@[expose] public section

variable {α : Type}

/-! ## The verifier with a hash of its own -/

section Parts

variable {m : Type → Type} [Monad m] (H : Bytes → m Digest256) (F : KeccakState → m KeccakState)

/-- The completed leaves at the distinct positions, ascending, read from the back of `bytes`, and
the bytes before them (the first part of `openWith`). -/
def completedLeaves (width row : Nat) (complete : Nat → List K → List K) (positions : List Nat)
    (bytes : Bytes) : Option (List (Nat × List K) × Bytes) :=
  (positions.eraseDups.mergeSort (· ≤ ·)).foldlM (m := Option)
    (init := (([] : List (Nat × List K)), bytes)) fun (acc, bytes) q ↦
    (takeRowBack row bytes).map fun (words, bytes) ↦
      (acc ++ [(q, complete q (List.replicate (width - row) 0 ++ words))], bytes)

/-- The Merkle check of the leaves of an opening and its openings, with the hash `H` (the second
part of `openWith`). -/
def afterLeaves (root : Digest256) (height : Nat) (positions : List Nat)
    (leaves : List (Nat × List K)) (bytes : Bytes) : m (Option (List Opening × Bytes)) := do
  let nodes ← leaves.mapM fun (q, leaf) ↦ do pure (q, ← H (leaf.flatMap K.toBytes))
  match ← climbLevelsWithHash H height nodes bytes with
  | none => pure none
  | some (levels, top, bytes) =>
    if top.all (·.2 = root) then
      pure (some (positions.map (fun q ↦
        ⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [],
          levels.zipIdx.map fun (pairs, level) ↦ siblingIn pairs (q / 2 ^ level)⟩), bytes))
    else pure none

/-- **Open a commitment** with the hash `H` (`openWith`, its leaves and nodes hashed by `H`): the
completed leaves, then their Merkle check. -/
def openWithHash (root : Digest256) (height width row : Nat) (complete : Nat → List K → List K)
    (positions : List Nat) (bytes : Bytes) : m (Option (List Opening × Bytes)) :=
  match completedLeaves width row complete positions bytes with
  | none => pure none
  | some (leaves, bytes) => afterLeaves H root height positions leaves bytes

/-- **The compiled reading of a program** with the hash `H` beside the permutation `F` (`run`,
as the stock `Compile.runWithHash`). -/
def runWithHash : PcsProgram α → VerifierProgramState → m (Option (α × VerifierProgramState))
  | .ret a, s => pure (some (a, s))
  | .fail, _ => pure none
  | .read k, s => match takeScalar s.proof, s.sponge.ground with
    | some (x, rest), none => do
      let sponge ← absorb F s.sponge x dsObserve
      let read := { s.read with scalars := s.read.scalars ++ [x] }
      runWithHash (k x) { s with sponge := sponge, proof := rest, read := read }
    | _, _ => pure none
  | .sample k, s => do
    let (c, sponge) ← squeeze F s.sponge
    runWithHash (k c) { s with sponge := sponge }
  | .grind bits k, s => match takeScalar s.proof, s.sponge.ground with
    | some (n, rest), none => do
      let (pow, sponge) ← absorbNonce F s.sponge n
      let read := { s.read with scalars := s.read.scalars ++ [n] }
      if powOk bits pow then runWithHash k { s with sponge := sponge, proof := rest, read := read }
      else pure none
    | _, _ => pure none
  | .commit height width row k, s => match takeDigest s.proof, s.sponge.ground with
    | some (root, rest), none => do
      let (x0, x1) := digestHalves root
      let sponge ← absorb F s.sponge x0 dsObserve
      let sponge ← absorb F sponge x1 dsObserve
      let read := { s.read with scalars := s.read.scalars ++ [x0, x1] }
      let roots := s.roots ++ [(root, height, width, row)]
      runWithHash k { s with sponge := sponge, proof := rest, roots := roots, read := read }
    | _, _ => pure none
  | .query i ps complete k, s => match s.roots[i]? with
    | some (root, height, width, row) => do
      match ← openWithHash H root height width row complete ps s.proof with
      | some (openings, rest) =>
        let read := { s.read with openings := s.read.openings ++ [openings] }
        runWithHash (k (openings.map (·.leaf))) { s with proof := rest, read := read }
      | none => pure none
    | none => pure none

theorem stock_openWithHash_eq (root : Digest256) (height width : Nat) (positions : List Nat)
    (bytes : Bytes) :
    Compile.openWithHash H root height width width positions bytes =
      match completedLeaves width width (fun _ leaf ↦ leaf) positions bytes with
      | none => pure none
      | some (leaves, bytes) => afterLeaves H root height positions leaves bytes :=
  rfl

end Parts

/-! ## The verifier over a permutation is the form with a hash -/

section Pi

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

theorem openWith_eq_withHash (root : Digest256) (height width row : Nat)
    (complete : Nat → List K → List K) (positions : List Nat) (bytes : Bytes) :
    openWith π root height width row complete positions bytes =
      PcsProgram.openWithHash (keccak256With π) root height width row complete positions
        bytes := by
  simp only [openWith, PcsProgram.openWithHash, afterLeaves, Compile.climbLevels_eq_withHash]
  rfl

/-- **`run` over `π` is `runWithHash`** at Keccak-256 over `π` (the stock
`Compile.run_eq_withHash`). -/
theorem run_eq_withHash (P : PcsProgram α) : ∀ s : VerifierProgramState,
    run π P s = PcsProgram.runWithHash (keccak256With π) π P s := by
  induction P with
  | ret a => intro s; rfl
  | fail => intro s; rfl
  | read k ih => intro s; simp only [run, PcsProgram.runWithHash, ih]; rfl
  | sample k ih => intro s; simp only [run, PcsProgram.runWithHash, ih]
  | grind bits k ih => intro s; simp only [run, PcsProgram.runWithHash, ih]; rfl
  | commit height width row k ih => intro s; simp only [run, PcsProgram.runWithHash, ih]; rfl
  | query i ps complete k ih =>
    intro s; simp only [run, PcsProgram.runWithHash, ih, openWith_eq_withHash]; rfl

end Pi

/-! ## The back of the proof -/

section Frame

theorem takeDigestBack_frame {bytes rest : Bytes} {d : Digest256}
    (h : takeDigestBack bytes = some (d, rest)) :
    ∃ post, bytes = rest ++ post ∧ ∀ A, takeDigestBack (A ++ post) = some (d, A) := by
  obtain ⟨pre, hl, rfl⟩ := takeDigestBack_eq_some h
  refine ⟨pre, rfl, fun A ↦ ?_⟩
  have h' := h
  rw [takeDigestBack, takeBytesBack_append rest hl, Option.map_some] at h'
  rw [takeDigestBack, takeBytesBack_append A hl, Option.map_some]
  obtain ⟨hd, -⟩ := Prod.mk.inj (Option.some.inj h')
  dsimp only
  rw [hd]

theorem pairUp_frame : ∀ (nodes : List (Nat × Digest256)) (bytes : Bytes)
    {pairs : List (Nat × Digest256 × Digest256)} {rest : Bytes},
    pairUp nodes bytes = some (pairs, rest) →
      ∃ post, bytes = rest ++ post ∧ ∀ A, pairUp nodes (A ++ post) = some (pairs, A)
  | [], bytes, pairs, rest, h => by
    rw [pairUp] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], (List.append_nil _).symm, fun A ↦ by rw [List.append_nil, pairUp]⟩
  | [(i, node)], bytes, pairs, rest, h => by
    rw [pairUp] at h
    rcases hs : takeDigestBack bytes with _ | ⟨s, b0⟩
    · rw [hs] at h; simp at h
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨post, rfl, hA⟩ := takeDigestBack_frame hs
    exact ⟨post, rfl, fun A ↦ by rw [pairUp, hA A, Option.map_some]⟩
  | (i, node) :: (j, next) :: tl, bytes, pairs, rest, h => by
    rw [pairUp] at h
    split at h
    · rename_i hc
      rcases hps : pairUp tl bytes with _ | ⟨ps, b0⟩
      · rw [hps] at h; simp at h
      rw [hps] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨post, rfl, hA⟩ := pairUp_frame tl bytes hps
      refine ⟨post, rfl, fun A ↦ ?_⟩
      rw [pairUp]
      split
      · rw [hA A, Option.map_some]
      · contradiction
    · rename_i hc
      simp only [Bind.bind, Option.bind_eq_some_iff, pure] at h
      obtain ⟨⟨s, b0⟩, hs, ⟨ps, b1⟩, hps, h⟩ := h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨p0, rfl, hA0⟩ := takeDigestBack_frame hs
      obtain ⟨p1, rfl, hA1⟩ := pairUp_frame ((j, next) :: tl) _ hps
      refine ⟨p1 ++ p0, by simp, fun A ↦ ?_⟩
      rw [pairUp]
      split
      · contradiction
      · simp only [← List.append_assoc, hA0, hA1, Bind.bind, Option.bind_some, pure]
termination_by nodes => nodes.length

variable {H : Bytes → Option Digest256}

theorem climbLevelsWithHash_frame :
    ∀ (height : Nat) (nodes : List (Nat × Digest256)) {bytes : Bytes}
    {levels : List (List (Nat × Digest256 × Digest256))} {top : List (Nat × Digest256)}
    {rest : Bytes},
    climbLevelsWithHash (m := Option) H height nodes bytes = some (some (levels, top, rest)) →
      ∃ post, bytes = rest ++ post ∧
        ∀ A, climbLevelsWithHash (m := Option) H height nodes (A ++ post) =
          some (some (levels, top, A))
  | 0, nodes, bytes, levels, top, rest, h => by
    simp only [climbLevelsWithHash, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨[], (List.append_nil _).symm, fun A ↦ by simp [climbLevelsWithHash, pure]⟩
  | height + 1, nodes, bytes, levels, top, rest, h => by
    rw [climbLevelsWithHash] at h
    rcases hpu : pairUp nodes bytes with _ | ⟨pairs, b0⟩
    · simp [hpu, pure] at h
    simp only [hpu, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨up, hup, r, hr, h⟩ := h
    rcases r with _ | ⟨levels', top', b1⟩
    · simp [pure] at h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨p1, rfl, hA1⟩ := climbLevelsWithHash_frame height up hr
    obtain ⟨p0, hb, hA0⟩ := pairUp_frame nodes bytes hpu
    refine ⟨p1 ++ p0, by rw [hb, List.append_assoc], fun A ↦ ?_⟩
    rw [climbLevelsWithHash, ← List.append_assoc, hA0 (A ++ p1)]
    simp only [Bind.bind, pure] at hup ⊢
    simp only [hup, Option.bind_some, hA1 A]

theorem afterLeaves_frame {root : Digest256} {height : Nat} {positions : List Nat}
    {leaves : List (Nat × List K)} {bytes : Bytes} {openings : List Opening} {rest : Bytes}
    (h : afterLeaves (m := Option) H root height positions leaves bytes =
      some (some (openings, rest))) :
    ∃ post, bytes = rest ++ post ∧ ∀ A,
      afterLeaves (m := Option) H root height positions leaves (A ++ post) =
        some (some (openings, A)) := by
  simp only [afterLeaves, Bind.bind, Option.bind_eq_some_iff] at h
  obtain ⟨nodes, hn, r, hr, h⟩ := h
  rcases r with _ | ⟨levels, top, b1⟩
  · simp [pure] at h
  by_cases htop : (top.all fun x ↦ decide (x.2 = root)) = true
  · simp only [htop, ↓reduceIte, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨post, rfl, hA⟩ := climbLevelsWithHash_frame height nodes hr
    refine ⟨post, rfl, fun A ↦ ?_⟩
    simp only [afterLeaves, Bind.bind, pure] at hn ⊢
    simp only [hn, Option.bind_some, hA A, htop, ↓reduceIte]
  · simp [htop, pure] at h

end Frame

/-! ## The leaves -/

section Leaves

/-- The leaves that `completedLeaves` reads: one at each distinct position, in order, each the
completion of a row of `row` words. -/
theorem foldlM_completedLeaves {width row : Nat} {complete : Nat → List K → List K} :
    ∀ (qs : List Nat) (acc : List (Nat × List K)) (bytes : Bytes) {res : List (Nat × List K)}
      {rest : Bytes},
    qs.foldlM (m := Option) (init := (acc, bytes)) (fun (acc, bytes) q ↦
      (takeRowBack row bytes).map fun (words, bytes) ↦
        (acc ++ [(q, complete q (List.replicate (width - row) 0 ++ words))], bytes)) =
        some (res, rest) →
      ∃ leaves, res = acc ++ leaves ∧ leaves.map (·.1) = qs ∧ ∀ x ∈ leaves,
        ∃ words : List K, words.length = row ∧
          x.2 = complete x.1 (List.replicate (width - row) 0 ++ words)
  | [], acc, bytes, res, rest, h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, rfl, by simp⟩
  | q :: qs, acc, bytes, res, rest, h => by
    rw [List.foldlM_cons] at h
    rcases hrow : takeRowBack row bytes with _ | ⟨words, b0⟩
    · simp [hrow, Bind.bind] at h
    simp only [hrow, Option.map_some, Bind.bind, Option.bind_some] at h
    obtain ⟨leaves, rfl, hkeys, hleaves⟩ := foldlM_completedLeaves qs _ b0 h
    refine ⟨(q, complete q (List.replicate (width - row) 0 ++ words)) :: leaves, by simp,
      by simp [hkeys], fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨words, (takeRowBack_eq_some hrow).1, rfl⟩
    · exact hleaves x hx

theorem completedLeaves_some {width row : Nat} {complete : Nat → List K → List K}
    {positions : List Nat} {bytes : Bytes} {leaves : List (Nat × List K)} {rest : Bytes}
    (h : completedLeaves width row complete positions bytes = some (leaves, rest)) :
    leaves.map (·.1) = positions.eraseDups.mergeSort (· ≤ ·) ∧ ∀ x ∈ leaves,
      ∃ words : List K, words.length = row ∧
        x.2 = complete x.1 (List.replicate (width - row) 0 ++ words) := by
  obtain ⟨leaves', rfl, hkeys, hleaves⟩ := foldlM_completedLeaves _ [] bytes h
  exact ⟨by simpa using hkeys, by simpa using hleaves⟩

/-- **The stock reading of full leaves**: leaves of `width` words written in the order the
verifier reads them from the back. -/
theorem foldlM_stockLeaves {width : Nat} :
    ∀ (leaves acc : List (Nat × List K)) (bytes : Bytes), (∀ x ∈ leaves, x.2.length = width) →
      (leaves.map (·.1)).foldlM (m := Option) (init := (acc, bytes ++
          leaves.reverse.flatMap fun leaf ↦ leaf.2.flatMap K.toBytes)) (fun (acc, bytes) q ↦
        (takeRowBack width bytes).map fun (words, bytes) ↦
          (acc ++ [(q, (fun _ leaf ↦ leaf) q (List.replicate (width - width) 0 ++ words))],
            bytes)) =
        some (acc ++ leaves, bytes)
  | [], acc, bytes, _ => by simp [pure]
  | x :: leaves, acc, bytes, hw => by
    have hrow := takeRowBack_toBytes x.2
      (bytes ++ leaves.reverse.flatMap fun leaf ↦ leaf.2.flatMap K.toBytes)
    rw [hw x List.mem_cons_self] at hrow
    rw [List.map_cons, List.foldlM_cons, List.reverse_cons, List.flatMap_append,
      List.flatMap_singleton, ← List.append_assoc]
    simp only [hrow, Option.map_some, Bind.bind, Option.bind_some, Nat.sub_self,
      List.replicate_zero, List.nil_append]
    have ih := foldlM_stockLeaves leaves (acc ++ [x]) bytes
      fun y hy ↦ hw y (List.mem_cons_of_mem _ hy)
    simp only [Nat.sub_self, List.replicate_zero, List.nil_append, List.append_assoc,
      List.singleton_append] at ih
    simpa using ih

theorem completedLeaves_stock {width : Nat} {positions : List Nat}
    {leaves : List (Nat × List K)} (bytes : Bytes)
    (hkeys : leaves.map (·.1) = positions.eraseDups.mergeSort (· ≤ ·))
    (hw : ∀ x ∈ leaves, x.2.length = width) :
    completedLeaves width width (fun _ leaf ↦ leaf) positions
        (bytes ++ leaves.reverse.flatMap fun leaf ↦ leaf.2.flatMap K.toBytes) =
      some (leaves, bytes) := by
  have h := foldlM_stockLeaves leaves [] bytes hw
  rw [hkeys, List.nil_append] at h
  exact h

private theorem mem_zip_map {β : Type} {f : Nat → β} :
    ∀ {positions : List Nat} {x : Nat × β}, x ∈ positions.zip (positions.map f) →
      x.1 ∈ positions ∧ x.2 = f x.1
  | [], _, h => by simp at h
  | q :: ps, x, h => by
    rw [List.map_cons, List.zip_cons_cons] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨List.mem_cons_self, rfl⟩
    · obtain ⟨h1, h2⟩ := mem_zip_map h
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩

/-- **The opened leaves pass the check of `toStock`.** -/
theorem completes_of_completedLeaves {row : Nat} {complete : Nat → List K → List K}
    (happ : AppendsThree complete) {positions : List Nat} {leaves : List (Nat × List K)}
    (hkeys : leaves.map (·.1) = positions.eraseDups.mergeSort (· ≤ ·))
    (hleaves : ∀ x ∈ leaves, ∃ words : List K, words.length = row ∧
      x.2 = complete x.1 (List.replicate (row - row) 0 ++ words))
    (path : Nat → List Digest256) :
    Completes complete row positions ((positions.map fun q ↦
      (⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [], path q⟩ : Opening)).map (·.leaf)) := by
  intro x hx
  rw [List.map_map] at hx
  obtain ⟨hq, hx2⟩ := mem_zip_map hx
  have hmem : x.1 ∈ leaves.map (·.1) := by
    rw [hkeys, List.mem_mergeSort, List.mem_eraseDups]; exact hq
  obtain ⟨y, hy, hy1⟩ := List.mem_map.mp hmem
  have hsome : (leaves.find? (·.1 = x.1)).isSome = true :=
    List.find?_isSome.mpr ⟨y, hy, by simp [hy1]⟩
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hsome
  have hz1 : z.1 = x.1 := by simpa using List.find?_some hz
  obtain ⟨words, hwords, hzl⟩ := hleaves z (List.mem_of_find?_eq_some hz)
  obtain ⟨tail, -, htail⟩ := happ z.1 words
  have hx' : x.2 = z.2 := by simp [hx2, hz]
  rw [hx', hzl, Nat.sub_self, List.replicate_zero, List.nil_append, htail, ← hwords,
    List.take_left, ← htail, hz1]

end Leaves

/-! ## The verifier relation -/

section Relation

variable {H : Bytes → Option Digest256} {F : KeccakState → Option KeccakState}

/-- **The verifier relation.** If `runWithHash` of `P` returns `a` with the state `t`, then there
is a proof on which the stock `runWithHash` of `toStock` returns `a` with `t`, from
the stock roots: the same sponge, the same reads and the same bytes left. -/
theorem runWithHash_toStock (count : Nat) :
    ∀ (P : PcsProgram α) (s : VerifierProgramState) (row : Nat) {a : α}
      {t : VerifierProgramState},
      PcsProgram.runWithHash (m := Option) H F P s = some (some (a, t)) →
      Fits count s.roots.length P → RootsFit row s.roots →
      ∃ b, Compile.runWithHash (m := Option) H F (toStock count s.roots.length row P)
          { s with proof := b, roots := stockRoots count s.roots } =
        some (some (a, { t with roots := stockRoots count t.roots }))
  | .ret a', s, _, a, t, h, _, _ => by
    simp only [PcsProgram.runWithHash, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨s.proof, rfl⟩
  | .fail, s, _, a, t, h, _, _ => by simp [PcsProgram.runWithHash, pure] at h
  | .read k, s, row, a, t, h, hfit, hroots => by
    rcases hx : takeScalar s.proof with _ | ⟨x, rest⟩
    · simp [PcsProgram.runWithHash, hx] at h
    rcases hg : s.sponge.ground with _ | g
    swap
    · simp [PcsProgram.runWithHash, hx, hg] at h
    simp only [PcsProgram.runWithHash, hx, hg, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨sponge, hsp, h⟩ := h
    obtain ⟨b, hrun⟩ := runWithHash_toStock count (k x) _ row h (hfit x) hroots
    refine ⟨x.toBytes ++ b, ?_⟩
    simp only [toStock, Compile.runWithHash, takeScalar_toBytes_append, hg, Bind.bind, hsp,
      Option.bind_some]
    exact hrun
  | .sample k, s, row, a, t, h, hfit, hroots => by
    simp only [PcsProgram.runWithHash, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨c, sponge⟩, hsq, h⟩ := h
    obtain ⟨b, hrun⟩ := runWithHash_toStock count (k c) _ row h (hfit c) hroots
    refine ⟨b, ?_⟩
    simp only [toStock, Compile.runWithHash, Bind.bind, hsq, Option.bind_some]
    exact hrun
  | .grind bits k, s, row, a, t, h, hfit, hroots => by
    rcases hx : takeScalar s.proof with _ | ⟨n, rest⟩
    · simp [PcsProgram.runWithHash, hx] at h
    rcases hg : s.sponge.ground with _ | g
    swap
    · simp [PcsProgram.runWithHash, hx, hg] at h
    simp only [PcsProgram.runWithHash, hx, hg, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pow, sponge⟩, hsp, h⟩ := h
    by_cases hpow : powOk bits pow = true
    swap
    · simp [hpow, pure] at h
    simp only [hpow, ↓reduceIte] at h
    obtain ⟨b, hrun⟩ := runWithHash_toStock count k _ row h hfit hroots
    refine ⟨n.toBytes ++ b, ?_⟩
    simp only [toStock, Compile.runWithHash, takeScalar_toBytes_append, hg, Bind.bind, hsp,
      Option.bind_some, hpow, ↓reduceIte]
    exact hrun
  | .commit height width row' k, s, row, a, t, h, hfit, hroots => by
    rcases hx : takeDigest s.proof with _ | ⟨root, rest⟩
    · simp [PcsProgram.runWithHash, hx] at h
    rcases hg : s.sponge.ground with _ | g
    swap
    · simp [PcsProgram.runWithHash, hx, hg] at h
    simp only [PcsProgram.runWithHash, hx, hg, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨sp0, hsp0, sp1, hsp1, h⟩ := h
    obtain ⟨rfl, hfit⟩ := hfit
    obtain ⟨b, hrun⟩ := runWithHash_toStock count k _ width h
      (by simpa using hfit) (hroots.append root height width)
    refine ⟨digestBytes root ++ b, ?_⟩
    simp only [toStock, Compile.runWithHash, takeDigest_digestBytes_append, hg, Bind.bind, hsp0,
      hsp1, Option.bind_some]
    rw [stockRoots_append, List.length_append, List.length_singleton] at hrun
    exact hrun
  | .query i ps complete k, s, row, a, t, h, hfit, hroots => by
    rcases hroot : s.roots[i]? with _ | ⟨root, height, width, row'⟩
    · simp [PcsProgram.runWithHash, hroot] at h
    obtain rfl : width = row' := hroots.1 _ (List.mem_of_getElem? hroot)
    simp only [PcsProgram.runWithHash, hroot, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨r, hopen, h⟩ := h
    rcases r with _ | ⟨openings, rest⟩
    · simp [pure] at h
    simp only at h
    rw [PcsProgram.openWithHash] at hopen
    rcases hleaves : completedLeaves width width complete ps s.proof with _ | ⟨leaves, b0⟩
    · rw [hleaves] at hopen; simp [pure] at hopen
    rw [hleaves] at hopen
    simp only at hopen
    obtain ⟨hkeys, hshape⟩ := completedLeaves_some hleaves
    obtain ⟨post, -, hframe⟩ := afterLeaves_frame hopen
    obtain ⟨b, hrun⟩ := runWithHash_toStock count (k (openings.map (·.leaf)))
      { s with proof := rest, read := { s.read with openings := s.read.openings ++ [openings] } }
      row h (hfit.2 _) hroots
    refine ⟨b ++ post ++ leaves.reverse.flatMap fun leaf ↦ leaf.2.flatMap K.toBytes, ?_⟩
    obtain ⟨path, hops⟩ : ∃ path : Nat → List Digest256, openings = ps.map fun q ↦
        (⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [], path q⟩ : Opening) := by
      simp only [afterLeaves, Bind.bind, Option.bind_eq_some_iff] at hopen
      obtain ⟨nodes, -, r, -, hopen⟩ := hopen
      rcases r with _ | ⟨levels, top, b1⟩
      · simp [pure] at hopen
      by_cases htop : (top.all fun x ↦ decide (x.2 = root)) = true
      · simp only [htop, ↓reduceIte, pure, Option.some.injEq, Prod.mk.injEq] at hopen
        exact ⟨_, hopen.1.symm⟩
      · simp [htop, pure] at hopen
    simp only [toStock, Compile.runWithHash, getElem?_stockRoots, hroot, Option.map_some]
    have hw : ∀ x ∈ leaves, x.2.length = width + levelExtra count i := fun x hx ↦ by
      obtain ⟨words, hwords, hx2⟩ := hshape x hx
      simp [hx2, length_complete hfit.1, hwords]
    rw [stock_openWithHash_eq, completedLeaves_stock _ hkeys hw]
    simp only [hframe, Bind.bind, Option.bind_some]
    have hfit1 := hfit.1
    by_cases hlast : i + 1 = count
    · simp only [hlast, ↓reduceIte] at hfit1 ⊢
      obtain rfl := hroots.last hroot (hlast.trans hfit1.1)
      have hcheck := completes_of_completedLeaves hfit1.2 hkeys hshape path
      rw [← hops] at hcheck
      simp only [VerifierProgram.require, hcheck, ↓reduceIte, VerifierProgram.bind]
      exact hrun
    · simp only [hlast, ↓reduceIte]
      exact hrun

/-- **The verifier relation of an opening**: if `runWithHash` of `verifyWhir` from the root of
level `0` returns, then the stock run of `stockClaimProgram` on a proof returns the same, from the
root declared with leaves of `lanes` words and `levelExtra`. -/
theorem runWithHash_verifyWhir_toStock (shape : Shape)
    (commitment : Commitment) (claim : PcsClaim shape.n) (oodPoints : List E × List E)
    (sponge : Sponge) (proof : Bytes)
    (height : Nat) (read : Read) {a : List (List E)} {t : VerifierProgramState}
    (h : PcsProgram.runWithHash (m := Option) H F
      (Model.verifyWhir shape commitment claim oodPoints)
      ⟨sponge, proof, [(commitment.root, height, shape.lanes, shape.lanes)], read⟩ =
        some (some (a, t))) :
    ∃ b, Compile.runWithHash (m := Option) H F
          (stockClaimProgram shape commitment claim oodPoints)
          ⟨sponge, b, stockRoots (Model.zkLevels shape.n shape.logInvRate).length
            [(commitment.root, height, shape.lanes, shape.lanes)], read⟩ =
        some (some (a, { t with
          roots := stockRoots (Model.zkLevels shape.n shape.logInvRate).length t.roots })) :=
  runWithHash_toStock _ _ _ _ h (fits_verifyWhir shape commitment claim oodPoints)
    ⟨by simp, by simp⟩

end Relation

end

end LeanPcs.PcsProgram
