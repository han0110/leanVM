import LeanPcs.Fast.Prover
import Security.LeanPcsCompleteness

/-!
# `lean-pcs-diff`, the statement's prover and verifier of leanPCS against the Rust's bytes

`lake exe lean-pcs-diff <case dir> ...` reads each case directory that the Rust example
`crates/lean_pcs/prover/examples/export.rs` writes, and checks the statement against it.

* **The prover.** It runs the statement's samplers (`sampleCommitRandomness`,
  `sampleProveRandomness`) on the Rust prover's 64-bit draws, one coin a draw, every draw used,
  then the honest `commit` and `prove` with Keccak-f[1600] in `Id`, at `2^64` nonces per grind,
  every nonce the Rust's search tries. It compares the commitment, the claim and the proof with the
  Rust's bytes and prints the first byte that differs.
* **The verifier.** It runs `verifyBytesWith` on the Rust's claim and proof and on each mutation of
  `mutations.txt`, and compares each verdict with the Rust verifier's. The first line must be the
  honest proof, which both accept, and at least one mutation must follow. It fails if either
  verifier accepts a mutation, and on a panic of the Rust verifier.

The prover and the verifier run as their copies of `LeanPcs.Fast`, which encode by the NTT and
multiply in `E` on machine words. It prints the times, and its exit code is `1` on a difference, on
a draw left over or missing, and on a case that it cannot read: a word file whose length is not a
multiple of 8 bytes, or a `shape.txt` that is not the `n` of the claim and a rate exponent.
-/

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanPcs

namespace LeanPcsDiff

/-- The little-endian 64-bit words of the bytes, none if their length is not a multiple of 8. -/
def lanes (bytes : ByteArray) : Option (List UInt64) :=
  if bytes.size % 8 = 0 then
    some <| (List.range (bytes.size / 8)).map fun i ↦
      (List.range 8).foldr (fun b w ↦ (w <<< 8) ||| (bytes.get! (8 * i + b)).toUInt64) 0
  else none

/-- The coins on the draws, a draw for each coin of `2^64` values, every draw used. -/
def onDraws {α : Type} (coins : Rpm.Coins α) (draws : List UInt64) : Except String α := do
  let answer (q : Nat) : StateT (List UInt64) (Except String) (Fin (q + 1)) := do
    match ← get with
    | draw :: rest =>
      unless q = 2 ^ 64 - 1 do throw s!"a coin of {q + 1} values"
      set rest
      return ⟨draw.toNat % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
    | [] => throw "the draws run out"
  let (value, rest) ← (Rpm.Free.interp answer coins).run draws
  unless rest.isEmpty do throw s!"{rest.length} draws left over"
  return value

/-- The first offset where the bytes differ, with both bytes, or none if they are equal. -/
def firstDifference (lean rust : Bytes) : Option String :=
  if lean = rust then none
  else
    let i := ((lean.zip rust).findIdx? fun (a, b) ↦ a ≠ b).getD (min lean.length rust.length)
    some s!"byte {i} of {lean.length} (Lean) and {rust.length} (Rust), Lean {lean[i]?}, \
      Rust {rust[i]?}"

/-- The seconds since `start`, a time in milliseconds. -/
def since (start : Nat) : IO Float := do
  return ((← IO.monoMsNow) - start).toFloat / 1000

/-- Prints the failure and returns `false`. -/
def fail (dir what : String) : IO Bool := do
  IO.println s!"{dir}: FAIL {what}"
  return false

/-- The statement's prover on the words, the point and the coins of the case against the Rust's
commitment, claim and proof. It returns whether they are equal. -/
def checkProver (dir : String) (shape : Shape) (point : Vector E shape.n)
    (claimBytes rustProof : Bytes) : IO Bool := do
  let read := fun (p : String) ↦ IO.FS.readBinFile (dir ++ "/" ++ p)
  let readLanes := fun (p : String) ↦ do
    match lanes (← read p) with
    | some words => pure words
    | none => throw (IO.userError s!"{p} is not a list of 8-byte words")
  let words := (← readLanes "words.bin").toArray
  unless words.size = 2 ^ shape.n do return ← fail dir "words.bin does not hold 2^n words"
  let wordVector : Vector K (2 ^ shape.n) := Vector.ofFn fun i ↦ K.ofLane words[i]!
  let commitDraws ← readLanes "commit_coins.bin"
  let r ← match onDraws (Prover.sampleCommitRandomness shape) commitDraws with
    | .ok r => pure r
    | .error e => return ← fail dir s!"the draws of commit: {e}"
  let openDraws ← readLanes "open_coins.bin"
  let coins ← match onDraws (Prover.sampleProveRandomness shape) openDraws with
    | .ok coins => pure coins
    | .error e => return ← fail dir s!"the draws of open: {e}"
  let start ← IO.monoMsNow
  let some committed := Prover.commit (M := Id) keccakF1600 shape wordVector r
    | fail dir "commit gives none"
  if let some d := firstDifference committed.commitment.bytes (← read "commitment.bin").toList then
    return ← fail dir s!"the commitment differs at {d}"
  let commitTime ← since start
  let claim := committed.claimAt point
  if let some d := firstDifference (LeanPcs.claimBytes shape committed.commitment claim)
      claimBytes then
    return ← fail dir s!"the claim differs at {d}"
  let start ← IO.monoMsNow
  let some proof := Prover.prove (M := Id) keccakF1600 committed point coins (2 ^ 64)
    | fail dir "prove gives none"
  if let some d := firstDifference proof rustProof then
    return ← fail dir s!"the proof differs at {d}"
  IO.println s!"{dir}: commitment, claim and {proof.length} proof bytes equal, commit \
    {commitTime} s, open {← since start} s"
  return true

/-- The bytes after a mutation of kind `kind` with the parameters `a`, `b`: a bit flip, a cut, an
append or a replaced byte. -/
def mutate (kind : String) (a b : Nat) (bytes : Bytes) : Option Bytes :=
  match kind with
  | "none" => some bytes
  | "flip" => some (bytes.modify a (· ^^^ (2 ^ b).toUInt8))
  | "cut" => some (bytes.take a)
  | "append" => some (bytes ++ List.replicate a b.toUInt8)
  | "replace" => some (bytes.set a b.toUInt8)
  | _ => none

/-- The rate exponent, the claim and the proof of a line of `mutations.txt`, and the Rust's
verdict, `accept` or `reject`. A line with another verdict, `panic` included, does not parse. -/
def mutation (logInvRate : Nat) (claimBytes proof : Bytes) (line : String) :
    Option (Nat × Bytes × Bytes × Bool) :=
  match line.splitOn " " with
  | [target, kind, a, b, verdict, _] => do
    let a ← a.toNat?
    let b ← b.toNat?
    let accept ← match verdict with
      | "accept" => some true
      | "reject" => some false
      | _ => none
    match target, kind with
    | "proof", _ => return (logInvRate, claimBytes, ← mutate kind a b proof, accept)
    | "claim", _ => return (logInvRate, ← mutate kind a b claimBytes, proof, accept)
    | "rate", "set" => return (a, claimBytes, proof, accept)
    | _, _ => none
  | _ => none

/-- The statement's verifier on the Rust's proof and on each mutation against the Rust verifier's
verdicts, the mutations in parallel. It returns whether the first line is the honest proof, at
least one mutation follows, all verdicts agree, and no verifier accepts a mutation. -/
def checkVerifier (dir : String) (logInvRate : Nat) (claimBytes rustProof : Bytes) : IO Bool := do
  let lines := ((← IO.FS.readFile (dir ++ "/mutations.txt")).splitOn "\n").filter (· ≠ "")
  let start ← IO.monoMsNow
  let some cases := lines.mapM (mutation logInvRate claimBytes rustProof)
    | fail dir "a line of mutations.txt does not parse"
  unless (lines.head?.map (·.startsWith "proof none 0 0 accept honest")).getD false do
    return ← fail dir "the first line of mutations.txt is not the accepted honest proof"
  unless 2 ≤ lines.length do return ← fail dir "mutations.txt has no mutation"
  let tasks := cases.map fun (logInvRate, claim, proof, _) ↦
    Task.spawn fun _ ↦ Id.run (verifyBytesWith (M := Id) keccakF1600 logInvRate claim proof)
  let mut agree := true
  for ((line, (_, _, _, rust), task), i) in (lines.zip (cases.zip tasks)).zipIdx do
    unless task.get == rust do
      IO.println s!"{dir}: FAIL the verdict of `{line}`: Lean {task.get}, Rust {rust}"
      agree := false
    if i == 0 && !task.get then
      IO.println s!"{dir}: FAIL the Lean verifier rejects the honest proof"
      agree := false
    if i > 0 && (task.get || rust) then
      IO.println s!"{dir}: FAIL a verifier accepts the mutation `{line}`"
      agree := false
  IO.println s!"{dir}: {lines.length} verdicts (the honest proof and its mutations) \
    {if agree then "equal" else "differ"}, {← since start} s"
  return agree

/-- The check of one case directory. It returns whether all agree. -/
def check (dir : String) : IO Bool := do
  let claimBytes := (← IO.FS.readBinFile (dir ++ "/claim.bin")).toList
  let rustProof := (← IO.FS.readBinFile (dir ++ "/proof.bin")).toList
  let some [n, logInvRate] :=
      ((← IO.FS.readFile (dir ++ "/shape.txt")).trimAscii.toString.splitOn " ").mapM String.toNat?
    | fail dir "shape.txt is not two numbers"
  let some ⟨shape, _, claim⟩ := decodeClaim logInvRate claimBytes
    | fail dir "the claim does not decode"
  unless shape.n = n do return ← fail dir s!"shape.txt has n = {n}, the claim {shape.n}"
  let prover ← checkProver dir shape claim.point claimBytes rustProof
  let verifier ← checkVerifier dir logInvRate claimBytes rustProof
  return prover && verifier

end LeanPcsDiff

open LeanPcsDiff in
def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: lean-pcs-diff <case dir> ..."
    return 2
  let results ← args.mapM fun dir ↦ do
    try check dir catch e => fail dir s!"the case does not run: {e}"
  return if results.all id then 0 else 1
