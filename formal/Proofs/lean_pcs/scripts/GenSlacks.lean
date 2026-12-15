import LeanPcs.Model.Verifier
import LeanPcs.Parameters.Johnson
import LeanVM.Protocol.ToArkLib.Whir.JohnsonCount

/-! Prints `zkSlackTable` of `LeanPcs/Parameters/Deployed.lean`, the multiplicity of each level of
`Model.zkLevels n logInvRate` for every `n` and `logInvRate` in scope. It runs the query search's
choice of the slacks (`crates/lean_pcs/verifier/tests/whir_table/search.rs`, `least_slacks` and
`slacks`) at the field of the statement and `securityBits`, on the levels of the base. A search
that does not stop within its fuel fails, as a search of the Rust that finds no slack panics.

Run it from the package directory. The first command builds the three imports, so that the
script does not read a stale build of the verifier. Then replace `zkSlackTable` in
`Parameters/Deployed.lean` with the output.

```
lake build +LeanPcs.Model.Verifier +LeanPcs.Parameters.Johnson \
  +LeanVM.Protocol.ToArkLib.Whir.JohnsonCount
lake env lean --run scripts/GenSlacks.lean > /tmp/table.lean
```

The kernel check of `Parameters/Deployed.lean` verifies every row of the table that it writes. -/

open LeanPcs LeanPcs.Params LeanVM.Parameters
open LeanVM.Protocol.Compile (securityBits)

/-- The level past the last. -/
def noLevel : Level := ⟨0, 0, 0, 0, 0, 0, 0⟩

def designLogE : Nat := 8 * (elementBytes 0).length

/-- The threshold, the list and the exception count of `level` at `m`, none past the length. -/
def slack (level : Level) (m : Nat) : Option (Nat × Nat × Nat) :=
  let N := 2 ^ level.logDomain
  let D := level.laneLen - 1
  let A := agreement N D m
  if A ≤ N then some (A, LeanVM.Protocol.Whir.jl N A D, exceptions N D m A) else none

def countHolds (count : Nat) : Bool := count * 2 ^ securityBits ≤ 2 ^ designLogE

def queryHolds (level : Level) (A nextList : Nat) : Bool :=
  let N := 2 ^ level.logDomain
  let t := level.queries
  let q := 2 ^ designLogE
  ((A - 1) ^ t * q + nextList * (t + 1) * N ^ t) * 2 ^ securityBits ≤
    2 ^ Whir.queryGrindingBits * q * N ^ t

/-- A count over `|E|^2` is at most `2^-securityBits`. -/
def countHolds2 (count : Nat) : Bool := count * 2 ^ securityBits ≤ 2 ^ (2 * designLogE)

def listHolds (n : Nat) (levels : List Level) (i : Nat) (s : Nat × Nat × Nat) : Bool :=
  let level := levels.getD i noLevel
  let (_, L, B) := s
  let pairs := L * (L - 1) / 2
  let ood := if i = 0 then countHolds2 (pairs * n ^ 2)
    else countHolds (pairs * ((levels.getD (i - 1) noLevel).logLaneLen + 1))
  let batch := if i = 0 then 3 * L else L
  let fold := 2 ^ (level.fold - 1) * B + 2 * L
  let base := if i + 1 = levels.length then B + L else 0
  ood && [batch, fold, base].all countHolds

/-- The search fuel, past the stopping point of every search of the levels in scope. -/
def fuel : Nat := 1000000

/-- The least slack of level `i`: the last `m` from `3` on whose list messages hold, the search
stopping at the first `m` past the length or whose list messages fail. -/
def leastSlack (n : Nat) (levels : List Level) (i : Nat) : IO (Nat × Nat × Nat) := do
  let stop (best : Option (Nat × Nat × Nat)) : IO (Nat × Nat × Nat) :=
    best.getDM (throw (IO.userError s!"n {n}: no slack at level {i}"))
  let mut best := none
  for m in [3:fuel] do
    let some s := slack (levels.getD i noLevel) m | return ← stop best
    if !listHolds n levels i s then return ← stop best
    best := some s
  throw (IO.userError s!"n {n}: the search of level {i} does not stop")

/-- The multiplicity of level `i`: the least `m` whose query message holds. -/
def levelMultiplicity (n : Nat) (levels : List Level) (i : Nat) : IO Nat := do
  let level := levels.getD i noLevel
  let nextList ← if i + 1 < levels.length then (·.2.1) <$> leastSlack n levels (i + 1)
    else pure 0
  for m in [3:fuel] do
    if let some (A, _, _) := slack level m then
      if queryHolds level A nextList then return m
  throw (IO.userError s!"n {n}: no multiplicity at level {i}")

/-- The rows of the rate exponent `logInvRate`, one list of multiplicities for each `n`, wrapped
at 100 characters, the last closed by `close`. -/
def block (logInvRate : Nat) (close : String) : IO (List String) := do
  let mut rows : List String := []
  for n in List.range' minVariables (maxVariables + 1 - minVariables) do
    let levels := Model.zkLevels n logInvRate
    let ms ← (List.range levels.length).mapM (levelMultiplicity n levels)
    rows := rows ++ [s!"[{", ".intercalate (ms.map toString)}]"]
  let mut lines : List String := []
  let mut line := "  ["
  for (row, k) in rows.zipIdx do
    let piece := row ++ (if k + 1 = rows.length then "]" ++ close else ",")
    let sep := if line = "  [" then "" else " "
    if line.length + sep.length + piece.length > 100 then
      lines := lines ++ [line]
      line := "   " ++ piece
    else
      line := line ++ sep ++ piece
  return lines ++ [line]

def table : IO String := do
  let mut lines : List String := []
  for logInvRate in [1, 2, 3, 4] do
    lines := lines ++ (← block logInvRate (if logInvRate = 4 then "]" else ","))
  return "\n".intercalate lines

def main : IO Unit := do
  IO.println s!"def zkSlackTable : List (List (List Nat)) := [\n{← table}"
