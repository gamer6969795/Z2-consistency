/-
  CoreDiffTest.lean
  =================
  Differential test: the total order of `OT1Core` (fragment F₀) against the
  tested `partial` implementation in `OT1` on random pools of F₀ terms.
  Checks agreement of `<` on all ordered pairs and of membership.

  Run with:  lake exe corediff [poolSize] [seed]
-/
import Z2Consistency.OT1Gen
import Z2Consistency.OT1Core

namespace Z2Consistency.CoreDiff
open Z2Consistency.OT Z2Consistency.OT1 Z2Consistency.OT1Test

/-- Translate an `OT.Term` lying in F₀ to `Core.T`. -/
partial def toCore : Term → Option Z2Consistency.Core.T
  | .zero => some .zero
  | .Omega => some .Om
  | .IN => some .I
  | .add as =>
      let rec go : List Term → Option Z2Consistency.Core.T
        | [] => none
        | [x] => toCore x
        | x :: xs => do pure (.add (← toCore x) (← go xs))
      go as
  | .phi a b => do pure (.phi (← toCore a) (← toCore b))
  | .psiOmega a => do pure (.psi .Om (← toCore a))
  | .psiI κ a => if κ == .IN then do pure (.psi .I (← toCore a)) else none
  | .psi S f a => if f.isEmpty then (match S with
      | .dag _ _ => do pure (.psi (← toCore S) (← toCore a))
      | _ => none) else none
  | .dag k t => if k == 1 then do pure (.dag (← toCore t)) else none
  | _ => none

/-- One random F₀ candidate (constructors of F₀ only). -/
def candF0 (r : Rng) (pool : Array Term) : Rng × Term := Id.run do
  let (r, k) := r.next
  let (r, x) := pick r pool
  let (r, y) := pick r pool
  let daggers := pool.filter fun t => match t with | .dag _ _ => true | _ => false
  match k % 9 with
  | 0 => (r, plus x y)
  | 1 => (r, mkPhi x y)
  | 2 => (r, omegaPow x)
  | 3 => (r, .psiOmega x)
  | 4 => (r, .psiI .IN x)
  | 5 | 6 => (r, .dag 1 x)
  | _ =>
      if daggers.isEmpty then (r, .zero) else
      let (r, S) := pick r daggers
      (r, .psi S [] x)

/-- Grow a pool of F₀ terms only. -/
def growF0 (n : Nat) (seed : UInt64) : Array Term := Id.run do
  let mut pool := seedPool
  let mut r : Rng := ⟨seed⟩
  let mut tries := 0
  while pool.size < n && tries < 100 * n do
    tries := tries + 1
    let (r', c) := candF0 r pool
    r := r'
    if c != .zero && !(pool.contains c) && isOT c then
      pool := pool.push c
  return pool

end Z2Consistency.CoreDiff

open Z2Consistency.OT Z2Consistency.OT1 Z2Consistency.OT1Test Z2Consistency.CoreDiff in
def main (args : List String) : IO UInt32 := do
  let n := (args.head? >>= String.toNat?).getD 400
  let seed := ((args.drop 1).head? >>= String.toNat?).getD 1
  let pool := (growF0 n seed.toUInt64).filterMap fun t => (toCore t).map (t, ·)
  IO.println s!"== F₀ terms in pool: {pool.size} (seed {seed})"
  let mut bad := 0
  let mut memBad := 0
  for (t, c) in pool do
    if isOT t != Z2Consistency.Core.isOT c then
      memBad := memBad + 1
      if memBad ≤ 5 then IO.println s!"MEMBERSHIP differs: {pp t}"
  for (x, cx) in pool do
    for (y, cy) in pool do
      if lt x y != Z2Consistency.Core.lt cx cy then
        bad := bad + 1
        if bad ≤ 5 then IO.println s!"ORDER differs: {pp x}  vs  {pp y}: OT1 {lt x y}, Core {Z2Consistency.Core.lt cx cy}"
  IO.println s!"== {pool.size * pool.size} pairs compared: {bad} disagreement(s); membership: {memBad} disagreement(s)"
  return (if bad + memBad == 0 then 0 else 1)
