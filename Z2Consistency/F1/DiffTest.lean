/-
  F1/DiffTest.lean: compare F1.Core with the executable reference OT1 (repaired).
-/
import Z2Consistency.F1.Core
import Z2Consistency.OT1Gen

namespace Z2Consistency.F1.Diff
open Z2Consistency.OT Z2Consistency.OT1 Z2Consistency.OT1Test

/-- F1 term ↦ OT1 term. -/
def toRef : F1.T → Term
  | .zero => .zero
  | .Om => .Omega
  | .I => .IN
  | .add x y => match toRef y with
      | .add ys => .add (toRef x :: ys)
      | y' => .add [toRef x, y']
  | .phi a b => .phi (toRef a) (toRef b)
  | .psi .Om _ _ a => .psiOmega (toRef a)
  | .psi .I _ _ a => .psiI .IN (toRef a)
  | .psi p d x a => .psi (toRef p) (if x = .zero then [] else [(toRef d, toRef x)]) (toRef a)
  | .dag t => .dag 1 (toRef t)

/-- Grow a pool of F1 terms. -/
def grow (n : Nat) (seed : UInt64) : Array F1.T := Id.run do
  let base : Array F1.T := #[.zero, F1.one, .phi .zero F1.one, .Om, .I, .dag .zero, .psi .Om .zero .zero .zero,
    .psi .I .zero .zero .zero]
  let mut pool := base
  let mut r : Rng := ⟨seed⟩
  let mut tries := 0
  while pool.size < n && tries < 400 * n do
    tries := tries + 1
    let (r1, k) := r.next
    let (r2, x) := pick r1 pool
    let (r3, y) := pick r2 pool
    let (r4, z) := pick r3 pool
    let (r5, w) := pick r4 pool
    r := r5
    let daggers := pool.filter fun (t : F1.T) => match t with | F1.T.dag _ => true | _ => false
    let c : F1.T := match k % 12 with
      | 0 => .add x y
      | 1 => .phi x y
      | 2 => .phi .zero x
      | 3 => .psi .Om .zero .zero x
      | 4 => .psi .I .zero .zero x
      | 5 | 6 => .dag x
      | 7 => if daggers.isEmpty then .zero else .psi daggers[(k / 12) % daggers.size]! .zero .zero x
      | _ => if daggers.isEmpty then .zero else .psi daggers[(k / 12) % daggers.size]! y z w
    if c != F1.T.zero && !(pool.contains c) && F1.isOT c then pool := pool.push c
  return pool

def run (n : Nat) (seed : UInt64) : IO Unit := do
  let pool := grow n seed
  let nf := (pool.filter fun (t : F1.T) => match t with | F1.T.psi (F1.T.dag _) _ x _ => x != F1.T.zero | _ => false).size
  let mut memb := 0; let mut ord := 0; let mut tot := 0; let mut tr := 0; let mut ex := ""
  for t in pool do
    if !(OT1.isOT (toRef t)) then
      memb := memb + 1
      if memb ≤ 3 then ex := ex ++ s!"  ref rejects {pp (toRef t)}\n"
  for x in pool do for y in pool do
    let a := F1.lt x y
    if a != OT1.lt (toRef x) (toRef y) then
      ord := ord + 1
      if ord ≤ 3 then ex := ex ++ s!"  order differs ({a}): {pp (toRef x)}  vs  {pp (toRef y)}\n"
    if x != y && a == F1.lt y x then tot := tot + 1
  let mut r : Rng := ⟨seed + 99⟩
  for _ in [0:100000] do
    let (r1, x) := pick r pool; let (r2, y) := pick r1 pool; let (r3, z) := pick r2 pool
    r := r3
    if F1.lt x y && F1.lt y z && !(F1.lt x z) then tr := tr + 1
  IO.println s!"seed {seed}: {pool.size} terms ({nf} with f ≠ ∅): membership diffs {memb}, order diffs {ord}, trichotomy fails {tot}, transitivity fails {tr}\n{ex}"
end Z2Consistency.F1.Diff

def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 200
  for s in [1, 2, 3] do Z2Consistency.F1.Diff.run n s.toUInt64
