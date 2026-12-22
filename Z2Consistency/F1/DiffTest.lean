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
/-- The two conditions F₀⁺ does not impose, checked at every ψ^f_S-subterm:
    (11) of Def. 3.31.5, and the digit condition of Def. 3.4.1. -/
partial def extra11 : Term → Bool
  | .add as => as.all extra11
  | .phi a b => extra11 a && extra11 b
  | .psiOmega a => extra11 a
  | .psiI _ a => extra11 a
  | .psi s f a => extra11 s && extra11 a && (fldL f).all extra11 && (fldL f).all (hull0 (SCset a))
  | .dag _ t => extra11 t
  | _ => true
partial def digits : Term → Bool
  | .add as => as.all digits
  | .phi a b => digits a && digits b
  | .psiOmega a => digits a
  | .psiI _ a => digits a
  | .psi s f a => digits s && digits a && (fldL f).all digits && f.all (fun p => baseValueOK p.2)
  | .dag _ t => digits t
  | _ => true

/-- Membership comparison on random candidates (both directions). -/
def memb (n : Nat) (seed : UInt64) (tries : Nat) : IO Unit := do
  let pool := grow n seed
  let mut unexplained := 0; let mut e11 := 0; let mut eDig := 0; let mut both := 0
  for t in pool do
    let r := toRef t
    if OT1.isOT r then both := both + 1
    else if !(extra11 r) then e11 := e11 + 1
    else if !(digits r) then eDig := eDig + 1
    else unexplained := unexplained + 1
  -- candidates ψ^f_S(a) with valid parts: accepted by the reference but not by F1?
  let good := pool.filter fun t => OT1.isOT (toRef t)
  let dags := good.filter fun (t : F1.T) => match t with | F1.T.dag _ => true | _ => false
  let vals := good.filter fun t => F1.lt t F1.Isq
  let mut r : Rng := ⟨seed + 5⟩
  let mut ref := 0; let mut miss := 0
  for i in [0:tries] do
    let (r1, s) := pick r dags; let (r2, d) := pick r1 good; let (r3, x) := pick r2 vals; let (r4, a) := pick r3 good
    r := r4
    let c : F1.T := if i % 3 == 0 || x == F1.T.zero then .psi s .zero .zero a else .psi s d x a
    if OT1.isOT (toRef c) then
      ref := ref + 1
      if !(F1.isOT c) then
        miss := miss + 1
        if miss ≤ 3 then IO.println s!"  F1 misses {pp (toRef c)}"
  IO.println s!"seed {seed}: accepted by both {both}; only F1: {e11} by (11), {eDig} by Def 3.4.1, {unexplained} unexplained; ψ^f_S candidates accepted by reference {ref}, missed by F1 {miss}"
end Z2Consistency.F1.Diff

def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 200
  if args.contains "memb" then
    for s in [1, 2, 3, 4] do Z2Consistency.F1.Diff.memb n s.toUInt64 3000
    return
  for s in [1, 2, 3] do Z2Consistency.F1.Diff.run n s.toUInt64
