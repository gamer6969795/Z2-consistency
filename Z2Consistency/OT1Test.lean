/-
  OT1Test.lean
  ============
  Randomised testing of the reconstructed order on OT(𝕀_1).
  Generator and checks: OT1Gen.lean.

  Run with:  lake exe ot1test [poolSize] [seed]
-/
import Z2Consistency.OT1Gen

open Z2Consistency.OT1Test Z2Consistency.OT1 in
def main (args : List String) : IO UInt32 := do
  let n := (args.head? >>= String.toNat?).getD 150
  let seed := ((args.drop 1).head? >>= String.toNat?).getD 1
  IO.println "== Facts from the paper"
  let mut factBad := 0
  for (name, ok) in facts do
    IO.println s!"  [{if ok then "ok" else "FAIL"}] {name}"
    if !ok then factBad := factBad + 1
  let pool := grow n seed.toUInt64
  IO.println s!"== Pool: {pool.size} terms of OT(I_1) (collapse-free), seed {seed}"
  let kinds := pool.foldl (fun (a, b, c, d) t => match t with
    | .psi _ [] _ => (a+1, b, c, d)
    | .psi _ _ _ => (a, b+1, c, d)
    | .dag _ _ => (a, b, c+1, d)
    | _ => (a, b, c, d+1)) (0, 0, 0, 0)
  IO.println s!"   ψ^∅-terms {kinds.1}, ψ^f-terms {kinds.2.1}, †-terms {kinds.2.2.1}, other {kinds.2.2.2}"
  let colls := pool.filter fun t => !(uncs t).isEmpty && isSC t
  IO.println s!"   collapsed strongly critical terms (Defs. 3.31.8-9, 3.33): {colls.size}"
  let nested := pool.filter fun t => match t with | .psi (.psi ..) _ _ => true | _ => false
  IO.println s!"   of which ψ^g_π with π a ψ-term (Def. 3.31.6): {nested.size}"
  let bad ← check pool 200000 (seed.toUInt64 + 7)
  IO.println s!"== Order checks: {bad} violation(s)"
  return (if bad + factBad == 0 then 0 else 1)
