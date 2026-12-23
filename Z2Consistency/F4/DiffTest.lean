/-
  F4/DiffTest.lean: compare F4 (restricted to N = 1, one level of collapse) with the executable
  reference OT1 (repair25 = true); then test the order on N ≤ 3 terms with iterated collapse,
  for which there is no reference.   lake exe f4diff [poolSize]
-/
import Z2Consistency.F4.Fun
import Z2Consistency.OT1Gen

namespace Z2Consistency.F4.Diff
open Z2Consistency.OT Z2Consistency.OT1 Z2Consistency.OT1Test

/-- World of an OT1 term: the ρ of its outermost collapse. -/
partial def wdR : Term → Option Term
  | .INbr r => some r
  | .coll _ r _ => some r
  | .dag _ t => wdR t
  | .psiI κ _ => wdR κ
  | .psi p _ _ => wdR p
  | _ => none

/-- OT1 term ↦ F4 term.  Collapsed terms are uncollapsed with the reference's `uncollapseTop`. -/
partial def ofRef (t : Term) : Option FT :=
  match wdR t with
  | some r => do
      let b := uncollapseTop r (chainTop r) t
      if (wdR b).isSome || b == t then none else return .coll (← ofRef r) (← ofRef b)
  | none => match t with
  | .zero => some .zero | .Omega => some .Om | .IN => some .I
  | .add as => do
      let l ← as.mapM ofRef
      match l.reverse with
      | x :: r => some (r.foldl (fun acc y => .add y acc) x)
      | [] => none
  | .phi a b => return .phi (← ofRef a) (← ofRef b)
  | .psiOmega a => return .psi .Om .nil (← ofRef a)
  | .psiI κ a => if κ == .IN then return .psi .I .nil (← ofRef a) else none
  | .psi p f a => do
      let fs ← f.mapM fun (c, v) => return (← ofRef c, ← ofRef v)
      return .psi (← ofRef p) (fs.foldr (fun (c, v) r => .pt c v r) .nil) (← ofRef a)
  | .dag _ t => return .dag 0 (← ofRef t)
  | _ => none

def num (n : Nat) : Term := mkSum (List.replicate n OT1.one)
def P (x : Term) := OT1.theta OT1.one x
def nVals : Array Term := #[num 1, num 2, OT1.omega, Term.Omega, P (num 1), OT1.plus (P (num 1)) (num 1), P (num 2),
  OT1.plus (P (num 2)) (num 1), OT1.plus (P (num 2)) (P (num 1)), P (num 3), P OT1.omega, P (P (num 1)),
  P (OT1.plus (P (num 1)) (num 1)), P (P (num 2)), P (OT1.plus (P (num 2)) (num 1)), P (OT1.plus (P (num 2)) (P (num 1))),
  P (OT1.plus (P (num 2)) (P (num 2))), OT1.plus (P (P (num 2))) (P (num 2)), OT1.omegaPow (OT1.plus (P (num 1)) Term.Omega)]
def nArgs : Array Term := #[.zero, num 1, num 2, OT1.omega, OT1.plus OT1.omega (num 1), Term.Omega, OT1.plus Term.Omega (num 1),
  Term.psiOmega .zero, Term.dag 1 .zero]

/-- Irreducible functions with 2 or 3 support points. -/
def multi : Array (List (Term × Term)) := Id.run do
  let vs := none :: nVals.toList.map some
  let mut out := #[]
  for (c, d, e) in [(Term.zero, num 1, num 2), (.zero, num 1, OT1.omega), (.zero, OT1.omega, OT1.plus OT1.omega (num 1)),
      (num 1, OT1.omega, Term.Omega), (.zero, num 2, .psiOmega .zero)] do
    for x in vs do for y in vs do for z in vs.take 6 do
      let f := [(c, x), (d, y), (e, z)].filterMap fun (c, v) => v.map (c, ·)
      if f.length ≥ 2 && OT1.irreducible f && !(out.contains f) then out := out.push f
  return out

/-- Finding 4: does t contain a ψ_Ω/ψ_𝕀-term that the repaired test rejects? -/
partial def finding4 (t : Term) : Bool :=
  match t with
  | .add as => as.any finding4
  | .phi a b => finding4 a || finding4 b
  | .psiOmega a => finding4 a || (match ofRef a with | some x => !(Klt .zero (tr x) (tr x)) | none => false)
  | .psiI _ a => finding4 a || (match ofRef a with | some x => !(KI (tr x) (tr x)) | none => false)
  | .psi p f a => finding4 p || finding4 a || (fldL f).any finding4
  | .dag _ t => finding4 t
  | _ => false

/-- Function-rich candidates: ψ^f_π with π from the pool and up to 3 support points. -/
def nestCand (r : Rng) (mu : Array (List (Term × Term))) (pool : Array Term) : Rng × Term := Id.run do
  let ps := pool.filter fun t => match t with | .psi .. => true | .dag .. => true | _ => false
  let deep := ps.filter fun t => match t with | .psi _ (_ :: _) _ => true | _ => false
  let (r, k) := r.next
  let (r, p) := if k % 5 == 0 || deep.isEmpty then pick r ps else pick r deep
  let (r, a0) := pick r pool
  let (r, a1) := pick r pool
  -- arguments that tend to pass K_π(π) < a
  let a := match p, k / 5 % 4 with
    | .psi _ _ b, 0 => OT1.plus b OT1.one
    | .psi _ _ b, 1 => OT1.plus b a0
    | .psi _ _ b, 2 => OT1.plus b (OT1.omegaPow (OT1.plus .IN a0))
    | _, _ => if k % 2 == 0 then a0 else OT1.plus .IN a1
  let (r, n) := r.next
  let mut r := r
  let mut f : List (Term × Term) := []
  for _ in [0 : (if (match p with | .dag .. => true | _ => false) then n % 2 else n % 4)] do
    let (r1, c) := pick r nArgs
    let (r2, v) := pick r1 nVals
    let (r3, v') := pick r2 pool
    let (r4, m) := r3.next
    r := r4
    let v := if m % 6 == 0 && OT1.lt v' epsI then v' else v
    if !(f.any fun q => q.1 == c) then f := f ++ [(c, v)]
  let (r1, m) := r.next
  if (match p with | .dag .. => false | _ => true) && m % 2 == 0 then
    let (r2, g) := pick r1 mu
    return (r2, .psi p g a)
  r := r1
  return (r, .psi p (f.mergeSort fun x y => OT1.le x.1 y.1) a)

/-- Mostowski collapse β0[ρ/T], ρ and T < β0 ∈ M_ρ from the pool, β0 uncollapsed. -/
def collCand (r : Rng) (pool : Array Term) : Rng × Term := Id.run do
  let rhos := pool.filter fun t => match t with | .psi .. => OT1.isSSt (chainTop t) | _ => false
  let (r, k) := r.next
  let rhos' := rhos.filter fun t => t != .zero && OT1.lt .Omega (OT1.p0 t)
  let (r, ρ) := pick r (if k % 3 == 0 || rhos'.isEmpty then rhos else rhos')
  let T := chainTop ρ
  let above := pool.filter fun b => OT1.isSC b && OT1.lt T b && (k % 7 == 0 || inM ρ b)
  if above.isEmpty then return (r, .zero)
  let (r, β0) := pick r above
  return (r, collapse ρ T β0)

/-- Does a collapsed strongly critical term occur? -/
def hasColl (t : Term) : Bool := !(markers t).isEmpty

def grow (mu : Array (List (Term × Term))) (n : Nat) (seed : UInt64) : Array Term := Id.run do
  let S := Term.dag 1 .zero
  let mut pool := seedPool ++ #[Term.psi S [(num 2, num 4)] .IN, Term.psi S [(num 2, P (num 1))] (OT1.plus .IN OT1.one),
    Term.psi S [(OT1.omega, OT1.omegaPow (OT1.plus .IN OT1.omega))] .IN, Term.psi S [(OT1.plus OT1.omega (num 1), P (num 1))] .IN,
    Term.psi S [(OT1.omega, num 3)] .IN]
  let mut r : Rng := ⟨seed⟩
  let mut t := 0
  while pool.size < n && t < 300 * n do
    t := t + 1
    let (r', c) := if t % 3 == 0 then candidate r pool else if t % 3 == 1 then collCand r pool else nestCand r mu pool
    r := r'
    if c != .zero && (ofRef c).isSome && !(pool.contains c) && OT1.isOT c && !(finding4 c) then pool := pool.push c
  return pool

partial def depth : Term → Nat
  | .psi p _ _ => depth p + 1
  | _ => 0

def run (mu : Array (List (Term × Term))) (n : Nat) (seed : UInt64) : IO Unit := do
  let ref := grow mu n seed
  let pool := ref.filterMap fun t => (ofRef t).map fun x => (t, x)
  let N := pool.size
  let nest := (pool.filter fun p => depth p.1 ≥ 2).size
  let multi := (pool.filter fun p => match p.1 with | .psi _ (_ :: _ :: _) _ => true | _ => false).size
  let mut miss := 0; let mut ord := 0; let mut tot := 0; let mut cod := 0
  for (t, x) in pool do
    if !(isF x) then
      miss := miss + 1
      if miss ≤ 4 then IO.println s!"  F4 rejects {pp t}"
    match t, x with
    | .psi _ f _, .psi _ g _ =>
      if some (code (trL g)) != (ofRef (OT1.oFn f)).map tr then
        cod := cod + 1
        if cod ≤ 4 then IO.println s!"  code differs: {pp t}: {pp (OT1.oFn f)}"
    | _, _ => pure ()
  for (t, x) in pool do for (u, y) in pool do
    let a := ltF x y
    if a != OT1.lt t u then
      ord := ord + 1
      if ord ≤ 4 then IO.println s!"  order differs (F4 {a}): {pp t}  vs  {pp u}"
    if x != y && a == ltF y x then tot := tot + 1
  -- candidates accepted by one side only
  let mut r : Rng := ⟨seed + 7⟩
  let mut both := 0; let mut onlyR := 0; let mut only4 := 0; let mut noTr := 0; let mut nc := 0
  for i in [0:2000] do
    let (r', c) := if i % 2 == 0 then collCand r ref else nestCand r mu ref
    r := r'
    if !(hasColl c) then continue
    nc := nc + 1
    let a := OT1.isOT c && !(finding4 c)
    match ofRef c with
    | none => if a then noTr := noTr + 1
    | some x =>
      let b := isF x
      if a && b then both := both + 1
      if a && !b then
        onlyR := onlyR + 1
        if onlyR ≤ 4 then IO.println s!"  only reference: {pp c}"
      if b && !a then
        only4 := only4 + 1
        match c with
        | .psi (.psi ..) _ _ => pure ()
        | _ => if only4 ≤ 6 then IO.println s!"  only F4: {pp c}"
  let co := (pool.filter fun p => (wdR p.1).isSome).size
  let ins := (pool.filter fun p => (wdR p.1).isNone && hasColl p.1).size
  let worlds := ((pool.filterMap fun p => wdR p.1).toList.eraseDups).length
  IO.println s!"seed {seed}: {N} terms ({co} collapsed in {worlds} worlds, {ins} more contain collapsed terms, {nest} nested, {multi} with ≥ 2 points): rejected {miss}, code diffs {cod}, order diffs {ord}, trichotomy fails {tot}"
  IO.println s!"   {nc} candidates with collapse: both {both}, only reference {onlyR}, only F4 {only4}, untranslatable {noTr}"

/-! ### N ≤ 3, iterated collapse (no reference): trichotomy, transitivity, counts -/

/-- Mostowski collapse depth of a term. -/
def cdepth : FT → Nat
  | .coll _ b => cdepth b + 1
  | _ => 0
def hasC : FT → Bool
  | .coll _ _ => true
  | .add x y | .phi x y => hasC x || hasC y
  | .dag _ x => hasC x
  | .psi p f a => hasC p || hasC f || hasC a
  | .pt c v f => hasC c || hasC v || hasC f
  | _ => false
def maxI : FT → Nat
  | .coll r b => max (maxI r) (maxI b)
  | .add x y | .phi x y => max (maxI x) (maxI y)
  | .dag i x => max (i+1) (maxI x)
  | .psi p f a => max (maxI p) (max (maxI f) (maxI a))
  | .pt c v f => max (maxI c) (max (maxI v) (maxI f))
  | _ => 0
/-- T^{†(i+1)}[ρ/S] with T < S at the outermost collapse, the case missing in Def. 3.33. -/
def gapC : FT → Bool
  | .coll r b => match tr r, tr (.coll r b) with
    | r', T.dc _ q t => r' == q && t != q
    | _, _ => false
  | _ => false
def pk {α} [Inhabited α] (r : Rng) (a : Array α) : Rng × α := let (r, k) := r.next; (r, a[k % a.size]!)
def growF (n : Nat) (seed : UInt64) : Array FT := Id.run do
  let z := FT.zero
  let o := FT.phi z z
  let mut pool : Array FT := #[z, o, .Om, .I, .dag 0 z, .dag 1 z, .dag 2 z, .add .I o, .add .I .I, .phi z (.add .I o), .psi .I .nil z]
  let mut r : Rng := ⟨seed⟩
  let mut t := 0
  while pool.size < n && t < 400 * n do
    t := t + 1
    let (r1, k) := r.next
    let (r2, a) := pk r1 pool
    let (r3, b) := pk r2 pool
    let (r4, m) := r3.next
    let chains := pool.filter fun x => isChain (tr x) && decide (wd (tr x) = T.zero)
    let ps := pool.filter fun x => match x with | .psi .. => true | .dag .. => true | _ => false
    let (r5, p) := pk r4 ps
    r := r5
    let c := match k % 12 with
      | 0 => FT.add a b
      | 1 => .phi a b
      | 2 | 3 => .dag (m % 3) a
      | 4 => .psi .I .nil a
      | 5 => .psi .Om .nil a
      | 6 | 7 => .psi p (if m % 2 == 0 then .nil else .pt z (if m % 3 == 0 then o else .add o o) .nil) (if m % 5 == 0 then a else .add .I a)
      | _ => if chains.isEmpty then a else .coll (chains[m % chains.size]!) b
    if !(pool.contains c) && isF c then pool := pool.push c
  return pool
def runF (n : Nat) (seed : UInt64) : IO Unit := do
  let p := growF n seed
  let mut tri := 0; let mut trans := 0
  for x in p do for y in p do
    let k := (if ltF x y then 1 else 0) + (if x == y then 1 else 0) + (if ltF y x then 1 else 0)
    if k != 1 then
      tri := tri + 1
      if tri ≤ 3 then IO.println s!"  trichotomy fails: {repr x} vs {repr y}"
  let sorted := p.qsort ltF
  for i in [0:sorted.size] do for j in [i+1:sorted.size] do
    if !(ltF sorted[i]! sorted[j]!) then trans := trans + 1
  let cnt := fun (f : FT → Bool) => (p.filter f).size
  IO.println s!"N ≤ 3, seed {seed}: {p.size} terms ({cnt (maxI · ≥ 2)} with †2 or †3, {cnt hasC} with collapse, {cnt (cdepth · ≥ 2)} iterated, {cnt gapC} of the form missing in Def. 3.33): trichotomy fails {tri}, pairs out of order after sorting {trans}"
end Z2Consistency.F4.Diff

def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 200
  let mu := Z2Consistency.F4.Diff.multi
  IO.println s!"{mu.size} irreducible functions with 2 or 3 points"
  for s in [1, 2, 3] do Z2Consistency.F4.Diff.run mu n s.toUInt64
  for s in [1, 2, 3] do Z2Consistency.F4.Diff.runF (4 * n) s.toUInt64
