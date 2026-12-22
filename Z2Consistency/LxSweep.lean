import Z2Consistency.OT1
open Z2Consistency.OT Z2Consistency.OT1 Term
abbrev Fn := List (Term × Term)
def n1 := one
def P (x : Term) := theta one x
def num (n : Nat) : Term := mkSum (List.replicate n one)

/-- a_Λ(ξ), Def. 6.1.1 -/
partial def aL (ξ : Term) : Term :=
  match groups ξ with
  | none => zero
  | some gs => mkSum (gs.map fun (m, _) => thetaOP m.1 (omTimes (aL m.2)))
where omTimes (x : Term) : Term := mkSum ((comps x).map fun t => omegaPow (plus one (expOf t)))
/-- o_Λ(f), Def. 6.1.2 -/
partial def oL (f : Fn) : Term :=
  if f.isEmpty then zero else
  let pts := if fAt f zero == zero then (zero, zero) :: f else f
  go pts
where
  go : Fn → Term
  | [] => zero
  | [(_, x)] => aL.omTimes (aL x)
  | (c, x) :: (c', x') :: r => plus (aL.omTimes (aL x)) (theta (sub c' c) (plus (go ((c',x')::r)) one))

/-- folded value of f from its first support point: f(c) + θ̃(fold of the rest) -/
partial def fold : Fn → Term
  | [] => zero
  | [(_, x)] => x
  | (c, x) :: (c', x') :: r => plus x (theta (sub c' c) (fold ((c',x')::r)))

/-- Repaired <_lx: compare with the folded value of the rest. -/
partial def lxR (f g : Fn) : Bool :=
  let args := f.map (·.1) ++ g.map (·.1)
  let diff := args.filter fun e => !(fAt f e == fAt g e)
  match diff.foldl (fun acc e => match acc with
    | none => some e | some m => if lt e m then some e else some m) none with
  | none => false
  | some c =>
    let fc := fAt f c; let gc := fAt g c
    let rest (h : Fn) := h.filter fun p => lt c p.1
    -- does the tail of h reach μ?
    let reach (h : Fn) (μ : Term) : Bool := match rest h with
      | [] => false
      | (e, x) :: r => le (tl μ) (theta (sub e c) (fold ((e,x)::r)))
    if lt fc gc then
      match (segments gc).find? (fun μ => lt fc μ) with
      | none => false
      | some μ => !(reach f μ) 
    else
      match (segments fc).find? (fun ν => lt gc ν) with
      | none => false
      | some ν => reach g ν

/-- Bound below which Lemma 3.21 can push the value at the first support point.
    (b, true): values ≤ b; (b, false): values < b. -/
partial def bnd : Fn → Term × Bool
  | [] => (zero, true)
  | [(_, x)] => (x, true)
  | (c, x) :: (c', x') :: r =>
    match bnd ((c',x')::r) with
    | (y, true) => (plus x (mulOmega (theta (sub c' c) y)), false)
    | (y, false) => (plus x (theta (sub c' c) y), false)

/-- Repair 2: as lxR, with the iterated bound. -/
partial def lxS (f g : Fn) : Bool :=
  let args := f.map (·.1) ++ g.map (·.1)
  let diff := args.filter fun e => !(fAt f e == fAt g e)
  match diff.foldl (fun acc e => match acc with
    | none => some e | some m => if lt e m then some e else some m) none with
  | none => false
  | some c =>
    let fc := fAt f c; let gc := fAt g c
    let reach (h : Fn) (μ : Term) : Bool := match h.filter fun p => lt c p.1 with
      | [] => false
      | (e, x) :: r => match bnd ((e,x)::r) with
        | (y, true) => le (tl μ) (theta (sub e c) y)
        | (y, false) => lt (tl μ) (theta (sub e c) y)
    if lt fc gc then
      match (segments gc).find? (fun μ => lt fc μ) with
      | none => false
      | some μ => !(reach f μ)
    else
      match (segments fc).find? (fun ν => lt gc ν) with
      | none => false
      | some ν => reach g ν

/-- o_Λ with digits kept in a_Λ. -/
partial def aD (ξ : Term) : Term :=
  match groups ξ with
  | none => zero
  | some gs => mkSum (gs.flatMap fun (m, ts) =>
      let v := thetaOP m.1 (aL.omTimes (aD m.2))
      comps (digitOf ts) |>.map fun t => omegaPow (plus (expOf v) (expOf t)))
partial def oD (f : Fn) : Term :=
  if f.isEmpty then zero else go (if fAt f zero == zero then (zero, zero) :: f else f)
where
  go : Fn → Term
  | [] => zero
  | [(_, x)] => aL.omTimes (aD x)
  | (c, x) :: (c', x') :: r => plus (aL.omTimes (aD x)) (theta (sub c' c) (plus (go ((c',x')::r)) one))

/-- Candidate irreducibility: dropping the last monomial of any value lowers o. -/
partial def irredO (f : Fn) : Bool :=
  f.all fun (c, v) =>
    let sg := segments v
    let v' := if sg.length ≤ 1 then zero else sg[sg.length-2]!
    let f' := f.filterMap fun (e, x) => if e == c then (if v' == zero then none else some (e, v')) else some (e, x)
    lt (oD f') (oD f)

def vals : List Term := [num 1, num 2, P n1, plus (P n1) n1, P (num 2), plus (P (num 2)) n1,
  plus (P (num 2)) (P n1), P (num 3), P (P n1), P (plus (P n1) n1), P (P (num 2)), P (plus (P (num 2)) n1),
  P (plus (P (num 2)) (P n1)),
  P (plus (P (num 2)) (P (num 2))), plus (P (plus (P (num 2)) (P (num 2)))) (P (plus (P (num 2)) n1)),
  plus (P (plus (P (num 2)) (P (num 2)))) (P (P (num 2))) ]
def pool (k : Nat) : List Fn := Id.run do
  let o : List (Option Term) := none :: vals.map some
  let mut out := []
  for a in o do for b in o do for c in (if k == 3 then o.take 9 else [none]) do
    let f : Fn := [(zero,a),(num 1,b),(num 2,c)].filterMap fun (x,v) => v.map (x, ·)
    if irreducibleW f then out := f :: out
  return out

def report (name : String) (r : Fn → Fn → Bool) (fs : Array Fn) : IO Unit := do
  let n := fs.size
  let M : Array (Array Bool) := fs.map fun f => fs.map fun g => r f g
  let O := fs.map oD
  let mut tot := 0; let mut both := 0; let mut cyc := 0; let mut o63 := 0
  for i in [0:n] do for j in [0:n] do
    if i < j then
      if !M[i]![j]! && !M[j]![i]! then tot := tot+1
      if M[i]![j]! && M[j]![i]! then both := both+1
    if M[i]![j]! then
      if !(lt O[i]! O[j]!) then o63 := o63+1
      for k in [0:n] do if i < j && i < k && M[j]![k]! && M[k]![i]! then cyc := cyc+1
  IO.println s!"{name}: n={n} incomparable={tot} both={both} 3-cycles={cyc} pairs violating Lemma 6.3={o63}"

/-- Full term order on function-rich pools of OT(𝕀_1) terms. -/
def termTest (name : String) (n : Nat) : IO Unit := do
  let S := dag 1 zero
  let small := (vals.take 9)
  let mut fns : List Fn := []
  for a in none :: vals.map some do for b in none :: small.map some do for c in none :: (small.take 4).map some do
    fns := ([(zero,a),(num 1,b),(num 2,c)].filterMap fun (x,v) => v.map (x, ·)) :: fns
  let p0 := psi S [(num 2, num 4)] IN
  let q0 := psi S [(num 2, P n1)] (plus IN n1)
  let mids := [psi p0 [(n1, P (num 3))] (plus IN n1), psi p0 [(n1, P (num 3)), (num 2, num 2)] (plus IN n1),
               psi q0 [(n1, P (P n1))] (plus IN (num 2)), p0, q0]
  let mut cand : List Term := [Omega, S, IN, psiI IN zero, dag 1 (psiI IN zero)] ++ mids
  for m in mids do for f in fns do for a in [plus IN (num 2), plus IN (num 3)] do cand := psi m f a :: cand
  let good := (cand.filter isOT).eraseDups.toArray
  -- deterministic thinning
  let k := max 1 (good.size / n)
  let ts := (Array.range good.size).filterMap fun i => if i % k == 0 then some good[i]! else none
  let N := ts.size
  let M := ts.map fun x => ts.map fun y => lt x y
  let mut nt := 0; let mut as := 0; let mut tr := 0
  for i in [0:N] do for j in [0:N] do
    if i < j then
      if !M[i]![j]! && !M[j]![i]! then nt := nt+1
      if M[i]![j]! && M[j]![i]! then as := as+1
    if M[i]![j]! then for l in [0:N] do if M[j]![l]! && !M[i]![l]! then tr := tr+1
  IO.println s!"{name}: accepted {good.size} of {cand.length}, tested {N}: not total {nt}, not asymmetric {as}, not transitive {tr}"

def main (_args : List String) : IO Unit := do
  if _args.contains "terms" then
    termTest s!"TERMS, repair25={repair25}" 120
    return
  let F : Fn := [(zero, P (plus (P (num 2)) (P (num 2)))), (n1, P (num 2)), (num 2, n1)]
  let H : Fn := [(zero, P (plus (P (num 2)) (P (num 2)))), (n1, plus (P (num 2)) n1)]
  let G : Fn := [(zero, plus (P (plus (P (num 2)) (P (num 2)))) (P (plus (P (num 2)) n1)))]
  for (s,f) in [("F",F),("G",G),("H",H)] do IO.println s!"o({s}) = {pp (oL f)}"
  IO.println s!"o: H<F {lt (oL H) (oL F)}, F<G {lt (oL F) (oL G)}, G<H {lt (oL G) (oL H)}, G<F {lt (oL G) (oL F)}"
  -- the three terms ψ^F_π(a), ψ^G_π(a), ψ^H_π(a) in OT(𝕀_1)
  let p0 := psi (dag 1 zero) [(num 2, num 4)] IN
  let p1 := psi p0 [(n1, P (num 3))] (plus IN n1)
  let tm (f : Fn) := psi p1 f (plus IN (num 2))
  IO.println s!"isOT F,G,H: {isOT (tm F)} {isOT (tm G)} {isOT (tm H)}; terms: G<H {lt (tm G) (tm H)}, H<F {lt (tm H) (tm F)}, F<G {lt (tm F) (tm G)}"
  for k in [2,3] do
    let fs := (pool k).toArray
    let fs := if fs.size > 260 then fs.extract 0 260 else fs
    report s!"supp≤{k} paper  " (lxLtW zero) fs
    report s!"supp≤{k} repair1" lxR fs
    report s!"supp≤{k} repair2" lxS fs
    report s!"supp≤{k} by o   " (fun f g => lt (oD f) (oD g)) fs
    let mut dis := 0; let mut ex := ""
    for f in fs do for g in fs do
      if lxS f g && !(lt (oD f) (oD g)) then
        dis := dis+1
        if dis ≤ 3 then ex := ex ++ s!"   {f.map fun p => (pp p.1, pp p.2)}  <  {g.map fun p => (pp p.1, pp p.2)}\n"
    -- ties of o, cycles without a 3-point support, Lemma 6.2 for the o-order
    let mut ties := 0; let mut tx := ""
    for i in [0:fs.size] do for j in [i+1:fs.size] do
      if oD fs[i]! == oD fs[j]! then
        ties := ties+1
        if ties ≤ 4 then tx := tx ++ s!"   tie {fs[i]!.map fun p => (pp p.1, pp p.2)} ~ {fs[j]!.map fun p => (pp p.1, pp p.2)}\n"
    let ir := fs.filter irredO
    report s!"supp≤{k} candidate (o-irreducible, by o)" (fun f g => lt (oD f) (oD g)) ir
    let sm := fs.filter fun f => f.length ≤ 2
    if k == 3 then report "supp≤2 at any positions, paper" (lxLtW zero) sm
    let mut st := 0; let mut bad := 0; let mut badP := 0
    for g in fs do for (c, gc) in g do for d in [zero, n1] do
      if lt d c && !(g.any fun p => lt d p.1 && lt p.1 c) then
        for f in fs do
          if !(f.any fun p => lt d p.1 && lt p.1 c)
             && (f.filter fun p => lt p.1 d).all (fun (e, x) => le x (fAt g e))
             && lt (fAt f d) (plus (fAt g d) (mulOmega (theta (sub c d) gc))) && ltC f c gc then
            st := st+1
            if !(lt (oD f) (oD g)) then bad := bad+1
            if !(lxLtW zero f g) then badP := badP+1
    IO.println s!"   o ties: {ties}; steps 3.31.6: {st}, not o-decreasing: {bad}, not <_lx-decreasing (paper): {badP}\n{tx}"
    IO.println s!"   repair2 vs o disagreements: {dis}\n{ex}" 
