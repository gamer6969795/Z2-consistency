/-
  OT1.lean
  ========
  Executable reconstruction of Arai's notation system for N = 1,
  *without* the Mostowski-collapse constructors 𝕀_N[·] and ·[·/·].
  This is the system C_{ε(𝕀_N)}(0) that §3.4 says Props. 3.17, 3.20 and 3.27
  "suffice to define" (arXiv:2311.12459v4, p. 16).

  Contents (paper references in brackets):
    * ordinal arithmetic on Veblen normal forms: +, −, I·ξ, ξ·ω, φ-normalisation
    * θ̃_b(ξ; 𝕀) and the base-𝕀 normal form, segments, hd, tl, θ̃^{-c}  [Defs. 3.1, 3.2]
    * finite functions: f <^c ξ [Def. 3.4.2], irreducibility [Def. 3.24],
      f <^b_lx g [Def. 3.25], the base-Λ value condition [Def. 3.4.1]
    * K-sets K_δ(α) [Def. 3.31], p₀ and M_α [Def. 3.30], ≺ [Def. 3.28]
    * the order < : Veblen/Cantor comparison for non-strongly-critical terms,
      Def. 3.35 cases 1–5 for strongly critical ones
    * membership α ∈ OT(𝕀_1) [Def. 3.31.1–7]

  Everything is `partial`: termination of the simultaneous recursion is part
  of Lemma 3.37 and is NOT proved here.  RECONSTRUCTION choices (places where
  the paper's text does not literally determine the algorithm) are marked
  `-- RECON:` and listed in NOTES.md.
-/
import Z2Consistency.OTSyntax
import Std.Data.HashMap

namespace Z2Consistency.OT1
open Z2Consistency.OT Term

/-! ## Basic shapes -/

def one : Term := phi zero zero            -- 1 = ω^0
def omega : Term := phi zero one           -- ω

def comps : Term → List Term
  | zero => []
  | add as => as
  | t => [t]

def mkSum : List Term → Term
  | [] => zero
  | [t] => t
  | l => add l

/-- Strongly critical shapes (Def. 3.35's domain, plus Ω and 𝕀). φ-terms in
    normal form are never strongly critical. -/
def isSC : Term → Bool
  | zero | add _ | phi _ _ => false
  | _ => true

def isPsiLike : Term → Bool
  | psiOmega _ | psiI _ _ | psi .. => true
  | _ => false

/-- View a ψ-like term as ψ^f_π(b): (π, f, b).  ψ_Ω(b) = ψ^∅_Ω(b),
    ψ_𝕀(b) = ψ^∅_𝕀(b).  -- RECON: Def. 3.35.5 is applied to these too. -/
def psiView : Term → Option (Term × List (Term × Term) × Term)
  | psiOmega b => some (Omega, [], b)
  | psiI κ b => some (κ, [], b)
  | psi π f b => some (π, f, b)
  | _ => none

/-- Top of the ≺-chain (Def. 3.28): follow ψ^f_σ(a) ↦ σ while σ is a ψ-term. -/
partial def chainTop : Term → Term
  | psi σ _ _ => if isPsiLike σ then chainTop σ else σ
  | psiI κ _ => κ
  | psiOmega _ => Omega
  | t => t

/-- Strip all daggers: T^{†⋯†} ↦ T. -/
partial def dagBase : Term → Term
  | dag _ t => dagBase t
  | t => t

def fldL (f : List (Term × Term)) : List Term := f.flatMap fun p => [p.1, p.2]

/-- Switch for the candidate repair of Def. 3.34 (false = the paper as written). -/
def repair34 : Bool := true

/-- Switch for the repair of Defs. 3.24/3.25 (Finding 5): compare finite functions by
    o(f) (Def. 6.1, digits kept) and use the matching irreducibility (Fix/Order.lean).
    false = the paper as written. -/
def repair25 : Bool := true

/-! ## Memo table for the order

The definition of `<` is a disjunction of the cases of Def. 3.35; a negative
answer evaluates every case, and cases 6–8 compare further terms, so without
memoisation the running time is exponential.  The cache does not change the
relation: `lt` returns exactly `ltRaw`.  (Only active in compiled code.) -/

initialize ltCache : IO.Ref (Std.HashMap (Term × Term) Bool) ← IO.mkRef {}

@[noinline] unsafe def cacheGetImpl (x y : Term) : Option Bool :=
  unsafeBaseIO do return (← ltCache.get).get? (x, y)
@[implemented_by cacheGetImpl] opaque cacheGet (x y : Term) : Option Bool

@[noinline] unsafe def cachePutImpl (x y : Term) (v : Bool) : Bool :=
  unsafeBaseIO do ltCache.modify (·.insert (x, y) v); return v
@[implemented_by cachePutImpl] opaque cachePut (x y : Term) (v : Bool) : Bool

/-! ## The order, K-sets and arithmetic (one simultaneous recursion) -/

mutual

/-- x < y on terms (normal forms assumed). -/
partial def lt (x y : Term) : Bool :=
  match cacheGet x y with
  | some v => v
  | none => cachePut x y (ltRaw x y)

partial def ltRaw (x y : Term) : Bool := ltList (comps x) (comps y)

partial def le (x y : Term) : Bool := x == y || lt x y

partial def ltList : List Term → List Term → Bool
  | [], [] => false
  | [], _ => true
  | _, [] => false
  | a :: as, b :: bs => if a == b then ltList as bs else ltAP a b

/-- Comparison of additive principal terms (standard Veblen comparison;
    strongly critical pairs go to `ltSC`). -/
partial def ltAP (a b : Term) : Bool :=
  match a, b with
  | phi b1 g1, phi b2 g2 =>
      if lt b1 b2 then lt g1 b
      else if b1 == b2 then lt g1 g2
      else le a g2
  | phi b1 g1, _ => lt b1 b && lt g1 b
  | _, phi b2 g2 => le a b2 || le a g2
  | _, _ => ltSC a b

/-- Def. 3.35 for N = 1: β < α iff one of cases 1–8 holds, plus the
    comparisons with 𝕀 and ψ_Ω that Def. 3.35 leaves to Lemma 3.16 / Def. 3.8.4.
    β = a, α = b. -/
partial def ltSC (a b : Term) : Bool :=
  if a == b then false
  else if b == IN then true                       -- RECON: SC terms other than 𝕀 are < 𝕀 (Lemma 3.16)
  else if a == IN then false
  else match a, b with
  | psiOmega _, psiOmega _ => case5 a b
  | psiOmega _, _ => true                          -- RECON: ψ_Ω(b) < Ω ≤ α (Def. 3.8.4 + case 1)
  | _, psiOmega _ => false
  | Omega, _ => true                               -- case 1
  | _, Omega => false
  | _, _ => case2 a b || case3 a b || case4 a b || case5 a b
            || case6 a b || case7 a b || case8 a b

/-- Uncollapsed stable terms St = St_1 (N = 1): ψ_𝕀(a) and daggers over 0 / ψ_𝕀(a). -/
partial def inSt (t : Term) : Bool :=
  match t with
  | psiI κ _ => κ == IN
  | dag _ T => T == zero || inSt T
  | _ => false

partial def stOrZero (t : Term) : Bool := t == zero || inSt t

-- case 2 (N = 1: i = k = 1, so "i ≥ k & T^{†i} ≤ S")
partial def case2 (β α : Term) : Bool :=
  match β, α with
  | dag _ T, dag _ S => stOrZero T && stOrZero S && le β S
  | _, _ => false

-- case 3: α ≺ 𝕀 means α = ψ_𝕀(a)
partial def case3 (β α : Term) : Bool :=
  match β, α with
  | dag _ T, psiI κ _ => κ == IN && stOrZero T && lt T α
  | psiI κ _, dag _ S => κ == IN && stOrZero S && le β S
  | _, _ => false

-- case 4 with k = 0 (α ≺ S^{†1}) or i = 0 (β ≺ T^{†1}); the k = 1 / i = 1
-- instances (α ≺ 𝕀^{†2} = 𝕀) coincide with case 3.
partial def case4 (β α : Term) : Bool :=
  (match β, chainTop α with
   | dag _ T, dag _ S => isPsiLike α && stOrZero T && stOrZero S && le β S
   | _, _ => false)
  ||
  (match chainTop β, α with
   | dag _ T, dag _ S => isPsiLike β && stOrZero T && stOrZero S && lt T α
   | _, _ => false)

-- case 6
partial def case6 (β α : Term) : Bool :=
  (inSt α && (uncs β).any fun (ρ, _, _) => lt ρ α)
  || (inSt β && (uncs α).any fun (τ, _, _) => le β τ)

-- case 7
partial def case7 (β α : Term) : Bool :=
  let Ts := (rUp β).filter isSSt
  let Ss := (rUp α).filter isSSt
  Ts.any fun T => Ss.any fun S => T != S && (lt T α || (lt β S && lt S T))

-- case 8.  `uncsAll` also lists the trivial collapse β = S[β/S] (β0 = S),
-- which the paper's "S ≤ β0" allows.  RECON: the instance with β0 = S and
-- α0 = S on both sides is skipped: it reads "β < α iff β < α".
partial def case8 (β α : Term) : Bool :=
  (uncsAll β).any fun (ρ, S, β0) => (uncsAll α).any fun (τ, S', α0) =>
    S == S' && !(β0 == S && α0 == S) && (lt ρ τ || (ρ == τ && lt β0 α0))

/-- `uncs` plus the trivial collapse β = S[β/S] when β ≺ S ∈ SSt. -/
partial def uncsAll (β : Term) : List (Term × Term × Term) :=
  let T := chainTop β
  (if isPsiLike β && isSSt T then [(β, T, T)] else []) ++ uncs β

/-- SSt (uncollapsed successor stables, N = 1): daggers over 0 / ψ_𝕀(a). -/
partial def isSSt (t : Term) : Bool :=
  match t with
  | dag _ T => stOrZero T
  | _ => false

/-- The ≺-chain above x (Def. 3.28): [σ₁, σ₂, …] with x ≺ σ₁ ≺ σ₂ ≺ ⋯. -/
partial def chainAbove (x : Term) : List Term :=
  match x with
  | psi σ _ _ => σ :: chainAbove σ
  | psiI κ _ => [κ]
  | _ => []

/-- Is the top of a chain in SSt^M (here: SSt or a collapsed dagger)? -/
partial def isSStM (t : Term) : Bool :=
  isSSt t || (match t with | coll .. => true | dag _ T => (match dagBase T with | psiI (INbr _) _ => true | _ => false) | _ => false)

/-- Elements κ with x ≺^R κ, one step of Def. 3.34.1.
    With `repair34 = true` a term whose ≺-chain ends at 𝕀_N[π] is also put
    ≺^R 𝕀_N[π] (CANDIDATE REPAIR, not in the paper; see NOTES.md). -/
partial def rStep (x : Term) : List Term :=
  let viaChain (π : Term) : List Term :=
    let ch := chainAbove π
    match ch.getLast? with
    | some top => if isSStM top then ch
                  else if repair34 && (match top with | INbr _ => true | _ => false) then ch
                  else []
    | none => []
  match x with
  | coll _ π _ => viaChain π
  | INbr π => viaChain π
  | dag _ _ => if isSSt x then [] else viaChain (dagBase x)
  | _ => if isPsiLike x then viaChain x else []

/-- All κ with x ≺^R κ (transitive closure, Def. 3.34.2). -/
partial def rUp (x : Term) : List Term :=
  let rec go (frontier acc : List Term) (fuel : Nat) : List Term :=
    match fuel, frontier with
    | 0, _ => acc
    | _, [] => acc
    | n+1, y :: ys =>
        let new := (rStep y).filter fun z => !(acc.contains z)
        go (ys ++ new) (acc ++ new) n
  go [x] [] 64

/-- All subterms. -/
partial def subterms (t : Term) : List Term :=
  t :: match t with
    | add as => as.flatMap subterms
    | phi x y => subterms x ++ subterms y
    | psiOmega x => subterms x
    | psiI κ x => subterms κ ++ subterms x
    | psi σ f x => subterms σ ++ subterms x ++ (fldL f).flatMap subterms
    | dag _ x => subterms x
    | INbr x => subterms x
    | coll x y z => subterms x ++ subterms y ++ subterms z
    | _ => []

/-- Mostowski collapse α[ρ/S]  (Def. 3.33). -/
partial def collapse (ρ S α : Term) : Term :=
  let c := collapse ρ S
  if lt α S then α
  else if α == S then ρ
  else if α == IN then INbr ρ
  else if (daggerOver S α) then coll α ρ S
  else match α with
  | psiI κ a => psiI (c κ) (c a)
  | psi κ f a => psi (c κ) (f.map fun (x, y) => (c x, c y)) (c a)
  | INbr τ => INbr (c τ)
  | dag j τ => dag j (c τ)
  | coll X τ T => coll (redag (c T) X T) (c τ) (c T)
  | phi x y => phi (c x) (c y)
  | add as => add (as.map c)
  | t => t

/-- α = S^{†⃗i} for a non-empty sequence of daggers. -/
partial def daggerOver (S α : Term) : Bool :=
  match α with
  | dag _ x => x == S || daggerOver S x
  | _ => false

/-- Replace the base T of the dagger stack X = T^{†⃗j} by T'. -/
partial def redag (T' X T : Term) : Term :=
  if X == T then T' else match X with
  | dag j x => dag j (redag T' x T)
  | x => x

/-- Syntactic inverse of `collapse` (Def. 3.45).  Subterms below ρ are fixed
    points; the top-level term is not compared with ρ (that comparison would
    re-enter cases 6/8 on the same term); the caller re-collapses the result
    and keeps it only if it reproduces the input. -/
partial def uncollapseTop (ρ S α : Term) : Term :=
  let u := uncollapse ρ S
  if α == ρ then S
  else match α with
  | INbr τ => if τ == ρ then IN else INbr (u τ)
  | coll X τ T => if τ == ρ && T == S then X else coll (redag (u T) X T) (u τ) (u T)
  | psiI κ a => psiI (u κ) (u a)
  | psi κ f a => psi (u κ) (f.map fun (x, y) => (u x, u y)) (u a)
  | dag j τ => dag j (u τ)
  | phi x y => phi (u x) (u y)
  | add as => add (as.map u)
  | t => t

partial def uncollapse (ρ S α : Term) : Term :=
  if α == ρ then S
  else if lt α ρ then α
  else uncollapseTop ρ S α

/-- All (ρ, T, β0) with ρ ≺ T ∈ SSt, T < β0 ∈ M_ρ and β = β0[ρ/T].
    The paper has T ≤ β0; the case β0 = T (β = ρ) is added in `uncsAll`.
    -- RECON: case 6 uses only T < β0: with β0 = T, case 6(a) reads
    -- "β < α iff β < α" and 6(b) likewise.
    -- RECON: only one level of collapse (T ∈ SSt, not SSt^M). -/
partial def uncs (β : Term) : List (Term × Term × Term) :=
  (markers β).filterMap fun ρ =>
    match chainTop ρ with
    | T@(dag _ _) =>
        if isPsiLike ρ && isSSt T then
          let β0 := uncollapseTop ρ T β
          if β0 != β && lt T β0 && allLt (K ρ β0) (p0 ρ) && collapse ρ T β0 == β
          then some (ρ, T, β0) else none
        else none
    | _ => none

/-- Candidates for ρ: every collapsed strongly critical term other than ρ
    contains a marker 𝕀_N[ρ] or S^{†⃗i}[ρ/S]. -/
partial def markers (t : Term) : List Term :=
  ((subterms t).filterMap fun x => match x with
    | INbr ρ => some ρ
    | coll _ ρ _ => some ρ
    | _ => none).eraseDups

/-- p₀(α)  (Def. 3.30.2(a); (b) is not needed for one level of collapse). -/
partial def p0 (t : Term) : Term :=
  match t with
  | psi σ _ a => match σ with
    | dag _ _ => a
    | psi .. => p0 σ
    | _ => zero
  | _ => zero

/-- Def. 3.35.5 / Prop. 3.27. -/
partial def case5 (β α : Term) : Bool :=
  match psiView β, psiView α with
  | some (π, f, b), some (κ, g, a) =>
      le π α
      || (lt b a && lt β κ && allLt (Kl α (fldL f ++ [π, b])) a)
      || (lt a b && someLe b (Kl β (fldL g ++ [κ, a])))
      || (b == a && lt κ π && someLe b (K β κ))
      || (b == a && π == κ && allLt (Kl α (fldL f)) a && lxLt zero f g)
      || (b == a && π == κ && someLe b (Kl β (fldL g)))
  | _, _ => false

partial def allLt (l : List Term) (a : Term) : Bool := l.all fun x => lt x a
/-- "b ≤ K" means b ≤ x for some x ∈ K. -/
partial def someLe (b : Term) (l : List Term) : Bool := l.any fun x => le b x

/-- K_δ(α) = K_X(α) with X = {β : β < δ}  (Def. 3.31). -/
partial def K (δ α : Term) : List Term :=
  match α with
  | zero | Omega | IN => []
  | add as => Kl δ as
  | phi x y => Kl δ [x, y]
  | psiOmega a' => if lt α δ then [] else a' :: K δ a'
  | psiI κ a' => if lt α δ then [] else a' :: Kl δ [κ, a']
  | dag _ T => if T == zero then [] else if lt α δ then [] else K δ T
  | psi σ f a' => if lt α δ then [] else a' :: Kl δ (σ :: a' :: fldL f)
  | INbr τ => if lt α δ then [] else K δ τ                 -- Def. 3.33.2, 3.33.5
  | coll _ τ _ => if lt α δ then [] else K δ τ             -- Def. 3.33.2, 3.33.8

partial def Kl (δ : Term) (l : List Term) : List Term := l.flatMap (K δ)

-- ### Ordinal arithmetic on normal forms

/-- Ordinal sum α + β. -/
partial def plus (α β : Term) : Term :=
  match comps β with
  | [] => α
  | lead :: _ =>
      let keep := (comps α).filter fun c => le lead c
      mkSum (keep ++ comps β)

/-- Ordinal difference: the γ with β + γ = α (assumes β ≤ α). -/
partial def sub (α β : Term) : Term :=
  match comps α, comps β with
  | _, [] => α
  | [], _ => zero
  | a :: as, b :: bs =>
      if a == b then sub (mkSum as) (mkSum bs)
      else α

/-- Exponent: an additive principal t equals ω^(expOf t). -/
partial def expOf : Term → Term
  | phi z x => if z == zero then x else phi z x
  | t => t

/-- φβγ normalised: returns γ (resp. β) when φβγ is a fixed point. -/
partial def mkPhi (β γ : Term) : Term :=
  if γ == zero && isSC β then β
  else if isSC γ && lt β γ then γ
  else match γ with
    | phi β' _ => if lt β β' then γ else phi β γ
    | _ => phi β γ

partial def omegaPow (x : Term) : Term := mkPhi zero x

/-- 𝕀·ξ = Σ ω^(𝕀 + x_j) for ξ = Σ ω^(x_j). -/
partial def mulI (ξ : Term) : Term :=
  mkSum ((comps ξ).map fun t => omegaPow (plus IN (expOf t)))

/-- ξ·ω = ω^(e+1), e the leading exponent. -/
partial def mulOmega (ξ : Term) : Term :=
  match comps ξ with
  | [] => zero
  | t :: _ => omegaPow (plus (expOf t) one)

/-- θ̃_{ω^c}(ξ; 𝕀) = φ_c(𝕀·ξ)  (Def. 3.1). -/
partial def thetaOP (c ξ : Term) : Term := mkPhi c (mulI ξ)

/-- θ̃_b(ξ; 𝕀) for b = ω^{c_m} + ⋯ + ω^{c_0}: θ̃_{c+̇ω^b}(ξ) = θ̃_c(θ̃_{ω^b}(ξ)). -/
partial def theta (b ξ : Term) : Term :=
  (comps b).reverse.foldl (fun acc t => thetaOP (expOf t) acc) ξ

-- ### Base-𝕀 normal form (Def. 3.1/3.2)

/-- Split an exponent x = 𝕀·ζ + r with r < 𝕀. -/
partial def divModI (x : Term) : Term × Term :=
  let cs := comps x
  let hi := cs.filter fun u => le IN u
  let lo := cs.filter fun u => !(le IN u)
  (mkSum (hi.map fun u => omegaPow (sub (expOf u) IN)), mkSum lo)

/-- The monomial 𝕀^ζ as θ̃_{ω^c}(η): returns (c, η), or none if 𝕀^ζ has no
    θ̃-normal form (e.g. ζ = ε_{𝕀+1}).  -- RECON: such values are rejected. -/
partial def monoOf (ζ : Term) : Option (Term × Term) :=
  match ζ with
  | phi β γ =>
      if β != zero && lt IN ζ then
        let (η, r) := divModI γ
        if r == zero then some (β, η) else none
      else some (zero, ζ)
  | _ => some (zero, ζ)

/-- Groups of the base-𝕀 expansion: each group is (monomial (c, η), the
    original Cantor components making up θ̃_{ω^c}(η)·a). -/
partial def groups (ξ : Term) : Option (List ((Term × Term) × List Term)) :=
  let tagged := (comps ξ).map fun t => ((divModI (expOf t)).1, t)
  let rec go : List (Term × Term) → List (Term × List Term) → List (Term × List Term)
    | [], acc => acc.reverse
    | (ζ, t) :: rest, (ζ', ts) :: acc =>
        if ζ == ζ' then go rest ((ζ', ts ++ [t]) :: acc) else go rest ((ζ, [t]) :: (ζ', ts) :: acc)
    | (ζ, t) :: rest, [] => go rest [(ζ, [t])]
  let gs := go tagged []
  gs.foldr (fun (ζ, ts) acc => do
      let m ← monoOf ζ
      let rest ← acc
      pure ((m, ts) :: rest)) (some [])

/-- The digit a of a group θ̃(η)·a: the components divided by 𝕀^ζ. -/
partial def digitOf (ts : List Term) : Term :=
  mkSum (ts.map fun t => omegaPow (divModI (expOf t)).2)

partial def monoVal (m : Term × Term) : Term := thetaOP m.1 m.2

/-- Segments of ξ (Def. 3.2.1), shortest first, excluding the empty one. -/
partial def segments (ξ : Term) : List Term :=
  match groups ξ with
  | none => []
  | some gs => (List.range gs.length).map fun n =>
      mkSum ((gs.take (n+1)).flatMap fun g => g.2)

partial def tl (ξ : Term) : Term :=
  match groups ξ with
  | some gs => match gs.getLast? with
    | some g => monoVal g.1
    | none => zero
  | none => zero

partial def hdMono (ξ : Term) : Option (Term × Term) :=
  match groups ξ with
  | some (g :: _) => some g.1
  | _ => none

/-- θ̃^{-c}(ζ; 𝕀) for a monomial ζ = θ̃_b(ξ)  (Def. 3.2.2). -/
partial def thetaNeg (c ζ : Term) : Term :=
  match hdMono ζ with
  | none => zero
  | some (bc, ξ) =>
      let b := omegaPow bc
      if le c b then theta (sub b c) ξ
      else if ξ == zero then zero
      else match hdMono ξ with
        | some m => thetaNeg (sub c b) (monoVal m)
        | none => zero

-- ### Finite functions (Defs. 3.4, 3.24, 3.25)

partial def fAt (f : List (Term × Term)) (c : Term) : Term :=
  match f.find? (fun p => p.1 == c) with
  | some p => p.2
  | none => zero

/-- f <^c_𝕀 ξ  (Def. 3.4.2). -/
partial def ltC (f : List (Term × Term)) (c ξ : Term) : Bool :=
  let above := f.filter fun p => le c p.1
  if above.isEmpty then true
  else
    let strict := f.filter fun p => lt c p.1
    match strict.head? with
    | none => lt (fAt f c) ξ
    | some (e, _) =>
        let d := sub e c
        (segments ξ).any fun μ => lt (fAt f c) μ && ltC f e (thetaNeg d (tl μ))

/-- A = ω·a_Λ (Def. 6.1.1 with digits kept). -/
partial def valA (ξ : Term) : Term :=
  match groups ξ with
  | none => zero
  | some gs => mkSum (gs.flatMap fun (m, ts) =>
      let v := thetaOP m.1 (valA m.2)
      (comps (digitOf ts)).map fun t =>
        let e := plus (expOf v) (expOf t)
        omegaPow (if v == one then plus one e else e))
/-- o(f) (Def. 6.1.2). -/
partial def oFn (f : List (Term × Term)) : Term :=
  let rec go : List (Term × Term) → Term
    | [] => zero
    | [(_, x)] => valA x
    | (c, x) :: (c', x') :: r => plus (valA x) (theta (sub c' c) (plus (go ((c', x') :: r)) one))
  if f.isEmpty then zero else go (if fAt f zero == zero then (zero, zero) :: f else f)
/-- Repaired irreducibility: no value has an absorbed last component. -/
partial def irredR (f : List (Term × Term)) : Bool :=
  match f with
  | (c, x) :: (c', x') :: r =>
      let P := theta (sub c' c) (plus (oFnFrom ((c', x') :: r)) one)
      (match (comps (valA x)).getLast? with | some t => le P t | none => true) && irredR ((c', x') :: r)
  | _ => true
partial def oFnFrom (f : List (Term × Term)) : Term :=
  match f with
  | [] => zero
  | [(_, x)] => valA x
  | (c, x) :: (c', x') :: r => plus (valA x) (theta (sub c' c) (plus (oFnFrom ((c', x') :: r)) one))

/-- Irreducibility (Def. 3.24), or its repair. -/
partial def irreducible (f : List (Term × Term)) : Bool :=
  if repair25 then irredR f else
  if f.length ≤ 1 then true
  else
    let n := f.length
    let (c, fc) := f[n-2]!
    let (cd, fcd) := f[n-1]!
    let d := sub cd c
    let th := theta d fcd
    lt th (tl fc) && irreducible (f.take (n-2) ++ [(c, plus fc th)])

/-- Irreducibility (Def. 3.24), as written. -/
partial def irreducibleW (f : List (Term × Term)) : Bool :=
  if f.length ≤ 1 then true
  else
    let n := f.length
    let (c, fc) := f[n-2]!
    let (cd, fcd) := f[n-1]!
    let d := sub cd c
    let th := theta d fcd
    lt th (tl fc) && irreducibleW (f.take (n-2) ++ [(c, plus fc th)])

/-- f <^b_lx g  (Def. 3.25). -/
partial def lxLt (b : Term) (f g : List (Term × Term)) : Bool :=
  if repair25 then lt (oFn f) (oFn g) else
  let args := (f.map (·.1) ++ g.map (·.1)).filter fun e => le b e
  let diff := args.filter fun e => !(fAt f e == fAt g e)
  match diff.foldl (fun acc e => match acc with
                     | none => some e
                     | some m => if lt e m then some e else some m) none with
  | none => false
  | some c =>
      let fc := fAt f c
      let gc := fAt g c
      if lt fc gc then
        match (segments gc).find? (fun μ => lt fc μ) with
        | none => false
        | some μ =>
            (f.filter fun p => lt c p.1).all fun (e, fe) =>
              !(le (tl μ) (theta (sub e c) fe)) || lxLt e f g
      else
        match (segments fc).find? (fun ν => lt gc ν) with
        | none => false
        | some ν =>
            (g.filter fun p => lt c p.1).any fun (e, ge) =>
              lxLt e f g && le (tl ν) (theta (sub e c) ge)

/-- f <^b_lx g  (Def. 3.25, as written, whatever `repair25` is). -/
partial def lxLtW (b : Term) (f g : List (Term × Term)) : Bool :=
  let args := (f.map (·.1) ++ g.map (·.1)).filter fun e => le b e
  let diff := args.filter fun e => !(fAt f e == fAt g e)
  match diff.foldl (fun acc e => match acc with
                     | none => some e
                     | some m => if lt e m then some e else some m) none with
  | none => false
  | some c =>
      let fc := fAt f c
      let gc := fAt g c
      if lt fc gc then
        match (segments gc).find? (fun μ => lt fc μ) with
        | none => false
        | some μ =>
            (f.filter fun p => lt c p.1).all fun (e, fe) =>
              !(le (tl μ) (theta (sub e c) fe)) || lxLtW e f g
      else
        match (segments fc).find? (fun ν => lt gc ν) with
        | none => false
        | some ν =>
            (g.filter fun p => lt c p.1).any fun (e, ge) =>
              lxLtW e f g && le (tl ν) (theta (sub e c) ge)

end

/-! ## Membership in OT(𝕀_1)  (Def. 3.31.1–7, N = 1) -/

def INsq : Term := phi zero (add [IN, IN])           -- 𝕀² = ω^(𝕀·2)
def epsI : Term := phi one (add [IN, one])           -- ε(𝕀) = φ1(𝕀+1)

/-- SC(α) (§3.4, modified: SC(Ω) = SC(𝕀) = ∅). -/
partial def SCset : Term → List Term
  | zero | Omega | IN => []
  | add as => as.flatMap SCset
  | phi x y => SCset x ++ SCset y
  | t => [t]

/-- α ∈ C_0(Y): generated from {0, Ω, 𝕀} ∪ Y by +, φ and † (Def. 3.8.1
    with a = 0, so no ψ-clauses apply). -/
partial def hull0 (Y : List Term) (x : Term) : Bool :=
  x == zero || x == Omega || x == IN || Y.contains x ||
  match x with
  | add as => as.all (hull0 Y)
  | phi a b => hull0 Y a && hull0 Y b
  | dag _ t => hull0 Y t
  | _ => false

/-- x ∈ M_α = C_{p₀(α)}(α)  iff  K_α(x) < p₀(α). -/
def inM (α x : Term) : Bool := allLt (K α x) (p0 α)

/-- Base-Λ value condition of Def. 3.4.1: all digits 1, except the last,
    which must be 1 when its index b₀ > 1. -/
def baseValueOK (ξ : Term) : Bool :=
  match groups ξ with
  | none => false
  | some gs =>
      let n := gs.length
      (List.range n).all fun i =>
        let (m, ts) := gs[i]!
        if i + 1 < n then digitOf ts == one
        else (m.1 == zero) || digitOf ts == one

def sortedArgs (f : List (Term × Term)) : Bool :=
  (f.zip (f.drop 1)).all fun (p, q) => lt p.1 q.1

mutual
partial def isOT (t : Term) : Bool := isOTstd t || isOTcoll t

partial def isOTstd (t : Term) : Bool :=
  match t with
  | zero | Omega | IN => true
  | add as =>
      as.length ≥ 2 && as.all (fun x => isOT x && x != zero && !(match x with | add _ => true | _ => false))
      && (as.zip (as.drop 1)).all (fun (p, q) => le q p)
  | phi β γ =>
      isOT β && isOT γ && mkPhi β γ == t && lt t epsI
  | psiOmega a => isOT a && allLt (K t a) a
  | psiI κ a => κ == IN && isOT a && allLt (K t a) a
  | dag _ T =>                                         -- 3.31.1, 3.31.4, 3.31.7
      T == zero || (isOT T && inSt T)
  | psi σ f a => isOT σ && isOT a && funOK f && isOTpsi σ f a
  | _ => false

/-- Clauses 3.31.8–9 (one level): t is the collapse β0[ρ/T] of some
    β0 ∈ OT ∩ M_ρ with T < β0, ρ ≺ T ∈ SSt. -/
partial def isOTcoll (t : Term) : Bool :=
  (match t with | zero | Omega | IN | add _ | phi _ _ => false | _ => true)
  && (uncs t).any fun (_, _, β0) => isOTstd β0

partial def funOK (f : List (Term × Term)) : Bool :=
  sortedArgs f && f.all (fun (c, v) => isOT c && isOT v && v != zero && lt c IN && baseValueOK v)

/-- Clauses 3.31.5 and 3.31.6. -/
partial def isOTpsi (σ : Term) (f : List (Term × Term)) (a : Term) : Bool :=
  let α := psi σ f a
  match σ with
  | dag _ _ =>                                         -- 3.31.5
      let T := dagBase σ
      isSSt σ && (T == zero || inSt T)
      && f.length ≤ 1
      && f.all (fun (_, ξ) => lt ξ INsq)
      && allLt (Kl σ (σ :: a :: fldL f)) a
      && (fldL f).all (hull0 (SCset a))                -- (11)
      && (match T with | psiI _ b => lt b a | _ => true) -- (12)
  | psi _ fπ _ =>                                      -- 3.31.6
      isSSt (chainTop σ)
      && (fπ.any fun (c, fc) =>
            let below := (fπ.map (·.1) ++ f.map (·.1)).filter fun e => lt e c
            let dOpt : Option Term :=
              match below.foldl (fun acc e => match acc with
                                  | none => some e
                                  | some m => if lt m e then some e else some m) none with
              | some d => some d
              | none => if lt zero c then some zero else none
            match dOpt with
            | none => false
            | some d =>
                f.isEmpty ||
                (irreducible f
                 && (f.filter fun p => lt p.1 d).all (fun (e, ge) => le ge (fAt fπ e))
                 && (fπ.filter fun p => lt p.1 d).all (fun (e, _) => le (fAt f e) (fAt fπ e))
                 && lt (fAt f d) (plus (fAt fπ d) (mulOmega (theta (sub c d) fc)))
                 && ltC f c fc))
      && allLt (Kl σ (σ :: a :: fldL f)) a
      && (fldL f ++ [p0 α]).all (inM α)              -- (13)
  | _ => false
end

/-! ## Pretty printing -/

partial def pp : Term → String
  | zero => "0"
  | Omega => "Ω"
  | IN => "I"
  | add as => "(" ++ " + ".intercalate (as.map pp) ++ ")"
  | phi a b => if a == zero then (if b == zero then "1" else s!"ω^{pp b}") else s!"φ({pp a},{pp b})"
  | psiOmega a => s!"ψΩ({pp a})"
  | psiI κ a => if κ == IN then s!"ψI({pp a})" else s!"ψ[{pp κ}]({pp a})"
  | psi σ f a =>
      let fs := if f.isEmpty then "" else "{" ++ ",".intercalate (f.map fun (c, v) => s!"{pp c}↦{pp v}") ++ "}"
      s!"ψ[{pp σ}]{fs}({pp a})"
  | dag _ t => s!"{pp t}†"
  | INbr r => s!"I[{pp r}]"
  | coll a r s => s!"{pp a}[{pp r}/{pp s}]"

end Z2Consistency.OT1
