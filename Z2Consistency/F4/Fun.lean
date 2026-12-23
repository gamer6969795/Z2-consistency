/-
  F4/Fun.lean
  ===========
  OT(𝕀_N) with finite functions and iterated Mostowski collapse: terms ψ^f_π(a), f of any finite support,
  π ∈ {Ω, 𝕀} ∪ SSt ∪ Ψ (Def. 3.31.1–7), collapsed terms `coll ρ β` = β[ρ/S], ρ ≺ S < β, where β may
  be collapsed itself (Def. 3.31.8–9), and the code map f ↦ o(f).  `dag i x` is x^{†(i+1)};
  `inN N x`: all †-indices are ≤ N.

  `code f` is o(f) of Def. 6.1 (digits kept), written directly in normal form.  No
  comparison is needed to compute it: whether a component is absorbed is visible in the
  syntax.  Hence it is defined by structural recursion, before the order.
  All functions are total.
-/
import Z2Consistency.F4.Core

namespace Z2Consistency.F4
open T

/-! ### Term arithmetic without comparisons -/

/-- x + y when nothing is absorbed (concatenation of normal forms). -/
def app : T → T → T
  | zero, y => y
  | add a b, y => add a (app b y)
  | x, zero => x
  | x, y => add x y

/-- Does 𝕀 occur outside of ψ and †?  For normal forms: x ≥ 𝕀. -/
def hasI : T → Bool
  | I => true
  | add a b => hasI a || hasI b
  | phi a b => hasI a || hasI b
  | _ => false

/-- 1 + x. -/
def add1 (x : T) : T :=
  if x = zero then one else if head x = one then add one x else x
/-- 𝕀 + x. -/
def addI (x : T) : T :=
  if x = zero then I else if hasI (head x) && !(decide (head x = I)) then x else add I x

/-- ξ with 𝕀^{1+ζ}·r ↦ …: the action of a_Λ on exponents, 𝕀·ζ + r ↦ 𝕀·(ω·a(ζ)) + r. -/
def Ex : T → T
  | zero => zero
  | add x y => app (Ex x) (Ex y)
  | I => phi zero (add I one)
  | phi b g =>
      if hasI b || hasI g then
        match g with
        | add I t => phi zero (addI (add1 (Ex t)))
        | g => phi zero (addI (add1 (Ex g)))
      else phi b g
  | t => t
/-- ω·a_Λ(ξ)  (Def. 6.1.1 with the digits kept). -/
def Wa : T → T
  | zero => zero
  | add x y => app (Wa x) (Wa y)
  | I => phi zero (phi zero (add I one))
  | phi b g => if b = zero then phi zero (add1 (Ex g)) else phi b g
  | t => t

def expOf : T → T
  | phi b x => if b = zero then x else phi b x
  | t => t
/-- 𝕀·ξ. -/
def mulI : T → T
  | zero => zero
  | add x y => app (mulI x) (mulI y)
  | phi b x => if b = zero then (if x = zero then I else phi zero (addI x))
               else if hasI (phi b x) then phi b x else phi zero (add I (phi b x))
  | I => phi zero (add I I)
  | t => phi zero (add I t)
/-- θ̃_d(ξ; 𝕀), ξ ≥ 2 (Def. 3.1). -/
def theta : T → T → T
  | zero, x => x
  | add u v, x => phi (expOf u) (mulI (theta v x))
  | u, x => phi (expOf u) (mulI x)
/-- c' - c for c < c'. -/
def sub : T → T → T
  | add a b, add c d => if a = c then sub b d else add a b
  | add a b, c => if a = c then b else add a b
  | a, _ => a

/-- o(f) from the first support point on (Def. 6.1.2). -/
def oF : List (T × T) → T
  | [] => zero
  | [(_, x)] => Wa x
  | (c, x) :: (c', x') :: r => app (Wa x) (theta (sub c' c) (app (oF ((c', x') :: r)) one))
/-- o(f). -/
def code : List (T × T) → T
  | [] => zero
  | (c, x) :: r => if c = zero then oF ((c, x) :: r) else oF ((zero, zero) :: (c, x) :: r)

/-! ### Terms with finite functions -/

/-- `psi π f a` is ψ^f_π(a); functions are lists `pt c₁ v₁ (pt c₂ v₂ … nil)`, `nil = ∅`. -/
inductive FT where
  | zero | Om | I
  | add : FT → FT → FT
  | phi : FT → FT → FT
  | dag : Nat → FT → FT
  | psi : FT → FT → FT → FT
  | nil
  | pt : FT → FT → FT → FT
  | coll : FT → FT → FT
  deriving DecidableEq, Repr, Inhabited, Hashable

mutual
/-- Coding: replace every finite function f by o(f). -/
def tr : FT → T
  | .zero => T.zero | .Om => T.Om | .I => T.I
  | .add x y => T.add (tr x) (tr y)
  | .phi x y => T.phi (tr x) (tr y)
  | .dag i x => T.dag i (tr x)
  | .psi p f a => T.psi (tr p) (code (trL f)) (tr a)
  | .coll r b => cx (tr r) (top (tr r)) (tr b)
  | .nil => T.zero
  | .pt _ _ _ => T.zero
def trL : FT → List (T × T)
  | .pt c v f => (tr c, tr v) :: trL f
  | _ => []
end

/-- The order on terms (Def. 3.35, functions compared by o(f)). -/
def ltF (x y : FT) : Bool := lt (tr x) (tr y)

/-- Values: below ε(𝕀), i.e. no φ_b (b ≠ 0) above 𝕀. -/
def lowV : T → Bool
  | add a b => lowV a && lowV b
  | phi b g => (decide (b = zero) || !(hasI (phi b g))) && lowV b && lowV g
  | _ => true

/-- Support strictly increasing, below 𝕀; values nonzero and below ε(𝕀). -/
def funOK : List (T × T) → Bool
  | [] => true
  | (c, v) :: r => lt c I && !(decide (v = zero)) && lowV v && funOK r && match r with
    | [] => true
    | (c', _) :: _ => lt c c'

/-- 𝕀² = ω^(𝕀+𝕀). -/
def Isq : T := phi zero (add I I)

mutual
/-- Membership.  The K-conditions, normal-form conditions and o(g) < o(f) for ψ^g_π, m(π) = f,
    are those of `isOT` on the coded term; `isOT (code f)` is the repaired irreducibility. -/
def isF : FT → Bool
  | .zero => true | .Om => true | .I => true
  | .add x y => isF x && isF y && isOT (T.add (tr x) (tr y))
  | .phi x y => isF x && isF y && isOT (T.phi (tr x) (tr y)) && lowV (T.phi (tr x) (tr y))
  | .dag i x => isF x && isOT (T.dag i (tr x)) && decide (wd (tr x) = T.zero)
  | .psi p f a => isF p && isL f && isF a && isOT (T.psi (tr p) (code (trL f)) (tr a))
      && funOK (trL f) && decide (wd (tr p) = T.zero)
      && match tr p with
        | T.dag _ s => (match trL f with                                                 -- 3.31.5
            | [] => true
            | [(_, x)] => lt x Isq
            | _ => false)
          && (match dagBase s with
            | T.psi I _ b => lt b (tr a)                                                -- (12)
            | _ => true)
        | _ => true
  | .coll r b => isF r && isF b && isSC (tr b)
      && isChain (tr r) && isOT (cx (tr r) (top (tr r)) (tr b)) && decide (wd (cx (tr r) (top (tr r)) (tr b)) = tr r)
      && decide (un (tr r) (top (tr r)) (cx (tr r) (top (tr r)) (tr b)) = tr b)
  | .nil => false
  | .pt _ _ _ => false
def isL : FT → Bool
  | .nil => true
  | .pt c v f => isF c && isF v && isL f
  | _ => false
end

/-- All †-indices are ≤ N. -/
def inN (N : Nat) : FT → Bool
  | .add x y => inN N x && inN N y
  | .phi x y => inN N x && inN N y
  | .dag i x => decide (i + 1 ≤ N) && inN N x
  | .psi p f a => inN N p && inN N f && inN N a
  | .coll r b => inN N r && inN N b
  | .pt c v f => inN N c && inN N v && inN N f
  | _ => true

end Z2Consistency.F4
