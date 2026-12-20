/-
  OTSyntax.lean
  =============
  Raw term syntax of Arai's notation system OT(𝕀_N)
  (arXiv:2311.12459v4, §3.4, Definitions 3.28–3.33).

  This file fixes the *terms only*. Membership α ∈ OT(𝕀_N) (Def. 3.31),
  the K-sets K_X(α), the Mostowski collapse α[ρ/S] (Def. 3.33) and the
  order < (Def. 3.35 together with Props. 3.17, 3.20, 3.27, Lemma 3.19,
  Cor. 3.23) are defined simultaneously in the paper and are the next layer.

  Paper ↔ Lean:
    0, Ω, 𝕀_N                         zero, Omega, IN
    α_m + ⋯ + α_0  (m > 0)             add [α_m, …, α_0]
    φβγ                                phi β γ
    ψ_Ω(a)                             psiOmega a
    ψ_κ(a), κ ∈ {𝕀_N, 𝕀_N[τ]}           psiI κ a
    ψ^f_κ(a)                           psi κ f a       (f as its support graph)
    α^{†i}                             dag i α
    𝕀_N[ρ]                             INbr ρ
    α[ρ/S]                             coll α ρ S
-/

namespace Z2Consistency.OT

/-- Ordinal terms of OT(𝕀_N). A finite function `f` (Def. 3.4) is given by
    its graph on `supp f` as a list of (argument, value) pairs, increasing in
    the argument. -/
inductive Term where
  | zero : Term
  | Omega : Term
  | IN : Term
  | add : List Term → Term
  | phi : Term → Term → Term
  | psiOmega : Term → Term
  | psiI : Term → Term → Term
  | psi : Term → List (Term × Term) → Term → Term
  | dag : Nat → Term → Term
  | INbr : Term → Term
  | coll : Term → Term → Term → Term
  deriving Repr, Inhabited, BEq, Hashable

open Term

/-- `fld f = ⋃ {{c, f c} : c ∈ supp f}` (Def. 3.4.1), as a list. -/
def fld (f : List (Term × Term)) : List Term :=
  f.flatMap fun p => [p.1, p.2]

/-- Immediate subterms `k(α)` (§3.4, before Def. 3.29):
    k(α_m+⋯+α_0) = {α_0,…,α_m}, k(φαβ) = {α,β}, k(ψ_{𝕀_N}(a)) = {𝕀_N, a},
    k(ψ^f_σ(a)) = {σ, a} ∪ fld(f).
    The remaining constructors are not covered by that clause in the paper;
    their subterms are taken from Defs. 3.31 and 3.33 (K-set clauses). -/
def k : Term → List Term
  | add as => as
  | phi a b => [a, b]
  | psiOmega a => [a]
  | psiI κ a => [κ, a]
  | psi σ f a => σ :: a :: fld f
  | dag _ a => [a]
  | INbr ρ => [ρ]
  | coll a ρ S => [a, ρ, S]
  | _ => []

/-- `m(α)`: the "Mahlo degree" of α = ψ^f_σ(a) is f; otherwise ∅ (Def. 3.31). -/
def m : Term → List (Term × Term)
  | psi _ f _ => f
  | _ => []

/-- Length ℓα: number of symbol occurrences (§3.4 after Lemma 3.37). -/
partial def length : Term → Nat
  | zero | Omega | IN => 1
  | add as => 1 + (as.map length).sum
  | phi a b => 1 + length a + length b
  | psiOmega a => 1 + length a
  | psiI κ a => 1 + length κ + length a
  | psi σ f a => 1 + length σ + length a + ((fld f).map length).sum
  | dag _ a => 1 + length a
  | INbr ρ => 1 + length ρ
  | coll a ρ S => 1 + length a + length ρ + length S

/-- Terms that can only denote strongly critical numbers (the domain of
    Def. 3.35): everything except 0, sums and φ-terms.
    (A φ-term in normal form φβγ with β, γ < φβγ is not strongly critical.) -/
def isSCShape : Term → Bool
  | zero | add _ | phi _ _ => false
  | _ => true

/-- ψ-terms, Def. 3.29.1: α ∈ Ψ ⇔ α = ψ^f_κ(a) for some κ, f, a. -/
def isPsi : Term → Bool
  | psi .. => true
  | _ => false

/-- The relation `ρ ≺ σ` of Def. 3.28 is the transitive closure of
    ρ = ψ^f_σ(a).  One step: -/
def stepPrec (ρ : Term) : Option Term :=
  match ρ with
  | psi σ _ _ => some σ
  | _ => none

/-- Iterate ≺ upward from ρ (at most `fuel` steps); used to decide ρ ≺ S. -/
def precChain : Nat → Term → List Term
  | 0, _ => []
  | n+1, ρ => match stepPrec ρ with
    | some σ => σ :: precChain n σ
    | none => []

-- Small examples.
/-- 𝕀_N itself as Ω^{†(N+1)} is a constant here; `ψ_{𝕀_N}(0)` is the least
    element of LSt_N. -/
def psiIN0 : Term := psiI IN zero
/-- S = ψ_{𝕀_N}(0)^{†1} ∈ SSt_1, and a ψ-term collapsing below it. -/
def S1 : Term := dag 1 psiIN0
def ex : Term := psi S1 [] (add [IN, IN])

#eval (precChain 5 ex).length   -- 1: ex ≺ S1
#eval length ex                  -- symbol count

end Z2Consistency.OT
