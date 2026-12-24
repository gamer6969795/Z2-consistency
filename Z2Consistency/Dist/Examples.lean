/-
  Dist/Examples.lean: Findings 9 and 10 on terms of OT(𝕀₁).
-/
import Z2Consistency.F4.Fun

namespace Z2Consistency.Dist.Examples
open Z2Consistency.F4

/-- C^α(X), Def. 7.1, on coded terms.  A finite function is represented by the term o(f), which is in C^α(X)
    iff its components are (all functions below are ∅ or {0 ↦ 1}).
    Clause 6 is read as in the proof of Lemma 7.20: T^{†k} ∈ C^α(X) if T ∈ C^α(X), T^{†k} ≥ α. -/
def inC (X : T → Bool) (α : T) : T → Bool
  | .zero | .Om | .I => true
  | .add x y => (X (.add x y) && lt (.add x y) α) || (inC X α x && inC X α y)
  | .phi x y => (X (.phi x y) && lt (.phi x y) α) || (inC X α x && inC X α y)
  | .psi p f a => (X (.psi p f a) && lt (.psi p f a) α) || (lt α p && inC X α p && inC X α f && inC X α a)
  | .dag i t => (X (.dag i t) && lt (.dag i t) α) || (le α (.dag i t) && inC X α t)
  | .Ib r => (X (.Ib r) && lt (.Ib r) α) || (le α (.Ib r) && inC X α r)
  | .dc i r t => (X (.dc i r t) && lt (.dc i r t) α) || (le α (.dc i r t) && inC X α r)

def z : FT := .zero
def one : FT := .phi z z
/-- S = 0^†, ρ = ψ_S(0), α = 𝕀[ρ], β = 𝕀[ρ] + 1. -/
def S : FT := .dag 0 z
def ρ : FT := .psi S .nil z
def α : FT := .coll ρ .I
def β : FT := .add α one
#guard [S, ρ, α, β].all fun x => isF x && inN 1 x

/-! **Finding 9.**  P = {ρ}.  The hypothesis of Prop. 7.2 holds: P has no element ≥ α.  α < β < α^{†0}.
    α ∈ C^α(P) \ C^β(P), against Prop. 7.2.2 (uses only clauses 1 and 6 of Def. 7.1). -/
def P (x : T) : Bool := x == tr ρ
#guard ltF ρ α && ltF α β
#guard inC P (tr α) (tr α) && !(inC P (tr β) (tr α))

/-! The regular term 𝕀[ρ] lies below ρ₁ = ψ_S^{0 ↦ 1}(0), which is not regular; this is why Claim 7.18, Case 1, needs
    the hypothesis `H77'`. -/
def ρ₁ : FT := .psi S (.pt z one .nil) z
#guard isF ρ₁ && ltF α ρ₁

/-! **Finding 10.**  κ = ψ_𝕀(0) ∈ LSt₁.  κ ∈ C^κ(Y) for every Y; S < κ; S ∉ C^κ(Y) if S ∉ Y.  So Y may stop below S. -/
def κ : FT := .psi .I .nil z
#guard isF κ && ltF S κ
#guard inC (fun x => lt x (tr S)) (tr κ) (tr κ) && !(inC (fun x => lt x (tr S)) (tr κ) (tr S))
#guard inC (fun x => lt x (tr S)) (tr S) (tr S)

end Z2Consistency.Dist.Examples
