/-
  Calc/Examples.lean: Findings 11–14 (§§4–5 of the paper) on terms of OT(𝕀₁).
  Only the ordinals and finite functions of the examples are checked here, not derivations.
-/
import Z2Consistency.F4.Fun

namespace Z2Consistency.Calc.Examples
open Z2Consistency.F4

def z : FT := .zero
def one : FT := .phi z z
def two : FT := .add one one
def I2 : FT := .add .I .I
def I3 : FT := .add .I I2
/-- 0 < S = 0^† < T = S^† < L = ψ_𝕀(0), three stable ordinals; L plays Λ₀. -/
def S : FT := .dag 0 z
def T : FT := .dag 0 S
def L : FT := .psi .I .nil z
def o (f : FT) : F4.T := code (trL f)
#guard ltF S T && ltF T L

/-! **Finding 11** (Lemma 5.2, Case 3).  g = {L ↦ 𝕀·3} is the cap at S, x = L, f = {L ↦ 𝕀}, rk(∆) = T.  The new stable
    ordinal T carries the cap k = {T+1 ↦ 𝕀}, which (dom) allows.  k ≠ g, and o(k) < o(f): f is no step down from k. -/
def g : FT := .pt L I3 .nil
def f : FT := .pt L .I .nil
def k : FT := .pt (.add T one) .I .nil
def ρS : FT := .psi S g (.add .I one)
def ρT : FT := .psi T k (.add .I one)
#guard [ρS, ρT].all fun x => isF x && inN 1 x
#guard lt (o f) (o g) && lt (o k) (o f)

/-! **Finding 12** (Lemma 5.12, Case 2).  T = L is a limit stable ordinal in dom(Q), b = L.  S₀ = S is the largest successor
    stable in dom(Q); a (dom) adds U = S^† ∈ (S₀, L), with the cap g₀ = {M ↦ 𝕀·3}, M = ψ_𝕀(1) > L playing Λ₀, s(g₀) = M > b. -/
def M : FT := .psi .I .nil one
def g₀ : FT := .pt M I3 .nil
def ρU : FT := .psi T g₀ (.add .I one)
#guard isF M && ltF L M && ltF S T && ltF T L
#guard isF ρU && inN 1 ρU

/-! **Finding 13** (very good extensions of Q^σ).  c = 𝕀·2 plays γ₀.  σ = ψ_{ρ'}^{f}(𝕀+α), α = ψ_S(c) < S < σ < ρ' < T. -/
def ρ' : FT := .psi T g (.add .I one)
def α : FT := .psi S .nil I2
def σ : FT := .psi ρ' f (.add .I α)
#guard [ρ', α, σ].all fun x => isF x && inN 1 x
#guard ltF α S && ltF S σ && ltF σ ρ' && ltF ρ' T
/-- A controlled value below S, ψ_S^g(𝕀+T+1), lies below α. -/
def ρ₀ : FT := .psi S g (.add .I (.add T one))
#guard isF ρ₀ && ltF ρ₀ α

/-! **Finding 14** (Lemma 5.12, Case 3.2).  b = S+1, g₂ = {S+2 ↦ 𝕀·3}, f₂ = {S+2 ↦ 𝕀}, a = φ_{S+1}(0),
    f₁ = h^b(f₂; a) = {S+1 ↦ θ̃₁(a) + 𝕀}.  σ₂ and κ₂ are in the classes for f₂ and f₁, but σ₂ < κ₂.  σ₃ is a good choice. -/
def g₂ : FT := .pt (.add S two) I3 .nil
def f₂ : FT := .pt (.add S two) .I .nil
def a : FT := .phi (.add S one) z
def f₁ : FT := .pt (.add S one) (.add (.phi z (.phi z (.add .I a))) .I) .nil
def ρ₂ : FT := .psi S g₂ (.add .I one)
def σ₂ : FT := .psi ρ₂ f₂ (.add .I two)
def κ₂ : FT := .psi ρ₂ f₁ (.add .I (.add one two))
def σ₃ : FT := .psi ρ₂ f₂ (.add .I (.add κ₂ one))
#guard [ρ₂, σ₂, κ₂, σ₃].all fun x => isF x && inN 1 x
#guard lt (o f₁) (o f₂) && lt (o f₂) (o g₂)
#guard ltF σ₂ κ₂ && ltF κ₂ σ₃ && ltF σ₃ ρ₂

/-! Candidate repair "own caps": the reflection at T adds its own guarded ordinal (ρ'', g) above ρ_T, and σ'' ∈ (ρ_T, ρ'') with m(σ'') = f. -/
def ρ'' : FT := .psi T g (.add .I two)
def σ'' : FT := .psi ρ'' f (.add .I (.add ρT one))
#guard [ρ'', σ''].all fun x => isF x && inN 1 x
#guard ltF ρT ρ'' && ltF ρT σ'' && ltF σ'' ρ'' && ltF ρ'' T

end Z2Consistency.Calc.Examples
