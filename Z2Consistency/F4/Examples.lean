/-
  F4/Examples.lean: small terms that show what is covered, and the two problems with Def. 3.33.
-/
import Z2Consistency.F4.Fun

namespace Z2Consistency.F4.Examples
open FT

def z : FT := .zero
def one : FT := .phi z z
/-- 0^{†1}, 0^{†2}. -/
def S1 : FT := .dag 0 z
def S2 : FT := .dag 1 z
/-- ρ = ψ_{0^{†1}}(0). -/
def ρ : FT := .psi S1 .nil z

/-! **Finding 7.**  0 < 0^{†1} < 0^{†2} and 0^{†2} ∈ M_ρ (its K-set is empty), so by Def. 3.31.9
    0^{†2}[ρ/0^{†1}] is a term of OT(𝕀_2); no clause of Def. 3.33 covers it.  Here it is `dc 1 ρ 0`. -/
def gap : FT := .coll ρ S2
#guard isF gap && inN 2 gap && ltF S1 S2
#guard tr gap == T.dc 1 (tr ρ) T.zero
-- it lies in the world of ρ: above S1[ρ/S1] = ρ, below 0^{†1}
#guard ltF ρ gap && ltF gap S1

/-! **Finding 8.**  τ = ψ_{0^†}(1), T = 0^{††}[τ/0^†] ∈ SSt^M, ρ' = ψ_{0^{††}}(0)[τ/0^†] = ψ_T(0) ≺ T, p₀(ρ') = 0.
    M_{ρ'} = C_0(ρ') contains 𝕀, 𝕀[τ] and 0^† (their K-sets are empty; τ < ρ'), all above T.
    (a) 𝕀[ρ'/T] = 𝕀[ρ'] (clause 2) and 𝕀[τ][ρ'/T] = 𝕀[τ[ρ'/T]] = 𝕀[τ] (clauses 5, 1; τ < T).  So 𝕀[τ] ≥ ρ' is
        fixed, against the opening sentence of Def. 3.33 ("α[ρ/S] = α iff α < ρ"), and as 𝕀[ρ'] < 𝕀[τ] < 𝕀
        the map reverses the order.
    (b) 0^†[ρ'/T] has no clause: 0 < T < 0^† (Finding 7 already for N = 1).
    Lemma 3.42 is NOT contradicted: it is stated for S ∈ SSt, and T ∈ SSt^M \ SSt.
    F4 only has the iterated collapses β[ρ₀/S₀][τ/S]; here 𝕀[ρ'] = 𝕀[ψ_{0^{††}}(0)/0^{††}][τ/0^†]. -/
def τ : FT := .psi S1 .nil one
def S11 : FT := .dag 0 S1
def ρ0 : FT := .psi S11 .nil z
def ρ' : FT := .coll τ ρ0
def Tt : FT := .coll τ S11
def Iτ : FT := .coll τ .I
def Iρ' : FT := .coll τ (.coll ρ0 .I)
#guard [τ, ρ0, ρ', Tt, Iτ, Iρ'].all fun x => isF x && inN 1 x
#guard ltF τ ρ' && ltF ρ' Tt && ltF Tt Iτ && ltF Iτ .I
#guard ltF ρ' Iρ' && ltF Iρ' Tt
#guard tr Iρ' == T.Ib (tr ρ')
-- K_{ρ'}(𝕀) = K_{ρ'}(𝕀[τ]) = K_{ρ'}(0^†) = ∅, tested as < p₀(ρ') = 0; and T < 0^†
#guard [T.I, tr Iτ, tr S1].all fun x => Klt (tr ρ') x T.zero
#guard ltF Tt S1

end Z2Consistency.F4.Examples
