# Formalization notes: OT(𝕀_N) (arXiv:2311.12459v4, §3)

## Finding 1: Lemma 3.37 is stated without proof

Lemma 3.37 says "(OT(𝕀_N), <) is a computable linear order", with < and =
decidable and membership decidable. The paper gives no proof (p. 21): the text
moves straight on to Prop. 3.38. Formalizing the lemma is therefore
**new verification work**, not a transcription of an existing argument.

## Finding 2: the order is not given as one self-contained definition

Before Def. 3.34 (p. 20), the order on general terms is said to be defined
"according to Lemmas 3.16 and 3.19, Propositions 3.17, 3.20, and 3.27, and
Corollary 3.23, provided that α ∈ C_γ(δ) is replaced by K_δ(α) < γ".
Those results are proved *semantically*, in ZFC + "𝕀_N is regular and the
N-shrewd cardinals are stationary in it" (§3.2). Def. 3.35 gives only the
cases for strongly critical terms. A computable `<` has to be reconstructed
by combining:

- Prop. 3.17: ψ_{𝕀_N} and ψ_Ω comparisons, Ω^{†N(k)} < ψ_{𝕀_N}(b), the † iterates
- Lemma 3.19 / Cor. 3.23: ψ^f_κ(a) < κ
- Prop. 3.20: α^{†j} < ψ^f_S(a) for j < i
- Prop. 3.27: comparing ψ^f_π(b) with ψ^g_κ(a) (six cases; the same as Def. 3.35.5)
- Def. 3.35: cases 1–8 (Ω, the †-terms, ψ-terms, collapsed terms, ≺_R)
- standard Veblen / Cantor-normal-form comparison for + and φ

## Finding 3: one simultaneous recursion

OT(𝕀_N) membership (Def. 3.31), the K-sets K_X(α), M_ρ = C_b(ρ) (Def. 3.30),
the collapse α[ρ/S] (Def. 3.33) and < (Def. 3.35) all refer to each other.
In Lean this needs one mutually recursive definition, with termination by
term length ℓα, or a definition by well-founded recursion on pairs.

## Supporting machinery needed (§3, pp. 6–15)

1. θ̃_b(ξ; Λ) and the base-Λ normal form (Defs. 3.1, 3.2) for ordinals < Γ(𝕀_N)
2. Finite functions f : 𝕀_N → Γ(𝕀_N), the relation f <^c_Λ ξ (Def. 3.4)
3. Irreducibility (Def. 3.24) and f <^b_lx g (Def. 3.25)
4. ≺ and ⪯ (Def. 3.28), Ψ and Ψ_S (Def. 3.29), p₀ and M_α (Def. 3.30)
5. ≺_R and L(S) (Def. 3.34)

## Plan, in order

1. Veblen/CNF layer over abstract strongly-critical atoms (an extension of `CNF.lean`)
2. θ̃ normal forms and finite functions (items 1–3 above)
3. Simultaneous definition of OT(𝕀_1), K_X, ·[ρ/S], < for N = 1
4. Property-test < (transitivity, totality, antisymmetry) on random OT(𝕀_1)
   terms in Lean `#eval` before attempting proofs
5. Prove Lemma 3.37 for N = 1
6. Instantiate `NotationSystem` in `Skeleton.lean` with OT(𝕀_1)

Well-foundedness of OT(𝕀_N) (assumed in Thm. 1.1's proof: "we prove
Theorem 1.1 assuming that the notation system OT(𝕀_N) is a well ordering")
remains the TI hypothesis of the skeleton.
