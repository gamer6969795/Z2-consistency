# z2-consistency

A Lean 4 project for checking a Gentzen-style consistency proof of second-order
arithmetic Z₂, built on Toshiyasu Arai's claimed ordinal analysis
*An ordinal analysis of Π_N-Collection* (arXiv:2311.12459, v4).

Arai's claim (Thm. 1.4): |Z₂| = ψ_Ω(𝕀_ω) = sup_N ψ_Ω(ε_{𝕀_N+1}).

The project uses core Lean only (no Mathlib). Build it with `lake build`.

## Status

| File | Contents | State |
|---|---|---|
| `Z2Consistency/Skeleton.lean` | TI ↔ well-foundedness; Gentzen's reduction argument in abstract form; transfinite induction carried down along order embeddings; the union step Z₂ = ⋃ₙ Σ¹ₙ₊₂-DC+BI ⟹ Con(Z₂) from TI(OT(𝕀_ω)); a check that the hypotheses can all hold; a counterexample showing TI can't be dropped | Proved, no `sorry` |
| `Z2Consistency/CNF.lean` | Cantor-normal-form layer: a computable comparison, proved to be a strict total order | Proved, no `sorry` |
| `Z2Consistency/OTSyntax.lean` | Term syntax of OT(𝕀_N): constructors 0, Ω, 𝕀_N, +, φ, ψ_Ω, ψ_𝕀, ψ^f_κ, †i, 𝕀_N[·], ·[·/·]; immediate subterms k(α), m(α), fld, ℓα, ≺-chains | Definitions only |

**What is *not* verified yet:** all of Arai's actual mathematics. The embedding
of Z₂-fragment proofs, cut elimination, the definition of OT(𝕀_N), its
order, and its well-foundedness enter `Skeleton.lean` as hypotheses (fields
of `GentzenAnalysis` and `Z2Shape`). See `NOTES.md` for the roadmap.
