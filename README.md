# z2-consistency

A Lean 4 project for checking a Gentzen-style consistency proof of second-order
arithmetic Z₂, built on Toshiyasu Arai's claimed ordinal analysis
*An ordinal analysis of Π_N-Collection* (arXiv:2311.12459, v4).

Arai's claim (Thm. 1.4): |Z₂| = ψ_Ω(𝕀_ω) = sup_N ψ_Ω(ε_{𝕀_N+1}).

The syntax, orders and tests use core Lean; the semantic proofs (`Sem/`, `F1/Sem/`, `F2/Sem/`, `F3/`, `F4/`, `Fix/`) use Mathlib.
Build it with `lake exe cache get && lake build`.

## Status

| File | Contents | State |
|---|---|---|
| `Z2Consistency/Skeleton.lean` | TI ↔ well-foundedness; Gentzen's reduction argument in abstract form; transfinite induction carried down along order embeddings; the union step Z₂ = ⋃ₙ Σ¹ₙ₊₂-DC+BI ⟹ Con(Z₂) from TI(OT(𝕀_ω)); a check that the hypotheses can all hold; a counterexample showing TI can't be dropped | Proved, no `sorry` |
| `Z2Consistency/CNF.lean` | Cantor-normal-form layer: a computable comparison, proved to be a strict total order | Proved, no `sorry` |
| `Z2Consistency/OTSyntax.lean` | Term syntax of OT(𝕀_N): constructors 0, Ω, 𝕀_N, +, φ, ψ_Ω, ψ_𝕀, ψ^f_κ, †i, 𝕀_N[·], ·[·/·]; immediate subterms k(α), m(α), fld, ℓα, ≺-chains | Definitions only |
| `Z2Consistency/OT1.lean` | Executable OT(𝕀_1): ordinal arithmetic, θ̃ normal forms, finite functions (<ᶜ, irreducibility, <_lx), K-sets, membership (Def. 3.31), Mostowski collapse (Def. 3.33), ≺^R (Def. 3.34), the order (Def. 3.35 cases 1–8) | Executable, `partial`, tested; nothing proved |
| `Z2Consistency/OT1Core.lean` | Toward Lemma 3.37 on fragment F₀ (collapse-free, f = ∅): **total** definitions of `<`, K-set tests and membership, with termination proved; `lt_irrefl` proved | Proved (see `Sem/Final.lean`) |
| `Z2Consistency/CoreDiffTest.lean` | Differential test of `OT1Core` against `OT1` (`lake exe corediff [n] [seed]`) | 0 disagreements |
| `Z2Consistency/F2/` | Collapse-free OT(𝕀₁) with nested collapses and multi-point functions: total order and membership, Lemma 3.37 from `LC` | Proved under `LC`, no `sorry`; agreement with `OT1` tested |
| `Z2Consistency/F3/` | OT(𝕀₁) as in `F2/` plus **one level of Mostowski collapse** β[ρ/S] with the repaired Def. 3.34: total order and membership, Lemma 3.37 from `LC` | Proved under `LC`, no `sorry`; agreement with `OT1` tested |
| `Z2Consistency/F4/` | **OT(𝕀_N) for every N, with iterated Mostowski collapse**: total order and membership, Lemma 3.37 from `LC` | Proved under `LC`, no `sorry`; agreement with `OT1` (N = 1, one collapse) tested; no reference for N ≥ 2 |
| `Z2Consistency/OT1Test.lean` | Random-pool tests of irreflexivity, trichotomy and transitivity, plus facts from the paper. Run `lake exe ot1test [poolSize] [seed]` | 0 violations with the Def. 3.34 repair |

## Main finding so far

As written, **Def. 3.34 leaves out a case**: collapsed terms such as
ψ_{𝕀_N[ρ]}(c) (which the paper itself uses on p. 20) are ≺^R nothing.
Def. 3.35 then cannot compare them with terms in other L(S), and the order
is **not total** (15,941 incomparable pairs in a 300-term pool). A one-clause
extension of Def. 3.34 removes every violation in all test pools. Lemma 3.37,
which asserts that the order is a computable linear order, is stated in the
paper without proof. Details, the reconstruction choices, and how to
reproduce the result are in `NOTES.md`.

**Second finding (Finding 4 in `NOTES.md`):** the membership test for
ψ_Ω(a) and ψ_𝕀(a) (Def. 3.31.3–4) compares subterms with the term being
admitted, using order clauses that presuppose it is already a normal form.
Read literally, it admits non-normal forms such as ψ_Ω(ψ_Ω(Ω)), which the
order then misplaces relative to their intended values. `OT1Core.lean` uses a
non-circular repair.

**Third finding (Finding 5 in `NOTES.md`):** the order `<_lx` on finite functions
(Def. 3.25) has a 3-cycle on irreducible functions reachable in the system
(`Z2Consistency/LxCycle.lean`, kernel-checked). So Lemma 6.3, which the
well-foundedness proof (Cor. 7.39) uses, is false as stated, and the order of
Lemma 3.37 is not linear as written, already for N = 1. This is a gap in the written proof; it does not show that the
theorem |Z₂| = ψ_Ω(𝕀_ω) is false.

**Repair of the third finding (`Z2Consistency/Fix/`):** comparing finite functions by the
ordinal o(f) of Def. 6.1 (digits kept), with a stricter irreducibility, is proved to be a
linear well-order, each step of Def. 3.31.6 is proved to go down in it (Lemma 6.2), and the
functions built in §5 are proved to keep the stricter irreducibility: for arbitrary supports and
values up to Γ(Λ) (`Fix/General.lean`). Lemma 3.37 with this order is proved for
OT(𝕀_N), all N, under `LC` (below), and each step of Def. 3.31.6 is proved to go down also on the terms
(`F4/Step.lean`). Not yet done: Props. 3.26/3.27, and the rest of the paper with the new order.

**Fourth finding (Finding 6):** Def. 3.31.2 admits only terms below ε(𝕀_N), but §5 uses finite
functions with larger values. This looks like an oversight in the definition.

**Two problems with Def. 3.33 (Findings 7 and 8), checked against the PDF:** no clause gives a value to
0^{†2}[ρ/0^{†1}], although Def. 3.31.9 admits it (N ≥ 2; affects Lemma 3.42). And for ρ ≺ T with T itself a
collapsed stable (T ∈ SSt^M \ SSt), 𝕀[τ] ≥ ρ is left fixed, against the first sentence of Def. 3.33, and the order
is reversed; Lemma 3.42 is not contradicted, as it is stated for SSt only. `F4/` uses a natural repair of both.

**What is left for Con(Z₂)** (`Z2_consistent_of_analysis`, in `Z2Consistency/Assembly.lean`): with OT(𝕀_N) plugged into the skeleton, and its
well-foundedness taken from `OTN_wf` under `LC`, the only input still assumed is the analysis of each fragment (§§2, 4, 5: embedding and
cut-elimination), including that every Z₂-proof lies in a fragment.

**Error check of §§4–5 (by reading, not formalised).** The proofs of Lemmas 5.2, 5.3 and 5.12 have gaps (Findings 11–14 in `NOTES.md`). Two have no
known repair: Lemma 5.2 needs a new stable ordinal to carry the same cap as the inference (Finding 11), and Lemma 5.12 gives the premises of (dom)
only for lowered caps (Finding 12). Two repairs were tried and fail (cap floors; own caps for reflections). A reflection must use the cap of its context formulas, and the gaps come from that. The lemmas are not shown to be false. Lemma 5.24, and so the paper's Theorem 1.1, rests on them.

**Well-foundedness by distinguished sets (§7) is proved for the collapse-free part of OT(𝕀₁)**
(`Z2Consistency.Dist.OT1_collapse_free_wf`, in `Z2Consistency/Dist/Final.lean`), under `LC`, which is used for facts about the order. It follows
Arai's method with repairs, and does without the ranks of §6. Two steps of the paper are false as written: Prop. 7.2.2 (Finding 9:
α = 𝕀[ρ], P = {ρ}) and equation (78), and with it Lemma 7.16 (Finding 10). Lemma 7.29 is proved for all N, with collapse. Open: the main
lemma with Mostowski collapse, and for N ≥ 2, where one instance of (78) still lacks a proof.

**Lemma 3.37, repaired, is proved for all N under a large-cardinal hypothesis**
(`Z2Consistency.F4.Sem.lemma337`, in `Z2Consistency/F4/Inj.lean`): for every N, the valid terms of OT(𝕀_N) are
strictly linearly ordered, with `<`, `=` and membership computed by terminating functions. "Repaired" matters: as
written the lemma is false (Findings 3 and 5). `LC` says that for every i, cardinals with i-fold iterated diagonal
stationary reflection are unbounded below 𝕀; it should follow from totally indescribable cardinals being unbounded
(not formalised). The steps below were proved first and are kept.

**Lemma 3.37 is formally verified for the core fragment F₀**
(N = 1, empty finite functions, no Mostowski collapse), with the Finding 4
repair: `Z2Consistency.Sem.lemma337_F0` (in `Z2Consistency/Sem/Final.lean`)
states that the order on valid F₀ terms is a decidable strict linear order
(irreflexive, asymmetric, transitive, total), and that the interpretation
of terms as ordinals (Def. 3.8, built in Mathlib with Ω = ℵ₁ and 𝕀 the
inaccessible `Cardinal.univ`) is an order embedding. No `sorry`; only Lean's
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Extended to F₀⁺** (`Z2Consistency.F1.Sem.lemma337_F0plus`, in `Z2Consistency/F1/Sem/Final.lean`):
the same statement with the one-point finite functions of Def. 3.31.5 added.

**Extended to collapse-free OT(𝕀₁), under a large-cardinal hypothesis** (`Z2Consistency.F2.Sem.lemma337_F2`,
in `Z2Consistency/F2/Inj.lean`): nested collapses ψ^g_π (Def. 3.31.6) and finite functions with any
finite support, compared by the repaired order o(f). The theorem has the form `LC → …`, where `LC` says that
cardinals with diagonal stationary reflection (a consequence of weak compactness) are unbounded below 𝕀.
`LC` is a visible hypothesis, not an axiom. That the definition agrees with the reference `OT1.lean` is tested
(`lake exe f2diff`, 0 order differences), not proved.

**Extended to one level of Mostowski collapse, under the same `LC`** (`Z2Consistency.F3.Sem.lemma337_F3`,
in `Z2Consistency/F3/Inj.lean`): the terms above together with β[ρ/S] (Defs. 3.31.8–9, 3.33), where
ρ ≺ S < β and ρ, β are themselves uncollapsed. The order uses the repaired Def. 3.34 (first finding), so
the repair is now proved to work for these terms, not only tested. That the definition agrees with `OT1.lean`
is tested (`lake exe f3diff`, 0 order differences), not proved. Iterated collapses (S ∈ SSt^M) and N > 1
are in `F4/`.

Scope: the proofs use Lean's strong metatheory (including an inaccessible), plus `LC` from `F2/` on. They check
the notation system's order. It is **not** a consistency proof of Z₂, and it says nothing about
the cut-elimination part of the paper. Arai's well-foundedness proof is checked only for the fragment named above. That the Lean terms are the paper's terms rests on
reading the definitions, on the repairs listed above, and for N = 1 with one collapse on tests.

**What is *not* verified yet:** all of Arai's actual mathematics. The embedding
of Z₂-fragment proofs, cut elimination, and the well-foundedness of OT(𝕀_N) (by weak means) enter `Skeleton.lean` as hypotheses (fields
of `GentzenAnalysis` and `Z2Shape`). See `NOTES.md` for the roadmap.

Related work: H. Towsner, *Proofs That Modify Proofs* (arXiv:2403.17922),
an independent, so far qualitative, ordinal analysis of Z₂.
