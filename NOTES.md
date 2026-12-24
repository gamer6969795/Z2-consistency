# Formalization notes: OT(𝕀_N) (arXiv:2311.12459v4, §3)

## Summary

| | |
|---|---|
| Executable OT(𝕀_1) (core + one level of Mostowski collapse) | `Z2Consistency/OT1.lean` |
| Randomised order tests | `Z2Consistency/OT1Test.lean`, run `lake exe ot1test [poolSize] [seed]` |
| Total implementation vs `OT1` (nested collapses, multi-point functions) | `lake exe f2diff [poolSize]`: 0 order differences |
| Total implementation vs `OT1` with one level of collapse | `lake exe f3diff [poolSize]`: 0 order differences |
| Total implementation, all N, iterated collapse: vs `OT1` where it applies, linearity for N ≤ 3 | `lake exe f4diff [poolSize]`: 0 failures |
| Core (no collapse): 6 pools × 1,500 terms | **0 violations** |
| With collapse, Def. 3.34 as written: pool of 300, seed 1 | **15,941 violations** (all involve collapsed terms) |
| With collapse, candidate repair of Def. 3.34: seeds 1–5 | **0 violations** (see table below) |
| Lemma 3.37, fragments F₀, F₀⁺ | **Proved** (`Sem/`, `F1/`) |
| Lemma 3.37, collapse-free OT(𝕀_1) with nested collapses, repaired order | **Proved from the hypothesis `LC`** (`F2/`) |
| Lemma 3.37, OT(𝕀_1) with one level of Mostowski collapse, repaired order | **Proved from the hypothesis `LC`** (`F3/`) |
| **Lemma 3.37, OT(𝕀_N) for all N, iterated collapse, repaired definitions** | **Proved from the hypothesis `LC`** (`F4/`) |

## Finding 1: Lemma 3.37 is stated without proof

Lemma 3.37 (p. 22) says "(OT(𝕀_N), <) is a computable linear order", with < and
= decidable and membership decidable. The paper gives no proof; the next
statement is Prop. 3.38. The lemma is used in §7 to code terms as natural numbers.

## Finding 2: the order is not given as one self-contained definition

Before Def. 3.34 (p. 20), the order on general terms is said to be defined
"according to Lemmas 3.16 and 3.19, Propositions 3.17, 3.20, and 3.27, and
Corollary 3.23". Those results are proved semantically, in ZFC + shrewd
cardinals (§3.2). Def. 3.35 gives cases 1–8 for strongly critical terms only.
`OT1.lean` reconstructs a single algorithm (see "Reconstruction choices").

## Finding 3: as written, Def. 3.34 leaves out a case, and < is not total

**Claim in the paper (p. 21, after Def. 3.34):** "For each strongly critical
number Ω < α < 𝕀_N, there exists a (unique) S ∈ SSt such that α ≺^R S iff
α ∉ St."

**Counterexample to the definition as written.** Let ρ = ψ_{0†}(ω^ω) and let
τ = ψ_𝕀(0)[ρ/0†] = ψ_{𝕀[ρ]}(0) (Def. 3.33.3). The paper itself lists
τ = ψ_{𝕀_N[ρ]}(c) in the chain displayed on p. 20. τ and τ† are strongly
critical and not in St, so by the claim they should be ≺^R 0†. But Def. 3.34.1
only puts π, S^{†⃗i}[π/S], 𝕀_N[π] and π^{†⃗i} ≺^R κ for π ≺ κ ⪯ S ∈ SSt^M,
and τ ≺ 𝕀_N[ρ], where 𝕀_N[ρ] ∉ SSt^M. So τ is ≺^R nothing.

**Consequence.** Take x = ψ^{ω↦𝕀}_{ψ_𝕀(1)†}(ψ_Ω(ω)), an ordinary term above 0†.
Semantically τ† < 0† < x. But none of the cases 1–8 of Def. 3.35 yields
τ† < x or x < τ†: cases 2–4 need τ ∈ St, case 5 needs ψ-terms, case 6 needs
one side in St, case 7 needs τ† ≺^R 0† (missing), and case 8 needs the same S
on both sides. The tests find thousands of such pairs (all "neither", no
"both").

**Candidate repair (tested, not proved).** Extend Def. 3.34.1 so that
a term whose ≺-chain ends at 𝕀_N[π] is ≺^R 𝕀_N[π] (and hence, by 3.34.2,
≺^R everything that 𝕀_N[π] is ≺^R). In `OT1.lean` this is the switch
`repair34` (currently `true`).

| Pool | Collapsed SC terms | Def. 3.34 as written | With repair |
|---|---|---|---|
| 300 terms, seed 1 | ~100 | 15,941 violations | 0 |
| 250 terms, seed 2 | 94 | (not run) | 0 |
| 250 terms, seed 3 | 101 | (not run) | 0 |
| 250 terms, seeds 4, 5 | ~100 each | (not run) | 0 |

To reproduce the failure, set `def repair34 : Bool := false` in `OT1.lean`,
then run `lake build ot1test && lake exe ot1test 300 1`.

This is evidence, not a proof. It suggests an omission in Def. 3.34 that
Lemma 3.37 needs, with a small fix. It should be checked with the author.

## Finding 4: the membership test for ψ_Ω(a), ψ_𝕀(a) is circular and admits non-normal forms

Def. 3.31.3–4 admit α = ψ_Ω(a) (resp. ψ_𝕀(a)) when K_α(a) < a, where
K_α = K_X with X = {β ∈ OT : β < α}.  α is the term being admitted, so "β < α"
has to be decided before α is known to be in OT, and the clauses that decide it
(Def. 3.35 / Prop. 3.27, case 5(c)/(d)) are only justified when α is already a
normal form.  Read literally (and implemented that way in `OT1.lean` and
originally in `OT1Core.lean`), this admits terms such as

    ψ_Ω(ψ_Ω(Ω)),  ψ_Ω(ψ_Ω(𝕀)),  ψ_𝕀(ψ_𝕀(𝕀)),  ψ_Ω(ψ_{0†}(ψ_Ω(𝕀))), …

For B = ψ_Ω(Ω), 5(c) gives B < ψ_Ω(B), so B is filtered out of K_α(B) and
ψ_Ω(B) is admitted.  Semantically, C_B(B) ∩ Ω ⊆ B, so ψ_Ω(B) ≤ B: the term
is not a normal form and the order misplaces it.  In random pools of 300 F₀
terms, 5–18% of the accepted terms are of this kind (seeds 1–5).

Repair (used in `OT1Core.isOT`): decide the filter without presupposing α.
* ψ_Ω(a): K-set without filter (`Klt zero a a`; Buchholz' condition).  On
  genuine normal forms this is equivalent: a ψ_Ω-subterm ψ_Ω(c) of a lies
  below ψ_Ω(a) only if c < a, and everything else is above Ω.
* ψ_𝕀(a): `KI a a`, where "β < ψ_𝕀(a)" is decided by `belowI`: ψ_Ω-terms are
  below; ψ_𝕀(c) is below iff c < a and K(c) < a (clause 5(b), sound for any α);
  a †-term or ψ_S(c) is below iff its St-base is.
Neither change touches the order itself.  The syntactic Lemma 3.37 development
is unaffected (it only uses `isOT a` from these clauses), and `corediff` still
agrees on the order for all pairs.  The membership differences it now reports
are exactly the terms the repair rejects.

## Lemma 3.37 for F₀⁺: one-point finite functions (`Z2Consistency/F1/`)

F₀⁺ = F₀ plus the terms ψ^f_S(a) of Def. 3.31.5, S ∈ SSt, f = ∅ or f = {d ↦ ξ}, d < 𝕀,
0 < ξ < 𝕀².  Not included: nested collapses ψ^g_π with π ∈ Ψ (3.31.6), Mostowski collapse.

**Proved** (`F1/Sem/Final.lean`, standard axioms only): `lemma337_F0plus` — the order on valid
F₀⁺ terms is a decidable strict linear order and ⟦·⟧ is an order embedding into the ordinals;
`F0plus_wf` — it is well-founded (via the ordinal values, so in Lean's strong metatheory; this
is not Arai's well-foundedness proof).

* Hull index.  Hulls are indexed by B·a + ι(f), B = 𝕀³, ι({d ↦ ξ}) = 𝕀²(d+1) + ξ, i.e. by
  (a, f) lexicographically, so that ψ^f_S(a) and ψ^g_S(a) are comparable (Prop. 3.27.5–6).
  This replaces Arai's Mahlo classes, which are not needed as long as collapses are not nested.
  So ⟦·⟧ is NOT Arai's intended interpretation; it is one that validates his order.
* Proof.  For valid x, y one proves `Good x y`: (lt x y ⟺ ⟦x⟧ < ⟦y⟧) and (⟦x⟧ = ⟦y⟧ ⇒ x = y), by
  induction on size.  Totality comes from the ordinals, so no syntactic totality proof is used.
* Condition (11) and the digit condition of Def. 3.4.1 are not imposed, which only enlarges the
  set.  `lake exe f1diff 150 memb`: all 420 extra terms in 4 pools fail (11); none of 3775 ψ^f_S
  candidates accepted by `OT1.isOT` is missed.  Order differences to `OT1.lt`: 0 (3 pools of 200).
* ψ_Ω, ψ_𝕀 use the repaired membership test of Finding 4.

## Lemma 3.37 for collapse-free OT(𝕀_1) (`Z2Consistency/F2/`)

Terms ψ^f_π(a) with π ∈ {Ω, 𝕀} ∪ SSt ∪ Ψ (so nested collapses, Def. 3.31.6), f any finite
function.  Not included: Mostowski collapse (3.31.8–9), N > 1.

**Proved** (`F2/Inj.lean`, axioms `propext`, `Classical.choice`, `Quot.sound`):
`lemma337_F2 : LC → …`: the order `ltF` on valid terms is a decidable strict linear order and
embeds into the ordinals; `F2_wf`: it is well-founded (via the ordinals; not Arai's proof).
Termination of the order is proved without any hypothesis.

**The hypothesis `LC`** (`F2/Sem/Basic.lean`).  A regular uncountable c has *diagonal stationary
reflection* (`DSR c`) if for every family (A_i)_{i<c} of stationary subsets of c, the regular
uncountable κ < c with "A_i ∩ κ stationary in κ for all i < κ" form a stationary set.
`LC`: such c are unbounded below 𝕀 = univ.
* By the usual Π¹₁-reflection argument every weakly compact cardinal has DSR (not formalised), so
  `LC` follows from "weakly compact cardinals are unbounded below 𝕀".
* `LC` is an explicit hypothesis of the theorems, not an axiom.  Lean is not expected to prove it.
* It replaces Arai's shrewd cardinals, for the order of this fragment only.  Nothing is claimed
  about cut elimination, where shrewdness is used for more.

**How it works.**
* *Codes.*  A finite function enters the order only through ν = o(f).  `F2/Fun.lean` computes
  o(f) (Def. 6.1 with digits kept) as a term in normal form by pure syntax, with no comparisons, so
  `F2/Core.lean` can define the order on coded terms ψ^ν_π(a) by recursion on size, and
  `ltF x y := lt (tr x) (tr y)`.  Irreducibility (repair of Finding 5) is "o(f) is in normal form".
  `Klt_code`, `Kge_code`: K-tests on o(f) agree with K-tests on fld(f), as Def. 3.35.5 has them.
  `code_inj` / `tr_inj`: coding is injective on valid terms.
* *Interpretation.*  x^† = the next DSR cardinal.  M_p(ν) = regular κ such that M_p(μ) ∩ κ is
  stationary in κ for all μ < ν with μ ∈ C_p(κ); this plays the role of Mh^p_0(f), ν = o(f).
  ψ^ν_π(a) = least κ < π in M_{p₀}(ν), closed for the hull of index (a, ν), with
  π, a, ν, p₀ ∈ C_a(κ).  As in F₀⁺ this is an interpretation that validates the order,
  not literally Arai's.
* *Analogues of the paper's lemmas* (`F2/Sem/Closure.lean`): `Mc_stat` (Lemma 3.18: for c with DSR,
  every M_p(ν) is stationary in c); `NF_exists` (Lemma 3.19 and Cor. 3.23: ψ^ν_π(a) < π).
* *Comparison*: same induction as F₀⁺ (`Good x y`), with `case5_iff` for Prop. 3.27.

**Differences between `isF` and Def. 3.31** (each only enlarges the set, so the order result
passes to the subset; that nothing of `OT1.isOT` is lost is TESTED, not proved):
* 3.31.6: the step from f to g is only required to satisfy o(g) < o(f).  That Arai's step
  conditions imply this is Lemma 6.2, proved for ordinal functions in `Fix/General.lean`; the
  link between that o and `code` on terms is proved for `F4` (`F4/Step.lean`), not separately here.
* (13) is tested as K_π(fld g) < p₀ instead of K_α, which avoids deciding β < α before α is
  admitted (same circularity as Finding 4); K_π(p₀) < p₀ is not needed.
* (11) and the digit condition of Def. 3.4.1 are not imposed.
* ψ_Ω, ψ_𝕀 use the repaired test of Finding 4.  This one REMOVES terms (the non-normal forms).

**Test** (`lake exe f2diff 130`, seeds 1–3; 147 nested terms, 65 of depth ≥ 3, 33 with 2–3 point
functions, finite and infinite gaps): 0 of 390 reference terms rejected, 0 differences between
`code` and `OT1.oFn`, 0 order differences on all pairs, 0 trichotomy failures.  Of 12,000 random
ψ-candidates, none was accepted by the reference only (terms containing a Finding 4 non-normal
form excluded); 1,669 were accepted by F2 only, 1,661 of them because of the step condition and
8 because of (11).

No new error in the paper was found in this part.

## Lemma 3.37 with one level of Mostowski collapse (`Z2Consistency/F3/`)

The terms of `F2/` plus β[ρ/S] (`coll ρ β`, Defs. 3.31.8–9 and 3.33): ρ ∈ Ψ uncollapsed with ρ ≺ S,
β strongly critical and uncollapsed, S < β, K_ρ(β) < p₀(ρ).  Collapsed terms may occur inside
other terms.  Not included: iterated collapse (S ∈ SSt^M: ρ or β in a world above S), N > 1.

**Proved** (`F3/Inj.lean`, axioms `propext`, `Classical.choice`, `Quot.sound`):
`lemma337_F3 : LC → …` (decidable strict linear order, embedded into the ordinals) and `F3_wf`
(well-founded via the ordinals; not Arai's proof).  `LC` is the hypothesis of `F2/`, unchanged.

**How it works.**
* *Syntax* (`F3/Core.lean`).  β[ρ/S] is written out by Def. 3.33.  Its *world* `wd` is ρ; `un` undoes
  the collapse and makes terms smaller, so the order still terminates by recursion on size.
* *Order* (repair of Def. 3.34, Finding 3).  Same world: compare the uncollapsed terms.  Different
  worlds: compare the ρ's.  World ρ against an uncollapsed γ: compare ρ with γ.
* *Meaning.*  ⟦β[ρ/S]⟧ is the image of ⟦β⟧ under the collapse of the hull M_ρ, realised as a strictly
  increasing map into (ρ, ρ⁺) that fixes ordinals below ρ, sends S to ρ, and commutes with + and φ
  (`Sem/CollMap.lean`: `Col.fn`, `Col.mono`, `Col.inj`).
* *Main steps.*  `col_cx`: on terms in M_ρ, writing out Def. 3.33 computes this map.  `psi_inv`: a
  ψ-value in a hull has its components in the hull.  `klt_hull`, `ki_hull`: the K-lemma, for δ that
  do not separate a ρ from ρ⁺ (`TD`; true of every δ at which the definitions take K-sets).
  `ltSC_iff`: the order by worlds is exact.  `tr_inj`: distinct valid terms have distinct codes.

**Choices**, in addition to those of `F2/`: membership of a collapsed term also asks that its
written-out components are valid terms (the test below did not find a reference term lost by this), and that uncollapsing
returns β.  That nothing of `OT1.isOT` is lost is TESTED, not proved.

**Test** (`lake exe f3diff 90`, seeds 1–3; 146 collapsed terms, 40 more with a collapsed subterm): 0 of
270 reference terms rejected, 0 code differences, 0 order differences on all pairs, 0 trichotomy
failures.  Of 5,230 random candidates with a collapse, none was accepted by the reference only
(Finding 4 forms excluded); 430 were accepted by F3 only, all of the form ψ^g_π with π ∈ Ψ, where
F3 asks only for o(g) < o(f) and does not impose (11).

No new error in the paper was found in this part.

Superseded by `F4/`.

## Lemma 3.37 for all N with iterated collapse (`Z2Consistency/F4/`)

**Proved** (`F4/Inj.lean`, axioms `propext`, `Classical.choice`, `Quot.sound`):
`lemma337 : LC → ∀ N, IsStrictTotalOrder (OTN N) (<)`, with decidable `<`, `=` and membership;
`lemma337_F4` (the same for all N at once, with the embedding into the ordinals); `OTN_wf`
(well-founded via the ordinals; not Arai's proof).

`OTN N`: terms 0, Ω, 𝕀, +, φ, x^{†i} (i ≤ N, side conditions of 3.31.1, 4–7), ψ^f_π(a) with any
finite f, and β[ρ/S], ρ ≺ S < β ∈ M_ρ, β possibly collapsed itself.

**The hypothesis `LC`** (`F4/Sem/Basic.lean`).  `StL 0`: regular > Ω; `StL (i+1) κ`: diagonal stationary
reflection of κ onto `StL i`.  `LC`: every `StL i` is unbounded below 𝕀.  It is stated for all i, so
for a fixed N it asks more than needed.  It should follow from "totally indescribable cardinals are
unbounded below 𝕀"; this is an argument on paper, not formalised.  `LC` of `F2/`, `F3/` is a
different, weaker statement.

**How it works**, beyond `F3/`.
* *Levels.*  x^{†i} is the least element of `StL i` above x.  ψ-values below an (i+1)-stable are of level i
  exactly, so the value determines the level (`NF_inj`).  The †-clauses 3.35.2–4 compare levels first.
* *Iterated collapse.*  β[ρ/S] is always written with ρ uncollapsed, and `un` removes one collapse; the
  recursion is that of `F3/`.  (γ[τ/T])[ρ/S] is what the paper writes with ρ, T in the world of a collapse.
* *Shapes.*  Hulls generate a collapsed value from its shape and components (`Sh`).  `Sh_val`: shape and
  components determine the value; `Sh_comp`: the converse; `shape`: syntax computes the shape.

**Differences from the paper's text.**
* Repairs: Def. 3.34 (Finding 3), 3.31.3–4 (Finding 4), order of functions by o(f) (Finding 5),
  Def. 3.33 (Findings 7, 8).
* 3.31.6 asks only o(g) < o(f), and (11) is not imposed, so more terms are admitted; a linear order
  passes to subsets.  That Arai's step conditions on f, g imply o(g) < o(f) on terms is proved: `step_code_lt`
  in `F4/Step.lean`, next section.
* Finite functions must satisfy the strengthened irreducibility (Finding 5), so functions that are irreducible
  only in the sense of Def. 3.24 are not admitted.  In this respect `isF` is narrower than the paper.
* For N ≥ 2 and for iterated collapse there is no independent implementation to compare with.

**Test** (`lake exe f4diff 90`, seeds 1–3).  Against `OT1` (N = 1, one collapse): 0 of 270 terms rejected,
0 code differences, 0 order differences; of 5,230 candidates none accepted by the reference only, 431 by F4
only, all ψ^g_π with π ∈ Ψ.  Without reference, N ≤ 3: 3 pools of 360 terms (934 with †2 or †3, 19 iterated
collapses, 6 terms as in Finding 7): order linear on each pool.

### The step of 3.31.6 on terms (`F4/StepArith.lean`, `F4/Step.lean`)

`step_code_lt` (under `LC`): if g, f are finite functions on terms with valid codes, and g arises from f = m(π) by
the step conditions of Def. 3.31.6 (d < c ∈ supp f, nothing in between, g_d ≤ f_d,
g(d) < f(d) + θ̃_{c-d}(f(c))·ω, g <^c f(c)), then `lt (code g) (code f)`, which is what `isF` tests.
* `nf x` is the base-𝕀 normal form (Def. 3.1) of the ordinal denoted by a value x; `vr` proves it exists.
* `ev_code`: the term `code f` denotes o(f) of Def. 6.1.2, computed from these normal forms with Veblen functions.
* `stepP_lt`: Lemma 6.2 for functions on ordinals with the step condition written as in the paper.
* The condition is stated on the denoted ordinals (`StepP`), not as a decidable test on terms, and irreducibility
  of g is not needed for this direction.  It is still a separate condition in `isF` (strengthened, Finding 5).

## Finding 7: Def. 3.33 has no clause for T^{†j}[ρ/S] with T < S < T^{†j} (N ≥ 2)

Checked against the PDF (v4, pp. 17–20).

Let S = 0^{†1} ∈ SSt_1 and ρ = ψ_S(0).  Then S < 0^{†2} and K(0^{†2}) = ∅ (3.31.1), so 0^{†2} ∈ M_ρ, and 3.31.9
puts 0^{†2}[ρ/S] into OT(𝕀_2).  Clause 1 needs α < S; clause 2 covers S^{†i⃗} for i⃗ ≤ i+1 = 1 only; clause 7
needs a base τ with S < τ ∈ LSt^M; the others do not apply, and the list of functions that [ρ/S] commutes with
omits †.  Commuting with † would give 0^{†2} again, which is > S, against Def. 3.28 ff. (α[ρ/S] < S).
S ∈ SSt here, so Lemma 3.42 is affected: it speaks of all α ∈ M_ρ.
Repair: a new constant with components ρ and T (`dc j ρ T`).  Nothing else in Lemma 3.37 changes.

## Finding 8: for S ∈ SSt^M \ SSt, Def. 3.33 is not order preserving, and again incomplete

Checked against the PDF.  This is weaker than first recorded: **it does not contradict Lemma 3.42**, which is
stated for S ∈ SSt only.  It contradicts the opening sentence of Def. 3.33, which is about S ∈ SSt^M.

Let τ = ψ_{0^†}(1), T = 0^{††}[τ/0^†] ∈ SSt^M, ρ = ψ_{0^{††}}(0)[τ/0^†] = ψ_T(0) ≺ T.  By clause 4, M_ρ = C_0(ρ), and
𝕀, 𝕀[τ], 0^† ∈ M_ρ (empty K-sets, as τ < ρ), all three above T.
* Clause 2: 𝕀[ρ/T] = 𝕀[ρ].  Clauses 5 and 1: 𝕀[τ][ρ/T] = 𝕀[τ[ρ/T]] = 𝕀[τ], as τ < T.  So 𝕀[τ] > ρ is fixed,
  although "α[ρ/S] = α iff α < ρ"; and 𝕀[ρ] < 𝕀[τ] < 𝕀, so the order is reversed.
* 0^†[ρ/T] has no clause, since 0 < T < 0^†: the gap of Finding 7, already for N = 1.
Repair: for such ρ, T only collapse β in the same world, i.e. β = γ[τ/S]; then β[ρ/T] = (γ[ρ₀/T₀])[τ/S].
Not checked: whether §§4–7 use α[ρ/T] with T ∈ SSt^M \ SSt for other α.

Both examples are checked in `F4/Examples.lean`.

## Well-foundedness by distinguished sets (§7), `Dist/`

**Proved: the collapse-free terms of OT(𝕀₁) are well-founded** (`OT1_collapse_free_wf`, `Dist/Final.lean`), by Arai's method with repairs.
Terms 0, Ω, 𝕀, +, φ, x^†, ψ^f_π(a), all finite functions f; no α[ρ/S]; N = 1.  Under `LC`.
`OTN_wf` (F4) already gives well-foundedness of everything through the ordinal values.  The point here is the *method*: this proof does not
appeal to the ordinals being well-ordered.  It does use `LC` and the ordinal values for facts about the order (Def. 3.35 is a linear order,
ψ-terms are closed under their hulls, …).  That separation is by inspection, it is not checked by Lean.  Nothing is claimed about proof strength:
Lean is far stronger than Σ¹_{N+2}-DC + BI, and 𝒲_{N+1} is used as a set, so Lemma 7.23 is not needed.

* `Basic.lean`: §7.1 and Lemma 7.16 over any linear order (structure `DF`).  α^{†i} and α^{-i} are cuts, so no minima are presupposed.
  Lemma 7.16 has the extra hypotheses `H77'` (Finding 9) and `H78` (Finding 10).
* `Terms.lean`: the terms satisfy `DF` for every N, with or without collapse (`TF N col`); Props. 7.2 (repaired), 7.12, 7.21, 7.22,
  Lemma 7.20 (for uncollapsed S).
* `PsiI.lean`: Lemma 7.13; the floor lemma (the largest (i+1)-stable term ≤ x ∈ P is in P); **Lemma 7.29**, for every N, with or without collapse.
* `Key.lean`, `Main.lean`: `key2` replaces Lemma 7.26: if η ∈ 𝒢^𝒲 is uncollapsed and every γ ∈ 𝒢^𝒲 ∩ η above 𝒲 ∩ η is in 𝒲, then η ∈ 𝒲.
  `St` replaces 7.30–7.39: ψ_p^f(a) ∈ 𝒲 for p, a, o(f) ∈ C^𝕀(𝒲), by induction on (a, o(f)).
  **The props p_S, the ranks g(α), and the sets R(η) of §6 are not needed for this fragment.**  Instead: elements of 𝒢^𝒲 \ 𝒲 that matter
  below η are ≺ η, and their codes o(f) decrease along C^𝕀(𝒲), which is well-ordered.

**Not done.**
* N ≥ 2: `wf_of_Stb` proves the collapse-free part of OT(𝕀_N) well-founded from one statement, `Stb N`: (i+1)-stable s ∈ 𝒢^𝒲, i + 1 < N,
  are in 𝒲.  It comes from (78), for which the paper gives no valid argument (Finding 10).  For N = 1 it is vacuous.  I expect it to need the monotonicity of p_S (Prop. 6.6), whose proof uses (11), which
  `isF` does not impose; with p_S(ψ^f_S(a)) := max{a, p_S(a), p_S(f)} instead, (11) should not be needed (idea only).
* Collapsed terms: hypothesis `NC` of `key2`, and the components 𝕀[ρ], S^{†i}[ρ/S] in `St`; needs K-conditions to be preserved by [ρ/S]
  (Lemma 3.42.3 for the repaired definitions).

## Finding 9: Prop. 7.2.2 is false as stated

α ≤ β < α^{†0} ⇒ C^β(P) = C^α(P).  Let ρ = ψ_{0^†}(0), P = {ρ}, α = 𝕀[ρ], β = α + 1.  Then ρ ∈ P ∩ α and α ∈ N(ρ), so
α ∈ C^α(P) by 7.1.6; but α ∉ P and β > α, so no clause puts α into C^β(P).  The hypothesis of 7.2 holds (P has no
element ≥ α), and α^{†0} > β.  Checked on terms in `Dist/Examples.lean`.
* Repair: assume "α ∈ C^α(P) ⇒ α ∈ P" if α is one of 𝕀[ρ], T^{†i}, T^{†i}[ρ/S] (`DF.cut2`).  Test, 2 pools of 160 terms,
  876 pairs α ≤ β in one cell, 3 sets P each: Prop. 7.2.2 failed 1238 times, always for such α ∈ C^α(P) \ P; 7.2.1 never failed.
  (The cells were computed from the regular terms occurring in the pool.)
* Consequence: Claims 7.17 and 7.18 (Case 1, i = 0) use 7.2.2 for α ∈ 𝒢^Y, α possibly not in Y.  7.17 can be proved anyway, since
  α ∈ P₀.  Case 1 needs in addition that regular β < α with β^{†0} = α^{†0}, β ∈ C^β(Y), are in Y (`H77'`).  This is not
  vacuous: 𝕀[ψ_S(0)] < ψ_S^{0 ↦ 1}(0), with no regular term in between as far as I can see (by hand).  For uncollapsed α and
  β = T^{†i} it is proved in `key2`; for collapsed β it is part of `NC`, open.

## Finding 10: (78) and Lemma 7.16 are false as stated

(78) says 𝒲_{i+1}^β(Y) ∩ β^{†(i+1)} = Y ∩ β^{†(i+1)} for i < N, with no condition on β.  For Y = ∅, β = 0 it contradicts
Prop. 7.21, where 0 ∈ 𝒲_N^0(∅).  Lemma 7.8.2 gives it only when Y has a point near β.  It is used without such a point in Claim 7.18,
Case 2, and in Claim 7.19, Case 3 (Y < β^{-N}).

Lemma 7.16 itself fails (N = 1): let S = 0^†, κ = ψ_𝕀(0), Y an N-distinguished set with 0, Ω ∈ Y and Y < S (take
𝒲_1^0(∅) ∩ S, enlarged by Ω as in 7.21).
* κ ∈ 𝒢^Y: κ ∈ C^κ(Y) by 7.1.4, and C^κ(Y) ∩ κ ⊂ Y, as S ∉ C^κ(Y).  (77) holds for κ vacuously, as κ^{-1} = κ.
* S ∈ 𝒲_1^S(Y) by the proof of Lemma 7.20.  If P₁ = 𝒲_1^κ(Y) ∩ κ^† were distinguished and κ ∈ P₁, then S ∈ P₁ ∩ κ = Y, but S ∉ Y.
The last step is `needs_h78` in `Dist/Basic.lean` (from the hypotheses there); that κ, S, Y satisfy them is an argument on paper, with
C^κ(Y) ∩ κ < S tested on 2 pools (30 and 38 such terms).  It relies on Lemma 7.20, and on reading 7.1.6 so that T^{†k} ∈ C^α(X) for T ∈ C^α(X),
T^{†k} ≥ α: Lemma 7.20 cites 7.1.6 for this, but N(ρ) in Def. 6.4 contains T^{†k} only for T ∈ Ψ below some S ∈ SSt^M \ SSt.
* Repair: assume (78) for the β that occur: 1 ≤ i ≤ N, β < α^{-i}, and β ≥ α^{-(i+1)} if i < N (`H78`).
* Effect: for i = N the needed instances of (78) are proved (`e78`), so Props. 7.21, 7.22, Lemmas 7.20 and 7.29 hold; for i < N they are open in
  the setting of Lemma 7.26.  The paper cites Lemma 7.8.2 for them, which does not give them.

## Error check of §§4–5 (before formalising)

Read: §4.1, §4.3, §4.4 and §5, on the text layer; the passages cited below also on the PDF pages.  Findings 11–14 are gaps in proofs, found by reading.
**None of the lemmas concerned is shown to be false.**  `Calc/Examples.lean` checks only that the ordinals and functions in the examples
are terms of OT(𝕀₁) with the stated order; the statements about derivations are arguments on paper.

| Lemma | Result |
|---|---|
| 5.7 Recapping | steps down h^b(g; φ_d(a)) and Prop. 3.62: no error found (a > 1 holds, as φ_d(a) ≥ ω for d ≥ 1); uses 5.2, 5.3 |
| 5.2 Weakening by T | gap, Finding 11 (no repair known) |
| 5.12 lowering d_i | gaps, Finding 12 (no repair known) and 14 (small) |
| 5.1, 5.3, 5.7, 5.12, 5.24 | "very good" extensions of Q^σ, Finding 13 (repair proposed) |
| 5.18 | no new error found; rests on Lemma 3.42 (Findings 3, 7, 8) |
| 5.24 | Case 1.1.1 has the gap of Finding 12; rests on 5.2 and 5.12 |

Misprints: Def. 4.25 has the inequality reversed (g ≤ m(ρ) must be ∀i (g(i) ≤ m(ρ)(i)), as in Def. 3.4.1) and base 𝕀₁ for 𝕀_N; in Lemma 4.35,
(ρ̄[g/k])(S) = (ρ, k) should be (ρ, g).

## Finding 11: Lemma 5.2, Case 3, does not cover new stable ordinals with a different cap

Lemma 5.2.1 adds T to dom(Q) with **any** cap (ρ_T, g_T) (a good extension, Def. 4.28.1, puts no condition on g_T besides fld(g_T) ⊂ M).  If the last
inference is (i−rfl_U(g,x,f,∆)) with U < T ≤ rk(∆), T ∈ SSt_k, k ≥ i, then (r1) forbids the inference at U over P = Q[T], and the proof moves it
to T.  At T the rule needs ρ̄_P(T) = (ρ_T, g), and its premises are given only for that cap.  For g_T ≠ g nothing is proved.
If g ≤ g_T, Lemma 4.35 helps.  Otherwise it does not:
* U = S = 0^†, T = S^†, L = ψ_𝕀(0) (as Λ₀), g = {L ↦ 𝕀·3}, x = L, f = {L ↦ 𝕀}, rk(∆) = T, g_T = {T+1 ↦ 𝕀}.  g ≰ g_T, and o(g_T) < o(f), so f is not a
  step down from g_T at any x' either.
* Such P occur: Reduction 5.4, Case 1.1, applies 5.2.1 for every good extension P in a (dom), and Q^σ in (r4) changes caps.

## Finding 12: Lemma 5.12, Case 2, does not give the premises of (dom)

The conclusion (57) is about Q^{(κ/ρ)}, where the largest i-stable S ∈ dom(Q) has a cap lowered to s ≤ b.  If (dom) adds a new largest i-stable U,
the induction hypothesis for P = Q[U] gives a derivation over P^{(κ/ρ_U)}, whose cap at U has s ≤ b.  "MIH followed by a (dom) yields (57)" needs
derivations over **every** good extension P, also those with s(ρ̄_P(U)) > b.
* It needs a new successor stable U above S₀ and below b, so T ∉ SSt_i (for N = 1: T a limit stable, the case of Lemma 5.15).
  Example: T = L = ψ_𝕀(0) ∈ dom(Q), b = L, S₀ = 0^†, U = S₀^†, cap g₀ = {M ↦ 𝕀·3} with M = ψ_𝕀(1) as Λ₀, s(g₀) = M > b.  g₀ is the cap that
  Capping 5.1 puts on every stable ordinal.  (An earlier version of this example had T ∈ SSt; then U < T = S₀ and there is no gap.)
* Case 3.1 has the same problem for V > S (`U ≠ S`, U ∈ SSt_{j₀}, j₀ < i, cap k with s(k) > b), and so has Lemma 5.24, Case 1.1.1, when C(m) holds.
* Restricting (dom) to caps with s ≤ d_i would repair Case 2, but it makes Finding 11 worse: there T needs the large cap g of U.  I have no
  definition of (dom) and (rfl) for which both 5.2 and 5.12 go through.

## Finding 13: Q^σ need not have a very good extension

(dom), (⋁), (⋀), (cut), (rfl) require that one of the good extensions is very good (Def. 4.28.2): ρ_S ∈ H_{γ_S+S}[Θ_{γ,S}(Q↾S)].  In (r4) and Lemma 5.3 the
family Q^σ contains an arbitrary σ from the resolvent class at T, and Def. 4.26.1(b) then asks σ ∈ M_{ρ_S} for new S < T, so E_S(σ) ⊂ ρ_S.
* Example: S = 0^†, T = S^†, c = 𝕀·2 (as γ₀), α = ψ_S(c), σ = ψ_{ρ'}^f(𝕀+α).  σ is in the class (γ_T = 𝕀), α ∈ E_S(σ), but every element of
  H_{γ_S+S}[Θ_{γ,S}(Q↾S)] below S is < ψ_S(c) = α when γ_S+S < c and Θ_{γ,S}(Q↾S) ⊂ C_c(ψ_S(c)).  So no extension of Q^σ by S is very good.
* This affects Lemma 5.3 and Capping 5.1, Case 2, where Tautology 4.36 is applied to P^σ.
* Proposed repair (not checked through 5.24): add (Q(U))₀ for S < U ∈ dom(Q) to Θ_{γ,S}, and keep these ordinals in Θ_m in Lemma 5.24.

## Finding 14: Lemma 5.12, Case 3.2, chooses σ too small

"Given κ ∈ H_ρ(f₁,Q,Θ), pick σ ∈ H_ρ(f,Q,Θ) by Lemma 5.8.2.  Then κ ∈ H_σ(f₁,P^σ,Θ)" needs κ < σ, which 5.8.2 does not give.
* Example (b = S+1, S = 0^†): σ₂ < κ₂ in `Calc/Examples.lean`, with ρ₂ = ψ_S^{S+2 ↦ 𝕀·3}(𝕀+1), σ₂ = ψ_{ρ₂}^{S+2 ↦ 𝕀}(𝕀+2), κ₂ = ψ_{ρ₂}^{f₁}(𝕀+3).
* Repair: choose σ with κ among the ordinals X in the proof of 5.8.1, e.g. σ₃ = ψ_{ρ₂}^f(𝕀+κ₂+1) > κ₂.
* The case also treats only V = S.  For V > S in SSt_i the main induction hypothesis covers it.  For V ∈ SSt_j, j > i (N ≥ 3), the premise for f₁
  at V is missing.

## Candidate repair of Findings 11 and 12: cap floors (fails, see the next section)

Both gaps come from one choice: a (dom) quantifies over **all** caps of a new stable ordinal, while the rules use the caps they need.
Proposal: the derivability relation carries, for each level j, a **floor** (F_j, x*_j, f*_j): a special function F_j, a point
x*_j ∈ supp(F_j) with x*_j ≥ d_j, and a step-down f*_j of F_j at x*_j.
1. (dom), and the extensions in (⋁), (⋀), (cut), (rfl), range only over caps (ρ_U, g_U) with g_U ≥ F_j pointwise, for U ∈ SSt_j.
2. In (i-rfl_S(g,x,f,∆)) the premises at a new V ∈ SSt_j, S < V ≤ rk(∆), are required for every such cap, with resolvent class H_{ρ_V}(f*_j).
   This is allowed: by Prop. 3.6 (the argument of Lemma 4.35), f*_j is a step-down at x*_j of every g ≥ F_j, and rk(∆) < d_i ≤ d_j ≤ x*_j.

What this gives:
* **Finding 11 closes.** In Lemma 5.2, Case 3, P = Q[T] is itself one of the extensions in the premises, so the inference becomes
  (k-rfl_T(g_T, x*_k, f*_k, ∆)) over P.  Premises at V > T come from the induction hypothesis, as in the paper.
* **Finding 12, with one more lemma.** Lemma 5.12 lowers the floor at level i to F'_i = h^b(F_i; â), â the final height.  f*_i stays a step-down
  (Prop. 3.62.1, as x*_i > b).  For a new U ∈ SSt_i with cap g_U ≥ F'_i: take the premise for the cap (ρ'_U, F_i), lower it to (ρ_U, h^b(F_i; φ(a₀)))
  (main induction if U is the largest i-stable; Recapping 5.7 otherwise), then raise it to g_U by Lemma 4.35, since h^b(F_i; φ(a₀)) ≤ F'_i ≤ g_U.
  Needed: (a) an ordinal ρ'_U > ρ_U with m(ρ'_U) ≥ F_i and ρ_U ∈ H_{ρ'_U}(…), with the same thresholds (an existence lemma like 5.8);
  (b) a weakening lemma: a derivation with floor F'' ≤ F' is one with floor F' (fewer extensions to give; needs Finding 13).
* **Recapping 5.7 must lower floors too.** In Case 1.3.2 the new inference reflects Γ at S_m with g₀ = h^{b₀}(g; φ(a₀)) ∗ f^{b₀+1}.  Its premises at new T
  need the step-down h^{b₀}(F_j; φ(a₀)) ∗ (f*_j)^{b₀+1}, which is a step-down of h^b(F_j; φ(a)) (Prop. 3.62.3) but not of F_j.  So Recapping lowers F_j for
  j ≥ i_m, and its (dom) case uses the same lower-then-raise argument.  This matches the paper, where T is recapped together with S_m.

First pass through the rest (by reading; details not written out):
* Capping 5.1: F_j = g₀, x*_j = Λ₀, f*_j = f = {Λ₀ ↦ 𝕀}.  Premises come from Tautology 4.36, which holds for every cap.
* Lemma 5.18: floors unchanged; x*_j ≥ S+1 > S = d_j.  Cases 2.1, 2.2 and 4 go through as in the paper.
* Lemma 5.24: Case 1.1.1 has the gap of Finding 12 (if C(m) holds, P^W lowers the cap of S again, so P_W(S) with s > b_m is not reached).
  The same lower-then-raise argument applies.  Θ_m already contains the caps (R_{m−1}(T_m))₀ of larger levels, which is what the repair of
  Finding 13 adds to Θ_{γ,S}.
* Existence lemma (a): as in Lemma 5.8.3, through a chain.  Under U ∈ SSt only one-point functions with value < 𝕀² are allowed (3.31.5), so a lowered
  floor h^b(g₀; â) needs π = ψ_U^{g₀}(ν₀) and ρ'_U = ψ_π^{h^b(g₀;â)}(ν): 3.31.6 holds, as h^b(g₀; â)(b) = θ̃_{Λ₀−b}(𝕀·2+â) + 𝕀 < θ̃_{Λ₀−b}(𝕀·3).
Still open: writing out Lemma 5.12 and Recapping 5.7 in full with floors, including the threshold conditions of the existence lemma; N ≥ 2, where
stable ordinals of other levels lie between S and S^† (Lemma 5.18, Case 4 assumes there are none).

### Cap floors fail at Recapping 5.7, Case 1.3.2 (checked on paper)

Writing out Lemma 5.12 with floors works, provided Recapping can be used with floors.  Recapping cannot, for this reason.
* In Case 1.3.2 the new inference reflects Γ (rk(Γ) < b) at S_m.  Its premise at a new T ∈ (S_m, rk(Γ)] is made from the old premises at T by recapping
  T together with S_m.  The old premise ¬δ_ι must be moved from the cap ρ_T to σ, with rk(δ) = b₀ ≥ b.  That needs m(σ) ≥ h^{b'}(g_T; ·) for some
  b' > b₀, a lowering of T's own cap.  So the new inference handles at T only caps of the form h^b(G; ·) and those above them (Lemma 4.35), never G
  itself.  Caps ≥ F_j are not of this form: h^b(F_j; ·) is larger than F_j at b and 0 above b.
* So after Recapping, at the same position T, the new inference at S_m needs lowered caps, while inferences at V < T with rk(∆) ≥ b (Case 1.2.2,
  N ≥ 2), or the (dom) premises that Lemma 5.2 must transport, need unlowered ones.  For N = 1, Case 1.2.2 does not occur, but making the floor depend
  on the position of T (lowered above S_m) breaks Lemma 5.2, Case 1: for S_m < U < T, U is above the largest successor stable in Q, not in Q[T].
* Floors therefore do not repair Finding 11.  The obstacle is the same as in the paper: two pending inferences can require different caps at one
  new stable ordinal, and (dom) offers one set of caps.  Every variant I tried (per-level floors, per-rule step-downs, position-dependent floors,
  x* = s(F)) fails at one of Lemma 5.2, Case 1, Recapping 1.3.2 or 1.2.2.

### Candidate 2: reflection rules add their own caps (open)

Change (i-rfl_S(g,x,f,∆)) so that it may add a guarded ordinal (ρ', g) to Q(S), ρ' above the caps already there, with premises over Q ∪ {(S,(ρ',g))}
and σ ∈ H_{ρ'}(f) in (r4).  Def. 4.32 and Recapping 5.7 already allow non-least ρ ∈ (Q(S))₀; Lemma 5.3 handles a cap added below.
* Finding 11: the inference moved from U to T keeps its cap g, whatever cap (dom) gave T.  The ordinals exist in the example
  (`ρ''`, `σ''` in `Calc/Examples.lean`: ρ_T < σ'' < ρ'' < T).
* Then the function of a (dom) cap is never used by a reflection, which may also remove Finding 12: Lemma 5.12 would lower the functions of
  reflections, not of (dom) caps.

Worked through on paper (not written out in full):
* Rule: own cap (ρ', g) above (Q(S))₀, with ρ' ∈ H_{γ_S+S}[Θ(Q) ∪ (Q(S))₀] (like a very good extension); at a new T the premises are over every
  good extension Q[T] (any cap) plus an own cap at T.  Lemma 5.2, Case 3 then closes (Finding 11).
* Lemma 5.18, Case 2.2: goes through.  ρ' ∈ H_{γ₁}[Θ_S(R)], σ is chosen by Lemma 5.8.1 below ρ', and ρ' does not change the inverses of Γ
  (it lies above their caps).
* Recapping with own caps: inside the premises nothing reflects at ρ', so Case 1.3 of 5.7 does not arise for ρ'.  But if ρ' is replaced by κ',
  inner resolvent classes H_{ρ''}(…) grow to include σ'' ∈ (κ', ρ'), for which there are no premises.  Fix: keep ρ' (take λ = ρ' in 5.7), and let
  the rule allow extra, unused guarded ordinals above the own cap.
* **New obstruction, Lemma 5.12:** its induction measure is one function per stable ordinal, onΛ(g) of the cap of the largest i-stable.  With own
  caps, each reflection at S has its own function, unrelated to the others; lowering one leaves the inner ones at s > b, and the height grows
  (φ_{d_i}(a₀) ≥ a), so neither induction applies.  Possible way out: a Recapping that lowers **all** guarded ordinals at S with s > b at once.
  Not checked.

### Candidate 2 fails: Capping 5.1 cannot produce reflections with own caps

The simultaneous Recapping was not needed to see this.
* With an own cap ρ' (used by no other inference), the premises already give the conclusion without any reflection.  Replace ρ' by σ in an
  (r3) premise.  This is valid for a passive cap: ⋀-branches are pruned to M_σ, ⋁-witnesses lie in H_γ[Θ] ⊂ M_σ, and inner classes are unchanged
  if ρ' stays in the family.  Then cut ¬δ_ι^{(σ)} against ∆^{(σ)} of (r4) (Reduction 5.4).  What is left is Γ, derived over Q ∪ {ρ', σ}.
* A rule that weak cannot carry the stability axioms.  Capping 5.1, Case 2 builds the (r3) premises by Tautology 4.36.1 as ¬B(u)^{(τ̄)}, A_ι^{(τ̄)}, with
  the **same** cap on the context formula ¬B(u) and on the reflected A_ι.  With A_ι capped ρ' ≠ ρ_S this is not a tautology: Tautology 4.36.2
  across two caps gives (A[ρ_S/S])^{(ρ')}, a collapsed formula, not A_ι^{(ρ')}.
* So a reflection must use the cap that its context formulas carry.  That is the source of both gaps: Finding 11 needs the cap of a stable ordinal
  added by (dom) to be at least the function of every pending reflection (Lemma 4.35), and Finding 12 needs the caps that (dom) gives to new stable
  ordinals to be lowered.  A lowered cap h^b(g; a) is not ≥ g (it is larger at b and 0 above b).  I see no definition of (dom) that meets both.

### Finding 15 (small): Recapping 5.7, Case 1.3.2 assumes rk(Γ) ≥ S_m

The new inference (i_m-rfl_{S_m}(g₁, b, g₀, Γ)) needs S_m ≤ rk(Γ) by (r1), and its premises range over S_m ≤ T ≤ rk(Γ).  Nothing gives S_m ≤ rk(Γ):
in the final application the end-sequent is θ^{L_Ω}, of rank < 0^† ≤ S_m.  Then the inference is not allowed, and with an empty range of T it would
have no premises.  Repair: allow rk(∆) < S in (r1), with T = S as the only premise level.  Lemma 5.18, Case 2.2 goes through unchanged
(∆^{[σ/S]} ≡ ∆ for rk(∆) < S).

## Findings 1–6 checked against the PDF

* 3 (Def. 3.34), 4 (3.31.3–4) and 6 (3.31.2 with Lemmas 5.1, 5.8.3 and Def. 3.61): the clauses read as quoted.
* 5: F, G, H satisfy Def. 3.4 (coefficients 1, except a_0 when b_0 = 1) and Def. 3.24; each step of the cycle
  was recomputed by hand from Def. 3.25 as printed.  {2 ↦ 4}, {1 ↦ Λ³}, F, G, H satisfy 3.31.5–6.
* Where Lemma 6.3 is used: §6 says only in Cor. 7.39, in Case 4 of Claim 7.38, to run an induction along <_lx.  With
  functions ordered by o(f) that induction is directly along o_Λ(f), so this step looks repairable
  locally.  Read, not formalised.
* (13) in 3.31.6 is tested in `F4` at π instead of at ψ^g_π(a).  For normal forms this is the same, because
  C_a(α) ∩ π ⊂ α.  Argument on paper.

## Finding 5: `<_lx` (Def. 3.25) is cyclic; Lemma 6.3 is false and Lemma 3.37 fails as written

`LxCycle.lean` (self-contained, checked by `decide`).  With Λ = 𝕀 and

    F = {0 ↦ Λ^(Λ²·2),  1 ↦ Λ²,  2 ↦ 1}
    H = {0 ↦ Λ^(Λ²·2),  1 ↦ Λ² + 1}
    G = {0 ↦ Λ^(Λ²·2) + Λ^(Λ²+1)}

all three are irreducible (Def. 3.24), all three arise from {1 ↦ Λ³} by one step of
Def. 3.31.6 (and that from {2 ↦ 4}), and  **G <_lx H <_lx F <_lx G**.

Consequences for the text as written (N = 1 is enough):
* Lemma 6.3 (f <_lx g ⇒ o(f) < o(g)) is false for every o into a partial order
  (`lemma63_false`).  With Arai's o (Def. 6.1), H < F and G < H hold and F < G fails.
* Lemma 3.37 is false: Def. 3.35.5(e) compares ψ^f_π(a) and ψ^g_π(a) by <_lx, so
  ψ^G_π(a) < ψ^H_π(a) < ψ^F_π(a) < ψ^G_π(a).  With `repair25 = false`, `OT1.isOT` accepts the
  three terms and `OT1.lt` returns this cycle.  This part is computed by the
  `partial` reconstruction, not kernel-checked; the cycle of functions is.
* Cor. 7.39 (well-foundedness) runs an induction along <_lx, justified by Lemma 6.3; that
  step does not go through as written.

Why.  F < G is the wrong one.  By Lemma 3.21, Mh_1(Λ²) ∩ Mh_2(1) gives Mh_1(Λ² + Λ), and
with Mh_0(F(0)) that gives Mh_0(F(0) + Λ^(Λ²+Λ)), which is more than G(0); so G ≺ F.
Def. 3.25.1 tests tl(μ) ≤ θ̃_d(f(c+d)) for each c+d ∈ supp(f) separately and misses what
the later values add to f(c+d).  (Hand argument from the paper's lemmas, not formalised.)
The same happens with 2-point supports having a gap ({0,2} against {0,1}).

### Repair (`Z2Consistency/Fix/`, `repair25` in `OT1.lean`)

* **Order:** f < g iff o(f) < o(g), o as in Def. 6.1 with the digits a_i kept in a_Λ (Def. 6.1.1
  as printed drops them, making o({1↦1}) = o({1↦2})).  Lemma 6.3 then holds by definition.
* **Irreducibility:** ω·a_Λ(f(c_i)) must be a multiple of the following term
  θ̃_{c_{i+1}-c_i}(o(f;c_{i+1})+1), i.e. no part of a value is absorbed (`Sys.Canon`).
  Stronger than Def. 3.24 on the test pools.

Proved, standard axioms only:
* `Fix/Order.lean`, `Sys.Z_inj`: o is injective on canonical functions, so the order is linear
  (`LinearOrder S.CF`) and well-founded (`CF_wf`).  Stated for abstract θ̃, A with 6 axioms.
* `Fix/Exponents.lean`, `sys`: a real instance with ordinals: Λ = ω^λ (λ limit), exponents
  < ε_{Λ+1}, arbitrary digits < Λ, supports ⊂ ω.
* `Fix/Step.lean`, `CF_step_lt`: **Lemma 6.2** for that instance: each step of Def. 3.31.6
  lowers f.

Tested only: with `repair25 = true` the full order of `OT1.lt` had no failures of totality,
asymmetry or transitivity on 133 function-rich terms; with `repair25 = false` the same test
finds 153 transitivity failures (144 terms).  Run `lake exe lxsweep terms` for each setting
(it is a compile-time constant; the default is `true`).

* `Fix/Section5.lean`, `h_canon`, `splice_canon`: the two operations by which §5 builds finite
  functions, h_b(g;a) and h_{b0}(g;a) ∗ f^{b0+1}, preserve the strengthened irreducibility
  (finite gaps only).
* `Fix/Transfinite.lean`, `sysT`, `repaired_order_wf`: θ̃_d for all ordinals d via the Veblen
  function; the repaired order is a well-order for ARBITRARY supports, values < ε_{Λ+1}.

* `Fix/Values.lean`, `sysG`: values < Γ(Λ) with all monomials φ_b(Λ·x)·n, arbitrary supports.
  In particular ω·a_Λ is strictly monotone (`W_lt_iff`).
* `Fix/General.lean`: the general versions, superseding `Step.lean` / `Section5.lean`:
  `lemma62` (**Lemma 6.2**, in the linear order `(sysG lam hl).CF`), `hG_canon` and
  `spliceG_canon` (**§5 functions stay canonical**), `repaired_order_wf_general`.
  Hypotheses: Λ is a limit with φ_k(Λ) = Λ for k < Λ (satisfiable: `exists_lam`), gaps < Λ,
  and 1 < a < Λ in h_b(g;a).  These cover the infinite gaps of §5 (cf. Finding 6).

So the comparison of finite functions is repaired completely at the level of the functions.

NOT done:
* re-proving Props. 3.26/3.27 (the set-theoretic meaning of the order);
* the rest of the well-foundedness proof (§§6-7) and of cut-elimination with the new order;
* a line-by-line check that §5 uses no other operation on finite functions than the two above
  (this is from reading Lemmas 5.1, 5.7, 5.8, 5.12, not formalised), and that a > 1 there.

Two purely local fixes of the test in Def. 3.25 (`lxR`, `lxS` in `LxSweep.lean`) still have cycles.

`lemma337_F0` is unaffected: F₀ has f = ∅ only.  Earlier random tests of `OT1.lt` missed
this because the generated pools contain no such functions.

Note on the semantic route beyond F₀: ψ^f with f ≠ ∅ needs shrewd cardinals (Lemma 3.18),
whose existence Lean + Mathlib is not expected to prove.  So a semantic proof there would be
conditional on a large-cardinal hypothesis, or a syntactic proof is needed.
(Done conditionally for OT(𝕀_1) with at most one level of collapse: see `F2/`, `F3/` above.)

## Finding 6: the bound φβγ < ε(𝕀_N) in Def. 3.31.2 is too small for §5

Lemma 5.1 starts from g0 = {Λ0 ↦ 𝕀_N·3}, and Lemmas 5.7, 5.8.3, 5.12 use ψ^h with
h = h_b(g;a), b < s(g).  For g = g0 the value h(b) contains θ̃_{Λ0-b}(𝕀·2+a), and Λ0 - b = Λ0
since Λ0 is additively principal.  For infinite d, θ̃_d(ξ) (ξ ≥ 2) is an ε-number above 𝕀
(`above_eps` in `Fix/Transfinite.lean`), so h(b) ≥ ε(𝕀_N), while Def. 3.31.2 admits φβγ only
below ε(𝕀_N) and 3.31.6 requires fld(h) ⊂ OT(𝕀_N).  So ψ^h is not a term of OT(𝕀_N) as
defined, contrary to Lemma 5.8.  Probably an oversight: elsewhere f is a map into Γ(𝕀_N), so
the likely intention is to allow values of finite functions up to Γ(𝕀_N) while the arguments a
of ψ stay below ε(𝕀_N).  Not checked: whether the rest of the paper goes through with that.

Side remark: θ̃_{c+d} = θ̃_c ∘ θ̃_d fails at ξ = 1, as φ_1(Λ) = Λ for strongly critical Λ.

## Reconstruction choices (`-- RECON:` in `OT1.lean`)

1. **ψ_Ω and ψ_𝕀 in case 5.** Def. 3.35.5 is applied with ψ_Ω(b) = ψ^∅_Ω(b),
   ψ_𝕀(b) = ψ^∅_𝕀(b). This matches Props. 3.17.1 and 3.17.4.
2. **Comparisons Def. 3.35 omits.** "α < 𝕀 for strongly critical α ≠ 𝕀"
   (Lemma 3.16), and "ψ_Ω(b) < α for strongly critical α ∉ {ψ_Ω(·)}"
   (Def. 3.8.4: ψ_Ω(b) < Ω, then case 1). Literally, ψ_Ω(b) < 0† is not
   derivable from cases 1–8.
3. **0 in cases 2–4.** T, S range over St ∪ {0}, so that 0† is covered
   (Def. 3.31.1, Prop. 3.32.2).
4. **Cases 6 and 8 with β0 = S** (β = ρ itself). Allowed in case 8 (needed:
   without it, ordinary ψ-terms are incomparable with 𝕀[ρ]), except when
   both sides are trivial, which reads "β < α iff β < α". In case 6 the
   trivial instance is always self-referential and is skipped.
5. **Uncollapsing (Def. 3.45)** is given existentially. It is computed by
   inverting Def. 3.33 syntactically. The candidates for ρ are read off the
   markers 𝕀_N[ρ] and S^{†⃗i}[ρ/S], and a candidate is kept only if
   collapsing it again reproduces the term.
6. **One level of collapse only** (S ∈ SSt, not SSt^M); for the iterated case see `F4/`.
7. **θ̃ normal form.** 𝕀^ζ with ζ a fixed point is written θ̃_{ω^β}(η) only
   when ζ = φ_β(𝕀·η) exactly; other values (e.g. ε_{𝕀+1}) have no NF (6)
   and are rejected as finite-function values.
8. **Def. 3.31.6, choice of d.** d = max((supp f ∪ supp g) ∩ c), or 0. Any
   admissible d must be ≥ this, and this one makes the conditions weakest.

## Test design and power

* Terms are generated by applying constructors to pool terms and kept only
  if `isOT` accepts them. Finite-function arguments and values are drawn from
  {0, Ω, 𝕀}-generated terms so that (11) can hold.
* The checks are irreflexivity, trichotomy (all pairs) and transitivity
  (200,000 sampled triples), plus 15 facts from the paper.
* **Mutation test** (errors introduced on purpose): weakening case 5(c) →
  475,908 violations; changing `<` to `≤` in case 3(a) → 17,500 violations
  and a failed fact. Dropping the K-condition in case 5(e) was **not**
  detected: on these pools that condition never decides a comparison. Open
  question: is it redundant, or are the pools too small?
* `lt` is memoised (it is a disjunction of cases whose negative answers are
  expensive). Checked: the cache does not change results.

## Lemma 3.37: progress (fragment F₀)

F₀ = the collapse-free core with empty finite functions: 0, Ω, 𝕀, +, φ,
ψ_Ω, ψ_𝕀, † and ψ_S(a) (Def. 3.31.1–5 with f = ∅). All results below are
proved in Lean with no `sorry` (only propext, Classical.choice, Quot.sound).

| Part (F₀) | File | Status |
|---|---|---|
| `<`, `=`, membership total and terminating (decidability) | `OT1Core.lean` | **Proved** |
| Total version = tested `OT1.lean` | `CoreDiffTest.lean` | 162,500 pairs, 0 disagreements |
| Irreflexivity | `OT1Core.lean` | **Proved** |
| K-set dichotomy / exclusivity (exactly one of K < a, a ≤ K) | `Lemma337.lean` | **Proved** (given trichotomy of the subterms) |
| Lemma 3.19 (ψ_S(b) < S), ψ_Ω(b) < Ω, ψ_𝕀(b) < 𝕀, T < T^†, T^{†…†} ≮ T | `Lemma337.lean` | **Proved** (the paper proves 3.19 semantically) |
| ψ vs ψ, same subscript (Props. 3.17.1, 3.17.4, 3.27 with π = κ): totality + asymmetry | `Lemma337.lean` | **Proved** relative to IH on smaller pairs |
| Stable terms St ∪ {0} (cases 2–3): dagger normal form u^{†k} < v^{†m} ⟺ u < v ∨ (u = v ∧ k < m) | `Lemma337Dag.lean` | **Proved**; trichotomy reduces to the bases |
| Case 4: ψ_{T^†}(b) vs S^† | `Lemma337Cross.lean` | **Proved** (reduces to the stable pair) |
| 𝕀, Ω, ψ_Ω against other atoms | `Lemma337Cross.lean` | **Proved** |
| ψ_S(b) vs ψ_𝕀(c) | `Lemma337PsiSI.lean` | Reduced to one side condition (open) |
| Veblen layer (φ vs φ, φ vs atom), sums, 0 | `Lemma337Veblen.lean` | **Proved** (no normal-form hypotheses needed) |
| **Trichotomy for all of F₀, assembled** (`tri_F0`) | `Lemma337Main.lean` | **Proved, modulo one family**: ψ-terms with different non-Ω subscripts (`Hcross`) |
| **Totality of the cross pairs** (ψ_S vs ψ_𝕀, ψ_S vs ψ_{S'}) | `Lemma337CrossTot.lean` | **Proved, no transitivity needed** |
| **Trichotomy for F₀ assuming only cross-pair ASYMMETRY** (`tri_F0'`) | `Lemma337CrossTot.lean` | **Proved** |
| Transitivity: stable terms, sums | `Lemma337Trans.lean` | **Proved** (from bases / heads and tails) |
| Transitivity: same-subscript ψ, the 5(b)/5(b) combination | `Lemma337Trans.lean` | **Proved** |
| Transitivity: same-subscript ψ, combinations with 5(c); Veblen layer; cross pairs | | Open |

### Where it is stuck

Everything in trichotomy is now proved except **asymmetry of the cross
pairs**, and that needs transitivity:

1. **Cross asymmetry needs transitivity.** Example: ψ_S(b) < ψ_{S'}(a) via
   5(a) (S < S'), and the reverse via 5(c), i.e. b < a and a ≤ K_{ψ_{S'}(a)}(b).
   To rule this out: every ψ-subterm w of b with w ≮ ψ_{S'}(a) satisfies
   w ≮ S, since w < S < ψ_{S'}(a) would give w < ψ_{S'}(a) (transitivity).
   So the K-element z lies in K_S(b), and z < b by validity. Then
   z < b < a gives z < a (transitivity), contradicting a ≤ z. Both are
   transitivity instances on smaller triples. All other sub-cases of cross
   asymmetry close without transitivity, using `lt_dagN`.
2. **Transitivity for same-subscript ψ through 5(c).** (b)/(b) is proved
   (`trans_psi_same_bb`). For (c)/(c), ψ_π(b1) < ψ_π(b2) < ψ_π(b3) with
   b3 < b2 < b1: the witness z' ∈ K_{β2}(π, b3) with b2 ≤ z' transfers to
   K_{β1}(π, b3) (K anti-monotone in δ). If b1 ≤ z', done. If z' < b1 and
   z' is the argument of w' = ψ_π(z') (same subscript), then β1 < w' must
   go through 5(c), and that supplies an element of K_{β1}(π, z') ⊆
   K_{β1}(π, b3) that is ≥ b1. Done. **Open:** w' with a different
   subscript (e.g. π = Ω and w' = ψ_𝕀(z')), where β1 < w' holds trivially
   and gives no witness. This is the classic hard step. Arai (and
   Buchholz-style treatments) handle it semantically: < agrees with the
   order of the denoted ordinals.

**Next design step:** one induction proving `Tri` (pairs) and `Trans`
(triples) together, measured by the total size, with the auxiliary
K-set/order lemma as a third component. The finished lemmas above are
already stated in the "from the induction hypothesis" form that this needs.

## Lemma 3.37 for F₀: the semantic route (`Z2Consistency/Sem/`)

Terms are read as actual ordinals (Mathlib, `Ordinal.{1}`): Ω = ℵ₁, 𝕀 = the
inaccessible `Cardinal.univ.{0,1}` (no new axioms), x^† = (max(ℵ₁,|x|))⁺, the
hulls C_a(β) and ψ_Ω, ψ_𝕀, ψ_S as in Def. 3.8 with f = ∅.  One deliberate
choice: the † clause of C_a(β) is applied only to 0 and cardinals > ℵ₁
(`StC`), which makes † injective and gives the †-inversion lemma below.

Proved (no `sorry`, standard axioms only):

| File | Content |
|---|---|
| `Sem/Basic` | constants, regularity, 𝕀 inaccessible, † injective on `StC` |
| `Sem/Hull` | C_a(β), ψ_Ω/ψ_𝕀/ψ_S, monotonicity of C in a and β |
| `Sem/Bound` | \|C_a(β)\| ≤ max(\|β\|, ℵ₀) |
| `Sem/Closure` | hulls bounded below regular cardinals, continuity, closure points; ψ_Ω(a) < Ω, ψ_𝕀(a) < 𝕀 (limit of †), Lemma 3.19 (ψ_S(a) < S) |
| `Sem/Eval` | ⟦x⟧ for F₀ terms; St-terms denote cardinals < 𝕀; ψ-values strongly critical |
| `Sem/KLemma` | forward K-lemma K_δ(x) < a ⇒ ⟦x⟧ ∈ C_⟦a⟧(⟦δ⟧); the same for the repaired ψ_𝕀 test (`ki_hull`); soundness of 5(a), 5(b) |
| `Sem/Inversion` | †-inversion; Prop. 3.20 (T < ψ_{T†}(b)); soundness of cases 2, 3, 4, 5(a–d), 7 and the whole `ltSC` dispatcher |
| `Sem/Lemma337Sem` | **Lemma 3.37 for F₀ from soundness**: `lemma337_of_sound` |
| `Sem/Veblen` | AP terms denote additive principals, tail bound ⟦y⟧ < ⟦head y⟧·ω, components of valid sums and normal-form φ-terms lie below; soundness of `ltAP` and of the full order `lt` (`sound_lt`) |

| `Sem/Converse` | injectivity of ψ_Ω, ψ_𝕀, ψ_S on normal-form arguments; generation inversion for ψ-values, φ-values (normal form) and sums (leading-term decomposition); **converse K-lemma** (`convK`) |
| `Sem/Final` | the joint induction; **`sound`** and **`lemma337_F0`** |

**Status: Lemma 3.37 holds for F₀** (`Z2Consistency.Sem.lemma337_F0`, standard
axioms only).

How the induction is organised. Semantic validity of a single term
(`SVt`: its ψ-node is a normal form, e.g. a ∈ C_a(ψ_Ω(a))) is proved from
soundness on pairs of its *proper* subterms. Soundness of a pair x, y is
proved from validity of x, y and soundness on pairs with smaller size-sum.
So the outer induction is on the size cap M (`stage : VB M ∧ SL (M+1)`), and
the inner one is on the size-sum S (`inner : SB M S ∧ TB M S`); the converse
K-lemma is proved at each inner level (`convK`). The syntactic trichotomy
induction was adapted to size-capped hypotheses (`tri_F0_le`).

Semantic choices (none affects the syntactic order):
* the † clause of C_a(β) applies to 0 and to cardinals > ℵ₁ (`StC`), which
  makes † injective (needed for K(α^†) = K(α));
* the ψ_𝕀 clause of C_a(β) carries the normal-form condition b ∈ C_b(ψ_𝕀 b),
  like the ψ_Ω and ψ_S clauses already do (Def. 3.8.1(d) omits it). This makes
  ψ_𝕀 injective on the arguments the hull can generate, which the converse
  K-lemma needs;
* the Mahlo-class condition of Def. 3.8 is dropped (F₀ has no finite functions).

## What remains

**For the end theorem** (`Z2_consistent_of_analysis`, `Assembly.lean`): only the analysis of each fragment.  `NotationSystem` is instantiated with
OT(𝕀_N) and OT(𝕀_ω), and TI comes from `OTN_wf` under `LC`, for all N, with collapse.  Order of work:

1. **Repair §5 on paper**: one definition of (dom), good extension and (rfl) for which Lemmas 5.2, 5.3 and 5.12 hold (Findings 11–13).
   Tried: cap floors (fails at Recapping 1.3.2) and own caps (cannot be produced by Capping 5.1).  No repair known.
   Until then the calculus of Def. 4.33 should not be formalised as written.
2. Formalise that calculus, for all N at once, not a sequence of fragments.
3. Embedding (4.17, 4.18), then cut-elimination and collapsing (4.22, 4.24, 5.5–5.28).
4. Replace the interface `GentzenAnalysis`: its one-step `reduce` is Gentzen's pattern, while Arai transforms infinitary derivations with
   ordinal bounds.
5. Lemma 3.42 for the repaired definitions, as §§4–5 collapse derivations by [ρ/S].

**Not needed for the end theorem** (they check further parts of the paper):
* §7 with collapse, and for N ≥ 2 (`Stb N`).  Done: N = 1 without collapse (`Dist/Final.lean`).
* Props. 3.26/3.27 for the repaired definitions; that totally indescribable cardinals satisfy every `StL i`.

Well-foundedness of OT(𝕀_N) is assumed in the paper's Thm. 1.1 ("We prove
Theorem 1.1 assuming that the notation system OT(𝕀_N) is a well ordering"),
and is the TI hypothesis of the skeleton.

## Related work

* H. Towsner, *Proofs That Modify Proofs* (arXiv:2403.17922, work in progress):
  an independent ordinal analysis of Z₂, so far "qualitative" (no explicit
  notation system). Its architecture (embedding, `Reduce`, collapsing,
  subformula property) matches `GentzenAnalysis` in `Skeleton.lean`.
* H. Towsner, *Proofs That Modify Proofs, 1/2* (arXiv:2506.16491): the same
  method at the strength of parameter-free Π¹₂-CA, with worked ordinal bounds.
