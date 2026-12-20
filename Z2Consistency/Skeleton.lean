/-
  Z2Consistency.lean
  ==================
  Logical skeleton of a Gentzen-style consistency proof, instantiated to the
  shape of Arai's claimed ordinal analysis of second-order arithmetic Z₂
  (arXiv:2311.12459, "An ordinal analysis of Π_N-Collection").

  WHAT IS CHECKED HERE
    * TI along a nota system ↔ well-foundedness of its order.
    * Gentzen's reduction argument: embedding + ordinal-decreasing cut
      reduction + "no cut-free proof of ⊥" + TI  ⟹  Con(T).
    * TI transfers down along order embeddings (OT(𝕀_n) ↪ OT(𝕀_ω)).
    * The union step: Z₂ = ⋃ₙ Σ¹ₙ₊₂-DC+BI, every Z₂-proof lives in one
      fragment, so per-fragment analyses + TI(OT(𝕀_ω)) ⟹ Con(Z₂).
    * Sanity: the hypotheses are jointly satisfiable, and TI cannot be
      dropped (an ill-founded "nota" admits all the other hypotheses
      together with a proof of ⊥).

  WHAT IS *NOT* CHECKED (enters as hypotheses / structure fields)
    * Arai's actual content: the infinitary calculus for each fragment,
      the embedding of Z₂-fragment proofs into it, the collapsing /
      cut-elimination step with ordinals in OT(𝕀_n), and the definition
      of OT(𝕀_n) itself.  These are the fields `embed`, `reduce`,
      `no_cutfree_falsum` of `GentzenAnalysis`.
    * Well-foundedness of OT(𝕀_ω): that is the assumption `TI` — exactly
      the "assuming the ordinal" in the informal claim.

  Core Lean 4 only (no Mathlib).
-/

open Classical

namespace Z2Consistency

/-! ## 1. Notation systems and transfinite induction -/

/-- An ordinal nota system: a carrier with a strict "less than".
    For Arai this would be `OT(𝕀_N)` with its computable order. -/
structure NotationSystem where
  OT : Type
  lt : OT → OT → Prop

/-- The transfinite-induction schema TI(≺) along the nota. -/
def NotationSystem.TI (N : NotationSystem) : Prop :=
  ∀ P : N.OT → Prop, (∀ a, (∀ b, N.lt b a → P b) → P a) → ∀ a, P a

/-- TI is exactly well-foundedness of the order. -/
theorem TI_iff_wf (N : NotationSystem) : N.TI ↔ WellFounded N.lt := by
  constructor
  · intro hTI
    exact ⟨hTI (Acc N.lt) (fun a h => Acc.intro a h)⟩
  · intro hwf P step a
    exact hwf.induction (C := P) a step

/-- TI transfers down along a strictly monotone map into a TI nota.
    Used for OT(𝕀_n) ↪ OT(𝕀_ω). -/
theorem TI_of_embedding {N M : NotationSystem} (f : N.OT → M.OT)
    (mono : ∀ a b, N.lt a b → M.lt (f a) (f b)) (hM : M.TI) : N.TI := by
  rw [TI_iff_wf] at hM ⊢
  -- Pull back accessibility along f.
  have key : ∀ y, Acc M.lt y → ∀ x, f x = y → Acc N.lt x := by
    intro y hy
    induction hy with
    | intro y _ ih =>
      intro x hx
      exact Acc.intro x (fun z hz => ih (f z) (hx ▸ mono z x hz) z rfl)
  exact ⟨fun x => key (f x) (hM.apply (f x)) x rfl⟩

/-! ## 2. Gentzen-style analysis of one theory -/

/-- A Gentzen-style ordinal analysis of a theory `T` whose proofs of a
    sentence `s` are the type `TProof s`.

    * `Deriv s`      — derivations in the infinitary calculus (PA_ω-style).
    * `embed`        — every T-proof embeds as a derivation.
    * `ord`          — ordinal (nota) assigned to a derivation.
    * `reduce`       — a derivation that still has a cut reduces to one
                       of the same end-sentence with strictly smaller ordinal.
    * `no_cutfree_falsum` — subformula property: no cut-free derivation of ⊥. -/
structure GentzenAnalysis (N : NotationSystem) (S : Type) (falsum : S)
    (TProof : S → Type) where
  Deriv : S → Type
  embed : ∀ {s}, TProof s → Deriv s
  CutFree : ∀ {s}, Deriv s → Prop
  ord : ∀ {s}, Deriv s → N.OT
  reduce : ∀ {s} (d : Deriv s), ¬ CutFree d → ∃ e : Deriv s, N.lt (ord e) (ord d)
  no_cutfree_falsum : ∀ d : Deriv falsum, ¬ CutFree d

namespace GentzenAnalysis

variable {N : NotationSystem} {S : Type} {falsum : S} {TProof : S → Type}

/-- Cut elimination terminates: under TI, every derivation has a cut-free
    derivation of the same end-sentence. -/
theorem cutfree_exists (A : GentzenAnalysis N S falsum TProof) (hTI : N.TI) :
    ∀ {s} (_ : A.Deriv s), ∃ e : A.Deriv s, A.CutFree e := by
  intro s d
  have h := hTI
    (fun a => ∀ (t : S) (d : A.Deriv t), A.ord d = a → ∃ e : A.Deriv t, A.CutFree e)
    (by
      intro a ih t d hd
      by_cases hc : A.CutFree d
      · exact ⟨d, hc⟩
      · obtain ⟨e, he⟩ := A.reduce d hc
        exact ih (A.ord e) (hd ▸ he) t e rfl)
  exact h (A.ord d) s d rfl

/-- **Gentzen's theorem (abstract form).**  TI along the nota proves
    that the theory has no proof of ⊥. -/
theorem consistent (A : GentzenAnalysis N S falsum TProof) (hTI : N.TI) :
    TProof falsum → False := by
  intro p
  obtain ⟨e, he⟩ := A.cutfree_exists hTI (A.embed p)
  exact A.no_cutfree_falsum e he

end GentzenAnalysis

/-! ## 3. Z₂ as a union of analysed fragments -/

/-- The shape of Arai's result for Z₂.

    * Fragments `n` stand for Σ¹ₙ₊₂-DC + BI, with proof types `FragProof n`.
    * `localize`: every Z₂-proof uses finitely many axioms, hence lies in
      some fragment (this is the "ordinal of the union is the sup" step).
    * `nota n` is OT(𝕀_n), `notaω` is OT(𝕀_ω), with order embeddings.
    * `analysis n` is Arai's analysis of fragment n (the unchecked content). -/
structure Z2Shape (S : Type) (falsum : S) where
  Z2Proof : S → Type
  FragProof : Nat → S → Type
  localize : ∀ {s}, Z2Proof s → ∃ n, Nonempty (FragProof n s)
  nota : Nat → NotationSystem
  notaω : NotationSystem
  incl : ∀ n, (nota n).OT → notaω.OT
  incl_mono : ∀ n a b, (nota n).lt a b → notaω.lt (incl n a) (incl n b)
  analysis : ∀ n, GentzenAnalysis (nota n) S falsum (FragProof n)

/-- **Con(Z₂) from TI(OT(𝕀_ω))**, given the shape of Arai's analysis. -/
theorem Z2_consistent {S : Type} {falsum : S} (Z : Z2Shape S falsum)
    (hTI : Z.notaω.TI) : Z.Z2Proof falsum → False := by
  intro p
  obtain ⟨n, ⟨q⟩⟩ := Z.localize p
  have hTIn : (Z.nota n).TI :=
    TI_of_embedding (Z.incl n) (Z.incl_mono n) hTI
  exact (Z.analysis n).consistent hTIn q

/-! ## 4. Sanity checks -/

/-- Non-vacuity: all hypotheses are jointly satisfiable (toy instance with
    ℕ as the nota, a consistent theory, derivations = natural numbers,
    cut-free ⇔ 0). -/
def natNotation : NotationSystem := ⟨Nat, (· < ·)⟩

theorem natNotation_TI : natNotation.TI :=
  (TI_iff_wf natNotation).2 Nat.lt_wfRel.wf

/-- Toy sentences: `true` and `false` (⊥). Only `true` has T-proofs. -/
def toyProof : Bool → Type
  | true => Unit
  | false => Empty

def toyAnalysis : GentzenAnalysis natNotation Bool false toyProof where
  Deriv := fun b => if b then Nat else Empty
  embed := by
    intro s p
    cases s
    · exact p.elim
    · exact (show Nat from 5)
  CutFree := by
    intro s d
    cases s
    · exact False
    · exact (show Nat from d) = 0
  ord := by
    intro s d
    cases s
    · exact (show Empty from d).elim
    · exact (show Nat from d)
  reduce := by
    intro s d hd
    cases s
    · exact (show Empty from d).elim
    · refine ⟨(show Nat from d) - 1, ?_⟩
      show (show Nat from d) - 1 < (show Nat from d)
      have : (show Nat from d) ≠ 0 := hd
      omega
  no_cutfree_falsum := fun d => (show Empty from d).elim

example : toyProof false → False := toyAnalysis.consistent natNotation_TI

/-- TI cannot be dropped: with an ill-founded order (ℤ, <) every other
    hypothesis holds for a theory that *does* prove ⊥.  This is why the
    whole consistency proof rests on believing the nota is well-founded. -/
def intNotation : NotationSystem := ⟨Int, (· < ·)⟩

def badAnalysis : GentzenAnalysis intNotation Unit () (fun _ => Unit) where
  Deriv := fun _ => Int
  embed := fun _ => (0 : Int)
  CutFree := fun _ => False
  ord := fun d => d
  reduce := fun d _ => ⟨d - 1, by show d - 1 < d; omega⟩
  no_cutfree_falsum := fun _ h => h

/-- In `badAnalysis` the theory proves ⊥ (its proof type at ⊥ is `Unit`,
    inhabited by `()`), so TI(ℤ, <) must fail — otherwise `consistent`
    would refute `()`. -/
theorem int_not_TI : ¬ intNotation.TI :=
  fun h => badAnalysis.consistent h ()

-- No `sorry`, no extra axioms beyond Lean's standard classical ones:
#print axioms Z2_consistent
#print axioms int_not_TI

end Z2Consistency
