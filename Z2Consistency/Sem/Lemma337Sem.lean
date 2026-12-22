/-
  Sem/Lemma337Sem.lean
  ====================
  Lemma 3.37 for F₀ from soundness of the order w.r.t. the ordinal interpretation:
  if  x < y ⇒ ⟦x⟧ < ⟦y⟧  for valid terms, then `<` is a strict linear order on F₀.
-/
import Z2Consistency.Sem.Inversion
import Z2Consistency.Lemma337CrossTot

namespace Z2Consistency.Sem
open Z2Consistency.Core

theorem tri_of_sound (HS : Sound) : ∀ x y, isOT x = true → isOT y = true → Tri x y :=
  tri_F0' (fun x y hx hy _ _ ⟨h1, h2⟩ =>
    _root_.lt_irrefl _ ((HS _ _ hx hy h1).trans (HS _ _ hy hx h2)))

/-- **Lemma 3.37 (F₀), reduced to soundness.**  Given `Sound`, the order on valid
    F₀ terms is irreflexive, asymmetric, transitive and total (and decidable, by
    construction), and ⟦·⟧ is an order embedding into the ordinals. -/
theorem lemma337_of_sound (HS : Sound) :
    (∀ x, lt x x = false) ∧
    (∀ x y, isOT x = true → isOT y = true → lt x y = true → lt y x = false) ∧
    (∀ x y z, isOT x = true → isOT y = true → isOT z = true →
        lt x y = true → lt y z = true → lt x z = true) ∧
    (∀ x y, isOT x = true → isOT y = true → lt x y = true ∨ x = y ∨ lt y x = true) ∧
    (∀ x y, isOT x = true → isOT y = true → (lt x y = true ↔ ev x < ev y)) := by
  have tri := tri_of_sound HS
  refine ⟨lt_irrefl, ?_, ?_, fun x y hx hy => (tri x y hx hy).1, ?_⟩
  · intro x y hx hy h
    cases h' : lt y x
    · rfl
    · exact absurd ((HS _ _ hx hy h).trans (HS _ _ hy hx h')) (_root_.lt_irrefl _)
  · intro x y z hx hy hz h1 h2
    have e := (HS _ _ hx hy h1).trans (HS _ _ hy hz h2)
    rcases (tri x z hx hz).1 with h | rfl | h
    · exact h
    · exact absurd e (_root_.lt_irrefl _)
    · exact absurd ((HS _ _ hz hx h).trans e) (_root_.lt_irrefl _)
  · intro x y hx hy
    refine ⟨HS _ _ hx hy, fun e => ?_⟩
    rcases (tri x y hx hy).1 with h | rfl | h
    · exact h
    · exact absurd e (_root_.lt_irrefl _)
    · exact absurd ((HS _ _ hy hx h).trans e) (_root_.lt_irrefl _)

#print axioms lemma337_of_sound

end Z2Consistency.Sem
