/-
  Sem/Basic.lean
  ==============
  Semantic constants for the interpretation of the F₀ notations
  (arXiv:2311.12459v4, §3.1–3.2, specialised to N = 1 and f = ∅).

  We work in `Ordinal.{1}`.  No axioms beyond Lean's: the inaccessible 𝕀 is
  the cardinality of `Ordinal.{0}`'s universe, `Cardinal.univ.{0,1}`.

    Ω    := ω₁                                (Arai: Ω = ω₁)
    𝕀    := univ.{0,1}  (strongly inaccessible)
    x^†  := (max(ℵ₁, |x|))⁺, a successor cardinal  (stand-in for the next
            successor 1-shrewd cardinal; F₀ only needs regularity and
            monotonicity)
-/
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.SetTheory.Cardinal.Aleph

namespace Z2Consistency.Sem
open Cardinal Ordinal

abbrev O := Ordinal.{1}

noncomputable def Om : O := (ℵ_ 1 : Cardinal.{1}).ord
noncomputable def II : O := (Cardinal.univ.{0,1}).ord
noncomputable def dgC (x : O) : Cardinal.{1} := Order.succ (max (ℵ_ 1) x.card)
noncomputable def dg (x : O) : O := (dgC x).ord

theorem lt_dg (x : O) : x < dg x := by
  unfold dg dgC
  rw [Cardinal.lt_ord]
  exact (le_max_right _ _).trans_lt (Order.lt_succ _)

theorem dg_mono {x y : O} (h : x ≤ y) : dg x ≤ dg y := by
  unfold dg dgC
  apply Cardinal.ord_le_ord.2
  apply Order.succ_le_succ
  exact max_le_max le_rfl (Ordinal.card_le_card h)

theorem Om_lt_dg (x : O) : Om < dg x := by
  unfold Om dg dgC
  rw [Cardinal.ord_lt_ord]
  exact (le_max_left _ _).trans_lt (Order.lt_succ _)

theorem dgC_isRegular (x : O) : (dgC x).IsRegular := by
  unfold dgC
  apply Cardinal.isRegular_succ
  exact le_trans (Cardinal.aleph0_le_aleph 1) (le_max_left _ _)

theorem card_dg (x : O) : (dg x).card = dgC x := Cardinal.card_ord _

theorem II_inacc : (Cardinal.univ.{0,1}).IsInaccessible := Cardinal.IsInaccessible.univ

theorem card_II : II.card = Cardinal.univ.{0,1} := Cardinal.card_ord _

theorem aleph1_lt_univ : (ℵ_ 1 : Cardinal.{1}) < Cardinal.univ.{0,1} := by
  rw [← Cardinal.succ_aleph0]
  exact II_inacc.isSuccLimit.succ_lt II_inacc.aleph0_lt

theorem Om_lt_II : Om < II := by
  unfold Om II; rw [Cardinal.ord_lt_ord]; exact aleph1_lt_univ

theorem dg_lt_II {x : O} (hx : x < II) : dg x < II := by
  unfold dg II dgC
  rw [Cardinal.ord_lt_ord]
  apply II_inacc.isSuccLimit.succ_lt
  apply max_lt aleph1_lt_univ
  unfold II at hx
  exact Cardinal.lt_ord.1 hx

/-! ### Arguments of † : 0 or a cardinal above ℵ₁ (the values of St ∪ {0}) -/

/-- `StC x`: x is 0 or an (initial ordinal of a) cardinal > ℵ₁.  On these, † is injective. -/
def StC (x : O) : Prop := x = 0 ∨ (ℵ_ 1 < x.card ∧ x.card.ord = x)

theorem dgC_StC {x : O} (h : StC x) : max (ℵ_ 1) x.card = if x = 0 then (ℵ_ 1) else x.card := by
  rcases h with rfl | ⟨h1, -⟩
  · simp
  · rw [if_neg (by rintro rfl; simp at h1)]; exact max_eq_right h1.le

theorem dg_inj {x y : O} (hx : StC x) (hy : StC y) (h : dg x = dg y) : x = y := by
  have h1 : dgC x = dgC y := Cardinal.ord_injective h
  have h2 : max (ℵ_ 1) x.card = max (ℵ_ 1) y.card := Order.succ_injective h1
  rw [dgC_StC hx, dgC_StC hy] at h2
  rcases hx with rfl | ⟨hx1, hx2⟩ <;> rcases hy with rfl | ⟨hy1, hy2⟩
  · rfl
  · rw [if_pos rfl, if_neg (by rintro rfl; simp at hy1)] at h2; exact absurd h2 hy1.ne
  · rw [if_pos rfl, if_neg (by rintro rfl; simp at hx1)] at h2; exact absurd h2.symm hx1.ne
  · rw [if_neg (by rintro rfl; simp at hx1), if_neg (by rintro rfl; simp at hy1)] at h2
    rw [← hx2, ← hy2, h2]

theorem StC_zero : StC 0 := Or.inl rfl

/-- Every x has a StC "representative" c ≤ x with the same †. -/
theorem exists_StC (x : O) : ∃ c, c ≤ x ∧ StC c ∧ dg c = dg x := by
  by_cases hx : x.card ≤ ℵ_ 1
  · refine ⟨0, zero_le, StC_zero, ?_⟩
    simp only [dg, dgC, card_zero, max_eq_left (zero_le), max_eq_left hx]
  · push_neg at hx
    refine ⟨x.card.ord, Cardinal.ord_card_le x, Or.inr ⟨by simpa using hx, by simp⟩, ?_⟩
    simp [dg, dgC]

theorem StC_dg (x : O) : StC (dg x) := by
  refine Or.inr ⟨?_, ?_⟩
  · rw [card_dg]; exact (le_max_left _ _).trans_lt (Order.lt_succ _)
  · rw [card_dg]; rfl

end Z2Consistency.Sem
