/-
  Fix/Order.lean
  ==============
  A repaired order on finite functions (repair of Def. 3.25, see Finding 5), part 1:
  the abstract argument.

  A finite function f with support c_0 < c_1 < ⋯ < c_n is given by its value x at 0
  (possibly 0) and the list of (gap, value) pairs (c_{i+1} - c_i, f(c_{i+1})).  Its ordinal
  (Def. 6.1.2, with A = ω·a_Λ and digits kept) is
        Z x []            = A x
        Z x ((d,y) :: r)  = A x + θ_d (Z y r + 1).
  `Canon` is the strengthened irreducibility: A x is a multiple of the term that follows,
  i.e. no part of the value x is absorbed.

  Main result `Z_inj`: Z is injective on canonical functions.  So comparing by Z is a
  strict linear order on them, and Lemma 6.3 holds by definition.
-/
import Mathlib

namespace Z2Consistency.Fix
open Ordinal
set_option linter.all false

/-- Ordinals (universe 0). -/
abbrev On := Ordinal.{0}

/-- `s` is the exponent of the last term of the Cantor normal form of v. -/
def Last (v s : On) : Prop := ∃ q, v = ω ^ s * (q + 1)

theorem Last.unique {v s t : On} (h : Last v s) (h' : Last v t) : s = t := by
  have key : ∀ {s t : On} {q q' : On}, s < t → ω ^ s * (q + 1) ≠ ω ^ t * (q' + 1) := by
    intro s t q q' hst e
    obtain ⟨u, rfl⟩ := exists_add_of_le hst.le
    have hu : u ≠ 0 := by rintro rfl; simp at hst
    rw [opow_add, mul_assoc] at e
    have e2 := mul_left_cancel₀ (opow_pos s omega0_pos).ne' e
    have l : Order.IsSuccLimit (ω ^ u * (q' + 1)) := by
      rw [mul_add, mul_one]
      exact isSuccLimit_add _ (isSuccLimit_opow_left isSuccLimit_omega0 hu)
    rw [← e2] at l
    exact Order.not_isSuccLimit_succ q (by simpa [Order.succ_eq_add_one] using l)
  obtain ⟨q, e⟩ := h; obtain ⟨q', e'⟩ := h'
  rcases lt_trichotomy s t with l | l | l
  · exact absurd (e.symm.trans e') (key l)
  · exact l
  · exact absurd (e'.symm.trans e) (key l)

/-- The data: iterated exponentials θ_d and the embedding A of the values. -/
structure Sys (ι X : Type*) [AddMonoid ι] [Zero X] where
  θ : ι → On → On
  A : X → On
  θ_mono : ∀ d, StrictMono (θ d)
  θ_comp : ∀ d e ζ, ζ ≠ 0 → θ (d + e) (ζ + 1) = θ d (θ e (ζ + 1))
  /-- θ_d(ζ+1) is an additive principal limit for d ≠ 0. -/
  θ_princ : ∀ d ζ, d ≠ 0 → ζ ≠ 0 → ∃ s : On, s ≠ 0 ∧ θ d (ζ + 1) = ω ^ s
  gaps : ∀ d d' : ι, d = d' ∨ (∃ e, e ≠ 0 ∧ d' = d + e) ∨ (∃ e, e ≠ 0 ∧ d = d' + e)
  A_zero : A 0 = 0
  A_inj : Function.Injective A
  /-- The last term of a value A x is never of the form θ_d(ζ+1). -/
  A_sep : ∀ x d ζ q, d ≠ 0 → ζ ≠ 0 → A x ≠ θ d (ζ + 1) * (q + 1)

namespace Sys
variable {ι X : Type*} [AddMonoid ι] [Zero X] (S : Sys ι X)

noncomputable def Z : X → List (ι × X) → On
  | x, [] => S.A x
  | x, (d, y) :: r => S.A x + S.θ d (Z y r + 1)

def Canon : X → List (ι × X) → Prop
  | _, [] => True
  | x, (d, y) :: r => d ≠ 0 ∧ y ≠ 0 ∧ S.θ d (S.Z y r + 1) ∣ S.A x ∧ Canon y r

theorem A_ne {y : X} (h : y ≠ 0) : S.A y ≠ 0 := fun e => h (S.A_inj (e.trans S.A_zero.symm))
theorem Z_ne {y : X} (h : y ≠ 0) (r : List (ι × X)) : S.Z y r ≠ 0 := by
  have := pos_iff_ne_zero.2 (S.A_ne h)
  cases r with
  | nil => exact this.ne'
  | cons p r => exact (this.trans_le le_self_add).ne'

theorem θ_inj {d d' : ι} {ζ ζ' : On} (h0 : ζ ≠ 0) (h0' : ζ' ≠ 0) (e : S.θ d (ζ + 1) = S.θ d' (ζ' + 1)) :
    d = d' ∧ ζ = ζ' := by
  have key : ∀ {d k : ι} {ζ ζ' : On}, ζ' ≠ 0 → k ≠ 0 → S.θ d (ζ + 1) ≠ S.θ (d + k) (ζ' + 1) := by
    intro d k ζ ζ' hz hk e
    rw [S.θ_comp _ _ _ hz] at e
    have e2 := (S.θ_mono d).injective e
    obtain ⟨s, hs, h⟩ := S.θ_princ k ζ' hk hz
    have l : Order.IsSuccLimit (ω ^ s) := isSuccLimit_opow_left isSuccLimit_omega0 hs
    rw [← h, ← e2] at l
    exact Order.not_isSuccLimit_succ ζ (by simpa [Order.succ_eq_add_one] using l)
  rcases S.gaps d d' with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · refine ⟨rfl, ?_⟩
    have := (S.θ_mono d).injective e
    simpa using this
  · exact absurd e (key h0' hk)
  · exact absurd e.symm (key h0 hk)

theorem Z_inj : ∀ (r r' : List (ι × X)) (x x' : X), S.Canon x r → S.Canon x' r' →
    S.Z x r = S.Z x' r' → x = x' ∧ r = r' := by
  have sepcase : ∀ (x x' : X) (d : ι) (y : X) (r : List (ι × X)),
      S.Canon x' ((d, y) :: r) → S.Z x [] ≠ S.Z x' ((d, y) :: r) := by
    intro x x' d y r h e
    obtain ⟨hd, hy, ⟨q, hq⟩, -⟩ := h
    simp only [Z] at e
    rw [hq] at e
    exact S.A_sep x d (S.Z y r) q hd (S.Z_ne hy r) (by rw [e, mul_add, mul_one])
  intro r
  induction r with
  | nil =>
    intro r' x x' h h' e
    cases r' with
    | nil => exact ⟨S.A_inj e, rfl⟩
    | cons p r' => obtain ⟨d, y⟩ := p; exact absurd e (sepcase _ _ _ _ _ h')
  | cons p r ih =>
    obtain ⟨d, y⟩ := p
    intro r' x x' h h' e
    cases r' with
    | nil => exact absurd e.symm (sepcase _ _ _ _ _ h)
    | cons p' r' =>
      obtain ⟨d', y'⟩ := p'
      obtain ⟨hd, hy, ⟨q, hq⟩, hr⟩ := h
      obtain ⟨hd', hy', ⟨q', hq'⟩, hr'⟩ := h'
      simp only [Z] at e
      obtain ⟨s, -, hs⟩ := S.θ_princ d (S.Z y r) hd (S.Z_ne hy r)
      obtain ⟨s', -, hs'⟩ := S.θ_princ d' (S.Z y' r') hd' (S.Z_ne hy' r')
      have l : Last (S.A x + S.θ d (S.Z y r + 1)) s := ⟨q, by rw [hq, hs, mul_add, mul_one]⟩
      have l' : Last (S.A x + S.θ d (S.Z y r + 1)) s' :=
        ⟨q', by rw [e, hq', hs', mul_add, mul_one]⟩
      have hss := l.unique l'
      subst hss
      have hP : S.θ d (S.Z y r + 1) = S.θ d' (S.Z y' r' + 1) := by rw [hs, hs']
      obtain ⟨rfl, hz⟩ := S.θ_inj (S.Z_ne hy r) (S.Z_ne hy' r') hP
      obtain ⟨rfl, rfl⟩ := ih r' y y' hr hr' hz
      refine ⟨S.A_inj ?_, rfl⟩
      rw [hq, hq', hs, ← mul_add_one, ← mul_add_one] at e
      have e2 := mul_left_cancel₀ (opow_pos s omega0_pos).ne' e
      have : q = q' := by simpa using e2
      rw [hq, hq', this]

/-- Canonical finite functions. -/
def CF := { f : X × List (ι × X) // S.Canon f.1 f.2 }
noncomputable def oF (f : S.CF) : On := S.Z f.1.1 f.1.2
theorem oF_injective : Function.Injective S.oF := by
  rintro ⟨⟨x, r⟩, h⟩ ⟨⟨x', r'⟩, h'⟩ e
  obtain ⟨rfl, rfl⟩ := S.Z_inj r r' x x' h h' e
  rfl

/-- **The repaired order is a linear order** (a well-order, in fact). -/
noncomputable instance : LinearOrder S.CF := LinearOrder.lift' S.oF S.oF_injective
theorem CF_wf : WellFounded (fun f g : S.CF => f < g) := InvImage.wf S.oF Ordinal.lt_wf

#print axioms oF_injective
end Sys
end Z2Consistency.Fix
