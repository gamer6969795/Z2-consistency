/-
  Sem/Eval.lean
  =============
  The ordinal ⟦x⟧ denoted by an F₀ term x  (Def. 3.31 read as notations for
  the ordinals of Def. 3.8), and first facts about it.
-/
import Z2Consistency.Sem.Closure
import Z2Consistency.OT1Core

namespace Z2Consistency.Sem
open Cardinal Ordinal Z2Consistency.Core

/-- ⟦x⟧. -/
noncomputable def ev : T → O
  | .zero => 0
  | .Om => Om
  | .I => II
  | .add x y => ev x + ev y
  | .phi b g => veblen (ev b) (ev g)
  | .dag t => dg (ev t)
  | .psi .Om a => psiOm (ev a)
  | .psi .I a => psiI (ev a)
  | .psi s a => psiS (ev s) (ev a)

/-- ψ_𝕀(a) is a cardinal above ℵ₁: it is a limit of †. -/
theorem StC_of_IsLSt {κ : O} (h : IsLSt κ) : StC κ := by
  have h0 : dg 0 < κ := h.2 0 h.1
  refine Or.inr ⟨?_, ?_⟩
  · have : (dg 0).card ≤ κ.card := Ordinal.card_le_card h0.le
    rw [card_dg] at this
    exact lt_of_lt_of_le (by simp [dgC]) this
  · apply le_antisymm (Cardinal.ord_card_le κ)
    by_contra hlt
    push_neg at hlt
    have h1 := h.2 _ hlt
    have h2 : κ.card < (dg κ.card.ord).card := by
      rw [card_dg, dgC, Cardinal.card_ord]
      exact (le_max_right _ _).trans_lt (Order.lt_succ _)
    exact (_root_.lt_irrefl _) (h2.trans_le (Ordinal.card_le_card h1.le))

theorem psiI_StC (a : O) : StC (psiI a) := StC_of_IsLSt (psiI_spec a).2.1

/-- St-terms denote cardinals in StC below 𝕀. -/
theorem ev_inSt : ∀ t : T, inSt t = true → StC (ev t) ∧ ev t < II
  | .psi π a, h => by
    simp only [inSt, beq_iff_eq] at h; subst h
    exact ⟨psiI_StC _, (psiI_spec _).1⟩
  | .dag t, h => by
    simp only [inSt, Bool.or_eq_true, beq_iff_eq] at h
    have ht : ev t < II := by
      rcases h with rfl | h
      · simp [ev]; exact (Cardinal.ord_pos.2 (II_inacc.aleph0_lt.trans' Cardinal.aleph0_pos))
      · exact (ev_inSt t h).2
    exact ⟨StC_dg _, dg_lt_II ht⟩
  | .zero, h | .Om, h | .I, h | .add _ _, h | .phi _ _, h => by simp [inSt] at h

theorem ev_stOrZero (t : T) (h : stOrZero t = true) : StC (ev t) ∧ ev t < II := by
  simp only [stOrZero, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact ⟨StC_zero, Cardinal.ord_pos.2 (II_inacc.aleph0_lt.trans' Cardinal.aleph0_pos)⟩
  · exact ev_inSt t h

/-! ### Closure points are strongly critical -/

theorem veblen_lt_ord {c : Cardinal.{1}} (hc : ℵ₀ < c) {u v : O} (hu : u < c.ord)
    (hv : v < c.ord) : veblen u v < c.ord := by
  rw [Cardinal.lt_ord]
  refine (card_veblen_le u v).trans_lt (max_lt (max_lt ?_ ?_) hc)
  · exact Cardinal.lt_ord.1 hu
  · exact Cardinal.lt_ord.1 hv

theorem add_lt_ord {c : Cardinal.{1}} (hc : ℵ₀ < c) {u v : O} (hu : u < c.ord)
    (hv : v < c.ord) : u + v < c.ord := isPrincipal_add_ord hc.le hu hv

/-- A hull point κ below an uncountable π = c.ord is closed under + and φ. -/
theorem closed_of_hullpt {a κ : O} {c : Cardinal.{1}} (hc : ℵ₀ < c) (hκ : κ ≤ c.ord)
    (hcl : ∀ x, Hull a κ x → x < c.ord → x < κ) {u v : O} (hu : u < κ) (hv : v < κ) :
    u + v < κ ∧ veblen u v < κ := by
  have hu' := hu.trans_le hκ; have hv' := hv.trans_le hκ
  refine ⟨hcl _ ?_ (add_lt_ord hc hu' hv'), hcl _ ?_ (veblen_lt_ord hc hu' hv')⟩
  · rw [Hull_eq]; exact .add (.base hu) (.base hv)
  · rw [Hull_eq]; exact .phi (.base hu) (.base hv)

theorem Om_eq : Om = (ℵ_ 1 : Cardinal.{1}).ord := rfl
theorem aleph0_lt_dgC (y : O) : ℵ₀ < dgC y :=
  aleph0_lt_aleph1.trans_le ((le_max_left _ _).trans (Order.le_succ _))

theorem psiOm_closed (b : O) {u v : O} (hu : u < psiOm b) (hv : v < psiOm b) :
    u + v < psiOm b ∧ veblen u v < psiOm b :=
  closed_of_hullpt aleph0_lt_aleph1 (psiOm_spec b).1.le (psiOm_spec b).2 hu hv

theorem psiI_closed (b : O) {u v : O} (hu : u < psiI b) (hv : v < psiI b) :
    u + v < psiI b ∧ veblen u v < psiI b :=
  closed_of_hullpt II_inacc.aleph0_lt (psiI_spec b).1.le (psiI_spec b).2.2 hu hv

theorem psiS_closed (y b : O) (hS1 : Hull b (dg y) (dg y)) (hS2 : Hull b (dg y) b)
    {u v : O} (hu : u < psiS (dg y) b) (hv : v < psiS (dg y) b) :
    u + v < psiS (dg y) b ∧ veblen u v < psiS (dg y) b :=
  closed_of_hullpt (aleph0_lt_dgC y) (psiS_spec b y hS1 hS2).1.le
    (psiS_spec b y hS1 hS2).2.1 hu hv

/-- Ω < ψ_𝕀(b) and Ω < ψ_S(b): Ω is in every hull. -/
theorem Om_lt_psiI (b : O) : Om < psiI b :=
  (psiI_spec b).2.2 _ (hull_om _ _) Om_lt_II

theorem Om_lt_psiS (y b : O) (hS1 : Hull b (dg y) (dg y)) (hS2 : Hull b (dg y) b) :
    Om < psiS (dg y) b :=
  (psiS_spec b y hS1 hS2).2.1 _ (hull_om _ _) (Om_lt_dg y)

end Z2Consistency.Sem
