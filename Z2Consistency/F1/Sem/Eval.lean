/-
  F1/Sem/Eval.lean: the ordinal ⟦x⟧ of an F₀⁺ term.
-/
import Z2Consistency.F1.Sem.Closure
import Z2Consistency.F1.Core

namespace Z2Consistency.F1.Sem
set_option linter.all false
open Cardinal Ordinal Z2Consistency.F1
open Z2Consistency.Sem (O Om II dg dgC StC IsLSt StC_of_IsLSt StC_zero StC_dg dg_lt_II II_inacc
  veblen_lt_ord add_lt_ord aleph0_lt_dgC zero_lt_II Om_lt_dg Om_lt_II)

noncomputable def ev : T → O
  | .zero => 0
  | .Om => Om
  | .I => II
  | .add x y => ev x + ev y
  | .phi b g => veblen (ev b) (ev g)
  | .dag t => dg (ev t)
  | .psi .Om _ _ a => psiOm (ev a)
  | .psi .I _ _ a => psiI (ev a)
  | .psi s d x a => psiS (ev s) (ev a) (ev d) (ev x)

theorem psiI_StC (a : O) : StC (psiI a) := StC_of_IsLSt (psiI_spec a).2.1

theorem ev_inSt : ∀ t : T, inSt t = true → StC (ev t) ∧ ev t < II
  | .psi π _ _ a, h => by
    simp only [inSt, beq_iff_eq] at h; subst h
    exact ⟨psiI_StC _, (psiI_spec _).1⟩
  | .dag t, h => by
    simp only [inSt, Bool.or_eq_true, beq_iff_eq] at h
    have ht : ev t < II := by
      rcases h with rfl | h
      · simp [ev]; exact zero_lt_II
      · exact (ev_inSt t h).2
    exact ⟨StC_dg _, dg_lt_II ht⟩
  | .zero, h | .Om, h | .I, h | .add _ _, h | .phi _ _, h => by simp [inSt] at h

theorem ev_stOrZero (t : T) (h : stOrZero t = true) : StC (ev t) ∧ ev t < II := by
  simp only [stOrZero, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact ⟨StC_zero, zero_lt_II⟩
  · exact ev_inSt t h

/-- A hull point κ below an uncountable c.ord is closed under + and φ. -/
theorem closed_of_hullpt {a κ : O} {c : Cardinal.{1}} (hc : ℵ₀ < c) (hκ : κ ≤ c.ord)
    (hcl : ∀ x, Hull a κ x → x < c.ord → x < κ) {u v : O} (hu : u < κ) (hv : v < κ) :
    u + v < κ ∧ veblen u v < κ := by
  have hu' := hu.trans_le hκ; have hv' := hv.trans_le hκ
  refine ⟨hcl _ ?_ (add_lt_ord hc hu' hv'), hcl _ ?_ (veblen_lt_ord hc hu' hv')⟩
  · rw [Hull_eq]; exact .add (.base hu) (.base hv)
  · rw [Hull_eq]; exact .phi (.base hu) (.base hv)

theorem Om_lt_psiI (b : O) : Om < psiI b :=
  (psiI_spec b).2.2 _ (hull_om _ _) Om_lt_II

end Z2Consistency.F1.Sem
