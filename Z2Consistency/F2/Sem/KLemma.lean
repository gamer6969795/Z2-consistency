/-
  F2/Sem/KLemma.lean
  ==================
  Forward K-lemma:  K_δ(x) < a  ⇒  ⟦x⟧ ∈ C_{B·⟦a⟧}(⟦δ⟧), relative to size-capped hypotheses
  VB (semantic validity) and SB (soundness); soundness of the ψ_𝕀 test.
-/
import Z2Consistency.F2.Sem.Inversion

namespace Z2Consistency.F2.Sem
set_option linter.all false
open Cardinal Ordinal Z2Consistency.F2
open Z2Consistency.Sem (O Om II II_inacc zero_lt_II Om_lt_II)
section
variable [H : HasLC]
include H

/-! ### Forward K-lemma -/

theorem klt_hull {M S : Nat} (HV : VB M) (HS : SB M S) :
    ∀ x δ a : T, sizeOf x ≤ M → sizeOf δ ≤ M → sizeOf a ≤ M →
      sizeOf x + sizeOf δ < S → sizeOf x + sizeOf a < S →
      isOT x = true → isOT δ = true → isOT a = true → Klt δ x a = true →
      Hull (B * ev a) (ev δ) (ev x) := by
  intro x
  induction x with
  | zero => intros; rw [Hull_eq]; exact .zero
  | Om => intros; exact hull_om _ _
  | I => intros; exact hull_ii _ _
  | add u v ihu ihv =>
    intro δ a hxM hδM haM h1 h2 hx hδ ha h
    rw [Klt.eq_def] at h; simp only [Bool.and_eq_true] at h
    obtain ⟨hu, hv, -⟩ := isOT_add hx
    exact hull_add (ihu δ a (by sz) hδM haM (by sz) (by sz) hu hδ ha h.1)
      (ihv δ a (by sz) hδM haM (by sz) (by sz) hv hδ ha h.2)
  | phi u v ihu ihv =>
    intro δ a hxM hδM haM h1 h2 hx hδ ha h
    rw [Klt.eq_def] at h; simp only [Bool.and_eq_true] at h
    obtain ⟨hu, hv, -⟩ := isOT_phi hx
    exact hull_phi (ihu δ a (by sz) hδM haM (by sz) (by sz) hu hδ ha h.1)
      (ihv δ a (by sz) hδM haM (by sz) (by sz) hv hδ ha h.2)
  | dag t iht =>
    intro δ a hxM hδM haM h1 h2 hx hδ ha h
    rw [Klt.eq_def] at h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨ht, hst⟩ := isOT_dag hx
    obtain ⟨hc, hlt⟩ := ev_stOrZero t hst
    rcases h with (rfl | h) | h
    · exact hull_dag (by rw [Hull_eq]; exact .zero) zero_lt_II StC_zero
    · exact hull_base (HS _ _ hxM hδM h1 hx hδ h)
    · exact hull_dag (iht δ a (by sz) hδM haM (by sz) (by sz) ht hδ ha h) hlt hc
  | psi p y b ihp ihy ihb =>
    intro δ a hxM hδM haM h1 h2 hx hδ ha h
    rw [Klt.eq_def] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    obtain ⟨hp, hy, hb⟩ := isOT_psi_sub hx
    rcases h with h | ⟨⟨⟨hba, hpK⟩, hbK⟩, hyK⟩
    · exact hull_base (HS _ _ hxM hδM h1 hx hδ h)
    exact psi_into_hull HV hx hxM (ixT_lt HV hx hxM (HS _ _ (by sz) haM (by sz) hb ha hba))
      (ihp δ a (by sz) hδM haM (by sz) (by sz) hp hδ ha hpK)
      (ihb δ a (by sz) hδM haM (by sz) (by sz) hb hδ ha hbK)
      (ihy δ a (by sz) hδM haM (by sz) (by sz) hy hδ ha hyK)

#print axioms klt_hull

/-- The safe ψ_𝕀 test is sound. -/
theorem ki_hull {M S : Nat} (HV : VB M) (HS : SB M S) {a : T} (ha : isOT a = true)
    (haM : sizeOf a ≤ M) : ∀ x : T, sizeOf x ≤ M → sizeOf x + sizeOf a < S → isOT x = true →
    (KI a x = true → Hull (B * ev a) (psiI (ev a)) (ev x)) ∧
    (belowI a x = true → ev x < psiI (ev a)) := by
  have hLSt := (psiI_spec (ev a)).2.1
  intro x
  induction x with
  | zero => intros; exact ⟨fun _ => by rw [Hull_eq]; exact .zero, fun _ => hLSt.1⟩
  | Om => intros; exact ⟨fun _ => hull_om _ _, fun h => by simp [belowI] at h⟩
  | I => intros; exact ⟨fun _ => hull_ii _ _, fun h => by simp [belowI] at h⟩
  | add u v ihu ihv =>
    intro hxM h1 hx
    obtain ⟨hu, hv, -⟩ := isOT_add hx
    refine ⟨fun h => ?_, fun h => by simp [belowI] at h⟩
    simp only [KI, Bool.and_eq_true] at h
    exact hull_add ((ihu (by sz) (by sz) hu).1 h.1) ((ihv (by sz) (by sz) hv).1 h.2)
  | phi u v ihu ihv =>
    intro hxM h1 hx
    obtain ⟨hu, hv, -⟩ := isOT_phi hx
    refine ⟨fun h => ?_, fun h => by simp [belowI] at h⟩
    simp only [KI, Bool.and_eq_true] at h
    exact hull_phi ((ihu (by sz) (by sz) hu).1 h.1) ((ihv (by sz) (by sz) hv).1 h.2)
  | dag t iht =>
    intro hxM h1 hx
    obtain ⟨ht, hst⟩ := isOT_dag hx
    obtain ⟨hc, hlt⟩ := ev_stOrZero t hst
    have below : belowI a (T.dag t) = true → ev (T.dag t) < psiI (ev a) := by
      intro h
      simp only [belowI] at h
      exact hLSt.2 _ ((iht (by sz) (by sz) ht).2 h)
    refine ⟨fun h => ?_, below⟩
    simp only [KI, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (rfl | h) | h
    · exact hull_dag (by rw [Hull_eq]; exact .zero) zero_lt_II StC_zero
    · exact hull_base (below h)
    · exact hull_dag ((iht (by sz) (by sz) ht).1 h) hlt hc
  | psi p y c ihp ihy ihc =>
    intro hxM h1 hx
    obtain ⟨hpO, hyO, hcO⟩ := isOT_psi_sub hx
    rcases isOT_psi hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨n1, n2, -⟩
    · have : ev (T.psi .Om .zero c) < psiI (ev a) := (psiOm_spec _).1.trans (Om_lt_psiI _)
      exact ⟨fun _ => hull_base this, fun _ => this⟩
    · have hK : KI a (T.psi T.I .zero c) = true →
          Hull (B * ev a) (psiI (ev a)) (ev (T.psi T.I .zero c)) := by
        intro h
        simp only [KI, Bool.and_eq_true] at h
        have hv := HV _ hxM hx
        simp only [SVt] at hv
        have hlt := ixT_lt HV hx hxM (HS _ _ (by sz) haM (by sz) hcO ha h.1)
        simp only [ixT, ev_zero, ix_zero] at hlt
        exact hull_psiI hlt ((ihc (by sz) (by sz) hcO).1 h.2) hv
      refine ⟨hK, fun h => ?_⟩
      have h' : KI a (T.psi T.I .zero c) = true := by simpa [KI, belowI] using h
      exact (psiI_spec _).2.2 _ (hK h') (psiI_spec _).1
    · have e1 : KI a (.psi p y c) = (belowI a p || (lt c a && KI a p && KI a c && KI a y)) := by
        rw [KI] <;> first | exact n1 | exact n2
      have e2 : belowI a (.psi p y c) = belowI a p := by
        rw [belowI] <;> first | exact n1 | exact n2
      have hb : belowI a p = true → ev (T.psi p y c) < psiI (ev a) := fun h =>
        (psi_facts HV hx hxM).1.trans ((ihp (by sz) (by sz) hpO).2 h)
      refine ⟨fun h => ?_, fun h => hb (e2 ▸ h)⟩
      rw [e1] at h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨⟨⟨h1', h2⟩, h5⟩, h7⟩
      · exact hull_base (hb h)
      · exact psi_into_hull HV hx hxM (ixT_lt HV hx hxM (HS _ _ (by sz) haM (by sz) hcO ha h1'))
          ((ihp (by sz) (by sz) hpO).1 h2) ((ihc (by sz) (by sz) hcO).1 h5)
          ((ihy (by sz) (by sz) hyO).1 h7)

end
#print axioms ki_hull

end Z2Consistency.F2.Sem
