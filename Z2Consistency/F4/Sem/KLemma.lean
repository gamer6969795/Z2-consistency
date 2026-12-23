/-
  F4/Sem/KLemma.lean
  ==================
  Forward K-lemma:  K_δ(x) < a  ⇒  ⟦x⟧ ∈ C_{B·⟦a⟧}(⟦δ⟧), relative to size-capped hypotheses
  VB (semantic validity) and SB (soundness); soundness of the ψ_𝕀 test.
-/
import Z2Consistency.F4.Sem.Worlds

namespace Z2Consistency.F4.Sem
set_option linter.all false
open Cardinal Ordinal Z2Consistency.F4
open Z2Consistency.F2.Sem
open Z2Consistency.F3.Sem (Crt nx lt_nx nx_reg nx_le sm sm_eq sm_spec sm_lt Col reg_crt crt_ord crt_fix veb_prin sum_not_prin Crt.prin)
open Z2Consistency.Sem (O Om II II_inacc zero_lt_II Om_lt_II)
section
variable [H : HasLC]
include H

/-! ### Forward K-lemma -/

theorem klt_hull {M S : Nat} (HV : VB M) (HS : SB M S) :
    ∀ x δ a : T, sizeOf x ≤ M → sizeOf δ ≤ M → sizeOf a ≤ M →
      sizeOf x + sizeOf δ < S → sizeOf x + sizeOf a < S →
      isOT x = true → isOT δ = true → isOT a = true → TD (ev δ) → Klt δ x a = true →
      Hull (B * ev a) (ev δ) (ev x) := by
  intro x
  induction x with
  | zero => intros; rw [ev_zero]; exact hull_zero _ _
  | Om => intros; rw [ev_Om]; exact hull_om _ _
  | I => intros; rw [ev_I]; exact hull_ii _ _
  | add u v ihu ihv =>
    intro δ a hxM hδM haM h1 h2 hx hδ ha hD h
    rw [Klt.eq_def] at h; simp only [Bool.and_eq_true] at h
    obtain ⟨hu, hv, -⟩ := isOT_add hx
    rw [ev_add]
    exact hull_add (ihu δ a (by sz) hδM haM (by sz) (by sz) hu hδ ha hD h.1)
      (ihv δ a (by sz) hδM haM (by sz) (by sz) hv hδ ha hD h.2)
  | phi u v ihu ihv =>
    intro δ a hxM hδM haM h1 h2 hx hδ ha hD h
    rw [Klt.eq_def] at h; simp only [Bool.and_eq_true] at h
    obtain ⟨hu, hv, -⟩ := isOT_phi hx
    rw [ev_phi]
    exact hull_phi (ihu δ a (by sz) hδM haM (by sz) (by sz) hu hδ ha hD h.1)
      (ihv δ a (by sz) hδM haM (by sz) (by sz) hv hδ ha hD h.2)
  | Ib t iht =>
    intro δ a hxM hδM haM h1 h2 hx hδ ha hD h
    rw [Klt.eq_def] at h; simp only [Bool.or_eq_true] at h
    obtain ⟨hw, tO⟩ := isOT_Ib hx
    rcases h with h | h
    · exact hull_base (HS _ _ hxM hδM h1 hx hδ h)
    · have i := iht δ a (by sz) hδM haM (by sz) (by sz) tO hδ ha hD h
      exact coll_into HV hx hw hxM hD (world_hull HV tO hw (wd_r t) (by sz) i) trivial ⟨i, hull_zero _ _, hull_zero _ _⟩
  | dc k t u iht ihu =>
    intro δ a hxM hδM haM h1 h2 hx hδ ha hD h
    rw [Klt.eq_def] at h; simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    obtain ⟨hw, tO, uO⟩ := isOT_dc hx
    rcases h with h | ⟨h, h'⟩
    · exact hull_base (HS _ _ hxM hδM h1 hx hδ h)
    · have i := iht δ a (by sz) hδM haM (by sz) (by sz) tO hδ ha hD h
      have i' := ihu δ a (by sz) hδM haM (by sz) (by sz) uO hδ ha hD h'
      exact coll_into HV hx hw hxM hD (world_hull HV tO hw (wd_r t) (by sz) i) trivial ⟨i, i', hull_zero _ _⟩
  | dag k t iht =>
    intro δ a hxM hδM haM h1 h2 hx hδ ha hD h
    rw [Klt.eq_def] at h; simp only [Bool.or_eq_true] at h
    have ht := isOT_dag_sub hx
    rcases h with h | h
    · exact hull_base (HS _ _ hxM hδM h1 hx hδ h)
    have i := iht δ a (by sz) hδM haM (by sz) (by sz) ht hδ ha hD h
    by_cases hw : wd (.dag k t) = .zero
    · obtain ⟨hc, hlt, -⟩ := ev_okd HV t ht hw (by sz) (isOT_dag hx hw).2
      rw [ev_dag hw]; exact hull_dag i hlt hc
    · exact coll_into HV hx hw hxM hD (world_hull HV ht hw (Or.inr rfl) (by sz) i) trivial ⟨i, hull_zero _ _, hull_zero _ _⟩
  | psi p y b ihp ihy ihb =>
    intro δ a hxM hδM haM h1 h2 hx hδ ha hD h
    rw [Klt.eq_def] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    obtain ⟨hp, hy, hb⟩ := isOT_psi_sub hx
    rcases h with h | ⟨⟨⟨hba, hpK⟩, hbK⟩, hyK⟩
    · exact hull_base (HS _ _ hxM hδM h1 hx hδ h)
    have i0 := ixT_lt HV hx hxM (HS _ _ (by sz) haM (by sz) hb ha hba)
    have i1 := ihp δ a (by sz) hδM haM (by sz) (by sz) hp hδ ha hD hpK
    have i2 := ihb δ a (by sz) hδM haM (by sz) (by sz) hb hδ ha hD hbK
    have i3 := ihy δ a (by sz) hδM haM (by sz) (by sz) hy hδ ha hD hyK
    by_cases hw : wd p = .zero
    · exact psi_into_hull HV hx hw hxM i0 i1 i2 i3
    · exact coll_into HV hx hw hxM hD (world_hull HV hp hw (Or.inr rfl) (by sz) i1) i0 ⟨i1, i2, i3⟩

#print axioms klt_hull

/-- The safe ψ_𝕀 test is sound. -/
theorem ki_hull {M S : Nat} (HV : VB M) (HS : SB M S) {a : T} (ha : isOT a = true)
    (haM : sizeOf a ≤ M) : ∀ x : T, sizeOf x ≤ M → sizeOf x + sizeOf a < S → isOT x = true →
    (KI a x = true → Hull (B * ev a) (psiI (ev a)) (ev x)) ∧
    (belowI a x = true → ev x < psiI (ev a)) := by
  have hLSt := (psiI_spec (ev a)).2.1
  have hD := TD_psiI (ev a)
  -- a whole world lies below ψ_𝕀(a) as soon as ρ does
  have wb : ∀ {x : T}, isOT x = true → wd x ≠ .zero → sizeOf x ≤ M → ev (wd x) < psiI (ev a) →
      ev x < psiI (ev a) := by
    intro x hx hw hM h
    obtain ⟨-, -, -, -, w5, -, w7, w8⟩ := world HV hx hw hM
    exact w5.trans_le (hD _ w7 w8 h)
  have wr : ∀ {t r : T}, isOT t = true → r ≠ .zero → (t = r ∨ wd t = r) → sizeOf t ≤ M → ev t < psiI (ev a) →
      ev r < psiI (ev a) := by
    rintro t r ht hr (rfl | rfl) hM h
    · exact h
    · exact (world HV ht hr hM).2.2.2.1.trans h
  intro x
  induction x with
  | zero => intros; rw [ev_zero]; exact ⟨fun _ => hull_zero _ _, fun _ => hLSt.1⟩
  | Om => intros; rw [ev_Om]; exact ⟨fun _ => hull_om _ _, fun h => by simp [belowI] at h⟩
  | I => intros; rw [ev_I]; exact ⟨fun _ => hull_ii _ _, fun h => by simp [belowI] at h⟩
  | add u v ihu ihv =>
    intro hxM h1 hx
    obtain ⟨hu, hv, -⟩ := isOT_add hx
    refine ⟨fun h => ?_, fun h => by simp [belowI] at h⟩
    simp only [KI, Bool.and_eq_true] at h
    rw [ev_add]
    exact hull_add ((ihu (by sz) (by sz) hu).1 h.1) ((ihv (by sz) (by sz) hv).1 h.2)
  | phi u v ihu ihv =>
    intro hxM h1 hx
    obtain ⟨hu, hv, -⟩ := isOT_phi hx
    refine ⟨fun h => ?_, fun h => by simp [belowI] at h⟩
    simp only [KI, Bool.and_eq_true] at h
    rw [ev_phi]
    exact hull_phi ((ihu (by sz) (by sz) hu).1 h.1) ((ihv (by sz) (by sz) hv).1 h.2)
  | Ib t iht =>
    intro hxM h1 hx
    obtain ⟨hw, tO⟩ := isOT_Ib hx
    obtain ⟨i1, i2⟩ := iht (by sz) (by sz) tO
    have below : belowI a (T.Ib t) = true → ev (T.Ib t) < psiI (ev a) := fun h =>
      wb hx hw hxM (wr tO hw (wd_r t) (by sz) (i2 (by simpa only [belowI] using h)))
    refine ⟨fun h => ?_, below⟩
    simp only [KI, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hull_base (below (by simpa only [belowI] using h))
    · exact coll_into HV hx hw hxM hD (world_hull HV tO hw (wd_r t) (by sz) (i1 h)) trivial ⟨i1 h, hull_zero _ _, hull_zero _ _⟩
  | dc k t u iht ihu =>
    intro hxM h1 hx
    obtain ⟨hw, tO, uO⟩ := isOT_dc hx
    obtain ⟨i1, i2⟩ := iht (by sz) (by sz) tO
    obtain ⟨j1, -⟩ := ihu (by sz) (by sz) uO
    have below : belowI a (T.dc k t u) = true → ev (T.dc k t u) < psiI (ev a) := fun h =>
      wb hx hw hxM (wr tO hw (wd_r t) (by sz) (i2 (by simpa only [belowI] using h)))
    refine ⟨fun h => ?_, below⟩
    simp only [KI, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h, h'⟩
    · exact hull_base (below (by simpa only [belowI] using h))
    · exact coll_into HV hx hw hxM hD (world_hull HV tO hw (wd_r t) (by sz) (i1 h)) trivial ⟨i1 h, j1 h', hull_zero _ _⟩
  | dag k t iht =>
    intro hxM h1 hx
    have ht := isOT_dag_sub hx
    obtain ⟨i1, i2⟩ := iht (by sz) (by sz) ht
    by_cases hw : wd (.dag k t) = .zero
    · obtain ⟨hc, hlt, -⟩ := ev_okd HV t ht hw (by sz) (isOT_dag hx hw).2
      have below : belowI a (T.dag k t) = true → ev (T.dag k t) < psiI (ev a) := by
        intro h; simp only [belowI] at h; rw [ev_dag hw]; exact hLSt.2 _ _ (i2 h)
      refine ⟨fun h => ?_, below⟩
      simp only [KI, Bool.or_eq_true] at h
      rcases h with h | h
      · exact hull_base (below (by simpa only [belowI] using h))
      · rw [ev_dag hw]; exact hull_dag (i1 h) hlt hc
    · have below : belowI a (T.dag k t) = true → ev (T.dag k t) < psiI (ev a) := by
        intro h; simp only [belowI] at h
        exact wb hx hw hxM (wr ht hw (Or.inr rfl) (by sz) (i2 h))
      refine ⟨fun h => ?_, below⟩
      simp only [KI, Bool.or_eq_true] at h
      rcases h with h | h
      · exact hull_base (below (by simpa only [belowI] using h))
      · exact coll_into HV hx hw hxM hD (world_hull HV ht hw (Or.inr rfl) (by sz) (i1 h)) trivial ⟨i1 h, hull_zero _ _, hull_zero _ _⟩
  | psi p y c ihp ihy ihc =>
    intro hxM h1 hx
    obtain ⟨hpO, hyO, hcO⟩ := isOT_psi_sub hx
    have gen : p ≠ .Om → p ≠ .I → (belowI a p = true → ev (T.psi p y c) < psiI (ev a)) →
        (KI a (T.psi p y c) = true → Hull (B * ev a) (psiI (ev a)) (ev (T.psi p y c))) ∧
        (belowI a (T.psi p y c) = true → ev (T.psi p y c) < psiI (ev a)) := by
      intro n1 n2 hb
      have e1 : KI a (.psi p y c) = (belowI a p || (lt c a && KI a p && KI a c && KI a y)) := by
        rw [KI] <;> first | exact n1 | exact n2
      have e2 : belowI a (.psi p y c) = belowI a p := by
        rw [belowI] <;> first | exact n1 | exact n2
      refine ⟨fun h => ?_, fun h => hb (e2 ▸ h)⟩
      rw [e1] at h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨⟨⟨h1', h2⟩, h5⟩, h7⟩
      · exact hull_base (hb h)
      · have i0 := ixT_lt HV hx hxM (HS _ _ (by sz) haM (by sz) hcO ha h1')
        have i1 := (ihp (by sz) (by sz) hpO).1 h2
        have i2 := (ihc (by sz) (by sz) hcO).1 h5
        have i3 := (ihy (by sz) (by sz) hyO).1 h7
        by_cases hw : wd p = .zero
        · exact psi_into_hull HV hx hw hxM i0 i1 i2 i3
        · exact coll_into HV hx hw hxM hD (world_hull HV hpO hw (Or.inr rfl) (by sz) i1) i0 ⟨i1, i2, i3⟩
    by_cases hw : wd p = .zero
    · rcases isOT_psi hx hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨n1, n2, -⟩
      · have : ev (T.psi .Om .zero c) < psiI (ev a) := by
          rw [ev_psiOm]; exact (psiOm_spec _).1.trans (Om_lt_psiI _)
        exact ⟨fun _ => hull_base this, fun _ => this⟩
      · have hK : KI a (T.psi T.I .zero c) = true →
            Hull (B * ev a) (psiI (ev a)) (ev (T.psi T.I .zero c)) := by
          intro h
          simp only [KI, Bool.and_eq_true] at h
          have hv := (HV _ hxM hx).1 hw
          simp only [SV0] at hv
          have hlt := ixT_lt HV hx hxM (HS _ _ (by sz) haM (by sz) hcO ha h.1)
          simp only [ixT, ev_zero, ix_zero] at hlt
          rw [ev_psiI]; exact hull_psiI hlt ((ihc (by sz) (by sz) hcO).1 h.2) hv
        refine ⟨hK, fun h => ?_⟩
        have h' : KI a (T.psi T.I .zero c) = true := by simpa [KI, belowI] using h
        have := hK h'
        rw [ev_psiI] at this ⊢
        exact (psiI_spec _).2.2 _ this (psiI_spec _).1
      · exact gen n1 n2 (fun h => (psi_facts HV hx hw hxM).1.trans ((ihp (by sz) (by sz) hpO).2 h))
    · refine gen (by rintro rfl; exact hw rfl) (by rintro rfl; exact hw rfl) (fun h => ?_)
      exact wb hx hw hxM ((world HV hpO hw (by sz)).2.2.2.1.trans ((ihp (by sz) (by sz) hpO).2 h))

end
#print axioms ki_hull

end Z2Consistency.F4.Sem
