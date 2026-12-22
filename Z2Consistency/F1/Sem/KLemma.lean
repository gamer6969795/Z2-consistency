/-
  F1/Sem/KLemma.lean
  ==================
  Forward K-lemma for F₀⁺:  K_δ(x) < a  ⇒  ⟦x⟧ ∈ C_{B·⟦a⟧}(⟦δ⟧), relative to size-capped
  hypotheses VB (semantic validity) and SB (soundness), as for F₀.
-/
import Z2Consistency.F1.Sem.Eval

namespace Z2Consistency.F1.Sem
set_option linter.all false
open Cardinal Ordinal Z2Consistency.F1
open Z2Consistency.Sem (O Om II dg dgC StC IsLSt StC_zero StC_dg dg_lt_II zero_lt_II Om_lt_dg Om_lt_II)

/-! ### Membership facts -/

theorem isOT_add {x y : T} (h : isOT (.add x y) = true) :
    isOT x = true ∧ isOT y = true ∧ isAP x = true := by
  unfold isOT at h; simp only [Bool.and_eq_true] at h; exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2⟩
theorem isOT_phi {b g : T} (h : isOT (.phi b g) = true) : isOT b = true ∧ isOT g = true := by
  unfold isOT at h; simp only [Bool.and_eq_true] at h; exact ⟨h.1.1.1, h.1.1.2⟩
theorem isOT_zero : isOT .zero = true := by unfold isOT; rfl
theorem isOT_Om : isOT .Om = true := by unfold isOT; rfl
theorem isOT_I : isOT .I = true := by unfold isOT; rfl
theorem isOT_dag {t : T} (h : isOT (.dag t) = true) : isOT t = true ∧ stOrZero t = true := by
  unfold isOT at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
  rcases h with rfl | ⟨h1, h2⟩
  · exact ⟨isOT_zero, by simp [stOrZero]⟩
  · exact ⟨h1, by simp [stOrZero, h2]⟩

/-- The shape of a valid ψ-term. -/
theorem isOT_psi {p d x a : T} (h : isOT (.psi p d x a) = true) :
    isOT a = true ∧ isOT d = true ∧ isOT x = true ∧
    ((p = .Om ∧ d = .zero ∧ x = .zero) ∨ (p = .I ∧ d = .zero ∧ x = .zero) ∨
     ∃ s, p = .dag s ∧ isOT (.dag s) = true ∧ stOrZero s = true ∧
       (x = .zero → d = .zero) ∧ (x ≠ .zero → lt d .I = true ∧ lt x Isq = true)) := by
  cases p with
  | Om =>
    unfold isOT at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, ha⟩, -⟩ := h
    exact ⟨ha, isOT_zero, isOT_zero, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | I =>
    unfold isOT at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, ha⟩, -⟩ := h
    exact ⟨ha, isOT_zero, isOT_zero, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  | dag s =>
    unfold isOT at h; simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, ha⟩, hd⟩, hx⟩, -⟩, hif⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
    refine ⟨ha, hd, hx, Or.inr (Or.inr ⟨s, rfl, hs, (isOT_dag hs).2, fun e => ?_, fun e => ?_⟩)⟩
    · subst e; simpa using hif
    · rw [if_neg e] at hif; simpa using hif
  | _ => unfold isOT at h; simp at h

/-! ### Semantic validity and the hypotheses -/

/-- The closure-hull index of ψ^f_π(b). -/
noncomputable def ixT (b d x : T) : O := ix (ev b) (ev d) (ev x)

theorem jf_zero (d : O) : jf d 0 = 0 := by simp [jf]
theorem ix_zero (b : O) : ix b 0 0 = B * b := by simp [ix, jf]

def SVt : T → Prop
  | .psi .Om _ _ c => Hull (B * ev c) 0 (ev c)
  | .psi .I _ _ c => Hull (B * ev c) (psiI (ev c)) (ev c)
  | .psi (.dag s) d x c => Hull (B * ev c) (dg (ev s)) (dg (ev s)) ∧ Hull (B * ev c) (dg (ev s)) (ev c) ∧
      Hull (B * ev c) (dg (ev s)) (ev d) ∧ Hull (B * ev c) (dg (ev s)) (ev x) ∧
      ev d < II ∧ ev x < Q2 ∧ (ev x = 0 → ev d = 0)
  | _ => True

def VB (M : Nat) : Prop := ∀ z : T, sizeOf z ≤ M → isOT z = true → SVt z
def SB (M S : Nat) : Prop := ∀ u v : T, sizeOf u ≤ M → sizeOf v ≤ M → sizeOf u + sizeOf v < S →
  isOT u = true → isOT v = true → lt u v = true → ev u < ev v

macro "sz" : tactic => `(tactic| (simp (config := {failIfUnchanged := false}) only
  [T.add.sizeOf_spec, T.phi.sizeOf_spec, T.psi.sizeOf_spec, T.dag.sizeOf_spec,
   T.zero.sizeOf_spec, T.Om.sizeOf_spec, T.I.sizeOf_spec] at *; omega))

theorem Q2_pos : (0 : O) < Q2 := mul_pos II_pos II_pos

/-- Side conditions of a valid ψ-term. -/
theorem psi_side {M : Nat} (HV : VB M) {p d x b : T} (hx : isOT (.psi p d x b) = true)
    (hxM : sizeOf (T.psi p d x b) ≤ M) : ev d < II ∧ ev x < Q2 ∧ (ev x = 0 → ev d = 0) := by
  obtain ⟨-, -, -, hp⟩ := isOT_psi hx
  rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨s, rfl, -, -, -, -⟩
  · exact ⟨II_pos, Q2_pos, fun _ => rfl⟩
  · exact ⟨II_pos, Q2_pos, fun _ => rfl⟩
  · have hv := HV _ hxM hx; simp only [SVt] at hv; exact hv.2.2.2.2

/-! ### Hull closure, packaged -/

theorem hull_add {a β x y : O} (hx : Hull a β x) (hy : Hull a β y) : Hull a β (x + y) := by
  rw [Hull_eq] at *; exact .add hx hy
theorem hull_phi {a β x y : O} (hx : Hull a β x) (hy : Hull a β y) : Hull a β (veblen x y) := by
  rw [Hull_eq] at *; exact .phi hx hy
theorem hull_dag {a β x : O} (hx : Hull a β x) (h1 : x < II) (h2 : StC x) : Hull a β (dg x) := by
  rw [Hull_eq] at *; exact .dag hx h1 h2
theorem hull_psiO {a β b : O} (hb : B * b < a) (h1 : Hull a β b) (h2 : Hull (B * b) (psiOm b) b) :
    Hull a β (psiOm b) := by
  rw [Hull_eq] at h1 ⊢; exact .psiO hb h1 h2
theorem hull_psiI {a β b : O} (hb : B * b < a) (h1 : Hull a β b) (h2 : Hull (B * b) (psiI b) b) :
    Hull a β (psiI b) := by
  rw [Hull_eq] at h1 ⊢; exact .psiI hb h1 h2
theorem hull_psiS {a β b y d ξ : O} (hb : ix b d ξ < a) (hy : y < II) (h1 : Hull a β (dg y))
    (h2 : Hull a β b) (h3 : Hull a β d) (h4 : Hull a β ξ) (hd : d < II) (hξ : ξ < Q2)
    (h0 : ξ = 0 → d = 0)
    (n1 : Hull (B * b) (dg y) (dg y)) (n2 : Hull (B * b) (dg y) b) (n3 : Hull (B * b) (dg y) d)
    (n4 : Hull (B * b) (dg y) ξ) : Hull a β (psiS (dg y) b d ξ) := by
  obtain ⟨-, -, m1, m2, m3, m4⟩ := psiS_spec b y d ξ n1 n2 n3 n4
  rw [Hull_eq] at h1 h2 h3 h4 ⊢
  exact .psiS hb h1 ⟨y, hy, rfl⟩ h2 h3 h4 hd hξ h0 m1 m2 m3 m4

/-! ### Valid ψ-terms -/

theorem psi_facts {M : Nat} (HV : VB M) {p d x b : T} (hx : isOT (.psi p d x b) = true)
    (hxM : sizeOf (T.psi p d x b) ≤ M) :
    ev (.psi p d x b) < ev p ∧
      ∀ z, Hull (ixT b d x) (ev (.psi p d x b)) z → z < ev p → z < ev (.psi p d x b) := by
  obtain ⟨-, -, -, hp⟩ := isOT_psi hx
  have hv := HV _ hxM hx
  rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨s, rfl, -, -, -, -⟩
  · simp only [ixT, ev, ix_zero]; exact ⟨(psiOm_spec _).1, (psiOm_spec _).2⟩
  · simp only [ixT, ev, ix_zero]; exact ⟨(psiI_spec _).1, (psiI_spec _).2.2⟩
  · simp only [SVt] at hv
    obtain ⟨r1, r2, -⟩ := psiS_spec (ev b) (ev s) (ev d) (ev x) hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1
    exact ⟨r1, r2⟩

/-- A valid ψ^f_π(b) lies in C_A(D) as soon as ix(b,f) < A and π, b, fld(f) ∈ C_A(D). -/
theorem psi_into_hull {M : Nat} (HV : VB M) {p d x b : T} (hx : isOT (.psi p d x b) = true)
    (hxM : sizeOf (T.psi p d x b) ≤ M) {A D : O} (hbA : ixT b d x < A) (hpH : Hull A D (ev p))
    (hbH : Hull A D (ev b)) (hdH : Hull A D (ev d)) (hxH : Hull A D (ev x)) :
    Hull A D (ev (.psi p d x b)) := by
  obtain ⟨-, -, -, hp⟩ := isOT_psi hx
  have hv := HV _ hxM hx
  rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨s, rfl, -, hss, -, -⟩
  · simp only [SVt] at hv; simp only [ixT, ev, ix_zero] at hbA ⊢
    exact hull_psiO hbA hbH (Hull_mono le_rfl zero_le hv)
  · simp only [SVt] at hv; simp only [ixT, ev, ix_zero] at hbA ⊢
    exact hull_psiI hbA hbH hv
  · simp only [SVt] at hv
    obtain ⟨n1, n2, n3, n4, h5, h6, h7⟩ := hv
    exact hull_psiS hbA (ev_stOrZero s hss).2 hpH hbH hdH hxH h5 h6 h7 n1 n2 n3 n4

theorem ixT_lt {M : Nat} (HV : VB M) {p d x b : T} (hx : isOT (.psi p d x b) = true)
    (hxM : sizeOf (T.psi p d x b) ≤ M) {c : O} (h : ev b < c) : ixT b d x < B * c := by
  obtain ⟨h1, h2, -⟩ := psi_side HV hx hxM
  exact ix_lt_B h h1 h2

theorem isOT_psi_sub {p d x b : T} (h : isOT (.psi p d x b) = true) : isOT p = true := by
  obtain ⟨-, -, -, hp⟩ := isOT_psi h
  rcases hp with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨s, rfl, hs, -⟩
  · exact isOT_Om
  · exact isOT_I
  · exact hs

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
    obtain ⟨hu, hv⟩ := isOT_phi hx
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
  | psi p d y b ihp ihd ihy ihb =>
    intro δ a hxM hδM haM h1 h2 hx hδ ha h
    rw [Klt.eq_def] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    obtain ⟨hb, hd, hy, -⟩ := isOT_psi hx
    rcases h with h | ⟨⟨⟨⟨hba, hpK⟩, hbK⟩, hdK⟩, hyK⟩
    · exact hull_base (HS _ _ hxM hδM h1 hx hδ h)
    exact psi_into_hull HV hx hxM (ixT_lt HV hx hxM (HS _ _ (by sz) haM (by sz) hb ha hba))
      (ihp δ a (by sz) hδM haM (by sz) (by sz) (isOT_psi_sub hx) hδ ha hpK)
      (ihb δ a (by sz) hδM haM (by sz) (by sz) hb hδ ha hbK)
      (ihd δ a (by sz) hδM haM (by sz) (by sz) hd hδ ha hdK)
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
    obtain ⟨hu, hv⟩ := isOT_phi hx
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
  | psi p d y c ihp ihd ihy ihc =>
    intro hxM h1 hx
    obtain ⟨hcO, hdO, hyO, hp⟩ := isOT_psi hx
    rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨s, rfl, hs, hss, -, -⟩
    · refine ⟨fun _ => hull_base ?_, fun h => by simp [belowI] at h⟩
      exact (psiOm_spec _).1.trans (Om_lt_psiI _)
    · have hK : KI a (T.psi T.I .zero .zero c) = true →
          Hull (B * ev a) (psiI (ev a)) (ev (T.psi T.I .zero .zero c)) := by
        intro h
        simp only [KI, Bool.and_eq_true] at h
        have hv := HV _ hxM hx
        simp only [SVt] at hv
        have hlt := ixT_lt HV hx hxM (HS _ _ (by sz) haM (by sz) hcO ha h.1)
        simp only [ixT, ev, ix_zero] at hlt
        exact hull_psiI hlt
          ((ihc (by sz) (by sz) hcO).1 h.2) hv
      refine ⟨hK, fun h => ?_⟩
      have h' : KI a (T.psi T.I .zero .zero c) = true := by simpa [KI, belowI] using h
      exact (psiI_spec _).2.2 _ (hK h') (psiI_spec _).1
    · refine ⟨fun h => ?_, fun h => by simp [belowI] at h⟩
      simp only [KI, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨⟨⟨⟨h1', h2⟩, h5⟩, h6⟩, h7⟩
      · have e1 := (ihp (by sz) (by sz) hs).2 h
        exact hull_base ((psi_facts HV hx hxM).1.trans e1)
      · exact psi_into_hull HV hx hxM (ixT_lt HV hx hxM (HS _ _ (by sz) haM (by sz) hcO ha h1'))
          ((ihp (by sz) (by sz) hs).1 (by simpa [KI] using h2)) ((ihc (by sz) (by sz) hcO).1 h5)
          ((ihd (by sz) (by sz) hdO).1 h6) ((ihy (by sz) (by sz) hyO).1 h7)

#print axioms ki_hull

end Z2Consistency.F1.Sem
