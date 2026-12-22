/-
  Sem/KLemma.lean
  ===============
  Forward K-lemma:  K_δ(x) < a  ⇒  ⟦x⟧ ∈ C_⟦a⟧(⟦δ⟧)   (cf. Arai, Def. 3.31 / Lemma 3.24),
  for valid F₀ terms, relative to soundness of the order (`Sound`).
-/
import Z2Consistency.Sem.Eval
import Z2Consistency.Lemma337Main

namespace Z2Consistency.Sem
open Cardinal Ordinal Z2Consistency.Core

/-- Soundness of the syntactic order for valid terms. -/
def Sound : Prop := ∀ x y : T, isOT x = true → isOT y = true → lt x y = true → ev x < ev y

/-! ### Hull closure, packaged -/

theorem hull_add {a β x y : O} (hx : Hull a β x) (hy : Hull a β y) : Hull a β (x + y) := by
  rw [Hull_eq] at *; exact .add hx hy
theorem hull_phi {a β x y : O} (hx : Hull a β x) (hy : Hull a β y) : Hull a β (veblen x y) := by
  rw [Hull_eq] at *; exact .phi hx hy
theorem hull_dag {a β x : O} (hx : Hull a β x) (h1 : x < II) (h2 : StC x) : Hull a β (dg x) := by
  rw [Hull_eq] at *; exact .dag hx h1 h2
theorem hull_psiO {a β b : O} (hb : b < a) (h1 : Hull a β b) (h2 : Hull b (psiOm b) b) :
    Hull a β (psiOm b) := by
  rw [Hull_eq] at h1 ⊢; exact .psiO hb h1 h2
theorem hull_psiI {a β b : O} (hb : b < a) (h1 : Hull a β b) : Hull a β (psiI b) := by
  rw [Hull_eq] at h1 ⊢; exact .psiI hb h1
theorem hull_psiS {a β b y : O} (hb : b < a) (hy : y < II) (h1 : Hull a β (dg y))
    (h2 : Hull a β b) (h3 : Hull b (dg y) (dg y)) (h4 : Hull b (dg y) b) :
    Hull a β (psiS (dg y) b) := by
  obtain ⟨-, -, h5, h6⟩ := psiS_spec b y h3 h4
  rw [Hull_eq] at h1 h2 ⊢; exact .psiS hb h1 ⟨y, hy, rfl⟩ h2 h5 h6

theorem zero_lt_II : (0 : O) < II :=
  Cardinal.ord_pos.2 (II_inacc.aleph0_lt.trans' Cardinal.aleph0_pos)

/-! ### Forward K-lemma -/

theorem klt_hull (HS : Sound) :
    ∀ x δ a : T, isOT x = true → isOT δ = true → isOT a = true → Klt δ x a = true →
      Hull (ev a) (ev δ) (ev x) := by
  intro x
  induction x with
  | zero => intros; exact hull_zero _ _
  | Om => intros; exact hull_om _ _
  | I => intros; exact hull_ii _ _
  | add u v ihu ihv =>
    intro δ a hx hδ ha h
    rw [Klt.eq_def] at h; simp only [Bool.and_eq_true] at h
    obtain ⟨hu, hv, -⟩ := isOT_add hx
    exact hull_add (ihu δ a hu hδ ha h.1) (ihv δ a hv hδ ha h.2)
  | phi u v ihu ihv =>
    intro δ a hx hδ ha h
    rw [Klt.eq_def] at h; simp only [Bool.and_eq_true] at h
    obtain ⟨hu, hv⟩ := isOT_phi hx
    exact hull_phi (ihu δ a hu hδ ha h.1) (ihv δ a hv hδ ha h.2)
  | dag t iht =>
    intro δ a hx hδ ha h
    rw [Klt.eq_def] at h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨ht, hst⟩ := isOT_dag hx
    obtain ⟨hc, hlt⟩ := ev_stOrZero t hst
    rcases h with (rfl | h) | h
    · exact hull_dag (hull_zero _ _) zero_lt_II StC_zero
    · rw [Hull_eq]; exact .base (HS _ _ hx hδ h)
    · exact hull_dag (iht δ a ht hδ ha h) hlt hc
  | psi p b ihp ihb =>
    intro δ a hx hδ ha h
    rw [Klt.eq_def] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    obtain ⟨hb, hp⟩ := isOT_psi hx
    rcases h with h | ⟨⟨hba, hpK⟩, hbK⟩
    · rw [Hull_eq]; exact .base (HS _ _ hx hδ h)
    have hba' := HS _ _ hb ha hba
    have hbH := ihb δ a hb hδ ha hbK
    rcases hp with rfl | rfl | ⟨s, rfl, hs, hss⟩
    · -- ψ_Ω(b): validity gives K(b) < b (unfiltered), so b ∈ C_b(0) ⊆ C_b(ψ_Ω b)
      have hv : Klt T.zero b b = true := by
        unfold isOT at hx; simp only [Bool.and_eq_true] at hx; exact hx.2
      have h0 := ihb _ _ hb (by unfold isOT; rfl) hb hv
      exact hull_psiO hba' hbH (Hull_mono le_rfl zero_le h0)
    · exact hull_psiI hba' hbH
    · have hv := hx
      unfold isOT at hv; simp only [Bool.and_eq_true] at hv
      obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hK1⟩, hK2⟩, -⟩ := hv
      obtain ⟨hc, hlt⟩ := ev_stOrZero s hss
      have hpH := ihp δ a hs hδ ha hpK
      have h3 := ihp _ _ hs hs hb hK1
      have h4 := ihb _ _ hb hs hb hK2
      exact hull_psiS hba' hlt hpH hbH h3 h4

#print axioms klt_hull

theorem isOT_zero : isOT T.zero = true := by unfold isOT; rfl

/-- The safe ψ_𝕀 test is sound:  KI a x ⇒ ⟦x⟧ ∈ C_⟦a⟧(ψ_𝕀⟦a⟧),  and
    belowI a x ⇒ ⟦x⟧ < ψ_𝕀⟦a⟧. -/
theorem ki_hull (HS : Sound) {a : T} (ha : isOT a = true) : ∀ x : T, isOT x = true →
    (KI a x = true → Hull (ev a) (psiI (ev a)) (ev x)) ∧
    (belowI a x = true → ev x < psiI (ev a)) := by
  have hLSt := (psiI_spec (ev a)).2.1
  intro x
  induction x with
  | zero =>
    intro _; exact ⟨fun _ => hull_zero _ _, fun _ => hLSt.1⟩
  | Om => intro _; exact ⟨fun _ => hull_om _ _, fun h => by simp [belowI] at h⟩
  | I => intro _; exact ⟨fun _ => hull_ii _ _, fun h => by simp [belowI] at h⟩
  | add u v ihu ihv =>
    intro hx
    obtain ⟨hu, hv, -⟩ := isOT_add hx
    refine ⟨fun h => ?_, fun h => by simp [belowI] at h⟩
    simp only [KI, Bool.and_eq_true] at h
    exact hull_add ((ihu hu).1 h.1) ((ihv hv).1 h.2)
  | phi u v ihu ihv =>
    intro hx
    obtain ⟨hu, hv⟩ := isOT_phi hx
    refine ⟨fun h => ?_, fun h => by simp [belowI] at h⟩
    simp only [KI, Bool.and_eq_true] at h
    exact hull_phi ((ihu hu).1 h.1) ((ihv hv).1 h.2)
  | dag t iht =>
    intro hx
    obtain ⟨ht, hst⟩ := isOT_dag hx
    obtain ⟨hc, hlt⟩ := ev_stOrZero t hst
    have below : belowI a (T.dag t) = true → ev (T.dag t) < psiI (ev a) := by
      intro h
      simp only [belowI] at h
      exact hLSt.2 _ ((iht ht).2 h)
    refine ⟨fun h => ?_, below⟩
    simp only [KI, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (rfl | h) | h
    · exact hull_dag (hull_zero _ _) zero_lt_II StC_zero
    · exact hull_base (below h)
    · exact hull_dag ((iht ht).1 h) hlt hc
  | psi p c ihp ihc =>
    intro hx
    obtain ⟨hcO, hp⟩ := isOT_psi hx
    rcases hp with rfl | rfl | ⟨s, rfl, hs, hss⟩
    · refine ⟨fun _ => hull_base ?_, fun h => by simp [belowI] at h⟩
      exact (psiOm_spec _).1.trans (Om_lt_psiI _)
    · have hK : KI a (T.psi T.I c) = true → Hull (ev a) (psiI (ev a)) (ev (T.psi T.I c)) := by
        intro h
        simp only [KI, Bool.and_eq_true] at h
        exact hull_psiI (HS _ _ hcO ha h.1) ((ihc hcO).1 h.2)
      refine ⟨hK, fun h => ?_⟩
      have h' : KI a (T.psi T.I c) = true := by simpa [KI, belowI] using h
      exact (psiI_spec _).2.2 _ (hK h') (psiI_spec _).1
    · refine ⟨fun h => ?_, fun h => by simp [belowI] at h⟩
      simp only [KI, Bool.or_eq_true, Bool.and_eq_true] at h
      have hv := hx
      unfold isOT at hv; simp only [Bool.and_eq_true] at hv
      obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hK1⟩, hK2⟩, -⟩ := hv
      obtain ⟨hc, hlt⟩ := ev_stOrZero s hss
      have h3 := klt_hull HS _ _ _ hs hs hcO hK1
      have h4 := klt_hull HS _ _ _ hcO hs hcO hK2
      rcases h with h | ⟨⟨h1, h2⟩, h5⟩
      · have e1 := (ihp hs).2 h
        obtain ⟨r1, -, -, -⟩ := psiS_spec (ev c) (ev s) h3 h4
        exact hull_base (r1.trans e1)
      · exact hull_psiS (HS _ _ hcO ha h1) hlt ((ihp hs).1 (by simpa [KI] using h2))
          ((ihc hcO).1 h5) h3 h4

#print axioms ki_hull

/-! ### Valid ψ-terms: below the subscript, and hull points -/

theorem psi_facts (HS : Sound) {p b : T} (hx : isOT (T.psi p b) = true) :
    ev (T.psi p b) < ev p ∧
      ∀ z, Hull (ev b) (ev (T.psi p b)) z → z < ev p → z < ev (T.psi p b) := by
  obtain ⟨hb, hp⟩ := isOT_psi hx
  rcases hp with rfl | rfl | ⟨s, rfl, hs, hss⟩
  · exact ⟨(psiOm_spec _).1, (psiOm_spec _).2⟩
  · exact ⟨(psiI_spec _).1, (psiI_spec _).2.2⟩
  · have hv := hx
    unfold isOT at hv; simp only [Bool.and_eq_true] at hv
    obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hK1⟩, hK2⟩, -⟩ := hv
    have h3 := klt_hull HS _ _ _ hs hs hb hK1
    have h4 := klt_hull HS _ _ _ hb hs hb hK2
    obtain ⟨r1, r2, -, -⟩ := psiS_spec (ev b) (ev s) h3 h4
    exact ⟨r1, r2⟩

/-! ### Soundness of clauses 5(a) and 5(b) -/

/-- 5(a): π ≤ ψ_κ(a) ⇒ ψ_π(b) < ψ_κ(a). -/
theorem sound_5a (HS : Sound) {p b q a : T} (hx : isOT (T.psi p b) = true)
    (hy : isOT (T.psi q a) = true) (hp : isOT p = true)
    (h : p = T.psi q a ∨ lt p (T.psi q a) = true) : ev (T.psi p b) < ev (T.psi q a) := by
  have h1 := (psi_facts HS hx).1
  rcases h with rfl | h
  · exact h1
  · exact h1.trans (HS _ _ hp hy h)

/-- 5(b): b < a, ψ_π(b) < κ and K_{ψ_κ(a)}({π, b}) < a ⇒ ψ_π(b) < ψ_κ(a). -/
theorem sound_5b (HS : Sound) {p b q a : T} (hx : isOT (T.psi p b) = true)
    (hy : isOT (T.psi q a) = true) (hq : isOT q = true) (ha : isOT a = true)
    (h1 : lt b a = true) (h2 : lt (T.psi p b) q = true)
    (h3 : Klt (T.psi q a) p a = true) (h4 : Klt (T.psi q a) b a = true) :
    ev (T.psi p b) < ev (T.psi q a) := by
  have hK : Klt (T.psi q a) (T.psi p b) a = true := by
    rw [Klt.eq_def]; simp [h1, h3, h4]
  have hH := klt_hull HS _ _ _ hx hy ha hK
  exact (psi_facts HS hy).2 _ hH (HS _ _ hx hq h2)

#print axioms sound_5b

end Z2Consistency.Sem
