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
    · -- ψ_Ω(b): validity gives K_{ψΩ b}(b) < b
      have hv : Klt (T.psi T.Om b) b b = true := by
        unfold isOT at hx; simp only [Bool.and_eq_true] at hx; exact hx.2
      exact hull_psiO hba' hbH (ihb _ _ hb hx hb hv)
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
