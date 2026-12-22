/-
  Sem/KLemma.lean
  ===============
  Forward K-lemma:  K_δ(x) < a  ⇒  ⟦x⟧ ∈ C_⟦a⟧(⟦δ⟧)   (cf. Arai, Def. 3.31 / Lemma 3.24),
  for valid F₀ terms.  Everything is stated relative to size-capped hypotheses:
  `VB M`  (valid terms of size ≤ M are semantically valid, `SVt`) and
  `SB M S` (soundness for pairs of sizes ≤ M with size-sum < S); the final
  induction (`Sem/Final.lean`) supplies them.
-/
import Z2Consistency.Sem.Eval
import Z2Consistency.Lemma337Main

namespace Z2Consistency.Sem
open Cardinal Ordinal Z2Consistency.Core

/-- Soundness of the syntactic order for valid terms. -/
def Sound : Prop := ∀ x y : T, isOT x = true → isOT y = true → lt x y = true → ev x < ev y

/-- Semantic validity of the top ψ-node (the conditions of Def. 3.8.1(c),(d) that make
    the collapse land where the syntax says). -/
def SVt : T → Prop
  | .psi .Om c => Hull (ev c) 0 (ev c)
  | .psi .I c => Hull (ev c) (psiI (ev c)) (ev c)
  | .psi (.dag s) c => Hull (ev c) (dg (ev s)) (dg (ev s)) ∧ Hull (ev c) (dg (ev s)) (ev c)
  | _ => True

/-- Valid terms of size ≤ M are semantically valid. -/
def VB (M : Nat) : Prop := ∀ z : T, sizeOf z ≤ M → isOT z = true → SVt z

/-- Soundness for pairs of sizes ≤ M with size-sum < S. -/
def SB (M S : Nat) : Prop := ∀ u v : T, sizeOf u ≤ M → sizeOf v ≤ M → sizeOf u + sizeOf v < S →
  isOT u = true → isOT v = true → lt u v = true → ev u < ev v

/-- Size arithmetic on terms. -/
macro "sz" : tactic => `(tactic| (simp (config := {failIfUnchanged := false}) only
  [T.add.sizeOf_spec, T.phi.sizeOf_spec, T.psi.sizeOf_spec, T.dag.sizeOf_spec,
   T.zero.sizeOf_spec, T.Om.sizeOf_spec, T.I.sizeOf_spec] at *; omega))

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
theorem hull_psiI {a β b : O} (hb : b < a) (h1 : Hull a β b) (h2 : Hull b (psiI b) b) :
    Hull a β (psiI b) := by
  rw [Hull_eq] at h1 ⊢; exact .psiI hb h1 h2
theorem hull_psiS {a β b y : O} (hb : b < a) (hy : y < II) (h1 : Hull a β (dg y))
    (h2 : Hull a β b) (h3 : Hull b (dg y) (dg y)) (h4 : Hull b (dg y) b) :
    Hull a β (psiS (dg y) b) := by
  obtain ⟨-, -, h5, h6⟩ := psiS_spec b y h3 h4
  rw [Hull_eq] at h1 h2 ⊢; exact .psiS hb h1 ⟨y, hy, rfl⟩ h2 h5 h6

theorem zero_lt_II : (0 : O) < II :=
  Cardinal.ord_pos.2 (II_inacc.aleph0_lt.trans' Cardinal.aleph0_pos)

theorem isOT_zero : isOT T.zero = true := by unfold isOT; rfl

/-! ### Valid ψ-terms: below the subscript, hull points, and generated from their parts -/

theorem psi_facts {M : Nat} (HV : VB M) {p b : T} (hx : isOT (T.psi p b) = true)
    (hxM : sizeOf (T.psi p b) ≤ M) :
    ev (T.psi p b) < ev p ∧
      ∀ z, Hull (ev b) (ev (T.psi p b)) z → z < ev p → z < ev (T.psi p b) := by
  obtain ⟨-, hp⟩ := isOT_psi hx
  have hv := HV _ hxM hx
  rcases hp with rfl | rfl | ⟨s, rfl, -, -⟩
  · exact ⟨(psiOm_spec _).1, (psiOm_spec _).2⟩
  · exact ⟨(psiI_spec _).1, (psiI_spec _).2.2⟩
  · simp only [SVt] at hv
    obtain ⟨r1, r2, -, -⟩ := psiS_spec (ev b) (ev s) hv.1 hv.2
    exact ⟨r1, r2⟩

/-- A valid ψ_π(b) lies in C_A(D) as soon as b < A and π, b ∈ C_A(D). -/
theorem psi_into_hull {M : Nat} (HV : VB M) {p b : T} (hx : isOT (T.psi p b) = true)
    (hxM : sizeOf (T.psi p b) ≤ M) {A D : O} (hbA : ev b < A) (hpH : Hull A D (ev p))
    (hbH : Hull A D (ev b)) : Hull A D (ev (T.psi p b)) := by
  obtain ⟨-, hp⟩ := isOT_psi hx
  have hv := HV _ hxM hx
  rcases hp with rfl | rfl | ⟨s, rfl, -, hss⟩
  · simp only [SVt] at hv
    exact hull_psiO hbA hbH (Hull_mono le_rfl zero_le hv)
  · simp only [SVt] at hv
    exact hull_psiI hbA hbH hv
  · simp only [SVt] at hv
    exact hull_psiS hbA (ev_stOrZero s hss).2 hpH hbH hv.1 hv.2

/-! ### Forward K-lemma -/

theorem klt_hull {M S : Nat} (HV : VB M) (HS : SB M S) :
    ∀ x δ a : T, sizeOf x ≤ M → sizeOf δ ≤ M → sizeOf a ≤ M →
      sizeOf x + sizeOf δ < S → sizeOf x + sizeOf a < S →
      isOT x = true → isOT δ = true → isOT a = true → Klt δ x a = true →
      Hull (ev a) (ev δ) (ev x) := by
  intro x
  induction x with
  | zero => intros; exact hull_zero _ _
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
    · exact hull_dag (hull_zero _ _) zero_lt_II StC_zero
    · rw [Hull_eq]; exact .base (HS _ _ hxM hδM h1 hx hδ h)
    · exact hull_dag (iht δ a (by sz) hδM haM (by sz) (by sz) ht hδ ha h) hlt hc
  | psi p b ihp ihb =>
    intro δ a hxM hδM haM h1 h2 hx hδ ha h
    rw [Klt.eq_def] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    obtain ⟨hb, -⟩ := isOT_psi hx
    rcases h with h | ⟨⟨hba, hpK⟩, hbK⟩
    · rw [Hull_eq]; exact .base (HS _ _ hxM hδM h1 hx hδ h)
    have hpO : isOT p = true := by
      rcases (isOT_psi hx).2 with rfl | rfl | ⟨s, rfl, hs, -⟩
      · exact isOT_Om
      · exact isOT_I
      · exact hs
    exact psi_into_hull HV hx hxM (HS _ _ (by sz) haM (by sz) hb ha hba)
      (ihp δ a (by sz) hδM haM (by sz) (by sz) hpO hδ ha hpK)
      (ihb δ a (by sz) hδM haM (by sz) (by sz) hb hδ ha hbK)

#print axioms klt_hull

/-- The safe ψ_𝕀 test is sound:  KI a x ⇒ ⟦x⟧ ∈ C_⟦a⟧(ψ_𝕀⟦a⟧),  and
    belowI a x ⇒ ⟦x⟧ < ψ_𝕀⟦a⟧. -/
theorem ki_hull {M S : Nat} (HV : VB M) (HS : SB M S) {a : T} (ha : isOT a = true)
    (haM : sizeOf a ≤ M) : ∀ x : T, sizeOf x ≤ M → sizeOf x + sizeOf a < S → isOT x = true →
    (KI a x = true → Hull (ev a) (psiI (ev a)) (ev x)) ∧
    (belowI a x = true → ev x < psiI (ev a)) := by
  have hLSt := (psiI_spec (ev a)).2.1
  intro x
  induction x with
  | zero =>
    intros; exact ⟨fun _ => hull_zero _ _, fun _ => hLSt.1⟩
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
    · exact hull_dag (hull_zero _ _) zero_lt_II StC_zero
    · exact hull_base (below h)
    · exact hull_dag ((iht (by sz) (by sz) ht).1 h) hlt hc
  | psi p c ihp ihc =>
    intro hxM h1 hx
    obtain ⟨hcO, hp⟩ := isOT_psi hx
    rcases hp with rfl | rfl | ⟨s, rfl, hs, hss⟩
    · refine ⟨fun _ => hull_base ?_, fun h => by simp [belowI] at h⟩
      exact (psiOm_spec _).1.trans (Om_lt_psiI _)
    · have hK : KI a (T.psi T.I c) = true → Hull (ev a) (psiI (ev a)) (ev (T.psi T.I c)) := by
        intro h
        simp only [KI, Bool.and_eq_true] at h
        have hv := HV _ hxM hx
        simp only [SVt] at hv
        exact hull_psiI (HS _ _ (by sz) haM (by sz) hcO ha h.1) ((ihc (by sz) (by sz) hcO).1 h.2) hv
      refine ⟨hK, fun h => ?_⟩
      have h' : KI a (T.psi T.I c) = true := by simpa [KI, belowI] using h
      exact (psiI_spec _).2.2 _ (hK h') (psiI_spec _).1
    · refine ⟨fun h => ?_, fun h => by simp [belowI] at h⟩
      simp only [KI, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨⟨h1', h2⟩, h5⟩
      · have e1 := (ihp (by sz) (by sz) hs).2 h
        exact hull_base ((psi_facts HV hx hxM).1.trans e1)
      · exact psi_into_hull HV hx hxM (HS _ _ (by sz) haM (by sz) hcO ha h1')
          ((ihp (by sz) (by sz) hs).1 (by simpa [KI] using h2)) ((ihc (by sz) (by sz) hcO).1 h5)

#print axioms ki_hull

/-! ### Soundness of clauses 5(a) and 5(b) -/

/-- 5(a): π ≤ ψ_κ(a) ⇒ ψ_π(b) < ψ_κ(a). -/
theorem sound_5a {M S : Nat} (HV : VB M) (HS : SB M S) {p b q a : T}
    (hx : isOT (T.psi p b) = true) (hy : isOT (T.psi q a) = true) (hp : isOT p = true)
    (hxM : sizeOf (T.psi p b) ≤ M) (hyM : sizeOf (T.psi q a) ≤ M)
    (hS : sizeOf (T.psi p b) + sizeOf (T.psi q a) ≤ S)
    (h : p = T.psi q a ∨ lt p (T.psi q a) = true) : ev (T.psi p b) < ev (T.psi q a) := by
  have h1 := (psi_facts HV hx hxM).1
  rcases h with rfl | h
  · exact h1
  · exact h1.trans (HS _ _ (by sz) hyM (by sz) hp hy h)

/-- 5(b): b < a, ψ_π(b) < κ and K_{ψ_κ(a)}({π, b}) < a ⇒ ψ_π(b) < ψ_κ(a). -/
theorem sound_5b {M S : Nat} (HV : VB M) (HS : SB M S) {p b q a : T}
    (hx : isOT (T.psi p b) = true) (hy : isOT (T.psi q a) = true) (hp : isOT p = true)
    (hq : isOT q = true) (hb : isOT b = true) (ha : isOT a = true)
    (hxM : sizeOf (T.psi p b) ≤ M) (hyM : sizeOf (T.psi q a) ≤ M)
    (hS : sizeOf (T.psi p b) + sizeOf (T.psi q a) ≤ S)
    (h1 : lt b a = true) (h2 : lt (T.psi p b) q = true)
    (h3 : Klt (T.psi q a) p a = true) (h4 : Klt (T.psi q a) b a = true) :
    ev (T.psi p b) < ev (T.psi q a) := by
  have hH := psi_into_hull HV hx hxM (HS _ _ (by sz) (by sz) (by sz) hb ha h1)
    (klt_hull HV HS _ _ _ (by sz) hyM (by sz) (by sz) (by sz) hp hy ha h3)
    (klt_hull HV HS _ _ _ (by sz) hyM (by sz) (by sz) (by sz) hb hy ha h4)
  exact (psi_facts HV hy hyM).2 _ hH (HS _ _ hxM (by sz) (by sz) hx hq h2)

#print axioms sound_5b

end Z2Consistency.Sem
