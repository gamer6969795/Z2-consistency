/-
  F1/Sem/Inversion.lean
  =====================
  Purely semantic facts for F₀⁺: injectivity of the collapses on normal-form data and
  generation inversion for †, ψ, φ and sums.
-/
import Z2Consistency.F1.Sem.KLemma
import Z2Consistency.Sem.Converse

namespace Z2Consistency.F1.Sem
set_option linter.all false
open Cardinal Ordinal Z2Consistency.F1
open Z2Consistency.Sem (O Om II dg dgC StC IsLSt StC_zero StC_dg dg_lt_II zero_lt_II Om_lt_dg Om_lt_II
  lt_dg dg_inj exists_StC aleph0_lt_dgC veblen_lt_ord II_inacc dg_principal eq_of_add_eq_dg eq_of_veblen_eq_dg dg_le_of_lt
  dg_le_StC eq_of_add_eq_crit eq_of_veblen_eq_crit principal_mul_omega0 principal_mul_omega0_le
  decomp_unique decomp_exists decomp_principal hullpt_principal ord_principal)

theorem psiI_ne_dg (b x : O) : psiI b ≠ dg x := by
  intro h
  rcases lt_or_ge x (psiI b) with hx | hx
  · exact ((psiI_spec b).2.1.2 x hx).ne h.symm
  · exact (hx.trans_lt (lt_dg x)).ne' h.symm

/-! ### Normal-form data for ψ^f_S -/

structure NFS (π b d ξ : O) : Prop where
  np : Hull (B * b) (psiS π b d ξ) π
  nb : Hull (B * b) (psiS π b d ξ) b
  nd : Hull (B * b) (psiS π b d ξ) d
  nx : Hull (B * b) (psiS π b d ξ) ξ
  hd : d < II
  hx : ξ < Q2
  h0 : ξ = 0 → d = 0

theorem psiS_le (π b d ξ : O) : psiS π b d ξ ≤ π := csInf_le' (Or.inl rfl)

theorem NFS_spec {y b d ξ : O} (h : NFS (dg y) b d ξ) : psiS (dg y) b d ξ < dg y ∧
    (∀ x, Hull (ix b d ξ) (psiS (dg y) b d ξ) x → x < dg y → x < psiS (dg y) b d ξ) := by
  have m := psiS_le (dg y) b d ξ
  obtain ⟨r1, r2, -⟩ := psiS_spec b y d ξ (Hull_mono le_rfl m h.np) (Hull_mono le_rfl m h.nb)
    (Hull_mono le_rfl m h.nd) (Hull_mono le_rfl m h.nx)
  exact ⟨r1, r2⟩

theorem psiS_ne_dg {y b d ξ x : O} (h : NFS (dg y) b d ξ) (hx : StC x) (hxI : x < II) :
    psiS (dg y) b d ξ ≠ dg x := by
  intro e
  obtain ⟨r1, r2⟩ := NFS_spec h
  have hxk : x < psiS (dg y) b d ξ := e ▸ lt_dg x
  have := r2 (dg x) (hull_dag (hull_base hxk) hxI hx) (e ▸ r1)
  exact this.ne e.symm

theorem gen_dg_inv {a β z : O} (h : Gen a (fun b _ => Hull b) β z) :
    ∀ x, z = dg x → StC x → x < II → z < β ∨ Gen a (fun b _ => Hull b) β x := by
  induction h with
  | base hz => exact fun _ _ _ _ => Or.inl hz
  | zero => intro x hx; exact absurd hx (zero_le.trans_lt (Om_lt_dg x)).ne
  | om => intro x hx; exact absurd hx (Om_lt_dg x).ne
  | ii => intro x hx _ hxI; exact absurd hx (dg_lt_II hxI).ne'
  | add _ _ ih1 ih2 =>
    intro x hx hc hxI
    rcases eq_of_add_eq_dg hx with h | h
    · rcases ih1 x h hc hxI with h' | h'
      · exact Or.inl (by rw [hx, ← h]; exact h')
      · exact Or.inr h'
    · rcases ih2 x h hc hxI with h' | h'
      · exact Or.inl (by rw [hx, ← h]; exact h')
      · exact Or.inr h'
  | phi _ _ ih1 ih2 =>
    intro x hx hc hxI
    rcases eq_of_veblen_eq_dg hx with h | h
    · rcases ih1 x h hc hxI with h' | h'
      · exact Or.inl (by rw [hx, ← h]; exact h')
      · exact Or.inr h'
    · rcases ih2 x h hc hxI with h' | h'
      · exact Or.inl (by rw [hx, ← h]; exact h')
      · exact Or.inr h'
  | dag hg hyI hyc _ =>
    intro x hx hc _
    rw [dg_inj hyc hc hx] at hg
    exact Or.inr hg
  | psiO hb _ _ _ =>
    intro x hx
    exact absurd hx (((psiOm_spec _).1).trans (Om_lt_dg x)).ne
  | psiI hb _ _ _ =>
    intro x hx
    exact absurd hx (psiI_ne_dg _ x)
  | @psiS π b d ξ hb _ hS _ _ _ hd hξ h0 n1 n2 n3 n4 _ _ _ _ =>
    intro x hx hc hxI
    obtain ⟨y, -, rfl⟩ := hS
    exact absurd hx (psiS_ne_dg (h := ⟨n1, n2, n3, n4, hd, hξ, h0⟩) hc hxI)

theorem hull_dg_inv {a β x : O} (h : Hull a β (dg x)) (hc : StC x) (hxI : x < II) :
    dg x < β ∨ Hull a β x := by
  rw [Hull_eq] at h ⊢; exact gen_dg_inv h x rfl hc hxI

theorem B_pos : (0 : O) < B := mul_pos (mul_pos II_pos II_pos) II_pos
theorem B_lt {b c : O} : B * b < B * c ↔ b < c := mul_lt_mul_iff_right₀ B_pos

theorem psiOm_inj {b c : O} (hb : Hull (B * b) (psiOm b) b) (hc : Hull (B * c) (psiOm c) c)
    (e : psiOm b = psiOm c) : b = c := by
  have key : ∀ {b c : O}, Hull (B * b) (psiOm b) b → psiOm b = psiOm c → ¬ b < c := by
    intro b c hb e h
    have : Hull (B * c) (psiOm c) (psiOm b) :=
      hull_psiO (B_lt.2 h) (Hull_mono (B_lt.2 h).le e.le hb) hb
    have := (psiOm_spec c).2 _ this (psiOm_spec b).1
    exact (_root_.lt_irrefl _) (e ▸ this)
  rcases lt_trichotomy b c with h | h | h
  · exact absurd h (key hb e)
  · exact h
  · exact absurd h (key hc e.symm)

theorem psiI_inj {b c : O} (hb : Hull (B * b) (psiI b) b) (hc : Hull (B * c) (psiI c) c)
    (e : psiI b = psiI c) : b = c := by
  have key : ∀ {b c : O}, Hull (B * b) (psiI b) b → psiI b = psiI c → ¬ b < c := by
    intro b c hb e h
    have : Hull (B * c) (psiI c) (psiI b) :=
      hull_psiI (B_lt.2 h) (Hull_mono (B_lt.2 h).le e.le hb) hb
    have := (psiI_spec c).2.2 _ this (psiI_spec b).1
    exact (_root_.lt_irrefl _) (e ▸ this)
  rcases lt_trichotomy b c with h | h | h
  · exact absurd h (key hb e)
  · exact h
  · exact absurd h (key hc e.symm)

/-- Lexicographic order on one-point functions. -/
def flex (d ξ e η : O) : Prop := (ξ = 0 ∧ η ≠ 0) ∨ (ξ ≠ 0 ∧ η ≠ 0 ∧ (d < e ∨ (d = e ∧ ξ < η)))
theorem flex_tri {d ξ e η : O} (h : ξ = 0 → d = 0) (h' : η = 0 → e = 0) :
    flex d ξ e η ∨ (d = e ∧ ξ = η) ∨ flex e η d ξ := by
  by_cases a : ξ = 0 <;> by_cases b : η = 0
  · exact Or.inr (Or.inl ⟨by rw [h a, h' b], by rw [a, b]⟩)
  · exact Or.inl (Or.inl ⟨a, b⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b, a⟩))
  · rcases lt_trichotomy d e with g | g | g
    · exact Or.inl (Or.inr ⟨a, b, Or.inl g⟩)
    · rcases lt_trichotomy ξ η with k | k | k
      · exact Or.inl (Or.inr ⟨a, b, Or.inr ⟨g, k⟩⟩)
      · exact Or.inr (Or.inl ⟨g, k⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨b, a, Or.inr ⟨g.symm, k⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨b, a, Or.inl g⟩))
theorem jf_of_flex {d ξ e η : O} (hξ : ξ < Q2) (h : flex d ξ e η) : jf d ξ < jf e η := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact jf_lt_jf hξ h2 (Or.inl h1)
  · exact jf_lt_jf hξ h2 (Or.inr ⟨h1, h3⟩)
theorem flex_iff {d ξ e η : O} (hξ : ξ < Q2) (hη : η < Q2) (h : ξ = 0 → d = 0) (h' : η = 0 → e = 0) :
    flex d ξ e η ↔ jf d ξ < jf e η := by
  refine ⟨jf_of_flex hξ, fun l => ?_⟩
  rcases flex_tri h h' with g | ⟨rfl, rfl⟩ | g
  · exact g
  · exact absurd l (_root_.lt_irrefl _)
  · exact absurd l (jf_of_flex hη g).not_gt

theorem psiS_inj {y b d ξ c e η : O} (hy : y < II) (hb : NFS (dg y) b d ξ) (hc : NFS (dg y) c e η)
    (E : psiS (dg y) b d ξ = psiS (dg y) c e η) : b = c ∧ d = e ∧ ξ = η := by
  have key : ∀ {b d ξ c e η : O}, NFS (dg y) b d ξ → NFS (dg y) c e η →
      psiS (dg y) b d ξ = psiS (dg y) c e η → ¬ ix b d ξ < ix c e η := by
    intro b d ξ c e η hb hc E h
    have m1 := (B_le_ix b d ξ).trans h.le
    have hmem : Hull (ix c e η) (psiS (dg y) c e η) (psiS (dg y) b d ξ) := by
      have a1 := Hull_mono (B_le_ix c e η) le_rfl hc.np
      have a2 := Hull_mono m1 E.le hb.nb
      have a3 := Hull_mono m1 E.le hb.nd
      have a4 := Hull_mono m1 E.le hb.nx
      rw [Hull_eq] at a1 a2 a3 a4 ⊢
      exact .psiS h a1 ⟨y, hy, rfl⟩ a2 a3 a4 hb.hd hb.hx hb.h0 hb.np hb.nb hb.nd hb.nx
    have := (NFS_spec hc).2 _ hmem (NFS_spec hb).1
    exact (_root_.lt_irrefl _) (E ▸ this)
  have k1 := key hb hc E
  have k2 := key hc hb E.symm
  rcases lt_trichotomy b c with h | rfl | h
  · exact absurd ((ix_lt_B h hb.hd hb.hx).trans_le (B_le_ix c e η)) k1
  · rcases flex_tri hb.h0 hc.h0 with g | ⟨g1, g2⟩ | g
    · exact absurd ((add_lt_add_iff_left _).2 (jf_of_flex hb.hx g)) k1
    · exact ⟨rfl, g1, g2⟩
    · exact absurd ((add_lt_add_iff_left _).2 (jf_of_flex hc.hx g)) k2
  · exact absurd ((ix_lt_B h hc.hd hc.hx).trans_le (B_le_ix b d ξ)) k2

theorem base_lt_psiS' {c b d ξ : O} (hc : StC c) (hcI : c < II) (h : NFS (dg c) b d ξ) :
    c < psiS (dg c) b d ξ := by
  obtain ⟨r1, r2⟩ := NFS_spec h
  rcases hull_dg_inv h.np hc hcI with h' | h'
  · exact absurd (h'.trans r1) (_root_.lt_irrefl _)
  · exact r2 _ (Hull_mono (B_le_ix _ _ _) le_rfl h') (lt_dg _)

theorem psiS_sub_eq {c c' b b' d d' ξ ξ' : O} (hc : StC c) (hc' : StC c') (hcI : c < II)
    (hc'I : c' < II) (h : NFS (dg c) b d ξ) (h' : NFS (dg c') b' d' ξ')
    (e : psiS (dg c) b d ξ = psiS (dg c') b' d' ξ') : c = c' := by
  have l1 := base_lt_psiS' hc hcI h
  have u1 := (NFS_spec h).1
  have l2 := base_lt_psiS' hc' hc'I h'
  have u2 := (NFS_spec h').1
  rcases lt_trichotomy c c' with hlt | heq | hlt
  · exact absurd (u1.trans_le (dg_le_StC hc' hlt)) (not_lt.2 (e ▸ l2.le))
  · exact heq
  · exact absurd (u2.trans_le (dg_le_StC hc hlt)) (not_lt.2 (e ▸ l1.le))

theorem psiI_ne_psiS {c b b' d ξ : O} (hc : StC c) (hcI : c < II) (h : NFS (dg c) b' d ξ) :
    psiI b ≠ psiS (dg c) b' d ξ := by
  intro e
  have l := base_lt_psiS' hc hcI h
  have u := (NFS_spec h).1
  rw [← e] at l u
  exact (_root_.lt_irrefl _) (u.trans ((psiI_spec b).2.1.2 _ l))

theorem Om_lt_psiS' {y b d ξ : O} (h : NFS (dg y) b d ξ) : Om < psiS (dg y) b d ξ :=
  (NFS_spec h).2 _ (hull_om _ _) (Om_lt_dg y)

/-! ### ψ-inversion -/

theorem gen_psi_inv {A D κ bv pv dv xv iv : O}
    (g0 : 0 < κ) (gO : κ ≠ Om) (gI : κ < II)
    (gA : ∀ u v, u < κ → v < κ → u + v < κ) (gV : ∀ u v, u < κ → v < κ → veblen u v < κ)
    (gD : ∀ x, StC x → x < II → dg x ≠ κ)
    (fO : ∀ b', Hull (B * b') (psiOm b') b' → psiOm b' = κ → b' = bv ∧ pv = Om ∧ dv = 0 ∧ xv = 0 ∧ iv = B * bv)
    (fI : ∀ b', Hull (B * b') (psiI b') b' → psiI b' = κ → b' = bv ∧ pv = II ∧ dv = 0 ∧ xv = 0 ∧ iv = B * bv)
    (fS : ∀ y b' d' x', y < II → NFS (dg y) b' d' x' → psiS (dg y) b' d' x' = κ →
      b' = bv ∧ dg y = pv ∧ d' = dv ∧ x' = xv ∧ iv = ix b' d' x')
    {z : O} (h : Gen A (fun b _ => Hull b) D z) :
    z = κ → ¬ z < D → iv < A ∧ Gen A (fun b _ => Hull b) D bv ∧ Gen A (fun b _ => Hull b) D pv ∧
      Gen A (fun b _ => Hull b) D dv ∧ Gen A (fun b _ => Hull b) D xv := by
  induction h with
  | base hz => intro _ hn; exact absurd hz hn
  | zero => intro e; exact absurd e g0.ne
  | om => intro e; exact absurd e.symm gO
  | ii => intro e; exact absurd (e ▸ gI) (_root_.lt_irrefl _)
  | add _ _ ih1 ih2 =>
    intro e hn
    rcases eq_of_add_eq_crit gA e with h | h
    · exact ih1 h (by rw [h, ← e]; exact hn)
    · exact ih2 h (by rw [h, ← e]; exact hn)
  | phi _ _ ih1 ih2 =>
    intro e hn
    rcases eq_of_veblen_eq_crit gV e with h | h
    · exact ih1 h (by rw [h, ← e]; exact hn)
    · exact ih2 h (by rw [h, ← e]; exact hn)
  | dag _ hxI hc _ => intro e; exact absurd e (gD _ hc hxI)
  | @psiO b' hb hg h2 _ =>
    intro e _
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := fO b' h2 e
    exact ⟨hb, hg, .om, .zero, .zero⟩
  | @psiI b' hb hg h2 _ =>
    intro e _
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := fI b' h2 e
    exact ⟨hb, hg, .ii, .zero, .zero⟩
  | @psiS π b' d' x' hb g1 hS g2 g3 g4 hd hξ h0 n1 n2 n3 n4 _ _ _ _ =>
    intro e _
    obtain ⟨y, hy, rfl⟩ := hS
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := fS y b' d' x' hy ⟨n1, n2, n3, n4, hd, hξ, h0⟩ e
    exact ⟨hb, g2, g1, g3, g4⟩

theorem psiOm_closed (b : O) {u v : O} (hu : u < psiOm b) (hv : v < psiOm b) :
    u + v < psiOm b ∧ veblen u v < psiOm b :=
  closed_of_hullpt aleph0_lt_aleph1 (psiOm_spec b).1.le (psiOm_spec b).2 hu hv
theorem psiI_closed (b : O) {u v : O} (hu : u < psiI b) (hv : v < psiI b) :
    u + v < psiI b ∧ veblen u v < psiI b :=
  closed_of_hullpt II_inacc.aleph0_lt (psiI_spec b).1.le (psiI_spec b).2.2 hu hv
theorem psiS_closed {y b d ξ : O} (h : NFS (dg y) b d ξ) {u v : O}
    (hu : u < psiS (dg y) b d ξ) (hv : v < psiS (dg y) b d ξ) :
    u + v < psiS (dg y) b d ξ ∧ veblen u v < psiS (dg y) b d ξ :=
  closed_of_hullpt (aleph0_lt_dgC y) (NFS_spec h).1.le (NFS_spec h).2 hu hv

theorem hullpt_principal' {a κ π : O} (hπ : IsPrincipal (· + ·) π) (hκ : κ ≤ π)
    (hcl : ∀ x, Hull a κ x → x < π → x < κ) : IsPrincipal (· + ·) κ := by
  intro u v hu hv
  exact hcl _ (hull_add (hull_base hu) (hull_base hv)) (hπ (hu.trans_le hκ) (hv.trans_le hκ))

theorem NFS_of_SVt {s d x b : T} (h : SVt (.psi (.dag s) d x b)) :
    NFS (dg (ev s)) (ev b) (ev d) (ev x) := by
  simp only [SVt] at h
  obtain ⟨n1, n2, n3, n4, h5, h6, h7⟩ := h
  obtain ⟨-, -, m1, m2, m3, m4⟩ := psiS_spec _ _ _ _ n1 n2 n3 n4
  exact ⟨m1, m2, m3, m4, h5, h6, h7⟩

/-- **ψ-inversion.** -/
theorem psi_inv {M : Nat} (HV : VB M) {p d x b : T} (hx : isOT (.psi p d x b) = true)
    (hxM : sizeOf (T.psi p d x b) ≤ M) {A D : O} (h : Hull A D (ev (.psi p d x b)))
    (hn : ¬ ev (.psi p d x b) < D) : ixT b d x < A ∧ Hull A D (ev b) ∧ Hull A D (ev p) ∧
      Hull A D (ev d) ∧ Hull A D (ev x) := by
  have hv := HV _ hxM hx
  obtain ⟨hbO, -, -, hp⟩ := isOT_psi hx
  simp only [Hull_eq] at h ⊢
  have lo : (0:O) < Om := Cardinal.ord_pos.2 (Cardinal.aleph0_pos.trans aleph0_lt_aleph1)
  rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨s, rfl, hs, hss, -, -⟩
  · simp only [SVt] at hv
    have hv' : Hull (B * ev b) (psiOm (ev b)) (ev b) := Hull_mono le_rfl zero_le hv
    refine gen_psi_inv (κ := psiOm (ev b)) ((psiOm_spec _).2 0 (hull_zero _ _) lo) (psiOm_spec _).1.ne
      ((psiOm_spec _).1.trans Om_lt_II)
      (fun u v hu hv => (psiOm_closed _ hu hv).1) (fun u v hu hv => (psiOm_closed _ hu hv).2)
      (fun x _ _ e => ((psiOm_spec _).1.trans (Om_lt_dg x)).ne e.symm)
      (fun b' h2 e => ⟨psiOm_inj h2 hv' e, rfl, rfl, rfl, ix_zero _⟩)
      (fun b' _ e => absurd ((psiOm_spec _).1.trans (Om_lt_psiI b')) (by rw [e]; exact _root_.lt_irrefl _))
      (fun y b' d' x' _ hN e => absurd ((psiOm_spec _).1.trans (Om_lt_psiS' hN)) (by rw [e]; exact _root_.lt_irrefl _))
      h rfl hn
  · simp only [SVt] at hv
    refine gen_psi_inv (κ := psiI (ev b)) (psiI_spec _).2.1.1 (Om_lt_psiI _).ne' (psiI_spec _).1
      (fun u v hu hv => (psiI_closed _ hu hv).1) (fun u v hu hv => (psiI_closed _ hu hv).2)
      (fun x _ _ e => psiI_ne_dg _ x e.symm)
      (fun b' _ e => absurd ((psiOm_spec b').1.trans (Om_lt_psiI _)) (by rw [e]; exact _root_.lt_irrefl _))
      (fun b' h2 e => ⟨psiI_inj h2 hv e, rfl, rfl, rfl, ix_zero _⟩)
      (fun y b' d' x' hy hN e => by
        obtain ⟨c', hc'y, hc', hdc⟩ := exists_StC y
        rw [← hdc] at hN e
        exact absurd e.symm (psiI_ne_psiS hc' (hc'y.trans_lt hy) hN))
      h rfl hn
  · have hN := NFS_of_SVt hv
    obtain ⟨hc, hcI⟩ := ev_stOrZero s hss
    obtain ⟨r1, r2⟩ := NFS_spec hN
    refine gen_psi_inv (κ := psiS (dg (ev s)) (ev b) (ev d) (ev x))
      (r2 0 (hull_zero _ _) (zero_le.trans_lt (Om_lt_dg _))) (Om_lt_psiS' hN).ne' (r1.trans (dg_lt_II hcI))
      (fun u v hu hv => (psiS_closed hN hu hv).1) (fun u v hu hv => (psiS_closed hN hu hv).2)
      (fun x hx hxI e => psiS_ne_dg hN hx hxI e.symm)
      (fun b' _ e => absurd ((psiOm_spec b').1.trans (Om_lt_psiS' hN)) (by rw [e]; exact _root_.lt_irrefl _))
      (fun b' _ e => absurd e (psiI_ne_psiS hc hcI hN))
      (fun y b' d' x' hy hN' e => by
        obtain ⟨c', hc'y, hc', hdc⟩ := exists_StC y
        rw [← hdc] at hN' e ⊢
        have := psiS_sub_eq hc' hc (hc'y.trans_lt hy) hcI hN' hN e
        subst this
        obtain ⟨e1, e2, e3⟩ := psiS_inj hcI hN' hN e
        exact ⟨e1, rfl, e2, e3, by rw [e1, e2, e3]; rfl⟩)
      h rfl hn

#print axioms psi_inv

/-! ### Generation inversion for φ-values -/

theorem gen_phi_inv {A D eb eg : O} (hb : eb < veblen eb eg) (hg : eg < veblen eb eg) {z : O}
    (h : Gen A (fun b _ => Hull b) D z) :
    z = veblen eb eg → Gen A (fun b _ => Hull b) D eb ∧ Gen A (fun b _ => Hull b) D eg := by
  set κ := veblen eb eg with hκ
  have crit : ∀ {c : Cardinal.{1}}, ℵ₀ < c → κ = c.ord → False := by
    intro c hc e
    exact (veblen_lt_ord hc (e ▸ hb) (e ▸ hg)).ne e
  have critP : ∀ {π : O}, (∀ u v, u < π → v < π → veblen u v < π) → κ = π → False := by
    intro π hπ e
    exact (hπ _ _ (e ▸ hb) (e ▸ hg)).ne (by rw [← e])
  have hP : IsPrincipal (· + ·) κ := by
    obtain ⟨c, hc⟩ := veblen_mem_range_opow eb eg
    rw [hκ, ← hc]; exact isPrincipal_add_omega0_opow c
  induction h with
  | base hz => intro e; exact ⟨.base (hb.trans (e ▸ hz)), .base (hg.trans (e ▸ hz))⟩
  | zero => intro e; exact absurd e.symm veblen_pos.ne'
  | om => intro e; exact (crit aleph0_lt_aleph1 e.symm).elim
  | ii => intro e; exact (crit II_inacc.aleph0_lt e.symm).elim
  | add _ _ ih1 ih2 =>
    intro e
    rcases eq_of_add_eq_crit (fun u v hu hv => hP hu hv) e with h | h
    · exact ih1 h
    · exact ih2 h
  | @phi x y hx hy ih1 ih2 =>
    intro e
    rcases veblen_eq_veblen_iff.1 e with ⟨rfl, rfl⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact ⟨hx, hy⟩
    · exact ih2 h
    · exact absurd (h ▸ hg) (by rw [← e]; exact _root_.lt_irrefl _)
  | dag _ _ _ _ => intro e; exact (crit (aleph0_lt_dgC _) e.symm).elim
  | @psiO b' _ _ _ _ =>
    intro e
    exact (critP (fun u v hu hv => (psiOm_closed b' hu hv).2) e.symm).elim
  | @psiI b' _ _ _ _ =>
    intro e
    exact (critP (fun u v hu hv => (psiI_closed b' hu hv).2) e.symm).elim
  | @psiS π b' d' x' _ _ hS _ _ _ hd hξ h0 n1 n2 n3 n4 _ _ _ _ =>
    intro e
    obtain ⟨y, -, rfl⟩ := hS
    exact (critP (fun u v hu hv => (psiS_closed ⟨n1, n2, n3, n4, hd, hξ, h0⟩ hu hv).2) e.symm).elim

theorem gen_add_inv {A D z : O} (h : Gen A (fun b _ => Hull b) D z) :
    ∀ p r, IsPrincipal (· + ·) p → 0 < p → r < p * ω → z = p + r →
      Gen A (fun b _ => Hull b) D p ∧ Gen A (fun b _ => Hull b) D r := by
  -- principal values come out whole
  have whole : ∀ {z : O}, Gen A (fun b _ => Hull b) D z → IsPrincipal (· + ·) z →
      ∀ p r, IsPrincipal (· + ·) p → 0 < p → r < p * ω → z = p + r →
      Gen A (fun b _ => Hull b) D p ∧ Gen A (fun b _ => Hull b) D r := by
    intro z hg hz p r hp hp0 hr e
    obtain ⟨rfl, rfl⟩ := decomp_principal hz hp hp0 hr e
    exact ⟨hg, .zero⟩
  induction h with
  | base hz =>
    intro p r _ _ _ e
    exact ⟨.base ((e ▸ le_self_add).trans_lt hz), .base ((e ▸ le_add_self).trans_lt hz)⟩
  | zero =>
    intro p r _ hp0 _ e
    exact absurd (e ▸ hp0.trans_le le_self_add) (_root_.lt_irrefl _)
  | om => exact whole .om (ord_principal aleph0_lt_aleph1)
  | ii => exact whole .ii (ord_principal II_inacc.aleph0_lt)
  | @phi x y hx hy _ _ =>
    obtain ⟨c, hc⟩ := veblen_mem_range_opow x y
    exact whole (.phi hx hy) (by rw [← hc]; exact isPrincipal_add_omega0_opow c)
  | dag hg hxI hc _ => exact whole (.dag hg hxI hc) (ord_principal (aleph0_lt_dgC _))
  | @psiO b' hb hg h2 _ =>
    exact whole (.psiO hb hg h2)
      (hullpt_principal' (ord_principal aleph0_lt_aleph1) (psiOm_spec b').1.le (psiOm_spec b').2)
  | @psiI b' hb hg h2 _ =>
    exact whole (.psiI hb hg h2)
      (hullpt_principal' (ord_principal II_inacc.aleph0_lt) (psiI_spec b').1.le (psiI_spec b').2.2)
  | @psiS π b' d' x' hb g1 hS g2 g3 g4 hd hξ h0 n1 n2 n3 n4 _ _ _ _ =>
    obtain ⟨y, hy, rfl⟩ := hS
    obtain ⟨r1, r2⟩ := NFS_spec (show NFS (dg y) b' d' x' from ⟨n1, n2, n3, n4, hd, hξ, h0⟩)
    exact whole (.psiS hb g1 ⟨y, hy, rfl⟩ g2 g3 g4 hd hξ h0 n1 n2 n3 n4)
      (hullpt_principal' (ord_principal (aleph0_lt_dgC y)) r1.le r2)
  | @add x y hx hy ih1 ih2 =>
    intro p r hp hp0 hr e
    by_cases hy0 : y = 0
    · subst hy0; rw [add_zero] at e; exact ih1 p r hp hp0 hr e
    by_cases hx0 : x = 0
    · subst hx0; rw [zero_add] at e; exact ih2 p r hp hp0 hr e
    obtain ⟨p', r', hp', hp0', hr', ex⟩ := decomp_exists hx0
    obtain ⟨qP, hq⟩ := principal_mul_omega0 hp' hp0'
    by_cases hyq : y < p' * ω
    · have hsum : r' + y < p' * ω := qP hr' hyq
      have e' : p + r = p' + (r' + y) := by rw [← e, ex, add_assoc]
      obtain ⟨rfl, rfl⟩ := decomp_unique hp hp' hp0 hp0' hr hsum e'
      obtain ⟨g1, g2⟩ := ih1 p r' hp hp0' hr' ex
      exact ⟨g1, .add g2 hy⟩
    · push_neg at hyq
      have hxq : x < p' * ω := by rw [ex]; exact qP ((principal_mul_omega0 hp' hp0').2) hr'
      have hxy : x + y = y := by
        rw [← Ordinal.add_sub_cancel_of_le hyq, ← add_assoc,
          (isPrincipal_add_iff_add_left_eq_self.1 qP) x hxq]
      exact ih2 p r hp hp0 hr (hxy ▸ e)

#print axioms gen_phi_inv
#print axioms gen_add_inv
end Z2Consistency.F1.Sem
