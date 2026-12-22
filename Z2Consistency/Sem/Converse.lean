/-
  Sem/Converse.lean
  =================
  Injectivity of the collapsing functions on normal-form arguments, and
  generation inversion for ψ-values: if a valid ψ_π(b) lies in C_A(D) at or
  above D, then b < A and π, b ∈ C_A(D).
-/
import Z2Consistency.Sem.Veblen

namespace Z2Consistency.Sem
open Cardinal Ordinal Z2Consistency.Core

/-! ### Injectivity -/

theorem psiOm_inj {b c : O} (hb : Hull b (psiOm b) b) (hc : Hull c (psiOm c) c)
    (e : psiOm b = psiOm c) : b = c := by
  rcases lt_trichotomy b c with h | h | h
  · exfalso
    have : Hull c (psiOm c) (psiOm b) :=
      hull_psiO h (Hull_mono h.le e.le hb) hb
    have := (psiOm_spec c).2 _ this (psiOm_spec b).1
    exact (_root_.lt_irrefl _) (e ▸ this)
  · exact h
  · exfalso
    have : Hull b (psiOm b) (psiOm c) :=
      hull_psiO h (Hull_mono h.le e.ge hc) hc
    have := (psiOm_spec b).2 _ this (psiOm_spec c).1
    exact (_root_.lt_irrefl _) (e ▸ this)

theorem psiI_inj {b c : O} (hb : Hull b (psiI b) b) (hc : Hull c (psiI c) c)
    (e : psiI b = psiI c) : b = c := by
  rcases lt_trichotomy b c with h | h | h
  · exfalso
    have : Hull c (psiI c) (psiI b) :=
      hull_psiI h (Hull_mono h.le e.le hb) hb
    have := (psiI_spec c).2.2 _ this (psiI_spec b).1
    exact (_root_.lt_irrefl _) (e ▸ this)
  · exact h
  · exfalso
    have : Hull b (psiI b) (psiI c) :=
      hull_psiI h (Hull_mono h.le e.ge hc) hc
    have := (psiI_spec b).2.2 _ this (psiI_spec c).1
    exact (_root_.lt_irrefl _) (e ▸ this)

/-- Normal-form data for ψ_π(b), π = y^†: the hull conditions of the ψ_S clause. -/
def NFS (π b : O) : Prop := Hull b (psiS π b) π ∧ Hull b (psiS π b) b

theorem psiS_le (π b : O) : psiS π b ≤ π := csInf_le' (Or.inl rfl)

/-- Under NFS, the hull conditions hold at stage π too, so Lemma 3.19 applies. -/
theorem NFS_spec {y b : O} (h : NFS (dg y) b) :
    psiS (dg y) b < dg y ∧ (∀ x, Hull b (psiS (dg y) b) x → x < dg y → x < psiS (dg y) b) := by
  obtain ⟨r1, r2, -, -⟩ :=
    psiS_spec b y (Hull_mono le_rfl (psiS_le _ _) h.1) (Hull_mono le_rfl (psiS_le _ _) h.2)
  exact ⟨r1, r2⟩

theorem psiS_inj {y b c : O} (hy : y < II) (hb : NFS (dg y) b) (hc : NFS (dg y) c)
    (e : psiS (dg y) b = psiS (dg y) c) : b = c := by
  have key : ∀ {b c : O}, NFS (dg y) b → NFS (dg y) c → psiS (dg y) b = psiS (dg y) c →
      ¬ b < c := by
    intro b c hb hc e h
    have hmem : Hull c (psiS (dg y) c) (psiS (dg y) b) := by
      rw [Hull_eq]
      refine .psiS h ?_ ⟨y, hy, rfl⟩ ?_ hb.1 hb.2
      · rw [← Hull_eq]; exact hc.1
      · rw [← Hull_eq]; exact Hull_mono h.le e.le hb.2
    have := (NFS_spec hc).2 _ hmem (NFS_spec hb).1
    exact (_root_.lt_irrefl _) (e ▸ this)
  rcases lt_trichotomy b c with h | h | h
  · exact absurd h (key hb hc e)
  · exact h
  · exact absurd h (key hc hb e.symm)

/-! ### Where ψ_S-values lie -/

theorem dg_le_StC {c e : O} (he : StC e) (h : c < e) : dg c ≤ e := by
  rcases he with rfl | ⟨h1, h2⟩
  · exact absurd h (not_lt.2 zero_le)
  · rw [← h2]
    unfold dg dgC
    rw [Cardinal.ord_le_ord]
    apply Order.succ_le_of_lt
    apply max_lt h1
    rw [← h2] at h
    exact Cardinal.lt_ord.1 h

/-- Prop. 3.20, semantic form: a ψ_{c†}-value with NF data lies strictly above c. -/
theorem base_lt_psiS' {c b : O} (hc : StC c) (hcI : c < II) (h : NFS (dg c) b) :
    c < psiS (dg c) b := by
  obtain ⟨r1, r2⟩ := NFS_spec h
  rcases hull_dg_inv h.1 hc hcI with h' | h'
  · exact absurd (h'.trans r1) (_root_.lt_irrefl _)
  · exact r2 _ h' (lt_dg _)

/-- ψ_S-values for different S are different. -/
theorem psiS_sub_eq {c c' b b' : O} (hc : StC c) (hc' : StC c') (hcI : c < II) (hc'I : c' < II)
    (h : NFS (dg c) b) (h' : NFS (dg c') b') (e : psiS (dg c) b = psiS (dg c') b') : c = c' := by
  have l1 := base_lt_psiS' hc hcI h
  have u1 := (NFS_spec h).1
  have l2 := base_lt_psiS' hc' hc'I h'
  have u2 := (NFS_spec h').1
  rcases lt_trichotomy c c' with hlt | heq | hlt
  · have := dg_le_StC hc' hlt
    exact absurd (u1.trans_le this) (not_lt.2 (e ▸ l2.le))
  · exact heq
  · have := dg_le_StC hc hlt
    exact absurd (u2.trans_le this) (not_lt.2 (e ▸ l1.le))

theorem psiI_ne_psiS {c b b' : O} (hc : StC c) (hcI : c < II) (h : NFS (dg c) b') :
    psiI b ≠ psiS (dg c) b' := by
  intro e
  have l := base_lt_psiS' hc hcI h
  have u := (NFS_spec h).1
  rw [← e] at l u
  exact (_root_.lt_irrefl _) (u.trans ((psiI_spec b).2.1.2 _ l))

theorem Om_lt_psiS' {y b : O} (h : NFS (dg y) b) : Om < psiS (dg y) b :=
  (NFS_spec h).2 _ (hull_om _ _) (Om_lt_dg y)

theorem psiS_ne_dg {y b x : O} (h : NFS (dg y) b) (hx : StC x) (hxI : x < II) :
    psiS (dg y) b ≠ dg x := by
  intro e
  obtain ⟨r1, r2⟩ := NFS_spec h
  have hxk : x < psiS (dg y) b := e ▸ lt_dg x
  have := r2 (dg x) (hull_dag (hull_base hxk) hxI hx) (e ▸ r1)
  exact this.ne e.symm

#print axioms psiS_sub_eq

/-! ### Generation inversion for ψ-values -/

theorem eq_of_add_eq_crit {κ u v : O} (gA : ∀ u v, u < κ → v < κ → u + v < κ)
    (e : u + v = κ) : u = κ ∨ v = κ := by
  by_contra hne; push_neg at hne
  have hu : u < κ := lt_of_le_of_ne (e ▸ le_self_add) hne.1
  have hv : v < κ := lt_of_le_of_ne (e ▸ le_add_self) hne.2
  exact (gA u v hu hv).ne e

theorem eq_of_veblen_eq_crit {κ u v : O} (gV : ∀ u v, u < κ → v < κ → veblen u v < κ)
    (e : veblen u v = κ) : u = κ ∨ v = κ := by
  by_contra hne; push_neg at hne
  have hu : u < κ := lt_of_le_of_ne (e ▸ left_le_veblen u v) hne.1
  have hv : v < κ := lt_of_le_of_ne (e ▸ right_le_veblen u v) hne.2
  exact (gV u v hu hv).ne e

theorem gen_psi_inv {A D κ bv pv : O}
    (g0 : 0 < κ) (gO : κ ≠ Om) (gI : κ < II)
    (gA : ∀ u v, u < κ → v < κ → u + v < κ) (gV : ∀ u v, u < κ → v < κ → veblen u v < κ)
    (gD : ∀ x, StC x → x < II → dg x ≠ κ)
    (fO : ∀ b', Hull b' (psiOm b') b' → psiOm b' = κ → b' = bv ∧ pv = Om)
    (fI : ∀ b', Hull b' (psiI b') b' → psiI b' = κ → b' = bv ∧ pv = II)
    (fS : ∀ y b', y < II → NFS (dg y) b' → psiS (dg y) b' = κ → b' = bv ∧ dg y = pv)
    {z : O} (h : Gen A (fun b _ => Hull b) D z) :
    z = κ → ¬ z < D → bv < A ∧ Gen A (fun b _ => Hull b) D bv ∧ Gen A (fun b _ => Hull b) D pv := by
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
    obtain ⟨rfl, hp⟩ := fO b' h2 e
    exact ⟨hb, hg, hp ▸ .om⟩
  | @psiI b' hb hg h2 _ =>
    intro e _
    obtain ⟨rfl, hp⟩ := fI b' h2 e
    exact ⟨hb, hg, hp ▸ .ii⟩
  | @psiS π b' hb hg1 hS hg2 h5 h6 _ _ =>
    intro e _
    obtain ⟨y, hy, rfl⟩ := hS
    obtain ⟨rfl, hp⟩ := fS y b' hy ⟨h5, h6⟩ e
    exact ⟨hb, hg2, hp ▸ hg1⟩

/-- **ψ-inversion.**  If a valid ψ_π(b) lies in C_A(D) and not below D, then b < A and
    π, b ∈ C_A(D). -/
theorem psi_inv {M : Nat} (HV : VB M) {p b : T} (hx : isOT (T.psi p b) = true)
    (hxM : sizeOf (T.psi p b) ≤ M) {A D : O} (h : Hull A D (ev (T.psi p b)))
    (hn : ¬ ev (T.psi p b) < D) : ev b < A ∧ Hull A D (ev b) ∧ Hull A D (ev p) := by
  have hf := psi_facts HV hx hxM
  have gI : ev (T.psi p b) < II := sc_lt_II HV hx hxM rfl (by intro e; cases e)
  have hv := HV _ hxM hx
  obtain ⟨hbO, hp⟩ := isOT_psi hx
  rw [Hull_eq] at h
  suffices H : ev b < A ∧ Gen A (fun b _ => Hull b) D (ev b) ∧ Gen A (fun b _ => Hull b) D (ev p) by
    rw [Hull_eq, Hull_eq]; exact H
  rcases hp with rfl | rfl | ⟨s, rfl, hs, hss⟩
  · -- ψ_Ω(b)
    simp only [SVt] at hv
    have hv' : Hull (ev b) (psiOm (ev b)) (ev b) := Hull_mono le_rfl zero_le hv
    have hk : ev (T.psi T.Om b) = psiOm (ev b) := rfl
    have cl := fun u v (hu : u < psiOm (ev b)) (hv : v < psiOm (ev b)) => psiOm_closed (ev b) hu hv
    refine gen_psi_inv (κ := psiOm (ev b)) ?_ (psiOm_spec _).1.ne (hk ▸ gI)
      (fun u v hu hv => (cl u v hu hv).1) (fun u v hu hv => (cl u v hu hv).2)
      (fun x _ _ e => ((psiOm_spec _).1.trans (Om_lt_dg x)).ne e.symm)
      (fun b' h2 e => ⟨psiOm_inj h2 hv' e, rfl⟩)
      (fun b' _ e => absurd ((psiOm_spec _).1.trans (Om_lt_psiI b')) (by rw [e]; exact _root_.lt_irrefl _))
      (fun y b' _ hN e => absurd ((psiOm_spec _).1.trans (Om_lt_psiS' hN)) (by rw [e]; exact _root_.lt_irrefl _))
      h rfl hn
    exact hf.2 0 (hull_zero _ _) (Cardinal.ord_pos.2 (Cardinal.aleph0_pos.trans aleph0_lt_aleph1))
  · -- ψ_𝕀(b)
    simp only [SVt] at hv
    have cl := fun u v (hu : u < psiI (ev b)) (hv : v < psiI (ev b)) => psiI_closed (ev b) hu hv
    refine gen_psi_inv (κ := psiI (ev b)) (psiI_spec _).2.1.1 (Om_lt_psiI _).ne' gI
      (fun u v hu hv => (cl u v hu hv).1) (fun u v hu hv => (cl u v hu hv).2)
      (fun x _ _ e => psiI_ne_dg _ x e.symm)
      (fun b' _ e => absurd ((psiOm_spec b').1.trans (Om_lt_psiI _)) (by rw [e]; exact _root_.lt_irrefl _))
      (fun b' h2 e => ⟨psiI_inj h2 hv e, rfl⟩)
      (fun y b' hy hN e => by
        obtain ⟨c', hc'y, hc', hdc⟩ := exists_StC y
        rw [← hdc] at hN e
        exact absurd e.symm (psiI_ne_psiS hc' (hc'y.trans_lt hy) hN))
      h rfl hn
  · -- ψ_S(b), S = s†
    simp only [SVt] at hv
    obtain ⟨hc, hcI⟩ := ev_stOrZero s hss
    obtain ⟨-, -, r3, r4⟩ := psiS_spec (ev b) (ev s) hv.1 hv.2
    have hN : NFS (dg (ev s)) (ev b) := ⟨r3, r4⟩
    have hk : ev (T.psi (T.dag s) b) = psiS (dg (ev s)) (ev b) := rfl
    obtain ⟨r1, r2⟩ := NFS_spec hN
    have cl := fun u v (hu : u < psiS (dg (ev s)) (ev b)) (hv : v < psiS (dg (ev s)) (ev b)) =>
      closed_of_hullpt (aleph0_lt_dgC (ev s)) r1.le r2 hu hv
    refine gen_psi_inv (κ := psiS (dg (ev s)) (ev b)) ?_ (Om_lt_psiS' hN).ne' (hk ▸ gI)
      (fun u v hu hv => (cl u v hu hv).1) (fun u v hu hv => (cl u v hu hv).2)
      (fun x hx hxI e => psiS_ne_dg hN hx hxI e.symm)
      (fun b' _ e => absurd ((psiOm_spec b').1.trans (Om_lt_psiS' hN)) (by rw [e]; exact _root_.lt_irrefl _))
      (fun b' _ e => absurd e (psiI_ne_psiS hc hcI hN))
      (fun y b' hy hN' e => by
        obtain ⟨c', hc'y, hc', hdc⟩ := exists_StC y
        rw [← hdc] at hN' e ⊢
        have := psiS_sub_eq hc' hc (hc'y.trans_lt hy) hcI hN' hN e
        subst this
        exact ⟨psiS_inj hcI hN' hN e, rfl⟩)
      h rfl hn
    exact hf.2 0 (hull_zero _ _) (zero_le.trans_lt (Om_lt_dg _))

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
  | @psiS π b' _ _ hS _ h5 h6 _ _ =>
    intro e
    obtain ⟨y, -, rfl⟩ := hS
    obtain ⟨r1, r2⟩ := NFS_spec (show NFS (dg y) b' from ⟨h5, h6⟩)
    exact (critP (fun u v hu hv => (closed_of_hullpt (aleph0_lt_dgC y) r1.le r2 hu hv).2)
      e.symm).elim

/-! ### Generation inversion for sums (leading-term decomposition) -/

theorem decomp_unique {p r p' r' : O} (hp : IsPrincipal (· + ·) p) (hp' : IsPrincipal (· + ·) p')
    (hp0 : 0 < p) (hp0' : 0 < p') (hr : r < p * ω) (hr' : r' < p' * ω) (e : p + r = p' + r') :
    p = p' ∧ r = r' := by
  have below : ∀ {p r : O}, IsPrincipal (· + ·) p → 0 < p → r < p * ω → p + r < p * ω :=
    fun hp hp0 hr => (principal_mul_omega0 hp hp0).1 (principal_mul_omega0 hp hp0).2 hr
  have hpp : p = p' := by
    rcases lt_trichotomy p p' with h | h | h
    · have := principal_mul_omega0_le hp hp' hp0 h
      exact absurd (e ▸ (below hp hp0 hr).trans_le (this.trans le_self_add)) (_root_.lt_irrefl _)
    · exact h
    · have := principal_mul_omega0_le hp' hp hp0' h
      exact absurd (e ▸ (below hp' hp0' hr').trans_le (this.trans le_self_add)) (_root_.lt_irrefl _)
  subst hpp
  exact ⟨rfl, (add_left_cancel_iff).1 e⟩

theorem decomp_exists {x : O} (hx : x ≠ 0) :
    ∃ p r, IsPrincipal (· + ·) p ∧ 0 < p ∧ r < p * ω ∧ x = p + r := by
  refine ⟨ω ^ log ω x, x - ω ^ log ω x, isPrincipal_add_omega0_opow _,
    opow_pos _ omega0_pos, ?_, (Ordinal.add_sub_cancel_of_le (opow_log_le_self ω hx)).symm⟩
  have h1 := lt_opow_succ_log_self one_lt_omega0 x
  rw [Order.succ_eq_add_one, opow_add, opow_one] at h1
  exact (sub_le_self _ _).trans_lt h1

theorem decomp_principal {z p r : O} (hz : IsPrincipal (· + ·) z) (hp : IsPrincipal (· + ·) p)
    (hp0 : 0 < p) (hr : r < p * ω) (e : z = p + r) : p = z ∧ r = 0 := by
  have hz0 : 0 < z := e ▸ hp0.trans_le le_self_add
  have h0 : (0 : O) < z * ω := hz0.trans (principal_mul_omega0 hz hz0).2
  have := decomp_unique (r := 0) hz hp hz0 hp0 h0 hr (by rw [add_zero]; exact e)
  exact ⟨this.1.symm, this.2.symm⟩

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
      (hullpt_principal (ord_principal aleph0_lt_aleph1) (psiOm_spec b').1.le (psiOm_spec b').2)
  | @psiI b' hb hg h2 _ =>
    exact whole (.psiI hb hg h2)
      (hullpt_principal (ord_principal II_inacc.aleph0_lt) (psiI_spec b').1.le (psiI_spec b').2.2)
  | @psiS π b' hb hg1 hS hg2 h5 h6 _ _ =>
    obtain ⟨y, hy, rfl⟩ := hS
    obtain ⟨r1, r2⟩ := NFS_spec (show NFS (dg y) b' from ⟨h5, h6⟩)
    exact whole (.psiS hb hg1 ⟨y, hy, rfl⟩ hg2 h5 h6)
      (hullpt_principal (ord_principal (aleph0_lt_dgC y)) r1.le r2)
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

#print axioms gen_add_inv

/-! ### The converse K-lemma -/

/-- Trichotomy for pairs of sizes ≤ M with size-sum < S. -/
def TB (M S : Nat) : Prop := ∀ u v : T, sizeOf u ≤ M → sizeOf v ≤ M → sizeOf u + sizeOf v < S →
  isOT u = true → isOT v = true → Tri u v

theorem sum_tail_lt {M : Nat} (HV : VB M) (HL : SL M) {u v : T} (h : isOT (T.add u v) = true)
    (hM : sizeOf (T.add u v) ≤ M) : ev v < ev u * ω := by
  obtain ⟨hu, hv, hap⟩ := isOT_add h
  have hv0 : v ≠ T.zero := by intro h'; subst h'; unfold isOT at h; simp at h
  have hle : le (head v) u = true := by
    unfold isOT at h; simp only [Bool.and_eq_true] at h; exact h.2
  have hhv : isOT (head v) = true := by
    rcases isOT_head hv with h' | h'
    · exact h'.1
    · exact absurd h' hv0
  have hsh := size_head_le v
  exact (tail_bound HV HL hv (by sz) hv0).trans_le
    (mul_le_mul_left (le_ev_of_le HL hhv hu (by sz) (by sz) hle) _)

theorem convK {M S : Nat} (HV : VB M) (HL : SL M) (HT : TL M) (HS : SB M S) (HTB : TB M S) :
    CB M S := by
  intro δ x a hδM hxM haM h1 h2 hδ hx ha
  -- completeness for pairs (·, δ) below the bound
  have compl : ∀ w, sizeOf w ≤ sizeOf x → isOT w = true → lt w δ = false → ev δ ≤ ev w := by
    intro w hw hwO hlt
    rcases (HTB w δ (by omega) hδM (by omega) hwO hδ).1 with h | rfl | h
    · rw [hlt] at h; cases h
    · exact le_rfl
    · exact (HS _ _ hδM (by omega) (by omega) hδ hwO h).le
  induction x with
  | zero | Om | I => intro _; rw [Kge.eq_def]
  | add u v ihu ihv =>
    intro hH
    obtain ⟨hu, hv, hap⟩ := isOT_add hx
    have hu0 : u ≠ T.zero := by intro e; subst e; simp [isAP] at hap
    rw [Hull_eq] at hH
    obtain ⟨g1, g2⟩ := gen_add_inv hH (ev u) (ev v) (ap_principal HV hu (by sz) hap)
      (ev_pos HV hu (by sz) hu0) (sum_tail_lt HV HL hx hxM) rfl
    rw [← Hull_eq] at g1 g2
    rw [Kge.eq_def]; simp only [Bool.or_eq_false_iff]
    exact ⟨ihu (by sz) (by sz) (by sz) hu (fun w hw => compl w (by sz)) g1,
      ihv (by sz) (by sz) (by sz) hv (fun w hw => compl w (by sz)) g2⟩
  | phi u v ihu ihv =>
    intro hH
    obtain ⟨hu, hv⟩ := isOT_phi hx
    obtain ⟨c1, c2⟩ := phi_comp HV HL HT _ u v rfl hx hxM
    rw [Hull_eq] at hH
    obtain ⟨g1, g2⟩ := gen_phi_inv c1 c2 hH rfl
    rw [← Hull_eq] at g1 g2
    rw [Kge.eq_def]; simp only [Bool.or_eq_false_iff]
    exact ⟨ihu (by sz) (by sz) (by sz) hu (fun w hw => compl w (by sz)) g1,
      ihv (by sz) (by sz) (by sz) hv (fun w hw => compl w (by sz)) g2⟩
  | dag t iht =>
    intro hH
    obtain ⟨ht, hst⟩ := isOT_dag hx
    obtain ⟨hc, hlt⟩ := ev_stOrZero t hst
    rw [Kge.eq_def]
    simp only [Bool.and_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false,
      decide_eq_true_eq]
    by_cases e0 : t = T.zero
    · exact Or.inl (Or.inl e0)
    cases hl : lt (T.dag t) δ
    · have hle := compl _ le_rfl hx hl
      rcases hull_dg_inv hH hc hlt with h | h
      · exact absurd h (not_lt.2 hle)
      · exact Or.inr (iht (by sz) (by sz) (by sz) ht (fun w hw => compl w (by sz)) h)
    · exact Or.inl (Or.inr rfl)
  | psi p b ihp ihb =>
    intro hH
    obtain ⟨hbO, -⟩ := isOT_psi hx
    have hpO := isOT_psi_sub hx
    rw [Kge.eq_def]
    simp only [Bool.and_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false,
      Bool.or_eq_false_iff, decide_eq_false_iff_not]
    cases hl : lt (T.psi p b) δ
    · have hle := compl _ le_rfl hx hl
      obtain ⟨hba, hbH, hpH⟩ := psi_inv HV hx hxM hH (not_lt.2 hle)
      refine Or.inr ⟨⟨⟨fun e => ?_, ?_⟩, ihp (by sz) (by sz) (by sz) hpO (fun w hw => compl w (by sz)) hpH⟩,
        ihb (by sz) (by sz) (by sz) hbO (fun w hw => compl w (by sz)) hbH⟩
      · subst e; exact _root_.lt_irrefl _ hba
      · cases hab : lt a b
        · rfl
        · exact absurd (HS _ _ haM (by sz) (by sz) ha hbO hab) (not_lt.2 hba.le)
    · exact Or.inl rfl

#print axioms convK

end Z2Consistency.Sem
