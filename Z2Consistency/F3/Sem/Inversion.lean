/-
  F3/Sem/Inversion.lean
  =====================
  Injectivity of the collapses on normal forms, and generation inversion for †, ψ, φ, +.
-/
import Z2Consistency.F3.Sem.Eval

namespace Z2Consistency.F3.Sem
set_option linter.all false
open Cardinal Ordinal Z2Consistency.F3
open Z2Consistency.F2.Sem
open Z2Consistency.Sem (O Om II II_inacc veblen_lt_ord zero_lt_II Om_lt_II eq_of_add_eq_crit
  eq_of_veblen_eq_crit principal_mul_omega0 decomp_unique decomp_exists decomp_principal ord_principal)

theorem hullpt_principal' {a κ π : O} (hπ : IsPrincipal (· + ·) π) (hκ : κ ≤ π)
    (hcl : ∀ x, Hull a κ x → x < π → x < κ) : IsPrincipal (· + ·) κ := by
  intro u v hu hv
  exact hcl _ (hull_add (hull_base hu) (hull_base hv)) (hπ (hu.trans_le hκ) (hv.trans_le hκ))

/-! ### Values of collapsed terms lie strictly between ρ and ρ⁺ -/

theorem not_btw {ρ κ : O} (h : Reg κ ∨ κ ≤ Om) (hO : Om < ρ) (h1 : ρ < κ) (h2 : κ < nx ρ) : False := by
  rcases h with h | h
  · exact absurd (nx_le h h1) h2.not_ge
  · exact _root_.lt_irrefl _ ((hO.trans h1).trans_le h)
theorem Om_reg : Reg Om := ⟨_, aleph1_isRegular, aleph0_lt_aleph1, rfl⟩
theorem II_reg : Reg II := ⟨_, II_isRegular, II_inacc.aleph0_lt, rfl⟩
theorem sv_facts {a ρ p S : O} (h : HC a ρ p S) (z : O) :
    ρ < sv ρ p z ∧ sv ρ p z < nx ρ ∧ Crt (sv ρ p z) := by
  obtain ⟨hρ, hO, -⟩ := Ch.facts h
  obtain ⟨h1, h2, -⟩ := sm_spec (Hull (B * p) ρ) ρ z
  refine ⟨h1, sm_lt hρ ((mk_hull _ _).trans (max_le le_rfl ?_)) z, h2⟩
  obtain ⟨c, -, h3, rfl⟩ := hρ
  rw [Cardinal.card_ord, ← Cardinal.lift_aleph0.{2,1}]; exact Cardinal.lift_le.2 h3.le
theorem sv_mono {ρ p z z' : O} (h : z < z') (hm : Hull (B * p) ρ z) : sv ρ p z < sv ρ p z' :=
  (sm_spec (Hull (B * p) ρ) ρ z').2.2 z h hm

section
variable [H : HasLC]
include H

theorem psiI_ne_dg (b x : O) : psiI b ≠ dg x := by
  intro h
  rcases lt_or_ge x (psiI b) with hx | hx
  · exact ((psiI_spec b).2.1.2 x hx).ne h.symm
  · exact (hx.trans_lt (lt_dg x)).ne' h.symm
theorem NF.ne_psiI {π b ν p a : O} (h : NF π b ν p) : psiN π b ν p ≠ psiI a := by
  intro e
  obtain ⟨c, c1, c2, -, c4, -⟩ := h.bt
  have l : psiN π b ν p < dg c := h.lt.trans_le c4
  rw [e] at c2 l
  exact absurd ((psiI_spec a).2.1.2 c c2) l.not_gt

theorem psiI_not_btw {ρ b : O} (hr : Reg ρ) (h1 : ρ < psiI b) (h2 : psiI b < nx ρ) : False :=
  absurd (((psiI_spec b).2.1.2 ρ h1).trans h2) (nx_le (dg_reg ρ) (lt_dg ρ)).not_gt

theorem gen_dg_inv {a β z : O} (h : Gen a (fun b _ => Hull b) β z) :
    ∀ x, z = dg x → StC x → z < β ∨ Gen a (fun b _ => Hull b) β x := by
  induction h with
  | base hz => exact fun _ _ _ => Or.inl hz
  | zero => intro x hx; exact absurd hx (zero_le.trans_lt (Om_lt_dg x)).ne
  | om => intro x hx; exact absurd hx (Om_lt_dg x).ne
  | ii =>
    intro x hx _
    rcases lt_or_ge x II with h | h
    · exact absurd hx (dg_lt_II h).ne'
    · exact absurd hx (h.trans_lt (lt_dg x)).ne
  | add _ _ ih1 ih2 =>
    intro x hx hc
    rcases eq_of_add_eq_crit (fun u v => (dg_reg x).radd) hx with h | h
    · exact (ih1 x h hc).imp (fun h' => by rw [hx, ← h]; exact h') id
    · exact (ih2 x h hc).imp (fun h' => by rw [hx, ← h]; exact h') id
  | phi _ _ ih1 ih2 =>
    intro x hx hc
    rcases eq_of_veblen_eq_crit (fun u v => (dg_reg x).rveb) hx with h | h
    · exact (ih1 x h hc).imp (fun h' => by rw [hx, ← h]; exact h') id
    · exact (ih2 x h hc).imp (fun h' => by rw [hx, ← h]; exact h') id
  | dag hg hyI hyc _ =>
    intro x hx hc
    rw [dg_inj hyc hc hx] at hg
    exact Or.inr hg
  | psiO hb _ _ _ =>
    intro x hx
    exact absurd hx (((psiOm_spec _).1).trans (Om_lt_dg x)).ne
  | psiI hb _ _ _ => intro x hx; exact absurd hx (psiI_ne_dg _ x)
  | psiN hb hp hν _ _ _ _ hn _ _ _ _ => intro x hx hc; exact absurd hx (NF.ne_dg hn hc)
  | coll hbp hc _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro x hx _
    obtain ⟨h1, h2, -⟩ := sv_facts hc _
    exact (not_btw (Or.inl (dg_reg x)) (Ch.facts hc).2.1 (hx ▸ h1) (hx ▸ h2)).elim

theorem hull_dg_inv {a β x : O} (h : Hull a β (dg x)) (hc : StC x) :
    dg x < β ∨ Hull a β x := by
  rw [Hull_eq] at h ⊢; exact gen_dg_inv h x rfl hc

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
end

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

/-! ### ψ-inversion -/

theorem gen_psi_inv {A D κ bv pv xv iv : O}
    (g0 : 0 < κ) (gO : κ ≠ Om) (gI : κ < II)
    (gA : ∀ u v, u < κ → v < κ → u + v < κ) (gV : ∀ u v, u < κ → v < κ → veblen u v < κ)
    (gD : ∀ x, StC x → dg x ≠ κ)
    (gC : ∀ ρ, Reg ρ → Om < ρ → ρ < κ → κ < nx ρ → False)
    (fO : ∀ b', Hull (B * b') (psiOm b') b' → psiOm b' = κ → b' = bv ∧ pv = Om ∧ xv = 0 ∧ iv = B * bv)
    (fI : ∀ b', Hull (B * b') (psiI b') b' → psiI b' = κ → b' = bv ∧ pv = II ∧ xv = 0 ∧ iv = B * bv)
    (fN : ∀ π b' ν p, p ≤ b' → ν < B → NF π b' ν p → psiN π b' ν p = κ →
      b' = bv ∧ π = pv ∧ ν = xv ∧ iv = ix b' ν)
    {z : O} (h : Gen A (fun b _ => Hull b) D z) :
    z = κ → ¬ z < D → iv < A ∧ Gen A (fun b _ => Hull b) D bv ∧ Gen A (fun b _ => Hull b) D pv ∧
      Gen A (fun b _ => Hull b) D xv := by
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
  | dag _ hxI hc _ => intro e; exact absurd e (gD _ hc)
  | @psiO b' hb hg h2 _ =>
    intro e _
    obtain ⟨rfl, rfl, rfl, rfl⟩ := fO b' h2 e
    exact ⟨hb, hg, .om, .zero⟩
  | @psiI b' hb hg h2 _ =>
    intro e _
    obtain ⟨rfl, rfl, rfl, rfl⟩ := fI b' h2 e
    exact ⟨hb, hg, .ii, .zero⟩
  | @psiN π b' ν p hb hp hν g1 g2 g3 g4 hn _ _ _ _ =>
    intro e _
    obtain ⟨rfl, rfl, rfl, rfl⟩ := fN π b' ν p hp hν hn e
    exact ⟨hb, g2, g1, g3⟩
  | coll hbp hc _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro e _
    obtain ⟨h1, h2, -⟩ := sv_facts hc _
    obtain ⟨r1, r2, -⟩ := Ch.facts hc
    exact (gC _ r1 r2 (e ▸ h1) (e ▸ h2)).elim

theorem psiOm_closed (b : O) {u v : O} (hu : u < psiOm b) (hv : v < psiOm b) :
    u + v < psiOm b ∧ veblen u v < psiOm b :=
  closed_of_hullpt aleph0_lt_aleph1 (psiOm_spec b).1.le (psiOm_spec b).2 hu hv

section
variable [H : HasLC]
include H
theorem psiI_closed (b : O) {u v : O} (hu : u < psiI b) (hv : v < psiI b) :
    u + v < psiI b ∧ veblen u v < psiI b :=
  closed_of_hullpt II_inacc.aleph0_lt (psiI_spec b).1.le (psiI_spec b).2.2 hu hv

/-- **ψ-inversion.** -/
theorem psi_inv {M : Nat} (HV : VB M) {p x b : T} (hx : isOT (.psi p x b) = true) (h0 : wd p = .zero)
    (hxM : sizeOf (T.psi p x b) ≤ M) {A D : O} (h : Hull A D (ev (.psi p x b)))
    (hn : ¬ ev (.psi p x b) < D) : ixT b x < A ∧ Hull A D (ev b) ∧ Hull A D (ev p) ∧
      Hull A D (ev x) := by
  have hv := (HV _ hxM hx).1 h0
  simp only [Hull_eq] at h ⊢
  have lo : (0:O) < Om := Cardinal.ord_pos.2 (Cardinal.aleph0_pos.trans aleph0_lt_aleph1)
  have ir : ∀ {z : O}, ¬ z < z := fun h => _root_.lt_irrefl _ h
  rcases isOT_psi hx h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, -⟩
  · simp only [SV0] at hv
    have hv' : Hull (B * ev b) (psiOm (ev b)) (ev b) := Hull_mono le_rfl zero_le hv
    simp only [ixT, ev_zero, ix_zero, ev_psiOm, ev_Om] at h hn ⊢
    refine gen_psi_inv (κ := psiOm (ev b)) ((psiOm_spec _).2 0 (hull_zero _ _) lo) (psiOm_spec _).1.ne
      ((psiOm_spec _).1.trans Om_lt_II)
      (fun u v hu hv => (psiOm_closed _ hu hv).1) (fun u v hu hv => (psiOm_closed _ hu hv).2)
      (fun x _ e => ((psiOm_spec _).1.trans (Om_lt_dg x)).ne e.symm)
      (fun ρ _ r2 r3 r4 => not_btw (Or.inr (psiOm_spec _).1.le) r2 r3 r4)
      (fun b' h2 e => ⟨psiOm_inj h2 hv' e, rfl, rfl, rfl⟩)
      (fun b' _ e => absurd ((psiOm_spec _).1.trans (Om_lt_psiI b')) (by rw [e]; exact ir))
      (fun π b' ν p _ _ hN e => absurd ((psiOm_spec _).1.trans hN.Om_lt) (by rw [e]; exact ir))
      h rfl hn
  · simp only [SV0] at hv
    simp only [ixT, ev_zero, ix_zero, ev_psiI, ev_I] at h hn ⊢
    refine gen_psi_inv (κ := psiI (ev b)) (psiI_spec _).2.1.1 (Om_lt_psiI _).ne' (psiI_spec _).1
      (fun u v hu hv => (psiI_closed _ hu hv).1) (fun u v hu hv => (psiI_closed _ hu hv).2)
      (fun x _ e => psiI_ne_dg _ x e.symm)
      (fun ρ r1 _ r3 r4 => psiI_not_btw r1 r3 r4)
      (fun b' _ e => absurd ((psiOm_spec b').1.trans (Om_lt_psiI _)) (by rw [e]; exact ir))
      (fun b' h2 e => ⟨psiI_inj h2 hv e, rfl, rfl, rfl⟩)
      (fun π b' ν p _ _ hN e => absurd e hN.ne_psiI)
      h rfl hn
  · rw [SV0_psi h1 h2] at hv
    obtain ⟨hN, q1, q2⟩ := hv
    rw [ev_psi h1 h2 h0] at h hn
    exact gen_psi_inv hN.reg.pos hN.Om_lt.ne' hN.lt_II (fun u v => hN.reg.radd) (fun u v => hN.reg.rveb)
      (fun x hx e => hN.ne_dg hx e.symm)
      (fun ρ _ r2 r3 r4 => not_btw (Or.inl hN.reg) r2 r3 r4)
      (fun b' _ e => absurd ((psiOm_spec b').1.trans hN.Om_lt) (by rw [e]; exact ir))
      (fun b' _ e => absurd e.symm hN.ne_psiI)
      (fun π b' ν p hp hν hN' e => by
        obtain ⟨e1, e2, e3⟩ := NF_inj hN' hN hp q1 hν q2 e
        exact ⟨e1, e2, e3, by rw [e1, e3]; rfl⟩)
      h rfl hn

/-- p₀(π) ∈ C_A(D) whenever D ≤ π ∈ C_A(D). -/
theorem p0_hull {M : Nat} (HV : VB M) : ∀ p x b : T, isOT (.psi p x b) = true → wd p = .zero →
    sizeOf (T.psi p x b) ≤ M → ∀ {A D : O}, Hull A D (ev (.psi p x b)) →
    ¬ ev (.psi p x b) < D → Hull A D (ev (p0 (.psi p x b))) := by
  intro p
  induction p with
  | psi q y c ih _ _ =>
    intro x b hx h0 hM A D h hn
    have i := psi_inv HV hx h0 hM h hn
    exact ih y c (isOT_psi_sub hx).1 h0 (by sz) i.2.2.1
      (fun l => hn ((psi_facts HV hx h0 hM).1.trans l))
  | _ => intro x b hx h0 hM A D h hn; exact (psi_inv HV hx h0 hM h hn).2.1

/-- A valid ψ^ν_π(b) lies in C_A(D) as soon as ix(b,ν) < A and π, b, ν ∈ C_A(D). -/
theorem psi_into_hull {M : Nat} (HV : VB M) {p x b : T} (hx : isOT (.psi p x b) = true) (h0 : wd p = .zero)
    (hxM : sizeOf (T.psi p x b) ≤ M) {A D : O} (hbA : ixT b x < A) (hpH : Hull A D (ev p))
    (hbH : Hull A D (ev b)) (hxH : Hull A D (ev x)) : Hull A D (ev (.psi p x b)) := by
  have hv := (HV _ hxM hx).1 h0
  have hf := (psi_facts HV hx h0 hxM).1
  rcases isOT_psi hx h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, -⟩
  · simp only [SV0] at hv; simp only [ixT, ev_zero, ix_zero, ev_psiOm] at hbA ⊢
    exact hull_psiO hbA hbH (Hull_mono le_rfl zero_le hv)
  · simp only [SV0] at hv; simp only [ixT, ev_zero, ix_zero, ev_psiI] at hbA ⊢
    exact hull_psiI hbA hbH hv
  · by_cases hl : ev p < D
    · exact hull_base (hf.trans hl)
    rw [SV0_psi h1 h2] at hv
    rw [ev_psi h1 h2 h0]
    refine hull_psiN hbA hv.2.1 hv.2.2 hv.1 hpH hbH hxH ?_
    cases p with
    | psi q y c => exact p0_hull HV q y c (isOT_psi_sub hx).1 h0 (by sz) hpH hl
    | _ => exact hbH
end

/-! ### Generation inversion for φ-values and sums -/

section
variable [H : HasLC]
include H
theorem gen_phi_inv {A D eb eg : O} (hb : eb < veblen eb eg) (hg : eg < veblen eb eg) {z : O}
    (h : Gen A (fun b _ => Hull b) D z) :
    z = veblen eb eg → Gen A (fun b _ => Hull b) D eb ∧ Gen A (fun b _ => Hull b) D eg := by
  set κ := veblen eb eg with hκ
  have critP : ∀ {π : O}, (∀ u v, u < π → v < π → veblen u v < π) → κ = π → False := by
    intro π hπ e
    exact (hπ _ _ (e ▸ hb) (e ▸ hg)).ne (by rw [← e])
  have hP : IsPrincipal (· + ·) κ := by
    obtain ⟨c, hc⟩ := veblen_mem_range_opow eb eg
    rw [hκ, ← hc]; exact isPrincipal_add_omega0_opow c
  induction h with
  | base hz => intro e; exact ⟨.base (hb.trans (e ▸ hz)), .base (hg.trans (e ▸ hz))⟩
  | zero => intro e; exact absurd e.symm veblen_pos.ne'
  | om => intro e; exact (critP (fun u v => veblen_lt_ord aleph0_lt_aleph1) e.symm).elim
  | ii => intro e; exact (critP (fun u v => veblen_lt_ord II_inacc.aleph0_lt) e.symm).elim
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
  | dag _ _ _ _ => intro e; exact (critP (fun u v => (dg_reg _).rveb) e.symm).elim
  | @psiO b' _ _ _ _ => intro e; exact (critP (fun u v hu hv => (psiOm_closed b' hu hv).2) e.symm).elim
  | @psiI b' _ _ _ _ => intro e; exact (critP (fun u v hu hv => (psiI_closed b' hu hv).2) e.symm).elim
  | @psiN π b' ν p _ _ _ _ _ _ _ hn _ _ _ _ =>
    intro e; exact (critP (fun u v => (NF.reg hn).rveb) e.symm).elim
  | coll hbp hc _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro e; exact (critP (fun u v hu hv => ((sv_facts hc _).2.2.2 u hu v hv).2) e.symm).elim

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
  | dag hg hxI hc _ => exact whole (.dag hg hxI hc) (dg_reg _).rprin
  | @psiO b' hb hg h2 _ =>
    exact whole (.psiO hb hg h2)
      (hullpt_principal' (ord_principal aleph0_lt_aleph1) (psiOm_spec b').1.le (psiOm_spec b').2)
  | @psiI b' hb hg h2 _ =>
    exact whole (.psiI hb hg h2)
      (hullpt_principal' (ord_principal II_inacc.aleph0_lt) (psiI_spec b').1.le (psiI_spec b').2.2)
  | @psiN π b' ν p hb hp hν g1 g2 g3 g4 hn _ _ _ _ =>
    exact whole (.psiN hb hp hν g1 g2 g3 g4 hn) (NF.reg hn).rprin
  | coll hbp hc g1 g2 g3 g4 g5 hz hm hs _ _ _ _ _ =>
    exact whole (.coll hbp hc g1 g2 g3 g4 g5 hz hm hs) (sv_facts hc _).2.2.prin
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

/-! ### Inversion of collapsed values -/

/-- z determines its components. -/
theorem Cs_comp {a a' ρ p S u v w u' v' w' z : O} {τ τ' : Tag} (hc : HC a ρ p S)
    (h : HS a ρ p S τ u v w z) (h' : HS a' ρ p S τ' u' v' w' z) : τ = τ' ∧ u = u' ∧ v = v' ∧ w = w' := by
  obtain ⟨hρ, -, hl, -⟩ := Ch.facts hc
  have hS := Ch.regS hc
  cases h with
  | I =>
    generalize e : II = q at h'
    cases h' with
    | I => exact ⟨rfl, rfl, rfl, rfl⟩
    | D _ _ g => exact absurd e (dg_lt_II g).ne'
    | P hb _ _ _ => exact absurd e (psiI_spec _).1.ne'
    | N _ _ _ _ _ _ _ _ g => exact absurd e (NF.lt_II g).ne'
  | D h1 h2 h3 =>
    generalize e : dg _ = q at h'
    cases h' with
    | I => exact absurd e (dg_lt_II h3).ne
    | D g1 g2 g3 => cases dg_inj h2 g2 e; exact ⟨rfl, h1.fn hρ hS hl g1, rfl, rfl⟩
    | P hb _ _ _ => exact absurd e.symm (psiI_ne_dg _ _)
    | N _ _ _ _ _ _ _ _ g => exact absurd e.symm (NF.ne_dg g h2)
  | P hb h1 h2 h3 =>
    generalize e : psiIOf _ = q at h'
    cases h' with
    | I => exact absurd e (psiI_spec _).1.ne
    | D g1 g2 g3 => exact absurd e (psiI_ne_dg _ _)
    | P hb' g1 g2 g3 => cases psiI_inj h3 g3 e; exact ⟨rfl, h2.fn hρ hS hl g2, rfl, rfl⟩
    | N _ _ _ _ _ _ _ _ g => exact absurd e.symm (NF.ne_psiI g)
  | N hb hq h1 h2 h3 h4 h5 h6 h7 =>
    generalize e : psiNOf _ _ _ _ _ _ _ = q at h'
    cases h' with
    | I => exact absurd e (NF.lt_II h7).ne
    | D g1 g2 g3 => exact absurd e (NF.ne_dg h7 g2)
    | P hb' _ _ _ => exact absurd e (NF.ne_psiI h7)
    | N hb' hq' g1 g2 g3 g4 g5 g6 g7 =>
      obtain ⟨e1, e2, e3⟩ := NF_inj h7 g7 hq hq' h1 g1 e
      cases e1; cases e2; cases e3
      exact ⟨rfl, h3.fn hρ hS hl g3, h4.fn hρ hS hl g4, h5.fn hρ hS hl g5⟩

theorem gen_coll_inv {A0 A D ρ p S u v w z : O} {τ : Tag} (hc : HC A0 ρ p S)
    (hm : Hull (B * p) ρ z) (hs : HS A0 ρ p S τ u v w z) {y : O}
    (h : Gen A (fun b _ => Hull b) D y) : y = sv ρ p z → ¬ y < D →
    B * p < A ∧ Gen A (fun b _ => Hull b) D ρ ∧ Gen A (fun b _ => Hull b) D p ∧
      Gen A (fun b _ => Hull b) D u ∧ Gen A (fun b _ => Hull b) D v ∧ Gen A (fun b _ => Hull b) D w ∧
      HS A ρ p S τ u v w z ∧ HC A ρ p S := by
  obtain ⟨k1, k2, k3⟩ := sv_facts hc z
  obtain ⟨r1, r2, -⟩ := Ch.facts hc
  induction h with
  | base hz => intro _ hn; exact absurd hz hn
  | zero => intro e; exact absurd e k3.1.ne
  | om => intro e; exact absurd e (r2.trans k1).ne
  | ii => intro e; exact (not_btw (Or.inl II_reg) r2 (k1.trans_eq e.symm) (e.trans_lt k2)).elim
  | add _ _ ih1 ih2 =>
    intro e hn
    rcases eq_of_add_eq_crit (fun u v hu hv => (k3.2 u hu v hv).1) e with h | h
    · exact ih1 h (by rw [h, ← e]; exact hn)
    · exact ih2 h (by rw [h, ← e]; exact hn)
  | phi _ _ ih1 ih2 =>
    intro e hn
    rcases eq_of_veblen_eq_crit (fun u v hu hv => (k3.2 u hu v hv).2) e with h | h
    · exact ih1 h (by rw [h, ← e]; exact hn)
    · exact ih2 h (by rw [h, ← e]; exact hn)
  | dag _ _ _ _ => intro e; exact (not_btw (Or.inl (dg_reg _)) r2 (k1.trans_eq e.symm) (e.trans_lt k2)).elim
  | @psiO b' _ _ _ _ => intro e; exact (not_btw (Or.inr (psiOm_spec b').1.le) r2 (k1.trans_eq e.symm) (e.trans_lt k2)).elim
  | @psiI b' _ _ _ _ => intro e; exact (psiI_not_btw (b := b') r1 (k1.trans_eq e.symm) (e.trans_lt k2)).elim
  | psiN _ _ _ _ _ _ _ hn _ _ _ _ => intro e; exact (not_btw (Or.inl (NF.reg hn)) r2 (k1.trans_eq e.symm) (e.trans_lt k2)).elim
  | @coll ρ' p' S' u' v' w' z' τ' hbp hc' g1 g2 g3 g4 g5 hz' hm' hs' _ _ _ _ _ =>
    intro e _
    obtain ⟨j1, j2, -⟩ := sv_facts hc' z'
    obtain ⟨q1, q2, -⟩ := Ch.facts hc'
    have e : sv ρ' p' z' = sv ρ p z := e
    have er : ρ' = ρ := by
      rcases lt_trichotomy ρ' ρ with l | l | l
      · exact absurd ((nx_le r1 l).trans_lt k1) (by rw [← e]; exact j2.not_gt)
      · exact l
      · exact absurd ((nx_le q1 l).trans_lt j1) (by rw [e]; exact k2.not_gt)
    subst er
    obtain ⟨rfl, rfl⟩ := Ch_unique hc' hc
    have ez : z' = z := by
      rcases lt_trichotomy z' z with l | l | l
      · exact absurd e (sv_mono l hm').ne
      · exact l
      · exact absurd e (sv_mono l hm).ne'
    subst ez
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Cs_comp hc' hs' hs
    exact ⟨hbp, g1, g2, g3, g4, g5, hs', hc'⟩

/-- ⟦r⟧ ≺ ⟦top r⟧ with p₀ = ⟦p₀ r⟧, for valid uncollapsed chains r. -/
theorem chain_HC {M : Nat} (HV : VB M) : ∀ p x b s : T, isOT (.psi p x b) = true → wd p = .zero →
    sizeOf (T.psi p x b) ≤ M → top p = .dag s → ∀ {A}, ixT b x < A →
    HC A (ev (.psi p x b)) (ev (p0 (.psi p x b))) (ev (.dag s)) := by
  intro p
  induction p with
  | psi q y c ih _ _ =>
    intro x b s hx h0 hM ht A hA
    obtain ⟨n1, n2, n3⟩ := (SV0_psi (by simp) (by simp)).1 ((HV _ hM hx).1 h0)
    have hsp := (isOT_psi_sub hx).1
    have i := psi_inv HV hsp h0 (by sz) n1.np (by rw [← ev_psi (by simp) (by simp) h0]; exact (psi_facts HV hx h0 hM).1.not_gt)
    rw [ev_psi (by simp) (by simp) h0]
    exact .step hA n2 n3 (ih y c s hsp h0 (by sz) ht ((i.1.trans_le (B_le_ix _ _)).trans hA)) n1
  | dag t =>
    intro x b s hx h0 hM ht A hA
    simp only [top, T.dag.injEq] at ht; subst ht
    obtain ⟨hc, hI⟩ := ev_stOrZero t (isOT_dag (isOT_psi_sub hx).1 h0).2
    obtain ⟨n1, -, n3⟩ := (SV0_psi (by simp) (by simp)).1 ((HV _ hM hx).1 h0)
    rw [ev_psi (by simp) (by simp) h0]
    rw [ev_dag h0] at n1 ⊢
    exact .base hA n3 hc hI n1
  | _ => intro x b s _ _ _ ht; simp [top] at ht

end
#print axioms psi_inv
#print axioms gen_add_inv
end Z2Consistency.F3.Sem
