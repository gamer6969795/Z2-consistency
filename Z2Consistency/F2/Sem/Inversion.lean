/-
  F2/Sem/Inversion.lean
  =====================
  Injectivity of the collapses on normal forms, and generation inversion for †, ψ, φ, +.
-/
import Z2Consistency.F2.Sem.Eval

namespace Z2Consistency.F2.Sem
set_option linter.all false
open Cardinal Ordinal Z2Consistency.F2
open Z2Consistency.Sem (O Om II II_inacc veblen_lt_ord zero_lt_II Om_lt_II eq_of_add_eq_crit
  eq_of_veblen_eq_crit principal_mul_omega0 decomp_unique decomp_exists decomp_principal ord_principal)

theorem hullpt_principal' {a κ π : O} (hπ : IsPrincipal (· + ·) π) (hκ : κ ≤ π)
    (hcl : ∀ x, Hull a κ x → x < π → x < κ) : IsPrincipal (· + ·) κ := by
  intro u v hu hv
  exact hcl _ (hull_add (hull_base hu) (hull_base hv)) (hπ (hu.trans_le hκ) (hv.trans_le hκ))

theorem NF.reg {π b ν p : O} (h : NF π b ν p) : Reg (psiN π b ν p) := (mem_Mc.1 h.mc).1
theorem NF.Om_lt {π b ν p : O} (h : NF π b ν p) : Om < psiN π b ν p := by
  obtain ⟨c, -, -, h, -⟩ := h.bt; exact h
theorem NF.lt_II {π b ν p : O} (h : NF π b ν p) : psiN π b ν p < II := by
  obtain ⟨c, -, -, -, h3, h4⟩ := h.bt; exact (h.lt.trans_le h3).trans h4
theorem NF.ne_dg {π b ν p x : O} (h : NF π b ν p) (hx : StC x) : psiN π b ν p ≠ dg x := by
  intro e
  obtain ⟨c, c1, c2, -, c4, -⟩ := h.bt
  have l : psiN π b ν p < dg c := h.lt.trans_le c4
  rw [e] at c2 l
  rcases lt_or_ge x c with g | g
  · exact absurd (dg_le_StC c1 g) (not_le.2 c2)
  · exact absurd (dg_mono g) (not_le.2 l)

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
    rcases eq_of_add_eq_crit (fun u v => (dg_reg x).add) hx with h | h
    · exact (ih1 x h hc).imp (fun h' => by rw [hx, ← h]; exact h') id
    · exact (ih2 x h hc).imp (fun h' => by rw [hx, ← h]; exact h') id
  | phi _ _ ih1 ih2 =>
    intro x hx hc
    rcases eq_of_veblen_eq_crit (fun u v => (dg_reg x).veb) hx with h | h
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

/-- ψ^ν_π(b) determines b, ν and π (whatever the parameters p are). -/
theorem NF_inj {π b ν p π' b' ν' p' : O} (h : NF π b ν p) (h' : NF π' b' ν' p')
    (hp : p ≤ b) (hp' : p' ≤ b') (hν : ν < B) (hν' : ν' < B)
    (e : psiN π b ν p = psiN π' b' ν' p') : b = b' ∧ π = π' ∧ ν = ν' := by
  have key : ∀ {π b ν p π' b' ν' p' : O}, NF π b ν p → NF π' b' ν' p' → p ≤ b → ν < B →
      psiN π b ν p = psiN π' b' ν' p' → ¬ ix b ν < ix b' ν' := by
    intro π b ν p π' b' ν' p' h h' hp hν e l
    have m := (B_le_ix b ν).trans l.le
    have := h'.cl _ (hull_psiN l hp hν h (Hull_mono m e.le h.np) (Hull_mono m e.le h.nb)
      (Hull_mono m e.le h.nx) (Hull_mono m e.le h.nq)) (e ▸ h'.lt)
    exact _root_.lt_irrefl _ (e ▸ this)
  have key2 : ∀ {π b ν p π' ν' p' : O}, NF π b ν p → NF π' b ν' p' →
      psiN π b ν p = psiN π' b ν' p' → ¬ π' < π := by
    intro π b ν p π' ν' p' h h' e l
    have := h.cl _ (Hull_mono (B_le_ix b ν) e.ge h'.np) l
    exact absurd (this.trans_eq e) h'.lt.not_gt
  have k1 := key h h' hp hν e
  have k2 := key h' h hp' hν' e.symm
  rcases lt_trichotomy b b' with l | rfl | l
  · exact absurd ((ix_lt_B l hν).trans_le (B_le_ix b' ν')) k1
  · refine ⟨rfl, ?_, ?_⟩
    · rcases lt_trichotomy π π' with l | l | l
      · exact absurd l (key2 h' h e.symm)
      · exact l
      · exact absurd l (key2 h h' e)
    · rcases lt_trichotomy ν ν' with l | l | l
      · exact absurd (ix_mono l) k1
      · exact l
      · exact absurd (ix_mono l) k2
  · exact absurd ((ix_lt_B l hν').trans_le (B_le_ix b ν)) k2

/-! ### ψ-inversion -/

theorem gen_psi_inv {A D κ bv pv xv iv : O}
    (g0 : 0 < κ) (gO : κ ≠ Om) (gI : κ < II)
    (gA : ∀ u v, u < κ → v < κ → u + v < κ) (gV : ∀ u v, u < κ → v < κ → veblen u v < κ)
    (gD : ∀ x, StC x → dg x ≠ κ)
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
theorem psi_inv {M : Nat} (HV : VB M) {p x b : T} (hx : isOT (.psi p x b) = true)
    (hxM : sizeOf (T.psi p x b) ≤ M) {A D : O} (h : Hull A D (ev (.psi p x b)))
    (hn : ¬ ev (.psi p x b) < D) : ixT b x < A ∧ Hull A D (ev b) ∧ Hull A D (ev p) ∧
      Hull A D (ev x) := by
  have hv := HV _ hxM hx
  simp only [Hull_eq] at h ⊢
  have lo : (0:O) < Om := Cardinal.ord_pos.2 (Cardinal.aleph0_pos.trans aleph0_lt_aleph1)
  have ir : ∀ {z : O}, ¬ z < z := fun h => _root_.lt_irrefl _ h
  rcases isOT_psi hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, -⟩
  · simp only [SVt] at hv
    have hv' : Hull (B * ev b) (psiOm (ev b)) (ev b) := Hull_mono le_rfl zero_le hv
    refine gen_psi_inv (κ := psiOm (ev b)) ((psiOm_spec _).2 0 (hull_zero _ _) lo) (psiOm_spec _).1.ne
      ((psiOm_spec _).1.trans Om_lt_II)
      (fun u v hu hv => (psiOm_closed _ hu hv).1) (fun u v hu hv => (psiOm_closed _ hu hv).2)
      (fun x _ e => ((psiOm_spec _).1.trans (Om_lt_dg x)).ne e.symm)
      (fun b' h2 e => ⟨psiOm_inj h2 hv' e, rfl, rfl, ix_zero _⟩)
      (fun b' _ e => absurd ((psiOm_spec _).1.trans (Om_lt_psiI b')) (by rw [e]; exact ir))
      (fun π b' ν p _ _ hN e => absurd ((psiOm_spec _).1.trans hN.Om_lt) (by rw [e]; exact ir))
      h rfl hn
  · simp only [SVt] at hv
    refine gen_psi_inv (κ := psiI (ev b)) (psiI_spec _).2.1.1 (Om_lt_psiI _).ne' (psiI_spec _).1
      (fun u v hu hv => (psiI_closed _ hu hv).1) (fun u v hu hv => (psiI_closed _ hu hv).2)
      (fun x _ e => psiI_ne_dg _ x e.symm)
      (fun b' _ e => absurd ((psiOm_spec b').1.trans (Om_lt_psiI _)) (by rw [e]; exact ir))
      (fun b' h2 e => ⟨psiI_inj h2 hv e, rfl, rfl, ix_zero _⟩)
      (fun π b' ν p _ _ hN e => absurd e hN.ne_psiI)
      h rfl hn
  · rw [SVt_psi h1 h2] at hv
    obtain ⟨hN, q1, q2⟩ := hv
    rw [ev_psi h1 h2] at h hn
    exact gen_psi_inv hN.reg.pos hN.Om_lt.ne' hN.lt_II (fun u v => hN.reg.add) (fun u v => hN.reg.veb)
      (fun x hx e => hN.ne_dg hx e.symm)
      (fun b' _ e => absurd ((psiOm_spec b').1.trans hN.Om_lt) (by rw [e]; exact ir))
      (fun b' _ e => absurd e.symm hN.ne_psiI)
      (fun π b' ν p hp hν hN' e => by
        obtain ⟨e1, e2, e3⟩ := NF_inj hN' hN hp q1 hν q2 e
        exact ⟨e1, e2, e3, by rw [e1, e3]; rfl⟩)
      h rfl hn

/-- p₀(π) ∈ C_A(D) whenever D ≤ π ∈ C_A(D). -/
theorem p0_hull {M : Nat} (HV : VB M) : ∀ p x b : T, isOT (.psi p x b) = true →
    sizeOf (T.psi p x b) ≤ M → ∀ {A D : O}, Hull A D (ev (.psi p x b)) →
    ¬ ev (.psi p x b) < D → Hull A D (ev (p0 (.psi p x b))) := by
  intro p
  induction p with
  | psi q y c ih _ _ =>
    intro x b hx hM A D h hn
    have i := psi_inv HV hx hM h hn
    exact ih y c (isOT_psi_sub hx).1 (by sz) i.2.2.1
      (fun l => hn ((psi_facts HV hx hM).1.trans l))
  | _ => intro x b hx hM A D h hn; exact (psi_inv HV hx hM h hn).2.1

/-- A valid ψ^ν_π(b) lies in C_A(D) as soon as ix(b,ν) < A and π, b, ν ∈ C_A(D). -/
theorem psi_into_hull {M : Nat} (HV : VB M) {p x b : T} (hx : isOT (.psi p x b) = true)
    (hxM : sizeOf (T.psi p x b) ≤ M) {A D : O} (hbA : ixT b x < A) (hpH : Hull A D (ev p))
    (hbH : Hull A D (ev b)) (hxH : Hull A D (ev x)) : Hull A D (ev (.psi p x b)) := by
  have hv := HV _ hxM hx
  have hf := (psi_facts HV hx hxM).1
  rcases isOT_psi hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, -⟩
  · simp only [SVt] at hv; simp only [ixT, ev_zero, ix_zero, ev_psiOm] at hbA ⊢
    exact hull_psiO hbA hbH (Hull_mono le_rfl zero_le hv)
  · simp only [SVt] at hv; simp only [ixT, ev_zero, ix_zero, ev_psiI] at hbA ⊢
    exact hull_psiI hbA hbH hv
  · by_cases hl : ev p < D
    · exact hull_base (hf.trans hl)
    rw [SVt_psi h1 h2] at hv
    rw [ev_psi h1 h2]
    refine hull_psiN hbA hv.2.1 hv.2.2 hv.1 hpH hbH hxH ?_
    cases p with
    | psi q y c => exact p0_hull HV q y c (isOT_psi_sub hx).1 (by sz) hpH hl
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
  | dag _ _ _ _ => intro e; exact (critP (fun u v => (dg_reg _).veb) e.symm).elim
  | @psiO b' _ _ _ _ => intro e; exact (critP (fun u v hu hv => (psiOm_closed b' hu hv).2) e.symm).elim
  | @psiI b' _ _ _ _ => intro e; exact (critP (fun u v hu hv => (psiI_closed b' hu hv).2) e.symm).elim
  | @psiN π b' ν p _ _ _ _ _ _ _ hn _ _ _ _ =>
    intro e; exact (critP (fun u v => (NF.reg hn).veb) e.symm).elim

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
  | dag hg hxI hc _ => exact whole (.dag hg hxI hc) (dg_reg _).prin
  | @psiO b' hb hg h2 _ =>
    exact whole (.psiO hb hg h2)
      (hullpt_principal' (ord_principal aleph0_lt_aleph1) (psiOm_spec b').1.le (psiOm_spec b').2)
  | @psiI b' hb hg h2 _ =>
    exact whole (.psiI hb hg h2)
      (hullpt_principal' (ord_principal II_inacc.aleph0_lt) (psiI_spec b').1.le (psiI_spec b').2.2)
  | @psiN π b' ν p hb hp hν g1 g2 g3 g4 hn _ _ _ _ =>
    exact whole (.psiN hb hp hν g1 g2 g3 g4 hn) (NF.reg hn).prin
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

end
#print axioms psi_inv
#print axioms gen_add_inv
end Z2Consistency.F2.Sem
