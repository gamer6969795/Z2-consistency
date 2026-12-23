/-
  F4/Sem/Compare.lean
  ===================
  The comparison theorem for the coded terms, in the form
     lt x y = true ↔ ⟦x⟧ < ⟦y⟧,      ⟦x⟧ = ⟦y⟧ → x = y      (valid x, y)
  proved for a pair from the same statement for smaller pairs (`HB`).  Totality of the
  order then comes from the ordinals; no separate syntactic totality proof is needed.
-/
import Z2Consistency.F4.Sem.KLemma

namespace Z2Consistency.F4.Sem
set_option linter.all false
open Cardinal Ordinal Z2Consistency.F4
open Z2Consistency.F2.Sem
open Z2Consistency.F3.Sem (Crt nx lt_nx nx_reg nx_le sm sm_eq sm_spec sm_lt Col reg_crt crt_ord crt_fix veb_prin sum_not_prin Crt.prin)
open Z2Consistency.Sem (O Om II II_inacc veblen_lt_ord zero_lt_II Om_lt_II principal_mul_omega0
  principal_mul_omega0_le decomp_unique ord_principal)

def Tri (x y : T) : Prop :=
  (lt x y = true ∨ x = y ∨ lt y x = true) ∧ ¬ (lt x y = true ∧ lt y x = true)
def SL (M : Nat) : Prop := ∀ u v : T, sizeOf u < M → sizeOf v < M →
  isOT u = true → isOT v = true → lt u v = true → ev u < ev v
def TL (M : Nat) : Prop := ∀ u v : T, sizeOf u < M → sizeOf v < M →
  isOT u = true → isOT v = true → Tri u v

/-- The statement for one pair. -/
def Good (u v : T) : Prop := (lt u v = true ↔ ev u < ev v) ∧ (ev u = ev v → u = v)
/-- The statement for all valid pairs of sizes ≤ M with size-sum < S. -/
def HB (M S : Nat) : Prop := ∀ u v : T, sizeOf u ≤ M → sizeOf v ≤ M → sizeOf u + sizeOf v < S →
  isOT u = true → isOT v = true → Good u v
/-- … for all valid pairs of size < M. -/
def HL (M : Nat) : Prop := ∀ u v : T, sizeOf u < M → sizeOf v < M →
  isOT u = true → isOT v = true → Good u v

theorem SB_of_HB {M S} (H : HB M S) : SB M S := fun u v a b c d e f => (H u v a b c d e).1.1 f
theorem SL_of_HL {M} (H : HL M) : SL M := fun u v a b d e f => (H u v a b d e).1.1 f
theorem TL_of_HL {M} (H : HL M) : TL M := by
  intro u v a b d e
  obtain ⟨g1, g2⟩ := H u v a b d e
  obtain ⟨g3, g4⟩ := H v u b a e d
  refine ⟨?_, fun ⟨h1, h2⟩ => _root_.lt_irrefl _ ((g1.1 h1).trans (g3.1 h2))⟩
  rcases lt_trichotomy (ev u) (ev v) with h | h | h
  · exact Or.inl (g1.2 h)
  · exact Or.inr (Or.inl (g2 h))
  · exact Or.inr (Or.inr (g3.2 h))

section
variable [H : HasLC]
include H
theorem ap_principal {M : Nat} (HV : VB M) {x : T} (hx : isOT x = true) (hxM : sizeOf x ≤ M)
    (hap : isAP x = true) : IsPrincipal (· + ·) (ev x) := by
  cases x with
  | zero | add _ _ => simp [isAP] at hap
  | Om => rw [ev_Om]; exact ord_principal aleph0_lt_aleph1
  | I => rw [ev_I]; exact ord_principal II_inacc.aleph0_lt
  | Ib t => exact (world HV hx (isOT_Ib hx).1 hxM).2.2.2.2.2.1.prin
  | dc i t u => exact (world HV hx (isOT_dc hx).1 hxM).2.2.2.2.2.1.prin
  | dag i t =>
    by_cases h0 : wd (.dag i t) = .zero
    · rw [ev_dag h0]; exact (dg_reg _ _).rprin
    · exact (world HV hx h0 hxM).2.2.2.2.2.1.prin
  | phi b g =>
    obtain ⟨c, hc⟩ := veblen_mem_range_opow (ev b) (ev g)
    rw [ev_phi, ← hc]; exact isPrincipal_add_omega0_opow c
  | psi p x' b =>
    by_cases h0 : wd p = .zero
    · have hf := psi_facts HV hx h0 hxM
      rcases isOT_psi hx h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, -⟩
      · rw [ev_Om] at hf; exact hullpt_principal' (ord_principal aleph0_lt_aleph1) hf.1.le hf.2
      · rw [ev_I] at hf; exact hullpt_principal' (ord_principal II_inacc.aleph0_lt) hf.1.le hf.2
      · rw [ev_psi h1 h2 h0]; exact ((SV0_psi h1 h2).1 ((HV _ hxM hx).1 h0)).1.reg.rprin
    · exact (world HV hx h0 hxM).2.2.2.2.2.1.prin

theorem ev_pos {M : Nat} (HV : VB M) {x : T} (hx : isOT x = true) (hxM : sizeOf x ≤ M)
    (hne : x ≠ T.zero) : 0 < ev x := by
  cases x with
  | zero => exact absurd rfl hne
  | Om => rw [ev_Om]; exact Cardinal.ord_pos.2 (Cardinal.aleph0_pos.trans aleph0_lt_aleph1)
  | I => rw [ev_I]; exact zero_lt_II
  | Ib t => exact (world HV hx (isOT_Ib hx).1 hxM).2.2.2.2.2.1.1
  | dc i t u => exact (world HV hx (isOT_dc hx).1 hxM).2.2.2.2.2.1.1
  | add u v =>
    have hu := (isOT_add hx)
    have hu0 : u ≠ T.zero := by intro h; subst h; simp [isAP] at hu
    rw [ev_add]; exact (ev_pos HV hu.1 (by sz) hu0).trans_le le_self_add
  | phi b g => rw [ev_phi]; exact veblen_pos
  | dag i t =>
    by_cases h0 : wd (.dag i t) = .zero
    · rw [ev_dag h0]; exact (dg_reg _ _).pos
    · exact (world HV hx h0 hxM).2.2.2.2.2.1.1
  | psi p x' b =>
    by_cases h0 : wd p ≠ .zero
    · exact (world HV hx h0 hxM).2.2.2.2.2.1.1
    have hf := psi_facts HV hx (not_not.1 h0) hxM
    have hp0 : (0 : O) < ev p := zero_le.trans_lt hf.1
    rcases lt_or_eq_of_le (zero_le : (0 : O) ≤ ev (T.psi p x' b)) with h | h
    · exact h
    · exfalso
      have := hf.2 0 (hull_zero _ _) hp0
      rw [← h] at this; exact _root_.lt_irrefl _ this

theorem le_ev_of_le {M : Nat} (HL : SL M) {x y : T} (hx : isOT x = true) (hy : isOT y = true)
    (hxM : sizeOf x < M) (hyM : sizeOf y < M) (h : le x y = true) : ev x ≤ ev y := by
  unfold le at h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | h
  · exact le_rfl
  · exact (HL _ _ hxM hyM hx hy h).le

theorem isOT_head {y : T} (hy : isOT y = true) : isOT (head y) = true ∧ isAP (head y) = true ∨
    y = T.zero := by
  cases y with
  | zero => exact Or.inr rfl
  | add u v => exact Or.inl ⟨(isOT_add hy).1, (isOT_add hy).2.2.1⟩
  | _ => exact Or.inl ⟨hy, rfl⟩

theorem size_head_le (y : T) : sizeOf (head y) ≤ sizeOf y := by
  cases y <;> simp [head] <;> omega

/-- Tails are bounded:  ⟦y⟧ < ⟦head y⟧ · ω  for valid y ≠ 0. -/
theorem tail_bound {M : Nat} (HV : VB M) (HL : SL M) : ∀ {y : T}, isOT y = true →
    sizeOf y ≤ M → y ≠ T.zero → ev y < ev (head y) * ω := by
  intro y hy hyM hne
  induction y with
  | zero => exact absurd rfl hne
  | add u v ihu ihv =>
    obtain ⟨hu, hv, hap, hv0, hle⟩ := isOT_add hy
    have hhv : isOT (head v) = true := by
      rcases isOT_head hv with h | h
      · exact h.1
      · exact absurd h hv0
    have hu0 : u ≠ T.zero := by intro h; subst h; simp [isAP] at hap
    have hsh := size_head_le v
    have hP := principal_mul_omega0 (ap_principal HV hu (by sz) hap) (ev_pos HV hu (by sz) hu0)
    have h1 : ev v < ev u * ω :=
      (ihv hv (by sz) hv0).trans_le (mul_le_mul_left (le_ev_of_le HL hhv hu (by sz) (by sz) hle) _)
    rw [ev_add]; exact hP.1 hP.2 h1
  | _ =>
    have h0 := ev_pos HV hy hyM hne
    exact (principal_mul_omega0 (ap_principal HV hy hyM (by simp [isAP])) h0).2

/-- Components of a valid sum lie strictly below it. -/
theorem sum_comp {M : Nat} (HV : VB M) (HL : SL M) {u v : T} (h : isOT (T.add u v) = true)
    (hM : sizeOf (T.add u v) ≤ M) : ev u < ev (T.add u v) ∧ ev v < ev (T.add u v) := by
  obtain ⟨hu, hv, hap, hv0, hle⟩ := isOT_add h
  have hhv : isOT (head v) = true := by
    rcases isOT_head hv with h' | h'
    · exact h'.1
    · exact absurd h' hv0
  have hsh := size_head_le v
  rw [ev_add]
  refine ⟨lt_add_of_pos_right _ (ev_pos HV hv (by sz) hv0), ?_⟩
  have tb : ev v < ev u * ω :=
    (tail_bound HV HL hv (by sz) hv0).trans_le
      (mul_le_mul_left (le_ev_of_le HL hhv hu (by sz) (by sz) hle) _)
  rcases (le_add_self : ev v ≤ ev u + ev v).lt_or_eq with h' | h'
  · exact h'
  · exact absurd (add_eq_right_iff_mul_omega0_le.1 h'.symm) (not_le.2 tb)

/-- A valid sum is not additively principal. -/
theorem sum_not_principal {M : Nat} (HV : VB M) (HL : SL M) {u v : T}
    (h : isOT (T.add u v) = true) (hM : sizeOf (T.add u v) ≤ M) :
    ¬ IsPrincipal (· + ·) (ev (T.add u v)) := by
  intro hp
  obtain ⟨h1, h2⟩ := sum_comp HV HL h hM
  have := hp h1 h2; simp only [ev_add] at this
  exact _root_.lt_irrefl _ this

theorem phiNF_parts {b g : T} (h : phiNF b g = true) :
    ¬ (g = T.zero ∧ isSC b = true) ∧ ¬ (isSC g = true ∧ lt b g = true) ∧
    (∀ b' g', g = T.phi b' g' → lt b b' = false) := by
  unfold phiNF at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_, fun b' g' hg => ?_⟩
  · rcases h1 with h1 | h1
    · exact h1 a
    · simp [h1] at b
  · rcases h2 with h2 | h2 <;> simp_all
  · subst hg; simpa using h3

/-- Components of a valid φ-term (in normal form) lie strictly below it. -/
theorem phi_comp {M : Nat} (HV : VB M) (HL : SL M) (HT : TL M) : ∀ t : T, ∀ b g,
    t = T.phi b g → isOT t = true → sizeOf t ≤ M → ev b < ev t ∧ ev g < ev t := by
  intro t
  induction t with
  | phi b g ihb ihg =>
    intro b0 g0 he ht htM
    cases he
    obtain ⟨hb, hg, hnf⟩ := isOT_phi ht
    obtain ⟨n1, n2, n3⟩ := phiNF_parts hnf
    rw [ev_phi]
    have hG : ev g < veblen (ev b) (ev g) := by
      by_cases hsc : isSC g = true
      · have hgb : ev g ≤ ev b := by
          rcases (HT b g (by sz) (by sz) hb hg).1 with h | h | h
          · exact absurd ⟨hsc, h⟩ n2
          · rw [h]
          · exact (HL _ _ (by sz) (by sz) hg hb h).le
        exact (lt_veblen _).trans_le (veblen_left_monotone _ hgb)
      cases g with
      | zero => rw [ev_zero]; exact veblen_pos
      | add u v =>
        refine (right_le_veblen _ _).lt_of_ne fun e => sum_not_principal HV HL hg (by sz) ?_
        rw [e]
        obtain ⟨c, hc⟩ := veblen_mem_range_opow (ev b) (ev (T.add u v))
        rw [← hc]; exact isPrincipal_add_omega0_opow c
      | phi b' g' =>
        have hb' := (isOT_phi hg).1
        have hbb : ev b' ≤ ev b := by
          rcases (HT b b' (by sz) (by sz) hb hb').1 with h | rfl | h
          · simp [n3 b' g' rfl] at h
          · exact le_rfl
          · exact (HL _ _ (by sz) (by sz) hb' hb h).le
        obtain ⟨-, i2⟩ := ihg b' g' rfl hg (by sz)
        rw [ev_phi] at i2 ⊢
        rw [veblen_lt_veblen_veblen_iff hbb]
        exact i2.trans_le (veblen_left_monotone _ hbb)
      | _ => simp [isSC] at hsc
    refine ⟨?_, hG⟩
    by_cases hg0 : g = T.zero
    · subst hg0
      rw [ev_zero]
      cases b with
      | zero => rw [ev_zero]; exact veblen_pos
      | add u v =>
        refine (left_le_veblen _ _).lt_of_ne fun e => sum_not_principal HV HL hb (by sz) ?_
        rw [e]
        obtain ⟨c, hc⟩ := veblen_mem_range_opow (ev (T.add u v)) 0
        rw [← hc]; exact isPrincipal_add_omega0_opow c
      | phi b1 g1 =>
        obtain ⟨j1, j2⟩ := ihb b1 g1 rfl hb (by sz)
        refine (left_le_veblen _ _).lt_of_ne fun e => ?_
        have e' : veblen (ev b1) (ev (T.phi b1 g1)) = ev (T.phi b1 g1) := by
          conv_lhs => rw [e]
          rw [veblen_veblen_of_lt j1, ← e]
        have := (veblen_right_strictMono (ev b1)) j2
        rw [e'] at this
        simp only [ev_phi] at this
        exact _root_.lt_irrefl _ this
      | _ => exact absurd ⟨rfl, by simp [isSC]⟩ n1
    · have := (veblen_right_strictMono (ev b)) (ev_pos HV hg (by sz) hg0)
      exact (left_le_veblen (ev b) 0).trans_lt this
  | _ => intro b g he; cases he

/-- Valid SC terms denote values closed under φ. -/
theorem sc_veblen_closed {M : Nat} (HV : VB M) {x : T} (hx : isOT x = true)
    (hxM : sizeOf x ≤ M) (hsc : isSC x = true)
    {u v : O} (hu : u < ev x) (hv : v < ev x) : veblen u v < ev x := by
  cases x with
  | zero | add _ _ | phi _ _ => simp [isSC] at hsc
  | Om => rw [ev_Om] at *; exact veblen_lt_ord aleph0_lt_aleph1 hu hv
  | I => rw [ev_I] at *; exact veblen_lt_ord II_inacc.aleph0_lt hu hv
  | Ib t => exact ((world HV hx (isOT_Ib hx).1 hxM).2.2.2.2.2.1.2 u hu v hv).2
  | dc i t w => exact ((world HV hx (isOT_dc hx).1 hxM).2.2.2.2.2.1.2 u hu v hv).2
  | dag i t =>
    by_cases h0 : wd (.dag i t) = .zero
    · rw [ev_dag h0] at *; exact (dg_reg _ _).rveb hu hv
    · exact ((world HV hx h0 hxM).2.2.2.2.2.1.2 u hu v hv).2
  | psi p x' b =>
    by_cases h0 : wd p = .zero
    · have hf := psi_facts HV hx h0 hxM
      rcases isOT_psi hx h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, -⟩
      · rw [ev_Om] at hf; exact (closed_of_hullpt aleph0_lt_aleph1 hf.1.le hf.2 hu hv).2
      · rw [ev_I] at hf; exact (closed_of_hullpt II_inacc.aleph0_lt hf.1.le hf.2 hu hv).2
      · rw [ev_psi h1 h2 h0] at hu hv ⊢; exact ((SV0_psi h1 h2).1 ((HV _ hxM hx).1 h0)).1.reg.rveb hu hv
    · exact ((world HV hx h0 hxM).2.2.2.2.2.1.2 u hu v hv).2

theorem sc_crt {M : Nat} (HV : VB M) {x : T} (hx : isOT x = true) (hxM : sizeOf x ≤ M) (hsc : isSC x = true) :
    Crt (ev x) := by
  have ap : isAP x = true := by cases x <;> simp_all [isSC, isAP]
  exact ⟨ev_pos HV hx hxM (by rintro rfl; cases ap), fun u hu v hv =>
    ⟨ap_principal HV hx hxM ap hu hv, sc_veblen_closed HV hx hxM hsc hu hv⟩⟩

/-- Uncollapsed strongly critical terms do not separate ρ from its world. -/
theorem TD_sc {M : Nat} (HV : VB M) {x : T} (hx : isOT x = true) (hxM : sizeOf x ≤ M) (hsc : isSC x = true)
    (h0 : wd x = .zero) : TD (ev x) := by
  cases x with
  | zero | add _ _ | phi _ _ => cases hsc
  | Om => rw [ev_Om]; exact TD_low le_rfl
  | I => rw [ev_I]; exact TD_reg II_reg
  | Ib t => exact absurd h0 (isOT_Ib hx).1
  | dc i t u => exact absurd h0 (isOT_dc hx).1
  | dag i t => rw [ev_dag h0]; exact TD_reg (dg_reg _ _)
  | psi p n a =>
    rcases isOT_psi hx h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, -⟩
    · rw [ev_psiOm]; exact TD_low (psiOm_spec _).1.le
    · rw [ev_psiI]; exact TD_psiI _
    · rw [ev_psi h1 h2 h0]; exact TD_reg ((SV0_psi h1 h2).1 ((HV _ hxM hx).1 h0)).1.reg
end

theorem isSC_of {x : T} (h0 : x ≠ T.zero) (ha : ∀ u v, x ≠ T.add u v)
    (hp : ∀ u v, x ≠ T.phi u v) : isSC x = true := by
  cases x with
  | zero => exact absurd rfl h0
  | add u v => exact absurd rfl (ha u v)
  | phi u v => exact absurd rfl (hp u v)
  | _ => rfl


end Z2Consistency.F4.Sem
