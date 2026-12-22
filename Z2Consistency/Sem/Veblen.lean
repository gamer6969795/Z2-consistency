/-
  Sem/Veblen.lean
  ===============
  The Veblen / Cantor-normal-form layer of the semantics:
  values of valid terms are positive, additive-principal terms denote additive
  principals, tails of sums are bounded, and normal-form components lie below;
  soundness of `ltAP` and of the whole order `lt`.

  Single-term facts use `VB M` and `SL M` (soundness for all pairs of size < M);
  comparisons of x, y additionally use `SB M S`, `TL M` and `CB M S`.
-/
import Z2Consistency.Sem.Lemma337Sem

namespace Z2Consistency.Sem
open Cardinal Ordinal Z2Consistency.Core

/-- Soundness for all pairs of size < M. -/
def SL (M : Nat) : Prop := ∀ u v : T, sizeOf u < M → sizeOf v < M →
  isOT u = true → isOT v = true → lt u v = true → ev u < ev v

/-- Trichotomy for all valid pairs of size < M. -/
def TL (M : Nat) : Prop := ∀ u v : T, sizeOf u < M → sizeOf v < M →
  isOT u = true → isOT v = true → Tri u v

theorem hullpt_principal {a κ π : O} (hπ : IsPrincipal (· + ·) π) (hκ : κ ≤ π)
    (hcl : ∀ x, Hull a κ x → x < π → x < κ) : IsPrincipal (· + ·) κ := by
  intro u v hu hv
  exact hcl _ (hull_add (hull_base hu) (hull_base hv)) (hπ (hu.trans_le hκ) (hv.trans_le hκ))

theorem ord_principal {c : Cardinal.{1}} (hc : ℵ₀ < c) : IsPrincipal (· + ·) c.ord :=
  isPrincipal_add_ord hc.le

theorem sub_principal {p : T} (hp : p = T.Om ∨ p = T.I ∨ ∃ s, p = T.dag s ∧
    isOT (T.dag s) = true ∧ stOrZero s = true) : IsPrincipal (· + ·) (ev p) := by
  rcases hp with rfl | rfl | ⟨s, rfl, -, -⟩
  · exact ord_principal aleph0_lt_aleph1
  · exact ord_principal II_inacc.aleph0_lt
  · exact ord_principal (aleph0_lt_dgC _)

/-- Valid additive-principal terms denote additive principals. -/
theorem ap_principal {M : Nat} (HV : VB M) {x : T} (hx : isOT x = true) (hxM : sizeOf x ≤ M)
    (hap : isAP x = true) : IsPrincipal (· + ·) (ev x) := by
  cases x with
  | zero | add _ _ => simp [isAP] at hap
  | Om => exact ord_principal aleph0_lt_aleph1
  | I => exact ord_principal II_inacc.aleph0_lt
  | dag t => exact ord_principal (aleph0_lt_dgC _)
  | phi b g =>
    obtain ⟨c, hc⟩ := veblen_mem_range_opow (ev b) (ev g)
    show IsPrincipal _ (veblen (ev b) (ev g))
    rw [← hc]; exact isPrincipal_add_omega0_opow c
  | psi p b =>
    have hf := psi_facts HV hx hxM
    exact hullpt_principal (sub_principal (isOT_psi hx).2) hf.1.le hf.2

theorem ev_pos {M : Nat} (HV : VB M) {x : T} (hx : isOT x = true) (hxM : sizeOf x ≤ M)
    (hne : x ≠ T.zero) : 0 < ev x := by
  cases x with
  | zero => exact absurd rfl hne
  | Om => exact Cardinal.ord_pos.2 (Cardinal.aleph0_pos.trans aleph0_lt_aleph1)
  | I => exact zero_lt_II
  | add u v =>
    have hu := (isOT_add hx)
    have hu0 : u ≠ T.zero := by intro h; subst h; simp [isAP] at hu
    exact (ev_pos HV hu.1 (by sz) hu0).trans_le le_self_add
  | phi b g => exact veblen_pos
  | dag t => exact zero_le.trans_lt (Om_lt_dg _)
  | psi p b =>
    have hf := psi_facts HV hx hxM
    have hp0 : (0 : O) < ev p := zero_le.trans_lt hf.1
    rcases lt_or_eq_of_le (zero_le : (0 : O) ≤ ev (T.psi p b)) with h | h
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

theorem principal_mul_omega0 {h : O} (hp : IsPrincipal (· + ·) h) (h0 : 0 < h) :
    IsPrincipal (· + ·) (h * ω) ∧ h < h * ω := by
  refine ⟨?_, by simpa using (mul_lt_mul_iff_right₀ h0).2 one_lt_omega0⟩
  rcases isPrincipal_add_iff_zero_or_omega0_opow.1 hp with h' | ⟨a, rfl⟩
  · exact absurd h' h0.ne'
  · show IsPrincipal _ (ω ^ a * ω)
    have e : ω ^ a * ω = ω ^ (a + 1) := by rw [opow_add, opow_one]
    rw [e]; exact isPrincipal_add_omega0_opow _

theorem isOT_head {y : T} (hy : isOT y = true) : isOT (head y) = true ∧ isAP (head y) = true ∨
    y = T.zero := by
  cases y with
  | zero => exact Or.inr rfl
  | add u v => exact Or.inl ⟨(isOT_add hy).1, (isOT_add hy).2.2⟩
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
    obtain ⟨hu, hv, hap⟩ := isOT_add hy
    have hv0 : v ≠ T.zero := by
      intro h; subst h; unfold isOT at hy; simp at hy
    have hle : le (head v) u = true := by
      unfold isOT at hy; simp only [Bool.and_eq_true] at hy; exact hy.2
    have hhv : isOT (head v) = true := by
      rcases isOT_head hv with h | h
      · exact h.1
      · exact absurd h hv0
    have hu0 : u ≠ T.zero := by intro h; subst h; simp [isAP] at hap
    have hsh := size_head_le v
    have hP := principal_mul_omega0 (ap_principal HV hu (by sz) hap) (ev_pos HV hu (by sz) hu0)
    have h1 : ev v < ev u * ω :=
      (ihv hv (by sz) hv0).trans_le (mul_le_mul_left (le_ev_of_le HL hhv hu (by sz) (by sz) hle) _)
    exact hP.1 hP.2 h1
  | _ =>
    have h0 := ev_pos HV hy hyM hne
    exact (principal_mul_omega0 (ap_principal HV hy hyM (by simp [isAP])) h0).2

/-- Components of a valid sum lie strictly below it. -/
theorem sum_comp {M : Nat} (HV : VB M) (HL : SL M) {u v : T} (h : isOT (T.add u v) = true)
    (hM : sizeOf (T.add u v) ≤ M) : ev u < ev (T.add u v) ∧ ev v < ev (T.add u v) := by
  obtain ⟨hu, hv, hap⟩ := isOT_add h
  have hv0 : v ≠ T.zero := by intro h'; subst h'; unfold isOT at h; simp at h
  have hle : le (head v) u = true := by
    unfold isOT at h; simp only [Bool.and_eq_true] at h; exact h.2
  have hhv : isOT (head v) = true := by
    rcases isOT_head hv with h' | h'
    · exact h'.1
    · exact absurd h' hv0
  have hsh := size_head_le v
  show ev u < ev u + ev v ∧ ev v < ev u + ev v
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
  exact _root_.lt_irrefl _ (hp h1 h2)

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
    obtain ⟨hb, hg⟩ := isOT_phi ht
    have hnf : phiNF b g = true := by
      unfold isOT at ht; simp only [Bool.and_eq_true] at ht; exact ht.1.2
    obtain ⟨n1, n2, n3⟩ := phiNF_parts hnf
    show ev b < veblen (ev b) (ev g) ∧ ev g < veblen (ev b) (ev g)
    have hG : ev g < veblen (ev b) (ev g) := by
      by_cases hsc : isSC g = true
      · have hgb : ev g ≤ ev b := by
          rcases (HT b g (by sz) (by sz) hb hg).1 with h | h | h
          · exact absurd ⟨hsc, h⟩ n2
          · rw [h]
          · exact (HL _ _ (by sz) (by sz) hg hb h).le
        exact (lt_veblen _).trans_le (veblen_left_monotone _ hgb)
      cases g with
      | zero => exact veblen_pos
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
        show veblen (ev b') (ev g') < veblen (ev b) (veblen (ev b') (ev g'))
        rw [veblen_lt_veblen_veblen_iff hbb]
        exact i2.trans_le (veblen_left_monotone _ hbb)
      | _ => simp [isSC] at hsc
    refine ⟨?_, hG⟩
    by_cases hg0 : g = T.zero
    · subst hg0
      show ev b < veblen (ev b) 0
      cases b with
      | zero => simp [ev]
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
        exact _root_.lt_irrefl _ this
      | _ => exact absurd ⟨rfl, by simp [isSC]⟩ n1
    · have := (veblen_right_strictMono (ev b)) (ev_pos HV hg (by sz) hg0)
      exact (left_le_veblen (ev b) 0).trans_lt this
  | _ => intro b g he; cases he

#print axioms phi_comp

/-- Valid SC terms denote values closed under φ. -/
theorem sc_veblen_closed {M : Nat} (HV : VB M) {x : T} (hx : isOT x = true)
    (hxM : sizeOf x ≤ M) (hsc : isSC x = true)
    {u v : O} (hu : u < ev x) (hv : v < ev x) : veblen u v < ev x := by
  cases x with
  | zero | add _ _ | phi _ _ => simp [isSC] at hsc
  | Om => exact veblen_lt_ord aleph0_lt_aleph1 hu hv
  | I => exact veblen_lt_ord II_inacc.aleph0_lt hu hv
  | dag t => exact veblen_lt_ord (aleph0_lt_dgC _) hu hv
  | psi p b =>
    have hf := psi_facts HV hx hxM
    rcases (isOT_psi hx).2 with rfl | rfl | ⟨s, rfl, -, -⟩
    · exact (closed_of_hullpt aleph0_lt_aleph1 hf.1.le hf.2 hu hv).2
    · exact (closed_of_hullpt II_inacc.aleph0_lt hf.1.le hf.2 hu hv).2
    · exact (closed_of_hullpt (aleph0_lt_dgC _) hf.1.le hf.2 hu hv).2

theorem isSC_of {x : T} (h0 : x ≠ T.zero) (ha : ∀ u v, x ≠ T.add u v)
    (hp : ∀ u v, x ≠ T.phi u v) : isSC x = true := by
  cases x with
  | zero => exact absurd rfl h0
  | add u v => exact absurd rfl (ha u v)
  | phi u v => exact absurd rfl (hp u v)
  | _ => rfl

section cmp
variable {M S : Nat} (HV : VB M) (HL : SL M) (HT : TL M) (HS : SB M S) (HC : CB M S)

include HV HL HT HS HC in
/-- Soundness of `ltAP` (comparison of additive principal terms). -/
theorem sound_ltAP {x y : T} (hx : isOT x = true) (hy : isOT y = true)
    (hxM : sizeOf x ≤ M) (hyM : sizeOf y ≤ M) (hS : sizeOf x + sizeOf y ≤ S)
    (hx0 : x ≠ T.zero) (hy0 : y ≠ T.zero)
    (hxa : ∀ u v, x ≠ T.add u v) (hya : ∀ u v, y ≠ T.add u v)
    (h : ltAP x y = true) : ev x < ev y := by
  rw [ltAP.eq_def] at h
  split at h
  · rename_i b1 g1 b2 g2
    obtain ⟨hb1, hg1⟩ := isOT_phi hx
    obtain ⟨hb2, hg2⟩ := isOT_phi hy
    show veblen (ev b1) (ev g1) < veblen (ev b2) (ev g2)
    rw [veblen_lt_veblen_iff]
    by_cases c1 : lt b1 b2 = true
    · simp only [c1, if_true] at h
      exact Or.inr (Or.inl ⟨HL _ _ (by sz) (by sz) hb1 hb2 c1,
        HS _ _ (by sz) hyM (by sz) hg1 hy h⟩)
    simp only [c1, if_false, Bool.false_eq_true] at h
    by_cases c2 : b1 = b2
    · subst c2; simp only [if_true] at h
      exact Or.inl ⟨rfl, HS _ _ (by sz) (by sz) (by sz) hg1 hg2 h⟩
    simp only [c2, if_false, Bool.or_eq_true, decide_eq_true_eq] at h
    have c3 : lt b2 b1 = true := by
      rcases (HT b1 b2 (by sz) (by sz) hb1 hb2).1 with h' | h' | h'
      · exact absurd h' c1
      · exact absurd h' c2
      · exact h'
    rcases h with h | h
    · have hnf : phiNF b2 g2 = true := by
        unfold isOT at hy; simp only [Bool.and_eq_true] at hy; exact hy.1.2
      have := (phiNF_parts hnf).2.2 b1 g1 h.symm
      rw [this] at c3; exact absurd c3 (by simp)
    · exact Or.inr (Or.inr ⟨HL _ _ (by sz) (by sz) hb2 hb1 c3,
        HS _ _ hxM (by sz) (by sz) hx hg2 h⟩)
  · rename_i b1 g1 y' hy'
    obtain ⟨hb1, hg1⟩ := isOT_phi hx
    simp only [Bool.and_eq_true] at h
    have hsc : isSC y = true := isSC_of hy0 hya (fun u v e => by subst e; simp_all)
    exact sc_veblen_closed HV hy hyM hsc (HS _ _ (by sz) hyM (by sz) hb1 hy h.1)
      (HS _ _ (by sz) hyM (by sz) hg1 hy h.2)
  · rename_i x' b2 g2 hx'
    obtain ⟨hb2, hg2⟩ := isOT_phi hy
    obtain ⟨c1, c2⟩ := phi_comp HV HL HT _ b2 g2 rfl hy hyM
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | (h | h)
    · subst h; exact c1
    · exact (HS _ _ hxM (by sz) (by sz) hx hb2 h).trans c1
    · subst h; exact c2
    · exact (HS _ _ hxM (by sz) (by sz) hx hg2 h).trans c2
  · rename_i x' y' hx' hy'
    exact sound_ltSC HV HS HC hx hy hxM hyM hS
      (isSC_of hx0 hxa (fun u v e => by subst e; simp_all))
      (isSC_of hy0 hya (fun u v e => by subst e; simp_all)) h

#print axioms sound_ltAP

theorem principal_mul_omega0_le {p q : O} (hp : IsPrincipal (· + ·) p) (hq : IsPrincipal (· + ·) q)
    (hp0 : 0 < p) (hpq : p < q) : p * ω ≤ q := by
  rcases isPrincipal_add_iff_zero_or_omega0_opow.1 hp with h | ⟨a, rfl⟩
  · exact absurd h hp0.ne'
  rcases isPrincipal_add_iff_zero_or_omega0_opow.1 hq with h | ⟨b, rfl⟩
  · exact absurd h (hp0.trans hpq).ne'
  show ω ^ a * ω ≤ ω ^ b
  have hab : a < b := (opow_lt_opow_iff_right one_lt_omega0).1 hpq
  have e : ω ^ a * ω = ω ^ (a + 1) := by rw [opow_add, opow_one]
  rw [e]
  exact opow_le_opow_right omega0_pos (Order.add_one_le_of_lt hab)

include HV HL HT HS HC in
/-- **Soundness of the order** for x, y of size ≤ M with size-sum ≤ S, given soundness
    on smaller pairs and the converse K-lemma. -/
theorem sound_lt {x y : T} (hx : isOT x = true) (hy : isOT y = true)
    (hxM : sizeOf x ≤ M) (hyM : sizeOf y ≤ M) (hS : sizeOf x + sizeOf y ≤ S)
    (h : lt x y = true) : ev x < ev y := by
  have sumb : ∀ {u v : T}, isOT (T.add u v) = true → sizeOf (T.add u v) ≤ M →
      ev (T.add u v) < ev u * ω := by
    intro u v huv hM
    have := tail_bound HV HL huv hM (by intro e; cases e)
    simpa [head] using this
  rw [lt.eq_def] at h
  split at h
  · simp at h
  · rename_i y' hy'
    exact ev_pos HV hy hyM (by intro e; subst e; simp_all)
  · simp at h
  · rename_i x1 x2 y1 y2
    obtain ⟨hx1, hx2, hxa⟩ := isOT_add hx
    obtain ⟨hy1, hy2, hya⟩ := isOT_add hy
    show ev x1 + ev x2 < ev y1 + ev y2
    by_cases e : x1 = y1
    · subst e; simp only [if_true] at h
      exact (add_lt_add_iff_left _).2 (HS _ _ (by sz) (by sz) (by sz) hx2 hy2 h)
    · simp only [e, if_false] at h
      have hx10 : x1 ≠ T.zero := by intro e; subst e; simp [isAP] at hxa
      have hy10 : y1 ≠ T.zero := by intro e; subst e; simp [isAP] at hya
      have hxa' : ∀ a b, x1 ≠ T.add a b := by intro a b e; subst e; simp [isAP] at hxa
      have hya' : ∀ a b, y1 ≠ T.add a b := by intro a b e; subst e; simp [isAP] at hya
      have h1 := sound_ltAP HV HL HT HS HC hx1 hy1 (by sz) (by sz) (by sz) hx10 hy10 hxa' hya' h
      have h2 := principal_mul_omega0_le (ap_principal HV hx1 (by sz) hxa)
        (ap_principal HV hy1 (by sz) hya) (ev_pos HV hx1 (by sz) hx10) h1
      exact ((sumb hx hxM).trans_le h2).trans_le le_self_add
  · rename_i x1 x2 y' hy'
    obtain ⟨hx1, hx2, hxa⟩ := isOT_add hx
    by_cases e : x1 = y
    · subst e; simp at h
    · have hy0 : y ≠ T.zero := by intro e'; subst e'; simp_all
      have hya : ∀ a b, y ≠ T.add a b := by intro a b e'; subst e'; simp_all
      have hx10 : x1 ≠ T.zero := by intro e; subst e; simp [isAP] at hxa
      have hxa' : ∀ a b, x1 ≠ T.add a b := by intro a b e; subst e; simp [isAP] at hxa
      have h' : ltAP x1 y = true := by simpa [e] using h
      have h1 := sound_ltAP HV HL HT HS HC hx1 hy (by sz) hyM (by sz) hx10 hy0 hxa' hya h'
      have hyap : isAP y = true := by
        cases y with
        | zero => exact absurd rfl hy0
        | add a b => exact absurd rfl (hya a b)
        | _ => rfl
      have h2 := principal_mul_omega0_le (ap_principal HV hx1 (by sz) hxa)
        (ap_principal HV hy hyM hyap) (ev_pos HV hx1 (by sz) hx10) h1
      exact (sumb hx hxM).trans_le h2
  · rename_i y1 y2 n1 n2
    obtain ⟨hy1, hy2, hya⟩ := isOT_add hy
    have c := sum_comp HV HL hy hyM
    by_cases e : x = y1
    · subst e; exact c.1
    · have hx0 : x ≠ T.zero := by intro e'; subst e'; simp_all
      have hxa : ∀ a b, x ≠ T.add a b := by intro a b e'; subst e'; simp_all
      have hy10 : y1 ≠ T.zero := by intro e; subst e; simp [isAP] at hya
      have hya' : ∀ a b, y1 ≠ T.add a b := by intro a b e; subst e; simp [isAP] at hya
      have h' : ltAP x y1 = true := by simpa [e] using h
      exact (sound_ltAP HV HL HT HS HC hx hy1 hxM (by sz) (by sz) hx0 hy10 hxa hya' h').trans c.1
  · rename_i x' y' h1 h2 h3 h4
    have hx0 : x ≠ T.zero := by intro e'; subst e'; simp_all
    have hy0 : y ≠ T.zero := by intro e'; subst e'; simp_all
    have hxa : ∀ a b, x ≠ T.add a b := by intro a b e'; subst e'; simp_all
    have hya : ∀ a b, y ≠ T.add a b := by intro a b e'; subst e'; simp_all
    exact sound_ltAP HV HL HT HS HC hx hy hxM hyM hS hx0 hy0 hxa hya h

#print axioms sound_lt

end cmp

end Z2Consistency.Sem
