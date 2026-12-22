/-
  Sem/Veblen.lean
  ===============
  The Veblen / Cantor-normal-form layer of the semantics:
  values of valid terms are positive, additive-principal terms denote additive
  principals, tails of sums are bounded, and normal-form components lie below.
-/
import Z2Consistency.Sem.Lemma337Sem

namespace Z2Consistency.Sem
open Cardinal Ordinal Z2Consistency.Core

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
theorem ap_principal (HS : Sound) {x : T} (hx : isOT x = true) (hap : isAP x = true) :
    IsPrincipal (· + ·) (ev x) := by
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
    have hf := psi_facts HS hx
    exact hullpt_principal (sub_principal (isOT_psi hx).2) hf.1.le hf.2

theorem ev_pos (HS : Sound) {x : T} (hx : isOT x = true) (hne : x ≠ T.zero) : 0 < ev x := by
  cases x with
  | zero => exact absurd rfl hne
  | Om => exact zero_le.trans_lt (Om_lt_dg 0) |>.trans_le' zero_le |> fun _ =>
      Cardinal.ord_pos.2 (Cardinal.aleph0_pos.trans aleph0_lt_aleph1)
  | I => exact zero_lt_II
  | add u v =>
    have hu := (isOT_add hx)
    have hu0 : u ≠ T.zero := by intro h; subst h; simp [isAP] at hu
    exact (ev_pos HS hu.1 hu0).trans_le le_self_add
  | phi b g => exact veblen_pos
  | dag t => exact zero_le.trans_lt (Om_lt_dg _)
  | psi p b =>
    have hf := psi_facts HS hx
    have hp0 : (0 : O) < ev p := zero_le.trans_lt hf.1
    have : (0 : O) < ev (T.psi p b) ∨ (0 : O) = ev (T.psi p b) := lt_or_eq_of_le zero_le
    rcases this with h | h
    · exact h
    · exfalso
      have := hf.2 0 (hull_zero _ _) hp0
      rw [← h] at this; exact _root_.lt_irrefl _ this

theorem le_ev_of_le (HS : Sound) {x y : T} (hx : isOT x = true) (hy : isOT y = true)
    (h : le x y = true) : ev x ≤ ev y := by
  unfold le at h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | h
  · exact le_rfl
  · exact (HS _ _ hx hy h).le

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

/-- Tails are bounded:  ⟦y⟧ < ⟦head y⟧ · ω  for valid y ≠ 0. -/
theorem tail_bound (HS : Sound) : ∀ {y : T}, isOT y = true → y ≠ T.zero →
    ev y < ev (head y) * ω := by
  intro y hy hne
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
    have hP := principal_mul_omega0 (ap_principal HS hu hap) (ev_pos HS hu hu0)
    have h1 : ev v < ev u * ω :=
      (ihv hv hv0).trans_le (mul_le_mul_left (le_ev_of_le HS hhv hu hle) _)
    exact hP.1 hP.2 h1
  | _ =>
    have h0 := ev_pos HS hy hne
    exact (principal_mul_omega0 (ap_principal HS hy (by simp [isAP])) h0).2

/-- Components of a valid sum lie strictly below it. -/
theorem sum_comp (HS : Sound) {u v : T} (h : isOT (T.add u v) = true) :
    ev u < ev (T.add u v) ∧ ev v < ev (T.add u v) := by
  obtain ⟨hu, hv, hap⟩ := isOT_add h
  have hv0 : v ≠ T.zero := by intro h'; subst h'; unfold isOT at h; simp at h
  have hle : le (head v) u = true := by
    unfold isOT at h; simp only [Bool.and_eq_true] at h; exact h.2
  have hhv : isOT (head v) = true := by
    rcases isOT_head hv with h' | h'
    · exact h'.1
    · exact absurd h' hv0
  show ev u < ev u + ev v ∧ ev v < ev u + ev v
  refine ⟨lt_add_of_pos_right _ (ev_pos HS hv hv0), ?_⟩
  have tb : ev v < ev u * ω :=
    (tail_bound HS hv hv0).trans_le (mul_le_mul_left (le_ev_of_le HS hhv hu hle) _)
  rcases (le_add_self : ev v ≤ ev u + ev v).lt_or_eq with h' | h'
  · exact h'
  · exact absurd (add_eq_right_iff_mul_omega0_le.1 h'.symm) (not_le.2 tb)

/-- A valid sum is not additively principal. -/
theorem sum_not_principal (HS : Sound) {u v : T} (h : isOT (T.add u v) = true) :
    ¬ IsPrincipal (· + ·) (ev (T.add u v)) := by
  intro hp
  obtain ⟨h1, h2⟩ := sum_comp HS h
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
theorem phi_comp (HS : Sound) : ∀ t : T, ∀ b g, t = T.phi b g → isOT t = true →
    ev b < ev t ∧ ev g < ev t := by
  have tri := tri_of_sound HS
  intro t
  induction t with
  | phi b g ihb ihg =>
    intro b0 g0 he ht
    cases he
    obtain ⟨hb, hg⟩ := isOT_phi ht
    have hnf : phiNF b g = true := by
      unfold isOT at ht; simp only [Bool.and_eq_true] at ht; exact ht.1.2
    obtain ⟨n1, n2, n3⟩ := phiNF_parts hnf
    show ev b < veblen (ev b) (ev g) ∧ ev g < veblen (ev b) (ev g)
    -- the γ-component
    have hG : ev g < veblen (ev b) (ev g) := by
      by_cases hsc : isSC g = true
      · have hgb : ev g ≤ ev b := by
          rcases (tri b g hb hg).1 with h | h | h
          · exact absurd ⟨hsc, h⟩ n2
          · rw [h]
          · exact (HS _ _ hg hb h).le
        exact (lt_veblen _).trans_le (veblen_left_monotone _ hgb)
      cases g with
      | zero => exact veblen_pos
      | add u v =>
        refine (right_le_veblen _ _).lt_of_ne fun e => sum_not_principal HS hg ?_
        rw [e]
        obtain ⟨c, hc⟩ := veblen_mem_range_opow (ev b) (ev (T.add u v))
        rw [← hc]; exact isPrincipal_add_omega0_opow c
      | phi b' g' =>
        have hbb : ev b' ≤ ev b := by
          rcases (tri b b' hb (isOT_phi hg).1).1 with h | rfl | h
          · simp [n3 b' g' rfl] at h
          · exact le_rfl
          · exact (HS _ _ (isOT_phi hg).1 hb h).le
        obtain ⟨-, i2⟩ := ihg b' g' rfl hg
        show veblen (ev b') (ev g') < veblen (ev b) (veblen (ev b') (ev g'))
        rw [veblen_lt_veblen_veblen_iff hbb]
        exact i2.trans_le (veblen_left_monotone _ hbb)
      | _ => simp [isSC] at hsc
    refine ⟨?_, hG⟩
    -- the β-component
    by_cases hg0 : g = T.zero
    · subst hg0
      show ev b < veblen (ev b) 0
      cases b with
      | zero => simp [ev]
      | add u v =>
        refine (left_le_veblen _ _).lt_of_ne fun e => sum_not_principal HS hb ?_
        rw [e]
        obtain ⟨c, hc⟩ := veblen_mem_range_opow (ev (T.add u v)) 0
        rw [← hc]; exact isPrincipal_add_omega0_opow c
      | phi b1 g1 =>
        obtain ⟨j1, j2⟩ := ihb b1 g1 rfl hb
        refine (left_le_veblen _ _).lt_of_ne fun e => ?_
        -- c = φ(b1,g1) would be a fixed point of φ(·,0) above b1, g1
        have e' : veblen (ev b1) (ev (T.phi b1 g1)) = ev (T.phi b1 g1) := by
          conv_lhs => rw [e]
          rw [veblen_veblen_of_lt j1, ← e]
        have := (veblen_right_strictMono (ev b1)) j2
        rw [e'] at this
        exact _root_.lt_irrefl _ this
      | _ => exact absurd ⟨rfl, by simp [isSC]⟩ n1
    · have := (veblen_right_strictMono (ev b)) (ev_pos HS hg hg0)
      exact (left_le_veblen (ev b) 0).trans_lt this
  | _ => intro b g he; cases he

#print axioms phi_comp

end Z2Consistency.Sem
