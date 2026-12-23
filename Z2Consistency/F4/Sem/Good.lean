/-
  F4/Sem/Good.lean
  ================
  `Good x y` from `Good` on smaller pairs: every clause of the order is exact.
-/
import Z2Consistency.F4.Sem.Compare

namespace Z2Consistency.F4.Sem
set_option linter.all false
open Cardinal Ordinal Z2Consistency.F4
open Z2Consistency.F2.Sem
open Z2Consistency.F3.Sem (Crt nx lt_nx nx_reg nx_le sm sm_eq sm_spec sm_lt Col reg_crt crt_ord crt_fix veb_prin sum_not_prin Crt.prin)
open Z2Consistency.Sem (O Om II II_inacc zero_lt_II Om_lt_II principal_mul_omega0
  principal_mul_omega0_le decomp_unique ord_principal)

section
variable [H0 : HasLC]
include H0
variable {M S : Nat} (HV : VB M) (L : HL M) (H : HB M S)

include HV L in
theorem sum_tail_lt {u v : T} (h : isOT (.add u v) = true) (hM : sizeOf (T.add u v) ≤ M) :
    ev v < ev u * ω := by
  have HL' := SL_of_HL L
  obtain ⟨hu, hv, hap, hv0, hle⟩ := isOT_add h
  have hhv : isOT (head v) = true := by
    rcases isOT_head hv with h' | h'
    · exact h'.1
    · exact absurd h' hv0
  have hsh := size_head_le v
  exact (tail_bound HV HL' hv (by sz) hv0).trans_le
    (mul_le_mul_left (le_ev_of_le HL' hhv hu (by sz) (by sz) hle) _)

/-! ### Converse K-lemma -/
include HV L H in
theorem klt_of_hull : ∀ x δ a : T, sizeOf x ≤ M → sizeOf δ ≤ M → sizeOf a ≤ M →
    sizeOf x + sizeOf δ < S → sizeOf x + sizeOf a < S →
    isOT x = true → isOT δ = true → isOT a = true →
    Hull (B * ev a) (ev δ) (ev x) → Klt δ x a = true := by
  intro x δ a
  have HL' := SL_of_HL L
  have HT := TL_of_HL L
  induction x with
  | zero | Om | I => intros; rw [Klt.eq_def]
  | add u v ihu ihv =>
    intro hxM hδM haM h1 h2 hx hδ ha hH
    obtain ⟨hu, hv, hap, -⟩ := isOT_add hx
    rw [ev_add] at hH
    have hu0 : u ≠ T.zero := by intro e; subst e; simp [isAP] at hap
    rw [Hull_eq] at hH
    obtain ⟨g1, g2⟩ := gen_add_inv hH (ev u) (ev v) (ap_principal HV hu (by sz) hap)
      (ev_pos HV hu (by sz) hu0) (sum_tail_lt HV L hx hxM) rfl
    rw [← Hull_eq] at g1 g2
    rw [Klt.eq_def]; simp only [Bool.and_eq_true]
    exact ⟨ihu (by sz) hδM haM (by sz) (by sz) hu hδ ha g1, ihv (by sz) hδM haM (by sz) (by sz) hv hδ ha g2⟩
  | phi u v ihu ihv =>
    intro hxM hδM haM h1 h2 hx hδ ha hH
    obtain ⟨hu, hv, -⟩ := isOT_phi hx
    obtain ⟨c1, c2⟩ := phi_comp HV HL' HT _ u v rfl hx hxM
    rw [ev_phi] at hH c1 c2
    rw [Hull_eq] at hH
    obtain ⟨g1, g2⟩ := gen_phi_inv c1 c2 hH rfl
    rw [← Hull_eq] at g1 g2
    rw [Klt.eq_def]; simp only [Bool.and_eq_true]
    exact ⟨ihu (by sz) hδM haM (by sz) (by sz) hu hδ ha g1, ihv (by sz) hδM haM (by sz) (by sz) hv hδ ha g2⟩
  | Ib t iht =>
    intro hxM hδM haM h1 h2 hx hδ ha hH
    obtain ⟨hw, tO⟩ := isOT_Ib hx
    rw [Klt.eq_def]; simp only [Bool.or_eq_true]
    by_cases hl : ev (T.Ib t) < ev δ
    · exact Or.inl ((H _ _ hxM hδM h1 hx hδ).1.2 hl)
    · exact Or.inr (iht (by sz) hδM haM (by sz) (by sz) tO hδ ha (coll_out HV hx hw hxM hH hl).2.2.1)
  | dc k t u iht ihu =>
    intro hxM hδM haM h1 h2 hx hδ ha hH
    obtain ⟨hw, tO, uO⟩ := isOT_dc hx
    rw [Klt.eq_def]; simp only [Bool.or_eq_true, Bool.and_eq_true]
    by_cases hl : ev (T.dc k t u) < ev δ
    · exact Or.inl ((H _ _ hxM hδM h1 hx hδ).1.2 hl)
    · obtain ⟨-, -, g1, g2, -⟩ := coll_out HV hx hw hxM hH hl
      exact Or.inr ⟨iht (by sz) hδM haM (by sz) (by sz) tO hδ ha g1, ihu (by sz) hδM haM (by sz) (by sz) uO hδ ha g2⟩
  | dag k t iht =>
    intro hxM hδM haM h1 h2 hx hδ ha hH
    have ht := isOT_dag_sub hx
    rw [Klt.eq_def]; simp only [Bool.or_eq_true]
    by_cases hl : ev (T.dag k t) < ev δ
    · exact Or.inl ((H _ _ hxM hδM h1 hx hδ).1.2 hl)
    refine Or.inr (iht (by sz) hδM haM (by sz) (by sz) ht hδ ha ?_)
    by_cases hw : wd (.dag k t) = .zero
    · obtain ⟨hc, hlt, -⟩ := ev_okd HV t ht hw (by sz) (isOT_dag hx hw).2
      rw [ev_dag hw] at hH hl
      exact (hull_dg_inv hH hc hlt).resolve_left hl
    · exact (coll_out HV hx hw hxM hH hl).2.2.1
  | psi p y b ihp ihy ihb =>
    intro hxM hδM haM h1 h2 hx hδ ha hH
    obtain ⟨hpO, hyO, hbO⟩ := isOT_psi_sub hx
    rw [Klt.eq_def]; simp only [Bool.or_eq_true, Bool.and_eq_true]
    by_cases hl : ev (T.psi p y b) < ev δ
    · exact Or.inl ((H _ _ hxM hδM h1 hx hδ).1.2 hl)
    · obtain ⟨hba, hbH, hpH, hyH⟩ : ixT b y < B * ev a ∧ Hull (B * ev a) (ev δ) (ev b) ∧
          Hull (B * ev a) (ev δ) (ev p) ∧ Hull (B * ev a) (ev δ) (ev y) := by
        by_cases hw : wd p = .zero
        · exact psi_inv HV hx hw hxM hH hl
        · obtain ⟨-, i, c1, c2, c3⟩ := coll_out HV hx hw hxM hH hl
          exact ⟨i, c2, c1, c3⟩
      have hba' : ev b < ev a := B_lt.1 ((B_le_ix _ _).trans_lt hba)
      exact Or.inr ⟨⟨⟨(H _ _ (by sz) haM (by sz) hbO ha).1.2 hba',
        ihp (by sz) hδM haM (by sz) (by sz) hpO hδ ha hpH⟩,
        ihb (by sz) hδM haM (by sz) (by sz) hbO hδ ha hbH⟩,
        ihy (by sz) hδM haM (by sz) (by sz) hyO hδ ha hyH⟩

include HV L H in
theorem klt_iff {x δ a : T} (hx : isOT x = true) (hδ : isOT δ = true) (ha : isOT a = true)
    (hxM : sizeOf x ≤ M) (hδM : sizeOf δ ≤ M) (haM : sizeOf a ≤ M)
    (h1 : sizeOf x + sizeOf δ < S) (h2 : sizeOf x + sizeOf a < S) (hD : TD (ev δ)) :
    Klt δ x a = true ↔ Hull (B * ev a) (ev δ) (ev x) :=
  ⟨klt_hull HV (SB_of_HB H) x δ a hxM hδM haM h1 h2 hx hδ ha hD,
   klt_of_hull HV L H x δ a hxM hδM haM h1 h2 hx hδ ha⟩

include H in
theorem le_iff' {x y : T} (hx : isOT x = true) (hy : isOT y = true) (hxM : sizeOf x ≤ M)
    (hyM : sizeOf y ≤ M) (h : sizeOf x + sizeOf y < S) :
    (x = y ∨ lt x y = true) ↔ ev x ≤ ev y := by
  obtain ⟨g1, g2⟩ := H x y hxM hyM h hx hy
  rw [le_iff_lt_or_eq, g1]
  exact ⟨fun h => h.elim (fun e => Or.inr (by rw [e])) Or.inl, fun h => h.elim Or.inr (fun e => Or.inl (g2 e))⟩

include H in
theorem kge_dich : ∀ x δ b : T, sizeOf x ≤ M → sizeOf b ≤ M → sizeOf x + sizeOf b < S →
    isOT x = true → isOT b = true → (Kge δ x b = true ↔ ¬ Klt δ x b = true) := by
  intro x δ b
  induction x with
  | zero | Om | I => intros; rw [Klt.eq_def, Kge.eq_def]; simp
  | add u v ihu ihv =>
    intro a1 a2 a3 hx hb
    obtain ⟨hu, hv, -⟩ := isOT_add hx
    have i1 := ihu (by sz) a2 (by sz) hu hb; have i2 := ihv (by sz) a2 (by sz) hv hb
    rw [Klt.eq_def, Kge.eq_def]; simp only [Bool.or_eq_true, Bool.and_eq_true, i1, i2]; tauto
  | phi u v ihu ihv =>
    intro a1 a2 a3 hx hb
    obtain ⟨hu, hv, -⟩ := isOT_phi hx
    have i1 := ihu (by sz) a2 (by sz) hu hb; have i2 := ihv (by sz) a2 (by sz) hv hb
    rw [Klt.eq_def, Kge.eq_def]; simp only [Bool.or_eq_true, Bool.and_eq_true, i1, i2]; tauto
  | dag k t iht =>
    intro a1 a2 a3 hx hb
    have i1 := iht (by sz) a2 (by sz) (isOT_dag_sub hx) hb
    rw [Klt.eq_def, Kge.eq_def]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, i1]
    tauto
  | Ib t iht =>
    intro a1 a2 a3 hx hb
    have i1 := iht (by sz) a2 (by sz) (isOT_Ib hx).2 hb
    rw [Klt.eq_def, Kge.eq_def]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, i1]
    tauto
  | dc k t u iht ihu =>
    intro a1 a2 a3 hx hb
    have i1 := iht (by sz) a2 (by sz) (isOT_dc hx).2.1 hb
    have i2 := ihu (by sz) a2 (by sz) (isOT_dc hx).2.2 hb
    rw [Klt.eq_def, Kge.eq_def]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, i1, i2]
    tauto
  | psi p y c ihp ihy ihc =>
    intro a1 a2 a3 hx hb
    obtain ⟨hpO, hyO, hcO⟩ := isOT_psi_sub hx
    have i1 := ihp (by sz) a2 (by sz) hpO hb
    have i3 := ihy (by sz) a2 (by sz) hyO hb
    have i4 := ihc (by sz) a2 (by sz) hcO hb
    have k : (b = c ∨ lt b c = true) ↔ ¬ lt c b = true := by
      rw [le_iff' H hb hcO a2 (by sz) (by sz), (H c b (by sz) a2 (by sz) hcO hb).1, not_lt]
    rw [Klt.eq_def, Kge.eq_def]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq, i1, i3, i4, k,
      not_or, not_and_or]

include HV L H in
theorem kge_iff {x δ a : T} (hx : isOT x = true) (hδ : isOT δ = true) (ha : isOT a = true)
    (hxM : sizeOf x ≤ M) (hδM : sizeOf δ ≤ M) (haM : sizeOf a ≤ M)
    (h1 : sizeOf x + sizeOf δ < S) (h2 : sizeOf x + sizeOf a < S) (hD : TD (ev δ)) :
    Kge δ x a = true ↔ ¬ Hull (B * ev a) (ev δ) (ev x) := by
  rw [kge_dich H x δ a hxM haM h2 hx ha, klt_iff HV L H hx hδ ha hxM hδM haM h1 h2 hD]

/-! ### Case 5 -/
include HV in
/-- π, b, ν ∈ C_b(ψ^ν_π(b)). -/
theorem psi_own {p x b : T} (hx : isOT (.psi p x b) = true) (h0 : wd p = .zero) (hxM : sizeOf (T.psi p x b) ≤ M) :
    Hull (B * ev b) (ev (.psi p x b)) (ev p) ∧ Hull (B * ev b) (ev (.psi p x b)) (ev b) ∧
    Hull (B * ev b) (ev (.psi p x b)) (ev x) := by
  have hv := (HV _ hxM hx).1 h0
  rcases isOT_psi hx h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, -⟩
  · simp only [SV0] at hv
    rw [ev_Om, ev_zero, ev_psiOm]
    exact ⟨hull_om _ _, Hull_mono le_rfl zero_le hv, hull_zero _ _⟩
  · simp only [SV0] at hv
    rw [ev_I, ev_zero, ev_psiI]
    exact ⟨hull_ii _ _, hv, hull_zero _ _⟩
  · have hN := ((SV0_psi h1 h2).1 hv).1
    rw [ev_psi h1 h2 h0]
    exact ⟨hN.np, hN.nb, hN.nx⟩

include HV L H in
theorem case5_iff {p x b q y a : T} (p0' : wd p = .zero) (q0 : wd q = .zero) (hβ : isOT (.psi p x b) = true)
    (hα : isOT (.psi q y a) = true) (hβM : sizeOf (T.psi p x b) ≤ M)
    (hαM : sizeOf (T.psi q y a) ≤ M) (hS : sizeOf (T.psi p x b) + sizeOf (T.psi q y a) ≤ S) :
    case5 (.psi p x b) (.psi q y a) = true ↔ ev (.psi p x b) < ev (.psi q y a) := by
  obtain ⟨hp, hx, hb⟩ := isOT_psi_sub hβ
  obtain ⟨hq, hy, ha⟩ := isOT_psi_sub hα
  obtain ⟨f1, f2⟩ := psi_facts HV hβ p0' hβM
  obtain ⟨g1, g2⟩ := psi_facts HV hα q0 hαM
  obtain ⟨o1, o2, o3⟩ := psi_own HV hβ p0' hβM
  obtain ⟨r1, r2, r3⟩ := psi_own HV hα q0 hαM
  have tα := TD_sc HV hα hαM rfl q0
  have tβ := TD_sc HV hβ hβM rfl p0'
  have ea := le_iff' H hp hα (by sz) hαM (by sz)
  have k1 := klt_iff HV L H hp hα ha (by sz) hαM (by sz) (by sz) (by sz) tα
  have k2 := klt_iff HV L H hb hα ha (by sz) hαM (by sz) (by sz) (by sz) tα
  have k4 := klt_iff HV L H hx hα ha (by sz) hαM (by sz) (by sz) (by sz) tα
  have m1 := kge_iff HV L H hq hβ hb (by sz) hβM (by sz) (by sz) (by sz) tβ
  have m2 := kge_iff HV L H ha hβ hb (by sz) hβM (by sz) (by sz) (by sz) tβ
  have m4 := kge_iff HV L H hy hβ hb (by sz) hβM (by sz) (by sz) (by sz) tβ
  obtain ⟨b1, b2⟩ := H b a (by sz) (by sz) (by sz) hb ha
  have b3 := (H a b (by sz) (by sz) (by sz) ha hb).1
  have b4 : b = a ↔ ev b = ev a := ⟨fun h => by rw [h], b2⟩
  obtain ⟨c1, c2⟩ := H p q (by sz) (by sz) (by sz) hp hq
  have c3 := (H q p (by sz) (by sz) (by sz) hq hp).1
  have c4 : p = q ↔ ev p = ev q := ⟨fun h => by rw [h], c2⟩
  have d1 := (H (.psi p x b) q hβM (by sz) (by sz) hβ hq).1
  obtain ⟨e1, xx⟩ := H x y (by sz) (by sz) (by sz) hx hy
  rw [case5.eq_def]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ea, k1, k2, k4, m1, m2, m4,
    b1, b3, b4, c3, c4, d1, e1]
  set β := ev (T.psi p x b) with hβe
  set α := ev (T.psi q y a) with hαe
  have ixα : B * ev a ≤ ixT a y := B_le_ix _ _
  have ixβ : B * ev b ≤ ixT b x := B_le_ix _ _
  constructor
  · rintro (((((h | h) | h) | h) | h) | h)
    · exact f1.trans_le h
    · obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h6⟩ := h
      exact g2 _ (psi_into_hull HV hβ p0' hβM ((ixT_lt HV hβ hβM h1).trans_le ixα)
        (Hull_mono ixα le_rfl h3) (Hull_mono ixα le_rfl h4) (Hull_mono ixα le_rfl h6)) h2
    · obtain ⟨h1, h2⟩ := h
      by_contra hle; push Not at hle
      have m := (B_lt.2 h1).le
      rcases h2 with (h2 | h2) | h2
      · exact h2 (Hull_mono m hle r1)
      · exact h2 (Hull_mono m hle r2)
      · exact h2 (Hull_mono m hle r3)
    · obtain ⟨⟨h1, h2⟩, h3⟩ := h
      by_contra hle; push Not at hle
      exact h3 (Hull_mono (by rw [h1]) hle r1)
    · obtain ⟨⟨⟨h1, h2⟩, h4⟩, h5⟩ := h
      have hix : ixT b x < ixT a y := by unfold ixT; rw [h1]; exact ix_mono h5
      exact g2 _ (psi_into_hull HV hβ p0' hβM hix (h2 ▸ Hull_mono ixα le_rfl r1)
        (h1 ▸ Hull_mono ixα le_rfl r2) (Hull_mono ixα le_rfl h4)) (h2 ▸ f1)
    · obtain ⟨⟨h1, h2⟩, h3⟩ := h
      by_contra hle; push Not at hle
      exact h3 (Hull_mono (by rw [h1]) hle r3)
  · intro h
    by_cases hpa : ev p ≤ α
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hpa))))
    push Not at hpa
    rcases lt_trichotomy (ev b) (ev a) with hba | hba | hba
    · have m := (B_lt.2 hba).le
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨⟨⟨hba, h.trans g1⟩, Hull_mono m h.le o1⟩,
        Hull_mono m h.le o2⟩, Hull_mono m h.le o3⟩))))
    · rcases lt_trichotomy (ev p) (ev q) with hpq | hpq | hpq
      · exact absurd (g2 _ (Hull_mono (by rw [hba]; exact ixα) h.le o1) hpq) hpa.not_gt
      · by_cases hh : Hull (B * ev b) β (ev y)
        · rcases lt_trichotomy (ev x) (ev y) with g | g | g
          · exact Or.inl (Or.inr ⟨⟨⟨hba, hpq⟩, Hull_mono (by rw [hba]) h.le o3⟩, g⟩)
          · exfalso
            have t2 := xx g; have t3 := b2 hba; have t4 := c2 hpq
            subst t2; subst t3; subst t4
            exact _root_.lt_irrefl _ h
          · exfalso
            have hix : ixT a y < ixT b x := by unfold ixT; rw [hba]; exact ix_mono g
            have := f2 _ (psi_into_hull HV hα q0 hαM hix (hpq ▸ Hull_mono ixβ le_rfl o1)
              (hba ▸ Hull_mono ixβ le_rfl o2) (Hull_mono ixβ le_rfl hh)) hpa
            exact absurd h this.not_gt
        · exact Or.inr ⟨⟨hba, hpq⟩, hh⟩
      · refine Or.inl (Or.inl (Or.inr ⟨⟨hba, hpq⟩, fun hc => ?_⟩))
        have := f2 _ (Hull_mono ixβ le_rfl hc) hpq
        exact absurd (this.trans h) g1.not_gt
    · refine Or.inl (Or.inl (Or.inl (Or.inr ⟨hba, ?_⟩)))
      by_contra hc; push Not at hc
      obtain ⟨⟨q1, q2⟩, q4⟩ := hc
      have := f2 _ (psi_into_hull HV hα q0 hαM ((ixT_lt HV hα hαM hba).trans_le ixβ)
        (Hull_mono ixβ le_rfl q1) (Hull_mono ixβ le_rfl q2) (Hull_mono ixβ le_rfl q4)) hpa
      exact absurd h this.not_gt
end

#print axioms case5_iff
end Z2Consistency.F4.Sem
