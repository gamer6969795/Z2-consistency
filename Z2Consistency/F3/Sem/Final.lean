/-
  F3/Sem/Final.lean
  =================
  `Good x y` for all shapes, the joint induction, and the linear order on coded terms
  (nested collapses and one level of Mostowski collapse), under `LC`.
-/
import Z2Consistency.F3.Sem.Good

namespace Z2Consistency.F3.Sem
set_option linter.all false
open Cardinal Ordinal Z2Consistency.F3
open Z2Consistency.F2.Sem
open Z2Consistency.Sem (O Om II II_inacc veblen_lt_ord zero_lt_II Om_lt_II principal_mul_omega0
  principal_mul_omega0_le decomp_unique decomp_principal ord_principal)

/-! ### The order on strongly critical terms, clause by clause -/

theorem c2_dp {t p x a : T} : case2 (.dag t) (.psi p x a) = false := by rw [case2.eq_def]
theorem c2_pd {t p x a : T} : case2 (.psi p x a) (.dag t) = false := by rw [case2.eq_def]
theorem c2_pp {p x a q y b : T} : case2 (.psi p x a) (.psi q y b) = false := by rw [case2.eq_def]
theorem c3_dd {t s : T} : case3 (.dag t) (.dag s) = false := by rw [case3.eq_def]
theorem c3_dp {t p x a : T} (h : p ≠ .I) : case3 (.dag t) (.psi p x a) = false := by
  rw [case3.eq_def]; cases p <;> simp_all
theorem c3_pd {t p x a : T} (h : p ≠ .I) : case3 (.psi p x a) (.dag t) = false := by
  rw [case3.eq_def]; cases p <;> simp_all
theorem c3_pp {p x a q y b : T} : case3 (.psi p x a) (.psi q y b) = false := by
  rw [case3.eq_def]; cases p <;> cases q <;> rfl
theorem c4_dd {t s : T} : case4 (.dag t) (.dag s) = false := by rw [case4.eq_def]
theorem c4_dp {t p x a s : T} (h : top p = .dag s) : case4 (.dag t) (.psi p x a) =
    (stOrZero t && stOrZero s && (decide (T.dag t = s) || lt (.dag t) s)) := by
  rw [case4.eq_def]; simp only; split <;> simp_all
theorem c4_dI {t x a : T} : case4 (.dag t) (.psi .I x a) = false := by
  rw [case4.eq_def]; simp only; split <;> simp_all [top]
theorem c4_pd {t p x a s : T} (h : top p = .dag s) : case4 (.psi p x a) (.dag t) =
    (stOrZero s && stOrZero t && lt s (.dag t)) := by
  rw [case4.eq_def]; simp only; split <;> simp_all
theorem c4_Id {t x a : T} : case4 (.psi .I x a) (.dag t) = false := by
  rw [case4.eq_def]; simp only; split <;> simp_all [top]
theorem c4_pp {p x a q y b : T} : case4 (.psi p x a) (.psi q y b) = false := by rw [case4.eq_def]
theorem c5_dd {t s : T} : case5 (.dag t) (.dag s) = false := by rw [case5.eq_def]
theorem c5_dp {t p x a : T} : case5 (.dag t) (.psi p x a) = false := by rw [case5.eq_def]
theorem c5_pd {t p x a : T} : case5 (.psi p x a) (.dag t) = false := by rw [case5.eq_def]
theorem c7_dd {t s : T} : case7 (.dag t) (.dag s) = false := by rw [case7.eq_def]
theorem c7_dp {t p x a : T} : case7 (.dag t) (.psi p x a) = false := by rw [case7.eq_def]
theorem c7_pd {t p x a : T} : case7 (.psi p x a) (.dag t) = false := by rw [case7.eq_def]
theorem c7_Ip {x a q y b : T} : case7 (.psi .I x a) (.psi q y b) = false := by
  rw [case7.eq_def]; simp only; split <;> simp_all [top]
theorem c7_pI {x a q y b : T} : case7 (.psi q y b) (.psi .I x a) = false := by
  rw [case7.eq_def]; simp only; split <;> simp_all [top]
theorem c7_pp {p x b q y a t s : T} (h : top p = .dag t) (h' : top q = .dag s) :
    case7 (.psi p x b) (.psi q y a) = (stOrZero t && stOrZero s && !(decide (t = s))
      && (lt (.dag t) (.psi q y a) || (lt (.psi p x b) (.dag s) && lt (.dag s) (.dag t)))) := by
  rw [case7.eq_def]; simp only; split <;> simp_all

/-- The clauses for two uncollapsed terms. -/
def old (a b : T) : Bool :=
  match a, b with
  | .psi .Om x u, .psi .Om y v => case5 (.psi .Om x u) (.psi .Om y v)
  | .psi .Om _ _, _ => true
  | _, .psi .Om _ _ => false
  | .Om, _ => true
  | _, .Om => false
  | a', b' => case2 a' b' || case3 a' b' || case4 a' b' || case5 a' b' || case7 a' b'
theorem ltSC_w0 {a b : T} (wa : wd a = .zero) (wb : wd b = .zero) (h : a ≠ b) (h1 : b ≠ .I) (h2 : a ≠ .I) :
    ltSC a b = old a b := by
  rw [ltSC.eq_def]
  simp only [h, h1, h2, wa, wb, if_false, ne_eq, not_true_eq_false, dite_false]
  cases a with
  | psi p _ _ => cases p <;> (cases b with | psi q _ _ => cases q <;> rfl | _ => rfl)
  | _ => cases b with | psi q _ _ => cases q <;> rfl | _ => rfl
theorem ltSC_same {a b : T} (wa : wd a ≠ .zero) (hw : wd b = wd a) (h : a ≠ b) :
    ltSC a b = lt (un (wd a) (top (wd a)) a) (un (wd a) (top (wd a)) b) := by
  have h1 : b ≠ .I := by rintro rfl; exact wa hw.symm
  have h2 : a ≠ .I := by rintro rfl; exact wa rfl
  rw [ltSC.eq_def]
  simp only [h, h1, h2, wa, hw, if_false, ne_eq, not_false_eq_true, dite_true]
theorem ltSC_diff {a b : T} (wa : wd a ≠ .zero) (wb : wd b ≠ .zero) (hw : wd b ≠ wd a) :
    ltSC a b = lt (wd a) (wd b) := by
  have h : a ≠ b := by rintro rfl; exact hw rfl
  have h1 : b ≠ .I := by rintro rfl; exact wb rfl
  have h2 : a ≠ .I := by rintro rfl; exact wa rfl
  rw [ltSC.eq_def]
  simp only [h, h1, h2, wa, wb, hw, if_false, ne_eq, not_false_eq_true, dite_true, dite_false]
theorem ltSC_l {a b : T} (wa : wd a ≠ .zero) (wb : wd b = .zero) (h1 : b ≠ .I) : ltSC a b = lt (wd a) b := by
  have h : a ≠ b := by rintro rfl; exact wa wb
  have h2 : a ≠ .I := by rintro rfl; exact wa rfl
  rw [ltSC.eq_def]
  simp only [h, h1, h2, wa, wb, if_false, ne_eq, not_false_eq_true, not_true_eq_false, dite_true, dite_false]
theorem ltSC_r {a b : T} (wa : wd a = .zero) (wb : wd b ≠ .zero) (h2 : a ≠ .I) :
    ltSC a b = (decide (a = wd b) || lt a (wd b)) := by
  have h : a ≠ b := by rintro rfl; exact wb wa
  have h1 : b ≠ .I := by rintro rfl; exact wb rfl
  rw [ltSC.eq_def]
  simp only [h, h1, h2, wa, wb, if_false, ne_eq, not_false_eq_true, not_true_eq_false, dite_true, dite_false]

/-- † and ψ_π, π ≠ Ω: the general clauses of Def. 3.35 apply. -/
def Mid (x : T) : Prop := (∃ t, x = .dag t) ∨ ∃ p z b, x = .psi p z b ∧ p ≠ .Om
theorem ltSC_mid {x y : T} (hx : Mid x) (hy : Mid y) (wx : wd x = .zero) (wy : wd y = .zero) (h : x ≠ y) :
    ltSC x y = (case2 x y || case3 x y || case4 x y || case5 x y || case7 x y) := by
  have e := ltSC_w0 wx wy h (by rcases hy with ⟨t, rfl⟩ | ⟨p, z, b, rfl, hp⟩ <;> simp)
    (by rcases hx with ⟨t, rfl⟩ | ⟨p, z, b, rfl, hp⟩ <;> simp)
  rw [e]
  rcases hx with ⟨t, rfl⟩ | ⟨p, z, b, rfl, hp⟩ <;> rcases hy with ⟨s, rfl⟩ | ⟨q, w, a, rfl, hq⟩
  · simp [old]
  · cases q <;> simp_all [old]
  · cases p <;> simp_all [old]
  · cases p <;> cases q <;> simp_all [old]

section
variable [H0 : HasLC]
include H0
variable {M S : Nat} (HV : VB M) (L : HL M) (H : HB M S)

theorem dg_lt_iff {t s : O} (hs : StC s) : dg t ≤ s ↔ dg t < dg s := by
  refine ⟨fun h => h.trans_lt (lt_dg s), fun h => ?_⟩
  have : t < s := by
    by_contra hc; push Not at hc
    exact absurd h (not_lt.2 (dg_mono hc))
  exact dg_le_StC hs this
theorem dg_lt_psiI {t a : O} : t < psiI a ↔ dg t < psiI a :=
  ⟨fun h => (psiI_spec a).2.1.2 _ h, fun h => (lt_dg t).trans h⟩
theorem psiI_lt_dg {s b : O} : psiI b ≤ s ↔ psiI b < dg s := by
  refine ⟨fun h => h.trans_lt (lt_dg s), fun h => ?_⟩
  by_contra hc; push Not at hc
  exact absurd h (dg_lt_psiI.1 hc).not_gt

omit H0 in
/-- Shapes of valid SC terms. -/
theorem sc_shape {x : T} (hx : isOT x = true) (h0 : wd x = .zero) (h : isSC x = true) : x = .Om ∨ x = .I ∨
    (∃ t, x = .dag t ∧ isOT t = true ∧ stOrZero t = true) ∨
    (∃ b, x = .psi .Om .zero b ∧ isOT b = true) ∨ (∃ b, x = .psi .I .zero b ∧ isOT b = true) ∨
    (∃ p y b, x = .psi p y b ∧ p ≠ .Om ∧ p ≠ .I ∧ ∃ s, top p = .dag s ∧ isOT s = true ∧ stOrZero s = true) := by
  cases x with
  | zero | add _ _ | phi _ _ => simp [isSC] at h
  | Om => exact Or.inl rfl
  | I => exact Or.inr (Or.inl rfl)
  | Ib t => exact absurd h0 (isOT_Ib hx)
  | dag t => exact Or.inr (Or.inr (Or.inl ⟨t, rfl, isOT_dag hx h0⟩))
  | psi p y b =>
    have hb := (isOT_psi_sub hx).2.2
    rcases isOT_psi hx h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl, hb⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl, hb⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, y, b, rfl, h1, h2, h3⟩))))

include HV H in
theorem case7_sound {p x b q y a t s : T} (p0' : wd p = .zero) (q0 : wd q = .zero) (hβ : isOT (.psi p x b) = true)
    (hα : isOT (.psi q y a) = true) (tp : top p = .dag t) (tq : top q = .dag s)
    (hβM : sizeOf (T.psi p x b) ≤ M) (hαM : sizeOf (T.psi q y a) ≤ M)
    (hS : sizeOf (T.psi p x b) + sizeOf (T.psi q y a) ≤ S)
    (h : case7 (.psi p x b) (.psi q y a) = true) :
    ev (.psi p x b) < ev (.psi q y a) := by
  obtain ⟨l1, u1⟩ := chain_pos HV p x b t hβ p0' hβM tp
  obtain ⟨tO, tt⟩ := top_valid p t (isOT_psi_sub hβ).1 p0' tp
  obtain ⟨sO, ss⟩ := top_valid q s (isOT_psi_sub hα).1 q0 tq
  have z1 := size_top p; have z2 := size_top q; rw [tp] at z1; rw [tq] at z2
  have tD := isOT_dag_mk tO tt; have sD := isOT_dag_mk sO ss
  have dt := ev_dag (wd_dag_st tt); have ds := ev_dag (wd_dag_st ss)
  rw [c7_pp tp tq] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h.2 with h | ⟨h1, h2⟩
  · exact u1.trans (dt ▸ (H _ _ (by sz) hαM (by sz) tD hα).1.1 h)
  · exfalso
    have e2 := (H _ _ hβM (by sz) (by sz) hβ sD).1.1 h1
    rw [ds] at e2
    have e3 := (H _ _ (by sz) (by sz) (by sz) sD tD).1.1 h2
    rw [ds, dt] at e3
    exact absurd e3 (not_lt.2 (dg_le_of_lt (l1.trans e2)))

include HV L H in
theorem ltSC_iff0 {x y : T} (wx : wd x = .zero) (wy : wd y = .zero) (hx : isOT x = true) (hy : isOT y = true) (hxM : sizeOf x ≤ M)
    (hyM : sizeOf y ≤ M) (hS : sizeOf x + sizeOf y ≤ S) (sx : isSC x = true) (sy : isSC y = true) :
    ltSC x y = true ↔ ev x < ev y := by
  by_cases hxy : x = y
  · subst hxy; simp [ltSC_self]
  have c5 : ∀ {p z b q w a}, x = .psi p z b → y = .psi q w a →
      (case5 x y = true ↔ ev x < ev y) := by
    intro p z b q w a h1 h2; subst h1; subst h2
    exact case5_iff HV L H wx wy hx hy hxM hyM hS
  have up : ∀ {z : T}, isOT z = true → wd z = .zero → isSC z = true → sizeOf z ≤ M → z ≠ .I → ev z < II := by
    intro z hz wz sz hzM hI
    rcases sc_shape hz wz sz with rfl | rfl | ⟨t, rfl, -, ht⟩ | ⟨b, rfl, -⟩ | ⟨b, rfl, -⟩ | ⟨p, z, b, rfl, p1, p2, s, tp, -, hss⟩
    · rw [ev_Om]; exact Om_lt_II
    · exact absurd rfl hI
    · rw [ev_dag wz]; exact dg_lt_II (ev_stOrZero t ht).2
    · rw [ev_psiOm]; exact (psiOm_spec _).1.trans Om_lt_II
    · rw [ev_psiI]; exact (psiI_spec _).1
    · exact (chain_pos HV _ _ _ s hz wz hzM tp).2.trans (dg_lt_II (ev_stOrZero s hss).2)
  by_cases yI : y = .I
  · subst yI
    have : ltSC x .I = true := by rw [ltSC.eq_def]; simp [hxy]
    simp only [this, true_iff, ev_I]; exact up hx wx sx hxM hxy
  have yII := up hy wy sy hyM yI
  by_cases xI : x = .I
  · subst xI
    have : ltSC .I y = false := by rw [ltSC.eq_def]; simp [hxy, yI]
    rw [this]
    exact ⟨fun h => by simp at h, fun h => absurd h (show ev y < ev T.I from by rw [ev_I]; exact yII).not_gt⟩
  have big : ∀ {z : T}, isOT z = true → wd z = .zero → sizeOf z ≤ M → Mid z → Om < ev z := by
    intro z hz wz hzM h
    rcases h with ⟨t, rfl⟩ | ⟨p, w, b, rfl, p1⟩
    · rw [ev_dag wz]; exact Om_lt_dg _
    · by_cases p2 : p = .I
      · subst p2; rw [ev_psiI]; exact Om_lt_psiI _
      · rw [ev_psi p1 p2 wz]; exact ((SV0_psi p1 p2).1 ((HV _ hzM hz).1 wz)).1.Om_lt
  have cls : ∀ {z : T}, isOT z = true → wd z = .zero → isSC z = true → z ≠ .I →
      z = .Om ∨ (∃ b, z = .psi .Om .zero b) ∨ Mid z := by
    intro z hz wz sz hI
    rcases sc_shape hz wz sz with rfl | rfl | ⟨t, rfl, -⟩ | ⟨b, rfl, -⟩ | ⟨b, rfl, -⟩ | ⟨p, z, b, rfl, p1, -⟩
    · exact Or.inl rfl
    · exact absurd rfl hI
    · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, by simp⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, p1⟩))
  rcases cls hx wx sx xI with rfl | ⟨b, rfl⟩ | mx
  · -- x = Ω
    rcases cls hy wy sy yI with rfl | ⟨a, rfl⟩ | my
    · exact absurd rfl hxy
    · have : ltSC .Om (.psi .Om .zero a) = false := by rw [ltSC_w0 rfl rfl (by simp) (by simp) (by simp)]; rfl
      rw [this, ev_Om, ev_psiOm]; exact ⟨fun h => by simp at h, fun h => absurd h (psiOm_spec _).1.not_gt⟩
    · have : ltSC .Om y = true := by
        rcases my with ⟨t, rfl⟩ | ⟨p, w, a, rfl, p1⟩
        · rw [ltSC_w0 rfl wy hxy (by simp) (by simp)]; rfl
        · rw [ltSC_w0 rfl wy hxy (by simp) (by simp)]; cases p <;> simp_all [old]
      simp only [this, true_iff, ev_Om]; exact big hy wy hyM my
  · -- x = ψ_Ω
    rcases cls hy wy sy yI with rfl | ⟨a, rfl⟩ | my
    · have : ltSC (.psi .Om .zero b) .Om = true := by rw [ltSC_w0 rfl rfl (by simp) (by simp) (by simp)]; rfl
      simp only [this, true_iff, ev_Om, ev_psiOm]; exact (psiOm_spec _).1
    · have : ltSC (.psi .Om .zero b) (.psi .Om .zero a) = case5 (.psi .Om .zero b) (.psi .Om .zero a) := by
        rw [ltSC_w0 rfl rfl hxy (by simp) (by simp)]; rfl
      rw [this]; exact c5 rfl rfl
    · have : ltSC (.psi .Om .zero b) y = true := by
        rcases my with ⟨t, rfl⟩ | ⟨p, w, a, rfl, p1⟩
        · rw [ltSC_w0 rfl wy hxy (by simp) (by simp)]; rfl
        · rw [ltSC_w0 rfl wy hxy (by simp) (by simp)]; cases p <;> simp_all [old]
      simp only [this, true_iff]; rw [ev_psiOm]; exact (psiOm_spec _).1.trans (big hy wy hyM my)
  rcases cls hy wy sy yI with rfl | ⟨a, rfl⟩ | my
  · have : ltSC x .Om = false := by
      rcases mx with ⟨t, rfl⟩ | ⟨p, w, a, rfl, p1⟩
      · rw [ltSC_w0 wx rfl hxy (by simp) (by simp)]; rfl
      · rw [ltSC_w0 wx rfl hxy (by simp) (by simp)]; cases p <;> simp_all [old]
    rw [this, ev_Om]; exact ⟨fun h => by simp at h, fun h => absurd h (big hx wx hxM mx).not_gt⟩
  · have : ltSC x (.psi .Om .zero a) = false := by
      rcases mx with ⟨t, rfl⟩ | ⟨p, w, a, rfl, p1⟩
      · rw [ltSC_w0 wx rfl hxy (by simp) (by simp)]; rfl
      · rw [ltSC_w0 wx rfl hxy (by simp) (by simp)]; cases p <;> simp_all [old]
    rw [this, ev_psiOm]; exact ⟨fun h => by simp at h, fun h => absurd (h.trans (psiOm_spec _).1) (big hx wx hxM mx).not_gt⟩
  rw [ltSC_mid mx my wx wy hxy]
  rcases sc_shape hx wx sx with rfl | rfl | ⟨t, rfl, tO, ht⟩ | ⟨b, rfl, -⟩ | ⟨b, rfl, -⟩ | ⟨p, z, b, rfl, p1, p2, s, tp, sO, hss⟩
  · rcases mx with ⟨_, h⟩ | ⟨_, _, _, h, _⟩ <;> cases h
  · exact absurd rfl xI
  · -- x = t†
    obtain ⟨tc, tI⟩ := ev_stOrZero t ht
    rcases sc_shape hy wy sy with rfl | rfl | ⟨t', rfl, tO', ht'⟩ | ⟨a, rfl, -⟩ | ⟨a, rfl, -⟩ | ⟨q, w, a, rfl, q1, q2, s', tq, sO', hss'⟩
    · rcases my with ⟨_, h⟩ | ⟨_, _, _, h, _⟩ <;> cases h
    · exact absurd rfl yI
    · obtain ⟨tc', tI'⟩ := ev_stOrZero t' ht'
      have q := le_iff' H hx tO' hxM (by sz) (by sz)
      rw [ev_dag wx] at q ⊢; rw [ev_dag wy]
      simp only [case2.eq_def, c3_dd, c4_dd, c5_dd, c7_dd, ht, ht',
        Bool.or_false, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      exact q.trans (dg_lt_iff tc')
    · rcases my with ⟨_, h⟩ | ⟨_, _, _, h, h'⟩
      · cases h
      · cases h; exact absurd rfl h'
    · simp only [c2_dp, case3.eq_def, c4_dI, c5_dp, c7_dp, ht,
        Bool.or_false, Bool.false_or, Bool.true_and]
      have q := (H t _ (by sz) hyM (by sz) tO hy).1
      rw [ev_dag wx]; rw [ev_psiI] at q ⊢
      exact q.trans dg_lt_psiI
    · obtain ⟨sc', sI'⟩ := ev_stOrZero s' hss'
      obtain ⟨l, u⟩ := chain_pos HV _ _ _ s' hy wy hyM tq
      have z2 := size_top q; rw [tq] at z2
      have q := le_iff' H hx sO' hxM (by sz) (by sz)
      rw [ev_dag wx] at q ⊢
      simp only [c2_dp, c3_dp q2, c4_dp tq, c5_dp, c7_dp, ht, hss',
        Bool.or_false, Bool.false_or, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      refine q.trans ⟨fun h => h.trans_lt l, fun h => ?_⟩
      exact (dg_lt_iff sc').2 (h.trans u)
  · rcases mx with ⟨_, h⟩ | ⟨_, _, _, h, h'⟩
    · cases h
    · cases h; exact absurd rfl h'
  · -- x = ψ_𝕀
    rcases sc_shape hy wy sy with rfl | rfl | ⟨t', rfl, tO', ht'⟩ | ⟨a, rfl, -⟩ | ⟨a, rfl, -⟩ | ⟨q, w, a, rfl, q1, q2, s', tq, sO', hss'⟩
    · rcases my with ⟨_, h⟩ | ⟨_, _, _, h, _⟩ <;> cases h
    · exact absurd rfl yI
    · have q := le_iff' H hx tO' hxM (by sz) (by sz)
      rw [ev_psiI] at q ⊢; rw [ev_dag wy]
      simp only [c2_pd, case3.eq_def, c4_Id, c5_pd, c7_pd, ht',
        Bool.or_false, Bool.false_or, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      exact q.trans psiI_lt_dg
    · rcases my with ⟨_, h⟩ | ⟨_, _, _, h, h'⟩
      · cases h
      · cases h; exact absurd rfl h'
    · have q := c5 rfl rfl
      simpa only [c2_pp, c3_pp, c4_pp, c7_Ip, Bool.or_false, Bool.false_or] using q
    · have q := c5 rfl rfl
      simpa only [c2_pp, c3_pp, c4_pp, c7_Ip, Bool.or_false, Bool.false_or] using q
  · -- x = ψ-chain below s†
    obtain ⟨l0, u0⟩ := chain_pos HV _ _ _ s hx wx hxM tp
    have z1 := size_top p; rw [tp] at z1
    rcases sc_shape hy wy sy with rfl | rfl | ⟨t', rfl, tO', ht'⟩ | ⟨a, rfl, -⟩ | ⟨a, rfl, -⟩ | ⟨q, w, a, rfl, q1, q2, s', tq, sO', hss'⟩
    · rcases my with ⟨_, h⟩ | ⟨_, _, _, h, _⟩ <;> cases h
    · exact absurd rfl yI
    · simp only [c2_pd, c3_pd p2, c4_pd tp, c5_pd, c7_pd, hss, ht',
        Bool.or_false, Bool.false_or, Bool.true_and]
      have q := (H s _ (by sz) hyM (by sz) sO hy).1
      rw [ev_dag wy] at q ⊢
      exact q.trans
        ⟨fun h => u0.trans_le (dg_le_of_lt h), fun h => l0.trans h⟩
    · rcases my with ⟨_, h⟩ | ⟨_, _, _, h, h'⟩
      · cases h
      · cases h; exact absurd rfl h'
    · have q := c5 rfl rfl
      simpa only [c2_pp, c3_pp, c4_pp, c7_pI, Bool.or_false, Bool.false_or] using q
    · have q := c5 rfl rfl
      have r := case7_sound HV H (by exact wx) (by exact wy) hx hy tp tq hxM hyM hS
      simp only [c2_pp, c3_pp, c4_pp, Bool.false_or, Bool.or_eq_true]
      exact ⟨fun h => h.elim q.1 r, fun h => Or.inl (q.2 h)⟩

/-- A term outside world r is not strictly between ρ and ρ⁺. -/
theorem out_world {M : Nat} (HV : VB M) {x y : T} (hx : isOT x = true) (hxM : sizeOf x ≤ M) (wx : wd x ≠ .zero)
    (hy : isOT y = true) (hyM : sizeOf y ≤ M) (sy : isSC y = true) (wy : wd y = .zero) :
    ev (wd x) < ev y ↔ ev x < ev y := by
  obtain ⟨-, -, -, w4, w5, -, w7, w8⟩ := world HV hx wx hxM
  exact ⟨fun h => w5.trans_le (TD_sc HV hy hyM sy wy _ w7 w8 h), fun h => w4.trans h⟩

include HV L H in
theorem ltSC_iff {x y : T} (hx : isOT x = true) (hy : isOT y = true) (hxM : sizeOf x ≤ M)
    (hyM : sizeOf y ≤ M) (hS : sizeOf x + sizeOf y ≤ S) (sx : isSC x = true) (sy : isSC y = true) :
    ltSC x y = true ↔ ev x < ev y := by
  by_cases hxy : x = y
  · subst hxy; simp [ltSC_self]
  by_cases wx : wd x = .zero <;> by_cases wy : wd y = .zero
  · exact ltSC_iff0 HV L H wx wy hx hy hxM hyM hS sx sy
  · obtain ⟨-, -, -, w4, w5, -, w7, w8⟩ := world HV hy wy hyM
    by_cases xI : x = .I
    · subst xI
      have : ltSC .I y = false := by
        rw [ltSC.eq_def]; simp [hxy, show y ≠ .I from by rintro rfl; exact wy rfl]
      rw [this, ev_I]
      exact ⟨fun h => by simp at h, fun h => absurd h (ev_lt_II HV hy wy hyM).not_gt⟩
    have hs := (size_wd y).resolve_left wy
    rw [ltSC_r wx wy xI]; simp only [Bool.or_eq_true, decide_eq_true_eq]
    rw [le_iff' H hx (isOT_coll hy wy).rO hxM (by omega) (by omega)]
    refine ⟨fun h => h.trans_lt w4, fun h => ?_⟩
    by_contra hc; push Not at hc
    exact absurd h (w5.trans_le (TD_sc HV hx hxM sx wx _ w7 w8 hc)).not_gt
  · by_cases yI : y = .I
    · subst yI
      have : ltSC x .I = true := by rw [ltSC.eq_def]; simp [hxy]
      simp only [this, true_iff, ev_I]; exact ev_lt_II HV hx wx hxM
    have hs := (size_wd x).resolve_left wx
    rw [ltSC_l wx wy yI, (H _ _ (by omega) hyM (by omega) (isOT_coll hx wx).rO hy).1]
    exact out_world HV hx hxM wx hy hyM sy wy
  · have C := isOT_coll hx wx; have C' := isOT_coll hy wy
    have hs := (size_wd x).resolve_left wx; have hs' := (size_wd y).resolve_left wy
    by_cases hw : wd y = wd x
    · have z1 := size_un_lt wx x rfl
      have z2 := size_un_lt wx y hw
      rw [ltSC_same wx hw hxy]
      have m1 := ((HV _ hxM hx).2 wx).1
      have m2 := ((HV _ hyM hy).2 wy).1
      have e1 := (world HV hx wx hxM).2.2.1
      have e2 := (world HV hy wy hyM).2.2.1
      have bO := C'.bO
      rw [hw] at m2 e2 bO
      obtain ⟨g1, g2⟩ := H _ _ (by omega) (by omega) (by omega) C.bO bO
      rw [g1, e1, e2]
      refine ⟨fun h => sv_mono h m1, fun h => ?_⟩
      by_contra hc; push Not at hc
      rcases hc.lt_or_eq with hc | hc
      · exact absurd h (sv_mono hc m2).not_gt
      · rw [hc] at h; exact _root_.lt_irrefl _ h
    · obtain ⟨-, -, -, w4, w5, -, w7, w8⟩ := world HV hx wx hxM
      obtain ⟨-, -, -, v4, v5, -, v7, v8⟩ := world HV hy wy hyM
      obtain ⟨g1, g2⟩ := H (wd x) (wd y) (by omega) (by omega) (by omega) C.rO C'.rO
      rw [ltSC_diff wx wy hw, g1]
      refine ⟨fun h => (w5.trans_le (nx_le v7 h)).trans v4, fun h => ?_⟩
      rcases lt_trichotomy (ev (wd x)) (ev (wd y)) with q | q | q
      · exact q
      · exact absurd (g2 q).symm hw
      · exact absurd h ((v5.trans_le (nx_le w7 q)).trans w4).not_gt

include HV L H in
theorem sc_inj0 {x y : T} (wx : wd x = .zero) (wy : wd y = .zero) (hx : isOT x = true) (hy : isOT y = true) (hxM : sizeOf x ≤ M)
    (hyM : sizeOf y ≤ M) (hS : sizeOf x + sizeOf y ≤ S) (sx : isSC x = true) (sy : isSC y = true)
    (e : ev x = ev y) : x = y := by
  have ir : ∀ {z : O}, ¬ z < z := fun h => _root_.lt_irrefl _ h
  have inj : ∀ {u v : T}, sizeOf u < sizeOf x → sizeOf v < sizeOf y → isOT u = true → isOT v = true →
      ev u = ev v → u = v := fun h1 h2 hu hv e => (H _ _ (by omega) (by omega) (by omega) hu hv).2 e
  -- the value determines the kind of an SC term
  have kind : ∀ {z : T}, isOT z = true → wd z = .zero → isSC z = true → sizeOf z ≤ M →
      (z = .Om ∧ ev z = Om) ∨ (z = .I ∧ ev z = II) ∨ (∃ t, z = .dag t ∧ isOT t = true ∧ StC (ev t) ∧ ev z = dg (ev t) ∧ ev z < II) ∨
      (∃ b, z = .psi .Om .zero b ∧ isOT b = true ∧ ev z = psiOm (ev b) ∧ Hull (B * ev b) (psiOm (ev b)) (ev b)) ∨
      (∃ b, z = .psi .I .zero b ∧ isOT b = true ∧ ev z = psiI (ev b) ∧ Hull (B * ev b) (psiI (ev b)) (ev b)) ∨
      (∃ p y b q, z = .psi p y b ∧ isOT p = true ∧ isOT y = true ∧ isOT b = true ∧
        ev z = psiN (ev p) (ev b) (ev y) q ∧ NF (ev p) (ev b) (ev y) q ∧ q ≤ ev b ∧ ev y < B) := by
    intro z hz wz sz hzM
    rcases sc_shape hz wz sz with rfl | rfl | ⟨t, rfl, tO, ht⟩ | ⟨b, rfl, bO⟩ | ⟨b, rfl, bO⟩ | ⟨p, y, b, rfl, p1, p2, -⟩
    · exact Or.inl ⟨rfl, ev_Om⟩
    · exact Or.inr (Or.inl ⟨rfl, ev_I⟩)
    · obtain ⟨c1, c2⟩ := ev_stOrZero t ht
      exact Or.inr (Or.inr (Or.inl ⟨t, rfl, tO, c1, ev_dag wz, by rw [ev_dag wz]; exact dg_lt_II c2⟩))
    · have h := (HV _ hzM hz).1 wz; simp only [SV0] at h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl, bO, ev_psiOm _ _, Hull_mono le_rfl zero_le h⟩)))
    · have h := (HV _ hzM hz).1 wz; simp only [SV0] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl, bO, ev_psiI _ _, h⟩))))
    · obtain ⟨n1, n2, n3⟩ := (SV0_psi p1 p2).1 ((HV _ hzM hz).1 wz)
      obtain ⟨o1, o2, o3⟩ := isOT_psi_sub hz
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, y, b, _, rfl, o1, o2, o3, ev_psi p1 p2 wz, n1, n2, n3⟩))))
  rcases kind hx wx sx hxM with ⟨rfl, e1⟩ | ⟨rfl, e1⟩ | ⟨t, rfl, tO, tc, e1, e1'⟩ | ⟨b, rfl, bO, e1, h1⟩ | ⟨b, rfl, bO, e1, h1⟩ | ⟨p, z, b, k, rfl, pO, zO, bO, e1, n1, n2, n3⟩ <;>
  rcases kind hy wy sy hyM with ⟨rfl, e2⟩ | ⟨rfl, e2⟩ | ⟨t', rfl, tO', tc', e2, e2'⟩ | ⟨a, rfl, aO, e2, h2⟩ | ⟨a, rfl, aO, e2, h2⟩ | ⟨q, w, a, k', rfl, qO, wO, aO, e2, m1, m2, m3⟩ <;>
  have E := e1.symm.trans (e.trans e2)
  · rfl
  · exact absurd E Om_lt_II.ne
  · exact absurd E (Om_lt_dg _).ne
  · exact absurd E (psiOm_spec _).1.ne'
  · exact absurd E (Om_lt_psiI _).ne
  · exact absurd E m1.Om_lt.ne
  · exact absurd E Om_lt_II.ne'
  · rfl
  · exact absurd (E.trans e2.symm) e2'.ne'
  · exact absurd E ((psiOm_spec _).1.trans Om_lt_II).ne'
  · exact absurd E (psiI_spec _).1.ne'
  · exact absurd E m1.lt_II.ne'
  · exact absurd E (Om_lt_dg _).ne'
  · exact absurd (e1.trans E) e1'.ne
  · rw [inj (by sz) (by sz) tO tO' (dg_inj tc tc' E)]
  · exact absurd E ((psiOm_spec _).1.trans (Om_lt_dg _)).ne'
  · exact absurd E.symm (psiI_ne_dg _ _)
  · exact absurd E.symm (m1.ne_dg tc)
  · exact absurd E (psiOm_spec _).1.ne
  · exact absurd E ((psiOm_spec _).1.trans Om_lt_II).ne
  · exact absurd E ((psiOm_spec _).1.trans (Om_lt_dg _)).ne
  · rw [inj (by sz) (by sz) bO aO (psiOm_inj h1 h2 E)]
  · exact absurd E ((psiOm_spec _).1.trans (Om_lt_psiI _)).ne
  · exact absurd E ((psiOm_spec _).1.trans m1.Om_lt).ne
  · exact absurd E (Om_lt_psiI _).ne'
  · exact absurd E (psiI_spec _).1.ne
  · exact absurd E (psiI_ne_dg _ _)
  · exact absurd E ((psiOm_spec _).1.trans (Om_lt_psiI _)).ne'
  · rw [inj (by sz) (by sz) bO aO (psiI_inj h1 h2 E)]
  · exact absurd E.symm m1.ne_psiI
  · exact absurd E n1.Om_lt.ne'
  · exact absurd E n1.lt_II.ne
  · exact absurd E (n1.ne_dg tc')
  · exact absurd E ((psiOm_spec _).1.trans n1.Om_lt).ne'
  · exact absurd E n1.ne_psiI
  · obtain ⟨i1, i2, i3⟩ := NF_inj n1 m1 n2 m2 n3 m3 E
    rw [inj (by sz) (by sz) pO qO i2, inj (by sz) (by sz) zO wO i3, inj (by sz) (by sz) bO aO i1]

include HV L H in
theorem sc_inj {x y : T} (hx : isOT x = true) (hy : isOT y = true) (hxM : sizeOf x ≤ M)
    (hyM : sizeOf y ≤ M) (hS : sizeOf x + sizeOf y ≤ S) (sx : isSC x = true) (sy : isSC y = true)
    (e : ev x = ev y) : x = y := by
  have mix : ∀ {x y : T}, isOT x = true → isOT y = true → sizeOf x ≤ M → sizeOf y ≤ M → isSC y = true →
      wd x ≠ .zero → wd y = .zero → ev x ≠ ev y := by
    intro x y hx hy hxM hyM sy wx wy e
    exact absurd ((out_world HV hx hxM wx hy hyM sy wy).1 (e ▸ (world HV hx wx hxM).2.2.2.1)) (by
      rw [e]; exact _root_.lt_irrefl _)
  by_cases wx : wd x = .zero <;> by_cases wy : wd y = .zero
  · exact sc_inj0 HV L H wx wy hx hy hxM hyM hS sx sy e
  · exact absurd e.symm (mix hy hx hyM hxM sx wy wx)
  · exact absurd e (mix hx hy hxM hyM sy wx wy)
  · have C := isOT_coll hx wx; have C' := isOT_coll hy wy
    have hs := (size_wd x).resolve_left wx; have hs' := (size_wd y).resolve_left wy
    obtain ⟨-, -, e1, w4, w5, -, w7, w8⟩ := world HV hx wx hxM
    obtain ⟨-, -, e2, v4, v5, -, v7, v8⟩ := world HV hy wy hyM
    have hw : wd x = wd y := by
      refine (H (wd x) (wd y) (by omega) (by omega) (by omega) C.rO C'.rO).2 ?_
      rcases lt_trichotomy (ev (wd x)) (ev (wd y)) with q | q | q
      · exact absurd e ((w5.trans_le (nx_le v7 q)).trans v4).ne
      · exact q
      · exact absurd e ((v5.trans_le (nx_le w7 q)).trans w4).ne'
    have z1 := size_un_lt wx x rfl
    have z2 := size_un_lt wy y rfl
    have m1 := ((HV _ hxM hx).2 wx).1
    have m2 := ((HV _ hyM hy).2 wy).1
    have cu := C.cu; have cu' := C'.cu
    have bO := C.bO; have bO' := C'.bO
    rw [e1, e2] at e
    rw [hw] at m1 cu bO z1 e
    have eb : ev (un (wd y) (top (wd y)) x) = ev (un (wd y) (top (wd y)) y) := by
      rcases lt_trichotomy (ev (un (wd y) (top (wd y)) x)) (ev (un (wd y) (top (wd y)) y)) with q | q | q
      · exact absurd e (sv_mono q m1).ne
      · exact q
      · exact absurd e (sv_mono q m2).ne'
    have := (H _ _ (by omega) (by omega) (by omega) bO bO').2 eb
    rw [← cu, this, cu']

/-! ### Additive principal terms and sums -/

theorem ap_shape {x : T} (h : isAP x = true) : (∃ b g, x = .phi b g) ∨ isSC x = true := by
  cases x with
  | zero | add _ _ => simp [isAP] at h
  | phi b g => exact Or.inl ⟨b, g, rfl⟩
  | _ => exact Or.inr rfl
theorem lt_eq_ltAP {x y : T} (hx : isAP x = true) (hy : isAP y = true) : lt x y = ltAP x y := by
  cases x <;> cases y <;> simp_all [isAP, lt.eq_def]

include HV L H in
theorem ap_good {x y : T} (hx : isOT x = true) (hy : isOT y = true) (hxM : sizeOf x ≤ M)
    (hyM : sizeOf y ≤ M) (hS : sizeOf x + sizeOf y ≤ S) (ax : isAP x = true) (ay : isAP y = true) :
    Good x y := by
  have HL' := SL_of_HL L
  have HT := TL_of_HL L
  rcases ap_shape ax with ⟨b, g, rfl⟩ | sx <;> rcases ap_shape ay with ⟨b', g', rfl⟩ | sy
  · obtain ⟨hb, hg, -⟩ := isOT_phi hx; obtain ⟨hb', hg', hnf⟩ := isOT_phi hy
    obtain ⟨p1, p2⟩ := phi_comp HV HL' HT _ b g rfl hx hxM
    obtain ⟨p3, p4⟩ := phi_comp HV HL' HT _ b' g' rfl hy hyM
    obtain ⟨b1, b2⟩ := H b b' (by sz) (by sz) (by sz) hb hb'
    obtain ⟨g1, g2⟩ := H g g' (by sz) (by sz) (by sz) hg hg'
    have g3 := (H g (.phi b' g') (by sz) hyM (by sz) hg hy).1
    have g4 := (H (.phi b g) g' hxM (by sz) (by sz) hx hg').1
    have b3 := (H b' b (by sz) (by sz) (by sz) hb' hb).1
    refine ⟨?_, fun e => ?_⟩
    · rw [lt_eq_ltAP ax ay, ltAP.eq_def]
      rw [ev_phi, ev_phi] at *
      rw [veblen_lt_veblen_iff]
      rcases lt_trichotomy (ev b) (ev b') with h | h | h
      · simp only [b1.2 h, if_true, g3]
        exact ⟨fun q => Or.inr (Or.inl ⟨h, q⟩), fun q => by
          rcases q with ⟨e, -⟩ | ⟨-, q⟩ | ⟨e, -⟩
          · exact absurd e h.ne
          · exact q
          · exact absurd e h.not_gt⟩
      · have e := b2 h; subst e
        simp only [lt_irrefl, if_true, Bool.false_eq_true, if_false, g1]
        exact ⟨fun q => Or.inl ⟨by trivial, q⟩, fun q => by
          rcases q with ⟨-, q⟩ | ⟨e, -⟩ | ⟨e, -⟩
          · exact q
          · exact absurd e (_root_.lt_irrefl _)
          · exact absurd e (_root_.lt_irrefl _)⟩
      · have n1 : ¬ lt b b' = true := fun q => absurd (b1.1 q) h.not_gt
        have n2 : ¬ b = b' := fun q => by rw [q] at h; exact _root_.lt_irrefl _ h
        have n3 : ¬ T.phi b g = g' := fun q => by
          have := (phiNF_parts hnf).2.2 b g q.symm
          rw [b3.2 h] at this; cases this
        simp only [n1, n2, n3, if_false, Bool.false_eq_true, decide_false, Bool.false_or, g4]
        exact ⟨fun q => Or.inr (Or.inr ⟨h, q⟩), fun q => by
          rcases q with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, q⟩
          · exact absurd e h.ne'
          · exact absurd e h.not_gt
          · exact q⟩
    · have e' : veblen (ev b) (ev g) = veblen (ev b') (ev g') := by rw [← ev_phi, ← ev_phi]; exact e
      rw [veblen_eq_veblen_iff] at e'
      rcases e' with ⟨h1, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩
      · rw [b2 h1, g2 h2]
      · rw [← ev_phi, ← e] at h2; exact absurd p2 (by rw [h2]; exact _root_.lt_irrefl _)
      · rw [← ev_phi, e] at h2; exact absurd p4 (by rw [← h2]; exact _root_.lt_irrefl _)
  · obtain ⟨hb, hg, -⟩ := isOT_phi hx
    obtain ⟨p1, p2⟩ := phi_comp HV HL' HT _ b g rfl hx hxM
    have b1 := (H b y (by sz) hyM (by sz) hb hy).1
    have g1 := (H g y (by sz) hyM (by sz) hg hy).1
    have cl := @sc_veblen_closed _ M HV y hy hyM sy
    refine ⟨?_, fun e => absurd (cl (p1.trans_eq e) (p2.trans_eq e)) (by
      rw [← ev_phi, e]; exact _root_.lt_irrefl _)⟩
    have : ltAP (.phi b g) y = (lt b y && lt g y) := by
      rw [ltAP.eq_def]; cases y <;> simp_all [isSC]
    rw [lt_eq_ltAP ax ay, this]; simp only [Bool.and_eq_true, b1, g1]
    exact ⟨fun h => by rw [ev_phi]; exact cl h.1 h.2, fun h => ⟨p1.trans h, p2.trans h⟩⟩
  · obtain ⟨hb, hg, -⟩ := isOT_phi hy
    obtain ⟨p1, p2⟩ := phi_comp HV HL' HT _ b' g' rfl hy hyM
    have b1 := le_iff' H hx hb hxM (by sz) (by sz)
    have g1 := le_iff' H hx hg hxM (by sz) (by sz)
    have cl := @sc_veblen_closed _ M HV x hx hxM sx
    refine ⟨?_, fun e => absurd (cl (p1.trans_eq e.symm) (p2.trans_eq e.symm)) (by
      rw [← ev_phi, ← e]; exact _root_.lt_irrefl _)⟩
    have : ltAP x (.phi b' g') = ((decide (x = b') || lt x b') || (decide (x = g') || lt x g')) := by
      rw [ltAP.eq_def]; cases x <;> simp_all [isSC]
    rw [lt_eq_ltAP ax ay, this]; simp only [Bool.or_eq_true, decide_eq_true_eq, b1, g1]
    refine ⟨fun h => h.elim (fun h => h.trans_lt p1) (fun h => h.trans_lt p2), fun h => ?_⟩
    by_contra hc; push Not at hc
    rw [ev_phi] at h; exact absurd h (cl hc.1 hc.2).not_gt
  · refine ⟨?_, sc_inj HV L H hx hy hxM hyM hS sx sy⟩
    have : ltAP x y = ltSC x y := by
      rw [ltAP.eq_def]; cases x <;> cases y <;> simp_all [isSC]
    rw [lt_eq_ltAP ax ay, this]
    exact ltSC_iff HV L H hx hy hxM hyM hS sx sy

theorem shape3 (x : T) : x = .zero ∨ (∃ u v, x = .add u v) ∨ isAP x = true := by
  cases x with
  | zero => exact Or.inl rfl
  | add u v => exact Or.inr (Or.inl ⟨u, v, rfl⟩)
  | _ => exact Or.inr (Or.inr rfl)

include HV L H in
theorem good_step {x y : T} (hx : isOT x = true) (hy : isOT y = true) (hxM : sizeOf x ≤ M)
    (hyM : sizeOf y ≤ M) (hS : sizeOf x + sizeOf y ≤ S) : Good x y := by
  have HL' := SL_of_HL L
  have ir : ∀ {z : O}, ¬ z < z := fun h => _root_.lt_irrefl _ h
  have nz : ∀ {u : T}, isAP u = true → u ≠ .zero := by rintro u h rfl; simp [isAP] at h
  have na : ∀ {u : T}, isAP u = true → ∀ a b, u ≠ .add a b := by rintro u h a b rfl; simp [isAP] at h
  rcases shape3 x with rfl | ⟨x1, x2, rfl⟩ | ax
  · by_cases h0 : y = .zero
    · subst h0; exact ⟨by simp [lt_irrefl], fun _ => rfl⟩
    · have p : ev T.zero < ev y := by rw [ev_zero]; exact ev_pos HV hy hyM h0
      refine ⟨⟨fun _ => p, fun _ => ?_⟩, fun e => absurd p (by rw [← e]; exact ir)⟩
      rw [lt.eq_def]; cases y <;> simp_all
  · obtain ⟨hx1, hx2, a1, -⟩ := isOT_add hx
    have px := sum_not_principal HV HL' hx hxM
    have tx := sum_tail_lt HV L hx hxM
    have posx := ev_pos HV hx hxM (by intro e; cases e)
    have pos1 := ev_pos HV hx1 (by sz) (nz a1)
    have pr1 := ap_principal HV hx1 (by sz) a1
    obtain ⟨q1, q2⟩ := principal_mul_omega0 pr1 pos1
    have sx : ev (T.add x1 x2) < ev x1 * ω := by rw [ev_add]; exact q1 q2 tx
    rcases shape3 y with rfl | ⟨y1, y2, rfl⟩ | ay
    · exact ⟨⟨fun h => by rw [lt.eq_def] at h; simp at h, fun h => absurd h (by rw [ev_zero]; exact not_lt.2 zero_le)⟩,
        fun e => absurd posx (by rw [e, ev_zero]; exact ir)⟩
    · obtain ⟨hy1, hy2, a2, -⟩ := isOT_add hy
      have ty := sum_tail_lt HV L hy hyM
      have pos2 := ev_pos HV hy1 (by sz) (nz a2)
      have pr2 := ap_principal HV hy1 (by sz) a2
      obtain ⟨r1, r2⟩ := principal_mul_omega0 pr2 pos2
      have sy : ev (T.add y1 y2) < ev y1 * ω := by rw [ev_add]; exact r1 r2 ty
      obtain ⟨g1, g2⟩ := H x1 y1 (by sz) (by sz) (by sz) hx1 hy1
      obtain ⟨g3, g4⟩ := H x2 y2 (by sz) (by sz) (by sz) hx2 hy2
      refine ⟨?_, fun e => ?_⟩
      · rw [lt.eq_def]
        rw [ev_add, ev_add] at *
        by_cases e : x1 = y1
        · subst e; simp only [if_true, g3]; exact (add_lt_add_iff_left _).symm
        · simp only [e, if_false, ← lt_eq_ltAP a1 a2, g1]
          refine ⟨fun h => (sx.trans_le (principal_mul_omega0_le pr1 pr2 pos1 h)).trans_le le_self_add, fun h => ?_⟩
          by_contra hc
          have h' : ev y1 < ev x1 := lt_of_le_of_ne (not_lt.1 hc) (fun q => e (g2 q.symm))
          exact absurd h ((sy.trans_le (principal_mul_omega0_le pr2 pr1 pos2 h')).trans_le le_self_add).not_gt
      · rw [ev_add, ev_add] at e
        obtain ⟨u1, u2⟩ := decomp_unique pr1 pr2 pos1 pos2 tx ty e
        rw [g2 u1, g4 u2]
    · have pry := ap_principal HV hy hyM ay
      obtain ⟨g1, g2⟩ := H x1 y (by sz) hyM (by sz) hx1 hy
      refine ⟨?_, fun e => absurd (e ▸ pry) px⟩
      have : lt (.add x1 x2) y = if x1 = y then false else ltAP x1 y := by
        rw [lt.eq_def]; cases y <;> simp_all [isAP]
      rw [this]
      by_cases e : x1 = y
      · subst e; simp only [if_true]
        exact ⟨fun h => by simp at h, fun h => absurd h (not_lt.2 (by rw [ev_add]; exact le_self_add))⟩
      · simp only [e, if_false, ← lt_eq_ltAP a1 ay, g1]
        exact ⟨fun h => sx.trans_le (principal_mul_omega0_le pr1 pry pos1 h), fun h => by
          rw [ev_add] at h; exact le_self_add.trans_lt h⟩
  · have prx := ap_principal HV hx hxM ax
    have posx := ev_pos HV hx hxM (nz ax)
    rcases shape3 y with rfl | ⟨y1, y2, rfl⟩ | ay
    · exact ⟨⟨fun h => by rw [lt.eq_def] at h; cases x <;> simp_all, fun h => absurd h (by rw [ev_zero]; exact not_lt.2 zero_le)⟩,
        fun e => absurd posx (by rw [e, ev_zero]; exact ir)⟩
    · obtain ⟨hy1, hy2, a2, -⟩ := isOT_add hy
      have ty := sum_tail_lt HV L hy hyM
      have pos2 := ev_pos HV hy1 (by sz) (nz a2)
      have pr2 := ap_principal HV hy1 (by sz) a2
      obtain ⟨r1, r2⟩ := principal_mul_omega0 pr2 pos2
      have sy : ev (T.add y1 y2) < ev y1 * ω := by rw [ev_add]; exact r1 r2 ty
      have c := (sum_comp HV HL' hy hyM).1
      obtain ⟨g1, g2⟩ := H x y1 hxM (by sz) (by sz) hx hy1
      refine ⟨?_, fun e => absurd (e ▸ prx) (sum_not_principal HV HL' hy hyM)⟩
      have : lt x (.add y1 y2) = if x = y1 then true else ltAP x y1 := by
        rw [lt.eq_def]; cases x <;> simp_all [isAP]
      rw [this]
      by_cases e : x = y1
      · subst e; simp only [if_true, true_iff]; exact c
      · simp only [e, if_false, ← lt_eq_ltAP ax a2, g1]
        refine ⟨fun h => h.trans c, fun h => ?_⟩
        by_contra hc
        have h' : ev y1 < ev x := lt_of_le_of_ne (not_lt.1 hc) (fun q => e (g2 q.symm))
        exact absurd h (sy.trans_le (principal_mul_omega0_le pr2 prx pos2 h')).not_gt
    · exact ap_good HV L H hx hy hxM hyM hS ax ay
end

/-! ### ⟦y[ρ/S]⟧ is the collapse of ⟦y⟧ -/

section
variable [H0 : HasLC]
include H0

theorem Ch.cl {a ρ p S : O} (h : HC a ρ p S) : ∀ x, Hull (B * p) ρ x → x < S → x < ρ := by
  induction h with
  | @base c b ν hb h1 h2 h3 h4 =>
    have h4 : NF (dg c) b ν b := h4
    exact fun x hx hl => h4.cl x (Hull_mono (B_le_ix _ _) le_rfl hx) hl
  | @step π b ν p S hb hp h1 h2 h3 ih =>
    have h3 : NF π b ν p := h3
    exact fun x hx hl => h3.cl x (Hull_mono ((B_le hp).trans (B_le_ix _ _)) le_rfl hx)
      (ih x (Hull_mono le_rfl h3.lt.le hx) hl)

/-- A valid uncollapsed ψ-term r ≺ S with everything needed about it. -/
structure RD (M : Nat) (r : T) : Prop where
  r0 : wd r = .zero
  ne : r ≠ .zero
  ch : isChain r = true
  rO : isOT r = true
  rM : sizeOf r ≤ M
  hc : ∃ A, HC A (ev r) (ev (p0 r)) (ev (top r))
  SO : isOT (top r) = true
  S0 : ∃ s, top r = .dag s ∧ stOrZero s = true

/-- Collapsed terms lie in the world r. -/
theorem wd_cx {M : Nat} (HV : VB M) (H : HB M (2 * M + 3)) {r : T} (R : RD M r) : ∀ y : T,
    sizeOf y ≤ M → isOT y = true → wd y = .zero → isSC y = true → cok (top r) y = true → ev (top r) < ev y →
    wd (cx r (top r) y) = r ∧ (inSt y = true → isChain (cx r (top r) y) = false) := by
  have hSM := (size_top r).trans R.rM
  obtain ⟨s, hs, hss⟩ := R.S0
  obtain ⟨A, hA⟩ := R.hc
  obtain ⟨-, r2, hl, -⟩ := Ch.facts hA
  have nl : ∀ {y : T}, sizeOf y ≤ M → isOT y = true → ev (top r) < ev y → y ≠ top r ∧ ¬ lt y (top r) = true := by
    intro y hM hO h
    exact ⟨by rintro rfl; exact _root_.lt_irrefl _ h, fun q => absurd h ((H _ _ hM hSM (by omega) hO R.SO).1.1 q).not_gt⟩
  intro y
  induction y with
  | I => intros; exact ⟨rfl, fun h => by simp [inSt] at h⟩
  | Om => intro _ _ _ _ _ h; rw [ev_Om] at h; exact absurd (r2.trans hl) h.not_gt
  | zero | add _ _ | phi _ _ => intro _ _ _ h; cases h
  | Ib t _ => intro _ hO h0; exact absurd h0 (isOT_Ib hO)
  | dag t ih =>
    intro hM hO h0 _ ok h
    obtain ⟨n1, n2⟩ := nl hM hO h
    obtain ⟨tO, ts⟩ := isOT_dag hO h0
    obtain ⟨t1, t2⟩ := ev_stOrZero t ts
    have ok : cok (top r) t = true := by
      simp only [cok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
      rcases ok with (q | q) | q
      · exact absurd q n1
      · exact absurd q n2
      · exact q.2
    have e : cx r (top r) (.dag t) = .dag (cx r (top r) t) := by simp only [cx, n1, n2, if_false]; simp
    rw [e]
    refine ⟨?_, fun _ => rfl⟩
    by_cases ht : t = top r
    · have : cx r (top r) t = r := by rw [ht, hs]; simp [cx]
      rw [this]; simp only [wd, R.ch, if_true]
    · have hSe : ev (top r) = dg (ev s) := by rw [hs]; exact ev_dag (wd_dag_st hss)
      have hle : ev (top r) ≤ ev t := by
        rw [ev_dag h0, hSe] at h
        rw [hSe]
        by_contra hc; push Not at hc
        have : dg (ev t) ≤ dg (ev s) := dg_le_of_lt hc
        exact absurd h this.not_gt
      have hlt : ev (top r) < ev t := lt_of_le_of_ne hle (fun q => ht ((H _ _ hSM (by sz) (by sz) R.SO tO).2 q).symm)
      have tst : inSt t = true := by
        simp only [stOrZero, Bool.or_eq_true, beq_iff_eq] at ts
        rcases ts with rfl | ts
        · rw [ev_zero] at hlt; exact absurd hlt (not_lt.2 zero_le)
        · exact ts
      have tsc : isSC t = true := by cases t <;> simp_all [inSt, isSC]
      obtain ⟨i1, i2⟩ := ih (by sz) tO (inSt_facts t tst).1 tsc ok hlt
      simp only [wd, i2 tst, i1]; simp
  | psi p n a ih _ _ =>
    intro hM hO h0 _ ok h
    obtain ⟨n1, n2⟩ := nl hM hO h
    have ok : cok (top r) p = true := by
      simp only [cok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
      rcases ok with q | q
      · exact absurd q n2
      · exact q.1.1.2
    have e : cx r (top r) (.psi p n a) = .psi (cx r (top r) p) (cx r (top r) n) (cx r (top r) a) := by
      simp only [cx, n2]; simp
    have hp := (isOT_psi_sub hO).1
    have hlt := h.trans (psi_facts HV hO h0 hM).1
    have psc : isSC p = true := by
      rcases isOT_psi hO h0 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, -, s', ts, -⟩
      · rfl
      · rfl
      · cases p <;> simp_all [top, isSC]
    rw [e]
    refine ⟨(ih (by sz) hp h0 psc ok hlt).1, fun q => ?_⟩
    simp only [inSt, beq_iff_eq] at q; subst q; rfl

theorem not_sc_not_crt {M : Nat} (HV : VB M) (L : HL (M + 1)) {b : T} (hb : isOT b = true) (hM : sizeOf b ≤ M)
    (h : ¬ isSC b = true) : ¬ Crt (ev b) := by
  have HL' := SL_of_HL (fun u v a b c d => L u v (by omega) (by omega) c d : HL M)
  have HT := TL_of_HL (fun u v a b c d => L u v (by omega) (by omega) c d : HL M)
  intro c
  cases b with
  | zero => rw [ev_zero] at c; exact _root_.lt_irrefl _ c.1
  | add u v => exact sum_not_principal HV HL' hb hM c.prin
  | phi u v =>
    obtain ⟨c1, c2⟩ := phi_comp HV HL' HT _ u v rfl hb hM
    have := (c.2 _ c1 _ c2).2; rw [← ev_phi] at this; exact _root_.lt_irrefl _ this
  | _ => exact h rfl

/-- **⟦y[ρ/S]⟧ is the collapse of ⟦y⟧** for y ∈ M_ρ. -/
theorem col_cx {M : Nat} (HV : VB M) (L : HL (M + 1)) {r : T} (R : RD M r) : ∀ y : T, sizeOf y ≤ M →
    isOT y = true → cok (top r) y = true → un r (top r) (cx r (top r) y) = y →
    Hull (B * ev (p0 r)) (ev r) (ev y) →
    CL (ev r) (ev (p0 r)) (ev (top r)) (ev y) (ev (cx r (top r) y)) := by
  have H : HB M (2 * M + 3) := fun u v hu hv _ hu' hv' => L u v (by omega) (by omega) hu' hv'
  have LM : HL M := fun u v a b c d => L u v (by omega) (by omega) c d
  have HL' := SL_of_HL LM
  have HT := TL_of_HL LM
  have hSM := (size_top r).trans R.rM
  obtain ⟨s, hs, hss⟩ := R.S0
  obtain ⟨A, hA⟩ := R.hc
  obtain ⟨r1, r2, hl, -, c, c1, c2, hSc, -⟩ := Ch.facts hA
  have hSr := Ch.regS hA
  have low : ∀ {y : T}, sizeOf y ≤ M → isOT y = true → lt y (top r) = true →
      Hull (B * ev (p0 r)) (ev r) (ev y) → ev y < ev r := fun hM hO h hH =>
    Ch.cl hA _ hH ((H _ _ hM hSM (by omega) hO R.SO).1.1 h)
  -- strongly critical y > S
  have sc : ∀ {y : T}, sizeOf y ≤ M → isOT y = true → wd y = .zero → isSC y = true → cok (top r) y = true →
      un r (top r) (cx r (top r) y) = y → Hull (B * ev (p0 r)) (ev r) (ev y) →
      y ≠ top r → ¬ lt y (top r) = true →
      CL (ev r) (ev (p0 r)) (ev (top r)) (ev y) (ev (cx r (top r) y)) := by
    intro y hM hO h0 sy ok hu hH n1 n2
    have hlt : ev (top r) < ev y := by
      obtain ⟨g1, g2⟩ := H _ _ hM hSM (by omega) hO R.SO
      rcases lt_trichotomy (ev y) (ev (top r)) with q | q | q
      · exact absurd (g1.2 q) n2
      · exact absurd (g2 q) n1
      · exact q
    have hw := (wd_cx HV H R y hM hO h0 sy ok hlt).1
    have e := ev_coll (x := cx r (top r) y) (by rw [hw]; exact R.ne)
    rw [hw, hu] at e; rw [e]
    exact .sc (sc_crt HV hO hM sy) hlt hH
  intro y
  induction y with
  | zero => intros; show CL _ _ _ (ev .zero) (ev .zero); rw [ev_zero]; exact .lo r1.pos
  | Om => intros; show CL _ _ _ (ev .Om) (ev .Om); rw [ev_Om]; exact .lo r2
  | I =>
    intro hM hO ok hu hH
    refine sc hM hO rfl rfl ok hu hH (by rw [hs]; simp) (fun h => ?_)
    have := (H _ _ hM hSM (by omega) hO R.SO).1.1 h
    rw [ev_I, hSc] at this; exact absurd (dg_lt_II c2) this.not_gt
  | Ib t _ =>
    intro hM hO ok _ hH
    simp only [cok] at ok
    exact .lo (low hM hO ok hH)
  | add u v ihu ihv =>
    intro hM hO ok hu hH
    obtain ⟨uO, vO, ua, v0, -⟩ := isOT_add hO
    simp only [cok, Bool.and_eq_true] at ok
    simp only [cx, un, T.add.injEq] at hu
    have u0 : u ≠ .zero := by rintro rfl; cases ua
    have pu := ap_principal HV uO (by sz) ua
    have eu := ev_pos HV uO (by sz) u0
    have tl := sum_tail_lt HV LM hO hM
    have hH' := hH
    rw [ev_add, Hull_eq] at hH'
    obtain ⟨g1, g2⟩ := gen_add_inv hH' (ev u) (ev v) pu eu tl rfl
    rw [← Hull_eq] at g1 g2
    have i1 := ihu (by sz) uO ok.1 hu.1 g1
    have i2 := ihv (by sz) vO ok.2 hu.2 g2
    show CL _ _ _ (ev (.add u v)) (ev (.add _ _))
    rw [ev_add, ev_add]
    by_cases q : ev u < ev r
    · have q2 : ev v < ev r := tl.trans_le (principal_mul_omega0_le pu r1.rprin eu q)
      rw [← (Col.lo q).fn r1 hSr hl i1, ← (Col.lo q2).fn r1 hSr hl i2]
      exact .lo (r1.radd q q2)
    · exact .add pu (not_lt.1 q) (ev_pos HV vO (by sz) v0) tl i1 i2
  | phi u v ihu ihv =>
    intro hM hO ok hu hH
    obtain ⟨uO, vO, hnf⟩ := isOT_phi hO
    simp only [cok, Bool.and_eq_true] at ok
    simp only [cx, un, T.phi.injEq] at hu
    obtain ⟨c1, c2⟩ := phi_comp HV HL' HT _ u v rfl hO hM
    rw [ev_phi] at c1 c2 hH
    have hH' := hH
    rw [Hull_eq] at hH'
    obtain ⟨g1, g2⟩ := gen_phi_inv c1 c2 hH' rfl
    rw [← Hull_eq] at g1 g2
    have i1 := ihu (by sz) uO ok.1 hu.1 g1
    have i2 := ihv (by sz) vO ok.2 hu.2 g2
    show CL _ _ _ (ev (.phi u v)) (ev (.phi _ _))
    rw [ev_phi, ev_phi]
    by_cases q : veblen (ev u) (ev v) < ev r
    · rw [← (Col.lo (c1.trans q)).fn r1 hSr hl i1, ← (Col.lo (c2.trans q)).fn r1 hSr hl i2]
      exact .lo q
    · refine .phi c1 c2 (not_lt.1 q) (fun e => ?_) i1 i2
      have v0 : v = .zero := by
        by_contra h; exact absurd e (ev_pos HV vO (by sz) h).ne'
      exact not_sc_not_crt HV L uO (by sz) (fun h => (phiNF_parts hnf).1 ⟨v0, h⟩)
  | dag t _ =>
    intro hM hO ok hu hH
    by_cases n1 : T.dag t = top r
    · have : cx r (top r) (.dag t) = r := by simp only [cx, n1, if_true]
      rw [this, n1]; exact .tp
    by_cases n2 : lt (T.dag t) (top r) = true
    · have : cx r (top r) (.dag t) = .dag t := by simp only [cx, n1, n2, if_true, if_false]
      rw [this]; exact .lo (low hM hO n2 hH)
    · refine sc hM hO ?_ rfl ok hu hH n1 n2
      simp only [cok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
      rcases ok with (q | q) | q
      · exact absurd q n1
      · exact absurd q n2
      · exact q.1
  | psi p n a _ _ _ =>
    intro hM hO ok hu hH
    by_cases n2 : lt (T.psi p n a) (top r) = true
    · have : cx r (top r) (.psi p n a) = .psi p n a := by simp only [cx, n2, if_true]
      rw [this]; exact .lo (low hM hO n2 hH)
    · refine sc hM hO ?_ rfl ok hu hH (by rw [hs]; simp) n2
      simp only [cok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
      rcases ok with q | q
      · exact absurd q n2
      · exact q.1.1.1
end

/-! ### The induction -/

section
variable [H0 : HasLC]
include H0

theorem svt_coll {M : Nat} (HV : VB M) (L : HL (M + 1)) {z : T} (hzM : sizeOf z ≤ M + 1) (hz : isOT z = true)
    (hw : wd z ≠ .zero) :
    Hull (B * ev (p0 (wd z))) (ev (wd z)) (ev (un (wd z) (top (wd z)) z)) ∧
    ev (top (wd z)) < ev (un (wd z) (top (wd z)) z) ∧
    match (generalizing := false) z with
    | .dag t => CT (wd z) t
    | .psi p n a => CT (wd z) p ∧ CT (wd z) n ∧ CT (wd z) a
    | _ => True := by
  have H : HB M (2 * M + 3) := fun u v hu hv _ hu' hv' => L u v (by omega) (by omega) hu' hv'
  have HS := SB_of_HB H
  have C := isOT_coll hz hw
  have hrM : sizeOf (wd z) ≤ M := by have := (size_wd z).resolve_left hw; omega
  have hbM : sizeOf (un (wd z) (top (wd z)) z) ≤ M := by have := size_un_lt hw z rfl; omega
  have hSM := (size_top (wd z)).trans hrM
  have hpM := (size_p0 (wd z)).trans hrM
  have rsc : isSC (wd z) = true := by obtain ⟨p, n, b, s, e, -⟩ := chain_top C.ch; rw [e]; rfl
  have R : RD M (wd z) := by
    obtain ⟨p, n, b, s, e, ht⟩ := chain_top C.ch
    have rO := C.rO; have r0 := C.r0; have hr := hrM
    have et : top (wd z) = .dag s := by rw [e]; exact ht
    rw [e] at rO r0 hr
    obtain ⟨sO, ss⟩ := top_valid p s (isOT_psi_sub rO).1 r0 ht
    refine ⟨C.r0, hw, C.ch, C.rO, hrM, ⟨ixT b n + 1, ?_⟩, by rw [et]; exact isOT_dag_mk sO ss, s, et, ss⟩
    rw [et, e]
    exact chain_HC HV p n b s rO r0 hr ht (Order.lt_add_one_iff.2 le_rfl)
  have hm := klt_hull HV HS _ _ _ hbM hrM hpM (by omega) (by omega) C.bO C.rO (p0_valid _ C.rO)
    (TD_sc HV C.rO hrM rsc C.r0) C.mM
  have hlS := HS _ _ hSM hbM (by omega) R.SO C.bO C.lS
  refine ⟨hm, hlS, ?_⟩
  obtain ⟨A, hA⟩ := R.hc
  have hrb : ¬ ev (un (wd z) (top (wd z)) z) < ev (wd z) := ((Ch.facts hA).2.2.1.trans hlS).not_gt
  have n1 : un (wd z) (top (wd z)) z ≠ top (wd z) := by
    intro e; rw [e] at hlS; exact _root_.lt_irrefl _ hlS
  have n2 : ¬ lt (un (wd z) (top (wd z)) z) (top (wd z)) = true := fun h =>
    absurd hlS (HS _ _ hbM hSM (by omega) C.bO R.SO h).not_gt
  have ok := C.ok; have cu := C.cu; have bO := C.bO; have b0 := C.b0; have r0 := C.r0
  cases z with
  | dag t =>
    generalize er : wd (.dag t) = r at *
    simp only [un, er, if_true] at n1 n2 ok cu bO b0 hbM hm hrb
    simp only [cx, n1, n2, if_false, Bool.false_eq_true, T.dag.injEq] at cu
    simp only [cok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    have ok := (ok.resolve_left (fun h => h.elim n1 n2)).2
    obtain ⟨t1, t2⟩ := ev_stOrZero _ (isOT_dag bO b0).2
    rw [ev_dag b0] at hm hrb
    have := col_cx HV L R (un r (top r) t) (by sz) (isOT_dag bO b0).1 ok (by rw [cu])
      ((hull_dg_inv hm t1).resolve_left hrb)
    rw [cu] at this; exact this
  | psi p n a =>
    generalize er : wd (.psi p n a) = r at *
    have er' : wd p = r := er
    have ne : T.psi p n a ≠ r := by intro e; rw [← e] at r0; exact hw (er.symm.trans r0)
    simp only [un, ne, er', if_true, if_false] at n1 n2 ok cu bO b0 hbM hm hrb
    simp only [cx, n2, if_false, Bool.false_eq_true, T.psi.injEq] at cu
    simp only [cok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨-, k1⟩, k2⟩, k3⟩ := ok.resolve_left n2
    obtain ⟨o1, o2, o3⟩ := isOT_psi_sub bO
    obtain ⟨-, i2, i3, i4⟩ := psi_inv HV bO b0 hbM hm hrb
    have j1 := col_cx HV L R (un r (top r) p) (by sz) o1 k1 (by rw [cu.1]) i3
    have j2 := col_cx HV L R (un r (top r) n) (by sz) o2 k2 (by rw [cu.2.1]) i4
    have j3 := col_cx HV L R (un r (top r) a) (by sz) o3 k3 (by rw [cu.2.2]) i2
    rw [cu.1] at j1; rw [cu.2.1] at j2; rw [cu.2.2] at j3
    exact ⟨j1, j2, j3⟩
  | _ => trivial

theorem svt_step {M : Nat} (HV : VB M) (L : HL (M + 1)) : VB (M + 1) := by
  intro z hzM hz
  by_cases hz' : sizeOf z ≤ M
  · exact HV z hz' hz
  have H : HB M (2 * M + 3) := fun u v hu hv _ hu' hv' => L u v (by omega) (by omega) hu' hv'
  have HS := SB_of_HB H
  refine ⟨fun h0 => ?_, svt_coll HV L hzM hz⟩
  cases z with
  | psi p y c =>
    obtain ⟨hp, hy, hc⟩ := isOT_psi_sub hz
    have hcM : sizeOf c ≤ M := by sz
    have hyM : sizeOf y ≤ M := by sz
    have hpM : sizeOf p ≤ M := by sz
    have K : ∀ {u δ a : T}, isOT u = true → isOT δ = true → isOT a = true → sizeOf u ≤ M →
        sizeOf δ ≤ M → sizeOf a ≤ M → TD (ev δ) → Klt δ u a = true → Hull (B * ev a) (ev δ) (ev u) :=
      fun h1 h2 h3 m1 m2 m3 hD h => klt_hull HV HS _ _ _ m1 m2 m3 (by omega) (by omega) h1 h2 h3 hD h
    cases p with
    | Om =>
      unfold isOT at hz; simp only [h0, ne_eq, not_true_eq_false, dite_false, Bool.and_eq_true] at hz
      have := K hc isOT_zero hc hcM (by have := sizeOf_pos c; sz) hcM (by rw [ev_zero]; exact TD_low zero_le) hz.2.2
      rw [ev_zero] at this; exact this
    | I =>
      unfold isOT at hz; simp only [h0, ne_eq, not_true_eq_false, dite_false, Bool.and_eq_true] at hz
      exact (ki_hull HV HS hc hcM c hcM (by omega) hc).1 hz.2.2
    | dag s =>
      unfold isOT at hz; simp only [h0, ne_eq, not_true_eq_false, dite_false, Bool.and_eq_true] at hz
      obtain ⟨-, ⟨k1, k2⟩, k3⟩ := hz
      have hD : TD (ev (.dag s)) := TD_sc HV hp hpM rfl h0
      obtain ⟨sc, sI⟩ := ev_stOrZero s (isOT_dag hp h0).2
      have q2 := K hc hp hc hcM hpM hcM hD k2
      have q1 := K hp hp hc hpM hpM hcM hD k1
      have q3 := K hy hp hc hyM hpM hcM hD k3
      show NF _ _ _ _ ∧ _
      rw [ev_dag h0] at q1 q2 q3 ⊢
      exact ⟨NF_exists (dg_reg _) (Mc_stat (dg_DSR sI) _ _) sc (lt_dg _) (Om_lt_dg _) le_rfl (dg_lt_II sI)
        q1 q2 q3 q2, le_rfl, ev_lt_B HV y hy hyM⟩
    | psi q w b =>
      have hsh := isOT_psi hz h0
      have hD : TD (ev (.psi q w b)) := TD_sc HV hp hpM rfl h0
      unfold isOT at hz; simp only [h0, ne_eq, not_true_eq_false, dite_false, Bool.and_eq_true] at hz
      obtain ⟨-, ⟨⟨⟨⟨-, k0⟩, k1⟩, k2⟩, k3⟩, k4⟩ := hz
      obtain ⟨s, ts, sO, hss⟩ : ∃ s, top (T.psi q w b) = .dag s ∧ isOT s = true ∧ stOrZero s = true := by
        rcases hsh with ⟨h, -⟩ | ⟨h, -⟩ | h
        · cases h
        · cases h
        · exact h.2.2
      have q1 : q ≠ .Om := by rintro rfl; simp [top] at ts
      have q2 : q ≠ .I := by rintro rfl; simp [top] at ts
      obtain ⟨sc, sI⟩ := ev_stOrZero s hss
      obtain ⟨l0, u0⟩ := chain_pos HV q w b s hp h0 hpM ts
      obtain ⟨hN, hle, -⟩ := (SV0_psi q1 q2).1 ((HV _ hpM hp).1 h0)
      have hmc := hN.mc; have hreg := hN.reg; have hOm := hN.Om_lt
      rw [← ev_psi q1 q2 h0] at hmc hreg hOm
      obtain ⟨-, wO, bO⟩ := isOT_psi_sub hp
      have e0 := p0_valid _ hp
      have z0 := p0_size q w b
      have g1 := K hp hp hc hpM hpM hcM hD k1
      have hbc : ev b < ev c := by
        rw [Klt.eq_def] at k1
        simp only [lt_irrefl, Bool.false_or, Bool.and_eq_true] at k1
        exact HS _ _ (by sz) hcM (by sz) bO hc k1.1.1.1
      have st := (mem_Mc.1 hmc).2 (ev y) (HS _ _ hyM (by sz) (by sz) hy wO k0)
        (K hy hp e0 hyM hpM (by omega) hD k4)
      exact ⟨NF_exists hreg st sc l0 hOm u0.le (dg_lt_II sI) g1 (K hc hp hc hcM hpM hcM hD k2)
        (K hy hp hc hyM hpM hcM hD k3) (p0_hull HV q w b hp h0 hpM g1 (_root_.lt_irrefl _)),
        hle.trans hbc.le, ev_lt_B HV y hy hyM⟩
    | _ => rcases isOT_psi hz h0 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, s, h, -⟩ <;> simp [top] at h
  | _ => simp [SV0]

theorem inner {M : Nat} (HV : VB M) (L : HL M) : ∀ S, HB M S := by
  intro S
  induction S with
  | zero => exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ S ih => exact fun u v hu hv hs hu' hv' => good_step HV L ih hu' hv' hu hv (by omega)

theorem stage : ∀ M, VB M ∧ HL (M + 1) := by
  intro M
  induction M with
  | zero =>
    exact ⟨fun z hz _ => absurd hz (by have := sizeOf_pos z; omega),
      fun u _ hu _ _ _ => absurd hu (by have := sizeOf_pos u; omega)⟩
  | succ M ih =>
    have HV' := svt_step ih.1 ih.2
    exact ⟨HV', fun u v hu hv hu' hv' =>
      inner HV' ih.2 (2 * M + 5) u v (by omega) (by omega) (by omega) hu' hv'⟩

theorem good {x y : T} (hx : isOT x = true) (hy : isOT y = true) : Good x y :=
  (stage (sizeOf x + sizeOf y)).2 x y (by omega) (by omega) hx hy
end

/-- **Lemma 3.37 for coded terms** (nested collapses included), under `LC`. -/
theorem lemma337_coded (h : LC) :
    (∀ x, lt x x = false) ∧
    (∀ x y, isOT x = true → isOT y = true → lt x y = true → lt y x = false) ∧
    (∀ x y z, isOT x = true → isOT y = true → isOT z = true →
        lt x y = true → lt y z = true → lt x z = true) ∧
    (∀ x y, isOT x = true → isOT y = true → lt x y = true ∨ x = y ∨ lt y x = true) ∧
    (∀ x y, isOT x = true → isOT y = true → (lt x y = true ↔ ev x < ev y)) := by
  haveI : HasLC := ⟨h⟩
  refine ⟨F3.lt_irrefl, fun x y hx hy h => ?_, fun x y z hx hy hz h1 h2 => ?_, fun x y hx hy => ?_,
    fun x y hx hy => (good hx hy).1⟩
  · cases h' : lt y x
    · rfl
    · exact absurd ((good hx hy).1.1 h) ((good hy hx).1.1 h').not_gt
  · exact (good hx hz).1.2 (((good hx hy).1.1 h1).trans ((good hy hz).1.1 h2))
  · rcases lt_trichotomy (ev x) (ev y) with h | h | h
    · exact Or.inl ((good hx hy).1.2 h)
    · exact Or.inr (Or.inl ((good hx hy).2 h))
    · exact Or.inr (Or.inr ((good hy hx).1.2 h))

theorem coded_wf (h : LC) : WellFounded (fun x y : {t : T // isOT t = true} => lt x.1 y.1 = true) := by
  haveI : HasLC := ⟨h⟩
  exact Subrelation.wf (fun {a b} h => (good a.2 b.2).1.1 h)
    (InvImage.wf (fun x : {t : T // isOT t = true} => ev x.1) Ordinal.lt_wf)

#print axioms lemma337_coded
#print axioms coded_wf
end Z2Consistency.F3.Sem
