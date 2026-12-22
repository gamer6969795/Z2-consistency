/-
  F2/Sem/Final.lean
  =================
  `Good x y` for all shapes, the joint induction, and the linear order on coded terms
  (nested collapses included), under the hypothesis `LC`.
-/
import Z2Consistency.F2.Sem.Good

namespace Z2Consistency.F2.Sem
set_option linter.all false
open Cardinal Ordinal Z2Consistency.F2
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

/-- † and ψ_π, π ≠ Ω: the general clauses of Def. 3.35 apply. -/
def Mid (x : T) : Prop := (∃ t, x = .dag t) ∨ ∃ p z b, x = .psi p z b ∧ p ≠ .Om
theorem ltSC_mid {x y : T} (hx : Mid x) (hy : Mid y) (h : x ≠ y) :
    ltSC x y = (case2 x y || case3 x y || case4 x y || case5 x y || case7 x y) := by
  rcases hx with ⟨t, rfl⟩ | ⟨p, z, b, rfl, hp⟩ <;> rcases hy with ⟨s, rfl⟩ | ⟨q, w, a, rfl, hq⟩
  · rw [ltSC.eq_def]; simp [h]
  · rw [ltSC.eq_def]; cases q <;> simp_all
  · rw [ltSC.eq_def]; cases p <;> simp_all
  · rw [ltSC.eq_def, if_neg h, if_neg (by simp), if_neg (by simp)]; cases p <;> cases q <;> simp_all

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
theorem sc_shape {x : T} (hx : isOT x = true) (h : isSC x = true) : x = .Om ∨ x = .I ∨
    (∃ t, x = .dag t ∧ isOT t = true ∧ stOrZero t = true) ∨
    (∃ b, x = .psi .Om .zero b ∧ isOT b = true) ∨ (∃ b, x = .psi .I .zero b ∧ isOT b = true) ∨
    (∃ p y b, x = .psi p y b ∧ p ≠ .Om ∧ p ≠ .I ∧ ∃ s, top p = .dag s ∧ isOT s = true ∧ stOrZero s = true) := by
  cases x with
  | zero | add _ _ | phi _ _ => simp [isSC] at h
  | Om => exact Or.inl rfl
  | I => exact Or.inr (Or.inl rfl)
  | dag t => exact Or.inr (Or.inr (Or.inl ⟨t, rfl, isOT_dag hx⟩))
  | psi p y b =>
    have hb := (isOT_psi_sub hx).2.2
    rcases isOT_psi hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl, hb⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl, hb⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, y, b, rfl, h1, h2, h3⟩))))

omit H0 in
theorem isOT_dag_mk {t : T} (h : isOT t = true) (h' : stOrZero t = true) : isOT (.dag t) = true := by
  unfold isOT; simp only [stOrZero, Bool.or_eq_true, beq_iff_eq] at h'
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
  exact h'.imp id (fun q => ⟨h, q⟩)

include HV H in
theorem case7_sound {p x b q y a t s : T} (hβ : isOT (.psi p x b) = true)
    (hα : isOT (.psi q y a) = true) (tp : top p = .dag t) (tq : top q = .dag s)
    (hβM : sizeOf (T.psi p x b) ≤ M) (hαM : sizeOf (T.psi q y a) ≤ M)
    (hS : sizeOf (T.psi p x b) + sizeOf (T.psi q y a) ≤ S)
    (h : case7 (.psi p x b) (.psi q y a) = true) :
    ev (.psi p x b) < ev (.psi q y a) := by
  obtain ⟨l1, u1⟩ := chain_pos HV p x b t hβ hβM tp
  obtain ⟨tO, tt⟩ := top_valid p t (isOT_psi_sub hβ).1 tp
  obtain ⟨sO, ss⟩ := top_valid q s (isOT_psi_sub hα).1 tq
  have z1 := size_top p; have z2 := size_top q; rw [tp] at z1; rw [tq] at z2
  have tD := isOT_dag_mk tO tt; have sD := isOT_dag_mk sO ss
  rw [c7_pp tp tq] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h.2 with h | ⟨h1, h2⟩
  · exact u1.trans ((H _ _ (by sz) hαM (by sz) tD hα).1.1 h)
  · exfalso
    have e2 := (H _ _ hβM (by sz) (by sz) hβ sD).1.1 h1
    have e3 := (H _ _ (by sz) (by sz) (by sz) sD tD).1.1 h2
    exact absurd e3 (not_lt.2 (dg_le_of_lt (l1.trans e2)))

include HV L H in
theorem ltSC_iff {x y : T} (hx : isOT x = true) (hy : isOT y = true) (hxM : sizeOf x ≤ M)
    (hyM : sizeOf y ≤ M) (hS : sizeOf x + sizeOf y ≤ S) (sx : isSC x = true) (sy : isSC y = true) :
    ltSC x y = true ↔ ev x < ev y := by
  by_cases hxy : x = y
  · subst hxy; simp [ltSC_self]
  have c5 : ∀ {p z b q w a}, x = .psi p z b → y = .psi q w a →
      (case5 x y = true ↔ ev x < ev y) := by
    intro p z b q w a h1 h2; subst h1; subst h2
    exact case5_iff HV L H hx hy hxM hyM hS
  have up : ∀ {z : T}, isOT z = true → isSC z = true → sizeOf z ≤ M → z ≠ .I → ev z < II := by
    intro z hz sz hzM hI
    rcases sc_shape hz sz with rfl | rfl | ⟨t, rfl, -, ht⟩ | ⟨b, rfl, -⟩ | ⟨b, rfl, -⟩ | ⟨p, z, b, rfl, p1, p2, s, tp, -, hss⟩
    · exact Om_lt_II
    · exact absurd rfl hI
    · exact dg_lt_II (ev_stOrZero t ht).2
    · exact (psiOm_spec _).1.trans Om_lt_II
    · exact (psiI_spec _).1
    · exact (chain_pos HV _ _ _ s hz hzM tp).2.trans (dg_lt_II (ev_stOrZero s hss).2)
  by_cases yI : y = .I
  · subst yI
    have : ltSC x .I = true := by rw [ltSC.eq_def]; simp [hxy]
    simp only [this, true_iff]; exact up hx sx hxM hxy
  have yII := up hy sy hyM yI
  by_cases xI : x = .I
  · subst xI
    have : ltSC .I y = false := by rw [ltSC.eq_def]; simp [hxy, yI]
    rw [this]
    exact ⟨fun h => by simp at h, fun h => absurd h (show ev y < ev T.I from yII).not_gt⟩
  have big : ∀ {z : T}, isOT z = true → sizeOf z ≤ M → Mid z → Om < ev z := by
    intro z hz hzM h
    rcases h with ⟨t, rfl⟩ | ⟨p, w, b, rfl, p1⟩
    · exact Om_lt_dg _
    · by_cases p2 : p = .I
      · subst p2; exact Om_lt_psiI _
      · rw [ev_psi p1 p2]; exact ((SVt_psi p1 p2).1 (HV _ hzM hz)).1.Om_lt
  have cls : ∀ {z : T}, isOT z = true → isSC z = true → z ≠ .I →
      z = .Om ∨ (∃ b, z = .psi .Om .zero b) ∨ Mid z := by
    intro z hz sz hI
    rcases sc_shape hz sz with rfl | rfl | ⟨t, rfl, -⟩ | ⟨b, rfl, -⟩ | ⟨b, rfl, -⟩ | ⟨p, z, b, rfl, p1, -⟩
    · exact Or.inl rfl
    · exact absurd rfl hI
    · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, by simp⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, p1⟩))
  rcases cls hx sx xI with rfl | ⟨b, rfl⟩ | mx
  · -- x = Ω
    rcases cls hy sy yI with rfl | ⟨a, rfl⟩ | my
    · exact absurd rfl hxy
    · have : ltSC .Om (.psi .Om .zero a) = false := by rw [ltSC.eq_def]; simp
      rw [this]; exact ⟨fun h => by simp at h, fun h => absurd h (psiOm_spec _).1.not_gt⟩
    · have : ltSC .Om y = true := by
        rcases my with ⟨t, rfl⟩ | ⟨p, w, a, rfl, p1⟩
        · rw [ltSC.eq_def]; simp
        · rw [ltSC.eq_def]; cases p <;> simp_all
      simp only [this, true_iff]; exact big hy hyM my
  · -- x = ψ_Ω
    rcases cls hy sy yI with rfl | ⟨a, rfl⟩ | my
    · have : ltSC (.psi .Om .zero b) .Om = true := by rw [ltSC.eq_def]; simp
      simp only [this, true_iff]; exact (psiOm_spec _).1
    · have : ltSC (.psi .Om .zero b) (.psi .Om .zero a) = case5 (.psi .Om .zero b) (.psi .Om .zero a) := by
        rw [ltSC.eq_def]; simp only [hxy, if_false]; simp
      rw [this]; exact c5 rfl rfl
    · have : ltSC (.psi .Om .zero b) y = true := by
        rcases my with ⟨t, rfl⟩ | ⟨p, w, a, rfl, p1⟩
        · rw [ltSC.eq_def]; simp
        · rw [ltSC.eq_def]; cases p <;> simp_all
      simp only [this, true_iff]; exact (psiOm_spec _).1.trans (big hy hyM my)
  rcases cls hy sy yI with rfl | ⟨a, rfl⟩ | my
  · have : ltSC x .Om = false := by
      rcases mx with ⟨t, rfl⟩ | ⟨p, w, a, rfl, p1⟩
      · rw [ltSC.eq_def]; simp
      · rw [ltSC.eq_def]; cases p <;> simp_all
    rw [this]; exact ⟨fun h => by simp at h, fun h => absurd h (big hx hxM mx).not_gt⟩
  · have : ltSC x (.psi .Om .zero a) = false := by
      rcases mx with ⟨t, rfl⟩ | ⟨p, w, a, rfl, p1⟩
      · rw [ltSC.eq_def]; simp
      · rw [ltSC.eq_def]; cases p <;> simp_all
    rw [this]; exact ⟨fun h => by simp at h, fun h => absurd (h.trans (psiOm_spec _).1) (big hx hxM mx).not_gt⟩
  rw [ltSC_mid mx my hxy]
  rcases sc_shape hx sx with rfl | rfl | ⟨t, rfl, tO, ht⟩ | ⟨b, rfl, -⟩ | ⟨b, rfl, -⟩ | ⟨p, z, b, rfl, p1, p2, s, tp, sO, hss⟩
  · rcases mx with ⟨_, h⟩ | ⟨_, _, _, h, _⟩ <;> cases h
  · exact absurd rfl xI
  · -- x = t†
    obtain ⟨tc, tI⟩ := ev_stOrZero t ht
    rcases sc_shape hy sy with rfl | rfl | ⟨t', rfl, tO', ht'⟩ | ⟨a, rfl, -⟩ | ⟨a, rfl, -⟩ | ⟨q, w, a, rfl, q1, q2, s', tq, sO', hss'⟩
    · rcases my with ⟨_, h⟩ | ⟨_, _, _, h, _⟩ <;> cases h
    · exact absurd rfl yI
    · obtain ⟨tc', tI'⟩ := ev_stOrZero t' ht'
      have q := le_iff' H hx tO' hxM (by sz) (by sz)
      simp only [case2.eq_def, c3_dd, c4_dd, c5_dd, c7_dd, ht, ht',
        Bool.or_false, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      exact q.trans (dg_lt_iff tc')
    · rcases my with ⟨_, h⟩ | ⟨_, _, _, h, h'⟩
      · cases h
      · cases h; exact absurd rfl h'
    · simp only [c2_dp, case3.eq_def, c4_dI, c5_dp, c7_dp, ht,
        Bool.or_false, Bool.false_or, Bool.true_and]
      exact (H t _ (by sz) hyM (by sz) tO hy).1.trans dg_lt_psiI
    · obtain ⟨sc', sI'⟩ := ev_stOrZero s' hss'
      obtain ⟨l, u⟩ := chain_pos HV _ _ _ s' hy hyM tq
      have z2 := size_top q; rw [tq] at z2
      have q := le_iff' H hx sO' hxM (by sz) (by sz)
      simp only [c2_dp, c3_dp q2, c4_dp tq, c5_dp, c7_dp, ht, hss',
        Bool.or_false, Bool.false_or, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      refine q.trans ⟨fun h => h.trans_lt l, fun h => ?_⟩
      exact (dg_lt_iff sc').2 (h.trans u)
  · rcases mx with ⟨_, h⟩ | ⟨_, _, _, h, h'⟩
    · cases h
    · cases h; exact absurd rfl h'
  · -- x = ψ_𝕀
    rcases sc_shape hy sy with rfl | rfl | ⟨t', rfl, tO', ht'⟩ | ⟨a, rfl, -⟩ | ⟨a, rfl, -⟩ | ⟨q, w, a, rfl, q1, q2, s', tq, sO', hss'⟩
    · rcases my with ⟨_, h⟩ | ⟨_, _, _, h, _⟩ <;> cases h
    · exact absurd rfl yI
    · have q := le_iff' H hx tO' hxM (by sz) (by sz)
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
    obtain ⟨l0, u0⟩ := chain_pos HV _ _ _ s hx hxM tp
    have z1 := size_top p; rw [tp] at z1
    rcases sc_shape hy sy with rfl | rfl | ⟨t', rfl, tO', ht'⟩ | ⟨a, rfl, -⟩ | ⟨a, rfl, -⟩ | ⟨q, w, a, rfl, q1, q2, s', tq, sO', hss'⟩
    · rcases my with ⟨_, h⟩ | ⟨_, _, _, h, _⟩ <;> cases h
    · exact absurd rfl yI
    · simp only [c2_pd, c3_pd p2, c4_pd tp, c5_pd, c7_pd, hss, ht',
        Bool.or_false, Bool.false_or, Bool.true_and]
      exact (H s _ (by sz) hyM (by sz) sO hy).1.trans
        ⟨fun h => u0.trans_le (dg_le_of_lt h), fun h => l0.trans h⟩
    · rcases my with ⟨_, h⟩ | ⟨_, _, _, h, h'⟩
      · cases h
      · cases h; exact absurd rfl h'
    · have q := c5 rfl rfl
      simpa only [c2_pp, c3_pp, c4_pp, c7_pI, Bool.or_false, Bool.false_or] using q
    · have q := c5 rfl rfl
      have r := case7_sound HV H hx hy tp tq hxM hyM hS
      simp only [c2_pp, c3_pp, c4_pp, Bool.false_or, Bool.or_eq_true]
      exact ⟨fun h => h.elim q.1 r, fun h => Or.inl (q.2 h)⟩

include HV L H in
theorem sc_inj {x y : T} (hx : isOT x = true) (hy : isOT y = true) (hxM : sizeOf x ≤ M)
    (hyM : sizeOf y ≤ M) (hS : sizeOf x + sizeOf y ≤ S) (sx : isSC x = true) (sy : isSC y = true)
    (e : ev x = ev y) : x = y := by
  have ir : ∀ {z : O}, ¬ z < z := fun h => _root_.lt_irrefl _ h
  have inj : ∀ {u v : T}, sizeOf u < sizeOf x → sizeOf v < sizeOf y → isOT u = true → isOT v = true →
      ev u = ev v → u = v := fun h1 h2 hu hv e => (H _ _ (by omega) (by omega) (by omega) hu hv).2 e
  -- the value determines the kind of an SC term
  have kind : ∀ {z : T}, isOT z = true → isSC z = true → sizeOf z ≤ M →
      (z = .Om ∧ ev z = Om) ∨ (z = .I ∧ ev z = II) ∨ (∃ t, z = .dag t ∧ isOT t = true ∧ StC (ev t) ∧ ev z = dg (ev t) ∧ ev z < II) ∨
      (∃ b, z = .psi .Om .zero b ∧ isOT b = true ∧ ev z = psiOm (ev b) ∧ Hull (B * ev b) (psiOm (ev b)) (ev b)) ∨
      (∃ b, z = .psi .I .zero b ∧ isOT b = true ∧ ev z = psiI (ev b) ∧ Hull (B * ev b) (psiI (ev b)) (ev b)) ∨
      (∃ p y b q, z = .psi p y b ∧ isOT p = true ∧ isOT y = true ∧ isOT b = true ∧
        ev z = psiN (ev p) (ev b) (ev y) q ∧ NF (ev p) (ev b) (ev y) q ∧ q ≤ ev b ∧ ev y < B) := by
    intro z hz sz hzM
    rcases sc_shape hz sz with rfl | rfl | ⟨t, rfl, tO, ht⟩ | ⟨b, rfl, bO⟩ | ⟨b, rfl, bO⟩ | ⟨p, y, b, rfl, p1, p2, -⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · obtain ⟨c1, c2⟩ := ev_stOrZero t ht
      exact Or.inr (Or.inr (Or.inl ⟨t, rfl, tO, c1, rfl, dg_lt_II c2⟩))
    · have h := HV _ hzM hz; simp only [SVt] at h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl, bO, rfl, Hull_mono le_rfl zero_le h⟩)))
    · have h := HV _ hzM hz; simp only [SVt] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl, bO, rfl, h⟩))))
    · obtain ⟨n1, n2, n3⟩ := (SVt_psi p1 p2).1 (HV _ hzM hz)
      obtain ⟨o1, o2, o3⟩ := isOT_psi_sub hz
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, y, b, _, rfl, o1, o2, o3, ev_psi p1 p2, n1, n2, n3⟩))))
  rcases kind hx sx hxM with ⟨rfl, e1⟩ | ⟨rfl, e1⟩ | ⟨t, rfl, tO, tc, e1, e1'⟩ | ⟨b, rfl, bO, e1, h1⟩ | ⟨b, rfl, bO, e1, h1⟩ | ⟨p, z, b, k, rfl, pO, zO, bO, e1, n1, n2, n3⟩ <;>
  rcases kind hy sy hyM with ⟨rfl, e2⟩ | ⟨rfl, e2⟩ | ⟨t', rfl, tO', tc', e2, e2'⟩ | ⟨a, rfl, aO, e2, h2⟩ | ⟨a, rfl, aO, e2, h2⟩ | ⟨q, w, a, k', rfl, qO, wO, aO, e2, m1, m2, m3⟩ <;>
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
      show _ ↔ veblen (ev b) (ev g) < veblen (ev b') (ev g')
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
    · have e' : veblen (ev b) (ev g) = veblen (ev b') (ev g') := e
      rw [veblen_eq_veblen_iff] at e'
      rcases e' with ⟨h1, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩
      · rw [b2 h1, g2 h2]
      · exact absurd (p2.trans_eq e) (by rw [h2]; exact _root_.lt_irrefl _)
      · exact absurd (p4.trans_eq e.symm) (by rw [← h2]; exact _root_.lt_irrefl _)
  · obtain ⟨hb, hg, -⟩ := isOT_phi hx
    obtain ⟨p1, p2⟩ := phi_comp HV HL' HT _ b g rfl hx hxM
    have b1 := (H b y (by sz) hyM (by sz) hb hy).1
    have g1 := (H g y (by sz) hyM (by sz) hg hy).1
    have cl := @sc_veblen_closed _ M HV y hy hyM sy
    refine ⟨?_, fun e => absurd (cl (e ▸ p1) (e ▸ p2)) (by
      rw [show veblen (ev b) (ev g) = ev y from e]; exact _root_.lt_irrefl _)⟩
    have : ltAP (.phi b g) y = (lt b y && lt g y) := by
      rw [ltAP.eq_def]; cases y <;> simp_all [isSC]
    rw [lt_eq_ltAP ax ay, this]; simp only [Bool.and_eq_true, b1, g1]
    exact ⟨fun h => cl h.1 h.2, fun h => ⟨p1.trans h, p2.trans h⟩⟩
  · obtain ⟨hb, hg, -⟩ := isOT_phi hy
    obtain ⟨p1, p2⟩ := phi_comp HV HL' HT _ b' g' rfl hy hyM
    have b1 := le_iff' H hx hb hxM (by sz) (by sz)
    have g1 := le_iff' H hx hg hxM (by sz) (by sz)
    have cl := @sc_veblen_closed _ M HV x hx hxM sx
    refine ⟨?_, fun e => absurd (cl (e ▸ p1) (e ▸ p2)) (by
      rw [show veblen (ev b') (ev g') = ev x from e.symm]; exact _root_.lt_irrefl _)⟩
    have : ltAP x (.phi b' g') = ((decide (x = b') || lt x b') || (decide (x = g') || lt x g')) := by
      rw [ltAP.eq_def]; cases x <;> simp_all [isSC]
    rw [lt_eq_ltAP ax ay, this]; simp only [Bool.or_eq_true, decide_eq_true_eq, b1, g1]
    refine ⟨fun h => h.elim (fun h => h.trans_lt p1) (fun h => h.trans_lt p2), fun h => ?_⟩
    by_contra hc; push Not at hc
    exact absurd h (cl hc.1 hc.2).not_gt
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
    · have p := ev_pos HV hy hyM h0
      refine ⟨⟨fun _ => p, fun _ => ?_⟩, fun e => absurd p (by rw [← e]; exact ir)⟩
      rw [lt.eq_def]; cases y <;> simp_all
  · obtain ⟨hx1, hx2, a1⟩ := isOT_add hx
    have px := sum_not_principal HV HL' hx hxM
    have tx := sum_tail_lt HV L hx hxM
    have posx := ev_pos HV hx hxM (by intro e; cases e)
    have pos1 := ev_pos HV hx1 (by sz) (nz a1)
    have pr1 := ap_principal HV hx1 (by sz) a1
    obtain ⟨q1, q2⟩ := principal_mul_omega0 pr1 pos1
    have sx : ev (T.add x1 x2) < ev x1 * ω := q1 q2 tx
    rcases shape3 y with rfl | ⟨y1, y2, rfl⟩ | ay
    · exact ⟨⟨fun h => by rw [lt.eq_def] at h; simp at h, fun h => absurd h (not_lt.2 zero_le)⟩,
        fun e => absurd posx (by rw [e]; exact ir)⟩
    · obtain ⟨hy1, hy2, a2⟩ := isOT_add hy
      have ty := sum_tail_lt HV L hy hyM
      have pos2 := ev_pos HV hy1 (by sz) (nz a2)
      have pr2 := ap_principal HV hy1 (by sz) a2
      obtain ⟨r1, r2⟩ := principal_mul_omega0 pr2 pos2
      have sy : ev (T.add y1 y2) < ev y1 * ω := r1 r2 ty
      obtain ⟨g1, g2⟩ := H x1 y1 (by sz) (by sz) (by sz) hx1 hy1
      obtain ⟨g3, g4⟩ := H x2 y2 (by sz) (by sz) (by sz) hx2 hy2
      refine ⟨?_, fun e => ?_⟩
      · rw [lt.eq_def]
        show _ ↔ ev x1 + ev x2 < ev y1 + ev y2
        by_cases e : x1 = y1
        · subst e; simp only [if_true, g3]; exact (add_lt_add_iff_left _).symm
        · simp only [e, if_false, ← lt_eq_ltAP a1 a2, g1]
          refine ⟨fun h => (sx.trans_le (principal_mul_omega0_le pr1 pr2 pos1 h)).trans_le le_self_add, fun h => ?_⟩
          by_contra hc
          have h' : ev y1 < ev x1 := lt_of_le_of_ne (not_lt.1 hc) (fun q => e (g2 q.symm))
          exact absurd h ((sy.trans_le (principal_mul_omega0_le pr2 pr1 pos2 h')).trans_le le_self_add).not_gt
      · obtain ⟨u1, u2⟩ := decomp_unique pr1 pr2 pos1 pos2 tx ty e
        rw [g2 u1, g4 u2]
    · have pry := ap_principal HV hy hyM ay
      obtain ⟨g1, g2⟩ := H x1 y (by sz) hyM (by sz) hx1 hy
      refine ⟨?_, fun e => absurd (e ▸ pry) px⟩
      have : lt (.add x1 x2) y = if x1 = y then false else ltAP x1 y := by
        rw [lt.eq_def]; cases y <;> simp_all [isAP]
      rw [this]
      by_cases e : x1 = y
      · subst e; simp only [if_true]
        exact ⟨fun h => by simp at h, fun h => absurd h (not_lt.2 le_self_add)⟩
      · simp only [e, if_false, ← lt_eq_ltAP a1 ay, g1]
        exact ⟨fun h => sx.trans_le (principal_mul_omega0_le pr1 pry pos1 h), fun h => le_self_add.trans_lt h⟩
  · have prx := ap_principal HV hx hxM ax
    have posx := ev_pos HV hx hxM (nz ax)
    rcases shape3 y with rfl | ⟨y1, y2, rfl⟩ | ay
    · exact ⟨⟨fun h => by rw [lt.eq_def] at h; cases x <;> simp_all, fun h => absurd h (not_lt.2 zero_le)⟩,
        fun e => absurd posx (by rw [e]; exact ir)⟩
    · obtain ⟨hy1, hy2, a2⟩ := isOT_add hy
      have ty := sum_tail_lt HV L hy hyM
      have pos2 := ev_pos HV hy1 (by sz) (nz a2)
      have pr2 := ap_principal HV hy1 (by sz) a2
      obtain ⟨r1, r2⟩ := principal_mul_omega0 pr2 pos2
      have sy : ev (T.add y1 y2) < ev y1 * ω := r1 r2 ty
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

/-! ### The induction -/

section
variable [H0 : HasLC]
include H0

theorem svt_step {M : Nat} (HV : VB M) (L : HL (M + 1)) : VB (M + 1) := by
  intro z hzM hz
  by_cases hz' : sizeOf z ≤ M
  · exact HV z hz' hz
  have H : HB M (2 * M + 3) := fun u v hu hv _ hu' hv' => L u v (by omega) (by omega) hu' hv'
  have HS := SB_of_HB H
  cases z with
  | psi p y c =>
    obtain ⟨hp, hy, hc⟩ := isOT_psi_sub hz
    have hcM : sizeOf c ≤ M := by sz
    have hyM : sizeOf y ≤ M := by sz
    have hpM : sizeOf p ≤ M := by sz
    have K : ∀ {u δ a : T}, isOT u = true → isOT δ = true → isOT a = true → sizeOf u ≤ M →
        sizeOf δ ≤ M → sizeOf a ≤ M → Klt δ u a = true → Hull (B * ev a) (ev δ) (ev u) :=
      fun h1 h2 h3 m1 m2 m3 h => klt_hull HV HS _ _ _ m1 m2 m3 (by omega) (by omega) h1 h2 h3 h
    cases p with
    | Om =>
      unfold isOT at hz; simp only [Bool.and_eq_true] at hz
      exact K hc isOT_zero hc hcM (by have := sizeOf_pos c; sz) hcM hz.2.2
    | I =>
      unfold isOT at hz; simp only [Bool.and_eq_true] at hz
      exact (ki_hull HV HS hc hcM c hcM (by omega) hc).1 hz.2.2
    | dag s =>
      unfold isOT at hz; simp only [Bool.and_eq_true] at hz
      obtain ⟨-, ⟨k1, k2⟩, k3⟩ := hz
      obtain ⟨sc, sI⟩ := ev_stOrZero s (isOT_dag hp).2
      have q2 := K hc hp hc hcM hpM hcM k2
      exact ⟨NF_exists (dg_reg _) (Mc_stat (dg_DSR sI) _ _) sc (lt_dg _) (Om_lt_dg _) le_rfl (dg_lt_II sI)
        (K hp hp hc hpM hpM hcM k1) q2 (K hy hp hc hyM hpM hcM k3) q2, le_rfl, ev_lt_B HV y hy hyM⟩
    | psi q w b =>
      have hsh := isOT_psi hz
      unfold isOT at hz; simp only [Bool.and_eq_true] at hz
      obtain ⟨-, ⟨⟨⟨⟨-, k0⟩, k1⟩, k2⟩, k3⟩, k4⟩ := hz
      obtain ⟨s, ts, sO, hss⟩ : ∃ s, top (T.psi q w b) = .dag s ∧ isOT s = true ∧ stOrZero s = true := by
        rcases hsh with ⟨h, -⟩ | ⟨h, -⟩ | h
        · cases h
        · cases h
        · exact h.2.2
      have q1 : q ≠ .Om := by rintro rfl; simp [top] at ts
      have q2 : q ≠ .I := by rintro rfl; simp [top] at ts
      obtain ⟨sc, sI⟩ := ev_stOrZero s hss
      obtain ⟨l0, u0⟩ := chain_pos HV q w b s hp hpM ts
      obtain ⟨hN, hle, -⟩ := (SVt_psi q1 q2).1 (HV _ hpM hp)
      have hmc := hN.mc; have hreg := hN.reg; have hOm := hN.Om_lt
      rw [← ev_psi q1 q2] at hmc hreg hOm
      obtain ⟨-, wO, bO⟩ := isOT_psi_sub hp
      have e0 := p0_valid q w b hp
      have z0 := p0_size q w b
      have g1 := K hp hp hc hpM hpM hcM k1
      have hbc : ev b < ev c := by
        rw [Klt.eq_def] at k1
        simp only [lt_irrefl, Bool.false_or, Bool.and_eq_true] at k1
        exact HS _ _ (by sz) hcM (by sz) bO hc k1.1.1.1
      have st := (mem_Mc.1 hmc).2 (ev y) (HS _ _ hyM (by sz) (by sz) hy wO k0)
        (K hy hp e0 hyM hpM (by omega) k4)
      exact ⟨NF_exists hreg st sc l0 hOm u0.le (dg_lt_II sI) g1 (K hc hp hc hcM hpM hcM k2)
        (K hy hp hc hyM hpM hcM k3) (p0_hull HV q w b hp hpM g1 (_root_.lt_irrefl _)),
        hle.trans hbc.le, ev_lt_B HV y hy hyM⟩
    | _ => unfold isOT at hz; simp at hz
  | _ => simp [SVt]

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
  refine ⟨F2.lt_irrefl, fun x y hx hy h => ?_, fun x y z hx hy hz h1 h2 => ?_, fun x y hx hy => ?_,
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
end Z2Consistency.F2.Sem
