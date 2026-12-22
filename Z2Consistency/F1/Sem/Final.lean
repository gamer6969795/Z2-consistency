/-
  F1/Sem/Final.lean
  =================
  `Good x y` for all shapes, the joint induction, and **Lemma 3.37 for F₀⁺**.
-/
import Z2Consistency.F1.Sem.Good

namespace Z2Consistency.F1.Sem
set_option linter.all false
open Cardinal Ordinal Z2Consistency.F1
open Z2Consistency.Sem (O Om II dg dgC StC IsLSt StC_zero StC_dg dg_lt_II zero_lt_II Om_lt_dg Om_lt_II
  lt_dg dg_mono dg_inj aleph0_lt_dgC veblen_lt_ord II_inacc dg_le_of_lt dg_le_StC principal_mul_omega0
  principal_mul_omega0_le decomp_unique decomp_principal ord_principal)

section
variable {M S : Nat} (HV : VB M) (L : HL M) (H : HB M S)

theorem dg_lt_iff {t s : O} (ht : StC t) (hs : StC s) : dg t ≤ s ↔ dg t < dg s := by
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

/-- Shapes of valid SC terms. -/
theorem sc_shape {x : T} (hx : isOT x = true) (h : isSC x = true) : x = .Om ∨ x = .I ∨
    (∃ t, x = .dag t ∧ isOT t = true ∧ stOrZero t = true) ∨
    (∃ b, x = .psi .Om .zero .zero b ∧ isOT b = true) ∨ (∃ b, x = .psi .I .zero .zero b ∧ isOT b = true) ∨
    (∃ s d y b, x = .psi (.dag s) d y b ∧ isOT s = true ∧ stOrZero s = true) := by
  cases x with
  | zero | add _ _ | phi _ _ => simp [isSC] at h
  | Om => exact Or.inl rfl
  | I => exact Or.inr (Or.inl rfl)
  | dag t => exact Or.inr (Or.inr (Or.inl ⟨t, rfl, isOT_dag hx⟩))
  | psi p d y b =>
    obtain ⟨hb, -, -, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨s, rfl, hs, hss, -⟩⟩ := isOT_psi hx
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl, hb⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl, hb⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, d, y, b, rfl, (isOT_dag hs).1, hss⟩))))

theorem Om_pos : (0:O) < Om := Cardinal.ord_pos.2 (Cardinal.aleph0_pos.trans aleph0_lt_aleph1)

include HV in
/-- Position of ψ_S-values. -/
theorem psiS_pos {s d y b : T} (hx : isOT (.psi (.dag s) d y b) = true)
    (hxM : sizeOf (T.psi (.dag s) d y b) ≤ M) (hss : stOrZero s = true) :
    NFS (dg (ev s)) (ev b) (ev d) (ev y) ∧ ev s < ev (.psi (.dag s) d y b) ∧
      ev (.psi (.dag s) d y b) < dg (ev s) := by
  have hN := NFS_of_SVt (HV _ hxM hx)
  obtain ⟨hc, hcI⟩ := ev_stOrZero s hss
  exact ⟨hN, base_lt_psiS' hc hcI hN, (NFS_spec hN).1⟩

include HV H in
theorem case7_sound {t d x b s e y a : T} (hβ : isOT (.psi (.dag t) d x b) = true)
    (hα : isOT (.psi (.dag s) e y a) = true) (tt : stOrZero t = true) (ss : stOrZero s = true)
    (hβM : sizeOf (T.psi (.dag t) d x b) ≤ M) (hαM : sizeOf (T.psi (.dag s) e y a) ≤ M)
    (hS : sizeOf (T.psi (.dag t) d x b) + sizeOf (T.psi (.dag s) e y a) ≤ S)
    (h : case7 (.psi (.dag t) d x b) (.psi (.dag s) e y a) = true) :
    ev (.psi (.dag t) d x b) < ev (.psi (.dag s) e y a) := by
  obtain ⟨-, l1, u1⟩ := psiS_pos HV hβ hβM tt
  have tO := isOT_psi_sub hβ; have sO := isOT_psi_sub hα
  rw [case7.eq_def] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h.2 with h | ⟨h1, h2⟩
  · exact u1.trans ((H _ _ (by sz) hαM (by sz) tO hα).1.1 h)
  · exfalso
    have e2 := (H _ _ hβM (by sz) (by sz) hβ sO).1.1 h1
    have e3 := (H _ _ (by sz) (by sz) (by sz) sO tO).1.1 h2
    exact absurd e3 (not_lt.2 (dg_le_of_lt (l1.trans e2)))

include HV L H in
theorem ltSC_iff {x y : T} (hx : isOT x = true) (hy : isOT y = true) (hxM : sizeOf x ≤ M)
    (hyM : sizeOf y ≤ M) (hS : sizeOf x + sizeOf y ≤ S) (sx : isSC x = true) (sy : isSC y = true) :
    ltSC x y = true ↔ ev x < ev y := by
  by_cases hxy : x = y
  · subst hxy; simp [ltSC_self]
  have c5 : ∀ {p d z b q e w a}, x = .psi p d z b → y = .psi q e w a →
      (case5 x y = true ↔ ev x < ev y) := by
    intro p d z b q e w a h1 h2; subst h1; subst h2
    exact case5_iff HV L H hx hy hxM hyM hS
  rw [ltSC.eq_def]
  simp only [hxy, if_false]
  by_cases yI : y = .I
  · subst yI
    simp only [if_true, true_iff]
    rcases sc_shape hx sx with rfl | rfl | ⟨t, rfl, -, ht⟩ | ⟨b, rfl, -⟩ | ⟨b, rfl, -⟩ | ⟨s, d, z, b, rfl, -, hss⟩
    · exact Om_lt_II
    · exact absurd rfl hxy
    · exact dg_lt_II (ev_stOrZero t ht).2
    · exact (psiOm_spec _).1.trans Om_lt_II
    · exact (psiI_spec _).1
    · exact (psiS_pos HV hx hxM hss).2.2.trans (dg_lt_II (ev_stOrZero s hss).2)
  simp only [yI, if_false]
  have yII : ev y < II := by
    rcases sc_shape hy sy with rfl | rfl | ⟨t, rfl, -, ht⟩ | ⟨b, rfl, -⟩ | ⟨b, rfl, -⟩ | ⟨s, d, z, b, rfl, -, hss⟩
    · exact Om_lt_II
    · exact absurd rfl yI
    · exact dg_lt_II (ev_stOrZero t ht).2
    · exact (psiOm_spec _).1.trans Om_lt_II
    · exact (psiI_spec _).1
    · exact (psiS_pos HV hy hyM hss).2.2.trans (dg_lt_II (ev_stOrZero s hss).2)
  by_cases xI : x = .I
  · subst xI
    simp only [if_true]
    exact ⟨fun h => by simp at h, fun h => absurd h (show ev y < ev T.I from yII).not_gt⟩
  simp only [xI, if_false]
  have big : ∀ {z : T}, isOT z = true → sizeOf z ≤ M → ((∃ t, z = .dag t) ∨ (∃ b, z = .psi .I .zero .zero b) ∨
      (∃ s d w b, z = .psi (.dag s) d w b ∧ stOrZero s = true)) → Om < ev z := by
    intro z hz hzM h
    rcases h with ⟨t, rfl⟩ | ⟨b, rfl⟩ | ⟨s, d, w, b, rfl, hss⟩
    · exact Om_lt_dg _
    · exact Om_lt_psiI _
    · exact Om_lt_psiS' (psiS_pos HV hz hzM hss).1
  rcases sc_shape hx sx with rfl | rfl | ⟨t, rfl, tO, ht⟩ | ⟨b, rfl, -⟩ | ⟨b, rfl, -⟩ | ⟨s, d, z, b, rfl, sO, hss⟩
  · -- x = Ω
    rcases sc_shape hy sy with rfl | rfl | ⟨t', rfl, -, ht'⟩ | ⟨a, rfl, -⟩ | ⟨a, rfl, -⟩ | ⟨s', e, w, a, rfl, -, hss'⟩
    · exact absurd rfl hxy
    · exact absurd rfl yI
    · simp only [true_iff]; exact big hy hyM (Or.inl ⟨_, rfl⟩)
    · exact ⟨fun h => by simp at h, fun h => absurd h (psiOm_spec _).1.not_gt⟩
    · simp only [true_iff]; exact big hy hyM (Or.inr (Or.inl ⟨_, rfl⟩))
    · simp only [true_iff]; exact big hy hyM (Or.inr (Or.inr ⟨_, _, _, _, rfl, hss'⟩))
  · exact absurd rfl xI
  · -- x = t†
    obtain ⟨tc, tI⟩ := ev_stOrZero t ht
    rcases sc_shape hy sy with rfl | rfl | ⟨t', rfl, tO', ht'⟩ | ⟨a, rfl, -⟩ | ⟨a, rfl, -⟩ | ⟨s', e, w, a, rfl, sO', hss'⟩
    · exact ⟨fun h => by simp at h, fun h => absurd h (Om_lt_dg _).not_gt⟩
    · exact absurd rfl yI
    · obtain ⟨tc', tI'⟩ := ev_stOrZero t' ht'
      have q := le_iff' H hx tO' hxM (by sz) (by sz)
      simp only [case2.eq_def, case3.eq_def, case4.eq_def, case5.eq_def, case7.eq_def, ht, ht',
        Bool.or_false, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      exact q.trans (dg_lt_iff tc tc')
    · exact ⟨fun h => by simp at h, fun h => absurd (h.trans (psiOm_spec _).1) (Om_lt_dg _).not_gt⟩
    · simp only [case2.eq_def, case3.eq_def, case4.eq_def, case5.eq_def, case7.eq_def, ht,
        Bool.or_false, Bool.false_or, Bool.true_and]
      exact (H t _ (by sz) hyM (by sz) tO hy).1.trans dg_lt_psiI
    · obtain ⟨sc', sI'⟩ := ev_stOrZero s' hss'
      obtain ⟨-, l, u⟩ := psiS_pos HV hy hyM hss'
      have q := le_iff' H hx sO' hxM (by sz) (by sz)
      simp only [case2.eq_def, case3.eq_def, case4.eq_def, case5.eq_def, case7.eq_def, ht, hss',
        Bool.or_false, Bool.false_or, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      refine q.trans ⟨fun h => h.trans_lt l, fun h => ?_⟩
      exact (dg_lt_iff tc sc').2 (h.trans u)
  · -- x = ψ_Ω
    rcases sc_shape hy sy with rfl | rfl | ⟨t', rfl, -, ht'⟩ | ⟨a, rfl, -⟩ | ⟨a, rfl, -⟩ | ⟨s', e, w, a, rfl, -, hss'⟩
    · simp only [true_iff]; exact (psiOm_spec _).1
    · exact absurd rfl yI
    · simp only [true_iff]; exact (psiOm_spec _).1.trans (big hy hyM (Or.inl ⟨_, rfl⟩))
    · exact c5 rfl rfl
    · simp only [true_iff]; exact (psiOm_spec _).1.trans (big hy hyM (Or.inr (Or.inl ⟨_, rfl⟩)))
    · simp only [true_iff]; exact (psiOm_spec _).1.trans (big hy hyM (Or.inr (Or.inr ⟨_, _, _, _, rfl, hss'⟩)))
  · -- x = ψ_𝕀
    rcases sc_shape hy sy with rfl | rfl | ⟨t', rfl, tO', ht'⟩ | ⟨a, rfl, -⟩ | ⟨a, rfl, -⟩ | ⟨s', e, w, a, rfl, -, hss'⟩
    · exact ⟨fun h => by simp at h, fun h => absurd h (Om_lt_psiI _).not_gt⟩
    · exact absurd rfl yI
    · have q := le_iff' H hx tO' hxM (by sz) (by sz)
      simp only [case2.eq_def, case3.eq_def, case4.eq_def, case5.eq_def, case7.eq_def, ht',
        Bool.or_false, Bool.false_or, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      exact q.trans psiI_lt_dg
    · exact ⟨fun h => by simp at h, fun h => absurd (h.trans (psiOm_spec _).1) (Om_lt_psiI _).not_gt⟩
    · have q := c5 rfl rfl
      simp only [case2.eq_def, case3.eq_def, case4.eq_def, case7.eq_def, isSSt,
        Bool.or_false, Bool.false_or, Bool.false_and]
      exact q
    · have q := c5 rfl rfl
      simp only [case2.eq_def, case3.eq_def, case4.eq_def, case7.eq_def, isSSt,
        Bool.or_false, Bool.false_or, Bool.false_and]
      exact q
  · -- x = ψ_S
    obtain ⟨sc, sI⟩ := ev_stOrZero s hss
    obtain ⟨hN, l0, u0⟩ := psiS_pos HV hx hxM hss
    rcases sc_shape hy sy with rfl | rfl | ⟨t', rfl, tO', ht'⟩ | ⟨a, rfl, -⟩ | ⟨a, rfl, -⟩ | ⟨s', e, w, a, rfl, -, hss'⟩
    · exact ⟨fun h => by simp at h, fun h => absurd h (Om_lt_psiS' hN).not_gt⟩
    · exact absurd rfl yI
    · obtain ⟨tc', tI'⟩ := ev_stOrZero t' ht'
      simp only [case2.eq_def, case3.eq_def, case4.eq_def, case5.eq_def, case7.eq_def, hss, ht',
        Bool.or_false, Bool.false_or, Bool.true_and]
      refine (H s _ (by sz) hyM (by sz) sO hy).1.trans ⟨fun h => u0.trans_le (dg_le_of_lt h), fun h => l0.trans h⟩
    · exact ⟨fun h => by simp at h, fun h => absurd (h.trans (psiOm_spec _).1) (Om_lt_psiS' hN).not_gt⟩
    · have q := c5 rfl rfl
      simp only [case2.eq_def, case3.eq_def, case4.eq_def, case7.eq_def, isSSt,
        Bool.or_false, Bool.false_or, Bool.false_and, Bool.and_false]
      exact q
    · have q := c5 rfl rfl
      have r := case7_sound HV H hx hy hss hss' hxM hyM hS
      simp only [case2.eq_def, case3.eq_def, case4.eq_def, Bool.false_or, Bool.or_eq_true]
      exact ⟨fun h => h.elim q.1 r, fun h => Or.inl (q.2 h)⟩

include HV L H in
theorem sc_inj {x y : T} (hx : isOT x = true) (hy : isOT y = true) (hxM : sizeOf x ≤ M)
    (hyM : sizeOf y ≤ M) (hS : sizeOf x + sizeOf y ≤ S) (sx : isSC x = true) (sy : isSC y = true)
    (e : ev x = ev y) : x = y := by
  have ir : ∀ {z : O}, ¬ z < z := fun h => _root_.lt_irrefl _ h
  have inj : ∀ {u v : T}, sizeOf u < sizeOf x → sizeOf v < sizeOf y → isOT u = true → isOT v = true →
      ev u = ev v → u = v := fun h1 h2 hu hv e => (H _ _ (by omega) (by omega) (by omega) hu hv).2 e
  rcases sc_shape hx sx with rfl | rfl | ⟨t, rfl, tO, ht⟩ | ⟨b, rfl, bO⟩ | ⟨b, rfl, bO⟩ | ⟨s, d, z, b, rfl, sO, hss⟩ <;>
  rcases sc_shape hy sy with rfl | rfl | ⟨t', rfl, tO', ht'⟩ | ⟨a, rfl, aO⟩ | ⟨a, rfl, aO⟩ | ⟨s', e', w, a, rfl, sO', hss'⟩
  -- Ω
  · rfl
  · exact absurd e Om_lt_II.ne
  · exact absurd (Om_lt_dg (ev t')) (by rw [show dg (ev t') = Om from e.symm]; exact ir)
  · exact absurd (psiOm_spec (ev a)).1 (by rw [show psiOm (ev a) = Om from e.symm]; exact ir)
  · exact absurd (Om_lt_psiI (ev a)) (by rw [show psiI (ev a) = Om from e.symm]; exact ir)
  · exact absurd e (Om_lt_psiS' (psiS_pos HV hy hyM hss').1).ne
  -- 𝕀
  · exact absurd e Om_lt_II.ne'
  · rfl
  · exact absurd (dg_lt_II (ev_stOrZero t' ht').2) (by rw [show dg (ev t') = II from e.symm]; exact ir)
  · exact absurd ((psiOm_spec (ev a)).1.trans Om_lt_II) (by rw [show psiOm (ev a) = II from e.symm]; exact ir)
  · exact absurd (psiI_spec (ev a)).1 (by rw [show psiI (ev a) = II from e.symm]; exact ir)
  · exact absurd ((psiS_pos HV hy hyM hss').2.2.trans (dg_lt_II (ev_stOrZero s' hss').2))
      (by rw [show ev (T.psi (.dag s') e' w a) = II from e.symm]; exact ir)
  -- †
  · exact absurd (Om_lt_dg (ev t)) (by rw [show dg (ev t) = Om from e]; exact ir)
  · exact absurd (dg_lt_II (ev_stOrZero t ht).2) (by rw [show dg (ev t) = II from e]; exact ir)
  · have := inj (by sz) (by sz) tO tO' (dg_inj (ev_stOrZero t ht).1 (ev_stOrZero t' ht').1 e)
    rw [this]
  · exact absurd ((psiOm_spec (ev a)).1.trans (Om_lt_dg (ev t))) (by rw [show dg (ev t) = psiOm (ev a) from e]; exact ir)
  · exact absurd e.symm (psiI_ne_dg _ _)
  · exact absurd e.symm (psiS_ne_dg (psiS_pos HV hy hyM hss').1 (ev_stOrZero t ht).1 (ev_stOrZero t ht).2)
  -- ψ_Ω
  · exact absurd (psiOm_spec (ev b)).1 (by rw [show psiOm (ev b) = Om from e]; exact ir)
  · exact absurd ((psiOm_spec (ev b)).1.trans Om_lt_II) (by rw [show psiOm (ev b) = II from e]; exact ir)
  · exact absurd ((psiOm_spec (ev b)).1.trans (Om_lt_dg (ev t'))) (by rw [show psiOm (ev b) = dg (ev t') from e]; exact ir)
  · have h1 := HV _ hxM hx; have h2 := HV _ hyM hy; simp only [SVt] at h1 h2
    have := inj (by sz) (by sz) bO aO (psiOm_inj (Hull_mono le_rfl zero_le h1) (Hull_mono le_rfl zero_le h2) e)
    rw [this]
  · exact absurd ((psiOm_spec (ev b)).1.trans (Om_lt_psiI (ev a))) (by rw [show psiOm (ev b) = psiI (ev a) from e]; exact ir)
  · exact absurd ((psiOm_spec (ev b)).1.trans (Om_lt_psiS' (psiS_pos HV hy hyM hss').1))
      (by rw [show psiOm (ev b) = psiS _ _ _ _ from e]; exact ir)
  -- ψ_𝕀
  · exact absurd (Om_lt_psiI (ev b)) (by rw [show psiI (ev b) = Om from e]; exact ir)
  · exact absurd (psiI_spec (ev b)).1 (by rw [show psiI (ev b) = II from e]; exact ir)
  · exact absurd e (psiI_ne_dg _ _)
  · exact absurd ((psiOm_spec (ev a)).1.trans (Om_lt_psiI (ev b))) (by rw [show psiI (ev b) = psiOm (ev a) from e]; exact ir)
  · have h1 := HV _ hxM hx; have h2 := HV _ hyM hy; simp only [SVt] at h1 h2
    have := inj (by sz) (by sz) bO aO (psiI_inj h1 h2 e)
    rw [this]
  · exact absurd e (psiI_ne_psiS (ev_stOrZero s' hss').1 (ev_stOrZero s' hss').2 (psiS_pos HV hy hyM hss').1)
  -- ψ_S
  · exact absurd e (Om_lt_psiS' (psiS_pos HV hx hxM hss).1).ne'
  · exact absurd ((psiS_pos HV hx hxM hss).2.2.trans (dg_lt_II (ev_stOrZero s hss).2))
      (by rw [show ev (T.psi (.dag s) d z b) = II from e]; exact ir)
  · exact absurd e (psiS_ne_dg (psiS_pos HV hx hxM hss).1 (ev_stOrZero t' ht').1 (ev_stOrZero t' ht').2)
  · exact absurd e ((psiOm_spec (ev a)).1.trans (Om_lt_psiS' (psiS_pos HV hx hxM hss).1)).ne'
  · exact absurd e.symm (psiI_ne_psiS (ev_stOrZero s hss).1 (ev_stOrZero s hss).2 (psiS_pos HV hx hxM hss).1)
  · have n1 := (psiS_pos HV hx hxM hss).1; have n2 := (psiS_pos HV hy hyM hss').1
    obtain ⟨c1, c2⟩ := ev_stOrZero s hss; obtain ⟨c3, c4⟩ := ev_stOrZero s' hss'
    have es := psiS_sub_eq c1 c3 c2 c4 n1 n2 e
    have e2 : psiS (dg (ev s)) (ev b) (ev d) (ev z) = psiS (dg (ev s)) (ev a) (ev e') (ev w) := by
      have : ev (T.psi (.dag s') e' w a) = psiS (dg (ev s)) (ev a) (ev e') (ev w) := by rw [es]; rfl
      exact e.trans this
    rw [← es] at n2
    obtain ⟨i1, i2, i3⟩ := psiS_inj c2 n1 n2 e2
    obtain ⟨bO, dO, zO, -⟩ := isOT_psi hx
    obtain ⟨aO, eO, wO, -⟩ := isOT_psi hy
    rw [inj (by sz) (by sz) sO sO' es, inj (by sz) (by sz) bO aO i1, inj (by sz) (by sz) dO eO i2,
      inj (by sz) (by sz) zO wO i3]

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
  · obtain ⟨hb, hg⟩ := isOT_phi hx; obtain ⟨hb', hg'⟩ := isOT_phi hy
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
        have hnf : phiNF b' g' = true := by
          unfold isOT at hy; simp only [Bool.and_eq_true] at hy; exact hy.1.2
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
  · obtain ⟨hb, hg⟩ := isOT_phi hx
    obtain ⟨p1, p2⟩ := phi_comp HV HL' HT _ b g rfl hx hxM
    have b1 := (H b y (by sz) hyM (by sz) hb hy).1
    have g1 := (H g y (by sz) hyM (by sz) hg hy).1
    have cl := @sc_veblen_closed M HV y hy hyM sy
    refine ⟨?_, fun e => absurd (cl (e ▸ p1) (e ▸ p2)) (by
      rw [show veblen (ev b) (ev g) = ev y from e]; exact _root_.lt_irrefl _)⟩
    have : ltAP (.phi b g) y = (lt b y && lt g y) := by
      rw [ltAP.eq_def]; cases y <;> simp_all [isSC]
    rw [lt_eq_ltAP ax ay, this]; simp only [Bool.and_eq_true, b1, g1]
    exact ⟨fun h => cl h.1 h.2, fun h => ⟨p1.trans h, p2.trans h⟩⟩
  · obtain ⟨hb, hg⟩ := isOT_phi hy
    obtain ⟨p1, p2⟩ := phi_comp HV HL' HT _ b' g' rfl hy hyM
    have b1 := le_iff' H hx hb hxM (by sz) (by sz)
    have g1 := le_iff' H hx hg hxM (by sz) (by sz)
    have cl := @sc_veblen_closed M HV x hx hxM sx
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

theorem opow_II : (ω : O) ^ II = II := by
  refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
  by_contra hc; push Not at hc
  obtain ⟨j, hj, h⟩ := (lt_opow_of_isSuccLimit omega0_pos.ne' II_lim).1 hc
  have := veblen_lt_ord II_inacc.aleph0_lt (u := 0) (v := j) zero_lt_II hj
  rw [veblen_zero_apply] at this
  exact absurd h this.not_gt
theorem ev_Isq : ev Isq = Q2 := by
  show veblen 0 (II + II) = II * II
  rw [veblen_zero_apply, opow_add, opow_II]
theorem isOT_Isq : isOT Isq = true := by
  simp [Isq, epsI, one, isOT, phiNF, isAP, isSC, head, le, lt.eq_def, ltAP.eq_def, ltSC.eq_def]

theorem svt_step {M : Nat} (HV : VB M) (L : HL (M + 1)) : VB (M + 1) := by
  intro z hzM hz
  by_cases hz' : sizeOf z ≤ M
  · exact HV z hz' hz
  have H : HB M (2 * M + 3) := fun u v hu hv _ hu' hv' => L u v (by omega) (by omega) hu' hv'
  have HS := SB_of_HB H
  cases z with
  | psi p d y c =>
    obtain ⟨hc, hd, hy, hp⟩ := isOT_psi hz
    have hcM : sizeOf c ≤ M := by sz
    rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨s, rfl, hs, hss, f1, f2⟩
    · have hv : Klt T.zero c c = true := by
        unfold isOT at hz; simp only [Bool.and_eq_true] at hz; exact hz.2
      have h1 : sizeOf c ≥ 1 := sizeOf_pos c
      exact klt_hull HV HS c T.zero c hcM (by sz) hcM (by sz) (by sz) hc isOT_zero hc hv
    · have hv : KI c c = true := by
        unfold isOT at hz; simp only [Bool.and_eq_true] at hz; exact hz.2
      exact (ki_hull HV HS hc hcM c hcM (by sz) hc).1 hv
    · have hv := hz
      unfold isOT at hv; simp only [Bool.and_eq_true] at hv
      obtain ⟨⟨⟨⟨⟨-, hK1⟩, hK2⟩, hK3⟩, hK4⟩, -⟩ := hv
      have hsM : sizeOf (T.dag s) ≤ M := by sz
      have hdM : sizeOf d ≤ M := by sz
      have hyM : sizeOf y ≤ M := by sz
      refine ⟨klt_hull HV HS _ _ _ hsM hsM hcM (by sz) (by sz) hs hs hc hK1,
        klt_hull HV HS _ _ _ hcM hsM hcM (by sz) (by sz) hc hs hc hK2,
        klt_hull HV HS _ _ _ hdM hsM hcM (by sz) (by sz) hd hs hc hK3,
        klt_hull HV HS _ _ _ hyM hsM hcM (by sz) (by sz) hy hs hc hK4, ?_⟩
      by_cases h0 : y = .zero
      · rw [h0, f1 h0]; exact ⟨II_pos, Q2_pos, fun _ => rfl⟩
      · obtain ⟨l1, l2⟩ := f2 h0
        have s1 := sizeOf_pos s; have s2 := sizeOf_pos d; have s3 := sizeOf_pos y; have s4 := sizeOf_pos c
        have szI : sizeOf Isq = 5 := by simp [Isq]
        have M5 : 5 ≤ M := by sz
        refine ⟨(L d .I (by omega) (by sz) hd isOT_I).1.1 l1, ?_, fun e => absurd e (ev_pos HV hy hyM h0).ne'⟩
        rw [← ev_Isq]
        exact (L y Isq (by omega) (by omega) hy isOT_Isq).1.1 l2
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

/-- **Lemma 3.37 for F₀⁺**: N = 1, terms ψ^f_S(a) of Def. 3.31.5 with f = ∅ or a one-point
    function, no nested collapses (3.31.6), no Mostowski collapse; 3.31.3–4 with the
    non-circular K-test of Finding 4; condition (11) not required.  The order is a decidable
    strict linear order on valid terms and ⟦·⟧ is an order embedding into the ordinals. -/
theorem lemma337_F0plus :
    (∀ x, lt x x = false) ∧
    (∀ x y, isOT x = true → isOT y = true → lt x y = true → lt y x = false) ∧
    (∀ x y z, isOT x = true → isOT y = true → isOT z = true →
        lt x y = true → lt y z = true → lt x z = true) ∧
    (∀ x y, isOT x = true → isOT y = true → lt x y = true ∨ x = y ∨ lt y x = true) ∧
    (∀ x y, isOT x = true → isOT y = true → (lt x y = true ↔ ev x < ev y)) := by
  refine ⟨lt_irrefl, fun x y hx hy h => ?_, fun x y z hx hy hz h1 h2 => ?_, fun x y hx hy => ?_,
    fun x y hx hy => (good hx hy).1⟩
  · cases h' : lt y x
    · rfl
    · exact absurd ((good hx hy).1.1 h) ((good hy hx).1.1 h').not_gt
  · exact (good hx hz).1.2 (((good hx hy).1.1 h1).trans ((good hy hz).1.1 h2))
  · rcases lt_trichotomy (ev x) (ev y) with h | h | h
    · exact Or.inl ((good hx hy).1.2 h)
    · exact Or.inr (Or.inl ((good hx hy).2 h))
    · exact Or.inr (Or.inr ((good hy hx).1.2 h))

/-- The order on valid terms is well-founded (through the ordinal values, i.e. using Lean's
    strong metatheory; this is not Arai's well-foundedness proof). -/
theorem F0plus_wf : WellFounded (fun x y : {t : T // isOT t = true} => lt x.1 y.1 = true) :=
  Subrelation.wf (fun {a b} h => (good a.2 b.2).1.1 h) (InvImage.wf (fun x : {t : T // isOT t = true} => ev x.1) Ordinal.lt_wf)

#print axioms lemma337_F0plus
#print axioms F0plus_wf
end Z2Consistency.F1.Sem
