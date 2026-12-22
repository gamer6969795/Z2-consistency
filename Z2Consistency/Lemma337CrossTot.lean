/-
  Lemma337CrossTot.lean
  =====================
  Lemma 3.37 (F₀): TOTALITY of the cross pairs (ψ-terms with different
  non-Ω subscripts), from the induction hypothesis alone.

  * `tot_cross_SI`: ψ_S(b) vs ψ_𝕀(c).  Split on the stable pair (S, ψ_𝕀(c));
    if ψ_𝕀(c) < S, split on (b, c) and let the K-set dichotomy pick 5(b)
    or 5(c); for b = c use 5(d), whose K-condition `Kge_S_of` comes from
    validity condition (12) and the same-subscript comparison
    ψ_𝕀(c) < ψ_𝕀(c') (which must go through 5(c)).
  * `tot_cross_SS`: ψ_S(b) vs ψ_{S'}(a): the stable comparison S < S' gives
    S ≤ T' by case 2, so S < ψ_{S'}(a) by case 4, so 5(a) applies.
  * `tri_F0'`: trichotomy for all of F₀ assuming ONLY asymmetry on the
    cross pairs.
  No `sorry`.
-/
import Z2Consistency.Lemma337Trans
namespace Z2Consistency.Core
open T

theorem dagBase_dagN (u : T) (hu : isBase u = true) : ∀ k, dagBase (dagN k u) = u := by
  intro k; induction k with
  | zero => cases u <;> simp_all [isBase, dagN, dagBase]
  | succ k ih => simp [dagN, dagBase]; exact ih

/-- Validity condition (12) of Def. 3.31.5. -/
theorem cond12 {t b c' : T} (h : isOT (psi (dag t) b) = true) (hb : dagBase (dag t) = psi I c') :
    lt c' b = true := by
  unfold isOT at h; simp only [Bool.and_eq_true] at h
  have := h.2; rw [hb] at this; exact this

theorem lt_psiS_I (t b : T) : lt (psi (dag t) b) I = true := (tri_I _ rfl (by simp)).1

theorem Kge_I (δ c : T) : Kge δ I c = false := by unfold Kge; rfl

/-- The K-set fact needed for case 5(d): if ψ_𝕀(c) < S = u^{†(k+1)} with
    u = ψ_𝕀(c') and c' < c, then c ≤ K_{ψ_𝕀(c)}(S). -/
theorem Kge_S_of (c c' : T) (k : Nat)
    (hlt : lt (psi I c) (dagN (k+1) (psi I c')) = true) (hc : lt c' c = true)
    (tcc : Tri c c') (tpp : Tri (psi I c) (psi I c')) :
    Kge (psi I c) (dagN (k+1) (psi I c')) c = true := by
  have e := lt_dagN (psi I c) (psi I c') rfl rfl (k+1) 0
  simp only [show dagN 0 (psi I c) = psi I c from rfl] at e
  rw [e] at hlt
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hlt
  have hne : c ≠ c' := by intro e; subst e; simp [lt_irrefl] at hc
  have hpp : lt (psi I c) (psi I c') = true := by
    rcases hlt with h | ⟨e, _⟩
    · exact h
    · simp at e; exact absurd e hne
  -- from the same-subscript comparison, via 5(c): c ≤ K_{ψ_𝕀(c)}(c')
  have hK : Kge (psi I c) c' c = true := by
    rw [lt_eq_case5 I c c' (Or.inr (Or.inl rfl)) hne] at hpp
    have hn := pi_not_le_psi I (Or.inr (Or.inl rfl)) c'
    have hnot : lt c c' = false := by
      cases h : lt c c'
      · rfl
      · exact absurd ⟨h, hc⟩ tcc.2
    unfold case5 at hpp
    simp [hn.1, hn.2, hnot, hne, Kge_I, lt_irrefl] at hpp
    exact hpp.2
  -- ψ_𝕀(c') is not below ψ_𝕀(c)
  have hn2 : lt (psi I c') (psi I c) = false := by
    cases h : lt (psi I c') (psi I c)
    · rfl
    · exact absurd ⟨hpp, h⟩ tpp.2
  have hbase : Kge (psi I c) (psi I c') c = true := by
    unfold Kge; simp [hn2, hK]
  -- climb the daggers
  have climb : ∀ j, Kge (psi I c) (dagN j (psi I c')) c = true := by
    intro j; induction j with
    | zero => simpa [dagN] using hbase
    | succ j ih =>
      have hl : lt (dagN (j+1) (psi I c')) (dagN 0 (psi I c)) = false := by
        rw [lt_dagN (psi I c') (psi I c) rfl rfl 0 (j+1)]; simp [hn2]
      simp only [dagN] at hl ⊢
      unfold Kge
      have hz : dagN j (psi I c') ≠ zero := by cases j <;> simp [dagN]
      simp [hl, hz, ih]
  exact climb (k+1)

#print axioms Kge_S_of

/-- **Cross pair ψ_S(b) vs ψ_𝕀(c): totality**, from the induction hypothesis
    alone (no transitivity needed). -/
theorem tot_cross_SI (t b c : T) (hx : isOT (psi (dag t) b) = true) (hy : isOT (psi I c) = true)
    (IH : ∀ u v, isOT u = true → isOT v = true →
      (sizeOf u + sizeOf v < sizeOf (psi (dag t) b) + sizeOf (psi I c) ∧ (sizeOf u ≤ sizeOf (psi (dag t) b) ∨ sizeOf u ≤ sizeOf (psi I c)) ∧
        (sizeOf v ≤ sizeOf (psi (dag t) b) ∨ sizeOf v ≤ sizeOf (psi I c))) → Tri u v) :
    Tot (psi (dag t) b) (psi I c) := by
  obtain ⟨hb, hp⟩ := isOT_psi hx
  have htv : isOT (dag t) = true := by
    rcases hp with h | h | ⟨s, h, hv, _⟩
    · simp at h
    · simp at h
    · simp at h; subst h; exact hv
  have hc := (isOT_psi hy).1
  have TS := IH (dag t) (psi I c) htv hy (by simp; omega)
  rcases TS.1 with hS | hS | hS
  · left; rw [lt_psiS_psiI]; unfold case5; simp [hS]
  · simp at hS
  · have Tbc := IH b c hb hc (by simp; omega)
    rcases Tbc.1 with hbc | rfl | hcb
    · -- b < c
      have d1 := K_dich (psi I c) c (dag t) (fun y hy' =>
        (IH y c (isOT_sub hy' htv) hc (by have := size_sub hy'; simp at this ⊢; omega)).1)
      have d2 := K_dich (psi I c) c b (fun y hy' =>
        (IH y c (isOT_sub hy' hb) hc (by have := size_sub hy'; simp; omega)).1)
      by_cases both : Klt (psi I c) (dag t) c = true ∧ Klt (psi I c) b c = true
      · left; rw [lt_psiS_psiI]; unfold case5
        simp [hbc, lt_psiS_I, both.1, both.2]
      · right; right; rw [lt_psiI_psiS]; unfold case5
        have hk : Kge (psi I c) (dag t) c = true ∨ Kge (psi I c) b c = true := by
          rcases d1 with d1 | d1 <;> rcases d2 with d2 | d2 <;> simp_all
        rcases hk with hk | hk <;> simp [hbc, hk]
    · -- b = c: case 5(d)
      right; right
      obtain ⟨k, u, hu, hdec⟩ := stOrZero_decomp (dag t) (stOrZero_dag_of_isOT htv)
      cases k with
      | zero => simp [dagN] at hdec; subst hdec; simp [isBase] at hu
      | succ k =>
        cases u with
        | zero =>
          rw [hdec] at hS
          have e := lt_dagN (psi I b) zero rfl rfl (k+1) 0
          simp only [show dagN 0 (psi I b) = psi I b from rfl] at e
          rw [e] at hS; simp [not_lt_zero] at hS
        | psi p c' =>
          have hp' : p = I := by cases p <;> simp_all [isBase]
          subst hp'
          have hbase : dagBase (dag t) = psi I c' := by
            rw [hdec]; exact dagBase_dagN _ hu _
          have h12 := cond12 hx hbase
          have hsub : SubT (psi I c') (dag t) := by rw [hdec]; exact subT_dagN _ _
          have hv' : isOT (psi I c') = true := isOT_sub hsub htv
          have hs1 := size_sub hsub
          have tcc := IH b c' hb (isOT_psi hv').1 (by simp at hs1 ⊢; omega)
          have tpp := IH (psi I b) (psi I c') hy hv' (by simp at hs1 ⊢; omega)
          have hS' := hS; rw [hdec] at hS'
          have hK := Kge_S_of b c' k hS' h12 tcc tpp
          rw [← hdec] at hK
          rw [lt_psiI_psiS]; unfold case5
          simp [hK, (tri_I (dag t) rfl (by simp)).1]
        | _ => simp [isBase] at hu
    · -- c < b
      have d := K_dich (psi (dag t) b) b c (fun y hy' =>
        (IH y b (isOT_sub hy' hc) hb (by have := size_sub hy'; simp; omega)).1)
      rcases d with d | d
      · right; right; rw [lt_psiI_psiS]; unfold case5
        simp [hcb, hS, Klt_I, d]
      · left; rw [lt_psiS_psiI]; unfold case5
        simp [hcb, d, Kge_I]

#print axioms tot_cross_SI

theorem lt_of_case5_SS (t b s a : T) (hne : psi (dag t) b ≠ psi (dag s) a)
    (h : case5 (psi (dag t) b) (psi (dag s) a) = true) :
    lt (psi (dag t) b) (psi (dag s) a) = true := by
  rw [lt.eq_def]; simp only []; rw [ltAP.eq_def]; simp only []; rw [ltSC.eq_def]
  simp [hne, h]

/-- **Cross pair ψ_S(b) vs ψ_{S'}(a), S ≠ S': totality.**  The stable
    comparison S < S' gives S ≤ T' (S' = T'^†) by case 2, hence S < ψ_{S'}(a)
    by case 4, hence ψ_S(b) < ψ_{S'}(a) by 5(a). -/
theorem tot_cross_SS (t b s a : T) (hts : t ≠ s)
    (hx : isOT (psi (dag t) b) = true) (hy : isOT (psi (dag s) a) = true)
    (IH : ∀ u v, isOT u = true → isOT v = true →
      (sizeOf u + sizeOf v < sizeOf (psi (dag t) b) + sizeOf (psi (dag s) a) ∧ (sizeOf u ≤ sizeOf (psi (dag t) b) ∨ sizeOf u ≤ sizeOf (psi (dag s) a)) ∧
        (sizeOf v ≤ sizeOf (psi (dag t) b) ∨ sizeOf v ≤ sizeOf (psi (dag s) a))) → Tri u v) :
    Tot (psi (dag t) b) (psi (dag s) a) := by
  have dv : ∀ {p c}, isOT (psi (dag p) c) = true → isOT (dag p) = true := by
    intro p c h
    rcases (isOT_psi h).2 with h' | h' | ⟨q, h', hv, _⟩
    · simp at h'
    · simp at h'
    · simp at h'; subst h'; exact hv
  have TS := IH (dag t) (dag s) (dv hx) (dv hy) (by simp; omega)
  have hne : psi (dag t) b ≠ psi (dag s) a := by simp [hts]
  rcases TS.1 with h | h | h
  · left
    apply lt_of_case5_SS t b s a hne
    have e1 := lt_dag_dag t s hts
    have e2 := lt_dag_psiS t s a
    rw [e1] at h
    unfold case5; simp only [Bool.or_eq_true]; left; left; left
    simp only [decide_eq_true_eq] ; right; rw [e2]; exact h
  · simp at h; exact absurd h hts
  · right; right
    apply lt_of_case5_SS s a t b (Ne.symm hne)
    have e1 := lt_dag_dag s t (Ne.symm hts)
    have e2 := lt_dag_psiS s t b
    rw [e1] at h
    unfold case5; simp only [Bool.or_eq_true]; left; left; left
    simp only [decide_eq_true_eq]; right; rw [e2]; exact h

#print axioms tot_cross_SS

theorem Tot_symm {x y : T} (h : Tot x y) : Tot y x := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inl h

/-- **Totality for every cross pair**, from the induction hypothesis. -/
theorem tot_cross (x y : T) (hx : isOT x = true) (hy : isOT y = true) (hc : IsCross x y)
    (IH : ∀ u v, isOT u = true → isOT v = true → (sizeOf u + sizeOf v < sizeOf x + sizeOf y ∧ (sizeOf u ≤ sizeOf x ∨ sizeOf u ≤ sizeOf y) ∧
        (sizeOf v ≤ sizeOf x ∨ sizeOf v ≤ sizeOf y)) → Tri u v) :
    Tot x y := by
  obtain ⟨π, b, κ, a, rfl, rfl, hne, hπ, hκ⟩ := hc
  rcases (isOT_psi hx).2 with h1 | h1 | ⟨t, rfl, _, _⟩
  · exact absurd h1 hπ
  · subst h1
    rcases (isOT_psi hy).2 with h2 | h2 | ⟨s, rfl, _, _⟩
    · exact absurd h2 hκ
    · exact absurd h2.symm hne
    · exact Tot_symm (tot_cross_SI s a b hy hx (fun u v hu hv h => IH u v hu hv (by omega)))
  · rcases (isOT_psi hy).2 with h2 | h2 | ⟨s, rfl, _, _⟩
    · exact absurd h2 hκ
    · subst h2; exact tot_cross_SI t b a hx hy IH
    · have hts : t ≠ s := by intro e; subst e; exact hne rfl
      exact tot_cross_SS t b s a hts hx hy IH

/-- **Lemma 3.37, trichotomy, for F₀** — now assuming only ASYMMETRY on the
    cross pairs (ψ-terms with different non-Ω subscripts).  Totality holds
    for all pairs unconditionally (given the induction). -/
theorem tri_F0' (HcrossAsym : ∀ x y, isOT x = true → isOT y = true → IsCross x y →
      (∀ u v, isOT u = true → isOT v = true → (sizeOf u + sizeOf v < sizeOf x + sizeOf y ∧ (sizeOf u ≤ sizeOf x ∨ sizeOf u ≤ sizeOf y) ∧
        (sizeOf v ≤ sizeOf x ∨ sizeOf v ≤ sizeOf y)) → Tri u v) →
      ¬ (lt x y = true ∧ lt y x = true)) :
    ∀ x y, isOT x = true → isOT y = true → Tri x y :=
  tri_F0 (fun x y hx hy hc IH => ⟨tot_cross x y hx hy hc IH, HcrossAsym x y hx hy hc IH⟩)

#print axioms tri_F0'

/-- Size-capped version: cross-pair asymmetry for terms of size ≤ M gives
    trichotomy for all valid pairs of size ≤ M. -/
theorem tri_F0_le (M : Nat) (HcrossAsym : ∀ x y, isOT x = true → isOT y = true →
      sizeOf x ≤ M → sizeOf y ≤ M → IsCross x y → ¬ (lt x y = true ∧ lt y x = true)) :
    ∀ x y, isOT x = true → isOT y = true → sizeOf x ≤ M → sizeOf y ≤ M → Tri x y := by
  have main : ∀ n x y, sizeOf x + sizeOf y ≤ n → sizeOf x ≤ M → sizeOf y ≤ M →
      isOT x = true → isOT y = true → Tri x y := by
    intro n
    induction n with
    | zero => intro x y h; have := sizeOf_pos x; omega
    | succ n ih =>
      intro x y hn hxM hyM hx hy
      have IH : ∀ u v, isOT u = true → isOT v = true →
          (sizeOf u + sizeOf v < sizeOf x + sizeOf y ∧ (sizeOf u ≤ sizeOf x ∨ sizeOf u ≤ sizeOf y) ∧
            (sizeOf v ≤ sizeOf x ∨ sizeOf v ≤ sizeOf y)) → Tri u v :=
        fun u v hu hv hs => ih u v (by omega) (by omega) (by omega) hu hv
      exact tri_step x y hx hy IH
        (fun hc => ⟨tot_cross x y hx hy hc IH, HcrossAsym x y hx hy hxM hyM hc⟩)
  exact fun x y hx hy hxM hyM => main _ x y (Nat.le_refl _) hxM hyM hx hy

#print axioms tri_F0_le

end Z2Consistency.Core
