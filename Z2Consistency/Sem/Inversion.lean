/-
  Sem/Inversion.lean
  ==================
  Generation inversion for †:  if x^† ∈ C_a(β) (x ∈ StC, x < 𝕀) then x^† < β or x ∈ C_a(β).
  Cardinals x^† are additively principal, φ-closed, and are never values of ψ.
-/
import Z2Consistency.Sem.KLemma

namespace Z2Consistency.Sem
open Cardinal Ordinal

theorem dg_principal (x : O) {u v : O} (hu : u < dg x) (hv : v < dg x) : u + v < dg x :=
  isPrincipal_add_ord (aleph0_lt_dgC x).le hu hv

theorem eq_of_add_eq_dg {x u v : O} (h : u + v = dg x) : u = dg x ∨ v = dg x := by
  by_contra hne
  push_neg at hne
  have hu : u < dg x := lt_of_le_of_ne (h ▸ le_self_add) hne.1
  have hv : v < dg x := lt_of_le_of_ne (h ▸ le_add_self) hne.2
  exact (dg_principal x hu hv).ne h

theorem eq_of_veblen_eq_dg {x u v : O} (h : veblen u v = dg x) : u = dg x ∨ v = dg x := by
  by_contra hne
  push_neg at hne
  have hu : u < dg x := lt_of_le_of_ne (h ▸ left_le_veblen u v) hne.1
  have hv : v < dg x := lt_of_le_of_ne (h ▸ right_le_veblen u v) hne.2
  exact (veblen_lt_ord (aleph0_lt_dgC x) hu hv).ne h

theorem psiI_ne_dg (b x : O) : psiI b ≠ dg x := by
  intro h
  rcases lt_or_ge x (psiI b) with hx | hx
  · exact ((psiI_spec b).2.1.2 x hx).ne h.symm
  · exact (hx.trans_lt (lt_dg x)).ne' h.symm

theorem gen_dg_inv {a β z : O} (h : Gen a (fun b _ => Hull b) β z) :
    ∀ x, z = dg x → StC x → x < II → z < β ∨ Gen a (fun b _ => Hull b) β x := by
  induction h with
  | base hz => exact fun _ _ _ _ => Or.inl hz
  | zero => intro x hx; exact absurd hx (zero_le.trans_lt (Om_lt_dg x)).ne
  | om => intro x hx; exact absurd hx (Om_lt_dg x).ne
  | ii => intro x hx _ hxI; exact absurd hx (dg_lt_II hxI).ne'
  | add _ _ ih1 ih2 =>
    intro x hx hc hxI
    rcases eq_of_add_eq_dg hx with h | h
    · rcases ih1 x h hc hxI with h' | h'
      · exact Or.inl (by rw [hx, ← h]; exact h')
      · exact Or.inr h'
    · rcases ih2 x h hc hxI with h' | h'
      · exact Or.inl (by rw [hx, ← h]; exact h')
      · exact Or.inr h'
  | phi _ _ ih1 ih2 =>
    intro x hx hc hxI
    rcases eq_of_veblen_eq_dg hx with h | h
    · rcases ih1 x h hc hxI with h' | h'
      · exact Or.inl (by rw [hx, ← h]; exact h')
      · exact Or.inr h'
    · rcases ih2 x h hc hxI with h' | h'
      · exact Or.inl (by rw [hx, ← h]; exact h')
      · exact Or.inr h'
  | dag hg hyI hyc _ =>
    intro x hx hc _
    rw [dg_inj hyc hc hx] at hg
    exact Or.inr hg
  | psiO hb _ _ _ =>
    intro x hx
    exact absurd hx (((psiOm_spec _).1).trans (Om_lt_dg x)).ne
  | psiI hb _ _ =>
    intro x hx
    exact absurd hx (psiI_ne_dg _ x)
  | @psiS π b hb _ hS _ h4 h5 _ _ =>
    intro x hx hc hxI
    exfalso
    obtain ⟨y, -, rfl⟩ := hS
    have hle : psiS (dg y) b ≤ dg y := csInf_le' (Or.inl rfl)
    have h4' : Hull b (dg y) (dg y) := Hull_mono le_rfl hle h4
    have h5' : Hull b (dg y) b := Hull_mono le_rfl hle h5
    obtain ⟨r1, r2, -, -⟩ := psiS_spec b y h4' h5'
    have hx' : psiS (dg y) b = dg x := hx
    have hxk : x < psiS (dg y) b := hx' ▸ lt_dg x
    have := r2 (dg x) (hull_dag (hull_base hxk) hxI hc) (hx' ▸ r1)
    exact this.ne hx'.symm

#print axioms gen_dg_inv

theorem hull_dg_inv {a β x : O} (h : Hull a β (dg x)) (hc : StC x) (hxI : x < II) :
    dg x < β ∨ Hull a β x := by
  rw [Hull_eq] at h ⊢; exact gen_dg_inv h x rfl hc hxI

theorem dg_le_of_lt {x y : O} (h : x < dg y) : dg x ≤ dg y := by
  unfold dg dgC
  rw [Cardinal.ord_le_ord]
  apply Order.succ_le_succ
  apply max_le (le_max_left _ _)
  have := Cardinal.lt_ord.1 (show x < (dgC y).ord from h)
  exact Order.le_of_lt_succ this

/-! ### Prop. 3.20 for F₀:  T < ψ_{T†}(b) -/

open Z2Consistency.Core in
theorem base_lt_psiS (HS : Sound) {s b : T} (hx : isOT (T.psi (T.dag s) b) = true) :
    ev s < ev (T.psi (T.dag s) b) := by
  obtain ⟨hb, hp⟩ := isOT_psi hx
  have hv := hx
  unfold isOT at hv; simp only [Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨hds, -⟩, -⟩, hK1⟩, hK2⟩, -⟩ := hv
  have hss : stOrZero s = true := (isOT_dag hds).2
  obtain ⟨hc, hlt⟩ := ev_stOrZero s hss
  have h3 := klt_hull HS _ _ _ hds hds hb hK1
  have h4 := klt_hull HS _ _ _ hb hds hb hK2
  obtain ⟨r1, r2, r3, -⟩ := psiS_spec (ev b) (ev s) h3 h4
  show ev s < psiS (dg (ev s)) (ev b)
  rcases hull_dg_inv r3 hc hlt with h | h
  · exact absurd (h.trans r1) (_root_.lt_irrefl _)
  · exact r2 _ h (lt_dg _)

/-! ### Soundness of clauses 2, 3, 4 -/

open Z2Consistency.Core in
theorem sound_case2 (HS : Sound) {β α : T} (hβ : isOT β = true) (hα : isOT α = true)
    (h : case2 β α = true) : ev β < ev α := by
  rw [case2.eq_def] at h
  split at h
  · rename_i t s
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    have hs := (isOT_dag hα).1
    have : ev (T.dag t) ≤ ev s := by
      rcases h.2 with h' | h'
      · rw [h']
      · exact (HS _ _ hβ hs h').le
    exact this.trans_lt (lt_dg _)
  · simp at h

open Z2Consistency.Core in
theorem sound_case3 (HS : Sound) {β α : T} (hβ : isOT β = true) (hα : isOT α = true)
    (h : case3 β α = true) : ev β < ev α := by
  rw [case3.eq_def] at h
  split at h
  · rename_i t a
    simp only [Bool.and_eq_true] at h
    have ht := (isOT_dag hβ).1
    have h1 := HS _ _ ht hα h.2
    exact (psiI_spec _).2.1.2 _ h1
  · rename_i b s
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    have hs := (isOT_dag hα).1
    have : ev (T.psi T.I b) ≤ ev s := by
      rcases h.2 with h' | h'
      · rw [h']
      · exact (HS _ _ hβ hs h').le
    exact this.trans_lt (lt_dg _)
  · simp at h

open Z2Consistency.Core in
theorem sound_case4 (HS : Sound) {β α : T} (hβ : isOT β = true) (hα : isOT α = true)
    (h : case4 β α = true) : ev β < ev α := by
  rw [case4.eq_def] at h
  split at h
  · rename_i t s a
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, hp⟩ := isOT_psi hα
    have hs : isOT s = true := by
      rcases hp with h' | h' | ⟨s', h', hs', -⟩
      · cases h'
      · cases h'
      · cases h'; exact (isOT_dag hs').1
    have : ev (T.dag t) ≤ ev s := by
      rcases h.2 with h' | h'
      · rw [h']
      · exact (HS _ _ hβ hs h').le
    exact this.trans_lt (base_lt_psiS HS hα)
  · rename_i t b s
    simp only [Bool.and_eq_true] at h
    obtain ⟨-, hp⟩ := isOT_psi hβ
    have ht : isOT t = true := by
      rcases hp with h' | h' | ⟨s', h', hs', -⟩
      · cases h'
      · cases h'
      · cases h'; exact (isOT_dag hs').1
    have h1 : ev t < dg (ev s) := HS _ _ ht hα h.2
    have h2 := (psi_facts HS hβ).1
    exact h2.trans_le (dg_le_of_lt h1)
  · simp at h

#print axioms sound_case4

open Z2Consistency.Core in
theorem isOT_psi_sub {p b : T} (h : isOT (T.psi p b) = true) : isOT p = true := by
  obtain ⟨-, hp⟩ := isOT_psi h
  rcases hp with rfl | rfl | ⟨s, rfl, hs, -⟩
  · exact isOT_Om
  · exact isOT_I
  · exact hs

open Z2Consistency.Core in
theorem sound_case7 (HS : Sound) {β α : T} (hβ : isOT β = true) (hα : isOT α = true)
    (h : case7 β α = true) : ev β < ev α := by
  rw [case7.eq_def] at h
  split at h
  · rename_i t b s a
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      at h
    obtain ⟨⟨⟨ht, hs⟩, -⟩, h'⟩ := h
    have htO := isOT_psi_sub hβ
    have hsO := isOT_psi_sub hα
    rcases h' with h1 | ⟨h1, h2⟩
    · exact (psi_facts HS hβ).1.trans (HS _ _ htO hα h1)
    · exfalso
      cases t with
      | dag t' =>
        cases s with
        | dag s' =>
          have e1 := base_lt_psiS HS hβ
          have e2 := HS _ _ hβ hsO h1
          have e3 := HS _ _ hsO htO h2
          have : dg (ev t') ≤ dg (ev s') := dg_le_of_lt (e1.trans e2)
          exact absurd e3 (not_lt.2 this)
        | _ => simp [isSSt] at hs
      | _ => simp [isSSt] at ht
  · simp at h

#print axioms sound_case7

/-! ### Clause 5(c), 5(d), relative to the converse K-lemma -/

open Z2Consistency.Core in
/-- Converse K-lemma:  ⟦x⟧ ∈ C_⟦a⟧(⟦δ⟧) ⇒ ¬ (a ≤ K_δ(x)). -/
def ConvK : Prop := ∀ δ x a : T, isOT δ = true → isOT x = true → isOT a = true →
  Hull (ev a) (ev δ) (ev x) → Kge δ x a = false

open Z2Consistency.Core in
/-- For valid ψ_κ(a):  {κ, a} ⊆ C_a(ψ_κ(a)). -/
theorem psi_own_hull (HS : Sound) {q a : T} (hy : isOT (T.psi q a) = true) :
    Hull (ev a) (ev (T.psi q a)) (ev q) ∧ Hull (ev a) (ev (T.psi q a)) (ev a) := by
  obtain ⟨ha, hp⟩ := isOT_psi hy
  have hv := hy
  rcases hp with rfl | rfl | ⟨s, rfl, hs, hss⟩
  · unfold isOT at hv; simp only [Bool.and_eq_true] at hv
    exact ⟨hull_om _ _, Hull_mono le_rfl zero_le (klt_hull HS _ _ _ ha isOT_zero ha hv.2)⟩
  · unfold isOT at hv; simp only [Bool.and_eq_true] at hv
    exact ⟨hull_ii _ _, (ki_hull HS ha a ha).1 hv.2⟩
  · unfold isOT at hv; simp only [Bool.and_eq_true] at hv
    obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hK1⟩, hK2⟩, -⟩ := hv
    have h3 := klt_hull HS _ _ _ hs hs ha hK1
    have h4 := klt_hull HS _ _ _ ha hs ha hK2
    obtain ⟨-, -, r3, r4⟩ := psiS_spec (ev a) (ev s) h3 h4
    exact ⟨r3, r4⟩

open Z2Consistency.Core in
theorem sound_case5 (HS : Sound) (HC : ConvK) {β α : T} (hβ : isOT β = true)
    (hα : isOT α = true) (h : case5 β α = true) : ev β < ev α := by
  rw [case5.eq_def] at h
  split at h
  · rename_i p b q a
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpO := isOT_psi_sub hβ
    have hqO := isOT_psi_sub hα
    have hbO := (isOT_psi hβ).1
    have haO := (isOT_psi hα).1
    rcases h with ((h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨h1, h2⟩) | ⟨⟨rfl, -⟩, h3⟩
    · exact sound_5a HS hβ hα hpO h
    · exact sound_5b HS hβ hα hqO haO h1 h2 h3 h4
    · by_contra hle; push_neg at hle
      have hab := (HS _ _ haO hbO h1).le
      obtain ⟨o1, o2⟩ := psi_own_hull HS hα
      have k1 := HC _ _ _ hβ hqO hbO (Hull_mono hab hle o1)
      have k2 := HC _ _ _ hβ haO hbO (Hull_mono hab hle o2)
      rw [k1, k2] at h2; simp at h2
    · by_contra hle; push_neg at hle
      obtain ⟨o1, -⟩ := psi_own_hull HS hα
      have k1 := HC _ _ _ hβ hqO hbO (Hull_mono le_rfl hle o1)
      rw [k1] at h3; simp at h3
  · simp at h

#print axioms sound_case5

/-! ### The ltSC dispatcher -/

open Z2Consistency.Core in
theorem sc_lt_II (HS : Sound) {x : T} (hx : isOT x = true) (hsc : isSC x = true) (hI : x ≠ T.I) :
    ev x < II := by
  cases x with
  | zero | add _ _ | phi _ _ => simp [isSC] at hsc
  | Om => exact Om_lt_II
  | I => exact absurd rfl hI
  | dag t => exact dg_lt_II (ev_stOrZero t (isOT_dag hx).2).2
  | psi p b =>
    have h1 := (psi_facts HS hx).1
    rcases (isOT_psi hx).2 with rfl | rfl | ⟨s, rfl, -, hss⟩
    · exact h1.trans Om_lt_II
    · exact h1
    · exact h1.trans (dg_lt_II (ev_stOrZero s hss).2)

open Z2Consistency.Core in
/-- Ω is below every valid SC term other than Ω, 𝕀 and ψ_Ω(·). -/
theorem Om_lt_sc (HS : Sound) {x : T} (hx : isOT x = true) (hsc : isSC x = true)
    (hO : x ≠ T.Om) (hpO : ∀ b, x ≠ T.psi T.Om b) : Om < ev x := by
  cases x with
  | zero | add _ _ | phi _ _ => simp [isSC] at hsc
  | Om => exact absurd rfl hO
  | I => exact Om_lt_II
  | dag t => exact Om_lt_dg _
  | psi p b =>
    have hf := psi_facts HS hx
    rcases (isOT_psi hx).2 with rfl | rfl | ⟨s, rfl, -, hss⟩
    · exact absurd rfl (hpO b)
    · exact hf.2 _ (hull_om _ _) Om_lt_II
    · exact hf.2 _ (hull_om _ _) (Om_lt_dg _)

open Z2Consistency.Core in
theorem sound_ltSC (HS : Sound) (HC : ConvK) {x y : T} (hx : isOT x = true) (hy : isOT y = true)
    (hxs : isSC x = true) (hys : isSC y = true) (h : ltSC x y = true) : ev x < ev y := by
  rw [ltSC.eq_def] at h
  by_cases hxy : x = y
  · simp [hxy] at h
  simp only [hxy, if_false] at h
  by_cases hyI : y = T.I
  · subst hyI; exact sc_lt_II HS hx hxs hxy
  simp only [hyI, if_false] at h
  by_cases hxI : x = T.I
  · simp [hxI] at h
  simp only [hxI, if_false] at h
  have five := fun (h' : case5 x y = true) => sound_case5 HS HC hx hy h'
  split at h
  · exact five h
  · rename_i b hne
    have := (psi_facts HS hx).1
    show psiOm (ev b) < ev y
    by_cases hyO : y = T.Om
    · subst hyO; exact this
    · exact this.trans (Om_lt_sc HS hy hys hyO (fun c hc => hne c hc))
  · simp at h
  · exact Om_lt_sc HS hy hys (Ne.symm hxy) (fun c hc => by subst hc; simp_all)
  · simp at h
  · simp only [Bool.or_eq_true] at h
    rcases h with (((h | h) | h) | h) | h
    · exact sound_case2 HS hx hy h
    · exact sound_case3 HS hx hy h
    · exact sound_case4 HS hx hy h
    · exact five h
    · exact sound_case7 HS hx hy h

#print axioms sound_ltSC

end Z2Consistency.Sem
