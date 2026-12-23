/-
  F3/Sem/Worlds.lean
  ==================
  Collapsed terms x = β[ρ/S]: position in (ρ, ρ⁺), and membership of ⟦x⟧ in hulls in terms of the
  components of x (this is what the K-sets of Def. 3.33 compute).
-/
import Z2Consistency.F3.Sem.Inversion

namespace Z2Consistency.F3.Sem
set_option linter.all false
open Cardinal Ordinal Z2Consistency.F3
open Z2Consistency.F2.Sem
open Z2Consistency.Sem (O Om II II_inacc zero_lt_II Om_lt_II)

/-- Hull points at which K-sets are taken do not separate ρ from its world. -/
def TD (D : O) : Prop := ∀ ρ, Reg ρ → Om < ρ → ρ < D → nx ρ ≤ D
theorem TD_reg {D : O} (h : Reg D) : TD D := fun ρ _ _ h1 => nx_le h h1
theorem TD_low {D : O} (h : D ≤ Om) : TD D := fun ρ _ h1 h2 => absurd (h2.trans_le h) h1.not_gt

/-- Index condition / component condition for a collapsed term. -/
def idx (x : T) (A : O) : Prop := match x with
  | .psi _ n a => ixT a n < A
  | _ => True
def cin (x : T) (A D : O) : Prop := match x with
  | .dag t => Hull A D (ev t)
  | .psi p n a => Hull A D (ev p) ∧ Hull A D (ev a) ∧ Hull A D (ev n)
  | _ => True

theorem un_eq_I {r S p : T} (hr : wd r = .zero) (hr0 : r ≠ .zero) (hS : S ≠ .I) (h : wd p = r) (e : un r S p = .I) : p = .Ib r := by
  cases p with
  | Ib t => simp only [wd] at h; rw [h]
  | psi q n a =>
    simp only [un] at e; split_ifs at e with h1 h2
    exact absurd e hS
  | dag t => simp only [un] at e; split_ifs at e
  | _ => exact absurd h.symm hr0

section
variable [H : HasLC]
include H
theorem TD_psiI (b : O) : TD (psiI b) := fun ρ h1 _ h3 =>
  (nx_le (dg_reg ρ) (lt_dg ρ)).trans ((psiI_spec b).2.1.2 ρ h3).le

/-- Everything about the world of a valid collapsed term. -/
theorem world {M : Nat} (HV : VB M) {x : T} (hx : isOT x = true) (hw : wd x ≠ .zero) (hxM : sizeOf x ≤ M) :
    (∀ A, (∀ p n b, wd x = .psi p n b → ixT b n < A) → HC A (ev (wd x)) (ev (p0 (wd x))) (ev (top (wd x)))) ∧
    (∃ A, HC A (ev (wd x)) (ev (p0 (wd x))) (ev (top (wd x)))) ∧
    ev x = sv (ev (wd x)) (ev (p0 (wd x))) (ev (un (wd x) (top (wd x)) x)) ∧
    ev (wd x) < ev x ∧ ev x < nx (ev (wd x)) ∧ Crt (ev x) ∧ Reg (ev (wd x)) ∧ Om < ev (wd x) := by
  have C := isOT_coll hx hw
  have hs := (size_wd x).resolve_left hw
  obtain ⟨p, n, b, s, e, ht⟩ := chain_top C.ch
  have h1 : ∀ A, (∀ p n b, wd x = .psi p n b → ixT b n < A) →
      HC A (ev (wd x)) (ev (p0 (wd x))) (ev (top (wd x))) := by
    intro A hA
    have hA := hA p n b e
    have rO := C.rO; have r0 := C.r0
    rw [e] at rO r0 hs ⊢
    have := chain_HC HV p n b s rO r0 (by omega) ht hA
    simpa only [top, ht] using this
  have h2 : ∃ A, HC A (ev (wd x)) (ev (p0 (wd x))) (ev (top (wd x))) :=
    ⟨ixT b n + 1, h1 _ (fun p' n' b' e' => by rw [e] at e'; cases e'; exact Order.lt_add_one_iff.2 le_rfl)⟩
  obtain ⟨A, hA⟩ := h2
  obtain ⟨k1, k2, k3⟩ := sv_facts hA (ev (un (wd x) (top (wd x)) x))
  obtain ⟨r1, r2, -⟩ := Ch.facts hA
  have E := ev_coll hw
  exact ⟨h1, ⟨A, hA⟩, E, by rw [E]; exact k1, by rw [E]; exact k2, by rw [E]; exact k3, r1, r2⟩

theorem coll_rel {M : Nat} (HV : VB M) {x : T} (hx : isOT x = true) (hw : wd x ≠ .zero) (hxM : sizeOf x ≤ M) :
    ∃ τ u v w, (∀ A, B * ev (p0 (wd x)) < A →
        (idx x A ↔ HS A (ev (wd x)) (ev (p0 (wd x))) (ev (top (wd x))) τ u v w (ev (un (wd x) (top (wd x)) x)))) ∧
      (∀ A D, HC A (ev (wd x)) (ev (p0 (wd x))) (ev (top (wd x))) → Hull A D (ev (wd x)) → Hull A D (ev (p0 (wd x))) →
        ((idx x A → (cin x A D ↔ Hull A D u ∧ Hull A D v ∧ Hull A D w)))) := by
  have C := isOT_coll hx hw
  have hs := (size_wd x).resolve_left hw
  have hbs := size_un_lt hw x rfl
  obtain ⟨-, ⟨A0, hA0⟩, -, -, -, -, r1, r2⟩ := world HV hx hw hxM
  obtain ⟨-, -, hl, -, c, c1, c2, hSc, -⟩ := Ch.facts hA0
  have hSr := Ch.regS hA0
  obtain ⟨hm, hSz, hcmp⟩ := (HV _ hxM hx).2 hw
  have b0 := C.b0; have bO := C.bO; have r0 := C.r0
  have top_ne : top (wd x) ≠ .I := by
    obtain ⟨p, n, b, s, e, ht⟩ := chain_top C.ch
    rw [e]; simp [top, ht]
  cases x with
  | Ib t =>
    simp only [wd] at hw C hm hSz ⊢
    refine ⟨.I, 0, 0, 0, fun A hA => ⟨fun _ => ?_, fun _ => trivial⟩, fun A D _ _ _ _ => ⟨fun _ => ⟨hull_zero _ _, hull_zero _ _, hull_zero _ _⟩, fun _ => trivial⟩⟩
    simp only [un, if_true, ev_I]; exact .I
  | dag t =>
    generalize er : wd (.dag t) = r at *
    simp only [un, er, if_true] at b0 bO hm hSz hbs ⊢
    obtain ⟨tO, ts⟩ := isOT_dag bO b0
    obtain ⟨t1, t2⟩ := ev_stOrZero _ ts
    rw [ev_dag b0] at hm hSz ⊢
    exact ⟨.D, ev t, 0, 0, fun A hA => ⟨fun _ => .D hcmp t1 t2, fun _ => trivial⟩,
      fun A D _ _ _ _ => ⟨fun h => ⟨h, hull_zero _ _, hull_zero _ _⟩, fun h => h.1⟩⟩
  | psi p n a =>
    generalize er : wd (.psi p n a) = r at *
    have er' : wd p = r := er
    have ne : T.psi p n a ≠ r := by
      intro e; rw [← e] at r0; exact hw (er.symm.trans r0)
    simp only [un, ne, er', if_true, if_false] at b0 bO hm hSz hbs ⊢
    obtain ⟨c1', c2', c3'⟩ := hcmp
    have b0' : wd (un r (top r) p) = .zero := b0
    have hbM : sizeOf (T.psi (un r (top r) p) (un r (top r) n) (un r (top r) a)) ≤ M := by omega
    have hzD : ¬ ev (T.psi (un r (top r) p) (un r (top r) n) (un r (top r) a)) < ev r := (hl.trans hSz).not_gt
    obtain ⟨i1, i2, i3, i4⟩ := psi_inv HV bO b0' hbM hm hzD
    have hv := (HV _ hbM bO).1 b0
    rcases isOT_psi bO b0' with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨n1, n2, s, ts, -, -⟩
    · rw [e1, ev_psiOm] at hSz
      exact absurd ((hSz.trans (psiOm_spec _).1).trans r2) hl.not_gt
    · have ep := un_eq_I r0 hw top_ne er' e1
      rw [e1, e2] at hv; simp only [SV0] at hv
      have en : ev n = 0 := by
        have h : CL (ev r) (ev (p0 r)) (ev (top r)) (ev (un r (top r) n)) (ev n) := c2'
        rw [e2, ev_zero] at h
        exact (h.fn r1 hSr hl (.lo r1.pos))
      rw [e1, e2, ev_psiI]
      rw [e2] at i1; simp only [ixT, ev_zero, ix_zero] at i1
      refine ⟨.P, ev a, 0, 0, fun A hA => ?_, fun A D hA h1 h2 _ => ?_⟩
      · simp only [idx, ixT, en, ix_zero]
        constructor
        · intro h; exact .P (i1.trans hA) h c3' hv
        · intro h; generalize psiI _ = z at h; cases h with | P _ h _ _ => exact h
      · simp only [cin, en]
        refine ⟨fun h => ⟨h.2.1, hull_zero _ _, hull_zero _ _⟩, fun h => ⟨?_, h.1, hull_zero _ _⟩⟩
        have h1' := h1; rw [ep]
        have ew : wd (T.Ib r) = r := rfl
        have : ev (.Ib r) = sv (ev r) (ev (p0 r)) II := by
          rw [ev_coll (by rw [ew]; exact hw)]; simp only [ew, un, if_true, ev_I]
        rw [this]
        have hIS : ev (top r) < II := by rw [hSc]; exact dg_lt_II c2
        rw [Hull_eq] at h1 h2 ⊢
        exact .coll (Ch.facts hA).2.2.2.1 hA h1 h2 .zero .zero .zero hIS (hull_ii _ _) .I
    · rw [SV0_psi n1 n2] at hv
      obtain ⟨v1, v2, v3⟩ := hv
      refine ⟨.N, ev p, ev a, ev n, fun A hA => ?_, fun A D hA h1 h2 _ => Iff.rfl⟩
      rw [ev_psi n1 n2 b0']
      have hQ : HQ A (ev (un r (top r) p)) (ev (un r (top r) a)) (ev (p0 (.psi (un r (top r) p) (un r (top r) n) (un r (top r) a)))) := by
        generalize un r (top r) p = P at *
        have PO := (isOT_psi_sub bO).1
        cases P with
        | dag t =>
          obtain ⟨t1, t2⟩ := ev_stOrZero _ (isOT_dag PO b0').2
          exact Or.inl ⟨ev t, t1, ev_dag b0', rfl⟩
        | psi q m d =>
          refine Or.inr ⟨ev (.dag s), ?_⟩
          have hPM : sizeOf (T.psi q m d) ≤ M := by sz
          have g : ¬ ev (T.psi q m d) < ev r := fun h => hzD ((psi_facts HV bO b0' hbM).1.trans h)
          exact chain_HC HV q m d s PO b0' hPM ts ((psi_inv HV PO b0' hPM i3 g).1.trans hA)
        | _ => simp [top] at ts
      constructor
      · intro h; exact .N (i1.trans hA) v2 v3 h c1' c3' c2' hQ v1
      · intro h; generalize psiN _ _ _ _ = z at h
        cases h with | N _ _ _ h _ _ _ _ _ => exact h
  | _ => exact absurd rfl hw

/-- ⟦x⟧ ∈ C_A(D) if ρ and the components are, with index below A. -/
theorem coll_into {M : Nat} (HV : VB M) {x : T} (hx : isOT x = true) (hw : wd x ≠ .zero) (hxM : sizeOf x ≤ M)
    {A D : O} (hD : TD D) (hr : ev (wd x) < D ∨ Hull A D (ev (wd x))) (hi : idx x A) (hc : cin x A D) :
    Hull A D (ev x) := by
  obtain ⟨w1, -, w3, w4, w5, -, w7, w8⟩ := world HV hx hw hxM
  by_cases hl : ev (wd x) < D
  · exact hull_base (w5.trans_le (hD _ w7 w8 hl))
  have hr := hr.resolve_left hl
  have C := isOT_coll hx hw
  have hs := (size_wd x).resolve_left hw
  obtain ⟨p, n, b, s, e, ht⟩ := chain_top C.ch
  have rO := C.rO; have r0 := C.r0
  rw [e] at rO r0
  have hrM : sizeOf (T.psi p n b) ≤ M := by rw [← e]; omega
  have i := psi_inv HV rO r0 hrM (by rw [← e]; exact hr) (by rw [← e]; exact hl)
  have hp := p0_hull HV p n b rO r0 hrM (by rw [← e]; exact hr) (by rw [← e]; exact hl)
  rw [← e] at hp
  have hC := w1 A (fun p' n' b' e' => by rw [e] at e'; cases e'; exact i.1)
  obtain ⟨-, -, hl', hA, -⟩ := Ch.facts hC
  obtain ⟨hm, hSz, -⟩ := (HV _ hxM hx).2 hw
  obtain ⟨τ, u, v, w, r1, r2⟩ := coll_rel HV hx hw hxM
  obtain ⟨g1, g2, g3⟩ := (r2 A D hC hr hp hi).1 hc
  have hh := (r1 A hA).1 hi
  rw [w3]
  rw [Hull_eq] at hr hp g1 g2 g3 ⊢
  exact .coll hA hC hr hp g1 g2 g3 hSz hm hh

/-- … and conversely, unless ⟦x⟧ < D. -/
theorem coll_out {M : Nat} (HV : VB M) {x : T} (hx : isOT x = true) (hw : wd x ≠ .zero) (hxM : sizeOf x ≤ M)
    {A D : O} (h : Hull A D (ev x)) (hn : ¬ ev x < D) :
    Hull A D (ev (wd x)) ∧ idx x A ∧ cin x A D := by
  obtain ⟨-, ⟨A0, w2⟩, w3, -⟩ := world HV hx hw hxM
  obtain ⟨hm, -, -⟩ := (HV _ hxM hx).2 hw
  obtain ⟨τ, u, v, w, r1, r2⟩ := coll_rel HV hx hw hxM
  -- an index for which the components are fine
  let A1 := max A0 (match x with | .psi _ n a => ixT a n + 1 | _ => 0)
  have hA1 := Ch_mono (le_max_left A0 (match x with | .psi _ n a => ixT a n + 1 | _ => 0)) w2
  have hi : idx x A1 := by
    cases x with
    | psi p n a => exact (Order.lt_add_one_iff.2 le_rfl).trans_le (le_max_right _ _)
    | _ => trivial
  have hs := (r1 A1 (Ch.facts hA1).2.2.2.1).1 hi
  rw [Hull_eq] at h
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := gen_coll_inv hA1 hm hs h w3 hn
  simp only [← Hull_eq] at g1 g2 g3 g4 g5
  have i := (r1 A g0).2 g6
  exact ⟨g1, i, (r2 A D g7 g1 g2 i).2 ⟨g3, g4, g5⟩⟩

/-- If a component t of the same world is in the hull, so is ρ (or ρ < D). -/
theorem world_hull {M : Nat} (HV : VB M) {t r : T} (ht : isOT t = true) (hr : r ≠ .zero) (hw : t = r ∨ wd t = r)
    (htM : sizeOf t ≤ M) {A D : O} (h : Hull A D (ev t)) : ev r < D ∨ Hull A D (ev r) := by
  rcases hw with rfl | rfl
  · exact Or.inr h
  · by_cases hl : ev t < D
    · exact Or.inl ((world HV ht hr htM).2.2.2.1.trans hl)
    · exact Or.inr (coll_out HV ht hr htM h hl).1
theorem wd_dag_or (t : T) : t = wd (.dag t) ∨ wd t = wd (.dag t) := by
  simp only [wd]; split
  · exact Or.inl rfl
  · exact Or.inr rfl
theorem ev_lt_II {M : Nat} (HV : VB M) {x : T} (hx : isOT x = true) (hw : wd x ≠ .zero) (hxM : sizeOf x ≤ M) :
    ev x < II := by
  obtain ⟨-, ⟨A, hA⟩, -, -, w5, -, -, -⟩ := world HV hx hw hxM
  obtain ⟨-, -, hl, -, c, -, hc, hS, -⟩ := Ch.facts hA
  have : ev (wd x) < II := hl.trans (by rw [hS]; exact dg_lt_II hc)
  exact w5.trans ((nx_le (dg_reg _) (lt_dg _)).trans_lt (dg_lt_II this))
theorem ev_lt_B {M : Nat} (HV : VB M) : ∀ x : T, isOT x = true → sizeOf x ≤ M → ev x < B := by
  intro x
  induction x with
  | zero => intros; rw [ev_zero]; exact B_pos
  | Om => intros; rw [ev_Om]; exact Om_lt_II.trans II_lt_B
  | I => intros; rw [ev_I]; exact II_lt_B
  | add u v ihu ihv => intro h hM; rw [ev_add]; exact B_reg.radd (ihu (isOT_add h).1 (by sz)) (ihv (isOT_add h).2.1 (by sz))
  | phi u v ihu ihv => intro h hM; rw [ev_phi]; exact B_reg.rveb (ihu (isOT_phi h).1 (by sz)) (ihv (isOT_phi h).2.1 (by sz))
  | Ib t _ =>
    intro h hM
    by_cases hw : wd (.Ib t) = .zero
    · unfold isOT at h; simp only [hw, ne_eq, not_true_eq_false, dite_false] at h; cases h
    · exact (ev_lt_II HV h hw hM).trans II_lt_B
  | dag t _ =>
    intro h hM
    by_cases hw : wd (.dag t) = .zero
    · rw [ev_dag hw]; exact (dg_lt_II (ev_stOrZero t (isOT_dag h hw).2).2).trans II_lt_B
    · exact (ev_lt_II HV h hw hM).trans II_lt_B
  | psi p x b ih _ _ =>
    intro h hM
    by_cases hw : wd p = .zero
    · exact (psi_facts HV h hw hM).1.trans (ih (isOT_psi_sub h).1 (by sz))
    · exact (ev_lt_II HV h hw hM).trans II_lt_B
theorem ixT_lt {M : Nat} (HV : VB M) {p x b : T} (hx : isOT (.psi p x b) = true)
    (hxM : sizeOf (T.psi p x b) ≤ M) {c : O} (h : ev b < c) : ixT b x < B * c :=
  ix_lt_B h (ev_lt_B HV x (isOT_psi_sub hx).2.1 (by sz))
end
theorem isOT_Ib {r : T} (h : isOT (.Ib r) = true) : wd (.Ib r) ≠ .zero := by
  intro hw; unfold isOT at h; simp only [hw, ne_eq, not_true_eq_false, dite_false] at h; cases h
#print axioms coll_into
#print axioms coll_out
end Z2Consistency.F3.Sem
