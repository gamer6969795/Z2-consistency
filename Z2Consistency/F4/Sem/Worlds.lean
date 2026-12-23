/-
  F4/Sem/Worlds.lean
  ==================
  Collapsed terms x = β[ρ/S]: position in (ρ, ρ⁺), and membership of ⟦x⟧ in hulls in terms of the
  components of x (this is what the K-sets of Def. 3.33 compute).
-/
import Z2Consistency.F4.Sem.Inversion

namespace Z2Consistency.F4.Sem
set_option linter.all false
open Cardinal Ordinal Z2Consistency.F4
open Z2Consistency.F2.Sem
open Z2Consistency.F3.Sem (Crt nx lt_nx nx_reg nx_le sm sm_eq sm_spec sm_lt Col reg_crt crt_ord crt_fix veb_prin sum_not_prin Crt.prin)
open Z2Consistency.Sem (O Om II II_inacc zero_lt_II Om_lt_II)

/-- Hull points at which K-sets are taken do not separate ρ from its world. -/
def TD (D : O) : Prop := ∀ ρ, Reg ρ → Om < ρ → ρ < D → nx ρ ≤ D
theorem TD_reg {D : O} (h : Reg D) : TD D := fun ρ _ _ h1 => nx_le h h1
theorem TD_low {D : O} (h : D ≤ Om) : TD D := fun ρ _ h1 h2 => absurd (h2.trans_le h) h1.not_gt

def isP : T → Bool
  | .I | .Ib _ => true
  | _ => false
/-- Shape and components of a strongly critical term (≠ Ω, ψ_Ω). -/
def tg : T → Tag
  | .dag i _ => .D i
  | .Ib _ => .J
  | .dc i _ _ => .E i
  | .psi p _ _ => if isP p then .P else .N (lv p)
  | _ => .I
noncomputable def c1 : T → O
  | .dag _ t => ev t
  | .Ib t => ev t
  | .dc _ t _ => ev t
  | .psi p _ _ => ev p
  | _ => 0
noncomputable def c2 : T → O
  | .dc _ _ u => ev u
  | .psi _ _ a => ev a
  | _ => 0
noncomputable def c3 : T → O
  | .psi _ n _ => ev n
  | _ => 0
/-- Index condition / component condition for a collapsed term. -/
def idx (x : T) (A : O) : Prop := match x with
  | .psi _ n a => ixT a n < A
  | _ => True
def cin (x : T) (A D : O) : Prop := Hull A D (c1 x) ∧ Hull A D (c2 x) ∧ Hull A D (c3 x)

theorem isP_un {r S : T} (h0 : wd r = .zero) (hr : r ≠ .zero) : ∀ p : T, wd p = r →
    isP (un r S p) = isP p ∧ lv (un r S p) = lv p := by
  intro p
  induction p with
  | Ib q _ => intro h; simp only [un]; split <;> (try split) <;> exact ⟨rfl, rfl⟩
  | dc i q u _ _ => intro h; simp only [un]; split <;> (try split) <;> exact ⟨rfl, rfl⟩
  | dag i t _ => intro h; simp only [un]; split <;> exact ⟨rfl, rfl⟩
  | psi p n a ih _ _ =>
    intro h
    have ne : T.psi p n a ≠ r := by rintro e; rw [← e] at h0; exact hr (h.symm.trans h0)
    have h : wd p = r := h
    simp only [un, ne, h, if_true, if_false]
    exact ⟨rfl, (ih h).2⟩
  | _ => intro h; exact absurd h.symm hr

section
variable [H : HasLC]
include H
theorem TD_psiI (b : O) : TD (psiI b) := fun ρ h1 _ h3 =>
  (nx_le (dg_reg 0 ρ) (lt_dg 0 ρ)).trans ((psiI_spec b).2.1.2 0 ρ h3).le

/-- Everything about the world of a valid collapsed term. -/
theorem world {M : Nat} (HV : VB M) {x : T} (hx : isOT x = true) (hw : wd x ≠ .zero) (hxM : sizeOf x ≤ M) :
    (∀ A, (∀ p n b, wd x = .psi p n b → ixT b n < A) → HC A (lv (wd x)) (ev (wd x)) (ev (p0 (wd x))) (ev (top (wd x)))) ∧
    (∃ A, HC A (lv (wd x)) (ev (wd x)) (ev (p0 (wd x))) (ev (top (wd x)))) ∧
    ev x = sv (ev (wd x)) (ev (p0 (wd x))) (ev (un (wd x) (top (wd x)) x)) ∧
    ev (wd x) < ev x ∧ ev x < nx (ev (wd x)) ∧ Crt (ev x) ∧ Reg (ev (wd x)) ∧ Om < ev (wd x) := by
  have C := isOT_coll hx hw
  have hs := (size_wd x).resolve_left hw
  obtain ⟨p, n, b, i, s, e, ht⟩ := chain_top C.ch
  have h1 : ∀ A, (∀ p n b, wd x = .psi p n b → ixT b n < A) →
      HC A (lv (wd x)) (ev (wd x)) (ev (p0 (wd x))) (ev (top (wd x))) := by
    intro A hA
    have hA := hA p n b e
    have rO := C.rO; have r0 := C.r0
    rw [e] at rO r0 hs ⊢
    have := chain_HC HV p n b i s rO r0 (by omega) ht hA
    have l : lv (T.psi p n b) = i := lv_top (p := T.psi p n b) ht
    rw [l]; simpa only [top, ht] using this
  have h2 : ∃ A, HC A (lv (wd x)) (ev (wd x)) (ev (p0 (wd x))) (ev (top (wd x))) :=
    ⟨ixT b n + 1, h1 _ (fun p' n' b' e' => by rw [e] at e'; cases e'; exact Order.lt_add_one_iff.2 le_rfl)⟩
  obtain ⟨A, hA⟩ := h2
  obtain ⟨k1, k2, k3⟩ := sv_facts hA (ev (un (wd x) (top (wd x)) x))
  obtain ⟨r1, r2, -⟩ := Ch.facts hA
  have E := ev_coll hw
  exact ⟨h1, ⟨A, hA⟩, E, by rw [E]; exact k1, by rw [E]; exact k2, by rw [E]; exact k3, r1, r2⟩

/-- Components in the same world come from above S. -/
theorem main_gt {M : Nat} (HV : VB M) {r t : T} {A : O} (hc : HC A (lv r) (ev r) (ev (p0 r)) (ev (top r)))
    (ht : isOT t = true) (hw : wd t = r) (hr : r ≠ .zero) (htM : sizeOf t ≤ M) (h : CT r t) :
    ev (top r) < ev (un r (top r) t) ∧ ev t < nx (ev r) := by
  subst hw
  obtain ⟨-, -, -, w4, w5, -⟩ := world HV ht hr htM
  obtain ⟨r1, -, r3, -⟩ := Ch.facts hc
  have r2 := Ch.regS hc
  refine ⟨?_, w5⟩
  rcases Col.dom r1 r2 r3 h with ⟨q1, q2⟩ | ⟨q1, -⟩
  · rw [q2] at w4; exact absurd w4 q1.not_gt
  · refine lt_of_le_of_ne q1 (fun e => ?_)
    have h : CL (ev (wd t)) (ev (p0 (wd t))) (ev (top (wd t))) (ev (un (wd t) (top (wd t)) t)) (ev t) := h
    rw [← e] at h
    exact absurd (Col.fn r1 r2 r3 h .tp) w4.ne'

/-- The strongly critical terms other than Ω, ψ_Ω. -/
def SC' (x : T) : Prop := isSC x = true ∧ x ≠ .Om ∧ ∀ y b, x ≠ .psi .Om y b

theorem shape {M : Nat} (HV : VB M) : ∀ n, ∀ x : T, sizeOf x ≤ n → sizeOf x ≤ M → isOT x = true → SC' x →
    (∀ A, idx x A → (wd x ≠ .zero → HC A (lv (wd x)) (ev (wd x)) (ev (p0 (wd x))) (ev (top (wd x)))) →
      HS A (tg x) (c1 x) (c2 x) (c3 x) (ev x)) ∧
    (wd x ≠ .zero → ∀ A D, Hull A D (ev x) → ¬ ev x < D →
      Hull A D (ev (wd x)) ∧ idx x A ∧ cin x A D ∧ HC A (lv (wd x)) (ev (wd x)) (ev (p0 (wd x))) (ev (top (wd x))) ∧
      B * ev (p0 (wd x)) < A) := by
  intro n
  induction n with
  | zero => intro x h; have := sizeOf_pos x; omega
  | succ n ih =>
  intro x hn hxM hx hsc
  have S1 : ∀ A, idx x A → (wd x ≠ .zero → HC A (lv (wd x)) (ev (wd x)) (ev (p0 (wd x))) (ev (top (wd x)))) →
      HS A (tg x) (c1 x) (c2 x) (c3 x) (ev x) := by
    intro A hi hcA
    by_cases hw : wd x = .zero
    · cases x with
      | zero | add _ _ | phi _ _ => cases hsc.1
      | Om => exact absurd rfl hsc.2.1
      | I => rw [ev_I]; exact .I
      | Ib q => exact absurd hw (isOT_Ib hx).1
      | dc i q t => exact absurd hw (isOT_dc hx).1
      | dag i t =>
        obtain ⟨o1, o2⟩ := isOT_dag hx hw
        obtain ⟨t1, t2, -⟩ := ev_okd HV t o1 hw (by sz) o2
        rw [ev_dag hw]; exact .D t1 t2
      | psi p m a =>
        have hv := (HV _ hxM hx).1 hw
        rcases isOT_psi hx hw with ⟨rfl, -⟩ | ⟨rfl, rfl⟩ | ⟨n1, n2, i, s, ts, sO, sk, s0⟩
        · exact absurd rfl (hsc.2.2 _ _)
        · simp only [SV0] at hv
          simp only [idx, ixT, ev_zero, ix_zero] at hi
          simp only [tg, isP, if_true, c1, c2, c3, ev_I, ev_zero, ev_psiI]
          exact .P hi hv
        · rw [SV0_psi n1 n2] at hv
          obtain ⟨v1, v2, v3⟩ := hv
          have hP : isP p = false := by cases p <;> simp_all [isP, top]
          simp only [tg, hP, Bool.false_eq_true, if_false, c1, c2, c3]
          rw [ev_psi n1 n2 hw]
          refine .N hi v2 v3 ?_ v1
          have PO := (isOT_psi_sub hx).1
          rw [lv_top ts]
          cases p with
          | dag k t =>
            simp only [top, T.dag.injEq] at ts; obtain ⟨rfl, rfl⟩ := ts
            obtain ⟨t1, t2, -⟩ := ev_okd HV _ sO s0 (by sz) sk
            exact Or.inl ⟨ev t, t1, t2, ev_dag hw, rfl⟩
          | psi q m' d =>
            have hPM : sizeOf (T.psi q m' d) ≤ M := by sz
            have g : ¬ ev (T.psi q m' d) < psiN (lv (.psi q m' d)) (ev (.psi q m' d)) (ev a) (ev m) (ev (p0 (.psi (.psi q m' d) m a))) := by
              rw [← ev_psi n1 n2 hw]; exact (psi_facts HV hx hw hxM).1.not_gt
            exact Or.inr ⟨ev (.dag i s), chain_HC HV q m' d i s PO hw hPM ts
              ((psi_inv HV PO hw hPM v1.np g).1.trans ((B_le_ix _ _).trans_lt hi))⟩
          | _ => simp [top] at ts
    · have hc := hcA hw
      have C := isOT_coll hx hw
      have hbs := size_un_lt hw x rfl
      obtain ⟨r1, r2, hl, hpA, c, -, cI, hSc, -⟩ := Ch.facts hc
      have hSr := Ch.regS hc
      obtain ⟨hm, hSz, hcmp⟩ := (HV _ hxM hx).2 hw
      have bO := C.bO; have r0 := C.r0
      have hbM : sizeOf (un (wd x) (top (wd x)) x) ≤ M := by omega
      have hnb : ¬ ev (un (wd x) (top (wd x)) x) < ev (wd x) := (hl.trans hSz).not_gt
      rw [ev_coll hw]
      have z0 : CL (ev (wd x)) (ev (p0 (wd x))) (ev (top (wd x))) 0 0 := .lo r1.pos
      -- the uncollapsed term has a shape, with index below B·p₀
      have own : SC' (un (wd x) (top (wd x)) x) → HS A (tg (un (wd x) (top (wd x)) x)) (c1 (un (wd x) (top (wd x)) x))
          (c2 (un (wd x) (top (wd x)) x)) (c3 (un (wd x) (top (wd x)) x)) (ev (un (wd x) (top (wd x)) x)) := by
        intro hsb
        obtain ⟨j1, j2⟩ := ih _ (by omega) hbM bO hsb
        by_cases wb : wd (un (wd x) (top (wd x)) x) = .zero
        · refine Sh_mono hpA.le (j1 _ ?_ (fun q => absurd wb q))
          generalize un (wd x) (top (wd x)) x = b at *
          cases b with
          | psi p m a => exact (psi_inv HV bO wb hbM hm hnb).1
          | _ => trivial
        · obtain ⟨-, q2, -, q4, -⟩ := j2 wb _ _ hm hnb
          exact Sh_mono hpA.le (j1 _ q2 (fun _ => q4))
      cases x with
      | zero | add _ _ | phi _ _ => cases hsc.1
      | Om | I => exact absurd rfl hw
      | Ib q =>
        generalize er : wd (.Ib q) = r at *
        obtain ⟨-, qO⟩ := isOT_Ib hx
        by_cases hq : q = r
        · subst hq
          simp only [un, if_true, ev_I]; exact .cI hpA hc
        · have wq : wd q = r := by
            simp only [wd] at er; split at er
            · exact absurd er hq
            · exact er
          simp only [un, hq, wq, if_true, if_false] at own hm hSz ⊢
          obtain ⟨g1, g2⟩ := main_gt HV hc qO wq hw (by sz) hcmp
          exact .c hpA hc (own ⟨rfl, by simp, by simp⟩) (by simp [tg]) hSz g1 hm hcmp z0 z0 (fun h => h.elim) g2
      | dc k q t =>
        generalize er : wd (.dc k q t) = r at *
        obtain ⟨-, qO, tO⟩ := isOT_dc hx
        obtain ⟨hq', ht', hle⟩ := hcmp
        by_cases hq : q = r
        · subst hq
          have hle := hle rfl
          simp only [un, if_true] at own hm hSz bO hbM ⊢
          have w0 : wd (un q (top q) t) = .zero := by
            by_contra w
            obtain ⟨-, -, -, u4, u5, -, u7, u8⟩ := world HV bO w hbM
            have uO := isOT_dag_sub bO
            obtain ⟨-, -, -, y4, -⟩ := world HV uO w (by sz)
            have : ev (top q) ≤ ev (wd (un q (top q) t)) := by
              by_contra hh; push Not at hh
              exact absurd (hSz.trans u5) (nx_le hSr hh).not_gt
            exact absurd (this.trans_lt y4) hle.not_gt
          obtain ⟨o1, o2⟩ := isOT_dag bO w0
          obtain ⟨t1, t2, -⟩ := ev_okd HV _ o1 w0 (by sz) o2
          have ed : ev (.dag k (un q (top q) t)) = dg k (ev (un q (top q) t)) := ev_dag w0
          rw [ed] at hm hSz ⊢
          exact .cD hpA hc t1 hle hSz hm ht'
        · have wq : wd q = r := by
            simp only [wd] at er; split at er
            · exact absurd er hq
            · exact er
          simp only [un, hq, wq, if_true, if_false] at own hm hSz ⊢
          obtain ⟨g1, g2⟩ := main_gt HV hc qO wq hw (by sz) hq'
          exact .c hpA hc (own ⟨rfl, by simp, by simp⟩) (by simp [tg]) hSz g1 hm hq' ht' z0 (fun h => h.elim) g2
      | dag k t =>
        generalize er : wd (.dag k t) = r at *
        have wt : wd t = r := er
        have tO := isOT_dag_sub hx
        simp only [un, wt, if_true] at own hm hSz ⊢
        obtain ⟨g1, g2⟩ := main_gt HV hc tO wt hw (by sz) hcmp
        exact .c hpA hc (own ⟨rfl, by simp, by simp⟩) (by simp [tg]) hSz g1 hm hcmp z0 z0 (fun h => h.elim) g2
      | psi p m a =>
        generalize er : wd (.psi p m a) = r at *
        have wp : wd p = r := er
        have ne : T.psi p m a ≠ r := by
          intro e; rw [← e] at r0; exact hw (er.symm.trans r0)
        obtain ⟨pO, mO, aO⟩ := isOT_psi_sub hx
        obtain ⟨h1, h2, h3⟩ := hcmp
        obtain ⟨k1, k2⟩ := isP_un (S := top r) r0 hw p wp
        simp only [un, ne, wp, if_true, if_false] at own hm hSz ⊢
        obtain ⟨g1, g2⟩ := main_gt HV hc pO wp hw (by sz) h1
        have pOm : un r (top r) p ≠ .Om := by
          intro e; rw [e, ev_Om] at g1; exact absurd (r2.trans hl) g1.not_gt
        have own := own ⟨rfl, by simp, by intro y b e; simp only [T.psi.injEq] at e; exact pOm e.1⟩
        have et : tg (.psi (un r (top r) p) (un r (top r) m) (un r (top r) a)) = tg (.psi p m a) := by
          simp only [tg, k1, k2]
        rw [et] at own
        refine .c hpA hc own ?_ hSz g1 hm h1 h3 h2 (fun _ => hi) g2
        simp only [tg]; split <;> simp
  refine ⟨S1, fun hw A D hH hn => ?_⟩
  obtain ⟨-, ⟨A0, w2⟩, -, w4, w5, -⟩ := world HV hx hw hxM
  -- an index for which the components are fine
  let e : O := match x with | .psi _ n a => ixT a n + 1 | _ => 0
  have hi : idx x (max A0 e) := by
    cases x with
    | psi p n a => exact (Order.lt_add_one_iff.2 le_rfl).trans_le (le_max_right _ _)
    | _ => trivial
  have hc := Ch_mono (le_max_left A0 e) w2
  have hs := S1 _ hi (fun _ => hc)
  rw [Hull_eq] at hH
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := gen_coll_inv hc w4 w5 hs hH rfl hn
  simp only [← Hull_eq] at g1 g2 g3 g4 g5
  refine ⟨g1, ?_, ⟨g3, g4, g5⟩, g7, g0⟩
  cases x with
  | psi p n a => exact Sh.ix g6 (by simp only [tg]; split <;> trivial)
  | _ => trivial

theorem sc'_of {x : T} (hx : isOT x = true) (hw : wd x ≠ .zero) : SC' x := by
  refine ⟨?_, ?_, ?_⟩
  · cases x <;> simp_all [wd, isSC]
  · rintro rfl; exact hw rfl
  · rintro y b rfl; exact hw rfl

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
  obtain ⟨p, n, b, k, s, e, ht⟩ := chain_top C.ch
  have rO := C.rO; have r0 := C.r0
  rw [e] at rO r0
  have hrM : sizeOf (T.psi p n b) ≤ M := by rw [← e]; omega
  have i := psi_inv HV rO r0 hrM (by rw [← e]; exact hr) (by rw [← e]; exact hl)
  have hp := p0_hull HV p n b rO r0 hrM (by rw [← e]; exact hr) (by rw [← e]; exact hl)
  rw [← e] at hp
  have hC := w1 A (fun p' n' b' e' => by rw [e] at e'; cases e'; exact i.1)
  obtain ⟨-, -, hl', hA, -⟩ := Ch.facts hC
  have hS := (shape HV _ x le_rfl hxM hx (sc'_of hx hw)).1 A hi (fun _ => hC)
  obtain ⟨g1, g2, g3⟩ := hc
  rw [Hull_eq] at hr hp g1 g2 g3 ⊢
  exact .coll hA hC hr hp g1 g2 g3 w4 w5 hS

/-- … and conversely, unless ⟦x⟧ < D. -/
theorem coll_out {M : Nat} (HV : VB M) {x : T} (hx : isOT x = true) (hw : wd x ≠ .zero) (hxM : sizeOf x ≤ M)
    {A D : O} (h : Hull A D (ev x)) (hn : ¬ ev x < D) :
    Hull A D (ev (wd x)) ∧ idx x A ∧ cin x A D := by
  obtain ⟨g1, g2, g3, -⟩ := (shape HV _ x le_rfl hxM hx (sc'_of hx hw)).2 hw A D h hn
  exact ⟨g1, g2, g3⟩

/-- If a component t of the same world is in the hull, so is ρ (or ρ < D). -/
theorem world_hull {M : Nat} (HV : VB M) {t r : T} (ht : isOT t = true) (hr : r ≠ .zero) (hw : t = r ∨ wd t = r)
    (htM : sizeOf t ≤ M) {A D : O} (h : Hull A D (ev t)) : ev r < D ∨ Hull A D (ev r) := by
  rcases hw with rfl | rfl
  · exact Or.inr h
  · by_cases hl : ev t < D
    · exact Or.inl ((world HV ht hr htM).2.2.2.1.trans hl)
    · exact Or.inr (coll_out HV ht hr htM h hl).1
theorem ev_lt_II {M : Nat} (HV : VB M) {x : T} (hx : isOT x = true) (hw : wd x ≠ .zero) (hxM : sizeOf x ≤ M) :
    ev x < II := by
  obtain ⟨-, ⟨A, hA⟩, -, -, w5, -, -, -⟩ := world HV hx hw hxM
  obtain ⟨-, -, hl, -, c, -, hc, hS, -⟩ := Ch.facts hA
  have : ev (wd x) < II := hl.trans (by rw [hS]; exact dg_lt_II hc)
  exact w5.trans ((nx_le (dg_reg 0 _) (lt_dg 0 _)).trans_lt (dg_lt_II this))
theorem ev_lt_B {M : Nat} (HV : VB M) : ∀ x : T, isOT x = true → sizeOf x ≤ M → ev x < B := by
  intro x
  induction x with
  | zero => intros; rw [ev_zero]; exact B_pos
  | Om => intros; rw [ev_Om]; exact Om_lt_II.trans II_lt_B
  | I => intros; rw [ev_I]; exact II_lt_B
  | add u v ihu ihv => intro h hM; rw [ev_add]; exact B_reg.radd (ihu (isOT_add h).1 (by sz)) (ihv (isOT_add h).2.1 (by sz))
  | phi u v ihu ihv => intro h hM; rw [ev_phi]; exact B_reg.rveb (ihu (isOT_phi h).1 (by sz)) (ihv (isOT_phi h).2.1 (by sz))
  | Ib t _ => intro h hM; exact (ev_lt_II HV h (isOT_Ib h).1 hM).trans II_lt_B
  | dc i t u _ _ => intro h hM; exact (ev_lt_II HV h (isOT_dc h).1 hM).trans II_lt_B
  | dag i t _ =>
    intro h hM
    by_cases hw : wd (.dag i t) = .zero
    · obtain ⟨o1, o2⟩ := isOT_dag h hw
      rw [ev_dag hw]; exact (dg_lt_II (ev_okd HV t o1 hw (by sz) o2).2.1).trans II_lt_B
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
#print axioms coll_into
#print axioms coll_out
end Z2Consistency.F4.Sem
