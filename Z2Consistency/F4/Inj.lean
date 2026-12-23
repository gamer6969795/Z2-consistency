/-
  F4/Inj.lean
  ===========
  * `Klt_code`: the K-tests of Def. 3.35.5 / 3.31 on the code o(f) are the K-tests on fld(f);
  * `tr_inj`: coding (writing out collapsed terms included) is injective on valid terms;
  * **`lemma337`: Lemma 3.37 for OT(𝕀_N), every N, with iterated Mostowski collapse** β[ρ/S]
    (Def. 3.31.8–9), nested collapses ψ^g_π and finite functions — under `LC`.
-/
import Z2Consistency.F4.Sem.Final
import Z2Consistency.F4.InjSyn

namespace Z2Consistency.F4.Sem
set_option linter.all false
open Cardinal Ordinal Z2Consistency.F4
open Z2Consistency.F2.Sem
open Z2Consistency.F3.Sem (Crt nx lt_nx nx_reg nx_le sm sm_eq sm_spec sm_lt Col reg_crt crt_ord crt_fix veb_prin sum_not_prin Crt.prin)
open Z2Consistency.Sem (O II II_inacc principal_mul_omega0 principal_mul_omega0_le ord_principal)

/-! ### K-tests on codes -/

/-- A test that looks only at the components (Klt δ · a, ¬ Kge δ · b, …). -/
structure CTest (K : T → Prop) : Prop where
  h0 : K .zero
  hI : K .I
  ha : ∀ x y, K (.add x y) ↔ K x ∧ K y
  hp : ∀ x y, K (.phi x y) ↔ K x ∧ K y

namespace CTest
variable {K : T → Prop} (h : CTest K)
include h
theorem one : K F4.one := (h.hp _ _).2 ⟨h.h0, h.h0⟩
theorem app (x y : T) : K (app x y) ↔ K x ∧ K y := by
  induction x with
  | zero => simp [F4.app, h.h0]
  | add u v _ ih => simp only [F4.app, h.ha, ih, and_assoc]
  | _ => cases y <;> simp [F4.app, h.ha, h.h0]
theorem add1 (x : T) : K (add1 x) ↔ K x := by
  unfold F4.add1; split_ifs with h1 h2
  · subst h1; exact ⟨fun _ => h.h0, fun _ => h.one⟩
  · simp [h.ha, h.one]
  · rfl
theorem addI (x : T) : K (addI x) ↔ K x := by
  unfold F4.addI; split_ifs with h1 h2
  · subst h1; exact ⟨fun _ => h.h0, fun _ => h.hI⟩
  · rfl
  · simp [h.ha, h.hI]
theorem strip (g : T) : K (strip g) ↔ K g := by
  unfold F4.strip; split <;> simp [h.ha, h.hI]
theorem Ex : ∀ x : T, lowV x = true → (K (Ex x) ↔ K x)
  | .zero, _ => Iff.rfl
  | .Om, _ => Iff.rfl
  | .psi _ _ _, _ => Iff.rfl
  | .dag _ _, _ => Iff.rfl
  | .dc _ _ _, _ => Iff.rfl
  | .Ib _, _ => Iff.rfl
  | .I, _ => by simp [F4.Ex, h.hp, h.ha, h.h0, h.hI, h.one]
  | .add a b, l => by
    simp only [lowV, Bool.and_eq_true] at l
    show K (F4.app (F4.Ex a) (F4.Ex b)) ↔ _
    rw [h.app, h.ha, Ex a l.1, Ex b l.2]
  | .phi b g, l => by
    cases h' : hasI (.phi b g)
    · rw [Ex_no rfl h']
    · have hb := lowV_phi l h'; subst hb
      have := sz_strip g
      simp only [lowV, Bool.and_eq_true] at l
      rw [Ex_phi h', h.hp, h.hp, h.addI, h.add1, Ex (F4.strip g) (lowV_strip l.2), h.strip]
termination_by x => sizeOf x
decreasing_by all_goals (simp_wf; try omega)
theorem Wa (x : T) (l : lowV x = true) : K (Wa x) ↔ K x := by
  induction x with
  | add a b iha ihb =>
    simp only [lowV, Bool.and_eq_true] at l
    show K (F4.app (F4.Wa a) (F4.Wa b)) ↔ _
    rw [h.app, h.ha, iha l.1, ihb l.2]
  | phi b g _ _ =>
    simp only [lowV, Bool.and_eq_true] at l
    simp only [F4.Wa]; split_ifs with hb
    · subst hb; rw [h.hp, h.hp, h.add1, h.Ex g l.2]
    · rfl
  | I => simp [F4.Wa, h.hp, h.ha, h.h0, h.hI, h.one]
  | _ => exact Iff.rfl
theorem mulI (x : T) : K (mulI x) ↔ K x := by
  induction x with
  | add a b iha ihb => show K (F4.app (F4.mulI a) (F4.mulI b)) ↔ _; rw [h.app, h.ha, iha, ihb]
  | phi b g _ _ =>
    simp only [F4.mulI]; split_ifs with h1 h2 h3
    · subst h1; subst h2; simp [h.hp, h.h0, h.hI]
    · subst h1; rw [h.hp, h.hp, h.addI]
    · rfl
    · simp [h.hp, h.ha, h.h0, h.hI]
  | zero => exact Iff.rfl
  | _ => simp [F4.mulI, h.hp, h.ha, h.h0, h.hI]
theorem expOf (u : T) : K (expOf u) ↔ K u := by
  cases u with
  | phi b x => simp only [F4.expOf]; split_ifs with hb
               · subst hb; simp [h.hp, h.h0]
               · rfl
  | _ => exact Iff.rfl
theorem theta (d X : T) : K (theta d X) ↔ K d ∧ K X := by
  induction d with
  | zero => simp [F4.theta, h.h0]
  | add u v _ ih => simp only [F4.theta, h.hp, h.ha, h.expOf, h.mulI, ih, and_assoc]
  | _ => simp only [F4.theta, h.hp, h.expOf, h.mulI]
theorem sub (a c : T) (hc : K c) : K (sub a c) ↔ K a := by
  induction a generalizing c with
  | add x y _ ih =>
    cases c with
    | add u v =>
      simp only [F4.sub]; split_ifs with e
      · subst e; rw [h.ha] at hc; rw [ih v hc.2, h.ha]; exact ⟨fun q => ⟨hc.1, q⟩, fun q => q.2⟩
      · rfl
    | _ => simp only [F4.sub]; split_ifs with e
           · subst e; rw [h.ha]; exact ⟨fun q => ⟨hc, q⟩, fun q => q.2⟩
           · rfl
  | _ => cases c <;> exact Iff.rfl
theorem oF : ∀ (r : List (T × T)) (c x : T), K c → (∀ p ∈ (c, x) :: r, lowV p.2 = true) →
    (K (oF ((c, x) :: r)) ↔ ∀ p ∈ (c, x) :: r, K p.1 ∧ K p.2) := by
  intro r
  induction r with
  | nil =>
    intro c x hc l
    have w := h.Wa x (l (c, x) (by simp))
    simp only [F4.oF, List.mem_singleton, forall_eq]; rw [w]; exact ⟨fun q => ⟨hc, q⟩, fun q => q.2⟩
  | cons q r ih =>
    obtain ⟨c', x'⟩ := q
    intro c x hc l
    have lx := l (c, x) (by simp)
    have key := h.sub c' c hc
    simp only [F4.oF]
    rw [h.app, h.theta, h.app, h.Wa x lx, key]
    constructor
    · rintro ⟨h1, h2, h3, -⟩ p hp
      rw [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨hc, h1⟩
      · exact (ih c' x' h2 (fun p hp => l p (by simp [List.mem_cons] at hp ⊢; tauto))).1 h3 p hp
    · intro H
      have h2 := (H (c', x') (by simp)).1
      exact ⟨(H (c, x) (by simp)).2, h2, (ih c' x' h2 (fun p hp => l p (by simp [List.mem_cons] at hp ⊢; tauto))).2
        (fun p hp => H p (List.mem_cons_of_mem _ hp)), h.one⟩
theorem code (L : List (T × T)) (l : ∀ p ∈ L, lowV p.2 = true) :
    K (code L) ↔ ∀ p ∈ L, K p.1 ∧ K p.2 := by
  cases L with
  | nil => simp [F4.code, h.h0]
  | cons p r =>
    obtain ⟨c, x⟩ := p
    simp only [F4.code]; split_ifs with c0
    · subst c0; exact h.oF r _ x h.h0 l
    · rw [h.oF _ .zero .zero h.h0 (fun p hp => by
        rw [List.mem_cons] at hp; rcases hp with rfl | hp; exact rfl; exact l p hp)]
      simp [h.h0]
end CTest

/-- K_δ(o(f)) < a  iff  K_δ(fld f) < a. -/
theorem Klt_code (δ a : T) (L : List (T × T)) (l : ∀ p ∈ L, lowV p.2 = true) :
    Klt δ (code L) a = true ↔ ∀ p ∈ L, Klt δ p.1 a = true ∧ Klt δ p.2 a = true :=
  CTest.code (K := fun x => Klt δ x a = true)
    ⟨by rw [Klt.eq_def], by rw [Klt.eq_def], fun x y => by rw [Klt.eq_def]; simp,
      fun x y => by rw [Klt.eq_def]; simp⟩ L l
/-- b ≤ K_δ(o(f))  iff  b ≤ K_δ(fld f). -/
theorem Kge_code (δ b : T) (L : List (T × T)) (l : ∀ p ∈ L, lowV p.2 = true) :
    Kge δ (code L) b = true ↔ ∃ p ∈ L, Kge δ p.1 b = true ∨ Kge δ p.2 b = true := by
  have := CTest.code (K := fun x => ¬ Kge δ x b = true)
    ⟨by rw [Kge.eq_def]; simp, by rw [Kge.eq_def]; simp, fun x y => by rw [Kge.eq_def]; simp,
      fun x y => by rw [Kge.eq_def]; simp⟩ L l
  rw [← not_iff_not, this]; push Not; rfl

/-! ### The two order facts used in F4/InjSyn.lean -/

section
variable [H : HasLC]
include H

theorem vb (M : Nat) : VB M := (stage M).1
theorem hl (M : Nat) : HL M := fun u v a b c d => good c d

theorem II_le_of_hasI (x : T) (h : hasI x = true) : II ≤ ev x := by
  induction x with
  | I => exact ev_I.ge
  | add a b iha ihb =>
    rw [ev_add]
    simp only [hasI, Bool.or_eq_true] at h
    exact h.elim (fun h => (iha h).trans le_self_add) (fun h => (ihb h).trans le_add_self)
  | phi a b iha ihb =>
    rw [ev_phi]
    simp only [hasI, Bool.or_eq_true] at h
    exact h.elim (fun h => (iha h).trans (left_le_veblen _ _)) (fun h => (ihb h).trans (right_le_veblen _ _))
  | _ => cases h

theorem hS : Z2Consistency.F4.HS := by
  intro t h hi
  obtain ⟨-, tO, -⟩ := isOT_add h
  obtain ⟨t0, hl'⟩ := isOT_tail h
  have hII := II_le_of_hasI t hi
  have hlt : ∀ u, isOT u = true → isAP u = true → le u .I = true → u ≠ .I → ev u < II := by
    intro u hu _ hle ne
    unfold le at hle; simp only [Bool.or_eq_true, decide_eq_true_eq] at hle
    exact (good hu isOT_I).1.1 (hle.resolve_left ne) |>.trans_eq ev_I
  cases t with
  | zero => exact absurd rfl t0
  | add u v =>
    by_cases hu : u = .I
    · exact Or.inr ⟨v, by rw [hu]⟩
    obtain ⟨uO, vO, ua, -⟩ := isOT_add tO
    have l := hlt u uO ua hl' hu
    have M := sizeOf (T.add u v)
    have HV := vb (sizeOf (T.add u v))
    have pr := ap_principal HV uO (by sz) ua
    have pos := ev_pos HV uO (by sz) (by rintro rfl; cases ua)
    have e1 := tail_bound HV (SL_of_HL (hl _)) tO le_rfl t0
    exact absurd (e1.trans_le (principal_mul_omega0_le pr (ord_principal II_inacc.aleph0_lt) pos l)) (not_lt.2 hII)
  | _ =>
    left; by_contra hu
    exact absurd (hlt _ tO rfl hl' hu) (not_lt.2 hII)

theorem absorb {b x : T} (hb : isOT b = true) (hx : isOT x = true) (ax : isAP x = true) (h : ev b < ev x)
    (r : O) : ev b + (ev x + r) = ev x + r := by
  rw [← add_assoc, isPrincipal_add_iff_add_left_eq_self.1 (ap_principal (vb _) hx le_rfl ax) _ h]

theorem ev_sub : ∀ a b : T, isOT a = true → isOT b = true → lt b a = true → ev b + ev (sub a b) = ev a := by
  have ap : ∀ a b : T, isOT a = true → isOT b = true → isAP a = true → lt b a = true → ev b + ev a = ev a := by
    intro a b ha hb aa h
    have := absorb hb ha aa ((good hb ha).1.1 h) 0
    rwa [add_zero] at this
  intro a
  induction a with
  | add x y _ ih =>
    intro b ha hb h
    obtain ⟨xO, yO, xa, -⟩ := isOT_add ha
    cases b with
    | zero =>
      have : ¬ x = .zero := by rintro rfl; cases xa
      simp only [sub, this, if_false]; rw [ev_zero]; exact zero_add _
    | add c d =>
      obtain ⟨cO, dO, ca, -⟩ := isOT_add hb
      simp only [sub]; split_ifs with e
      · subst e
        rw [lt.eq_def] at h; simp only [if_true] at h
        rw [ev_add, ev_add]
        rw [add_assoc, ih d yO dO h]
      · have h' : lt c x = true := by
          rw [lt.eq_def] at h; simp only [Ne.symm e, if_false] at h
          rwa [lt_eq_ltAP ca xa]
        have l := (good cO xO).1.1 h'
        have HV := vb (sizeOf (T.add c d) + sizeOf x)
        have pc := ap_principal HV cO (by sz) ca
        have px := ap_principal HV xO (by sz) xa
        have p0 := ev_pos HV cO (by sz) (by rintro rfl; cases ca)
        have t := tail_bound HV (SL_of_HL (hl _)) hb (by sz) (by simp)
        rw [ev_add x y]; exact absorb hb xO xa (t.trans_le (principal_mul_omega0_le pc px p0 l)) _
    | _ =>
      simp only [sub]; split_ifs with e
      · subst e; exact (ev_add _ _).symm
      · rw [lt.eq_def] at h; simp only [Ne.symm e, if_false] at h
        rw [← lt_eq_ltAP rfl xa] at h
        rw [ev_add x y]; exact absorb hb xO xa ((good hb xO).1.1 h) _
  | zero => intro b _ _ h; rw [lt_x_zero] at h; cases h
  | _ => intro b ha hb h; cases b <;> exact ap _ _ ha hb rfl h

theorem hsub : Hsub := by
  intro c a b hc ha hb h1 h2 e
  have e1 := ev_sub a c ha hc h1
  have e2 := ev_sub b c hb hc h2
  rw [e] at e1
  exact (good ha hb).2 (e1.symm.trans e2)
end

/-! ### Terms with finite functions -/

theorem isF_isOT {x : FT} (h : isF x = true) : isOT (tr x) = true := by
  cases x with
  | zero => exact isOT_zero
  | Om => exact isOT_Om
  | I => exact isOT_I
  | nil | pt _ _ _ => simp [isF] at h
  | add _ _ => simp only [isF, Bool.and_eq_true] at h; exact h.2
  | phi _ _ => simp only [isF, Bool.and_eq_true] at h; exact h.1.2
  | dag _ _ => simp only [isF, Bool.and_eq_true] at h; exact h.1.2
  | psi _ _ _ => simp only [isF, Bool.and_eq_true] at h; exact h.1.1.1.2
  | coll _ _ => simp only [isF, Bool.and_eq_true] at h; exact h.1.1.2

/-- Terms not of the form β[ρ/S] lie in no world. -/
theorem isF_wd {x : FT} (h : isF x = true) (n : ∀ r b, x ≠ .coll r b) : wd (tr x) = .zero := by
  cases x with
  | coll r b => exact absurd rfl (n r b)
  | dag i x =>
    simp only [isF, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  | psi p f a =>
    simp only [isF, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2
  | _ => rfl
theorem isF_coll {r b : FT} (h : isF (.coll r b) = true) : isF r = true ∧ isF b = true ∧
    wd (tr (.coll r b)) = tr r ∧ un (tr r) (top (tr r)) (tr (.coll r b)) = tr b ∧ tr r ≠ .zero := by
  simp only [isF, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, h5⟩, -⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h7, h8, by intro e; rw [e] at h5; cases h5⟩

theorem VL_of : ∀ f : FT, isL f = true → funOK (trL f) = true →
    VL (trL f) ∧ ∀ p ∈ trL f, p.2 ≠ .zero := by
  intro f
  induction f with
  | pt c v f _ _ ih =>
    intro h1 h2
    simp only [isL, Bool.and_eq_true] at h1
    simp only [trL, funOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h2
    obtain ⟨⟨⟨⟨-, v0⟩, vl⟩, h3⟩, h4⟩ := h2
    obtain ⟨i1, i2⟩ := ih h1.2 h3
    refine ⟨?_, ?_⟩
    · simp only [trL]
      refine ⟨isF_isOT h1.1.1, isF_isOT h1.1.2, vl, i1, ?_⟩
      cases e : trL f with
      | nil => trivial
      | cons p r =>
        rw [e] at h4 i2
        exact ⟨h4, i2 p (by simp)⟩
    · intro p hp
      simp only [trL, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact v0
      · exact i2 p hp
  | _ => intro _ _; exact ⟨trivial, by simp [trL]⟩

section
variable [H : HasLC]
include H
/-- **Coding is injective on valid terms.** -/
theorem tr_inj_aux : ∀ x : FT, (∀ y, isF x = true → isF y = true → tr x = tr y → x = y) ∧
    (∀ g, isL x = true → isL g = true → trL x = trL g → x = g) := by
  have mix : ∀ {x : FT} {r b : FT}, isF x = true → isF (.coll r b) = true → (∀ r b, x ≠ .coll r b) →
      tr x ≠ tr (.coll r b) := by
    intro x r b hx hy n e
    obtain ⟨-, -, h3, -, h5⟩ := isF_coll hy
    rw [← e, isF_wd hx n] at h3; exact h5 h3.symm
  intro x
  induction x with
  | coll r b ihr ihb =>
    refine ⟨fun y hx hy e => ?_, fun g h => by simp [isL] at h⟩
    by_cases c : ∃ r' b', y = .coll r' b'
    · obtain ⟨r', b', rfl⟩ := c
      obtain ⟨x1, x2, x3, x4, -⟩ := isF_coll hx
      obtain ⟨y1, y2, y3, y4, -⟩ := isF_coll hy
      have er : tr r = tr r' := by rw [← x3, ← y3, e]
      have eb : tr b = tr b' := by rw [← x4, ← y4, er, e]
      rw [ihr.1 r' x1 y1 er, ihb.1 b' x2 y2 eb]
    · exact absurd e.symm (mix hy hx (fun r b h => c ⟨r, b, h⟩))
  | psi p f a ihp ihf iha =>
    refine ⟨fun y hx hy e => ?_, fun g h => by simp [isL] at h⟩
    cases y with
    | coll r' b' => exact absurd e (mix hx hy (by simp))
    | psi p' f' a' =>
      simp only [isF, Bool.and_eq_true] at hx hy
      obtain ⟨⟨⟨⟨⟨⟨x1, x2⟩, x3⟩, -⟩, x5⟩, -⟩, -⟩ := hx
      obtain ⟨⟨⟨⟨⟨⟨y1, y2⟩, y3⟩, -⟩, y5⟩, -⟩, -⟩ := hy
      simp only [tr, T.psi.injEq] at e
      obtain ⟨v1, v2⟩ := VL_of f x2 x5
      obtain ⟨w1, w2⟩ := VL_of f' y2 y5
      rw [ihp.1 p' x1 y1 e.1, iha.1 a' x3 y3 e.2.2, ihf.2 f' x2 y2 (code_inj hS hsub v1 w1 v2 w2 e.2.1)]
    | nil | pt _ _ _ => simp [isF] at hy
    | _ => simp [tr] at e
  | pt c v f ihc ihv ihf =>
    refine ⟨fun y h => by simp [isF] at h, fun g hx hg e => ?_⟩
    cases g with
    | pt c' v' f' =>
      simp only [isL, Bool.and_eq_true] at hx hg
      simp only [trL, List.cons.injEq, Prod.mk.injEq] at e
      rw [ihc.1 c' hx.1.1 hg.1.1 e.1.1, ihv.1 v' hx.1.2 hg.1.2 e.1.2, ihf.2 f' hx.2 hg.2 e.2]
    | nil => simp [trL] at e
    | _ => simp [isL] at hg
  | nil =>
    refine ⟨fun y h => by simp [isF] at h, fun g hx hg e => ?_⟩
    cases g with
    | nil => rfl
    | pt _ _ _ => simp [trL] at e
    | _ => simp [isL] at hg
  | add a b iha ihb =>
    refine ⟨fun y hx hy e => ?_, fun g h => by simp [isL] at h⟩
    cases y with
    | coll r' b' => exact absurd e (mix hx hy (by simp))
    | add a' b' =>
      simp only [isF, Bool.and_eq_true] at hx hy
      simp only [tr, T.add.injEq] at e
      rw [iha.1 a' hx.1.1 hy.1.1 e.1, ihb.1 b' hx.1.2 hy.1.2 e.2]
    | nil | pt _ _ _ => simp [isF] at hy
    | _ => simp [tr] at e
  | phi a b iha ihb =>
    refine ⟨fun y hx hy e => ?_, fun g h => by simp [isL] at h⟩
    cases y with
    | coll r' b' => exact absurd e (mix hx hy (by simp))
    | phi a' b' =>
      simp only [isF, Bool.and_eq_true] at hx hy
      simp only [tr, T.phi.injEq] at e
      rw [iha.1 a' hx.1.1.1 hy.1.1.1 e.1, ihb.1 b' hx.1.1.2 hy.1.1.2 e.2]
    | nil | pt _ _ _ => simp [isF] at hy
    | _ => simp [tr] at e
  | dag i a iha =>
    refine ⟨fun y hx hy e => ?_, fun g h => by simp [isL] at h⟩
    cases y with
    | coll r' b' => exact absurd e (mix hx hy (by simp))
    | dag i' a' =>
      simp only [isF, Bool.and_eq_true] at hx hy
      simp only [tr, T.dag.injEq] at e
      rw [e.1, iha.1 a' hx.1.1 hy.1.1 e.2]
    | nil | pt _ _ _ => simp [isF] at hy
    | _ => simp [tr] at e
  | _ =>
    refine ⟨fun y hx hy e => ?_, fun g h => by simp [isL] at h⟩
    cases y with
    | coll r' b' => exact absurd e (mix hx hy (by simp))
    | nil | pt _ _ _ => simp [isF] at hy
    | _ => first | rfl | simp [tr] at e
theorem tr_inj {x y : FT} (hx : isF x = true) (hy : isF y = true) (e : tr x = tr y) : x = y :=
  (tr_inj_aux x).1 y hx hy e
end

/-- **Lemma 3.37 for all N at once** under `LC`: terms 0, Ω, 𝕀, +, φ, x^{†i}, ψ^f_π(a) with
    π ∈ {Ω, 𝕀} ∪ SSt ∪ Ψ and f any finite function, and β[ρ/S] with ρ ≺ S < β ∈ M_ρ, where β may
    be collapsed itself (Def. 3.31).  Collapsed terms are compared by the repaired Def. 3.34
    (Finding 3), functions by o(f) (Finding 5), 3.31.3–4 use the repaired K-test (Finding 4).
    `isF` admits every step with o(g) < o(f) in 3.31.6 and does not impose (11). -/
theorem lemma337_F4 (h : LC) :
    (∀ x, ltF x x = false) ∧
    (∀ x y, isF x = true → isF y = true → ltF x y = true → ltF y x = false) ∧
    (∀ x y z, isF x = true → isF y = true → isF z = true →
        ltF x y = true → ltF y z = true → ltF x z = true) ∧
    (∀ x y, isF x = true → isF y = true → ltF x y = true ∨ x = y ∨ ltF y x = true) ∧
    (∀ x y, isF x = true → isF y = true → (ltF x y = true ↔ ev (tr x) < ev (tr y))) := by
  haveI : HasLC := ⟨h⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := lemma337_coded h
  refine ⟨fun x => a1 _, fun x y hx hy => a2 _ _ (isF_isOT hx) (isF_isOT hy),
    fun x y z hx hy hz => a3 _ _ _ (isF_isOT hx) (isF_isOT hy) (isF_isOT hz), fun x y hx hy => ?_,
    fun x y hx hy => a5 _ _ (isF_isOT hx) (isF_isOT hy)⟩
  exact (a4 _ _ (isF_isOT hx) (isF_isOT hy)).imp id (Or.imp (tr_inj hx hy) id)

/-- OT(𝕀_N): valid terms all of whose †-indices are ≤ N.  Membership is computable. -/
def OTN (N : ℕ) : Type := {x : FT // (isF x && inN N x) = true}
instance (N : ℕ) : DecidableEq (OTN N) := inferInstanceAs (DecidableEq {x : FT // _})
def OTN.lt {N : ℕ} (x y : OTN N) : Prop := ltF x.1 y.1 = true
instance (N : ℕ) : DecidableRel (OTN.lt (N := N)) := fun x y => inferInstanceAs (Decidable (_ = true))

/-- **Lemma 3.37**: (OT(𝕀_N), <) is a linear order, for every N; `<`, `=` and membership are
    computed by terminating Lean functions.  Under `LC`; with the repairs listed above. -/
theorem lemma337 (h : LC) (N : ℕ) : IsStrictTotalOrder (OTN N) OTN.lt := by
  obtain ⟨a1, -, a3, a4, -⟩ := lemma337_F4 h
  have v : ∀ x : OTN N, isF x.1 = true := fun x => ((Bool.and_eq_true _ _).mp x.2).1
  exact
    { trichotomous := fun x y h1 h2 => by
        rcases a4 x.1 y.1 (v x) (v y) with q | q | q
        · exact absurd q h1
        · exact Subtype.ext q
        · exact absurd q h2
      irrefl := fun x q => by simp [OTN.lt, a1] at q
      trans := fun x y z => a3 _ _ _ (v x) (v y) (v z) }

/-- Well-foundedness, through the ordinal values (Lean's metatheory + `LC`; not Arai's proof). -/
theorem OTN_wf (h : LC) (N : ℕ) : WellFounded (OTN.lt (N := N)) :=
  Subrelation.wf (fun {a b} q => ((lemma337_F4 h).2.2.2.2 _ _ ((Bool.and_eq_true _ _).mp a.2).1 ((Bool.and_eq_true _ _).mp b.2).1).1 q)
    (InvImage.wf (fun x : OTN N => ev (tr x.1)) Ordinal.lt_wf)

#print axioms lemma337_F4
#print axioms lemma337
#print axioms OTN_wf
#print axioms Klt_code
#print axioms Kge_code
end Z2Consistency.F4.Sem
