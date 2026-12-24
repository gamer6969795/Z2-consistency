/-
  F4/Step.lean
  ============
  The step condition of Def. 3.31.6 implies o(g) < o(f) on terms: `step_code_lt`.

  `nf x` is the base-𝕀 normal form (Def. 3.1) of the ordinal denoted by a value x of a finite
  function; `W II true` is that ordinal, `W II false` is ω·a_𝕀(x) (Def. 6.1.1 with digits kept).
  `ev_oF`: the term `code f` denotes o(f) of Def. 6.1.2.  With `Fix/General.lean` (Lemma 6.2) this
  gives: if g arises from f by a step of Def. 3.31.6, then `lt (code g) (code f)`, which is the
  condition used in `isOT` / `isF`.
-/
import Z2Consistency.F4.Inj
import Z2Consistency.F4.StepArith

namespace Z2Consistency.F4.Sem
set_option linter.all false
open Cardinal Ordinal Z2Consistency.F4
open Z2Consistency.F2.Sem
open Z2Consistency.F3.Sem (Crt nx lt_nx nx_reg nx_le sm sm_eq sm_spec sm_lt Col reg_crt crt_ord crt_fix veb_prin sum_not_prin Crt.prin)
open Z2Consistency.Sem (zero_lt_II O Om II II_inacc principal_mul_omega0 principal_mul_omega0_le ord_principal)
open Z2Consistency.Fix (Q tT gl StepP BelowP)
open Z2Consistency.Fix.G (W Mo dig mon plus)

/-! ### Λ = 𝕀 -/

theorem II_pr : IsPrincipal (· + ·) II := ord_principal II_inacc.aleph0_lt
theorem om_II : ω ^ II = II := by
  have := F3.Sem.crt_fix (reg_crt II_reg) (c := 0) zero_lt_II
  rw [veblen_zero_apply] at this
  exact le_antisymm this (right_le_opow _ one_lt_omega0)
theorem II_lim : Order.IsSuccLimit II := by
  rw [← om_II]; exact isSuccLimit_opow_left isSuccLimit_omega0 zero_lt_II.ne'
theorem II_scr : Fix.SCr II := fun k hk =>
  le_antisymm (crt_fix (reg_crt II_reg) hk) (right_le_veblen _ _)
theorem om_lt_II : ω < II := by
  have h := (reg_crt II_reg).2
  have h1 : (1 : O) < II := by have := (h 0 zero_lt_II 0 zero_lt_II).2; simpa using this
  have := (h 0 zero_lt_II 1 h1).2; simpa using this
theorem II_mul_om (x : O) : II * ω ^ x = ω ^ (II + x) := by rw [opow_add, om_II]
theorem om_mul (x : O) : ω * ω ^ x = ω ^ (1 + x) := by rw [opow_add, opow_one]

theorem ev_phi0 (g : T) : ev (.phi .zero g) = ω ^ ev g := by rw [ev_phi, ev_zero, veblen_zero_apply]
theorem ev_one : ev one = 1 := by rw [one, ev_phi0, ev_zero, opow_zero]
theorem ev_app (a b : T) : ev (app a b) = ev a + ev b := by
  induction a with
  | zero => rw [ev_zero, zero_add]; rfl
  | add u v _ ih => show ev (.add u (app v b)) = _; rw [ev_add, ev_add, ih, add_assoc]
  | _ => cases b with
    | zero => rw [ev_zero, add_zero]; rfl
    | _ => exact ev_add _ _

/-! ### Terms on which 1 + ·, 𝕀 + · and 𝕀 · · are computed correctly -/

structure GC (u : T) : Prop where
  ap : isAP u = true
  pos : 0 < ev u
  om : u = one ∨ ω ≤ ev u
  hi : hasI u = true → u = .I ∨ II * ω ≤ ev u
  mu : ev (mulI u) = II * ev u
def GS (x : T) : Prop := Ok x ∧ ∀ u ∈ cs x, GC u

theorem GS_zero : GS .zero := ⟨trivial, by simp [cs]⟩
theorem GS_app {a b : T} (ha : GS a) (hb : GS b) : GS (app a b) := by
  refine ⟨Ok_app ha.1 hb.1, fun u hu => ?_⟩
  rw [cs_app, List.mem_append] at hu; exact hu.elim (ha.2 u) (hb.2 u)
theorem GS_ap {u : T} (h : GC u) : GS u := by
  refine ⟨Ok_ap h.ap, fun v hv => ?_⟩
  rw [cs_ap h.ap, List.mem_singleton] at hv; subst hv; exact h
theorem GS_cons {u x : T} (hu : GC u) (hx : GS x) (h0 : x ≠ .zero) : GS (.add u x) := by
  refine ⟨⟨hu.ap, hx.1, h0⟩, fun v hv => ?_⟩
  simp only [cs, List.mem_cons] at hv; rcases hv with rfl | hv
  · exact hu
  · exact hx.2 v hv
theorem head_mem {x : T} (h0 : x ≠ .zero) : head x ∈ cs x := by cases x <;> simp_all [head, cs]
theorem ev_head (x : T) : ∃ r, ev x = ev (head x) + r := by
  cases x with
  | add a b => exact ⟨ev b, ev_add a b⟩
  | _ => exact ⟨0, (add_zero _).symm⟩
theorem GS_pos {x : T} (h : GS x) (h0 : x ≠ .zero) : 0 < ev x := by
  obtain ⟨r, e⟩ := ev_head x
  rw [e]; exact (h.2 _ (head_mem h0)).pos.trans_le le_self_add

theorem abs_om {y : O} (h : ω ≤ y) : 1 + y = y := by
  obtain ⟨t, rfl⟩ := exists_add_of_le h
  rw [← add_assoc]; congr 1
  exact isPrincipal_add_iff_add_left_eq_self.1 isPrincipal_add_omega0 1 one_lt_omega0
theorem abs_II {y : O} (h : II * ω ≤ y) : II + y = y := by
  obtain ⟨t, rfl⟩ := exists_add_of_le h
  rw [← add_assoc]; congr 1
  have : II * (1 + ω) = II + II * ω := by rw [mul_add, mul_one]
  rw [← this, abs_om le_rfl]
theorem II_mul_om' : II * ω = ω ^ (II + 1) := by rw [← II_mul_om, opow_one]

theorem ev_add1 {x : T} (h : GS x) : ev (add1 x) = 1 + ev x := by
  unfold add1; split_ifs with h1 h2
  · subst h1; rw [ev_one, ev_zero, add_zero]
  · rw [ev_add, ev_one]
  · obtain ⟨r, e⟩ := ev_head x
    rw [e, ← add_assoc, abs_om ((h.2 _ (head_mem h1)).om.resolve_left h2)]
/-- The condition under which `addI` is right. -/
def AI (x : T) : Prop := x ≠ .zero → hasI (head x) = true → head x = .I ∨ II * ω ≤ ev (head x)
theorem GS.ai {x : T} (h : GS x) : AI x := fun h0 => (h.2 _ (head_mem h0)).hi
theorem ev_addI {x : T} (h : AI x) : ev (addI x) = II + ev x := by
  unfold addI; split_ifs with h1 h2
  · subst h1; rw [ev_I, ev_zero, add_zero]
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h2
    obtain ⟨r, e⟩ := ev_head x
    rw [e, ← add_assoc, abs_II ((h h1 h2.1).resolve_left h2.2)]
  · rw [ev_add, ev_I]
theorem ev_mulI {x : T} (h : GS x) : ev (mulI x) = II * ev x := by
  induction x with
  | zero => simp [mulI, ev_zero]
  | add a b _ ih =>
    show ev (app (mulI a) (mulI b)) = _
    rw [ev_app, (h.2 a (by simp [cs])).mu, ih ⟨h.1.2.1, fun u hu => h.2 u (by simp [cs, hu])⟩, ev_add, mul_add]
  | _ => exact (h.2 _ (by simp [cs])).mu

theorem gc_one : GC one := by
  refine ⟨rfl, by rw [ev_one]; exact zero_lt_one, Or.inl rfl, fun h => by simp [one, hasI] at h, ?_⟩
  show ev .I = _; rw [ev_one, ev_I, mul_one]
theorem GS_one : GS one := GS_ap gc_one
theorem gc_I : GC .I := by
  refine ⟨rfl, by rw [ev_I]; exact zero_lt_II, Or.inr (by rw [ev_I]; exact om_lt_II.le), fun _ => Or.inl rfl, ?_⟩
  show ev (.phi .zero (.add .I .I)) = _
  rw [ev_phi0, ev_add, ev_I, opow_add, om_II]
/-- ω^g. -/
theorem gc_phi0 {g : T} (ha : AI g) (h1 : g ≠ .zero) (h2 : 1 ≤ ev g) (h3 : hasI g = true → II + 1 ≤ ev g) :
    GC (.phi .zero g) := by
  have e := ev_phi0 g
  refine ⟨rfl, by rw [e]; exact opow_pos _ omega0_pos, Or.inr ?_, fun h => Or.inr ?_, ?_⟩
  · rw [e]; conv_lhs => rw [← opow_one ω]
    exact opow_le_opow_right omega0_pos h2
  · rw [e, II_mul_om']; exact opow_le_opow_right omega0_pos (h3 (by simpa [hasI] using h))
  · have : mulI (.phi .zero g) = .phi .zero (addI g) := by simp [mulI, h1]
    rw [this, ev_phi0, ev_addI ha, e, II_mul_om]
/-- φ_b(g), b ≠ 0. -/
theorem gc_phib {b g : T} (hb : b ≠ .zero) (hb0 : 0 < ev b) (h1 : hasI (.phi b g) = true → II < ev (.phi b g)) :
    GC (.phi b g) := by
  have fx : ω ^ ev (.phi b g) = ev (.phi b g) := by
    rw [ev_phi]; have := veblen_veblen_of_lt hb0 (ev g); rwa [veblen_zero_apply] at this
  have pos : 0 < ev (.phi b g) := by rw [ev_phi]; exact veblen_pos
  have pr : IsPrincipal (· + ·) (ev (.phi b g)) := by rw [← fx]; exact isPrincipal_add_omega0_opow _
  refine ⟨rfl, pos, Or.inr ?_, fun h => Or.inr ?_, ?_⟩
  · rw [← fx]; conv_lhs => rw [← opow_one ω]
    exact opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 pos)
  · rw [← fx, II_mul_om']; exact opow_le_opow_right omega0_pos (Order.add_one_le_of_lt (h1 h))
  · by_cases h : hasI (.phi b g) = true
    · have : mulI (.phi b g) = .phi b g := by simp only [mulI, hb, if_false, h, if_true]
      rw [this]; conv_rhs => rw [← fx, II_mul_om, isPrincipal_add_iff_add_left_eq_self.1 pr _ (h1 h), fx]
    · have : mulI (.phi b g) = .phi .zero (.add .I (.phi b g)) := by simp only [mulI, hb, if_false, h]; rfl
      rw [this, ev_phi0, ev_add, ev_I, ← II_mul_om, fx]

section
variable [H : HasLC]
include H

theorem crt_om {z : O} (h : Crt z) : ω ^ z = z := by
  have := crt_fix h (c := 0) h.1
  rw [veblen_zero_apply] at this
  exact le_antisymm this (right_le_opow _ one_lt_omega0)
theorem crt_ge {z : O} (h : Crt z) : ω ≤ z := by
  rw [← crt_om h]; conv_lhs => rw [← opow_one ω]
  exact opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 h.1)
theorem ev_sc {x : T} (h : isOT x = true) (s : isSC x = true) : Crt (ev x) := sc_crt (vb _) h le_rfl s
theorem pos' {x : T} (h : isOT x = true) (h0 : x ≠ .zero) : 0 < ev x := ev_pos (vb _) h le_rfl h0

theorem lt_II_of {x : T} (h : isOT x = true) (hi : hasI x = false) : ev x < II := by
  induction x with
  | zero => rw [ev_zero]; exact zero_lt_II
  | add a b ia ib =>
    simp only [hasI, Bool.or_eq_false_iff] at hi
    rw [ev_add]; exact ((reg_crt II_reg).2 _ (ia (isOT_add' h).1 hi.1) _ (ib (isOT_add' h).2 hi.2)).1
  | phi a b ia ib =>
    simp only [hasI, Bool.or_eq_false_iff] at hi
    rw [ev_phi]; exact ((reg_crt II_reg).2 _ (ia (isOT_phi' h).1 hi.1) _ (ib (isOT_phi' h).2 hi.2)).2
  | I => cases hi
  | _ =>
    refine ((good h isOT_I).1.1 ?_).trans_eq ev_I
    rw [lt.eq_def]; simp only [reduceCtorEq, if_false]; rw [ltAP.eq_def]; simp only []
    rw [ltSC.eq_def]; simp

theorem gc_sc {x : T} (h : isOT x = true) (s : isSC x = true) (h0 : x ≠ .I) : GC x := by
  have c := ev_sc h s
  have hn : hasI x = false := by cases x <;> simp_all [isSC, hasI]
  refine ⟨by cases x <;> simp_all [isSC, isAP], c.1, Or.inr (crt_ge c), fun hh => by (rw [hn] at hh; cases hh), ?_⟩
  have : mulI x = .phi .zero (.add .I x) := by cases x <;> simp_all [isSC, mulI]
  rw [this, ev_phi0, ev_add, ev_I, ← II_mul_om, crt_om c]

/-- ω^g valid with 𝕀 in g: g = 𝕀 + strip g. -/
theorem strip_ev {g : T} (h : isOT g = true) (h' : isOT (.phi .zero g) = true) (hi : hasI g = true) :
    ev g = II + ev (strip g) ∧ strip g ≠ .zero := by
  have sn := strip_zero h hi
  refine ⟨?_, sn⟩
  by_cases hg : ∃ t, g = .add .I t
  · obtain ⟨t, rfl⟩ := hg; rw [ev_add, ev_I]; rfl
  have es : strip g = g := by unfold strip; split <;> simp_all
  rw [es]
  have g0 : g ≠ .zero := by rintro rfl; cases hi
  have hh : isOT (head g) = true := by
    cases g with
    | add a b => exact (isOT_add' h).1
    | _ => exact h
  have ha : isAP (head g) = true := by
    cases g with
    | zero => exact absurd rfl g0
    | add a b => exact (Ok_of h).1
    | _ => rfl
  have pr := ap_principal (vb _) hh le_rfl ha
  have hp := pos' hh (by intro e; rw [e] at ha; cases ha)
  have hII := II_le_of_hasI g hi
  have tb := tail_bound (vb _) (SL_of_HL (hl _)) h le_rfl g0
  have l1 : II ≤ ev (head g) := by
    by_contra hc; push Not at hc
    exact absurd (tb.trans_le (principal_mul_omega0_le pr (ord_principal II_inacc.aleph0_lt) hp hc)) hII.not_gt
  have ne : ev (head g) ≠ II := by
    intro e
    have e' : head g = .I := (good hh isOT_I).2 (e.trans ev_I.symm)
    cases g with
    | add a b => exact hg ⟨b, by simp only [head] at e'; rw [e']⟩
    | I =>
      have := (good1_of h' rfl).2 _ rfl
      cases this.1
    | zero => exact absurd rfl g0
    | _ => simp [head] at e'
  obtain ⟨r, e⟩ := ev_head g
  rw [e, ← add_assoc, isPrincipal_add_iff_add_left_eq_self.1 pr _ (lt_of_le_of_ne l1 (Ne.symm ne))]

/-! ### Normal forms of values -/

def Z0 : Fix.G → Prop
  | .o => True
  | .c b x _ r => b = 0 ∧ Z0 x ∧ Z0 r
omit H in
theorem Z0_plus : ∀ a b : Fix.G, Z0 a → Z0 b → Z0 (plus II a b)
  | .o, b, _, h => by simpa [plus] using h
  | .c .., .o, h, _ => by simpa [plus] using h
  | .c b x n r, .c b' x' n' r', h, h' => by
    simp only [plus]; split_ifs
    · exact h'
    · exact ⟨h.1, h.2.1, h'.2.2⟩
    · exact ⟨h.1, h.2.1, Z0_plus r _ h.2.2 h'⟩

omit H in
/-- Λ^ζ·n as a normal form. -/
theorem NF_c {ζ : Fix.G} {n : O} (h : Fix.G.NF II ζ) (z : Z0 ζ) (h0 : n ≠ 0) (h1 : n < II) :
    Fix.G.NF II (.c 0 ζ n .o) ∧ Z0 (.c 0 ζ n .o) := by
  refine ⟨⟨h, trivial, h0, by rwa [om_II], trivial, fun h => absurd rfl h, ?_⟩, rfl, z, trivial⟩
  rintro b' x' rfl; exact z.1.le
omit H in
/-- The two values of Λ^ζ·ω^r. -/
theorem W_c (ζ : Fix.G) (r : O) (h : ζ ≠ .o → 0 < W II false ζ) :
    W II true (.c 0 ζ (ω ^ r) .o) = ω ^ (II * W II true ζ + r) ∧
    W II false (.c 0 ζ (ω ^ r) .o) = ω ^ (1 + (II * W II false ζ + r)) := by
  have m : ∀ z, Mo II 0 z = ω ^ (II * z) := fun z => by rw [Mo, veblen_zero_apply]
  constructor
  · simp only [W, m, add_zero, opow_add]; congr 1
    cases ζ <;> simp [dig]
  · simp only [W, m, add_zero]
    cases ζ with
    | o => simp only [dig, W, mul_zero, opow_zero, one_mul, zero_add, om_mul]; simp [om_mul]
    | c b x n s =>
      have p := h (by simp)
      have : ω ≤ II * W II false (.c b x n s) := om_lt_II.le.trans (le_mul_of_one_le_right zero_le (Order.one_le_iff_pos.2 p))
      rw [← add_assoc, abs_om this, opow_add]; simp only [dig, W]

/-- Exponents: y = 𝕀·ζ + r, and `Ex` replaces ζ by ω·a(ζ). -/
def XR (y : T) (ζ : Fix.G) (r : O) : Prop :=
  Fix.G.NF II ζ ∧ Z0 ζ ∧ r < II ∧ ev y = II * W II true ζ + r ∧ ev (Ex y) = II * W II false ζ + r
/-- Good sums without a component 𝕀. -/
def GX (x : T) : Prop := GS x ∧ ∀ u ∈ cs x, u ≠ .I
omit H in
theorem GX.big {x : T} (h : GX x) (hi : hasI x = true) : II * ω ≤ ev x := by
  obtain ⟨⟨-, h1⟩, h2⟩ := h
  induction x with
  | add a b _ ih =>
    simp only [hasI, Bool.or_eq_true] at hi
    rw [ev_add]
    rcases hi with hi | hi
    · exact (((h1 a (by simp [cs])).hi hi).resolve_left (h2 a (by simp [cs]))).trans le_self_add
    · exact (ih hi (fun u hu => h2 u (by simp [cs, hu])) (fun u hu => h1 u (by simp [cs, hu]))).trans le_add_self
  | zero => cases hi
  | _ => exact ((h1 _ (by simp [cs])).hi hi).resolve_left (h2 _ (by simp [cs]))
omit H in
theorem GS_add1 {x : T} (h : GS x) : GS (add1 x) := by
  unfold add1; split_ifs with h1 h2
  · exact GS_one
  · exact GS_cons gc_one h h1
  · exact h
omit H in
theorem GS_addI {x : T} (h : GS x) : GS (addI x) := by
  unfold addI; split_ifs with h1 h2
  · exact GS_ap gc_I
  · exact h
  · exact GS_cons gc_I h h1
omit H in
theorem GX_add1 {x : T} (h : GX x) : GX (add1 x) := by
  refine ⟨GS_add1 h.1, ?_⟩
  unfold add1; split_ifs with h1 h2
  · simp [one, cs]
  · intro u hu; simp only [cs, List.mem_cons] at hu
    rcases hu with rfl | hu
    · simp [one]
    · exact h.2 u hu
  · exact h.2
omit H in
theorem gt_one {x : O} (h : II * ω ≤ x) : II + 1 ≤ x := by
  rw [← abs_II h]; gcongr
  have : 0 < II * ω := mul_pos zero_lt_II omega0_pos
  exact Order.one_le_iff_pos.2 (this.trans_le h)
omit H in
theorem gc_exp {x : T} (h : GX x) : GC (.phi .zero (add1 x)) := by
  have g := GX_add1 h
  exact gc_phi0 g.1.ai (add1_ne x) (by rw [ev_add1 h.1]; exact le_self_add) (fun hi => gt_one (g.big hi))
omit H in
theorem gc_exp' {x : T} (h : GX x) : GC (.phi .zero (addI (add1 x))) := by
  have g := GX_add1 h
  have e : ev (addI (add1 x)) = II + (1 + ev x) := by rw [ev_addI g.1.ai, ev_add1 h.1]
  have l : II + 1 ≤ ev (addI (add1 x)) := by rw [e, ← add_assoc]; exact le_self_add
  exact gc_phi0 (GS_addI g.1).ai (addI_ne _) (le_add_self.trans l) (fun _ => l)

omit H in
theorem Wf_pos {ζ : Fix.G} (h : Fix.G.NF II ζ) (h0 : ζ ≠ .o) : 0 < W II false ζ := Fix.G.W_pos h h0

theorem xr : ∀ n, ∀ y : T, sizeOf y ≤ n → isOT y = true → lowV y = true → (∃ ζ r, XR y ζ r) ∧ GX (Ex y) := by
  intro n
  induction n with
  | zero => intro y h; have := sizeOf_pos y; omega
  | succ n ih =>
  intro y hn hy ly
  have low : ∀ {v : T}, isOT v = true → isAP v = true → hasI v = false → GC v → (∃ ζ r, XR v ζ r) ∧ GX (Ex v) := by
    intro v hv av hi gc
    have e := Ex_no av hi
    refine ⟨⟨.o, ev v, trivial, trivial, lt_II_of hv hi, by simp [W], by rw [e]; simp [W]⟩, ?_⟩
    rw [e]; refine ⟨GS_ap gc, fun u hu => ?_⟩
    rw [cs_ap av, List.mem_singleton] at hu; rintro rfl; subst hu; cases hi
  cases y with
  | zero => exact ⟨⟨.o, 0, trivial, trivial, zero_lt_II, by simp [W, ev_zero], by simp [W, Ex, ev_zero]⟩, GS_zero, by simp [Ex, cs]⟩
  | add a b =>
    simp only [lowV, Bool.and_eq_true] at ly
    obtain ⟨⟨ζ1, r1, p1, p2, p3, p4, p5⟩, g1⟩ := ih a (by simp at hn; omega) (isOT_add' hy).1 ly.1
    obtain ⟨⟨ζ2, r2, q1, q2, q3, q4, q5⟩, g2⟩ := ih b (by simp at hn; omega) (isOT_add' hy).2 ly.2
    refine ⟨?_, GS_app g1.1 g2.1, fun u hu => ?_⟩
    · have ee : ev (Ex (.add a b)) = ev (Ex a) + ev (Ex b) := ev_app _ _
      by_cases h2 : ζ2 = .o
      · subst h2
        refine ⟨ζ1, r1 + r2, p1, p2, ((reg_crt II_reg).2 _ p3 _ q3).1, ?_, ?_⟩
        · rw [ev_add, p4, q4]; simp [W, add_assoc]
        · rw [ee, p5, q5]; simp [W, add_assoc]
      · obtain ⟨n1, n2, -⟩ := Fix.plus_spec' (by exact II_lim) ζ1 ζ2 p1 q1
        have ab : ∀ k, 0 < W II k ζ2 → r1 + II * W II k ζ2 = II * W II k ζ2 := by
          intro k hk
          obtain ⟨t, ht⟩ := exists_add_of_le (Order.one_le_iff_pos.2 hk)
          rw [ht, mul_add, mul_one, ← add_assoc,
            isPrincipal_add_iff_add_left_eq_self.1 II_pr _ p3]
        refine ⟨plus II ζ1 ζ2, r2, n1, Z0_plus _ _ p2 q2, q3, ?_, ?_⟩
        · rw [ev_add, p4, q4, n2, mul_add, add_assoc, ← add_assoc r1, ab _ (Fix.G.W_pos q1 h2), add_assoc]
        · rw [ee, p5, q5, n2, mul_add, add_assoc, ← add_assoc r1, ab _ (Wf_pos q1 h2), add_assoc]
    · have hu : u ∈ cs (app (Ex a) (Ex b)) := hu
      rw [cs_app, List.mem_append] at hu; exact hu.elim (g1.2 u) (g2.2 u)
  | I =>
    have o1 := NF_c (ζ := .o) (n := 1) trivial trivial one_ne_zero (one_lt_omega0.trans om_lt_II)
    refine ⟨⟨_, 0, o1.1, o1.2, zero_lt_II, ?_, ?_⟩, ?_⟩
    · simp [W, Mo, dig, ev_I]
    · show ev (.phi .zero (.add .I one)) = _
      rw [ev_phi0, ev_add, ev_I, ev_one, ← II_mul_om']; simp [W, Mo, dig]
    · have : GC (.phi .zero (.add .I one)) := by
        have e : ev (.add .I one) = II + 1 := by rw [ev_add, ev_I, ev_one]
        exact gc_phi0 (GS_cons gc_I GS_one (by simp [one])).ai (by simp) (by rw [e]; exact le_add_self) (fun _ => e.ge)
      exact ⟨GS_ap this, by intro u hu; simp only [Ex, cs, List.mem_singleton] at hu; subst hu; simp⟩
  | phi b g =>
    by_cases hi : hasI (.phi b g) = true
    · have b0 := lowV_phi ly hi; subst b0
      have gO := (isOT_phi' hy).2
      have hg : hasI g = true := by simpa [hasI] using hi
      have lg : lowV g = true := by simp only [lowV, Bool.and_eq_true] at ly; exact ly.2
      obtain ⟨sg, s0⟩ := strip_ev gO hy hg
      obtain ⟨⟨ζ, r, p1, p2, p3, p4, p5⟩, gx⟩ := ih (strip g) (by have := sz_strip g; simp at hn; omega) (isOT_strip gO) (lowV_strip lg)
      have rI : ω ^ r < II := by conv_rhs => rw [← om_II]
                                 exact (opow_lt_opow_iff_right one_lt_omega0).2 p3
      obtain ⟨n1, n2⟩ := NF_c p1 p2 (opow_pos r omega0_pos).ne' rI
      obtain ⟨w1, w2⟩ := W_c ζ r (Wf_pos p1)
      rw [Ex_phi hi]
      refine ⟨⟨_, 0, n1, n2, zero_lt_II, ?_, ?_⟩, GS_ap (gc_exp' gx), ?_⟩
      · rw [w1, ev_phi0, sg, p4, add_zero, II_mul_om]
      · rw [Ex_phi hi, w2, ev_phi0, ev_addI (GX_add1 gx).1.ai, ev_add1 gx.1, p5, add_zero, II_mul_om]
      · intro u hu; simp only [cs, List.mem_singleton] at hu; subst hu; simp
    · have hi : hasI (.phi b g) = false := by simpa using hi
      refine low hy rfl hi ?_
      by_cases b0 : b = .zero
      · subst b0
        have gO := (isOT_phi' hy).2
        have lg : lowV g = true := by simp only [lowV, Bool.and_eq_true] at ly; exact ly.2
        have hg : hasI g = false := by simpa [hasI] using hi
        by_cases g0 : g = .zero
        · subst g0; exact gc_one
        · refine gc_phi0 ?_ g0 (Order.one_le_iff_pos.2 (pos' gO g0)) (fun h => by rw [hg] at h; cases h)
          intro _ hh
          have : hasI (head g) = false := by cases g <;> simp_all [head, hasI]
          rw [this] at hh; cases hh
      · exact gc_phib b0 (pos' (isOT_phi' hy).1 b0) (fun h => by rw [hi] at h; cases h)
  | _ => exact low hy rfl rfl (gc_sc hy rfl (by simp))

/-- e is the base-𝕀 normal form of x. -/
def VR (x : T) (e : Fix.G) : Prop := Fix.G.NF II e ∧ W II true e = ev x ∧ W II false e = ev (Wa x)

theorem vr : ∀ x : T, isOT x = true → lowV x = true → (∃ e, VR x e) ∧ GS (Wa x) := by
  intro x
  -- components below 𝕀 on which Wa is the identity
  have low : ∀ {v : T}, isOT v = true → hasI v = false → GC v → Wa v = v → ω ^ ev v = ev v → (∃ e, VR v e) ∧ GS (Wa v) := by
    intro v hv hi gc e fx
    have lt := lt_II_of hv hi
    have o1 := NF_c (ζ := .o) (n := ev v) trivial trivial gc.pos.ne' lt
    have ge : ω ≤ ev v := by
      rw [← fx]; conv_lhs => rw [← opow_one ω]
      exact opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 gc.pos)
    refine ⟨⟨_, o1.1, by simp [W, Mo, dig], ?_⟩, by rw [e]; exact GS_ap gc⟩
    rw [e]; simp only [W, Mo, dig, mul_zero, veblen_zero_apply, opow_zero, one_mul, add_zero, if_false, Bool.false_eq_true]
    conv_lhs => rw [← fx, om_mul, abs_om ge, fx]
  induction x with
  | zero => intros; exact ⟨⟨.o, trivial, by simp [W, ev_zero], by simp [W, Wa, ev_zero]⟩, GS_zero⟩
  | add a b ia ib =>
    intro hx lx
    simp only [lowV, Bool.and_eq_true] at lx
    obtain ⟨⟨e1, p1, p2, p3⟩, g1⟩ := ia (isOT_add' hx).1 lx.1
    obtain ⟨⟨e2, q1, q2, q3⟩, g2⟩ := ib (isOT_add' hx).2 lx.2
    obtain ⟨n1, n2, -⟩ := Fix.plus_spec' (by exact II_lim) e1 e2 p1 q1
    refine ⟨⟨_, n1, by rw [n2, p2, q2, ev_add], ?_⟩, GS_app g1 g2⟩
    rw [n2, p3, q3]; exact (ev_app _ _).symm
  | I =>
    intros
    have o1 := NF_c (ζ := .o) (n := 1) trivial trivial one_ne_zero (one_lt_omega0.trans om_lt_II)
    have o2 := NF_c (n := 1) o1.1 o1.2 one_ne_zero (one_lt_omega0.trans om_lt_II)
    have e : ev (.add .I one) = II + 1 := by rw [ev_add, ev_I, ev_one]
    refine ⟨⟨_, o2.1, by simp [W, Mo, dig, ev_I, om_II], ?_⟩, ?_⟩
    · show _ = ev (.phi .zero (.phi .zero (.add .I one)))
      rw [ev_phi0, ev_phi0, e, ← II_mul_om']; simp [W, Mo, dig]
    · have c1 : GC (.phi .zero (.add .I one)) :=
        gc_phi0 (GS_cons gc_I GS_one (by simp [one])).ai (by simp) (by rw [e]; exact le_add_self) (fun _ => e.ge)
      refine GS_ap (gc_phi0 (GS_ap c1).ai (by simp) (Order.one_le_iff_pos.2 c1.pos) (fun h => gt_one ((c1.hi h).resolve_left (by simp))))
  | phi b g =>
    intro hx lx
    by_cases b0 : b = .zero
    · subst b0
      have gO := (isOT_phi' hx).2
      have lg : lowV g = true := by simp only [lowV, Bool.and_eq_true] at lx; exact lx.2
      obtain ⟨⟨ζ, r, p1, p2, p3, p4, p5⟩, gx⟩ := xr _ g le_rfl gO lg
      have rI : ω ^ r < II := by conv_rhs => rw [← om_II]
                                 exact (opow_lt_opow_iff_right one_lt_omega0).2 p3
      obtain ⟨n1, n2⟩ := NF_c p1 p2 (opow_pos r omega0_pos).ne' rI
      obtain ⟨w1, w2⟩ := W_c ζ r (Wf_pos p1)
      have ew : Wa (.phi .zero g) = .phi .zero (add1 (Ex g)) := by simp [Wa]
      rw [ew]
      refine ⟨⟨_, n1, by rw [w1, ev_phi0, p4], ?_⟩, GS_ap (gc_exp gx)⟩
      rw [ew, w2, ev_phi0, ev_add1 gx.1, p5]
    · have hi : hasI (.phi b g) = false := by
        by_contra h; exact b0 (lowV_phi lx (by simpa using h))
      have bp := pos' (isOT_phi' hx).1 b0
      refine low hx hi (gc_phib b0 bp (fun h => by rw [hi] at h; cases h)) (by simp [Wa, b0]) ?_
      rw [ev_phi]; have := veblen_veblen_of_lt bp (ev g); rwa [veblen_zero_apply] at this
  | _ => intro hx _; exact low hx rfl (gc_sc hx rfl (by simp)) rfl (crt_om (ev_sc hx rfl))

omit H in
open Classical in
/-- The base-𝕀 normal form of a value (Def. 3.1); it is unique by `Fix.G.W_inj`. -/
noncomputable def nf (x : T) : Fix.G := if h : ∃ e, VR x e then Classical.choose h else .o
theorem nf_spec {x : T} (h : isOT x = true) (l : lowV x = true) : VR x (nf x) := by
  have := (vr x h l).1
  simp only [nf, this, dite_true]; exact Classical.choose_spec this
omit H in
theorem nf_NF (x : T) : Fix.G.NF II (nf x) := by
  unfold nf; split
  · next h => exact (Classical.choose_spec h).1
  · trivial
theorem nf_ne {x : T} (h : isOT x = true) (l : lowV x = true) (h0 : x ≠ .zero) : nf x ≠ .o := by
  intro e; have := (nf_spec h l).2.1
  rw [e] at this; exact (pos' h h0).ne this

/-! ### θ̃ and o(f) -/

theorem ev_expOf {u : T} (h : isOT u = true) (a : isAP u = true) : ω ^ ev (expOf u) = ev u ∧
    (expOf u ≠ .zero → 0 < ev (expOf u)) := by
  cases u with
  | zero | add _ _ => cases a
  | phi b x =>
    by_cases b0 : b = .zero
    · subst b0; have : expOf (.phi .zero x) = x := by simp [expOf]
      rw [this]; exact ⟨(ev_phi0 x).symm, pos' (isOT_phi' h).2⟩
    · have : expOf (.phi b x) = .phi b x := by simp [expOf, b0]
      rw [this]; refine ⟨?_, pos' h⟩
      rw [ev_phi]; have := veblen_veblen_of_lt (pos' (isOT_phi' h).1 b0) (ev x); rwa [veblen_zero_apply] at this
  | _ => exact ⟨crt_om (ev_sc h rfl), pos' h⟩

theorem ev_theta {Y : T} (hY : GS Y) (h2 : 1 < ev Y) : ∀ d : T, isOT d = true → d ≠ .zero →
    ev (theta d Y) = tT II (ev d) (ev Y) ∧ GC (theta d Y) := by
  -- one principal step
  have one' : ∀ {u Z : T}, isOT u = true → isAP u = true → GS Z → 1 < ev Z →
      ev (.phi (expOf u) (mulI Z)) = tT II (ev u) (ev Z) ∧ GC (.phi (expOf u) (mulI Z)) := by
    intro u Z hu au hZ hz
    obtain ⟨e1, e2⟩ := ev_expOf hu au
    have em := ev_mulI hZ
    have Z0 : Z ≠ .zero := by rintro rfl; rw [ev_zero] at hz; exact absurd hz (not_lt.2 zero_le)
    have big : II + 1 ≤ II * ev Z := by
      have : (2 : O) ≤ ev Z := by rw [← one_add_one_eq_two]; exact Order.add_one_le_of_lt hz
      refine le_trans ?_ (mul_le_mul_right this II)
      rw [← one_add_one_eq_two, mul_add, mul_one]; gcongr; exact Order.one_le_iff_pos.2 zero_lt_II
    refine ⟨?_, ?_⟩
    · rw [ev_phi, em, ← e1, Fix.tT_opow]; rfl
    · by_cases b0 : expOf u = .zero
      · rw [b0]
        have hap : ∀ m : T, isAP m = true → head m = m := by intro m h; cases m <;> first | rfl | cases h
        have hh : head (mulI Z) = mulI (head Z) := by
          cases Z with
          | zero => exact absurd rfl Z0
          | add a b =>
            show head (app (mulI a) (mulI b)) = mulI a
            have := isAP_mulI hZ.1.1
            cases h1 : mulI a <;> rw [h1] at this <;> first | (cases this; done) | (cases mulI b <;> rfl)
          | _ =>
            exact hap _ (isAP_mulI rfl)
        refine gc_phi0 ?_ (mulI_ne hZ.1 Z0) (by rw [em]; exact le_add_self.trans big) (fun _ => by rw [em]; exact big)
        intro _ _
        have g := hZ.2 _ (head_mem Z0)
        rw [hh]
        rcases g.om with e | e
        · left; rw [e]; rfl
        · right; rw [g.mu]; exact mul_le_mul_right e II
      · refine gc_phib b0 (e2 b0) (fun _ => ?_)
        rw [ev_phi, em]
        exact (Order.lt_add_one_iff.2 le_rfl).trans_le (big.trans (right_le_veblen _ _))
  intro d
  induction d with
  | zero => intro _ h; exact absurd rfl h
  | add u v _ ih =>
    intro hd _
    have ok := Ok_of hd
    obtain ⟨i1, i2⟩ := ih (isOT_add' hd).2 ok.2.2
    have l : 1 < ev (theta v Y) := by rw [i1]; exact h2.trans_le (Fix.le_tT (by exact II_lim) _ _)
    obtain ⟨j1, j2⟩ := one' (isOT_add' hd).1 ok.1 (GS_ap i2) l
    refine ⟨?_, j2⟩
    show ev (.phi (expOf u) (mulI (theta v Y))) = _
    rw [j1, i1, ev_add, Fix.tT_comp (by exact II_lim) h2 _ (ev u)]
  | _ => intro hd _; rw [theta_ap rfl]; exact one' hd rfl hY h2

/-- The points of a list, as (gap, value). -/
noncomputable def gapL : O → List (T × T) → List (O × Fix.G)
  | _, [] => []
  | p, (c, x) :: r => (ev c - p, nf x) :: gapL (ev c) r

/-- **`code` computes o(f)** (Def. 6.1.2). -/
theorem ev_oF : ∀ (r : List (T × T)) (c x : T), VL ((c, x) :: r) →
    ev (oF ((c, x) :: r)) = Fix.O II (nf x) (gapL (ev c) r) ∧ GS (oF ((c, x) :: r)) := by
  intro r
  induction r with
  | nil =>
    intro c x h
    obtain ⟨-, h2, h3, -⟩ := h
    refine ⟨?_, (vr x h2 h3).2⟩
    show ev (Wa x) = _
    rw [← (nf_spec h2 h3).2.2]; simp [Fix.O, gapL, Q]
  | cons p r ih =>
    obtain ⟨c', x'⟩ := p
    intro c x h
    have h0 := h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    obtain ⟨i1, i2⟩ := ih c' x' h4
    have s := sub_valid h4.1 (lt_ne_zero h5) h5
    have o0 := oF_ne h4 h6
    have hY : GS (app (oF ((c', x') :: r)) one) := GS_app i2 GS_one
    have eY : ev (app (oF ((c', x') :: r)) one) = Fix.O II (nf x') (gapL (ev c') r) + 1 := by rw [ev_app, ev_one, i1]
    have two : 1 < ev (app (oF ((c', x') :: r)) one) := by
      rw [ev_app, ev_one]; exact Order.lt_add_one_iff.2 (Order.one_le_iff_pos.2 (GS_pos i2 o0))
    obtain ⟨t1, t2⟩ := ev_theta hY two _ s.1 s.2
    have es : ev (sub c' c) = ev c' - ev c := by
      rw [← ev_sub c' c h4.1 h1 h5, Ordinal.add_sub_cancel]
    refine ⟨?_, GS_app (vr x h2 h3).2 (GS_ap t2)⟩
    show ev (app (Wa x) (theta (sub c' c) (app (oF ((c', x') :: r)) one))) = _
    rw [ev_app, t1, eY, es, ← (nf_spec h2 h3).2.2]
    simp only [Fix.O, gapL]
    rw [Fix.Q_c (nf_ne h4.2.1 h4.2.2.1 h6)]; rfl

/-! ### Finite functions as functions on ordinals -/

/-- f as a function: ordinal ↦ normal form of the value (0 outside the support). -/
noncomputable def Fn : List (T × T) → O → Fix.G
  | [], _ => .o
  | (c, x) :: r, e => if e = ev c then nf x else Fn r e

omit H in
theorem Fn_NF : ∀ L e, Fix.G.NF II (Fn L e)
  | [], _ => trivial
  | (c, x) :: r, e => by simp only [Fn]; split; exacts [nf_NF x, Fn_NF r e]

/-- Points as ordinals. -/
noncomputable def pts (L : List (T × T)) : List O := L.map (fun p => ev p.1)

theorem pts_sorted : ∀ L, VL L → (pts L).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [(c, x)], _ => by simp [pts]
  | (c, x) :: (c', x') :: r, h => by
    have ih := pts_sorted _ h.2.2.2.1
    have l := (good h.1 h.2.2.2.1.1).1.1 h.2.2.2.2.1
    refine List.pairwise_cons.2 ⟨fun e he => ?_, ih⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact l
    · exact l.trans ((List.pairwise_cons.1 ih).1 e he)

omit H in
theorem gapL_gl {F : O → Fix.G} : ∀ (r : List (T × T)) (p : O), (∀ q ∈ r, F (ev q.1) = nf q.2) → gapL p r = gl F p (pts r)
  | [], _, _ => rfl
  | (c, x) :: r, p, h => by
    simp only [gapL, pts, List.map_cons, gl]
    rw [h (c, x) (by simp), gapL_gl r (ev c) (fun q hq => h q (by simp [hq]))]; rfl

theorem Fn_mem : ∀ L, VL L → ∀ q ∈ L, Fn L (ev q.1) = nf q.2
  | [], _, _, h => by cases h
  | (c, x) :: r, hv, q, hq => by
    rcases List.mem_cons.1 hq with rfl | hq
    · simp [Fn]
    · have s := (List.pairwise_cons.1 (pts_sorted _ hv)).1 (ev q.1) (List.mem_map.2 ⟨q, hq, rfl⟩)
      have : ev q.1 ≠ ev c := s.ne'
      simp only [Fn, this, if_false]
      have hr : VL r := hv.2.2.2.1
      exact Fn_mem r hr q hq
omit H in
theorem Fn_not : ∀ L e, e ∉ pts L → Fn L e = .o
  | [], _, _ => rfl
  | (c, x) :: r, e, h => by
    simp only [pts, List.map_cons, List.mem_cons, not_or] at h
    simp only [Fn, h.1, if_false]; exact Fn_not r e h.2
theorem VL_mem : ∀ L, VL L → ∀ q ∈ L, isOT q.1 = true ∧ isOT q.2 = true ∧ lowV q.2 = true
  | [], _, _, h => by cases h
  | (c, x) :: r, hv, q, hq => by
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨hv.1, hv.2.1, hv.2.2.1⟩
    · exact VL_mem r hv.2.2.2.1 q hq

/-- `code f` denotes o(f), computed from f as a function. -/
theorem ev_code (L : List (T × T)) (h : VL L) (h0 : ∀ q ∈ L, q.2 ≠ .zero) :
    ∃ P, Fix.Supp (Fn L) P ∧ (∀ e ∈ P, e ∈ pts L) ∧ ev (code L) = Fix.O II (Fn L 0) (gl (Fn L) 0 P) := by
  have srt := pts_sorted L h
  have supp : ∀ e, e ∈ pts L ↔ Fn L e ≠ .o := by
    intro e
    constructor
    · intro he
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
      obtain ⟨-, a, b⟩ := VL_mem L h q hq
      rw [Fn_mem L h q hq]; exact nf_ne a b (h0 q hq)
    · intro he; by_contra hc; exact he (Fn_not L e hc)
  cases L with
  | nil => exact ⟨[], ⟨by simp, fun e _ => by simp [Fn]⟩, by simp, by simp [code, ev_zero, Fix.O, Fn, gl, Q, W]⟩
  | cons p r =>
    obtain ⟨c, x⟩ := p
    have fm := Fn_mem _ h
    by_cases c0 : c = .zero
    · subst c0
      have e1 := (ev_oF r _ x h).1
      have srt' : ((0 : O) :: pts r).Pairwise (· < ·) := by have := srt; simp only [pts, List.map_cons, ev_zero] at this; exact this
      refine ⟨pts r, ⟨srt', fun e he => ?_⟩, fun e he => by simp only [pts, List.map_cons, List.mem_cons]; exact Or.inr he, ?_⟩
      · rw [← supp e]; simp only [pts, List.map_cons, List.mem_cons, ev_zero]
        exact ⟨Or.inr, fun h => h.resolve_left he.ne'⟩
      · have : code ((.zero, x) :: r) = oF ((.zero, x) :: r) := by simp [code]
        rw [this, e1, ev_zero, gapL_gl (F := Fn ((.zero, x) :: r)) r 0 (fun q hq => fm q (by simp [hq]))]
        have := fm (.zero, x) (by simp); simp only [ev_zero] at this; rw [this]
    · have cp := pos' h.1 c0
      have hv : VL ((.zero, .zero) :: (c, x) :: r) := ⟨isOT_zero, isOT_zero, rfl, h, lt_zero' c0, h0 (c, x) (by simp)⟩
      have e1 := (ev_oF _ _ _ hv).1
      have pos : ∀ e ∈ pts ((c, x) :: r), 0 < e := by
        intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact cp
        · exact cp.trans ((List.pairwise_cons.1 srt).1 e he)
      refine ⟨pts ((c, x) :: r), ⟨List.pairwise_cons.2 ⟨pos, srt⟩, fun e _ => supp e⟩, fun e he => he, ?_⟩
      have : code ((c, x) :: r) = oF ((.zero, .zero) :: (c, x) :: r) := by simp [code, c0]
      rw [this, e1, ev_zero, gapL_gl (F := Fn ((c, x) :: r)) _ 0 fm,
        Fn_not _ 0 (fun hh => _root_.lt_irrefl _ (pos 0 hh))]
      have : nf .zero = .o := by
        have := (nf_spec isOT_zero rfl).2.1
        by_contra hc
        rw [ev_zero] at this
        exact (Fix.G.W_pos (nf_NF _) hc (k := true)).ne' this
      rw [this]

/-- **The step condition of Def. 3.31.6 implies o(g) < o(f).**  L', L list g, f = m(π); `StepP` is the
    condition of the paper on the functions `Fn L'`, `Fn L`; points of f are below 𝕀. -/
theorem step_ev_lt {L' L : List (T × T)} (h' : VL L') (h : VL L) (n' : ∀ q ∈ L', q.2 ≠ .zero)
    (n : ∀ q ∈ L, q.2 ≠ .zero) (hb : ∀ q ∈ L, ev q.1 < II) (st : StepP II (Fn L') (Fn L)) :
    ev (code L') < ev (code L) := by
  obtain ⟨P', a1, -, a3⟩ := ev_code L' h' n'
  obtain ⟨P, b1, b2, b3⟩ := ev_code L h n
  rw [a3, b3]
  refine Fix.stepP_lt (by exact II_lim) II_scr (Fn_NF L') (Fn_NF L) a1 b1 (fun e he => ?_) st
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (b2 e he); exact hb q hq

omit H in
theorem funOK_bd : ∀ L, funOK L = true → ∀ q ∈ L, lt q.1 .I = true
  | [], _, _, h => by cases h
  | (c, x) :: r, h, q, hq => by
    simp only [funOK, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h.1.1.1.1
    · exact funOK_bd r h.1.2 q hq
end

/-- On terms: if g, f are finite functions of OT(𝕀_N) with valid codes and g arises from f = m(π) by
    a step of Def. 3.31.6, then the test `lt (code g) (code f)` in `isOT` succeeds. -/
theorem step_code_lt (hLC : LC) {g f : FT} (hg : isL g = true) (hf : isL f = true) (kg : funOK (trL g) = true)
    (kf : funOK (trL f) = true) (cg : isOT (code (trL g)) = true) (cf : isOT (code (trL f)) = true)
    (st : StepP II (Fn (trL g)) (Fn (trL f))) : lt (code (trL g)) (code (trL f)) = true := by
  haveI : HasLC := ⟨hLC⟩
  obtain ⟨a1, a2⟩ := VL_of g hg kg
  obtain ⟨b1, b2⟩ := VL_of f hf kf
  refine (good cg cf).1.2 (step_ev_lt a1 b1 a2 b2 (fun q hq => ?_) st)
  exact ((good (VL_mem _ b1 q hq).1 isOT_I).1.1 (funOK_bd _ kf q hq)).trans_eq ev_I

#print axioms ev_code
#print axioms step_code_lt
end Z2Consistency.F4.Sem
