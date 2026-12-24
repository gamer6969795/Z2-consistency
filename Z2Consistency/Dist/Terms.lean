/-
  Dist/Terms.lean
  ===============
  The terms of OT(𝕀_N) satisfy `DF`: `TF N col`.  So §7.1 and the repaired Lemma 7.16 apply to them.

  `col`: with Mostowski collapse (true) or the subsystem without it (false).
  Elements are the valid coded terms (F4/Core.lean) with †-indices ≤ N; a finite function is represented by o(f).
  The order is that of Def. 3.35 (repaired); its laws are used through `ev`, hence under `LC`.
  The well-foundedness of the ordinals is never used.
-/
import Z2Consistency.F4.Step
import Z2Consistency.Dist.Basic

namespace Z2Consistency.Dist
set_option linter.all false
open Ordinal Z2Consistency.F4 Z2Consistency.F4.Sem
open Z2Consistency.F3.Sem (Crt reg_crt crt_fix)
open Z2Consistency.Sem (O zero_lt_II Om Om_lt_II II II_inacc principal_mul_omega0_le ord_principal)

/-- All †-indices are ≤ N; no collapsed terms if col = false. -/
def idx (N : ℕ) (col : Bool) : T → Bool
  | .add x y | .phi x y => idx N col x && idx N col y
  | .psi p n a => idx N col p && idx N col n && idx N col a
  | .dag i t => decide (i + 1 ≤ N) && idx N col t
  | .Ib r => col && idx N col r
  | .dc i r t => col && decide (i + 1 ≤ N) && idx N col r && idx N col t
  | _ => true

/-- x is a term of the system. -/
def V (N : ℕ) (col : Bool) (x : T) : Prop := isOT x = true ∧ idx N col x = true
@[ext] structure TV (N : ℕ) (col : Bool) where
  val : T
  property : V N col val

section
variable {N : ℕ} {col : Bool}
theorem V.add {x y : T} (h : V N col (.add x y)) : V N col x ∧ V N col y := by
  have := isOT_add' h.1; have h2 := h.2; simp only [idx, Bool.and_eq_true] at h2; exact ⟨⟨this.1, h2.1⟩, this.2, h2.2⟩
theorem V.phi {x y : T} (h : V N col (.phi x y)) : V N col x ∧ V N col y := by
  have := isOT_phi' h.1; have h2 := h.2; simp only [idx, Bool.and_eq_true] at h2; exact ⟨⟨this.1, h2.1⟩, this.2, h2.2⟩
theorem V.psi {p n a : T} (h : V N col (.psi p n a)) : V N col p ∧ V N col n ∧ V N col a := by
  have := isOT_psi_sub h.1; have h2 := h.2; simp only [idx, Bool.and_eq_true] at h2
  exact ⟨⟨this.1, h2.1.1⟩, ⟨this.2.1, h2.1.2⟩, this.2.2, h2.2⟩
theorem V.dag {i : ℕ} {t : T} (h : V N col (.dag i t)) : V N col t ∧ i + 1 ≤ N := by
  have := isOT_dag_sub h.1; have h2 := h.2; simp only [idx, Bool.and_eq_true, decide_eq_true_eq] at h2; exact ⟨⟨this, h2.2⟩, h2.1⟩
theorem V.Ib {r : T} (h : V N col (.Ib r)) : V N col r := by
  have h2 := h.2; simp only [idx, Bool.and_eq_true] at h2; exact ⟨(isOT_Ib h.1).2, h2.2⟩
theorem V.dc {i : ℕ} {r t : T} (h : V N col (.dc i r t)) : V N col r ∧ V N col t := by
  have := isOT_dc h.1; have h2 := h.2; simp only [idx, Bool.and_eq_true] at h2; exact ⟨⟨this.2.1, h2.1.2⟩, this.2.2, h2.2⟩
theorem V_zero : V N col .zero := ⟨isOT_zero, rfl⟩
theorem V_Om : V N col .Om := ⟨isOT_Om, rfl⟩
theorem V_I : V N col .I := ⟨isOT_I, rfl⟩
end

/-- C^a(X), Def. 7.1.  For ψ^f_σ(b), "fld(f) ⊂ C^a(X)" is "o(f) ∈ C^a(X)".
    Clause 6 covers all †-terms: T^{†k} ∈ C^a(X) if T ∈ C^a(X), T^{†k} ≥ a (as used in Lemma 7.20). -/
def InC (X : Set T) (a : T) : T → Prop
  | .zero | .Om | .I => True
  | .add x y => (.add x y ∈ X ∧ ev (.add x y) < ev a) ∨ (InC X a x ∧ InC X a y)
  | .phi x y => (.phi x y ∈ X ∧ ev (.phi x y) < ev a) ∨ (InC X a x ∧ InC X a y)
  | .psi p n b => (.psi p n b ∈ X ∧ ev (.psi p n b) < ev a) ∨ (ev a < ev p ∧ InC X a p ∧ InC X a n ∧ InC X a b)
  | .dag i t => (.dag i t ∈ X ∧ ev (.dag i t) < ev a) ∨ (ev a ≤ ev (.dag i t) ∧ InC X a t)
  | .Ib r => (.Ib r ∈ X ∧ ev (.Ib r) < ev a) ∨ (ev a ≤ ev (.Ib r) ∧ InC X a r)
  | .dc i r t => (.dc i r t ∈ X ∧ ev (.dc i r t) < ev a) ∨ (ev a ≤ ev (.dc i r t) ∧ InC X a r ∧ InC X a t)

theorem InC_agr {X Y : Set T} {a : T} (h : ∀ x, ev x < ev a → (x ∈ X ↔ x ∈ Y)) (x : T) : InC X a x ↔ InC Y a x := by
  have k : ∀ x, (x ∈ X ∧ ev x < ev a) ↔ (x ∈ Y ∧ ev x < ev a) := fun x => and_congr_left (fun l => h x l)
  induction x with
  | zero | Om | I => exact Iff.rfl
  | add x y i1 i2 => simp only [InC, k, i1, i2]
  | phi x y i1 i2 => simp only [InC, k, i1, i2]
  | psi x y z i1 i2 i3 => simp only [InC, k, i1, i2, i3]
  | dag i t i1 => simp only [InC, k, i1]
  | Ib t i1 => simp only [InC, k, i1]
  | dc i r t i1 i2 => simp only [InC, k, i1, i2]
theorem InC_sub {X : Set T} {a x : T} (h : x ∈ X) (l : ev x < ev a) : InC X a x := by
  cases x <;> first | exact trivial | exact Or.inl ⟨h, l⟩
/-- Prop. 7.2.1. -/
theorem InC_cut1 {X : Set T} {a : T} (h : ∀ x ∈ X, ev a ≤ ev x → InC X x x) (x : T) :
    ∀ b, ev a ≤ ev b → InC X b x → InC X a x := by
  have red : ∀ {y b : T} {R : T → Prop}, (InC X y y → (y ∈ X ∧ ev y < ev y) ∨ R y) → (R y → InC X a y) →
      y ∈ X ∧ ev y < ev b → InC X a y := by
    intro y b R h1 h2 ⟨hy, _⟩
    rcases lt_or_ge (ev y) (ev a) with l | l
    · exact InC_sub hy l
    · exact h2 ((h1 (h y hy l)).resolve_left (fun h => lt_irrefl _ h.2))
  have ge : ∀ {y : T}, y ∈ X → ¬ ev y < ev a → ev a ≤ ev y := fun _ h => not_lt.1 h
  induction x with
  | zero | Om | I => intro _ _ _; exact trivial
  | add x y i1 i2 =>
    intro b hb hc
    rcases hc with hc | hc
    · by_cases l : ev (T.add x y) < ev a
      · exact Or.inl ⟨hc.1, l⟩
      · rcases h _ hc.1 (not_lt.1 l) with q | q
        · exact absurd q.2 (lt_irrefl _)
        · exact Or.inr ⟨i1 _ (not_lt.1 l) q.1, i2 _ (not_lt.1 l) q.2⟩
    · exact Or.inr ⟨i1 b hb hc.1, i2 b hb hc.2⟩
  | phi x y i1 i2 =>
    intro b hb hc
    rcases hc with hc | hc
    · by_cases l : ev (T.phi x y) < ev a
      · exact Or.inl ⟨hc.1, l⟩
      · rcases h _ hc.1 (not_lt.1 l) with q | q
        · exact absurd q.2 (lt_irrefl _)
        · exact Or.inr ⟨i1 _ (not_lt.1 l) q.1, i2 _ (not_lt.1 l) q.2⟩
    · exact Or.inr ⟨i1 b hb hc.1, i2 b hb hc.2⟩
  | psi p n c i1 i2 i3 =>
    intro b hb hc
    rcases hc with hc | hc
    · by_cases l : ev (T.psi p n c) < ev a
      · exact Or.inl ⟨hc.1, l⟩
      · have l := not_lt.1 l
        rcases h _ hc.1 l with q | q
        · exact absurd q.2 (lt_irrefl _)
        · exact Or.inr ⟨l.trans_lt q.1, i1 _ l q.2.1, i2 _ l q.2.2.1, i3 _ l q.2.2.2⟩
    · exact Or.inr ⟨hb.trans_lt hc.1, i1 b hb hc.2.1, i2 b hb hc.2.2.1, i3 b hb hc.2.2.2⟩
  | dag i t i1 =>
    intro b hb hc
    rcases hc with hc | hc
    · by_cases l : ev (T.dag i t) < ev a
      · exact Or.inl ⟨hc.1, l⟩
      · have l := not_lt.1 l
        rcases h _ hc.1 l with q | q
        · exact absurd q.2 (lt_irrefl _)
        · exact Or.inr ⟨l, i1 _ l q.2⟩
    · exact Or.inr ⟨hb.trans hc.1, i1 b hb hc.2⟩
  | Ib t i1 =>
    intro b hb hc
    rcases hc with hc | hc
    · by_cases l : ev (T.Ib t) < ev a
      · exact Or.inl ⟨hc.1, l⟩
      · have l := not_lt.1 l
        rcases h _ hc.1 l with q | q
        · exact absurd q.2 (lt_irrefl _)
        · exact Or.inr ⟨l, i1 _ l q.2⟩
    · exact Or.inr ⟨hb.trans hc.1, i1 b hb hc.2⟩
  | dc i r t i1 i2 =>
    intro b hb hc
    rcases hc with hc | hc
    · by_cases l : ev (T.dc i r t) < ev a
      · exact Or.inl ⟨hc.1, l⟩
      · have l := not_lt.1 l
        rcases h _ hc.1 l with q | q
        · exact absurd q.2 (lt_irrefl _)
        · exact Or.inr ⟨l, i1 _ l q.2.1, i2 _ l q.2.2⟩
    · exact Or.inr ⟨hb.trans hc.1, i1 b hb hc.2.1, i2 b hb hc.2.2⟩

/-- 𝕀[ρ], T^{†i} and collapsed †-terms. -/
def RgT : T → Prop
  | .dag _ _ | .Ib _ | .dc _ _ _ => True
  | _ => False
/-- St_{i+1}: (i+1)-stable terms, not collapsed. -/
def StS (i : ℕ) (s : T) : Prop :=
  s = .I ∨ (∃ n c, s = .psi .I n c) ∨ (wd s = .zero ∧ ∃ j t, s = .dag j t ∧ i ≤ j) ∨
    (wd s = .zero ∧ ∃ p n c j t, s = .psi p n c ∧ top p = .dag j t ∧ i < j)
/-- Regular terms: σ such that some ψ_σ^f(b) is a term; also St_1, and all †-terms. -/
def St0 (N : ℕ) (col : Bool) (s : T) : Prop := s = .I ∨ RgT s ∨ (∃ n c, V N col (.psi s n c)) ∨ StS 0 s

/-- Prop. 7.2.2, repaired. -/
theorem InC_cut2 {N : ℕ} {col : Bool} {X : Set T} {a b : T} (inj : ∀ x, V N col x → ev x = ev a → x = a)
    (h : RgT a → InC X a a → a ∈ X) (l : ev a ≤ ev b)
    (hs : ∀ s, V N col s → St0 N col s → ev a < ev s → ev b < ev s) (x : T) : V N col x → InC X a x → InC X b x := by
  have key : ∀ x, V N col x → RgT x → InC X a x → ev a ≤ ev x → (x ∈ X ∧ ev x < ev b) ∨ ev b ≤ ev x := by
    intro x vx r hx l'
    rcases l'.eq_or_lt with e | e
    · have := inj x vx e.symm; subst this
      rcases l.eq_or_lt with e | e
      · exact Or.inr e.ge
      · exact Or.inl ⟨h r hx, e⟩
    · exact Or.inr (hs x vx (Or.inr (Or.inl r)) e).le
  induction x with
  | zero | Om | I => intro _ _; exact trivial
  | add x y i1 i2 =>
    intro v hc
    exact hc.imp (fun h => ⟨h.1, h.2.trans_le l⟩) (fun h => ⟨i1 v.add.1 h.1, i2 v.add.2 h.2⟩)
  | phi x y i1 i2 =>
    intro v hc
    exact hc.imp (fun h => ⟨h.1, h.2.trans_le l⟩) (fun h => ⟨i1 v.phi.1 h.1, i2 v.phi.2 h.2⟩)
  | psi p n c i1 i2 i3 =>
    intro v hc
    exact hc.imp (fun h => ⟨h.1, h.2.trans_le l⟩) (fun h =>
      ⟨hs p v.psi.1 (Or.inr (Or.inr (Or.inl ⟨n, c, v⟩))) h.1, i1 v.psi.1 h.2.1, i2 v.psi.2.1 h.2.2.1, i3 v.psi.2.2 h.2.2.2⟩)
  | dag i t i1 =>
    intro v hc
    rcases id hc with q | q
    · exact Or.inl ⟨q.1, q.2.trans_le l⟩
    · exact (key _ v trivial hc q.1).imp id (fun k => ⟨k, i1 v.dag.1 q.2⟩)
  | Ib t i1 =>
    intro v hc
    rcases id hc with q | q
    · exact Or.inl ⟨q.1, q.2.trans_le l⟩
    · exact (key _ v trivial hc q.1).imp id (fun k => ⟨k, i1 v.Ib q.2⟩)
  | dc i r t i1 i2 =>
    intro v hc
    rcases id hc with q | q
    · exact Or.inl ⟨q.1, q.2.trans_le l⟩
    · exact (key _ v trivial hc q.1).imp id (fun k => ⟨k, i1 v.dc.1 q.2.1, i2 v.dc.2 q.2.2⟩)

section
variable [H : HasLC] {N : ℕ} {col : Bool}
theorem ev_inj' {x y : T} (hx : V N col x) (hy : V N col y) (e : ev x = ev y) : x = y := (good hx.1 hy.1).2 e
noncomputable instance : LinearOrder (TV N col) :=
  LinearOrder.lift' (fun x : TV N col => ev x.1) (fun x y e => TV.ext (ev_inj' x.2 y.2 e))
theorem tv_lt {x y : TV N col} : x < y ↔ ev x.1 < ev y.1 := Iff.rfl
theorem tv_le {x y : TV N col} : x ≤ y ↔ ev x.1 ≤ ev y.1 := Iff.rfl
/-- The order is the computable one. -/
theorem tv_lt' {x y : TV N col} : x < y ↔ lt x.1 y.1 = true := (good x.2.1 y.2.1).1.symm

def imv (X : Set (TV N col)) : Set T := {t | ∃ h : V N col t, ⟨t, h⟩ ∈ X}
theorem mem_imv {X : Set (TV N col)} (x : TV N col) : x.1 ∈ imv X ↔ x ∈ X := ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩
def CC (a : TV N col) (X : Set (TV N col)) : Set (TV N col) := {x | InC (imv X) a.1 x.1}

/-- **OT(𝕀_N) is an instance of `DF`.** -/
def TF (N : ℕ) (col : Bool) (h1 : 1 ≤ N) : DF (TV N col) where
  N := N
  I := ⟨.I, V_I⟩
  C := CC
  St i s := match i with
    | 0 => St0 N col s.1
    | i + 1 => StS i s.1
  Rg s := RgT s.1
  N1 := h1
  St_I i := by cases i <;> exact Or.inl rfl
  St_anti i s h := by
    cases i with
    | zero => exact Or.inr (Or.inr (Or.inr h))
    | succ i =>
      rcases h with h | h | ⟨w, j, t, h, h'⟩ | ⟨w, p, n, c, j, t, h, h', h''⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨w, j, t, h, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨w, p, n, c, j, t, h, h', by omega⟩))
  loc {a X Y} h := by
    ext x
    exact InC_agr (X := imv X) (Y := imv Y) (fun t l => ⟨fun q => q.elim fun v q => ⟨v, (h ⟨t, v⟩ l).1 q⟩, fun q => q.elim fun v q => ⟨v, (h ⟨t, v⟩ l).2 q⟩⟩) x.1
  sub {a X x} h l := InC_sub ((mem_imv x).2 h) l
  cut1 {P a b} _ h l x hx := InC_cut1 (fun t q l' => by obtain ⟨v, q⟩ := q; exact h ⟨t, v⟩ q l') x.1 b.1 l hx
  cut2 {P a b} _ h l hs x hx := InC_cut2 (fun t v e => ev_inj' v a.2 e) (fun r c => (mem_imv a).2 (h r c)) l
    (fun s v h' l' => hs ⟨s, v⟩ h' l') x.1 x.2 hx

variable {h1 : 1 ≤ N}
theorem mem_CC {a x : TV N col} {X : Set (TV N col)} : x ∈ (TF N col h1).C a X ↔ InC (imv X) a.1 x.1 := Iff.rfl

theorem isSC_sub {p n c : T} (h : isOT (.psi p n c) = true) : isSC p = true := by
  by_cases w : wd p = .zero
  · rcases isOT_psi h w with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, i, s, e, _⟩
    · rw [e]; rfl
    · rw [e]; rfl
    · cases p <;> simp_all [top, isSC]
  · cases p <;> simp_all [wd, isSC]
theorem St0_crt {s : T} (v : V N col s) (h : St0 N col s) : Crt (ev s) := by
  refine ev_sc v.1 ?_
  rcases h with rfl | h | ⟨n, c, h⟩ | rfl | ⟨n, c, rfl⟩ | ⟨-, j, t, rfl, -⟩ | ⟨-, p, n, c, j, t, rfl, -⟩
  · rfl
  · cases s <;> first | rfl | cases h
  · exact isSC_sub h.1
  all_goals rfl

/-- s regular, x < s ⇒ x + y < s for valid x + y. -/
theorem add_tail {x y : T} (v : V N col (.add x y)) : ev (.add x y) < ev x * ω :=
  tail_bound (vb _) (SL_of_HL (hl _)) v.1 le_rfl (by simp)
theorem ap_mul {x : T} (v : V N col x) (a : isAP x = true) {z : T} (vz : V N col z) (az : isAP z = true) (l : ev x < ev z) :
    ev x * ω ≤ ev z :=
  principal_mul_omega0_le (ap_principal (vb _) v.1 le_rfl a) (ap_principal (vb _) vz.1 le_rfl az)
    (pos' v.1 (by rintro rfl; cases a)) l
theorem ap_l {x y : T} (v : V N col (.add x y)) : isAP x = true := (Ok_of v.1).1
theorem sc_ap {x : T} (h : isSC x = true) : isAP x = true := by cases x <;> simp_all [isSC, isAP]
theorem St0_sc {s : T} (h : St0 N col s) : isSC s = true := by
  rcases h with rfl | h | ⟨n, c, h⟩ | rfl | ⟨n, c, rfl⟩ | ⟨-, j, t, rfl, -⟩ | ⟨-, p, n, c, j, t, rfl, -⟩
  · rfl
  · cases s <;> first | rfl | cases h
  · exact isSC_sub h.1
  all_goals rfl
theorem add_lt_reg {x y s : T} (v : V N col (.add x y)) (vs : V N col s) (c : St0 N col s) (l : ev x < ev s) : ev (.add x y) < ev s :=
  (add_tail v).trans_le (ap_mul v.add.1 (ap_l v) vs (sc_ap (St0_sc c)) l)

/-! ### Proposition 7.12 -/
section
variable {X : Set (TV N col)} (hX : (TF N col h1).DN X)
include hX

/-- X ∩ x^{†0} = W(C^x(X)) ∩ x^{†0}. -/
theorem dn_iff {g x : TV N col} (hg : g ∈ X) (l : ∀ s : TV N col, St0 N col s.1 → g < s → x < s) : x ∈ W (CC g X) ↔ x ∈ X :=
  DF.lemma710 hX hg (Nat.zero_le _) x (fun s hs h' => l s hs h')
theorem mem_CC_of {g x : TV N col} (hx : x ∈ X) (h : x ≤ g → x < g ∨ g ∈ X) : x ∈ CC g X := by
  rcases le_total x g with l | l
  · rcases h l with q | q
    · exact InC_sub ((mem_imv x).2 hx) q
    · rcases l.eq_or_lt with rfl | l
      · exact (DF.mem_C hX hx).1
      · exact InC_sub ((mem_imv x).2 hx) l
  · exact DF.C_anti hX l (DF.mem_C hX hx).1

/-- Prop. 7.12.1 -/
theorem prop712a {x y : TV N col} (hx : x ∈ X) (hy : y ∈ X) (h : V N col (.add x.1 y.1)) : (⟨_, h⟩ : TV N col) ∈ X := by
  have key : ∀ y : TV N col, y ∈ X ∨ y ∈ X → y ∈ X → ∀ h : V N col (.add x.1 y.1), (⟨_, h⟩ : TV N col) ∈ X := by
    refine Wo.ind2 hX.2.1 hX.2.1 (fun y ih hy h => ?_)
    have reg : ∀ s : TV N col, St0 N col s.1 → x < s → ev (T.add x.1 y.1) < ev s.1 := fun s hs l => add_lt_reg h s.2 hs l
    have ley : ev y.1 ≤ ev (T.add x.1 y.1) := by rw [ev_add]; exact le_add_self
    have yW : y ∈ W (CC x X) := (dn_iff hX hx (fun s hs l => tv_lt.2 (lt_of_le_of_lt ley (reg s hs l)))).2 hy
    refine (dn_iff hX hx reg).1 (W_intro (Or.inr ⟨(DF.mem_C hX hx).1, yW.1⟩) (fun z hz l => ?_))
    rcases le_or_gt z x with zx | zx
    · rcases zx.eq_or_lt with rfl | zx
      · exact DF.mem_C hX hx
      · exact W_down (DF.mem_C hX hx) hz zx
    have lz : ev z.1 < ev x.1 * ω := (show ev z.1 < _ from l).trans (add_tail h)
    obtain ⟨z, vz⟩ := z
    have ax := ap_l h
    rcases shape3 z with rfl | ⟨u, v, rfl⟩ | az
    · exact absurd zx (by rw [tv_lt]; simp [ev_zero])
    · -- z = u + v
      have eu : u = x.1 := by
        refine ev_inj' vz.add.1 x.2 (le_antisymm ?_ ?_)
        · by_contra hc; push Not at hc
          have := ap_mul x.2 ax vz.add.1 (ap_l vz) hc
          exact absurd lz (not_lt.2 (this.trans (by rw [ev_add]; exact le_self_add)))
        · by_contra hc; push Not at hc
          exact absurd (show ev x.1 < ev (T.add u v) from zx)
            (not_lt.2 ((add_tail vz).le.trans (ap_mul vz.add.1 (ap_l vz) x.2 ax hc)))
      subst eu
      have lv : (⟨v, vz.add.2⟩ : TV N col) < y := by
        have : ev (T.add x.1 v) < ev (T.add x.1 y.1) := l
        rw [ev_add, ev_add] at this; exact tv_lt.2 ((add_lt_add_iff_left _).1 this)
      have hv : (⟨v, vz.add.2⟩ : TV N col) ∈ CC x X := by
        rcases hz with q | q
        · exact absurd q.2 (not_lt.2 zx.le)
        · exact q.2
      have vX := (dn_iff hX hx (fun s hs l' => lv.trans (tv_lt.2 (lt_of_le_of_lt ley (reg s hs l'))))).1 (W_down yW hv lv)
      exact (dn_iff hX hx (fun s hs l' => lt_trans (show ev _ < _ from l) (reg s hs l'))).2 (ih _ lv (Or.inl vX) vX vz)
    · exact absurd lz (not_lt.2 (ap_mul x.2 ax vz az zx))
  exact key y (Or.inl hy) hy h

theorem lt_of_size_add {u v : T} (h : V N col (.add u v)) : ev u < ev (.add u v) ∧ ev v ≤ ev (.add u v) := by
  rw [ev_add]
  exact ⟨lt_add_of_pos_right _ (pos' h.add.2.1 (isOT_tail h.1).1), le_add_self⟩
theorem phi_ge (b g : T) : ev b ≤ ev (.phi b g) ∧ ev g ≤ ev (.phi b g) := by
  rw [ev_phi]; exact ⟨left_le_veblen _ _, right_le_veblen _ _⟩

/-- Prop. 7.12.2 -/
theorem prop712b {b g : TV N col} (hb : b ∈ X) (hg : g ∈ X) (h : V N col (.phi b.1 g.1)) : (⟨_, h⟩ : TV N col) ∈ X := by
  have key : ∀ b : TV N col, b ∈ X ∨ b ∈ X → b ∈ X → ∀ g ∈ X, ∀ h : V N col (.phi b.1 g.1), (⟨_, h⟩ : TV N col) ∈ X := by
    refine Wo.ind2 hX.2.1 hX.2.1 (fun b ihb hb => ?_)
    have key2 : ∀ g : TV N col, g ∈ X ∨ g ∈ X → g ∈ X → ∀ h : V N col (.phi b.1 g.1), (⟨_, h⟩ : TV N col) ∈ X := by
      refine Wo.ind2 hX.2.1 hX.2.1 (fun g ihg hg h => ?_)
      have hm : max b g ∈ X := by rcases max_choice b g with e | e <;> rw [e] <;> assumption
      have reg : ∀ s : TV N col, St0 N col s.1 → max b g < s → ev (T.phi b.1 g.1) < ev s.1 := by
        intro s hs l
        rw [ev_phi]
        exact ((St0_crt s.2 hs).2 _ ((le_max_left b g).trans_lt l) _ ((le_max_right b g).trans_lt l)).2
      have cb : ∀ {x : TV N col}, x ∈ X → x ∈ CC (max b g) X := fun hx => mem_CC_of hX hx (fun _ => Or.inr hm)
      have small : ∀ z : TV N col, z ∈ CC (max b g) X → z ≤ max b g → z ∈ X := fun z hz l => DF.prop711 hX hm l hz
      -- all z ∈ C^m(X) below φ_b(g) are in X
      have all : ∀ n, ∀ z : TV N col, sizeOf z.1 ≤ n → z ∈ CC (max b g) X → ev z.1 < ev (T.phi b.1 g.1) → z ∈ X := by
        intro n
        induction n with
        | zero => intro z h; have := sizeOf_pos z.1; omega
        | succ n ih =>
          intro z hn hz l
          rcases le_or_gt z (max b g) with zm | zm
          · exact small z hz zm
          obtain ⟨z, vz⟩ := z
          rcases shape3 z with rfl | ⟨u, v, rfl⟩ | az
          · exact absurd (show ev _ < ev T.zero from zm) (by rw [ev_zero]; exact not_lt_zero)
          · rcases hz with q | q
            · exact (mem_imv (⟨_, vz⟩ : TV N col)).1 q.1
            · obtain ⟨l1, l2⟩ := lt_of_size_add hX vz
              have hu := ih ⟨u, vz.add.1⟩ (by simp at hn ⊢; omega) q.1 (l1.trans l)
              have hv := ih ⟨v, vz.add.2⟩ (by simp at hn ⊢; omega) q.2 (l2.trans_lt l)
              exact prop712a hX hu hv vz
          · rcases ap_shape az with ⟨b', g', rfl⟩ | sz
            · rcases hz with q | q
              · exact (mem_imv (⟨_, vz⟩ : TV N col)).1 q.1
              · have l' := l
                simp only [ev_phi] at l'
                rcases veblen_lt_veblen_iff.1 l' with ⟨e, l1⟩ | ⟨l1, l2⟩ | ⟨-, l2⟩
                · have e' : (⟨b', vz.phi.1⟩ : TV N col) = b := TV.ext (ev_inj' vz.phi.1 b.2 e)
                  have lg : (⟨g', vz.phi.2⟩ : TV N col) < g := l1
                  have hg' := small ⟨g', vz.phi.2⟩ q.2 (lg.le.trans (le_max_right _ _))
                  subst e'
                  exact ihg _ lg (Or.inl hg') hg' vz
                · have lb : (⟨b', vz.phi.1⟩ : TV N col) < b := l1
                  have hb' := small ⟨b', vz.phi.1⟩ q.1 (lb.le.trans (le_max_left _ _))
                  have hg' := ih ⟨g', vz.phi.2⟩ (by simp at hn ⊢; omega) q.2 (by rw [ev_phi]; exact l2)
                  exact ihb _ lb (Or.inl hb') hb' _ hg' vz
                · refine absurd zm (not_lt.2 (le_trans (le_of_lt ?_) (le_max_right b g)))
                  show ev (T.phi b' g') < ev g.1
                  rw [ev_phi]; exact l2
            · refine absurd l (not_lt.2 (le_of_lt ?_))
              rw [ev_phi]
              exact ((ev_sc vz.1 sz).2 _ ((le_max_left b g).trans_lt zm) _ ((le_max_right b g).trans_lt zm)).2
      refine (dn_iff hX hm reg).1 (W_intro (Or.inr ⟨cb hb, cb hg⟩) (fun z hz l => ?_))
      exact (dn_iff hX hm (fun s hs l' => lt_trans (show ev _ < _ from l) (reg s hs l'))).2 (all _ z le_rfl hz l)
    exact fun g hg h => key2 g (Or.inl hg) hg h
  exact key b (Or.inl hb) hb g hg h

/-- C^a(X) ∩ a ⊂ X need only be checked for strongly critical terms. -/
theorem closed_ind (z0 : (⟨.zero, V_zero⟩ : TV N col) ∈ X) {a : TV N col}
    (h : ∀ z : TV N col, isSC z.1 = true → z ∈ CC a X → z < a →
      (∀ w : TV N col, sizeOf w.1 < sizeOf z.1 → w ∈ CC a X → w < a → w ∈ X) → z ∈ X) :
    ∀ z ∈ CC a X, z < a → z ∈ X := by
  have all : ∀ n, ∀ z : TV N col, sizeOf z.1 ≤ n → z ∈ CC a X → z < a → z ∈ X := by
    intro n
    induction n with
    | zero => intro z h; have := sizeOf_pos z.1; omega
    | succ n ih =>
      intro z hn hz l
      obtain ⟨z, vz⟩ := z
      rcases shape3 z with rfl | ⟨u, v, rfl⟩ | az
      · exact z0
      · rcases hz with q | q
        · exact (mem_imv (⟨_, vz⟩ : TV N col)).1 q.1
        · obtain ⟨l1, l2⟩ := lt_of_size_add hX vz
          exact prop712a hX (ih ⟨u, vz.add.1⟩ (by simp at hn ⊢; omega) q.1 (lt_trans l1 l))
            (ih ⟨v, vz.add.2⟩ (by simp at hn ⊢; omega) q.2 (lt_of_le_of_lt l2 l)) vz
      · rcases ap_shape az with ⟨b, g, rfl⟩ | sz
        · rcases hz with q | q
          · exact (mem_imv (⟨_, vz⟩ : TV N col)).1 q.1
          · obtain ⟨l1, l2⟩ := phi_ge hX b g
            exact prop712b hX (ih ⟨b, vz.phi.1⟩ (by simp at hn ⊢; omega) q.1 (lt_of_le_of_lt l1 l))
              (ih ⟨g, vz.phi.2⟩ (by simp at hn ⊢; omega) q.2 (lt_of_le_of_lt l2 l)) vz
        · exact h _ sz hz l (fun w hw => ih w (by simp at hn hw; omega))
  exact fun z => all _ z le_rfl
end

/-! ### Regular and stable terms -/

/-- Strongly critical terms below Ω are ψ_Ω-terms. -/
theorem sc_low {z : T} (v : V N col z) (s : isSC z = true) (l : ev z < ev .Om) : ∃ n c, z = .psi .Om n c := by
  rw [ev_Om] at l
  by_cases w : wd z = .zero
  · rcases sc_shape v.1 w s with rfl | rfl | ⟨i, t, rfl, -⟩ | ⟨b, rfl, -⟩ | ⟨b, rfl, -⟩ | ⟨p, y, b, rfl, p1, p2, i, s, tp, -⟩
    · rw [ev_Om] at l; exact absurd l (lt_irrefl _)
    · rw [ev_I] at l; exact absurd l Om_lt_II.not_gt
    · rw [ev_dag w] at l; exact absurd l (Om_lt_dg _ _).not_gt
    · exact ⟨_, _, rfl⟩
    · rw [ev_psiI] at l; exact absurd l ((psiI_spec _).2.2 Om (hull_om _ _) Om_lt_II).not_gt
    · exact absurd l (chain_stl (vb _) v.1 w le_rfl tp p1 p2).Om_lt.not_gt
  · obtain ⟨-, -, -, w4, -, -, -, w8⟩ := world (vb _) v.1 w le_rfl
    exact absurd l (w8.trans w4).not_gt
theorem not_St0_psiOm {n c : T} : ¬ St0 N col (.psi .Om n c) := by
  rintro (h | h | ⟨n', c', h⟩ | h | ⟨n', c', h⟩ | ⟨-, j, t, h, -⟩ | ⟨-, p, n', c', j, t, h, h', -⟩)
  · cases h
  · exact h
  · rcases isOT_psi h.1 rfl with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, i, s, e, _⟩
    · cases e
    · cases e
    · simp [top] at e
  · cases h
  · simp at h
  · cases h
  · simp only [T.psi.injEq] at h; rw [← h.1] at h'; simp [top] at h'
/-- Ω is the least regular term. -/
theorem Om_le {s : T} (v : V N col s) (h : St0 N col s) : ev .Om ≤ ev s := by
  by_contra hc; push Not at hc
  obtain ⟨n, c, rfl⟩ := sc_low v (St0_sc h) hc
  exact not_St0_psiOm h
theorem StS_StC {i : ℕ} {s : T} (v : V N col s) (h : StS i s) : StC i (ev s) := by
  rcases h with rfl | ⟨n, c, rfl⟩ | ⟨w, j, t, rfl, h⟩ | ⟨w, p, n, c, j, t, rfl, tp, h⟩
  · rw [ev_I]; exact fun y hy => (dg_lt_II hy).le
  · rw [ev_psiI]; exact StC_of_IsLSt (psiI_spec _).2.1 _
  · rw [ev_dag w]; exact StC_dg h _
  · exact StC_StL (chain_stl (vb _) v.1 w le_rfl tp (by rintro rfl; simp [top] at tp) (by rintro rfl; simp [top] at tp)) h
/-- S^{†(k+1)} is the least (k+1)-stable above S. -/
theorem dag_least {k : ℕ} {S s : T} (w : wd S = .zero) (v : V N col s) (h : StS k s) (l : ev S < ev s) : ev (.dag k S) ≤ ev s := by
  rw [ev_dag (show wd (.dag k S) = .zero from w)]; exact StS_StC v h _ l
theorem le_top {p : T} (v : V N col p) (w : wd p = .zero) {j : ℕ} {s : T} (tp : top p = .dag j s) : ev p ≤ dg j (ev s) := by
  cases p with
  | dag i t => simp only [top, T.dag.injEq] at tp; obtain ⟨rfl, rfl⟩ := tp; rw [ev_dag w]
  | psi q n c => exact (chain_pos (vb _) q n c j s v.1 w le_rfl tp).2.le
  | _ => simp [top] at tp
/-- S < ψ_p(c) < S^{†(k+1)} implies p ≤ S^{†(k+1)}. -/
theorem psi_gap {k : ℕ} {S p n c : T} (w : wd S = .zero) (vS : V N col (.dag k S)) (v : V N col (.psi p n c)) (l1 : ev S < ev (.psi p n c))
    (l2 : ev (.psi p n c) < ev (.dag k S)) : ev p ≤ ev (.dag k S) := by
  have eS := ev_dag (show wd (.dag k S) = .zero from w)
  by_cases w' : wd p = .zero
  · rcases isOT_psi v.1 w' with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨p1, p2, j, s, tp, _⟩
    · rw [ev_Om, eS]; exact (Om_lt_dg _ _).le
    · rw [ev_psiI] at l1 l2; rw [eS] at l2
      exact absurd ((psiI_spec _).2.1.2 k _ l1) l2.not_gt
    · obtain ⟨q1, q2⟩ := chain_pos (vb _) p n c j s v.1 w' le_rfl tp
      refine (le_top v.psi.1 w' tp).trans ?_
      rw [eS] at l2 ⊢
      by_cases jk : j ≤ k
      · exact (dg_lev jk _).trans (dg_le_of_lt (q1.trans l2))
      · exact absurd (dg_le (chain_stl (vb _) v.1 w' le_rfl tp p1 p2) (by omega) l1) l2.not_ge
  · have o1 := out_world (vb (sizeOf (T.psi p n c) + sizeOf (T.dag k S))) v.1 (by omega) (show wd (.psi p n c) ≠ .zero from w') vS.1 (by omega) rfl (show wd (.dag k S) = .zero from w)
    have o2 := out_world (vb (sizeOf p + sizeOf (T.dag k S))) v.psi.1.1 (by omega) w' vS.1 (by omega) rfl (show wd (.dag k S) = .zero from w)
    exact (o2.1 (o1.2 l2)).le

/-! ### 7.20–7.22 -/
theorem cell_vac {Y : Set (TV N col)} {a : TV N col} (h : ∀ b < a, (TF N col h1).d 0 b = (TF N col h1).d 0 a) (hr : ∀ b < a, ¬ RgT b.1) :
    (TF N col h1).H77 Y a ∧ (TF N col h1).H77' Y a := ⟨fun b hb _ _ h' => absurd (h b hb) h', fun b hb r => absurd r (hr b hb)⟩
theorem d0_low {b c : TV N col} (l : b ≤ c) (h : c < ⟨.Om, V_Om⟩) : (TF N col h1).d 0 c = (TF N col h1).d 0 b :=
  (DF.cell_ge l (fun s hs _ => h.trans_le (Om_le s.2 hs))).2
theorem Rg_low {b : TV N col} (h : b < ⟨.Om, V_Om⟩) : ¬ RgT b.1 := fun r => absurd (Om_le b.2 (Or.inr (Or.inl r))) (not_le.2 h)
theorem m_Om {b c : TV N col} (i : ℕ) (h : c ≤ ⟨.Om, V_Om⟩) : b ∉ (TF N col h1).m (i + 1) c := by
  rintro ⟨s, hs, l, -⟩
  have : ev .Om < ev s.1 := lt_of_le_of_ne (Om_le s.2 (Or.inr (Or.inr (Or.inr (by
    have := hs; clear hs; revert this
    exact fun h => (show StS 0 s.1 from by
      rcases h with h | h | ⟨w, j, t, h, h'⟩ | ⟨w, p, n, c, j, t, h, h', h''⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨w, j, t, h, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨w, p, n, c, j, t, h, h', by omega⟩)))))))) (fun e => by
      have := ev_inj' V_Om s.2 e
      rcases hs with h | ⟨n, c, h⟩ | ⟨w, j, t, h, h'⟩ | ⟨w, p, n, c, j, t, h, h', h''⟩ <;> rw [← this] at h <;> cases h)
  exact absurd (l.trans h) (not_le.2 this)

theorem zero_mem : (⟨.zero, V_zero⟩ : TV N col) ∈ (TF N col h1).WN1 := by
  have n0 : ∀ b : TV N col, ¬ b < ⟨.zero, V_zero⟩ := fun b h => by rw [tv_lt] at h; exact absurd h (by show ¬ _ < ev .zero; rw [ev_zero]; exact not_lt_zero)
  refine DF.lemma716' DF.WN1_DN ⟨by rw [tv_lt]; show ev .zero < ev .I; rw [ev_zero, ev_I]; exact Z2Consistency.Sem.zero_lt_II, trivial,
    fun x _ h => absurd h (n0 x)⟩ (fun b h => absurd h (n0 b)) (fun b h => absurd h (n0 b)) (DF.H78_of_near DF.WN1_DN ?_)
  rintro i - - b - ⟨s, -, l, l'⟩
  exact absurd (l'.trans_le l) (n0 b)

theorem Om_mem : (⟨.Om, V_Om⟩ : TV N col) ∈ (TF N col h1).WN1 := by
  have hX : (TF N col h1).DN (TF N col h1).WN1 := DF.WN1_DN
  have z0 := zero_mem (N := N) (col := col) (h1 := h1)
  have zl : ∀ b : TV N col, (⟨.zero, V_zero⟩ : TV N col) ≤ b := fun b => by rw [tv_le]; show ev .zero ≤ _; rw [ev_zero]; exact zero_le
  refine DF.lemma716' hX ⟨by show ev .Om < ev .I; rw [ev_Om, ev_I]; exact Om_lt_II, trivial, ?_⟩ ?_ ?_ (DF.H78_of_near hX ?_)
  · refine closed_ind hX z0 (fun z sz hz l _ => ?_)
    obtain ⟨n, c, e⟩ := sc_low z.2 sz l
    obtain ⟨z, vz⟩ := z
    subst e
    rcases hz with q | q
    · exact (mem_imv (⟨_, vz⟩ : TV N col)).1 q.1
    · exact absurd q.1 (lt_irrefl _)
  · intro b hb _ _ _ x hx hd
    have e := d0_low (h1 := h1) (zl b) hb
    have eC : (TF N col h1).C b (TF N col h1).WN1 = (TF N col h1).C ⟨.zero, V_zero⟩ (TF N col h1).WN1 :=
      Set.Subset.antisymm (DF.C_anti hX (zl b)) ((TF N col h1).cut2 (hX.1 _ z0) (fun r => r.elim) (zl b)
        (fun s hs _ => hb.trans_le (Om_le s.2 hs)))
    rw [eC] at hx; rw [e] at hd
    exact (DF.lemma710 hX z0 (Nat.zero_le _) x hd).1 hx
  · exact fun b hb r => absurd r (Rg_low hb)
  · rintro i hi - b - hb
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact absurd hb (m_Om i le_rfl)

/-- **Prop. 7.22** -/
theorem prop722 {a : TV N col} (l : a < ⟨.Om, V_Om⟩) (h : a ∈ (TF N col h1).G (TF N col h1).WN1) : a ∈ (TF N col h1).WN1 := by
  obtain ⟨h2, h3⟩ := cell_vac (h1 := h1) (Y := (TF N col h1).WN1) (a := a) (fun b hb => (d0_low hb.le l).symm) (fun b hb => Rg_low (hb.trans l))
  refine DF.lemma716' DF.WN1_DN h h2 h3 (DF.H78_of_near DF.WN1_DN ?_)
  rintro i hi - b - hb
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  exact absurd hb (m_Om i l.le)

/-- **Lemma 7.20**: 𝒲_{N+1} is closed under S ↦ S^{†k}, for uncollapsed S. -/
theorem lemma720 {k : ℕ} {S : TV N col} (hS : S ∈ (TF N col h1).WN1) (w : wd S.1 = .zero) (v : V N col (.dag k S.1)) :
    (⟨_, v⟩ : TV N col) ∈ (TF N col h1).WN1 := by
  have hX : (TF N col h1).DN (TF N col h1).WN1 := DF.WN1_DN
  have w' : wd (T.dag k S.1) = .zero := w
  have lS : ev S.1 < ev (T.dag k S.1) := by rw [ev_dag w']; exact lt_dg _ _
  have r0 : RgT (T.dag k S.1) := trivial
  have lI : ev (T.dag k S.1) < ev .I := by
    rw [ev_dag w', ev_I]; exact dg_lt_II (by have := hX.1 S hS; rwa [tv_lt, show (((TF N col h1).I : TV N col)).1 = T.I from rfl, ev_I] at this)
  have cell0 : ∀ b : TV N col, b < ⟨_, v⟩ → (TF N col h1).d 0 b ≠ (TF N col h1).d 0 ⟨_, v⟩ := by
    intro b hb e
    have : (⟨_, v⟩ : TV N col) ∈ (TF N col h1).d 0 b := e ▸ DF.lt_d _ 0 _
    exact lt_irrefl _ (this ⟨_, v⟩ (Or.inr (Or.inl r0)) hb)
  refine DF.lemma716' hX ⟨lI, Or.inr ⟨le_rfl, InC_sub ((mem_imv S).2 hS) lS⟩, ?_⟩ ?_ ?_ (DF.H78_of_near hX ?_)
  · refine closed_ind hX zero_mem (fun z sz hz l _ => ?_)
    rcases lt_trichotomy z S with q | rfl | q
    · exact DF.prop711 hX hS q.le (DF.C_anti hX (show S ≤ ⟨_, v⟩ from lS.le) hz)
    · exact hS
    · obtain ⟨z, vz⟩ := z
      cases z with
      | zero | add _ _ | phi _ _ => cases sz
      | Om => exact Om_mem
      | I => exact absurd (lt_trans l lI) (lt_irrefl _)
      | psi p n c =>
        rcases hz with q' | q'
        · exact (mem_imv (⟨_, vz⟩ : TV N col)).1 q'.1
        · exact absurd (psi_gap w v vz q l) (not_le.2 q'.1)
      | dag i t | Ib t | dc i t u =>
        rcases hz with q' | q'
        · exact (mem_imv (⟨_, vz⟩ : TV N col)).1 q'.1
        · exact absurd l (not_lt.2 q'.1)
  · intro b hb h
    exact absurd ⟨⟨_, v⟩, Or.inr (Or.inr (Or.inl ⟨w', k, _, rfl, Nat.zero_le _⟩)), le_rfl, hb⟩ h
  · exact fun b hb _ e => absurd e (cell0 b hb)
  · rintro i hi hiN b h2 ⟨s, hs, sl, bs⟩
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hb : b < ⟨_, v⟩ := bs.trans_le sl
    have hkN := v.dag.2
    have ik : k ≤ i := by
      by_contra hc
      exact h2 (show i + 1 < N by omega) ⟨⟨_, v⟩, Or.inr (Or.inr (Or.inl ⟨w', k, _, rfl, by omega⟩)), le_rfl, hb⟩
    refine ⟨S, hS, ?_, fun h s' hs' l' => ?_⟩
    · rintro ⟨s', hs', l1, l2⟩
      have : StS k s'.1 := by
        rcases hs' with h | h | ⟨w, j, t, h, h'⟩ | ⟨w, p, n, c, j, t, h, h', h''⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨w, j, t, h, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨w, p, n, c, j, t, h, h', by omega⟩))
      exact absurd (lt_of_le_of_lt l1 hb) (not_lt.2 (dag_least w s'.2 this l2))
    · by_contra hc; push Not at hc
      exact h2 h ⟨s', hs', hc.trans (show S ≤ ⟨_, v⟩ from lS.le), l'⟩
#print axioms lemma720
#print axioms prop722
end
end Z2Consistency.Dist
