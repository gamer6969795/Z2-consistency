/-
  F3/Sem/Eval.lean
  ================
  The ordinal ⟦x⟧ of a coded term (collapsed terms: ⟦β[ρ/S]⟧ = the collapse of ⟦β⟧), shapes of
  valid terms, semantic validity `SVt`, and the position of worlds.
-/
import Z2Consistency.F3.Sem.Closure
import Z2Consistency.F3.Core

namespace Z2Consistency.F3.Sem
set_option linter.all false
open Cardinal Ordinal Z2Consistency.F3
open Z2Consistency.F2.Sem
open Z2Consistency.Sem (O Om II II_inacc veblen_lt_ord add_lt_ord zero_lt_II Om_lt_II)

theorem size_p0 (x : T) : sizeOf (p0 x) ≤ sizeOf x := by
  induction x with
  | psi p n a ih _ _ =>
    cases p with
    | psi q m b => simp only [p0] at ih ⊢; exact ih.trans (by simp only [T.psi.sizeOf_spec]; omega)
    | _ => simp only [p0, T.psi.sizeOf_spec]; omega
  | _ => simp only [p0]; exact sizeOf_pos _
theorem p0_size (p x a : T) : sizeOf (p0 (.psi p x a)) < sizeOf (T.psi p x a) := by
  cases p with
  | psi q y b => have := size_p0 (T.psi q y b); show sizeOf (p0 (T.psi q y b)) < _; simp only [T.psi.sizeOf_spec] at *; omega
  | _ => simp only [p0, T.psi.sizeOf_spec]; omega

noncomputable def ev (x : T) : O :=
  if h : wd x ≠ .zero then sv (ev (wd x)) (ev (p0 (wd x))) (ev (un (wd x) (top (wd x)) x))
  else match x with
  | .zero => 0
  | .Om => Om
  | .I => II
  | .Ib _ => 0
  | .add x y => ev x + ev y
  | .phi b g => veblen (ev b) (ev g)
  | .dag t => dg (ev t)
  | .psi .Om _ a => psiOm (ev a)
  | .psi .I _ a => psiI (ev a)
  | .psi p x a => psiN (ev p) (ev a) (ev x) (ev (p0 (.psi p x a)))
termination_by sizeOf x
decreasing_by
  · exact (size_wd x).resolve_left h
  · exact (size_p0 _).trans_lt ((size_wd x).resolve_left h)
  · exact size_un_lt h x rfl
  all_goals (first | exact p0_size _ _ _ | (simp_wf <;> omega))

theorem ev_zero : ev .zero = 0 := by rw [ev]; simp [wd]
theorem ev_Om : ev .Om = Om := by rw [ev]; simp [wd]
theorem ev_I : ev .I = II := by rw [ev]; simp [wd]
theorem ev_add (x y : T) : ev (.add x y) = ev x + ev y := by rw [ev]; simp [wd]
theorem ev_phi (x y : T) : ev (.phi x y) = veblen (ev x) (ev y) := by rw [ev]; simp [wd]
theorem ev_dag {t : T} (h : wd (.dag t) = .zero) : ev (.dag t) = dg (ev t) := by rw [ev]; simp [h]
theorem ev_psiOm (x a : T) : ev (.psi .Om x a) = psiOm (ev a) := by rw [ev]; simp [wd]
theorem ev_psiI (x a : T) : ev (.psi .I x a) = psiI (ev a) := by rw [ev]; simp [wd]
theorem ev_psi {p x a : T} (h1 : p ≠ .Om) (h2 : p ≠ .I) (h : wd p = .zero) :
    ev (.psi p x a) = psiN (ev p) (ev a) (ev x) (ev (p0 (.psi p x a))) := by
  have h' : wd (.psi p x a) = .zero := h
  rw [ev]; simp only [h', ne_eq, not_true_eq_false, dite_false]
  cases p <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl
theorem ev_coll {x : T} (h : wd x ≠ .zero) :
    ev x = sv (ev (wd x)) (ev (p0 (wd x))) (ev (un (wd x) (top (wd x)) x)) := by
  conv_lhs => rw [ev]
  simp only [h, ne_eq, not_false_eq_true, dite_true]

/-! ### Worlds of stable terms -/

theorem inSt_facts : ∀ t : T, inSt t = true → wd t = .zero ∧ isChain t = false
  | .psi π _ a, h => by
    simp only [inSt, beq_iff_eq] at h; subst h; simp [wd, isChain, top]
  | .dag t, h => by
    simp only [inSt, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · simp [wd, isChain]
    · obtain ⟨h1, h2⟩ := inSt_facts t h; exact ⟨by simp [wd, h1, h2], rfl⟩
  | .zero, h | .Om, h | .I, h | .add _ _, h | .phi _ _, h | .Ib _, h => by simp [inSt] at h
theorem wd_dag_st {t : T} (h : stOrZero t = true) : wd (.dag t) = .zero := by
  simp only [stOrZero, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · simp [wd, isChain]
  · obtain ⟨h1, h2⟩ := inSt_facts t h; simp [wd, h1, h2]

section
variable [H : HasLC]
include H

theorem psiI_StC (a : O) : StC (psiI a) := StC_of_IsLSt (psiI_spec a).2.1

theorem ev_inSt : ∀ t : T, inSt t = true → StC (ev t) ∧ ev t < II
  | .psi π _ a, h => by
    simp only [inSt, beq_iff_eq] at h; subst h
    rw [ev_psiI]; exact ⟨psiI_StC _, (psiI_spec _).1⟩
  | .dag t, h => by
    have h0 := (inSt_facts _ h).1
    simp only [inSt, Bool.or_eq_true, beq_iff_eq] at h
    have ht : ev t < II := by
      rcases h with rfl | h
      · rw [ev_zero]; exact zero_lt_II
      · exact (ev_inSt t h).2
    rw [ev_dag h0]; exact ⟨StC_dg _, dg_lt_II ht⟩
  | .zero, h | .Om, h | .I, h | .add _ _, h | .phi _ _, h | .Ib _, h => by simp [inSt] at h

theorem ev_stOrZero (t : T) (h : stOrZero t = true) : StC (ev t) ∧ ev t < II := by
  simp only [stOrZero, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · rw [ev_zero]; exact ⟨StC_zero, zero_lt_II⟩
  · exact ev_inSt t h

theorem Om_lt_psiI (b : O) : Om < psiI b :=
  (psiI_spec b).2.2 _ (hull_om _ _) Om_lt_II
end

/-- A hull point κ below an uncountable c.ord is closed under + and φ. -/
theorem closed_of_hullpt {a κ : O} {c : Cardinal.{1}} (hc : ℵ₀ < c) (hκ : κ ≤ c.ord)
    (hcl : ∀ x, Hull a κ x → x < c.ord → x < κ) {u v : O} (hu : u < κ) (hv : v < κ) :
    u + v < κ ∧ veblen u v < κ := by
  have hu' := hu.trans_le hκ; have hv' := hv.trans_le hκ
  refine ⟨hcl _ ?_ (add_lt_ord hc hu' hv'), hcl _ ?_ (veblen_lt_ord hc hu' hv')⟩
  · rw [Hull_eq]; exact .add (.base hu) (.base hv)
  · rw [Hull_eq]; exact .phi (.base hu) (.base hv)

theorem _root_.Z2Consistency.F2.Sem.Reg.radd {κ u v : O} (h : Reg κ) (hu : u < κ) (hv : v < κ) : u + v < κ := by
  obtain ⟨c, -, h2, rfl⟩ := h; exact add_lt_ord h2 hu hv
theorem _root_.Z2Consistency.F2.Sem.Reg.rveb {κ u v : O} (h : Reg κ) (hu : u < κ) (hv : v < κ) : veblen u v < κ := by
  obtain ⟨c, -, h2, rfl⟩ := h; exact veblen_lt_ord h2 hu hv
theorem _root_.Z2Consistency.F2.Sem.Reg.rprin {κ : O} (h : Reg κ) : IsPrincipal (· + ·) κ := fun _ _ hu hv => h.radd hu hv

/-! ### Shapes of valid terms -/

theorem isOT_add {x y : T} (h : isOT (.add x y) = true) :
    isOT x = true ∧ isOT y = true ∧ isAP x = true ∧ y ≠ .zero ∧ le (head y) x = true := by
  unfold isOT at h; simp only [wd, ne_eq, not_true_eq_false, dite_false, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
theorem isOT_phi {b g : T} (h : isOT (.phi b g) = true) :
    isOT b = true ∧ isOT g = true ∧ phiNF b g = true := by
  unfold isOT at h; simp only [wd, ne_eq, not_true_eq_false, dite_false, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩
theorem isOT_zero : isOT .zero = true := by unfold isOT; simp [wd]
theorem isOT_Om : isOT .Om = true := by unfold isOT; simp [wd]
theorem isOT_I : isOT .I = true := by unfold isOT; simp [wd]
theorem isOT_dag {t : T} (h : isOT (.dag t) = true) (h0 : wd (.dag t) = .zero) :
    isOT t = true ∧ stOrZero t = true := by
  unfold isOT at h
  simp only [h0, ne_eq, not_true_eq_false, dite_false, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
  rcases h with rfl | ⟨h1, h2⟩
  · exact ⟨isOT_zero, by simp [stOrZero]⟩
  · exact ⟨h1, by simp [stOrZero, h2]⟩
theorem isOT_dag_mk {t : T} (h : isOT t = true) (h' : stOrZero t = true) : isOT (.dag t) = true := by
  have h0 := wd_dag_st h'
  unfold isOT; simp only [stOrZero, Bool.or_eq_true, beq_iff_eq] at h'
  simp only [h0, ne_eq, not_true_eq_false, dite_false, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
  exact h'.imp id (fun q => ⟨h, q⟩)

/-- Data of a valid collapsed term. -/
structure CO (x : T) : Prop where
  r0 : wd (wd x) = .zero
  ch : isChain (wd x) = true
  rO : isOT (wd x) = true
  bO : isOT (un (wd x) (top (wd x)) x) = true
  b0 : wd (un (wd x) (top (wd x)) x) = .zero
  lS : lt (top (wd x)) (un (wd x) (top (wd x)) x) = true
  ok : cok (top (wd x)) (un (wd x) (top (wd x)) x) = true
  mM : Klt (wd x) (un (wd x) (top (wd x)) x) (p0 (wd x)) = true
  cu : cx (wd x) (top (wd x)) (un (wd x) (top (wd x)) x) = x
theorem isOT_coll {x : T} (h : isOT x = true) (hw : wd x ≠ .zero) : CO x := by
  unfold isOT at h
  simp only [hw, ne_eq, not_false_eq_true, dite_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
theorem isOT_psi_sub {p x a : T} (h : isOT (.psi p x a) = true) :
    isOT p = true ∧ isOT x = true ∧ isOT a = true := by
  unfold isOT at h
  split at h
  · simp only [Bool.and_eq_true] at h; exact ⟨h.2.1.1, h.2.1.2, h.2.2⟩
  · simp only [Bool.and_eq_true] at h; exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
theorem isOT_dag_sub {t : T} (h : isOT (.dag t) = true) : isOT t = true := by
  by_cases h0 : wd (.dag t) = .zero
  · exact (isOT_dag h h0).1
  · unfold isOT at h
    simp only [h0, ne_eq, not_false_eq_true, dite_true, Bool.and_eq_true] at h; exact h.2

theorem wd_psi (p x a : T) : wd (.psi p x a) = wd p := rfl
theorem top_valid : ∀ p s : T, isOT p = true → wd p = .zero → top p = .dag s → isOT s = true ∧ stOrZero s = true := by
  intro p s hp h0 h
  induction p with
  | psi q x a ih _ _ => exact ih (isOT_psi_sub hp).1 h0 h
  | dag t => simp only [top, T.dag.injEq] at h; subst h; exact isOT_dag hp h0
  | _ => simp [top] at h

/-- The shape of a valid uncollapsed ψ-term. -/
theorem isOT_psi {p x a : T} (h : isOT (.psi p x a) = true) (h0 : wd p = .zero) :
    (p = .Om ∧ x = .zero) ∨ (p = .I ∧ x = .zero) ∨
     (p ≠ .Om ∧ p ≠ .I ∧ ∃ s, top p = .dag s ∧ isOT s = true ∧ stOrZero s = true) := by
  have hp := (isOT_psi_sub h).1
  have h0' : wd (.psi p x a) = .zero := h0
  unfold isOT at h; simp only [h0', ne_eq, not_true_eq_false, dite_false, Bool.and_eq_true] at h
  cases p with
  | Om => simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact Or.inl ⟨rfl, h.2.1⟩
  | I => simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact Or.inr (Or.inl ⟨rfl, h.2.1⟩)
  | dag s => exact Or.inr (Or.inr ⟨by simp, by simp, s, rfl, isOT_dag hp h0⟩)
  | psi q y b =>
    simp only [Bool.and_eq_true] at h
    have hc := h.2.1.1.1.1.1
    have hc : (match top q with | .dag _ => true | _ => false) = true := hc
    split at hc
    · next s e => exact Or.inr (Or.inr ⟨by simp, by simp, s, e, top_valid q s (isOT_psi_sub hp).1 h0 e⟩)
    · simp at hc
  | _ => simp at h

theorem p0_valid : ∀ x : T, isOT x = true → isOT (p0 x) = true := by
  intro x
  induction x with
  | psi p n a ih _ _ =>
    intro h
    cases p with
    | psi q y b => exact ih (isOT_psi_sub h).1
    | _ => exact (isOT_psi_sub h).2.2
  | _ => intro _; exact isOT_zero
theorem chain_top {r : T} (h : isChain r = true) : ∃ p x b s, r = .psi p x b ∧ top p = .dag s := by
  cases r with
  | psi p x b =>
    have h : (match top p with | .dag _ => true | _ => false) = true := h
    split at h
    · next s e => exact ⟨p, x, b, s, rfl, e⟩
    · simp at h
  | _ => simp [isChain] at h

/-! ### Semantic validity -/

/-- The closure-hull index of ψ^ν_π(b). -/
noncomputable def ixT (b x : T) : O := ix (ev b) (ev x)

/-- Uncollapsed ψ-terms: normal form. -/
def SV0 : T → Prop
  | .psi .Om _ c => Hull (B * ev c) 0 (ev c)
  | .psi .I _ c => Hull (B * ev c) (psiI (ev c)) (ev c)
  | .psi p x c => NF (ev p) (ev c) (ev x) (ev (p0 (.psi p x c))) ∧
      ev (p0 (.psi p x c)) ≤ ev c ∧ ev x < B
  | _ => True
theorem SV0_psi {p x a : T} (h1 : p ≠ .Om) (h2 : p ≠ .I) : SV0 (.psi p x a) ↔
    (NF (ev p) (ev a) (ev x) (ev (p0 (.psi p x a))) ∧ ev (p0 (.psi p x a)) ≤ ev a ∧ ev x < B) := by
  cases p with
  | Om => exact absurd rfl h1
  | I => exact absurd rfl h2
  | _ => exact Iff.rfl
/-- ⟦t⟧ is the collapse of ⟦t uncollapsed⟧, in the world r. -/
def CT (r t : T) : Prop := CL (ev r) (ev (p0 r)) (ev (top r)) (ev (un r (top r) t)) (ev t)
def SVt (x : T) : Prop := (wd x = .zero → SV0 x) ∧ (wd x ≠ .zero →
  Hull (B * ev (p0 (wd x))) (ev (wd x)) (ev (un (wd x) (top (wd x)) x)) ∧
  ev (top (wd x)) < ev (un (wd x) (top (wd x)) x) ∧
  match x with
  | .dag t => CT (wd x) t
  | .psi p n a => CT (wd x) p ∧ CT (wd x) n ∧ CT (wd x) a
  | _ => True)

def VB (M : Nat) : Prop := ∀ z : T, sizeOf z ≤ M → isOT z = true → SVt z
def SB (M S : Nat) : Prop := ∀ u v : T, sizeOf u ≤ M → sizeOf v ≤ M → sizeOf u + sizeOf v < S →
  isOT u = true → isOT v = true → lt u v = true → ev u < ev v

macro "sz" : tactic => `(tactic| (simp (config := {failIfUnchanged := false}) only
  [T.add.sizeOf_spec, T.phi.sizeOf_spec, T.psi.sizeOf_spec, T.dag.sizeOf_spec, T.Ib.sizeOf_spec,
   T.zero.sizeOf_spec, T.Om.sizeOf_spec, T.I.sizeOf_spec] at *; omega))

section
variable [H : HasLC]
include H

/-- A valid uncollapsed ψ^ν_π(b) is below π and closed for its hull. -/
theorem psi_facts {M : Nat} (HV : VB M) {p x b : T} (hx : isOT (.psi p x b) = true) (h0 : wd p = .zero)
    (hxM : sizeOf (T.psi p x b) ≤ M) :
    ev (.psi p x b) < ev p ∧
      ∀ z, Hull (ixT b x) (ev (.psi p x b)) z → z < ev p → z < ev (.psi p x b) := by
  have hv := (HV _ hxM hx).1 h0
  rcases isOT_psi hx h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, -⟩
  · simp only [ixT, ev_zero, ix_zero, ev_psiOm, ev_Om]; exact ⟨(psiOm_spec _).1, (psiOm_spec _).2⟩
  · simp only [ixT, ev_zero, ix_zero, ev_psiI, ev_I]; exact ⟨(psiI_spec _).1, (psiI_spec _).2.2⟩
  · rw [SV0_psi h1 h2] at hv; rw [ev_psi h1 h2 h0]; exact ⟨hv.1.lt, hv.1.cl⟩

/-- Position of uncollapsed chain values: T < ψ < T^†. -/
theorem chain_pos {M : Nat} (HV : VB M) : ∀ p x b s : T, isOT (.psi p x b) = true → wd p = .zero →
    sizeOf (T.psi p x b) ≤ M → top p = .dag s →
    ev s < ev (.psi p x b) ∧ ev (.psi p x b) < dg (ev s) := by
  intro p
  induction p with
  | psi q y c ih _ _ =>
    intro x b s hx h0 hM ht
    obtain ⟨i1, i2⟩ := ih y c s (isOT_psi_sub hx).1 h0 (by sz) ht
    have hs := (ev_stOrZero s (top_valid _ s (isOT_psi_sub hx).1 h0 ht).2).1
    have hv := (SV0_psi (by simp) (by simp)).1 ((HV _ hM hx).1 h0)
    rw [ev_psi (by simp) (by simp) h0]
    exact ⟨hv.1.unique hs i1 i2.le, hv.1.lt.trans i2⟩
  | dag t =>
    intro x b s hx h0 hM ht
    simp only [top, T.dag.injEq] at ht; subst ht
    have hs := (ev_stOrZero t (isOT_dag (isOT_psi_sub hx).1 h0).2).1
    have hv := (SV0_psi (by simp) (by simp)).1 ((HV _ hM hx).1 h0)
    rw [ev_psi (by simp) (by simp) h0]
    rw [ev_dag h0] at hv ⊢
    exact ⟨hv.1.unique hs (lt_dg _) le_rfl, hv.1.lt⟩
  | _ => intro x b s _ _ _ ht; simp [top] at ht

end
end Z2Consistency.F3.Sem
