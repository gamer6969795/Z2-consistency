/-
  F2/Sem/Eval.lean
  ================
  The ordinal ⟦x⟧ of a coded term, shapes of valid terms, and semantic validity `SVt`.
-/
import Z2Consistency.F2.Sem.Closure
import Z2Consistency.F2.Core

namespace Z2Consistency.F2.Sem
set_option linter.all false
open Cardinal Ordinal Z2Consistency.F2
open Z2Consistency.Sem (O Om II II_inacc veblen_lt_ord add_lt_ord zero_lt_II Om_lt_II)

/-- (⟦ψ^x_p(a)⟧, ⟦p₀⟧) from (⟦p⟧, ⟦p₀(p)⟧), ⟦x⟧, ⟦a⟧. -/
noncomputable def psV (p : T) (P : O × O) (x a : O) : O × O :=
  match p with
  | .Om => (psiOm a, a)
  | .I => (psiI a, a)
  | .psi _ _ _ => (psiN P.1 a x P.2, P.2)
  | _ => (psiN P.1 a x a, a)
/-- (⟦x⟧, ⟦p₀(x)⟧). -/
noncomputable def evp : T → O × O
  | .zero => (0, 0)
  | .Om => (Om, 0)
  | .I => (II, 0)
  | .add x y => ((evp x).1 + (evp y).1, 0)
  | .phi b g => (veblen (evp b).1 (evp g).1, 0)
  | .dag t => (dg (evp t).1, 0)
  | .psi p x a => psV p (evp p) (evp x).1 (evp a).1
noncomputable def ev (x : T) : O := (evp x).1

theorem evp_snd (x : T) : (evp x).2 = ev (p0 x) := by
  induction x with
  | psi p x a ih _ _ => cases p <;> first | rfl | exact ih
  | _ => rfl

theorem ev_psi {p x a : T} (h1 : p ≠ .Om) (h2 : p ≠ .I) :
    ev (.psi p x a) = psiN (ev p) (ev a) (ev x) (ev (p0 (.psi p x a))) := by
  cases p with
  | Om => exact absurd rfl h1
  | I => exact absurd rfl h2
  | psi q y b =>
    show psiN _ _ _ (evp (T.psi q y b)).2 = _
    rw [evp_snd]; rfl
  | _ => rfl
theorem ev_dag (t : T) : ev (.dag t) = dg (ev t) := rfl
theorem ev_psiOm (x a : T) : ev (.psi .Om x a) = psiOm (ev a) := rfl
theorem ev_psiI (x a : T) : ev (.psi .I x a) = psiI (ev a) := rfl
theorem ev_zero : ev .zero = 0 := rfl

section
variable [H : HasLC]
include H

theorem psiI_StC (a : O) : StC (psiI a) := StC_of_IsLSt (psiI_spec a).2.1

theorem ev_inSt : ∀ t : T, inSt t = true → StC (ev t) ∧ ev t < II
  | .psi π _ a, h => by
    simp only [inSt, beq_iff_eq] at h; subst h
    exact ⟨psiI_StC _, (psiI_spec _).1⟩
  | .dag t, h => by
    simp only [inSt, Bool.or_eq_true, beq_iff_eq] at h
    have ht : ev t < II := by
      rcases h with rfl | h
      · exact zero_lt_II
      · exact (ev_inSt t h).2
    exact ⟨StC_dg _, dg_lt_II ht⟩
  | .zero, h | .Om, h | .I, h | .add _ _, h | .phi _ _, h => by simp [inSt] at h

theorem ev_stOrZero (t : T) (h : stOrZero t = true) : StC (ev t) ∧ ev t < II := by
  simp only [stOrZero, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact ⟨StC_zero, zero_lt_II⟩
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

theorem Reg.add {κ u v : O} (h : Reg κ) (hu : u < κ) (hv : v < κ) : u + v < κ := by
  obtain ⟨c, -, h2, rfl⟩ := h; exact add_lt_ord h2 hu hv
theorem Reg.veb {κ u v : O} (h : Reg κ) (hu : u < κ) (hv : v < κ) : veblen u v < κ := by
  obtain ⟨c, -, h2, rfl⟩ := h; exact veblen_lt_ord h2 hu hv
theorem Reg.prin {κ : O} (h : Reg κ) : IsPrincipal (· + ·) κ := fun _ _ hu hv => h.add hu hv

/-! ### Shapes of valid terms -/

theorem isOT_add {x y : T} (h : isOT (.add x y) = true) :
    isOT x = true ∧ isOT y = true ∧ isAP x = true := by
  unfold isOT at h; simp only [Bool.and_eq_true] at h; exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2⟩
theorem isOT_phi {b g : T} (h : isOT (.phi b g) = true) :
    isOT b = true ∧ isOT g = true ∧ phiNF b g = true := by
  unfold isOT at h; simp only [Bool.and_eq_true] at h; exact ⟨h.1.1, h.1.2, h.2⟩
theorem isOT_zero : isOT .zero = true := by unfold isOT; rfl
theorem isOT_Om : isOT .Om = true := by unfold isOT; rfl
theorem isOT_I : isOT .I = true := by unfold isOT; rfl
theorem isOT_dag {t : T} (h : isOT (.dag t) = true) : isOT t = true ∧ stOrZero t = true := by
  unfold isOT at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
  rcases h with rfl | ⟨h1, h2⟩
  · exact ⟨isOT_zero, by simp [stOrZero]⟩
  · exact ⟨h1, by simp [stOrZero, h2]⟩

theorem isOT_psi_sub {p x a : T} (h : isOT (.psi p x a) = true) :
    isOT p = true ∧ isOT x = true ∧ isOT a = true := by
  unfold isOT at h; simp only [Bool.and_eq_true] at h; exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

theorem top_valid : ∀ p s : T, isOT p = true → top p = .dag s → isOT s = true ∧ stOrZero s = true := by
  intro p s hp h
  induction p with
  | psi q x a ih _ _ => exact ih (isOT_psi_sub hp).1 h
  | dag t => simp only [top, T.dag.injEq] at h; subst h; exact isOT_dag hp
  | _ => simp [top] at h

/-- The shape of a valid ψ-term. -/
theorem isOT_psi {p x a : T} (h : isOT (.psi p x a) = true) :
    (p = .Om ∧ x = .zero) ∨ (p = .I ∧ x = .zero) ∨
     (p ≠ .Om ∧ p ≠ .I ∧ ∃ s, top p = .dag s ∧ isOT s = true ∧ stOrZero s = true) := by
  have hp := (isOT_psi_sub h).1
  cases p with
  | Om => unfold isOT at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact Or.inl ⟨rfl, h.2.1⟩
  | I => unfold isOT at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact Or.inr (Or.inl ⟨rfl, h.2.1⟩)
  | dag s => exact Or.inr (Or.inr ⟨by simp, by simp, s, rfl, isOT_dag hp⟩)
  | psi q y b =>
    unfold isOT at h; simp only [Bool.and_eq_true] at h
    have hc := h.2.1.1.1.1.1
    have hc : (match top q with | .dag _ => true | _ => false) = true := hc
    split at hc
    · next s e => exact Or.inr (Or.inr ⟨by simp, by simp, s, e, top_valid q s (isOT_psi_sub hp).1 e⟩)
    · simp at hc
  | _ => unfold isOT at h; simp at h

theorem p0_size (p x a : T) : sizeOf (p0 (.psi p x a)) < sizeOf (T.psi p x a) := by
  induction p generalizing x a with
  | psi q y b ih _ _ =>
    have := ih y b
    show sizeOf (p0 (T.psi q y b)) < _
    simp only [T.psi.sizeOf_spec] at *; omega
  | _ => simp only [p0, T.psi.sizeOf_spec]; omega
theorem p0_valid : ∀ p x a : T, isOT (.psi p x a) = true → isOT (p0 (.psi p x a)) = true := by
  intro p
  induction p with
  | psi q y b ih _ _ => intro x a h; exact ih y b (isOT_psi_sub h).1
  | _ => intro x a h; exact (isOT_psi_sub h).2.2

/-! ### Semantic validity -/

/-- The closure-hull index of ψ^ν_π(b). -/
noncomputable def ixT (b x : T) : O := ix (ev b) (ev x)

def SVt : T → Prop
  | .psi .Om _ c => Hull (B * ev c) 0 (ev c)
  | .psi .I _ c => Hull (B * ev c) (psiI (ev c)) (ev c)
  | .psi p x c => NF (ev p) (ev c) (ev x) (ev (p0 (.psi p x c))) ∧
      ev (p0 (.psi p x c)) ≤ ev c ∧ ev x < B
  | _ => True
theorem SVt_psi {p x a : T} (h1 : p ≠ .Om) (h2 : p ≠ .I) : SVt (.psi p x a) ↔
    (NF (ev p) (ev a) (ev x) (ev (p0 (.psi p x a))) ∧ ev (p0 (.psi p x a)) ≤ ev a ∧ ev x < B) := by
  cases p with
  | Om => exact absurd rfl h1
  | I => exact absurd rfl h2
  | _ => exact Iff.rfl

def VB (M : Nat) : Prop := ∀ z : T, sizeOf z ≤ M → isOT z = true → SVt z
def SB (M S : Nat) : Prop := ∀ u v : T, sizeOf u ≤ M → sizeOf v ≤ M → sizeOf u + sizeOf v < S →
  isOT u = true → isOT v = true → lt u v = true → ev u < ev v

macro "sz" : tactic => `(tactic| (simp (config := {failIfUnchanged := false}) only
  [T.add.sizeOf_spec, T.phi.sizeOf_spec, T.psi.sizeOf_spec, T.dag.sizeOf_spec,
   T.zero.sizeOf_spec, T.Om.sizeOf_spec, T.I.sizeOf_spec] at *; omega))

section
variable [H : HasLC]
include H

/-- A valid ψ^ν_π(b) is below π and closed for its hull. -/
theorem psi_facts {M : Nat} (HV : VB M) {p x b : T} (hx : isOT (.psi p x b) = true)
    (hxM : sizeOf (T.psi p x b) ≤ M) :
    ev (.psi p x b) < ev p ∧
      ∀ z, Hull (ixT b x) (ev (.psi p x b)) z → z < ev p → z < ev (.psi p x b) := by
  have hv := HV _ hxM hx
  rcases isOT_psi hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, -⟩
  · simp only [ixT, ev_zero, ix_zero, ev_psiOm]; exact ⟨(psiOm_spec _).1, (psiOm_spec _).2⟩
  · simp only [ixT, ev_zero, ix_zero, ev_psiI]; exact ⟨(psiI_spec _).1, (psiI_spec _).2.2⟩
  · rw [SVt_psi h1 h2] at hv; rw [ev_psi h1 h2]; exact ⟨hv.1.lt, hv.1.cl⟩

theorem ev_lt_B {M : Nat} (HV : VB M) : ∀ x : T, isOT x = true → sizeOf x ≤ M → ev x < B := by
  intro x
  induction x with
  | zero => intros; exact B_pos
  | Om => intros; exact Om_lt_II.trans II_lt_B
  | I => intros; exact II_lt_B
  | add u v ihu ihv => intro h hM; exact B_reg.add (ihu (isOT_add h).1 (by sz)) (ihv (isOT_add h).2.1 (by sz))
  | phi u v ihu ihv => intro h hM; exact B_reg.veb (ihu (isOT_phi h).1 (by sz)) (ihv (isOT_phi h).2.1 (by sz))
  | dag t _ => intro h _; exact (dg_lt_II (ev_stOrZero t (isOT_dag h).2).2).trans II_lt_B
  | psi p x b ih _ _ => intro h hM; exact (psi_facts HV h hM).1.trans (ih (isOT_psi_sub h).1 (by sz))

theorem ixT_lt {M : Nat} (HV : VB M) {p x b : T} (hx : isOT (.psi p x b) = true)
    (hxM : sizeOf (T.psi p x b) ≤ M) {c : O} (h : ev b < c) : ixT b x < B * c :=
  ix_lt_B h (ev_lt_B HV x (isOT_psi_sub hx).2.1 (by sz))

theorem NF.unique {π b ν p s : O} (h : NF π b ν p) (hs : StC s) (h1 : s < π) (h2 : π ≤ dg s) :
    s < psiN π b ν p := by
  obtain ⟨c, c1, c2, -, c4, -⟩ := h.bt
  rcases lt_or_ge c s with l | l
  · exact absurd (c4.trans (dg_le_StC hs l)) (not_le.2 h1)
  · exact l.trans_lt c2

/-- Position of chain values: T < ψ < T^†. -/
theorem chain_pos {M : Nat} (HV : VB M) : ∀ p x b s : T, isOT (.psi p x b) = true →
    sizeOf (T.psi p x b) ≤ M → top p = .dag s →
    ev s < ev (.psi p x b) ∧ ev (.psi p x b) < dg (ev s) := by
  intro p
  induction p with
  | psi q y c ih _ _ =>
    intro x b s hx hM ht
    obtain ⟨i1, i2⟩ := ih y c s (isOT_psi_sub hx).1 (by sz) ht
    have hs := (ev_stOrZero s (top_valid _ s (isOT_psi_sub hx).1 ht).2).1
    have hv := (SVt_psi (by simp) (by simp)).1 (HV _ hM hx)
    rw [ev_psi (by simp) (by simp)]
    exact ⟨hv.1.unique hs i1 i2.le, hv.1.lt.trans i2⟩
  | dag t =>
    intro x b s hx hM ht
    simp only [top, T.dag.injEq] at ht; subst ht
    have hs := (ev_stOrZero t (isOT_dag (isOT_psi_sub hx).1).2).1
    have hv := (SVt_psi (by simp) (by simp)).1 (HV _ hM hx)
    rw [ev_psi (by simp) (by simp)]
    exact ⟨hv.1.unique hs (lt_dg _) le_rfl, hv.1.lt⟩
  | _ => intro x b s _ _ ht; simp [top] at ht
end

/-! ### Hull closure, packaged -/

theorem hull_add {a β x y : O} (hx : Hull a β x) (hy : Hull a β y) : Hull a β (x + y) := by
  rw [Hull_eq] at *; exact .add hx hy
theorem hull_phi {a β x y : O} (hx : Hull a β x) (hy : Hull a β y) : Hull a β (veblen x y) := by
  rw [Hull_eq] at *; exact .phi hx hy
theorem hull_dag {a β x : O} (hx : Hull a β x) (h1 : x < II) (h2 : StC x) : Hull a β (dg x) := by
  rw [Hull_eq] at *; exact .dag hx h1 h2
theorem hull_psiO {a β b : O} (hb : B * b < a) (h1 : Hull a β b) (h2 : Hull (B * b) (psiOm b) b) :
    Hull a β (psiOm b) := by
  rw [Hull_eq] at h1 ⊢; exact .psiO hb h1 h2
theorem hull_psiI {a β b : O} (hb : B * b < a) (h1 : Hull a β b) (h2 : Hull (B * b) (psiI b) b) :
    Hull a β (psiI b) := by
  rw [Hull_eq] at h1 ⊢; exact .psiI hb h1 h2
theorem hull_psiN {a β π b ν p : O} (hb : ix b ν < a) (hp : p ≤ b) (hν : ν < B) (h : NF π b ν p)
    (h1 : Hull a β π) (h2 : Hull a β b) (h3 : Hull a β ν) (h4 : Hull a β p) :
    Hull a β (psiN π b ν p) := by
  rw [Hull_eq] at h1 h2 h3 h4 ⊢; exact .psiN hb hp hν h1 h2 h3 h4 h

end Z2Consistency.F2.Sem
