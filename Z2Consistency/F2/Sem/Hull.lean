/-
  F2/Sem/Hull.lean
  ================
  Hulls and collapses.  Hulls are indexed by B·a + ν, B = 𝕀⁺, i.e. by (a, ν) lexicographically,
  where ν = o(f) is the code of the finite function.  The collapse ψ^ν_π(a) with parameter
  p = p₀ is the least κ < π in M_{C_p}(ν) that is closed for the hull C_{(a,ν)}, with
  π, a, ν, p ∈ C_a(κ)  (cf. Def. 3.8.3).
-/
import Z2Consistency.F2.Sem.Basic

namespace Z2Consistency.F2.Sem
set_option linter.all false
open Cardinal Ordinal
open Z2Consistency.Sem (O Om II II_inacc)

noncomputable def B : O := (Order.succ (Cardinal.univ.{0,1})).ord
noncomputable def ix (b ν : O) : O := B * b + ν

abbrev HullFam (a : O) := ∀ b, b < a → O → O → Prop

noncomputable def psiOmOf (C : O → O → Prop) : O :=
  sInf {β | β = Om ∨ ∀ x, C β x → x < Om → x < β}
noncomputable def psiIOf (C : O → O → Prop) : O :=
  sInf {κ | κ = II ∨ (IsLSt κ ∧ ∀ x, C κ x → x < II → x < κ)}
/-- The defining property of κ = ψ^ν_π(b), C = C_{(b,ν)}, C0 = C_b, Cp = C_p. -/
structure NP (C C0 Cp : O → O → Prop) (π b ν p κ : O) : Prop where
  lt : κ < π
  bt : ∃ c, StC c ∧ c < κ ∧ Om < κ ∧ π ≤ dg c ∧ dg c < II
  mc : κ ∈ Mc Cp ν
  cl : ∀ x, C κ x → x < π → x < κ
  np : C0 κ π
  nb : C0 κ b
  nx : C0 κ ν
  nq : C0 κ p
noncomputable def psiNOf (C C0 Cp : O → O → Prop) (π b ν p : O) : O :=
  sInf {κ | κ = π ∨ NP C C0 Cp π b ν p κ}

theorem B_le_ix (b ν : O) : B * b ≤ ix b ν := le_self_add
theorem Bp_lt {p b ν a : O} (hp : p ≤ b) (hb : ix b ν < a) : B * p < a :=
  ((mul_le_mul_right hp _).trans (B_le_ix b ν)).trans_lt hb

inductive Gen (a : O) (R : HullFam a) (β : O) : O → Prop
  | base {x : O} : x < β → Gen a R β x
  | zero : Gen a R β 0
  | om : Gen a R β Om
  | ii : Gen a R β II
  | add {x y : O} : Gen a R β x → Gen a R β y → Gen a R β (x + y)
  | phi {x y : O} : Gen a R β x → Gen a R β y → Gen a R β (veblen x y)
  | dag {x : O} : Gen a R β x → x < II → StC x → Gen a R β (dg x)
  | psiO {b : O} (hb : B * b < a) : Gen a R β b →
      R _ hb (psiOmOf (R _ hb)) b → Gen a R β (psiOmOf (R _ hb))
  | psiI {b : O} (hb : B * b < a) : Gen a R β b → R _ hb (psiIOf (R _ hb)) b →
      Gen a R β (psiIOf (R _ hb))
  | psiN {π b ν p : O} (hb : ix b ν < a) (hp : p ≤ b) (hν : ν < B) :
      Gen a R β π → Gen a R β b → Gen a R β ν → Gen a R β p →
      NP (R _ hb) (R _ ((B_le_ix b ν).trans_lt hb)) (R _ (Bp_lt hp hb)) π b ν p
        (psiNOf (R _ hb) (R _ ((B_le_ix b ν).trans_lt hb)) (R _ (Bp_lt hp hb)) π b ν p) →
      Gen a R β (psiNOf (R _ hb) (R _ ((B_le_ix b ν).trans_lt hb)) (R _ (Bp_lt hp hb)) π b ν p)

def Hull : O → O → O → Prop :=
  WellFounded.fix (C := fun _ => O → O → Prop) Ordinal.lt_wf (fun a R => Gen a R)

theorem Hull_eq (a β x : O) : Hull a β x ↔ Gen a (fun b _ => Hull b) β x := by
  unfold Hull; rw [WellFounded.fix_eq]

noncomputable def psiOm (a : O) : O := psiOmOf (Hull (B * a))
noncomputable def psiI (a : O) : O := psiIOf (Hull (B * a))
noncomputable def psiN (π b ν p : O) : O :=
  psiNOf (Hull (ix b ν)) (Hull (B * b)) (Hull (B * p)) π b ν p
/-- ψ^ν_π(b) is a normal form with value below π. -/
abbrev NF (π b ν p : O) : Prop :=
  NP (Hull (ix b ν)) (Hull (B * b)) (Hull (B * p)) π b ν p (psiN π b ν p)

theorem Gen_mono {a a' β β' : O} (ha : a ≤ a') (hβ : β ≤ β') {x : O}
    (h : Gen a (fun b _ => Hull b) β x) : Gen a' (fun b _ => Hull b) β' x := by
  induction h with
  | base hx => exact .base (lt_of_lt_of_le hx hβ)
  | zero => exact .zero
  | om => exact .om
  | ii => exact .ii
  | add _ _ ih1 ih2 => exact .add ih1 ih2
  | phi _ _ ih1 ih2 => exact .phi ih1 ih2
  | dag _ hx hc ih => exact .dag ih hx hc
  | psiO hb _ h2 ih => exact .psiO (lt_of_lt_of_le hb ha) ih h2
  | psiI hb _ h2 ih => exact .psiI (lt_of_lt_of_le hb ha) ih h2
  | psiN hb hp hν _ _ _ _ h ih1 ih2 ih3 ih4 =>
    exact .psiN (lt_of_lt_of_le hb ha) hp hν ih1 ih2 ih3 ih4 h

theorem Hull_mono {a a' β β' x : O} (ha : a ≤ a') (hβ : β ≤ β') (h : Hull a β x) :
    Hull a' β' x := by
  rw [Hull_eq] at h ⊢; exact Gen_mono ha hβ h

/-! ### The index -/

theorem II_pos : (0 : O) < II := Z2Consistency.Sem.zero_lt_II
theorem B_reg : Reg B := ⟨_, Cardinal.isRegular_succ II_inacc.aleph0_lt.le,
  II_inacc.aleph0_lt.trans (Order.lt_succ _), rfl⟩
theorem II_lt_B : II < B := Cardinal.ord_lt_ord.2 (Order.lt_succ _)
theorem B_pos : (0 : O) < B := B_reg.pos
theorem B_lt {b c : O} : B * b < B * c ↔ b < c := mul_lt_mul_iff_right₀ B_pos
theorem B_le {b c : O} (h : b ≤ c) : B * b ≤ B * c := mul_le_mul_right h _

theorem ix_lt_B {b c ν : O} (h : b < c) (hν : ν < B) : ix b ν < B * c :=
  calc ix b ν < B * b + B := (add_lt_add_iff_left _).2 hν
    _ = B * (b + 1) := by rw [mul_add, mul_one]
    _ ≤ B * c := mul_le_mul_right (Order.add_one_le_of_lt h) _
theorem ix_zero (b : O) : ix b 0 = B * b := by simp [ix]
theorem ix_mono {b ν μ : O} (h : ν < μ) : ix b ν < ix b μ := (add_lt_add_iff_left _).2 h

end Z2Consistency.F2.Sem
