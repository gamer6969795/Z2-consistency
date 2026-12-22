/-
  Sem/Hull.lean
  =============
  Skolem hulls C_a(β) and the collapsing functions ψ_Ω, ψ_𝕀, ψ_S
  (Def. 3.8 of arXiv:2311.12459v4, N = 1, finite functions f = ∅; the
  Mahlo-class condition κ ∈ Mh(∅) is dropped, as F₀ never uses it).
  Defined simultaneously by well-founded recursion on a.
-/
import Z2Consistency.Sem.Basic

namespace Z2Consistency.Sem
open Cardinal Ordinal

/-- Hulls of earlier stages: `R b hb β x` means x ∈ C_b(β). -/
abbrev HullFam (a : O) := ∀ b, b < a → O → O → Prop

/-- Limits of † (stand-in for LSt₁): positive and closed under †. -/
def IsLSt (κ : O) : Prop := 0 < κ ∧ ∀ x < κ, dg x < κ

/-- ψ_Ω(b) from C = C_b:  min({Ω} ∪ {β : C_b(β) ∩ Ω ⊆ β})  (Def. 3.8.4). -/
noncomputable def psiOmOf (C : O → O → Prop) : O :=
  sInf {β | β = Om ∨ ∀ x, C β x → x < Om → x < β}

/-- ψ_𝕀(b) from C = C_b:  min({𝕀} ∪ {κ ∈ LSt : C_b(κ) ∩ 𝕀 ⊆ κ})  (Def. 3.8.4). -/
noncomputable def psiIOf (C : O → O → Prop) : O :=
  sInf {κ | κ = II ∨ (IsLSt κ ∧ ∀ x, C κ x → x < II → x < κ)}

/-- ψ_π(b) from C = C_b: least κ < π with C_b(κ) ∩ π ⊆ κ and {π, b} ⊆ C_b(κ),
    otherwise π  (Def. 3.8.3 with f = ∅). -/
noncomputable def psiSOf (C : O → O → Prop) (π b : O) : O :=
  sInf {κ | κ = π ∨ (κ < π ∧ (∀ x, C κ x → x < π → x < κ) ∧ C κ π ∧ C κ b)}

/-- One stage of the inductive definition of C_a(β)  (Def. 3.8.1). -/
inductive Gen (a : O) (R : HullFam a) (β : O) : O → Prop
  | base {x : O} : x < β → Gen a R β x
  | zero : Gen a R β 0
  | om : Gen a R β Om
  | ii : Gen a R β II
  | add {x y : O} : Gen a R β x → Gen a R β y → Gen a R β (x + y)
  | phi {x y : O} : Gen a R β x → Gen a R β y → Gen a R β (veblen x y)
  | dag {x : O} : Gen a R β x → x < II → StC x → Gen a R β (dg x)
  | psiO {b : O} (hb : b < a) : Gen a R β b →
      R b hb (psiOmOf (R b hb)) b → Gen a R β (psiOmOf (R b hb))
  | psiI {b : O} (hb : b < a) : Gen a R β b → R b hb (psiIOf (R b hb)) b →
      Gen a R β (psiIOf (R b hb))
  | psiS {π b : O} (hb : b < a) : Gen a R β π → (∃ y, y < II ∧ π = dg y) → Gen a R β b →
      R b hb (psiSOf (R b hb) π b) π → R b hb (psiSOf (R b hb) π b) b →
      Gen a R β (psiSOf (R b hb) π b)

/-- C_a(β), by well-founded recursion on a. -/
def Hull : O → O → O → Prop :=
  WellFounded.fix (C := fun _ => O → O → Prop) Ordinal.lt_wf (fun a R => Gen a R)

theorem Hull_eq (a β x : O) : Hull a β x ↔ Gen a (fun b _ => Hull b) β x := by
  unfold Hull; rw [WellFounded.fix_eq]

noncomputable def psiOm (a : O) : O := psiOmOf (Hull a)
noncomputable def psiI (a : O) : O := psiIOf (Hull a)
noncomputable def psiS (π a : O) : O := psiSOf (Hull a) π a

/-! ### Monotonicity -/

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
  | psiS hb _ hS _ h4 h5 ih1 ih3 => exact .psiS (lt_of_lt_of_le hb ha) ih1 hS ih3 h4 h5

/-- C_a(β) ⊆ C_{a'}(β') for a ≤ a', β ≤ β'. -/
theorem Hull_mono {a a' β β' x : O} (ha : a ≤ a') (hβ : β ≤ β') (h : Hull a β x) :
    Hull a' β' x := by
  rw [Hull_eq] at h ⊢; exact Gen_mono ha hβ h

end Z2Consistency.Sem
