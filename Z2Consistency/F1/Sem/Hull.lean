/-
  F1/Sem/Hull.lean
  ================
  Hulls and collapses for F₀⁺.  The hull index is an ordinal encoding the pair
  (a, ι(f)) lexicographically:  idx = B·a + ι(f),  B = 𝕀³,  ι(∅) = 0,
  ι({d ↦ ξ}) = 𝕀²·(d+1) + ξ  (d < 𝕀, ξ < 𝕀²).
  C_{B·a}(β) is the hull C_a(β) of Def. 3.8; C_{B·a+ι(f)}(β) also admits ψ^g(a) for
  ι(g) < ι(f) — this is what makes ψ^f_S(a) and ψ^g_S(a) comparable as in Prop. 3.27.5/6.
  As in Sem/ (F₀), the Mahlo-class condition is not used: F₀⁺ has no nested collapses.
-/
import Z2Consistency.Sem.Lemma337Sem

namespace Z2Consistency.F1.Sem
set_option linter.all false
open Cardinal Ordinal
open Z2Consistency.Sem (O Om II dg dgC StC IsLSt)

noncomputable def Q2 : O := II * II
noncomputable def B : O := II * II * II
/-- ι(f) for f = {d ↦ ξ} (ξ ≠ 0) or ∅ (ξ = 0). -/
noncomputable def jf (d ξ : O) : O := by
  classical exact if ξ = 0 then 0 else Q2 * (d + 1) + ξ
noncomputable def ix (b d ξ : O) : O := B * b + jf d ξ

abbrev HullFam (a : O) := ∀ b, b < a → O → O → Prop

noncomputable def psiOmOf (C : O → O → Prop) : O :=
  sInf {β | β = Om ∨ ∀ x, C β x → x < Om → x < β}
noncomputable def psiIOf (C : O → O → Prop) : O :=
  sInf {κ | κ = II ∨ (IsLSt κ ∧ ∀ x, C κ x → x < II → x < κ)}
/-- ψ^f_π(b): least κ < π that is a hull point for C = C_{ix} with {π, b} ∪ fld(f) ⊆ C0(κ),
    C0 = C_{B·b}  (Def. 3.8.3). -/
noncomputable def psiSOf (C C0 : O → O → Prop) (π b d ξ : O) : O :=
  sInf {κ | κ = π ∨ (κ < π ∧ (∀ x, C κ x → x < π → x < κ) ∧ C0 κ π ∧ C0 κ b ∧ C0 κ d ∧ C0 κ ξ)}

theorem B_le_ix (b d ξ : O) : B * b ≤ ix b d ξ := le_self_add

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
  | psiS {π b d ξ : O} (hb : ix b d ξ < a) : Gen a R β π → (∃ y, y < II ∧ π = dg y) →
      Gen a R β b → Gen a R β d → Gen a R β ξ → d < II → ξ < Q2 → (ξ = 0 → d = 0) →
      R _ ((B_le_ix b d ξ).trans_lt hb) (psiSOf (R _ hb) (R _ ((B_le_ix b d ξ).trans_lt hb)) π b d ξ) π →
      R _ ((B_le_ix b d ξ).trans_lt hb) (psiSOf (R _ hb) (R _ ((B_le_ix b d ξ).trans_lt hb)) π b d ξ) b →
      R _ ((B_le_ix b d ξ).trans_lt hb) (psiSOf (R _ hb) (R _ ((B_le_ix b d ξ).trans_lt hb)) π b d ξ) d →
      R _ ((B_le_ix b d ξ).trans_lt hb) (psiSOf (R _ hb) (R _ ((B_le_ix b d ξ).trans_lt hb)) π b d ξ) ξ →
      Gen a R β (psiSOf (R _ hb) (R _ ((B_le_ix b d ξ).trans_lt hb)) π b d ξ)

def Hull : O → O → O → Prop :=
  WellFounded.fix (C := fun _ => O → O → Prop) Ordinal.lt_wf (fun a R => Gen a R)

theorem Hull_eq (a β x : O) : Hull a β x ↔ Gen a (fun b _ => Hull b) β x := by
  unfold Hull; rw [WellFounded.fix_eq]

noncomputable def psiOm (a : O) : O := psiOmOf (Hull (B * a))
noncomputable def psiI (a : O) : O := psiIOf (Hull (B * a))
noncomputable def psiS (π a d ξ : O) : O := psiSOf (Hull (ix a d ξ)) (Hull (B * a)) π a d ξ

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
  | psiS hb _ hS _ _ _ hd hξ h0 n1 n2 n3 n4 ih1 ih2 ih3 ih4 =>
    exact .psiS (lt_of_lt_of_le hb ha) ih1 hS ih2 ih3 ih4 hd hξ h0 n1 n2 n3 n4

theorem Hull_mono {a a' β β' x : O} (ha : a ≤ a') (hβ : β ≤ β') (h : Hull a β x) :
    Hull a' β' x := by
  rw [Hull_eq] at h ⊢; exact Gen_mono ha hβ h

/-! ### The index -/

theorem II_pos : (0 : O) < II := Z2Consistency.Sem.zero_lt_II
theorem II_lim : Order.IsSuccLimit II :=
  isSuccLimit_ord Z2Consistency.Sem.II_inacc.aleph0_lt.le

theorem jf_lt {d ξ : O} (hd : d < II) (hξ : ξ < Q2) : jf d ξ < B := by
  unfold jf; split_ifs
  · exact mul_pos (mul_pos II_pos II_pos) II_pos
  · calc Q2 * (d + 1) + ξ < Q2 * (d + 1) + Q2 := (add_lt_add_iff_left _).2 hξ
      _ = Q2 * (d + 1 + 1) := by rw [mul_add Q2 (d+1) 1, mul_one]
      _ ≤ Q2 * II := mul_le_mul_right (Order.add_one_le_of_lt (II_lim.add_one_lt hd)) _
      _ = B := rfl

theorem ix_lt_B {b c d ξ : O} (h : b < c) (hd : d < II) (hξ : ξ < Q2) : ix b d ξ < B * c :=
  calc ix b d ξ < B * b + B := (add_lt_add_iff_left _).2 (jf_lt hd hξ)
    _ = B * (b + 1) := by rw [mul_add, mul_one]
    _ ≤ B * c := mul_le_mul_right (Order.add_one_le_of_lt h) _

theorem jf_lt_jf {d ξ e η : O} (hξ' : ξ < Q2) (hη0 : η ≠ 0)
    (h : ξ = 0 ∨ (ξ ≠ 0 ∧ (d < e ∨ (d = e ∧ ξ < η)))) : jf d ξ < jf e η := by
  unfold jf
  rw [if_neg hη0]
  rcases h with h | ⟨h0, h | ⟨rfl, h⟩⟩
  · rw [if_pos h]; exact (mul_pos (mul_pos II_pos II_pos) (zero_lt_one.trans_le le_add_self)).trans_le le_self_add
  · rw [if_neg h0]
    calc Q2 * (d + 1) + ξ < Q2 * (d + 1) + Q2 := (add_lt_add_iff_left _).2 hξ'
      _ = Q2 * (d + 1 + 1) := by rw [mul_add Q2 (d+1) 1, mul_one]
      _ ≤ Q2 * (e + 1) := mul_le_mul_right (Order.add_one_le_of_lt (by simpa using h)) _
      _ ≤ _ := le_self_add
  · rw [if_neg h0]; exact (add_lt_add_iff_left _).2 h

end Z2Consistency.F1.Sem
