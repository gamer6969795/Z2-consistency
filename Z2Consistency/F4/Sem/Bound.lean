/-
  F4/Sem/Bound.lean
  ==============
  Cardinality of Skolem hulls: |C_a(β)| ≤ max(|β|, ℵ₀).  Hence C_a(β) ∩ κ is
  bounded below κ for every regular κ > max(|β|, ℵ₀).
-/
import Z2Consistency.F4.Sem.Inj
import Mathlib.Data.W.Cardinal

namespace Z2Consistency.F4.Sem
set_option linter.all false
open Cardinal Ordinal Set
open Z2Consistency.F2.Sem
open Z2Consistency.F3.Sem (Crt nx lt_nx nx_reg nx_le sm sm_eq sm_spec sm_lt Col reg_crt crt_ord crt_fix veb_prin sum_not_prin Crt.prin)
open Z2Consistency.Sem (O Om II)

/-- Node labels of generation trees: leaves (ordinals < β), constants, operations. -/
inductive Lab (β : O) : Type 2
  | leaf (x : Iio β)
  | c0 | cOm | cII
  | add | phi | dag (i : ℕ) | pO | pI | pN (i : ℕ) | pC (τ : Tag)

/-- Arities. -/
def Lab.ar {β : O} : Lab β → Type 2
  | .add | .phi => ULift Bool
  | .pN _ => ULift (Fin 4)
  | .pC _ => ULift (Fin 3)
  | .dag _ | .pO | .pI => ULift Unit
  | _ => ULift Empty

instance {β : O} (l : Lab β) : Finite l.ar := by
  cases l <;> simp only [Lab.ar] <;> infer_instance

open Classical in
noncomputable def cval (a : O) (τ : Tag) (u v w : O) : O :=
  if h : ∃ y, HS a τ u v w y then Classical.choose h else 0
theorem cval_eq [HasLC] {a u v w y : O} {τ : Tag} (h : HS a τ u v w y) : cval a τ u v w = y := by
  have e : ∃ y, HS a τ u v w y := ⟨y, h⟩
  simp only [cval, e, dite_true]
  exact Sh_val (Classical.choose_spec e) h

/-- Evaluate a generation tree (side conditions ignored). -/
noncomputable def evalT (a β : O) : WType (@Lab.ar β) → O
  | ⟨.leaf x, _⟩ => x.1
  | ⟨.c0, _⟩ => 0
  | ⟨.cOm, _⟩ => Om
  | ⟨.cII, _⟩ => II
  | ⟨.add, f⟩ => evalT a β (f ⟨false⟩) + evalT a β (f ⟨true⟩)
  | ⟨.phi, f⟩ => veblen (evalT a β (f ⟨false⟩)) (evalT a β (f ⟨true⟩))
  | ⟨.dag i, f⟩ => dg i (evalT a β (f ⟨()⟩))
  | ⟨.pO, f⟩ => psiOm (evalT a β (f ⟨()⟩))
  | ⟨.pI, f⟩ => psiI (evalT a β (f ⟨()⟩))
  | ⟨.pN i, f⟩ => psiN i (evalT a β (f ⟨0⟩)) (evalT a β (f ⟨1⟩)) (evalT a β (f ⟨2⟩)) (evalT a β (f ⟨3⟩))
  | ⟨.pC τ, f⟩ => cval a τ (evalT a β (f ⟨0⟩)) (evalT a β (f ⟨1⟩)) (evalT a β (f ⟨2⟩))

section
variable [H : HasLC]
include H
/-- Every element of C_a(β) is the value of a generation tree. -/
theorem hull_sub_range {a β x : O} (h : Hull a β x) : ∃ w, evalT a β w = x := by
  rw [Hull_eq] at h
  induction h with
  | @base x hx => exact ⟨⟨.leaf ⟨x, hx⟩, fun e => nomatch e.down⟩, by simp [evalT]⟩
  | zero => exact ⟨⟨.c0, fun e => nomatch e.down⟩, by simp [evalT]⟩
  | om => exact ⟨⟨.cOm, fun e => nomatch e.down⟩, by simp [evalT]⟩
  | ii => exact ⟨⟨.cII, fun e => nomatch e.down⟩, by simp [evalT]⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨w1, h1⟩ := ih1; obtain ⟨w2, h2⟩ := ih2
    exact ⟨⟨.add, fun e => if e.down then w2 else w1⟩, by simp [evalT, h1, h2]⟩
  | phi _ _ ih1 ih2 =>
    obtain ⟨w1, h1⟩ := ih1; obtain ⟨w2, h2⟩ := ih2
    exact ⟨⟨.phi, fun e => if e.down then w2 else w1⟩, by simp [evalT, h1, h2]⟩
  | @dag i _ _ _ _ ih =>
    obtain ⟨w, h⟩ := ih
    exact ⟨⟨.dag i, fun _ => w⟩, by simp [evalT, h]⟩
  | psiO hb _ _ ih =>
    obtain ⟨w, h⟩ := ih
    exact ⟨⟨.pO, fun _ => w⟩, by simp [evalT, h, psiOm]⟩
  | psiI hb _ _ ih =>
    obtain ⟨w, h⟩ := ih
    exact ⟨⟨.pI, fun _ => w⟩, by simp [evalT, h, psiI]⟩
  | @psiN i _ _ _ _ hb _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 =>
    obtain ⟨w1, h1⟩ := ih1; obtain ⟨w2, h2⟩ := ih2; obtain ⟨w3, h3⟩ := ih3; obtain ⟨w4, h4⟩ := ih4
    refine ⟨⟨.pN i, fun e => match e.down with | 0 => w1 | 1 => w2 | 2 => w3 | 3 => w4⟩, ?_⟩
    simp only [evalT, h1, h2, h3, h4, psiN]
  | @coll i ρ p S u v w y τ hbp hc _ _ _ _ _ hz hm hs i1 i2 i3 i4 i5 =>
    obtain ⟨w3, h3⟩ := i3; obtain ⟨w4, h4⟩ := i4; obtain ⟨w5, h5⟩ := i5
    refine ⟨⟨.pC τ, fun e => match e.down with | 0 => w3 | 1 => w4 | 2 => w5⟩, ?_⟩
    simp only [evalT, h3, h4, h5]
    exact cval_eq hs
end

theorem mk_Lab (β : O) : #(Lab β) ≤ max (Cardinal.lift.{2} β.card) ℵ₀ := by
  let g : Lab β → Iio β ⊕ (Fin 13 × ℕ) := fun
    | .leaf x => .inl x
    | .c0 => .inr (0, 0) | .cOm => .inr (1, 0) | .cII => .inr (2, 0) | .add => .inr (3, 0)
    | .phi => .inr (4, 0) | .dag i => .inr (5, i) | .pO => .inr (6, 0) | .pI => .inr (7, 0) | .pN i => .inr (8, i)
    | .pC .I => .inr (9, 0) | .pC (.D i) => .inr (10, i) | .pC .P => .inr (11, 0) | .pC (.N i) => .inr (12, i)
    | .pC .J => .inr (9, 1) | .pC (.E i) => .inr (9, i+2)
  have hg : Function.Injective g := by
    intro x y h
    rcases x with x | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _) <;>
      rcases y with y | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _) <;> simp_all [g]
  have h1 : #(Lab β) ≤ #(Iio β ⊕ (Fin 13 × ℕ)) := Cardinal.mk_le_of_injective hg
  refine h1.trans ?_
  rw [Cardinal.mk_sum, cardinalMk_Iio]
  have h2 : #(Fin 13 × ℕ) ≤ ℵ₀ := Cardinal.mk_le_aleph0
  refine (Cardinal.add_le_max _ _).trans (max_le (max_le ?_ ?_) (le_max_right _ _))
  · simp
  · exact (by simpa using Cardinal.lift_le.{2}.2 h2 : _ ≤ ℵ₀).trans (le_max_right _ _)

section
variable [H : HasLC]
include H
/-- |C_a(β)| ≤ max(|β|, ℵ₀). -/
theorem mk_hull (a β : O) : #{x | Hull a β x} ≤ max (Cardinal.lift.{2} β.card) ℵ₀ := by
  calc #{x | Hull a β x} ≤ #(WType (@Lab.ar β)) := by
        have hs : Function.Surjective (fun w : {w : WType (@Lab.ar β) // Hull a β (evalT a β w)} =>
            (⟨evalT a β w.1, w.2⟩ : {x | Hull a β x})) := by
          intro ⟨x, hx⟩
          obtain ⟨w, hw⟩ := hull_sub_range hx
          exact ⟨⟨w, by rw [hw]; exact hx⟩, by simp [hw]⟩
        exact (Cardinal.mk_le_of_surjective hs).trans (Cardinal.mk_subtype_le _)
    _ ≤ max #(Lab β) ℵ₀ := WType.cardinalMk_le_max_aleph0_of_finite
    _ ≤ max (Cardinal.lift.{2} β.card) ℵ₀ := by
      apply max_le (mk_Lab β) (le_max_right _ _)
end

end Z2Consistency.F4.Sem
