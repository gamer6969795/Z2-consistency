/-
  F3/Sem/Bound.lean
  ==============
  Cardinality of Skolem hulls: |C_a(β)| ≤ max(|β|, ℵ₀).  Hence C_a(β) ∩ κ is
  bounded below κ for every regular κ > max(|β|, ℵ₀).
-/
import Z2Consistency.F3.Sem.Inj
import Mathlib.Data.W.Cardinal

namespace Z2Consistency.F3.Sem
set_option linter.all false
open Cardinal Ordinal Set
open Z2Consistency.F2.Sem
open Z2Consistency.Sem (O Om II)

/-- Node labels of generation trees: leaves (ordinals < β), constants, operations. -/
inductive Lab (β : O) : Type 2
  | leaf (x : Iio β)
  | c0 | cOm | cII
  | add | phi | dag | pO | pI | pN | pC (τ : Tag)

/-- Arities. -/
def Lab.ar {β : O} : Lab β → Type 2
  | .add | .phi => ULift Bool
  | .pN => ULift (Fin 4)
  | .pC _ => ULift (Fin 5)
  | .dag | .pO | .pI => ULift Unit
  | _ => ULift Empty

instance {β : O} (l : Lab β) : Finite l.ar := by
  cases l <;> simp only [Lab.ar] <;> infer_instance

open Classical in
noncomputable def cval (a : O) (τ : Tag) (ρ p u v w : O) : O :=
  if h : ∃ z S, HC a ρ p S ∧ HS a ρ p S τ u v w z then sv ρ p (Classical.choose h) else 0
theorem cval_eq {a ρ p S u v w z : O} {τ : Tag} (hc : HC a ρ p S) (h : HS a ρ p S τ u v w z) :
    cval a τ ρ p u v w = sv ρ p z := by
  have e : ∃ z S, HC a ρ p S ∧ HS a ρ p S τ u v w z := ⟨z, S, hc, h⟩
  simp only [cval, e, dite_true]
  obtain ⟨S', h1, h2⟩ := Classical.choose_spec e
  obtain ⟨-, rfl⟩ := Ch_unique hc h1
  rw [Cs_unique hc h2 h]

/-- Evaluate a generation tree (side conditions ignored). -/
noncomputable def evalT (a β : O) : WType (@Lab.ar β) → O
  | ⟨.leaf x, _⟩ => x.1
  | ⟨.c0, _⟩ => 0
  | ⟨.cOm, _⟩ => Om
  | ⟨.cII, _⟩ => II
  | ⟨.add, f⟩ => evalT a β (f ⟨false⟩) + evalT a β (f ⟨true⟩)
  | ⟨.phi, f⟩ => veblen (evalT a β (f ⟨false⟩)) (evalT a β (f ⟨true⟩))
  | ⟨.dag, f⟩ => dg (evalT a β (f ⟨()⟩))
  | ⟨.pO, f⟩ => psiOm (evalT a β (f ⟨()⟩))
  | ⟨.pI, f⟩ => psiI (evalT a β (f ⟨()⟩))
  | ⟨.pN, f⟩ => psiN (evalT a β (f ⟨0⟩)) (evalT a β (f ⟨1⟩)) (evalT a β (f ⟨2⟩)) (evalT a β (f ⟨3⟩))
  | ⟨.pC τ, f⟩ => cval a τ (evalT a β (f ⟨0⟩)) (evalT a β (f ⟨1⟩)) (evalT a β (f ⟨2⟩)) (evalT a β (f ⟨3⟩))
      (evalT a β (f ⟨4⟩))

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
  | dag _ _ _ ih =>
    obtain ⟨w, h⟩ := ih
    exact ⟨⟨.dag, fun _ => w⟩, by simp [evalT, h]⟩
  | psiO hb _ _ ih =>
    obtain ⟨w, h⟩ := ih
    exact ⟨⟨.pO, fun _ => w⟩, by simp [evalT, h, psiOm]⟩
  | psiI hb _ _ ih =>
    obtain ⟨w, h⟩ := ih
    exact ⟨⟨.pI, fun _ => w⟩, by simp [evalT, h, psiI]⟩
  | psiN hb _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 =>
    obtain ⟨w1, h1⟩ := ih1; obtain ⟨w2, h2⟩ := ih2; obtain ⟨w3, h3⟩ := ih3; obtain ⟨w4, h4⟩ := ih4
    refine ⟨⟨.pN, fun e => match e.down with | 0 => w1 | 1 => w2 | 2 => w3 | 3 => w4⟩, ?_⟩
    simp only [evalT, h1, h2, h3, h4, psiN]
  | @coll ρ p S u v w z τ hbp hc _ _ _ _ _ hz hm hs i1 i2 i3 i4 i5 =>
    obtain ⟨w1, h1⟩ := i1; obtain ⟨w2, h2⟩ := i2; obtain ⟨w3, h3⟩ := i3
    obtain ⟨w4, h4⟩ := i4; obtain ⟨w5, h5⟩ := i5
    refine ⟨⟨.pC τ, fun e => match e.down with | 0 => w1 | 1 => w2 | 2 => w3 | 3 => w4 | 4 => w5⟩, ?_⟩
    simp only [evalT, h1, h2, h3, h4, h5]
    exact cval_eq hc hs

theorem mk_Lab (β : O) : #(Lab β) ≤ max (Cardinal.lift.{2} β.card) ℵ₀ := by
  let g : Lab β → Option (Iio β) ⊕ Fin 13 := fun
    | .leaf x => .inl (some x)
    | .c0 => .inr 0 | .cOm => .inr 1 | .cII => .inr 2 | .add => .inr 3
    | .phi => .inr 4 | .dag => .inr 5 | .pO => .inr 6 | .pI => .inr 7 | .pN => .inr 8
    | .pC .I => .inr 9 | .pC .D => .inr 10 | .pC .P => .inr 11 | .pC .N => .inr 12
  have hg : Function.Injective g := by
    intro x y h
    rcases x with x | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _ | _) <;>
      rcases y with y | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _ | _) <;> simp_all [g]
  have h1 : #(Lab β) ≤ #(Option (Iio β) ⊕ Fin 13) := Cardinal.mk_le_of_injective hg
  have h2 : #(Option (Iio β) ⊕ Fin 13) ≤ max (Cardinal.lift.{2} β.card) ℵ₀ := by
    rw [Cardinal.mk_sum, Cardinal.mk_option, cardinalMk_Iio]
    simp only [Cardinal.mk_fin, Cardinal.lift_id', Cardinal.lift_natCast, Cardinal.lift_id]
    have hA : Cardinal.lift.{2} β.card + 1 ≤ max (Cardinal.lift.{2} β.card) ℵ₀ :=
      (Cardinal.add_le_max _ _).trans (max_le (max_le (le_max_left _ _)
        (Cardinal.one_le_aleph0.trans (le_max_right _ _))) (le_max_right _ _))
    have hB : ((13 : ℕ) : Cardinal.{2}) ≤ max (Cardinal.lift.{2} β.card) ℵ₀ :=
      (Cardinal.natCast_lt_aleph0 (n := 13)).le.trans (le_max_right _ _)
    calc Cardinal.lift.{2} β.card + 1 + (13 : ℕ)
        ≤ max (max (Cardinal.lift.{2} β.card + 1) ((13 : ℕ) : Cardinal)) ℵ₀ := Cardinal.add_le_max _ _
      _ ≤ max (Cardinal.lift.{2} β.card) ℵ₀ := max_le (max_le hA hB) (le_max_right _ _)
  exact h1.trans h2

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

end Z2Consistency.F3.Sem
