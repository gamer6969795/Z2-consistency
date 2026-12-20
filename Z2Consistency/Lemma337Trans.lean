/-
  Lemma337Trans.lean
  ==================
  Lemma 3.37 (F₀), transitivity: first layers.
  * `trans_dagN`: transitivity on St ∪ {0} from transitivity of the bases;
  * `trans_add3`: transitivity for sums from heads and tails.
  No `sorry`.
-/
import Z2Consistency.Lemma337Main
namespace Z2Consistency.Core
open T

/-- Transitivity for one triple. -/
def Trans (x y z : T) : Prop := lt x y = true → lt y z = true → lt x z = true

/-- **Transitivity on St ∪ {0}**, from transitivity of the bases. -/
theorem trans_dagN (u v w : T) (hu : isBase u = true) (hv : isBase v = true) (hw : isBase w = true)
    (k m j : Nat) (hb : Trans u v w) : Trans (dagN k u) (dagN m v) (dagN j w) := by
  intro h1 h2
  rw [lt_dagN u v hu hv] at h1
  rw [lt_dagN v w hv hw] at h2
  rw [lt_dagN u w hu hw]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
  rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
  · exact Or.inl (hb h1 h2)
  · exact Or.inl h1
  · exact Or.inl h2
  · exact Or.inr ⟨rfl, by omega⟩

#print axioms trans_dagN

/-- **Transitivity, sum layer** (heads and tails), for sums whose heads are
    additive principal: x1 + x2 < y1 + y2 < z1 + z2. -/
theorem trans_add3 (x1 x2 y1 y2 z1 z2 : T)
    (hx : isAP x1 = true) (hy : isAP y1 = true) (hz : isAP z1 = true)
    (th : Trans x1 y1 z1) (tt : Trans x2 y2 z2)
    (ax : Tri x1 y1) (ay : Tri y1 z1) :
    Trans (add x1 x2) (add y1 y2) (add z1 z2) := by
  intro h1 h2
  rw [lt_add_add _ _ _ _ hx hy] at h1
  rw [lt_add_add _ _ _ _ hy hz] at h2
  rw [lt_add_add _ _ _ _ hx hz]
  by_cases e1 : x1 = y1
  · rw [if_pos e1] at h1
    by_cases e2 : y1 = z1
    · rw [if_pos e2] at h2; rw [if_pos (e1.trans e2)]; exact tt h1 h2
    · rw [if_neg e2] at h2; rw [if_neg (by rw [e1]; exact e2)]; rw [e1]; exact h2
  · rw [if_neg e1] at h1
    by_cases e2 : y1 = z1
    · rw [if_pos e2] at h2; rw [if_neg (by rw [← e2]; exact e1)]; rw [← e2]; exact h1
    · rw [if_neg e2] at h2
      have h := th h1 h2
      have hne : x1 ≠ z1 := by intro e; subst e; exact ax.2 ⟨h1, h2⟩
      rw [if_neg hne]; exact h

#print axioms trans_add3

/-- **Same-subscript ψ, transitivity, the (b)/(b) combination**:
    ψ_π(b1) < ψ_π(b2) by 5(b) and ψ_π(b2) < ψ_π(b3) by 5(b) give
    ψ_π(b1) < ψ_π(b3) by 5(b).  The K-set condition transfers by
    `Klt_mono` (threshold ψ_π(b2) ↦ ψ_π(b3)) and `Klt_bound` (bound
    b2 ↦ b3), using transitivity instances for smaller triples. -/
theorem trans_psi_same_bb (π b1 b2 b3 : T) (hπ : π = Om ∨ π = I ∨ ∃ t, π = dag t)
    (h1 : lt b1 b2 = true ∧ lt (psi π b1) π = true ∧
          Klt (psi π b2) π b2 = true ∧ Klt (psi π b2) b1 b2 = true)
    (h2 : lt b2 b3 = true)
    (T1 : Trans b1 b2 b3)
    (Tw : ∀ w, SubT w π ∨ SubT w b1 → lt w (psi π b2) = true → lt w (psi π b3) = true)
    (Ty : ∀ y, SubT y π ∨ SubT y b1 → lt y b2 = true → lt y b3 = true)
    (hne : b1 ≠ b3) :
    lt (psi π b1) (psi π b3) = true := by
  obtain ⟨h12, hβπ, hK1, hK2⟩ := h1
  have k1 : Klt (psi π b3) π b3 = true :=
    Klt_bound _ b2 b3 π (fun y hy => Ty y (Or.inl hy))
      (Klt_mono (psi π b2) (psi π b3) b2 π (fun w hw => Tw w (Or.inl hw)) hK1)
  have k2 : Klt (psi π b3) b1 b3 = true :=
    Klt_bound _ b2 b3 b1 (fun y hy => Ty y (Or.inr hy))
      (Klt_mono (psi π b2) (psi π b3) b2 b1 (fun w hw => Tw w (Or.inr hw)) hK2)
  apply lt_of_case5 π b1 b3 hπ hne
  unfold case5
  simp [T1 h12 h2, hβπ, k1, k2]

#print axioms trans_psi_same_bb

end Z2Consistency.Core
