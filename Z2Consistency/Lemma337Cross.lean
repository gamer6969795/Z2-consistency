/-
  Lemma337Cross.lean
  ==================
  Lemma 3.37 (F₀), cross-kind comparisons that reduce to pairs already done:
  * case 4: ψ_{T^†}(b) vs S^† is exactly the stable pair (T, S^†)
    (`tot_psiS_dag`, `asym_psiS_dag`);
  * 𝕀, Ω and ψ_Ω against other atoms (`tri_I`, `tri_Om`, `tri_psiOm`).
  No `sorry`.
-/
import Z2Consistency.Lemma337Dag
namespace Z2Consistency.Core
open T

theorem lt_psiS_dag (t b s : T) :
    lt (psi (dag t) b) (dag s) = (stOrZero t && stOrZero s && lt t (dag s)) := by
  rw [lt.eq_def]; simp only []; rw [ltAP.eq_def]; simp only []; rw [ltSC.eq_def]
  unfold case2 case3 case4 case5 case7
  simp

theorem lt_dag_psiS (s t b : T) :
    lt (dag s) (psi (dag t) b) = (stOrZero s && stOrZero t && (decide (dag s = t) || lt (dag s) t)) := by
  rw [lt.eq_def]; simp only []; rw [ltAP.eq_def]; simp only []; rw [ltSC.eq_def]
  unfold case2 case3 case4 case5 case7
  simp

/-- **Case 4, totality**: ψ_{T^†}(b) against S^†, from the stable pair (T, S^†). -/
theorem tot_psiS_dag (t b s : T) (ht : stOrZero t = true) (hs : stOrZero s = true)
    (h : Tot t (dag s)) : Tot (psi (dag t) b) (dag s) := by
  unfold Tot at h ⊢
  rw [lt_psiS_dag, lt_dag_psiS]
  rcases h with h | h | h
  · left; simp [ht, hs, h]
  · right; right; subst h; simp [ht, hs]
  · right; right; simp [ht, hs, h]

/-- **Case 4, asymmetry**, from asymmetry of the stable pair (T, S^†). -/
theorem asym_psiS_dag (t b s : T) (h : ¬ (lt t (dag s) = true ∧ lt (dag s) t = true)) :
    ¬ (lt (psi (dag t) b) (dag s) = true ∧ lt (dag s) (psi (dag t) b) = true) := by
  rw [lt_psiS_dag, lt_dag_psiS]
  intro ⟨h1, h2⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1 h2
  rcases h2.2 with e | h2'
  · subst e; simp [lt_irrefl] at h1
  · exact h ⟨h1.2, h2'⟩

#print axioms tot_psiS_dag
#print axioms asym_psiS_dag

/-- Strongly critical, non-φ shapes. -/
def isAtom : T → Bool
  | Om | I | psi _ _ | dag _ => true
  | _ => false

theorem lt_atom_eq_ltSC (x y : T) (hx : isAtom x = true) (hy : isAtom y = true) :
    lt x y = ltSC x y := by
  cases x <;> cases y <;> simp [isAtom] at hx hy <;>
    (rw [lt.eq_def]; simp only []; rw [ltAP.eq_def])

/-- 𝕀 is above every other atom (Lemma 3.16; RECON 2). -/
theorem tri_I (x : T) (hx : isAtom x = true) (hne : x ≠ I) :
    lt x I = true ∧ lt I x = false := by
  rw [lt_atom_eq_ltSC x I hx rfl, lt_atom_eq_ltSC I x rfl hx]
  constructor <;> (rw [ltSC.eq_def]; simp [hne, Ne.symm hne])

/-- ψ_Ω(b) is below every atom other than 𝕀 and ψ_Ω-terms (Def. 3.8.4 + case 1; RECON 2). -/
theorem tri_psiOm (b x : T) (hx : isAtom x = true) (hI : x ≠ I) (hO : ∀ c, x ≠ psi Om c) :
    lt (psi Om b) x = true ∧ lt x (psi Om b) = false := by
  rw [lt_atom_eq_ltSC _ x rfl hx, lt_atom_eq_ltSC x _ hx rfl]
  have h1 : psi Om b ≠ x := fun h => hO b h.symm
  constructor
  · rw [ltSC.eq_def]; simp [h1, hI]
    all_goals (cases x <;> simp_all)
  · rw [ltSC.eq_def]; simp [Ne.symm h1, hI]
    all_goals (cases x <;> simp_all)

/-- Ω is below every atom other than 𝕀, Ω and ψ_Ω-terms (case 1). -/
theorem tri_Om (x : T) (hx : isAtom x = true) (hI : x ≠ I) (hOm : x ≠ Om)
    (hO : ∀ c, x ≠ psi Om c) : lt Om x = true ∧ lt x Om = false := by
  rw [lt_atom_eq_ltSC _ x rfl hx, lt_atom_eq_ltSC x _ hx rfl]
  constructor
  · rw [ltSC.eq_def]; simp [Ne.symm hOm, hI]
    all_goals (cases x <;> simp_all)
  · rw [ltSC.eq_def]; simp [hOm, hI]
    all_goals (cases x <;> simp_all)

#print axioms tri_I
#print axioms tri_psiOm
#print axioms tri_Om

end Z2Consistency.Core
