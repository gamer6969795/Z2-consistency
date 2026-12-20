/-
  Lemma337Dag.lean
  ================
  Lemma 3.37 (F₀), the stable terms St ∪ {0}: Def. 3.35 cases 2 and 3.
  Every such term is a dagger stack u^{†k} over a base u ∈ {0} ∪ {ψ_𝕀(c)}
  (`stOrZero_decomp`), and

      u^{†k} < v^{†m}  ⟺  u < v  ∨  (u = v ∧ k < m)          (`lt_dagN`)

  so trichotomy for stable terms reduces to trichotomy for the bases
  (`tot_dagN`, `asym_dagN`), which is `tot_psi_same` / `asym_psi_same`
  with π = 𝕀.  No `sorry`.
-/
import Z2Consistency.Lemma337
namespace Z2Consistency.Core
open T

/-- Bases of dagger stacks: 0 or ψ_𝕀(c). -/
def isBase : T → Bool
  | zero => true
  | psi I _ => true
  | _ => false

theorem dagN_succ (k : Nat) (u : T) : dagN (k+1) u = dag (dagN k u) := rfl

theorem dagN_inj (u v : T) (hu : isBase u = true) (hv : isBase v = true) :
    ∀ k j, dagN k u = dagN j v ↔ (k = j ∧ u = v) := by
  intro k
  induction k with
  | zero =>
    intro j; cases j with
    | zero => simp [dagN]
    | succ j =>
      simp only [dagN, Nat.zero_ne_add_one, false_and, iff_false]
      intro h; subst h; cases j <;> simp [dagN, isBase] at hu
  | succ k ih =>
    intro j; cases j with
    | zero =>
      simp only [dagN, Nat.add_one_ne_zero, false_and, iff_false]
      intro h; cases k <;> (subst h; simp [dagN, isBase] at hv)
    | succ j =>
      simp only [dagN, T.dag.injEq, Nat.add_right_cancel_iff]
      exact ih j

theorem stOrZero_of_isBase (u : T) (hu : isBase u = true) : stOrZero u = true := by
  cases u <;> simp_all [isBase, stOrZero, inSt]
  case psi p c => split at hu <;> simp_all

theorem lt_dag_dag (x y : T) (hne : x ≠ y) :
    lt (dag x) (dag y) = (stOrZero x && stOrZero y && (decide (dag x = y) || lt (dag x) y)) := by
  rw [lt.eq_def]; simp only []; rw [ltAP.eq_def]; simp only []; rw [ltSC.eq_def]
  unfold case2 case3 case4 case5 case7
  simp [hne]

theorem lt_dag_psiI (x c : T) : lt (dag x) (psi I c) = (stOrZero x && lt x (psi I c)) := by
  rw [lt.eq_def]; simp only []; rw [ltAP.eq_def]; simp only []; rw [ltSC.eq_def]
  unfold case2 case3 case4 case5 case7
  simp

theorem lt_psiI_dag (c y : T) :
    lt (psi I c) (dag y) = (stOrZero y && (decide (psi I c = y) || lt (psi I c) y)) := by
  rw [lt.eq_def]; simp only []; rw [ltAP.eq_def]; simp only []; rw [ltSC.eq_def]
  unfold case2 case3 case4 case5 case7
  simp

/-- **Dagger normal form**: for bases u, v ∈ {0} ∪ {ψ_𝕀(c)},
    u^{†k} < v^{†m}  iff  u < v, or u = v and k < m. -/
theorem lt_dagN (u v : T) (hu : isBase u = true) (hv : isBase v = true) :
    ∀ m k, lt (dagN k u) (dagN m v) = (lt u v || (decide (u = v) && decide (k < m))) := by
  have su := stOrZero_of_isBase u hu
  have sv := stOrZero_of_isBase v hv
  intro m
  induction m with
  | zero =>
    intro k
    induction k with
    | zero => simp [dagN]
    | succ k ih =>
      rw [dagN_succ]
      simp only [dagN] at ih ⊢
      cases v with
      | zero => simp [not_lt_zero]
      | psi p c =>
        have hp : p = I := by cases p <;> simp_all [isBase]
        subst hp
        rw [lt_dag_psiI, stOrZero_dagN k u su, ih]; simp
      | _ => simp [isBase] at hv
  | succ m ih =>
    intro k
    cases k with
    | zero =>
      simp only [dagN] at ih ⊢
      cases u with
      | zero =>
        rw [zero_lt _ (by simp)]
        by_cases hv0 : v = zero
        · subst hv0; simp
        · simp [zero_lt v hv0]
      | psi p c =>
        have hp : p = I := by cases p <;> simp_all [isBase]
        subst hp
        have ih0 := ih 0
        simp only [dagN] at ih0
        rw [lt_psiI_dag, stOrZero_dagN m v sv, ih0]
        have hinj := dagN_inj (psi I c) v hu hv 0 m
        simp only [dagN] at hinj
        by_cases e : psi I c = v
        · subst e
          rcases Nat.eq_zero_or_pos m with hm | hm
          · subst hm; simp [dagN]
          · simp [hm]
        · simp [e, show ¬ (psi I c = dagN m v) from fun h => e (hinj.1 h).2]
      | _ => simp [isBase] at hu
    | succ k =>
      rw [dagN_succ, dagN_succ]
      by_cases e : dagN k u = dagN m v
      · have := (dagN_inj u v hu hv k m).1 e
        obtain ⟨rfl, rfl⟩ := this
        simp [lt_irrefl]
      · rw [lt_dag_dag _ _ e, stOrZero_dagN k u su, stOrZero_dagN m v sv, ← dagN_succ, ih (k+1)]
        have hinj := dagN_inj u v hu hv (k+1) m
        by_cases euv : u = v
        · subst euv
          by_cases hkm : k + 1 = m
          · simp [hkm]
          · have : dagN (k+1) u ≠ dagN m u := fun h => hkm ((hinj.1 h).1)
            simp [this, lt_irrefl]; omega
        · have : dagN (k+1) u ≠ dagN m v := fun h => euv ((hinj.1 h).2)
          simp [this, euv]

#print axioms lt_dagN

/-- Every term of St ∪ {0} is a dagger stack over a base. -/
theorem stOrZero_decomp (t : T) (h : stOrZero t = true) :
    ∃ k u, isBase u = true ∧ t = dagN k u := by
  induction t with
  | zero => exact ⟨0, zero, rfl, rfl⟩
  | psi p c _ _ =>
    have hp : p = I := by simpa [stOrZero, inSt] using h
    subst hp; exact ⟨0, psi I c, rfl, rfl⟩
  | dag x ih =>
    have hx : stOrZero x = true := by simpa [stOrZero, inSt] using h
    obtain ⟨k, u, hu, rfl⟩ := ih hx
    exact ⟨k+1, u, hu, rfl⟩
  | _ => simp [stOrZero, inSt] at h

/-- **Totality on St ∪ {0}** (Def. 3.35 cases 2–3), from totality of the bases. -/
theorem tot_dagN (u v : T) (hu : isBase u = true) (hv : isBase v = true) (k m : Nat)
    (h : Tot u v) : Tot (dagN k u) (dagN m v) := by
  unfold Tot at h ⊢
  rw [lt_dagN u v hu hv, lt_dagN v u hv hu]
  rcases h with h | rfl | h
  · left; simp [h]
  · rcases Nat.lt_trichotomy k m with hk | rfl | hk
    · left; simp [hk]
    · right; left; rfl
    · right; right; simp [hk]
  · right; right; simp [h]

/-- **Asymmetry on St ∪ {0}**, from asymmetry of the bases. -/
theorem asym_dagN (u v : T) (hu : isBase u = true) (hv : isBase v = true) (k m : Nat)
    (h : ¬ (lt u v = true ∧ lt v u = true)) :
    ¬ (lt (dagN k u) (dagN m v) = true ∧ lt (dagN m v) (dagN k u) = true) := by
  rw [lt_dagN u v hu hv, lt_dagN v u hv hu]
  intro ⟨h1, h2⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨e, h2⟩
  · exact h ⟨h1, h2⟩
  · subst e; simp [lt_irrefl] at h1
  · simp [lt_irrefl] at h2
  · omega

#print axioms tot_dagN
#print axioms asym_dagN

end Z2Consistency.Core
