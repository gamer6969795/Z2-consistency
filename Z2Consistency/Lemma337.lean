/-
  Lemma337.lean
  =============
  Toward Lemma 3.37 (arXiv:2311.12459v4): trichotomy of `<` on the fragment
  F₀ (see OT1Core.lean).  Proved here, with no `sorry`:

  * `K_dich`, `K_excl`: for each K-set, exactly one of "K_δ(x) < a" and
    "a ≤ K_δ(x)" holds, given trichotomy for the subterms involved.
  * `psiS_lt_S`: Lemma 3.19 for F₀, ψ_S(b) < S, proved syntactically
    (the paper proves it semantically); also ψ_Ω(b) < Ω, ψ_𝕀(b) < 𝕀,
    T < T^†, and T^{†…†} ≮ T.
  * `tot_psi_same`, `asym_psi_same`: totality and asymmetry of `<` on
    ψ-terms with the same subscript π ∈ {Ω, 𝕀, S}, i.e. Props. 3.17.1,
    3.17.4 and Prop. 3.27 with π = κ and f = g = ∅, relative to the
    inductive hypotheses for smaller pairs (which an induction on
    size(x) + size(y) supplies).

  Proof idea (b < a): either every element of K_α({π, b}) is < a, and then
  case 5(b) gives β < α; or some element is ≥ a, and then case 5(c) with
  the roles swapped gives α < β.  Asymmetry: the four combinations of
  5(b)/5(c) in the two directions contradict either asymmetry of (b, a) or
  the K-set exclusivity.
-/
import Z2Consistency.OT1Core
namespace Z2Consistency.Core
open T

/-- `SubT y x`: y is a subterm of x (reflexive). -/
inductive SubT : T → T → Prop
  | refl (x) : SubT x x
  | add_l {y u v} : SubT y u → SubT y (add u v)
  | add_r {y u v} : SubT y v → SubT y (add u v)
  | phi_l {y u v} : SubT y u → SubT y (phi u v)
  | phi_r {y u v} : SubT y v → SubT y (phi u v)
  | psi_l {y u v} : SubT y u → SubT y (psi u v)
  | psi_r {y u v} : SubT y v → SubT y (psi u v)
  | dag {y u} : SubT y u → SubT y (dag u)

/-- Totality for one pair. -/
def Tot (x y : T) : Prop := lt x y = true ∨ x = y ∨ lt y x = true

/-- K-set dichotomy: given totality of every subterm of x against a,
    either K_δ(x) < a or a ≤ K_δ(x). -/
theorem K_dich (δ a : T) : ∀ x, (∀ y, SubT y x → Tot y a) →
    Klt δ x a = true ∨ Kge δ x a = true := by
  intro x
  induction x with
  | zero => intro _; left; unfold Klt; rfl
  | Om => intro _; left; unfold Klt; rfl
  | I => intro _; left; unfold Klt; rfl
  | add u v ihu ihv =>
    intro H
    have hu := ihu (fun y h => H y (.add_l h))
    have hv := ihv (fun y h => H y (.add_r h))
    unfold Klt Kge
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp [hu, hv]
  | phi u v ihu ihv =>
    intro H
    have hu := ihu (fun y h => H y (.phi_l h))
    have hv := ihv (fun y h => H y (.phi_r h))
    unfold Klt Kge
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp [hu, hv]
  | psi p a' ihp iha =>
    intro H
    unfold Klt Kge
    by_cases hd : lt (psi p a') δ = true
    · left; simp [hd]
    · have hp := ihp (fun y h => H y (.psi_l h))
      have ha := iha (fun y h => H y (.psi_r h))
      rcases H a' (.psi_r (.refl _)) with h1 | h1 | h1
      · rcases hp with hp | hp <;> rcases ha with ha | ha <;> simp_all
      · right; subst h1; simp_all
      · right; simp_all
  | dag t iht =>
    intro H
    have ht := iht (fun y h => H y (.dag h))
    unfold Klt Kge
    by_cases hd : lt (dag t) δ = true
    · left; simp [hd]
    · by_cases hz : t = zero
      · left; simp [hz]
      · rcases ht with ht | ht <;> simp_all

theorem psiOm_lt_Om (b : T) : lt (psi Om b) Om = true := by
  unfold lt; unfold ltAP; unfold ltSC; simp

theorem psiI_lt_I (b : T) : lt (psi I b) I = true := by
  unfold lt; unfold ltAP; unfold ltSC; simp

/-- T < T^† for T ∈ St ∪ {0}. -/
theorem lt_dag_self (t : T) (ht : stOrZero t = true) : lt t (dag t) = true := by
  cases t with
  | zero => unfold lt; rfl
  | psi p c =>
    simp [stOrZero, inSt] at ht
    subst ht
    unfold lt; unfold ltAP; unfold ltSC; unfold case3; simp [stOrZero, inSt]
  | dag u =>
    have hu : stOrZero u = true := by
      simp [stOrZero, inSt] at ht ⊢; exact ht
    have hne : u ≠ dag u := by
      intro h; have := congrArg sizeOf h; simp at this
    unfold lt; unfold ltAP; unfold ltSC; unfold case2
    simp [hu, ht, hne]
  | _ => simp [stOrZero, inSt] at ht

/-- Lemma 3.19 (syntactic, F₀): ψ_S(b) < S for S = T^† with T ∈ St ∪ {0}. -/
theorem psiS_lt_S (t b : T) (ht : stOrZero t = true) :
    lt (psi (dag t) b) (dag t) = true := by
  unfold lt; unfold ltAP; unfold ltSC; unfold case4
  simp [ht, lt_dag_self t ht]

/-- For ψ-terms with the same subscript π ∈ {Ω, 𝕀}, case 5 decides `<`. -/
theorem lt_of_case5 (π b a : T) (hπ : π = Om ∨ π = I ∨ ∃ t, π = dag t) (hne : b ≠ a)
    (h : case5 (psi π b) (psi π a) = true) : lt (psi π b) (psi π a) = true := by
  rcases hπ with rfl | rfl | ⟨t, rfl⟩
  · unfold lt; unfold ltAP; unfold ltSC; simp [hne, h]
  · unfold lt; unfold ltAP; unfold ltSC; simp [hne, h]
  · unfold lt; unfold ltAP; unfold ltSC; simp [hne, h]

/-- **Totality of `<` on ψ_π-terms with the same subscript π ∈ {Ω, 𝕀, S}**
    (the content of Props. 3.17.1, 3.17.4 and, for f = ∅, Prop. 3.27 with π = κ), given totality for the
    smaller pairs: (b, a), and every subterm of π, b (resp. π, a) against
    a (resp. b).  These hypotheses are what an induction on size provides. -/
theorem tot_psi_same (π b a : T)
    (hπ : π = Om ∨ π = I ∨ ∃ t, π = dag t ∧ stOrZero t = true) (hba : Tot b a)
    (H1 : ∀ y, SubT y π ∨ SubT y b → Tot y a)
    (H2 : ∀ y, SubT y π ∨ SubT y a → Tot y b) :
    Tot (psi π b) (psi π a) := by
  have hπlt : ∀ c, lt (psi π c) π = true := by
    rcases hπ with rfl | rfl | ⟨t, rfl, ht⟩
    · exact psiOm_lt_Om
    · exact psiI_lt_I
    · exact fun c => psiS_lt_S t c ht
  have hπ' : π = Om ∨ π = I ∨ ∃ t, π = dag t := by
    rcases hπ with h | h | ⟨t, h, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨t, h⟩)
  rcases hba with hlt | heq | hgt
  · -- b < a
    have hne : b ≠ a := by intro e; subst e; simp [lt_irrefl] at hlt
    have d1 := K_dich (psi π a) a π (fun y h => H1 y (Or.inl h))
    have d2 := K_dich (psi π a) a b (fun y h => H1 y (Or.inr h))
    by_cases both : Klt (psi π a) π a = true ∧ Klt (psi π a) b a = true
    · left
      apply lt_of_case5 π b a hπ' hne
      unfold case5; simp [hlt, hπlt, both.1, both.2]
    · right; right
      apply lt_of_case5 π a b hπ' hne.symm
      have hk : Kge (psi π a) π a = true ∨ Kge (psi π a) b a = true := by
        rcases d1 with d1 | d1 <;> rcases d2 with d2 | d2 <;> simp_all
      unfold case5; rcases hk with hk | hk <;> simp [hlt, hk]
  · right; left; rw [heq]
  · -- a < b
    have hne : a ≠ b := by intro e; subst e; simp [lt_irrefl] at hgt
    have d1 := K_dich (psi π b) b π (fun y h => H2 y (Or.inl h))
    have d2 := K_dich (psi π b) b a (fun y h => H2 y (Or.inr h))
    by_cases both : Klt (psi π b) π b = true ∧ Klt (psi π b) a b = true
    · right; right
      apply lt_of_case5 π a b hπ' hne
      unfold case5; simp [hgt, hπlt, both.1, both.2]
    · left
      apply lt_of_case5 π b a hπ' hne.symm
      have hk : Kge (psi π b) π b = true ∨ Kge (psi π b) a b = true := by
        rcases d1 with d1 | d1 <;> rcases d2 with d2 | d2 <;> simp_all
      unfold case5; rcases hk with hk | hk <;> simp [hgt, hk]

#print axioms tot_psi_same

/-- Asymmetry for one pair. -/
def Asym (x y : T) : Prop := ¬ (lt x y = true ∧ (x = y ∨ lt y x = true))

/-- K-set exclusivity: K_δ(x) < a and a ≤ K_δ(x) cannot both hold. -/
theorem K_excl (δ a : T) : ∀ x, (∀ y, SubT y x → Asym y a) →
    ¬ (Klt δ x a = true ∧ Kge δ x a = true) := by
  intro x
  induction x with
  | zero => intro _ h; unfold Kge at h; simp at h
  | Om => intro _ h; unfold Kge at h; simp at h
  | I => intro _ h; unfold Kge at h; simp at h
  | add u v ihu ihv =>
    intro H ⟨h1, h2⟩
    have hu := ihu (fun y h => H y (.add_l h))
    have hv := ihv (fun y h => H y (.add_r h))
    unfold Klt at h1; unfold Kge at h2; simp at h1 h2
    rcases h2 with h2 | h2
    · exact hu ⟨h1.1, h2⟩
    · exact hv ⟨h1.2, h2⟩
  | phi u v ihu ihv =>
    intro H ⟨h1, h2⟩
    have hu := ihu (fun y h => H y (.phi_l h))
    have hv := ihv (fun y h => H y (.phi_r h))
    unfold Klt at h1; unfold Kge at h2; simp at h1 h2
    rcases h2 with h2 | h2
    · exact hu ⟨h1.1, h2⟩
    · exact hv ⟨h1.2, h2⟩
  | psi p a' ihp iha =>
    intro H ⟨h1, h2⟩
    have hp := ihp (fun y h => H y (.psi_l h))
    have ha := iha (fun y h => H y (.psi_r h))
    have hy := H a' (.psi_r (.refl _))
    unfold Klt at h1; unfold Kge at h2
    by_cases hd : lt (psi p a') δ = true
    · simp [hd] at h2
    · simp only [hd, Bool.false_or, Bool.and_eq_true] at h1
      simp only [hd, Bool.not_false, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at h2
      obtain ⟨⟨h1a, h1p⟩, h1b⟩ := h1
      rcases h2 with ((h2 | h2) | h2) | h2
      · exact hy ⟨h1a, Or.inl h2.symm⟩
      · exact hy ⟨h1a, Or.inr h2⟩
      · exact hp ⟨h1p, h2⟩
      · exact ha ⟨h1b, h2⟩
  | dag t iht =>
    intro H ⟨h1, h2⟩
    have ht := iht (fun y h => H y (.dag h))
    unfold Klt at h1; unfold Kge at h2
    by_cases hz : t = zero
    · simp [hz] at h2
    · by_cases hd : lt (dag t) δ = true
      · simp [hd] at h2
      · simp only [hz, hd, decide_false, Bool.false_or] at h1
        simp only [hz, hd, decide_false, Bool.not_false, Bool.true_and] at h2
        exact ht ⟨h1, h2⟩

/-- For same-subscript ψ-terms, `<` is exactly case 5. -/
theorem lt_eq_case5 (π b a : T) (hπ : π = Om ∨ π = I ∨ ∃ t, π = dag t) (hne : b ≠ a) :
    lt (psi π b) (psi π a) = case5 (psi π b) (psi π a) := by
  rcases hπ with rfl | rfl | ⟨t, rfl⟩
  · unfold lt; unfold ltAP; unfold ltSC; simp [hne]
  · unfold lt; unfold ltAP; unfold ltSC; unfold case2 case3 case4 case7; simp [hne, isSSt]
  · unfold lt; unfold ltAP; unfold ltSC; unfold case2 case3 case4 case7; simp [hne]

/-- **Asymmetry of `<` on same-subscript ψ-terms**, given asymmetry for the
    smaller pairs and that π is not ≤ ψ_π(c). -/
theorem asym_psi_same (π b a : T) (hπ : π = Om ∨ π = I ∨ ∃ t, π = dag t)
    (hab : ¬ (lt b a = true ∧ lt a b = true))
    (hπnot : ∀ c, π ≠ psi π c ∧ lt π (psi π c) = false)
    (H1 : ∀ y, SubT y π ∨ SubT y b → Asym y a)
    (H2 : ∀ y, SubT y π ∨ SubT y a → Asym y b) :
    ¬ (lt (psi π b) (psi π a) = true ∧ lt (psi π a) (psi π b) = true) := by
  intro ⟨h1, h2⟩
  have hne : b ≠ a := by intro e; subst e; simp [lt_irrefl] at h1
  rw [lt_eq_case5 π b a hπ hne] at h1
  rw [lt_eq_case5 π a b hπ hne.symm] at h2
  have e1 := K_excl (psi π a) a π (fun y h => H1 y (Or.inl h))
  have e2 := K_excl (psi π a) a b (fun y h => H1 y (Or.inr h))
  have e3 := K_excl (psi π b) b π (fun y h => H2 y (Or.inl h))
  have e4 := K_excl (psi π b) b a (fun y h => H2 y (Or.inr h))
  have na := hπnot a
  have nb := hπnot b
  unfold case5 at h1 h2
  simp [lt_irrefl, na.1, na.2, nb.1, nb.2, hne, Ne.symm hne] at h1 h2
  rcases h1 with ⟨⟨⟨x1, _⟩, x2⟩, x3⟩ | ⟨y1, y2⟩ <;>
  rcases h2 with ⟨⟨⟨z1, _⟩, z2⟩, z3⟩ | ⟨w1, w2⟩
  · exact hab ⟨x1, z1⟩
  · rcases w2 with w2 | w2
    · exact e1 ⟨x2, w2⟩
    · exact e2 ⟨x3, w2⟩
  · rcases y2 with y2 | y2
    · exact e3 ⟨z2, y2⟩
    · exact e4 ⟨z3, y2⟩
  · exact hab ⟨w1, y1⟩

#print axioms asym_psi_same

/-- k-fold dagger. -/
def dagN : Nat → T → T
  | 0, t => t
  | k+1, t => dag (dagN k t)

theorem dagN_ne (k : Nat) (u : T) : dagN (k+1) u ≠ u := by
  intro h
  have := congrArg sizeOf h
  have hs : ∀ j, sizeOf (dagN j u) ≥ sizeOf u + j := by
    intro j; induction j with
    | zero => simp [dagN]
    | succ j ih => simp [dagN]; omega
  have := hs (k+1); omega

theorem stOrZero_dagN (k : Nat) (u : T) (h : stOrZero u = true) : stOrZero (dagN k u) = true := by
  induction k with
  | zero => simpa [dagN]
  | succ k ih => simp [dagN, stOrZero, inSt] at ih ⊢; exact ih

/-- T^{†…†} ≮ T for T ∈ St ∪ {0} (at least one dagger). -/
theorem dagN_not_lt (u : T) (hu : stOrZero u = true) : ∀ k, lt (dagN (k+1) u) u = false := by
  induction u with
  | zero => intro k; exact not_lt_zero _
  | psi p c ihp ihc =>
    have hp : p = I := by simpa [stOrZero, inSt] using hu
    subst hp
    intro k
    induction k with
    | zero =>
      unfold dagN dagN; unfold lt; unfold ltAP; unfold ltSC
      unfold case2 case3 case4 case5 case7; simp [lt_irrefl]
    | succ k ih =>
      have hs := stOrZero_dagN (k+1) (psi I c) hu
      show lt (dag (dagN (k+1) (psi I c))) (psi I c) = false
      unfold lt; unfold ltAP; unfold ltSC
      unfold case2 case3 case4 case5 case7; simp [ih]
  | dag v ihv =>
    have hv : stOrZero v = true := by simpa [stOrZero, inSt] using hu
    intro k
    have h1 := ihv hv (k+1)
    have hne := dagN_ne (k+1) v
    show lt (dag (dagN k (dag v))) (dag v) = false
    have e : dagN k (dag v) = dagN (k+1) v := by
      clear h1 hne; induction k with
      | zero => rfl
      | succ k ih => simp [dagN] at ih ⊢; exact ih
    rw [e]
    have h1' : lt (dag (dagN (k+1) v)) v = false := h1
    have hne' : dag (dagN (k+1) v) ≠ v := hne
    unfold lt; unfold ltAP; unfold ltSC
    unfold case2 case3 case4 case5 case7
    simp [h1', hne']
  | _ => intro k; simp [stOrZero, inSt] at hu

/-- The side condition of `asym_psi_same`, discharged for π ∈ {Ω, 𝕀, S}. -/
theorem pi_not_le_psi (π : T) (hπ : π = Om ∨ π = I ∨ ∃ t, π = dag t ∧ stOrZero t = true) :
    ∀ c, π ≠ psi π c ∧ lt π (psi π c) = false := by
  intro c
  rcases hπ with rfl | rfl | ⟨t, rfl, ht⟩
  · refine ⟨by simp, ?_⟩; unfold lt; unfold ltAP; unfold ltSC; simp
  · refine ⟨by simp, ?_⟩; unfold lt; unfold ltAP; unfold ltSC; simp
  · refine ⟨by simp, ?_⟩
    have h0 := dagN_not_lt t ht 0
    simp [dagN] at h0
    have hne : dag t ≠ t := dagN_ne 0 t
    unfold lt; unfold ltAP; unfold ltSC
    unfold case2 case3 case4 case5 case7
    simp [h0, hne]

#print axioms pi_not_le_psi

end Z2Consistency.Core
