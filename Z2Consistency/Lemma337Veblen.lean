/-
  Lemma337Veblen.lean
  ===================
  Lemma 3.37 (F₀): the Veblen and Cantor layers.  Trichotomy (`Tri`: total
  and asymmetric) for φ vs φ, φ vs atom, sum vs sum, sum vs additive
  principal, and 0 vs anything, each from `Tri` of smaller pairs.
  None of these needs normal-form hypotheses.  No `sorry`.
-/
import Z2Consistency.Lemma337PsiSI
namespace Z2Consistency.Core
open T

/-- Additive principal and not a φ-term: the atoms. -/
theorem isAtom_iff (x : T) : isAtom x = true ↔ (x = Om ∨ x = I ∨ (∃ p c, x = psi p c) ∨ ∃ t, x = dag t) := by
  cases x <;> simp [isAtom]

/-- On φ-terms, `lt` is `ltAP`. -/
theorem lt_phi_phi (b1 g1 b2 g2 : T) :
    lt (phi b1 g1) (phi b2 g2) =
      (if lt b1 b2 then lt g1 (phi b2 g2) else if b1 = b2 then lt g1 g2
       else (decide (phi b1 g1 = g2) || lt (phi b1 g1) g2)) := by
  rw [lt.eq_def]; simp only []; rw [ltAP.eq_def]

theorem lt_phi_atom (b g a : T) (ha : isAtom a = true) :
    lt (phi b g) a = (lt b a && lt g a) := by
  rcases (isAtom_iff a).1 ha with rfl | rfl | ⟨p, c, rfl⟩ | ⟨t, rfl⟩ <;>
    (rw [lt.eq_def]; simp only []; rw [ltAP.eq_def])

theorem lt_atom_phi (a b g : T) (ha : isAtom a = true) :
    lt a (phi b g) = ((decide (a = b) || lt a b) || (decide (a = g) || lt a g)) := by
  rcases (isAtom_iff a).1 ha with rfl | rfl | ⟨p, c, rfl⟩ | ⟨t, rfl⟩ <;>
    (rw [lt.eq_def]; simp only []; rw [ltAP.eq_def])

/-- Trichotomy for one pair: total and asymmetric. -/
def Tri (x y : T) : Prop := Tot x y ∧ ¬ (lt x y = true ∧ lt y x = true)

theorem Tri_symm {x y : T} (h : Tri x y) : Tri y x := by
  obtain ⟨t, a⟩ := h
  refine ⟨?_, fun ⟨h1, h2⟩ => a ⟨h2, h1⟩⟩
  rcases t with t | t | t
  · exact Or.inr (Or.inr t)
  · exact Or.inr (Or.inl t.symm)
  · exact Or.inl t

/-- **Veblen layer, φ vs φ**: from trichotomy of the smaller pairs. -/
theorem tri_phi_phi (b1 g1 b2 g2 : T)
    (hb : Tri b1 b2) (hg : Tri g1 g2)
    (h1 : Tri g1 (phi b2 g2)) (h2 : Tri g2 (phi b1 g1)) :
    Tri (phi b1 g1) (phi b2 g2) := by
  have r1 := lt_phi_phi b1 g1 b2 g2
  have r2 := lt_phi_phi b2 g2 b1 g1
  obtain ⟨hbt, hba⟩ := hb
  rcases hbt with hlt | rfl | hgt
  · have hn : lt b2 b1 = false := by
      cases h : lt b2 b1
      · rfl
      · exact absurd ⟨hlt, h⟩ hba
    have hne : b2 ≠ b1 := by intro e; subst e; simp [lt_irrefl] at hlt
    simp only [hlt, hn, hne, ite_true, ite_false, Bool.false_eq_true] at r1 r2
    obtain ⟨t1, a1⟩ := h1
    refine ⟨?_, ?_⟩
    · rcases t1 with t1 | t1 | t1
      · left; rw [r1]; exact t1
      · right; right; rw [r2]; simp [t1]
      · right; right; rw [r2]; simp [t1]
    · intro ⟨x1, x2⟩
      rw [r1] at x1; rw [r2] at x2
      simp only [Bool.or_eq_true, decide_eq_true_eq] at x2
      rcases x2 with e | x2
      · subst e; simp [lt_irrefl] at x1
      · exact a1 ⟨x1, x2⟩
  · simp only [lt_irrefl, ite_true, ite_false, Bool.false_eq_true] at r1 r2
    obtain ⟨gt, ga⟩ := hg
    refine ⟨?_, ?_⟩
    · rcases gt with t | rfl | t
      · left; rw [r1]; exact t
      · right; left; rfl
      · right; right; rw [r2]; exact t
    · intro ⟨x1, x2⟩; rw [r1] at x1; rw [r2] at x2; exact ga ⟨x1, x2⟩
  · have hn : lt b1 b2 = false := by
      cases h : lt b1 b2
      · rfl
      · exact absurd ⟨h, hgt⟩ hba
    have hne : b1 ≠ b2 := by intro e; subst e; simp [lt_irrefl] at hgt
    simp only [hgt, hn, hne, ite_true, ite_false, Bool.false_eq_true] at r1 r2
    obtain ⟨t2, a2⟩ := h2
    refine ⟨?_, ?_⟩
    · rcases t2 with t2 | t2 | t2
      · right; right; rw [r2]; exact t2
      · left; rw [r1]; simp [t2]
      · left; rw [r1]; simp [t2]
    · intro ⟨x1, x2⟩
      rw [r1] at x1; rw [r2] at x2
      simp only [Bool.or_eq_true, decide_eq_true_eq] at x1
      rcases x1 with e | x1
      · subst e; simp [lt_irrefl] at x2
      · exact a2 ⟨x2, x1⟩

/-- **Veblen layer, φ vs atom**. -/
theorem tri_phi_atom (b g a : T) (ha : isAtom a = true) (hb : Tri b a) (hg : Tri g a) :
    Tri (phi b g) a := by
  have r1 := lt_phi_atom b g a ha
  have r2 := lt_atom_phi a b g ha
  obtain ⟨bt, ba⟩ := hb
  obtain ⟨gt, ga⟩ := hg
  refine ⟨?_, ?_⟩
  · by_cases hb' : lt b a = true
    · by_cases hg' : lt g a = true
      · left; rw [r1]; simp [hb', hg']
      · right; right; rw [r2]
        rcases gt with t | t | t
        · exact absurd t hg'
        · simp [t]
        · simp [t]
    · right; right; rw [r2]
      rcases bt with t | t | t
      · exact absurd t hb'
      · simp [t]
      · simp [t]
  · intro ⟨x1, x2⟩
    rw [r1] at x1; rw [r2] at x2
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at x1 x2
    rcases x2 with (e | x2) | (e | x2)
    · subst e; simp [lt_irrefl] at x1
    · exact ba ⟨x1.1, x2⟩
    · subst e; simp [lt_irrefl] at x1
    · exact ga ⟨x1.2, x2⟩

theorem lt_eq_ltAP (a b : T) (ha : isAP a = true) (hb : isAP b = true) :
    lt a b = ltAP a b := by
  cases a <;> cases b <;> simp [isAP] at ha hb <;> (rw [lt.eq_def])

theorem lt_add_add (x1 x2 y1 y2 : T) (h1 : isAP x1 = true) (h2 : isAP y1 = true) :
    lt (add x1 x2) (add y1 y2) = (if x1 = y1 then lt x2 y2 else lt x1 y1) := by
  rw [lt.eq_def]; simp only []; rw [lt_eq_ltAP x1 y1 h1 h2]

theorem lt_add_ap (x1 x2 y : T) (h1 : isAP x1 = true) (hy : isAP y = true) :
    lt (add x1 x2) y = (if x1 = y then false else lt x1 y) := by
  cases y <;> simp [isAP] at hy <;>
    (rw [lt.eq_def]; simp only []; rw [lt_eq_ltAP x1 _ h1 (by simp [isAP])])

theorem lt_ap_add (x y1 y2 : T) (hx : isAP x = true) (h1 : isAP y1 = true) :
    lt x (add y1 y2) = (if x = y1 then true else lt x y1) := by
  cases x <;> simp [isAP] at hx <;>
    (rw [lt.eq_def]; simp only []; rw [lt_eq_ltAP _ y1 (by simp [isAP]) h1])

/-- **Sums vs sums**: compare heads, then tails. -/
theorem tri_add_add (x1 x2 y1 y2 : T) (hx : isAP x1 = true) (hy : isAP y1 = true)
    (h1 : Tri x1 y1) (h2 : Tri x2 y2) : Tri (add x1 x2) (add y1 y2) := by
  rw [Tri, Tot, lt_add_add x1 x2 y1 y2 hx hy, lt_add_add y1 y2 x1 x2 hy hx]
  obtain ⟨t1, a1⟩ := h1
  obtain ⟨t2, a2⟩ := h2
  rcases t1 with t | rfl | t
  · have hne : x1 ≠ y1 := by intro e; subst e; simp [lt_irrefl] at t
    simp only [hne, Ne.symm hne, ite_false]
    exact ⟨Or.inl t, fun ⟨u, v⟩ => a1 ⟨u, v⟩⟩
  · simp only [ite_true]
    refine ⟨?_, fun ⟨u, v⟩ => a2 ⟨u, v⟩⟩
    rcases t2 with t | rfl | t
    · exact Or.inl t
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr t)
  · have hne : x1 ≠ y1 := by intro e; subst e; simp [lt_irrefl] at t
    simp only [hne, Ne.symm hne, ite_false]
    exact ⟨Or.inr (Or.inr t), fun ⟨u, v⟩ => a1 ⟨u, v⟩⟩

/-- **Sum vs additive principal**: the sum is bigger iff its head is ≥. -/
theorem tri_add_ap (x1 x2 y : T) (hx : isAP x1 = true) (hy : isAP y = true)
    (h : Tri x1 y) : Tri (add x1 x2) y := by
  rw [Tri, Tot, lt_add_ap x1 x2 y hx hy, lt_ap_add y x1 x2 hy hx]
  obtain ⟨t, a⟩ := h
  rcases t with t | rfl | t
  · have hne : x1 ≠ y := by intro e; subst e; simp [lt_irrefl] at t
    simp only [hne, Ne.symm hne, ite_false]
    exact ⟨Or.inl t, fun ⟨u, v⟩ => a ⟨u, v⟩⟩
  · simp
  · have hne : x1 ≠ y := by intro e; subst e; simp [lt_irrefl] at t
    simp only [hne, Ne.symm hne, ite_false]
    exact ⟨Or.inr (Or.inr t), fun ⟨u, v⟩ => a ⟨u, v⟩⟩

theorem tri_zero (x : T) : Tri zero x := by
  by_cases h : x = zero
  · subst h; exact ⟨Or.inr (Or.inl rfl), by simp [lt_irrefl]⟩
  · exact ⟨Or.inl (zero_lt x h), by simp [not_lt_zero]⟩

#print axioms tri_add_add
#print axioms tri_add_ap
#print axioms tri_phi_phi
#print axioms tri_phi_atom

end Z2Consistency.Core
