/-
  Lemma337Main.lean
  =================
  Lemma 3.37 (F₀): the trichotomy induction, assembled.

  `tri_F0`: for all valid x, y in F₀, exactly one of x < y, x = y, y < x
  holds, by strong induction on size(x) + size(y).  Every shape pair is
  discharged by the lemmas of Lemma337*.lean EXCEPT one family, taken as the
  hypothesis `Hcross`:

      ψ_π(b) vs ψ_κ(a) with π ≠ κ and π, κ ≠ Ω
      (ψ_𝕀 vs ψ_S, and ψ_S vs ψ_{S'} for S ≠ S'),

  with the induction hypothesis for all smaller pairs available.  So the
  whole of trichotomy for F₀ now rests on that family alone; see NOTES.md
  for why it is the hard one.  No `sorry`.
-/
import Z2Consistency.Lemma337Veblen
namespace Z2Consistency.Core
open T

theorem isOT_add {x y : T} (h : isOT (add x y) = true) :
    isOT x = true ∧ isOT y = true ∧ isAP x = true := by
  unfold isOT at h; simp only [Bool.and_eq_true] at h; exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2⟩

theorem isOT_phi {b g : T} (h : isOT (phi b g) = true) : isOT b = true ∧ isOT g = true := by
  unfold isOT at h; simp only [Bool.and_eq_true] at h; exact ⟨h.1.1.1, h.1.1.2⟩

theorem isOT_dag {t : T} (h : isOT (dag t) = true) : isOT t = true ∧ stOrZero t = true := by
  unfold isOT at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
  rcases h with rfl | ⟨h1, h2⟩
  · exact ⟨by unfold isOT; rfl, by simp [stOrZero]⟩
  · exact ⟨h1, by simp [stOrZero, h2]⟩

theorem isOT_psi {p a : T} (h : isOT (psi p a) = true) :
    isOT a = true ∧ (p = Om ∨ p = I ∨ ∃ s, p = dag s ∧ isOT (dag s) = true ∧ stOrZero s = true) := by
  cases p with
  | Om => unfold isOT at h; simp only [Bool.and_eq_true] at h; exact ⟨h.1, Or.inl rfl⟩
  | I => unfold isOT at h; simp only [Bool.and_eq_true] at h; exact ⟨h.1, Or.inr (Or.inl rfl)⟩
  | dag s =>
    unfold isOT at h; simp only [Bool.and_eq_true] at h
    refine ⟨h.1.1.1.1.2, Or.inr (Or.inr ⟨s, rfl, h.1.1.1.1.1, (isOT_dag h.1.1.1.1.1).2⟩)⟩
  | _ => unfold isOT at h; simp at h

theorem isOT_sub {y x : T} (hs : SubT y x) (hx : isOT x = true) : isOT y = true := by
  induction hs with
  | refl => exact hx
  | add_l _ ih => exact ih (isOT_add hx).1
  | add_r _ ih => exact ih (isOT_add hx).2.1
  | phi_l _ ih => exact ih (isOT_phi hx).1
  | phi_r _ ih => exact ih (isOT_phi hx).2
  | psi_l _ ih =>
    obtain ⟨_, hp⟩ := isOT_psi hx
    rcases hp with rfl | rfl | ⟨s, rfl, hs, _⟩
    · exact ih (by unfold isOT; rfl)
    · exact ih (by unfold isOT; rfl)
    · exact ih hs
  | psi_r _ ih => exact ih (isOT_psi hx).1
  | dag _ ih => exact ih (isOT_dag hx).1

theorem size_sub {y x : T} (hs : SubT y x) : sizeOf y ≤ sizeOf x := by
  induction hs <;> simp <;> omega

#print axioms isOT_sub

theorem size_sub_lt {y x : T} (hs : SubT y x) (hne : y ≠ x) : sizeOf y < sizeOf x := by
  cases hs with
  | refl => exact absurd rfl hne
  | add_l h => have := size_sub h; simp; omega
  | add_r h => have := size_sub h; simp; omega
  | phi_l h => have := size_sub h; simp; omega
  | phi_r h => have := size_sub h; simp; omega
  | psi_l h => have := size_sub h; simp; omega
  | psi_r h => have := size_sub h; simp; omega
  | dag h => have := size_sub h; simp; omega

theorem tri_refl (x : T) : Tri x x := ⟨Or.inr (Or.inl rfl), by simp [lt_irrefl]⟩

theorem asym_of_tri {x y : T} (h : Tri x y) : Asym x y := by
  intro ⟨h1, h2⟩
  rcases h2 with rfl | h2
  · simp [lt_irrefl] at h1
  · exact h.2 ⟨h1, h2⟩

theorem subT_dagN (u : T) : ∀ k, SubT u (dagN k u) := by
  intro k; induction k with
  | zero => exact .refl _
  | succ k ih => exact .dag ih

/-- Stable pairs: trichotomy from the bases. -/
theorem tri_stable (x y : T) (hx : stOrZero x = true) (hy : stOrZero y = true)
    (H : ∀ u v, isBase u = true → isBase v = true → SubT u x → SubT v y → Tri u v) :
    Tri x y := by
  obtain ⟨k, u, hu, rfl⟩ := stOrZero_decomp x hx
  obtain ⟨m, v, hv, rfl⟩ := stOrZero_decomp y hy
  have h := H u v hu hv (subT_dagN u k) (subT_dagN v m)
  exact ⟨tot_dagN u v hu hv k m h.1, asym_dagN u v hu hv k m h.2⟩

/-- Same-subscript ψ-pairs as a `Tri`. -/
theorem tri_psi_same (π b a : T)
    (hπ : π = Om ∨ π = I ∨ ∃ t, π = dag t ∧ stOrZero t = true) (hba : Tri b a)
    (H1 : ∀ y, SubT y π ∨ SubT y b → Tri y a)
    (H2 : ∀ y, SubT y π ∨ SubT y a → Tri y b) :
    Tri (psi π b) (psi π a) := by
  have hπ' : π = Om ∨ π = I ∨ ∃ t, π = dag t := by
    rcases hπ with h | h | ⟨t, h, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨t, h⟩)
  refine ⟨tot_psi_same π b a hπ hba.1 (fun y h => (H1 y h).1) (fun y h => (H2 y h).1), ?_⟩
  exact asym_psi_same π b a hπ' hba.2 (pi_not_le_psi π hπ)
    (fun y h => asym_of_tri (H1 y h)) (fun y h => asym_of_tri (H2 y h))

theorem tri_of_lt {x y : T} (h1 : lt x y = true) (h2 : lt y x = false) : Tri x y :=
  ⟨Or.inl h1, by simp [h2]⟩

/-- The one open family: ψ-terms with different subscripts, neither Ω. -/
def IsCross (x y : T) : Prop :=
  ∃ π b κ a, x = psi π b ∧ y = psi κ a ∧ π ≠ κ ∧ π ≠ Om ∧ κ ≠ Om

theorem IsCross.symm {x y : T} (h : IsCross x y) : IsCross y x := by
  obtain ⟨π, b, κ, a, rfl, rfl, h1, h2, h3⟩ := h
  exact ⟨κ, a, π, b, rfl, rfl, Ne.symm h1, h3, h2⟩

/-- 𝕀 / Ω / ψ_Ω against any other atom. -/
theorem tri_low (x y : T) (ax : isAtom x = true) (ay : isAtom y = true) (hne : x ≠ y)
    (hlow : x = I ∨ x = Om ∨ ∃ c, x = psi Om c)
    (hnot : ¬ ∃ a, y = psi Om a ∨ False) (hyI : y ≠ I) (hyOm : y ≠ Om ∨ x = I) : Tri x y := by
  have hO : ∀ c, y ≠ psi Om c := fun c h => hnot ⟨c, Or.inl h⟩
  rcases hlow with rfl | rfl | ⟨c, rfl⟩
  · obtain ⟨h1, h2⟩ := tri_I y ay hyI; exact Tri_symm (tri_of_lt h1 h2)
  · have hyOm' : y ≠ Om := by rcases hyOm with h | h; exact h; simp at h
    obtain ⟨h1, h2⟩ := tri_Om y ay hyI hyOm' hO; exact tri_of_lt h1 h2
  · obtain ⟨h1, h2⟩ := tri_psiOm c y ay hyI hO; exact tri_of_lt h1 h2

/-- Same-subscript ψ-pairs from the induction hypothesis. -/
theorem same_from_IH (π b a : T)
    (hπ : π = Om ∨ π = I ∨ ∃ t, π = dag t ∧ stOrZero t = true) (hπv : isOT π = true)
    (hb : isOT b = true) (ha : isOT a = true)
    (IH : ∀ u v, isOT u = true → isOT v = true →
      (sizeOf u + sizeOf v < sizeOf (psi π b) + sizeOf (psi π a) ∧ (sizeOf u ≤ sizeOf (psi π b) ∨ sizeOf u ≤ sizeOf (psi π a)) ∧
        (sizeOf v ≤ sizeOf (psi π b) ∨ sizeOf v ≤ sizeOf (psi π a))) → Tri u v) :
    Tri (psi π b) (psi π a) := by
  apply tri_psi_same π b a hπ (IH b a hb ha (by simp; omega))
  · intro y h
    rcases h with h | h
    · exact IH y a (isOT_sub h hπv) ha (by have := size_sub h; simp; omega)
    · exact IH y a (isOT_sub h hb) ha (by have := size_sub h; simp; omega)
  · intro y h
    rcases h with h | h
    · exact IH y b (isOT_sub h hπv) hb (by have := size_sub h; simp; omega)
    · exact IH y b (isOT_sub h ha) hb (by have := size_sub h; simp; omega)

theorem stOrZero_dag_of_isOT {t : T} (h : isOT (dag t) = true) : stOrZero (dag t) = true := by
  have := (isOT_dag h).2
  simp [stOrZero, inSt] at this ⊢; exact this

/-- Stable pair with x a dagger term, from the induction hypothesis. -/
theorem stable_from_IH (t y : T) (hx : isOT (dag t) = true) (hy : isOT y = true)
    (hys : stOrZero y = true)
    (IH : ∀ u v, isOT u = true → isOT v = true →
      (sizeOf u + sizeOf v < sizeOf (dag t) + sizeOf y ∧ (sizeOf u ≤ sizeOf (dag t) ∨ sizeOf u ≤ sizeOf y) ∧
        (sizeOf v ≤ sizeOf (dag t) ∨ sizeOf v ≤ sizeOf y)) → Tri u v) : Tri (dag t) y := by
  apply tri_stable (dag t) y (stOrZero_dag_of_isOT hx) hys
  intro u v hu hv su sv
  have hne : u ≠ dag t := by intro h; subst h; simp [isBase] at hu
  have h1 := size_sub_lt su hne
  have h2 := size_sub sv
  exact IH u v (isOT_sub su hx) (isOT_sub sv hy) (by omega)

/-- Case 4 from the induction hypothesis. -/
theorem case4_from_IH (t b s : T) (hx : isOT (psi (dag t) b) = true) (hy : isOT (dag s) = true)
    (IH : ∀ u v, isOT u = true → isOT v = true →
      (sizeOf u + sizeOf v < sizeOf (psi (dag t) b) + sizeOf (dag s) ∧ (sizeOf u ≤ sizeOf (psi (dag t) b) ∨ sizeOf u ≤ sizeOf (dag s)) ∧
        (sizeOf v ≤ sizeOf (psi (dag t) b) ∨ sizeOf v ≤ sizeOf (dag s))) → Tri u v) :
    Tri (psi (dag t) b) (dag s) := by
  obtain ⟨_, hp⟩ := isOT_psi hx
  have ht : isOT (dag t) = true ∧ stOrZero t = true := by
    rcases hp with h | h | ⟨s', h, hv, hs'⟩
    · simp at h
    · simp at h
    · simp at h; subst h; exact ⟨hv, hs'⟩
  have hs := (isOT_dag hy).2
  have h := IH t (dag s) (isOT_dag ht.1).1 hy (by simp; omega)
  exact ⟨tot_psiS_dag t b s ht.2 hs h.1, asym_psiS_dag t b s h.2⟩

theorem isOT_Om : isOT Om = true := by unfold isOT; rfl
theorem isOT_I : isOT I = true := by unfold isOT; rfl

/-- **All atom pairs**, from the induction hypothesis and the open cross case. -/
theorem tri_atoms (x y : T) (hx : isOT x = true) (hy : isOT y = true)
    (ax : isAtom x = true) (ay : isAtom y = true)
    (IH : ∀ u v, isOT u = true → isOT v = true → (sizeOf u + sizeOf v < sizeOf x + sizeOf y ∧ (sizeOf u ≤ sizeOf x ∨ sizeOf u ≤ sizeOf y) ∧
        (sizeOf v ≤ sizeOf x ∨ sizeOf v ≤ sizeOf y)) → Tri u v)
    (Hc : IsCross x y → Tri x y) : Tri x y := by
  by_cases e : x = y
  · subst e; exact tri_refl x
  by_cases xI : x = I
  · subst xI; obtain ⟨h1, h2⟩ := tri_I y ay (Ne.symm e); exact Tri_symm (tri_of_lt h1 h2)
  by_cases yI : y = I
  · subst yI; obtain ⟨h1, h2⟩ := tri_I x ax e; exact tri_of_lt h1 h2
  by_cases xO : ∃ c, x = psi Om c
  · obtain ⟨c, rfl⟩ := xO
    by_cases yO : ∃ a, y = psi Om a
    · obtain ⟨a, rfl⟩ := yO
      exact same_from_IH Om c a (Or.inl rfl) isOT_Om (isOT_psi hx).1 (isOT_psi hy).1 IH
    · obtain ⟨h1, h2⟩ := tri_psiOm c y ay yI (fun a h => yO ⟨a, h⟩); exact tri_of_lt h1 h2
  by_cases yO : ∃ a, y = psi Om a
  · obtain ⟨a, rfl⟩ := yO
    obtain ⟨h1, h2⟩ := tri_psiOm a x ax xI (fun c h => xO ⟨c, h⟩); exact Tri_symm (tri_of_lt h1 h2)
  by_cases xOm : x = Om
  · subst xOm
    obtain ⟨h1, h2⟩ := tri_Om y ay yI (Ne.symm e) (fun a h => yO ⟨a, h⟩); exact tri_of_lt h1 h2
  by_cases yOm : y = Om
  · subst yOm
    obtain ⟨h1, h2⟩ := tri_Om x ax xI e (fun c h => xO ⟨c, h⟩); exact Tri_symm (tri_of_lt h1 h2)
  -- remaining: x, y ∈ {ψ_𝕀(·), ψ_S(·), S}
  cases x with
  | psi p b =>
    obtain ⟨hb, hp⟩ := isOT_psi hx
    rcases hp with rfl | rfl | ⟨t, rfl, htv, ht⟩
    · exact absurd ⟨b, rfl⟩ xO
    · cases y with
      | psi q a =>
        obtain ⟨ha, hq⟩ := isOT_psi hy
        rcases hq with rfl | rfl | ⟨s, rfl, hsv, hs⟩
        · exact absurd ⟨a, rfl⟩ yO
        · exact same_from_IH I b a (Or.inr (Or.inl rfl)) isOT_I hb ha IH
        · exact Hc ⟨I, b, dag s, a, rfl, rfl, by simp, by simp, by simp⟩
      | dag s =>
        exact Tri_symm (stable_from_IH s (psi I b) hy hx (by simp [stOrZero, inSt])
          (fun u v hu hv h => IH u v hu hv (by omega)))
      | _ => simp_all [isAtom]
    · cases y with
      | psi q a =>
        obtain ⟨ha, hq⟩ := isOT_psi hy
        rcases hq with rfl | rfl | ⟨s, rfl, hsv, hs⟩
        · exact absurd ⟨a, rfl⟩ yO
        · exact Hc ⟨dag t, b, I, a, rfl, rfl, by simp, by simp, by simp⟩
        · by_cases hts : t = s
          · subst hts
            exact same_from_IH (dag t) b a (Or.inr (Or.inr ⟨t, rfl, ht⟩)) htv hb ha IH
          · exact Hc ⟨dag t, b, dag s, a, rfl, rfl, by simp [hts], by simp, by simp⟩
      | dag s => exact case4_from_IH t b s hx hy IH
      | _ => simp_all [isAtom]
  | dag t =>
    cases y with
    | psi q a =>
      obtain ⟨ha, hq⟩ := isOT_psi hy
      rcases hq with rfl | rfl | ⟨s, rfl, hsv, hs⟩
      · exact absurd ⟨a, rfl⟩ yO
      · exact stable_from_IH t (psi I a) hx hy (by simp [stOrZero, inSt]) IH
      · exact Tri_symm (case4_from_IH s a t hy hx (fun u v hu hv h => IH u v hu hv (by omega)))
    | dag s => exact stable_from_IH t (dag s) hx hy (stOrZero_dag_of_isOT hy) IH
    | _ => simp_all [isAtom]
  | _ => simp_all [isAtom]

#print axioms tri_atoms

/-- One induction step: every shape pair. -/
theorem tri_step (x y : T) (hx : isOT x = true) (hy : isOT y = true)
    (IH : ∀ u v, isOT u = true → isOT v = true → (sizeOf u + sizeOf v < sizeOf x + sizeOf y ∧ (sizeOf u ≤ sizeOf x ∨ sizeOf u ≤ sizeOf y) ∧
        (sizeOf v ≤ sizeOf x ∨ sizeOf v ≤ sizeOf y)) → Tri u v)
    (Hc : IsCross x y → Tri x y) : Tri x y := by
  match x, y with
  | zero, y => exact tri_zero y
  | x, zero => exact Tri_symm (tri_zero x)
  | add x1 x2, add y1 y2 =>
    have ax := isOT_add hx; have ay := isOT_add hy
    exact tri_add_add x1 x2 y1 y2 ax.2.2 ay.2.2
      (IH x1 y1 ax.1 ay.1 (by simp; omega)) (IH x2 y2 ax.2.1 ay.2.1 (by simp; omega))
  | add x1 x2, phi b g =>
    have ax := isOT_add hx
    exact tri_add_ap x1 x2 _ ax.2.2 rfl (IH x1 _ ax.1 hy (by simp; omega))
  | add x1 x2, Om => have ax := isOT_add hx; exact tri_add_ap x1 x2 _ ax.2.2 rfl (IH x1 _ ax.1 hy (by simp; omega))
  | add x1 x2, I => have ax := isOT_add hx; exact tri_add_ap x1 x2 _ ax.2.2 rfl (IH x1 _ ax.1 hy (by simp; omega))
  | add x1 x2, psi p a => have ax := isOT_add hx; exact tri_add_ap x1 x2 _ ax.2.2 rfl (IH x1 _ ax.1 hy (by simp; omega))
  | add x1 x2, dag t => have ax := isOT_add hx; exact tri_add_ap x1 x2 _ ax.2.2 rfl (IH x1 _ ax.1 hy (by simp; omega))
  | phi _ _, add y1 y2 | Om, add y1 y2 | I, add y1 y2 | psi _ _, add y1 y2 | dag _, add y1 y2 =>
    have ay := isOT_add hy
    exact Tri_symm (tri_add_ap y1 y2 _ ay.2.2 rfl (IH y1 _ ay.1 hx (by simp; omega)))
  | phi b g, phi b2 g2 =>
    have ax := isOT_phi hx; have ay := isOT_phi hy
    exact tri_phi_phi b g b2 g2 (IH b b2 ax.1 ay.1 (by simp; omega)) (IH g g2 ax.2 ay.2 (by simp; omega))
      (IH g _ ax.2 hy (by simp; omega)) (IH g2 _ ay.2 hx (by simp; omega))
  | phi b g, Om | phi b g, I | phi b g, psi _ _ | phi b g, dag _ =>
    have ax := isOT_phi hx
    exact tri_phi_atom b g _ rfl (IH b _ ax.1 hy (by simp; omega)) (IH g _ ax.2 hy (by simp; omega))
  | Om, phi b g | I, phi b g | psi _ _, phi b g | dag _, phi b g =>
    have ay := isOT_phi hy
    exact Tri_symm (tri_phi_atom b g _ rfl (IH b _ ay.1 hx (by simp; omega)) (IH g _ ay.2 hx (by simp; omega)))
  | Om, Om | Om, I | Om, psi _ _ | Om, dag _
  | I, Om | I, I | I, psi _ _ | I, dag _
  | psi _ _, Om | psi _ _, I | psi _ _, psi _ _ | psi _ _, dag _
  | dag _, Om | dag _, I | dag _, psi _ _ | dag _, dag _ =>
    exact tri_atoms _ _ hx hy rfl rfl IH Hc

/-- **Lemma 3.37, trichotomy, for F₀**, assuming only the open cross case:
    ψ-terms with different subscripts (neither Ω), with the induction
    hypothesis available.  For all valid x, y: x < y, x = y or y < x, and not
    both x < y and y < x. -/
theorem tri_F0
    (Hcross : ∀ x y, isOT x = true → isOT y = true → IsCross x y →
      (∀ u v, isOT u = true → isOT v = true → (sizeOf u + sizeOf v < sizeOf x + sizeOf y ∧ (sizeOf u ≤ sizeOf x ∨ sizeOf u ≤ sizeOf y) ∧
        (sizeOf v ≤ sizeOf x ∨ sizeOf v ≤ sizeOf y)) → Tri u v) →
      Tri x y) :
    ∀ x y, isOT x = true → isOT y = true → Tri x y := by
  have main : ∀ n x y, sizeOf x + sizeOf y ≤ n → isOT x = true → isOT y = true → Tri x y := by
    intro n
    induction n with
    | zero => intro x y h; have := sizeOf_pos x; omega
    | succ n ih =>
      intro x y hn hx hy
      have IH : ∀ u v, isOT u = true → isOT v = true →
          (sizeOf u + sizeOf v < sizeOf x + sizeOf y ∧ (sizeOf u ≤ sizeOf x ∨ sizeOf u ≤ sizeOf y) ∧
        (sizeOf v ≤ sizeOf x ∨ sizeOf v ≤ sizeOf y)) → Tri u v :=
        fun u v hu hv hs => ih u v (by omega) hu hv
      exact tri_step x y hx hy IH (fun hc => Hcross x y hx hy hc IH)
  exact fun x y hx hy => main _ x y (Nat.le_refl _) hx hy

#print axioms tri_F0

end Z2Consistency.Core
