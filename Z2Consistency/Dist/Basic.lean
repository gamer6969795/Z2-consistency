/-
  Dist/Basic.lean
  ===============
  Distinguished sets, §7.1 and Lemma 7.16 of the paper, over an abstract order.

  `DF` lists what is used about OT(𝕀_N): the maps α ↦ α^{†i}, α^{-i} (`d i`, `m i`), the hulls
  C^α(X), and Prop. 7.2.  Prop. 7.2.2 is false as printed when α ∈ C^α(P) \ P (Finding 9); `cut2` has
  the missing hypothesis, and Lemma 7.16 then needs `H77'`.
  Lemma 7.16 needs one more hypothesis, `H78` (Finding 10): see `needs_h78`.
  α^{-0} is not used: cells at level 0 are given by α^{†0} alone.
  Nothing here is instantiated with OT(𝕀_N) yet.
-/
import Mathlib

namespace Z2Consistency.Dist
set_option linter.all false
variable {O : Type*} [LinearOrder O]

/-- X ∩ c = Y ∩ c. -/
def Agr (c : O) (X Y : Set O) : Prop := ∀ x < c, x ∈ X ↔ x ∈ Y
theorem Agr.symm {c : O} {X Y : Set O} (h : Agr c X Y) : Agr c Y X := fun x hx => (h x hx).symm
theorem Agr.trans {c : O} {X Y Z : Set O} (h : Agr c X Y) (h' : Agr c Y Z) : Agr c X Z :=
  fun x hx => (h x hx).trans (h' x hx)
theorem Agr.mono {c c' : O} {X Y : Set O} (h : Agr c X Y) (l : c' ≤ c) : Agr c' X Y := fun x hx => h x (hx.trans_le l)
theorem Agr.rfl {c : O} {X : Set O} : Agr c X X := fun _ _ => Iff.rfl
theorem Agr.inter (c : O) (X : Set O) : Agr c (X ∩ Set.Iio c) X := fun x hx => ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩

/-- W(X), the well-founded part of X. -/
def W (X : Set O) : Set O := {a | a ∈ X ∧ Acc (fun x y => x < y ∧ x ∈ X) a}
/-- Wo[X]. -/
def Wo (X : Set O) : Prop := X ⊆ W X

theorem W_intro {X : Set O} {a : O} (h : a ∈ X) (H : ∀ x ∈ X, x < a → x ∈ W X) : a ∈ W X :=
  ⟨h, Acc.intro _ (fun x hx => (H x hx.2 hx.1).2)⟩
theorem W_down {X : Set O} {a b : O} (h : a ∈ W X) (hb : b ∈ X) (l : b < a) : b ∈ W X :=
  ⟨hb, h.2.inv ⟨l, hb⟩⟩
theorem W_agr {X Y : Set O} {c : O} (h : Agr c X Y) : Agr c (W X) (W Y) := by
  have : ∀ {X Y : Set O}, Agr c X Y → ∀ x < c, x ∈ W X → x ∈ W Y := by
    intro X Y h x hx ⟨h1, h2⟩
    induction h2 with
    | intro x _ ih => exact W_intro ((h x hx).1 h1) (fun y hy l => ih y ⟨l, (h y (l.trans hx)).2 hy⟩ (l.trans hx) ((h y (l.trans hx)).2 hy))
  exact fun x hx => ⟨this h x hx, this h.symm x hx⟩
/-- X is well-ordered if each a ∈ X lies in a well-ordered P that contains X ∩ a. -/
theorem Wo_of {X : Set O} (h : ∀ a ∈ X, ∃ P, Wo P ∧ a ∈ P ∧ ∀ x ∈ X, x < a → x ∈ P) : Wo X := by
  intro a ha
  obtain ⟨P, h1, h2, h3⟩ := h a ha
  have : ∀ b, b ∈ W P → b ≤ a → b ∈ X → b ∈ W X := by
    intro b ⟨_, hb⟩
    induction hb with
    | intro b _ ih =>
      intro hba hX
      exact W_intro hX (fun y hy l => ih y ⟨l, h3 y hy (l.trans_le hba)⟩ (h3 y hy (l.trans_le hba)) (l.le.trans hba) hy)
  exact this a (h1 h2) le_rfl ha
theorem Wo_W (X : Set O) : Wo (W X) := by
  intro a ⟨h1, h2⟩
  induction h2 with
  | intro a h ih => exact W_intro ⟨h1, Acc.intro _ h⟩ (fun y hy l => ih y ⟨l, hy.1⟩ hy.1)
theorem Wo.sub {X Y : Set O} (h : Wo Y) (s : X ⊆ Y) : Wo X := Wo_of (fun a ha => ⟨Y, h, s ha, fun x hx _ => s hx⟩)
/-- Induction along P ∪ Q. -/
theorem Wo.ind2 {P Q : Set O} (hP : Wo P) (hQ : Wo Q) {R : O → Prop} (H : ∀ a, (∀ x < a, x ∈ P ∨ x ∈ Q → R x) → R a) :
    ∀ a, a ∈ P ∨ a ∈ Q → R a := by
  have key : ∀ {P Q : Set O}, Wo P → Wo Q → ∀ a, a ∈ Q → (∀ x < a, x ∈ P → Acc (fun x y => x < y ∧ (x ∈ P ∨ x ∈ Q)) x) →
      Acc (fun x y => x < y ∧ (x ∈ P ∨ x ∈ Q)) a := by
    intro P Q _ hQ a ha
    obtain ⟨-, h⟩ := hQ ha
    induction h with
    | intro a _ ih =>
      intro h
      refine Acc.intro _ (fun y ⟨l, hy⟩ => hy.elim (h y l) (fun hy => ih y ⟨l, hy⟩ hy (fun x hx => h x (hx.trans l))))
  have aP : ∀ a, a ∈ P → Acc (fun x y => x < y ∧ (x ∈ P ∨ x ∈ Q)) a := by
    intro a ha
    obtain ⟨-, h⟩ := hP ha
    induction h with
    | intro a _ ih =>
      refine Acc.intro _ (fun y ⟨l, hy⟩ => hy.elim (fun hy => ih y ⟨l, hy⟩ hy) (fun hy => ?_))
      exact key hP hQ y hy (fun x hx hxP => ih x ⟨hx.trans l, hxP⟩ hxP)
  intro a ha
  have : Acc (fun x y => x < y ∧ (x ∈ P ∨ x ∈ Q)) a := ha.elim (aP a) (fun h => key hP hQ a h (fun x _ hx => aP x hx))
  clear ha
  induction this with
  | intro a _ ih => exact H a (fun x l hx => ih x ⟨l, hx⟩)

/-- What §7.1 uses about OT(𝕀_N). -/
structure DF (O : Type*) [LinearOrder O] [OrderBot O] where
  N : ℕ
  I : O
  /-- C^α(X), Def. 7.1. -/
  C : O → Set O → Set O
  /-- α^{†i} -/
  d : ℕ → O → O
  /-- α^{-i}, for i ≥ 1 -/
  m : ℕ → O → O
  /-- The regular terms not in Ψ ∪ {Ω, 𝕀}: 𝕀[ρ], T^{†i}, T^{†i}[ρ/S]. -/
  Rg : O → Prop
  N1 : 1 ≤ N
  m_le : ∀ i a, m (i + 1) a ≤ a
  lt_d : ∀ i {a}, a < I → a < d i a
  d_le : ∀ i {a}, a < I → d i a ≤ I
  m_anti : ∀ i a, m (i + 2) a ≤ m (i + 1) a
  d_mono : ∀ i a, d i a ≤ d (i + 1) a
  cell0 : ∀ {a b}, a < I → a ≤ b → b < d 0 a → d 0 b = d 0 a
  cell : ∀ i {a b}, a < I → m (i + 1) a ≤ b → b < d (i + 1) a → m (i + 1) b = m (i + 1) a ∧ d (i + 1) b = d (i + 1) a
  loc : ∀ {a X Y}, Agr a X Y → C a X = C a Y
  sub : ∀ {a X x}, x ∈ X → x < a → x ∈ C a X
  /-- Prop. 7.2.1 -/
  cut1 : ∀ {P : Set O} {a b}, (∀ x ∈ P, x < I) → (∀ x ∈ P, a ≤ x → x ∈ C x P) → a ≤ b → C b P ⊆ C a P
  /-- Prop. 7.2.2 with the missing hypothesis on a. -/
  cut2 : ∀ {P : Set O} {a b}, a < I → (Rg a → a ∈ C a P → a ∈ P) → a ≤ b → b < d 0 a → C a P ⊆ C b P

namespace DF
variable [OrderBot O] (F : DF O)

/-- W_i^γ(X), (72), (74). -/
def Wi : ℕ → O → Set O → Set O
  | 0, a, X => W (F.C a X)
  | i + 1, g, X => {x | ∃ P : Set O, x ∈ P ∧ (∀ y ∈ P, y < F.I) ∧ Wo P ∧ Agr (F.m (i + 1) g) P X ∧
      ∀ a < F.I, F.m (i + 1) g ≤ a → (∃ p ∈ P, a ≤ p) → Agr (F.d i a) (Wi i a P) P}

/-- D_i^γ[P; X], (73), with c for γ^{-(i+1)}.  For i = N the paper sets c = 0. -/
def D (i : ℕ) (c : O) (P X : Set O) : Prop :=
  (∀ y ∈ P, y < F.I) ∧ Wo P ∧ Agr c P X ∧ ∀ a < F.I, c ≤ a → (∃ p ∈ P, a ≤ p) → Agr (F.d i a) (F.Wi i a P) P
/-- D_N[X], (75). -/
def DN (X : Set O) : Prop := F.D F.N ⊥ X X
/-- The union of the i-distinguished sets. -/
def U (i : ℕ) (c : O) (X : Set O) : Set O := {x | ∃ P, x ∈ P ∧ F.D i c P X}
/-- 𝒲_{N+1}, (76). -/
def WN1 : Set O := {x | ∃ X, x ∈ X ∧ F.DN X}
theorem Wi_succ (i : ℕ) (g : O) (X : Set O) : F.Wi (i + 1) g X = F.U i (F.m (i + 1) g) X := by
  ext x; simp only [Wi, U, D, Set.mem_setOf_eq]
theorem Agr_bot (X Y : Set O) : Agr ⊥ X Y := fun x h => absurd h not_lt_bot
theorem D_bot {i : ℕ} {P X Y : Set O} (h : F.D i ⊥ P X) : F.D i ⊥ P Y := ⟨h.1, h.2.1, Agr_bot _ _, h.2.2.2⟩
theorem WN1_eq (X : Set O) : F.WN1 = F.U F.N ⊥ X := by
  ext x; exact ⟨fun ⟨P, a, b⟩ => ⟨P, a, F.D_bot b⟩, fun ⟨P, a, b⟩ => ⟨P, a, F.D_bot b⟩⟩

variable {F}
theorem d_le_m {i : ℕ} {a b : O} (hb : b < F.I) (ha : a < F.I) (h : b < F.m (i + 1) a) : F.d (i + 1) b ≤ F.m (i + 1) a := by
  by_contra hc; push Not at hc
  have h1 := F.cell i hb ((F.m_le i b).trans h.le) hc
  have h2 := F.cell i ha le_rfl ((F.m_le i a).trans_lt (F.lt_d (i + 1) ha))
  have : F.m (i + 1) a = F.m (i + 1) b := h2.1.symm.trans h1.1
  exact absurd (this ▸ F.m_le i b) h.not_ge
theorem d0_le {a b : O} (hb : b < F.I) (l : b ≤ a) (h : F.d 0 b ≠ F.d 0 a) : F.d 0 b ≤ a := by
  by_contra hc; push Not at hc
  exact h (F.cell0 hb l hc).symm
theorem d0_mono {a b : O} (ha : a < F.I) (l : b ≤ a) : F.d 0 b ≤ F.d 0 a := by
  by_cases h : F.d 0 b = F.d 0 a
  · exact h.le
  · exact (d0_le (l.trans_lt ha) l h).trans (F.lt_d 0 ha).le

/-- Prop. 7.6; for i > 0 only X ∩ α^{-i} matters. -/
theorem Wi_agr' {i : ℕ} {a b : O} {P Q : Set O} (e : F.m (i + 1) a = F.m (i + 1) b) (h : Agr (F.m (i + 1) a) P Q) :
    F.Wi (i + 1) a P = F.Wi (i + 1) b Q := by
  rw [Wi_succ, Wi_succ, ← e]
  ext x
  exact ⟨fun ⟨R, h1, h2, h3, h4, h5⟩ => ⟨R, h1, h2, h3, h4.trans h, h5⟩,
    fun ⟨R, h1, h2, h3, h4, h5⟩ => ⟨R, h1, h2, h3, h4.trans h.symm, h5⟩⟩
theorem Wi_agr {i : ℕ} {a : O} {P Q : Set O} (h : Agr a P Q) : F.Wi i a P = F.Wi i a Q := by
  cases i with
  | zero => simp only [Wi, F.loc h]
  | succ i => exact Wi_agr' rfl (h.mono (F.m_le _ _))

/-- c is closed under α ↦ α^{†i}. -/
def Cl (F : DF O) (i : ℕ) (c : O) : Prop := ∀ a < F.I, a < c → F.d i a ≤ c
theorem Cl_bot (i : ℕ) : F.Cl i ⊥ := fun _ _ h => absurd h not_lt_bot
theorem Cl_m (i : ℕ) {g : O} (h : g < F.I) : F.Cl i (F.m (i + 1) g) :=
  fun _ ha h' => (F.d_mono i _).trans (d_le_m ha h h')

/-- **Lemma 7.7.** -/
theorem lemma77 {i : ℕ} {c a : O} {P Q X : Set O} (hc : F.Cl i c) (hP : F.D i c P X) (hQ : F.D i c Q X) (ha : a < F.I)
    (h1 : ∃ p ∈ P, a ≤ p) (h2 : ∃ p ∈ Q, a ≤ p) : Agr (F.d i a) P Q := by
  have ac : Agr c P Q := hP.2.2.1.trans hQ.2.2.1.symm
  rcases lt_or_ge a c with l | l
  · exact ac.mono (hc a ha l)
  have key : ∀ b, b ∈ P ∨ b ∈ Q → b < F.d i a → (b ∈ P ↔ b ∈ Q) := by
    refine Wo.ind2 hP.2.1 hQ.2.1 (fun b ih hb => ?_)
    have ab : Agr b P Q := by
      intro x hx
      by_cases u : x ∈ P ∨ x ∈ Q
      · exact ih x hx u (hx.trans hb)
      · simp only [not_or] at u; simp [u.1, u.2]
    rcases lt_or_ge b c with lb | lb
    · exact ac b lb
    rcases le_or_gt a b with lab | lab
    · have e : F.Wi i a P = F.Wi i a Q := Wi_agr (ab.mono lab)
      rw [← hP.2.2.2 a ha l h1 b hb, ← hQ.2.2.2 a ha l h2 b hb, e]
    · have hbI := lab.trans ha
      have e : F.Wi i b P = F.Wi i b Q := Wi_agr ab
      have lt := F.lt_d i hbI
      rw [← hP.2.2.2 b hbI lb (h1.imp fun _ h => ⟨h.1, lab.le.trans h.2⟩) b lt,
        ← hQ.2.2.2 b hbI lb (h2.imp fun _ h => ⟨h.1, lab.le.trans h.2⟩) b lt, e]
  intro x hx
  by_cases u : x ∈ P ∨ x ∈ Q
  · exact key x u hx
  · simp only [not_or] at u; simp [u.1, u.2]

theorem U_agr {i : ℕ} {c a : O} {P X : Set O} (hc : F.Cl i c) (hP : F.D i c P X) (ha : a < F.I)
    (h1 : ∃ p ∈ P, a ≤ p) : Agr (F.d i a) P (F.U i c X) := by
  intro x hx
  refine ⟨fun h => ⟨P, h, hP⟩, fun ⟨Q, h, hQ⟩ => ?_⟩
  rcases le_total x a with l | l
  · have hxI := l.trans_lt ha
    exact (lemma77 hc hP hQ hxI (h1.imp fun _ h => ⟨h.1, l.trans h.2⟩) ⟨x, h, le_rfl⟩ x (F.lt_d i hxI)).2 h
  · exact (lemma77 hc hP hQ ha h1 ⟨x, h, l⟩ x hx).2 h
theorem U_Wo {i : ℕ} {c : O} {X : Set O} (hc : F.Cl i c) : Wo (F.U i c X) := by
  refine Wo_of (fun a ⟨P, h, hP⟩ => ⟨P, hP.2.1, h, fun x hx l => ?_⟩)
  have haI := hP.1 a h
  exact (U_agr hc hP haI ⟨a, h, le_rfl⟩ x (l.trans (F.lt_d i haI))).2 hx
/-- **Lemma 7.8.2**, and 7.9.2 for i = N, c = 0: the union of the i-distinguished sets is i-distinguished. -/
theorem U_D {i : ℕ} {c : O} {X : Set O} (hc : F.Cl i c) (hX : ∀ x ∈ X, x < F.I) (hw : Wo (X ∩ Set.Iio c)) :
    F.D i c (F.U i c X) X := by
  have h0 : F.D i c (X ∩ Set.Iio c) X :=
    ⟨fun x h => hX x h.1, hw, Agr.inter _ _, fun a _ l ⟨p, h, h'⟩ => absurd (l.trans h') (not_le_of_gt h.2)⟩
  refine ⟨fun x ⟨P, h, hP⟩ => hP.1 x h, U_Wo hc, fun x hx => ⟨fun ⟨P, h, hP⟩ => (hP.2.2.1 x hx).1 h, fun h => show x ∈ F.U i c X from ⟨X ∩ Set.Iio c, ⟨h, hx⟩, h0⟩⟩, ?_⟩
  rintro a ha l ⟨p, ⟨P, h, hP⟩, hp⟩
  have e := U_agr hc hP ha ⟨p, h, hp⟩
  rw [← Wi_agr (e.mono (F.lt_d i ha).le)]
  exact (hP.2.2.2 a ha l ⟨p, h, hp⟩).trans e
/-- Lemma 7.8.1. -/
theorem Wi_Wo {i : ℕ} {g : O} {X : Set O} (hg : g < F.I) : Wo (F.Wi i g X) := by
  cases i with
  | zero => exact Wo_W _
  | succ i => rw [Wi_succ]; exact U_Wo (Cl_m i hg)
theorem Wi_D {i : ℕ} {g : O} {X : Set O} (hg : g < F.I) (hX : ∀ x ∈ X, x < F.I) (hw : Wo X) :
    F.D i (F.m (i + 1) g) (F.Wi (i + 1) g X) X := by
  rw [Wi_succ]; exact U_D (Cl_m i hg) hX (hw.sub Set.inter_subset_left)
/-- Lemma 7.9.1. -/
theorem lemma791 {X Y : Set O} {g : O} (hX : F.DN X) (hY : F.DN Y) (hg : g < F.I) (h1 : ∃ p ∈ X, g ≤ p)
    (h2 : ∃ p ∈ Y, g ≤ p) : Agr (F.d F.N g) X Y := lemma77 (Cl_bot _) hX (F.D_bot hY) hg h1 h2
/-- **Lemma 7.9.2**: 𝒲_{N+1} is N-distinguished, and it contains every N-distinguished set. -/
theorem WN1_DN : F.DN F.WN1 := by
  have := U_D (F := F) (i := F.N) (X := ∅) (Cl_bot _) (by simp) (fun x h => absurd h.1 (by simp))
  rw [← F.WN1_eq] at this; exact F.D_bot this
theorem sub_WN1 {X : Set O} (h : F.DN X) : X ⊆ F.WN1 := fun x hx => ⟨X, hx, h⟩
/-- Lemma 7.9.3. -/
theorem iUnion_DN {J : Type*} {Y : J → Set O} (h : ∀ j, F.DN (Y j)) : F.DN (⋃ j, Y j) := by
  have ag : ∀ j, ∀ a < F.I, (∃ p ∈ Y j, a ≤ p) → Agr (F.d F.N a) (Y j) (⋃ j, Y j) := by
    intro j a ha hp x hx
    refine ⟨fun h => Set.mem_iUnion.2 ⟨j, h⟩, fun hh => ?_⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hh
    exact (U_agr (Cl_bot _) (F.D_bot (h j)) ha hp x hx).2 ⟨Y k, hk, h k⟩
  refine ⟨fun x hx => ?_, (WN1_DN (F := F)).2.1.sub (fun x hx => ?_), Agr.rfl, ?_⟩
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx; exact (h k).1 x hk
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx; exact ⟨Y k, hk, h k⟩
  · rintro a ha - ⟨p, hp, l⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hp
    have e := ag k a ha ⟨p, hk, l⟩
    rw [← Wi_agr (e.mono (F.lt_d _ ha).le)]
    exact ((h k).2.2.2 a ha bot_le ⟨p, hk, l⟩).trans e

/-- One step down, in Lemma 7.10; γ need not be in X. -/
theorem step_down {X : Set O} {i : ℕ} {g p : O} (hX : F.DN X) (hp : p ∈ X) (l : g ≤ p) (l' : p < F.d (i + 1) g)
    (h : Agr (F.d (i + 1) g) (F.Wi (i + 1) g X) X) : Agr (F.d i g) (F.Wi i g X) X := by
  have hg := l.trans_lt (hX.1 p hp)
  have := (Wi_D (i := i) hg hX.1 hX.2.1).2.2.2 g hg (F.m_le _ _) ⟨p, (h p l').2 hp, l⟩
  have lt := (F.lt_d i hg).le.trans (F.d_mono i g)
  rw [Wi_agr (h.mono lt)] at this
  exact this.trans (h.mono (F.d_mono i g))
/-- **Lemma 7.10.** -/
theorem lemma710 {X : Set O} {g : O} (hX : F.DN X) (hg : g ∈ X) {i : ℕ} (hi : i ≤ F.N) : Agr (F.d i g) (F.Wi i g X) X := by
  have hI := hX.1 g hg
  induction hi using Nat.decreasingInduction with
  | self => exact hX.2.2.2 g hI bot_le ⟨g, hg, le_rfl⟩
  | of_succ i _ ih => exact step_down hX hg le_rfl (F.lt_d _ hI) ih
/-- W_i^β(X) ∩ β^{†i} = X ∩ β^{†i}, if X has a point p ≥ β below β^{†(i+1)}. -/
theorem lemma710a {X : Set O} {b p : O} (hX : F.DN X) (hp : p ∈ X) {i : ℕ} (hi : i ≤ F.N)
    (lp : b ≤ p) (l' : i < F.N → p < F.d (i + 1) b) : Agr (F.d i b) (F.Wi i b X) X := by
  have hb := lp.trans_lt (hX.1 p hp)
  rcases hi.eq_or_lt with e | lt
  · subst e; exact hX.2.2.2 b hb bot_le ⟨p, hp, lp⟩
  · have lt' := l' lt
    have c := F.cell i hb ((F.m_le _ _).trans lp) lt'
    have g := lemma710 hX hp (i := i + 1) lt
    rw [Wi_agr' (b := b) c.1 Agr.rfl, c.2] at g
    exact step_down hX hp lp lt' g
/-- The same for p ≥ β^{-i}, i ≥ 1. -/
theorem lemma710' {X : Set O} {b p : O} (hX : F.DN X) (hb : b < F.I) (hp : p ∈ X) {i : ℕ} (hi : i + 1 ≤ F.N)
    (l : F.m (i + 1) b ≤ p) (l' : i + 1 < F.N → p < F.d (i + 2) b) : Agr (F.d (i + 1) b) (F.Wi (i + 1) b X) X := by
  rcases lt_or_ge p b with lp | lp
  · have c := F.cell i hb l (lp.trans (F.lt_d _ hb))
    have g := lemma710 hX hp hi
    rw [← c.2, ← Wi_agr' (b := b) c.1 Agr.rfl]; exact g
  · exact lemma710a hX hp hi lp l'

/-- 𝒢^X, Def. 7.14. -/
def G (F : DF O) (X : Set O) : Set O := {a | a < F.I ∧ a ∈ F.C a X ∧ ∀ x ∈ F.C a X, x < a → x ∈ X}
theorem mem_C {X : Set O} {g : O} (hX : F.DN X) (hg : g ∈ X) : g ∈ W (F.C g X) :=
  (lemma710 hX hg (Nat.zero_le _) g (F.lt_d 0 (hX.1 g hg))).2 hg
/-- Prop. 7.11. -/
theorem prop711 {X : Set O} {a g : O} (hX : F.DN X) (hg : g ∈ X) (l : a ≤ g) (h : a ∈ F.C g X) : a ∈ X := by
  rcases l.eq_or_lt with rfl | l
  · exact hg
  · exact (lemma710 hX hg (Nat.zero_le _) a (l.trans (F.lt_d 0 (hX.1 g hg)))).1 (W_down (mem_C hX hg) h l)
/-- Prop. 7.15. -/
theorem prop715 {X : Set O} (hX : F.DN X) : X ⊆ F.G X :=
  fun a ha => ⟨hX.1 a ha, (mem_C hX ha).1, fun _ h l => prop711 hX ha l.le h⟩

/-- (77). -/
def H77 (F : DF O) (Y : Set O) (a : O) : Prop :=
  ∀ b < F.I, F.m 1 a ≤ b → (∀ y ∈ Y, y < F.d 1 a → y < b) → F.d 0 b < F.d 0 a → ∀ x ∈ W (F.C b Y), x < F.d 0 b → x ∈ Y
/-- Regular terms b < a in the cell of a, reached from Y, are in Y (needed in Claim 7.18, Case 1, i = 0). -/
def H77' (F : DF O) (Y : Set O) (a : O) : Prop :=
  ∀ b < a, F.Rg b → F.d 0 b = F.d 0 a → b ∈ F.C b Y → b ∈ Y
/-- The instances of (78) used in the proof of Lemma 7.16 hold under this condition. -/
def H78 (F : DF O) (Y : Set O) (a : O) : Prop :=
  ∀ i, 1 ≤ i → i ≤ F.N → ∀ b, (i < F.N → F.m (i + 1) a ≤ b) → b < F.m i a →
    ∃ y ∈ Y, F.m i b ≤ y ∧ (i < F.N → y < F.d (i + 1) b)

section
variable {Y : Set O} {a : O} (hY : F.DN Y) (ha : a ∈ F.G Y)
include hY ha

/-- (79). -/
theorem e79 : Agr a (F.Wi 0 a Y) Y ∧ Agr a (F.C a Y) Y ∧ a ∈ F.Wi 0 a Y := by
  obtain ⟨h0, h1, h2⟩ := ha
  have h3 : Agr a (F.C a Y) Y := fun x hx => ⟨fun h => h2 x h hx, fun h => F.sub h hx⟩
  have h4 : Agr a (F.Wi 0 a Y) Y := (W_agr h3).trans (fun x _ => ⟨fun h => h.1, fun h => hY.2.1 h⟩)
  exact ⟨h4, h3, W_intro h1 (fun x hx l => (h4 x l).2 (h2 x hx l))⟩
/-- P_i. -/
def Pi (F : DF O) (Y : Set O) (a : O) (i : ℕ) : Set O := F.Wi i a Y ∩ Set.Iio (F.d i a)
omit hY in
theorem Pi_lt (i : ℕ) : ∀ x ∈ Pi F Y a i, x < F.I := fun x h => h.2.trans_le (F.d_le i ha.1)
omit hY in
theorem Pi_Wo (i : ℕ) : Wo (Pi F Y a i) := (Wi_Wo ha.1).sub Set.inter_subset_left
/-- (80). -/
theorem e80 (i : ℕ) : Agr (F.m (i + 1) a) (Pi F Y a (i + 1)) Y := by
  have l := F.m_le i a
  exact ((Agr.inter _ _).mono (l.trans (F.lt_d _ ha.1).le)).trans (Wi_D ha.1 hY.1 hY.2.1).2.2.1
theorem P0_a : Agr a (Pi F Y a 0) Y := ((Agr.inter _ _).mono (F.lt_d 0 ha.1).le).trans (e79 hY ha).1
theorem a_P0 : a ∈ Pi F Y a 0 := ⟨(e79 hY ha).2.2, F.lt_d 0 ha.1⟩

/-- C^β(P₀) = C^α(Y) for β in the same cell (Claim 7.17 and Case 1, i = 0). -/
theorem C_P0 (h77' : F.H77' Y a) {b : O} (hb : b < F.I) (l : F.d 0 b = F.d 0 a) : F.C b (Pi F Y a 0) = F.C a Y := by
  have hI := ha.1
  have e := F.loc (P0_a hY ha)
  have p0 := a_P0 hY ha
  have l' : b < F.d 0 a := l ▸ F.lt_d 0 hb
  have c17 : ∀ x ∈ Pi F Y a 0, x ∈ F.C x (Pi F Y a 0) := by
    intro x hx
    have hx1 : x ∈ F.C a Y := hx.1.1
    rcases lt_trichotomy x a with h | rfl | h
    · rw [F.loc ((P0_a hY ha).mono h.le)]
      exact (mem_C hY ((P0_a hY ha x h).1 hx)).1
    · rw [e]; exact hx1
    · exact F.cut2 hI (fun _ _ => p0) h.le hx.2 (e.symm ▸ hx1)
  rw [← e]
  rcases le_total a b with h | h
  · exact Set.Subset.antisymm (F.cut1 (Pi_lt ha 0) (fun x hx hh => c17 x hx) h) (F.cut2 hI (fun _ _ => p0) h l')
  · refine Set.Subset.antisymm (F.cut2 hb (fun r hc => ?_) h (by rw [l]; exact F.lt_d 0 hI))
      (F.cut1 (Pi_lt ha 0) (fun x hx hh => c17 x hx) h)
    rcases h.eq_or_lt with rfl | h
    · exact p0
    · rw [F.loc ((P0_a hY ha).mono h.le)] at hc
      exact (P0_a hY ha _ h).2 (h77' b h r l hc)

/-- Claim 7.18. -/
theorem claim718 (h77 : F.H77 Y a) (h77' : F.H77' Y a) (h78 : F.H78 Y a) {i : ℕ} (hi : i < F.N) :
    F.D i (F.m (i + 1) a) (Pi F Y a i) Y := by
  have hI := ha.1
  cases i with
  | zero =>
    refine ⟨Pi_lt ha 0, Pi_Wo ha 0, (P0_a hY ha).mono (F.m_le 0 a), ?_⟩
    rintro b hb l ⟨p, hp, hbp⟩
    have bd : b < F.d 0 a := hbp.trans_lt hp.2
    by_cases h : F.d 0 b = F.d 0 a
    · -- Case 1
      rw [h]; simp only [Wi]; rw [C_P0 hY ha h77' hb h]; exact (Agr.inter _ _).symm
    · -- Case 2
      have ba : b < a := by
        by_contra hc; push Not at hc
        exact h (F.cell0 hI hc bd)
      have dl := d0_le hb ba.le h
      have e := P0_a hY ha
      rw [Wi_agr (e.mono ba.le)]
      refine Agr.trans ?_ (e.mono dl).symm
      have c1 := F.cell 0 hI l (ba.trans (F.lt_d 1 hI))
      by_cases hy : ∃ y ∈ Y, y < F.d 1 a ∧ b ≤ y
      · obtain ⟨y, h1, h2, h3⟩ := hy
        exact lemma710a hY h1 (Nat.zero_le _) h3 (fun _ => by rw [zero_add] at c1 ⊢; rw [c1.2]; exact h2)
      · push Not at hy
        refine fun x hx => ⟨fun h' => h77 b hb l hy (dl.trans_lt (F.lt_d 0 hI)) x h' hx, fun h' => ?_⟩
        have xb : x < b := hy x h' (hx.trans_le (dl.trans (F.lt_d 1 hI).le))
        have : Acc (fun z w => z < w ∧ z ∈ F.C b Y) x := by
          have ac := (hY.2.1 h').2
          clear hx
          induction ac with
          | intro x _ ih =>
            refine Acc.intro _ (fun z hz => ?_)
            have zy : z ∈ Y := prop711 hY h' hz.1.le (F.cut1 hY.1 (fun z hz _ => (mem_C hY hz).1) xb.le hz.2)
            exact ih z ⟨hz.1, zy⟩ zy (hz.1.trans xb)
        exact ⟨F.sub h' xb, this⟩
  | succ i =>
    refine ⟨Pi_lt ha _, Pi_Wo ha _, (e80 hY ha i).mono (F.m_anti i a), ?_⟩
    rintro b hb l ⟨p, hp, hbp⟩
    have bd : b < F.d (i + 1) a := hbp.trans_lt hp.2
    rcases le_or_gt (F.m (i + 1) a) b with h | h
    · have c := F.cell i hI h bd
      rw [c.2, show F.Wi (i + 1) b (Pi F Y a (i + 1)) = F.Wi (i + 1) a Y from
        Wi_agr' c.1 (by rw [c.1]; exact e80 hY ha _)]
      exact (Agr.inter _ _).symm
    · have dl := d_le_m hb hI h
      have e := e80 hY ha i
      rw [Wi_agr (e.mono h.le)]
      refine Agr.trans ?_ (e.mono dl).symm
      obtain ⟨y, h1, h2, h3⟩ := h78 (i + 1) (by omega) hi.le b (fun _ => l) h
      exact lemma710' hY hb h1 hi.le h2 h3

/-- **Lemma 7.16**, with the additional hypotheses `H77'` and `H78`. -/
theorem lemma716 (h77 : F.H77 Y a) (h77' : F.H77' Y a) (h78 : F.H78 Y a) : a ∈ Pi F Y a F.N ∧ F.DN (Pi F Y a F.N) := by
  have hI := ha.1
  have mem : ∀ i, i ≤ F.N → a ∈ Pi F Y a i := by
    intro i
    induction i with
    | zero => exact fun _ => a_P0 hY ha
    | succ i ih =>
      intro h
      refine ⟨?_, F.lt_d _ hI⟩
      rw [Wi_succ]; exact ⟨_, ih (by omega), claim718 hY ha h77 h77' h78 h⟩
  refine ⟨mem _ le_rfl, Pi_lt ha _, Pi_Wo ha _, Agr.rfl, ?_⟩
  rintro b hb - ⟨p, hp, hbp⟩
  have bd : b < F.d F.N a := hbp.trans_lt hp.2
  have e := fun n => e80 hY ha n
  have n1 := F.N1
  have h8 := h78 F.N n1 le_rfl b (fun h => absurd h (lt_irrefl _))
  obtain ⟨n, hn⟩ : ∃ n, F.N = n + 1 := ⟨F.N - 1, by omega⟩
  replace e := e n
  rw [hn] at h8 bd ⊢
  rcases le_or_gt (F.m (n + 1) a) b with h | h
  · have c := F.cell n hI h bd
    rw [c.2, show F.Wi (n + 1) b (Pi F Y a (n + 1)) = F.Wi (n + 1) a Y from Wi_agr' c.1 (by rw [c.1]; exact e)]
    exact (Agr.inter _ _).symm
  · have dl := d_le_m hb hI h
    rw [Wi_agr (e.mono h.le)]
    obtain ⟨y, h1, h2, h3⟩ := h8 h
    exact (lemma710' hY hb h1 hn.ge h2 (fun h => absurd h (by omega))).trans (e.mono dl).symm
theorem lemma716' (h77 : F.H77 Y a) (h77' : F.H77' Y a) (h78 : F.H78 Y a) : a ∈ F.WN1 :=
  sub_WN1 (lemma716 hY ha h77 h77' h78).2 (lemma716 hY ha h77 h77' h78).1

/-- **`H78` cannot be dropped (Finding 10).**  Suppose S = S^{-N} < α^{-N}, S also satisfies the hypotheses
    of Lemma 7.16, and Y lies below S.  Then P_N is not N-distinguished, or α ∉ P_N. -/
theorem needs_h78 {S : O} (hS : S ∈ F.G Y) (h77 : F.H77 Y S) (h77' : F.H77' Y S) (h78 : F.H78 Y S) (hSY : S ∉ Y)
    (l : S < F.m F.N a) : ¬ (a ∈ Pi F Y a F.N ∧ F.DN (Pi F Y a F.N)) := by
  rintro ⟨h1, h2⟩
  have hI := ha.1
  have sI := hS.1
  obtain ⟨n, hn⟩ : ∃ n, F.N = n + 1 := ⟨F.N - 1, by have := F.N1; omega⟩
  have e := e80 hY ha n
  have ml := F.m_le n a
  rw [← hn] at e ml
  have h3 := h2.2.2.2 S sI bot_le ⟨a, h1, l.le.trans ml⟩ S (F.lt_d _ sI)
  rw [Wi_agr (e.mono l.le)] at h3
  exact hSY ((e S l).1 (h3.1 (lemma716 hY hS h77 h77' h78).1.1))
end

#print axioms lemma716
#print axioms needs_h78
end DF
end Z2Consistency.Dist
