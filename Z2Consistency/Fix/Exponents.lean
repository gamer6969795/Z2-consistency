/-
  Fix/Exponents.lean
  ==================
  Part 2: a concrete instance, with actual ordinals.
  Base Λ = ω^λ, λ a limit (so every ε-number, in particular every strongly critical Λ).
  Exponents ξ < ε_{Λ+1} in base-Λ normal form Σ Λ^(ξ_i)·a_i with arbitrary digits
  0 < a_i < Λ (Def. 3.1/3.2); supports ⊂ ω, so θ̃_d is the d-th iterate of Λ^·.
  `ev` is the ordinal denoted; `A` is ω·a_Λ of Def. 6.1.1 with digits kept.
-/
import Z2Consistency.Fix.Order

namespace Z2Consistency.Fix
open Ordinal
set_option linter.all false

inductive E where
  | o : E
  | c : E → On → E → E

namespace E
def size : E → ℕ
  | o => 1
  | c x _ r => size x + size r + 1
theorem size_pos : ∀ e, 0 < size e
  | o => Nat.one_pos
  | c .. => Nat.succ_pos _

def Lt : E → E → Prop
  | _, o => False
  | o, c .. => True
  | c x n r, c y m s => Lt x y ∨ (x = y ∧ (n < m ∨ (n = m ∧ Lt r s)))

theorem tri : ∀ a b : E, Lt a b ∨ a = b ∨ Lt b a
  | o, o => Or.inr (Or.inl rfl)
  | o, c .. => Or.inl trivial
  | c .., o => Or.inr (Or.inr trivial)
  | c x n r, c y m s => by
    rcases tri x y with h | rfl | h
    · exact Or.inl (Or.inl h)
    · rcases lt_trichotomy n m with h | rfl | h
      · exact Or.inl (Or.inr ⟨rfl, Or.inl h⟩)
      · rcases tri r s with h | rfl | h
        · exact Or.inl (Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl h⟩))
    · exact Or.inr (Or.inr (Or.inl h))

/-- The leading exponent of r is below x. -/
def HeadLt : E → E → Prop
  | o, _ => True
  | c y _ _, x => Lt y x

variable (lam : On)
/-- Normal form in base Λ = ω^λ. -/
def NF : E → Prop
  | o => True
  | c x n r => NF x ∧ n ≠ 0 ∧ n < ω ^ lam ∧ NF r ∧ HeadLt r x

/-- Digit map: k = true: digit itself; k = false: ω·n at exponent 0 (as in ω·a_Λ). -/
noncomputable def dg (k : Bool) : E → On → On
  | o, n => if k then n else ω * n
  | c .., n => n

noncomputable def V (k : Bool) : E → On
  | o => 0
  | c x n r => (ω ^ lam) ^ V k x * dg k x n + V k r

variable {lam} (hl : Order.IsSuccLimit lam)
include hl

theorem omega_mul_lt {n : On} (h : n < ω ^ lam) : ω * n < ω ^ lam := by
  obtain ⟨j, hj, hn⟩ := (lt_opow_of_isSuccLimit omega0_pos.ne' hl).1 h
  calc ω * n < ω * ω ^ j := (mul_lt_mul_iff_right₀ omega0_pos).2 hn
    _ = ω ^ (1 + j) := by rw [opow_add, opow_one]
    _ ≤ ω ^ lam := by
      apply opow_le_opow_right omega0_pos
      by_cases hj' : j < ω
      · exact ((isPrincipal_add_omega0 one_lt_omega0 hj').le).trans (omega0_le_of_isSuccLimit hl)
      · rw [one_add_of_omega0_le (not_lt.1 hj')]; exact hj.le

theorem dg_lt {k x n} (h : n < ω ^ lam) : dg k x n < ω ^ lam := by
  cases x with
  | o => cases k <;> simp [dg, h, omega_mul_lt hl h]
  | c => exact h
omit hl in
theorem dg_mono {k x} {n m : On} (h : n < m) : dg k x n < dg k x m := by
  cases x with
  | o =>
    cases k
    · simpa [dg] using (mul_lt_mul_iff_right₀ omega0_pos).2 h
    · simpa [dg] using h
  | c => exact h
omit hl in
theorem dg_pos {k x} {n : On} (h : n ≠ 0) : 0 < dg k x n := by
  have := dg_mono (k := k) (x := x) (pos_iff_ne_zero.2 h)
  exact zero_le.trans_lt this

theorem one_lt_base : (1 : On) < ω ^ lam := by
  have h : (ω : On) ^ (0 : On) < ω ^ lam := (opow_lt_opow_iff_right one_lt_omega0).2 hl.bot_lt
  simpa using h
theorem base_pos (z : On) : 0 < (ω ^ lam) ^ z := opow_pos z (zero_lt_one.trans (one_lt_base hl))

theorem bound {k : Bool} {n : ℕ}
    (P : ∀ a b, size a + size b < n → NF lam a → NF lam b → Lt a b → V lam k a < V lam k b) :
    ∀ r x, size r + size x ≤ n → NF lam r → NF lam x → HeadLt r x →
      V lam k r < (ω ^ lam) ^ V lam k x := by
  intro r
  induction r with
  | o => intro x _ _ _ _; exact base_pos hl _
  | c y m s ihy ihs =>
    intro x hn hr hx hh
    obtain ⟨hy, hm0, hm, hs, hsy⟩ := hr
    simp only [size] at hn
    have h1 := P y x (by have := size_pos s; omega) hy hx hh
    have h2 := ihs y (by have := size_pos x; omega) hs hy hsy
    calc V lam k (c y m s) < (ω ^ lam) ^ V lam k y * dg k y m + (ω ^ lam) ^ V lam k y :=
          (add_lt_add_iff_left _).2 h2
      _ = (ω ^ lam) ^ V lam k y * (dg k y m + 1) := by rw [mul_add, mul_one]
      _ ≤ (ω ^ lam) ^ V lam k y * ω ^ lam := by
          exact mul_le_mul_right (Order.add_one_le_of_lt (dg_lt hl hm)) _
      _ = (ω ^ lam) ^ (V lam k y + 1) := by rw [opow_add, opow_one]
      _ ≤ _ := opow_le_opow_right (zero_lt_one.trans (one_lt_base hl)) (Order.add_one_le_of_lt h1)

theorem V_mono (k : Bool) : ∀ n a b, size a + size b < n → NF lam a → NF lam b → Lt a b →
    V lam k a < V lam k b := by
  intro n
  induction n with
  | zero => intro a b h; omega
  | succ n P =>
    intro a b hn ha hb hab
    cases b with
    | o => cases a <;> exact hab.elim
    | c y m s =>
      obtain ⟨hy, hm0, hm, hs, hsy⟩ := hb
      have hpos : 0 < (ω ^ lam) ^ V lam k y * dg k y m := mul_pos (base_pos hl _) (dg_pos hm0)
      cases a with
      | o => exact hpos.trans_le le_self_add
      | c x l r =>
        simp only [size] at hn
        have ha' := ha
        obtain ⟨hx, hl0, hll, hr, hrx⟩ := ha'
        rcases hab with h | ⟨rfl, h | ⟨rfl, h⟩⟩
        · have b1 := bound hl P (c x l r) y (by simp only [size]; have := size_pos s; omega) ha hy h
          refine b1.trans_le (le_trans ?_ le_self_add)
          calc (ω ^ lam) ^ V lam k y = (ω ^ lam) ^ V lam k y * 1 := (mul_one _).symm
            _ ≤ _ := mul_le_mul_right (Order.one_le_iff_pos.2 (dg_pos hm0)) _
        · have b1 := bound hl P r x (by have := size_pos s; have := size_pos x; omega) hr hx hrx
          calc V lam k (c x l r) < (ω ^ lam) ^ V lam k x * dg k x l + (ω ^ lam) ^ V lam k x :=
                (add_lt_add_iff_left _).2 b1
            _ = (ω ^ lam) ^ V lam k x * (dg k x l + 1) := by rw [mul_add, mul_one]
            _ ≤ (ω ^ lam) ^ V lam k x * dg k x m :=
                mul_le_mul_right (Order.add_one_le_of_lt (dg_mono h)) _
            _ ≤ _ := le_self_add
        · exact (add_lt_add_iff_left _).2 (P r s (by have := size_pos x; omega) hr hs h)

theorem V_lt_iff (k : Bool) {a b} (ha : NF lam a) (hb : NF lam b) :
    V lam k a < V lam k b ↔ Lt a b := by
  refine ⟨fun h => ?_, V_mono hl k _ a b (Nat.lt_succ_self _) ha hb⟩
  rcases tri a b with h' | rfl | h'
  · exact h'
  · exact absurd h (lt_irrefl _)
  · exact absurd (h.trans (V_mono hl k _ b a (Nat.lt_succ_self _) hb ha h')) (lt_irrefl _)

theorem V_inj (k : Bool) {a b} (ha : NF lam a) (hb : NF lam b) (e : V lam k a = V lam k b) :
    a = b := by
  rcases tri a b with h | h | h
  · exact absurd e ((V_lt_iff hl k ha hb).2 h).ne
  · exact h
  · exact absurd e ((V_lt_iff hl k hb ha).2 h).ne'

/-! ### Separation: last terms -/

omit hl in
theorem last_exists {v : On} (h : v ≠ 0) : ∃ s, Last v s := by
  induction v using WellFoundedLT.induction with
  | _ v ih =>
    have e := Ordinal.add_sub_cancel_of_le (opow_log_le_self ω h)
    by_cases h0 : v - ω ^ log ω v = 0
    · exact ⟨log ω v, 0, by rw [h0, add_zero] at e; simp [e]⟩
    have hlt : v - ω ^ log ω v < v ∨ v - ω ^ log ω v = v :=
      (Ordinal.sub_le_self _ _).lt_or_eq
    rcases hlt with hlt | heq
    · obtain ⟨s, q, hq⟩ := ih _ hlt h0
      have hs : s ≤ log ω v := by
        have : ω ^ s ≤ v := by
          calc ω ^ s = ω ^ s * 1 := (mul_one _).symm
            _ ≤ ω ^ s * (q + 1) := mul_le_mul_right le_add_self _
            _ = _ := hq.symm
            _ ≤ v := Ordinal.sub_le_self _ _
        exact (opow_le_iff_le_log one_lt_omega0 h).1 this
      obtain ⟨u, hu⟩ := exists_add_of_le hs
      refine ⟨s, ω ^ u + q, ?_⟩
      rw [← e, hq, hu, opow_add, ← mul_add, add_assoc]
    · -- ω^e + v = v
      rw [heq] at e
      have := add_eq_right_iff_mul_omega0_le.1 e
      rw [← opow_succ] at this
      exact absurd (lt_opow_succ_log_self one_lt_omega0 v) (not_lt.2 this)

omit hl in
theorem last_add' {w s t D : On} (h : Last w s) (hw : w < ω ^ t) : Last (ω ^ t * D + w) s := by
  obtain ⟨q, rfl⟩ := h
  have hs : s < t := by
    by_contra hc; push Not at hc
    have : ω ^ t ≤ ω ^ s * (q + 1) := (opow_le_opow_right omega0_pos hc).trans (by
      calc ω ^ s = ω ^ s * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_right le_add_self _)
    exact absurd hw (not_lt.2 this)
  obtain ⟨u, rfl⟩ := exists_add_of_le hs.le
  exact ⟨ω ^ u * D + q, by rw [opow_add, mul_assoc, ← mul_add, add_assoc]⟩

omit hl in
theorem last_mul_left' {w s t : On} (h : Last w s) : Last (ω ^ t * w) (t + s) := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨q, by rw [opow_add, mul_assoc]⟩

omit hl in
theorem last_lt' {w s t : On} (h : Last w s) (hw : w < ω ^ t) : s < t := by
  obtain ⟨q, rfl⟩ := h
  by_contra hc; push Not at hc
  have : ω ^ t ≤ ω ^ s * (q + 1) := (opow_le_opow_right omega0_pos hc).trans (by
    calc ω ^ s = ω ^ s * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_right le_add_self _)
  exact absurd hw (not_lt.2 this)

/-- The digits of A have a last term with exponent < λ, which is ≠ 0 at exponent 0. -/
theorem last_dg {x : E} {n : On} (h0 : n ≠ 0) (h : n < ω ^ lam) :
    ∃ j, j < lam ∧ Last (dg false x n) j ∧ (x = o → j ≠ 0) := by
  obtain ⟨j, hj⟩ := last_exists h0
  cases x with
  | o =>
    have := last_mul_left' (t := 1) hj
    rw [opow_one] at this
    exact ⟨1 + j, last_lt' this (omega_mul_lt hl h), this, fun _ => by simp⟩
  | c => exact ⟨j, last_lt' hj h, hj, fun e => by cases e⟩

/-- Last term of A x: ω^(λ·A y + j) with y an exponent of x. -/
theorem last_A : ∀ x : E, NF lam x → x ≠ o → ∃ y j, NF lam y ∧ size y < size x ∧ j < lam ∧
    (y = o → j ≠ 0) ∧ Last (V lam false x) (lam * V lam false y + j)
  | o, _, h => absurd rfl h
  | c x n r, h, _ => by
    obtain ⟨hx, hn0, hn, hr, hrx⟩ := h
    by_cases hr0 : r = o
    · subst hr0
      obtain ⟨j, hj, hL, hjo⟩ := last_dg hl (x := x) hn0 hn
      refine ⟨x, j, hx, by simp only [size]; omega, hj, hjo, ?_⟩
      have := last_mul_left' (h := hL) (t := lam * V lam false x)
      simpa [V, opow_mul] using this
    · obtain ⟨y, j, hy, hsz, hj, hjo, hL⟩ := last_A r hr hr0
      refine ⟨y, j, hy, by simp only [size]; omega, hj, hjo, ?_⟩
      have b := bound (k := false) hl (n := size r + size x)
        (fun a b _ => V_mono hl false _ a b (Nat.lt_succ_self _)) r x le_rfl hr hx hrx
      rw [← opow_mul] at b
      have := last_add' (D := dg false x n) hL b
      simpa [V, opow_mul] using this

/-- θ̃_d(ξ): the d-th iterate of Λ^ξ. -/
noncomputable def th (lam : On) (d : ℕ) (ξ : On) : On := (fun z => (ω ^ lam) ^ z)^[d] ξ

theorem th_succ_form (d : ℕ) (ζ : On) :
    ∃ u, u ≠ 0 ∧ th lam (d + 1) (ζ + 1) = ω ^ (lam * u) ∧ u = th lam d (ζ + 1) := by
  refine ⟨th lam d (ζ + 1), ?_, ?_, rfl⟩
  · cases d with
    | zero => simp [th]
    | succ d => rw [th, Function.iterate_succ_apply']; exact (base_pos hl _).ne'
  · rw [th, Function.iterate_succ_apply', opow_mul]; rfl

omit hl in
theorem last_of_opow' (s : On) : Last (ω ^ s) s := ⟨0, by simp⟩

/-- **Separation**: A x never ends in a term θ̃_d(ζ+1), d > 0. -/
theorem A_sep : ∀ (d : ℕ) (x : E), NF lam x → ∀ ζ q,
    V lam false x ≠ th lam (d + 1) (ζ + 1) * (q + 1) := by
  have lam0 : lam ≠ 0 := hl.bot_lt.ne'
  intro d
  induction d with
  | zero =>
    intro x hx ζ q e
    obtain ⟨u, hu, hform, hu'⟩ := th_succ_form hl 0 ζ
    have hx0 : x ≠ o := by
      rintro rfl; rw [hform] at e
      exact (mul_pos (opow_pos _ omega0_pos) (zero_lt_one.trans_le le_add_self)).ne e
    obtain ⟨y, j, hy, -, hj, hjo, hL⟩ := last_A hl x hx hx0
    have hs := hL.unique ⟨q, by rw [e, hform]⟩
    have hyu : V lam false y = u ∧ j = 0 := by
      have h1 := congrArg (· / lam) hs
      have h2 := congrArg (· % lam) hs
      simp only [mul_add_div _ lam0, div_eq_zero_of_lt hj, add_zero, mul_div_cancel _ lam0,
        mul_add_mod_self, mod_eq_of_lt hj, mul_mod] at h1 h2
      exact ⟨h1, h2⟩
    have hyo : y ≠ o := fun h => hjo h hyu.2
    obtain ⟨y', j', hy', -, -, hjo', hL'⟩ := last_A hl y hy hyo
    have hs' := hL'.unique (t := 0) ⟨ζ, by rw [hyu.1, hu']; simp [th]⟩
    have hz : lam * V lam false y' = 0 := le_antisymm (hs' ▸ le_self_add) zero_le
    have hj0 : j' = 0 := le_antisymm (hs' ▸ le_add_self) zero_le
    have hV : V lam false y' = V lam false o := by
      rcases mul_eq_zero.1 hz with h | h
      · exact absurd h lam0
      · exact h
    exact hjo' (V_inj hl false hy' (b := o) trivial hV) hj0
  | succ d ih =>
    intro x hx ζ q e
    obtain ⟨u, hu, hform, hu'⟩ := th_succ_form hl (d + 1) ζ
    have hx0 : x ≠ o := by
      rintro rfl; rw [hform] at e
      exact (mul_pos (opow_pos _ omega0_pos) (zero_lt_one.trans_le le_add_self)).ne e
    obtain ⟨y, j, hy, -, hj, hjo, hL⟩ := last_A hl x hx hx0
    have hs := hL.unique ⟨q, by rw [e, hform]⟩
    have h1 := congrArg (· / lam) hs
    simp only [mul_add_div _ lam0, div_eq_zero_of_lt hj, add_zero, mul_div_cancel _ lam0] at h1
    exact ih y hy ζ 0 (by rw [h1, hu']; simp)
end E

open E
/-- Exponents < ε_{Λ+1} in normal form. -/
def Ex (lam : On) := { x : E // NF lam x }
instance (lam : On) : Zero (Ex lam) := ⟨⟨o, trivial⟩⟩

theorem th_mono {lam : On} (hl : Order.IsSuccLimit lam) : ∀ d, StrictMono (th lam d)
  | 0 => strictMono_id
  | d+1 => by
    intro a b h
    simp only [th, Function.iterate_succ_apply']
    exact (opow_lt_opow_iff_right (one_lt_base hl)).2 (th_mono hl d h)

/-- **The instance**: base Λ = ω^λ, exponents below ε_{Λ+1}, supports ⊂ ω. -/
noncomputable def sys (lam : On) (hl : Order.IsSuccLimit lam) : Sys ℕ (Ex lam) where
  θ := th lam
  A x := V lam false x.1
  θ_mono := th_mono hl
  θ_comp d e ζ _ := by simp only [th, Function.iterate_add_apply]
  θ_princ d ζ hd _ := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    obtain ⟨u, hu, h, -⟩ := th_succ_form hl d ζ
    exact ⟨lam * u, mul_ne_zero hl.bot_lt.ne' hu, h⟩
  gaps d d' := by
    rcases lt_trichotomy d d' with h | h | h
    · exact Or.inr (Or.inl ⟨d' - d, by omega, by omega⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨d - d', by omega, by omega⟩)
  A_zero := rfl
  A_inj x y e := Subtype.ext (V_inj hl false x.2 y.2 e)
  A_sep x d ζ q hd _ := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    exact A_sep hl d x.1 x.2 ζ q

#print axioms sys
end Z2Consistency.Fix
