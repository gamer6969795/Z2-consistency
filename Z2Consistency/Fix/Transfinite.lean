/-
  Fix/Transfinite.lean
  ====================
  Part 5: arbitrary (transfinite) supports.
  θ̃_d for every ordinal d, as in Def. 3.1:  θ̃_{ω^b}(ξ) = φ_b(Λ·ξ),
  θ̃_{c ∔ ω^b}(ξ) = θ̃_c(θ̃_{ω^b}(ξ)).  Here Λ enters as `lam` (Λ·ξ in the exponent;
  for an ε-number Λ this is Λ itself).
  Values are still < ε_{Λ+1} here.  That covers every finite function whose values are
  terms of OT(𝕀_N) as defined in Def. 3.31.2 (φβγ < ε(𝕀_N)), but NOT the functions h_b(g;a)
  of §5: see `above_eps` below and Finding 6 in NOTES.md.

  Remark.  The composition law θ̃_{d+e} = θ̃_d ∘ θ̃_e fails at ξ = 1 for strongly critical Λ:
  φ_1(Λ) = Λ, so θ̃_ω(1) = Λ < θ̃_2(1) = Λ^Λ.  It holds for ξ ≥ 2, which is all o(f) uses.
-/
import Z2Consistency.Fix.Step

namespace Z2Consistency.Fix
open Ordinal E
set_option linter.all false

theorem rest_lt {d : On} (h : d ≠ 0) : d - ω ^ log ω d < d := by
  refine (Ordinal.sub_le_self _ _).lt_of_ne fun heq => ?_
  have e := Ordinal.add_sub_cancel_of_le (opow_log_le_self ω h)
  rw [heq] at e
  have := add_eq_right_iff_mul_omega0_le.1 e
  rw [← opow_succ] at this
  exact absurd (lt_opow_succ_log_self one_lt_omega0 d) (not_lt.2 this)

/-- θ̃_d(ξ). -/
noncomputable def tT (lam : On) (d : On) (ξ : On) : On :=
  if h : d = 0 then ξ else veblen (log ω d) (lam * tT lam (d - ω ^ log ω d) ξ)
termination_by d
decreasing_by exact rest_lt h

theorem tT_zero (lam ξ : On) : tT lam 0 ξ = ξ := by rw [tT]; simp
theorem tT_ne (lam : On) {d : On} (h : d ≠ 0) (ξ : On) :
    tT lam d ξ = veblen (log ω d) (lam * tT lam (d - ω ^ log ω d) ξ) := by
  rw [tT]; simp [h]

variable {lam : On} (hl : Order.IsSuccLimit lam)
include hl

theorem tT_mono (d : On) : StrictMono (tT lam d) := by
  induction d using WellFoundedLT.induction with
  | _ d ih =>
    by_cases h : d = 0
    · subst h; intro a b hab; simpa [tT_zero] using hab
    · intro a b hab
      rw [tT_ne lam h, tT_ne lam h, veblen_lt_veblen_iff_right]
      exact (mul_lt_mul_iff_right₀ hl.bot_lt).2 (ih _ (rest_lt h) hab)

theorem le_tT (d ξ : On) : ξ ≤ tT lam d ξ := (tT_mono hl d).le_apply

/-- lam·x = x and φ_j(lam·x) = x for x = φ_k(lam·y), j < k, y ≥ 2. -/
theorem fix_mul {k y : On} (hk : k ≠ 0) (hy : 1 < y) :
    lam * veblen k (lam * y) = veblen k (lam * y) := by
  set x := veblen k (lam * y) with hx
  have h1 : ω ^ x = x := by
    have := veblen_veblen_of_lt (pos_iff_ne_zero.2 hk) (lam * y)
    simpa [veblen_zero_apply] using this
  have h2 : lam < x := by
    calc lam = lam * 1 := (mul_one _).symm
      _ < lam * y := (mul_lt_mul_iff_right₀ hl.bot_lt).2 hy
      _ ≤ x := right_le_veblen _ _
  refine le_antisymm ?_ ?_
  · calc lam * x ≤ ω ^ lam * x := mul_le_mul_left (right_le_opow _ one_lt_omega0) _
      _ = ω ^ lam * ω ^ x := by rw [h1]
      _ = ω ^ (lam + x) := (opow_add _ _ _).symm
      _ = ω ^ x := by
        have p : IsPrincipal (· + ·) x := by rw [← h1]; exact isPrincipal_add_omega0_opow x
        rw [isPrincipal_add_iff_add_left_eq_self.1 p _ h2]
      _ = x := h1
  · calc x = 1 * x := (one_mul _).symm
      _ ≤ _ := mul_le_mul_left (Order.one_le_iff_pos.2 hl.bot_lt) _

theorem absorb {e ξ : On} (he : e ≠ 0) (hξ : 1 < ξ) : ∀ d : On, d = 0 ∨ log ω d < log ω e →
    tT lam d (tT lam e ξ) = tT lam e ξ := by
  intro d
  induction d using WellFoundedLT.induction with
  | _ d ih =>
    intro h
    by_cases h0 : d = 0
    · subst h0; exact tT_zero _ _
    have hlt := h.resolve_left h0
    have h' : d - ω ^ log ω d = 0 ∨ log ω (d - ω ^ log ω d) < log ω e :=
      Or.inr ((log_mono_right ω (Ordinal.sub_le_self _ _)).trans_lt hlt)
    rw [tT_ne lam h0, ih _ (rest_lt h0) h']
    have hk : log ω e ≠ 0 := (zero_le.trans_lt hlt).ne'
    rw [tT_ne lam he, fix_mul hl hk (hξ.trans_le (le_tT hl _ _)), veblen_veblen_of_lt hlt]

theorem tT_comp {ξ : On} (hξ : 1 < ξ) (e : On) : ∀ d : On,
    tT lam (d + e) ξ = tT lam d (tT lam e ξ) := by
  intro d
  induction d using WellFoundedLT.induction with
  | _ d ih =>
    by_cases h0 : d = 0
    · subst h0; rw [zero_add, tT_zero]
    by_cases he : e = 0
    · subst he; rw [add_zero, tT_zero]
    rcases lt_or_ge (log ω d) (log ω e) with hlt | hge
    · have hde : d + e = e := by
        have h1 : d < ω ^ log ω e := (lt_opow_iff_log_lt one_lt_omega0 h0).2 hlt
        have h2 := Ordinal.add_sub_cancel_of_le (opow_log_le_self ω he)
        conv_lhs => rw [← h2, ← add_assoc, isPrincipal_add_iff_add_left_eq_self.1
          (isPrincipal_add_omega0_opow _) _ h1]
        exact h2
      rw [hde, absorb hl he hξ d (Or.inr hlt)]
    · have hne : d + e ≠ 0 := fun h => h0 (le_antisymm (h ▸ le_self_add) zero_le)
      have hlog : log ω (d + e) = log ω d := by
        apply le_antisymm
        · rw [← Order.lt_succ_iff, ← lt_opow_iff_log_lt one_lt_omega0 hne]
          exact isPrincipal_add_omega0_opow _ (lt_opow_succ_log_self one_lt_omega0 d)
            ((lt_opow_iff_log_lt one_lt_omega0 he).2 (Order.lt_succ_iff.2 hge))
        · exact log_mono_right ω le_self_add
      have hs : d + e - ω ^ log ω d = (d - ω ^ log ω d) + e := by
        conv_lhs => rw [← Ordinal.add_sub_cancel_of_le (opow_log_le_self ω h0), add_assoc]
        rw [Ordinal.add_sub_cancel_of_le (opow_log_le_self ω h0)]
        exact Ordinal.add_sub_cancel _ _
      rw [tT_ne lam hne, hlog, hs, ih _ (rest_lt h0), ← tT_ne lam h0]

/-- θ̃_d(ζ+1) = ω^(lam·θ̃_e(ζ+1)) for some e. -/
theorem tT_form {d ζ : On} (hd : d ≠ 0) (hζ : ζ ≠ 0) :
    ∃ e, tT lam d (ζ + 1) = ω ^ (lam * tT lam e (ζ + 1)) := by
  have h1 : 1 < ζ + 1 := Order.lt_add_one_iff.2 (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hζ))
  by_cases hk : log ω d = 0
  · exact ⟨d - ω ^ log ω d, by rw [tT_ne lam hd, hk, veblen_zero_apply]⟩
  · refine ⟨d, ?_⟩
    have hy := h1.trans_le (le_tT hl (d - ω ^ log ω d) (ζ + 1))
    conv_rhs => rw [tT_ne lam hd, fix_mul hl hk hy]
    have := veblen_veblen_of_lt (pos_iff_ne_zero.2 hk) (lam * tT lam (d - ω ^ log ω d) (ζ + 1))
    rw [veblen_zero_apply] at this
    rw [this, tT_ne lam hd]

theorem A_sepT : ∀ (x : E), NF lam x → ∀ d ζ q, d ≠ 0 → ζ ≠ 0 →
    V lam false x ≠ tT lam d (ζ + 1) * (q + 1)
  | x, hx, d, ζ, q, hd, hζ => by
    intro e
    have lam0 : lam ≠ 0 := hl.bot_lt.ne'
    obtain ⟨d', hf⟩ := tT_form hl hd hζ
    have hx0 : x ≠ o := by
      rintro rfl; rw [hf] at e
      exact (mul_pos (opow_pos _ omega0_pos) (zero_lt_one.trans_le le_add_self)).ne e
    obtain ⟨y, j, hy, hsz, hj, hjo, hL⟩ := last_A hl x hx hx0
    have hs := hL.unique ⟨q, by rw [e, hf]⟩
    have hyu : V lam false y = tT lam d' (ζ + 1) := by
      have h1 := congrArg (· / lam) hs
      simpa only [mul_add_div _ lam0, div_eq_zero_of_lt hj, add_zero, mul_div_cancel _ lam0] using h1
    by_cases h0 : d' = 0
    · rw [h0, tT_zero] at hyu
      have hy0 : y ≠ o := by
        rintro rfl
        have h : (0 : On) = ζ + 1 := hyu
        exact (zero_lt_one.trans_le (le_add_self : (1 : On) ≤ ζ + 1)).ne h
      have := A_lim hl hy hy0 (z := ζ) (by rw [hyu]; exact Order.lt_add_one_iff.2 le_rfl)
      rw [hyu] at this; exact _root_.lt_irrefl _ this
    · exact A_sepT y hy d' ζ 0 h0 hζ (by rw [hyu]; simp)
termination_by x => size x

/-- **The instance for arbitrary supports** (positions = all ordinals). -/
noncomputable def sysT (lam : On) (hl : Order.IsSuccLimit lam) : Sys On (Ex lam) where
  θ := tT lam
  A x := V lam false x.1
  θ_mono := tT_mono hl
  θ_comp d e ζ hζ := tT_comp hl (Order.lt_add_one_iff.2 (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hζ))) e d
  θ_princ d ζ hd hζ := by
    obtain ⟨e, h⟩ := tT_form hl hd hζ
    refine ⟨_, mul_ne_zero hl.bot_lt.ne' ?_, h⟩
    have : ζ + 1 ≤ tT lam e (ζ + 1) := le_tT hl _ _
    exact (zero_lt_one.trans_le (le_add_self.trans this)).ne'
  gaps d d' := by
    rcases lt_trichotomy d d' with h | h | h
    · obtain ⟨e, rfl⟩ := exists_add_of_le h.le
      exact Or.inr (Or.inl ⟨e, by rintro rfl; simp at h, rfl⟩)
    · exact Or.inl h
    · obtain ⟨e, rfl⟩ := exists_add_of_le h.le
      exact Or.inr (Or.inr ⟨e, by rintro rfl; simp at h, rfl⟩)
  A_zero := rfl
  A_inj x y e := Subtype.ext (V_inj hl false x.2 y.2 e)
  A_sep x d ζ q hd hζ := A_sepT hl x.1 x.2 d ζ q hd hζ

/-- The repaired order on finite functions with arbitrary supports is a well-order. -/
theorem repaired_order_wf : WellFounded (fun f g : (sysT lam hl).CF => f < g) :=
  (sysT lam hl).CF_wf

/-- **Finding 6.**  For an infinite gap d and ξ ≥ 2, θ̃_d(ξ) is an ε-number above Λ, so it is
    not below the least ε-number above Λ.  In §5, h_b(g;a) with g = {Λ0 ↦ 𝕀·3}, b < Λ0 has the
    value θ̃_{Λ0}(𝕀·2+a) + 𝕀 at b, which therefore is ≥ ε(𝕀) and violates Def. 3.31.2. -/
theorem above_eps {d ξ : On} (hd : ω ≤ d) (hξ : 1 < ξ) :
    ω ^ tT lam d ξ = tT lam d ξ ∧ lam < tT lam d ξ ∧
      ∀ ε, (∀ x, lam < x → ω ^ x = x → ε ≤ x) → ε ≤ tT lam d ξ := by
  have h0 : d ≠ 0 := (omega0_pos.trans_le hd).ne'
  have hk : log ω d ≠ 0 := by
    have : (1 : On) ≤ log ω d :=
      (opow_le_iff_le_log one_lt_omega0 h0).1 (by rw [opow_one]; exact hd)
    exact (zero_lt_one.trans_le this).ne'
  have hy := hξ.trans_le (le_tT hl (d - ω ^ log ω d) ξ)
  have e1 : ω ^ tT lam d ξ = tT lam d ξ := by
    rw [tT_ne lam h0]
    have := veblen_veblen_of_lt (pos_iff_ne_zero.2 hk) (lam * tT lam (d - ω ^ log ω d) ξ)
    rwa [veblen_zero_apply] at this
  have e2 : lam < tT lam d ξ := by
    rw [tT_ne lam h0]
    calc lam = lam * 1 := (mul_one _).symm
      _ < _ := (mul_lt_mul_iff_right₀ hl.bot_lt).2 hy
      _ ≤ _ := right_le_veblen _ _
  exact ⟨e1, e2, fun ε h => h _ e2 e1⟩

#print axioms above_eps
#print axioms sysT
#print axioms repaired_order_wf
end Z2Consistency.Fix
