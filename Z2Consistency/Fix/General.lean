/-
  Fix/General.lean
  ================
  Part 7: Lemma 6.2 and the closure of §5 for the repaired order, in general: arbitrary
  ordinal gaps, values < Γ(Λ).  (Fix/Step.lean and Fix/Section5.lean are the special case
  of supports ⊂ ω and values < ε_{Λ+1}.)

  A finite function is a value at the current point together with a list of (gap, value)
  pairs, gaps ≠ 0, values possibly 0 — so that f and g can be written on a common grid.
-/
import Z2Consistency.Fix.Values

namespace Z2Consistency.Fix
open Ordinal G
set_option linter.all false

variable {lam : On}

open Classical in
/-- Contribution of the part l to the point before it. -/
noncomputable def Q (lam : On) : List (On × G) → On
  | [] => 0
  | (d, x) :: l =>
      if x = o then (if Q lam l = 0 then 0 else tT lam d (Q lam l))
      else tT lam d (W lam false x + Q lam l + 1)
/-- o(f; current point). -/
noncomputable def O (lam : On) (x : G) (l : List (On × G)) : On := W lam false x + Q lam l

/-- All values in normal form, all gaps non-zero. -/
def OK (lam : On) (l : List (On × G)) : Prop := ∀ p ∈ l, p.1 ≠ 0 ∧ NF lam p.2

theorem Q_o0 {d l} (h : Q lam l = 0) : Q lam ((d, o) :: l) = 0 := by simp [Q, h]
theorem Q_o {d l} (h : Q lam l ≠ 0) : Q lam ((d, o) :: l) = tT lam d (Q lam l) := by simp [Q, h]
theorem Q_c {d x l} (h : x ≠ o) : Q lam ((d, x) :: l) = tT lam d (O lam x l + 1) := by simp [Q, O, h]

variable (hl : Order.IsSuccLimit lam)
include hl

theorem two_le {ζ : On} (h : ζ ≠ 0) : 1 < ζ + 1 :=
  Order.lt_add_one_iff.2 (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 h))
theorem O_ne {x l} (hx : NF lam x) (h : x ≠ o) : O lam x l ≠ 0 :=
  ((W_pos hx h).trans_le le_self_add).ne'

/-- Q l is 0 or θ̃_d(ζ+1), d, ζ ≠ 0. -/
theorem Q_form : ∀ l, OK lam l → Q lam l = 0 ∨ ∃ d ζ, d ≠ 0 ∧ ζ ≠ 0 ∧ Q lam l = tT lam d (ζ + 1)
  | [], _ => Or.inl rfl
  | (d, x) :: l, h => by
    have hd := h (d, x) (by simp)
    have h' : OK lam l := fun p hp => h p (by simp [hp])
    by_cases hx : x = o
    · subst hx
      rcases Q_form l h' with e | ⟨d', ζ, hd', hζ, e⟩
      · exact Or.inl (Q_o0 e)
      · refine Or.inr ⟨d + d', ζ, ?_, hζ, ?_⟩
        · intro h0; exact hd.1 (le_antisymm (h0 ▸ le_self_add) zero_le)
        · have : Q lam l ≠ 0 := by
            rw [e]; exact ((zero_lt_one.trans (two_le hl hζ)).trans_le (le_tT hl _ _)).ne'
          rw [Q_o this, e, tT_comp hl (two_le hl hζ)]
    · exact Or.inr ⟨d, _, hd.1, O_ne hl hd.2 hx, Q_c hx⟩

theorem Q_pow {l} (h : OK lam l) (h0 : Q lam l ≠ 0) : ∃ s : On, s ≠ 0 ∧ Q lam l = ω ^ s := by
  rcases Q_form hl l h with e | ⟨d, ζ, hd, hζ, e⟩
  · exact absurd e h0
  · rw [e]; exact (sysG lam hl).θ_princ d ζ hd hζ

omit hl in
theorem opow_princ (s : On) : IsPrincipal (· + ·) (ω ^ s) := isPrincipal_add_omega0_opow s

theorem Q_lt_of_O_lt {d : On} (hd : d ≠ 0) {x y l m} (hx : NF lam x) (hy : NF lam y)
    (hlo : OK lam l) (hm : OK lam m) (h : O lam x l < O lam y m) :
    Q lam ((d, x) :: l) < Q lam ((d, y) :: m) := by
  have tp : ∀ {z : On}, z ≠ 0 → 0 < tT lam d z := fun hz =>
    (pos_iff_ne_zero.2 hz).trans_le (le_tT hl _ _)
  by_cases hy0 : y = o
  · subst hy0
    have hQ : Q lam m ≠ 0 := by
      intro e; simp [O, W, e] at h
    rw [Q_o hQ]
    simp only [O, W, zero_add] at h
    by_cases hx0 : x = o
    · subst hx0
      simp only [W, zero_add] at h
      by_cases e : Q lam l = 0
      · rw [Q_o0 e]; exact tp hQ
      · rw [Q_o e]; exact tT_mono hl d h
    · rw [Q_c hx0]
      apply tT_mono hl d
      obtain ⟨s, hs, e⟩ := Q_pow hl hm hQ
      rw [e] at h ⊢
      exact (isSuccLimit_opow_left isSuccLimit_omega0 hs).add_one_lt h
  · rw [Q_c hy0]
    by_cases hx0 : x = o
    · subst hx0
      by_cases e : Q lam l = 0
      · rw [Q_o0 e]; exact tp (by simp)
      · rw [Q_o e]
        apply tT_mono hl d
        simp only [O, W, zero_add] at h
        exact h.trans (Order.lt_add_one_iff.2 le_rfl)
    · rw [Q_c hx0]
      exact tT_mono hl d (by simpa [← Order.succ_eq_add_one] using h)

/-- Skipping zeros: gaps add up. -/
def gsum : List On → On
  | [] => 0
  | d :: ds => d + gsum ds
def zs (ds : List On) : List (On × G) := ds.map (·, o)

theorem Q_zeros {w : G} (hwN : NF lam w) (hw : w ≠ o) {d : On} (t) : ∀ ds : List On,
    Q lam (zs ds ++ (d, w) :: t) = tT lam (gsum ds + d) (O lam w t + 1)
  | [] => by simp [zs, gsum, Q_c hw]
  | e :: ds => by
    have ih := Q_zeros hwN hw (d := d) t ds
    have h1 := two_le hl (O_ne hl (l := t) hwN hw)
    have h0 : Q lam (zs ds ++ (d, w) :: t) ≠ 0 := by
      rw [ih]; exact ((zero_lt_one.trans h1).trans_le (le_tT hl _ _)).ne'
    show Q lam ((e, o) :: (zs ds ++ (d, w) :: t)) = _
    rw [Q_o h0, ih, gsum, add_assoc, tT_comp hl h1 _ e]
omit hl in
theorem Q_allzero : ∀ ds : List On, Q lam (zs ds) = 0
  | [] => rfl
  | d :: ds => Q_o0 (Q_allzero ds)
theorem Q_le (hd : List On) (d v l) (hv : NF lam v) (hlo : OK lam l) (hds : ∀ e ∈ hd, e ≠ 0) (h0 : d ≠ 0) :
    Q lam (zs hd ++ (d, v) :: l) ≤ tT lam (gsum hd + d) (O lam v l + 1) := by
  by_cases hv0 : v = o
  · subst hv0
    by_cases e : Q lam l = 0
    · have : ∀ ds : List On, Q lam (zs ds ++ (d, o) :: l) = 0 := by
        intro ds; induction ds with
        | nil => exact Q_o0 e
        | cons a ds ih => exact Q_o0 ih
      rw [this]; exact zero_le
    · obtain ⟨d', ζ, hd', hζ, hf⟩ := (Q_form hl l hlo).resolve_left e
      have h1 := two_le hl hζ
      have : ∀ ds : List On, Q lam (zs ds ++ (d, o) :: l) = tT lam (gsum ds + d) (Q lam l) := by
        intro ds; induction ds with
        | nil => simp [zs, gsum, Q_o e]
        | cons a ds ih =>
          have hn : Q lam (zs ds ++ (d, o) :: l) ≠ 0 := by
            rw [ih]; exact ((pos_iff_ne_zero.2 e).trans_le (le_tT hl _ _)).ne'
          show Q lam ((a, o) :: (zs ds ++ (d, o) :: l)) = _
          have h2 : 1 < Q lam l := by rw [hf]; exact h1.trans_le (le_tT hl _ _)
          rw [Q_o hn, ih, gsum, add_assoc, tT_comp hl h2 _ a]
      rw [this]
      simp only [O, W, zero_add]
      exact ((tT_mono hl _) (Order.lt_add_one_iff.2 le_rfl)).le
  · exact (Q_zeros hl hv hv0 l hd).le

/-! ### Addition of values -/
end Z2Consistency.Fix

namespace Z2Consistency.Fix.G
open Ordinal
open Classical in
noncomputable def plus (lam : On) : G → G → G
  | o, b => b
  | a, o => a
  | c b x n r, c b' x' n' r' =>
    if Mo lam b (W lam true x) < Mo lam b' (W lam true x') then c b' x' n' r'
    else if Mo lam b (W lam true x) = Mo lam b' (W lam true x') then c b x (n + n') r'
    else c b x n (plus lam r (c b' x' n' r'))
end Z2Consistency.Fix.G

namespace Z2Consistency.Fix
open Ordinal G
variable {lam : On} (hl : Order.IsSuccLimit lam)
include hl

theorem Mo_tf {b x b' x' : _} (h : NF lam (mon b x)) (h' : NF lam (mon b' x')) (k) :
    (Mo lam b (W lam true x) < Mo lam b' (W lam true x') →
      Mo lam b (W lam k x) < Mo lam b' (W lam k x')) := by
  cases k
  · exact (mon_step hl h h' (fun a a' _ => main hl _ a a' (Nat.lt_succ_self _))).1
  · exact id

omit hl in
theorem dig_add (k : Bool) (b x) (n m : On) : dig k b x (n + m) = dig k b x n + dig k b x m := by
  cases x with
  | o => cases k <;> simp [dig, mul_add]
  | c => rfl

theorem W_lt_mon (k) {b x n r b' x' : _} (h : NF lam (c b x n r)) (h' : NF lam (mon b' x'))
    (hlt : Mo lam b (W lam true x) < Mo lam b' (W lam true x')) :
    W lam k (c b x n r) < Mo lam b' (W lam k x') := by
  refine Mo_jump hl (okk hl k h) (okk hl k h') (Mo_tf hl (NF_mon h) h' k hlt) (dig_lt hl h.2.2.2.1) ?_
  exact bound' hl k h.2.1 (NF_mon h) h.2.2.2.2.1

theorem plus_spec' : ∀ a b : G, NF lam a → NF lam b → NF lam (plus lam a b) ∧
    (∀ k, W lam k (plus lam a b) = W lam k a + W lam k b) ∧
    (∀ e z, Hd lam a e z → Hd lam b e z → Hd lam (plus lam a b) e z)
  | o, b, _, hb => ⟨by simpa [plus] using hb, fun k => by simp [plus, W], fun e z _ h => by simpa [plus] using h⟩
  | c b x n r, o, ha, _ => ⟨by simpa [plus] using ha, fun k => by simp [plus, W], fun e z h _ => by simpa [plus] using h⟩
  | c b x n r, c b' x' n' r', ha, hb => by
    have absorb : ∀ (k) {w : On}, w < Mo lam b' (W lam k x') →
        w + W lam k (c b' x' n' r') = W lam k (c b' x' n' r') := by
      intro k w hw
      have p := isPrincipal_add_iff_add_left_eq_self.1 (Mo_princ (lam := lam) b' (W lam k x')) _ hw
      have hd : (1 : On) ≤ dig k b' x' n' := Order.one_le_iff_pos.2 (dig_pos hb.2.2.1)
      obtain ⟨t, ht⟩ := exists_add_of_le hd
      simp only [W]
      rw [ht, mul_add, mul_one, ← add_assoc, ← add_assoc, p]
    by_cases h1 : Mo lam b (W lam true x) < Mo lam b' (W lam true x')
    · refine ⟨by simpa [plus, h1] using hb, fun k => ?_, fun e z _ h => by simpa [plus, h1] using h⟩
      simp only [plus, h1, ite_true]
      exact (absorb k (W_lt_mon hl k ha (NF_mon hb) h1)).symm
    · by_cases h2 : Mo lam b (W lam true x) = Mo lam b' (W lam true x')
      · obtain ⟨rfl, rfl⟩ := (mon_step hl (NF_mon ha) (NF_mon hb)
          (fun a a' _ => main hl _ a a' (Nat.lt_succ_self _))).2 h2
        have hnm : n + n' < ω ^ lam := isPrincipal_add_omega0_opow lam ha.2.2.2.1 hb.2.2.2.1
        have hn0 : n + n' ≠ 0 := by
          intro e; exact ha.2.2.1 (le_antisymm (e ▸ le_self_add) zero_le)
        refine ⟨?_, fun k => ?_, fun e z h _ => by simp only [plus, h1, ite_true, ite_false]; exact h⟩
        · simp only [plus, h1, ite_true, ite_false]
          exact ⟨ha.1, hb.2.1, hn0, hnm, hb.2.2.2.2⟩
        · simp only [plus, h1, ite_true, ite_false]
          have := absorb k (bound' hl k ha.2.1 (NF_mon ha) ha.2.2.2.2.1)
          rw [show W lam k (c b x n r) = Mo lam b (W lam k x) * dig k b x n + W lam k r from rfl,
            add_assoc, this]
          simp only [W, dig_add, mul_add, add_assoc]
      · have h3 : Mo lam b' (W lam true x') < Mo lam b (W lam true x) :=
          lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)
        obtain ⟨i1, i2, i3⟩ := plus_spec' r (c b' x' n' r') ha.2.1 hb
        refine ⟨?_, fun k => ?_, fun e z h _ => by simp only [plus, h1, h2, ite_false]; exact h⟩
        · simp only [plus, h1, h2, ite_false]
          exact ⟨ha.1, i1, ha.2.2.1, ha.2.2.2.1, i3 _ _ ha.2.2.2.2.1 h3, ha.2.2.2.2.2⟩
        · simp only [plus, h1, h2, ite_false]
          show _ + W lam k (plus lam r (c b' x' n' r')) = _
          rw [i2 k]; simp only [W, add_assoc]

/-! ### θ̃_d on values -/
omit hl in
theorem W_mon {k b x} (h0 : x ≠ o) : W lam k (mon b x) = Mo lam b (W lam k x) := by
  cases x with
  | o => exact absurd rfl h0
  | c => simp [mon, W, dig]

/-- φ_b(Λ·x) as a value, for x > 1. -/
theorem mk_ex (b : On) {x : G} (hx : NF lam x) (h1 : 1 < W lam true x) :
    ∃ y, NF lam y ∧ 1 < W lam true y ∧ ∀ k, W lam k y = Mo lam b (W lam k x) := by
  have hx0 := ne_o_of_W h1
  have big : 1 < Mo lam b (W lam true x) :=
    h1.trans_le ((le_mul_of_one_le_left zero_le (Order.one_le_iff_pos.2 hl.bot_lt)).trans (right_le_veblen _ _))
  by_cases hf : ∃ b' x', x = mon b' x' ∧ b < b'
  · obtain ⟨b', x', rfl, hb⟩ := hf
    have hb' : b' ≠ 0 := (zero_le.trans_lt hb).ne'
    have e : ∀ k, W lam k (mon b' x') = Mo lam b (W lam k (mon b' x')) := by
      intro k
      have ho := okk hl k hx hb'
      rw [W_mon (ne_o_of_W ho)]
      unfold Mo
      rw [fix_mul hl hb' ho, veblen_veblen_of_lt hb]
    exact ⟨_, hx, h1, e⟩
  · push Not at hf
    refine ⟨mon b x, ⟨hx, trivial, one_ne_zero, E.one_lt_base hl, trivial, fun _ => h1, hf⟩, ?_,
      fun k => W_mon hx0⟩
    rw [W_mon hx0]; exact big

theorem th_ex (d : On) {x : G} (hx : NF lam x) (h1 : 1 < W lam true x) :
    ∃ y, NF lam y ∧ 1 < W lam true y ∧ ∀ k, W lam k y = tT lam d (W lam k x) := by
  induction d using WellFoundedLT.induction with
  | _ d ih =>
    by_cases hd : d = 0
    · subst hd; exact ⟨x, hx, h1, fun k => (tT_zero _ _).symm⟩
    · obtain ⟨y, hy, hy1, e⟩ := ih _ (rest_lt hd)
      obtain ⟨z, hz, hz1, e'⟩ := mk_ex hl (log ω d) hy hy1
      exact ⟨z, hz, hz1, fun k => by rw [e' k, e k, tT_ne lam hd]; rfl⟩

omit hl in
theorem W_eq_one {x : G} (hx : NF lam x) (h0 : x ≠ o) (h : ¬ 1 < W lam true x) : W lam true x = 1 :=
  le_antisymm (not_lt.1 h) (Order.one_le_iff_pos.2 (W_pos hx h0))

/-- Λ is strongly critical (as in Def. 3.1). -/
def SCr (lam : On) : Prop := ∀ k < lam, veblen k lam = lam

/-- θ̃_d(w) as a value τ, w ≠ 0, d < Λ, with A τ ≤ θ̃_d(A w). -/
theorem tau_ex (hsc : SCr lam) {w : G} (hw : NF lam w) (h0 : w ≠ o) : ∀ d : On, d < lam →
    ∃ τ, NF lam τ ∧ W lam true τ = tT lam d (W lam true w) ∧ W lam false τ ≤ tT lam d (W lam false w) := by
  intro d
  by_cases h1 : 1 < W lam true w
  · intro _
    obtain ⟨y, hy, -, e⟩ := th_ex hl d hw h1
    exact ⟨y, hy, e true, (e false).le⟩
  · have e1 := W_eq_one hw h0 h1
    induction d using WellFoundedLT.induction with
    | _ d ih =>
      intro hdl
      by_cases hd : d = 0
      · subst hd; exact ⟨w, hw, by rw [tT_zero], by rw [tT_zero]⟩
      obtain ⟨y, hy, e, e'⟩ := ih _ (rest_lt hd) ((rest_lt hd).trans hdl)
      have up : Mo lam (log ω d) (W lam false y) ≤ tT lam d (W lam false w) := by
        rw [tT_ne lam hd]
        exact (veblen_right_strictMono _).monotone (mul_le_mul_right e' _)
      have et : tT lam d (W lam true w) = Mo lam (log ω d) (W lam true y) := by
        rw [tT_ne lam hd, ← e]; rfl
      by_cases hy1 : 1 < W lam true y
      · obtain ⟨z, hz, -, ez⟩ := mk_ex hl (log ω d) hy hy1
        exact ⟨z, hz, by rw [ez, et], by rw [ez]; exact up⟩
      · have hy0 : y ≠ o := by
          rintro rfl
          have := (W_pos (k := true) hw h0).trans_le (le_tT hl (d - ω ^ log ω d) _)
          rw [← e] at this; simp [W] at this
        have ey := W_eq_one hy hy0 hy1
        have hn : NF lam (mon 0 y) := by
          refine ⟨hy, trivial, one_ne_zero, E.one_lt_base hl, trivial, fun h => absurd rfl h, ?_⟩
          intro b' x' hyx
          by_contra hb; push Not at hb
          subst hyx
          have hb' : b' ≠ 0 := hb.ne'
          have := hy.2.2.2.2.2.1 hb'
          rw [W_mon (ne_o_of_W this)] at ey
          have h2 : 1 < Mo lam b' (W lam true x') :=
            this.trans_le ((le_mul_of_one_le_left zero_le (Order.one_le_iff_pos.2 hl.bot_lt)).trans (right_le_veblen _ _))
          exact h2.ne' ey
        have hk : log ω d < lam := (log_le_self ω d).trans_lt hdl
        refine ⟨mon 0 y, hn, ?_, ?_⟩
        · rw [W_mon hy0, et, ey]
          simp only [Mo, mul_one]
          rw [hsc _ hk, hsc 0 hl.bot_lt]
        · rw [W_mon hy0]
          exact (veblen_left_monotone _ zero_le).trans up

/-! ### L1: f(c) < g(c) + θ̃_k(g(d))·ω -/

theorem iter_ex {y τ : G} (hy : NF lam y) (hτ : NF lam τ) : ∀ n : ℕ,
    ∃ z, NF lam z ∧ ∀ k, W lam k z = W lam k y + W lam k τ * n
  | 0 => ⟨y, hy, fun k => by simp⟩
  | n+1 => by
    obtain ⟨z, hz, e⟩ := iter_ex hy hτ n
    obtain ⟨h1, h2, -⟩ := plus_spec' hl z τ hz hτ
    exact ⟨_, h1, fun k => by rw [h2, e, Nat.cast_succ, mul_add, mul_one, add_assoc]⟩

omit hl in
theorem princ_mul {a s : On} (h : a < ω ^ s) : ∀ n : ℕ, a * n < ω ^ s
  | 0 => by simpa using opow_pos s omega0_pos
  | n+1 => by rw [Nat.cast_succ, mul_add, mul_one]; exact opow_princ s (princ_mul h n) h

omit hl in
theorem add_lt_pr {x y a s : On} (h1 : x < y + ω ^ s) (h2 : a < ω ^ s) : x + a < y + ω ^ s := by
  rcases lt_or_ge x y with h | h
  · exact (add_le_add_left h.le a).trans_lt ((add_lt_add_iff_left _).2 h2)
  · obtain ⟨r, rfl⟩ := exists_add_of_le h
    rw [add_assoc]
    exact (add_lt_add_iff_left _).2 (opow_princ s ((add_lt_add_iff_left _).1 h1) h2)

theorem L1g (hsc : SCr lam) {x y w : G} (hx : NF lam x) (hy : NF lam y) (hw : NF lam w) (h0 : w ≠ o)
    {d : On} (hd : d < lam) {n : ℕ} (h : W lam true x < W lam true y + tT lam d (W lam true w) * n)
    {s : On} (hs : tT lam d (W lam false w) < ω ^ s) : W lam false x < W lam false y + ω ^ s := by
  obtain ⟨τ, hτ, e, e'⟩ := tau_ex hl hsc hw h0 d hd
  obtain ⟨z, hz, ez⟩ := iter_ex hl hy hτ n
  have h1 : W lam true x < W lam true z := by rw [ez, e]; exact h
  have h2 := (W_lt_iff hl hx hz).2 h1
  rw [ez] at h2
  exact h2.trans ((add_lt_add_iff_left _).2 (princ_mul (e'.trans_lt hs) n))

/-! ### L2: f <^d_Λ ξ (Def. 3.4.2) -/
end Z2Consistency.Fix

namespace Z2Consistency.Fix.G
open Ordinal
/-- tl(ξ) = θ̃_{ω^b}(x), as (b,x) (Def. 3.2). -/
def tl : G → On × G
  | o => (0, o)
  | c b x _ o => (b, x)
  | c _ _ _ r => tl r
/-- Segments (Def. 3.2.1), non-empty. -/
def Seg : G → G → Prop
  | c b x n o, c b' x' n' _ => b = b' ∧ x = x' ∧ n = n'
  | c b x n μ, c b' x' n' r => b = b' ∧ x = x' ∧ n = n' ∧ Seg μ r
  | _, _ => False
open Classical in
/-- θ̃_{-d}(θ̃_{ω^b}(x)) (Def. 3.2.2). -/
noncomputable def neg : On → On → G → G
  | d, b, o => if d < ω ^ b then mon b o else o
  | d, b, c b1 x1 n1 r1 =>
      if d < ω ^ b then mon b (c b1 x1 n1 r1)
      else if d = ω ^ b then c b1 x1 n1 r1 else neg (d - ω ^ b) b1 x1
end Z2Consistency.Fix.G

namespace Z2Consistency.Fix
open Ordinal G
variable {lam : On} (hl : Order.IsSuccLimit lam)
include hl

omit hl in
theorem tT_opow (b ξ : On) : tT lam (ω ^ b) ξ = Mo lam b ξ := by
  rw [tT_ne lam (opow_pos b omega0_pos).ne', log_opow one_lt_omega0, Ordinal.sub_self, tT_zero]; rfl

omit hl in
theorem mon_le {k b x n r} (h : NF lam (c b x n r)) : W lam k (mon b x) ≤ W lam k (c b x n r) := by
  have h1 : dig k b x 1 ≤ dig k b x n := by
    rcases (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 h.2.2.1)).lt_or_eq with e | e
    · exact (dig_mono e).le
    · rw [e]
  simp only [mon, W, add_zero]
  exact (mul_le_mul_right h1 _).trans le_self_add

theorem neg_le : ∀ (x : G) (d b : On), NF lam (mon b x) → neg d b x ≠ o →
    NF lam (neg d b x) ∧ tT lam d (W lam false (neg d b x)) ≤ W lam false (mon b x) := by
  intro x
  have low : ∀ (x : G) (d b : On), NF lam (mon b x) → d < ω ^ b →
      tT lam d (W lam false (mon b x)) = W lam false (mon b x) := by
    intro x d b h hlt
    by_cases hd : d = 0
    · rw [hd, tT_zero]
    have hb : b ≠ 0 := by
      rintro rfl; rw [opow_zero] at hlt
      exact absurd (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hd)) (not_le.2 hlt)
    have h1 := okk hl false h hb
    rw [W_mon (ne_o_of_W h1), ← tT_opow]
    refine absorb hl (opow_pos b omega0_pos).ne' h1 d (Or.inr ?_)
    rw [log_opow one_lt_omega0]
    exact (lt_opow_iff_log_lt one_lt_omega0 hd).1 hlt
  induction x with
  | o =>
    intro d b h h0
    by_cases hlt : d < ω ^ b
    · simp only [neg, hlt, ite_true]; exact ⟨h, (low _ d b h hlt).le⟩
    · simp [neg, hlt] at h0
  | c b1 x1 n1 r1 ih _ =>
    intro d b h h0
    by_cases hlt : d < ω ^ b
    · simp only [neg, hlt, ite_true]; exact ⟨h, (low _ d b h hlt).le⟩
    by_cases heq : d = ω ^ b
    · simp only [neg, hlt, heq, ite_true, lt_irrefl, ite_false]
      rw [tT_opow, W_mon (by simp)]
      exact ⟨h.1, le_rfl⟩
    · simp only [neg, hlt, heq, ite_false] at h0 ⊢
      obtain ⟨i1, i2⟩ := ih (d - ω ^ b) b1 (NF_mon h.1) h0
      refine ⟨i1, ?_⟩
      have hd := Ordinal.add_sub_cancel_of_le (not_lt.1 hlt)
      have e : tT lam d (W lam false (neg (d - ω ^ b) b1 x1)) =
          tT lam (ω ^ b) (tT lam (d - ω ^ b) (W lam false (neg (d - ω ^ b) b1 x1))) := by
        rw [← tT_comp hl (one_lt_Wf hl i1 h0), hd]
      rw [e, tT_opow, W_mon (by simp)]
      exact (veblen_right_strictMono _).monotone (mul_le_mul_right (i2.trans (mon_le h.1)) _)

omit hl in
theorem tl_NF : ∀ e, NF lam e → e ≠ o → NF lam (mon (tl e).1 (tl e).2)
  | o, _, h => absurd rfl h
  | c b x n o, h, _ => NF_mon h
  | c _ _ _ (c b y m r), h, _ => tl_NF (c b y m r) h.2.1 (by simp)

omit hl in
theorem seg_le' : ∀ μ ξ, Seg μ ξ → NF lam ξ → NF lam μ ∧ μ ≠ o ∧ W lam false μ ≤ W lam false ξ ∧
    ∀ e z, Hd lam ξ e z → Hd lam μ e z
  | c b x n o, c b' x' n' r, h, hξ => by
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨⟨hξ.1, trivial, hξ.2.2.1, hξ.2.2.2.1, trivial, hξ.2.2.2.2.2⟩, by simp, by simp [W], fun _ _ h => h⟩
  | c b x n (c a y l s), c b' x' n' r, h, hξ => by
    obtain ⟨rfl, rfl, rfl, hs⟩ := h
    obtain ⟨h1, -, h2, h3⟩ := seg_le' _ _ hs hξ.2.1
    exact ⟨⟨hξ.1, h1, hξ.2.2.1, hξ.2.2.2.1, h3 _ _ hξ.2.2.2.2.1, hξ.2.2.2.2.2⟩, by simp,
      (add_le_add_iff_left _).2 h2, fun _ _ h => h⟩

/-- Lexicographic analysis of W true. -/
theorem cmp {b x n r b' x' n' r' : _} (ha : NF lam (c b x n r)) (ha' : NF lam (c b' x' n' r'))
    (h : W lam true (c b x n r) < W lam true (c b' x' n' r')) :
    Mo lam b (W lam true x) < Mo lam b' (W lam true x') ∨
      (b = b' ∧ x = x' ∧ (n < n' ∨ (n = n' ∧ W lam true r < W lam true r'))) := by
  rcases lt_trichotomy (Mo lam b (W lam true x)) (Mo lam b' (W lam true x')) with g | g | g
  · exact Or.inl g
  · obtain ⟨rfl, rfl⟩ := (mon_step hl (NF_mon ha) (NF_mon ha')
      (fun a a' _ => main hl _ a a' (Nat.lt_succ_self _))).2 g
    refine Or.inr ⟨rfl, rfl, ?_⟩
    rcases lt_trichotomy n n' with e | rfl | e
    · exact Or.inl e
    · exact Or.inr ⟨rfl, (add_lt_add_iff_left _).1 h⟩
    · exfalso
      have b0 := bound' hl true ha'.2.1 (NF_mon ha') ha'.2.2.2.2.1
      have : W lam true (c b x n' r') < W lam true (c b x n r) := by
        simp only [W]
        calc _ < Mo lam b (W lam true x) * dig true b x n' + Mo lam b (W lam true x) := (add_lt_add_iff_left _).2 b0
          _ = Mo lam b (W lam true x) * (dig true b x n' + 1) := by rw [mul_add, mul_one]
          _ ≤ Mo lam b (W lam true x) * dig true b x n :=
              mul_le_mul_right (Order.add_one_le_of_lt (dig_mono e)) _
          _ ≤ _ := le_self_add
      exact absurd h this.not_gt
  · exact absurd h ((W_lt_mon hl true ha' (NF_mon ha) g).trans_le (Mo_le ha)).not_gt

theorem mon_pr {b x} (h : NF lam (mon b x)) : ∃ s : On, W lam false (mon b x) = ω ^ s := by
  by_cases h0 : x = o
  · subst h0
    have hb : b = 0 := by
      by_contra hb; have := h.2.2.2.2.2.1 hb; simp [W] at this
    subst hb
    exact ⟨1, by simp [mon, W, dig, Mo]⟩
  · obtain ⟨u, hu⟩ := Mo_form hl (okk hl false h)
    exact ⟨_, by rw [W_mon h0, hu]⟩

/-- Room below a segment. -/
theorem roomg {P : On} : ∀ (μ x : G), NF lam μ → NF lam x → W lam true x < W lam true μ →
    P < W lam false (mon (tl μ).1 (tl μ).2) → W lam false x + P < W lam false μ
  | o, x, _, _, h, _ => absurd h (by simp [W])
  | c b y m s, x, hμ, hx, h, hu => by
    have hMm : Mo lam b (W lam false y) ≤ W lam false (mon b y) := Mo_le (NF_mon hμ)
    obtain ⟨σ, hσ⟩ := mon_pr hl (NF_mon hμ)
    have hs : (s = o ∧ P < W lam false (mon b y)) ∨
        (s ≠ o ∧ P < W lam false (mon (tl s).1 (tl s).2)) := by
      cases s with
      | o => exact Or.inl ⟨rfl, hu⟩
      | c => exact Or.inr ⟨by simp, hu⟩
    have hPs : s ≠ o → P < Mo lam b (W lam false y) := by
      intro h0
      have h' := (hs.resolve_left (fun e => h0 e.1)).2
      have := roomg s o hμ.2.1 trivial (by simpa [W] using W_pos (k := true) hμ.2.1 h0) h'
      simp only [W, zero_add] at this
      exact this.trans (bound' hl false hμ.2.1 (NF_mon hμ) hμ.2.2.2.2.1)
    have hPm : P < W lam false (mon b y) := by
      by_cases h0 : s = o
      · exact (hs.resolve_right (fun e => e.1 h0)).2
      · exact (hPs h0).trans_le hMm
    have small : ∀ {z}, z < W lam false (mon b y) → z + P < W lam false (mon b y) := by
      intro z hz; rw [hσ] at hz hPm ⊢; exact opow_princ σ hz hPm
    cases x with
    | o => simpa [W] using hPm.trans_le (mon_le hμ)
    | c a z l r =>
      rcases cmp hl hx hμ h with g | ⟨rfl, rfl, g | ⟨rfl, g⟩⟩
      · exact (small ((W_lt_mon hl false hx (NF_mon hμ) g).trans_le hMm)).trans_le (mon_le hμ)
      · have h1 := small ((bound' hl false hx.2.1 (NF_mon hx) hx.2.2.2.2.1).trans_le hMm)
        have hdig : W lam false (mon a z) = Mo lam a (W lam false z) * dig false a z 1 := by simp [mon, W]
        rw [hdig] at h1
        simp only [W, add_assoc]
        calc _ < Mo lam a (W lam false z) * dig false a z l + Mo lam a (W lam false z) * dig false a z 1 :=
              (add_lt_add_iff_left _).2 h1
          _ = Mo lam a (W lam false z) * dig false a z (l + 1) := by rw [dig_add, mul_add]
          _ ≤ Mo lam a (W lam false z) * dig false a z m := by
              refine mul_le_mul_right ?_ _
              rcases (Order.add_one_le_of_lt g).lt_or_eq with e | e
              · exact (dig_mono e).le
              · rw [e]
          _ ≤ _ := le_self_add
      · have h0 : s ≠ o := by rintro rfl; exact absurd g (by simp [W])
        have h' := (hs.resolve_left (fun e => h0 e.1)).2
        simp only [W, add_assoc]
        exact (add_lt_add_iff_left _).2 (roomg s r hμ.2.1 hx.2.1 g h')

/-- f <^d_Λ ξ (Def. 3.4.2), v = f(d), l = f above d. -/
inductive BelowG (lam : On) : G → List (On × G) → G → Prop
  | last {v ξ ds} : W lam true v < W lam true ξ → BelowG lam v (zs ds) ξ
  | next {v ξ μ y ds d l} : y ≠ o → Seg μ ξ → W lam true v < W lam true μ →
      BelowG lam y l (neg (gsum ds + d) (tl μ).1 (tl μ).2) →
      BelowG lam v (zs ds ++ (d, y) :: l) ξ

omit hl in
theorem OK.of_append {l m : List (On × G)} (h : OK lam (l ++ m)) : OK lam m :=
  fun p hp => h p (by simp [hp])
omit hl in
theorem OK.tail {p} {l : List (On × G)} (h : OK lam (p :: l)) : OK lam l :=
  fun q hq => h q (by simp [hq])

theorem below_ltG {v l ξ} (h : BelowG lam v l ξ) : NF lam v → OK lam l → NF lam ξ →
    O lam v l < W lam false ξ := by
  induction h with
  | last h =>
    intro hv _ hξ
    simp only [O, Q_allzero, add_zero]
    exact (W_lt_iff hl hv hξ).2 h
  | @next v ξ μ y ds d l hy hseg hlt _ ih =>
    intro hv hall hξ
    obtain ⟨hμ, hμ0, hle, -⟩ := seg_le' μ ξ hseg hξ
    have hall' := hall.of_append
    have hyN := (hall' (d, y) (by simp)).2
    have h0 : neg (gsum ds + d) (tl μ).1 (tl μ).2 ≠ o := by
      intro e
      rw [e] at ih; exact absurd (ih hyN hall'.tail trivial) (by simp [W])
    obtain ⟨hn, hneg⟩ := neg_le hl _ _ _ (tl_NF μ hμ hμ0) h0
    have h1 := (W_lim hl hn h0).add_one_lt (ih hyN hall'.tail hn)
    have h2 := (tT_mono hl (gsum ds + d) h1).trans_le hneg
    have := roomg hl μ v hμ hv hlt h2
    simp only [O]
    rw [Q_zeros hl hyN hy]
    exact this.trans_le hle

/-! ### Lemma 6.2 -/

/-- One step of Def. 3.31.6 (f on the left, g on the right), on a common grid up to d. -/
inductive StepG (lam : On) : G → List (On × G) → G → List (On × G) → Prop
  | here {x y w v : G} {ds d} {n : ℕ} {l t} : w ≠ o → gsum ds + d < lam →
      W lam true x < W lam true y + tT lam (gsum ds + d) (W lam true w) * n → BelowG lam v l w →
      StepG lam x (zs ds ++ (d, v) :: l) y (zs ds ++ (d, w) :: t)
  | down {x y x' y' d l m} : W lam true x ≤ W lam true y → StepG lam x' l y' m →
      StepG lam x ((d, x') :: l) y ((d, y') :: m)

omit hl in
theorem gsum_ne {ds : List On} {d : On} (h : d ≠ 0) : gsum ds + d ≠ 0 :=
  fun e => h (le_antisymm (e ▸ le_add_self) zero_le)

/-- **Lemma 6.2 for the repaired order, in general.** -/
theorem stepG_lt (hsc : SCr lam) {x l y m} (h : StepG lam x l y m) :
    NF lam x → NF lam y → OK lam l → OK lam m → O lam x l < O lam y m := by
  induction h with
  | @here x y w v ds d n l t hw hd hx hb =>
    intro hxN hyN hlo hm
    have hlo' := hlo.of_append; have hm' := hm.of_append
    have hvN := (hlo' (d, v) (by simp)).2
    have hwN := (hm' (d, w) (by simp)).2
    have hd0 : d ≠ 0 := (hm' (d, w) (by simp)).1
    have hds : ∀ e ∈ ds, e ≠ 0 := fun e he => (hm (e, o) (by simp [zs, he])).1
    have h1 := below_ltG hl hb hvN hlo'.tail hwN
    have h2 : O lam v l < O lam w t := h1.trans_le le_self_add
    have hQ := Q_zeros hl hwN hw (d := d) t ds
    obtain ⟨s, -, hs⟩ := (sysG lam hl).θ_princ (gsum ds + d) (O lam w t) (gsum_ne hd0) (O_ne hl hwN hw)
    have hs' : tT lam (gsum ds + d) (O lam w t + 1) = ω ^ s := hs
    show _ + _ < _ + _
    rw [hQ, hs']
    refine add_lt_pr (L1g hl hsc hxN hyN hwN hw hd hx ?_) ?_
    · rw [← hs']
      exact tT_mono hl _ (Order.lt_add_one_iff.2 le_self_add)
    · rw [← hs']
      exact (Q_le hl ds d v l hvN hlo'.tail hds hd0).trans_lt
        (tT_mono hl _ (by simpa [← Order.succ_eq_add_one] using h2))
  | @down x y x' y' d l m hxy _ ih =>
    intro hxN hyN hlo hm
    have p := hlo (d, x') (by simp); have q := hm (d, y') (by simp)
    have h1 := Q_lt_of_O_lt hl p.1 p.2 q.2 hlo.tail hm.tail (ih p.2 q.2 hlo.tail hm.tail)
    have h2 : W lam false x ≤ W lam false y := not_lt.1 fun e =>
      absurd ((W_lt_iff hl hyN hxN).1 e) (not_lt.2 hxy)
    exact (add_le_add_left h2 _).trans_lt ((add_lt_add_iff_left _).2 h1)

#print axioms stepG_lt

/-! ### Strengthened irreducibility and §5 -/

/-- No part of a value is absorbed by what follows (cf. `Sys.Canon`). -/
def Can (lam : On) : G → List (On × G) → Prop
  | _, [] => True
  | x, (d, y) :: l => (Q lam ((d, y) :: l) = 0 ∨ Q lam ((d, y) :: l) ∣ W lam false x) ∧ Can lam y l

/-- A function seen from a later point: C = the (value, gap) pairs before it. -/
def wrap : List (G × On) → G × List (On × G) → G × List (On × G)
  | [], p => p
  | (x, d) :: C, p => (x, (d, (wrap C p).1) :: (wrap C p).2)
def OKC (lam : On) (C : List (G × On)) : Prop := ∀ p ∈ C, NF lam p.1 ∧ p.2 ≠ 0

omit hl in
theorem wrap_OK : ∀ C p, OKC lam C → NF lam p.1 → OK lam p.2 →
    NF lam (wrap C p).1 ∧ OK lam (wrap C p).2
  | [], p, _, h, h' => ⟨h, h'⟩
  | (x, d) :: C, p, hC, h, h' => by
    obtain ⟨i1, i2⟩ := wrap_OK C p (fun q hq => hC q (by simp [hq])) h h'
    have hx := hC (x, d) (by simp)
    refine ⟨hx.1, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨hx.2, i1⟩
    · exact i2 q hq

theorem Can_replace {p q : G × List (On × G)} (hp : NF lam p.1) (hp' : OK lam p.2)
    (hq : NF lam q.1) (hq' : OK lam q.2) (hc : Can lam p.1 p.2)
    (h : O lam p.1 p.2 < O lam q.1 q.2) : ∀ C, OKC lam C →
    Can lam (wrap C q).1 (wrap C q).2 → Can lam (wrap C p).1 (wrap C p).2 := by
  have key : ∀ C, OKC lam C → O lam (wrap C p).1 (wrap C p).2 < O lam (wrap C q).1 (wrap C q).2 := by
    intro C; induction C with
    | nil => intro _; exact h
    | cons a C ih =>
      obtain ⟨x, d⟩ := a
      intro hC
      have hC' : OKC lam C := fun r hr => hC r (by simp [hr])
      obtain ⟨a1, a2⟩ := wrap_OK C p hC' hp hp'
      obtain ⟨b1, b2⟩ := wrap_OK C q hC' hq hq'
      exact (add_lt_add_iff_left _).2 (Q_lt_of_O_lt hl (hC (x, d) (by simp)).2 a1 b1 a2 b2 (ih hC'))
  intro C; induction C with
  | nil => intro _ _; exact hc
  | cons a C ih =>
    obtain ⟨x, d⟩ := a
    intro hC hcan
    have hC' : OKC lam C := fun r hr => hC r (by simp [hr])
    obtain ⟨c1, c2⟩ := hcan
    refine ⟨?_, ih hC' c2⟩
    have hd := (hC (x, d) (by simp)).2
    obtain ⟨a1, a2⟩ := wrap_OK C p hC' hp hp'
    obtain ⟨b1, b2⟩ := wrap_OK C q hC' hq hq'
    have hlt := Q_lt_of_O_lt hl hd a1 b1 a2 b2 (key C hC')
    by_cases h0 : Q lam ((d, (wrap C p).1) :: (wrap C p).2) = 0
    · exact Or.inl h0
    have hne := (zero_le.trans_lt hlt).ne'
    refine Or.inr ?_
    have oka : ∀ r : G × List (On × G), NF lam r.1 → OK lam r.2 → OK lam ((d, r.1) :: r.2) := by
      intro r h1 h2 t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨hd, h1⟩
      · exact h2 t ht
    obtain ⟨s, -, hs⟩ := Q_pow hl (oka _ a1 a2) h0
    obtain ⟨s', -, hs'⟩ := Q_pow hl (oka _ b1 b2) hne
    have : ω ^ s ∣ ω ^ s' := by
      rw [hs, hs', opow_lt_opow_iff_right one_lt_omega0] at hlt
      exact opow_dvd_opow _ hlt.le
    rw [hs]
    exact this.trans (hs' ▸ (c1.resolve_left hne))

/-- Λ as a value. -/
def LL : G := mon 0 (mon 0 o)
/-- a < Λ as a value, a ≠ 0. -/
def dgt (a : On) : G := c 0 o a o

theorem one_NF : NF lam (mon 0 o) :=
  ⟨trivial, trivial, one_ne_zero, E.one_lt_base hl, trivial, fun h => absurd rfl h, fun b' x' h => by simp [mon] at h⟩
theorem LL_NF' : NF lam LL :=
  ⟨one_NF hl, trivial, one_ne_zero, E.one_lt_base hl, trivial, fun h => absurd rfl h, fun b' x' h => by
    simp only [mon, G.c.injEq] at h; exact h.1.symm.le⟩
omit hl in
theorem W_LL : W lam false LL = ω ^ (lam * ω) := by simp [LL, mon, W, dig, Mo]
omit hl in
theorem dgt_NF {a : On} (h0 : a ≠ 0) (h : a < ω ^ lam) : NF lam (dgt a) :=
  ⟨trivial, trivial, h0, h, trivial, fun h => absurd rfl h, fun b' x' h => by simp [mon] at h⟩
omit hl in
theorem W_dgt (a : On) : W lam true (dgt a) = a ∧ W lam false (dgt a) = ω * a := by
  simp [dgt, W, dig, Mo]

open Classical in
/-- θ̃_d(z) as a value (z > 1). -/
noncomputable def T (lam : On) (d : On) (z : G) : G :=
  if h : ∃ y, NF lam y ∧ 1 < W lam true y ∧ ∀ k, W lam k y = tT lam d (W lam k z) then h.choose else o
theorem T_spec (d : On) {z : G} (hz : NF lam z) (h1 : 1 < W lam true z) :
    NF lam (T lam d z) ∧ 1 < W lam true (T lam d z) ∧ ∀ k, W lam k (T lam d z) = tT lam d (W lam k z) := by
  have h := th_ex hl d hz h1
  unfold T; rw [dif_pos h]; exact h.choose_spec

/-- A special function (Def. 3.60) from the point with value x on; the last value s stands
    for g'(s(g)), i.e. g(s(g)) = s + Λ. -/
noncomputable def real (lam : On) : G → List (On × G) → G × List (On × G)
  | x, [] => (plus lam x LL, [])
  | x, (d, y) :: l => (x, (d, (real lam y l).1) :: (real lam y l).2)
/-- The ordinals α_i of Def. 3.61.1. -/
noncomputable def alp (lam : On) (a : On) : G → List (On × G) → G
  | x, [] => plus lam x (dgt a)
  | x, (d, y) :: l => plus lam x (T lam d (alp lam a y l))

variable {a : On} (ha1 : 1 < a) (ha : a < ω ^ lam)
include ha1 ha

theorem alp_spec : ∀ x l, NF lam x → OK lam l → NF lam (alp lam a x l) ∧ 1 < W lam true (alp lam a x l)
  | x, [], hx, _ => by
    obtain ⟨h1, h2, -⟩ := plus_spec' hl x (dgt a) hx (dgt_NF (zero_lt_one.trans ha1).ne' ha)
    refine ⟨h1, ?_⟩
    simp only [alp]; rw [h2, (W_dgt a).1]; exact ha1.trans_le le_add_self
  | x, (d, y) :: l, hx, h => by
    obtain ⟨i1, i2⟩ := alp_spec y l (h (d, y) (by simp)).2 h.tail
    obtain ⟨t1, t2, t3⟩ := T_spec hl d i1 i2
    obtain ⟨h1, h2, -⟩ := plus_spec' hl x _ hx t1
    refine ⟨h1, ?_⟩
    simp only [alp]; rw [h2]; exact t2.trans_le le_add_self

theorem alp_cons {x d y l} (hx : NF lam x) (h : OK lam ((d, y) :: l)) :
    W lam false (alp lam a x ((d, y) :: l)) = W lam false x + tT lam d (W lam false (alp lam a y l)) := by
  obtain ⟨i1, i2⟩ := alp_spec hl ha1 ha y l (h (d, y) (by simp)).2 h.tail
  obtain ⟨t1, t2, t3⟩ := T_spec hl d i1 i2
  simp only [alp]
  rw [(plus_spec' hl x _ hx t1).2.1, t3]

omit ha1 ha in
theorem real_OK : ∀ x l, NF lam x → OK lam l → NF lam (real lam x l).1 ∧ OK lam (real lam x l).2
  | x, [], hx, _ => ⟨(plus_spec' hl x LL hx (LL_NF' hl)).1, fun p hp => by simp [real] at hp⟩
  | x, (d, y) :: l, hx, h => by
    have p := h (d, y) (by simp)
    obtain ⟨i1, i2⟩ := real_OK y l p.2 h.tail
    refine ⟨hx, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨p.1, i1⟩
    · exact i2 q hq

omit ha1 ha in
theorem Q_ge {d x l} (h0 : O lam x l ≠ 0) : tT lam d (O lam x l) ≤ Q lam ((d, x) :: l) := by
  by_cases hx : x = o
  · subst hx
    have : Q lam l ≠ 0 := by simpa [O, W] using h0
    rw [Q_o this]; simp only [O, W, zero_add]; exact le_rfl
  · rw [Q_c hx]; exact (tT_mono hl d).monotone (Order.lt_add_one_iff.2 le_rfl).le
omit ha1 ha in
theorem tT_ge {d Z : On} (hd : d ≠ 0) : ω ^ (lam * Z) ≤ tT lam d Z := by
  rw [tT_ne lam hd, ← veblen_zero_apply]
  exact (veblen_left_monotone _ zero_le).trans
    ((veblen_right_strictMono _).monotone (mul_le_mul_right (le_tT hl _ _) _))

theorem alp_bound : ∀ x l, NF lam x → OK lam l →
    W lam false (alp lam a x l) + ω ^ (lam * ω) ≤ O lam (real lam x l).1 (real lam x l).2 ∧
    (l ≠ [] → W lam false (alp lam a x l) + ω ^ (lam * ω) < O lam (real lam x l).1 (real lam x l).2)
  | x, [], hx, _ => by
    refine ⟨?_, fun h => absurd rfl h⟩
    simp only [alp, real, O, Q, add_zero]
    rw [(plus_spec' hl _ _ hx (dgt_NF (zero_lt_one.trans ha1).ne' ha)).2.1,
      (plus_spec' hl _ _ hx (LL_NF' hl)).2.1, W_LL, (W_dgt a).2, add_assoc]
    have h1 : ω * a < ω ^ (lam * ω) := by
      refine (E.omega_mul_lt hl ha).trans_le (opow_le_opow_right omega0_pos ?_)
      calc lam = lam * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_right one_lt_omega0.le _
    rw [isPrincipal_add_iff_add_left_eq_self.1 (opow_princ _) _ h1]
  | x, (d, y) :: l, hx, h => by
    have p := h (d, y) (by simp)
    obtain ⟨ih, -⟩ := alp_bound y l p.2 h.tail
    obtain ⟨r1, r2⟩ := real_OK hl y l p.2 h.tail
    set R := real lam y l with hR
    have hZ : ω ^ (lam * ω) ≤ O lam R.1 R.2 := le_add_self.trans ih
    have hpos : 0 < ω ^ (lam * ω) := opow_pos _ omega0_pos
    have hZ0 : O lam R.1 R.2 ≠ 0 := (hpos.trans_le hZ).ne'
    have g := Q_ge hl (d := d) hZ0
    have hq0 : Q lam ((d, R.1) :: R.2) ≠ 0 :=
      ((pos_iff_ne_zero.2 hZ0).trans_le ((le_tT hl d _).trans g)).ne'
    obtain ⟨s, -, hs⟩ := Q_pow hl (l := (d, R.1) :: R.2) (fun q hq => by
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨p.1, r1⟩
      · exact r2 q hq) hq0
    have b1 : tT lam d (W lam false (alp lam a y l)) < ω ^ s := by
      rw [← hs]
      exact (tT_mono hl d ((lt_add_of_pos_right _ hpos).trans_le ih)).trans_le g
    have b2 : ω ^ (lam * ω) < ω ^ s := by
      rw [← hs]
      refine lt_of_lt_of_le ?_ ((tT_ge hl p.1).trans g)
      refine (opow_lt_opow_iff_right one_lt_omega0).2 ((mul_lt_mul_iff_right₀ hl.bot_lt).2 ?_)
      refine lt_of_lt_of_le ?_ hZ
      calc (ω : On) ≤ lam := omega0_le_of_isSuccLimit hl
        _ < lam * ω := by simpa using (mul_lt_mul_iff_right₀ hl.bot_lt).2 one_lt_omega0
        _ ≤ _ := right_le_opow _ one_lt_omega0
    have m : W lam false (alp lam a x ((d, y) :: l)) + ω ^ (lam * ω) <
        O lam (real lam x ((d, y) :: l)).1 (real lam x ((d, y) :: l)).2 := by
      rw [alp_cons hl ha1 ha hx h, add_assoc]
      show _ < W lam false x + Q lam ((d, R.1) :: R.2)
      rw [hs]
      exact (add_lt_add_iff_left _).2 (opow_princ s b1 b2)
    exact ⟨m.le, fun _ => m⟩

/-- **(i) in general**: h_b(g; a) is canonical if g is (g special, b < s(g), 1 < a < Λ). -/
theorem hG_canon {C : List (G × On)} {x : G} {l : List (On × G)} (hC : OKC lam C) (hx : NF lam x)
    (hlo : OK lam l) (hln : l ≠ [])
    (hg : Can lam (wrap C (real lam x l)).1 (wrap C (real lam x l)).2) :
    Can lam (wrap C (plus lam (alp lam a x l) LL, [])).1 (wrap C (plus lam (alp lam a x l) LL, [])).2 := by
  obtain ⟨n1, -⟩ := alp_spec hl ha1 ha x l hx hlo
  obtain ⟨p1, p2, -⟩ := plus_spec' hl _ _ n1 (LL_NF' hl)
  obtain ⟨r1, r2⟩ := real_OK hl x l hx hlo
  refine Can_replace hl (p := (plus lam (alp lam a x l) LL, [])) p1 (fun _ h => by simp at h) r1 r2
    trivial ?_ C hC hg
  simp only [O, Q, add_zero]
  rw [p2, W_LL]
  exact (alp_bound hl ha1 ha x l hx hlo).2 hln

/-- f against g above b0, on a common grid: f ≤ g below some x ∈ supp(g), f <^x g'(x). -/
inductive RelG (lam : On) : G → List (On × G) → G → List (On × G) → Prop
  | last {v fr y} : BelowG lam v fr y → RelG lam v fr y []
  | mid {v fr y l} : y ≠ o → BelowG lam v fr y → RelG lam v fr y l
  | down {v fr y l d v' y'} : W lam true v ≤ W lam true y → RelG lam v' fr y' l →
      RelG lam v ((d, v') :: fr) y ((d, y') :: l)

theorem relG_lt {v fr y l} (h : RelG lam v fr y l) : NF lam v → OK lam fr → NF lam y → OK lam l →
    O lam v fr < W lam false (alp lam a y l) := by
  induction h with
  | last hb =>
    intro hv hf hy _
    simp only [alp]; rw [(plus_spec' hl _ _ hy (dgt_NF (zero_lt_one.trans ha1).ne' ha)).2.1]
    exact (below_ltG hl hb hv hf hy).trans_le le_self_add
  | @mid v fr y l hy0 hb =>
    intro hv hf hy hlo
    have := below_ltG hl hb hv hf hy
    cases l with
    | nil =>
      simp only [alp]; rw [(plus_spec' hl _ _ hy (dgt_NF (zero_lt_one.trans ha1).ne' ha)).2.1]
      exact this.trans_le le_self_add
    | cons p l => obtain ⟨d, y'⟩ := p; rw [alp_cons hl ha1 ha hy hlo]; exact this.trans_le le_self_add
  | @down v fr y l d v' y' hvy _ ih =>
    intro hv hf hy hlo
    have p := hf (d, v') (by simp); have q := hlo (d, y') (by simp)
    have i := ih p.2 hf.tail q.2 hlo.tail
    obtain ⟨n1, n2⟩ := alp_spec hl ha1 ha y' l q.2 hlo.tail
    have i' := (W_lim hl n1 (ne_o_of_W n2)).add_one_lt i
    rw [alp_cons hl ha1 ha hy hlo]
    have h1 : Q lam ((d, v') :: fr) < tT lam d (W lam false (alp lam a y' l)) := by
      have := Q_le hl [] d v' fr p.2 hf.tail (by simp) p.1
      simp only [zs, gsum, List.map_nil, List.nil_append, zero_add] at this
      exact this.trans_lt (tT_mono hl d i')
    have h2 : W lam false v ≤ W lam false y := not_lt.1 fun e =>
      absurd ((W_lt_iff hl hy hv).1 e) (not_lt.2 hvy)
    exact (add_le_add_left h2 _).trans_lt ((add_lt_add_iff_left _).2 h1)

/-- **(ii) in general**: h_{b0}(g; a) ∗ f^{b0+1} is canonical (Lemma 5.7, Case 1.3.2).
    y = g(b0), (d,y')::l = g above b0, (d,v)::fr = f above b0. -/
theorem spliceG_canon {C : List (G × On)} {y y' v : G} {d : On} {l fr : List (On × G)}
    (hC : OKC lam C) (hy : NF lam y) (hlo : OK lam ((d, y') :: l)) (hf : OK lam ((d, v) :: fr))
    (hg : Can lam (wrap C (real lam y ((d, y') :: l))).1 (wrap C (real lam y ((d, y') :: l))).2)
    (hfc : Can lam v fr) (hr : RelG lam v fr y' l) :
    Can lam (wrap C (alp lam a y ((d, y') :: l), (d, v) :: fr)).1
      (wrap C (alp lam a y ((d, y') :: l), (d, v) :: fr)).2 := by
  have p := hlo (d, y') (by simp); have q := hf (d, v) (by simp)
  obtain ⟨n1, n2⟩ := alp_spec hl ha1 ha y' l p.2 hlo.tail
  obtain ⟨m1, -⟩ := alp_spec hl ha1 ha y _ hy hlo
  obtain ⟨r1, r2⟩ := real_OK hl y _ hy hlo
  obtain ⟨r1', r2'⟩ := real_OK hl y' l p.2 hlo.tail
  set R := real lam y' l with hR
  have i := (W_lim hl n1 (ne_o_of_W n2)).add_one_lt
    (relG_lt hl ha1 ha hr q.2 hf.tail p.2 hlo.tail)
  have hQf : Q lam ((d, v) :: fr) < tT lam d (W lam false (alp lam a y' l)) := by
    have := Q_le hl [] d v fr q.2 hf.tail (by simp) q.1
    simp only [zs, gsum, List.map_nil, List.nil_append, zero_add] at this
    exact this.trans_lt (tT_mono hl d i)
  obtain ⟨hb, -⟩ := alp_bound hl ha1 ha y' l p.2 hlo.tail
  have hlt : W lam false (alp lam a y' l) < O lam R.1 R.2 :=
    (lt_add_of_pos_right _ (opow_pos _ omega0_pos)).trans_le hb
  have hZ0 := (zero_le.trans_lt hlt).ne'
  have hQm : tT lam d (W lam false (alp lam a y' l)) < Q lam ((d, R.1) :: R.2) :=
    (tT_mono hl d hlt).trans_le (Q_ge hl hZ0)
  have okR : OK lam ((d, R.1) :: R.2) := r2
  have hQm0 := (zero_le.trans_lt hQm).ne'
  have hyc : Q lam ((d, R.1) :: R.2) ∣ W lam false y := by
    have : ∀ C : List (G × On), Can lam (wrap C (real lam y ((d, y') :: l))).1
        (wrap C (real lam y ((d, y') :: l))).2 →
        (Q lam ((d, R.1) :: R.2) = 0 ∨ Q lam ((d, R.1) :: R.2) ∣ W lam false y) := by
      intro C; induction C with
      | nil => intro h; exact h.1
      | cons a C ih => intro h; exact ih h.2
    exact (this C hg).resolve_left hQm0
  obtain ⟨s', -, hs'⟩ := Q_pow hl okR hQm0
  have i0 : 1 < W lam false (alp lam a y' l) := one_lt_Wf hl n1 (ne_o_of_W n2)
  obtain ⟨e', he'⟩ : ∃ e : On, tT lam d (W lam false (alp lam a y' l)) = ω ^ e := by
    rw [tT_ne lam q.1]
    obtain ⟨c, hc⟩ := veblen_mem_range_opow (log ω d) (lam * tT lam (d - ω ^ log ω d) (W lam false (alp lam a y' l)))
    exact ⟨c, hc.symm⟩
  refine Can_replace hl (p := (alp lam a y ((d, y') :: l), (d, v) :: fr)) m1 hf r1 r2 ⟨?_, hfc⟩ ?_ C hC hg
  · by_cases h0 : Q lam ((d, v) :: fr) = 0
    · exact Or.inl h0
    refine Or.inr ?_
    obtain ⟨s, -, hs⟩ := Q_pow hl hf h0
    rw [alp_cons hl ha1 ha hy hlo]
    refine dvd_add ?_ ?_
    · refine dvd_trans ?_ hyc
      rw [hs, hs']
      have := hQf.trans hQm
      rw [hs, hs', opow_lt_opow_iff_right one_lt_omega0] at this
      exact opow_dvd_opow _ this.le
    · rw [hs, he']
      rw [hs, he', opow_lt_opow_iff_right one_lt_omega0] at hQf
      exact opow_dvd_opow _ hQf.le
  · show W lam false (alp lam a y ((d, y') :: l)) + _ < W lam false y + Q lam ((d, R.1) :: R.2)
    rw [alp_cons hl ha1 ha hy hlo, add_assoc]
    refine (add_lt_add_iff_left _).2 ?_
    have g2 := hQf.trans hQm
    rw [hs'] at hQm g2 ⊢
    exact opow_princ s' hQm g2

end Z2Consistency.Fix

namespace Z2Consistency.Fix
open Ordinal G
variable {lam : On} (hl : Order.IsSuccLimit lam)

/-! ### Link with the linear order `(sysG lam hl).CF` of Fix/Order -/

open Classical in
/-- Remove zero values, adding up gaps: the graph of the function on its support. -/
noncomputable def strip (lam : On) : On → (l : List (On × G)) → OK lam l → List (On × Vl lam)
  | _, [], _ => []
  | g0, (d, x) :: l, h =>
      if x = o then strip lam (g0 + d) l h.tail
      else (g0 + d, ⟨x, (h (d, x) (by simp)).2⟩) :: strip lam 0 l h.tail

/-- Q for lists over `Vl`. -/
noncomputable def QZ (r : List (On × Vl lam)) : On :=
  match r with
  | [] => 0
  | (d, y) :: r => tT lam d ((sysG lam hl).Z y r + 1)
theorem Z_eq (x : Vl lam) (r) : (sysG lam hl).Z x r = W lam false x.1 + QZ hl r := by
  cases r with
  | nil => simp [Sys.Z, QZ, sysG]
  | cons p r => rfl

theorem strip_Q : ∀ (l : List (On × G)) (h : OK lam l) (g0 : On),
    (Q lam l = 0 → strip lam g0 l h = []) ∧
    (Q lam l ≠ 0 → QZ hl (strip lam g0 l h) = tT lam g0 (Q lam l))
  | [], _, _ => ⟨fun _ => rfl, fun h => absurd rfl h⟩
  | (d, x) :: l, h, g0 => by
    have hp := h (d, x) (by simp)
    by_cases hx : x = o
    · subst hx
      obtain ⟨i1, i2⟩ := strip_Q l h.tail (g0 + d)
      by_cases h0 : Q lam l = 0
      · exact ⟨fun _ => by simp only [strip, ite_true]; exact i1 h0, fun h' => absurd (Q_o0 h0) h'⟩
      · have h1 : 1 < Q lam l := by
          obtain ⟨d', ζ, -, hζ, e⟩ := (Q_form hl l h.tail).resolve_left h0
          rw [e]; exact (two_le hl hζ).trans_le (le_tT hl _ _)
        refine ⟨fun h' => ?_, fun _ => ?_⟩
        · rw [Q_o h0] at h'
          exact absurd h' ((pos_iff_ne_zero.2 h0).trans_le (le_tT hl _ _)).ne'
        · simp only [strip, ite_true]
          rw [i2 h0, Q_o h0, tT_comp hl h1 _ g0]
    · have hO := two_le hl (O_ne hl (l := l) hp.2 hx)
      have e : QZ hl (strip lam 0 l h.tail) = Q lam l := by
        obtain ⟨i1, i2⟩ := strip_Q l h.tail 0
        by_cases h0 : Q lam l = 0
        · rw [i1 h0, h0]; rfl
        · rw [i2 h0, tT_zero]
      refine ⟨fun h' => ?_, fun _ => ?_⟩
      · rw [Q_c hx] at h'
        exact absurd h' ((zero_lt_one.trans hO).trans_le (le_tT hl _ _)).ne'
      · simp only [strip, hx, ite_false]
        rw [Q_c hx, ← tT_comp hl hO]
        show tT lam (g0 + d) ((sysG lam hl).Z _ _ + 1) = _
        have e3 := Z_eq hl ⟨x, hp.2⟩ (strip lam 0 l h.tail)
        rw [e] at e3
        exact congrArg (fun z => tT lam (g0 + d) (z + 1)) e3

theorem strip_Z {x : G} (hx : NF lam x) {l} (h : OK lam l) :
    (sysG lam hl).Z ⟨x, hx⟩ (strip lam 0 l h) = O lam x l := by
  refine (Z_eq hl ⟨x, hx⟩ (strip lam 0 l h)).trans ?_
  obtain ⟨i1, i2⟩ := strip_Q hl l h 0
  by_cases h0 : Q lam l = 0
  · rw [i1 h0]; simp [QZ, O, h0]
  · rw [i2 h0, tT_zero]; rfl

theorem strip_Canon : ∀ (l : List (On × G)) (h : OK lam l) {x : G} (hx : NF lam x) (g0 : On) (z : Vl lam),
    Can lam x l → (QZ hl (strip lam g0 l h) = 0 ∨ QZ hl (strip lam g0 l h) ∣ W lam false z.1) →
    (sysG lam hl).Canon z (strip lam g0 l h)
  | [], _, _, _, _, _, _, _ => trivial
  | (d, y) :: l, h, x, hx, g0, z, hcan, hz => by
    have hp := h (d, y) (by simp)
    by_cases hy : y = o
    · subst hy
      simp only [strip, ite_true] at hz ⊢
      exact strip_Canon l h.tail hp.2 (g0 + d) z hcan.2 hz
    · simp only [strip, hy, ite_false] at hz ⊢
      have hd : g0 + d ≠ 0 := fun e => hp.1 (le_antisymm (e ▸ le_add_self) zero_le)
      have hO := two_le hl ((sysG lam hl).Z_ne (y := ⟨y, hp.2⟩)
        (fun e => hy (congrArg Subtype.val e)) (strip lam 0 l h.tail))
      refine ⟨hd, fun e => hy (congrArg Subtype.val e), ?_, ?_⟩
      · exact hz.resolve_left ((zero_lt_one.trans hO).trans_le (le_tT hl _ _)).ne'
      · refine strip_Canon l h.tail hp.2 0 _ hcan.2 ?_
        have e : QZ hl (strip lam 0 l h.tail) = Q lam l := by
          obtain ⟨i1, i2⟩ := strip_Q hl l h.tail 0
          by_cases h0 : Q lam l = 0
          · rw [i1 h0, h0]; rfl
          · rw [i2 h0, tT_zero]
        rw [e]
        cases l with
        | nil => exact Or.inl rfl
        | cons q l => exact hcan.2.1

/-- The element of the ordered set of canonical functions given by (x, l). -/
noncomputable def toCF {x : G} {l} (hx : NF lam x) (h : OK lam l) (hc : Can lam x l) : (sysG lam hl).CF :=
  ⟨(⟨x, hx⟩, strip lam 0 l h), strip_Canon hl l h hx 0 ⟨x, hx⟩ hc (by
    obtain ⟨i1, i2⟩ := strip_Q hl l h 0
    by_cases h0 : Q lam l = 0
    · rw [i1 h0]; exact Or.inl rfl
    · rw [i2 h0, tT_zero]
      cases l with
      | nil => exact absurd rfl h0
      | cons q l => exact hc.1)⟩

/-- **Lemma 6.2 in the repaired linear order**: every step of Def. 3.31.6 between canonical
    functions goes down. -/
theorem lemma62 (hsc : SCr lam) {x y : G} {l m} (hx : NF lam x) (hy : NF lam y)
    (hlo : OK lam l) (hm : OK lam m) (cx : Can lam x l) (cy : Can lam y m) (h : StepG lam x l y m) :
    toCF hl hx hlo cx < toCF hl hy hm cy := by
  have e1 : (sysG lam hl).oF (toCF hl hx hlo cx) = O lam x l := strip_Z hl hx hlo
  have e2 : (sysG lam hl).oF (toCF hl hy hm cy) = O lam y m := strip_Z hl hy hm
  show (sysG lam hl).oF _ < (sysG lam hl).oF _
  rw [e1, e2]
  exact stepG_lt hl hsc h hx hy hlo hm

/-- The repaired order on all canonical finite functions (values < Γ(Λ), arbitrary supports)
    is a well-order. -/
theorem repaired_order_wf_general : WellFounded (fun f g : (sysG lam hl).CF => f < g) :=
  (sysG lam hl).CF_wf

/-- The hypotheses on Λ are satisfiable: Λ = Γ_0. -/
theorem exists_lam : ∃ lam : On, Order.IsSuccLimit lam ∧ SCr lam := by
  have h0 : veblen (gamma 0) 0 = (gamma 0 : On) := veblen_gamma_zero 0
  have hs : SCr (gamma 0) := by
    intro k hk
    conv_lhs => rw [← h0, veblen_veblen_of_lt hk]
    exact h0
  refine ⟨gamma 0, ?_, hs⟩
  have h1 : ω ^ (gamma 0 : On) = gamma 0 := by
    have := hs 0 (gamma_pos (o := 0)); rwa [veblen_zero_apply] at this
  rw [← h1]
  exact isSuccLimit_opow_left isSuccLimit_omega0 (gamma_pos (o := 0)).ne'

#print axioms exists_lam
#print axioms lemma62
#print axioms repaired_order_wf_general
#print axioms hG_canon
#print axioms spliceG_canon
end Z2Consistency.Fix
