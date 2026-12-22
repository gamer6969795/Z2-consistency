/-
  Fix/Step.lean
  =============
  Part 3: Lemma 6.2 for the repaired order.  If f arises from g by one step of
  Def. 3.31.6, then o(f) < o(g).

  Here a finite function is the list of its values at 0,1,2,… (zeros allowed);
  `P l` is the term that the part l contributes one place to the left, and
  `ZD (x :: l) = A x + P l`.  `ZD_expand` identifies this with `Sys.Z` of Fix/Order.
-/
import Z2Consistency.Fix.Exponents

namespace Z2Consistency.Fix
open Ordinal E
set_option linter.all false

variable {lam : On}

local notation "A" => V lam false

open Classical in
noncomputable def P (lam : On) : List E → On
  | [] => 0
  | x :: l => if x = o then (if P lam l = 0 then 0 else (ω ^ lam) ^ P lam l)
              else (ω ^ lam) ^ (V lam false x + P lam l + 1)
noncomputable def ZD (lam : On) : List E → On
  | [] => 0
  | x :: l => V lam false x + P lam l

variable (hl : Order.IsSuccLimit lam)
include hl

theorem pwlt {a b : On} (h : a < b) : (ω ^ lam) ^ a < (ω ^ lam) ^ b :=
  (opow_lt_opow_iff_right (one_lt_base hl)).2 h
theorem pwle {a b : On} (h : a ≤ b) : (ω ^ lam) ^ a ≤ (ω ^ lam) ^ b :=
  opow_le_opow_right (zero_lt_one.trans (one_lt_base hl)) h
omit hl in
theorem pw_princ (u : On) : IsPrincipal (· + ·) ((ω ^ lam) ^ u) := by
  rw [← opow_mul]; exact isPrincipal_add_omega0_opow _

/-- P l is 0 or Λ^u with u > 0. -/
theorem P_form : ∀ l, P lam l = 0 ∨ ∃ u : On, u ≠ 0 ∧ P lam l = (ω ^ lam) ^ u
  | [] => Or.inl rfl
  | x :: l => by
    unfold P
    split_ifs with h1 h2
    · exact Or.inl rfl
    · exact Or.inr ⟨_, h2, rfl⟩
    · exact Or.inr ⟨_, by simp, rfl⟩

theorem lim_pw {u : On} (hu : u ≠ 0) : Order.IsSuccLimit ((ω ^ lam) ^ u) := by
  rw [← opow_mul]
  exact isSuccLimit_opow_left isSuccLimit_omega0 (mul_ne_zero hl.bot_lt.ne' hu)

theorem add_lt_pw {x y a u : On} (h1 : x < y + (ω ^ lam) ^ u) (h2 : a < (ω ^ lam) ^ u) :
    x + a < y + (ω ^ lam) ^ u := by
  rcases lt_or_ge x y with h | h
  · exact (add_le_add_left h.le a).trans_lt ((add_lt_add_iff_left _).2 h2)
  · obtain ⟨r, rfl⟩ := exists_add_of_le h
    rw [add_assoc]
    exact (add_lt_add_iff_left _).2 (pw_princ u ((add_lt_add_iff_left _).1 h1) h2)

/-- Z strictly smaller ⇒ contribution to the left strictly smaller. -/
theorem P_lt_of_ZD_lt {l m : List E} (hm : m ≠ []) (h : ZD lam l < ZD lam m) :
    P lam l < P lam m := by
  cases m with
  | nil => exact absurd rfl hm
  | cons y m =>
    have big : P lam (y :: m) ≠ 0 := by
      intro h0
      unfold P at h0
      split_ifs at h0 with h1 h2
      · subst h1; simp [ZD, V, h2] at h
      · exact (base_pos hl _).ne' h0
      · exact (base_pos hl _).ne' h0
    cases l with
    | nil => exact pos_iff_ne_zero.2 big
    | cons x l =>
      simp only [ZD] at h
      have bp : ∀ z : On, 0 < (ω ^ lam) ^ z := fun z => base_pos hl z
      by_cases hy : y = o
      · subst hy
        have hPm : P lam m ≠ 0 := by
          intro h0; rw [h0] at h; simp [V] at h
        have hr : P lam (o :: m) = (ω ^ lam) ^ P lam m := by simp [P, hPm]
        rw [hr]
        simp only [V, zero_add] at h
        by_cases hx : x = o
        · subst hx
          simp only [V, zero_add] at h
          by_cases h0 : P lam l = 0
          · have e : P lam (o :: l) = 0 := by simp [P, h0]
            rw [e]; exact bp _
          · simp only [P, h0, if_true, if_false]; exact pwlt hl h
        · simp only [P, hx, if_false]
          apply pwlt hl
          rcases P_form hl m with h0 | ⟨u, hu, e⟩
          · exact absurd h0 hPm
          · rw [e] at h ⊢; exact (lim_pw hl hu).add_one_lt h
      · have hr : P lam (y :: m) = (ω ^ lam) ^ (V lam false y + P lam m + 1) := by simp [P, hy]
        rw [hr]
        by_cases hx : x = o
        · subst hx
          by_cases h0 : P lam l = 0
          · have e : P lam (o :: l) = 0 := by simp [P, h0]
            rw [e]; exact bp _
          · simp only [P, h0, if_true, if_false]
            apply pwlt hl
            simp only [V, zero_add] at h
            exact h.trans (Order.lt_add_one_iff.2 le_rfl)
        · simp only [P, hx, if_false]
          exact pwlt hl (by simpa [← Order.succ_eq_add_one] using h)

/-! ### L1: the condition f(c) < g(c) + θ̃_k(g(d))·ω -/

/-- If ⟦x⟧ < ⟦y⟧ + Λ^⟦e⟧·n then A x < A y + Λ^u for every u > A e. -/
theorem L1 {e : E} (he : NF lam e) {u : On} (hu : V lam false e < u) {n : On}
    (hn : n < ω ^ lam) : ∀ (y x : E), NF lam x → NF lam y →
    V lam true x < V lam true y + (ω ^ lam) ^ V lam true e * n →
    V lam false x < V lam false y + (ω ^ lam) ^ u := by
  -- a term whose leading exponent is ≤ e is below Λ^u
  have small : ∀ {a l r}, NF lam (c a l r) → ¬ Lt e a → V lam false (c a l r) < (ω ^ lam) ^ u := by
    intro a l r h hea
    have ha := h.1
    have hle : V lam false a < u := by
      rcases tri e a with h' | rfl | h'
      · exact absurd h' hea
      · exact hu
      · exact ((V_lt_iff hl false ha he).2 h').trans hu
    have b := bound (k := false) hl (n := size r + size a)
      (fun a b _ => V_mono hl false _ a b (Nat.lt_succ_self _)) r a le_rfl h.2.2.2.1 ha h.2.2.2.2
    calc V lam false (c a l r) < (ω ^ lam) ^ V lam false a * dg false a l + (ω ^ lam) ^ V lam false a :=
          (add_lt_add_iff_left _).2 b
      _ = (ω ^ lam) ^ V lam false a * (dg false a l + 1) := by rw [mul_add, mul_one]
      _ ≤ (ω ^ lam) ^ V lam false a * ω ^ lam :=
          mul_le_mul_right (Order.add_one_le_of_lt (dg_lt hl h.2.2.1)) _
      _ = (ω ^ lam) ^ (V lam false a + 1) := by rw [opow_add, opow_one]
      _ ≤ _ := pwle hl (Order.add_one_le_of_lt hle)
  -- Λ^e·n < Λ^a when e < a
  have tn : ∀ {a}, NF lam a → Lt e a → (ω ^ lam) ^ V lam true e * n < (ω ^ lam) ^ V lam true a := by
    intro a ha h
    calc _ < (ω ^ lam) ^ V lam true e * ω ^ lam := (mul_lt_mul_iff_right₀ (base_pos hl _)).2 hn
      _ = (ω ^ lam) ^ (V lam true e + 1) := by rw [opow_add, opow_one]
      _ ≤ _ := pwle hl (Order.add_one_le_of_lt ((V_lt_iff hl true he ha).2 h))
  have bd : ∀ {r a}, NF lam r → NF lam a → HeadLt r a → V lam true r < (ω ^ lam) ^ V lam true a :=
    fun {r a} hr ha h => bound (k := true) hl (n := size r + size a)
      (fun a b _ => V_mono hl true _ a b (Nat.lt_succ_self _)) r a le_rfl hr ha h
  have lead : ∀ {a l r}, NF lam (c a l r) → (ω ^ lam) ^ V lam true a ≤ V lam true (c a l r) := by
    intro a l r h
    refine le_trans ?_ le_self_add
    calc _ = (ω ^ lam) ^ V lam true a * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_right (Order.one_le_iff_pos.2 (dg_pos h.2.1)) _
  intro y
  induction y with
  | o =>
    intro x hx _ h
    cases x with
    | o => simpa [V] using base_pos hl u
    | c a l r =>
      simp only [V, zero_add]
      refine small hx (fun hea => ?_)
      simp only [V, zero_add] at h
      exact absurd (h.trans (tn hx.1 hea)) (not_lt.2 (lead hx))
  | c b m s _ ih =>
    intro x hx hy h
    cases x with
    | o => exact zero_le.trans_lt ((base_pos hl u).trans_le le_add_self)
    | c a l r =>
      rcases tri a b with hab | rfl | hab
      · exact ((V_lt_iff hl false hx hy).2 (Or.inl hab)).trans_le le_self_add
      · rcases lt_trichotomy l m with hlm | rfl | hlm
        · exact ((V_lt_iff hl false hx hy).2 (Or.inr ⟨rfl, Or.inl hlm⟩)).trans_le le_self_add
        · simp only [V, add_assoc] at h ⊢
          exact (add_lt_add_iff_left _).2 (ih r hx.2.2.2.1 hy.2.2.2.1 ((add_lt_add_iff_left _).1 h))
        · refine (small hx (fun hea => ?_)).trans_le le_add_self
          have h1 := pw_princ (lam := lam) (V lam true a) (bd hy.2.2.2.1 hx.1 hy.2.2.2.2) (tn hx.1 hea)
          have : V lam true (c a m s) + (ω ^ lam) ^ V lam true e * n ≤ V lam true (c a l r) := by
            simp only [V, add_assoc]
            calc _ ≤ (ω ^ lam) ^ V lam true a * dg true a m + (ω ^ lam) ^ V lam true a :=
                  (add_le_add_iff_left _).2 h1.le
              _ = (ω ^ lam) ^ V lam true a * (dg true a m + 1) := by rw [mul_add, mul_one]
              _ ≤ (ω ^ lam) ^ V lam true a * dg true a l :=
                  mul_le_mul_right (Order.add_one_le_of_lt (dg_mono hlm)) _
              _ ≤ _ := le_self_add
          exact absurd h (not_lt.2 this)
      · refine (small hx (fun hea => ?_)).trans_le le_add_self
        have h1 := pw_princ (lam := lam) (V lam true a) (bd hy hx.1 hab) (tn hx.1 hea)
        exact absurd h (not_lt.2 (h1.le.trans (lead hx)))

/-! ### L2: the relation f <^d_Λ ξ (Def. 3.4.2) -/

omit hl in
/-- Exponent of tl(ξ). -/
def _root_.Z2Consistency.Fix.E.lastExp : E → E
  | o => o
  | c x _ o => x
  | c _ _ r => lastExp r
/-- Segments (Def. 3.2.1), non-empty. -/
def _root_.Z2Consistency.Fix.E.Seg : E → E → Prop
  | c x n o, c y m _ => x = y ∧ n = m
  | c x n μ, c y m r => x = y ∧ n = m ∧ Seg μ r
  | _, _ => False
/-- θ̃_{-(k+1)}(Λ^e) (Def. 3.2.2). -/
def _root_.Z2Consistency.Fix.E.sh : ℕ → E → E
  | 0, e => e
  | _+1, o => o
  | k+1, c a _ _ => sh k a

omit hl in
theorem sh_NF : ∀ k e, NF lam e → NF lam (sh k e)
  | 0, e, h => h
  | _+1, o, _ => trivial
  | k+1, c a _ _, h => sh_NF k a h.1

omit hl in
theorem lastExp_NF : ∀ e, NF lam e → NF lam (lastExp e)
  | o, _ => trivial
  | c x _ o, h => h.1
  | c _ _ (c y m r), h => lastExp_NF (c y m r) h.2.2.2.1

theorem seg_le : ∀ μ ξ, Seg μ ξ → NF lam ξ → NF lam μ ∧ V lam false μ ≤ V lam false ξ ∧
    ∀ x, HeadLt ξ x → HeadLt μ x
  | c x n o, c y m r, h, hξ => by
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨hξ.1, hξ.2.1, hξ.2.2.1, trivial, trivial⟩, by simp [V], fun _ h => h⟩
  | c x n (c a l s), c y m r, h, hξ => by
    obtain ⟨rfl, rfl, hs⟩ := h
    obtain ⟨h1, h2, h3⟩ := seg_le _ _ hs hξ.2.2.2.1
    exact ⟨⟨hξ.1, hξ.2.1, hξ.2.2.1, h1, h3 _ hξ.2.2.2.2⟩, (add_le_add_iff_left _).2 h2, fun _ h => h⟩

/-- Room below a segment: x < μ, u < A(exponent of tl μ) ⇒ A x + Λ^u < A μ. -/
theorem room {u : On} : ∀ (μ x : E), NF lam μ → NF lam x → Lt x μ →
    u < V lam false (lastExp μ) → V lam false x + (ω ^ lam) ^ u < V lam false μ
  | o, x, _, _, h, _ => by cases x <;> exact h.elim
  | c b m s, x, hμ, hx, h, hu => by
    have bd : ∀ {r a}, NF lam r → NF lam a → HeadLt r a → V lam false r < (ω ^ lam) ^ V lam false a :=
      fun {r a} hr ha h => bound (k := false) hl (n := size r + size a)
        (fun a b _ => V_mono hl false _ a b (Nat.lt_succ_self _)) r a le_rfl hr ha h
    have lead : (ω ^ lam) ^ V lam false b ≤ V lam false (c b m s) := by
      refine le_trans ?_ le_self_add
      calc _ = (ω ^ lam) ^ V lam false b * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_right (Order.one_le_iff_pos.2 (dg_pos hμ.2.1)) _
    -- Λ^u is below Λ^(A b), and the tail case
    have hs : (s = o ∧ u < V lam false b) ∨ (s ≠ o ∧ u < V lam false (lastExp s)) := by
      cases s with
      | o => exact Or.inl ⟨rfl, hu⟩
      | c => exact Or.inr ⟨by simp, hu⟩
    have hPu : (ω ^ lam) ^ u < (ω ^ lam) ^ V lam false b := by
      rcases hs with ⟨rfl, h'⟩ | ⟨h0, h'⟩
      · exact pwlt hl h'
      · have : Lt o s := by cases s with
          | o => exact absurd rfl h0
          | c => trivial
        have := room s o hμ.2.2.2.1 trivial this h'
        simp only [V, zero_add] at this
        exact this.trans (bd hμ.2.2.2.1 hμ.1 hμ.2.2.2.2)
    cases x with
    | o => simpa [V] using hPu.trans_le lead
    | c a l r =>
      rcases h with h | ⟨rfl, h | ⟨rfl, h⟩⟩
      · exact (pw_princ _ (bd hx hμ.1 h) hPu).trans_le lead
      · have h1 := pw_princ (lam := lam) _ (bd hx.2.2.2.1 hx.1 hx.2.2.2.2) hPu
        simp only [V, add_assoc]
        calc _ < (ω ^ lam) ^ V lam false a * dg false a l + (ω ^ lam) ^ V lam false a :=
              (add_lt_add_iff_left _).2 h1
          _ = (ω ^ lam) ^ V lam false a * (dg false a l + 1) := by rw [mul_add, mul_one]
          _ ≤ (ω ^ lam) ^ V lam false a * dg false a m :=
              mul_le_mul_right (Order.add_one_le_of_lt (dg_mono h)) _
          _ ≤ _ := le_self_add
      · have h0 : s ≠ o := by rintro rfl; cases r <;> exact h.elim
        rcases hs with ⟨h', -⟩ | ⟨-, h'⟩
        · exact absurd h' h0
        · simp only [V, add_assoc]
          exact (add_lt_add_iff_left _).2 (room s r hμ.2.2.2.1 hx.2.2.2.1 h h')

/-- A ξ is a limit for ξ ≠ 0. -/
theorem A_lim {ξ : E} (h : NF lam ξ) (h0 : ξ ≠ o) {z : On} (hz : z < V lam false ξ) :
    z + 1 < V lam false ξ := by
  obtain ⟨y, j, hy, -, -, hjo, q, hq⟩ := last_A hl ξ h h0
  have hs : lam * V lam false y + j ≠ 0 := by
    intro e
    have h1 : lam * V lam false y = 0 := le_antisymm (e ▸ le_self_add) zero_le
    have h2 : j = 0 := le_antisymm (e ▸ le_add_self) zero_le
    have : V lam false y = V lam false o := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h hl.bot_lt.ne'
      · exact h
    exact hjo (V_inj hl false hy (b := o) trivial this) h2
  have l : Order.IsSuccLimit (V lam false ξ) := by
    rw [hq, mul_add, mul_one]
    exact isSuccLimit_add _ (isSuccLimit_opow_left isSuccLimit_omega0 hs)
  exact l.add_one_lt hz

theorem th_sh : ∀ k e, NF lam e → sh k e ≠ o → th lam k (V lam false (sh k e)) ≤ V lam false e
  | 0, e, _, _ => le_rfl
  | _+1, o, _, h => absurd rfl h
  | k+1, c a n r, h, h0 => by
    have := th_sh k a h.1 h0
    simp only [th, Function.iterate_succ_apply'] at this ⊢
    refine (pwle hl this).trans (le_trans ?_ le_self_add)
    calc _ = (ω ^ lam) ^ V lam false a * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_right (Order.one_le_iff_pos.2 (dg_pos h.2.1)) _

/-- P of k zeros followed by a non-zero value. -/
theorem P_zeros {w : E} (hw : w ≠ o) (t : List E) : ∀ k,
    P lam (List.replicate k o ++ w :: t) = th lam (k + 1) (ZD lam (w :: t) + 1)
  | 0 => by simp [P, hw, ZD, th]
  | k+1 => by
    have ih := P_zeros hw t k
    have h0 : P lam (List.replicate k o ++ w :: t) ≠ 0 := by
      rw [ih, th, Function.iterate_succ_apply']; exact (base_pos hl _).ne'
    rw [List.replicate_succ, List.cons_append]
    simp only [P, h0, if_true, if_false]
    rw [ih, th, th, ← Function.iterate_succ_apply' (f := fun z => (ω ^ lam) ^ z)]
theorem P_allzero : ∀ k, P lam (List.replicate k o) = 0
  | 0 => rfl
  | k+1 => by simp [List.replicate_succ, P, P_allzero k]

/-- f <^d_Λ ξ (Def. 3.4.2) for f with values v, l from d on. -/
inductive Below : E → List E → E → Prop
  | last {v ξ k} : Lt v ξ → Below v (List.replicate k o) ξ
  | next {v ξ μ y k l} : y ≠ o → Seg μ ξ → Lt v μ → Below y l (sh k (lastExp μ)) →
      Below v (List.replicate k o ++ y :: l) ξ

theorem below_lt {v l ξ} (h : Below v l ξ) : NF lam v → (∀ x ∈ l, NF lam x) → NF lam ξ →
    ZD lam (v :: l) < V lam false ξ := by
  induction h with
  | last h =>
    intro hv _ hξ
    simp only [ZD, P_allzero hl, add_zero]
    exact (V_lt_iff hl false hv hξ).2 h
  | @next v ξ μ y k l hy hseg hlt _ ih =>
    intro hv hall hξ
    obtain ⟨hμ, hle, -⟩ := seg_le hl μ ξ hseg hξ
    have hnf := lastExp_NF μ hμ
    have hsh := sh_NF k _ hnf
    have h1 := ih (hall y (by simp)) (fun x hx => hall x (by simp [hx])) hsh
    have h0 : sh k (lastExp μ) ≠ o := by
      intro e; rw [e] at h1; exact absurd h1 (by simp [V])
    have h2 := A_lim hl hsh h0 h1
    have h3 : th lam k (ZD lam (y :: l) + 1) < V lam false (lastExp μ) :=
      (th_mono hl k h2).trans_le (th_sh hl k _ hnf h0)
    have := room hl μ v hμ hv hlt h3
    simp only [ZD]
    rw [P_zeros hl hy, th, Function.iterate_succ_apply']
    exact this.trans_le hle

/-! ### Lemma 6.2 -/

/-- One step of Def. 3.31.6, on value lists (f on the left, g on the right).
    `here`: at c, with d = c+k+1 ∈ supp g and nothing between:
        f(c) < g(c) + θ̃_{d-c}(g(d))·ω   (as: < g(c) + Λ^e·n, Λ^e = θ̃_{d-c}(g(d)), some n < ω)
        and f <^d g(d).
    `down`: at the points below c, f ≤ g. -/
inductive Step (lam : On) : List E → List E → Prop
  | here {x y w v : E} {k n : ℕ} {l t : List E} : w ≠ o →
      V lam true x < V lam true y + th lam (k + 1) (V lam true w) * n →
      Below v l w →
      Step lam (x :: (List.replicate k o ++ v :: l)) (y :: (List.replicate k o ++ w :: t))
  | down {x y l m} : (x = y ∨ Lt x y) → Step lam l m → Step lam (x :: l) (y :: m)

/-- θ̃_k(w) as a term. -/
def tower : ℕ → E → E
  | 0, w => w
  | k+1, w => c (tower k w) 1 o
theorem tower_NF {w} (hw : NF lam w) : ∀ k, NF lam (tower k w)
  | 0 => hw
  | k+1 => ⟨tower_NF hw k, one_ne_zero, one_lt_base hl, trivial, trivial⟩
omit hl in
theorem tower_ne {w} (h0 : w ≠ o) : ∀ k, tower k w ≠ o
  | 0 => h0
  | k+1 => by simp [tower]
omit hl in
theorem V_tower {w} (h0 : w ≠ o) (b : Bool) : ∀ k, V lam b (tower k w) = th lam k (V lam b w)
  | 0 => rfl
  | k+1 => by
    have := V_tower h0 b k
    rw [th, Function.iterate_succ_apply']
    have hd : dg b (tower k w) 1 = 1 := by
      cases h : tower k w with
      | o => exact absurd h (tower_ne h0 k)
      | c => rfl
    simp only [tower, V, hd, mul_one, add_zero, this]; rfl

theorem P_le_th (v : E) (l : List E) : ∀ k,
    P lam (List.replicate k o ++ v :: l) ≤ th lam (k + 1) (ZD lam (v :: l) + 1) := by
  by_cases hv : v = o
  · subst hv
    intro k
    induction k with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, P, if_true, ZD, V, zero_add, th,
        Function.iterate_one]
      split_ifs
      · exact zero_le
      · exact pwle hl (Order.le_succ _ |>.trans (le_of_eq (Order.succ_eq_add_one _)))
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append]
      simp only [P, if_true]
      split_ifs
      · exact zero_le
      · rw [th, Function.iterate_succ_apply']; exact pwle hl ih
  · intro k; exact (P_zeros hl hv l k).le

/-- **Lemma 6.2 for the repaired order**: every step of Def. 3.31.6 lowers o. -/
theorem step_lt {f g : List E} (h : Step lam f g) :
    (∀ x ∈ f, NF lam x) → (∀ x ∈ g, NF lam x) → ZD lam f < ZD lam g := by
  induction h with
  | @here x y w v k n l t hw hx hb =>
    intro hf hg
    have hxN := hf x (by simp); have hyN := hg y (by simp)
    have hwN := hg w (by simp); have hvN := hf v (by simp)
    have h1 := below_lt hl hb hvN (fun z hz => hf z (by simp [hz])) hwN
    have h2 : ZD lam (v :: l) < ZD lam (w :: t) := h1.trans_le le_self_add
    simp only [ZD]
    rw [P_zeros hl hw t k, th, Function.iterate_succ_apply']
    apply add_lt_pw hl
    · refine L1 hl (e := tower k w) (tower_NF hl hwN k) (u := _) ?_ (n := (n : On)) ?_ y x hxN hyN ?_
      · rw [V_tower hw]
        exact th_mono hl k ((le_self_add : _ ≤ ZD lam (w :: t)).trans_lt
          (Order.lt_add_one_iff.2 le_rfl))
      · exact (natCast_lt_omega0 n).trans_le (by
          calc (ω : On) = ω ^ (1 : On) := (opow_one _).symm
            _ ≤ _ := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 hl.bot_lt))
      · rw [V_tower hw]
        rw [th, Function.iterate_succ_apply'] at hx; exact hx
    · refine (P_le_th hl v l k).trans_lt ?_
      rw [th, Function.iterate_succ_apply']
      exact pwlt hl (th_mono hl k (by simpa [← Order.succ_eq_add_one] using h2))
  | @down x y l m hxy hs ih =>
    intro hf hg
    have hxN := hf x (by simp); have hyN := hg y (by simp)
    have hm : m ≠ [] := by cases hs <;> simp
    have h1 := P_lt_of_ZD_lt hl hm (ih (fun z hz => hf z (by simp [hz])) (fun z hz => hg z (by simp [hz])))
    have h2 : V lam false x ≤ V lam false y := by
      rcases hxy with rfl | h
      · exact le_rfl
      · exact ((V_lt_iff hl false hxN hyN).2 h).le
    exact (add_le_add_left h2 _).trans_lt ((add_lt_add_iff_left _).2 h1)

/-! ### Link with `Sys.Z` -/

omit hl in
/-- Value list of a (gap, value) list. -/
def expand : List (ℕ × Ex lam) → List E
  | [] => []
  | (d, y) :: r => List.replicate (d - 1) o ++ y.1 :: expand r

theorem ZD_expand : ∀ (r : List (ℕ × Ex lam)) (x : Ex lam), (sys lam hl).Canon x r →
    ZD lam (x.1 :: expand r) = (sys lam hl).Z x r
  | [], x, _ => by simp [ZD, expand, P, Sys.Z, sys]
  | (d, y) :: r, x, h => by
    obtain ⟨hd, hy, -, hr⟩ := h
    have hy' : y.1 ≠ o := fun e => hy (Subtype.ext e)
    have ih := ZD_expand r y hr
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    simp only [expand, Sys.Z, Nat.succ_sub_one]
    rw [ZD, P_zeros hl hy', ih]; rfl

omit hl in
theorem P_pad (j : ℕ) : ∀ l, P lam (l ++ List.replicate j o) = P lam l
  | [] => by
    induction j with
    | zero => rfl
    | succ j ih => simp only [List.nil_append] at ih ⊢; simp [List.replicate_succ, P, ih]
  | x :: l => by simp only [List.cons_append, P, P_pad j l]

/-- Lemma 6.2 stated in the linear order of canonical functions.  (`j`: f may be padded
    with zeros, e.g. when supp f ends at c.) -/
theorem CF_step_lt (f g : (sys lam hl).CF) (j : ℕ)
    (h : Step lam (f.1.1.1 :: (expand f.1.2 ++ List.replicate j o)) (g.1.1.1 :: expand g.1.2)) :
    f < g := by
  have nf : ∀ (r : List (ℕ × Ex lam)) x, x ∈ expand r → NF lam x := by
    intro r; induction r with
    | nil => intro x h; simp [expand] at h
    | cons p r ih =>
      intro x h
      simp only [expand, List.mem_append, List.mem_cons, List.mem_replicate] at h
      rcases h with ⟨-, rfl⟩ | rfl | h
      · trivial
      · exact p.2.2
      · exact ih x h
  have := step_lt hl h
    (by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact f.1.1.2
      rcases List.mem_append.1 hx with hx | hx
      · exact nf _ x hx
      · obtain ⟨-, rfl⟩ := List.mem_replicate.1 hx; trivial)
    (by intro x hx; rcases List.mem_cons.1 hx with rfl | hx; exacts [g.1.1.2, nf _ x hx])
  have e : ZD lam (f.1.1.1 :: (expand f.1.2 ++ List.replicate j o)) =
      ZD lam (f.1.1.1 :: expand f.1.2) := by simp only [ZD, P_pad]
  rw [e, ZD_expand hl _ _ f.2, ZD_expand hl _ _ g.2] at this
  exact this

#print axioms CF_step_lt
end Z2Consistency.Fix
