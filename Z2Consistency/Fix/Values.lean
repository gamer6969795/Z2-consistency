/-
  Fix/Values.lean
  ===============
  Part 6: values of finite functions in full generality (< Γ(Λ), as in Def. 3.1/3.2),
  so with monomials θ̃_{ω^b}(x)·n = φ_b(Λ·x)·n for all b.
  `W true` is the ordinal denoted, `W false` is ω·a_Λ of Def. 6.1.1 with digits kept.
  Main results: `W false` is strictly monotone in `W true` (`W_mono`), `sysG : Sys`.
-/
import Z2Consistency.Fix.Transfinite

namespace Z2Consistency.Fix
open Ordinal
set_option linter.all false

inductive G where
  | o : G
  | c : On → G → On → G → G

namespace G
def size : G → ℕ
  | o => 1
  | c _ x _ r => size x + size r + 1
theorem size_pos : ∀ e, 0 < size e
  | o => Nat.one_pos
  | c .. => Nat.succ_pos _
/-- θ̃_{ω^b}(x). -/
def mon (b : On) (x : G) : G := c b x 1 o

variable (lam : On)
noncomputable def Mo (b z : On) : On := veblen b (lam * z)
/-- Digit map: ω·n for the monomial 1 = θ̃_1(0) when k = false. -/
noncomputable def dig (k : Bool) (b : On) (x : G) (n : On) : On :=
  match x with
  | o => if k then n else ω * n
  | c .. => n
noncomputable def W (k : Bool) : G → On
  | o => 0
  | c b x n r => Mo lam b (W k x) * dig k b x n + W k r

/-- The leading monomial of r is below θ̃_{ω^b}(x). -/
def Hd : G → On → On → Prop
  | o, _, _ => True
  | c b' x' _ _, b, z => Mo lam b' (W lam true x') < Mo lam b z

/-- Normal form (Def. 3.1): digits in (0,Λ), decreasing monomials, b maximal
    (x is not itself θ̃_{ω^{b'}}(x') with b' > b), and x > 1 if b > 0. -/
def NF : G → Prop
  | o => True
  | c b x n r => NF x ∧ NF r ∧ n ≠ 0 ∧ n < ω ^ lam ∧ Hd lam r b (W lam true x) ∧
      (b ≠ 0 → 1 < W lam true x) ∧ (∀ b' x', x = mon b' x' → b' ≤ b)

variable {lam} (hl : Order.IsSuccLimit lam)
include hl

theorem Mo_lam {b z : On} (hb : b ≠ 0) (hz : 1 < z) : lam * Mo lam b z = Mo lam b z :=
  fix_mul hl hb hz
theorem Mo_form {b z : On} (h : b ≠ 0 → 1 < z) : ∃ u, Mo lam b z = ω ^ (lam * u) := by
  by_cases hb : b = 0
  · exact ⟨z, by rw [Mo, hb, veblen_zero_apply]⟩
  · refine ⟨Mo lam b z, ?_⟩
    rw [Mo_lam hl hb (h hb)]
    have := veblen_veblen_of_lt (pos_iff_ne_zero.2 hb) (lam * z)
    rw [veblen_zero_apply] at this; exact this.symm
omit hl in
theorem Mo_pos (b z : On) : 0 < Mo lam b z := veblen_pos
omit hl in
theorem Mo_princ (b z : On) : IsPrincipal (· + ·) (Mo lam b z) := by
  obtain ⟨c, hc⟩ := veblen_mem_range_opow b (lam * z)
  rw [Mo, ← hc]; exact isPrincipal_add_omega0_opow c

theorem Mo_jump {b z b' z' D R : On} (h : b ≠ 0 → 1 < z) (h' : b' ≠ 0 → 1 < z')
    (hlt : Mo lam b z < Mo lam b' z') (hD : D < ω ^ lam) (hR : R < Mo lam b z) :
    Mo lam b z * D + R < Mo lam b' z' := by
  obtain ⟨u, hu⟩ := Mo_form hl h
  obtain ⟨u', hu'⟩ := Mo_form hl h'
  have huu : u < u' := by
    rw [hu, hu', opow_lt_opow_iff_right one_lt_omega0] at hlt
    exact lt_of_mul_lt_mul_left hlt zero_le
  calc _ < Mo lam b z * D + Mo lam b z := (add_lt_add_iff_left _).2 hR
    _ = Mo lam b z * (D + 1) := by rw [mul_add, mul_one]
    _ ≤ Mo lam b z * ω ^ lam := mul_le_mul_right (Order.add_one_le_of_lt hD) _
    _ = ω ^ (lam * (u + 1)) := by rw [hu, mul_add, mul_one, opow_add]
    _ ≤ _ := by rw [hu']; exact opow_le_opow_right omega0_pos (mul_le_mul_right (Order.add_one_le_of_lt huu) _)

theorem dig_lt {k b x n} (h : n < ω ^ lam) : dig k b x n < ω ^ lam := by
  cases x with
  | o => cases k <;> simp [dig, h, E.omega_mul_lt hl h]
  | c => exact h
omit hl in
theorem dig_mono {k b x} {n m : On} (h : n < m) : dig k b x n < dig k b x m := by
  cases x with
  | o =>
    cases k
    · simpa [dig] using (mul_lt_mul_iff_right₀ omega0_pos).2 h
    · simpa [dig] using h
  | c => exact h
omit hl in
theorem dig_pos {k b x} {n : On} (h : n ≠ 0) : 0 < dig k b x n :=
  zero_le.trans_lt (dig_mono (k := k) (b := b) (x := x) (pos_iff_ne_zero.2 h))

omit hl in
theorem W_pos {k} : ∀ {x : G}, NF lam x → x ≠ o → 0 < W lam k x
  | o, _, h => absurd rfl h
  | c b x n r, h, _ => (mul_pos (Mo_pos _ _) (dig_pos h.2.2.1)).trans_le le_self_add
omit hl in
theorem Mo_le {k b x n r} (h : NF lam (c b x n r)) : Mo lam b (W lam k x) ≤ W lam k (c b x n r) := by
  refine le_trans ?_ le_self_add
  calc _ = Mo lam b (W lam k x) * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_right (Order.one_le_iff_pos.2 (dig_pos h.2.2.1)) _
theorem one_lt_Wf : ∀ {x : G}, NF lam x → x ≠ o → 1 < W lam false x
  | o, _, h => absurd rfl h
  | c b o n r, h, _ => by
    have h1 : ω ≤ Mo lam b (W lam false o) * dig false b o n := by
      calc ω = 1 * (ω * 1) := by simp
        _ ≤ _ := mul_le_mul' (Order.one_le_iff_pos.2 (Mo_pos _ _))
            (mul_le_mul_right (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 h.2.2.1)) _)
    exact one_lt_omega0.trans_le (h1.trans le_self_add)
  | c b (c b' x' n' r') n r, h, _ => by
    refine lt_of_lt_of_le ?_ (Mo_le h)
    have hx := W_pos (k := false) h.1 (by simp)
    calc (1 : On) < lam := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hl)
      _ = lam * 1 := (mul_one _).symm
      _ ≤ lam * W lam false (c b' x' n' r') := mul_le_mul_right (Order.one_le_iff_pos.2 hx) _
      _ ≤ _ := right_le_veblen _ _
omit hl in
theorem ne_o_of_W {k} {x : G} (h : 1 < W lam k x) : x ≠ o := by
  rintro rfl; simp [W] at h
/-- the side condition for `Mo` at both k. -/
theorem okk (k) {b x n r} (h : NF lam (c b x n r)) : b ≠ 0 → 1 < W lam k x := by
  intro hb
  cases k
  · exact one_lt_Wf hl h.1 (ne_o_of_W (h.2.2.2.2.2.1 hb))
  · exact h.2.2.2.2.2.1 hb

omit hl in
theorem NF_mon {b x n r} (h : NF lam (c b x n r)) : NF lam (mon b x) :=
  ⟨h.1, trivial, one_ne_zero, by
    have : (1 : On) ≤ n := Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 h.2.2.1)
    exact this.trans_lt h.2.2.2.1, trivial, h.2.2.2.2.2⟩

/-- Comparison of monomials, k-independent, from smaller comparisons. -/
theorem mon_step {b x b' x' : _} (h : NF lam (mon b x)) (h' : NF lam (mon b' x'))
    (S1 : ∀ a a', size a + size a' < size (mon b x) + size (mon b' x') → NF lam a → NF lam a' →
      (W lam true a < W lam true a' → W lam false a < W lam false a') ∧
      (W lam true a = W lam true a' → a = a')) :
    (Mo lam b (W lam true x) < Mo lam b' (W lam true x') →
      Mo lam b (W lam false x) < Mo lam b' (W lam false x')) ∧
    (Mo lam b (W lam true x) = Mo lam b' (W lam true x') → b = b' ∧ x = x') := by
  have l0 := hl.bot_lt
  -- value of a monomial term
  have vm : ∀ k {b x}, NF lam (mon b x) → x ≠ o → W lam k (mon b x) = Mo lam b (W lam k x) := by
    intro k b x _ h0
    cases x with
    | o => exact absurd rfl h0
    | c => simp [mon, W, dig]
  have ltx : ∀ {k} {b b' : On} {x x'}, NF lam (mon b' x') → b < b' →
      (lam * W lam k x < veblen b' (lam * W lam k x') ↔ W lam k x < W lam k (mon b' x')) := by
    intro k b b' x x' h' hb
    have hb' : b' ≠ 0 := (zero_le.trans_lt hb).ne'
    have h1 := okk hl k h' hb'
    rw [vm k h' (ne_o_of_W h1), show veblen b' (lam * W lam k x') = Mo lam b' (W lam k x') from rfl,
      ← Mo_lam hl hb' h1]
    constructor
    · intro h; rw [Mo_lam hl hb' h1] at h ⊢
      rw [← Mo_lam hl hb' h1] at h; exact lt_of_mul_lt_mul_left h zero_le
    · intro h; rw [Mo_lam hl hb' h1] at h ⊢
      rw [← Mo_lam hl hb' h1]; exact (mul_lt_mul_iff_right₀ l0).2 h
  have gtx : ∀ {k} {b b' : On} {x x'}, NF lam (mon b x) → b' < b →
      (veblen b (lam * W lam k x) < lam * W lam k x' ↔ W lam k (mon b x) < W lam k x') := by
    intro k b b' x x' h' hb
    have hb' : b ≠ 0 := (zero_le.trans_lt hb).ne'
    have h1 := okk hl k h' hb'
    rw [vm k h' (ne_o_of_W h1), show veblen b (lam * W lam k x) = Mo lam b (W lam k x) from rfl]
    conv_lhs => rw [← Mo_lam hl hb' h1]
    exact mul_lt_mul_iff_right₀ l0
  have eqx : ∀ {b b' : On} {x x'}, NF lam (mon b' x') → b < b' →
      lam * W lam true x = veblen b' (lam * W lam true x') → W lam true x = W lam true (mon b' x') := by
    intro b b' x x' h' hb e
    have hb' : b' ≠ 0 := (zero_le.trans_lt hb).ne'
    have h1 := okk hl true h' hb'
    rw [vm true h' (ne_o_of_W h1)]
    rw [show veblen b' (lam * W lam true x') = Mo lam b' (W lam true x') from rfl,
      ← Mo_lam hl hb' h1] at e
    exact mul_left_cancel₀ l0.ne' e
  have hsx := size_pos x; have hsx' := size_pos x'
  constructor
  · intro hlt
    unfold Mo at hlt ⊢
    rw [veblen_lt_veblen_iff] at hlt ⊢
    rcases hlt with ⟨rfl, e⟩ | ⟨hb, e⟩ | ⟨hb, e⟩
    · refine Or.inl ⟨rfl, (mul_lt_mul_iff_right₀ l0).2 ?_⟩
      exact (S1 x x' (by simp [mon, size]; omega) h.1 h'.1).1 (lt_of_mul_lt_mul_left e zero_le)
    · refine Or.inr (Or.inl ⟨hb, (ltx h' hb).2 ?_⟩)
      exact (S1 x (mon b' x') (by simp [mon, size]) h.1 h').1 ((ltx h' hb).1 e)
    · refine Or.inr (Or.inr ⟨hb, (gtx h hb).2 ?_⟩)
      exact (S1 (mon b x) x' (by simp [mon, size]) h h'.1).1 ((gtx h hb).1 e)
  · intro e
    unfold Mo at e
    rw [veblen_eq_veblen_iff] at e
    rcases e with ⟨rfl, e⟩ | ⟨hb, e⟩ | ⟨hb, e⟩
    · exact ⟨rfl, (S1 x x' (by simp [mon, size]; omega) h.1 h'.1).2 (mul_left_cancel₀ l0.ne' e)⟩
    · have := (S1 x (mon b' x') (by simp [mon, size]) h.1 h').2 (eqx h' hb e)
      exact absurd (h.2.2.2.2.2.2 b' x' this) (not_le.2 hb)
    · have := (S1 x' (mon b x) (by simp [mon, size]; omega) h'.1 h).2 (eqx h hb e.symm)
      exact absurd (h'.2.2.2.2.2.2 b x this) (not_le.2 hb)

/-- Everything after the leading monomial is below it; more generally r below a monomial. -/
theorem bnd (k : Bool) {N : ℕ}
    (S1 : ∀ a a', size a + size a' < N → NF lam a → NF lam a' →
      (W lam true a < W lam true a' → W lam false a < W lam false a') ∧
      (W lam true a = W lam true a' → a = a')) :
    ∀ r b x, size r + size x + 1 < N → NF lam r → NF lam (mon b x) → Hd lam r b (W lam true x) →
      W lam k r < Mo lam b (W lam k x) := by
  intro r
  induction r with
  | o => intro b x _ _ _ _; exact Mo_pos _ _
  | c b' x' n' r' ihx ihr =>
    intro b x hN hr hx hh
    have hsr := size_pos r'; have hsx := size_pos x; have hsx' := size_pos x'
    simp only [size] at hN
    have hm : Mo lam b' (W lam k x') < Mo lam b (W lam k x) := by
      cases k
      · exact (mon_step hl (NF_mon hr) hx (fun a a' ha => S1 a a' (by
          simp only [mon, size] at ha; omega))).1 hh
      · exact hh
    have h2 := ihr b' x' (by omega) hr.2.1 (NF_mon hr) hr.2.2.2.2.1
    exact Mo_jump hl (okk hl k hr) (okk hl k hx) hm (dig_lt hl hr.2.2.2.1) h2

theorem main : ∀ N a a', size a + size a' < N → NF lam a → NF lam a' →
    (W lam true a < W lam true a' → W lam false a < W lam false a') ∧
    (W lam true a = W lam true a' → a = a') := by
  intro N
  induction N with
  | zero => intro a a' h; omega
  | succ N S =>
    intro a a' hN ha ha'
    cases a with
    | o =>
      cases a' with
      | o => exact ⟨fun h => absurd h (lt_irrefl _), fun _ => rfl⟩
      | c b' x' n' r' =>
        exact ⟨fun _ => W_pos ha' (by simp), fun h => absurd h (W_pos ha' (by simp)).ne⟩
    | c b x n r =>
      cases a' with
      | o => exact ⟨fun h => absurd h (by simp [W]), fun h => absurd h.symm (W_pos ha (by simp)).ne⟩
      | c b' x' n' r' =>
        have hs1 := size_pos r; have hs2 := size_pos r'; have hs3 := size_pos x; have hs4 := size_pos x'
        simp only [size] at hN
        have hm := mon_step hl (NF_mon ha) (NF_mon ha') (fun a a' h => S a a' (by
          simp only [mon, size] at h; omega))
        have hm' := mon_step hl (NF_mon ha') (NF_mon ha) (fun a a' h => S a a' (by
          simp only [mon, size] at h; omega))
        have hr : ∀ k, W lam k r < Mo lam b (W lam k x) := fun k =>
          bnd hl k S r b x (by omega) ha.2.1 (NF_mon ha) ha.2.2.2.2.1
        have hr' : ∀ k, W lam k r' < Mo lam b' (W lam k x') := fun k =>
          bnd hl k S r' b' x' (by omega) ha'.2.1 (NF_mon ha') ha'.2.2.2.2.1
        have lt1 : ∀ k, Mo lam b (W lam k x) < Mo lam b' (W lam k x') →
            W lam k (c b x n r) < W lam k (c b' x' n' r') := fun k h =>
          (Mo_jump hl (okk hl k ha) (okk hl k ha') h (dig_lt hl ha.2.2.2.1) (hr k)).trans_le (Mo_le ha')
        have lt2 : ∀ k, Mo lam b' (W lam k x') < Mo lam b (W lam k x) →
            W lam k (c b' x' n' r') < W lam k (c b x n r) := fun k h =>
          (Mo_jump hl (okk hl k ha') (okk hl k ha) h (dig_lt hl ha'.2.2.2.1) (hr' k)).trans_le (Mo_le ha)
        have dlt : ∀ k {n n' : On} {r r' : G}, n < n' → W lam k r < Mo lam b (W lam k x) →
            W lam k (c b x n r) < W lam k (c b x n' r') := fun k {n n' r r'} h hr => by
          simp only [W]
          calc _ < Mo lam b (W lam k x) * dig k b x n + Mo lam b (W lam k x) := (add_lt_add_iff_left _).2 hr
            _ = Mo lam b (W lam k x) * (dig k b x n + 1) := by rw [mul_add, mul_one]
            _ ≤ Mo lam b (W lam k x) * dig k b x n' :=
                mul_le_mul_right (Order.add_one_le_of_lt (dig_mono h)) _
            _ ≤ _ := le_self_add
        rcases lt_trichotomy (Mo lam b (W lam true x)) (Mo lam b' (W lam true x')) with h | h | h
        · exact ⟨fun _ => lt1 false (hm.1 h), fun e => absurd e (lt1 true h).ne⟩
        · obtain ⟨rfl, rfl⟩ := hm.2 h
          rcases lt_trichotomy n n' with g | rfl | g
          · exact ⟨fun _ => dlt false g (hr false), fun e => absurd e (dlt true g (hr true)).ne⟩
          · have i := S r r' (by omega) ha.2.1 ha'.2.1
            refine ⟨fun e => (add_lt_add_iff_left _).2 (i.1 ((add_lt_add_iff_left _).1 e)), fun e => ?_⟩
            rw [i.2 (add_left_cancel_iff.1 e)]
          · have := dlt true (r := r') (r' := r) g (hr' true)
            exact ⟨fun e => absurd e this.not_gt, fun e => absurd e this.ne'⟩
        · exact ⟨fun e => absurd e (lt2 true h).not_gt, fun e => absurd e (lt2 true h).ne'⟩

/-- ω·a_Λ is strictly monotone. -/
theorem W_lt_iff {a a' : G} (ha : NF lam a) (ha' : NF lam a') :
    W lam false a < W lam false a' ↔ W lam true a < W lam true a' := by
  refine ⟨fun h => ?_, (main hl _ a a' (Nat.lt_succ_self _) ha ha').1⟩
  rcases lt_trichotomy (W lam true a) (W lam true a') with h' | h' | h'
  · exact h'
  · rw [(main hl _ a a' (Nat.lt_succ_self _) ha ha').2 h'] at h; exact absurd h (lt_irrefl _)
  · exact absurd h ((main hl _ a' a (Nat.lt_succ_self _) ha' ha).1 h').not_gt
theorem W_inj {a a' : G} (ha : NF lam a) (ha' : NF lam a') (e : W lam false a = W lam false a') :
    a = a' := by
  apply (main hl _ a a' (Nat.lt_succ_self _) ha ha').2
  rcases lt_trichotomy (W lam true a) (W lam true a') with h' | h' | h'
  · exact absurd e ((W_lt_iff hl ha ha').2 h').ne
  · exact h'
  · exact absurd e ((W_lt_iff hl ha' ha).2 h').ne'
theorem bound' (k : Bool) {r b x} (hr : NF lam r) (hx : NF lam (mon b x))
    (h : Hd lam r b (W lam true x)) : W lam k r < Mo lam b (W lam k x) :=
  bnd hl k (main hl _) r b x (Nat.lt_succ_self _) hr hx h

/-! ### Last terms; separation -/

/-- A value is monomial·digit at its end. -/
theorem last_W : ∀ x : G, NF lam x → x ≠ o → ∃ b y u j, NF lam (mon b y) ∧ size y < size x ∧
    Mo lam b (W lam false y) = ω ^ (lam * u) ∧ j < lam ∧ (y = o → j ≠ 0) ∧
    Last (W lam false x) (lam * u + j)
  | o, _, h => absurd rfl h
  | c b x n r, h, _ => by
    by_cases hr0 : r = o
    · subst hr0
      obtain ⟨u, hu⟩ := Mo_form hl (okk hl false h)
      obtain ⟨j, hj⟩ := E.last_exists (dig_pos (k := false) (b := b) (x := x) h.2.2.1).ne'
      have hjl := E.last_lt' hj (dig_lt hl h.2.2.2.1)
      refine ⟨b, x, u, j, NF_mon h, by simp only [size]; omega, hu, hjl, ?_, ?_⟩
      · rintro rfl
        obtain ⟨j', hj'⟩ := E.last_exists h.2.2.1
        have := E.last_mul_left' (t := 1) hj'
        rw [opow_one] at this
        have e : j = 1 + j' := hj.unique (by simpa [dig] using this)
        rw [e]; simp
      · have := E.last_mul_left' (t := lam * u) hj
        simpa [W, hu] using this
    · obtain ⟨b', y, u, j, hy, hsz, hu, hj, hjo, hL⟩ := last_W r h.2.1 hr0
      refine ⟨b', y, u, j, hy, by simp only [size]; omega, hu, hj, hjo, ?_⟩
      have b0 := bound' hl false h.2.1 (NF_mon h) h.2.2.2.2.1
      obtain ⟨v, hv⟩ := Mo_form hl (okk hl false h)
      rw [hv] at b0
      have := E.last_add' (D := dig false b x n) hL b0
      simpa [W, hv] using this

/-- W false x is a limit (x ≠ 0). -/
theorem W_lim {x : G} (h : NF lam x) (h0 : x ≠ o) : Order.IsSuccLimit (W lam false x) := by
  obtain ⟨b, y, u, j, hy, -, hu, -, hjo, q, hq⟩ := last_W hl x h h0
  have hs : lam * u + j ≠ 0 := by
    intro e
    have h1 : lam * u = 0 := le_antisymm (e ▸ le_self_add) zero_le
    have h2 : j = 0 := le_antisymm (e ▸ le_add_self) zero_le
    have hy0 : y ≠ o := fun h => hjo h h2
    have : lam ≤ Mo lam b (W lam false y) := by
      calc lam = lam * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_right (Order.one_le_iff_pos.2 (W_pos hy.1 hy0)) _
        _ ≤ _ := right_le_veblen _ _
    rw [hu, h1, opow_zero] at this
    exact absurd (one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hl)) (not_lt.2 this)
  rw [hq, mul_add, mul_one]
  exact isSuccLimit_add _ (isSuccLimit_opow_left isSuccLimit_omega0 hs)

theorem mon_sep : ∀ (x : G) (b : On), NF lam x → x ≠ o → (b ≠ 0 → 1 < W lam false x) →
    ∀ d ζ : On, d ≠ 0 → ζ ≠ 0 → Mo lam b (W lam false x) ≠ tT lam d (ζ + 1) := by
  have l0 := hl.bot_lt
  have succ_ne : ∀ (x : G) (ζ : On), NF lam x → x ≠ o → W lam false x ≠ ζ + 1 := by
    intro x ζ h h0 e
    have := W_lim hl h h0
    rw [e] at this
    simp [← Order.succ_eq_add_one] at this
  intro x
  induction hn : size x using Nat.strong_induction_on generalizing x with
  | _ n IH =>
  -- values: W x itself is not θ̃_d(ζ+1) when d ≠ 0
  have val : NF lam x → x ≠ o → ∀ d ζ : On, d ≠ 0 → ζ ≠ 0 → W lam false x ≠ tT lam d (ζ + 1) := by
    intro hx hx0 d ζ hd hζ e
    obtain ⟨b, y, u, j, hy, hsz, hu, hj, hjo, hL⟩ := last_W hl x hx hx0
    obtain ⟨d', hf⟩ := tT_form hl hd hζ
    have hs := hL.unique (t := lam * tT lam d' (ζ + 1)) ⟨0, by rw [e, hf]; simp⟩
    have hju : j = 0 ∧ u = tT lam d' (ζ + 1) := by
      have h1 := congrArg (· / lam) hs
      have h2 := congrArg (· % lam) hs
      simp only [mul_add_div _ l0.ne', div_eq_zero_of_lt hj, add_zero, mul_div_cancel _ l0.ne',
        mul_add_mod_self, mod_eq_of_lt hj, mul_mod] at h1 h2
      exact ⟨h2, h1⟩
    have hy0 : y ≠ o := fun h => hjo h hju.1
    exact IH (size y) (by omega) y rfl b hy.1 hy0 (okk hl false hy) d ζ hd hζ (by rw [hu, hju.2, hf])
  intro b hx hx0 hb d
  induction d using WellFoundedLT.induction with
  | _ d IHd =>
    intro ζ hd hζ e
    have h1 : 1 < ζ + 1 := Order.lt_add_one_iff.2 (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hζ))
    set d' := d - ω ^ log ω d with hd'
    have hy := h1.trans_le (le_tT hl d' (ζ + 1))
    rw [tT_ne lam hd] at e
    have e0 := e
    unfold Mo at e
    rw [veblen_eq_veblen_iff] at e
    rcases e with ⟨-, e⟩ | ⟨hk, e⟩ | ⟨hk, e⟩
    · have e := mul_left_cancel₀ l0.ne' e
      by_cases h0 : d' = 0
      · rw [← hd', h0, tT_zero] at e; exact succ_ne x ζ hx hx0 e
      · exact val hx hx0 d' ζ h0 hζ e
    · have hk0 : log ω d ≠ 0 := (zero_le.trans_lt hk).ne'
      rw [← fix_mul hl hk0 hy] at e
      have e := mul_left_cancel₀ l0.ne' e
      exact val hx hx0 d ζ hd hζ (by rw [e, tT_ne lam hd])
    · have hb0 : b ≠ 0 := (zero_le.trans_lt hk).ne'
      have := Mo_lam hl hb0 (hb hb0)
      unfold Mo at this
      rw [← this] at e
      have e := mul_left_cancel₀ l0.ne' e
      by_cases h0 : d' = 0
      · rw [← hd', h0, tT_zero] at e
        have hL := Mo_form hl hb
        obtain ⟨u, hu⟩ := hL
        have : Order.IsSuccLimit (Mo lam b (W lam false x)) := by
          rw [hu]
          refine isSuccLimit_opow_left isSuccLimit_omega0 ?_
          intro h
          rw [h, opow_zero] at hu
          have := (W_pos (k := false) hx hx0)
          have g : lam * 1 ≤ Mo lam b (W lam false x) :=
            (mul_le_mul_right (Order.one_le_iff_pos.2 this) _).trans (right_le_veblen _ _)
          rw [hu, mul_one] at g
          exact absurd (one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hl)) (not_lt.2 g)
        unfold Mo at this
        rw [e] at this
        simp [← Order.succ_eq_add_one] at this
      · exact IHd d' (rest_lt hd) ζ h0 hζ e

theorem G_sep (x : G) (hx : NF lam x) (d ζ q : On) (hd : d ≠ 0) (hζ : ζ ≠ 0) :
    W lam false x ≠ tT lam d (ζ + 1) * (q + 1) := by
  intro e
  have l0 := hl.bot_lt
  obtain ⟨d', hf⟩ := tT_form hl hd hζ
  have hx0 : x ≠ o := by
    rintro rfl; rw [hf] at e
    exact (mul_pos (opow_pos _ omega0_pos) (zero_lt_one.trans_le le_add_self)).ne e
  obtain ⟨b, y, u, j, hy, hsz, hu, hj, hjo, hL⟩ := last_W hl x hx hx0
  have hs := hL.unique ⟨q, by rw [e, hf]⟩
  have h1 := congrArg (· / lam) hs
  have h2 := congrArg (· % lam) hs
  simp only [mul_add_div _ l0.ne', div_eq_zero_of_lt hj, add_zero, mul_div_cancel _ l0.ne',
    mul_add_mod_self, mod_eq_of_lt hj, mul_mod] at h1 h2
  exact mon_sep hl y b hy.1 (fun h => hjo h h2) (okk hl false hy) d ζ hd hζ (by rw [hu, h1, hf])
end G

open G
/-- Values < Γ(Λ) in normal form. -/
def Vl (lam : On) := { x : G // NF lam x }
instance (lam : On) : Zero (Vl lam) := ⟨⟨o, trivial⟩⟩

/-- **The general instance**: arbitrary supports, values with all monomials θ̃_{ω^b}(x)·n. -/
noncomputable def sysG (lam : On) (hl : Order.IsSuccLimit lam) : Sys On (Vl lam) where
  θ := tT lam
  A x := W lam false x.1
  θ_mono := (sysT lam hl).θ_mono
  θ_comp := (sysT lam hl).θ_comp
  θ_princ := (sysT lam hl).θ_princ
  gaps := (sysT lam hl).gaps
  A_zero := rfl
  A_inj x y e := Subtype.ext (W_inj hl x.2 y.2 e)
  A_sep x d ζ q hd hζ := G_sep hl x.1 x.2 d ζ q hd hζ

#print axioms sysG
end Z2Consistency.Fix
