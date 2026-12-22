/-
  Fix/Section5.lean
  =================
  Part 4: the finite functions built in §5 of the paper stay canonical.

  §5 builds new finite functions from given special ones only by
    (i)  h_b(g; a)                                    (Def. 3.61.1; Lemmas 5.7, 5.8.3, 5.12)
    (ii) h_{b0}(g; a) ∗ f^{b0+1}, with b0 < x ∈ supp(g), f_x ≤ g_x, f <^x g'(x)
                                                      (Lemma 5.7, Case 1.3.2)
  (besides the one-point functions {Λ0 ↦ 𝕀·3}, {Λ0 ↦ 𝕀} of Lemma 5.1).
  Both operations are shown to preserve the strengthened irreducibility of Fix/Order.
  SCOPE: supports ⊂ ω, i.e. finite gaps.  The actual gaps in §5 are infinite (Λ0 - b = Λ0),
  where the values leave the class formalised here (Finding 6); the argument is the same but
  is not formalised for that case.
  Value lists as in Fix/Step.lean; a special function is `l ++ [s' + Λ]`, s' = g'(s(g)).
-/
import Z2Consistency.Fix.Step

namespace Z2Consistency.Fix
open Ordinal E
set_option linter.all false

variable {lam : On}

/-! ### Addition of exponents -/
namespace E
open Classical in
noncomputable def plus : E → E → E
  | o, b => b
  | a, o => a
  | c x n r, c y m s =>
    if Lt x y then c y m s else if x = y then c x (n + m) s else c x n (plus r (c y m s))
end E

section
variable (hl : Order.IsSuccLimit lam)
include hl

theorem bd' (k : Bool) {r a : E} (hr : NF lam r) (ha : NF lam a) (h : HeadLt r a) :
    V lam k r < (ω ^ lam) ^ V lam k a :=
  bound (k := k) hl (n := size r + size a)
    (fun a b _ => V_mono hl k _ a b (Nat.lt_succ_self _)) r a le_rfl hr ha h

omit hl in
theorem dg_add (k : Bool) (x : E) (n m : On) : dg k x (n + m) = dg k x n + dg k x m := by
  cases x with
  | o => cases k <;> simp [dg, mul_add]
  | c => rfl

theorem plus_spec : ∀ a b : E, NF lam a → NF lam b → NF lam (plus a b) ∧
    (∀ k, V lam k (plus a b) = V lam k a + V lam k b) ∧
    (∀ x, HeadLt a x → HeadLt b x → HeadLt (plus a b) x)
  | o, b, _, hb => ⟨by simpa [plus] using hb, fun k => by simp [plus, V], fun x _ h => by simpa [plus] using h⟩
  | c x n r, o, ha, _ => ⟨by simpa [plus] using ha, fun k => by simp [plus, V], fun x h _ => by simpa [plus] using h⟩
  | c x n r, c y m s, ha, hb => by
    by_cases h1 : Lt x y
    · refine ⟨by simpa [plus, h1] using hb, fun k => ?_, fun z _ h => by simpa [plus, h1] using h⟩
      simp only [plus, h1, if_true]
      have b := bd' hl k ha hb.1 h1
      have p := isPrincipal_add_iff_add_left_eq_self.1 (pw_princ (lam := lam) (V lam k y)) _ b
      have hd : (1 : On) ≤ dg k y m := Order.one_le_iff_pos.2 (dg_pos hb.2.1)
      obtain ⟨t, ht⟩ := exists_add_of_le hd
      have e : (ω ^ lam) ^ V lam k y * dg k y m =
          (ω ^ lam) ^ V lam k y + (ω ^ lam) ^ V lam k y * t := by rw [ht, mul_add, mul_one]
      show V lam k (c y m s) = _
      conv_rhs => rw [show V lam k (c y m s) = (ω ^ lam) ^ V lam k y * dg k y m + V lam k s from rfl,
        e, add_assoc, ← add_assoc, p]
      show (ω ^ lam) ^ V lam k y * dg k y m + V lam k s = _
      rw [e, add_assoc]
    · by_cases h2 : x = y
      · subst h2
        have hnm : n + m < ω ^ lam := isPrincipal_add_omega0_opow lam ha.2.2.1 hb.2.2.1
        have hn0 : n + m ≠ 0 := by
          intro e; exact ha.2.1 (le_antisymm (e ▸ le_self_add) zero_le)
        refine ⟨?_, fun k => ?_, fun z h _ => by simp only [plus, h1, if_true, if_false]; exact h⟩
        · simp only [plus, h1, if_true, if_false]
          exact ⟨ha.1, hn0, hnm, hb.2.2.2.1, hb.2.2.2.2⟩
        · simp only [plus, h1, if_true, if_false, V, dg_add]
          have b := bd' hl k ha.2.2.2.1 ha.1 ha.2.2.2.2
          have hd : (1 : On) ≤ dg k x m := Order.one_le_iff_pos.2 (dg_pos hb.2.1)
          obtain ⟨t, ht⟩ := exists_add_of_le hd
          have p := isPrincipal_add_iff_add_left_eq_self.1 (pw_princ (lam := lam) (V lam k x)) _ b
          have e : V lam k r + (ω ^ lam) ^ V lam k x * dg k x m = (ω ^ lam) ^ V lam k x * dg k x m := by
            rw [ht, mul_add, mul_one, ← add_assoc, p]
          rw [add_assoc, ← add_assoc (V lam k r), e, mul_add, add_assoc]
      · have h3 : Lt y x := by
          rcases tri x y with h | h | h
          · exact absurd h h1
          · exact absurd h h2
          · exact h
        obtain ⟨i1, i2, i3⟩ := plus_spec r (c y m s) ha.2.2.2.1 hb
        refine ⟨?_, fun k => ?_, fun z h _ => by simp only [plus, h1, h2, if_false]; exact h⟩
        · simp only [plus, h1, h2, if_false]
          exact ⟨ha.1, ha.2.1, ha.2.2.1, i1, i3 x ha.2.2.2.2 h3⟩
        · simp only [plus, h1, h2, if_false]
          show _ + V lam k (plus r (c y m s)) = _
          rw [i2 k]; simp only [V, add_assoc]

/-! ### Canonical value lists -/

/-- Strengthened irreducibility on value lists (cf. `Sys.Canon`). -/
def CanD (lam : On) : List E → Prop
  | [] => True
  | x :: l => (P lam l = 0 ∨ P lam l ∣ V lam false x) ∧ CanD lam l

theorem P_dvd {l m : List E} (hm : P lam m ≠ 0) (h : P lam l ≤ P lam m) (h0 : P lam l ≠ 0) :
    P lam l ∣ P lam m := by
  rcases P_form hl l with e | ⟨u, _, e⟩
  · exact absurd e h0
  rcases P_form hl m with e' | ⟨u', _, e'⟩
  · exact absurd e' hm
  rw [e, e'] at h ⊢
  exact opow_dvd_opow _ ((opow_le_opow_iff_right (one_lt_base hl)).1 h)

theorem P_ne {l : List E} (h : ZD lam l ≠ 0) : P lam l ≠ 0 := by
  cases l with
  | nil => exact absurd rfl h
  | cons x l =>
    by_cases hx : x = o
    · subst hx
      have h' : P lam l ≠ 0 := by simpa [ZD, V] using h
      simp only [P, h', if_true, if_false]; exact (base_pos hl _).ne'
    · simp only [P, hx, if_false]; exact (base_pos hl _).ne'

/-- Replacing the end of a canonical list by a canonical one of smaller value. -/
theorem CanD_replace {l m : List E} (hlc : CanD lam l) (h : ZD lam l < ZD lam m) (hm : m ≠ []) :
    ∀ pre, CanD lam (pre ++ m) → CanD lam (pre ++ l) := by
  have key : ∀ pre, P lam (pre ++ l) < P lam (pre ++ m) := by
    intro pre
    induction pre with
    | nil => exact P_lt_of_ZD_lt hl hm h
    | cons x pre ih =>
      apply P_lt_of_ZD_lt hl (by simp)
      simp only [List.cons_append, ZD]
      exact (add_lt_add_iff_left _).2 ih
  intro pre
  induction pre with
  | nil => intro _; exact hlc
  | cons x pre ih =>
    intro hc
    simp only [List.cons_append, CanD] at hc ⊢
    refine ⟨?_, ih hc.2⟩
    by_cases h0 : P lam (pre ++ l) = 0
    · exact Or.inl h0
    · have hne := (zero_le.trans_lt (key pre)).ne'
      rcases hc.1 with e | e
      · exact absurd e hne
      · exact Or.inr ((P_dvd hl hne (key pre).le h0).trans e)

/-! ### The operations of Def. 3.61 -/

omit hl in
/-- θ̃_1(z) = Λ^z. -/
def _root_.Z2Consistency.Fix.E.pw (z : E) : E := c z 1 o
/-- Λ. -/
def _root_.Z2Consistency.Fix.E.LL : E := pw (pw o)
open Classical in
/-- An ordinal a < Λ. -/
noncomputable def _root_.Z2Consistency.Fix.E.di (a : On) : E := if a = 0 then o else c o a o

/-- The ordinals α_i of Def. 3.61.1: at the last point g'(s(g)) + a, below it
    g(b_i) + θ̃(α_{i+1}).  (At points outside supp(g) the value is 0, which gives the
    iterate θ̃_{b_{i+1}-b_i}.) -/
noncomputable def al (a : On) : List E → E → E
  | [], s => plus s (di a)
  | x :: l, s => plus x (pw (al a l s))

theorem pw_NF {z : E} (h : NF lam z) : NF lam (pw z) :=
  ⟨h, one_ne_zero, one_lt_base hl, trivial, trivial⟩
theorem LL_NF : NF lam LL := pw_NF hl (pw_NF hl trivial)
omit hl in
theorem di_NF {a : On} (ha : a < ω ^ lam) : NF lam (di a) := by
  unfold di; split_ifs with h
  · trivial
  · exact ⟨trivial, h, ha, trivial, trivial⟩
omit hl in
theorem V_LL : V lam false LL = (ω ^ lam) ^ (ω : On) := by simp [LL, pw, V, dg]
theorem V_di {a : On} (ha : a < ω ^ lam) : V lam false (di a) < ω ^ lam := by
  unfold di; split_ifs with h
  · simpa [V] using opow_pos lam omega0_pos
  · simpa [V, dg] using omega_mul_lt hl ha
omit hl in
theorem V_pw_ne {z : E} (h : z ≠ o) : V lam false (pw z) = (ω ^ lam) ^ V lam false z := by
  cases z with
  | o => exact absurd rfl h
  | c => simp [pw, V, dg]

theorem al_NF {a : On} (ha : a < ω ^ lam) {s : E} (hs : NF lam s) :
    ∀ l, (∀ x ∈ l, NF lam x) → NF lam (al a l s)
  | [], _ => (plus_spec hl _ _ hs (di_NF ha)).1
  | x :: l, h => (plus_spec hl _ _ (h x (by simp))
      (pw_NF hl (al_NF ha hs l (fun y hy => h y (by simp [hy]))))).1

theorem om_lt : (ω : On) < (ω ^ lam) ^ (ω : On) := by
  have h1 : (ω : On) ≤ ω ^ lam := by
    calc (ω : On) = ω ^ (1 : On) := (opow_one _).symm
      _ ≤ _ := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 hl.bot_lt)
  calc (ω : On) ≤ ω ^ lam := h1
    _ = (ω ^ lam) ^ (1 : On) := (opow_one _).symm
    _ < _ := pwlt hl one_lt_omega0

theorem P_ge {l : List E} (h : ZD lam l ≠ 0) : (ω ^ lam) ^ ZD lam l ≤ P lam l := by
  cases l with
  | nil => exact absurd rfl h
  | cons x l =>
    by_cases hx : x = o
    · subst hx
      have h' : P lam l ≠ 0 := by simpa [ZD, V] using h
      simp only [P, h', if_true, if_false, ZD, V, zero_add]; exact le_rfl
    · simp only [P, hx, if_false, ZD]
      exact pwle hl le_self_add
theorem P_le {l : List E} : P lam l ≤ (ω ^ lam) ^ (ZD lam l + 1) := by
  cases l with
  | nil => exact zero_le
  | cons x l => simpa [th] using P_le_th hl x l 0

/-- The value of h at b is below what g has from b on. -/
theorem al_bound {a : On} (ha : a < ω ^ lam) {s : E} (hs : NF lam s) :
    ∀ l, (∀ x ∈ l, NF lam x) →
      V lam false (al a l s) + (ω ^ lam) ^ (ω : On) ≤ ZD lam (l ++ [plus s LL]) ∧
      (l ≠ [] → V lam false (al a l s) + (ω ^ lam) ^ (ω : On) < ZD lam (l ++ [plus s LL]))
  | [], _ => by
    refine ⟨?_, fun h => absurd rfl h⟩
    simp only [al, List.nil_append, ZD, P, add_zero]
    rw [(plus_spec hl _ _ hs (di_NF ha)).2.1, (plus_spec hl _ _ hs (LL_NF hl)).2.1, V_LL, add_assoc]
    have h1 : V lam false (di a) < (ω ^ lam) ^ (ω : On) := by
      refine (V_di hl ha).trans ?_
      calc ω ^ lam = (ω ^ lam) ^ (1 : On) := (opow_one _).symm
        _ < _ := pwlt hl one_lt_omega0
    rw [isPrincipal_add_iff_add_left_eq_self.1 (pw_princ _) _ h1]
  | x :: l, h => by
    have hl' : ∀ y ∈ l, NF lam y := fun y hy => h y (by simp [hy])
    obtain ⟨ih, -⟩ := al_bound ha hs l hl'
    have hz := al_NF hl ha hs l hl'
    set z := al a l s with hzdef
    set m := l ++ [plus s LL] with hm
    have hZ : (ω ^ lam) ^ (ω : On) ≤ ZD lam m := le_add_self.trans ih
    have hZ0 : ZD lam m ≠ 0 := (zero_le.trans_lt ((base_pos hl _).trans_le hZ)).ne'
    have hP := P_ge hl hZ0
    have b1 : V lam false (pw z) < (ω ^ lam) ^ ZD lam m := by
      by_cases h0 : z = o
      · rw [h0]
        have : V lam false (pw o) = ω := by simp [pw, V, dg]
        rw [this]
        exact ((om_lt hl).trans_le hZ).trans_le
          ((right_le_opow _ (one_lt_base hl)))
      · rw [V_pw_ne h0]
        exact pwlt hl ((lt_add_of_pos_right _ (base_pos hl _)).trans_le ih)
    have b2 : (ω ^ lam) ^ (ω : On) < (ω ^ lam) ^ ZD lam m := pwlt hl ((om_lt hl).trans_le hZ)
    have main : V lam false (al a (x :: l) s) + (ω ^ lam) ^ (ω : On) < ZD lam (x :: m) := by
      simp only [al, ZD]
      rw [(plus_spec hl _ _ (h x (by simp)) (pw_NF hl hz)).2.1, add_assoc]
      exact (add_lt_add_iff_left _).2 ((pw_princ _ b1 b2).trans_le hP)
    exact ⟨main.le, fun _ => main⟩

/-- **(i)**  If g is canonical and special then so is h_b(g; a), b < s(g), a < Λ. -/
theorem h_canon {a : On} (ha : a < ω ^ lam) {s x : E} {pre l : List E} (hs : NF lam s)
    (hx : NF lam x) (hln : ∀ y ∈ l, NF lam y)
    (hg : CanD lam (pre ++ (x :: l ++ [plus s LL]))) :
    CanD lam (pre ++ [plus (al a (x :: l) s) LL]) := by
  have hall : ∀ y ∈ x :: l, NF lam y := by
    intro y hy; rcases List.mem_cons.1 hy with rfl | hy; exacts [hx, hln y hy]
  refine CanD_replace hl (l := [plus (al a (x :: l) s) LL]) (m := x :: l ++ [plus s LL])
    ⟨Or.inl rfl, trivial⟩ ?_ (by simp) pre hg
  have := (al_bound hl ha hs (x :: l) hall).2 (by simp)
  simp only [ZD, P, add_zero]
  rw [(plus_spec hl _ _ (al_NF hl ha hs _ hall) (LL_NF hl)).2.1, V_LL]
  exact this

/-- f above b0 against g above b0:  f ≤ g below some x ∈ supp(g), and f <^x g'(x). -/
inductive Rel (s : E) : List E → List E → Prop
  | last {v fr} : Below v fr s → Rel s (v :: fr) []
  | mid {v w fr l} : w ≠ o → Below v fr w → Rel s (v :: fr) (w :: l)
  | down {v w fr l} : (v = w ∨ Lt v w) → Rel s fr l → Rel s (v :: fr) (w :: l)

theorem rel_lt {a : On} (ha : a < ω ^ lam) {s : E} (hs : NF lam s) {fr l : List E}
    (h : Rel s fr l) : (∀ x ∈ fr, NF lam x) → (∀ x ∈ l, NF lam x) →
    ZD lam fr < V lam false (al a l s) := by
  induction h with
  | last hb =>
    intro hf _
    have := below_lt hl hb (hf _ (by simp)) (fun x hx => hf x (by simp [hx])) hs
    simp only [al]; rw [(plus_spec hl _ _ hs (di_NF ha)).2.1]
    exact this.trans_le le_self_add
  | @mid v w fr l hw hb =>
    intro hf hln
    have := below_lt hl hb (hf _ (by simp)) (fun x hx => hf x (by simp [hx])) (hln w (by simp))
    simp only [al]
    rw [(plus_spec hl _ _ (hln w (by simp)) (pw_NF hl (al_NF hl ha hs l (fun y hy => hln y (by simp [hy]))))).2.1]
    exact this.trans_le le_self_add
  | @down v w fr l hvw _ ih =>
    intro hf hln
    have hl' : ∀ y ∈ l, NF lam y := fun y hy => hln y (by simp [hy])
    have i := ih (fun x hx => hf x (by simp [hx])) hl'
    have hz := al_NF hl ha hs l hl'
    have h0 : al a l s ≠ o := by intro e; rw [e] at i; exact absurd i (by simp [V])
    simp only [al, ZD]
    rw [(plus_spec hl _ _ (hln w (by simp)) (pw_NF hl hz)).2.1, V_pw_ne h0]
    have h1 : P lam fr < (ω ^ lam) ^ V lam false (al a l s) :=
      (P_le hl).trans_lt (pwlt hl (A_lim hl hz h0 i))
    have h2 : V lam false v ≤ V lam false w := by
      rcases hvw with rfl | h
      · exact le_rfl
      · exact ((V_lt_iff hl false (hf v (by simp)) (hln w (by simp))).2 h).le
    exact (add_le_add_left h2 _).trans_lt ((add_lt_add_iff_left _).2 h1)

/-- **(ii)**  If g, f are canonical, g special, and f_x ≤ g_x, f <^x g'(x) for some
    x ∈ supp(g) above b0, then h_{b0}(g; a) ∗ f^{b0+1} is canonical.
    (g = pre ++ y :: l ++ [s+Λ], y = g(b0); fr = values of f above b0.) -/
theorem splice_canon {a : On} (ha : a < ω ^ lam) {s y : E} {pre l fr : List E} (hs : NF lam s)
    (hy : NF lam y) (hln : ∀ z ∈ l, NF lam z) (hfn : ∀ z ∈ fr, NF lam z)
    (hg : CanD lam (pre ++ (y :: l ++ [plus s LL]))) (hf : CanD lam fr) (hr : Rel s fr l) :
    CanD lam (pre ++ al a (y :: l) s :: fr) := by
  set m := l ++ [plus s LL] with hm
  have hz := al_NF hl ha hs l hln
  have i := rel_lt hl ha hs hr hfn hln
  have h0 : al a l s ≠ o := by intro e; rw [e] at i; exact absurd i (by simp [V])
  have hAl : V lam false (al a (y :: l) s) = V lam false y + (ω ^ lam) ^ V lam false (al a l s) := by
    simp only [al]; rw [(plus_spec hl _ _ hy (pw_NF hl hz)).2.1, V_pw_ne h0]
  have hPf : P lam fr < (ω ^ lam) ^ V lam false (al a l s) :=
    (P_le hl).trans_lt (pwlt hl (A_lim hl hz h0 i))
  obtain ⟨hb, -⟩ := al_bound hl ha hs l hln
  have hlt : V lam false (al a l s) < ZD lam m :=
    (lt_add_of_pos_right _ (base_pos hl _)).trans_le hb
  have hZ0 : ZD lam m ≠ 0 := (zero_le.trans_lt hlt).ne'
  have hPm : (ω ^ lam) ^ V lam false (al a l s) < P lam m := (pwlt hl hlt).trans_le (P_ge hl hZ0)
  have hPm0 := P_ne hl hZ0
  -- canonicity at y in g
  have hyc : P lam m ∣ V lam false y := by
    have : ∀ pre, CanD lam (pre ++ (y :: m)) → (P lam m = 0 ∨ P lam m ∣ V lam false y) := by
      intro pre; induction pre with
      | nil => intro h; exact h.1
      | cons x pre ih => intro h; exact ih h.2
    exact (this pre hg).resolve_left hPm0
  refine CanD_replace hl (l := al a (y :: l) s :: fr) (m := y :: m) ⟨?_, hf⟩ ?_ (by simp) pre hg
  · by_cases hp : P lam fr = 0
    · exact Or.inl hp
    · refine Or.inr ?_
      rw [hAl]
      refine dvd_add ((P_dvd hl hPm0 (hPf.trans hPm).le hp).trans hyc) ?_
      rcases P_form hl fr with e | ⟨u, _, e⟩
      · exact absurd e hp
      · rw [e] at hPf ⊢
        exact opow_dvd_opow _ ((opow_lt_opow_iff_right (one_lt_base hl)).1 hPf).le
  · simp only [ZD]
    rw [hAl, add_assoc]
    refine (add_lt_add_iff_left _).2 ?_
    rcases P_form hl m with e | ⟨u, _, e⟩
    · exact absurd e hPm0
    · rw [e] at hPm ⊢; exact pw_princ u hPm (hPf.trans hPm)

/-- `CanD` is `Sys.Canon` on value lists. -/
theorem CanD_expand : ∀ (r : List (ℕ × Ex lam)) (x : Ex lam),
    (sys lam hl).Canon x r → CanD lam (x.1 :: expand r)
  | [], x, _ => ⟨Or.inl rfl, trivial⟩
  | (d, y) :: r, x, h => by
    have hz := ZD_expand hl r y h.2.2.2
    have ih := CanD_expand r y h.2.2.2
    obtain ⟨hd, hy, hdv, hr⟩ := h
    have hy' : y.1 ≠ o := fun e => hy (Subtype.ext e)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    simp only [expand, Nat.succ_sub_one]
    refine ⟨Or.inr ?_, ?_⟩
    · rw [P_zeros hl hy', hz]; exact hdv
    · clear hdv hd
      induction d with
      | zero => exact ih
      | succ d ihd => exact ⟨Or.inr (by simp [V]), ihd⟩

#print axioms h_canon
#print axioms splice_canon
end
end Z2Consistency.Fix
