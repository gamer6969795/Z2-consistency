/-
  F4/StepArith.lean
  =================
  The step condition of Def. 3.31.6 on finite functions F, H : ordinals → normal forms, in the
  form of the paper, and Lemma 6.2 for it: independent of how the points are listed.
  (`Fix/General.lean` proves Lemma 6.2 for lists on a common grid.)
-/
import Z2Consistency.Fix.General

namespace Z2Consistency.Fix
open Ordinal G
set_option linter.all false
variable {lam : On}

/-- f <^c_Λ ξ (Def. 3.4.2): F is f, `W lam true` the ordinal denoted by a normal form. -/
inductive BelowP (lam : On) (F : On → G) : On → G → Prop
  | last {c ξ} : (∀ e, c < e → F e = o) → W lam true (F c) < W lam true ξ → BelowP lam F c ξ
  | next {c d ξ μ} : 0 < d → F (c + d) ≠ o → (∀ e, c < e → e < c + d → F e = o) →
      Seg μ ξ → W lam true (F c) < W lam true μ →
      BelowP lam F (c + d) (neg d (tl μ).1 (tl μ).2) → BelowP lam F c ξ

/-- Def. 3.31.6: g = F, f = m(π) = H.  d < c ∈ supp(f), (d,c) ∩ supp(f) = (d,c) ∩ supp(g) = ∅,
    g_d ≤ f_d, g(d) < f(d) + θ̃_{c-d}(f(c);Λ)·ω, g <^c_Λ f(c). -/
def StepP (lam : On) (F H : On → G) : Prop :=
  ∃ d c, d < c ∧ H c ≠ o ∧ (∀ e, d < e → e < c → H e = o) ∧ (∀ e, d < e → e < c → F e = o) ∧
    (∀ e < d, W lam true (F e) ≤ W lam true (H e)) ∧
    W lam true (F d) < W lam true (H d) + tT lam (c - d) (W lam true (H c)) * ω ∧
    BelowP lam F c (H c)

/-- Values of F at the points P, as (gap, value). -/
noncomputable def gl (F : On → G) : On → List On → List (On × G)
  | _, [] => []
  | p, q :: P => (q - p, F q) :: gl F q P

theorem gl_OK {F : On → G} (hF : ∀ e, NF lam (F e)) : ∀ P p, (p :: P).Pairwise (· < ·) → OK lam (gl F p P)
  | [], _, _ => by intro q hq; cases hq
  | q :: P, p, h => by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · have : p < q := (List.pairwise_cons.1 h).1 q (by simp)
      exact ⟨fun e => absurd (Ordinal.sub_eq_zero_iff_le.1 e) this.not_ge, hF q⟩
    · exact gl_OK hF P q (List.pairwise_cons.1 h).2 x hx

theorem gl_zero {F : On → G} : ∀ P p, (∀ q ∈ P, F q = o) → ∃ ds, gl F p P = zs ds
  | [], _, _ => ⟨[], rfl⟩
  | q :: P, p, h => by
    obtain ⟨ds, e⟩ := gl_zero P q (fun x hx => h x (by simp [hx]))
    exact ⟨(q - p) :: ds, by simp [gl, zs, h q (by simp), e]⟩

/-- Splitting a grid at c. -/
theorem gl_split : ∀ (P : List On) (p c : On), (p :: P).Pairwise (· < ·) → c ∈ P →
    ∃ ds d B, gsum ds + d = c - p ∧ (c :: B).Pairwise (· < ·) ∧ (∀ e ∈ P, c < e → e ∈ B) ∧ (∀ e ∈ B, e ∈ P) ∧
      ∀ F : On → G, (∀ e, p < e → e < c → F e = o) → gl F p P = zs ds ++ (d, F c) :: gl F c B := by
  intro P
  induction P with
  | nil => intro p c _ h; cases h
  | cons q P ih =>
    intro p c hs hc
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hs
    by_cases e : c = q
    · subst e
      refine ⟨[], c - p, P, by simp [gsum], h2, fun e he hce => ?_, fun e he => by simp [he], fun F _ => by simp [gl, zs]⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact absurd hce (lt_irrefl _)
      · exact he
    · have hc' : c ∈ P := (List.mem_cons.1 hc).resolve_left e
      obtain ⟨ds, d, B, i1, i2, i3, i5, i4⟩ := ih q c h2 hc'
      have hpq := h1 q (by simp)
      have hqc := (List.pairwise_cons.1 h2).1 c hc'
      refine ⟨(q - p) :: ds, d, B, ?_, i2, fun x hx hcx => ?_, fun e he => by simp [i5 e he], fun F hF => ?_⟩
      · rw [gsum, add_assoc, i1]
        have a1 := Ordinal.add_sub_cancel_of_le hpq.le
        have a2 := Ordinal.add_sub_cancel_of_le hqc.le
        have a3 := Ordinal.add_sub_cancel_of_le (hpq.trans hqc).le
        have : p + ((q - p) + (c - q)) = p + (c - p) := by rw [← add_assoc, a1, a2, a3]
        exact add_left_cancel this
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd hcx hqc.not_gt
        · exact i3 x hx hcx
      · simp only [gl]
        rw [hF q hpq hqc, i4 F (fun e a b => hF e (hpq.trans a) b)]; rfl

theorem belowP_G {F : On → G} {c ξ} (h : BelowP lam F c ξ) : ∀ P, (c :: P).Pairwise (· < ·) →
    (∀ e, c < e → F e ≠ o → e ∈ P) → BelowG lam (F c) (gl F c P) ξ := by
  induction h with
  | @last c ξ h1 h2 =>
    intro P hs _
    obtain ⟨ds, e⟩ := gl_zero (F := F) P c (fun q hq => h1 q ((List.pairwise_cons.1 hs).1 q hq))
    rw [e]; exact .last h2
  | @next c d ξ μ h0 h1 h2 h3 h4 _ ih =>
    intro P hs hP
    have hcd : c < c + d := lt_add_of_pos_right _ h0
    obtain ⟨ds, d', B, i1, i2, i3, -, i4⟩ := gl_split P c (c + d) hs (hP _ hcd h1)
    rw [i4 F h2]
    refine .next h1 h3 h4 ?_
    rw [i1, Ordinal.add_sub_cancel]
    exact ih B i2 (fun e a b => i3 e (hP e (hcd.trans a) b) a)

theorem stepP_G {F H : On → G} {d c : On} (hdc : d < c) (hc : c < lam) (h1 : H c ≠ o)
    (h2 : ∀ e, d < e → e < c → H e = o) (h3 : ∀ e, d < e → e < c → F e = o)
    (h4 : ∀ e < d, W lam true (F e) ≤ W lam true (H e))
    (h5 : W lam true (F d) < W lam true (H d) + tT lam (c - d) (W lam true (H c)) * ω)
    (h6 : BelowP lam F c (H c)) : ∀ (P : List On) (p : On), (p :: P).Pairwise (· < ·) → c ∈ P →
    (d = p ∨ d ∈ P) → (∀ e, c < e → F e ≠ o → e ∈ P) → StepG lam (F p) (gl F p P) (H p) (gl H p P) := by
  intro P
  induction P with
  | nil => intro p _ h; cases h
  | cons q P ih =>
    intro p hs hcP hd hP
    obtain ⟨s1, s2⟩ := List.pairwise_cons.1 hs
    by_cases e : d = p
    · subst e
      obtain ⟨ds, d', B, i1, i2, i3, -, i4⟩ := gl_split (q :: P) d c hs hcP
      rw [i4 F h3, i4 H h2]
      obtain ⟨n, hn⟩ : ∃ n : ℕ, W lam true (F d) < W lam true (H d) + tT lam (c - d) (W lam true (H c)) * n := by
        rcases lt_or_ge (W lam true (F d)) (W lam true (H d)) with l | l
        · exact ⟨0, by simpa using l⟩
        · obtain ⟨t, ht⟩ := exists_add_of_le l
          rw [ht] at h5
          have := (add_lt_add_iff_left _).1 h5
          obtain ⟨m, hm, hm'⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 this
          obtain ⟨n, rfl⟩ := lt_omega0.1 hm
          exact ⟨n, by rw [ht]; exact (add_lt_add_iff_left _).2 hm'⟩
      refine .here (n := n) h1 ?_ ?_ (belowP_G h6 B i2 (fun e a b => i3 e (hP e a b) a))
      · rw [i1]; exact (Ordinal.sub_le_self _ _).trans_lt hc
      · rw [i1]; exact hn
    · have hd := hd.resolve_left e
      have hpd := s1 d hd
      have hqd : q ≤ d := by
        rcases List.mem_cons.1 hd with rfl | hd
        · exact le_rfl
        · exact ((List.pairwise_cons.1 s2).1 d hd).le
      refine .down (h4 p hpd) (ih q s2 ?_ ?_ ?_)
      · rcases List.mem_cons.1 hcP with rfl | h
        · exact absurd hdc hqd.not_gt
        · exact h
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact Or.inl rfl
        · exact Or.inr hd
      · intro x a b
        rcases List.mem_cons.1 (hP x a b) with rfl | h
        · exact absurd (hdc.trans a) hqd.not_gt
        · exact h

variable (hl : Order.IsSuccLimit lam)
include hl

open Classical in
/-- Points where F vanishes do not matter. -/
theorem Q_pad {F : On → G} (hF : ∀ e, NF lam (F e)) : ∀ (P : List On) (p : On), (p :: P).Pairwise (· < ·) →
    Q lam (gl F p P) = Q lam (gl F p (P.filter (fun e => F e ≠ o))) := by
  intro P
  induction P with
  | nil => intro p _; rfl
  | cons q P ih =>
    intro p hs
    obtain ⟨s1, s2⟩ := List.pairwise_cons.1 hs
    by_cases h : F q = o
    · have hpq := s1 q (by simp)
      rw [List.filter_cons_of_neg (by simpa using h)]
      simp only [gl, h]
      have i := ih q s2
      cases e : P.filter (fun e => F e ≠ o) with
      | nil =>
        rw [e] at i; rw [Q_o0 (i.trans rfl)]; rfl
      | cons r R =>
        rw [e] at i
        have hr : r ∈ P.filter (fun e => F e ≠ o) := by rw [e]; simp
        simp only [List.mem_filter, decide_eq_true_eq] at hr
        have hqr := (List.pairwise_cons.1 s2).1 r hr.1
        have two := two_le hl (O_ne hl (l := gl F r R) (hF r) hr.2)
        have i' : Q lam (gl F q P) = tT lam (r - q) (O lam (F r) (gl F r R) + 1) := by
          rw [i]; exact Q_c hr.2
        have n0 : Q lam (gl F q P) ≠ 0 := by
          rw [i']; exact ((zero_lt_one.trans two).trans_le (le_tT hl _ _)).ne'
        rw [Q_o n0, i', ← tT_comp hl two _ (q - p)]
        simp only [gl]
        rw [Q_c hr.2]
        congr 1
        have a1 := Ordinal.add_sub_cancel_of_le hpq.le
        have a2 := Ordinal.add_sub_cancel_of_le hqr.le
        have a3 := Ordinal.add_sub_cancel_of_le (hpq.trans hqr).le
        have : p + ((q - p) + (r - q)) = p + (r - p) := by rw [← add_assoc, a1, a2, a3]
        exact add_left_cancel this
    · rw [List.filter_cons_of_pos (by simpa using h)]
      simp only [gl]
      rw [Q_c h, Q_c h]
      unfold O; rw [ih q s2]

/-- P lists the support of F above 0. -/
def Supp (F : On → G) (P : List On) : Prop := ((0 : On) :: P).Pairwise (· < ·) ∧ ∀ e, 0 < e → (e ∈ P ↔ F e ≠ o)

open Classical in
/-- **Lemma 6.2** in the form of Def. 3.31.6. -/
theorem stepP_lt (hsc : SCr lam) {F H : On → G} (hF : ∀ e, NF lam (F e)) (hH : ∀ e, NF lam (H e))
    {P P' : List On} (hP : Supp F P) (hP' : Supp H P') (hb : ∀ e ∈ P', e < lam) (h : StepP lam F H) :
    O lam (F 0) (gl F 0 P) < O lam (H 0) (gl H 0 P') := by
  obtain ⟨d, c, hdc, h1, h2, h3, h4, h5, h6⟩ := h
  have c0 : 0 < c := zero_le.trans_lt hdc
  let S : Finset On := ((P ++ P' ++ [d]).toFinset).filter (0 < ·)
  let X := S.sort (· ≤ ·)
  have mem : ∀ e, e ∈ X ↔ (e ∈ P ∨ e ∈ P' ∨ e = d) ∧ 0 < e := by
    intro e; simp [X, S, or_assoc]; tauto
  have hX : ((0 : On) :: X).Pairwise (· < ·) := by
    refine List.pairwise_cons.2 ⟨fun e he => ((mem e).1 he).2, ?_⟩
    exact (Finset.sortedLT_sort S).pairwise
  have key : ∀ {G' : On → G} {R : List On}, (∀ e, NF lam (G' e)) → Supp G' R → (∀ e ∈ R, e ∈ X) →
      O lam (G' 0) (gl G' 0 X) = O lam (G' 0) (gl G' 0 R) := by
    intro G' R hG hR hsub
    unfold O; rw [Q_pad hl hG X 0 hX]
    have : X.filter (fun e => G' e ≠ o) = R := by
      refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => absurd h1 h2.not_gt)
        ((List.pairwise_cons.1 hX).2.filter _) (List.pairwise_cons.1 hR.1).2 ?_
      refine (List.perm_ext_iff_of_nodup ?_ ?_).2 (fun e => ?_)
      · exact ((List.pairwise_cons.1 hX).2.filter _).imp (fun h => h.ne)
      · exact (List.pairwise_cons.1 hR.1).2.imp (fun h => h.ne)
      · simp only [List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨a, b⟩; exact (hR.2 e ((mem e).1 a).2).2 b
        · intro a
          have := (List.pairwise_cons.1 hR.1).1 e a
          exact ⟨hsub e a, (hR.2 e this).1 a⟩
    rw [this]
  have pos : ∀ {G' : On → G} {R : List On}, Supp G' R → ∀ e ∈ R, 0 < e := fun hR e he => (List.pairwise_cons.1 hR.1).1 e he
  rw [← key hF hP (fun e he => (mem e).2 ⟨Or.inl he, pos hP e he⟩),
    ← key hH hP' (fun e he => (mem e).2 ⟨Or.inr (Or.inl he), pos hP' e he⟩)]
  have hcP : c ∈ P' := (hP'.2 c c0).2 h1
  have st := stepP_G hdc (hb c hcP) h1 h2 h3 h4 h5 h6 X 0 hX ((mem c).2 ⟨Or.inr (Or.inl hcP), c0⟩)
    (by
      rcases (zero_le (a := d)).eq_or_lt with e | e
      · exact Or.inl e.symm
      · exact Or.inr ((mem d).2 ⟨Or.inr (Or.inr rfl), e⟩))
    (fun e a b => (mem e).2 ⟨Or.inl ((hP.2 e (c0.trans a)).2 b), c0.trans a⟩)
  exact stepG_lt hl hsc st (hF 0) (hH 0) (gl_OK hF X 0 hX) (gl_OK hH X 0 hX)

#print axioms stepP_lt
end Z2Consistency.Fix
