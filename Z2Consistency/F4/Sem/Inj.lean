/-
  F4/Sem/Inj.lean
  ===============
  Injectivity of ψ on normal forms; a ψ-value ρ ≺ S determines its level, p₀ and S; the shape
  and the components of a value determine it.
-/
import Z2Consistency.F4.Sem.Hull

namespace Z2Consistency.F4.Sem
set_option linter.all false
open Cardinal Ordinal
open Z2Consistency.F2.Sem
open Z2Consistency.F3.Sem (Crt nx lt_nx nx_reg nx_le sm sm_eq sm_spec sm_lt Col reg_crt crt_ord crt_fix veb_prin sum_not_prin Crt.prin)
open Z2Consistency.Sem (O Om II II_inacc)

theorem hull_om (a β : O) : Hull a β Om := by rw [Hull_eq]; exact .om
theorem hull_ii (a β : O) : Hull a β II := by rw [Hull_eq]; exact .ii
theorem hull_zero (a β : O) : Hull a β 0 := by rw [Hull_eq]; exact .zero
theorem hull_base {a β x : O} (h : x < β) : Hull a β x := by rw [Hull_eq]; exact .base h

/-! ### Hull closure, packaged -/

theorem hull_add {a β x y : O} (hx : Hull a β x) (hy : Hull a β y) : Hull a β (x + y) := by
  rw [Hull_eq] at *; exact .add hx hy
theorem hull_phi {a β x y : O} (hx : Hull a β x) (hy : Hull a β y) : Hull a β (veblen x y) := by
  rw [Hull_eq] at *; exact .phi hx hy
theorem hull_dag {i : ℕ} {a β x : O} (hx : Hull a β x) (h1 : x < II) (h2 : StC i x) : Hull a β (dg i x) := by
  rw [Hull_eq] at *; exact .dag hx h1 h2
theorem hull_psiO {a β b : O} (hb : B * b < a) (h1 : Hull a β b) (h2 : Hull (B * b) (psiOm b) b) :
    Hull a β (psiOm b) := by
  rw [Hull_eq] at h1 ⊢; exact .psiO hb h1 h2
theorem hull_psiI {a β b : O} (hb : B * b < a) (h1 : Hull a β b) (h2 : Hull (B * b) (psiI b) b) :
    Hull a β (psiI b) := by
  rw [Hull_eq] at h1 ⊢; exact .psiI hb h1 h2
theorem hull_psiN {i : ℕ} {a β π b ν p : O} (hb : ix b ν < a) (hp : p ≤ b) (hν : ν < B) (h : NF i π b ν p)
    (h1 : Hull a β π) (h2 : Hull a β b) (h3 : Hull a β ν) (h4 : Hull a β p) :
    Hull a β (psiN i π b ν p) := by
  rw [Hull_eq] at h1 h2 h3 h4 ⊢; exact .psiN hb hp hν h1 h2 h3 h4 h

theorem NF.unique {i : ℕ} {π b ν p s : O} (h : NF i π b ν p) (hs : StC i s) (h1 : s < π) (h2 : π ≤ dg i s) :
    s < psiN i π b ν p := by
  obtain ⟨c, c1, c2, -, c4, -⟩ := h.bt
  rcases lt_or_ge c s with l | l
  · exact absurd (c4.trans (dg_le_StC hs l)) (not_le.2 h1)
  · exact l.trans_lt c2

theorem NF.stl {i : ℕ} {π b ν p : O} (h : NF i π b ν p) : StL i (psiN i π b ν p) := (mem_Mc.1 h.mc).1
theorem NF.reg {i : ℕ} {π b ν p : O} (h : NF i π b ν p) : Reg (psiN i π b ν p) := h.stl.reg
theorem NF.Om_lt {i : ℕ} {π b ν p : O} (h : NF i π b ν p) : Om < psiN i π b ν p := h.stl.Om_lt
theorem NF.lt_II {i : ℕ} {π b ν p : O} (h : NF i π b ν p) : psiN i π b ν p < II := by
  obtain ⟨c, -, -, -, h3, h4⟩ := h.bt; exact (h.lt.trans_le h3).trans h4
/-- A ψ-value of level i is not (i+1)-stable. -/
theorem NF.not_stl {i k : ℕ} {π b ν p : O} (h : NF i π b ν p) (hk : i < k) : ¬ StL k (psiN i π b ν p) := by
  intro hs
  obtain ⟨c, c1, c2, -, c4, -⟩ := h.bt
  exact absurd (dg_le hs hk c2) (h.lt.trans_le c4).not_ge

/-- ψ^ν_π(b) determines the level, b, ν and π (whatever the parameters p are). -/
theorem NF_inj {i i' : ℕ} {π b ν p π' b' ν' p' : O} (h : NF i π b ν p) (h' : NF i' π' b' ν' p')
    (hp : p ≤ b) (hp' : p' ≤ b') (hν : ν < B) (hν' : ν' < B)
    (e : psiN i π b ν p = psiN i' π' b' ν' p') : b = b' ∧ π = π' ∧ ν = ν' ∧ i = i' := by
  have key : ∀ {i i' : ℕ} {π b ν p π' b' ν' p' : O}, NF i π b ν p → NF i' π' b' ν' p' → p ≤ b → ν < B →
      psiN i π b ν p = psiN i' π' b' ν' p' → ¬ ix b ν < ix b' ν' := by
    intro i i' π b ν p π' b' ν' p' h h' hp hν e l
    have m := (B_le_ix b ν).trans l.le
    have := h'.cl _ (hull_psiN l hp hν h (Hull_mono m e.le h.np) (Hull_mono m e.le h.nb)
      (Hull_mono m e.le h.nx) (Hull_mono m e.le h.nq)) (e ▸ h'.lt)
    exact _root_.lt_irrefl _ (e ▸ this)
  have key2 : ∀ {i i' : ℕ} {π b ν p π' ν' p' : O}, NF i π b ν p → NF i' π' b ν' p' →
      psiN i π b ν p = psiN i' π' b ν' p' → ¬ π' < π := by
    intro i i' π b ν p π' ν' p' h h' e l
    have := h.cl _ (Hull_mono (B_le_ix b ν) e.ge h'.np) l
    exact absurd (this.trans_eq e) h'.lt.not_gt
  have hi : i = i' := by
    rcases lt_trichotomy i i' with l | l | l
    · exact absurd (e ▸ h'.stl) (h.not_stl l)
    · exact l
    · exact absurd (e ▸ h.stl) (h'.not_stl l)
  have k1 := key h h' hp hν e
  have k2 := key h' h hp' hν' e.symm
  rcases lt_trichotomy b b' with l | rfl | l
  · exact absurd ((ix_lt_B l hν).trans_le (B_le_ix b' ν')) k1
  · refine ⟨rfl, ?_, ?_, hi⟩
    · rcases lt_trichotomy π π' with l | l | l
      · exact absurd l (key2 h' h e.symm)
      · exact l
      · exact absurd l (key2 h h' e)
    · rcases lt_trichotomy ν ν' with l | l | l
      · exact absurd (ix_mono l) k1
      · exact l
      · exact absurd (ix_mono l) k2
  · exact absurd ((ix_lt_B l hν').trans_le (B_le_ix b ν)) k2


/-! ### ρ determines p₀(ρ) and S -/

theorem Ch.facts {i : ℕ} {a ρ p S : O} (h : HC a i ρ p S) : Reg ρ ∧ Om < ρ ∧ ρ < S ∧ B * p < a ∧
    ∃ c, StC i c ∧ c < II ∧ S = dg i c ∧ c < ρ := by
  induction h with
  | @base c b ν hb h1 h2 h3 h4 =>
    have h4 : NF i (dg i c) b ν b := h4
    exact ⟨h4.reg, h4.Om_lt, h4.lt, (B_le_ix _ _).trans_lt hb, c, h2, h3, rfl, h4.unique h2 (lt_dg _ _) le_rfl⟩
  | @step π b ν p S hb hp h1 _ h3 ih =>
    have h3 : NF i π b ν p := h3
    obtain ⟨-, -, i3, i4, c, i5, i6, rfl, i7⟩ := ih
    exact ⟨h3.reg, h3.Om_lt, h3.lt.trans i3, i4, c, i5, i6, rfl, h3.unique i5 i7 i3.le⟩
theorem Ch.regS {i : ℕ} {a ρ p S : O} (h : HC a i ρ p S) : Reg S := by
  obtain ⟨-, -, -, -, c, -, -, rfl, -⟩ := Ch.facts h; exact dg_reg i c

section
variable [H : HasLC]
include H
theorem NF.ne_dg {i j : ℕ} {π b ν p x : O} (h : NF i π b ν p) (hx : StC j x) : psiN i π b ν p ≠ dg j x := by
  intro e
  have l : x < psiN i π b ν p := (lt_dg j x).trans_eq e.symm
  have xI := l.trans h.lt_II
  rcases lt_or_ge j i with q | q
  · have := h.cl _ (hull_dag (hull_base l) xI hx) (e ▸ h.lt)
    rw [← e] at this; exact _root_.lt_irrefl _ this
  · exact h.not_stl (Nat.lt_succ_of_le q) (e ▸ dg_StL xI)

theorem Ch_ne_dg {i j : ℕ} {a ρ p S c : O} (h : HC a i ρ p S) (hc : StC j c) : ρ ≠ dg j c := by
  cases h with
  | base hb h1 h2 h3 h4 => exact NF.ne_dg h4 hc
  | step hb hp h1 _ h3 => exact NF.ne_dg h3 hc

theorem Ch_unique {i : ℕ} {a ρ p S : O} (h : HC a i ρ p S) : ∀ {i' a' p' S'}, HC a' i' ρ p' S' → i = i' ∧ p = p' ∧ S = S' := by
  induction h with
  | @base c b ν hb h1 h2 h3 h4 =>
    intro i' a' p' S' h'
    have h4 : NF i (dg i c) b ν b := h4
    generalize e : psiNOf i _ _ _ (dg i c) b ν b = r at h'
    cases h' with
    | @base c' b' ν' hb' g1 g2 g3 g4 =>
      obtain ⟨e1, e2, -, e3⟩ := NF_inj h4 g4 le_rfl le_rfl h1 g1 e
      exact ⟨e3, e1, e2⟩
    | @step π b' ν' q S hb' hq g1 g2 g3 =>
      obtain ⟨-, e2, -⟩ := NF_inj h4 g3 le_rfl hq h1 g1 e
      exact absurd e2.symm (Ch_ne_dg g2 h2)
  | @step π b ν p S hb hp h1 h2 h3 ih =>
    intro i' a' p' S' h'
    have h3 : NF i π b ν p := h3
    generalize e : psiNOf i _ _ _ π b ν p = r at h'
    cases h' with
    | @base c' b' ν' hb' g1 g2 g3 g4 =>
      obtain ⟨-, e2, -⟩ := NF_inj h3 g4 hp le_rfl h1 g1 e
      exact absurd e2 (Ch_ne_dg h2 g2)
    | @step π' b' ν' q S hb' hq g1 g2 g3 =>
      obtain ⟨-, e2, -⟩ := NF_inj h3 g3 hp hq h1 g1 e
      subst e2; exact ih g2
theorem QQ_unique {i i' : ℕ} {a a' π b q q' : O} (h : HQ a i π b q) (h' : HQ a' i' π b q') : i = i' ∧ q = q' := by
  rcases h with ⟨c, hc, cI, e, rfl⟩ | ⟨S, h⟩ <;> rcases h' with ⟨c', hc', cI', e', rfl⟩ | ⟨S', h'⟩
  · exact ⟨(dg_inj' hc hc' cI cI' (e.symm.trans e')).1, rfl⟩
  · exact absurd e (Ch_ne_dg h' hc)
  · exact absurd e' (Ch_ne_dg h hc')
  · exact ⟨(Ch_unique h h').1, (Ch_unique h h').2.1⟩
omit H in
theorem QQ.reg {i : ℕ} {a π b q : O} (h : HQ a i π b q) : Reg π := by
  rcases h with ⟨c, -, -, rfl, -⟩ | ⟨S, h⟩
  · exact dg_reg _ _
  · exact (Ch.facts h).1

/-! ### Shape and components determine the value -/

omit H in
theorem not_in {ρ κ : O} (h : Reg κ) (h1 : ρ < κ) (h2 : κ < nx ρ) : False := absurd (nx_le h h1) h2.not_ge
omit H in
theorem not_in_StC {i : ℕ} {ρ κ : O} (h : StC i κ) (h1 : ρ < κ) (h2 : κ < nx ρ) : False :=
  absurd ((nx_le (dg_reg i ρ) (lt_dg i ρ)).trans (h ρ h1)) h2.not_ge
omit H in
theorem iv_unique {ρ ρ' u : O} (hr : Reg ρ) (hr' : Reg ρ') (h1 : ρ < u) (h2 : u < nx ρ) (h3 : ρ' < u) (h4 : u < nx ρ') :
    ρ = ρ' := by
  rcases lt_trichotomy ρ ρ' with l | l | l
  · exact absurd ((nx_le hr' l).trans_lt h3) h2.not_gt
  · exact l
  · exact absurd ((nx_le hr l).trans_lt h1) h4.not_gt
omit H in
/-- The main component of a collapsed value lies strictly inside the world. -/
theorem img_lt {i : ℕ} {a ρ p S u u' : O} (h : HC a i ρ p S) (hu : S < u) (h' : CL ρ p S u u') : ρ < u' :=
  Col.mono (Ch.facts h).1 (Ch.regS h) (Ch.facts h).2.2.1 _ _ .tp h' hu

theorem Sh_val {a u v w y : O} {τ : Tag} (h : HS a τ u v w y) : ∀ {a' y' : O}, HS a' τ u v w y' → y = y' := by
  induction h with
  | I => intro a' y' h'; cases h' with | I => rfl | c _ _ _ h _ _ _ _ _ _ _ _ => exact absurd rfl h
  | D h1 h2 =>
    intro a' y' h'
    cases h' with
    | D _ _ => rfl
    | c hp hc _ _ _ g1 _ g2 _ _ _ g3 => exact (not_in_StC h1 (img_lt hc g1 g2) g3).elim
  | P hb h1 =>
    intro a' y' h'
    cases h' with
    | P _ _ => rfl
    | c hp hc _ _ _ g1 _ g2 _ _ _ g3 =>
      exact (not_in ⟨_, II_inacc.isRegular, II_inacc.aleph0_lt, rfl⟩ (img_lt hc g1 g2) g3).elim
  | N hb hq h1 h2 h3 =>
    intro a' y' h'
    cases h' with
    | N _ _ _ g _ => obtain ⟨-, rfl⟩ := QQ_unique h2 g; rfl
    | c hp hc _ _ _ g1 _ g2 _ _ _ g3 => exact (not_in (QQ.reg h2) (img_lt hc g1 g2) g3).elim
  | cI hp hc =>
    intro a' y' h'
    cases h' with
    | cI hp' hc' => obtain ⟨-, rfl, -⟩ := Ch_unique hc hc'; rfl
    | c hp' hc' _ _ _ g1 _ g2 _ _ _ g3 => exact (not_in (Ch.facts hc).1 (img_lt hc' g1 g2) g3).elim
  | cD hp hc h1 h2 h3 h4 h5 =>
    intro a' y' h'
    cases h' with
    | cD hp' hc' g1 g2 g3 g4 g5 =>
      obtain ⟨-, rfl, rfl⟩ := Ch_unique hc hc'
      rw [Col.inj (Ch.facts hc).1 (Ch.regS hc) (Ch.facts hc).2.2.1 h5 g5]
    | c hp' hc' _ _ _ g1 _ g2 _ _ _ g3 => exact (not_in (Ch.facts hc).1 (img_lt hc' g1 g2) g3).elim
  | c hp hc hs h1 h2 h3 h4 h5 h6 h7 h8 h9 ih =>
    have k := img_lt hc h3 h5
    obtain ⟨r1, -, r3, -⟩ := Ch.facts hc
    have r2 := Ch.regS hc
    intro a' y' h'
    cases h' with
    | I => exact absurd rfl h1
    | D g _ => exact (not_in_StC g k h9).elim
    | P _ _ => exact (not_in ⟨_, II_inacc.isRegular, II_inacc.aleph0_lt, rfl⟩ k h9).elim
    | N _ _ _ g _ => exact (not_in (QQ.reg g) k h9).elim
    | cI _ g => exact (not_in (Ch.facts g).1 k h9).elim
    | cD _ g _ _ _ _ _ => exact (not_in (Ch.facts g).1 k h9).elim
    | c hp' hc' hs' g1 g2 g3 g4 g5 g6 g7 g8 g9 =>
      cases iv_unique r1 (Ch.facts hc').1 k h9 (img_lt hc' g3 g5) g9
      obtain ⟨-, rfl, rfl⟩ := Ch_unique hc hc'
      cases Col.inj r1 r2 r3 h5 g5
      cases Col.inj r1 r2 r3 h6 g6
      cases Col.inj r1 r2 r3 h7 g7
      rw [ih hs']
end

#print axioms Sh_val
end Z2Consistency.F4.Sem
