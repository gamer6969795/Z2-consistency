/-
  F3/Sem/Inj.lean
  ===============
  Injectivity of ψ on normal forms; the data of a ψ-value ρ ≺ S (p₀, S) and of the components of
  a collapsed value are unique.
-/
import Z2Consistency.F3.Sem.Hull

namespace Z2Consistency.F3.Sem
set_option linter.all false
open Cardinal Ordinal
open Z2Consistency.F2.Sem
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
theorem hull_dag {a β x : O} (hx : Hull a β x) (h1 : x < II) (h2 : StC x) : Hull a β (dg x) := by
  rw [Hull_eq] at *; exact .dag hx h1 h2
theorem hull_psiO {a β b : O} (hb : B * b < a) (h1 : Hull a β b) (h2 : Hull (B * b) (psiOm b) b) :
    Hull a β (psiOm b) := by
  rw [Hull_eq] at h1 ⊢; exact .psiO hb h1 h2
theorem hull_psiI {a β b : O} (hb : B * b < a) (h1 : Hull a β b) (h2 : Hull (B * b) (psiI b) b) :
    Hull a β (psiI b) := by
  rw [Hull_eq] at h1 ⊢; exact .psiI hb h1 h2
theorem hull_psiN {a β π b ν p : O} (hb : ix b ν < a) (hp : p ≤ b) (hν : ν < B) (h : NF π b ν p)
    (h1 : Hull a β π) (h2 : Hull a β b) (h3 : Hull a β ν) (h4 : Hull a β p) :
    Hull a β (psiN π b ν p) := by
  rw [Hull_eq] at h1 h2 h3 h4 ⊢; exact .psiN hb hp hν h1 h2 h3 h4 h

theorem NF.unique {π b ν p s : O} (h : NF π b ν p) (hs : StC s) (h1 : s < π) (h2 : π ≤ dg s) :
    s < psiN π b ν p := by
  obtain ⟨c, c1, c2, -, c4, -⟩ := h.bt
  rcases lt_or_ge c s with l | l
  · exact absurd (c4.trans (dg_le_StC hs l)) (not_le.2 h1)
  · exact l.trans_lt c2

theorem NF.reg {π b ν p : O} (h : NF π b ν p) : Reg (psiN π b ν p) := (mem_Mc.1 h.mc).1
theorem NF.Om_lt {π b ν p : O} (h : NF π b ν p) : Om < psiN π b ν p := by
  obtain ⟨c, -, -, h, -⟩ := h.bt; exact h
theorem NF.lt_II {π b ν p : O} (h : NF π b ν p) : psiN π b ν p < II := by
  obtain ⟨c, -, -, -, h3, h4⟩ := h.bt; exact (h.lt.trans_le h3).trans h4
theorem NF.ne_dg {π b ν p x : O} (h : NF π b ν p) (hx : StC x) : psiN π b ν p ≠ dg x := by
  intro e
  obtain ⟨c, c1, c2, -, c4, -⟩ := h.bt
  have l : psiN π b ν p < dg c := h.lt.trans_le c4
  rw [e] at c2 l
  rcases lt_or_ge x c with g | g
  · exact absurd (dg_le_StC c1 g) (not_le.2 c2)
  · exact absurd (dg_mono g) (not_le.2 l)

/-- ψ^ν_π(b) determines b, ν and π (whatever the parameters p are). -/
theorem NF_inj {π b ν p π' b' ν' p' : O} (h : NF π b ν p) (h' : NF π' b' ν' p')
    (hp : p ≤ b) (hp' : p' ≤ b') (hν : ν < B) (hν' : ν' < B)
    (e : psiN π b ν p = psiN π' b' ν' p') : b = b' ∧ π = π' ∧ ν = ν' := by
  have key : ∀ {π b ν p π' b' ν' p' : O}, NF π b ν p → NF π' b' ν' p' → p ≤ b → ν < B →
      psiN π b ν p = psiN π' b' ν' p' → ¬ ix b ν < ix b' ν' := by
    intro π b ν p π' b' ν' p' h h' hp hν e l
    have m := (B_le_ix b ν).trans l.le
    have := h'.cl _ (hull_psiN l hp hν h (Hull_mono m e.le h.np) (Hull_mono m e.le h.nb)
      (Hull_mono m e.le h.nx) (Hull_mono m e.le h.nq)) (e ▸ h'.lt)
    exact _root_.lt_irrefl _ (e ▸ this)
  have key2 : ∀ {π b ν p π' ν' p' : O}, NF π b ν p → NF π' b ν' p' →
      psiN π b ν p = psiN π' b ν' p' → ¬ π' < π := by
    intro π b ν p π' ν' p' h h' e l
    have := h.cl _ (Hull_mono (B_le_ix b ν) e.ge h'.np) l
    exact absurd (this.trans_eq e) h'.lt.not_gt
  have k1 := key h h' hp hν e
  have k2 := key h' h hp' hν' e.symm
  rcases lt_trichotomy b b' with l | rfl | l
  · exact absurd ((ix_lt_B l hν).trans_le (B_le_ix b' ν')) k1
  · refine ⟨rfl, ?_, ?_⟩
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

theorem Ch.facts {a ρ p S : O} (h : HC a ρ p S) : Reg ρ ∧ Om < ρ ∧ ρ < S ∧ B * p < a ∧
    ∃ c, StC c ∧ c < II ∧ S = dg c ∧ c < ρ := by
  induction h with
  | @base c b ν hb h1 h2 h3 h4 =>
    have h4 : NF (dg c) b ν b := h4
    exact ⟨h4.reg, h4.Om_lt, h4.lt, (B_le_ix _ _).trans_lt hb, c, h2, h3, rfl, h4.unique h2 (lt_dg _) le_rfl⟩
  | @step π b ν p S hb hp h1 _ h3 ih =>
    have h3 : NF π b ν p := h3
    obtain ⟨-, -, i3, i4, c, i5, i6, rfl, i7⟩ := ih
    exact ⟨h3.reg, h3.Om_lt, h3.lt.trans i3, i4, c, i5, i6, rfl, h3.unique i5 i7 i3.le⟩
theorem Ch.regS {a ρ p S : O} (h : HC a ρ p S) : Reg S := by
  obtain ⟨-, -, -, -, c, -, -, rfl, -⟩ := Ch.facts h; exact dg_reg c

theorem Ch_ne_dg {a ρ p S c : O} (h : HC a ρ p S) (hc : StC c) : ρ ≠ dg c := by
  cases h with
  | base hb h1 h2 h3 h4 => exact NF.ne_dg h4 hc
  | step hb hp h1 _ h3 => exact NF.ne_dg h3 hc

theorem Ch_unique {a ρ p S : O} (h : HC a ρ p S) : ∀ {a' p' S'}, HC a' ρ p' S' → p = p' ∧ S = S' := by
  induction h with
  | @base c b ν hb h1 h2 h3 h4 =>
    intro a' p' S' h'
    have h4 : NF (dg c) b ν b := h4
    generalize e : psiNOf _ _ _ (dg c) b ν b = r at h'
    cases h' with
    | @base c' b' ν' hb' g1 g2 g3 g4 =>
      obtain ⟨e1, e2, -⟩ := NF_inj h4 g4 le_rfl le_rfl h1 g1 e
      exact ⟨e1, e2⟩
    | @step π b' ν' q S hb' hq g1 g2 g3 =>
      obtain ⟨-, e2, -⟩ := NF_inj h4 g3 le_rfl hq h1 g1 e
      exact absurd e2.symm (Ch_ne_dg g2 h2)
  | @step π b ν p S hb hp h1 h2 h3 ih =>
    intro a' p' S' h'
    have h3 : NF π b ν p := h3
    generalize e : psiNOf _ _ _ π b ν p = r at h'
    cases h' with
    | @base c' b' ν' hb' g1 g2 g3 g4 =>
      obtain ⟨-, e2, -⟩ := NF_inj h3 g4 hp le_rfl h1 g1 e
      exact absurd e2 (Ch_ne_dg h2 g2)
    | @step π' b' ν' q S hb' hq g1 g2 g3 =>
      obtain ⟨-, e2, -⟩ := NF_inj h3 g3 hp hq h1 g1 e
      subst e2; exact ih g2
theorem QQ_unique {a a' π b q q' : O} (h : HQ a π b q) (h' : HQ a' π b q') : q = q' := by
  rcases h with ⟨c, hc, e, rfl⟩ | ⟨S, h⟩ <;> rcases h' with ⟨c', hc', e', rfl⟩ | ⟨S', h'⟩
  · rfl
  · exact absurd e (Ch_ne_dg h' hc)
  · exact absurd e' (Ch_ne_dg h hc')
  · exact (Ch_unique h h').1

/-- The components determine z. -/
theorem Cs_unique {a ρ p S u v w z z' : O} {τ : Tag} (hc : HC a ρ p S) (h : HS a ρ p S τ u v w z)
    (h' : HS a ρ p S τ u v w z') : z = z' := by
  obtain ⟨hρ, -, hl, -⟩ := Ch.facts hc
  have hS := Ch.regS hc
  cases h with
  | I => cases h'; rfl
  | D h1 h2 h3 => cases h' with | D g1 g2 g3 => rw [h1.inj hρ hS hl g1]
  | P hb h1 h2 h3 => cases h' with | P hb' g1 g2 g3 => cases h2.inj hρ hS hl g2; rfl
  | N hb hq h1 h2 h3 h4 h5 h6 h7 =>
    cases h' with
    | N hb' hq' g1 g2 g3 g4 g5 g6 g7 =>
      cases h3.inj hρ hS hl g3; cases h4.inj hρ hS hl g4; cases h5.inj hρ hS hl g5
      cases QQ_unique h6 g6; rfl

#print axioms Cs_unique
end Z2Consistency.F3.Sem
