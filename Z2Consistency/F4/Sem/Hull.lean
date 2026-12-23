/-
  F4/Sem/Hull.lean
  ================
  Hulls and collapses, indexed by B·a + ν, B = 𝕀⁺, i.e. by (a, ν) lexicographically, where ν = o(f)
  is the code of the finite function.  The collapse ψ^ν_π(b) of level i with parameter p = p₀ is
  the least κ < π in M^i_{C_p}(ν) that is closed for the hull C_{(b,ν)}, with π, b, ν, p ∈ C_b(κ)
  (cf. Def. 3.8.3).

  Shapes.  `Sh τ u v w y`: y is a strongly critical value (not Ω, not ψ_Ω) of syntactic shape τ
  with components u, v, w.  Uncollapsed shapes: 𝕀, t^{†(i+1)}, ψ_𝕀(b), ψ^ν_π(b).  If ρ ≺ S with
  p = p₀(ρ) and z > S, z ∈ M_ρ has a shape — possibly a collapsed one —, then z[ρ/S] has the shape
  obtained by collapsing the components.  Hull clause `coll`: a value y in the world (ρ, ρ⁺) is
  generated from ρ, p₀(ρ) and its components (K-sets of Def. 3.33).
-/
import Z2Consistency.F3.Sem.CollMap
import Z2Consistency.F4.Sem.Basic

namespace Z2Consistency.F4.Sem
set_option linter.all false
open Cardinal Ordinal
open Z2Consistency.F2.Sem
open Z2Consistency.F3.Sem
open Z2Consistency.Sem (O Om II II_inacc)

noncomputable def B : O := (Order.succ (Cardinal.univ.{0,1})).ord
noncomputable def ix (b ν : O) : O := B * b + ν

abbrev HullFam (a : O) := ∀ b, b < a → O → O → Prop

noncomputable def psiOmOf (C : O → O → Prop) : O :=
  sInf {β | β = Om ∨ ∀ x, C β x → x < Om → x < β}
noncomputable def psiIOf (C : O → O → Prop) : O :=
  sInf {κ | κ = II ∨ (IsLSt κ ∧ ∀ x, C κ x → x < II → x < κ)}
/-- The defining property of κ = ψ^ν_π(b), level i, C = C_{(b,ν)}, C0 = C_b, Cp = C_p. -/
structure NP (i : ℕ) (C C0 Cp : O → O → Prop) (π b ν p κ : O) : Prop where
  lt : κ < π
  bt : ∃ c, StC i c ∧ c < κ ∧ Om < κ ∧ π ≤ dg i c ∧ dg i c < II
  mc : κ ∈ Mc i Cp ν
  cl : ∀ x, C κ x → x < π → x < κ
  np : C0 κ π
  nb : C0 κ b
  nx : C0 κ ν
  nq : C0 κ p
noncomputable def psiNOf (i : ℕ) (C C0 Cp : O → O → Prop) (π b ν p : O) : O :=
  sInf {κ | κ = π ∨ NP i C C0 Cp π b ν p κ}

theorem B_le_ix (b ν : O) : B * b ≤ ix b ν := le_self_add
theorem Bp_lt {p b ν a : O} (hp : p ≤ b) (hb : ix b ν < a) : B * p < a :=
  ((mul_le_mul_right hp _).trans (B_le_ix b ν)).trans_lt hb

/-- `Ch i ρ p S`: ρ is a ψ-value of level i, ρ ≺ S = c^{†(i+1)}, p = p₀(ρ). -/
inductive Ch (a : O) (R : HullFam a) (i : ℕ) : O → O → O → Prop
  | base {c b ν : O} (hb : ix b ν < a) : ν < B → StC i c → c < II →
      NP i (R _ hb) (R _ ((B_le_ix b ν).trans_lt hb)) (R _ (Bp_lt le_rfl hb)) (dg i c) b ν b
        (psiNOf i (R _ hb) (R _ ((B_le_ix b ν).trans_lt hb)) (R _ (Bp_lt le_rfl hb)) (dg i c) b ν b) →
      Ch a R i (psiNOf i (R _ hb) (R _ ((B_le_ix b ν).trans_lt hb)) (R _ (Bp_lt le_rfl hb)) (dg i c) b ν b) b (dg i c)
  | step {π b ν p S : O} (hb : ix b ν < a) (hp : p ≤ b) : ν < B → Ch a R i π p S →
      NP i (R _ hb) (R _ ((B_le_ix b ν).trans_lt hb)) (R _ (Bp_lt hp hb)) π b ν p
        (psiNOf i (R _ hb) (R _ ((B_le_ix b ν).trans_lt hb)) (R _ (Bp_lt hp hb)) π b ν p) →
      Ch a R i (psiNOf i (R _ hb) (R _ ((B_le_ix b ν).trans_lt hb)) (R _ (Bp_lt hp hb)) π b ν p) p S
/-- q = p₀ of a collapse ψ_π(b) of level i. -/
def QQ (a : O) (R : HullFam a) (i : ℕ) (π b q : O) : Prop :=
  (∃ c, StC i c ∧ c < II ∧ π = dg i c ∧ q = b) ∨ ∃ S, Ch a R i π q S

/-- I: 𝕀.  D i: t^{†(i+1)}.  J: 𝕀[ρ].  E i: T^{†(i+1)}[ρ/S], T ≤ S, components ρ and T[ρ/S].
    P: ψ_𝕀(b) and its collapses.  N i: ψ^ν_π(b), level i. -/
inductive Tag | I | D (i : ℕ) | J | E (i : ℕ) | P | N (i : ℕ)
def Tag.psi : Tag → Prop
  | .P | .N _ => True
  | _ => False

inductive Sh (a : O) (R : HullFam a) : Tag → O → O → O → O → Prop
  | I : Sh a R .I 0 0 0 II
  | D {i : ℕ} {t : O} : StC i t → t < II → Sh a R (.D i) t 0 0 (dg i t)
  | P {b : O} (hb : B * b < a) : R _ hb (psiIOf (R _ hb)) b → Sh a R .P II b 0 (psiIOf (R _ hb))
  | N {i : ℕ} {π b ν q : O} (hb : ix b ν < a) (hq : q ≤ b) : ν < B → QQ a R i π b q →
      NP i (R _ hb) (R _ ((B_le_ix b ν).trans_lt hb)) (R _ (Bp_lt hq hb)) π b ν q
        (psiNOf i (R _ hb) (R _ ((B_le_ix b ν).trans_lt hb)) (R _ (Bp_lt hq hb)) π b ν q) →
      Sh a R (.N i) π b ν (psiNOf i (R _ hb) (R _ ((B_le_ix b ν).trans_lt hb)) (R _ (Bp_lt hq hb)) π b ν q)
  | cI {i : ℕ} {ρ p S : O} (hp : B * p < a) : Ch a R i ρ p S → Sh a R .J ρ 0 0 (sm (R _ hp ρ) ρ II)
  | cD {i k : ℕ} {ρ p S t t' : O} (hp : B * p < a) : Ch a R i ρ p S → StC k t → t ≤ S → S < dg k t →
      R _ hp ρ (dg k t) → Col (R _ hp ρ) ρ S t t' → Sh a R (.E k) ρ t' 0 (sm (R _ hp ρ) ρ (dg k t))
  | c {i : ℕ} {ρ p S u v w u' v' w' z : O} {τ : Tag} (hp : B * p < a) : Ch a R i ρ p S →
      Sh a R τ u v w z → τ ≠ .I → S < z → S < u → R _ hp ρ z → Col (R _ hp ρ) ρ S u u' →
      Col (R _ hp ρ) ρ S v v' → Col (R _ hp ρ) ρ S w w' → (τ.psi → ix v' w' < a) → u' < nx ρ →
      Sh a R τ u' v' w' (sm (R _ hp ρ) ρ z)

inductive Gen (a : O) (R : HullFam a) (β : O) : O → Prop
  | base {x : O} : x < β → Gen a R β x
  | zero : Gen a R β 0
  | om : Gen a R β Om
  | ii : Gen a R β II
  | add {x y : O} : Gen a R β x → Gen a R β y → Gen a R β (x + y)
  | phi {x y : O} : Gen a R β x → Gen a R β y → Gen a R β (veblen x y)
  | dag {i : ℕ} {x : O} : Gen a R β x → x < II → StC i x → Gen a R β (dg i x)
  | psiO {b : O} (hb : B * b < a) : Gen a R β b →
      R _ hb (psiOmOf (R _ hb)) b → Gen a R β (psiOmOf (R _ hb))
  | psiI {b : O} (hb : B * b < a) : Gen a R β b → R _ hb (psiIOf (R _ hb)) b →
      Gen a R β (psiIOf (R _ hb))
  | psiN {i : ℕ} {π b ν p : O} (hb : ix b ν < a) (hp : p ≤ b) (hν : ν < B) :
      Gen a R β π → Gen a R β b → Gen a R β ν → Gen a R β p →
      NP i (R _ hb) (R _ ((B_le_ix b ν).trans_lt hb)) (R _ (Bp_lt hp hb)) π b ν p
        (psiNOf i (R _ hb) (R _ ((B_le_ix b ν).trans_lt hb)) (R _ (Bp_lt hp hb)) π b ν p) →
      Gen a R β (psiNOf i (R _ hb) (R _ ((B_le_ix b ν).trans_lt hb)) (R _ (Bp_lt hp hb)) π b ν p)
  | coll {i : ℕ} {ρ p S u v w y : O} {τ : Tag} (hbp : B * p < a) : Ch a R i ρ p S →
      Gen a R β ρ → Gen a R β p → Gen a R β u → Gen a R β v → Gen a R β w →
      ρ < y → y < nx ρ → Sh a R τ u v w y → Gen a R β y

def Hull : O → O → O → Prop :=
  WellFounded.fix (C := fun _ => O → O → Prop) Ordinal.lt_wf (fun a R => Gen a R)

theorem Hull_eq (a β x : O) : Hull a β x ↔ Gen a (fun b _ => Hull b) β x := by
  unfold Hull; rw [WellFounded.fix_eq]

noncomputable def psiOm (a : O) : O := psiOmOf (Hull (B * a))
noncomputable def psiI (a : O) : O := psiIOf (Hull (B * a))
noncomputable def psiN (i : ℕ) (π b ν p : O) : O :=
  psiNOf i (Hull (ix b ν)) (Hull (B * b)) (Hull (B * p)) π b ν p
/-- ψ^ν_π(b) is a normal form with value below π. -/
abbrev NF (i : ℕ) (π b ν p : O) : Prop :=
  NP i (Hull (ix b ν)) (Hull (B * b)) (Hull (B * p)) π b ν p (psiN i π b ν p)

abbrev HC (a : O) := Ch a (fun b _ => Hull b)
abbrev HQ (a : O) := QQ a (fun b _ => Hull b)
/-- x[ρ/S] = y  (p = p₀(ρ)). -/
abbrev CL (ρ p S : O) : O → O → Prop := Col (Hull (B * p) ρ) ρ S
abbrev HS (a : O) := Sh a (fun b _ => Hull b)
/-- The collapse of a strongly critical z > S. -/
noncomputable abbrev sv (ρ p z : O) : O := sm (Hull (B * p) ρ) ρ z

theorem Ch_mono {i : ℕ} {a a' ρ p S : O} (ha : a ≤ a') (h : HC a i ρ p S) : HC a' i ρ p S := by
  induction h with
  | base hb h1 h2 h3 h4 => exact .base (hb.trans_le ha) h1 h2 h3 h4
  | step hb hp h1 _ h3 ih => exact .step (hb.trans_le ha) hp h1 ih h3
theorem QQ_mono {i : ℕ} {a a' π b q : O} (ha : a ≤ a') (h : HQ a i π b q) : HQ a' i π b q :=
  h.imp id (fun ⟨S, h⟩ => ⟨S, Ch_mono ha h⟩)
theorem Sh_mono {a a' u v w z : O} {τ : Tag} (ha : a ≤ a') (h : HS a τ u v w z) : HS a' τ u v w z := by
  induction h with
  | I => exact .I
  | D h1 h2 => exact .D h1 h2
  | P hb h => exact .P (hb.trans_le ha) h
  | N hb hq h1 h2 h3 => exact .N (hb.trans_le ha) hq h1 (QQ_mono ha h2) h3
  | cI hp h => exact .cI (hp.trans_le ha) (Ch_mono ha h)
  | cD hp h h1 h2 h3 h4 h5 => exact .cD (hp.trans_le ha) (Ch_mono ha h) h1 h2 h3 h4 h5
  | c hp h _ h1 h2 h3 h4 h5 h6 h7 h8 h9 ih =>
    exact .c (hp.trans_le ha) (Ch_mono ha h) ih h1 h2 h3 h4 h5 h6 h7 (fun q => (h8 q).trans_le ha) h9

theorem Gen_mono {a a' β β' : O} (ha : a ≤ a') (hβ : β ≤ β') {x : O}
    (h : Gen a (fun b _ => Hull b) β x) : Gen a' (fun b _ => Hull b) β' x := by
  induction h with
  | base hx => exact .base (lt_of_lt_of_le hx hβ)
  | zero => exact .zero
  | om => exact .om
  | ii => exact .ii
  | add _ _ ih1 ih2 => exact .add ih1 ih2
  | phi _ _ ih1 ih2 => exact .phi ih1 ih2
  | dag _ hx hc ih => exact .dag ih hx hc
  | psiO hb _ h2 ih => exact .psiO (lt_of_lt_of_le hb ha) ih h2
  | psiI hb _ h2 ih => exact .psiI (lt_of_lt_of_le hb ha) ih h2
  | psiN hb hp hν _ _ _ _ h ih1 ih2 ih3 ih4 =>
    exact .psiN (lt_of_lt_of_le hb ha) hp hν ih1 ih2 ih3 ih4 h
  | coll hbp hc _ _ _ _ _ hz hm hs i1 i2 i3 i4 i5 =>
    exact .coll (hbp.trans_le ha) (Ch_mono ha hc) i1 i2 i3 i4 i5 hz hm (Sh_mono ha hs)

theorem Hull_mono {a a' β β' x : O} (ha : a ≤ a') (hβ : β ≤ β') (h : Hull a β x) :
    Hull a' β' x := by
  rw [Hull_eq] at h ⊢; exact Gen_mono ha hβ h

/-! ### The index -/

theorem II_pos : (0 : O) < II := Z2Consistency.Sem.zero_lt_II
theorem B_reg : Reg B := ⟨_, Cardinal.isRegular_succ II_inacc.aleph0_lt.le,
  II_inacc.aleph0_lt.trans (Order.lt_succ _), rfl⟩
theorem II_lt_B : II < B := Cardinal.ord_lt_ord.2 (Order.lt_succ _)
theorem B_pos : (0 : O) < B := B_reg.pos
theorem B_lt {b c : O} : B * b < B * c ↔ b < c := mul_lt_mul_iff_right₀ B_pos
theorem B_le {b c : O} (h : b ≤ c) : B * b ≤ B * c := mul_le_mul_right h _

theorem ix_lt_B {b c ν : O} (h : b < c) (hν : ν < B) : ix b ν < B * c :=
  calc ix b ν < B * b + B := (add_lt_add_iff_left _).2 hν
    _ = B * (b + 1) := by rw [mul_add, mul_one]
    _ ≤ B * c := mul_le_mul_right (Order.add_one_le_of_lt h) _
theorem ix_zero (b : O) : ix b 0 = B * b := by simp [ix]
theorem ix_mono {b ν μ : O} (h : ν < μ) : ix b ν < ix b μ := (add_lt_add_iff_left _).2 h

/-- The index of a ψ-shape is below a. -/
theorem Sh.ix {a u v w z : O} {τ : Tag} (h : HS a τ u v w z) (hτ : τ.psi) : ix v w < a := by
  cases h with
  | I | D _ _ | cI _ _ | cD _ _ _ _ _ _ _ => exact hτ.elim
  | P hb _ => rw [ix_zero]; exact hb
  | N hb _ _ _ _ => exact hb
  | c _ _ _ _ _ _ _ _ _ _ h _ => exact h hτ

end Z2Consistency.F4.Sem
