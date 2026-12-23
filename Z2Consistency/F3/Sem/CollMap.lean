/-
  F3/Sem/CollMap.lean
  ===================
  The Mostowski collapse on ordinals.  Fix ρ < S regular and a set M of size ≤ |ρ| (later
  M = M_ρ = C_{p₀(ρ)}(ρ)).  `sm M ρ` maps M into the interval (ρ, ρ⁺), strictly increasing, with
  values closed under + and φ.  `Col M ρ S x y` ("y = x[ρ/S]", Def. 3.33) extends it:
  identity below ρ, S ↦ ρ, `sm` on strongly critical x > S, homomorphic for +, φ in normal form.
  Main result: `Col.mono` (strictly increasing), hence `Col.inj`.
-/
import Z2Consistency.F2.Sem.Basic

namespace Z2Consistency.F3.Sem
set_option linter.all false
open Cardinal Ordinal Set
open Z2Consistency.F2.Sem
open Z2Consistency.Sem (O Om II principal_mul_omega0 principal_mul_omega0_le decomp_unique
  veblen_lt_ord add_lt_ord)

/-- Closed under + and φ. -/
def Crt (z : O) : Prop := 0 < z ∧ ∀ u < z, ∀ v < z, u + v < z ∧ veblen u v < z
theorem Crt.prin {z : O} (h : Crt z) : IsPrincipal (· + ·) z := fun u v hu hv => (h.2 u hu v hv).1
theorem crt_ord {c : Cardinal.{1}} (h : ℵ₀ < c) : Crt c.ord :=
  ⟨Cardinal.ord_pos.2 (Cardinal.aleph0_pos.trans h), fun u hu v hv => ⟨add_lt_ord h hu hv, veblen_lt_ord h hu hv⟩⟩
theorem reg_crt {κ : O} (h : Reg κ) : Crt κ := by obtain ⟨c, -, h2, rfl⟩ := h; exact crt_ord h2

/-- ρ⁺. -/
noncomputable def nx (ρ : O) : O := (Order.succ ρ.card).ord
theorem lt_nx (ρ : O) : ρ < nx ρ := Cardinal.lt_ord.2 (Order.lt_succ _)
theorem nx_reg {ρ : O} (h : Reg ρ) : Reg (nx ρ) := by
  obtain ⟨c, h1, h2, rfl⟩ := h
  refine ⟨Order.succ c, Cardinal.isRegular_succ h2.le, h2.trans (Order.lt_succ _), ?_⟩
  unfold nx; rw [Cardinal.card_ord]
theorem nx_le {ρ z : O} (h : Reg z) (hl : ρ < z) : nx ρ ≤ z := by
  obtain ⟨c, h1, h2, rfl⟩ := h
  exact Cardinal.ord_le_ord.2 (Order.succ_le_of_lt (Cardinal.lt_ord.1 hl))

theorem crt_unb (δ : O) : ∃ z, δ < z ∧ Crt z := by
  refine ⟨(Order.succ (max ℵ₀ δ.card)).ord, ?_, crt_ord ((le_max_left _ _).trans_lt (Order.lt_succ _))⟩
  exact Cardinal.lt_ord.2 ((le_max_right _ _).trans_lt (Order.lt_succ _))
theorem crt_unb_reg {κ δ : O} (h : Reg κ) (hδ : δ < κ) : ∃ z, δ < z ∧ z < κ ∧ Crt z := by
  have c := reg_crt h
  have := (club_cl h (f := fun γ => max (γ + γ) (veblen γ γ))
    (fun γ q => max_lt (c.2 γ q γ q).1 (c.2 γ q γ q).2) δ hδ).1 δ hδ
  obtain ⟨z, ⟨h1, h2⟩, -, h3⟩ := this
  refine ⟨z, h1, h3, zero_le.trans_lt h1, fun u hu v hv => ?_⟩
  have m := h2 (max u v) (max_lt hu hv)
  rw [max_lt_iff] at m
  refine ⟨(add_le_add (le_max_left _ _) (le_max_right _ _)).trans_lt m.1, ?_⟩
  exact ((veblen_left_monotone v (le_max_left u v)).trans
    ((veblen_right_strictMono _).monotone (le_max_right u v))).trans_lt m.2

/-! ### The map on strongly critical points -/

noncomputable def sm (M : O → Prop) (ρ : O) : O → O :=
  WellFounded.fix (C := fun _ => O) Ordinal.lt_wf
    (fun x R => sInf {z | ρ < z ∧ Crt z ∧ ∀ y, ∀ h : y < x, M y → R y h < z})
theorem sm_eq (M : O → Prop) (ρ x : O) :
    sm M ρ x = sInf {z | ρ < z ∧ Crt z ∧ ∀ y, y < x → M y → sm M ρ y < z} := by
  conv_lhs => unfold sm
  rw [WellFounded.fix_eq]; rfl
theorem sm_spec (M : O → Prop) (ρ x : O) :
    ρ < sm M ρ x ∧ Crt (sm M ρ x) ∧ ∀ y, y < x → M y → sm M ρ y < sm M ρ x := by
  have ne : {z | ρ < z ∧ Crt z ∧ ∀ y, y < x → M y → sm M ρ y < z}.Nonempty := by
    have hb : BddAbove (sm M ρ '' Iio x) := Ordinal.bddAbove_of_small
    obtain ⟨b, hb⟩ := hb
    obtain ⟨z, h1, h2⟩ := crt_unb (max ρ b)
    exact ⟨z, (le_max_left _ _).trans_lt h1, h2,
      fun y hy _ => ((hb ⟨y, hy, rfl⟩).trans (le_max_right _ _)).trans_lt h1⟩
  have := csInf_mem ne
  rw [← sm_eq] at this; exact this
theorem sm_lt {M : O → Prop} {ρ : O} (h : Reg ρ) (hM : #{x | M x} ≤ Cardinal.lift.{2} ρ.card) :
    ∀ x, sm M ρ x < nx ρ := by
  have hN := nx_reg h
  intro x
  induction x using WellFoundedLT.induction with
  | _ x ih =>
  let s : Set O := {z | ∃ y, y < x ∧ M y ∧ sm M ρ y = z}
  have hs : #s < (Ordinal.lift.{2} (nx ρ)).cof := by
    have hc : (Order.succ ρ.card).IsRegular := by
      obtain ⟨c, h1, h2, rfl⟩ := h; rw [Cardinal.card_ord]; exact Cardinal.isRegular_succ h2.le
    unfold nx; rw [← Ordinal.lift_cof, hc.cof_ord]
    refine lt_of_le_of_lt ?_ (Cardinal.lift_lt.2 (Order.lt_succ _))
    refine le_trans ?_ hM
    refine Cardinal.mk_le_of_injective (f := fun z : s => (⟨Classical.choose z.2, (Classical.choose_spec z.2).2.1⟩ : {x | M x})) ?_
    intro a b e
    have e' : Classical.choose a.2 = Classical.choose b.2 := congrArg Subtype.val e
    apply Subtype.ext
    rw [← (Classical.choose_spec a.2).2.2, ← (Classical.choose_spec b.2).2.2, e']
  have hsm : ∀ z ∈ s, z < nx ρ := by rintro _ ⟨y, hy, -, rfl⟩; exact ih y hy
  have hν := sSup_add_one_lt_of_lt_cof hs hsm
  have hbd : BddAbove ((· + 1) '' s) := ⟨nx ρ, by
    rintro _ ⟨y, hy, rfl⟩; exact Order.add_one_le_of_lt (hsm y hy)⟩
  obtain ⟨z, h1, h2, h3⟩ := crt_unb_reg hN (max_lt (lt_nx ρ) hν)
  rw [sm_eq]
  refine lt_of_le_of_lt (csInf_le' ⟨(le_max_left _ _).trans_lt h1, h3, fun y hy hm => ?_⟩) h2
  exact ((Order.lt_add_one_iff.2 le_rfl).trans_le (le_csSup hbd ⟨_, ⟨y, hy, hm, rfl⟩, rfl⟩)).trans
    ((le_max_right _ _).trans_lt h1)

/-! ### The collapse relation -/

inductive Col (M : O → Prop) (ρ S : O) : O → O → Prop
  | lo {x : O} : x < ρ → Col M ρ S x x
  | tp : Col M ρ S S ρ
  | sc {x : O} : Crt x → S < x → M x → Col M ρ S x (sm M ρ x)
  | add {a b a' b' : O} : IsPrincipal (· + ·) a → ρ ≤ a → 0 < b → b < a * ω →
      Col M ρ S a a' → Col M ρ S b b' → Col M ρ S (a + b) (a' + b')
  | phi {a b a' b' : O} : a < veblen a b → b < veblen a b → ρ ≤ veblen a b → (b = 0 → ¬ Crt a) →
      Col M ρ S a a' → Col M ρ S b b' → Col M ρ S (veblen a b) (veblen a' b')

variable {M : O → Prop} {ρ S : O}

theorem veb_prin (a b : O) : IsPrincipal (· + ·) (veblen a b) := by
  obtain ⟨c, hc⟩ := veblen_mem_range_opow a b
  rw [← hc]; exact isPrincipal_add_omega0_opow c
theorem sum_not_prin {a b : O} (ha : IsPrincipal (· + ·) a) (h0 : 0 < a) (hb : 0 < b) (h : b < a * ω) :
    ¬ IsPrincipal (· + ·) (a + b) := by
  intro hp
  have h1 : a < a + b := lt_add_of_pos_right _ hb
  have h2 : b < a + b := by
    rcases (le_add_self : b ≤ a + b).lt_or_eq with h' | h'
    · exact h'
    · exact absurd (add_eq_right_iff_mul_omega0_le.1 h'.symm) (not_le.2 h)
  exact _root_.lt_irrefl _ (hp h1 h2)

section
variable (hρ : Reg ρ) (hS : Reg S) (hl : ρ < S)
include hρ hS hl

theorem Col.dom {x y : O} (h : Col M ρ S x y) : (x < ρ ∧ y = x) ∨ (S ≤ x ∧ ρ ≤ y) := by
  induction h with
  | lo h => exact Or.inl ⟨h, rfl⟩
  | tp => exact Or.inr ⟨le_rfl, le_rfl⟩
  | sc _ h _ => exact Or.inr ⟨h.le, (sm_spec _ _ _).1.le⟩
  | add _ h _ _ _ _ ih _ =>
    rcases ih with ⟨h', -⟩ | ⟨h1, h2⟩
    · exact absurd h' h.not_gt
    · exact Or.inr ⟨h1.trans le_self_add, h2.trans le_self_add⟩
  | phi _ _ h _ _ _ i1 i2 =>
    right
    rcases i1 with ⟨q1, -⟩ | ⟨q1, q2⟩
    · rcases i2 with ⟨r1, -⟩ | ⟨r1, r2⟩
      · exact absurd ((reg_crt hρ).2 _ q1 _ r1).2 h.not_gt
      · exact ⟨r1.trans (right_le_veblen _ _), r2.trans (right_le_veblen _ _)⟩
    · exact ⟨q1.trans (left_le_veblen _ _), q2.trans (left_le_veblen _ _)⟩

theorem Col.pos {x y : O} (h : Col M ρ S x y) (h0 : 0 < x) : 0 < y := by
  rcases h.dom hρ hS hl with ⟨-, rfl⟩ | ⟨-, h⟩
  · exact h0
  · exact hρ.pos.trans_le h

theorem Col.prin {x y : O} (h : Col M ρ S x y) (hx : IsPrincipal (· + ·) x) : IsPrincipal (· + ·) y := by
  cases h with
  | lo _ => exact hx
  | tp => exact (reg_crt hρ).prin
  | sc _ _ _ => exact (sm_spec _ _ _).2.1.prin
  | add ha h1 h2 h3 _ _ => exact absurd hx (sum_not_prin ha (hρ.pos.trans_le h1) h2 h3)
  | phi _ _ _ _ _ _ => exact veb_prin _ _

theorem crt_ne_add {a b : O} (ha : IsPrincipal (· + ·) a) (h0 : ρ ≤ a) (hb : 0 < b) (h : b < a * ω) :
    ¬ Crt (a + b) := fun c => sum_not_prin ha (hρ.pos.trans_le h0) hb h c.prin
omit hρ hS hl in
theorem crt_ne_veb {a b : O} (ha : a < veblen a b) (hb : b < veblen a b) : ¬ Crt (veblen a b) :=
  fun c => _root_.lt_irrefl _ (c.2 a ha b hb).2

/-- The collapse is a function. -/
theorem Col.fn {x y : O} (h : Col M ρ S x y) : ∀ {z}, Col M ρ S x z → y = z := by
  have lo' : ∀ {x z : O}, x < ρ → Col M ρ S x z → x = z := by
    intro x z hx h
    rcases h.dom hρ hS hl with ⟨-, h⟩ | ⟨h, -⟩
    · exact h.symm
    · exact absurd (hx.trans hl) h.not_gt
  have cr : ∀ {x z : O}, Crt x → S ≤ x → Col M ρ S x z → (x = S ∧ z = ρ) ∨ (S < x ∧ z = sm M ρ x) := by
    intro x z hc hx h
    cases h with
    | lo h => exact absurd (h.trans hl) hx.not_gt
    | tp => exact Or.inl ⟨rfl, rfl⟩
    | sc _ h _ => exact Or.inr ⟨h, rfl⟩
    | add h1 h2 h3 h4 _ _ => exact absurd hc (crt_ne_add hρ hS hl h1 h2 h3 h4)
    | phi h1 h2 _ _ _ _ => exact absurd hc (crt_ne_veb h1 h2)
  induction h with
  | lo h => intro z h'; exact lo' h h'
  | tp =>
    intro z h'
    rcases cr (reg_crt hS) le_rfl h' with ⟨-, h⟩ | ⟨h, -⟩
    · exact h.symm
    · exact absurd h (_root_.lt_irrefl _)
  | sc hc h _ =>
    intro z h'
    rcases cr hc h.le h' with ⟨e, -⟩ | ⟨-, h⟩
    · exact absurd e h.ne'
    · exact h.symm
  | @add a b a' b' h1 h2 h3 h4 _ _ i1 i2 =>
    intro z h'
    generalize e : a + b = w at h'
    cases h' with
    | lo h => rw [← e] at h; exact absurd (le_self_add.trans_lt h) h2.not_gt
    | tp => exact absurd (reg_crt hS) (e ▸ crt_ne_add hρ hS hl h1 h2 h3 h4)
    | sc c _ _ => exact absurd c (e ▸ crt_ne_add hρ hS hl h1 h2 h3 h4)
    | add g1 g2 g3 g4 c1 c2 =>
      obtain ⟨rfl, rfl⟩ := decomp_unique h1 g1 (hρ.pos.trans_le h2) (hρ.pos.trans_le g2) h4 g4 e
      rw [i1 c1, i2 c2]
    | phi _ _ _ _ _ _ => exact absurd (veb_prin _ _) (e ▸ sum_not_prin h1 (hρ.pos.trans_le h2) h3 h4)
  | @phi a b a' b' h1 h2 h3 h4 _ _ i1 i2 =>
    intro z h'
    generalize e : veblen a b = w at h'
    cases h' with
    | lo h => rw [← e] at h; exact absurd h h3.not_gt
    | tp => exact absurd (reg_crt hS) (e ▸ crt_ne_veb h1 h2)
    | sc c _ _ => exact absurd c (e ▸ crt_ne_veb h1 h2)
    | add g1 g2 g3 g4 _ _ => exact absurd (veb_prin a b) (e ▸ sum_not_prin g1 (hρ.pos.trans_le g2) g3 g4)
    | phi g1 g2 _ _ c1 c2 =>
      rcases veblen_eq_veblen_iff.1 e with ⟨rfl, rfl⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · rw [i1 c1, i2 c2]
      · exact absurd h2 (by rw [e, ← h]; exact _root_.lt_irrefl _)
      · exact absurd g2 (by rw [← e, h]; exact _root_.lt_irrefl _)

omit hρ hS hl in
theorem prin_le {x a b : O} (hx : IsPrincipal (· + ·) x) (ha : IsPrincipal (· + ·) a) (h0 : 0 < a)
    (h : x < a * ω) : x ≤ a := by
  by_contra hc; push Not at hc
  exact absurd h (principal_mul_omega0_le ha hx h0 hc).not_gt

omit hρ hS hl in
theorem crt_fix {c z : O} (hz : Crt z) (hc : c < z) : veblen c z ≤ z := by
  by_contra h; push Not at h
  have lim : Order.IsSuccLimit z := by
    refine ⟨by rw [isMin_iff_eq_bot]; exact hz.1.ne', fun y hy => ?_⟩
    have h1 : (1 : O) < z := by
      have := (hz.2 0 hz.1 0 hz.1).2
      simpa using this
    exact hy.2 (Order.lt_add_one_iff.2 le_rfl) (hz.2 y hy.lt 1 h1).1
  obtain ⟨w, hw, hz'⟩ := ((isNormal_veblen c).lt_iff_exists_lt lim).1 h
  exact absurd (hz.2 c hc w hw).2 hz'.not_gt

/-- **The collapse is strictly increasing.** -/
theorem Col.mono : ∀ (y x : O) {x' y' : O}, Col M ρ S x x' → Col M ρ S y y' → x < y → x' < y' := by
  intro y
  induction y using WellFoundedLT.induction with
  | _ y ihy =>
  intro x
  induction x using WellFoundedLT.induction with
  | _ x ihx =>
  intro x' y' hx hy hxy
  -- ≤-version for smaller right-hand sides
  have le' : ∀ {u v u' v' : O}, v < y → Col M ρ S u u' → Col M ρ S v v' → u ≤ v → u' ≤ v' := by
    intro u v u' v' hv h1 h2 h
    rcases h.lt_or_eq with h | rfl
    · exact (ihy v hv u h1 h2 h).le
    · exact (h1.fn hρ hS hl h2).le
  -- tails stay small
  have tl : ∀ {b b' : O}, Col M ρ S b b' → ∀ {a a' : O}, a < y → IsPrincipal (· + ·) a → 0 < a →
      Col M ρ S a a' → b < a * ω → b' < a' * ω := by
    intro b b' h
    have A : ∀ {b b' a a' : O}, Col M ρ S b b' → IsPrincipal (· + ·) b → a < y → IsPrincipal (· + ·) a → 0 < a →
        Col M ρ S a a' → b < a * ω → b' < a' * ω := by
      intro b b' a a' h hb ha pa a0 ca hlt
      have := le' ha h ca (prin_le (a := a) (b := 0) hb pa a0 hlt)
      exact this.trans_lt (principal_mul_omega0 (ca.prin hρ hS hl pa) (ca.pos hρ hS hl a0)).2
    induction h with
    | @lo b h =>
      intro a a' ha pa a0 ca hlt
      rcases ca.dom hρ hS hl with ⟨-, rfl⟩ | ⟨-, h'⟩
      · exact hlt
      · exact (h.trans_le h').trans (principal_mul_omega0 (ca.prin hρ hS hl pa) (ca.pos hρ hS hl a0)).2
    | tp => intro a a' ha pa a0 ca hlt; exact A .tp (reg_crt hS).prin ha pa a0 ca hlt
    | sc c h m => intro a a' ha pa a0 ca hlt; exact A (.sc c h m) c.prin ha pa a0 ca hlt
    | phi h1 h2 h3 h4 c1 c2 _ _ =>
      intro a a' ha pa a0 ca hlt; exact A (.phi h1 h2 h3 h4 c1 c2) (veb_prin _ _) ha pa a0 ca hlt
    | @add e f e' f' h1 h2 h3 h4 c1 c2 _ i2 =>
      intro a a' ha pa a0 ca hlt
      have e0 := hρ.pos.trans_le h2
      have hea : e ≤ a := prin_le (b := 0) h1 pa a0 (le_self_add.trans_lt hlt)
      have hea' := le' ha c1 ca hea
      have q := i2 (hea.trans_lt ha) h1 e0 c1 h4
      have r := principal_mul_omega0 (c1.prin hρ hS hl h1) (c1.pos hρ hS hl e0)
      exact (r.1 r.2 q).trans_le (mul_le_mul_left hea' _)
  cases hy with
  | lo h =>
    rcases hx.dom hρ hS hl with ⟨-, rfl⟩ | ⟨h', -⟩
    · exact hxy
    · exact absurd (hxy.trans (h.trans hl)) h'.not_gt
  | tp =>
    rcases hx.dom hρ hS hl with ⟨h, rfl⟩ | ⟨h', -⟩
    · exact h
    · exact absurd hxy h'.not_gt
  | sc c hS' m =>
    obtain ⟨s1, s2, s3⟩ := sm_spec M ρ y
    cases hx with
    | lo h => exact h.trans s1
    | tp => exact s1
    | sc _ _ m' => exact s3 x hxy m'
    | @add a b a' b' h1 h2 h3 h4 c1 c2 =>
      have la : a < a + b := lt_add_of_pos_right _ h3
      have lb : b < a + b := by
        rcases (le_add_self : b ≤ a + b).lt_or_eq with h' | h'
        · exact h'
        · exact absurd (add_eq_right_iff_mul_omega0_le.1 h'.symm) (not_le.2 h4)
      exact s2.prin (ihx _ la c1 (.sc c hS' m) (la.trans hxy)) (ihx _ lb c2 (.sc c hS' m) (lb.trans hxy))
    | phi h1 h2 h3 h4 c1 c2 =>
      exact (s2.2 _ (ihx _ h1 c1 (.sc c hS' m) (h1.trans hxy)) _ (ihx _ h2 c2 (.sc c hS' m) (h2.trans hxy))).2
  | @add c d c' d' h1 h2 h3 h4 g1 g2 =>
    have c0 := hρ.pos.trans_le h2
    have ly : c < c + d := lt_add_of_pos_right _ h3
    have ld : d < c + d := by
      rcases (le_add_self : d ≤ c + d).lt_or_eq with h' | h'
      · exact h'
      · exact absurd (add_eq_right_iff_mul_omega0_le.1 h'.symm) (not_le.2 h4)
    have pc := principal_mul_omega0 h1 c0
    have yb : c + d < c * ω := pc.1 pc.2 h4
    have d0' := g2.pos hρ hS hl h3
    have P : ∀ {x x' : O}, Col M ρ S x x' → IsPrincipal (· + ·) x → x < c + d → x' < c' + d' := by
      intro x x' hx px hxy
      have := le' ly hx g1 (prin_le (b := 0) px h1 c0 (hxy.trans yb))
      exact this.trans_lt (lt_add_of_pos_right _ d0')
    cases hx with
    | lo h =>
      rcases g1.dom hρ hS hl with ⟨q, -⟩ | ⟨-, q⟩
      · exact absurd q h2.not_gt
      · exact (h.trans_le q).trans_le le_self_add
    | tp => exact P .tp (reg_crt hS).prin hxy
    | sc a1 a2 a3 => exact P (.sc a1 a2 a3) a1.prin hxy
    | phi a1 a2 a3 a4 a5 a6 => exact P (.phi a1 a2 a3 a4 a5 a6) (veb_prin _ _) hxy
    | @add a b a' b' a1 a2 a3 a4 a5 a6 =>
      have a0 := hρ.pos.trans_le a2
      rcases lt_trichotomy a c with h | rfl | h
      · have q := principal_mul_omega0_le a1 h1 a0 h
        exact ((g1.prin hρ hS hl h1) (ihy c ly a a5 g1 h) (ihy c ly b a6 g1 (a4.trans_le q))).trans_le le_self_add
      · rw [a5.fn hρ hS hl g1]
        exact (add_lt_add_iff_left _).2 (ihy d ld b a6 g2 ((add_lt_add_iff_left _).1 hxy))
      · exact absurd (yb.trans_le (principal_mul_omega0_le h1 a1 c0 h)) (le_self_add.trans_lt hxy).not_gt
  | @phi c d c' d' h1 h2 h3 h4 g1 g2 =>
    have crd : ∀ {d d' : O}, Col M ρ S d d' → Crt d → d < veblen c d → c < veblen c d → d' < veblen c' d' := by
      intro d d' q hc hd _
      have hdc : d ≤ c := by
        by_contra h; push Not at h; exact absurd hd (crt_fix hc h).not_gt
      exact (lt_veblen _).trans_le (veblen_left_monotone _ (le' h1 q g1 hdc))
    have dm : d' < veblen c' d' := by
      have g2' := g2
      cases g2 with
      | lo h =>
        rcases g1.dom hρ hS hl with ⟨q, -⟩ | ⟨-, q⟩
        · exact absurd ((reg_crt hρ).2 _ q _ h).2 h3.not_gt
        · exact (h.trans_le q).trans_le (left_le_veblen _ _)
      | tp => exact crd g2' (reg_crt hS) h2 h1
      | sc a1 _ _ => exact crd g2' a1 h2 h1
      | @add e f e' f' a1 a2 a3 a4 a5 a6 =>
        refine (right_le_veblen _ _).lt_of_ne fun q => ?_
        have e0 := hρ.pos.trans_le a2
        refine sum_not_prin (a5.prin hρ hS hl a1) (a5.pos hρ hS hl e0) (a6.pos hρ hS hl a3)
          (tl a6 (le_self_add.trans_lt h2) a1 e0 a5 a4) ?_
        rw [q]; exact veb_prin _ _
      | @phi e f e' f' a1 a2 a3 a4 a5 a6 =>
        have hec : e ≤ c := by
          by_contra h; push Not at h
          rw [veblen_veblen_of_lt h] at h2; exact _root_.lt_irrefl _ h2
        have hec' := le' h1 a5 g1 hec
        rw [veblen_lt_veblen_veblen_iff hec']
        exact (ihy _ h2 f a6 g2' a2).trans_le (veblen_left_monotone _ hec')
    have cm : c' < veblen c' d' := by
      rcases eq_or_ne d 0 with rfl | d0
      · have : d' = 0 := (g2.fn hρ hS hl (.lo hρ.pos))
        subst this
        have g1' := g1
        cases g1 with
        | lo h => exact absurd ((reg_crt hρ).2 _ h _ hρ.pos).2 h3.not_gt
        | tp => exact absurd (reg_crt hS) (h4 rfl)
        | sc a1 _ _ => exact absurd a1 (h4 rfl)
        | @add e f e' f' a1 a2 a3 a4 a5 a6 =>
          refine (left_le_veblen _ _).lt_of_ne fun q => ?_
          have e0 := hρ.pos.trans_le a2
          refine sum_not_prin (a5.prin hρ hS hl a1) (a5.pos hρ hS hl e0) (a6.pos hρ hS hl a3)
            (tl a6 (le_self_add.trans_lt h1) a1 e0 a5 a4) ?_
          rw [q]; exact veb_prin _ _
        | @phi e f e' f' a1 a2 a3 a4 a5 a6 =>
          have j1 := ihy _ h1 e a5 g1' a1
          have j2 := ihy _ h1 f a6 g1' a2
          refine (left_le_veblen _ _).lt_of_ne fun q => ?_
          have q' : veblen e' (veblen e' f') = veblen e' f' := by
            conv_lhs => rw [q]
            rw [veblen_veblen_of_lt j1, ← q]
          have := (veblen_right_strictMono e') j2
          rw [q'] at this
          exact _root_.lt_irrefl _ this
      · exact (left_le_veblen c' 0).trans_lt ((veblen_right_strictMono _) (g2.pos hρ hS hl (pos_iff_ne_zero.2 d0)))
    have Q : ∀ {x x' : O}, Col M ρ S x x' → Crt x → x < veblen c d → x' < veblen c' d' := by
      intro x x' hx cx hxy
      by_cases a : x ≤ c
      · exact (le' h1 hx g1 a).trans_lt cm
      · by_cases b : x ≤ d
        · exact (le' h2 hx g2 b).trans_lt dm
        · push Not at a b; exact absurd (cx.2 c a d b).2 hxy.not_gt
    cases hx with
    | lo h =>
      rcases (Col.phi h1 h2 h3 h4 g1 g2).dom hρ hS hl with ⟨q, -⟩ | ⟨-, q⟩
      · exact absurd q h3.not_gt
      · exact h.trans_le q
    | tp => exact Q .tp (reg_crt hS) hxy
    | sc a1 a2 a3 => exact Q (.sc a1 a2 a3) a1 hxy
    | @add a b a' b' a1 a2 a3 a4 a5 a6 =>
      have la : a < a + b := lt_add_of_pos_right _ a3
      have lb : b < a + b := by
        rcases (le_add_self : b ≤ a + b).lt_or_eq with h' | h'
        · exact h'
        · exact absurd (add_eq_right_iff_mul_omega0_le.1 h'.symm) (not_le.2 a4)
      exact (veb_prin c' d') (ihx _ la a5 (.phi h1 h2 h3 h4 g1 g2) (la.trans hxy))
        (ihx _ lb a6 (.phi h1 h2 h3 h4 g1 g2) (lb.trans hxy))
    | @phi a b a' b' a1 a2 a3 a4 a5 a6 =>
      rcases veblen_lt_veblen_iff.1 hxy with ⟨rfl, h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [a5.fn hρ hS hl g1]; exact (veblen_right_strictMono _) (ihy d h2 b a6 g2 h)
      · exact veblen_lt_veblen_iff.2 (Or.inr (Or.inl ⟨ihy c h1 a a5 g1 h,
          ihx _ a2 a6 (.phi h1 h2 h3 h4 g1 g2) h'⟩))
      · exact (ihy d h2 _ (.phi a1 a2 a3 a4 a5 a6) g2 h').trans dm

theorem Col.inj {x y z : O} (h : Col M ρ S x z) (h' : Col M ρ S y z) : x = y := by
  rcases lt_trichotomy x y with q | q | q
  · exact absurd (Col.mono hρ hS hl _ _ h h' q) (_root_.lt_irrefl _)
  · exact q
  · exact absurd (Col.mono hρ hS hl _ _ h' h q) (_root_.lt_irrefl _)
end
#print axioms Col.inj
section
open Z2Consistency.Sem (veblen_lt_ord add_lt_ord)
theorem _root_.Z2Consistency.F2.Sem.Reg.radd {κ u v : O} (h : Reg κ) (hu : u < κ) (hv : v < κ) : u + v < κ := by
  obtain ⟨c, -, h2, rfl⟩ := h; exact add_lt_ord h2 hu hv
theorem _root_.Z2Consistency.F2.Sem.Reg.rveb {κ u v : O} (h : Reg κ) (hu : u < κ) (hv : v < κ) : veblen u v < κ := by
  obtain ⟨c, -, h2, rfl⟩ := h; exact veblen_lt_ord h2 hu hv
theorem _root_.Z2Consistency.F2.Sem.Reg.rprin {κ : O} (h : Reg κ) : IsPrincipal (· + ·) κ := fun _ _ hu hv => h.radd hu hv
end
end Z2Consistency.F3.Sem
