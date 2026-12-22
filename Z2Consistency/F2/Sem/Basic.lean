/-
  F2/Sem/Basic.lean
  =================
  Clubs, stationary sets, the large-cardinal hypothesis `LC`, the † function, and the
  Mahlo-type classes M_C(ν).

  Hypothesis `LC`: the cardinals c with DIAGONAL STATIONARY REFLECTION (`DSR c`) are unbounded
  below 𝕀 = univ.  DSR c says: c is regular uncountable and for every family (A_i)_{i<c} of
  stationary subsets of c, the regular uncountable κ < c such that A_i ∩ κ is stationary in κ
  for all i < κ form a stationary subset of c.  Every weakly compact (Π¹₁-indescribable)
  cardinal has this property, so `LC` follows from "weakly compact cardinals are unbounded
  below 𝕀".  It replaces Arai's shrewd cardinals in Lemmas 3.18/3.19 for this fragment.
-/
import Z2Consistency.Sem.Converse

namespace Z2Consistency.F2.Sem
set_option linter.all false
open Cardinal Ordinal Set
open Z2Consistency.Sem (O Om II II_inacc)

/-- D is closed and unbounded in κ. -/
def Club (D : Set O) (κ : O) : Prop :=
  (∀ δ < κ, ∃ x ∈ D, δ < x ∧ x < κ) ∧
  (∀ x < κ, 0 < x → (∀ δ < x, ∃ y ∈ D, δ < y ∧ y < x) → x ∈ D)
/-- X ∩ κ is stationary in κ. -/
def Stat (X : Set O) (κ : O) : Prop := ∀ D, Club D κ → ∃ x ∈ X, x ∈ D ∧ x < κ
/-- κ is (the initial ordinal of) a regular uncountable cardinal. -/
def Reg (κ : O) : Prop := ∃ c : Cardinal.{1}, c.IsRegular ∧ ℵ₀ < c ∧ κ = c.ord
/-- Diagonal stationary reflection. -/
def DSR (c : Cardinal.{1}) : Prop := c.IsRegular ∧ ℵ₀ < c ∧ ∀ A : O → Set O,
  (∀ i < c.ord, Stat (A i) c.ord) → Stat {κ | Reg κ ∧ ∀ i < κ, Stat (A i) κ} c.ord
/-- **The large-cardinal hypothesis.** -/
def LC : Prop := ∀ x < II, ∃ c, DSR c ∧ x < c.ord ∧ c.ord < II

class HasLC : Prop where
  out : LC

/-! ### Closure points -/

def Cl (f : O → O) (x : O) : Prop := ∀ γ < x, f γ < x

theorem Reg.lim {κ : O} (h : Reg κ) : Order.IsSuccLimit κ := by
  obtain ⟨c, h1, h2, rfl⟩ := h; exact isSuccLimit_ord h2.le
theorem Reg.pos {κ : O} (h : Reg κ) : 0 < κ := h.lim.bot_lt

theorem bdd_image {κ : O} (h : Reg κ) {f : O → O} (hf : ∀ γ < κ, f γ < κ) {β : O} (hβ : β < κ) :
    ∃ ν < κ, ∀ γ < β, f γ < ν := by
  obtain ⟨c, hc, hc0, rfl⟩ := h
  let s : Set O := f '' Iio β
  have hs : #s < (Ordinal.lift.{2} c.ord).cof := by
    rw [← Ordinal.lift_cof, hc.cof_ord]
    calc #s ≤ #(Iio β) := Cardinal.mk_image_le
      _ = Cardinal.lift.{2} β.card := by rw [cardinalMk_Iio]
      _ < Cardinal.lift.{2} c := Cardinal.lift_lt.2 (Cardinal.lt_ord.1 hβ)
  have hsm : ∀ x ∈ s, x < c.ord := by rintro _ ⟨γ, hγ, rfl⟩; exact hf γ (lt_trans hγ hβ)
  refine ⟨sSup ((· + 1) '' s), sSup_add_one_lt_of_lt_cof hs hsm, fun γ hγ => ?_⟩
  have hb : BddAbove ((· + 1) '' s) := ⟨c.ord, by
    rintro _ ⟨y, hy, rfl⟩; exact Order.add_one_le_of_lt (hsm y hy)⟩
  exact (Order.lt_add_one_iff.2 le_rfl).trans_le (le_csSup hb ⟨f γ, ⟨γ, hγ, rfl⟩, rfl⟩)

theorem club_cl {κ : O} (h : Reg κ) {f : O → O} (hf : ∀ γ < κ, f γ < κ) (δ : O) (hδ : δ < κ) :
    Club {x | δ < x ∧ Cl f x} κ := by
  refine ⟨fun δ' hδ' => ?_, fun x hx hx0 hl => ⟨?_, fun γ hγ => ?_⟩⟩
  · classical
    let F : O → O := fun β => if q : β < κ then Classical.choose (bdd_image h hf q) else 0
    have hF : ∀ β < κ, F β < κ ∧ ∀ γ < β, f γ < F β := by
      intro β q; simp only [F, q, dite_true]; exact Classical.choose_spec (bdd_image h hf q)
    let g : ℕ → O := fun n => Nat.rec (max δ δ') (fun _ γ => max (γ + 1) (F γ)) n
    have hg : ∀ n, g n < κ := by
      intro n; induction n with
      | zero => exact max_lt hδ hδ'
      | succ n ih => exact max_lt (h.lim.add_one_lt ih) (hF _ ih).1
    have hs : ∀ n, g n < g (n+1) := fun n =>
      (Order.lt_add_one_iff.2 le_rfl).trans_le (le_max_left _ _)
    have lt_sup : ∀ n, g n < ⨆ n, g n := fun n => (hs n).trans_le (Ordinal.le_iSup g (n+1))
    refine ⟨⨆ n, g n, ⟨(le_max_left _ _).trans_lt (lt_sup 0), fun γ hγ => ?_⟩,
      (le_max_right _ _).trans_lt (lt_sup 0), ?_⟩
    · obtain ⟨n, hn⟩ := (Ordinal.lt_iSup_iff (ι := ℕ) (f := g)).1 hγ
      exact ((hF _ (hg n)).2 γ hn).trans_le ((le_max_right _ _).trans (Ordinal.le_iSup g (n+1)))
    · obtain ⟨c, hc, hc0, rfl⟩ := h
      apply Ordinal.lift_iSup_lt_of_lt_cof (β := ℕ) _ hg
      rw [Ordinal.lift_id', hc.cof_ord, Cardinal.mk_nat, Cardinal.lift_aleph0]
      exact hc0
  · obtain ⟨y, hy, -, hyx⟩ := hl 0 hx0; exact hy.1.trans hyx
  · obtain ⟨y, hy, h1, h2⟩ := hl γ hγ; exact (hy.2 γ h1).trans h2

/-- Stationary sets contain closure points. -/
theorem Stat.cl {X : Set O} {κ : O} (hX : Stat X κ) (h : Reg κ) {f : O → O}
    (hf : ∀ γ < κ, f γ < κ) {δ : O} (hδ : δ < κ) : ∃ x ∈ X, δ < x ∧ x < κ ∧ Cl f x := by
  obtain ⟨x, h1, h2, h3⟩ := hX _ (club_cl h hf δ hδ); exact ⟨x, h1, h2.1, h3, h2.2⟩

/-- A club contains all closure points > 0 of a suitable function; so one can intersect. -/
theorem Stat.club_cl {X D : Set O} {κ : O} (hX : Stat X κ) (h : Reg κ) (hD : Club D κ) {f : O → O}
    (hf : ∀ γ < κ, f γ < κ) {δ : O} (hδ : δ < κ) : ∃ x ∈ X, x ∈ D ∧ δ < x ∧ x < κ ∧ Cl f x := by
  classical
  let n : O → O := fun γ => if q : γ < κ then Classical.choose (hD.1 γ q) else 0
  have hn : ∀ γ < κ, n γ ∈ D ∧ γ < n γ ∧ n γ < κ := by
    intro γ q; simp only [n, q, dite_true]; exact Classical.choose_spec (hD.1 γ q)
  obtain ⟨x, h1, h2, h3, h4⟩ := hX.cl h (f := fun γ => max (f γ) (n γ))
    (fun γ q => max_lt (hf γ q) (hn γ q).2.2) hδ
  refine ⟨x, h1, hD.2 x h3 (zero_le.trans_lt h2) fun γ q => ?_, h2, h3,
    fun γ q => (le_max_left _ _).trans_lt (h4 γ q)⟩
  exact ⟨n γ, (hn γ (q.trans h3)).1, (hn γ (q.trans h3)).2.1, (le_max_right _ _).trans_lt (h4 γ q)⟩

theorem stat_univ {κ : O} (h : Reg κ) : Stat Set.univ κ := fun D hD => by
  obtain ⟨x, h1, -, h3⟩ := hD.1 0 h.pos; exact ⟨x, trivial, h1, h3⟩

/-! ### † -/

theorem dgset_ne (x : O) : {c : Cardinal.{1} | max (ℵ_ 1) x.card < c ∧ c.IsRegular ∧
    (DSR c ∨ Cardinal.univ.{0,1} < c)}.Nonempty :=
  ⟨Order.succ (max (max (ℵ_ 1) x.card) Cardinal.univ.{0,1}),
    (le_max_left _ _).trans_lt (Order.lt_succ _),
    Cardinal.isRegular_succ (((Cardinal.aleph0_le_aleph 1).trans (le_max_left _ _)).trans (le_max_left _ _)),
    Or.inr ((le_max_right _ _).trans_lt (Order.lt_succ _))⟩
/-- x^†: the least DSR cardinal above max(ℵ₁, |x|)  (a junk value if there is none ≤ 𝕀). -/
noncomputable def dgC (x : O) : Cardinal.{1} :=
  sInf {c | max (ℵ_ 1) x.card < c ∧ c.IsRegular ∧ (DSR c ∨ Cardinal.univ.{0,1} < c)}
noncomputable def dg (x : O) : O := (dgC x).ord

theorem dgC_spec (x : O) : max (ℵ_ 1) x.card < dgC x ∧ (dgC x).IsRegular ∧
    (DSR (dgC x) ∨ Cardinal.univ.{0,1} < dgC x) := csInf_mem (dgset_ne x)
theorem lt_dg (x : O) : x < dg x :=
  Cardinal.lt_ord.2 ((le_max_right _ _).trans_lt (dgC_spec x).1)
theorem Om_lt_dg (x : O) : Om < dg x :=
  Cardinal.ord_lt_ord.2 ((le_max_left _ _).trans_lt (dgC_spec x).1)
theorem dg_mono {x y : O} (h : x ≤ y) : dg x ≤ dg y := by
  apply Cardinal.ord_le_ord.2
  obtain ⟨h1, h2⟩ := dgC_spec y
  exact csInf_le' ⟨(max_le_max le_rfl (Ordinal.card_le_card h)).trans_lt h1, h2⟩
theorem dg_le_of_lt {x y : O} (h : x < dg y) : dg x ≤ dg y := by
  apply Cardinal.ord_le_ord.2
  obtain ⟨h1, h2⟩ := dgC_spec y
  exact csInf_le' ⟨max_lt ((le_max_left _ _).trans_lt h1) (Cardinal.lt_ord.1 h), h2⟩
theorem aleph0_lt_dgC (x : O) : ℵ₀ < dgC x :=
  ((Cardinal.aleph0_le_aleph 1).trans (le_max_left _ _)).trans_lt (dgC_spec x).1
theorem dg_reg (x : O) : Reg (dg x) := ⟨_, (dgC_spec x).2.1, aleph0_lt_dgC x, rfl⟩

section
variable [H : HasLC]
include H
theorem dg_lt_II {x : O} (hx : x < II) : dg x < II := by
  have hm : max x Om < II := max_lt hx Z2Consistency.Sem.Om_lt_II
  obtain ⟨c, h1, h2, h3⟩ := H.out _ hm
  refine lt_of_le_of_lt (Cardinal.ord_le_ord.2 (csInf_le' ⟨max_lt ?_ ?_, h1.1, Or.inl h1⟩)) h3
  · exact Cardinal.ord_lt_ord.1 ((le_max_right _ _).trans_lt h2)
  · exact Cardinal.lt_ord.1 ((le_max_left _ _).trans_lt h2)
theorem dg_DSR {x : O} (hx : x < II) : DSR (dgC x) := by
  rcases (dgC_spec x).2.2 with h | h
  · exact h
  · exact absurd (dg_lt_II hx) (Cardinal.ord_lt_ord.2 h).not_gt
end

/-- Arguments of †: x such that y^† ≤ x for all y < x.  († is injective on them.) -/
def StC (x : O) : Prop := ∀ y < x, dg y ≤ x
/-- κ > 0 is closed under †. -/
def IsLSt (κ : O) : Prop := 0 < κ ∧ ∀ x < κ, dg x < κ

theorem StC_zero : StC 0 := fun y h => absurd h (not_lt.2 zero_le)
theorem StC_dg (x : O) : StC (dg x) := fun y h => dg_le_of_lt h
theorem StC_of_IsLSt {κ : O} (h : IsLSt κ) : StC κ := fun y hy => (h.2 y hy).le
theorem dg_le_StC {c e : O} (he : StC e) (h : c < e) : dg c ≤ e := he c h
theorem dg_inj {x y : O} (hx : StC x) (hy : StC y) (h : dg x = dg y) : x = y := by
  rcases lt_trichotomy x y with l | l | l
  · exact absurd ((hy x l).trans_lt (lt_dg y)) (by rw [h]; exact lt_irrefl _)
  · exact l
  · exact absurd ((hx y l).trans_lt (lt_dg x)) (by rw [h]; exact lt_irrefl _)
theorem exists_StC (x : O) : ∃ c, c ≤ x ∧ StC c ∧ dg c = dg x := by
  have ne : {y | dg y = dg x}.Nonempty := ⟨x, rfl⟩
  have hm : dg (sInf {y | dg y = dg x}) = dg x := csInf_mem ne
  refine ⟨sInf {y | dg y = dg x}, csInf_le' rfl, fun y hy => ?_, hm⟩
  by_contra hc; push Not at hc
  exact notMem_of_lt_csInf' hy (((dg_mono hy.le).antisymm (dg_le_of_lt hc)).trans hm)

/-! ### The classes M_C(ν)

κ ∈ M_C(ν) iff κ is regular uncountable and M_C(μ) ∩ κ is stationary in κ for all μ < ν with
μ ∈ C(κ).  With C = C_{p₀} this is the analogue of Arai's Mh^{p₀}_0(f), ν = o(f). -/

def McF (C : O → O → Prop) (ν : O) (R : ∀ μ, μ < ν → Set O) : Set O :=
  {κ | Reg κ ∧ ∀ μ, ∀ h : μ < ν, C κ μ → Stat (R μ h) κ}
def Mc (C : O → O → Prop) : O → Set O :=
  WellFounded.fix (C := fun _ => Set O) Ordinal.lt_wf (McF C)
theorem mem_Mc {C : O → O → Prop} {ν κ : O} :
    κ ∈ Mc C ν ↔ Reg κ ∧ ∀ μ < ν, C κ μ → Stat (Mc C μ) κ := by
  unfold Mc; rw [WellFounded.fix_eq]; exact Iff.rfl

end Z2Consistency.F2.Sem
