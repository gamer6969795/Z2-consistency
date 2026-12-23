/-
  F4/Sem/Basic.lean
  =================
  Levels of stability, the hypothesis `LC`, the functions x ↦ x^{†(i+1)}, and the classes M_C(ν).

  `StL 0 κ`: κ is a regular cardinal > Ω.  `StL (i+1) κ`: κ is regular and has diagonal stationary
  reflection onto `StL i`: for every family (A_j)_{j<κ} of stationary subsets of κ, the π ∈ StL i,
  π < κ, such that A_j ∩ π is stationary in π for all j < π form a stationary subset of κ.
  `StL i` interprets the i-stable ordinals St_i (i ≥ 1); ψ-values below an (i+1)-stable lie in StL i.

  Hypothesis `LC`: for every i, `StL i` is unbounded below 𝕀 = univ.  Totally indescribable
  cardinals are in every `StL i` (by induction: "κ ∈ StL i and the A_j are stationary" is second-order
  over V_κ and reflects), so `LC` follows from "totally indescribable cardinals are unbounded below
  𝕀".  This implication is not formalised.  Arai uses shrewd cardinals.
-/
import Z2Consistency.F2.Sem.Basic

namespace Z2Consistency.F4.Sem
set_option linter.all false
open Cardinal Ordinal Set
open Z2Consistency.Sem (O Om II II_inacc)
open Z2Consistency.F2.Sem (Club Stat Reg Cl club_cl stat_univ)

def StL : ℕ → O → Prop
  | 0, κ => Reg κ ∧ Om < κ
  | i+1, κ => Reg κ ∧ ∀ A : O → Set O, (∀ j < κ, Stat (A j) κ) →
      Stat {π | StL i π ∧ ∀ j < π, Stat (A j) π} κ
/-- **The large-cardinal hypothesis.** -/
def LC : Prop := ∀ i, ∀ x < II, ∃ κ, StL i κ ∧ x < κ ∧ κ < II
class HasLC : Prop where
  out : LC

theorem StL.reg {i : ℕ} {κ : O} (h : StL i κ) : Reg κ := by cases i <;> exact h.1
theorem StL.lim {i : ℕ} {κ : O} (h : StL (i+1) κ) {x : O} (hx : x < κ) : ∃ π, StL i π ∧ x < π ∧ π < κ := by
  obtain ⟨π, h1, h2, h3, -⟩ := (h.2 (fun _ => Set.univ) (fun _ _ => stat_univ h.1)).cl h.1 (f := fun _ => 0)
    (fun _ _ => h.1.pos) hx
  exact ⟨π, h1.1, h2, h3⟩
theorem StL.pred : ∀ {i : ℕ} {κ : O}, StL (i+1) κ → StL i κ
  | 0, κ, h => by obtain ⟨π, h1, -, h3⟩ := h.lim h.1.pos; exact ⟨h.1, h1.2.trans h3⟩
  | i+1, κ, h => ⟨h.1, fun A hA D hD => by
      obtain ⟨π, ⟨h1, h2⟩, h3⟩ := h.2 A hA D hD; exact ⟨π, ⟨h1.pred, h2⟩, h3⟩⟩
theorem StL.mono {i k : ℕ} (hik : i ≤ k) {κ : O} (h : StL k κ) : StL i κ := by
  induction hik with
  | refl => exact h
  | step _ ih => exact ih h.pred
theorem StL.Om_lt {i : ℕ} {κ : O} (h : StL i κ) : Om < κ := (h.mono (Nat.zero_le i)).2

/-! ### † -/

theorem dgset_ne (i : ℕ) (x : O) : {κ | x < κ ∧ Om < κ ∧ (StL (i+1) κ ∨ (II < κ ∧ Reg κ))}.Nonempty := by
  let c : Cardinal.{1} := max (max (ℵ_ 1) x.card) Cardinal.univ.{0,1}
  have hc : ℵ₀ ≤ c := ((Cardinal.aleph0_le_aleph 1).trans (le_max_left _ _)).trans (le_max_left _ _)
  have h : c < Order.succ c := Order.lt_succ _
  exact ⟨(Order.succ c).ord, Cardinal.lt_ord.2 (((le_max_right _ _).trans (le_max_left _ _)).trans_lt h),
    Cardinal.ord_lt_ord.2 (((le_max_left _ _).trans (le_max_left _ _)).trans_lt h),
    Or.inr ⟨Cardinal.ord_lt_ord.2 ((le_max_right _ _).trans_lt h), _, Cardinal.isRegular_succ hc, hc.trans_lt h, rfl⟩⟩
/-- x^{†(i+1)}: the least κ ∈ StL (i+1) above x and Ω  (a junk value if there is none ≤ 𝕀). -/
noncomputable def dg (i : ℕ) (x : O) : O := sInf {κ | x < κ ∧ Om < κ ∧ (StL (i+1) κ ∨ (II < κ ∧ Reg κ))}
theorem dg_spec (i : ℕ) (x : O) : x < dg i x ∧ Om < dg i x ∧ (StL (i+1) (dg i x) ∨ (II < dg i x ∧ Reg (dg i x))) :=
  csInf_mem (dgset_ne i x)
theorem lt_dg (i : ℕ) (x : O) : x < dg i x := (dg_spec i x).1
theorem Om_lt_dg (i : ℕ) (x : O) : Om < dg i x := (dg_spec i x).2.1
theorem dg_reg (i : ℕ) (x : O) : Reg (dg i x) := (dg_spec i x).2.2.elim StL.reg And.right
theorem dg_le_of_lt {i : ℕ} {x y : O} (h : x < dg i y) : dg i x ≤ dg i y :=
  csInf_le' ⟨h, (dg_spec i y).2⟩
theorem dg_mono {i : ℕ} {x y : O} (h : x ≤ y) : dg i x ≤ dg i y := dg_le_of_lt (h.trans_lt (lt_dg i y))
theorem dg_lev {i k : ℕ} (h : i ≤ k) (x : O) : dg i x ≤ dg k x := by
  obtain ⟨h1, h2, h3⟩ := dg_spec k x
  exact csInf_le' ⟨h1, h2, h3.imp (StL.mono (Nat.succ_le_succ h)) id⟩
theorem dg_le {i k : ℕ} {x κ : O} (h : StL k κ) (hik : i < k) (hx : x < κ) : dg i x ≤ κ :=
  csInf_le' ⟨hx, h.Om_lt, Or.inl (h.mono hik)⟩
theorem dg_lt {i k : ℕ} {x κ : O} (h : StL (k+1) κ) (hik : i < k) (hx : x < κ) : dg i x < κ := by
  obtain ⟨π, h1, h2, h3⟩ := h.lim hx; exact (dg_le h1 hik h2).trans_lt h3

section
variable [H : HasLC]
include H
theorem dg_lt_II {i : ℕ} {x : O} (hx : x < II) : dg i x < II := by
  obtain ⟨κ, h1, h2, h3⟩ := H.out (i+1) _ hx
  exact (dg_le h1 (Nat.lt_succ_self i) h2).trans_lt h3
theorem dg_StL {i : ℕ} {x : O} (hx : x < II) : StL (i+1) (dg i x) :=
  (dg_spec i x).2.2.resolve_right (fun h => absurd (dg_lt_II hx) h.1.not_gt)
end

/-- Arguments of †(i+1): x such that y^{†(i+1)} ≤ x for all y < x. -/
def StC (i : ℕ) (x : O) : Prop := ∀ y < x, dg i y ≤ x
/-- κ > 0 is closed under all †'s. -/
def IsLSt (κ : O) : Prop := 0 < κ ∧ ∀ i, ∀ x < κ, dg i x < κ

theorem StC_zero (i : ℕ) : StC i 0 := fun y h => absurd h (not_lt.2 zero_le)
theorem StC_dg {i k : ℕ} (h : i ≤ k) (x : O) : StC i (dg k x) := fun y hy => (dg_lev h y).trans (dg_le_of_lt hy)
theorem StC_of_IsLSt {κ : O} (h : IsLSt κ) (i : ℕ) : StC i κ := fun y hy => (h.2 i y hy).le
theorem StC_StL {i k : ℕ} {κ : O} (h : StL k κ) (hik : i < k) : StC i κ := fun y hy => dg_le h hik hy
theorem dg_le_StC {i : ℕ} {c e : O} (he : StC i e) (h : c < e) : dg i c ≤ e := he c h
theorem dg_inj {i : ℕ} {x y : O} (hx : StC i x) (hy : StC i y) (h : dg i x = dg i y) : x = y := by
  rcases lt_trichotomy x y with l | l | l
  · exact absurd ((hy x l).trans_lt (lt_dg i y)) (by rw [h]; exact lt_irrefl _)
  · exact l
  · exact absurd ((hx y l).trans_lt (lt_dg i x)) (by rw [h]; exact lt_irrefl _)
theorem exists_StC (i : ℕ) (x : O) : ∃ c, c ≤ x ∧ StC i c ∧ dg i c = dg i x := by
  have ne : {y | dg i y = dg i x}.Nonempty := ⟨x, rfl⟩
  have hm : dg i (sInf {y | dg i y = dg i x}) = dg i x := csInf_mem ne
  refine ⟨sInf {y | dg i y = dg i x}, csInf_le' rfl, fun y hy => ?_, hm⟩
  by_contra hc; push Not at hc
  exact notMem_of_lt_csInf' hy (((dg_mono hy.le).antisymm (dg_le_of_lt hc)).trans hm)
/-- †-values determine the index and the argument. -/
theorem dg_inj' [HasLC] {i k : ℕ} {x y : O} (hx : StC i x) (hy : StC k y) (xI : x < II) (yI : y < II)
    (h : dg i x = dg k y) : i = k ∧ x = y := by
  have key : ∀ {i k : ℕ} {x y : O}, y < II → dg i x = dg k y → ¬ i < k := by
    intro i k x y yI h l
    exact (dg_lt (dg_StL yI) l ((lt_dg i x).trans_eq h)).ne h
  rcases lt_trichotomy i k with l | l | l
  · exact absurd l (key yI h)
  · subst l; exact ⟨rfl, dg_inj hx hy h⟩
  · exact absurd l (key xI h.symm)

/-! ### The classes M_C(ν) of level i

κ ∈ M^i_C(ν) iff κ ∈ StL i and M^i_C(μ) ∩ κ is stationary in κ for all μ < ν with μ ∈ C(κ).
With C = C_{p₀} this is the analogue of Arai's Mh^{p₀}_i(f), ν = o(f). -/

def McF (i : ℕ) (C : O → O → Prop) (ν : O) (R : ∀ μ, μ < ν → Set O) : Set O :=
  {κ | StL i κ ∧ ∀ μ, ∀ h : μ < ν, C κ μ → Stat (R μ h) κ}
def Mc (i : ℕ) (C : O → O → Prop) : O → Set O :=
  WellFounded.fix (C := fun _ => Set O) Ordinal.lt_wf (McF i C)
theorem mem_Mc {i : ℕ} {C : O → O → Prop} {ν κ : O} :
    κ ∈ Mc i C ν ↔ StL i κ ∧ ∀ μ < ν, C κ μ → Stat (Mc i C μ) κ := by
  unfold Mc; rw [WellFounded.fix_eq]; exact Iff.rfl

end Z2Consistency.F4.Sem
