/-
  Sem/Closure.lean
  ================
  Hull points below regular cardinals, and the basic facts about ψ:
  ψ_Ω(a) < Ω,  ψ_𝕀(a) < 𝕀 with ψ_𝕀(a) closed under †,  and
  ψ_S(a) < S when {S, a} ⊆ C_a(S)  (Lemma 3.19 for f = ∅).
-/
import Z2Consistency.Sem.Bound

namespace Z2Consistency.Sem
open Cardinal Ordinal Set

/-- C_a(β) ∩ κ is bounded below κ, for κ regular uncountable and β < κ. -/
theorem hull_bdd (a : O) {c : Cardinal.{1}} (hc : c.IsRegular) (hc0 : ℵ₀ < c) {β : O}
    (hβ : β < c.ord) : ∃ ν < c.ord, ∀ x, Hull a β x → x < c.ord → x < ν := by
  let s : Set O := {x | Hull a β x ∧ x < c.ord}
  have hs : #s < (Ordinal.lift.{2} c.ord).cof := by
    rw [← Ordinal.lift_cof, hc.cof_ord]
    calc #s ≤ #{x | Hull a β x} := Cardinal.mk_le_mk_of_subset (fun x hx => hx.1)
      _ ≤ max (Cardinal.lift.{2} β.card) ℵ₀ := mk_hull a β
      _ < Cardinal.lift.{2} c := by
        apply max_lt
        · exact Cardinal.lift_lt.2 (Cardinal.lt_ord.1 hβ)
        · rw [← Cardinal.lift_aleph0.{2,1}]; exact Cardinal.lift_lt.2 hc0
  refine ⟨sSup ((· + 1) '' s), sSup_add_one_lt_of_lt_cof hs (fun x hx => hx.2), ?_⟩
  intro x hx hxc
  have hb : BddAbove ((· + 1) '' s) := ⟨c.ord, by
    rintro _ ⟨y, hy, rfl⟩; exact Order.add_one_le_of_lt hy.2⟩
  exact (Order.lt_add_one_iff.2 le_rfl).trans_le (le_csSup hb ⟨x, ⟨hx, hxc⟩, rfl⟩)

/-- Continuity of C_a(·) along ω-sequences. -/
theorem gen_iSup {a : O} {γ : ℕ → O} (hγ : Monotone γ) {x : O}
    (h : Gen a (fun b _ => Hull b) (⨆ n, γ n) x) : ∃ n, Gen a (fun b _ => Hull b) (γ n) x := by
  have mono : ∀ {n m x}, n ≤ m → Gen a (fun b _ => Hull b) (γ n) x →
      Gen a (fun b _ => Hull b) (γ m) x := fun hnm h => Gen_mono le_rfl (hγ hnm) h
  induction h with
  | base hx =>
    obtain ⟨n, hn⟩ := (Ordinal.lt_iSup_iff (ι := ℕ) (f := γ)).1 hx
    exact ⟨n, .base hn⟩
  | zero => exact ⟨0, .zero⟩
  | om => exact ⟨0, .om⟩
  | ii => exact ⟨0, .ii⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨n, h1⟩ := ih1; obtain ⟨m, h2⟩ := ih2
    exact ⟨max n m, .add (mono (le_max_left _ _) h1) (mono (le_max_right _ _) h2)⟩
  | phi _ _ ih1 ih2 =>
    obtain ⟨n, h1⟩ := ih1; obtain ⟨m, h2⟩ := ih2
    exact ⟨max n m, .phi (mono (le_max_left _ _) h1) (mono (le_max_right _ _) h2)⟩
  | dag _ hx hc ih => obtain ⟨n, h⟩ := ih; exact ⟨n, .dag h hx hc⟩
  | psiO hb _ h2 ih => obtain ⟨n, h⟩ := ih; exact ⟨n, .psiO hb h h2⟩
  | psiI hb _ h2 ih => obtain ⟨n, h⟩ := ih; exact ⟨n, .psiI hb h h2⟩
  | psiS hb _ hS _ h4 h5 ih1 ih3 =>
    obtain ⟨n, h1⟩ := ih1; obtain ⟨m, h3⟩ := ih3
    exact ⟨max n m, .psiS hb (mono (le_max_left _ _) h1) hS (mono (le_max_right _ _) h3) h4 h5⟩

/-- Continuity of C_a(·) at successor-limit ordinals. -/
theorem gen_limit {a π : O} (hπ : Order.IsSuccLimit π) {x : O}
    (h : Gen a (fun b _ => Hull b) π x) : ∃ γ < π, Gen a (fun b _ => Hull b) γ x := by
  have mono : ∀ {γ γ' x}, γ ≤ γ' → Gen a (fun b _ => Hull b) γ x →
      Gen a (fun b _ => Hull b) γ' x := fun h1 h2 => Gen_mono le_rfl h1 h2
  have h0 : (0 : O) < π := hπ.bot_lt
  induction h with
  | base hx => exact ⟨_, hπ.add_one_lt hx, .base (Order.lt_add_one_iff.2 le_rfl)⟩
  | zero => exact ⟨0, h0, .zero⟩
  | om => exact ⟨0, h0, .om⟩
  | ii => exact ⟨0, h0, .ii⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨n, hn, h1⟩ := ih1; obtain ⟨m, hm, h2⟩ := ih2
    exact ⟨max n m, max_lt hn hm, .add (mono (le_max_left _ _) h1) (mono (le_max_right _ _) h2)⟩
  | phi _ _ ih1 ih2 =>
    obtain ⟨n, hn, h1⟩ := ih1; obtain ⟨m, hm, h2⟩ := ih2
    exact ⟨max n m, max_lt hn hm, .phi (mono (le_max_left _ _) h1) (mono (le_max_right _ _) h2)⟩
  | dag _ hx hc ih => obtain ⟨n, hn, h⟩ := ih; exact ⟨n, hn, .dag h hx hc⟩
  | psiO hb _ h2 ih => obtain ⟨n, hn, h⟩ := ih; exact ⟨n, hn, .psiO hb h h2⟩
  | psiI hb _ h2 ih => obtain ⟨n, hn, h⟩ := ih; exact ⟨n, hn, .psiI hb h h2⟩
  | psiS hb _ hS _ h4 h5 ih1 ih3 =>
    obtain ⟨n, hn, h1⟩ := ih1; obtain ⟨m, hm, h3⟩ := ih3
    exact ⟨max n m, max_lt hn hm,
      .psiS hb (mono (le_max_left _ _) h1) hS (mono (le_max_right _ _) h3) h4 h5⟩

/-- Closure points exist cofinally below a regular uncountable cardinal. -/
theorem exists_closed (a : O) {c : Cardinal.{1}} (hc : c.IsRegular) (hc0 : ℵ₀ < c) {γ₀ : O}
    (hγ₀ : γ₀ < c.ord) :
    ∃ κ, γ₀ ≤ κ ∧ κ < c.ord ∧ ∀ x, Hull a κ x → x < c.ord → x < κ := by
  have hlim : Order.IsSuccLimit c.ord := isSuccLimit_ord hc0.le
  classical
  let f : O → O := fun γ => if h : γ < c.ord then Classical.choose (hull_bdd a hc hc0 h) else 0
  have hf : ∀ γ, γ < c.ord → f γ < c.ord ∧ ∀ x, Hull a γ x → x < c.ord → x < f γ := by
    intro γ h
    simp only [f, h, dite_true]
    exact Classical.choose_spec (hull_bdd a hc hc0 h)
  let g : ℕ → O := fun n => Nat.rec γ₀ (fun _ γ => max (γ + 1) (f γ)) n
  have hg : ∀ n, g n < c.ord := by
    intro n; induction n with
    | zero => exact hγ₀
    | succ n ih => exact max_lt (hlim.add_one_lt ih) (hf _ ih).1
  have hgs : ∀ n, g n ≤ g (n+1) := fun n =>
    (Order.le_succ _).trans ((le_of_eq (Order.succ_eq_add_one _)).trans (le_max_left _ _))
  have hmono : Monotone g := monotone_nat_of_le_succ hgs
  refine ⟨⨆ n, g n, ?_, ?_, ?_⟩
  · exact Ordinal.le_iSup g 0
  · apply Ordinal.lift_iSup_lt_of_lt_cof (β := ℕ) _ hg
    rw [Ordinal.lift_id', hc.cof_ord, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact hc0
  · intro x hx hxc
    rw [Hull_eq] at hx
    obtain ⟨n, hn⟩ := gen_iSup hmono hx
    rw [← Hull_eq] at hn
    have h1 := (hf (g n) (hg n)).2 x hn hxc
    have h2 : f (g n) ≤ g (n+1) := le_max_right _ _
    exact h1.trans_le (h2.trans (Ordinal.le_iSup g (n+1)))

/-! ### The collapsing functions -/

theorem aleph1_isRegular : (ℵ_ 1 : Cardinal.{1}).IsRegular := Cardinal.isRegular_aleph_one
theorem aleph0_lt_aleph1 : (ℵ₀ : Cardinal.{1}) < ℵ_ 1 := by
  rw [← Cardinal.succ_aleph0]; exact Order.lt_succ _

theorem hull_om (a β : O) : Hull a β Om := by rw [Hull_eq]; exact .om
theorem hull_ii (a β : O) : Hull a β II := by rw [Hull_eq]; exact .ii
theorem hull_zero (a β : O) : Hull a β 0 := by rw [Hull_eq]; exact .zero
theorem hull_base {a β x : O} (h : x < β) : Hull a β x := by rw [Hull_eq]; exact .base h

/-- ψ_Ω(a) < Ω, and ψ_Ω(a) is a hull point:  C_a(ψ_Ω(a)) ∩ Ω ⊆ ψ_Ω(a). -/
theorem psiOm_spec (a : O) :
    psiOm a < Om ∧ ∀ x, Hull a (psiOm a) x → x < Om → x < psiOm a := by
  obtain ⟨κ, -, hκ, hcl⟩ := exists_closed a aleph1_isRegular aleph0_lt_aleph1 (γ₀ := 0)
    (by rw [Cardinal.ord_pos]; exact (Cardinal.aleph0_pos).trans aleph0_lt_aleph1)
  have hmem : κ ∈ {β | β = Om ∨ ∀ x, Hull a β x → x < Om → x < β} := Or.inr hcl
  have hlt : psiOm a < Om := (csInf_le' hmem).trans_lt hκ
  refine ⟨hlt, ?_⟩
  have hin : psiOm a ∈ {β | β = Om ∨ ∀ x, Hull a β x → x < Om → x < β} :=
    csInf_mem ⟨Om, Or.inl rfl⟩
  rcases hin with h | h
  · exact absurd h hlt.ne
  · exact h

theorem II_isRegular : (Cardinal.univ.{0,1}).IsRegular := II_inacc.isRegular

/-- ψ_𝕀(a) < 𝕀, it is a limit of †, and a hull point. -/
theorem psiI_spec (a : O) :
    psiI a < II ∧ IsLSt (psiI a) ∧ ∀ x, Hull a (psiI a) x → x < II → x < psiI a := by
  obtain ⟨κ, -, hκ, hcl⟩ := exists_closed a II_isRegular II_inacc.aleph0_lt (γ₀ := 0)
    (by rw [Cardinal.ord_pos]; exact Cardinal.aleph0_pos.trans II_inacc.aleph0_lt)
  have hLSt : ∀ κ, κ < II → (∀ x, Hull a κ x → x < II → x < κ) → IsLSt κ := by
    intro κ hκ hcl
    refine ⟨(pos_iff_ne_zero.2 ?_), ?_⟩
    · intro h0; have := hcl Om (hull_om a κ) Om_lt_II; rw [h0] at this
      exact (not_lt_zero this)
    · intro x hx
      obtain ⟨c, hcx, hc, hdc⟩ := exists_StC x
      rw [← hdc]
      apply hcl
      · rw [Hull_eq]
        exact .dag (.base (hcx.trans_lt hx)) ((hcx.trans_lt hx).trans hκ) hc
      · exact dg_lt_II ((hcx.trans_lt hx).trans hκ)
  have hmem : κ ∈ {κ | κ = II ∨ (IsLSt κ ∧ ∀ x, Hull a κ x → x < II → x < κ)} :=
    Or.inr ⟨hLSt κ hκ hcl, hcl⟩
  have hlt : psiI a < II := (csInf_le' hmem).trans_lt hκ
  have hin : psiI a ∈ {κ | κ = II ∨ (IsLSt κ ∧ ∀ x, Hull a κ x → x < II → x < κ)} :=
    csInf_mem ⟨II, Or.inl rfl⟩
  rcases hin with h | h
  · exact absurd h hlt.ne
  · exact ⟨hlt, h.1, h.2⟩

/-- Lemma 3.19 (f = ∅): if S = y^† and {S, a} ⊆ C_a(S), then ψ_S(a) < S, ψ_S(a) is a hull
    point below S, and {S, a} ⊆ C_a(ψ_S(a)). -/
theorem psiS_spec (a y : O) (hS1 : Hull a (dg y) (dg y)) (hS2 : Hull a (dg y) a) :
    psiS (dg y) a < dg y ∧ (∀ x, Hull a (psiS (dg y) a) x → x < dg y → x < psiS (dg y) a) ∧
    Hull a (psiS (dg y) a) (dg y) ∧ Hull a (psiS (dg y) a) a := by
  have hreg := dgC_isRegular y
  have hc0 : (ℵ₀ : Cardinal.{1}) < dgC y :=
    aleph0_lt_aleph1.trans_le ((le_max_left _ _).trans (Order.le_succ _))
  have hlim : Order.IsSuccLimit (dg y) := isSuccLimit_ord hc0.le
  rw [Hull_eq] at hS1 hS2
  obtain ⟨γ1, hγ1, h1⟩ := gen_limit hlim hS1
  obtain ⟨γ2, hγ2, h2⟩ := gen_limit hlim hS2
  obtain ⟨κ, hκ0, hκ, hcl⟩ := exists_closed a hreg hc0 (γ₀ := max γ1 γ2) (max_lt hγ1 hγ2)
  have k1 : Hull a κ (dg y) := by
    rw [Hull_eq]; exact Gen_mono le_rfl ((le_max_left _ _).trans hκ0) h1
  have k2 : Hull a κ a := by
    rw [Hull_eq]; exact Gen_mono le_rfl ((le_max_right _ _).trans hκ0) h2
  let P := {κ | κ = dg y ∨ (κ < dg y ∧ (∀ x, Hull a κ x → x < dg y → x < κ) ∧
    Hull a κ (dg y) ∧ Hull a κ a)}
  have hmem : κ ∈ P := Or.inr ⟨hκ, hcl, k1, k2⟩
  have hlt : psiS (dg y) a < dg y := (csInf_le' hmem).trans_lt hκ
  have hin : psiS (dg y) a ∈ P := csInf_mem ⟨dg y, Or.inl rfl⟩
  rcases hin with h | h
  · exact absurd h hlt.ne
  · exact ⟨hlt, h.2.1, h.2.2.1, h.2.2.2⟩

end Z2Consistency.Sem
