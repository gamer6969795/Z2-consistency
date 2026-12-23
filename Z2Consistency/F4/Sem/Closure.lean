/-
  F4/Sem/Closure.lean
  ================
  Hull points below regular cardinals, and the basic facts about ψ:
  ψ_Ω(a) < Ω,  ψ_𝕀(a) < 𝕀 with ψ_𝕀(a) closed under †,  and the existence of nested
  collapses ψ^ν_π(a) < π (analogues of Lemmas 3.18, 3.19 and Cor. 3.23), on every level.
-/
import Z2Consistency.F4.Sem.Bound

namespace Z2Consistency.F4.Sem
set_option linter.all false
open Cardinal Ordinal Set
open Z2Consistency.F2.Sem
open Z2Consistency.F3.Sem (Crt nx lt_nx nx_reg nx_le sm sm_eq sm_spec sm_lt Col reg_crt crt_ord crt_fix veb_prin sum_not_prin Crt.prin)
open Z2Consistency.Sem (O Om II Om_lt_II II_inacc)

section
variable [H : HasLC]
include H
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

end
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
  | coll hbp hc _ _ _ _ _ hz hm hs i1 i2 i3 i4 i5 =>
    obtain ⟨n, h1⟩ := i1; obtain ⟨m, h2⟩ := i2; obtain ⟨k, h3⟩ := i3; obtain ⟨l, h4⟩ := i4; obtain ⟨j, h5⟩ := i5
    refine ⟨max (max n m) (max k (max l j)), .coll hbp hc (mono ?_ h1) (mono ?_ h2) (mono ?_ h3) (mono ?_ h4)
      (mono ?_ h5) hz hm hs⟩ <;> omega
  | psiN hb hp hν _ _ _ _ hn ih1 ih2 ih3 ih4 =>
    obtain ⟨n, h1⟩ := ih1; obtain ⟨m, h2⟩ := ih2; obtain ⟨k, h3⟩ := ih3; obtain ⟨l, h4⟩ := ih4
    refine ⟨max (max n m) (max k l), .psiN hb hp hν (mono ?_ h1) (mono ?_ h2) (mono ?_ h3) (mono ?_ h4) hn⟩ <;> omega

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
  | coll hbp hc _ _ _ _ _ hz hm hs i1 i2 i3 i4 i5 =>
    obtain ⟨n, hn, h1⟩ := i1; obtain ⟨m, hm', h2⟩ := i2; obtain ⟨k, hk, h3⟩ := i3
    obtain ⟨l, hl, h4⟩ := i4; obtain ⟨j, hj, h5⟩ := i5
    refine ⟨max (max n m) (max k (max l j)), max_lt (max_lt hn hm') (max_lt hk (max_lt hl hj)),
      .coll hbp hc (mono ?_ h1) (mono ?_ h2) (mono ?_ h3) (mono ?_ h4) (mono ?_ h5) hz hm hs⟩
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  | psiN hb hp hν _ _ _ _ hq ih1 ih2 ih3 ih4 =>
    obtain ⟨n, hn, h1⟩ := ih1; obtain ⟨m, hm, h2⟩ := ih2
    obtain ⟨k, hk, h3⟩ := ih3; obtain ⟨l, hl, h4⟩ := ih4
    refine ⟨max (max n m) (max k l), max_lt (max_lt hn hm) (max_lt hk hl),
      .psiN hb hp hν (mono ?_ h1) (mono ?_ h2) (mono ?_ h3) (mono ?_ h4) hq⟩
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)

section
variable [H : HasLC]
include H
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

end
/-! ### The collapsing functions -/

theorem aleph1_isRegular : (ℵ_ 1 : Cardinal.{1}).IsRegular := Cardinal.isRegular_aleph_one
theorem aleph0_lt_aleph1 : (ℵ₀ : Cardinal.{1}) < ℵ_ 1 := by
  rw [← Cardinal.succ_aleph0]; exact Order.lt_succ _

section
variable [H : HasLC]
include H
/-- ψ_Ω(a) < Ω, and ψ_Ω(a) is a hull point:  C_a(ψ_Ω(a)) ∩ Ω ⊆ ψ_Ω(a). -/
theorem psiOm_spec (a : O) :
    psiOm a < Om ∧ ∀ x, Hull (B * a) (psiOm a) x → x < Om → x < psiOm a := by
  obtain ⟨κ, -, hκ, hcl⟩ := exists_closed (B * a) aleph1_isRegular aleph0_lt_aleph1 (γ₀ := 0)
    (by rw [Cardinal.ord_pos]; exact (Cardinal.aleph0_pos).trans aleph0_lt_aleph1)
  have hmem : κ ∈ {β | β = Om ∨ ∀ x, Hull (B * a) β x → x < Om → x < β} := Or.inr hcl
  have hlt : psiOm a < Om := (csInf_le' hmem).trans_lt hκ
  refine ⟨hlt, ?_⟩
  have hin : psiOm a ∈ {β | β = Om ∨ ∀ x, Hull (B * a) β x → x < Om → x < β} :=
    csInf_mem ⟨Om, Or.inl rfl⟩
  rcases hin with h | h
  · exact absurd h hlt.ne
  · exact h

end
theorem II_isRegular : (Cardinal.univ.{0,1}).IsRegular := II_inacc.isRegular

section
variable [H : HasLC]
include H
theorem psiI_spec (a : O) :
    psiI a < II ∧ IsLSt (psiI a) ∧ ∀ x, Hull (B * a) (psiI a) x → x < II → x < psiI a := by
  obtain ⟨κ, -, hκ, hcl⟩ := exists_closed (B * a) II_isRegular II_inacc.aleph0_lt (γ₀ := 0)
    (by rw [Cardinal.ord_pos]; exact Cardinal.aleph0_pos.trans II_inacc.aleph0_lt)
  have hLSt : ∀ κ, κ < II → (∀ x, Hull (B * a) κ x → x < II → x < κ) → IsLSt κ := by
    intro κ hκ hcl
    refine ⟨(pos_iff_ne_zero.2 ?_), ?_⟩
    · intro h0; have := hcl Om (hull_om _ κ) Om_lt_II; rw [h0] at this
      exact (not_lt_zero this)
    · intro i x hx
      obtain ⟨c, hcx, hc, hdc⟩ := exists_StC i x
      rw [← hdc]
      apply hcl
      · rw [Hull_eq]
        exact .dag (.base (hcx.trans_lt hx)) ((hcx.trans_lt hx).trans hκ) hc
      · exact dg_lt_II ((hcx.trans_lt hx).trans hκ)
  have hmem : κ ∈ {κ | κ = II ∨ (IsLSt κ ∧ ∀ x, Hull (B * a) κ x → x < II → x < κ)} :=
    Or.inr ⟨hLSt κ hκ hcl, hcl⟩
  have hlt : psiI a < II := (csInf_le' hmem).trans_lt hκ
  have hin : psiI a ∈ {κ | κ = II ∨ (IsLSt κ ∧ ∀ x, Hull (B * a) κ x → x < II → x < κ)} :=
    csInf_mem ⟨II, Or.inl rfl⟩
  rcases hin with h | h
  · exact absurd h hlt.ne
  · exact ⟨hlt, h.1, h.2⟩

end

/-! ### Existence of nested collapses (Lemmas 3.18, 3.19, Cor. 3.23) -/

theorem hull_limit {a π x : O} (hπ : Order.IsSuccLimit π) (h : Hull a π x) :
    ∃ γ < π, Hull a γ x := by
  rw [Hull_eq] at h; obtain ⟨γ, h1, h2⟩ := gen_limit hπ h; exact ⟨γ, h1, by rw [Hull_eq]; exact h2⟩

section
variable [H : HasLC]
include H
/-- Below a regular π, closure under one function makes κ a hull point. -/
theorem hull_fun (a : O) {π : O} (hπ : Reg π) : ∃ f : O → O, (∀ γ < π, f γ < π) ∧
    ∀ κ ≤ π, 0 < κ → Cl f κ → ∀ x, Hull a κ x → x < π → x < κ := by
  classical
  obtain ⟨c, hc, hc0, rfl⟩ := hπ
  have hl : Order.IsSuccLimit c.ord := isSuccLimit_ord hc0.le
  let g : O → O := fun β => if q : β < c.ord then Classical.choose (hull_bdd a hc hc0 q) else 0
  have hg : ∀ β < c.ord, g β < c.ord ∧ ∀ x, Hull a β x → x < c.ord → x < g β := by
    intro β q; simp only [g, q, dite_true]; exact Classical.choose_spec (hull_bdd a hc hc0 q)
  refine ⟨fun β => max (β + 1) (g β), fun β q => max_lt (hl.add_one_lt q) (hg β q).1, ?_⟩
  intro κ hκ h0 hcl x hx hxc
  have hlim : Order.IsSuccLimit κ := by
    refine ⟨by rw [isMin_iff_eq_bot]; exact h0.ne', fun y hy => ?_⟩
    have := (le_max_left _ _).trans_lt (hcl y hy.lt)
    exact hy.2 (Order.lt_add_one_iff.2 le_rfl) this
  obtain ⟨γ, hγ, h⟩ := hull_limit hlim hx
  exact ((hg γ (hγ.trans_le hκ)).2 x h hxc).trans ((le_max_right _ _).trans_lt (hcl γ hγ))

/-- **Lemma 3.18 (analogue).**  If κ ∈ StL (i+1), then for every hull index a and every ν the class
    M^i_{C_a}(ν) is stationary in κ. -/
theorem Mc_stat {i : ℕ} {k : O} (h : StL (i+1) k) (a : O) : ∀ ν : O, Stat (Mc i (Hull a) ν) k := by
  classical
  obtain ⟨hR, hr⟩ := h
  obtain ⟨c, hc, hc0, rfl⟩ := hR
  have hR : Reg c.ord := ⟨c, hc, hc0, rfl⟩
  intro ν
  induction ν using WellFoundedLT.induction with
  | _ ν ih =>
  -- enumerate C_a(c) ∩ ν by c
  have hcard : #{x | Hull a c.ord x} ≤ #(Set.Iio c.ord) := by
    refine (mk_hull a c.ord).trans ?_
    rw [cardinalMk_Iio, Cardinal.card_ord]
    refine max_le le_rfl ?_
    rw [← Cardinal.lift_aleph0.{2,1}]; exact Cardinal.lift_le.2 hc0.le
  obtain ⟨j⟩ := hcard
  -- j injects the hull into c; A_i = M(μ) if i = j μ, μ < ν
  let A : O → Set O := fun e0 => if q : ∃ μ : {x | Hull a c.ord x}, (j μ).1 = e0 ∧ μ.1 < ν
    then Mc i (Hull a) (Classical.choose q).1 else Set.univ
  have hA : ∀ μ (hμ : Hull a c.ord μ), μ < ν → A (j ⟨μ, hμ⟩).1 = Mc i (Hull a) μ := by
    intro μ hμ hlt
    have q : ∃ μ' : {x | Hull a c.ord x}, (j μ').1 = (j ⟨μ, hμ⟩).1 ∧ μ'.1 < ν := ⟨⟨μ, hμ⟩, rfl, hlt⟩
    have e := j.injective (Subtype.ext (Classical.choose_spec q).1)
    simp only [A, q, dite_true]; rw [e]
  have hAs : ∀ i < c.ord, Stat (A i) c.ord := by
    intro i _
    by_cases q : ∃ μ : {x | Hull a c.ord x}, (j μ).1 = i ∧ μ.1 < ν
    · simp only [A, q, dite_true]; exact ih _ (Classical.choose_spec q).2
    · simp only [A, q, dite_false]; exact stat_univ hR
  -- a function bounding j on the hulls C_a(β), β < c
  have hb : ∀ β < c.ord, ∃ ν' < c.ord, ∀ μ (hμ : Hull a c.ord μ), Hull a β μ → (j ⟨μ, hμ⟩).1 < ν' := by
    intro β hβ
    let s : Set O := {i | ∃ μ, ∃ hμ : Hull a c.ord μ, Hull a β μ ∧ (j ⟨μ, hμ⟩).1 = i}
    have hs : #s < (Ordinal.lift.{2} c.ord).cof := by
      rw [← Ordinal.lift_cof, hc.cof_ord]
      have : #s ≤ #{x | Hull a β x} := by
        refine Cardinal.mk_le_of_surjective (f := fun μ : {x | Hull a β x} =>
          (⟨(j ⟨μ.1, Hull_mono le_rfl hβ.le μ.2⟩).1, μ.1, _, μ.2, rfl⟩ : s)) ?_
        rintro ⟨i, μ, hμ, h1, rfl⟩; exact ⟨⟨μ, h1⟩, rfl⟩
      refine (this.trans (mk_hull a β)).trans_lt (max_lt (Cardinal.lift_lt.2 (Cardinal.lt_ord.1 hβ)) ?_)
      rw [← Cardinal.lift_aleph0.{2,1}]; exact Cardinal.lift_lt.2 hc0
    have hsm : ∀ x ∈ s, x < c.ord := by rintro _ ⟨μ, hμ, -, rfl⟩; exact (j ⟨μ, hμ⟩).2
    refine ⟨sSup ((· + 1) '' s), sSup_add_one_lt_of_lt_cof hs hsm, fun μ hμ h1 => ?_⟩
    have hbd : BddAbove ((· + 1) '' s) := ⟨c.ord, by
      rintro _ ⟨y, hy, rfl⟩; exact Order.add_one_le_of_lt (hsm y hy)⟩
    exact (Order.lt_add_one_iff.2 le_rfl).trans_le (le_csSup hbd ⟨_, ⟨μ, hμ, h1, rfl⟩, rfl⟩)
  let f : O → O := fun β => if q : β < c.ord then Classical.choose (hb β q) else 0
  have hf : ∀ β < c.ord, f β < c.ord ∧ ∀ μ (hμ : Hull a c.ord μ), Hull a β μ → (j ⟨μ, hμ⟩).1 < f β := by
    intro β q; simp only [f, q, dite_true]; exact Classical.choose_spec (hb β q)
  intro D hD
  obtain ⟨κ, ⟨hκR, hκA⟩, hκD, hκ0, hκ, hκf⟩ :=
    (hr A hAs).club_cl hR hD (f := f) (fun γ q => (hf γ q).1) hR.pos
  refine ⟨κ, mem_Mc.2 ⟨hκR, fun μ hμ hC => ?_⟩, hκD, hκ⟩
  obtain ⟨γ, hγ, hg⟩ := hull_limit hκR.reg.lim hC
  have hm := Hull_mono le_rfl hκ.le hC
  have := hκA _ (((hf γ (hγ.trans hκ)).2 μ hm hg).trans (hκf γ hγ))
  rwa [hA μ hm hμ] at this

/-- **Lemma 3.19 / Cor. 3.23 (analogue).**  If M_{C_p}(ν) ∩ π is stationary in the regular π,
    c < π ≤ c^†, and π, b, ν, p ∈ C_b(π), then ψ^ν_π(b) < π is a normal form. -/
theorem NF_exists {i : ℕ} {π b ν p c : O} (hπ : Reg π) (hs : Stat (Mc i (Hull (B * p)) ν) π)
    (hc : StC i c) (hcπ : c < π) (hO : Om < π) (hπc : π ≤ dg i c) (hI : dg i c < II)
    (h1 : Hull (B * b) π π) (h2 : Hull (B * b) π b) (h3 : Hull (B * b) π ν)
    (h4 : Hull (B * b) π p) : NF i π b ν p := by
  obtain ⟨γ1, g1, k1⟩ := hull_limit hπ.lim h1
  obtain ⟨γ2, g2, k2⟩ := hull_limit hπ.lim h2
  obtain ⟨γ3, g3, k3⟩ := hull_limit hπ.lim h3
  obtain ⟨γ4, g4, k4⟩ := hull_limit hπ.lim h4
  obtain ⟨f, hf, hcl⟩ := hull_fun (ix b ν) hπ
  obtain ⟨κ, m, d1, d2, d3⟩ := hs.cl hπ hf
    (δ := max (max c Om) (max (max γ1 γ2) (max γ3 γ4)))
    (max_lt (max_lt hcπ hO) (max_lt (max_lt g1 g2) (max_lt g3 g4)))
  simp only [max_lt_iff] at d1
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := d1
  have hmem : NP i (Hull (ix b ν)) (Hull (B * b)) (Hull (B * p)) π b ν p κ :=
    ⟨d2, ⟨c, hc, e1, e2, hπc, hI⟩, m, hcl κ d2.le (zero_le.trans_lt e1) d3,
      Hull_mono le_rfl e3.le k1, Hull_mono le_rfl e4.le k2, Hull_mono le_rfl e5.le k3,
      Hull_mono le_rfl e6.le k4⟩
  have hlt : psiN i π b ν p < π := (csInf_le' (Or.inr hmem)).trans_lt d2
  rcases (csInf_mem ⟨π, Or.inl rfl⟩ : psiN i π b ν p ∈ {κ | κ = π ∨ _}) with h | h
  · exact absurd h hlt.ne
  · exact h

end
end Z2Consistency.F4.Sem
