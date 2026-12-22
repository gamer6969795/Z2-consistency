/-
  Sem/Final.lean
  ==============
  The joint induction that discharges all hypotheses, and Lemma 3.37 for F₀.

  Outer induction on the size cap M:   VB M ∧ SL (M+1)
    (valid terms of size ≤ M are semantically valid; the order is sound on them).
  Inner induction on the size-sum S:   SB M S ∧ TB M S
    (soundness and trichotomy for pairs of size ≤ M with sum < S), using the
    converse K-lemma at each level.
-/
import Z2Consistency.Sem.Converse

namespace Z2Consistency.Sem
open Cardinal Ordinal Z2Consistency.Core

theorem SB_of_SL {M S : Nat} (HL : SL (M + 1)) : SB M S :=
  fun u v hu hv _ hu' hv' h => HL u v (by omega) (by omega) hu' hv' h

/-- Semantic validity at size M+1 from soundness below. -/
theorem svt_step {M : Nat} (HV : VB M) (HL : SL (M + 1)) : VB (M + 1) := by
  intro z hzM hz
  by_cases hz' : sizeOf z ≤ M
  · exact HV z hz' hz
  have HS : SB M (2 * M + 3) := SB_of_SL HL
  cases z with
  | psi p c =>
    obtain ⟨hc, hp⟩ := isOT_psi hz
    have hcM : sizeOf c ≤ M := by sz
    rcases hp with rfl | rfl | ⟨s, rfl, hs, -⟩
    · have hv : Klt T.zero c c = true := by
        unfold isOT at hz; simp only [Bool.and_eq_true] at hz; exact hz.2
      have h1 : sizeOf c ≥ 1 := sizeOf_pos c
      exact klt_hull HV HS c T.zero c hcM (by sz) hcM (by sz) (by sz) hc isOT_zero hc hv
    · have hv : KI c c = true := by
        unfold isOT at hz; simp only [Bool.and_eq_true] at hz; exact hz.2
      exact (ki_hull HV HS hc hcM c hcM (by sz) hc).1 hv
    · have hv := hz
      unfold isOT at hv; simp only [Bool.and_eq_true] at hv
      obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hK1⟩, hK2⟩, -⟩ := hv
      have hsM : sizeOf (T.dag s) ≤ M := by sz
      exact ⟨klt_hull HV HS _ _ _ hsM hsM hcM (by sz) (by sz) hs hs hc hK1,
        klt_hull HV HS _ _ _ hcM hsM hcM (by sz) (by sz) hc hs hc hK2⟩
  | _ => simp [SVt]

/-- Trichotomy below the cap, from soundness below the cap. -/
theorem TL_of_SL {M : Nat} (HL : SL (M + 1)) : TL (M + 1) := by
  intro u v hu hv hu' hv'
  exact tri_F0_le M (fun x y hx hy hxM hyM _ ⟨h1, h2⟩ =>
    _root_.lt_irrefl _ ((HL _ _ (by omega) (by omega) hx hy h1).trans
      (HL _ _ (by omega) (by omega) hy hx h2))) u v hu' hv' (by omega) (by omega)

/-- Inner induction on the size-sum. -/
theorem inner {M : Nat} (HV : VB M) (HL : SL M) (HT : TL M) :
    ∀ S, SB M S ∧ TB M S := by
  intro S
  induction S with
  | zero => exact ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
                   fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ S ih =>
    obtain ⟨HS, HTB⟩ := ih
    have HC := convK HV HL HT HS HTB
    have SB' : SB M (S + 1) := by
      intro u v hu hv hs hu' hv' h
      by_cases hlt : sizeOf u + sizeOf v < S
      · exact HS u v hu hv hlt hu' hv' h
      · exact sound_lt HV HL HT HS HC hu' hv' hu hv (by omega) h
    refine ⟨SB', ?_⟩
    intro u v hu hv hs hu' hv'
    by_cases hlt : sizeOf u + sizeOf v < S
    · exact HTB u v hu hv hlt hu' hv'
    · have IH : ∀ a b, isOT a = true → isOT b = true →
          (sizeOf a + sizeOf b < sizeOf u + sizeOf v ∧ (sizeOf a ≤ sizeOf u ∨ sizeOf a ≤ sizeOf v) ∧
            (sizeOf b ≤ sizeOf u ∨ sizeOf b ≤ sizeOf v)) → Tri a b :=
        fun a b ha hb h => HTB a b (by omega) (by omega) (by omega) ha hb
      exact tri_step u v hu' hv' IH (fun hc => ⟨tot_cross u v hu' hv' hc IH,
        fun ⟨h1, h2⟩ => _root_.lt_irrefl _ ((SB' u v hu hv hs hu' hv' h1).trans
          (SB' v u hv hu (by omega) hv' hu' h2))⟩)

/-- Outer induction on the size cap. -/
theorem stage : ∀ M, VB M ∧ SL (M + 1) := by
  intro M
  induction M with
  | zero =>
    refine ⟨fun z hz _ => absurd hz (by have := sizeOf_pos z; omega),
      fun u _ hu _ _ _ _ => absurd hu (by have := sizeOf_pos u; omega)⟩
  | succ M ih =>
    obtain ⟨HV, HL⟩ := ih
    have HV' := svt_step HV HL
    have HT := TL_of_SL HL
    have HS := (inner HV' HL HT (2 * M + 5)).1
    exact ⟨HV', fun u v hu hv hu' hv' h => HS u v (by omega) (by omega) (by omega) hu' hv' h⟩

/-- **Soundness of the F₀ order**: x < y ⇒ ⟦x⟧ < ⟦y⟧ for all valid terms. -/
theorem sound : Sound := by
  intro x y hx hy h
  exact (stage (sizeOf x + sizeOf y)).2 x y (by omega) (by omega) hx hy h

#print axioms sound

/-- **Lemma 3.37 (arXiv:2311.12459v4, p. 21) for the fragment F₀** (N = 1, empty finite
    functions, no Mostowski collapse; Def. 3.31.3–4 with the non-circular K-test of
    Finding 4).  The order `lt` on valid terms is a decidable strict linear order —
    irreflexive, asymmetric, transitive and total — and the interpretation ⟦·⟧ into the
    ordinals of Def. 3.8 is an order embedding. -/
theorem lemma337_F0 :
    (∀ x, lt x x = false) ∧
    (∀ x y, isOT x = true → isOT y = true → lt x y = true → lt y x = false) ∧
    (∀ x y z, isOT x = true → isOT y = true → isOT z = true →
        lt x y = true → lt y z = true → lt x z = true) ∧
    (∀ x y, isOT x = true → isOT y = true → lt x y = true ∨ x = y ∨ lt y x = true) ∧
    (∀ x y, isOT x = true → isOT y = true → (lt x y = true ↔ ev x < ev y)) :=
  lemma337_of_sound sound

#print axioms lemma337_F0

end Z2Consistency.Sem
