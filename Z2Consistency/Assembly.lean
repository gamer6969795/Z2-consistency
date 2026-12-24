/-
  Assembly.lean: the skeleton with Arai's (repaired) notation systems plugged in.
  `Z2_consistent_of_analysis`: under `LC`, the only remaining input is the analysis of each fragment
  (embedding and cut-elimination, §§2, 4, 5).  Well-foundedness is supplied by `OTN_wf`, i.e. by the ordinal
  values, for every N and with collapse; the rest of §7 is not needed here.
  This is no gain in trust over Lean + `LC`, which is much stronger than Z₂: it says which part of the paper is unchecked.
-/
import Z2Consistency.Skeleton
import Z2Consistency.F4.Inj

namespace Z2Consistency
open F4 F4.Sem

/-- OT(𝕀_N). -/
def notaN (N : ℕ) : NotationSystem := ⟨OTN N, OTN.lt⟩
/-- OT(𝕀_ω): the union of all OT(𝕀_N). -/
def notaω : NotationSystem := ⟨{x : FT // isF x = true}, fun x y => ltF x.1 y.1 = true⟩

theorem notaω_TI (h : LC) : notaω.TI := by
  rw [TI_iff_wf]
  exact Subrelation.wf (fun {a b} q => ((lemma337_F4 h).2.2.2.2 _ _ a.2 b.2).1 q)
    (InvImage.wf (fun x : {x : FT // isF x = true} => ev (tr x.1)) Ordinal.lt_wf)

/-- What is still unchecked: proofs of Z₂ lie in fragments, and each fragment has a Gentzen-style analysis in OT(𝕀_{n+1}). -/
structure Remaining (S : Type) (falsum : S) where
  Z2Proof : S → Type
  FragProof : ℕ → S → Type
  localize : ∀ {s}, Z2Proof s → ∃ n, Nonempty (FragProof n s)
  analysis : ∀ n, GentzenAnalysis (notaN (n + 1)) S falsum (FragProof n)

theorem Z2_consistent_of_analysis {S : Type} {falsum : S} (R : Remaining S falsum) (h : LC) : R.Z2Proof falsum → False :=
  Z2_consistent
    { Z2Proof := R.Z2Proof, FragProof := R.FragProof, localize := R.localize
      nota := fun n => notaN (n + 1), notaω := notaω
      incl := fun _ x => ⟨x.1, ((Bool.and_eq_true _ _).mp x.2).1⟩
      incl_mono := fun _ _ _ q => q
      analysis := R.analysis } (notaω_TI h)
#print axioms Z2_consistent_of_analysis
end Z2Consistency
