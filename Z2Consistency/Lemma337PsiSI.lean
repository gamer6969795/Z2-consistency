/-
  Lemma337PsiSI.lean
  ==================
  Lemma 3.37 (F₀): ψ_S(b) vs ψ_𝕀(c), and K-set tools.

  * `tot_psiS_psiI`: totality reduced to the stable pair (S, ψ_𝕀(c)), which
    is already proved, plus ONE side condition (`hSide`):
        ψ_𝕀(c) < S  ⇒  c < b  ∧  K_{ψ_S(b)}(c) < b.
    Testing shows these pairs are always decided by 5(a) in one direction
    and 5(b) in the other, matching this split.
  * `Klt_mono` (K-sets shrink as δ grows) and `Klt_bound` (weakening the
    bound), relative to transitivity instances that the combined
    induction will provide.

  OPEN (see NOTES.md, "Where it is stuck"): `hSide` needs ψ_S(b) > T for
  S = T^†, and that in turn needs K_{ψ_S(b)}(c') < b where T = ψ_𝕀(c').
  The direct argument is circular and must be organised as a structural
  recursion over the ψ-subterms of c' inside one combined induction for
  trichotomy and transitivity.  No `sorry`.
-/
import Z2Consistency.Lemma337Cross
namespace Z2Consistency.Core
open T

theorem lt_psiS_psiI (t b c : T) :
    lt (psi (dag t) b) (psi I c) = case5 (psi (dag t) b) (psi I c) := by
  rw [lt.eq_def]; simp only []; rw [ltAP.eq_def]; simp only []; rw [ltSC.eq_def]
  unfold case2 case3 case4 case7
  simp [isSSt]

theorem lt_psiI_psiS (c t b : T) :
    lt (psi I c) (psi (dag t) b) = case5 (psi I c) (psi (dag t) b) := by
  rw [lt.eq_def]; simp only []; rw [ltAP.eq_def]; simp only []; rw [ltSC.eq_def]
  unfold case2 case3 case4 case7
  simp [isSSt]

theorem Klt_I (δ a : T) : Klt δ I a = true := by unfold Klt; rfl

/-- **ψ_S(b) vs ψ_𝕀(c), totality**, reduced to the stable pair (S, ψ_𝕀(c))
    and one side condition.  If S ≤ ψ_𝕀(c) then ψ_S(b) < ψ_𝕀(c) by 5(a).
    Otherwise ψ_𝕀(c) < S, and 5(b) gives ψ_𝕀(c) < ψ_S(b) PROVIDED
        c < b  and  K_{ψ_S(b)}(c) < b                         (`hSide`).
    `hSide` is the open obligation: it needs K-set monotonicity
    (δ ≤ δ' ⇒ K_{δ'}(x) ⊆ K_δ(x)) and transitivity of <. -/
theorem tot_psiS_psiI (t b c : T) (hstab : Tot (dag t) (psi I c))
    (hSide : lt (psi I c) (dag t) = true →
      lt c b = true ∧ Klt (psi (dag t) b) c b = true) :
    Tot (psi (dag t) b) (psi I c) := by
  unfold Tot at hstab ⊢
  rcases hstab with h | h | h
  · left; rw [lt_psiS_psiI]; unfold case5; simp [h]
  · left; rw [lt_psiS_psiI]; unfold case5; simp [h]
  · right; right
    obtain ⟨hcb, hK⟩ := hSide h
    rw [lt_psiI_psiS]; unfold case5
    simp [hcb, h, Klt_I, hK]

#print axioms tot_psiS_psiI

/-- **K-set monotonicity in δ**: raising the threshold δ to δ' shrinks the
    K-set, so K_δ(x) < a implies K_{δ'}(x) < a — given that every subterm
    below δ is below δ' (transitivity through δ, supplied by the induction). -/
theorem Klt_mono (δ δ' a : T) : ∀ x, (∀ y, SubT y x → lt y δ = true → lt y δ' = true) →
    Klt δ x a = true → Klt δ' x a = true := by
  intro x
  induction x with
  | zero => intro _ _; unfold Klt; rfl
  | Om => intro _ _; unfold Klt; rfl
  | I => intro _ _; unfold Klt; rfl
  | add u v ihu ihv =>
    intro H h; unfold Klt at h ⊢; simp only [Bool.and_eq_true] at h ⊢
    exact ⟨ihu (fun y hy => H y (.add_l hy)) h.1, ihv (fun y hy => H y (.add_r hy)) h.2⟩
  | phi u v ihu ihv =>
    intro H h; unfold Klt at h ⊢; simp only [Bool.and_eq_true] at h ⊢
    exact ⟨ihu (fun y hy => H y (.phi_l hy)) h.1, ihv (fun y hy => H y (.phi_r hy)) h.2⟩
  | psi p a' ihp iha =>
    intro H h; unfold Klt at h ⊢
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with h | ⟨⟨h1, h2⟩, h3⟩
    · left; exact H _ (.refl _) h
    · right; exact ⟨⟨h1, ihp (fun y hy => H y (.psi_l hy)) h2⟩, iha (fun y hy => H y (.psi_r hy)) h3⟩
  | dag t iht =>
    intro H h; unfold Klt at h ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with (h | h) | h
    · left; left; exact h
    · left; right; exact H _ (.refl _) h
    · right; exact iht (fun y hy => H y (.dag hy)) h

/-- **Weakening the bound**: K_δ(x) < a and a ≤ a' (via transitivity for the
    elements, supplied by the induction) give K_δ(x) < a'. -/
theorem Klt_bound (δ a a' : T) : ∀ x, (∀ y, SubT y x → lt y a = true → lt y a' = true) →
    Klt δ x a = true → Klt δ x a' = true := by
  intro x
  induction x with
  | zero => intro _ _; unfold Klt; rfl
  | Om => intro _ _; unfold Klt; rfl
  | I => intro _ _; unfold Klt; rfl
  | add u v ihu ihv =>
    intro H h; unfold Klt at h ⊢; simp only [Bool.and_eq_true] at h ⊢
    exact ⟨ihu (fun y hy => H y (.add_l hy)) h.1, ihv (fun y hy => H y (.add_r hy)) h.2⟩
  | phi u v ihu ihv =>
    intro H h; unfold Klt at h ⊢; simp only [Bool.and_eq_true] at h ⊢
    exact ⟨ihu (fun y hy => H y (.phi_l hy)) h.1, ihv (fun y hy => H y (.phi_r hy)) h.2⟩
  | psi p a' ihp iha =>
    intro H h; unfold Klt at h ⊢
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with h | ⟨⟨h1, h2⟩, h3⟩
    · left; exact h
    · right
      exact ⟨⟨H _ (.psi_r (.refl _)) h1, ihp (fun y hy => H y (.psi_l hy)) h2⟩,
             iha (fun y hy => H y (.psi_r hy)) h3⟩
  | dag t iht =>
    intro H h; unfold Klt at h ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with (h | h) | h
    · left; left; exact h
    · left; right; exact h
    · right; exact iht (fun y hy => H y (.dag hy)) h

#print axioms Klt_mono
#print axioms Klt_bound

end Z2Consistency.Core
