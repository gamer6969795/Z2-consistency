/-
  Dist/Final.lean: `wf_collapse_free` for the terms of OT(𝕀₁) themselves (finite functions written out).
-/
import Z2Consistency.Dist.Main

namespace Z2Consistency.Dist
set_option linter.all false
open Z2Consistency.F4 Z2Consistency.F4.Sem

section
variable {N : ℕ}
theorem idx_app : ∀ a b : T, idx N false a = true → idx N false b = true → idx N false (app a b) = true := by
  intro a
  induction a with
  | zero => intro b _ h; exact h
  | add u v _ ih => intro b h h'; simp only [idx, Bool.and_eq_true] at h; simp only [app, idx, Bool.and_eq_true]; exact ⟨h.1, ih b h.2 h'⟩
  | _ => intro b h h'; cases b <;> first | exact h | (simp only [app, idx, Bool.and_eq_true] at *; tauto)
theorem idx_one : idx N false one = true := rfl
theorem idx_add1 {x : T} (h : idx N false x = true) : idx N false (add1 x) = true := by
  unfold add1; split_ifs <;> simp_all [idx, one]
theorem idx_addI {x : T} (h : idx N false x = true) : idx N false (addI x) = true := by
  unfold addI; split_ifs <;> simp_all [idx]
theorem idx_strip {x : T} (h : idx N false x = true) : idx N false (strip x) = true := by
  unfold strip; split <;> simp_all [idx]
theorem idx_Ex : ∀ n, ∀ x : T, sizeOf x ≤ n → idx N false x = true → idx N false (Ex x) = true := by
  intro n
  induction n with
  | zero => intro x h; have := sizeOf_pos x; omega
  | succ n ih =>
    intro x hn h
    cases x with
    | zero => rfl
    | I => rfl
    | add u v =>
      simp only [idx, Bool.and_eq_true] at h; simp only [T.add.sizeOf_spec] at hn
      exact idx_app _ _ (ih u (by omega) h.1) (ih v (by omega) h.2)
    | phi b g =>
      by_cases hi : hasI (.phi b g) = true
      · rw [Ex_phi hi]
        simp only [idx, Bool.and_eq_true] at h; simp only [T.phi.sizeOf_spec] at hn
        have := ih (strip g) (by have := sz_strip g; omega) (idx_strip h.2)
        simp only [idx, Bool.true_and]; exact idx_addI (idx_add1 this)
      · rw [Ex_no rfl (by simpa using hi)]; exact h
    | _ => exact h
theorem idx_Wa {x : T} (h : idx N false x = true) : idx N false (Wa x) = true := by
  induction x with
  | add u v i1 i2 => simp only [idx, Bool.and_eq_true] at h; exact idx_app _ _ (i1 h.1) (i2 h.2)
  | phi b g =>
    simp only [Wa]; split_ifs
    · simp only [idx, Bool.and_eq_true] at h; simp only [idx, Bool.true_and]; exact idx_add1 (idx_Ex _ g le_rfl h.2)
    · exact h
  | I => rfl
  | _ => exact h
theorem idx_expOf {x : T} (h : idx N false x = true) : idx N false (expOf x) = true := by
  cases x with
  | phi b g => simp only [expOf]; split_ifs; exacts [by simp only [idx, Bool.and_eq_true] at h; exact h.2, h]
  | _ => exact h
theorem idx_mulI {x : T} (h : idx N false x = true) : idx N false (mulI x) = true := by
  induction x with
  | add u v i1 i2 => simp only [idx, Bool.and_eq_true] at h; exact idx_app _ _ (i1 h.1) (i2 h.2)
  | phi b g =>
    have h' := h
    simp only [idx, Bool.and_eq_true] at h'
    simp only [mulI]; split_ifs
    · rfl
    · simp only [idx, Bool.true_and]; exact idx_addI h'.2
    · exact h
    · simp only [idx, Bool.true_and, Bool.and_eq_true]; exact h'
  | zero | I => rfl
  | _ => simpa only [mulI, idx, Bool.true_and] using h
theorem idx_theta : ∀ d x : T, idx N false d = true → idx N false x = true → idx N false (theta d x) = true := by
  intro d
  induction d with
  | zero => intro x _ h; exact h
  | add u v _ ih =>
    intro x h hx; simp only [idx, Bool.and_eq_true] at h
    simp only [theta, idx, Bool.and_eq_true]; exact ⟨idx_expOf h.1, idx_mulI (ih x h.2 hx)⟩
  | _ => intro x h hx; simp only [theta]; exact Bool.and_eq_true_iff.2 ⟨idx_expOf h, idx_mulI hx⟩
theorem idx_sub : ∀ a c : T, idx N false a = true → idx N false (sub a c) = true := by
  intro a
  induction a with
  | add u v _ ih =>
    intro c h
    have h' := h; simp only [idx, Bool.and_eq_true] at h'
    cases c <;> simp only [sub] <;> split_ifs <;> first | exact h | exact h'.2 | exact ih _ h'.2
  | _ => intro c h; cases c <;> exact h
theorem idx_oF : ∀ L : List (T × T), (∀ q ∈ L, idx N false q.1 = true ∧ idx N false q.2 = true) → idx N false (oF L) = true
  | [], _ => rfl
  | [(c, x)], h => idx_Wa (h (c, x) (by simp)).2
  | (c, x) :: (c', x') :: r, h =>
    idx_app _ _ (idx_Wa (h (c, x) (by simp)).2) (idx_theta _ _ (idx_sub _ _ (h (c', x') (by simp)).1)
      (idx_app _ _ (idx_oF ((c', x') :: r) (fun q hq => h q (List.mem_cons_of_mem _ hq))) idx_one))
theorem idx_code (L : List (T × T)) (h : ∀ q ∈ L, idx N false q.1 = true ∧ idx N false q.2 = true) : idx N false (code L) = true := by
  cases L with
  | nil => rfl
  | cons p r =>
    simp only [F4.code]; split_ifs
    · exact idx_oF _ h
    · refine idx_oF _ (fun q hq => ?_)
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨rfl, rfl⟩
      · exact h q hq
end

/-- No Mostowski collapse in x. -/
def cfree : FT → Bool
  | .coll _ _ => false
  | .add x y | .phi x y => cfree x && cfree y
  | .dag _ x => cfree x
  | .psi p f a => cfree p && cfree f && cfree a
  | .pt c v f => cfree c && cfree v && cfree f
  | _ => true

theorem idx_tr {N : ℕ} : ∀ x : FT, (cfree x = true → inN N x = true → idx N false (tr x) = true) ∧
    (cfree x = true → inN N x = true → ∀ q ∈ trL x, idx N false q.1 = true ∧ idx N false q.2 = true) := by
  intro x
  induction x with
  | add x y i1 i2 =>
    refine ⟨fun h h' => ?_, fun _ _ q hq => by simp [trL] at hq⟩
    simp only [cfree, inN, Bool.and_eq_true] at h h'
    simp only [tr, idx, Bool.and_eq_true]; exact ⟨i1.1 h.1 h'.1, i2.1 h.2 h'.2⟩
  | phi x y i1 i2 =>
    refine ⟨fun h h' => ?_, fun _ _ q hq => by simp [trL] at hq⟩
    simp only [cfree, inN, Bool.and_eq_true] at h h'
    simp only [tr, idx, Bool.and_eq_true]; exact ⟨i1.1 h.1 h'.1, i2.1 h.2 h'.2⟩
  | dag i x i1 =>
    refine ⟨fun h h' => ?_, fun _ _ q hq => by simp [trL] at hq⟩
    simp only [cfree] at h; simp only [inN, Bool.and_eq_true] at h'
    simp only [tr, idx, Bool.and_eq_true]; exact ⟨h'.1, i1.1 h h'.2⟩
  | psi p f a i1 i2 i3 =>
    refine ⟨fun h h' => ?_, fun _ _ q hq => by simp [trL] at hq⟩
    simp only [cfree, inN, Bool.and_eq_true] at h h'
    simp only [tr, idx, Bool.and_eq_true]
    exact ⟨⟨i1.1 h.1.1 h'.1.1, idx_code _ (i2.2 h.1.2 h'.1.2)⟩, i3.1 h.2 h'.2⟩
  | pt c v f i1 i2 i3 =>
    refine ⟨fun _ _ => rfl, fun h h' q hq => ?_⟩
    simp only [cfree, inN, Bool.and_eq_true] at h h'
    simp only [trL, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨i1.1 h.1.1 h'.1.1, i2.1 h.1.2 h'.1.2⟩
    · exact i3.2 h.2 h'.2 q hq
  | coll r b _ _ => exact ⟨fun h => by simp [cfree] at h, fun h => by simp [cfree] at h⟩
  | _ => exact ⟨fun _ _ => rfl, fun _ _ q hq => by simp [trL] at hq⟩

/-- **The collapse-free terms of OT(𝕀₁) are well-founded**, by Arai's method of distinguished sets (repaired), under `LC`, which is
    used for the laws of the order.  Terms 0, Ω, 𝕀, +, φ, x^†, ψ^f_π(a), with π ∈ {Ω, 𝕀} ∪ SSt ∪ Ψ and any finite functions f. -/
theorem OT1_collapse_free_wf (hLC : LC) :
    WellFounded (fun x y : {x : FT // isF x = true ∧ inN 1 x = true ∧ cfree x = true} => ltF x.1 y.1 = true) := by
  haveI : HasLC := ⟨hLC⟩
  let f : {x : FT // isF x = true ∧ inN 1 x = true ∧ cfree x = true} → TV 1 false :=
    fun x => ⟨tr x.1, isF_isOT x.2.1, (idx_tr x.1).1 x.2.2.2 x.2.2.1⟩
  exact Subrelation.wf (fun {a b} h => (tv_lt' (x := f a) (y := f b)).2 h) (InvImage.wf f wf_collapse_free)
#print axioms OT1_collapse_free_wf
end Z2Consistency.Dist
