/-
  CNF.lean
  ========
  First concrete notation layer: Cantor-normal-form terms
      ω^e · (n+1) + a
  with a computable comparison, proved to be a strict total order.
  Arai's OT(𝕀_N) contains this layer (its "Cantor normal-form sums");
  the ψ / φ / †-constructors are added on top of it later.

  Core Lean 4 only.
-/

namespace Z2Consistency.CNF

/-- `oadd e n a` denotes ω^e · (n+1) + a. -/
inductive ON where
  | zero : ON
  | oadd : ON → Nat → ON → ON
  deriving DecidableEq, Repr

open ON

/-- Lexicographic comparison: exponent, then coefficient, then tail.
    On normal forms (exponents strictly decreasing) this is the ordinal order. -/
def cmp : ON → ON → Ordering
  | zero, zero => .eq
  | zero, oadd .. => .lt
  | oadd .., zero => .gt
  | oadd e n a, oadd e' n' a' =>
    match cmp e e' with
    | .lt => .lt
    | .gt => .gt
    | .eq =>
      if n < n' then .lt else if n' < n then .gt else cmp a a'

def lt (x y : ON) : Prop := cmp x y = .lt

instance : DecidableRel lt := fun x y => inferInstanceAs (Decidable (cmp x y = .lt))

theorem cmp_self : ∀ x, cmp x x = .eq
  | zero => rfl
  | oadd e n a => by
    simp [cmp, cmp_self e, cmp_self a]

theorem cmp_eq_iff : ∀ x y, cmp x y = .eq ↔ x = y
  | zero, zero => by simp [cmp]
  | zero, oadd .. => by simp [cmp]
  | oadd .., zero => by simp [cmp]
  | oadd e n a, oadd e' n' a' => by
    constructor
    · intro h
      simp only [cmp] at h
      split at h
      · cases h
      · cases h
      · rename_i he
        have he' := (cmp_eq_iff e e').1 he
        by_cases h1 : n < n'
        · simp [h1] at h
        · by_cases h2 : n' < n
          · simp [h1, h2] at h
          · simp [h1, h2] at h
            have ha := (cmp_eq_iff a a').1 h
            have hn : n = n' := by omega
            subst he' hn ha; rfl
    · intro h; rw [h]; exact cmp_self _

theorem cmp_swap : ∀ x y, cmp y x = (cmp x y).swap
  | zero, zero => rfl
  | zero, oadd .. => rfl
  | oadd .., zero => rfl
  | oadd e n a, oadd e' n' a' => by
    have ih1 := cmp_swap e e'
    have ih2 := cmp_swap a a'
    simp only [cmp]
    cases h : cmp e e' <;> simp [h] at ih1 <;> simp [ih1, Ordering.swap]
    by_cases h1 : n < n'
    · have : ¬ n' < n := by omega
      simp [h1, this]
    · by_cases h2 : n' < n
      · simp [h1, h2]
      · simp [h1, h2, ih2]; cases cmp a a' <;> rfl

theorem lt_irrefl (x : ON) : ¬ lt x x := by
  simp [lt, cmp_self]

theorem lt_trichotomy (x y : ON) : lt x y ∨ x = y ∨ lt y x := by
  unfold lt
  rw [cmp_swap x y, ← cmp_eq_iff x y]
  cases cmp x y <;> simp [Ordering.swap]

theorem tail_lt (n m : Nat) (a b : ON) :
    (if n < m then Ordering.lt else if m < n then Ordering.gt else cmp a b) = .lt ↔
      n < m ∨ (n = m ∧ cmp a b = .lt) := by
  by_cases h1 : n < m
  · simp [h1]
  · by_cases h2 : m < n
    · simp [h1, h2]; intro h; omega
    · have : n = m := by omega
      simp [this]

theorem lt_trans : ∀ x y z, lt x y → lt y z → lt x z
  | zero, zero, _, h, _ => by simp [lt, cmp] at h
  | _, oadd .., zero, _, h => by simp [lt, cmp] at h
  | oadd .., zero, _, h, _ => by simp [lt, cmp] at h
  | zero, oadd .., oadd .., _, _ => rfl
  | oadd e₁ n₁ a₁, oadd e₂ n₂ a₂, oadd e₃ n₃ a₃, h₁, h₂ => by
    unfold lt at *
    simp only [cmp] at h₁ h₂ ⊢
    -- Case on the exponent comparisons.
    cases c12 : cmp e₁ e₂ <;> cases c23 : cmp e₂ e₃ <;> simp only [c12, c23, reduceCtorEq] at h₁ h₂
    · -- lt, lt
      have : cmp e₁ e₃ = .lt := lt_trans e₁ e₂ e₃ c12 c23
      simp [this]
    · -- lt, eq
      have := (cmp_eq_iff _ _).1 c23; subst this; simp [c12]
    · -- eq, lt
      have := (cmp_eq_iff _ _).1 c12; subst this; simp [c23]
    · -- eq, eq
      have := (cmp_eq_iff _ _).1 c12; subst this
      have := (cmp_eq_iff _ _).1 c23; subst this
      simp only [cmp_self] at h₁ h₂ ⊢
      rw [tail_lt] at h₁ h₂ ⊢
      rcases h₁ with h | ⟨rfl, h⟩ <;> rcases h₂ with h' | ⟨rfl, h'⟩
      · left; omega
      · left; exact h
      · left; exact h'
      · right; exact ⟨rfl, lt_trans a₁ a₂ a₃ h h'⟩

/-- Normal form: exponents strictly decreasing along the sum.
    (Needed for `lt` to match the ordinal order and for well-foundedness.) -/
def NF : ON → Prop
  | zero => True
  | oadd e _ a => NF e ∧ NF a ∧
      (match a with
       | zero => True
       | oadd e' _ _ => lt e' e)

-- Quick computational checks (ω^1 + 3 < ω^2, etc.).
def ω1 : ON := oadd (oadd zero 0 zero) 0 zero          -- ω
def three : ON := oadd zero 2 zero                     -- 3
def ω2 : ON := oadd (oadd zero 1 zero) 0 zero          -- ω^2
example : lt (oadd (oadd zero 0 zero) 0 three) ω2 := by decide
example : lt three ω1 := by decide
example : ¬ lt ω2 ω1 := by decide

end Z2Consistency.CNF
