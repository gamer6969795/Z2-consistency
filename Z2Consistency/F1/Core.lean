/-
  F1/Core.lean
  ============
  The fragment F₀⁺ of OT(𝕀_1): F₀ (see OT1Core.lean) plus the finite functions of
  Def. 3.31.5, i.e. terms ψ^f_S(a) with S ∈ SSt and f = ∅ or f = {d ↦ ξ}, d < 𝕀,
  0 < ξ < 𝕀².  No nested collapses (Def. 3.31.6) and no Mostowski collapse.

  `psi π d ξ a` is ψ^f_π(a) with f = {d ↦ ξ} if ξ ≠ 0, f = ∅ if ξ = 0 (then d = 0).
  Condition (11) of Def. 3.31.5 is not imposed: Lemma 3.37 for this larger set implies
  it for the subset.

  On these one-point functions, f <_lx g (Def. 3.25) and the repaired order by o(f)
  (Finding 5) agree and are lexicographic: ∅ first, then by d, then by ξ.
  (For d < e:  o(f) = θ̃_d(ω·a(ξ)+1) < θ̃_e(ω·a(η)+1) since ξ < 𝕀² ≤ θ̃_{e-d}(·).)

  All functions are total; termination is checked by Lean.
-/

namespace Z2Consistency.F1

inductive T where
  | zero | Om | I
  | add : T → T → T
  | phi : T → T → T
  | psi : T → T → T → T → T
  | dag : T → T
  deriving DecidableEq, Repr, Inhabited, Hashable

open T

def isSC : T → Bool
  | zero | add _ _ | phi _ _ => false
  | _ => true

def inSt : T → Bool
  | psi π _ _ _ => π == I
  | dag t => t == zero || inSt t
  | _ => false

def stOrZero (t : T) : Bool := t == zero || inSt t

def isSSt : T → Bool
  | dag t => stOrZero t
  | _ => false

def dagBase : T → T
  | dag t => dagBase t
  | t => t

def one : T := phi zero zero
def epsI : T := phi one (add I one)
/-- 𝕀² = ω^(𝕀+𝕀). -/
def Isq : T := phi zero (add I I)

theorem sizeOf_pos (x : T) : 1 ≤ sizeOf x := by
  cases x <;> simp <;> omega

mutual

def lt (x y : T) : Bool :=
  match x, y with
  | zero, zero => false
  | zero, _ => true
  | _, zero => false
  | add x1 x2, add y1 y2 => if x1 = y1 then lt x2 y2 else ltAP x1 y1
  | add x1 _, y' => if x1 = y' then false else ltAP x1 y'
  | x', add y1 _ => if x' = y1 then true else ltAP x' y1
  | x', y' => ltAP x' y'
termination_by 10 * (sizeOf x + sizeOf y) + 5
decreasing_by all_goals (simp_wf <;> omega)

def ltAP (a b : T) : Bool :=
  match a, b with
  | phi b1 g1, phi b2 g2 =>
      if lt b1 b2 then lt g1 (phi b2 g2)
      else if b1 = b2 then lt g1 g2
      else (decide (phi b1 g1 = g2) || lt (phi b1 g1) g2)
  | phi b1 g1, b' => lt b1 b' && lt g1 b'
  | a', phi b2 g2 => (decide (a' = b2) || lt a' b2) || (decide (a' = g2) || lt a' g2)
  | a', b' => ltSC a' b'
termination_by 10 * (sizeOf a + sizeOf b) + 3
decreasing_by all_goals (simp_wf <;> omega)

def ltSC (a b : T) : Bool :=
  if a = b then false
  else if b = I then true
  else if a = I then false
  else match a, b with
  | psi Om d x u, psi Om e y v => case5 (psi Om d x u) (psi Om e y v)
  | psi Om _ _ _, _ => true
  | _, psi Om _ _ _ => false
  | Om, _ => true
  | _, Om => false
  | a', b' => case2 a' b' || case3 a' b' || case4 a' b' || case5 a' b' || case7 a' b'
termination_by 10 * (sizeOf a + sizeOf b) + 2
decreasing_by all_goals (simp_wf <;> omega)

def case2 (β α : T) : Bool :=
  match β, α with
  | dag t, dag s => stOrZero t && stOrZero s && (decide (dag t = s) || lt (dag t) s)
  | _, _ => false
termination_by 10 * (sizeOf β + sizeOf α) + 1
decreasing_by all_goals (simp_wf <;> omega)

def case3 (β α : T) : Bool :=
  match β, α with
  | dag t, psi I e y a => stOrZero t && lt t (psi I e y a)
  | psi I d x b, dag s => stOrZero s && (decide (psi I d x b = s) || lt (psi I d x b) s)
  | _, _ => false
termination_by 10 * (sizeOf β + sizeOf α) + 1
decreasing_by all_goals (simp_wf <;> omega)

def case4 (β α : T) : Bool :=
  match β, α with
  | dag t, psi (dag s) _ _ _ =>
      stOrZero t && stOrZero s && (decide (dag t = s) || lt (dag t) s)
  | psi (dag t) _ _ _, dag s =>
      stOrZero t && stOrZero s && lt t (dag s)
  | _, _ => false
termination_by 10 * (sizeOf β + sizeOf α) + 1
decreasing_by all_goals (simp_wf <;> omega)

/-- One-point functions: f = {d ↦ x} (x ≠ 0) or ∅ (x = 0); lexicographic. -/
def flt (d x e y : T) : Bool :=
  (decide (x = zero) && !(decide (y = zero)))
  || (!(decide (x = zero)) && !(decide (y = zero)) && (lt d e || (decide (d = e) && lt x y)))
termination_by 10 * (sizeOf d + sizeOf x + sizeOf e + sizeOf y) + 8
decreasing_by all_goals (simp_wf <;> omega)

/-- Case 5 / Prop. 3.27 with one-point functions. -/
def case5 (β α : T) : Bool :=
  match β, α with
  | psi π d x b, psi κ e y a =>
      (decide (π = psi κ e y a) || lt π (psi κ e y a))                                   -- (a)
      || (lt b a && lt (psi π d x b) κ && Klt (psi κ e y a) π a && Klt (psi κ e y a) b a
          && Klt (psi κ e y a) d a && Klt (psi κ e y a) x a)                               -- (b)
      || (lt a b && (Kge (psi π d x b) κ b || Kge (psi π d x b) a b
          || Kge (psi π d x b) e b || Kge (psi π d x b) y b))                              -- (c)
      || (decide (b = a) && lt κ π && Kge (psi π d x b) κ b)                               -- (d)
      || (decide (b = a) && decide (π = κ) && Klt (psi κ e y a) d a && Klt (psi κ e y a) x a
          && flt d x e y)                                                                  -- (e)
      || (decide (b = a) && decide (π = κ) && (Kge (psi π d x b) e b || Kge (psi π d x b) y b)) -- (f)
  | _, _ => false
termination_by 10 * (sizeOf β + sizeOf α) + 1
decreasing_by all_goals (simp_wf <;> omega)

def case7 (β α : T) : Bool :=
  match β, α with
  | psi t d x b, psi s e y a =>
      isSSt t && isSSt s && !(decide (t = s))
      && (lt t (psi s e y a) || (lt (psi t d x b) s && lt s t))
  | _, _ => false
termination_by 10 * (sizeOf β + sizeOf α) + 1
decreasing_by all_goals (simp_wf <;> omega)

def Klt (δ x a : T) : Bool :=
  match x with
  | zero | Om | I => true
  | add u v => Klt δ u a && Klt δ v a
  | phi u v => Klt δ u a && Klt δ v a
  | psi π d y a' => lt (psi π d y a') δ ||
      (lt a' a && Klt δ π a && Klt δ a' a && Klt δ d a && Klt δ y a)
  | dag t => decide (t = zero) || lt (dag t) δ || Klt δ t a
termination_by 10 * (sizeOf x + max (sizeOf δ) (sizeOf a)) + 6
decreasing_by all_goals (simp_wf <;> omega)

def Kge (δ x b : T) : Bool :=
  match x with
  | zero | Om | I => false
  | add u v => Kge δ u b || Kge δ v b
  | phi u v => Kge δ u b || Kge δ v b
  | psi π d y a' => !(lt (psi π d y a') δ) &&
      ((decide (b = a') || lt b a') || Kge δ π b || Kge δ a' b || Kge δ d b || Kge δ y b)
  | dag t => !(decide (t = zero)) && !(lt (dag t) δ) && Kge δ t b
termination_by 10 * (sizeOf x + max (sizeOf δ) (sizeOf b)) + 6
decreasing_by all_goals (simp_wf <;> omega)

end

def le (x y : T) : Bool := decide (x = y) || lt x y

def phiNF (β γ : T) : Bool :=
  !(decide (γ = zero) && isSC β)
  && !(isSC γ && lt β γ)
  && (match γ with
      | phi β' _ => !(lt β β')
      | _ => true)

def isAP : T → Bool
  | zero | add _ _ => false
  | _ => true

def head : T → T
  | add x _ => x
  | t => t

/-! Safe K-tests for ψ_Ω / ψ_𝕀 (Finding 4). -/
mutual
def KI (a : T) : T → Bool
  | zero | Om | I => true
  | add u v => KI a u && KI a v
  | phi u v => KI a u && KI a v
  | psi Om _ _ _ => true
  | psi I _ _ c => lt c a && KI a c
  | psi (dag t) d x c => belowI a (dag t) || (lt c a && KI a (dag t) && KI a c && KI a d && KI a x)
  | psi _ _ _ _ => false
  | dag t => t == zero || belowI a (dag t) || KI a t
def belowI (a : T) : T → Bool
  | zero => true
  | psi I _ _ c => lt c a && KI a c
  | dag t => belowI a t
  | _ => false
end

def isOT : T → Bool
  | zero | Om | I => true
  | add x y => isOT x && isOT y && isAP x && !(decide (y = zero)) && le (head y) x
  | phi β γ => isOT β && isOT γ && phiNF β γ && lt (phi β γ) epsI
  | psi Om d x a => decide (d = zero) && decide (x = zero) && isOT a && Klt zero a a
  | psi I d x a => decide (d = zero) && decide (x = zero) && isOT a && KI a a
  | psi (dag s) d x a =>                                         -- 3.31.5
      isOT (dag s) && isOT a && isOT d && isOT x && isSSt (dag s)
      && (if x = zero then decide (d = zero) else (lt d I && lt x Isq))
      && Klt (dag s) (dag s) a && Klt (dag s) a a                 -- K_S({S, a} ∪ fld f) < a
      && Klt (dag s) d a && Klt (dag s) x a
      && (match dagBase (dag s) with                              -- (12)
          | psi I _ _ b => lt b a
          | _ => true)
  | psi _ _ _ _ => false
  | dag t => decide (t = zero) || (isOT t && inSt t)

instance (x y : T) : Decidable (lt x y = true) := inferInstance
instance (x : T) : Decidable (isOT x = true) := inferInstance

theorem ltSC_self (x : T) : ltSC x x = false := by unfold ltSC; simp

theorem lt_irrefl : ∀ x : T, lt x x = false := by
  intro x
  induction x with
  | zero => unfold lt; simp
  | Om => unfold lt; unfold ltAP; simp [ltSC_self]
  | I => unfold lt; unfold ltAP; simp [ltSC_self]
  | add a b iha ihb => unfold lt; simp [ihb]
  | phi b g ihb ihg => unfold lt; unfold ltAP; simp [ihb, ihg]
  | psi p d x a _ _ _ _ => unfold lt; unfold ltAP; simp [ltSC_self]
  | dag t iht => unfold lt; unfold ltAP; simp [ltSC_self]

#print axioms lt_irrefl
end Z2Consistency.F1
