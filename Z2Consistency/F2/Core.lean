/-
  F2/Core.lean
  ============
  Coded terms for collapse-free OT(𝕀_1): `psi π ν a` stands for ψ^f_π(a) where the finite
  function f enters only through its code ν = o(f) (Def. 6.1 with digits kept, the repaired
  order of Finding 5).  π may be Ω, 𝕀, a †-term, or again a ψ-term (nested collapse,
  Def. 3.31.6).  Since codes are ordinary subterms, the order is total by recursion on size.
  The syntax with finite functions, and the map f ↦ o(f), are in F2/Fun.lean.
-/

namespace Z2Consistency.F2

inductive T where
  | zero | Om | I
  | add : T → T → T
  | phi : T → T → T
  | psi : T → T → T → T
  | dag : T → T
  deriving DecidableEq, Repr, Inhabited, Hashable

open T

def isSC : T → Bool
  | zero | add _ _ | phi _ _ => false
  | _ => true

def inSt : T → Bool
  | psi π _ _ => π == I
  | dag t => t == zero || inSt t
  | _ => false

def stOrZero (t : T) : Bool := t == zero || inSt t

def isSSt : T → Bool
  | dag t => stOrZero t
  | _ => false

def dagBase : T → T
  | dag t => dagBase t
  | t => t

/-- Top of the ≺-chain (Def. 3.28). -/
def top : T → T
  | psi p _ _ => top p
  | t => t
/-- p₀ (Def. 3.30.2): the argument of the innermost collapse ψ_S(·), S = top. -/
def p0 : T → T
  | psi p _ a => match p with
    | psi _ _ _ => p0 p
    | _ => a
  | _ => zero

theorem size_top (x : T) : sizeOf (top x) ≤ sizeOf x := by
  induction x with
  | psi p n a ih _ _ => simp only [top, psi.sizeOf_spec]; omega
  | _ => simp [top]
theorem size_top' {x s : T} (h : top x = dag s) : sizeOf s < sizeOf x := by
  have := size_top x; rw [h] at this; simp at this; omega

def one : T := phi zero zero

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
  | psi Om x u, psi Om y v => case5 (psi Om x u) (psi Om y v)
  | psi Om _ _, _ => true
  | _, psi Om _ _ => false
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
  | dag t, psi I y a => stOrZero t && lt t (psi I y a)
  | psi I x b, dag s => stOrZero s && (decide (psi I x b = s) || lt (psi I x b) s)
  | _, _ => false
termination_by 10 * (sizeOf β + sizeOf α) + 1
decreasing_by all_goals (simp_wf <;> omega)

/-- Case 4, for ≺-chains of any length below t^†, s^†. -/
def case4 (β α : T) : Bool :=
  match β, α with
  | dag t, psi p _ _ => match h : top p with
    | dag s => stOrZero t && stOrZero s && (decide (dag t = s) || lt (dag t) s)
    | _ => false
  | psi p _ _, dag s => match h : top p with
    | dag t => stOrZero t && stOrZero s && lt t (dag s)
    | _ => false
  | _, _ => false
termination_by 10 * (sizeOf β + sizeOf α) + 1
decreasing_by all_goals (have := size_top' h; simp_wf <;> omega)

/-- Case 5 / Prop. 3.27; functions are compared by their codes. -/
def case5 (β α : T) : Bool :=
  match β, α with
  | psi π x b, psi κ y a =>
      (decide (π = psi κ y a) || lt π (psi κ y a))                                       -- (a)
      || (lt b a && lt (psi π x b) κ && Klt (psi κ y a) π a && Klt (psi κ y a) b a
          && Klt (psi κ y a) x a)                                                          -- (b)
      || (lt a b && (Kge (psi π x b) κ b || Kge (psi π x b) a b || Kge (psi π x b) y b))   -- (c)
      || (decide (b = a) && lt κ π && Kge (psi π x b) κ b)                                 -- (d)
      || (decide (b = a) && decide (π = κ) && Klt (psi κ y a) x a && lt x y)               -- (e)
      || (decide (b = a) && decide (π = κ) && Kge (psi π x b) y b)                         -- (f)
  | _, _ => false
termination_by 10 * (sizeOf β + sizeOf α) + 1
decreasing_by all_goals (simp_wf <;> omega)

def case7 (β α : T) : Bool :=
  match β, α with
  | psi p x b, psi q y a => match h : top p, h' : top q with
    | dag t, dag s =>
      stOrZero t && stOrZero s && !(decide (t = s))
      && (lt (dag t) (psi q y a) || (lt (psi p x b) (dag s) && lt (dag s) (dag t)))
    | _, _ => false
  | _, _ => false
termination_by 10 * (sizeOf β + sizeOf α) + 1
decreasing_by all_goals (have := size_top' h; have := size_top' h'; simp_wf <;> omega)

def Klt (δ x a : T) : Bool :=
  match x with
  | zero | Om | I => true
  | add u v => Klt δ u a && Klt δ v a
  | phi u v => Klt δ u a && Klt δ v a
  | psi π y a' => lt (psi π y a') δ ||
      (lt a' a && Klt δ π a && Klt δ a' a && Klt δ y a)
  | dag t => decide (t = zero) || lt (dag t) δ || Klt δ t a
termination_by 10 * (sizeOf x + max (sizeOf δ) (sizeOf a)) + 6
decreasing_by all_goals (simp_wf <;> omega)

def Kge (δ x b : T) : Bool :=
  match x with
  | zero | Om | I => false
  | add u v => Kge δ u b || Kge δ v b
  | phi u v => Kge δ u b || Kge δ v b
  | psi π y a' => !(lt (psi π y a') δ) &&
      ((decide (b = a') || lt b a') || Kge δ π b || Kge δ a' b || Kge δ y b)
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

/-! Safe K-tests for ψ_Ω / ψ_𝕀 (Finding 4).  A ψ-chain below t^† lies below ψ_𝕀(a) iff t^† does. -/
mutual
def KI (a : T) : T → Bool
  | zero | Om | I => true
  | add u v => KI a u && KI a v
  | phi u v => KI a u && KI a v
  | psi p x c => match p with
    | Om => true
    | I => lt c a && KI a c
    | p => belowI a p || (lt c a && KI a p && KI a c && KI a x)
  | dag t => t == zero || belowI a t || KI a t
/-- For chains and †-terms: is the value below ψ_𝕀(a)? -/
def belowI (a : T) : T → Bool
  | zero => true
  | psi p _ c => match p with
    | Om => true
    | I => lt c a && KI a c
    | p => belowI a p
  | dag t => belowI a t
  | _ => false
end

/-- Is x a ψ-term whose ≺-chain ends in a †-term (Ψ-terms that can be collapsed further)? -/
def isChain : T → Bool
  | psi p _ _ => match top p with
    | dag _ => true
    | _ => false
  | _ => false
/-- The code of m(x). -/
def nu : T → T
  | psi _ x _ => x
  | _ => zero

def isOT : T → Bool
  | zero | Om | I => true
  | add x y => isOT x && isOT y && isAP x && !(decide (y = zero)) && le (head y) x
  | phi β γ => isOT β && isOT γ && phiNF β γ
  | dag t => decide (t = zero) || (isOT t && inSt t)
  | psi p x a => isOT p && isOT x && isOT a && match p with
    | Om => decide (x = zero) && Klt zero a a
    | I => decide (x = zero) && KI a a
    | dag s => Klt (dag s) (dag s) a && Klt (dag s) a a && Klt (dag s) x a          -- 3.31.5
    | psi q y b => isChain (psi q y b) && lt x y                                    -- 3.31.6
        && Klt (psi q y b) (psi q y b) a && Klt (psi q y b) a a && Klt (psi q y b) x a
        && Klt (psi q y b) x (p0 (psi q y b))                                       -- (13)
    | _ => false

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
  | psi p x a _ _ _ => unfold lt; unfold ltAP; simp [ltSC_self]
  | dag t iht => unfold lt; unfold ltAP; simp [ltSC_self]

#print axioms lt_irrefl
end Z2Consistency.F2
