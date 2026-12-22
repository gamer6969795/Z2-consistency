/-
  OT1Core.lean
  ============
  Toward Lemma 3.37 (arXiv:2311.12459v4, p. 21) for the core fragment F₀ of
  OT(𝕀_1): terms built from 0, Ω, 𝕀, +, φ, ψ_Ω, ψ_𝕀, † and ψ_S(a) with
  S ∈ SSt and empty finite function (Def. 3.31.1–5 with f = ∅; no
  Mostowski collapse).

  Unlike `OT1.lean` (which is `partial`), every function here is TOTAL:
  the order, the K-set tests and membership are defined by well-founded
  recursion, with termination checked by Lean.  This proves the
  "computable / decidable" half of Lemma 3.37 for F₀.

  Representation:
    * ψ is uniform: `psi π a` is ψ_Ω(a) for π = Om, ψ_𝕀(a) for π = I, and
      ψ_S(a) for π = S ∈ SSt.
    * sums are binary and right-nested: `add x y` = x + y, with x additive
      principal and y the (non-zero) rest.

  The K-sets of Def. 3.31 are never built as lists.  Instead
    `Klt δ x a`  decides  K_δ(x) < a   (every element is < a), and
    `Kge δ x b`  decides  b ≤ K_δ(x)   (some element is ≥ b).
-/

namespace Z2Consistency.Core

inductive T where
  | zero | Om | I
  | add : T → T → T
  | phi : T → T → T
  | psi : T → T → T
  | dag : T → T
  deriving DecidableEq, Repr

open T

/-! ## Shapes (no order needed) -/

def isSC : T → Bool
  | zero | add _ _ | phi _ _ => false
  | _ => true

/-- St = St₁ (N = 1): ψ_𝕀(a) and daggers over 0 / ψ_𝕀(a). -/
def inSt : T → Bool
  | psi π _ => π == I
  | dag t => t == zero || inSt t
  | _ => false

def stOrZero (t : T) : Bool := t == zero || inSt t

def isSSt : T → Bool
  | dag t => stOrZero t
  | _ => false

/-- T^{†⋯†} ↦ T. -/
def dagBase : T → T
  | dag t => dagBase t
  | t => t

def one : T := phi zero zero
def epsI : T := phi one (add I one)      -- ε(𝕀) = φ1(𝕀+1)

theorem sizeOf_pos (x : T) : 1 ≤ sizeOf x := by
  cases x <;> simp <;> omega

/-! ## The order and the K-set tests (one well-founded recursion)

Measure: 10·(size) + tag, with tags  case* 1 < ltSC 2 < ltAP 3 < lt 5 < K* 6.
Every call either strictly decreases the size part, or keeps it and
decreases the tag. -/

mutual

/-- x < y. -/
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

/-- Comparison of additive principal terms (Veblen normal forms). -/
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

/-- Def. 3.35 restricted to F₀ (cases 1–5 and 7; cases 6 and 8 concern
    collapsed terms), plus the comparisons with 𝕀 and ψ_Ω that Def. 3.35
    leaves to Lemma 3.16 / Def. 3.8.4 (see NOTES.md, RECON 2). -/
def ltSC (a b : T) : Bool :=
  if a = b then false
  else if b = I then true
  else if a = I then false
  else match a, b with
  | psi Om x, psi Om y => case5 (psi Om x) (psi Om y)
  | psi Om _, _ => true
  | _, psi Om _ => false
  | Om, _ => true
  | _, Om => false
  | a', b' => case2 a' b' || case3 a' b' || case4 a' b' || case5 a' b' || case7 a' b'
termination_by 10 * (sizeOf a + sizeOf b) + 2
decreasing_by all_goals (simp_wf <;> omega)

/-- Case 2 (N = 1: i = k = 1, "T^† ≤ S"). -/
def case2 (β α : T) : Bool :=
  match β, α with
  | dag t, dag s => stOrZero t && stOrZero s && (decide (dag t = s) || lt (dag t) s)
  | _, _ => false
termination_by 10 * (sizeOf β + sizeOf α) + 1
decreasing_by all_goals (simp_wf <;> omega)

/-- Case 3: α ≺ 𝕀 means α = ψ_𝕀(a). -/
def case3 (β α : T) : Bool :=
  match β, α with
  | dag t, psi I a => stOrZero t && lt t (psi I a)
  | psi I b, dag s => stOrZero s && (decide (psi I b = s) || lt (psi I b) s)
  | _, _ => false
termination_by 10 * (sizeOf β + sizeOf α) + 1
decreasing_by all_goals (simp_wf <;> omega)

/-- Case 4 with k = 0 (α ≺ S^†) and i = 0 (β ≺ T^†). -/
def case4 (β α : T) : Bool :=
  match β, α with
  | dag t, psi (dag s) a =>
      stOrZero t && stOrZero s && (decide (dag t = s) || lt (dag t) s)
  | psi (dag t) b, dag s =>
      stOrZero t && stOrZero s && lt t (dag s)
  | _, _ => false
termination_by 10 * (sizeOf β + sizeOf α) + 1
decreasing_by all_goals (simp_wf <;> omega)

/-- Case 5 / Prop. 3.27 with f = g = ∅ (so 5(e) and 5(f) are false). -/
def case5 (β α : T) : Bool :=
  match β, α with
  | psi π b, psi κ a =>
      (decide (π = psi κ a) || lt π (psi κ a))                                     -- (a)
      || (lt b a && lt (psi π b) κ && Klt (psi κ a) π a && Klt (psi κ a) b a)        -- (b)
      || (lt a b && (Kge (psi π b) κ b || Kge (psi π b) a b))                        -- (c)
      || (decide (b = a) && lt κ π && Kge (psi π b) κ b)                             -- (d)
  | _, _ => false
termination_by 10 * (sizeOf β + sizeOf α) + 1
decreasing_by all_goals (simp_wf <;> omega)

/-- Case 7: β ≺^R T, α ≺^R S with T ≠ S ∈ SSt; on F₀, ψ_T(b) ≺^R T. -/
def case7 (β α : T) : Bool :=
  match β, α with
  | psi t b, psi s a =>
      isSSt t && isSSt s && !(decide (t = s))
      && (lt t (psi s a) || (lt (psi t b) s && lt s t))
  | _, _ => false
termination_by 10 * (sizeOf β + sizeOf α) + 1
decreasing_by all_goals (simp_wf <;> omega)

/-- K_δ(x) < a  (Def. 3.31, K-sets with X = {β : β < δ}). -/
def Klt (δ x a : T) : Bool :=
  match x with
  | zero | Om | I => true
  | add u v => Klt δ u a && Klt δ v a
  | phi u v => Klt δ u a && Klt δ v a
  | psi π a' => lt (psi π a') δ || (lt a' a && Klt δ π a && Klt δ a' a)
  | dag t => decide (t = zero) || lt (dag t) δ || Klt δ t a
termination_by 10 * (sizeOf x + max (sizeOf δ) (sizeOf a)) + 6
decreasing_by all_goals (simp_wf <;> omega)

/-- b ≤ K_δ(x)  (some element of K_δ(x) is ≥ b). -/
def Kge (δ x b : T) : Bool :=
  match x with
  | zero | Om | I => false
  | add u v => Kge δ u b || Kge δ v b
  | phi u v => Kge δ u b || Kge δ v b
  | psi π a' => !(lt (psi π a') δ) && ((decide (b = a') || lt b a') || Kge δ π b || Kge δ a' b)
  | dag t => !(decide (t = zero)) && !(lt (dag t) δ) && Kge δ t b
termination_by 10 * (sizeOf x + max (sizeOf δ) (sizeOf b)) + 6
decreasing_by all_goals (simp_wf <;> omega)

end

def le (x y : T) : Bool := decide (x = y) || lt x y

/-! ## Membership in F₀ (Def. 3.31.1–5 with f = ∅) -/

/-- Normal form of φβγ: β, γ < φβγ. -/
def phiNF (β γ : T) : Bool :=
  !(decide (γ = zero) && isSC β)
  && !(isSC γ && lt β γ)
  && (match γ with
      | phi β' _ => !(lt β β')
      | _ => true)

def isAP : T → Bool
  | zero | add _ _ => false
  | _ => true

/-- Leading component of a sum. -/
def head : T → T
  | add x _ => x
  | t => t

/-! ## Safe K-tests for ψ_Ω / ψ_𝕀 (Finding 4, see NOTES.md)

Def. 3.31.3–4 admit ψ_Ω(a), ψ_𝕀(a) when K_α(a) < a with X = {β : β < α}, α the
term being admitted.  Deciding "β < α" by Def. 3.35 uses clauses 5(c)/(d), which
are only justified when α is already a normal form; read literally this admits
e.g. ψ_Ω(ψ_Ω(Ω)), which is not one.  We decide the filter without presupposing α:
for ψ_Ω the filter is never needed (Buchholz' unfiltered K, i.e. δ = 0); for ψ_𝕀
it is decided by `belowI`. -/

mutual
/-- K_{ψ_𝕀(a)}(x) < a, with the filter "β < ψ_𝕀(a)" decided safely. -/
def KI (a : T) : T → Bool
  | zero | Om | I => true
  | add u v => KI a u && KI a v
  | phi u v => KI a u && KI a v
  | psi Om _ => true
  | psi I c => lt c a && KI a c
  | psi (dag t) c => belowI a (dag t) || (lt c a && KI a (dag t) && KI a c)
  | psi _ _ => false
  | dag t => t == zero || belowI a (dag t) || KI a t
/-- β (0 or an St-term) lies below ψ_𝕀(a). -/
def belowI (a : T) : T → Bool
  | zero => true
  | psi I c => lt c a && KI a c
  | dag t => belowI a t
  | _ => false
end

def isOT : T → Bool
  | zero | Om | I => true
  | add x y => isOT x && isOT y && isAP x && !(decide (y = zero)) && le (head y) x
  | phi β γ => isOT β && isOT γ && phiNF β γ && lt (phi β γ) epsI
  | psi Om a => isOT a && Klt zero a a          -- 3.31.3, repaired (Finding 4)
  | psi I a => isOT a && KI a a                  -- 3.31.4, repaired (Finding 4)
  | psi (dag s) a =>                                           -- 3.31.5, f = ∅
      isOT (dag s) && isOT a && isSSt (dag s)
      && Klt (dag s) (dag s) a && Klt (dag s) a a              -- K_S({S, a}) < a
      && (match dagBase (dag s) with                           -- (12)
          | psi I b => lt b a
          | _ => true)
  | psi _ _ => false
  | dag t => decide (t = zero) || (isOT t && inSt t)

/-! ## First results toward Lemma 3.37 -/

/-- Lemma 3.37, decidability part (F₀): `<`, `=` and membership are decided
    by total, terminating functions. -/
instance : DecidableEq T := inferInstance
instance (x y : T) : Decidable (lt x y = true) := inferInstance
instance (x : T) : Decidable (isOT x = true) := inferInstance

theorem ltSC_self (x : T) : ltSC x x = false := by
  unfold ltSC; simp

/-- Lemma 3.37, irreflexivity (F₀): ¬ (x < x), for all terms. -/
theorem lt_irrefl : ∀ x : T, lt x x = false := by
  intro x
  induction x with
  | zero => unfold lt; simp
  | Om => unfold lt; unfold ltAP; simp [ltSC_self]
  | I => unfold lt; unfold ltAP; simp [ltSC_self]
  | add a b iha ihb => unfold lt; simp [ihb]
  | phi b g ihb ihg => unfold lt; unfold ltAP; simp [ihb, ihg]
  | psi p a ihp iha => unfold lt; unfold ltAP; simp [ltSC_self]
  | dag t iht => unfold lt; unfold ltAP; simp [ltSC_self]

theorem not_lt_zero (x : T) : lt x zero = false := by
  cases x <;> (unfold lt; simp)

theorem zero_lt (x : T) (h : x ≠ zero) : lt zero x = true := by
  cases x <;> first | exact absurd rfl h | (unfold lt; simp)

-- No `sorry`, only Lean's standard axioms:
#print axioms lt_irrefl
#print axioms zero_lt

end Z2Consistency.Core
