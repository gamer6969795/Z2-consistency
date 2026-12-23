/-
  F3/Core.lean
  ============
  Coded terms for OT(𝕀_1) with ONE level of Mostowski collapse (Defs. 3.31.8–9, 3.33).
  F2/Core.lean plus the constructor `Ib ρ` for 𝕀[ρ].

  Collapsed terms α[ρ/S], ρ ≺ S, are written out by Def. 3.33:  𝕀[ρ/S] = `Ib ρ`,
  S^†[ρ/S] = `dag ρ` (for N = 1 a ψ-term ρ ≺ S is not stable, so ρ^† has no other meaning),
  further †'s, ψ_{𝕀[ρ]}(a) and ψ^ν_π(a) with π collapsed.  The WORLD of a strongly critical term
  is the ρ it was collapsed with (`wd x = ρ`), or 0 if it is not collapsed.  `un ρ S` undoes
  the collapse (Def. 3.45), `cx ρ S` performs it.

  Order of strongly critical terms (Def. 3.35.6, 8, with the repair of Def. 3.34, Finding 3):
  everything in world ρ lies just above ρ, and inside a world terms are compared uncollapsed.
  `un` makes terms smaller, so the order terminates by recursion on size.
-/

namespace Z2Consistency.F3
set_option linter.all false

inductive T where
  | zero | Om | I
  | add : T → T → T
  | phi : T → T → T
  | psi : T → T → T → T
  | dag : T → T
  | Ib : T → T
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
/-- Is x a ψ-term whose ≺-chain ends in a †-term (Ψ-terms that can be collapsed further)? -/
def isChain : T → Bool
  | psi p _ _ => match top p with
    | dag _ => true
    | _ => false
  | _ => false
/-- The world of a strongly critical term: ρ for terms α[ρ/S], else 0. -/
def wd : T → T
  | Ib r => r
  | dag t => if isChain t then t else wd t
  | psi p _ _ => wd p
  | _ => zero
/-- Undo the collapse with ρ ≺ S (Def. 3.45). -/
def un (r S : T) : T → T
  | add x y => add (un r S x) (un r S y)
  | phi x y => phi (un r S x) (un r S y)
  | Ib t => if t = r then I else Ib t
  | dag t => if wd (dag t) = r then dag (un r S t) else dag t
  | psi p n a => if psi p n a = r then S
      else if wd p = r then psi (un r S p) (un r S n) (un r S a) else psi p n a
  | t => t
/-- p₀ (Def. 3.30.2): the argument of the innermost collapse ψ_S(·), S = top. -/
def p0 : T → T
  | psi p _ a => match p with
    | psi _ _ _ => p0 p
    | _ => a
  | _ => zero

theorem sizeOf_pos (x : T) : 1 ≤ sizeOf x := by
  cases x <;> simp <;> omega

theorem size_top (x : T) : sizeOf (top x) ≤ sizeOf x := by
  induction x with
  | psi p n a ih _ _ => simp only [top, psi.sizeOf_spec]; omega
  | _ => simp [top]
theorem size_top' {x s : T} (h : top x = dag s) : sizeOf s < sizeOf x := by
  have := size_top x; rw [h] at this; simp at this; omega

theorem size_top_lt {x : T} (h : isChain x = true) : sizeOf (top x) < sizeOf x := by
  cases x with
  | psi p n a => have := size_top p; simp only [top, psi.sizeOf_spec]; omega
  | _ => simp [isChain] at h
theorem size_wd (x : T) : wd x = zero ∨ sizeOf (wd x) < sizeOf x := by
  induction x with
  | Ib r _ => right; simp [wd]
  | dag t ih =>
    simp only [wd]; split
    · right; simp
    · rcases ih with h | h
      · exact Or.inl h
      · right; simp only [dag.sizeOf_spec]; omega
  | psi p n a ih _ _ =>
    simp only [wd]
    rcases ih with h | h
    · exact Or.inl h
    · right; simp only [psi.sizeOf_spec]; omega
  | _ => exact Or.inl rfl
theorem size_un {r S : T} (hS : sizeOf S ≤ sizeOf r) (x : T) : sizeOf (un r S x) ≤ sizeOf x := by
  induction x with
  | add x y i1 i2 => simp only [un, add.sizeOf_spec]; omega
  | phi x y i1 i2 => simp only [un, phi.sizeOf_spec]; omega
  | Ib t _ => simp only [un]; split <;> simp
  | dag t i => simp only [un]; split <;> simp only [dag.sizeOf_spec] <;> omega
  | psi p n a i1 i2 i3 =>
    simp only [un]; split
    · next h => rw [h]; exact hS
    · split <;> simp only [psi.sizeOf_spec] <;> omega
  | _ => exact Nat.le_refl _
/-- Uncollapsing a term of world ρ makes it smaller. -/
theorem size_un_lt {r : T} (hr : r ≠ zero) (x : T) (h : wd x = r) :
    sizeOf (un r (top r) x) < sizeOf x := by
  have hS := size_top r
  induction x with
  | Ib t _ => simp only [wd] at h; subst h; simp only [un, if_true, Ib.sizeOf_spec, I.sizeOf_spec]; have := sizeOf_pos t; omega
  | dag t ih =>
    simp only [un, h, if_true, dag.sizeOf_spec]
    simp only [wd] at h; split at h
    · next c =>
      subst h
      have := size_top_lt c
      cases t with
      | psi p n a => simp only [un, if_true]; omega
      | _ => simp [isChain] at c
    · have := ih h; omega
  | psi p n a ih _ _ =>
    simp only [wd] at h
    have hne : psi p n a ≠ r := by
      intro e; have := size_wd p; rw [h, ← e] at this
      rcases this with h' | h'
      · cases h'
      · simp only [psi.sizeOf_spec] at h'; omega
    have i1 := ih h; have i2 := size_un hS n; have i3 := size_un hS a
    simp only [un, hne, if_false, h, if_true, psi.sizeOf_spec]; omega
  | _ => simp only [wd] at h; exact absurd h.symm hr

def one : T := phi zero zero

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

/-- Strongly critical terms.  World 0 (uncollapsed): Def. 3.35.1–5, 7.  Otherwise by worlds. -/
def ltSC (a b : T) : Bool :=
  if a = b then false
  else if b = I then true
  else if a = I then false
  else if h1 : wd a ≠ zero then
    if h2 : wd b ≠ zero then
      if h : wd b = wd a then lt (un (wd a) (top (wd a)) a) (un (wd a) (top (wd a)) b)    -- 8, ρ = τ
      else lt (wd a) (wd b)                                                                -- 8, ρ < τ
    else lt (wd a) b                                                                       -- 6(a)
  else if h2 : wd b ≠ zero then decide (a = wd b) || lt a (wd b)                           -- 6(b)
  else match a, b with
  | psi Om x u, psi Om y v => case5 (psi Om x u) (psi Om y v)
  | psi Om _ _, _ => true
  | _, psi Om _ _ => false
  | Om, _ => true
  | _, Om => false
  | a', b' => case2 a' b' || case3 a' b' || case4 a' b' || case5 a' b' || case7 a' b'
termination_by 10 * (sizeOf a + sizeOf b) + 2
decreasing_by
  · have := size_un_lt h1 a rfl; have := size_un_lt h1 b h; simp_wf; omega
  · have := (size_wd a).resolve_left h1; have := (size_wd b).resolve_left h2; simp_wf; omega
  · have := (size_wd a).resolve_left h1; simp_wf; omega
  · have := (size_wd b).resolve_left h2; simp_wf; omega
  all_goals (simp_wf <;> omega)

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
  | Ib r => lt (Ib r) δ || Klt δ r a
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
  | Ib r => !(lt (Ib r) δ) && Kge δ r b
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
  | Ib r => belowI a r || KI a r
/-- For chains and †-terms: is the value below ψ_𝕀(a)? -/
def belowI (a : T) : T → Bool
  | zero => true
  | psi p _ c => match p with
    | Om => true
    | I => lt c a && KI a c
    | p => belowI a p
  | dag t => belowI a t
  | Ib r => belowI a r
  | _ => false
end

/-- The code of m(x). -/
def nu : T → T
  | psi _ x _ => x
  | _ => zero

/-- α ↦ α[ρ/S] for α ∈ M_ρ (Def. 3.33). -/
def cx (r S : T) : T → T
  | add x y => add (cx r S x) (cx r S y)
  | phi x y => phi (cx r S x) (cx r S y)
  | I => Ib r
  | dag t => if dag t = S then r else if lt (dag t) S then dag t else dag (cx r S t)
  | psi p n a => if lt (psi p n a) S then psi p n a else psi (cx r S p) (cx r S n) (cx r S a)
  | t => t
/-- One level of collapse only: no collapsed strongly critical component above S. -/
def cok (S : T) : T → Bool
  | add x y => cok S x && cok S y
  | phi x y => cok S x && cok S y
  | dag t => decide (dag t = S) || lt (dag t) S || (decide (wd (dag t) = zero) && cok S t)
  | psi p n a => lt (psi p n a) S || (decide (wd p = zero) && cok S p && cok S n && cok S a)
  | Ib r => lt (Ib r) S
  | _ => true

def isOT (x : T) : Bool :=
  if h : wd x ≠ zero then                                                              -- 3.31.8–9
    let r := wd x
    let S := top r
    let b := un r S x
    decide (wd r = zero) && isChain r && isOT r && isOT b
      && decide (wd b = zero) && lt S b && cok S b && Klt r b (p0 r) && decide (cx r S b = x)
      && (match x with                                              -- components (OT is closed, 3.33)
          | dag t => isOT t
          | psi p n a => isOT p && isOT n && isOT a
          | _ => true)
  else match x with
  | zero | Om | I => true
  | Ib _ => false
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
termination_by sizeOf x
decreasing_by
  · exact (size_wd x).resolve_left h
  · exact size_un_lt h x rfl
  all_goals (simp_wf <;> omega)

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
  | Ib t iht => unfold lt; unfold ltAP; simp [ltSC_self]

#print axioms lt_irrefl
end Z2Consistency.F3
