/-
  LxCycle.lean
  ============
  Finding 5: the relation  f <^0_lx g  of Def. 3.25 (arXiv:2311.12459v4, p. 15) is
  not transitive on irreducible functions.  There are irreducible F, G, H, all
  obtained by one step of Def. 3.31.6 from the same function, with
        G <_lx H <_lx F <_lx G.
  Hence Lemma 6.3 (f <_lx g ⇒ o(f) < o(g)) is false for EVERY assignment o into a
  preorder, and Lemma 3.37 fails for the order as written, since Def. 3.35.5(e)
  compares ψ^f_π(a), ψ^g_π(a) by <_lx.

  Setting.  Exponents are ordinals below ε_{Λ+1} in base-Λ Cantor normal form with
  finite digits, supports are finite sets of natural numbers.  There θ̃_1(ξ) = Λ^ξ,
  θ̃_d is its d-th iterate, a segment (Def. 3.2.1) is a non-empty prefix, and tl is
  the last monomial.  Self-contained: no imports, everything checked by `decide`.
-/
namespace Z2Consistency.LxCycle

/-- `o` = 0;  `c x n r` = Λ^x · n + r. -/
inductive E where
  | o : E
  | c : E → Nat → E → E
  deriving DecidableEq, Repr

namespace E
def cmp : E → E → Ordering
  | o, o => .eq
  | o, c .. => .lt
  | c .., o => .gt
  | c x n r, c y m s => ((cmp x y).then (compare n m)).then (cmp r s)

def lt (a b : E) : Bool := cmp a b == .lt
def le (a b : E) : Bool := cmp a b != .gt

/-- θ̃_1(ξ) = Λ^ξ. -/
def pw (x : E) : E := c x 1 o
/-- θ̃_d(ξ) for finite d (Def. 3.1). -/
def th : Nat → E → E
  | 0, x => x
  | d+1, x => pw (th d x)
/-- n < ω. -/
def nat (n : Nat) : E := if n = 0 then o else c o n o

/-- Ordinal sum. -/
def plus : E → E → E
  | o, b => b
  | a, o => a
  | c x n r, c y m s =>
    match cmp x y with
    | .lt => c y m s
    | .eq => c x (n + m) s
    | .gt => c x n (plus r (c y m s))

/-- Segments, shortest first (Def. 3.2.1, without the empty one). -/
def segs : E → List E
  | o => []
  | c x n r => c x n o :: (segs r).map (c x n)

/-- tl(ξ): last monomial θ̃(ξ_0), without its digit (Def. 3.2). -/
def tl : E → E
  | o => o
  | c x _ o => pw x
  | c _ _ r => tl r

/-- θ̃_{-1} of a monomial Λ^x is x; θ̃_{-(d+1)} continues with the head (Def. 3.2.2). -/
def hd : E → E
  | o => o
  | c x _ _ => pw x
def thNeg : Nat → E → E
  | 0, x => x
  | 1, c x _ _ => x
  | d+2, c x _ _ => thNeg (d+1) (hd x)
  | _, o => o
/-- Λ^e·1 ↦ Λ^e·n. -/
def rep (n : Nat) : E → E
  | c x _ _ => c x n o
  | o => o
def digitSum : E → Nat
  | o => 0
  | c _ n r => n + digitSum r
/-- a < b + t·ω for a monomial t: a < b + t·n for some n; n = digitSum a + 1 suffices. -/
def ltPlusOmega (a b t : E) : Bool := lt a (plus b (rep (digitSum a + 1) t))
/-- Value condition of Def. 3.4.1 for these exponents: all digits 1 except the last. -/
def digitsOK : E → Bool
  | o => true
  | c _ _ o => true
  | c _ n r => n == 1 && digitsOK r
end E
open E

/-- Finite functions: graph on the support, increasing. -/
abbrev Fn := List (Nat × E)

def ap (f : Fn) (i : Nat) : E := ((f.find? (·.1 == i)).map (·.2)).getD o

/-- Irreducibility (Def. 3.24): `n` bounds the size of the support. -/
def irredN : Nat → Fn → Bool
  | 0, _ => true
  | n+1, f =>
    match f.reverse with
    | (cd, y) :: (k, x) :: r =>
        lt (th (cd - k) y) (tl x) && irredN n (r.reverse ++ [(k, plus x (th (cd - k) y))])
    | _ => true
def irred (f : Fn) : Bool := irredN f.length f

/-- f <^b_lx g (Def. 3.25); `n` bounds the recursion depth.  Clauses 1 and 2 verbatim. -/
def lxN : Nat → Nat → Fn → Fn → Bool
  | 0, _, _, _ => false
  | n+1, b, f, g =>
    let pts := ((f ++ g).map (·.1)).filter fun e => b ≤ e && ap f e != ap g e
    match pts.min? with
    | none => false
    | some k =>
      if lt (ap f k) (ap g k) then
        match (segs (ap g k)).find? (lt (ap f k)) with
        | none => false
        | some μ => f.all fun (e, y) => !(decide (k < e) && le (tl μ) (th (e - k) y)) || lxN n e f g
      else
        match (segs (ap f k)).find? (lt (ap g k)) with
        | none => false
        | some ν => g.any fun (e, y) => decide (k < e) && lxN n e f g && le (tl ν) (th (e - k) y)
def lx (f g : Fn) : Bool := lxN (f.length + g.length + 1) 0 f g

/-- f <^k_Λ ξ (Def. 3.4.2). -/
def below : Nat → Nat → Fn → E → Bool
  | 0, _, _, _ => false
  | n+1, k, f, ξ =>
    match f.filter (fun p => k < p.1) with
    | [] => (f.all fun p => p.1 < k) || lt (ap f k) ξ
    | (e, _) :: _ => (segs ξ).any fun μ => lt (ap f k) μ && below n e f (thNeg (e - k) (tl μ))

/-- One step g ↦ f of Def. 3.31.6 at d < k: the conditions on finite functions.
    (The remaining conditions of 3.31.6 are K-set conditions on ψ^f_π(a); all values here
    are built from 0, 1 and Λ, and `OT1.isOT` accepts the resulting terms, see
    `LxSweep.lean`.) -/
def step (g f : Fn) (d k : Nat) : Bool :=
  decide (d < k) && (g.any (·.1 == k)) && irred f && f.all (fun p => digitsOK p.2)
  && g.all (fun p => !(d < p.1 && p.1 < k)) && f.all (fun p => !(d < p.1 && p.1 < k))
  && f.all (fun p => !(p.1 < d) || le p.2 (ap g p.1))
  && ltPlusOmega (ap f d) (ap g d) (th (k - d) (ap g k))
  && below (f.length + 1) k f (ap g k)

def L (x : E) : E := pw x
def big : E := L (c (nat 2) 2 o)                       -- Λ^(Λ²·2)

/-- Start (Def. 3.31.5: one support point, value < Λ²): {2 ↦ 4}. -/
def f0 : Fn := [(2, nat 4)]
/-- {1 ↦ Λ³}. -/
def f1 : Fn := [(1, L (nat 3))]
/-- F = {0 ↦ Λ^(Λ²·2), 1 ↦ Λ², 2 ↦ 1}. -/
def F : Fn := [(0, big), (1, L (nat 2)), (2, nat 1)]
/-- H = {0 ↦ Λ^(Λ²·2), 1 ↦ Λ² + 1}. -/
def H : Fn := [(0, big), (1, plus (L (nat 2)) (nat 1))]
/-- G = {0 ↦ Λ^(Λ²·2) + Λ^(Λ²+1)}. -/
def G : Fn := [(0, plus big (L (plus (L (nat 2)) (nat 1))))]

theorem irreducible_FGH : irred F = true ∧ irred G = true ∧ irred H = true := by decide

/-- All three arise from {1 ↦ Λ³}, which arises from {2 ↦ 4}, by Def. 3.31.6. -/
theorem reachable : step f0 f1 1 2 = true ∧
    step f1 F 0 1 = true ∧ step f1 G 0 1 = true ∧ step f1 H 0 1 = true := by decide

/-- **The cycle** G <_lx H <_lx F <_lx G. -/
theorem lx_cycle : lx G H = true ∧ lx H F = true ∧ lx F G = true := by decide

/-- <_lx is not transitive on irreducible functions. -/
theorem lx_not_transitive :
    ¬ ∀ f g h, irred f → irred g → irred h → lx f g → lx g h → lx f h := by
  intro t
  exact absurd (t G H F (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)

/-- **Lemma 6.3 is false**, whatever o is: no map into a type with an irreflexive
    transitive relation is strictly <_lx-monotone on irreducible functions. -/
theorem lemma63_false {α : Type _} (r : α → α → Prop) (irr : ∀ x, ¬ r x x)
    (tr : ∀ x y z, r x y → r y z → r x z) (oΛ : Fn → α) :
    ¬ ∀ f g, irred f → irred g → lx f g → r (oΛ f) (oΛ g) := by
  intro h
  have h1 := h G H (by decide) (by decide) (by decide)
  have h2 := h H F (by decide) (by decide) (by decide)
  have h3 := h F G (by decide) (by decide) (by decide)
  exact irr _ (tr _ _ _ (tr _ _ _ h1 h2) h3)

#print axioms lx_cycle
#print axioms reachable
#print axioms lemma63_false
end Z2Consistency.LxCycle
