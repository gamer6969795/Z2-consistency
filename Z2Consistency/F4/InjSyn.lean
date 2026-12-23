/-
  F4/InjSyn.lean
  ==============
  The code f ↦ o(f) is injective on valid finite functions: the syntactic part.
  Two facts that need the linear order on coded terms are taken as hypotheses here
  (`HS`, `Hsub`) and proved in F4/Inj.lean.
-/
import Z2Consistency.F4.Fun
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.ByContra

namespace Z2Consistency.F4
set_option linter.all false
open T

/-! ### Component lists -/

def cs : T → List T
  | zero => []
  | add a b => a :: cs b
  | x => [x]
/-- Right-nested sums of additive principal terms without zero tails. -/
def Ok : T → Prop
  | zero => True
  | add a b => isAP a = true ∧ Ok b ∧ b ≠ zero
  | _ => True

theorem cs_ap {x : T} (h : isAP x = true) : cs x = [x] := by cases x <;> simp_all [isAP, cs]
theorem Ok_ap {x : T} (h : isAP x = true) : Ok x := by cases x <;> simp_all [isAP, Ok]
theorem cs_nil {x : T} : cs x = [] ↔ x = zero := by cases x <;> simp [cs]
theorem cs_app (a b : T) : cs (app a b) = cs a ++ cs b := by
  induction a with
  | zero => simp [app, cs]
  | add u v _ ih => simp [app, cs, ih]
  | _ => cases b <;> simp [app, cs]
theorem app_zero (a : T) (h : Ok a) : app a zero = a := by
  induction a with
  | add u v _ ih => simp [app, ih h.2.1]
  | _ => simp [app]
theorem app_ne {a b : T} (h : b ≠ zero) : app a b ≠ zero := by
  rw [Ne, ← cs_nil, cs_app]; simp [cs_nil, h]
theorem Ok_app {a b : T} (ha : Ok a) (hb : Ok b) : Ok (app a b) := by
  by_cases h : b = zero
  · subst h; rw [app_zero a ha]; exact ha
  induction a with
  | zero => exact hb
  | add u v _ ih => exact ⟨ha.1, ih ha.2.1, app_ne h⟩
  | _ => cases b <;> first | exact absurd rfl h | exact ⟨rfl, hb, h⟩
theorem cs_inj : ∀ {a b : T}, Ok a → Ok b → cs a = cs b → a = b := by
  intro a
  induction a with
  | zero => intro b _ _ h; exact (cs_nil.1 h.symm).symm
  | add u v _ ih =>
    intro b ha hb h
    cases b with
    | add u' v' =>
      simp only [cs, List.cons.injEq] at h
      rw [h.1, ih ha.2.1 hb.2.1 h.2]
    | zero => simp [cs] at h
    | _ => simp only [cs, List.cons.injEq] at h; exact absurd (cs_nil.1 h.2) ha.2.2
  | _ =>
    intro b _ hb h
    cases b with
    | zero => simp [cs] at h
    | add u' v' => simp only [cs, List.cons.injEq] at h; exact absurd (cs_nil.1 h.2.symm) hb.2.2
    | _ => simpa [cs] using h
theorem app_snoc_inj {a a' p p' : T} (ha : Ok a) (ha' : Ok a') (hp : isAP p = true) (hp' : isAP p' = true)
    (h : app a p = app a' p') : a = a' ∧ p = p' := by
  have := congrArg cs h
  rw [cs_app, cs_app, cs_ap hp, cs_ap hp'] at this
  obtain ⟨h1, h2⟩ := List.append_inj' this rfl
  exact ⟨cs_inj ha ha' h1, by simpa using h2⟩

/-- Induction on normal-form sums. -/
theorem Ok_ind {P : T → Prop} (h0 : P zero) (h1 : ∀ x, isAP x = true → P x)
    (h2 : ∀ a b, isAP a = true → Ok b → b ≠ zero → P a → P b → P (add a b)) : ∀ x, Ok x → P x := by
  intro x
  induction x with
  | zero => exact fun _ => h0
  | add a b _ ihb => exact fun h => h2 a b h.1 h.2.1 h.2.2 (h1 a h.1) (ihb h.2.1)
  | _ => exact fun _ => h1 _ rfl

theorem isOT_add' {x y : T} (h : isOT (add x y) = true) : isOT x = true ∧ isOT y = true := by
  unfold isOT at h; simp only [wd, ne_eq, not_true_eq_false, dite_false, Bool.and_eq_true] at h; exact ⟨h.1.1.1.1, h.1.1.1.2⟩
theorem isOT_phi' {b g : T} (h : isOT (phi b g) = true) : isOT b = true ∧ isOT g = true := by
  unfold isOT at h; simp only [wd, ne_eq, not_true_eq_false, dite_false, Bool.and_eq_true] at h; exact ⟨h.1.1, h.1.2⟩
theorem isOT_tail {a b : T} (h : isOT (add a b) = true) : b ≠ zero ∧ le (head b) a = true := by
  unfold isOT at h; simp only [wd, ne_eq, not_true_eq_false, dite_false, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact ⟨h.1.2, h.2⟩
theorem Ok_of {x : T} (h : isOT x = true) : Ok x := by
  induction x with
  | add a b _ ih => exact ⟨by unfold isOT at h; simp only [wd, ne_eq, not_true_eq_false, dite_false, Bool.and_eq_true] at h; exact h.1.1.2, ih (isOT_add' h).2, (isOT_tail h).1⟩
  | _ => trivial

/-! ### add1, addI -/

theorem isAP_one : isAP one = true := rfl
theorem add1_inj {x y : T} (h : add1 x = add1 y) : x = y := by
  unfold add1 at h
  split_ifs at h <;> (try subst h) <;> simp_all [head, one]
theorem addI_inj {x y : T} (h : addI x = addI y) : x = y := by
  unfold addI at h
  split_ifs at h <;> (try subst h) <;> simp_all [head, hasI]
theorem addI_eq {x t : T} (h : addI x = add I t) : x = t := by
  unfold addI at h
  split_ifs at h <;> simp_all [head]
theorem add1_one {x : T} (h : add1 x = one) : x = zero := by
  unfold add1 at h; split_ifs at h <;> simp_all [head, one]
theorem add1_phi {x b g : T} (h : add1 x = phi zero (add I g)) : x = phi zero (add I g) := by
  unfold add1 at h; split_ifs at h <;> simp_all [head, one]
theorem hasI_addI (x : T) : hasI (addI x) = true := by
  unfold addI; split_ifs with h1 h2
  · rfl
  · simp only [Bool.and_eq_true] at h2
    cases x <;> simp_all [head, hasI]
  · simp [hasI]
theorem addI_ne (x : T) : addI x ≠ zero := by intro h; have := hasI_addI x; rw [h] at this; simp [hasI] at this
theorem add1_ne (x : T) : add1 x ≠ zero := by unfold add1; split_ifs <;> simp_all [one]
theorem Ok_add1 {x : T} (h : Ok x) : Ok (add1 x) := by
  unfold add1; split_ifs with h1 h2
  · trivial
  · exact ⟨rfl, h, h1⟩
  · exact h
theorem Ok_addI {x : T} (h : Ok x) : Ok (addI x) := by
  unfold addI; split_ifs with h1 h2
  · trivial
  · exact h
  · exact ⟨rfl, h, h1⟩

/-! ### The marker D: is the last component a θ̃-value? -/

def D : T → Bool
  | I => true
  | add _ b => D b
  | phi b g => if b = zero then D g else hasI b || hasI g
  | _ => false
theorem D_hasI {x : T} (h : D x = true) : hasI x = true := by
  induction x with
  | phi b g _ ih => simp only [D] at h; split_ifs at h <;> simp_all [hasI]
  | add a b _ ih => simp only [D] at h; simp [hasI, ih h]
  | I => rfl
  | _ => simp [D] at h
theorem D_app {a b : T} (h : b ≠ zero) : D (app a b) = D b := by
  induction a with
  | zero => rfl
  | add u v _ ih => simpa [app, D] using ih
  | _ => cases b <;> first | exact absurd rfl h | rfl
theorem D_app' (a b : T) (ha : D a = false) (hb : D b = false) (oa : Ok a) : D (app a b) = false := by
  by_cases h : b = zero
  · subst h; rwa [app_zero a oa]
  · rwa [D_app h]
theorem D_addI {x : T} (h : x ≠ zero) : D (addI x) = D x := by
  unfold addI; split_ifs <;> simp_all [D]
theorem D_add1 {x : T} (h : D x = false) : D (add1 x) = false := by
  unfold add1; split_ifs <;> simp_all [D, one]
theorem D_add1' {x : T} (h : x ≠ zero) : D (add1 x) = D x := by
  unfold add1; split_ifs <;> simp_all [D, one]

/-! ### Ex and Wa -/

/-- The exponent that `Ex` recurses on. -/
def strip : T → T
  | add I t => t
  | g => g
theorem Ex_phi {b g : T} (h : hasI (phi b g) = true) :
    Ex (phi b g) = phi zero (addI (add1 (Ex (strip g)))) := by
  rw [Ex.eq_def]; simp only [hasI] at h; simp only [h, if_true]
  unfold strip; split <;> split <;> simp_all
theorem Ex_no {x : T} (hx : isAP x = true) (h : hasI x = false) : Ex x = x := by
  cases x with
  | phi b g => rw [Ex.eq_def]; simp only [hasI] at h; simp only [h]; simp
  | I => cases h
  | _ => simp_all [Ex, isAP]
theorem sz_strip (g : T) : sizeOf (strip g) ≤ sizeOf g := by
  unfold strip; split <;> simp <;> omega
theorem lowV_strip {g : T} (h : lowV g = true) : lowV (strip g) = true := by
  unfold strip; split <;> simp_all [lowV]
theorem lowV_phi {b g : T} (h : lowV (phi b g) = true) (h' : hasI (phi b g) = true) : b = zero := by
  simp only [lowV, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.1.1 with h | h
  · exact h
  · simp [h'] at h
theorem isOT_strip {g : T} (h : isOT g = true) : isOT (strip g) = true := by
  unfold strip; split
  · exact (isOT_add' h).2
  · exact h
theorem isAP_Ex {x : T} (h : isAP x = true) : isAP (Ex x) = true := by
  cases x with
  | phi b g =>
    by_cases h' : hasI (phi b g) = true
    · rw [Ex_phi h']; rfl
    · rw [Ex_no rfl (by simpa using h')]; rfl
  | _ => simp_all [Ex, isAP]
theorem isAP_Wa {x : T} (h : isAP x = true) : isAP (Wa x) = true := by
  cases x with
  | phi b g => simp only [Wa]; split_ifs <;> rfl
  | _ => simp_all [Wa, isAP]
theorem Ok_Ex {x : T} (h : Ok x) : Ok (Ex x) := by
  refine Ok_ind (P := fun x => Ok (Ex x)) trivial (fun x h => Ok_ap (isAP_Ex h)) ?_ x h
  intro a b _ _ _ i1 i2; exact Ok_app i1 i2
theorem Ok_Wa {x : T} (h : Ok x) : Ok (Wa x) := by
  refine Ok_ind (P := fun x => Ok (Wa x)) trivial (fun x h => Ok_ap (isAP_Wa h)) ?_ x h
  intro a b _ _ _ i1 i2; exact Ok_app i1 i2
theorem cs_Ex {x : T} (h : Ok x) : cs (Ex x) = (cs x).map Ex := by
  refine Ok_ind (P := fun x => cs (Ex x) = (cs x).map Ex) rfl (fun x h => ?_) ?_ x h
  · rw [cs_ap h, cs_ap (isAP_Ex h)]; rfl
  · intro a b ha _ _ i1 i2
    show cs (app (Ex a) (Ex b)) = _
    rw [cs_app, i1, i2, cs_ap ha]; rfl
theorem cs_Wa {x : T} (h : Ok x) : cs (Wa x) = (cs x).map Wa := by
  refine Ok_ind (P := fun x => cs (Wa x) = (cs x).map Wa) rfl (fun x h => ?_) ?_ x h
  · rw [cs_ap h, cs_ap (isAP_Wa h)]; rfl
  · intro a b ha _ _ i1 i2
    show cs (app (Wa a) (Wa b)) = _
    rw [cs_app, i1, i2, cs_ap ha]; rfl
theorem Ex_zero {x : T} (h : Ok x) (e : Ex x = zero) : x = zero := by
  have := cs_Ex h; rw [e] at this; exact cs_nil.1 (List.map_eq_nil_iff.1 this.symm)
theorem Wa_zero {x : T} (h : Ok x) (e : Wa x = zero) : x = zero := by
  have := cs_Wa h; rw [e] at this; exact cs_nil.1 (List.map_eq_nil_iff.1 this.symm)

theorem D_no {x : T} (h : hasI x = false) : D x = false := by
  cases h' : D x
  · rfl
  · rw [D_hasI h'] at h; cases h
theorem hasI_valid_ne {x : T} (h : hasI x = true) : x ≠ zero := by rintro rfl; cases h

theorem D_Ex : ∀ x : T, isOT x = true → D (Ex x) = false
  | zero, _ => rfl
  | Om, _ => rfl
  | psi _ _ _, _ => rfl
  | dag _ _, _ => rfl
  | dc _ _ _, _ => rfl
  | Ib _, _ => rfl
  | I, _ => by simp [Ex, D, one]
  | add a b, h => by
    have ha : isAP a = true := by unfold isOT at h; simp only [wd, ne_eq, not_true_eq_false, dite_false, Bool.and_eq_true] at h; exact h.1.1.2
    exact D_app' _ _ (D_Ex a (isOT_add' h).1) (D_Ex b (isOT_add' h).2) (Ok_ap (isAP_Ex ha))
  | phi b g, h => by
    cases h' : hasI (phi b g)
    · rw [Ex_no rfl h']; exact D_no h'
    · rw [Ex_phi h']; simp only [D, if_true]
      have := sz_strip g
      rw [D_addI (add1_ne _)]; exact D_add1 (D_Ex (strip g) (isOT_strip (isOT_phi' h).2))
termination_by x => sizeOf x
decreasing_by all_goals (simp_wf; try omega)

/-! ### Normal-form facts -/

/-- u = ω^g with g neither strongly critical nor φ_b (b ≠ 0). -/
def Good1 (u : T) : Prop := isAP u = true ∧ ∀ g, u = phi zero g →
  isSC g = false ∧ ∀ b g', g = phi b g' → b = zero
theorem lt_zero' {x : T} (h : x ≠ zero) : lt zero x = true := by
  rw [lt.eq_def]; cases x <;> simp_all
theorem lt_x_zero (x : T) : lt x zero = false := by rw [lt.eq_def]; cases x <;> simp
theorem good1_of {u : T} (h : isOT u = true) (hu : isAP u = true) : Good1 u := by
  refine ⟨hu, ?_⟩
  rintro g rfl
  have hn : phiNF zero g = true := by unfold isOT at h; simp only [wd, ne_eq, not_true_eq_false, dite_false, Bool.and_eq_true] at h; exact h.2
  unfold phiNF at hn
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hn
  refine ⟨?_, ?_⟩
  · cases hs : isSC g
    · rfl
    · have g0 : g ≠ zero := by rintro rfl; cases hs
      have := hn.1.2; rw [hs, lt_zero' g0] at this; cases this
  · rintro b g' rfl
    by_contra hb
    have := hn.2; simp only [lt_zero' hb] at this; cases this

theorem mem_cs {x : T} (h : isOT x = true) (hl : lowV x = true) : ∀ u ∈ cs x,
    isOT u = true ∧ isAP u = true ∧ lowV u = true ∧ sizeOf u ≤ sizeOf x := by
  induction x with
  | zero => simp [cs]
  | add a b _ ih =>
    intro u hu
    have ha := (Ok_of h).1
    simp only [lowV, Bool.and_eq_true] at hl
    simp only [cs, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact ⟨(isOT_add' h).1, ha, hl.1, by simp; omega⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ih (isOT_add' h).2 hl.2 u hu
      exact ⟨h1, h2, h3, by simp; omega⟩
  | _ => intro u hu; simp only [cs, List.mem_singleton] at hu; subst hu; exact ⟨h, rfl, hl, Nat.le_refl _⟩

theorem map_inj_on {f : T → T} : ∀ {l l' : List T}, (∀ a ∈ l, ∀ b ∈ l', f a = f b → a = b) →
    l.map f = l'.map f → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l, b :: l', H, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [H a (by simp) b (by simp) h.1, map_inj_on (fun x hx y hy => H x (by simp [hx]) y (by simp [hy])) h.2]

/-- In a valid sum 𝕀 + t with t ≥ 𝕀, t starts with 𝕀.  (Proved in F4/Inj.lean.) -/
def HS : Prop := ∀ t, isOT (add I t) = true → hasI t = true → t = I ∨ ∃ s, t = add I s

theorem strip_inj (hS : HS) {g g' : T} (h : isOT (phi zero g) = true) (h' : isOT (phi zero g') = true)
    (i : hasI g = true) (i' : hasI g' = true) (e : strip g = strip g') : g = g' := by
  have key : ∀ {g g' : T}, isOT (phi zero g) = true → isOT (phi zero g') = true → hasI g' = true →
      (∃ t, g = add I t) → (∀ t, g' ≠ add I t) → strip g = strip g' → False := by
    rintro _ g' h h' i' ⟨t, rfl⟩ n e
    have e' : strip g' = g' := by unfold strip; split; exact absurd rfl (n _); rfl
    rw [e'] at e
    simp only [strip] at e; subst e
    rcases hS t (isOT_phi' h).2 i' with rfl | ⟨s, rfl⟩
    · have := (good1_of h' rfl).2 _ rfl; exact absurd this.1 (by simp [isSC])
    · exact n s rfl
  by_cases c : ∃ t, g = add I t <;> by_cases c' : ∃ t, g' = add I t
  · obtain ⟨t, rfl⟩ := c; obtain ⟨t', rfl⟩ := c'; simp only [strip] at e; rw [e]
  · exact (key h h' i' c (fun t ht => c' ⟨t, ht⟩) e).elim
  · exact (key h' h i c' (fun t ht => c ⟨t, ht⟩) e.symm).elim
  · have e1 : ∀ {g : T}, (¬ ∃ t, g = add I t) → strip g = g := by
      intro g n; unfold strip; split; exact absurd ⟨_, rfl⟩ n; rfl
    rwa [e1 c, e1 c'] at e

theorem strip_zero {g : T} (h : isOT g = true) (i : hasI g = true) : strip g ≠ zero := by
  unfold strip; split
  · exact (Ok_of h).2.2
  · rintro rfl; cases i

theorem Ex_inj (hS : HS) : ∀ n, ∀ x y : T, sizeOf x ≤ n → isOT x = true → isOT y = true → lowV x = true →
    lowV y = true → Ex x = Ex y → x = y := by
  intro n
  induction n with
  | zero => intro x _ h; have := sizeOf_pos x; omega
  | succ n ih =>
  -- principal terms
  have ap : ∀ x y : T, sizeOf x ≤ n + 1 → isOT x = true → isOT y = true → lowV x = true → lowV y = true →
      isAP x = true → isAP y = true → Ex x = Ex y → x = y := by
    have hI : ∀ {g : T}, isOT (phi zero g) = true → hasI (phi zero g) = true → Ex (phi zero g) ≠ Ex I := by
      intro g h i e
      have i' : hasI g = true := by simpa [hasI] using i
      rw [Ex_phi i] at e
      simp only [Ex, phi.injEq, true_and] at e
      exact strip_zero (isOT_phi' h).2 i' (Ex_zero (Ok_of (isOT_strip (isOT_phi' h).2)) (add1_one (addI_eq e)))
    have hE : ∀ {x : T}, isAP x = true → hasI x = true → x = I ∨ ∃ b g, x = phi b g := by
      intro x h i; cases x <;> simp_all [isAP, hasI]
    have hh : ∀ {x : T}, isAP x = true → hasI x = true → hasI (Ex x) = true := by
      intro x h i
      rcases hE h i with rfl | ⟨b, g, rfl⟩
      · rfl
      · rw [Ex_phi i]; simp [hasI, hasI_addI]
    intro x y hn hx hy lx ly ax ay e
    cases ix : hasI x <;> cases iy : hasI y
    · rwa [Ex_no ax ix, Ex_no ay iy] at e
    · have := hh ay iy; rw [← e, Ex_no ax ix, ix] at this; cases this
    · have := hh ax ix; rw [e, Ex_no ay iy, iy] at this; cases this
    · rcases hE ax ix with rfl | ⟨b, g, rfl⟩ <;> rcases hE ay iy with rfl | ⟨b', g', rfl⟩
      · rfl
      · have := lowV_phi ly iy; subst this; exact absurd e.symm (hI hy iy)
      · have := lowV_phi lx ix; subst this; exact absurd e (hI hx ix)
      · have := lowV_phi lx ix; subst this
        have := lowV_phi ly iy; subst this
        rw [Ex_phi ix, Ex_phi iy] at e
        simp only [phi.injEq, true_and] at e
        have e1 := add1_inj (addI_inj e)
        have z := sz_strip g
        simp only [lowV, Bool.and_eq_true] at lx ly
        have e2 := ih (strip g) (strip g') (by simp only [T.phi.sizeOf_spec, T.zero.sizeOf_spec] at hn; omega)
          (isOT_strip (isOT_phi' hx).2) (isOT_strip (isOT_phi' hy).2) (lowV_strip lx.2) (lowV_strip ly.2) e1
        rw [strip_inj hS hx hy (by simpa [hasI] using ix) (by simpa [hasI] using iy) e2]
  intro x y hn hx hy lx ly e
  apply cs_inj (Ok_of hx) (Ok_of hy)
  have := congrArg cs e
  rw [cs_Ex (Ok_of hx), cs_Ex (Ok_of hy)] at this
  refine map_inj_on (fun a ha b hb e => ?_) this
  obtain ⟨a1, a2, a3, a4⟩ := mem_cs hx lx a ha
  obtain ⟨b1, b2, b3, -⟩ := mem_cs hy ly b hb
  exact ap a b (by omega) a1 b1 a3 b3 a2 b2 e

theorem Wa_inj (hS : HS) {x y : T} (hx : isOT x = true) (hy : isOT y = true) (lx : lowV x = true)
    (ly : lowV y = true) (e : Wa x = Wa y) : x = y := by
  apply cs_inj (Ok_of hx) (Ok_of hy)
  have := congrArg cs e
  rw [cs_Wa (Ok_of hx), cs_Wa (Ok_of hy)] at this
  refine map_inj_on (fun a ha b hb e => ?_) this
  obtain ⟨a1, a2, a3, -⟩ := mem_cs hx lx a ha
  obtain ⟨b1, b2, b3, -⟩ := mem_cs hy ly b hb
  have w0 : ∀ g, Wa (phi zero g) = phi zero (add1 (Ex g)) := fun g => by simp [Wa]
  have w1 : ∀ b g, b ≠ zero → Wa (phi b g) = phi b g := fun b g h => by simp [Wa, h]
  have hI : ∀ g, isOT (phi zero g) = true → lowV (phi zero g) = true → Wa (phi zero g) ≠ Wa I := by
    intro g h l e
    rw [w0] at e; simp only [Wa, phi.injEq, true_and] at e
    simp only [lowV, Bool.and_eq_true] at l
    have := Ex_inj hS _ g I (Nat.le_refl _) (isOT_phi' h).2 (by unfold isOT; simp [wd]) l.2 rfl (add1_phi (b := one) e)
    subst this
    exact absurd ((good1_of h rfl).2 _ rfl).1 (by simp [isSC])
  by_cases p : ∃ g, a = phi zero g <;> by_cases q : ∃ g, b = phi zero g
  · obtain ⟨g, rfl⟩ := p; obtain ⟨g', rfl⟩ := q
    rw [w0, w0] at e; simp only [phi.injEq, true_and] at e
    simp only [lowV, Bool.and_eq_true] at a3 b3
    rw [Ex_inj hS _ g g' (Nat.le_refl _) (isOT_phi' a1).2 (isOT_phi' b1).2 a3.2 b3.2 (add1_inj e)]
  · obtain ⟨g, rfl⟩ := p
    cases b with
    | I => exact absurd e (hI g a1 a3)
    | phi c d =>
      have : c ≠ zero := by rintro rfl; exact q ⟨_, rfl⟩
      rw [w0, w1 c d this] at e; simp only [phi.injEq] at e; exact absurd e.1.symm this
    | zero | add _ _ => cases b2
    | _ => rw [w0] at e; simp [Wa] at e
  · obtain ⟨g, rfl⟩ := q
    cases a with
    | I => exact absurd e.symm (hI g b1 b3)
    | phi c d =>
      have : c ≠ zero := by rintro rfl; exact p ⟨_, rfl⟩
      rw [w0, w1 c d this] at e; simp only [phi.injEq] at e; exact absurd e.1 this
    | zero | add _ _ => cases a2
    | _ => rw [w0] at e; simp [Wa] at e
  · have r : ∀ {x : T}, isAP x = true → (¬ ∃ g, x = phi zero g) → x ≠ I → Wa x = x := by
      intro x h n nI
      cases x with
      | phi c d => exact w1 c d (by rintro rfl; exact n ⟨_, rfl⟩)
      | I => exact absurd rfl nI
      | zero | add _ _ => cases h
      | _ => rfl
    have r2 : ∀ {x : T}, (¬ ∃ g, x = phi zero g) → x ≠ Wa I := by
      intro x n e; exact n ⟨_, e⟩
    by_cases aI : a = I <;> by_cases bI : b = I
    · rw [aI, bI]
    · subst aI; rw [r b2 q bI] at e; exact absurd e.symm (r2 q)
    · subst bI; rw [r a2 p aI] at e; exact absurd e (r2 p)
    · rwa [r a2 p aI, r b2 q bI] at e

theorem D_Wa {x : T} (hx : isOT x = true) (lx : lowV x = true) : D (Wa x) = false := by
  have ap : ∀ u, isOT u = true → isAP u = true → lowV u = true → D (Wa u) = false := by
    intro u hu au lu
    cases u with
    | phi b g =>
      simp only [Wa]; split_ifs with hb
      · simp only [D, if_true]; exact D_add1 (D_Ex g (isOT_phi' hu).2)
      · apply D_no
        cases h : hasI (phi b g)
        · rfl
        · exact absurd (lowV_phi lu h) hb
    | I => simp [Wa, D, one]
    | zero | add _ _ => cases au
    | _ => rfl
  induction x with
  | zero => rfl
  | add a b _ ih =>
    simp only [lowV, Bool.and_eq_true] at lx
    exact D_app' _ _ (ap a (isOT_add' hx).1 (Ok_of hx).1 lx.1) (ih (isOT_add' hx).2 lx.2)
      (Ok_ap (isAP_Wa (Ok_of hx).1))
  | _ => exact ap _ hx rfl lx

/-! ### mulI and theta -/

theorem isAP_mulI {x : T} (h : isAP x = true) : isAP (mulI x) = true := by
  cases x with
  | phi b g => simp only [mulI]; split_ifs <;> rfl
  | _ => simp_all [mulI, isAP]
theorem cs_mulI {x : T} (h : Ok x) : cs (mulI x) = (cs x).map mulI := by
  refine Ok_ind (P := fun x => cs (mulI x) = (cs x).map mulI) rfl (fun x h => ?_) ?_ x h
  · rw [cs_ap h, cs_ap (isAP_mulI h)]; rfl
  · intro a b ha _ _ i1 i2
    show cs (app (mulI a) (mulI b)) = _
    rw [cs_app, i1, i2, cs_ap ha]; rfl
theorem mulI1_inj {u v : T} (hu : Good1 u) (hv : Good1 v) (e : mulI u = mulI v) : u = v := by
  have m0 : mulI (phi zero zero) = I := by simp [mulI]
  have m1 : ∀ x, x ≠ zero → mulI (phi zero x) = phi zero (addI x) := fun x h => by simp [mulI, h]
  have m2 : ∀ b x, b ≠ zero → hasI (phi b x) = true → mulI (phi b x) = phi b x := fun b x h h' => by
    simp only [mulI, h, h', if_false, if_true]
  have m3 : ∀ b x, b ≠ zero → hasI (phi b x) = false → mulI (phi b x) = phi zero (add I (phi b x)) :=
    fun b x h h' => by simp only [mulI, h, h', if_false, Bool.false_eq_true]
  -- everything but ω^x: value is φ_b x itself or ω^(𝕀 + u)
  have cl : ∀ {u : T}, isAP u = true → (¬ ∃ g, u = phi zero g) →
      (∃ b x, u = phi b x ∧ b ≠ zero ∧ mulI u = u) ∨ (mulI u = phi zero (add I u) ∧ (isSC u = true ∨ ∃ b x, u = phi b x ∧ b ≠ zero)) := by
    intro u h n
    cases u with
    | phi b x =>
      have hb : b ≠ zero := by rintro rfl; exact n ⟨_, rfl⟩
      cases h' : hasI (phi b x)
      · exact Or.inr ⟨m3 b x hb h', Or.inr ⟨b, x, rfl, hb⟩⟩
      · exact Or.inl ⟨b, x, rfl, hb, m2 b x hb h'⟩
    | zero | add _ _ => cases h
    | _ => exact Or.inr ⟨rfl, Or.inl rfl⟩
  have mix : ∀ {g v : T}, Good1 (phi zero g) → isAP v = true → (¬ ∃ g, v = phi zero g) → mulI (phi zero g) ≠ mulI v := by
    intro g v hg hv n e
    by_cases g0 : g = zero
    · subst g0; rw [m0] at e
      rcases cl hv n with ⟨b, x, rfl, -, h⟩ | ⟨h, -⟩ <;> rw [h] at e <;> cases e
    rw [m1 g g0] at e
    rcases cl hv n with ⟨b, x, rfl, hb, h⟩ | ⟨h, h'⟩ <;> rw [h] at e <;> simp only [phi.injEq, true_and] at e
    · exact hb e.1.symm
    · have := addI_eq e; subst this
      obtain ⟨q1, q2⟩ := hg.2 _ rfl
      rcases h' with h' | ⟨b, x, rfl, hb⟩
      · rw [q1] at h'; cases h'
      · exact hb (q2 _ _ rfl)
  by_cases p : ∃ g, u = phi zero g <;> by_cases q : ∃ g, v = phi zero g
  · obtain ⟨g, rfl⟩ := p; obtain ⟨g', rfl⟩ := q
    by_cases g0 : g = zero <;> by_cases g0' : g' = zero
    · rw [g0, g0']
    · subst g0; rw [m0, m1 _ g0'] at e; cases e
    · subst g0'; rw [m0, m1 _ g0] at e; cases e
    · rw [m1 _ g0, m1 _ g0'] at e; simp only [phi.injEq, true_and] at e; rw [addI_inj e]
  · obtain ⟨g, rfl⟩ := p; exact absurd e (mix hu hv.1 q)
  · obtain ⟨g, rfl⟩ := q; exact absurd e.symm (mix hv hu.1 p)
  · rcases cl hu.1 p with ⟨b, x, rfl, hb, h⟩ | ⟨h, -⟩ <;> rcases cl hv.1 q with ⟨b', x', rfl, hb', h'⟩ | ⟨h', -⟩ <;>
      rw [h, h'] at e
    · exact e
    · simp only [phi.injEq] at e; exact absurd e.1 hb
    · simp only [phi.injEq] at e; exact absurd e.1.symm hb'
    · simpa using e

/-- Normal-form sums with `Good1` components. -/
def OG (x : T) : Prop := Ok x ∧ ∀ u ∈ cs x, Good1 u
theorem OG_app {a b : T} (ha : OG a) (hb : OG b) : OG (app a b) := by
  refine ⟨Ok_app ha.1 hb.1, fun u hu => ?_⟩
  rw [cs_app, List.mem_append] at hu; exact hu.elim (ha.2 u) (hb.2 u)
theorem OG_ap {x : T} (h : Good1 x) : OG x := by
  refine ⟨Ok_ap h.1, fun u hu => ?_⟩
  rw [cs_ap h.1, List.mem_singleton] at hu; subst hu; exact h
theorem good1_one : Good1 one := ⟨rfl, fun g h => by
  simp only [one, phi.injEq, true_and] at h; subst h; exact ⟨rfl, fun _ _ h => by cases h⟩⟩
theorem mulI_inj {x y : T} (hx : OG x) (hy : OG y) (e : mulI x = mulI y) : x = y := by
  apply cs_inj hx.1 hy.1
  have := congrArg cs e
  rw [cs_mulI hx.1, cs_mulI hy.1] at this
  exact map_inj_on (fun a ha b hb e => mulI1_inj (hx.2 a ha) (hy.2 b hb) e) this
theorem mulI_ne {x : T} (h : Ok x) (h0 : x ≠ zero) : mulI x ≠ zero := by
  intro e; have := cs_mulI h; rw [e] at this
  exact h0 (cs_nil.1 (List.map_eq_nil_iff.1 this.symm))
theorem hasI_mulI1 {x : T} (h : isAP x = true) : hasI (mulI x) = true := by
  cases x with
  | phi b g => simp only [mulI]; split_ifs with h1 h2 h3 <;> simp_all [hasI, hasI_addI]
  | zero | add _ _ => cases h
  | _ => rfl
theorem hasI_app {a b : T} (h : hasI a = true) : hasI (app a b) = true := by
  induction a with
  | add u v _ ih =>
    simp only [app, hasI, Bool.or_eq_true] at h ⊢; exact h.imp id ih
  | zero => cases h
  | _ => cases b <;> simp_all [app, hasI]
theorem hasI_mulI {x : T} (h : Ok x) (h0 : x ≠ zero) : hasI (mulI x) = true := by
  cases x with
  | zero => exact absurd rfl h0
  | add a b => exact hasI_app (hasI_mulI1 h.1)
  | _ => exact hasI_mulI1 rfl

theorem theta_ap {d X : T} (h : isAP d = true) : theta d X = phi (expOf d) (mulI X) := by
  cases d <;> first | rfl | cases h
theorem isAP_theta {d X : T} (h0 : d ≠ zero) : isAP (theta d X) = true := by
  cases d <;> first | rfl | exact absurd rfl h0

theorem expOf_inj {u v : T} (hu : isOT u = true) (hv : isOT v = true) (au : isAP u = true)
    (av : isAP v = true) (e : expOf u = expOf v) : u = v := by
  have k : ∀ {g v : T}, isOT (phi zero g) = true → isAP v = true → (¬ ∃ g, v = phi zero g) →
      expOf (phi zero g) ≠ expOf v := by
    intro g v h av n e
    obtain ⟨q1, q2⟩ := (good1_of h rfl).2 _ rfl
    cases v with
    | phi b x =>
      have hb : b ≠ zero := by rintro rfl; exact n ⟨_, rfl⟩
      simp only [expOf, if_true, hb, if_false] at e; exact hb (q2 _ _ e)
    | zero | add _ _ => cases av
    | _ => simp only [expOf, if_true] at e; subst e; cases q1
  by_cases p : ∃ g, u = phi zero g <;> by_cases q : ∃ g, v = phi zero g
  · obtain ⟨g, rfl⟩ := p; obtain ⟨g', rfl⟩ := q; simp only [expOf, if_true] at e; rw [e]
  · obtain ⟨g, rfl⟩ := p; exact absurd e (k hu av q)
  · obtain ⟨g, rfl⟩ := q; exact absurd e.symm (k hv au p)
  · have r : ∀ {x : T}, isAP x = true → (¬ ∃ g, x = phi zero g) → expOf x = x := by
      intro x h n
      cases x with
      | phi b x => have hb : b ≠ zero := by rintro rfl; exact n ⟨_, rfl⟩
                   simp [expOf, hb]
      | zero | add _ _ => cases h
      | _ => rfl
    rwa [r au p, r av q] at e

theorem not_lt_one {x : T} (h : isAP x = true) : lt x one = false := by
  have : ltAP x one = false := by
    rw [ltAP.eq_def]
    cases x <;> simp_all [isAP, one, lt_x_zero]
  cases x <;> first | (cases h; done) | (rw [lt.eq_def]; simpa [one] using this)
theorem expOf_zero {u : T} (h : isAP u = true) (e : expOf u = zero) : u = one := by
  cases u with
  | phi b g => simp only [expOf] at e; split_ifs at e with hb; rw [hb, e]; rfl
  | zero | add _ _ => cases h
  | _ => cases e
theorem tail_one {v : T} (h : isOT (add one v) = true) : head v = one := by
  obtain ⟨h1, h2⟩ := isOT_tail h
  have hv := (Ok_of h).2.1
  have : isAP (head v) = true := by
    cases v with
    | zero => exact absurd rfl h1
    | add a b => exact hv.1
    | _ => rfl
  unfold le at h2; rw [not_lt_one this] at h2; simpa using h2

/-- o + 1 with o ≠ 0. -/
structure XO (X : T) : Prop where
  og : OG X
  two : 2 ≤ (cs X).length
  dd : D (mulI X) = true
theorem mulI_app {a b : T} (ha : Ok a) (hb : Ok b) : mulI (app a b) = app (mulI a) (mulI b) := by
  by_cases h : b = zero
  · subst h; rw [app_zero a ha]
    refine (app_zero _ ?_).symm
    refine Ok_ind (P := fun x => Ok (mulI x)) trivial (fun x h => Ok_ap (isAP_mulI h)) ?_ a ha
    intro a b _ _ _ i1 i2; exact Ok_app i1 i2
  have as : ∀ x y z : T, app (app x y) z = app x (app y z) := by
    intro x y z
    induction x with
    | zero => rfl
    | add u v _ ih => simp only [app, ih]
    | _ =>
      cases y with
      | zero => simp [app]
      | add p q => cases z <;> simp [app]
      | _ => cases z <;> simp [app]
  induction a with
  | zero => rfl
  | add u v _ ih => show app (mulI u) (mulI (app v b)) = app (app (mulI u) (mulI v)) (mulI b)
                    rw [ih ha.2.1, as]
  | _ => cases b <;> first | exact absurd rfl h | rfl
theorem XO_mk {o : T} (h : OG o) (h0 : o ≠ zero) : XO (app o one) := by
  refine ⟨OG_app h (OG_ap good1_one), ?_, ?_⟩
  · rw [cs_app, cs_ap isAP_one, List.length_append]
    have : (cs o).length ≠ 0 := by intro e; exact h0 (cs_nil.1 (List.length_eq_zero_iff.1 e))
    simp; omega
  · rw [mulI_app h.1 (Ok_ap isAP_one), D_app (mulI_ne (Ok_ap isAP_one) (by simp [one]))]; rfl

theorem XO.ne {X : T} (h : XO X) : X ≠ zero := by rintro rfl; have := h.two; simp [cs] at this
theorem mulI_sum {X : T} (h : XO X) : ∃ a b, mulI X = add a b := by
  have h1 := cs_mulI h.og.1
  have h2 := h.two
  have : 2 ≤ (cs (mulI X)).length := by rw [h1]; simpa using h2
  cases h' : mulI X <;> rw [h'] at this <;> simp [cs] at this
  exact ⟨_, _, rfl⟩

theorem theta_ones {X : T} (hX : XO X) : ∀ v, isOT v = true → head v = one →
    ∃ z, z ≠ zero ∧ theta v X = phi zero z := by
  intro v hv hh
  cases v with
  | zero => cases hh
  | add u w =>
    simp only [head] at hh; subst hh
    refine ⟨mulI (theta w X), ?_, rfl⟩
    have hw := (Ok_of hv).2.2
    exact mulI_ne (Ok_ap (isAP_theta hw)) (fun e => by have := isAP_theta (X := X) hw; rw [e] at this; cases this)
  | phi b g => simp only [head] at hh; rw [hh]; exact ⟨_, mulI_ne hX.og.1 hX.ne, rfl⟩
  | _ => simp only [head, one] at hh; cases hh

theorem theta_good {X : T} (hX : XO X) {d : T} (hd : isOT d = true) (d0 : d ≠ zero) :
    Good1 (theta d X) := by
  refine ⟨isAP_theta d0, fun g h => ?_⟩
  obtain ⟨a, b, hs⟩ := mulI_sum hX
  by_cases ad : isAP d = true
  · rw [theta_ap ad, hs] at h; simp only [phi.injEq] at h
    obtain ⟨-, rfl⟩ := h; exact ⟨rfl, fun _ _ h => by cases h⟩
  · cases d with
    | zero => exact absurd rfl d0
    | add u v =>
      simp only [theta, phi.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      have := expOf_zero (Ok_of hd).1 h1; subst this
      obtain ⟨z, z0, hz⟩ := theta_ones hX v (isOT_add' hd).2 (tail_one hd)
      rw [hz]; simp only [mulI, if_true, z0, if_false]
      exact ⟨rfl, fun _ _ h => by simp only [phi.injEq] at h; exact h.1.symm⟩
    | _ => exact absurd rfl ad

theorem D_theta {X : T} (hX : XO X) : ∀ {d : T}, isOT d = true → d ≠ zero → D (theta d X) = true := by
  have st : ∀ {b Y : T}, OG Y → Y ≠ zero → D (mulI Y) = true → D (phi b (mulI Y)) = true := by
    intro b Y h h0 hd
    simp only [D]; split_ifs
    · exact hd
    · simp [hasI_mulI h.1 h0]
  have mD : ∀ {P : T}, isAP P = true → D P = true → D (mulI P) = true := by
    intro P h hd
    cases P with
    | phi b g =>
      by_cases hb : b = zero
      · subst hb; simp only [D, if_true] at hd
        have g0 : g ≠ zero := by rintro rfl; cases hd
        simp only [mulI, if_true, g0, if_false, D, D_addI g0, hd]
      · have := D_hasI hd; simp only [mulI, hb, this, if_false, if_true]; exact hd
    | I => rfl
    | zero | add _ _ => cases h
    | _ => cases hd
  intro d
  induction d with
  | zero => intro _ h; exact absurd rfl h
  | add u v _ ih =>
    intro hd _
    have v0 := (Ok_of hd).2.2
    have hv := (isOT_add' hd).2
    exact st (OG_ap (theta_good hX hv v0)) (fun e => by have := isAP_theta (X := X) v0; rw [e] at this; cases this)
      (mD (isAP_theta v0) (ih hv v0))
  | _ => intro _ _; exact st hX.og hX.ne hX.dd

theorem theta_inj {X X' : T} (hX : XO X) (hX' : XO X') : ∀ d d' : T, isOT d = true → isOT d' = true →
    d ≠ zero → d' ≠ zero → theta d X = theta d' X' → d = d' ∧ X = X' := by
  have len : ∀ {X v Y : T}, XO X → isOT v = true → v ≠ zero → XO Y → mulI X ≠ mulI (theta v Y) := by
    intro X v Y hX hv v0 hY e
    obtain ⟨a, b, h⟩ := mulI_sum hX
    have := isAP_mulI (isAP_theta (X := Y) v0)
    rw [← e, h] at this; cases this
  intro d
  induction d with
  | zero => intro _ _ _ h; exact absurd rfl h
  | add u v _ ih =>
    intro d' hd hd' _ d0' e
    have v0 := (Ok_of hd).2.2
    have hv := (isOT_add' hd)
    by_cases ad : isAP d' = true
    · rw [theta_ap ad] at e; simp only [theta, phi.injEq] at e
      exact absurd e.2.symm (len hX' hv.2 v0 hX)
    · cases d' with
      | zero => exact absurd rfl d0'
      | add u' v' =>
        have v0' := (Ok_of hd').2.2
        have hv' := (isOT_add' hd')
        simp only [theta, phi.injEq] at e
        obtain ⟨i1, i2⟩ := ih v' hv.2 hv'.2 v0 v0' (mulI_inj (OG_ap (theta_good hX hv.2 v0))
          (OG_ap (theta_good hX' hv'.2 v0')) e.2)
        exact ⟨by rw [i1, expOf_inj hv.1 hv'.1 (Ok_of hd).1 (Ok_of hd').1 e.1], i2⟩
      | _ => exact absurd rfl ad
  | _ =>
    intro d' hd hd' _ d0' e
    by_cases ad : isAP d' = true
    · rw [theta_ap ad, theta_ap rfl] at e; simp only [phi.injEq] at e
      exact ⟨expOf_inj hd hd' rfl ad e.1, mulI_inj hX.og hX'.og e.2⟩
    · cases d' with
      | zero => exact absurd rfl d0'
      | add u' v' =>
        rw [theta_ap rfl] at e; simp only [theta, phi.injEq] at e
        exact absurd e.2 (len hX (isOT_add' hd').2 (Ok_of hd').2.2 hX')
      | _ => exact absurd rfl ad

/-! ### Functions -/

theorem sub_valid {a b : T} (ha : isOT a = true) (h0 : a ≠ zero) (hl : lt b a = true) :
    isOT (sub a b) = true ∧ sub a b ≠ zero := by
  induction a generalizing b with
  | add x y _ ih =>
    have hy := isOT_add' ha
    have y0 := (Ok_of ha).2.2
    cases b with
    | add c d =>
      simp only [sub]; split_ifs with h
      · subst h
        rw [lt.eq_def] at hl; simp only [if_true] at hl
        exact ih hy.2 y0 hl
      · exact ⟨ha, h0⟩
    | _ => simp only [sub]; split_ifs <;> first | exact ⟨hy.2, y0⟩ | exact ⟨ha, h0⟩
  | _ => cases b <;> exact ⟨ha, h0⟩

/-- Valid point lists (the value at the first point may be 0). -/
def VL : List (T × T) → Prop
  | [] => True
  | (c, x) :: r => isOT c = true ∧ isOT x = true ∧ lowV x = true ∧ VL r ∧
      match r with
      | [] => True
      | (c', x') :: _ => lt c c' = true ∧ x' ≠ zero

theorem good1_Wa {u : T} (hu : isOT u = true) (au : isAP u = true) : Good1 (Wa u) := by
  refine ⟨isAP_Wa au, fun g h => ?_⟩
  cases u with
  | I => simp only [Wa, phi.injEq, true_and] at h; subst h; exact ⟨rfl, fun _ _ h => by
      simp only [phi.injEq] at h; exact h.1.symm⟩
  | phi b e =>
    by_cases hb : b = zero
    · subst hb
      simp only [Wa, if_true, phi.injEq, true_and] at h; subst h
      obtain ⟨q1, q2⟩ := (good1_of hu rfl).2 _ rfl
      -- add1 of a sum or of ω^z
      have A : ∀ z : T, (z = zero ∨ (∃ a b, z = add a b) ∨ ∃ g, z = phi zero g) →
          isSC (add1 z) = false ∧ ∀ b g', add1 z = phi b g' → b = zero := by
        intro z hz
        unfold add1
        split_ifs with h1 h2
        · exact ⟨rfl, fun _ _ h => by simp only [one, phi.injEq] at h; exact h.1.symm⟩
        · exact ⟨rfl, fun _ _ h => by cases h⟩
        · rcases hz with rfl | ⟨a, b, rfl⟩ | ⟨g, rfl⟩
          · exact absurd rfl h1
          · exact ⟨rfl, fun _ _ h => by cases h⟩
          · exact ⟨rfl, fun _ _ h => by simp only [phi.injEq] at h; exact h.1.symm⟩
      apply A
      cases e with
      | zero => exact Or.inl rfl
      | add a b =>
        have ok := Ok_of (isOT_phi' hu).2
        refine Or.inr (Or.inl ?_)
        have ha := isAP_Ex ok.1
        have hb : Ex b ≠ zero := fun e => ok.2.2 (Ex_zero ok.2.1 e)
        show ∃ x y, app (Ex a) (Ex b) = add x y
        cases h1 : Ex a <;> rw [h1] at ha <;> first | (cases ha; done) | (cases h2 : Ex b <;> first | exact absurd h2 hb | exact ⟨_, _, rfl⟩)
      | phi b' g' =>
        have := q2 _ _ rfl; subst this
        refine Or.inr (Or.inr ?_)
        cases h' : hasI (phi zero g')
        · exact ⟨g', Ex_no rfl h'⟩
        · exact ⟨_, Ex_phi h'⟩
      | _ => cases q1
    · simp only [Wa, if_neg hb] at h; injection h with h1 h2; exact absurd h1 hb
  | zero | add _ _ => cases au
  | _ => simp [Wa] at h
theorem OG_Wa {x : T} (hx : isOT x = true) (lx : lowV x = true) : OG (Wa x) := by
  refine ⟨Ok_Wa (Ok_of hx), fun u hu => ?_⟩
  rw [cs_Wa (Ok_of hx), List.mem_map] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  obtain ⟨h1, h2, -⟩ := mem_cs hx lx v hv
  exact good1_Wa h1 h2

theorem lt_ne_zero {c c' : T} (h : lt c c' = true) : c' ≠ zero := by
  rintro rfl; rw [lt_x_zero] at h; cases h

theorem oF_ne {c x : T} {r : List (T × T)} (h : VL ((c, x) :: r)) (x0 : x ≠ zero) : oF ((c, x) :: r) ≠ zero := by
  have w := fun e => x0 (Wa_zero (Ok_of h.2.1) e)
  cases r with
  | nil => exact w
  | cons p r =>
    obtain ⟨c', x'⟩ := p
    obtain ⟨-, -, -, h4, h5, -⟩ := h
    simp only [oF]
    have : isAP (theta (sub c' c) (app (oF ((c', x') :: r)) one)) = true :=
      isAP_theta (sub_valid h4.1 (lt_ne_zero h5) h5).2
    exact app_ne (fun e => by rw [e] at this; cases this)

theorem oF_OG : ∀ L, VL L → OG (oF L) := by
  intro L
  induction L with
  | nil => intro _; exact ⟨trivial, by simp [oF, cs]⟩
  | cons p r ih =>
    obtain ⟨c, x⟩ := p
    intro h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    cases r with
    | nil => exact OG_Wa h2 h3
    | cons p r =>
      obtain ⟨c', x'⟩ := p
      have s := sub_valid h4.1 (lt_ne_zero h5.1) h5.1
      exact OG_app (OG_Wa h2 h3) (OG_ap (theta_good (XO_mk (ih h4) (oF_ne h4 h5.2)) s.1 s.2))

/-- Support points are recovered from differences.  (Proved in F4/Inj.lean.) -/
def Hsub : Prop := ∀ c a b, isOT c = true → isOT a = true → isOT b = true → lt c a = true →
  lt c b = true → sub a c = sub b c → a = b

theorem oF_inj (hS : HS) (hsub : Hsub) : ∀ (r s : List (T × T)) (c x y : T), VL ((c, x) :: r) → VL ((c, y) :: s) →
    oF ((c, x) :: r) = oF ((c, y) :: s) → x = y ∧ r = s := by
  have mix : ∀ {c x y c' x' : T} {r : List (T × T)}, VL [(c, x)] → VL ((c, y) :: (c', x') :: r) →
      oF [(c, x)] ≠ oF ((c, y) :: (c', x') :: r) := by
    intro c x y c' x' r h h' e
    obtain ⟨-, -, -, h4, h5⟩ := h'
    have s := sub_valid h4.1 (lt_ne_zero h5.1) h5.1
    have hX := XO_mk (oF_OG _ h4) (oF_ne h4 h5.2)
    have d1 := D_Wa h.2.1 h.2.2.1
    have ap := isAP_theta (X := app (oF ((c', x') :: r)) one) s.2
    simp only [oF] at e
    rw [e, D_app (fun e => by rw [e] at ap; cases ap), D_theta hX s.1 s.2] at d1
    cases d1
  intro r
  induction r with
  | nil =>
    intro s c x y h h' e
    cases s with
    | nil => exact ⟨Wa_inj hS h.2.1 h'.2.1 h.2.2.1 h'.2.2.1 e, rfl⟩
    | cons p s => exact absurd e (mix h h')
  | cons p r ih =>
    obtain ⟨c', x'⟩ := p
    intro s c x y h h' e
    cases s with
    | nil => exact absurd e.symm (mix h' h)
    | cons q s =>
      obtain ⟨e', y'⟩ := q
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      obtain ⟨g1, g2, g3, g4, g5⟩ := h'
      have v := sub_valid h4.1 (lt_ne_zero h5.1) h5.1
      have w := sub_valid g4.1 (lt_ne_zero g5.1) g5.1
      have hX := XO_mk (oF_OG _ h4) (oF_ne h4 h5.2)
      have hY := XO_mk (oF_OG _ g4) (oF_ne g4 g5.2)
      simp only [oF] at e
      obtain ⟨e1, e2⟩ := app_snoc_inj (OG_Wa h2 h3).1 (OG_Wa g2 g3).1 (isAP_theta v.2) (isAP_theta w.2) e
      obtain ⟨e3, e4⟩ := theta_inj hX hY _ _ v.1 w.1 v.2 w.2 e2
      have e5 := hsub c c' e' h1 h4.1 g4.1 h5.1 g5.1 e3
      subst e5
      have e6 := (app_snoc_inj (oF_OG _ h4).1 (oF_OG _ g4).1 isAP_one isAP_one e4).1
      obtain ⟨e7, e8⟩ := ih s c' x' y' h4 g4 e6
      rw [e7, e8]; exact ⟨Wa_inj hS h2 g2 h3 g3 e1, rfl⟩

/-- **f ↦ o(f) is injective on valid finite functions.** -/
theorem code_inj (hS : HS) (hsub : Hsub) {L L' : List (T × T)} (h : VL L) (h' : VL L')
    (n : ∀ p ∈ L, p.2 ≠ zero) (n' : ∀ p ∈ L', p.2 ≠ zero) (e : code L = code L') : L = L' := by
  -- normalise: put a point at 0
  have z : isOT zero = true := by unfold isOT; simp [wd]
  have k : ∀ {c x : T} {r : List (T × T)}, VL ((c, x) :: r) → c ≠ zero → x ≠ zero → VL ((zero, zero) :: (c, x) :: r) :=
    fun h c0 x0 => ⟨z, z, rfl, h, lt_zero' c0, x0⟩
  have nz : ∀ {c x : T} {r : List (T × T)}, VL ((c, x) :: r) → x ≠ zero → code ((c, x) :: r) ≠ zero := by
    intro c x r h x0
    simp only [code]; split_ifs with c0
    · exact oF_ne h x0
    · have hk := k h c0 x0
      simp only [oF]
      have : isAP (theta (sub c zero) (app (oF ((c, x) :: r)) one)) = true :=
        isAP_theta (sub_valid h.1 c0 (lt_zero' c0)).2
      exact app_ne (fun e => by rw [e] at this; cases this)
  cases L with
  | nil =>
    cases L' with
    | nil => rfl
    | cons p r => exact absurd e.symm (nz h' (n' p (by simp)))
  | cons p r =>
    obtain ⟨c, x⟩ := p
    have x0 := n (c, x) (by simp)
    cases L' with
    | nil => exact absurd e (nz h x0)
    | cons q s =>
      obtain ⟨c', x'⟩ := q
      have x0' := n' (c', x') (by simp)
      by_cases c0 : c = zero <;> by_cases c0' : c' = zero <;> simp only [code, c0, c0', if_true, if_false] at e
      · subst c0; subst c0'
        obtain ⟨e1, e2⟩ := oF_inj hS hsub _ _ _ _ _ h h' e; rw [e1, e2]
      · subst c0; exact absurd (oF_inj hS hsub _ _ _ _ _ h (k h' c0' x0') e).1 x0
      · subst c0'; exact absurd (oF_inj hS hsub _ _ _ _ _ (k h c0 x0) h' e).1.symm x0'
      · exact (oF_inj hS hsub _ _ _ _ _ (k h c0 x0) (k h' c0' x0') e).2

#print axioms code_inj
end Z2Consistency.F4
