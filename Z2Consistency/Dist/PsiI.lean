/-
  Dist/PsiI.lean
  ==============
  Lemma 7.13 and Lemma 7.29: ψ_𝕀(a) ∈ 𝒲_{N+1} for a ∈ C^𝕀(𝒲_{N+1}).
  The paper derives 7.29 from Prop. 7.27 and Lemma 7.26; as Lemma 7.16 needs (78), which can fail (Finding 10), (78) is
  proved here directly for α = ψ_𝕀(a), by the `floor` lemma.  (77) is vacuous for this α.
-/
import Z2Consistency.Dist.Terms

namespace Z2Consistency.Dist
set_option linter.all false
open Ordinal Z2Consistency.F4 Z2Consistency.F4.Sem
open Z2Consistency.F3.Sem (Crt)
open Z2Consistency.Sem (O zero_lt_II Om Om_lt_II II)
variable [H : HasLC] {N : ℕ} {col : Bool} {h1 : 1 ≤ N}

def tI (N : ℕ) (col : Bool) : TV N col := ⟨.I, V_I⟩
def t0 (N : ℕ) (col : Bool) : TV N col := ⟨.zero, V_zero⟩
theorem le_I_of_sc {z : TV N col} (h : isSC z.1 = true) : z ≤ tI N col := by
  by_cases e : z.1 = .I
  · exact le_of_eq (TV.ext e)
  · have hn : hasI z.1 = false := by obtain ⟨z, v⟩ := z; cases z <;> simp_all [isSC, hasI]
    show ev z.1 ≤ ev .I
    rw [ev_I]; exact (lt_II_of z.2.1 hn).le
theorem t0_le (z : TV N col) : t0 N col ≤ z := by show ev .zero ≤ _; rw [ev_zero]; exact zero_le

section K
variable {X : Set (TV N col)} (hX : (TF N col h1).DN X) (z0 : t0 N col ∈ X)
include hX

/-- Components of an element of X are in C^𝕀(X). -/
theorem K_of_mem {x : TV N col} (hx : x ∈ X) : x ∈ CC (tI N col) X := InC_sub ((mem_imv x).2 hx) (hX.1 x hx)
theorem K_add {x y : T} (v : V N col (.add x y)) (h : (⟨_, v⟩ : TV N col) ∈ CC (tI N col) X) :
    (⟨x, v.add.1⟩ : TV N col) ∈ CC (tI N col) X ∧ (⟨y, v.add.2⟩ : TV N col) ∈ CC (tI N col) X := by
  rcases h with h | h
  · have hx := (mem_imv (⟨_, v⟩ : TV N col)).1 h.1
    obtain ⟨l1, l2⟩ := lt_of_size_add hX v
    rcases ((DF.DN_Gd hX) _ hx).1 with q | q
    · exact absurd q.2 (lt_irrefl _)
    · have c := DF.C_anti hX (b := tI N col) (a := ⟨_, v⟩) (hX.1 _ hx).le
      refine ⟨K_of_mem hX (((DF.DN_Gd hX) _ hx).2 ⟨x, v.add.1⟩ q.1 l1), ?_⟩
      have : ev y < ev (T.add x y) := by
        refine lt_of_le_of_ne l2 (fun e => ?_)
        have := ev_inj' v.add.2 v e
        have := congrArg sizeOf this; simp at this
      exact K_of_mem hX (((DF.DN_Gd hX) _ hx).2 ⟨y, v.add.2⟩ q.2 this)
  · exact h
theorem phi_lt {b g : T} (v : V N col (.phi b g)) : ev b < ev (.phi b g) ∧ ev g < ev (.phi b g) := by
  obtain ⟨l1, l2⟩ := phi_ge hX b g
  constructor
  · refine lt_of_le_of_ne l1 (fun e => ?_)
    have := congrArg sizeOf (ev_inj' v.phi.1 v e); simp at this; omega
  · refine lt_of_le_of_ne l2 (fun e => ?_)
    have := congrArg sizeOf (ev_inj' v.phi.2 v e); simp at this
theorem K_phi {x y : T} (v : V N col (.phi x y)) (h : (⟨_, v⟩ : TV N col) ∈ CC (tI N col) X) :
    (⟨x, v.phi.1⟩ : TV N col) ∈ CC (tI N col) X ∧ (⟨y, v.phi.2⟩ : TV N col) ∈ CC (tI N col) X := by
  rcases h with h | h
  · have hx := (mem_imv (⟨_, v⟩ : TV N col)).1 h.1
    obtain ⟨l1, l2⟩ := phi_lt hX v
    rcases ((DF.DN_Gd hX) _ hx).1 with q | q
    · exact absurd q.2 (lt_irrefl _)
    · exact ⟨K_of_mem hX (((DF.DN_Gd hX) _ hx).2 ⟨x, v.phi.1⟩ q.1 l1),
        K_of_mem hX (((DF.DN_Gd hX) _ hx).2 ⟨y, v.phi.2⟩ q.2 l2)⟩
  · exact h
/-- Strongly critical elements of C^𝕀(X) are in X ∪ {Ω, 𝕀}. -/
theorem K_sc {z : TV N col} (s : isSC z.1 = true) (h : z ∈ CC (tI N col) X) : z ∈ X ∨ z.1 = .Om ∨ z.1 = .I := by
  obtain ⟨z, v⟩ := z
  cases z with
  | zero | add _ _ | phi _ _ => cases s
  | Om => exact Or.inr (Or.inl rfl)
  | I => exact Or.inr (Or.inr rfl)
  | psi p n c =>
    rcases h with h | h
    · exact Or.inl ((mem_imv (⟨_, v⟩ : TV N col)).1 h.1)
    · exact absurd h.1 (not_lt.2 (le_I_of_sc (N := N) (col := col) (z := ⟨p, v.psi.1⟩) (isSC_sub v.1)))
  | dag i t | Ib t | dc i t u =>
    rcases h with h | h
    · exact Or.inl ((mem_imv (⟨_, v⟩ : TV N col)).1 h.1)
    · have := ev_inj' v (V_I (N := N) (col := col)) (le_antisymm (le_I_of_sc (N := N) (col := col) (z := ⟨_, v⟩) rfl) h.1)
      cases this
include z0
/-- Lemma 7.13.1: C^𝕀(X) ∩ 𝕀 ⊂ X. -/
theorem K_lt (zO : (⟨.Om, V_Om⟩ : TV N col) ∈ X) : ∀ z ∈ CC (tI N col) X, z < tI N col → z ∈ X := by
  refine closed_ind hX z0 (fun z s h l _ => ?_)
  rcases K_sc hX s h with h | e | e
  · exact h
  · rw [show z = ⟨.Om, V_Om⟩ from TV.ext e]; exact zO
  · exact absurd l (by rw [show z = tI N col from TV.ext e]; exact lt_irrefl _)

/-- **Lemma 7.13**: C^𝕀(X) is well-ordered. -/
theorem prop713 (zO : (⟨.Om, V_Om⟩ : TV N col) ∈ X) : Wo (CC (tI N col) X) := by
  set K := CC (tI N col) X with hK
  have wX : ∀ x ∈ X, x ∈ W K := by
    refine fun x hx => (W_agr (Low_Iio (tI N col)) (fun y hy => ⟨fun h => K_of_mem hX h, fun h => K_lt hX z0 zO y h hy⟩) x (hX.1 x hx)).1 (hX.2.1 hx)
  have wI : tI N col ∈ W K := W_intro trivial (fun x hx l => wX x (K_lt hX z0 zO x hx l))
  have wadd : ∀ x ∈ W K, ∀ y ∈ W K, ∀ v : V N col (.add x.1 y.1), (⟨_, v⟩ : TV N col) ∈ W K := by
    intro x hx y hy
    obtain ⟨hy, ac⟩ := hy
    induction ac with
    | intro y _ ih =>
      intro v
      refine W_intro (Or.inr ⟨hx.1, hy⟩) (fun z hz l => ?_)
      rcases le_or_gt z x with zx | zx
      · rcases zx.eq_or_lt with rfl | zx
        · exact hx
        · exact W_down hx hz zx
      have lz : ev z.1 < ev x.1 * ω := (show ev z.1 < _ from l).trans (add_tail v)
      obtain ⟨z, vz⟩ := z
      have ax := ap_l v
      rcases shape3 z with rfl | ⟨u, w, rfl⟩ | az
      · exact absurd zx (not_lt.2 (t0_le x))
      · have eu : u = x.1 := by
          refine ev_inj' vz.add.1 x.2 (le_antisymm ?_ ?_)
          · by_contra hc; push Not at hc
            have := ap_mul x.2 ax vz.add.1 (ap_l vz) hc
            exact absurd lz (not_lt.2 (this.trans (by rw [ev_add]; exact le_self_add)))
          · by_contra hc; push Not at hc
            exact absurd (show ev x.1 < ev (T.add u w) from zx)
              (not_lt.2 ((add_tail vz).le.trans (ap_mul vz.add.1 (ap_l vz) x.2 ax hc)))
        subst eu
        have lv : (⟨w, vz.add.2⟩ : TV N col) < y := by
          have : ev (T.add x.1 w) < ev (T.add x.1 y.1) := l
          rw [ev_add, ev_add] at this; exact tv_lt.2 ((add_lt_add_iff_left _).1 this)
        have hw := (K_add hX vz hz).2
        exact ih _ ⟨lv, hw⟩ hw vz
      · exact absurd lz (not_lt.2 (ap_mul x.2 ax vz az zx))
  have wphi : ∀ b ∈ W K, ∀ g ∈ W K, ∀ v : V N col (.phi b.1 g.1), (⟨_, v⟩ : TV N col) ∈ W K := by
    intro b hb
    obtain ⟨hb, ab⟩ := hb
    induction ab with
    | intro b hb' ihb =>
      intro g hg
      obtain ⟨hg, ag⟩ := hg
      induction ag with
      | intro g hg' ihg =>
        intro v
        have hbW : b ∈ W K := ⟨hb, Acc.intro _ hb'⟩
        have hgW : g ∈ W K := ⟨hg, Acc.intro _ hg'⟩
        have hm : max b g ∈ W K := by rcases max_choice b g with e | e <;> rw [e] <;> assumption
        have small : ∀ z : TV N col, z ∈ K → z ≤ max b g → z ∈ W K := fun z hz l => by
          rcases l.eq_or_lt with rfl | l
          · exact hm
          · exact W_down hm hz l
        have all : ∀ n, ∀ z : TV N col, sizeOf z.1 ≤ n → z ∈ K → ev z.1 < ev (T.phi b.1 g.1) → z ∈ W K := by
          intro n
          induction n with
          | zero => intro z h; have := sizeOf_pos z.1; omega
          | succ n ih =>
            intro z hn hz l
            rcases le_or_gt z (max b g) with zm | zm
            · exact small z hz zm
            obtain ⟨z, vz⟩ := z
            rcases shape3 z with rfl | ⟨u, w, rfl⟩ | az
            · exact absurd zm (not_lt.2 (t0_le _))
            · obtain ⟨l1, l2⟩ := lt_of_size_add hX vz
              have q := K_add hX vz hz
              have hu := ih ⟨u, vz.add.1⟩ (by simp at hn ⊢; omega) q.1 (l1.trans l)
              have hw := ih ⟨w, vz.add.2⟩ (by simp at hn ⊢; omega) q.2 (l2.trans_lt l)
              exact wadd _ hu _ hw vz
            · rcases ap_shape az with ⟨b', g', rfl⟩ | sz
              · have q := K_phi hX vz hz
                have l' := l
                simp only [ev_phi] at l'
                rcases veblen_lt_veblen_iff.1 l' with ⟨e, l1⟩ | ⟨l1, l2⟩ | ⟨-, l2⟩
                · have e' : (⟨b', vz.phi.1⟩ : TV N col) = b := TV.ext (ev_inj' vz.phi.1 b.2 e)
                  have lg : (⟨g', vz.phi.2⟩ : TV N col) < g := l1
                  subst e'
                  exact ihg _ ⟨lg, q.2⟩ q.2 vz
                · have lb : (⟨b', vz.phi.1⟩ : TV N col) < b := l1
                  have hg' := ih ⟨g', vz.phi.2⟩ (by simp at hn ⊢; omega) q.2 (by rw [ev_phi]; exact l2)
                  exact ihb _ ⟨lb, q.1⟩ q.1 _ hg' vz
                · refine absurd zm (not_lt.2 (le_trans (le_of_lt ?_) (le_max_right b g)))
                  show ev (T.phi b' g') < ev g.1
                  rw [ev_phi]; exact l2
              · refine absurd l (not_lt.2 (le_of_lt ?_))
                rw [ev_phi]
                exact ((ev_sc vz.1 sz).2 _ ((le_max_left b g).trans_lt zm) _ ((le_max_right b g).trans_lt zm)).2
        exact W_intro (Or.inr ⟨hb, hg⟩) (fun z hz l => all _ z le_rfl hz l)
  have all : ∀ n, ∀ z : TV N col, sizeOf z.1 ≤ n → z ∈ K → z ∈ W K := by
    intro n
    induction n with
    | zero => intro z h; have := sizeOf_pos z.1; omega
    | succ n ih =>
      intro z hn hz
      obtain ⟨z, vz⟩ := z
      rcases shape3 z with rfl | ⟨u, w, rfl⟩ | az
      · exact wX _ z0
      · have q := K_add hX vz hz
        exact wadd _ (ih ⟨u, vz.add.1⟩ (by simp at hn ⊢; omega) q.1) _ (ih ⟨w, vz.add.2⟩ (by simp at hn ⊢; omega) q.2) vz
      · rcases ap_shape az with ⟨b, g, rfl⟩ | sz
        · have q := K_phi hX vz hz
          exact wphi _ (ih ⟨b, vz.phi.1⟩ (by simp at hn ⊢; omega) q.1) _ (ih ⟨g, vz.phi.2⟩ (by simp at hn ⊢; omega) q.2) vz
        · rcases K_sc hX (z := ⟨z, vz⟩) sz hz with h | e | e
          · exact wX _ h
          · subst e; exact wX _ zO
          · subst e; exact wI
  exact fun z hz => all _ z le_rfl hz
end K

/-! ### Facts on stable terms -/
theorem StS_mono {i j : ℕ} (hij : j ≤ i) {s : T} (h : StS i s) : StS j s := by
  rcases h with h | h | ⟨w, k, t, h, h'⟩ | ⟨w, p, n, c, k, t, h, h', h''⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨w, k, t, h, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨w, p, n, c, k, t, h, h', by omega⟩))
theorem StS_St0 {i : ℕ} {s : T} (h : StS i s) : St0 N col s := Or.inr (Or.inr (Or.inr (StS_mono (Nat.zero_le _) h)))
theorem StS_wd {i : ℕ} {s : T} (h : StS i s) : wd s = .zero := by
  rcases h with rfl | ⟨n, c, rfl⟩ | ⟨w, _⟩ | ⟨w, _⟩ <;> first | rfl | exact w
theorem Om_lt_StS {i : ℕ} {s : T} (v : V N col s) (h : StS i s) : ev .Om < ev s :=
  lt_of_le_of_ne (Om_le v (StS_St0 h)) (fun e => by
    have := ev_inj' V_Om v e
    rcases h with h | ⟨n, c, h⟩ | ⟨w, j, t, h, h'⟩ | ⟨w, p, n, c, j, t, h, h', h''⟩ <;> rw [← this] at h <;> cases h)
theorem idx_wd : ∀ {x : T}, idx N col x = true → idx N col (wd x) = true := by
  intro x
  induction x with
  | Ib t ih => intro h; simp only [wd]; split; exacts [(by simp only [idx, Bool.and_eq_true] at h; exact h.2), ih (by simp only [idx, Bool.and_eq_true] at h; exact h.2)]
  | dc i t u ih _ => intro h; simp only [idx, Bool.and_eq_true] at h; simp only [wd]; split; exacts [h.1.2, ih h.1.2]
  | dag i t ih => intro h; simp only [idx, Bool.and_eq_true] at h; exact ih h.2
  | psi p n c ih _ _ => intro h; simp only [idx, Bool.and_eq_true] at h; exact ih h.1.1
  | _ => intro _; rfl
theorem V_wd {x : T} (v : V N col x) (w : wd x ≠ .zero) : V N col (wd x) := ⟨(isOT_coll v.1 w).rO, idx_wd v.2⟩
theorem idx_top : ∀ {p : T}, idx N col p = true → idx N col (top p) = true := by
  intro p
  induction p with
  | psi p n c ih _ _ => intro h; simp only [idx, Bool.and_eq_true] at h; exact ih h.1.1
  | _ => exact id
theorem V_top {p : T} (v : V N col p) (w : wd p = .zero) {k : ℕ} {t : T} (tp : top p = .dag k t) :
    V N col t ∧ k + 1 ≤ N ∧ wd t = .zero ∧ okd k t = true := by
  obtain ⟨a1, a2, a3⟩ := top_valid p k t v.1 w tp
  have := idx_top v.2; rw [tp] at this; simp only [idx, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨⟨a1, this.2⟩, this.1, a3, a2⟩
theorem wd_lt {x : T} (v : V N col x) (w : wd x ≠ .zero) : ev (wd x) < ev x := (world (vb _) v.1 w le_rfl).2.2.2.1
/-- Below an uncollapsed SC term with ρ there is all of the world of ρ. -/
theorem wd_iff {x y : T} (v : V N col x) (w : wd x ≠ .zero) (vy : V N col y) (sy : isSC y = true) (wy : wd y = .zero) :
    ev (wd x) < ev y ↔ ev x < ev y :=
  out_world (vb (sizeOf x + sizeOf y)) v.1 (by omega) w vy.1 (by omega) sy wy
/-- s (i+1)-stable, t < s, k ≤ i ⇒ t^{†(k+1)} ≤ s. -/
theorem dg_le_StS {i k : ℕ} (hk : k ≤ i) {t s : T} (v : V N col s) (h : StS i s) (l : ev t < ev s) : dg k (ev t) ≤ ev s :=
  (dg_lev hk _).trans (StS_StC v h _ l)

/-! ### The largest (i+1)-stable term below an element -/
section Fl
variable {P : Set (TV N col)} (hP : (TF N col h1).Gd P)
include hP
theorem own {q : TV N col} (h : q ∈ P) : InC (imv P) q.1 q.1 := (hP q h).1
/-- The world of a collapsed element, or of a collapsed ψ-subscript, is reached. -/
theorem reach_wd : ∀ q : T, ∀ x : TV N col, x ∈ P → V N col q → InC (imv P) x.1 q → wd q ≠ .zero → ∀ vr : V N col (wd q), ev (wd q) < ev x.1 →
    (⟨wd q, vr⟩ : TV N col) ∈ P := by
  have base : ∀ t : T, (∀ x : TV N col, x ∈ P → V N col t → InC (imv P) x.1 t → wd t ≠ .zero → ∀ vr : V N col (wd t), ev (wd t) < ev x.1 →
      (⟨wd t, vr⟩ : TV N col) ∈ P) → ∀ x : TV N col, x ∈ P → V N col t → InC (imv P) x.1 t → ∀ r : T, r = (if wd t = .zero then t else wd t) →
      ∀ vr : V N col r, ev r < ev x.1 → (⟨r, vr⟩ : TV N col) ∈ P := by
    intro t ih x hx vt h r e vr l
    split_ifs at e with h0
    · subst e; exact (hP x hx).2 ⟨r, vr⟩ h l
    · subst e; exact ih x hx vt h h0 vr l
  intro q
  induction q with
  | zero | Om | I | add _ _ _ _ | phi _ _ _ _ => intro x _ _ _ h; exact absurd rfl h
  | Ib t ih =>
    intro x hx v h w vr l
    rcases h with h | h
    · have hq := (mem_imv (⟨_, v⟩ : TV N col)).1 h.1
      have h := (own hP hq).resolve_left (fun h => lt_irrefl _ h.2)
      exact base t ih ⟨_, v⟩ hq v.Ib h.2 _ rfl vr (wd_lt v w)
    · exact base t ih x hx v.Ib h.2 _ rfl vr l
  | dc i t u ih _ =>
    intro x hx v h w vr l
    rcases h with h | h
    · have hq := (mem_imv (⟨_, v⟩ : TV N col)).1 h.1
      have h := (own hP hq).resolve_left (fun h => lt_irrefl _ h.2)
      exact base t ih ⟨_, v⟩ hq v.dc.1 h.2.1 _ rfl vr (wd_lt v w)
    · exact base t ih x hx v.dc.1 h.2.1 _ rfl vr l
  | dag i t ih =>
    intro x hx v h w vr l
    rcases h with h | h
    · have hq := (mem_imv (⟨_, v⟩ : TV N col)).1 h.1
      have h := (own hP hq).resolve_left (fun h => lt_irrefl _ h.2)
      exact ih ⟨_, v⟩ hq v.dag.1 h.2 w vr (wd_lt v w)
    · exact ih x hx v.dag.1 h.2 w vr l
  | psi p n c ih _ _ =>
    intro x hx v h w vr l
    rcases h with h | h
    · have hq := (mem_imv (⟨_, v⟩ : TV N col)).1 h.1
      have h := (own hP hq).resolve_left (fun h => lt_irrefl _ h.2)
      exact ih ⟨_, v⟩ hq v.psi.1 h.2.1 w vr (wd_lt v w)
    · exact ih x hx v.psi.1 h.2.1 w vr l
/-- If the ψ-chain p ends in t^{†(k+1)}, then t is reached. -/
theorem reach_top : ∀ p : T, ∀ x : TV N col, x ∈ P → V N col p → InC (imv P) x.1 p → wd p = .zero → ∀ k t, top p = .dag k t →
    ∀ vt : V N col t, ev t < ev x.1 → (⟨t, vt⟩ : TV N col) ∈ P := by
  intro p
  induction p with
  | dag i u _ =>
    intro x hx v h w k t tp vt l
    simp only [top, T.dag.injEq] at tp; obtain ⟨rfl, rfl⟩ := tp
    have lt : ev u < ev (T.dag i u) := by rw [ev_dag w]; exact lt_dg _ _
    rcases h with h | h
    · have hq := (mem_imv (⟨_, v⟩ : TV N col)).1 h.1
      have h := (own hP hq).resolve_left (fun h => lt_irrefl _ h.2)
      exact (hP _ hq).2 ⟨u, vt⟩ h.2 lt
    · exact (hP x hx).2 ⟨u, vt⟩ h.2 l
  | psi q n c ih _ _ =>
    intro x hx v h w k t tp vt l
    rcases h with h | h
    · have hq := (mem_imv (⟨_, v⟩ : TV N col)).1 h.1
      have h := (own hP hq).resolve_left (fun h => lt_irrefl _ h.2)
      exact ih ⟨_, v⟩ hq v.psi.1 h.2.1 w k t tp vt (chain_pos (vb _) q n c k t v.1 w le_rfl tp).1
    · exact ih x hx v.psi.1 h.2.1 w k t tp vt l
  | _ => intro x _ _ _ _ k t tp; simp [top] at tp

/-- **Floor lemma**: for x ∈ P the largest (i+1)-stable term ≤ x (or 0) is in P. -/
theorem floor (z0 : t0 N col ∈ P) (i : ℕ) : ∀ n, ∀ x ∈ P, sizeOf x.1 ≤ n → ∃ s ∈ P, (s.1 = .zero ∨ StS i s.1) ∧ s ≤ x ∧
    ∀ s' : TV N col, StS i s'.1 → s < s' → x < s' := by
  intro n
  induction n with
  | zero => intro x _ h; have := sizeOf_pos x.1; omega
  | succ n ih =>
  intro x hx hn
  by_cases hs : StS i x.1
  · exact ⟨x, hx, Or.inr hs, le_rfl, fun _ _ h => h⟩
  have low : (∀ s' : TV N col, StS i s'.1 → x < s') → ∃ s ∈ P, (s.1 = .zero ∨ StS i s.1) ∧ s ≤ x ∧
    ∀ s' : TV N col, StS i s'.1 → s < s' → x < s' := fun h => ⟨t0 N col, z0, Or.inl rfl, t0_le x, fun s' h' _ => h s' h'⟩
  have ho := own hP hx
  by_cases w : wd x.1 = .zero
  swap
  · -- collapsed
    have vr := V_wd x.2 w
    have hr := reach_wd hP x.1 x hx x.2 ho w vr (wd_lt x.2 w)
    obtain ⟨s, a1, a2, a3, a4⟩ := ih _ hr (by have := (size_wd x.1).resolve_left w; simp; omega)
    exact ⟨s, a1, a2, a3.trans (wd_lt x.2 w).le, fun s' h l => (wd_iff x.2 w s'.2 (St0_sc (N := N) (col := col) (StS_St0 h)) (StS_wd h)).1 (a4 s' h l)⟩
  obtain ⟨x, vx⟩ := x
  rcases shape3 x with rfl | ⟨u, v, rfl⟩ | az
  · exact ⟨_, hx, Or.inl rfl, le_rfl, fun _ _ h => h⟩
  · have ho := ho.resolve_left (fun h => lt_irrefl _ h.2)
    have lu : ev u < ev (T.add u v) := by
      rw [ev_add]; exact lt_add_of_pos_right _ (pos' vx.add.2.1 (isOT_tail vx.1).1)
    obtain ⟨s, a1, a2, a3, a4⟩ := ih ⟨u, vx.add.1⟩ ((hP _ hx).2 ⟨u, vx.add.1⟩ ho.1 lu) (by simp at hn ⊢; omega)
    exact ⟨s, a1, a2, a3.trans (le_of_lt lu), fun s' h l => add_lt_reg vx s'.2 (StS_St0 h) (a4 s' h l)⟩
  rcases ap_shape az with ⟨b, g, rfl⟩ | sz
  · have ho := ho.resolve_left (fun h => lt_irrefl _ h.2)
    have l1 : ev b < ev (T.phi b g) := by
      refine lt_of_le_of_ne (by rw [ev_phi]; exact left_le_veblen _ _) (fun e => ?_)
      have := congrArg sizeOf (ev_inj' vx.phi.1 vx e); simp at this; omega
    have l2 : ev g < ev (T.phi b g) := by
      refine lt_of_le_of_ne (by rw [ev_phi]; exact right_le_veblen _ _) (fun e => ?_)
      have := congrArg sizeOf (ev_inj' vx.phi.2 vx e); simp at this
    obtain ⟨s, a1, a2, a3, a4⟩ := ih ⟨b, vx.phi.1⟩ ((hP _ hx).2 ⟨b, vx.phi.1⟩ ho.1 l1) (by simp at hn ⊢; omega)
    obtain ⟨t, b1, b2, b3, b4⟩ := ih ⟨g, vx.phi.2⟩ ((hP _ hx).2 ⟨g, vx.phi.2⟩ ho.2 l2) (by simp at hn ⊢; omega)
    refine ⟨max s t, ?_, ?_, max_le (a3.trans (le_of_lt l1)) (b3.trans (le_of_lt l2)), fun s' h l => ?_⟩
    · rcases max_choice s t with e | e <;> rw [e] <;> assumption
    · rcases max_choice s t with e | e <;> rw [e] <;> assumption
    · show ev (T.phi b g) < _
      rw [ev_phi]
      exact ((St0_crt s'.2 (StS_St0 h)).2 _ (a4 s' h ((le_max_left _ _).trans_lt l)) _ (b4 s' h ((le_max_right _ _).trans_lt l))).2
  rcases sc_shape vx.1 w sz with rfl | rfl | ⟨k, t, rfl, tO, ok⟩ | ⟨b, rfl, -⟩ | ⟨b, rfl, -⟩ | ⟨p, y, b, rfl, p1, p2, k, t, tp, -⟩
  · exact low (fun s' h => Om_lt_StS s'.2 h)
  · exact absurd (Or.inl rfl) hs
  · have ki : k < i := by
      by_contra hc; exact hs (Or.inr (Or.inr (Or.inl ⟨w, k, t, rfl, by omega⟩)))
    have ho := ho.resolve_left (fun h => lt_irrefl _ h.2)
    have lt' : ev t < ev (T.dag k t) := by rw [ev_dag w]; exact lt_dg _ _
    obtain ⟨s, a1, a2, a3, a4⟩ := ih ⟨t, vx.dag.1⟩ ((hP _ hx).2 ⟨t, vx.dag.1⟩ ho.2 lt') (by simp at hn ⊢; omega)
    refine ⟨s, a1, a2, a3.trans (le_of_lt lt'), fun s' h l => ?_⟩
    show ev (T.dag k t) < _
    rw [ev_dag w]
    have tI := (ev_okd (vb _) t tO w le_rfl ok).2.1
    exact (dg_lt (dg_StL tI) ki (lt_dg _ _)).trans_le (dg_le_StS le_rfl s'.2 h (a4 s' h l))
  · refine low (fun s' h => tv_lt.2 (lt_trans (b := ev .Om) ?_ (Om_lt_StS s'.2 h)))
    show ev (T.psi .Om .zero b) < _
    rw [ev_psiOm, ev_Om]; exact (psiOm_spec _).1
  · exact absurd (Or.inr (Or.inl ⟨_, _, rfl⟩)) hs
  · have ki : k ≤ i := by
      by_contra hc; exact hs (Or.inr (Or.inr (Or.inr ⟨w, p, y, b, k, t, rfl, tp, by omega⟩)))
    have ho := ho.resolve_left (fun h => lt_irrefl _ h.2)
    obtain ⟨q1, q2⟩ := chain_pos (vb _) p y b k t vx.1 w le_rfl tp
    obtain ⟨vt, -, -, -⟩ := V_top vx.psi.1 w tp
    have ht := reach_top hP p _ hx vx.psi.1 ho.2.1 w k t tp vt q1
    obtain ⟨s, a1, a2, a3, a4⟩ := ih _ ht (by have := size_top' tp; simp at hn ⊢; omega)
    exact ⟨s, a1, a2, a3.trans (le_of_lt q1), fun s' h l => q2.trans_le (dg_le_StS ki s'.2 h (a4 s' h l))⟩
end Fl

/-- (78) for i = N at β, from: the N-stable term below β, if it is in 𝒢^Y, is in Y. -/
theorem e78 {Y : Set (TV N col)} (hY : (TF N col h1).DN Y) (z0 : t0 N col ∈ Y) {i : ℕ} (hi : i + 1 = N) {b : TV N col}
    (h : ∀ s : TV N col, StS i s.1 → s ≤ b → s ∈ (TF N col h1).G Y → s ∈ Y) :
    Agr ((TF N col h1).d (i + 1) b) ((TF N col h1).Wi (i + 1) b Y) Y := by
  by_cases hy : ∃ y ∈ Y, y ∉ (TF N col h1).m (i + 1) b
  · obtain ⟨y, y1, y2⟩ := hy
    exact DF.lemma710' hY y1 (le_of_eq hi) y2 (fun h => absurd h (by show ¬ i + 1 < N; omega))
  push Not at hy
  intro x hx
  refine ⟨fun hw => ?_, fun hxY => ((DF.Wi_D hY.1 hY.2.1).2.2.1 x (hy x hxY)).2 hxY⟩
  rw [DF.Wi_succ] at hw
  obtain ⟨P, xP, hP⟩ := hw
  by_cases xm : x ∈ (TF N col h1).m (i + 1) b
  · exact (hP.2.2.1 x xm).1 xP
  exfalso
  have gP := DF.D_Gd (DF.Cl_m i b).1 hP hY
  have z0P : t0 N col ∈ P := (hP.2.2.1 _ (hy _ z0)).2 z0
  obtain ⟨s, sP, s1, s2, s3⟩ := floor gP z0P i _ x xP le_rfl
  have sm : s ∉ (TF N col h1).m (i + 1) b := by
    rintro ⟨s', h1', h2', h3'⟩
    exact xm ⟨s', h1', h2', s3 s' h1' h3'⟩
  rcases s1 with s1 | s1
  · have : s = t0 N col := TV.ext s1
    rw [this] at sm; exact sm (hy _ z0)
  have sb : s ≤ b := by
    by_contra hc; push Not at hc
    exact absurd (hx s s1 hc) (not_lt.2 s2)
  have ag : Agr (Set.Iio s) P Y := fun y hy' => hP.2.2.1 y ⟨s, s1, sb, hy'⟩
  have e : (TF N col h1).C s P = (TF N col h1).C s Y := (TF N col h1).loc ag
  have g := gP s sP
  rw [e] at g
  exact sm (hy _ (h s s1 sb ⟨hP.1 s sP, g.1, fun y hy' l => (ag y l).1 (g.2 y hy' l)⟩))


/-! ### Lemma 7.29 -/
/-- The normal-form conditions of ψ_p^n(c): its components are in the hull C_c(ψ_p^n(c)). -/
theorem klt_hull' {δ x a : T} (hx : isOT x = true) (hδ : isOT δ = true) (ha : isOT a = true) (hD : TD (ev δ)) :
    Klt δ x a = true ↔ Hull (B * ev a) (ev δ) (ev x) := by
  set M := sizeOf x + sizeOf δ + sizeOf a with hM
  exact klt_iff (vb M) (hl M) (inner (vb M) (hl M) (M + 1 + M)) hx hδ ha (by omega) (by omega) (by omega) (by omega) (by omega) hD
/-- In C^a(X), a term all of whose strongly critical components are in X ∪ {𝕀} is in C^𝕀(X).
    Components of c in ψ_𝕀(c) are < ψ_𝕀(c). -/
theorem K_comp {X : Set (TV N col)} (hX : (TF N col h1).DN X) {c n : T} (v : V N col (.psi .I n c)) {a : TV N col}
    (h : ∀ z : TV N col, isSC z.1 = true → z ∈ CC a X → ev z.1 < ev (.psi .I n c) → sizeOf z.1 < sizeOf (T.psi .I n c) → z ∈ X) :
    ∀ x : T, ∀ vx : V N col x, Klt (.psi .I n c) x c = true → sizeOf x ≤ sizeOf c → (⟨x, vx⟩ : TV N col) ∈ CC a X →
      (⟨x, vx⟩ : TV N col) ∈ CC (tI N col) X := by
  have hD : TD (ev (.psi .I n c)) := TD_sc (vb _) v.1 le_rfl rfl rfl
  intro x
  have sc : ∀ vx : V N col x, isSC x = true → x ≠ .I → Klt (.psi .I n c) x c = true → sizeOf x ≤ sizeOf c → (⟨x, vx⟩ : TV N col) ∈ CC a X →
      (⟨x, vx⟩ : TV N col) ∈ CC (tI N col) X := by
    intro vx s hI hk hs hc
    refine K_of_mem hX (h ⟨x, vx⟩ s hc ?_ (by simp; omega))
    have hh := (klt_hull' vx.1 v.1 v.psi.2.2.1 hD).1 hk
    have xI : ev x < II := by
      refine lt_II_of vx.1 ?_
      cases x <;> simp_all [isSC, hasI]
    rw [ev_psiI] at hh ⊢
    exact (psiI_spec _).2.2 _ hh xI
  induction x with
  | zero | Om | I => intros; exact trivial
  | add x y i1 i2 =>
    intro vx hk hs hc
    rcases hc with hc | hc
    · exact K_of_mem hX ((mem_imv (⟨_, vx⟩ : TV N col)).1 hc.1)
    · rw [Klt.eq_def] at hk; simp only [Bool.and_eq_true] at hk
      simp only [T.add.sizeOf_spec] at hs
      have s1 : ∀ {u : T} {vx : V N col u}, isSC u = true → u ≠ .I → Klt (.psi .I n c) u c = true → sizeOf u ≤ sizeOf c →
          (⟨u, vx⟩ : TV N col) ∈ CC a X → (⟨u, vx⟩ : TV N col) ∈ CC (tI N col) X := by
        intro u vx s hI hk hs hc
        refine K_of_mem hX (h ⟨u, vx⟩ s hc ?_ (by simp; omega))
        have hh := (klt_hull' vx.1 v.1 v.psi.2.2.1 hD).1 hk
        have xI : ev u < II := lt_II_of vx.1 (by cases u <;> simp_all [isSC, hasI])
        rw [ev_psiI] at hh ⊢
        exact (psiI_spec _).2.2 _ hh xI
      exact Or.inr ⟨i1 (fun vx s a b c d => s1 s a b c d) vx.add.1 hk.1 (by omega) hc.1,
        i2 (fun vx s a b c d => s1 s a b c d) vx.add.2 hk.2 (by omega) hc.2⟩
  | phi x y i1 i2 =>
    intro vx hk hs hc
    rcases hc with hc | hc
    · exact K_of_mem hX ((mem_imv (⟨_, vx⟩ : TV N col)).1 hc.1)
    · rw [Klt.eq_def] at hk; simp only [Bool.and_eq_true] at hk
      simp only [T.phi.sizeOf_spec] at hs
      have s1 : ∀ {u : T} {vx : V N col u}, isSC u = true → u ≠ .I → Klt (.psi .I n c) u c = true → sizeOf u ≤ sizeOf c →
          (⟨u, vx⟩ : TV N col) ∈ CC a X → (⟨u, vx⟩ : TV N col) ∈ CC (tI N col) X := by
        intro u vx s hI hk hs hc
        refine K_of_mem hX (h ⟨u, vx⟩ s hc ?_ (by simp; omega))
        have hh := (klt_hull' vx.1 v.1 v.psi.2.2.1 hD).1 hk
        have xI : ev u < II := lt_II_of vx.1 (by cases u <;> simp_all [isSC, hasI])
        rw [ev_psiI] at hh ⊢
        exact (psiI_spec _).2.2 _ hh xI
      exact Or.inr ⟨i1 (fun vx s a b c d => s1 s a b c d) vx.phi.1 hk.1 (by omega) hc.1,
        i2 (fun vx s a b c d => s1 s a b c d) vx.phi.2 hk.2 (by omega) hc.2⟩
  | _ => intro vx; exact sc vx rfl (by simp)
theorem psiI_own {c n : T} (v : isOT (.psi .I n c) = true) : Klt (.psi .I n c) c c = true := by
  have o := isOT_psi_sub v
  refine (klt_hull' o.2.2 v o.2.2 (TD_sc (vb _) v le_rfl rfl rfl)).2 ?_
  exact (psi_own (vb _) v rfl le_rfl).2.1
theorem psiI_mono {a c : O} (h : psiI c < psiI a) (ha : Hull (B * a) (psiI a) a) : c < a := by
  by_contra hc; push Not at hc
  rcases hc.eq_or_lt with e | e
  · rw [e] at h; exact lt_irrefl _ h
  · -- a < c, ψ_𝕀(c) < ψ_𝕀(a): ψ_𝕀(c) satisfies the condition defining ψ_𝕀(a)
    refine absurd h (not_lt.2 (csInf_le' (Or.inr ⟨(psiI_spec c).2.1, fun x hx xI => (psiI_spec c).2.2 x (Hull_mono (B_lt.2 e).le le_rfl hx) xI⟩)))
/-- z = ψ_p(c) < ψ_𝕀(a), p < 𝕀 ⇒ p < ψ_𝕀(a). -/
theorem psi_gapI {p n c n' a : T} (v : V N col (.psi p n c)) (va : V N col (.psi .I n' a)) (hp : p ≠ .I)
    (l : ev (.psi p n c) < ev (.psi .I n' a)) : ev p < ev (.psi .I n' a) := by
  by_cases w : wd p = .zero
  · rcases isOT_psi v.1 w with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨p1, p2, j, s, tp, _⟩
    · rw [ev_Om, ev_psiI]; exact Om_lt_psiI _
    · exact absurd rfl hp
    · obtain ⟨q1, q2⟩ := chain_pos (vb _) p n c j s v.1 w le_rfl tp
      rw [ev_psiI] at l ⊢
      exact (le_top v.psi.1 w tp).trans_lt ((psiI_spec _).2.1.2 j _ (q1.trans l))
  · exact (wd_iff v.psi.1 w va rfl rfl).1 ((wd_iff v (show wd (.psi p n c) ≠ .zero from w) va rfl rfl).2 l)

/-- **Lemma 7.29**: ψ_𝕀(a) ∈ 𝒲_{N+1} for a ∈ C^𝕀(𝒲_{N+1}). -/
theorem lemma729 {a : TV N col} (ha : a ∈ CC (tI N col) (TF N col h1).WN1) : ∀ n, ∀ v : V N col (.psi .I n a.1), (⟨_, v⟩ : TV N col) ∈ (TF N col h1).WN1 := by
  have hX : (TF N col h1).DN (TF N col h1).WN1 := DF.WN1_DN
  have z0 : t0 N col ∈ (TF N col h1).WN1 := zero_mem
  have hO : (⟨.Om, V_Om⟩ : TV N col) ∈ (TF N col h1).WN1 := Om_mem
  obtain ⟨-, ac⟩ := prop713 hX z0 hO ha
  induction ac with
  | intro a _ ih =>
  intro n v
  have hzero : ∀ {n c : T}, V N col (.psi .I n c) → n = .zero := by
    intro n c v; rcases isOT_psi v.1 rfl with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h, _⟩
    · cases h
    · exact h
    · exact absurd rfl h
  have ηI : (⟨_, v⟩ : TV N col) < tI N col := by show ev (T.psi .I n a.1) < ev .I; rw [ev_psiI, ev_I]; exact (psiI_spec _).1
  have ownA : Hull (B * ev a.1) (psiI (ev a.1)) (ev a.1) := by
    have := (psi_own (vb _) v.1 rfl le_rfl).2.1; rwa [ev_psiI] at this
  have ltA : ∀ {m c : T}, ev (T.psi .I m c) < ev (T.psi .I n a.1) → ev c < ev a.1 := by
    intro m c l; rw [ev_psiI, ev_psiI] at l; exact psiI_mono l ownA
  have stS : ∀ i, StS i (T.psi .I n a.1) := fun i => Or.inr (Or.inl ⟨_, _, rfl⟩)
  refine DF.lemma716' hX ⟨ηI, ?_, ?_⟩ ?_ ?_ ?_
  · refine Or.inr ⟨ηI, trivial, ?_, DF.C_anti hX ηI.le ha⟩
    have e := hzero v; subst e; exact trivial
  · refine closed_ind hX z0 (fun z sz hz l LIH => ?_)
    obtain ⟨z, vz⟩ := z
    cases z with
    | zero | add _ _ | phi _ _ => cases sz
    | Om => exact hO
    | I => exact absurd (lt_trans l ηI) (lt_irrefl _)
    | psi p m c =>
      rcases hz with q | q
      · exact (mem_imv (⟨_, vz⟩ : TV N col)).1 q.1
      · by_cases hp : p = .I
        · subst hp
          have cK := K_comp hX vz (a := ⟨_, v⟩) (fun z _ hz l1 hs => LIH z hs hz (tv_lt.2 (lt_trans l1 l))) c vz.psi.2.2 (psiI_own vz.1) le_rfl q.2.2.2
          exact ih ⟨c, vz.psi.2.2⟩ ⟨ltA (m := m) l, cK⟩ cK m vz
        · exact absurd (psi_gapI vz v hp l) (lt_asymm q.1)
    | dag i t | Ib t | dc i t u =>
      rcases hz with q | q
      · exact (mem_imv (⟨_, vz⟩ : TV N col)).1 q.1
      · exact absurd l (not_lt.2 q.1)
  · intro b hb h
    exact absurd ⟨⟨_, v⟩, stS 0, le_rfl, hb⟩ h
  · intro b hb _ e
    have : (⟨_, v⟩ : TV N col) ∈ (TF N col h1).d 0 b := e ▸ DF.lt_d _ 0 _
    exact absurd (this ⟨_, v⟩ (StS_St0 (stS 0)) hb) (lt_irrefl _)
  · rintro i hi hiN b h2 ⟨s0, hs0, sl, bs⟩
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hb : b < ⟨_, v⟩ := bs.trans_le sl
    have iN : i + 1 = N := by
      by_contra hc
      have hiN' : i + 1 ≤ N := hiN
      exact h2 (show i + 1 < N by omega) ⟨⟨_, v⟩, stS _, le_rfl, hb⟩
    refine e78 hX z0 iN (fun s hs sb hG => ?_)
    have sη : s < ⟨_, v⟩ := sb.trans_lt hb
    obtain ⟨s, vs⟩ := s
    obtain ⟨sI, sC, sL⟩ := hG
    rcases hs with rfl | ⟨m, c, rfl⟩ | ⟨w, j, t, rfl, -⟩ | ⟨w, p, m, c, j, t, rfl, tp, ij⟩
    · exact absurd sI (lt_irrefl _)
    · rcases sC with q | q
      · exact absurd q.2 (lt_irrefl _)
      · have cK := K_comp hX vs (a := ⟨_, vs⟩) (fun z _ hz l1 hs => sL z hz l1) c vs.psi.2.2 (psiI_own vs.1) le_rfl q.2.2.2
        exact ih ⟨c, vs.psi.2.2⟩ ⟨ltA (m := m) sη, cK⟩ cK m vs
    · rcases sC with q | q
      · exact absurd q.2 (lt_irrefl _)
      · have lt' : ev t < ev (T.dag j t) := by rw [ev_dag w]; exact lt_dg _ _
        exact lemma720 (S := ⟨t, vs.dag.1⟩) (sL ⟨t, vs.dag.1⟩ q.2 lt') w vs
    · have := (V_top vs.psi.1 w tp).2.1; omega
#print axioms lemma729
end Z2Consistency.Dist
