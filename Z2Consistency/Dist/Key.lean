/-
  Dist/Key.lean
  =============
  `key`: if η ∈ 𝒢^𝒲 (𝒲 = 𝒲_{N+1}) and all smaller elements of 𝒢^𝒲 are in 𝒲, then η ∈ 𝒲.
  This replaces Lemma 7.26; the sets R(η) of Def. 6.12 are not needed.
-/
import Z2Consistency.Dist.PsiI

namespace Z2Consistency.Dist
set_option linter.all false
open Ordinal Z2Consistency.F4 Z2Consistency.F4.Sem
open Z2Consistency.F3.Sem (Crt)
open Z2Consistency.Sem (O zero_lt_II Om Om_lt_II II)
variable [H : HasLC] {N : ℕ} {col : Bool} {h1 : 1 ≤ N}

/-- The hull C_c(z) of z = ψ_p^n(c). -/
def Hz (p n c x : T) : Prop := Klt (.psi p n c) x c = true
theorem Hz_iff_un {p n c x : T} (v : V N col (.psi p n c)) (vx : V N col x) (w : wd p = .zero) :
    Hz p n c x ↔ Hull (B * ev c) (ev (.psi p n c)) (ev x) :=
  klt_hull' vx.1 v.1 v.psi.2.2.1 (TD_sc (vb _) v.1 le_rfl rfl w)
/-- Closure: x ∈ C_e(ψ_p^n(c)), e ≤ c, x < p ⇒ x < ψ_p^n(c), for uncollapsed p. -/
theorem hull_lt {p n c : T} (v : V N col (.psi p n c)) (w : wd p = .zero) {x e : O} (he : e ≤ ev c)
    (h : Hull (B * e) (ev (.psi p n c)) x) (l : x < ev p) : x < ev (.psi p n c) := by
  refine (psi_facts (vb _) v.1 w le_rfl).2 x (Hull_mono ?_ le_rfl h) l
  exact (B_le he).trans (B_le_ix _ _)
theorem Hz_lt {p n c x : T} (v : V N col (.psi p n c)) (vx : V N col x) (w : wd p = .zero) (h : Hz p n c x) (l : ev x < ev p) :
    ev x < ev (.psi p n c) := hull_lt v w le_rfl ((Hz_iff_un v vx w).1 h) l
theorem Hz_own {p n c : T} (v : V N col (.psi p n c)) (w : wd p = .zero) : Hz p n c p ∧ Hz p n c n ∧ Hz p n c c := by
  obtain ⟨a, b, d⟩ := psi_own (vb _) v.1 w le_rfl
  exact ⟨(Hz_iff_un v v.psi.1 w).2 a, (Hz_iff_un v v.psi.2.1 w).2 d, (Hz_iff_un v v.psi.2.2 w).2 b⟩
theorem ltAP_ltSC {a b : T} (ha : isSC a = true) (hb : isSC b = true) : lt a b = ltSC a b := by
  rw [lt_eq_ltAP (sc_ap ha) (sc_ap hb), ltAP.eq_def]
  cases a <;> first | (cases ha; done) | (cases b <;> first | (cases hb; done) | rfl)
/-- ψ_p^m(c) < p, also for collapsed terms. -/
theorem psi_lt : ∀ n : ℕ, ∀ p m c : T, sizeOf (T.psi p m c) ≤ n → isOT (.psi p m c) = true → ev (.psi p m c) < ev p := by
  intro n
  induction n with
  | zero => intro p m c h; have := sizeOf_pos (.psi p m c); omega
  | succ n ih =>
    intro p m c hn v
    have vp := (isOT_psi_sub v).1
    by_cases w : wd p = .zero
    · exact (psi_facts (vb _) v w le_rfl).1
    · have w' : wd (.psi p m c) ≠ .zero := w
      have C := isOT_coll v w'
      have Cp := isOT_coll vp w
      have ne : T.psi p m c ≠ wd p := by
        intro e; have := (size_wd p).resolve_left w; rw [← e] at this; simp at this; omega
      have hs := size_un_lt w' _ rfl
      have eu : un (wd p) (top (wd p)) (.psi p m c) =
          .psi (un (wd p) (top (wd p)) p) (un (wd p) (top (wd p)) m) (un (wd p) (top (wd p)) c) := by
        simp only [un, ne, if_false, if_true]
      have b1 : isOT (un (wd p) (top (wd p)) (.psi p m c)) = true := C.bO
      have hs' : sizeOf (un (wd p) (top (wd p)) (.psi p m c)) < sizeOf (T.psi p m c) := hs
      rw [eu] at b1 hs'
      have k := ih _ _ _ (by omega) b1
      refine (good v vp).1.1 ?_
      have np : T.psi p m c ≠ p := by intro e; have := congrArg sizeOf e; simp at this; omega
      rw [ltAP_ltSC rfl (isSC_sub v), ltSC_same w' (show wd p = wd (T.psi p m c) from rfl) np]
      show lt (un (wd p) (top (wd p)) (.psi p m c)) (un (wd p) (top (wd p)) p) = true
      rw [eu]; exact (good b1 Cp.bO).1.2 k

section
variable {Y : Set (TV N col)} (hY : (TF N col h1).DN Y)
include hY
theorem mem_C' {y b : TV N col} (hy : y ∈ Y) : y ∈ CC b Y := by
  rcases lt_or_ge y b with l | l
  · exact InC_sub ((mem_imv y).2 hy) l
  · exact DF.C_anti hY l (DF.mem_C hY hy).1

/-- Transfer from C^a(Y) to C^b(Y) in the hull of z = ψ_p^n(c), b < p (cf. Prop. 7.25). -/
theorem trans {p n c : T} (v : V N col (.psi p n c)) (w : wd p = .zero) {a b : TV N col} (hb : ev b.1 < ev p)
    (small : ∀ y : TV N col, y ∈ CC a Y → ev y.1 < ev (.psi p n c) → sizeOf y.1 < sizeOf (T.psi p n c) → y ∈ Y) :
    ∀ y : T, ∀ vy : V N col y, Hz p n c y → sizeOf y < sizeOf (T.psi p n c) → InC (imv Y) a.1 y → InC (imv Y) b.1 y := by
  intro y
  have mem : ∀ {y : T} (vy : V N col y), y ∈ imv Y → InC (imv Y) b.1 y := fun vy h => mem_C' hY ((mem_imv (⟨_, vy⟩ : TV N col)).1 h)
  have ge : ∀ {y : T} (vy : V N col y), Hz p n c y → ¬ ev y < ev (.psi p n c) → ev p ≤ ev y := by
    intro y vy h hc; by_contra hh; push Not at hh; exact hc (Hz_lt v vy w h hh)
  induction y with
  | zero | Om | I => intros; exact trivial
  | add x y i1 i2 =>
    intro vy hz hs hc
    simp only [T.add.sizeOf_spec] at hs
    rcases hc with hc | hc
    · exact mem vy hc.1
    · unfold Hz at hz; rw [Klt.eq_def] at hz; simp only [Bool.and_eq_true] at hz
      exact Or.inr ⟨i1 vy.add.1 hz.1 (by omega) hc.1, i2 vy.add.2 hz.2 (by omega) hc.2⟩
  | phi x y i1 i2 =>
    intro vy hz hs hc
    simp only [T.phi.sizeOf_spec] at hs
    rcases hc with hc | hc
    · exact mem vy hc.1
    · unfold Hz at hz; rw [Klt.eq_def] at hz; simp only [Bool.and_eq_true] at hz
      exact Or.inr ⟨i1 vy.phi.1 hz.1 (by omega) hc.1, i2 vy.phi.2 hz.2 (by omega) hc.2⟩
  | psi q m e i1 i2 i3 =>
    intro vy hz hs hc
    by_cases l : ev (T.psi q m e) < ev (.psi p n c)
    · exact mem_C' hY (small ⟨_, vy⟩ hc l hs)
    rcases hc with hc | hc
    · exact mem vy hc.1
    · have g := ge vy hz l
      have l' : ¬ lt (T.psi q m e) (.psi p n c) = true := fun h => l ((good vy.1 v.1).1.1 h)
      unfold Hz at hz; rw [Klt.eq_def] at hz; simp only [Bool.and_eq_true, Bool.or_eq_true, l', Bool.false_eq_true, false_or] at hz
      simp only [T.psi.sizeOf_spec] at hs i1 i2 i3
      exact Or.inr ⟨hb.trans_le (g.trans (psi_lt _ _ _ _ le_rfl vy.1).le), i1 vy.psi.1 hz.1.1.2 (by omega) hc.2.1,
        i2 vy.psi.2.1 hz.2 (by omega) hc.2.2.1, i3 vy.psi.2.2 hz.1.2 (by omega) hc.2.2.2⟩
  | dag i t i1 =>
    intro vy hz hs hc
    by_cases l : ev (T.dag i t) < ev (.psi p n c)
    · exact mem_C' hY (small ⟨_, vy⟩ hc l hs)
    rcases hc with hc | hc
    · exact mem vy hc.1
    · have g := ge vy hz l
      have l' : ¬ lt (T.dag i t) (.psi p n c) = true := fun h => l ((good vy.1 v.1).1.1 h)
      unfold Hz at hz; rw [Klt.eq_def] at hz; simp only [Bool.or_eq_true, l', Bool.false_eq_true, false_or] at hz
      simp only [T.dag.sizeOf_spec] at hs
      exact Or.inr ⟨(hb.trans_le g).le, i1 vy.dag.1 hz (by omega) hc.2⟩
  | Ib t i1 =>
    intro vy hz hs hc
    by_cases l : ev (T.Ib t) < ev (.psi p n c)
    · exact mem_C' hY (small ⟨_, vy⟩ hc l hs)
    rcases hc with hc | hc
    · exact mem vy hc.1
    · have g := ge vy hz l
      have l' : ¬ lt (T.Ib t) (.psi p n c) = true := fun h => l ((good vy.1 v.1).1.1 h)
      unfold Hz at hz; rw [Klt.eq_def] at hz; simp only [Bool.or_eq_true, l', Bool.false_eq_true, false_or] at hz
      simp only [T.Ib.sizeOf_spec] at hs
      exact Or.inr ⟨(hb.trans_le g).le, i1 vy.Ib hz (by omega) hc.2⟩
  | dc i r t i1 i2 =>
    intro vy hz hs hc
    by_cases l : ev (T.dc i r t) < ev (.psi p n c)
    · exact mem_C' hY (small ⟨_, vy⟩ hc l hs)
    rcases hc with hc | hc
    · exact mem vy hc.1
    · have g := ge vy hz l
      have l' : ¬ lt (T.dc i r t) (.psi p n c) = true := fun h => l ((good vy.1 v.1).1.1 h)
      unfold Hz at hz; rw [Klt.eq_def] at hz; simp only [Bool.or_eq_true, Bool.and_eq_true, l', Bool.false_eq_true, false_or] at hz
      simp only [T.dc.sizeOf_spec] at hs
      exact Or.inr ⟨(hb.trans_le g).le, i1 vy.dc.1 hz.1 (by omega) hc.2.1, i2 vy.dc.2 hz.2 (by omega) hc.2.2⟩

/-- The comparison step in the proof of (86): if x = ψ_κ^g(e) ∈ C^b(Y), all y ∈ Y below x are < z = ψ_p^n(c), e < c, then the
    components of x are in the hull of z. -/
theorem compare {κ g e p n c : T} (vx : V N col (.psi κ g e)) (v : V N col (.psi p n c)) (w : wd p = .zero) {b : TV N col} (hec : ev e < ev c)
    (MIH : ∀ y : TV N col, y ∈ CC b Y → ev y.1 < ev (.psi κ g e) → y ∈ Y)
    (A : ∀ y ∈ Y, y < b → ev y.1 < ev (.psi κ g e))
    (D : ∀ y ∈ Y, ev y.1 < ev (.psi κ g e) → ev y.1 < ev (.psi p n c)) :
    ∀ y : T, ∀ vy : V N col y, Hz κ g e y → InC (imv Y) b.1 y → Hz p n c y := by
  intro y
  have lo : ∀ {y : T} (vy : V N col y), InC (imv Y) b.1 y → ev y < ev (.psi κ g e) → Hz p n c y := fun vy h l =>
    (Hz_iff_un v vy w).2 (by rw [Hull_eq]; exact Gen.base (D ⟨_, vy⟩ (MIH ⟨_, vy⟩ h l) l))
  have no : ∀ {y : T} (vy : V N col y), ¬ ev y < ev (.psi κ g e) → ¬ (y ∈ imv Y ∧ ev y < ev b.1) := fun vy h h' =>
    h (A ⟨_, vy⟩ ((mem_imv (⟨_, vy⟩ : TV N col)).1 h'.1) h'.2)
  induction y with
  | zero | Om | I => intros; unfold Hz; rw [Klt.eq_def]
  | add x y i1 i2 =>
    intro vy hz hc
    by_cases l : ev (T.add x y) < ev (.psi κ g e)
    · exact lo vy hc l
    have hc := hc.resolve_left (no vy l)
    unfold Hz at hz ⊢; rw [Klt.eq_def] at hz ⊢; simp only [Bool.and_eq_true] at hz ⊢
    exact ⟨i1 vy.add.1 hz.1 hc.1, i2 vy.add.2 hz.2 hc.2⟩
  | phi x y i1 i2 =>
    intro vy hz hc
    by_cases l : ev (T.phi x y) < ev (.psi κ g e)
    · exact lo vy hc l
    have hc := hc.resolve_left (no vy l)
    unfold Hz at hz ⊢; rw [Klt.eq_def] at hz ⊢; simp only [Bool.and_eq_true] at hz ⊢
    exact ⟨i1 vy.phi.1 hz.1 hc.1, i2 vy.phi.2 hz.2 hc.2⟩
  | psi q m h i1 i2 i3 =>
    intro vy hz hc
    by_cases l : ev (T.psi q m h) < ev (.psi κ g e)
    · exact lo vy hc l
    have hc := hc.resolve_left (no vy l)
    have l' : ¬ lt (T.psi q m h) (.psi κ g e) = true := fun h' => l ((good vy.1 vx.1).1.1 h')
    unfold Hz at hz ⊢; rw [Klt.eq_def] at hz ⊢; simp only [Bool.and_eq_true, Bool.or_eq_true, l', Bool.false_eq_true, false_or] at hz ⊢
    refine Or.inr ⟨⟨⟨?_, i1 vy.psi.1 hz.1.1.2 hc.2.1⟩, i3 vy.psi.2.2 hz.1.2 hc.2.2.2⟩, i2 vy.psi.2.1 hz.2 hc.2.2.1⟩
    exact (good vy.psi.2.2.1 v.psi.2.2.1).1.2 (((good vy.psi.2.2.1 vx.psi.2.2.1).1.1 hz.1.1.1).trans hec)
  | dag i t i1 =>
    intro vy hz hc
    by_cases l : ev (T.dag i t) < ev (.psi κ g e)
    · exact lo vy hc l
    have hc := hc.resolve_left (no vy l)
    have l' : ¬ lt (T.dag i t) (.psi κ g e) = true := fun h' => l ((good vy.1 vx.1).1.1 h')
    unfold Hz at hz ⊢; rw [Klt.eq_def] at hz ⊢; simp only [Bool.or_eq_true, l', Bool.false_eq_true, false_or] at hz ⊢
    exact Or.inr (i1 vy.dag.1 hz hc.2)
  | Ib t i1 =>
    intro vy hz hc
    by_cases l : ev (T.Ib t) < ev (.psi κ g e)
    · exact lo vy hc l
    have hc := hc.resolve_left (no vy l)
    have l' : ¬ lt (T.Ib t) (.psi κ g e) = true := fun h' => l ((good vy.1 vx.1).1.1 h')
    unfold Hz at hz ⊢; rw [Klt.eq_def] at hz ⊢; simp only [Bool.or_eq_true, l', Bool.false_eq_true, false_or] at hz ⊢
    exact Or.inr (i1 vy.Ib hz hc.2)
  | dc i r t i1 i2 =>
    intro vy hz hc
    by_cases l : ev (T.dc i r t) < ev (.psi κ g e)
    · exact lo vy hc l
    have hc := hc.resolve_left (no vy l)
    have l' : ¬ lt (T.dc i r t) (.psi κ g e) = true := fun h' => l ((good vy.1 vx.1).1.1 h')
    unfold Hz at hz ⊢; rw [Klt.eq_def] at hz ⊢; simp only [Bool.or_eq_true, Bool.and_eq_true, l', Bool.false_eq_true, false_or] at hz ⊢
    exact Or.inr ⟨i1 vy.dc.1 hz.1 hc.2.1, i2 vy.dc.2 hz.2 hc.2.2⟩

/-- **(85), (86)**: x = ψ_κ^g(e) ∈ C^b(Y) ∩ b^{†0} with C^b(Y) ∩ x ⊂ Y is in 𝒢^Y. -/
theorem G_of (z0 : t0 N col ∈ Y) (zO : (⟨.Om, V_Om⟩ : TV N col) ∈ Y) {κ g e : T} (vx : V N col (.psi κ g e)) (wx : wd κ = .zero) {b : TV N col}
    (hx : (⟨_, vx⟩ : TV N col) ∈ CC b Y) (hd : (⟨_, vx⟩ : TV N col) ∈ (TF N col h1).d 0 b)
    (MIH : ∀ y : TV N col, y ∈ CC b Y → y < ⟨_, vx⟩ → y ∈ Y) (A : ∀ y ∈ Y, y < b → y < ⟨_, vx⟩) :
    (⟨_, vx⟩ : TV N col) ∈ (TF N col h1).G Y := by
  rcases id hx with hl | hr
  · exact DF.prop715 hY ((mem_imv (⟨_, vx⟩ : TV N col)).1 hl.1)
  set X : TV N col := ⟨_, vx⟩ with hX
  have lκ : ev X.1 < ev κ := psi_lt _ _ _ _ le_rfl vx.1
  have κI : κ = .I ∨ κ ≠ .I := em _
  have XI : X < tI N col := lt_of_lt_of_le (show ev X.1 < ev κ from lκ) (le_I_of_sc (N := N) (col := col) (z := ⟨κ, vx.psi.1⟩) (isSC_sub vx.1))
  have sub : ∀ y : TV N col, y ∈ CC b Y → y ∈ CC X Y := by
    intro y hy
    rcases le_or_gt X b with l | l
    · exact DF.C_anti hY l hy
    · exact (TF N col h1).cut2 (l.trans XI) (fun _ hb => MIH b hb l) l.le (fun s hs h => hd s hs h) hy
  refine ⟨XI, Or.inr ⟨lκ, sub ⟨κ, vx.psi.1⟩ hr.2.1, sub ⟨g, vx.psi.2.1⟩ hr.2.2.1, sub ⟨e, vx.psi.2.2⟩ hr.2.2.2⟩, ?_⟩
  refine closed_ind hY z0 (fun z sz hz l LIH => ?_)
  obtain ⟨z, vz⟩ := z
  cases z with
  | zero | add _ _ | phi _ _ => cases sz
  | Om => exact zO
  | I => exact absurd (lt_trans l XI) (lt_irrefl _)
  | dag i t | Ib t | dc i t u =>
    rcases hz with q | q
    · exact (mem_imv (⟨_, vz⟩ : TV N col)).1 q.1
    · exact absurd l (not_lt.2 q.1)
  | psi p n c =>
    rcases id hz with q | q
    · exact (mem_imv (⟨_, vz⟩ : TV N col)).1 q.1
    have wp : wd p = .zero := by
      by_contra w
      exact absurd ((wd_iff vz.psi.1 w vx rfl wx).1 ((wd_iff vz (show wd (.psi p n c) ≠ .zero from w) vx rfl wx).2 l)) (lt_asymm q.1)
    obtain ⟨o1, o2, o3⟩ := Hz_own vz wp
    have sm : ∀ y : TV N col, y ∈ CC X Y → ev y.1 < ev (.psi p n c) → sizeOf y.1 < sizeOf (T.psi p n c) → y ∈ Y :=
      fun y hy l' hs => LIH y hs hy (lt_trans (show y < ⟨_, vz⟩ from l') l)
    rcases lt_or_ge (ev b.1) (ev p) with bp | bp
    · refine MIH ⟨_, vz⟩ (Or.inr ⟨bp, ?_, ?_, ?_⟩) l
      · exact trans hY vz wp bp sm p vz.psi.1 o1 (by simp; omega) q.2.1
      · exact trans hY vz wp bp sm n vz.psi.2.1 o2 (by simp; omega) q.2.2.1
      · exact trans hY vz wp bp sm c vz.psi.2.2 o3 (by simp) q.2.2.2
    · by_contra hzY
      have D : ∀ y ∈ Y, ev y.1 < ev (.psi κ g e) → ev y.1 < ev (.psi p n c) := by
        intro y hy hl
        by_contra hc; push Not at hc
        exact hzY (DF.prop711 hY hy (show (⟨_, vz⟩ : TV N col) ≤ y from hc) (DF.C_anti hY (show y ≤ X from hl.le) hz))
      have pκ : ev p < ev κ := bp.trans_lt hr.1
      have hec : ev e < ev c := by
        by_contra hc; push Not at hc
        have h := (Hz_iff_un vz vz.psi.1 wp).1 o1
        exact absurd (hull_lt vx wx hc (Hull_mono le_rfl (le_of_lt l) h) pκ) (lt_asymm q.1)
      obtain ⟨x1, x2, x3⟩ := Hz_own vx wx
      have cmp := compare hY vx vz wp hec (b := b) MIH A D
      have k : Hz p n c (.psi κ g e) := by
        unfold Hz; rw [Klt.eq_def]; simp only [Bool.and_eq_true, Bool.or_eq_true]
        exact Or.inr ⟨⟨⟨(good vx.psi.2.2.1 vz.psi.2.2.1).1.2 hec, cmp κ vx.psi.1 x1 hr.2.1⟩, cmp e vx.psi.2.2 x3 hr.2.2.2⟩,
          cmp g vx.psi.2.1 x2 hr.2.2.1⟩
      exact absurd (Hz_lt vz vx wp k q.1) (lt_asymm l)

/-- (78) at β for all i, from: (i+1)-stable terms s ≤ β in 𝒢^Y are in Y. -/
theorem e78' (z0 : t0 N col ∈ Y) {i : ℕ} (hi : i + 1 ≤ N) {b : TV N col}
    (h : ∀ s : TV N col, StS i s.1 → s ≤ b → s ∈ (TF N col h1).G Y → s ∈ Y) :
    Agr ((TF N col h1).d (i + 1) b) ((TF N col h1).Wi (i + 1) b Y) Y := by
  by_cases hy : ∃ y ∈ Y, y ∈ (TF N col h1).d (i + 1) b ∧ y ∉ (TF N col h1).m (i + 1) b
  · obtain ⟨y, y1, y2, y3⟩ := hy
    exact DF.lemma710' hY y1 hi y3 (fun h => DF.d_mono _ _ _ y2)
  push Not at hy
  intro x hx
  refine ⟨fun hw => ?_, fun hxY => ((DF.Wi_D hY.1 hY.2.1).2.2.1 x (hy x hxY hx)).2 hxY⟩
  rw [DF.Wi_succ] at hw
  obtain ⟨P, xP, hP⟩ := hw
  by_cases xm : x ∈ (TF N col h1).m (i + 1) b
  · exact (hP.2.2.1 x xm).1 xP
  exfalso
  have dl := DF.d_low (TF N col h1) (i + 1) b x hx
  have inD : ∀ y, y ≤ x → y ∈ (TF N col h1).d (i + 1) b := fun y h => h.eq_or_lt.elim (fun e => e ▸ hx) (dl y)
  have gP := DF.D_Gd (DF.Cl_m i b).1 hP hY
  have zm := hy _ z0 (inD _ (t0_le x))
  have z0P : t0 N col ∈ P := (hP.2.2.1 _ zm).2 z0
  obtain ⟨s, sP, s1, s2, s3⟩ := floor gP z0P i _ x xP le_rfl
  have sm : s ∉ (TF N col h1).m (i + 1) b := by
    rintro ⟨s', h1', h2', h3'⟩
    exact xm ⟨s', h1', h2', s3 s' h1' h3'⟩
  rcases s1 with s1 | s1
  · have : s = t0 N col := TV.ext s1
    rw [this] at sm; exact sm zm
  have sb : s ≤ b := by
    by_contra hc; push Not at hc
    exact absurd (hx s s1 hc) (not_lt.2 s2)
  have ag : Agr (Set.Iio s) P Y := fun y hy' => hP.2.2.1 y ⟨s, s1, sb, hy'⟩
  have e : (TF N col h1).C s P = (TF N col h1).C s Y := (TF N col h1).loc ag
  have g := gP s sP
  rw [e] at g
  exact sm (hy _ (h s s1 sb ⟨hP.1 s sP, g.1, fun y hy' l => (ag y l).1 (g.2 y hy' l)⟩) (inD s s2))
end

/-- Collapsed terms x < η reached from 𝒲, with everything reached below x in 𝒲, are in 𝒲. -/
def NC (N : ℕ) (col : Bool) (h1 : 1 ≤ N) (η : TV N col) : Prop := ∀ x b : TV N col, wd x.1 ≠ .zero → x < η → x ∈ CC b (TF N col h1).WN1 →
  (∀ y : TV N col, y ∈ CC b (TF N col h1).WN1 → y < x → y ∈ (TF N col h1).WN1) → x ∈ (TF N col h1).WN1

/-- **Key lemma** (instead of Lemma 7.26), for uncollapsed η: if η ∈ 𝒢^𝒲 and all smaller elements of 𝒢^𝒲 are in 𝒲, then η ∈ 𝒲.
    `NC` is about collapsed terms below η. -/
theorem key {η : TV N col} (sη : isSC η.1 = true) (wη : wd η.1 = .zero) (hG : η ∈ (TF N col h1).G (TF N col h1).WN1)
    (IH : ∀ γ ∈ (TF N col h1).G (TF N col h1).WN1, γ < η → γ ∈ (TF N col h1).WN1) (nc : NC N col h1 η) : η ∈ (TF N col h1).WN1 := by
  have hX : (TF N col h1).DN (TF N col h1).WN1 := DF.WN1_DN
  have z0 : t0 N col ∈ (TF N col h1).WN1 := zero_mem
  have hO : (⟨.Om, V_Om⟩ : TV N col) ∈ (TF N col h1).WN1 := Om_mem
  refine DF.lemma716' hX hG ?_ ?_ ?_
  · -- (77)
    intro b hb bm Yb hd x hx
    have dη := DF.d_le' hb.le hd
    obtain ⟨xC, ac⟩ := hx
    induction ac with
    | intro x _ ih =>
    intro xd
    have MIH : ∀ y : TV N col, y ∈ CC b (TF N col h1).WN1 → y < x → y ∈ (TF N col h1).WN1 := fun y hy l =>
      ih y ⟨l, hy⟩ hy (DF.d_low _ 0 b x xd y l)
    have xη : x < η := dη xd
    by_cases A : ∃ y ∈ (TF N col h1).WN1, x ≤ y ∧ y < η
    · obtain ⟨y, y1, y2, y3⟩ := A
      exact DF.prop711 hX y1 y2 (DF.C_anti hX (Yb y y1 (DF.Iio_d _ 1 η y3)).le xC)
    push Not at A
    have A' : ∀ y ∈ (TF N col h1).WN1, y < b → y < x := fun y hy l => by
      by_contra hc; push Not at hc; exact absurd (l.trans hb) (not_lt.2 (A y hy hc))
    by_cases wx : wd x.1 = .zero
    swap
    · exact nc x b wx xη xC MIH
    obtain ⟨x, vx⟩ := x
    cases x with
    | zero => exact z0
    | Om => exact hO
    | I => exact absurd (lt_trans xη hG.1) (lt_irrefl _)
    | add u v =>
      rcases xC with q | q
      · exact (mem_imv (⟨_, vx⟩ : TV N col)).1 q.1
      · obtain ⟨l1, l2⟩ := lt_of_size_add hX vx
        have : ev v < ev (T.add u v) := by
          refine lt_of_le_of_ne l2 (fun e => ?_)
          have := congrArg sizeOf (ev_inj' vx.add.2 vx e); simp at this
        exact prop712a hX (MIH ⟨u, vx.add.1⟩ q.1 l1) (MIH ⟨v, vx.add.2⟩ q.2 this) vx
    | phi u v =>
      rcases xC with q | q
      · exact (mem_imv (⟨_, vx⟩ : TV N col)).1 q.1
      · obtain ⟨l1, l2⟩ := phi_lt hX vx
        exact prop712b hX (MIH ⟨u, vx.phi.1⟩ q.1 l1) (MIH ⟨v, vx.phi.2⟩ q.2 l2) vx
    | Ib t => exact absurd wx (isOT_Ib vx.1).1
    | dc i t u => exact absurd wx (isOT_dc vx.1).1
    | dag i t =>
      rcases xC with q | q
      · exact (mem_imv (⟨_, vx⟩ : TV N col)).1 q.1
      · have lt' : ev t < ev (T.dag i t) := by rw [ev_dag wx]; exact lt_dg _ _
        exact lemma720 (S := ⟨t, vx.dag.1⟩) (MIH ⟨t, vx.dag.1⟩ q.2 lt') wx vx
    | psi κ g e => exact IH _ (G_of hX z0 hO vx wx xC xd MIH A') xη
  · -- H77'
    intro b hb rb hd hbC
    have ηd : η ∈ (TF N col h1).d 0 b := hd ▸ DF.lt_d _ 0 η
    have cl : ∀ y ∈ CC b (TF N col h1).WN1, y < b → y ∈ (TF N col h1).WN1 := by
      refine closed_ind hX z0 (fun z sz hz l LIH => ?_)
      obtain ⟨z, vz⟩ := z
      cases z with
      | zero | add _ _ | phi _ _ => cases sz
      | Om => exact hO
      | I => exact absurd (lt_trans l (hb.trans hG.1)) (lt_irrefl _)
      | dag i t | Ib t | dc i t u =>
        rcases hz with q | q
        · exact (mem_imv (⟨_, vz⟩ : TV N col)).1 q.1
        · exact absurd l (not_lt.2 q.1)
      | psi p n c =>
        rcases hz with q | q
        · exact (mem_imv (⟨_, vz⟩ : TV N col)).1 q.1
        have ηp : η < ⟨p, vz.psi.1⟩ := ηd ⟨p, vz.psi.1⟩ (Or.inr (Or.inr (Or.inl ⟨n, c, vz⟩))) q.1
        have wp : wd p = .zero := by
          by_contra w
          exact absurd ((wd_iff vz.psi.1 w η.2 sη wη).1 ((wd_iff vz (show wd (.psi p n c) ≠ .zero from w) η.2 sη wη).2 (lt_trans l hb)))
            (lt_asymm ηp)
        obtain ⟨o1, o2, o3⟩ := Hz_own vz wp
        have sm : ∀ y : TV N col, y ∈ CC b (TF N col h1).WN1 → ev y.1 < ev (.psi p n c) → sizeOf y.1 < sizeOf (T.psi p n c) → y ∈ (TF N col h1).WN1 :=
          fun y hy l' hs => LIH y hs hy (lt_trans (show y < ⟨_, vz⟩ from l') l)
        refine hG.2.2 ⟨_, vz⟩ (Or.inr ⟨ηp, ?_, ?_, ?_⟩) (lt_trans l hb)
        · exact trans hX vz wp ηp sm p vz.psi.1 o1 (by simp; omega) q.2.1
        · exact trans hX vz wp ηp sm n vz.psi.2.1 o2 (by simp; omega) q.2.2.1
        · exact trans hX vz wp ηp sm c vz.psi.2.2 o3 (by simp) q.2.2.2
    by_cases wb : wd b.1 = .zero
    swap
    · exact nc b b wb hb hbC cl
    exact IH b ⟨hb.trans hG.1, hbC, cl⟩ hb
  · rintro i hi hiN b - ⟨s0, hs0, sl, bs⟩
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact e78' hX z0 hiN (fun s _ sb hs => IH s hs (sb.trans_lt (bs.trans_le sl)))
#print axioms key
end Z2Consistency.Dist
