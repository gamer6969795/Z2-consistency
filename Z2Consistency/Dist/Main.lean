/-
  Dist/Main.lean
  ==============
  Well-foundedness of the collapse-free part of OT(𝕀₁) by distinguished sets (`wf_collapse_free`), following §7 but
  without the props p_S, the ranks g(α) and the sets R(η) of §6: `key2` and the comparison lemma `visit` replace them.
-/
import Z2Consistency.Dist.Key

namespace Z2Consistency.Dist
set_option linter.all false
set_option maxHeartbeats 1000000
open Ordinal Z2Consistency.F4 Z2Consistency.F4.Sem
open Z2Consistency.F3.Sem (Crt)
open Z2Consistency.Sem (O zero_lt_II Om Om_lt_II II)
variable [H : HasLC] {N : ℕ} {col : Bool} {h1 : 1 ≤ N}

/-- N-stable elements of 𝒢^𝒲 are in 𝒲. -/
theorem stN {i : ℕ} (hi : i + 1 = N) {s : TV N col} (hG : s ∈ (TF N col h1).G (TF N col h1).WN1) (hs : StS i s.1) :
    s ∈ (TF N col h1).WN1 := by
  have hX : (TF N col h1).DN (TF N col h1).WN1 := DF.WN1_DN
  obtain ⟨s, vs⟩ := s
  obtain ⟨sI, sC, sL⟩ := hG
  rcases hs with rfl | ⟨m, c, rfl⟩ | ⟨w, j, t, rfl, -⟩ | ⟨w, p, m, c, j, t, rfl, tp, ij⟩
  · exact absurd sI (lt_irrefl _)
  · rcases sC with q | q
    · exact absurd q.2 (lt_irrefl _)
    · have cK := K_comp hX vs (a := ⟨_, vs⟩) (fun z _ hz l1 hs => sL z hz l1) c vs.psi.2.2 (psiI_own vs.1) le_rfl q.2.2.2
      exact lemma729 cK m vs
  · rcases sC with q | q
    · exact absurd q.2 (lt_irrefl _)
    · have lt' : ev t < ev (T.dag j t) := by rw [ev_dag w]; exact lt_dg _ _
      exact lemma720 (S := ⟨t, vs.dag.1⟩) (sL ⟨t, vs.dag.1⟩ q.2 lt') w vs
  · have := (V_top vs.psi.1 w tp).2.1; omega

/-- `key` with a weaker induction hypothesis: only γ above all elements of 𝒲 ∩ η matter (cf. (84)).
    `st`: the (i+1)-stable elements of 𝒢^𝒲 below η with i + 1 < N are in 𝒲; vacuous for N = 1. -/
theorem key2 {η : TV N col} (sη : isSC η.1 = true) (wη : wd η.1 = .zero) (hG : η ∈ (TF N col h1).G (TF N col h1).WN1)
    (IH : ∀ γ ∈ (TF N col h1).G (TF N col h1).WN1, γ < η → (∀ y ∈ (TF N col h1).WN1, y < η → y < γ) → γ ∈ (TF N col h1).WN1)
    (st : ∀ i, i + 1 < N → ∀ s ∈ (TF N col h1).G (TF N col h1).WN1, StS i s.1 → s < η → s ∈ (TF N col h1).WN1) (nc : NC N col h1 η) : η ∈ (TF N col h1).WN1 := by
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
    | psi κ g e => exact IH _ (G_of hX z0 hO vx wx xC xd MIH A') xη (fun y hy l => by
        by_contra hc; push Not at hc; exact absurd l (not_lt.2 (A y hy hc)))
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
    obtain ⟨b, vb⟩ := b
    cases b with
    | Ib t => exact absurd wb (isOT_Ib vb.1).1
    | dc i t u => exact absurd wb (isOT_dc vb.1).1
    | dag i t =>
      rcases hbC with q | q
      · exact (mem_imv (⟨_, vb⟩ : TV N col)).1 q.1
      · have lt' : ev t < ev (T.dag i t) := by rw [ev_dag wb]; exact lt_dg _ _
        exact lemma720 (S := ⟨t, vb.dag.1⟩) (cl ⟨t, vb.dag.1⟩ q.2 lt') wb vb
    | _ => cases rb
  · rintro i hi hiN b - ⟨s0, hs0, sl, bs⟩
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    refine e78' hX z0 hiN (fun s hst sb hs => ?_)
    by_cases h : i + 1 < N
    · exact st i h s hs hst (sb.trans_lt (bs.trans_le sl))
    · exact stN (by have : i + 1 ≤ N := hiN; omega) hs hst


/-! ### Collapse-free terms -/
theorem wd_zero : ∀ x : T, idx N false x = true → wd x = .zero := by
  intro x
  induction x with
  | Ib t _ | dc i t u _ _ => intro h; simp [idx] at h
  | dag i t ih => intro h; simp only [idx, Bool.and_eq_true] at h; exact ih h.2
  | psi p n c ih _ _ => intro h; simp only [idx, Bool.and_eq_true] at h; exact ih h.1.1
  | _ => intro _; rfl
theorem nc_false (η : TV N false) : NC N false h1 η := fun x b w => absurd (wd_zero x.1 x.2.2) w

/-! ### Components of K-conditions -/
theorem Klt_add {δ u v a : T} (h : Klt δ (.add u v) a = true) : Klt δ u a = true ∧ Klt δ v a = true := by
  rw [Klt.eq_def] at h; simpa only [Bool.and_eq_true] using h
theorem Klt_phi {δ u v a : T} (h : Klt δ (.phi u v) a = true) : Klt δ u a = true ∧ Klt δ v a = true := by
  rw [Klt.eq_def] at h; simpa only [Bool.and_eq_true] using h
theorem Klt_psi {δ q m h a : T} (vu : V N false (.psi q m h)) (vδ : V N false δ) (va : V N false a) (k : Klt δ (.psi q m h) a = true)
    (l : ¬ ev (.psi q m h) < ev δ) : ev h < ev a ∧ Klt δ q a = true ∧ Klt δ m a = true ∧ Klt δ h a = true := by
  have l' : ¬ lt (T.psi q m h) δ = true := fun h => l ((good vu.1 vδ.1).1.1 h)
  rw [Klt.eq_def] at k; simp only [Bool.and_eq_true, Bool.or_eq_true, l', Bool.false_eq_true, false_or] at k
  exact ⟨(good vu.psi.2.2.1 va.1).1.1 k.1.1.1, k.1.1.2, k.2, k.1.2⟩
theorem Klt_base {δ u a : T} (vδ : V N false δ) (sδ : isSC δ = true) (vu : V N false u) (va : V N false a) (l : ev u < ev δ) :
    Klt δ u a = true :=
  (klt_hull' vu.1 vδ.1 va.1 (TD_sc (vb _) vδ.1 le_rfl sδ (wd_zero _ vδ.2))).2 (by rw [Hull_eq]; exact Gen.base l)
theorem dag_gt {i : ℕ} {t : T} (v : V N false (.dag i t)) : ev t < ev (T.dag i t) := by
  rw [ev_dag (wd_zero _ v.2)]; exact lt_dg _ _
theorem Klt_dag {δ t a : T} {i : ℕ} (vδ : V N false δ) (sδ : isSC δ = true) (vu : V N false (.dag i t)) (va : V N false a)
    (k : Klt δ (.dag i t) a = true) : Klt δ t a = true := by
  by_cases l : ev (T.dag i t) < ev δ
  · exact Klt_base vδ sδ vu.dag.1 va ((dag_gt vu).trans l)
  · have l' : ¬ lt (T.dag i t) δ = true := fun h => l ((good vu.1 vδ.1).1.1 h)
    rw [Klt.eq_def] at k; simpa only [Bool.or_eq_true, l', Bool.false_eq_true, false_or] using k

/-- Closure properties of a predicate R on components, above a. -/
structure RC (N : ℕ) (a : T) (R : T → Prop) : Prop where
  add : ∀ {u v}, V N false (.add u v) → R (.add u v) → R u ∧ R v
  phi : ∀ {u v}, V N false (.phi u v) → R (.phi u v) → R u ∧ R v
  dag : ∀ {i t}, V N false (.dag i t) → R (.dag i t) → R t
  psi : ∀ {q m h}, V N false (.psi q m h) → R (.psi q m h) → ¬ ev (.psi q m h) < ev a → R q ∧ R m ∧ R h
theorem RC.and {a : T} {R S : T → Prop} (h : RC N a R) (h' : RC N a S) : RC N a (fun u => R u ∧ S u) where
  add v r := ⟨⟨(h.add v r.1).1, (h'.add v r.2).1⟩, (h.add v r.1).2, (h'.add v r.2).2⟩
  phi v r := ⟨⟨(h.phi v r.1).1, (h'.phi v r.2).1⟩, (h.phi v r.1).2, (h'.phi v r.2).2⟩
  dag v r := ⟨h.dag v r.1, h'.dag v r.2⟩
  psi v r l := ⟨⟨(h.psi v r.1 l).1, (h'.psi v r.2 l).1⟩, ⟨(h.psi v r.1 l).2.1, (h'.psi v r.2 l).2.1⟩, (h.psi v r.1 l).2.2, (h'.psi v r.2 l).2.2⟩
theorem RC_size (a : T) (n : ℕ) : RC N a (fun u => sizeOf u < n) where
  add _ r := by simp only [T.add.sizeOf_spec] at r; constructor <;> omega
  phi _ r := by simp only [T.phi.sizeOf_spec] at r; constructor <;> omega
  dag _ r := by simp only [T.dag.sizeOf_spec] at r; omega
  psi _ r _ := by simp only [T.psi.sizeOf_spec] at r; refine ⟨?_, ?_, ?_⟩ <;> omega
/-- K-conditions at δ, if ¬ u < a implies ¬ u < δ. -/
theorem RC_Klt {a δ e : T} (vδ : V N false δ) (sδ : isSC δ = true) (ve : V N false e) (S : T → Prop) (hS : RC N a S)
    (h : ∀ u, V N false u → S u → Klt δ u e = true → ¬ ev u < ev a → ¬ ev u < ev δ) :
    RC N a (fun u => S u ∧ Klt δ u e = true) where
  add v r := ⟨⟨(hS.add v r.1).1, (Klt_add r.2).1⟩, (hS.add v r.1).2, (Klt_add r.2).2⟩
  phi v r := ⟨⟨(hS.phi v r.1).1, (Klt_phi r.2).1⟩, (hS.phi v r.1).2, (Klt_phi r.2).2⟩
  dag v r := ⟨hS.dag v r.1, Klt_dag vδ sδ v ve r.2⟩
  psi v r l :=
    have k := Klt_psi v vδ ve r.2 (h _ v r.1 r.2 l)
    have s := hS.psi v r.1 l
    ⟨⟨s.1, k.2.1⟩, ⟨s.2.1, k.2.2.1⟩, s.2.2, k.2.2.2⟩

section

/-- Components are in K = C^𝕀(𝒲), if the ψ-terms among them are. -/
theorem upK {a : TV N false} {R : T → Prop} (hR : RC N a.1 R)
    (low : ∀ u : TV N false, R u.1 → u ∈ CC a (TF N false h1).WN1 → u < a → u ∈ (TF N false h1).WN1)
    (hi : ∀ q m h, ∀ v : V N false (.psi q m h), R (.psi q m h) → ¬ ev (.psi q m h) < ev a.1 →
      (⟨q, v.psi.1⟩ : TV N false) ∈ CC (tI N false) (TF N false h1).WN1 → (⟨m, v.psi.2.1⟩ : TV N false) ∈ CC (tI N false) (TF N false h1).WN1 →
      (⟨h, v.psi.2.2⟩ : TV N false) ∈ CC (tI N false) (TF N false h1).WN1 → (⟨_, v⟩ : TV N false) ∈ (TF N false h1).WN1) :
    ∀ u : T, ∀ vu : V N false u, R u → InC (imv (TF N false h1).WN1) a.1 u → (⟨u, vu⟩ : TV N false) ∈ CC (tI N false) (TF N false h1).WN1 := by
  have hX : (TF N false h1).DN (TF N false h1).WN1 := DF.WN1_DN
  have mem : ∀ {u : T} (vu : V N false u), u ∈ imv (TF N false h1).WN1 → (⟨u, vu⟩ : TV N false) ∈ CC (tI N false) (TF N false h1).WN1 :=
    fun vu h => K_of_mem hX ((mem_imv (⟨_, vu⟩ : TV N false)).1 h)
  intro u
  induction u with
  | zero | Om | I => intros; exact trivial
  | Ib t _ | dc i t w _ _ => intro v; have := v.2; simp [idx] at this
  | add x y i1 i2 =>
    intro v r hc
    rcases hc with hc | hc
    · exact mem v hc.1
    · have k := hR.add v r; exact Or.inr ⟨i1 v.add.1 k.1 hc.1, i2 v.add.2 k.2 hc.2⟩
  | phi x y i1 i2 =>
    intro v r hc
    rcases hc with hc | hc
    · exact mem v hc.1
    · have k := hR.phi v r; exact Or.inr ⟨i1 v.phi.1 k.1 hc.1, i2 v.phi.2 k.2 hc.2⟩
  | dag i t i1 =>
    intro v r hc
    rcases hc with hc | hc
    · exact mem v hc.1
    · have k := i1 v.dag.1 (hR.dag v r) hc.2
      have w := wd_zero _ v.2
      have hI : (⟨_, v⟩ : TV N false) < tI N false := lt_of_le_of_ne (le_I_of_sc rfl) (fun e => by
        have := congrArg TV.val e; cases this)
      have tW := K_lt hX zero_mem Om_mem _ k (lt_trans (show (⟨t, v.dag.1⟩ : TV N false) < ⟨_, v⟩ from dag_gt v) hI)
      exact K_of_mem hX (lemma720 tW w v)
  | psi q m h i1 i2 i3 =>
    intro v r hc
    by_cases l : ev (T.psi q m h) < ev a.1
    · exact K_of_mem hX (low ⟨_, v⟩ r hc l)
    rcases hc with hc | hc
    · exact mem v hc.1
    · have k := hR.psi v r l
      exact K_of_mem hX (hi q m h v r l (i1 v.psi.1 k.1 hc.2.1) (i2 v.psi.2.1 k.2.1 hc.2.2.1) (i3 v.psi.2.2 k.2.2 hc.2.2.2))

/-- Transfer C^a(𝒲) → C^b(𝒲) for components, if those ≥ a are > b. -/
theorem transA {a b : TV N false} {R : T → Prop} (hR : RC N a.1 R)
    (low : ∀ u : TV N false, R u.1 → u ∈ CC a (TF N false h1).WN1 → u < a → u ∈ (TF N false h1).WN1)
    (hge : ∀ u, V N false u → R u → ¬ ev u < ev a.1 → ev b.1 ≤ ev u) :
    ∀ u : T, ∀ vu : V N false u, R u → InC (imv (TF N false h1).WN1) a.1 u → InC (imv (TF N false h1).WN1) b.1 u := by
  have hX : (TF N false h1).DN (TF N false h1).WN1 := DF.WN1_DN
  have mem : ∀ {u : T} (vu : V N false u), u ∈ imv (TF N false h1).WN1 → InC (imv (TF N false h1).WN1) b.1 u :=
    fun vu h => mem_C' hX ((mem_imv (⟨_, vu⟩ : TV N false)).1 h)
  intro u
  induction u with
  | zero | Om | I => intros; exact trivial
  | Ib t _ | dc i t w _ _ => intro v; have := v.2; simp [idx] at this
  | add x y i1 i2 =>
    intro v r hc
    rcases hc with hc | hc
    · exact mem v hc.1
    · have k := hR.add v r; exact Or.inr ⟨i1 v.add.1 k.1 hc.1, i2 v.add.2 k.2 hc.2⟩
  | phi x y i1 i2 =>
    intro v r hc
    rcases hc with hc | hc
    · exact mem v hc.1
    · have k := hR.phi v r; exact Or.inr ⟨i1 v.phi.1 k.1 hc.1, i2 v.phi.2 k.2 hc.2⟩
  | dag i t i1 =>
    intro v r hc
    by_cases l : ev (T.dag i t) < ev a.1
    · exact mem_C' hX (low ⟨_, v⟩ r hc l)
    rcases hc with hc | hc
    · exact mem v hc.1
    · exact Or.inr ⟨hge _ v r l, i1 v.dag.1 (hR.dag v r) hc.2⟩
  | psi q m h i1 i2 i3 =>
    intro v r hc
    by_cases l : ev (T.psi q m h) < ev a.1
    · exact mem_C' hX (low ⟨_, v⟩ r hc l)
    rcases hc with hc | hc
    · exact mem v hc.1
    · have k := hR.psi v r l
      exact Or.inr ⟨(hge _ v r l).trans_lt (psi_lt _ _ _ _ le_rfl v.1), i1 v.psi.1 k.1 hc.2.1, i2 v.psi.2.1 k.2.1 hc.2.2.1,
        i3 v.psi.2.2 k.2.2 hc.2.2.2⟩

/-- Comparison (instead of Case 5 of Claim 7.38): x = ψ_κ^g(e), z = ψ_p^n(c), e ≤ c, and all y ∈ 𝒲 below x are < z.  Then
    components of x that are in K are in the hull C_c(z). -/
theorem visit {κ g e p n c : T} (vx : V N false (.psi κ g e)) (vz : V N false (.psi p n c)) (hec : ev e ≤ ev c)
    (D : ∀ y ∈ (TF N false h1).WN1, ev y.1 < ev (.psi κ g e) → ev y.1 < ev (.psi p n c)) :
    ∀ u : T, ∀ vu : V N false u, ∀ a : TV N false, (a = tI N false ∨ a ∈ (TF N false h1).WN1) → ev (.psi κ g e) ≤ ev a.1 → InC (imv (TF N false h1).WN1) a.1 u →
      Hz κ g e u → Hz p n c u := by
  have hX : (TF N false h1).DN (TF N false h1).WN1 := DF.WN1_DN
  have z0 : t0 N false ∈ (TF N false h1).WN1 := zero_mem
  have low : ∀ {u : T} (vu : V N false u) (a : TV N false), (a = tI N false ∨ a ∈ (TF N false h1).WN1) → ev (.psi κ g e) ≤ ev a.1 → InC (imv (TF N false h1).WN1) a.1 u →
      ev u < ev (.psi κ g e) → Hz p n c u := by
    intro u vu a ha hxa hu l
    refine Klt_base vz rfl vu vz.psi.2.2 (D ⟨u, vu⟩ ?_ l)
    have la : (⟨u, vu⟩ : TV N false) < a := show ev u < ev a.1 from l.trans_le hxa
    rcases ha with rfl | ha
    · exact K_lt hX z0 Om_mem _ hu la
    · exact DF.prop711 hX ha la.le hu
  -- a left component is replaced by its own components
  have own' : ∀ {u : T} (vu : V N false u), u ∈ imv (TF N false h1).WN1 → InC (imv (TF N false h1).WN1) u u := fun vu h =>
    own (h1 := h1) (DF.DN_Gd hX) (q := ⟨_, vu⟩) ((mem_imv (⟨_, vu⟩ : TV N false)).1 h)
  intro u
  induction u with
  | zero | Om | I => intros; unfold Hz; rw [Klt.eq_def]
  | Ib t _ | dc i t w _ _ => intro v; have := v.2; simp [idx] at this
  | add x y i1 i2 =>
    intro v a ha hxa hc hz
    by_cases l : ev (T.add x y) < ev (.psi κ g e)
    · exact low v a ha hxa hc l
    have k := Klt_add hz
    unfold Hz; rw [Klt.eq_def]; simp only [Bool.and_eq_true]
    rcases hc with hc | hc
    · have h := (own' v hc.1).resolve_left (fun h => lt_irrefl _ h.2)
      have hW := (mem_imv (⟨_, v⟩ : TV N false)).1 hc.1
      exact ⟨i1 v.add.1 ⟨_, v⟩ (Or.inr hW) (not_lt.1 l) h.1 k.1, i2 v.add.2 ⟨_, v⟩ (Or.inr hW) (not_lt.1 l) h.2 k.2⟩
    · exact ⟨i1 v.add.1 a ha hxa hc.1 k.1, i2 v.add.2 a ha hxa hc.2 k.2⟩
  | phi x y i1 i2 =>
    intro v a ha hxa hc hz
    by_cases l : ev (T.phi x y) < ev (.psi κ g e)
    · exact low v a ha hxa hc l
    have k := Klt_phi hz
    unfold Hz; rw [Klt.eq_def]; simp only [Bool.and_eq_true]
    rcases hc with hc | hc
    · have h := (own' v hc.1).resolve_left (fun h => lt_irrefl _ h.2)
      have hW := (mem_imv (⟨_, v⟩ : TV N false)).1 hc.1
      exact ⟨i1 v.phi.1 ⟨_, v⟩ (Or.inr hW) (not_lt.1 l) h.1 k.1, i2 v.phi.2 ⟨_, v⟩ (Or.inr hW) (not_lt.1 l) h.2 k.2⟩
    · exact ⟨i1 v.phi.1 a ha hxa hc.1 k.1, i2 v.phi.2 a ha hxa hc.2 k.2⟩
  | dag i t i1 =>
    intro v a ha hxa hc hz
    by_cases l : ev (T.dag i t) < ev (.psi κ g e)
    · exact low v a ha hxa hc l
    have k := Klt_dag vx rfl v vx.psi.2.2 hz
    unfold Hz; rw [Klt.eq_def]; simp only [Bool.or_eq_true]
    rcases hc with hc | hc
    · have h := (own' v hc.1).resolve_left (fun h => lt_irrefl _ h.2)
      have hW := (mem_imv (⟨_, v⟩ : TV N false)).1 hc.1
      exact Or.inr (i1 v.dag.1 ⟨_, v⟩ (Or.inr hW) (not_lt.1 l) h.2 k)
    · exact Or.inr (i1 v.dag.1 a ha hxa hc.2 k)
  | psi q m h i1 i2 i3 =>
    intro v a ha hxa hc hz
    by_cases l : ev (T.psi q m h) < ev (.psi κ g e)
    · exact low v a ha hxa hc l
    obtain ⟨k0, k1, k2, k3⟩ := Klt_psi v vx vx.psi.2.2 hz l
    have hh := (good v.psi.2.2.1 vz.psi.2.2.1).1.2 (k0.trans_le hec)
    unfold Hz; rw [Klt.eq_def]; simp only [Bool.or_eq_true, Bool.and_eq_true]
    rcases hc with hc | hc
    · have o := (own' v hc.1).resolve_left (fun h => lt_irrefl _ h.2)
      have hW := (mem_imv (⟨_, v⟩ : TV N false)).1 hc.1
      exact Or.inr ⟨⟨⟨hh, i1 v.psi.1 ⟨_, v⟩ (Or.inr hW) (not_lt.1 l) o.2.1 k1⟩, i3 v.psi.2.2 ⟨_, v⟩ (Or.inr hW) (not_lt.1 l) o.2.2.2 k3⟩,
        i2 v.psi.2.1 ⟨_, v⟩ (Or.inr hW) (not_lt.1 l) o.2.2.1 k2⟩
    · exact Or.inr ⟨⟨⟨hh, i1 v.psi.1 a ha hxa hc.2.1 k1⟩, i3 v.psi.2.2 a ha hxa hc.2.2.2 k3⟩, i2 v.psi.2.1 a ha hxa hc.2.2.1 k2⟩

/-! ### ≺-chains -/
/-- γ ≺ q. -/
def Und (q : T) : T → Prop
  | .psi p _ _ => p = q ∨ Und q p
  | _ => False
/-- u is in the hulls of all elements of the chain from γ up to (not including) q. -/
def RH (q : T) : T → T → Prop
  | .psi p n c, u => Hz p n c u ∧ (p = q ∨ RH q p u)
  | _, _ => False
theorem V.wd {x : T} (v : V N false x) : wd x = .zero := wd_zero x v.2
theorem RH_lt {q u : T} (vu : V N false u) : ∀ γ, V N false γ → RH q γ u → ev u < ev q → ev u < ev γ := by
  intro γ
  induction γ with
  | psi p n c ih _ _ =>
    rintro v ⟨h, h' | h'⟩ l
    · subst h'; exact Hz_lt v vu v.psi.1.wd h l
    · exact Hz_lt v vu v.psi.1.wd h (ih v.psi.1 h' l)
  | _ => intro _ h; exact h.elim
theorem RH_RC {q : T} : ∀ γ, V N false γ → RC N γ (RH q γ) := by
  intro γ
  induction γ with
  | psi p n c ih _ _ =>
    intro v
    have ih := ih v.psi.1
    refine ⟨fun vu r => ?_, fun vu r => ?_, fun vu r => ?_, fun vu r l => ?_⟩
    · have k := Klt_add r.1
      rcases r.2 with e | e
      · exact ⟨⟨k.1, Or.inl e⟩, k.2, Or.inl e⟩
      · have i := ih.add vu e; exact ⟨⟨k.1, Or.inr i.1⟩, k.2, Or.inr i.2⟩
    · have k := Klt_phi r.1
      rcases r.2 with e | e
      · exact ⟨⟨k.1, Or.inl e⟩, k.2, Or.inl e⟩
      · have i := ih.phi vu e; exact ⟨⟨k.1, Or.inr i.1⟩, k.2, Or.inr i.2⟩
    · have k := Klt_dag v rfl vu v.psi.2.2 r.1
      exact ⟨k, r.2.imp id (fun e => ih.dag vu e)⟩
    · obtain ⟨-, k1, k2, k3⟩ := Klt_psi vu v v.psi.2.2 r.1 l
      rcases r.2 with e | e
      · exact ⟨⟨k1, Or.inl e⟩, ⟨k2, Or.inl e⟩, k3, Or.inl e⟩
      · have i := ih.psi vu e (fun l' => l (Hz_lt v vu v.psi.1.wd r.1 l'))
        exact ⟨⟨k1, Or.inr i.1⟩, ⟨k2, Or.inr i.2.1⟩, k3, Or.inr i.2.2⟩
  | _ => intro _; exact ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
theorem Hz_up {q p n c : T} (v : V N false (.psi p n c)) : ∀ w, V N false w → (w = q ∨ Und q w) → Hz p n c w →
    ev (.psi p n c) < ev w → Hz p n c q ∧ ev (.psi p n c) < ev q := by
  intro w
  induction w with
  | psi r m d ih _ _ =>
    intro vw hq hz l
    rcases hq with rfl | hq
    · exact ⟨hz, l⟩
    · have k := Klt_psi vw v v.psi.2.2 hz l.not_gt
      exact ih vw.psi.1 hq k.2.1 (l.trans (psi_lt _ _ _ _ le_rfl vw.1))
  | _ => 
    intro vw hq hz l
    rcases hq with rfl | hq
    · exact ⟨hz, l⟩
    · exact hq.elim
/-- The components of q are in the hulls of all elements of the chain from γ to q. -/
theorem RH_comp {q' m d : T} (vq : V N false (.psi q' m d)) : ∀ γ, V N false γ → Und (.psi q' m d) γ →
    RH (.psi q' m d) γ q' ∧ RH (.psi q' m d) γ m ∧ RH (.psi q' m d) γ d := by
  intro γ
  induction γ with
  | psi p n c ih _ _ =>
    intro v hq
    obtain ⟨a1, a2⟩ := Hz_up v p v.psi.1 hq (Hz_own v v.psi.1.wd).1 (psi_lt _ _ _ _ le_rfl v.1)
    obtain ⟨-, k1, k2, k3⟩ := Klt_psi vq v v.psi.2.2 a1 a2.not_gt
    rcases hq with e | e
    · exact ⟨⟨k1, Or.inl e⟩, ⟨k2, Or.inl e⟩, k3, Or.inl e⟩
    · have i := ih v.psi.1 e
      exact ⟨⟨k1, Or.inr i.1⟩, ⟨k2, Or.inr i.2.1⟩, k3, Or.inr i.2.2⟩
  | _ => intro _ h; exact h.elim
theorem Und_step {q' m d : T} : ∀ γ, Und (.psi q' m d) γ → Und q' γ := by
  intro γ
  induction γ with
  | psi p n c ih _ _ =>
    rintro (h | h)
    · subst h; exact Or.inr (Or.inl rfl)
    · exact Or.inr (ih h)
  | _ => exact id
/-- 3.31.6: the codes decrease, and (13). -/
theorem step_cond {q y b x a : T} (v : V N false (.psi (.psi q y b) x a)) :
    lt x y = true ∧ Klt (.psi q y b) x (p0 (.psi q y b)) = true := by
  have h := v.1
  unfold isOT at h
  have w : wd (.psi (.psi q y b) x a) = .zero := v.psi.1.wd
  simp only [w, ne_eq, not_true_eq_false, dite_false, Bool.and_eq_true] at h
  exact ⟨h.2.1.1.1.1.2, h.2.2⟩
theorem Und_code {π g b : T} : ∀ γ', V N false γ' → Und (.psi π g b) γ' → ∀ π' g' b', γ' = .psi π' g' b' → ev g' < ev g := by
  intro γ'
  induction γ' with
  | psi p n c ih _ _ =>
    intro v h π' g' b' e
    simp only [T.psi.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
    rcases h with h | h
    · subst h; exact (good v.psi.2.1.1 v.psi.1.psi.2.1.1).1.1 (step_cond v).1
    · cases p with
      | psi q y d =>
        exact ((good v.psi.2.1.1 v.psi.1.psi.2.1.1).1.1 (step_cond v).1).trans (ih v.psi.1 h _ _ _ rfl)
      | _ => exact h.elim
  | _ => intro _ h; exact h.elim
theorem Und_p0 {π g b : T} : ∀ γ, Und (.psi π g b) γ → p0 γ = p0 (.psi π g b) := by
  intro γ
  induction γ with
  | psi p n c ih _ _ =>
    rintro (h | h)
    · subst h; rfl
    · cases p with
      | psi q y d => exact ih h
      | _ => exact h.elim
  | _ => intro h; exact h.elim
theorem psi_top {p n c : T} (v : V N false (.psi p n c)) (h1 : p ≠ .Om) (h2 : p ≠ .I) : ∃ k t, top p = .dag k t ∧ V N false t ∧
    ev t < ev (.psi p n c) := by
  rcases isOT_psi v.1 v.psi.1.wd with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, i, s, e, _⟩
  · exact absurd e h1
  · exact absurd e h2
  · exact ⟨i, s, e, (V_top v.psi.1 v.psi.1.wd e).1, (chain_pos (vb _) p n c i s v.1 v.psi.1.wd le_rfl e).1⟩
theorem p0_le {p n c : T} (v : V N false (.psi p n c)) (h1 : p ≠ .Om) (h2 : p ≠ .I) : ev (p0 (.psi p n c)) ≤ ev c :=
  ((SV0_psi h1 h2).1 ((vb _ _ le_rfl v.1).1 v.psi.1.wd)).2.1
theorem V_p0 {p : T} : V N false p → V N false (p0 p) := by
  induction p with
  | psi q n c ih _ _ =>
    intro v
    cases q with
    | psi _ _ _ => exact ih v.psi.1
    | _ => exact v.psi.2.2
  | _ => intro _; exact V_zero

/-- A chain through γ ∈ 𝒢^𝒲 that meets no element of 𝒲 below x ends in x, if it stays ≤ x at some point. -/
theorem chain {γ x : TV N false} (hG : ∀ y ∈ CC γ (TF N false h1).WN1, y < γ → y ∈ (TF N false h1).WN1)
    (A : ∀ y ∈ (TF N false h1).WN1, y < x → y < γ)
    (mid : ∀ q' m d, ∀ v : V N false (.psi q' m d), Und (.psi q' m d) γ.1 → ev (.psi q' m d) < ev x.1 → ev x.1 < ev q' →
      InC (imv (TF N false h1).WN1) γ.1 q' → InC (imv (TF N false h1).WN1) γ.1 m → InC (imv (TF N false h1).WN1) γ.1 d →
      (⟨_, v⟩ : TV N false) ∈ (TF N false h1).WN1) :
    ∀ q : T, V N false q → InC (imv (TF N false h1).WN1) γ.1 q → ev γ.1 < ev q → ev q ≤ ev x.1 →
      (∃ k t, top q = .dag k t ∧ V N false t ∧ ev t < ev γ.1) → Und q γ.1 → q = x.1 ∨ Und x.1 q := by
  have out : ∀ {q : T} (vq : V N false q), ev γ.1 < ev q → ev q < ev x.1 → (⟨q, vq⟩ : TV N false) ∈ (TF N false h1).WN1 → False :=
    fun vq l l' h => absurd (A _ h l') (lt_asymm l)
  intro q
  induction q with
  | dag i u _ =>
    intro vq hq l1 l2 tq _
    obtain ⟨k, t, tp, vt, tl⟩ := tq
    simp only [top, T.dag.injEq] at tp; obtain ⟨rfl, rfl⟩ := tp
    rcases l2.eq_or_lt with e | e
    · exact Or.inl (ev_inj' vq x.2 e)
    · exfalso
      have hq := hq.resolve_left (fun h => lt_asymm h.2 l1)
      exact out vq l1 e (lemma720 (S := ⟨u, vt⟩) (hG ⟨u, vt⟩ hq.2 tl) vq.wd vq)
  | psi q' m d ih _ _ =>
    intro vq hq l1 l2 tq hu
    rcases l2.eq_or_lt with e | e
    · exact Or.inl (ev_inj' vq x.2 e)
    have hq := hq.resolve_left (fun h => lt_asymm h.2 l1)
    rcases le_or_gt (ev q') (ev x.1) with l | l
    · exact Or.inr (ih vq.psi.1 hq.2.1 (l1.trans (psi_lt _ _ _ _ le_rfl vq.1)) l tq (Und_step _ hu))
    · exact (out vq l1 e (mid q' m d vq hu e l hq.2.1 hq.2.2.1 hq.2.2.2)).elim
  | _ => intro _ _ _ _ tq; obtain ⟨k, t, tp, _⟩ := tq; simp [top] at tp

theorem Und_lt {q : T} : ∀ γ, V N false γ → Und q γ → ev γ < ev q := by
  intro γ
  induction γ with
  | psi p n c ih _ _ =>
    rintro v (h | h)
    · subst h; exact psi_lt _ _ _ _ le_rfl v.1
    · exact (psi_lt _ _ _ _ le_rfl v.1).trans (ih v.psi.1 h)
  | _ => intro _ h; exact h.elim

/-- Elements of 𝒢^𝒲 \ 𝒲 are ψ_p-terms with p ≠ Ω. -/
theorem bad_shape {γ : TV N false} (hG : γ ∈ (TF N false h1).G (TF N false h1).WN1) (hn : γ ∉ (TF N false h1).WN1) :
    ∃ p n c, ∃ v : V N false (.psi p n c), γ = ⟨_, v⟩ ∧ p ≠ .Om := by
  have hX : (TF N false h1).DN (TF N false h1).WN1 := DF.WN1_DN
  obtain ⟨γ, vγ⟩ := γ
  have hG' := hG
  obtain ⟨gI, gC, gL⟩ := hG
  cases γ with
  | zero => exact absurd zero_mem hn
  | Om => exact absurd Om_mem hn
  | I => exact absurd gI (lt_irrefl _)
  | Ib t | dc i t u => have := vγ.2; simp [idx] at this
  | add u w =>
    exfalso
    rcases gC with q | q
    · exact lt_irrefl _ q.2
    · obtain ⟨l1, l2⟩ := lt_of_size_add hX vγ
      have : ev w < ev (T.add u w) := by
        refine lt_of_le_of_ne l2 (fun e => ?_)
        have := congrArg sizeOf (ev_inj' vγ.add.2 vγ e); simp at this
      exact hn (prop712a hX (gL ⟨u, vγ.add.1⟩ q.1 l1) (gL ⟨w, vγ.add.2⟩ q.2 this) vγ)
  | phi u w =>
    exfalso
    rcases gC with q | q
    · exact lt_irrefl _ q.2
    · obtain ⟨l1, l2⟩ := phi_lt hX vγ
      exact hn (prop712b hX (gL ⟨u, vγ.phi.1⟩ q.1 l1) (gL ⟨w, vγ.phi.2⟩ q.2 l2) vγ)
  | dag i t =>
    exfalso
    rcases gC with q | q
    · exact lt_irrefl _ q.2
    · exact hn (lemma720 (S := ⟨t, vγ.dag.1⟩) (gL ⟨t, vγ.dag.1⟩ q.2 (dag_gt vγ)) vγ.wd vγ)
  | psi p n c =>
    refine ⟨p, n, c, vγ, rfl, ?_⟩
    rintro rfl
    exact hn (prop722 (psi_lt _ _ _ _ le_rfl vγ.1) hG')

/-- The one missing statement for N ≥ 2: (i+1)-stable elements of 𝒢^𝒲, i + 1 < N, are in 𝒲. -/
def Stb (N : ℕ) (h1 : 1 ≤ N) : Prop := ∀ i, i + 1 < N → ∀ s ∈ (TF N false h1).G (TF N false h1).WN1, StS i s.1 → s ∈ (TF N false h1).WN1
theorem Stb_one : Stb 1 le_rfl := fun i hi => absurd hi (by omega)

/-- **Main lemma** (instead of 7.33–7.39), without collapse, from `Stb` (which holds for N = 1): ψ_p^n(c) ∈ 𝒲 for p, n, c ∈ K = C^𝕀(𝒲). -/
theorem St (hN : Stb N h1) {c : TV N false} (hc : c ∈ CC (tI N false) (TF N false h1).WN1) : ∀ n ∈ CC (tI N false) (TF N false h1).WN1, ∀ p ∈ CC (tI N false) (TF N false h1).WN1, ∀ v : V N false (.psi p.1 n.1 c.1),
    (⟨_, v⟩ : TV N false) ∈ (TF N false h1).WN1 := by
  have hX : (TF N false h1).DN (TF N false h1).WN1 := DF.WN1_DN
  have z0 : t0 N false ∈ (TF N false h1).WN1 := zero_mem
  have woK : Wo (CC (tI N false) (TF N false h1).WN1) := prop713 hX z0 Om_mem
  obtain ⟨-, ac⟩ := woK hc
  induction ac with
  | intro c _ SIH' =>
  have SIH : ∀ q m h, ∀ v : V N false (.psi q m h), ev h < ev c.1 → (⟨q, v.psi.1⟩ : TV N false) ∈ CC (tI N false) (TF N false h1).WN1 →
      (⟨m, v.psi.2.1⟩ : TV N false) ∈ CC (tI N false) (TF N false h1).WN1 → (⟨h, v.psi.2.2⟩ : TV N false) ∈ CC (tI N false) (TF N false h1).WN1 → (⟨_, v⟩ : TV N false) ∈ (TF N false h1).WN1 :=
    fun q m h v l kq km kh => SIH' ⟨h, v.psi.2.2⟩ ⟨l, kh⟩ kh _ km _ kq v
  clear SIH'
  intro n hn
  obtain ⟨-, acn⟩ := woK hn
  induction acn with
  | intro n _ SSIH =>
  intro p hp v
  set x : TV N false := ⟨_, v⟩ with hx
  have xI : x < tI N false := lt_of_lt_of_le (show ev x.1 < ev p.1 from psi_lt _ _ _ _ le_rfl v.1) (le_I_of_sc (isSC_sub v.1))
  -- comparison of z = ψ_π^g(b) < x < π with x
  have cmp : ∀ π g b, ∀ vz : V N false (.psi π g b), ev (.psi π g b) < ev x.1 → ev x.1 < ev π →
      (∀ y ∈ (TF N false h1).WN1, ev y.1 < ev x.1 → ev y.1 < ev (.psi π g b)) →
      (ev b ≤ ev c.1 → (⟨π, vz.psi.1⟩ : TV N false) ∈ CC (tI N false) (TF N false h1).WN1 ∧ (⟨g, vz.psi.2.1⟩ : TV N false) ∈ CC (tI N false) (TF N false h1).WN1 ∧ (⟨b, vz.psi.2.2⟩ : TV N false) ∈ CC (tI N false) (TF N false h1).WN1) →
      (⟨_, vz⟩ : TV N false) ∈ (TF N false h1).WN1 := by
    intro π g b vz l1 l2 D kc
    obtain ⟨x1, x2, x3⟩ := Hz_own v v.psi.1.wd
    obtain ⟨o1, o2, o3⟩ := Hz_own vz vz.psi.1.wd
    have vis := fun (h : ev c.1 ≤ ev b) (u : TV N false) (hu : u ∈ CC (tI N false) (TF N false h1).WN1) (hz : Hz p.1 n.1 c.1 u.1) =>
      visit v vz h D u.1 u.2 (tI N false) (Or.inl rfl) xI.le hu hz
    rcases lt_trichotomy (ev c.1) (ev b) with l | l | l
    · -- c < b: impossible
      exfalso
      have k : Hz π g b x.1 := by
        show Klt _ (T.psi p.1 n.1 c.1) _ = true
        rw [Klt.eq_def]; simp only [Bool.and_eq_true, Bool.or_eq_true]
        exact Or.inr ⟨⟨⟨(good c.2.1 vz.psi.2.2.1).1.2 l, vis l.le p hp x1⟩, vis l.le c hc x3⟩, vis l.le n hn x2⟩
      exact absurd (Hz_lt vz x.2 vz.psi.1.wd k l2) (lt_asymm l1)
    · -- c = b
      obtain ⟨k1, k2, k3⟩ := kc l.ge
      have eb : c.1 = b := ev_inj' c.2 vz.psi.2.2 l
      rcases lt_trichotomy (ev p.1) (ev π) with q | q | q
      · exact absurd ((psi_lt _ _ _ _ le_rfl v.1).trans (Hz_lt vz p.2 vz.psi.1.wd (vis l.le p hp x1) q)) (lt_asymm l1)
      · have ep : p.1 = π := ev_inj' p.2 vz.psi.1 q
        rcases lt_trichotomy (ev g) (ev n.1) with r | r | r
        · subst eb; subst ep
          exact SSIH ⟨g, vz.psi.2.1⟩ ⟨r, k2⟩ k2 p hp vz
        · have eg : g = n.1 := ev_inj' vz.psi.2.1 n.2 r
          subst eb; subst ep; subst eg; exact absurd l1 (lt_irrefl _)
        · exfalso
          have nz : ∀ {q}, q = T.Om ∨ q = T.I → q = p.1 → False := by
            rintro q hq rfl
            have w := v.psi.1.wd
            have e1 : n.1 = .zero ∧ g = .zero := by
              have a1 := isOT_psi v.1 w
              have a2 := isOT_psi vz.1 vz.psi.1.wd
              rcases hq with hq | hq <;> rw [← ep, hq] at a2 <;> rw [hq] at a1 <;> simp at a1 a2 <;> exact ⟨a1, a2⟩
            rw [e1.1, e1.2] at r; exact lt_irrefl _ r
          have kn := vis l.le n hn x2
          have ne : T.psi p.1 n.1 c.1 ≠ T.psi π g b := fun h => absurd l1 (by rw [show x.1 = T.psi π g b from h]; exact lt_irrefl _)
          have : lt (T.psi p.1 n.1 c.1) (T.psi π g b) = true := by
            rw [ltAP_ltSC rfl rfl, ltSC_mid (Or.inr ⟨_, _, _, rfl, fun h => nz (Or.inl rfl) h.symm⟩)
              (Or.inr ⟨_, _, _, rfl, fun h => nz (Or.inl rfl) (h.symm.trans ep.symm)⟩) v.wd vz.wd ne]
            have : case5 (T.psi p.1 n.1 c.1) (T.psi π g b) = true := by
              rw [case5.eq_def]
              simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              exact Or.inl (Or.inr ⟨⟨⟨eb, ep⟩, kn⟩, (good n.2.1 vz.psi.2.1.1).1.2 r⟩)
            simp [this]
          exact absurd ((good v.1 vz.1).1.1 this) (lt_asymm l1)
      · have h := (Hz_iff_un vz vz.psi.1 vz.psi.1.wd).1 o1
        exact absurd (hull_lt v v.psi.1.wd l.ge (Hull_mono le_rfl l1.le h) q) (lt_asymm l2)
    · obtain ⟨k1, k2, k3⟩ := kc l.le
      exact SIH π g b vz l k1 k2 k3
  -- elements of 𝒢^𝒲 below x and above 𝒲 ∩ x are ≺ x
  have und : ∀ γ : TV N false, γ ∈ (TF N false h1).G (TF N false h1).WN1 → γ < x → (∀ y ∈ (TF N false h1).WN1, y < x → y < γ) → γ ∉ (TF N false h1).WN1 → Und x.1 γ.1 := by
    intro γ gG γx A bad
    obtain ⟨π, g, b, vγ, rfl, hπ⟩ := bad_shape gG bad
    have gC := gG.2.1.resolve_left (fun h => lt_irrefl _ h.2)
    rcases lt_or_ge (ev x.1) (ev π) with l | l
    · refine absurd (cmp π g b vγ γx l (fun y hy h => A y hy h) (fun hb => ?_)) bad
      obtain ⟨o1, o2, o3⟩ := Hz_own vγ vγ.psi.1.wd
      have rc : RC N (T.psi π g b) (fun u => True ∧ Hz π g b u) :=
        RC_Klt vγ rfl vγ.psi.2.2 (fun _ => True) ⟨fun _ _ => ⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩, fun _ _ => trivial,
          fun _ _ _ => ⟨trivial, trivial, trivial⟩⟩ (fun _ _ _ _ h => h)
      have up := upK (h1 := h1) (a := ⟨_, vγ⟩) rc (fun u _ hu l => gG.2.2 u hu l) (fun q m h vu r l kq km kh =>
        SIH q m h vu ((Klt_psi vu vγ vγ.psi.2.2 r.2 l).1.trans_le hb) kq km kh)
      exact ⟨up π _ ⟨trivial, o1⟩ gC.2.1, up g _ ⟨trivial, o2⟩ gC.2.2.1, up b _ ⟨trivial, o3⟩ gC.2.2.2⟩
    · have hI : π ≠ .I := by rintro rfl; exact absurd (lt_of_le_of_lt (show tI N false ≤ x from l) xI) (lt_irrefl _)
      obtain ⟨k, t, tp, vt, tl⟩ := psi_top vγ hπ hI
      refine (chain (γ := ⟨_, vγ⟩) (x := x) (fun y hy l => gG.2.2 y hy l) A ?_ π vγ.psi.1 gC.2.1 (psi_lt _ _ _ _ le_rfl vγ.1) l
        ⟨k, t, tp, vt, tl⟩ (Or.inl rfl)).elim (fun e => Or.inl e) (fun e => Or.inr e)
      intro q' m d vq hu lq lq' c1 c2 c3
      have γq : ev (T.psi π g b) < ev (T.psi q' m d) := by
        by_contra hc
        exact hc (Und_lt _ vγ hu)
      refine cmp q' m d vq lq lq' (fun y hy h => lt_trans (show ev y.1 < ev (T.psi π g b) from A y hy h) γq) (fun hd => ?_)
      obtain ⟨o1, o2, o3⟩ := Hz_own vq vq.psi.1.wd
      obtain ⟨r1, r2, r3⟩ := RH_comp vq _ vγ hu
      have ge : ∀ u, V N false u → RH (.psi q' m d) (.psi π g b) u → ¬ ev u < ev (T.psi π g b) → ¬ ev u < ev (T.psi q' m d) :=
        fun u vu r h h' => h (RH_lt vu _ vγ r h')
      have rc := RC_Klt (a := T.psi π g b) vq rfl vq.psi.2.2 _ (RH_RC _ vγ) (fun u vu r _ => ge u vu r)
      have up := upK (h1 := h1) (a := ⟨_, vγ⟩) rc (fun u _ hu l => gG.2.2 u hu l) (fun q m' h vu r l kq km kh =>
        SIH q m' h vu ((Klt_psi vu vq vq.psi.2.2 r.2 (ge _ vu r.1 l)).1.trans_le hd) kq km kh)
      exact ⟨up q' _ ⟨r1, o1⟩ c1, up m _ ⟨r2, o2⟩ c2, up d _ ⟨r3, o3⟩ c3⟩
  -- their codes are in K
  have code : ∀ π g b, ∀ vγ : V N false (.psi π g b), (⟨_, vγ⟩ : TV N false) ∈ (TF N false h1).G (TF N false h1).WN1 → Und x.1 (.psi π g b) →
      (⟨g, vγ.psi.2.1⟩ : TV N false) ∈ CC (tI N false) (TF N false h1).WN1 := by
    intro π g b vγ gG hu
    have gC := gG.2.1.resolve_left (fun h => lt_irrefl _ h.2)
    obtain ⟨o1, o2, o3⟩ := Hz_own vγ vγ.psi.1.wd
    obtain ⟨q, y, e, rfl⟩ : ∃ q y e, π = .psi q y e := by
      rcases hu with h | h
      · exact ⟨_, _, _, h⟩
      · cases π with
        | psi q y e => exact ⟨_, _, _, rfl⟩
        | _ => exact h.elim
    have hp0 : p0 (.psi q y e) = p0 x.1 := by
      rcases hu with h | h
      · rw [h]
      · exact Und_p0 _ h
    have x13 := (step_cond vγ).2
    rw [hp0] at x13
    have pn : p.1 ≠ .Om ∧ p.1 ≠ .I := by
      have : ∀ γ, V N false γ → Und x.1 γ → p.1 ≠ .Om ∧ p.1 ≠ .I := by
        intro γ
        induction γ with
        | psi r m d ih _ _ =>
          rintro vr (h | h)
          · subst h
            obtain ⟨k, t, tp, -⟩ := psi_top vr (by simp [hx]) (by simp [hx])
            constructor <;> intro h' <;> simp [hx, top, h'] at tp
          · exact ih vr.psi.1 h
        | _ => intro _ h; exact h.elim
      exact this _ vγ hu
    have lp0 : ev (p0 x.1) ≤ ev c.1 := p0_le v pn.1 pn.2
    have rc1 : RC N (T.psi (.psi q y e) g b) (fun u => True ∧ Hz (.psi q y e) g b u) :=
      RC_Klt vγ rfl vγ.psi.2.2 (fun _ => True) ⟨fun _ _ => ⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩, fun _ _ => trivial,
        fun _ _ _ => ⟨trivial, trivial, trivial⟩⟩ (fun _ _ _ _ h => h)
    have ge : ∀ u, V N false u → (True ∧ Hz (.psi q y e) g b u) → ¬ ev u < ev (T.psi (.psi q y e) g b) → ¬ ev u < ev (T.psi q y e) :=
      fun u vu r h h' => h (Hz_lt vγ vu vγ.psi.1.wd r.2 h')
    have rc := RC_Klt (a := T.psi (.psi q y e) g b) vγ.psi.1 rfl (V_p0 x.2) _ rc1 (fun u vu r _ => ge u vu r)
    exact upK (h1 := h1) (a := ⟨_, vγ⟩) rc (fun u _ hu l => gG.2.2 u hu l) (fun q m' h vu r l kq km kh =>
      SIH q m' h vu ((Klt_psi vu vγ.psi.1 (V_p0 x.2) r.2 (ge _ vu r.1 l)).1.trans_le lp0) kq km kh) g _ ⟨⟨trivial, o2⟩, x13⟩ gC.2.2.1
  -- there are none, by induction on the code
  have none : ∀ k : TV N false, k ∈ CC (tI N false) (TF N false h1).WN1 → ∀ γ : TV N false, γ ∈ (TF N false h1).G (TF N false h1).WN1 → γ < x → (∀ y ∈ (TF N false h1).WN1, y < x → y < γ) →
      (∃ π b, γ.1 = .psi π k.1 b) → γ ∈ (TF N false h1).WN1 := by
    intro k hk
    obtain ⟨-, ack⟩ := woK hk
    induction ack with
    | intro k _ ihk =>
    intro γ gG γx A hγ
    by_contra bad
    have hu := und γ gG γx A bad
    obtain ⟨π, b, eγ⟩ := hγ
    obtain ⟨γ, vγ⟩ := γ
    simp only at eγ; subst eγ
    refine bad (key2 (η := ⟨_, vγ⟩) rfl vγ.wd gG (fun γ' gG' l' A' => ?_) (fun i hi s hs h _ => hN i hi s hs h) (nc_false _))
    by_contra bad'
    have A'' : ∀ y ∈ (TF N false h1).WN1, y < x → y < γ' := fun y hy h => A' y hy (A y hy h)
    have hu' := und γ' gG' (lt_trans l' γx) A'' bad'
    obtain ⟨π', g', b', vγ', rfl, hπ'⟩ := bad_shape gG' bad'
    have gC := gG'.2.1.resolve_left (fun h => lt_irrefl _ h.2)
    -- γ' ≺ γ
    have hr : Und (.psi π k.1 b) (.psi π' g' b') := by
      have tr : ∀ q' m d, ∀ vq : V N false (.psi q' m d), RH (.psi q' m d) (.psi π' g' b') q' ∧ RH (.psi q' m d) (.psi π' g' b') m ∧
          RH (.psi q' m d) (.psi π' g' b') d ∨ (T.psi q' m d = .psi π' g' b') →
          ev (.psi q' m d) < ev (.psi π k.1 b) → ev (T.psi π k.1 b) < ev q' →
          InC (imv (TF N false h1).WN1) (.psi π' g' b') q' → InC (imv (TF N false h1).WN1) (.psi π' g' b') m → InC (imv (TF N false h1).WN1) (.psi π' g' b') d → (⟨_, vq⟩ : TV N false) ∈ (TF N false h1).WN1 := by
        intro q' m d vq hR lq lq' c1 c2 c3
        obtain ⟨o1, o2, o3⟩ := Hz_own vq vq.psi.1.wd
        refine gG.2.2 ⟨_, vq⟩ ?_ lq
        rcases hR with ⟨r1, r2, r3⟩ | e
        · have ge : ∀ u, V N false u → RH (.psi q' m d) (.psi π' g' b') u → ¬ ev u < ev (T.psi π' g' b') → ¬ ev u < ev (T.psi q' m d) :=
            fun u vu r h h' => h (RH_lt vu _ vγ' r h')
          have rc := RC_Klt (a := T.psi π' g' b') vq rfl vq.psi.2.2 _ (RH_RC _ vγ') (fun u vu r _ => ge u vu r)
          have up := transA (h1 := h1) (a := ⟨_, vγ'⟩) (b := ⟨_, vγ⟩) rc (fun u _ hu l => gG'.2.2 u hu l) (fun u vu r l => by
            by_contra hc; push Not at hc
            exact ge u vu r.1 l (Hz_lt vq vu vq.psi.1.wd r.2 (hc.trans lq')))
          exact Or.inr ⟨lq', up q' vq.psi.1 ⟨r1, o1⟩ c1, up m vq.psi.2.1 ⟨r2, o2⟩ c2, up d vq.psi.2.2 ⟨r3, o3⟩ c3⟩
        · simp only [T.psi.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
          have rc : RC N (T.psi q' m d) (fun u => True ∧ Hz q' m d u) :=
            RC_Klt vq rfl vq.psi.2.2 (fun _ => True) ⟨fun _ _ => ⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩, fun _ _ => trivial,
              fun _ _ _ => ⟨trivial, trivial, trivial⟩⟩ (fun _ _ _ _ h => h)
          have up := transA (h1 := h1) (a := ⟨_, vq⟩) (b := ⟨_, vγ⟩) rc (fun u _ hu l => gG'.2.2 u hu l) (fun u vu r l => by
            by_contra hc; push Not at hc
            exact l (Hz_lt vq vu vq.psi.1.wd r.2 (hc.trans lq')))
          exact Or.inr ⟨lq', up q' vq.psi.1 ⟨trivial, o1⟩ c1, up m vq.psi.2.1 ⟨trivial, o2⟩ c2, up d vq.psi.2.2 ⟨trivial, o3⟩ c3⟩
      rcases lt_or_ge (ev (T.psi π k.1 b)) (ev π') with l | l
      · exact absurd (tr π' g' b' vγ' (Or.inr rfl) l' l gC.2.1 gC.2.2.1 gC.2.2.2) bad'
      · have hI : π' ≠ .I := by
          rintro rfl; exact absurd (lt_of_le_of_lt (show tI N false ≤ ⟨_, vγ⟩ from l) gG.1) (lt_irrefl _)
        obtain ⟨j, t, tp, vt, tl⟩ := psi_top vγ' hπ' hI
        refine (chain (γ := ⟨_, vγ'⟩) (x := ⟨_, vγ⟩) (fun y hy l => gG'.2.2 y hy l) A' ?_ π' vγ'.psi.1 gC.2.1 (psi_lt _ _ _ _ le_rfl vγ'.1) l
          ⟨j, t, tp, vt, tl⟩ (Or.inl rfl)).elim (fun e => Or.inl e) (fun e => Or.inr e)
        intro q' m d vq hu lq lq' c1 c2 c3
        exact tr q' m d vq (Or.inl (RH_comp vq _ vγ' hu)) lq lq' c1 c2 c3
    have gk : (⟨g', vγ'.psi.2.1⟩ : TV N false) < k := Und_code _ vγ' hr _ _ _ rfl
    have kg := code π' g' b' vγ' gG' hu'
    exact bad' (ihk ⟨g', vγ'.psi.2.1⟩ ⟨gk, kg⟩ kg _ gG' (lt_trans l' γx) A'' ⟨π', b', rfl⟩)
  -- x ∈ 𝒢^𝒲
  have Kx : ∀ u ∈ CC (tI N false) (TF N false h1).WN1, u ∈ CC x (TF N false h1).WN1 := fun u hu => DF.C_anti hX xI.le hu
  have xG : x ∈ (TF N false h1).G (TF N false h1).WN1 := by
    refine ⟨xI, Or.inr ⟨psi_lt _ _ _ _ le_rfl v.1, Kx p hp, Kx n hn, Kx c hc⟩, ?_⟩
    refine closed_ind hX z0 (fun z sz hz l LIH => ?_)
    obtain ⟨z, vz⟩ := z
    cases z with
    | zero | add _ _ | phi _ _ => cases sz
    | Om => exact Om_mem
    | I => exact absurd (lt_trans l xI) (lt_irrefl _)
    | dag i t | Ib t | dc i t u =>
      rcases hz with q | q
      · exact (mem_imv (⟨_, vz⟩ : TV N false)).1 q.1
      · exact absurd l (not_lt.2 q.1)
    | psi π g b =>
      rcases id hz with q | q
      · exact (mem_imv (⟨_, vz⟩ : TV N false)).1 q.1
      by_cases D : ∃ y ∈ (TF N false h1).WN1, (⟨_, vz⟩ : TV N false) ≤ y ∧ y < x
      · obtain ⟨y, y1, y2, y3⟩ := D
        exact DF.prop711 hX y1 y2 (DF.C_anti hX y3.le hz)
      push Not at D
      refine cmp π g b vz l q.1 (fun y hy h => by by_contra hc; exact absurd h (not_lt.2 (D y hy (not_lt.1 hc)))) (fun hb => ?_)
      obtain ⟨o1, o2, o3⟩ := Hz_own vz vz.psi.1.wd
      have rc := RC_Klt (a := x.1) vz rfl vz.psi.2.2 _ (RC_size x.1 (sizeOf (T.psi π g b))) (fun u vu r _ h h' => h (h'.trans l))
      have up := upK (h1 := h1) (a := x) rc (fun u r hu l => LIH u r.1 hu l) (fun q m h vu r l' kq km kh =>
        SIH q m h vu ((Klt_psi vu vz vz.psi.2.2 r.2 (fun h => l' (h.trans l))).1.trans_le hb) kq km kh)
      exact ⟨up π _ ⟨by simp; omega, o1⟩ q.2.1, up g _ ⟨by simp; omega, o2⟩ q.2.2.1, up b _ ⟨by simp, o3⟩ q.2.2.2⟩
  refine key2 (η := x) rfl v.wd xG (fun γ gG γx A => ?_) (fun i hi s hs h _ => hN i hi s hs h) (nc_false _)
  by_contra bad
  have hu := und γ gG γx A bad
  obtain ⟨π, g, b, vγ, rfl, hπ⟩ := bad_shape gG bad
  exact bad (none ⟨g, vγ.psi.2.1⟩ (code π g b vγ gG hu) _ gG γx A ⟨π, b, rfl⟩)

/-- Every collapse-free term is in C^𝕀(𝒲). -/
theorem all_K (hN : Stb N h1) : ∀ u : T, ∀ vu : V N false u, (⟨u, vu⟩ : TV N false) ∈ CC (tI N false) (TF N false h1).WN1 := by
  have hX : (TF N false h1).DN (TF N false h1).WN1 := DF.WN1_DN
  intro u
  induction u with
  | zero | Om | I => intros; exact trivial
  | Ib t _ | dc i t w _ _ => intro v; have := v.2; simp [idx] at this
  | add x y i1 i2 => intro v; exact Or.inr ⟨i1 v.add.1, i2 v.add.2⟩
  | phi x y i1 i2 => intro v; exact Or.inr ⟨i1 v.phi.1, i2 v.phi.2⟩
  | dag i t i1 =>
    intro v
    have hI : (⟨_, v⟩ : TV N false) < tI N false := lt_of_le_of_ne (le_I_of_sc rfl) (fun e => by
      have := congrArg TV.val e; cases this)
    have tW := K_lt hX zero_mem Om_mem _ (i1 v.dag.1) (lt_trans (show (⟨t, v.dag.1⟩ : TV N false) < ⟨_, v⟩ from dag_gt v) hI)
    exact K_of_mem hX (lemma720 tW v.wd v)
  | psi p n c i1 i2 i3 =>
    intro v
    exact K_of_mem hX (St hN (c := ⟨c, v.psi.2.2⟩) (i3 v.psi.2.2) ⟨n, v.psi.2.1⟩ (i2 v.psi.2.1) ⟨p, v.psi.1⟩ (i1 v.psi.1) v)
end

/-- Well-foundedness of the collapse-free part of OT(𝕀_N) from `Stb`, by distinguished sets.  Coded terms.
    `LC` is used for facts about the order of Def. 3.35. -/
theorem wf_of_Stb (hN : Stb N h1) : WellFounded (fun x y : TV N false => x < y) := by
  have hX : (TF N false h1).DN (TF N false h1).WN1 := DF.WN1_DN
  have wo := prop713 hX zero_mem Om_mem
  have all : ∀ a : TV N false, a ∈ W (CC (tI N false) (TF N false h1).WN1) → Acc (fun x y : TV N false => x < y) a := by
    rintro a ⟨-, ac⟩
    induction ac with
    | intro a _ ih => exact Acc.intro _ (fun y hy => ih y ⟨hy, all_K hN y.1 y.2⟩)
  exact ⟨fun a => all a (wo (all_K hN a.1 a.2))⟩
/-- **Well-foundedness of the collapse-free part of OT(𝕀₁)**, by distinguished sets. -/
theorem wf_collapse_free : WellFounded (fun x y : TV 1 false => x < y) := wf_of_Stb Stb_one
#print axioms wf_collapse_free
end Z2Consistency.Dist
