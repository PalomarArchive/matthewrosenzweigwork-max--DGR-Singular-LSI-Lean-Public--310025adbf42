import RieszPoincare.Providers.EuclidReplGap.Setup

/-!
# Kernel bounds for the Euclidean replacement process (E-18)

Source: §4.3, `pr:euclidean-bulk#kernel-bounds` (L2390–L2407), on the template of the torus
remainder kernel (App. A, L4500–L4561; torus file `TorusRemainder.lean`, whose generic section is
re-derived here because the torus file's import closure is torus-specific).

* generic: the masked kernel `maskT = 1{X+z adm} 1{X+v adm} (1 - e^{-aG} 1{X+z+v adm})`, its joint
  weight, symmetry, measurability; the forbidden-insertion mass (L2367–L2373);
* Euclidean: for `σ` with `∫⁻ g dσ ≤ Q ∫⁻ g dx` (bounded density, `σ(ℝ^d) = 1`), the row masses
  `∫ aG(z,·) dσ ≤ aΓ`, `Γ = b (Q ω(1) + 1)`, `ω(L) = ∫_{|w|<L} |w|^{-s} dw`;
  `∫ |aG - K_a| dσ ≤ Q a b ω(δ) + (a b δ^{-s})²` when `a b δ^{-s} ≤ 1` (splitting at distance `δ`,
  `|e^{-g} - 1 + g| ≤ g²` for `g ≤ 1`, L2391–L2397); `∫ |K_a H_X| dσ ≤ Q a b ω(√d L₀)` (nearly
  saturated cubes have side `≤ L₀`, L2398–L2400);
* `kernel_upper`: `⟨F, T_X F⟩ ≤ (aΓ + ∑_{k_j ≤ N+1} Q 2^{-jd}) ‖F‖²` (`0 ≤ T ≤ K_a + H_X`);
* `kernel_lower`: `⟨F, T_X F⟩ ≥ -(2 Q a b ω(δ) + (a b δ^{-s})²) ‖F‖²`, `δ = √d L₀`, given the
  positive semidefiniteness of `G` on `L²(σ)` (supplied in `Gap.lean` from
  `riesz_kernel_psd_L2`).
-/

set_option autoImplicit false

open MeasureTheory Set Finset
open scoped ENNReal

namespace RieszPoincare.Providers.EuclidReplGap

open RieszPoincare.Providers.PeriodicBulk
open RieszPoincare.Providers.EuclidBulk (dyadicIndex dyadicCell bulkCap volume_dyadicCell
  measurableSet_dyadicCell)
open RieszPoincare.Providers.EuclidBulkCore (euG gridLevel)

attribute [local instance] occDec

/-! ### Generic masked kernel (same as the torus generic section) -/

section Generic

variable {Ω : Type*} {N : ℕ} (G : Ω → Ω → ℝ) (a : ℝ) (adm : ∀ n, (Fin n → Ω) → Prop)
  [∀ n Y, Decidable (adm n Y)]

/-- Indicator that the single insertion `X + z` is admissible. -/
noncomputable def insA (X : Fin N → Ω) (z : Ω) : ℝ := if adm (N + 1) (addPt X z) then 1 else 0

/-- Masked remainder kernel `1{X+z adm} 1{X+v adm} (1 - e^{-aG(z,v)} 1{X+z+v adm})`. -/
noncomputable def maskT (X : Fin N → Ω) (z v : Ω) : ℝ :=
  insA adm X z * insA adm X v * gibbsT G a adm X z v

lemma insA_mem (X : Fin N → Ω) (z : Ω) : insA adm X z = 0 ∨ insA adm X z = 1 := by
  unfold insA; split_ifs <;> simp

/-- The masked kernel has the same joint weight as `gibbsT`. -/
lemma jointW_maskT (ρ : (Fin N → Ω) → ℝ) (p : (Fin N → Ω) × (Fin 2 → Ω)) :
    jointW ρ (gibbsB G a adm) (maskT G a adm) p = jointW ρ (gibbsB G a adm) (gibbsT G a adm) p := by
  obtain ⟨X, Z⟩ := p
  simp only [jointW, maskT, insA, gibbsB]
  by_cases h0 : adm (N + 1) (addPt X (Z 0)) <;> by_cases h1 : adm (N + 1) (addPt X (Z 1)) <;>
    simp [h0, h1]

lemma maskT_mem (ha : 0 ≤ a) (hG0 : ∀ x y, 0 ≤ G x y) (X : Fin N → Ω) (z v : Ω) :
    0 ≤ maskT G a adm X z v ∧ maskT G a adm X z v ≤ 1 := by
  have h := gibbsT_mem G a adm ha hG0 X z v
  unfold maskT
  rcases insA_mem adm X z with hz | hz <;> rcases insA_mem adm X v with hv | hv <;>
    simp [hz, hv, h.1, h.2]

lemma maskT_symm (hG : ∀ x y, G x y = G y x)
    (hperm : ∀ n (Y : Fin n → Ω) (e : Equiv.Perm (Fin n)), adm n (Y ∘ e) ↔ adm n Y)
    (X : Fin N → Ω) (z v : Ω) : maskT G a adm X z v = maskT G a adm X v z := by
  unfold maskT gibbsT
  have : adm (N + 2) (addPt (addPt X z) v) ↔ adm (N + 2) (addPt (addPt X v) z) := by
    rw [← addPt_swap_last X z v, hperm]
  rw [hG z v]
  by_cases h : adm (N + 2) (addPt (addPt X z) v)
  · rw [if_pos h, if_pos (this.1 h)]; ring
  · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]; ring

lemma jointW_const_mul' (c : ℝ) (ρ : (Fin N → Ω) → ℝ)
    (b : (Fin N → Ω) × Ω → ℝ) (Tk : (Fin N → Ω) → Ω → Ω → ℝ) (p : (Fin N → Ω) × (Fin 2 → Ω)) :
    jointW (fun X => c * ρ X) b Tk p = c * jointW ρ b Tk p := by
  unfold jointW; ring

variable [MeasurableSpace Ω] (hGm : Measurable fun q : Ω × Ω => G q.1 q.2)
  (hadm : ∀ n, MeasurableSet {Y : Fin n → Ω | adm n Y})

include hadm in
lemma measurable_insA (X : Fin N → Ω) : Measurable (insA adm X) := by
  unfold insA
  exact Measurable.ite ((measurable_addPt.comp (measurable_const.prodMk measurable_id))
    (hadm (N + 1))) measurable_const measurable_const

include hGm hadm in
lemma measurable_maskT :
    Measurable fun q : (Fin N → Ω) × (Ω × Ω) => maskT G a adm q.1 q.2.1 q.2.2 := by
  have hA : ∀ (f : (Fin N → Ω) × (Ω × Ω) → Ω), Measurable f →
      Measurable fun q : (Fin N → Ω) × (Ω × Ω) => insA adm q.1 (f q) := by
    intro f hf
    unfold insA
    exact Measurable.ite ((measurable_addPt.comp (measurable_fst.prodMk hf)) (hadm (N + 1)))
      measurable_const measurable_const
  have hT : Measurable fun q : (Fin N → Ω) × (Ω × Ω) => gibbsT G a adm q.1 q.2.1 q.2.2 := by
    unfold gibbsT
    have h2 : Measurable fun q : (Fin N → Ω) × (Ω × Ω) => addPt (addPt q.1 q.2.1) q.2.2 :=
      measurable_addPt.comp ((measurable_addPt.comp (measurable_fst.prodMk
        (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))
    exact measurable_const.sub ((measurable_const.mul (hGm.comp measurable_snd)).exp.mul
      (Measurable.ite (h2 (hadm (N + 2))) measurable_const measurable_const))
  unfold maskT
  exact ((hA _ (measurable_fst.comp measurable_snd)).mul
    (hA _ (measurable_snd.comp measurable_snd))).mul hT

end Generic

section Forbidden

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι]
  (σ : Measure Ω) [IsFiniteMeasure σ]
  (idx : ℕ → Ω → ι) (hidx : ∀ j, Measurable (idx j)) (J : ℕ) (kcap : ℕ → ℕ)
  (hk : ∀ j, 0 < kcap j) (m : ℕ → ℝ) (hcell : ∀ j κ, σ.real (idx j ⁻¹' {κ}) ≤ m j)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
include hk hcell in
/-- **Forbidden insertion mass** (L2367–L2373): for admissible `W` of `N` sites,
`σ{z : W + z not admissible} ≤ ∑_{j ≤ J} (N/k_j) m_j`. -/
lemma forbidden_mass_le' {N : ℕ} (W : Fin N → Ω) (hW : occAdm idx J kcap N W) (w₀ : Ω) :
    σ {z | ¬ occAdm idx J kcap (N + 1) (addPt W z)} ≤
      ENNReal.ofReal (∑ j ∈ range (J + 1), (N : ℝ) / kcap j * m j) := by
  set X' : Fin (N + 1) → Ω := addPt W w₀
  have hupd : ∀ z, Function.update X' (Fin.last N) z = addPt W z := fun z => by
    simp only [X', addPt]; exact Fin.update_snoc_last _ _ _
  have hcnt : ∀ j κ, cntm idx (Fin.last N) j X' κ = cellCount idx j W κ := by
    intro j κ
    have h1 := cellCount_update idx (Fin.last N) j X' w₀ κ
    rw [hupd, cellCount_addPt] at h1
    omega
  have hY : ∀ j ≤ J, ∀ κ, cntm idx (Fin.last N) j X' κ ≤ kcap j := fun j hj κ => by
    rw [hcnt]; exact hW j hj κ
  have hsub := forbidden_subset idx J kcap hk (Fin.last N) X' hY
  simp_rw [hupd] at hsub
  set U' := ⋃ j ∈ range (J + 1), ⋃ κ ∈ satCells idx kcap (Fin.last N) j X', idx j ⁻¹' {κ}
  have hU' : σ.real U' ≤ ∑ j ∈ range (J + 1), (N : ℝ) / kcap j * m j := by
    refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hcard := card_satCells_mul_le idx kcap (Fin.last N) j X'
    have hkj : (0 : ℝ) < kcap j := by exact_mod_cast hk j
    have hm : 0 ≤ m j := measureReal_nonneg.trans (hcell j (idx j w₀))
    calc ∑ κ ∈ satCells idx kcap (Fin.last N) j X', σ.real (idx j ⁻¹' {κ})
        ≤ ∑ κ ∈ satCells idx kcap (Fin.last N) j X', m j :=
          Finset.sum_le_sum fun κ _ => hcell j κ
      _ = (satCells idx kcap (Fin.last N) j X').card * m j := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) / kcap j * m j := by
          refine mul_le_mul_of_nonneg_right ?_ hm
          rw [le_div_iff₀ hkj]
          have : ((satCells idx kcap (Fin.last N) j X').card * kcap j : ℕ) ≤ N := by
            have := hcard; simp only [Nat.add_sub_cancel] at this; exact this
          exact_mod_cast this
  calc σ {z | ¬ occAdm idx J kcap (N + 1) (addPt W z)} ≤ σ U' := measure_mono hsub
    _ = ENNReal.ofReal (σ.real U') := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hU'

end Forbidden

/-! ### The Euclidean kernel -/

section Euclid

variable {d : ℕ}

/-- `ω(L) = ∫_{|w| < L} |w|^{-s} dw`. -/
noncomputable def euω (d : ℕ) (s L : ℝ) : ℝ :=
  ∫ w in Metric.ball (0 : OneParticle d) L, ‖w‖ ^ (-s)

lemma integrableOn_ball_rpow (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s < d) (L : ℝ) :
    IntegrableOn (fun w : OneParticle d => ‖w‖ ^ (-s)) (Metric.ball 0 L) := by
  have h1 : Integrable ((Metric.ball (0 : OneParticle d) 1).indicator fun z => ‖z‖ ^ (-s)) :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2
      (TagEuclid.integrableOn_ball_rpow_neg hd hsd)
  have hc : IntegrableOn (fun _ : OneParticle d => (1 : ℝ)) (Metric.ball 0 L) :=
    integrableOn_const measure_ball_lt_top.ne
  refine (hc.add h1.integrableOn).mono'
    (measurable_norm.pow_const _).aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact TagEuclid.rpow_neg_le_one_add_indicator hs w

lemma euω_nonneg (s L : ℝ) : 0 ≤ euω d s L :=
  setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ => Real.rpow_nonneg (norm_nonneg _) _

lemma measurable_ballK (s L : ℝ) :
    Measurable ((Metric.ball (0 : OneParticle d) L).indicator fun w => ‖w‖ ^ (-s)) :=
  (measurable_norm.pow_const _).indicator Metric.isOpen_ball.measurableSet

lemma ballK_nonneg (s L : ℝ) (w : OneParticle d) :
    0 ≤ (Metric.ball (0 : OneParticle d) L).indicator (fun w => ‖w‖ ^ (-s)) w :=
  Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) w

lemma lintegral_ballK (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s < d) (L c : ℝ) (hc : 0 ≤ c) :
    ∫⁻ w, ENNReal.ofReal (c * (Metric.ball (0 : OneParticle d) L).indicator
      (fun w => ‖w‖ ^ (-s)) w) = ENNReal.ofReal (c * euω d s L) := by
  have hi : Integrable ((Metric.ball (0 : OneParticle d) L).indicator fun w => ‖w‖ ^ (-s)) :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 (integrableOn_ball_rpow hd hs hsd L)
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul c)
    (Filter.Eventually.of_forall fun w => mul_nonneg hc (ballK_nonneg s L w)),
    integral_const_mul, integral_indicator Metric.isOpen_ball.measurableSet]
  rfl

variable (σ : Measure (OneParticle d)) [IsProbabilityMeasure σ] (Q : ℝ)
  (hσQ : ∀ g : OneParticle d → ℝ≥0∞, ∫⁻ x, g x ∂σ ≤ ENNReal.ofReal Q * ∫⁻ x, g x)

include hσQ in
/-- Row mass for `σ ≤ Q dx`, `σ(ℝ^d) = 1`, of a kernel dominated by a translate plus a constant. -/
lemma row_transl (h : OneParticle d → ℝ) (hh0 : ∀ w, 0 ≤ h w) (c : ℝ) (hc : 0 ≤ c)
    (z : OneParticle d) (k : OneParticle d → ℝ) (hk : ∀ v, |k v| ≤ h (v - z) + c) :
    ∫⁻ v, ENNReal.ofReal |k v| ∂σ ≤
      ENNReal.ofReal Q * (∫⁻ w, ENNReal.ofReal (h w)) + ENNReal.ofReal c := by
  calc ∫⁻ v, ENNReal.ofReal |k v| ∂σ
      ≤ ∫⁻ v, (ENNReal.ofReal (h (v - z)) + ENNReal.ofReal c) ∂σ :=
        lintegral_mono fun v => by
          rw [← ENNReal.ofReal_add (hh0 _) hc]; exact ENNReal.ofReal_le_ofReal (hk v)
    _ = ∫⁻ v, ENNReal.ofReal (h (v - z)) ∂σ + ENNReal.ofReal c := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := by
        refine add_le_add ((hσQ _).trans_eq ?_) le_rfl
        rw [lintegral_sub_right_eq_self (fun w => ENNReal.ofReal (h w)) z]

omit [IsProbabilityMeasure σ] in
include hσQ in
lemma sigma_le_volume {A : Set (OneParticle d)} (hA : MeasurableSet A) :
    σ A ≤ ENNReal.ofReal Q * volume A := by
  have := hσQ (A.indicator 1)
  rwa [lintegral_indicator_one hA, lintegral_indicator_one hA] at this

omit [IsProbabilityMeasure σ] in
include hσQ in
lemma sigma_cell_le (hQ : 0 ≤ Q) (j : ℕ) (κ : Fin d → ℤ) :
    σ (dyadicCell d j κ) ≤ ENNReal.ofReal (Q * ((2 : ℝ) ^ j)⁻¹ ^ d) := by
  have h := sigma_le_volume σ Q hσQ (measurableSet_dyadicCell d j κ)
  rwa [volume_dyadicCell, ← ENNReal.ofReal_mul hQ] at h

/-- `Γ = b (Q ω(1) + 1)`, the row bound `sup_y ∫ G(·, y) dσ ≤ Γ`. -/
noncomputable def euΓ (d : ℕ) (s b Q : ℝ) : ℝ := b * (Q * euω d s 1 + 1)

lemma euΓ_nonneg (s : ℝ) {b Q : ℝ} (hb : 0 ≤ b) (hQ : 0 ≤ Q) : 0 ≤ euΓ d s b Q :=
  mul_nonneg hb (add_nonneg (mul_nonneg hQ (euω_nonneg s 1)) zero_le_one)

variable (hd : 1 ≤ d) {s b : ℝ} (hs : 0 < s) (hsd : s < d) (hb : 0 ≤ b) (hQ : 0 ≤ Q)

include hσQ hd hs hsd hb hQ in
/-- Row mass of `aG`: `≤ aΓ`. -/
lemma row_aG (a : ℝ) (ha : 0 ≤ a) (z : OneParticle d) :
    ∫⁻ v, ENNReal.ofReal |a * euG s b z v| ∂σ ≤ ENNReal.ofReal (a * euΓ d s b Q) := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have h := row_transl σ Q hσQ (fun w => (a * b) * (Metric.ball (0 : OneParticle d) 1).indicator
      (fun w => ‖w‖ ^ (-s)) w) (fun w => mul_nonneg hab (ballK_nonneg s 1 w)) (a * b) hab z
      (fun v => a * euG s b z v) (fun v => by
        have h1 := TagEuclid.rpow_neg_le_one_add_indicator hs.le (v - z)
        unfold euG
        rw [abs_of_nonneg (mul_nonneg ha (mul_nonneg hb (Real.rpow_nonneg (norm_nonneg _) _))),
          norm_sub_rev]
        calc a * (b * ‖v - z‖ ^ (-s)) = (a * b) * ‖v - z‖ ^ (-s) := by ring
          _ ≤ (a * b) * (1 + (Metric.ball (0 : OneParticle d) 1).indicator
              (fun w => ‖w‖ ^ (-s)) (v - z)) := mul_le_mul_of_nonneg_left h1 hab
          _ = _ := by ring)
  beta_reduce at h
  have e : ∫⁻ w, ENNReal.ofReal ((a * b) * (Metric.ball (0 : OneParticle d) 1).indicator
      (fun w => ‖w‖ ^ (-s)) w) = ENNReal.ofReal ((a * b) * euω d s 1) :=
    lintegral_ballK hd hs.le hsd 1 (a * b) hab
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hQ, ← ENNReal.ofReal_add (mul_nonneg hQ (mul_nonneg hab
    (euω_nonneg s 1))) hab]
  congr 1; unfold euΓ; ring

include hσQ hd hs hsd hb hQ in
/-- Row mass of `aG - K_a`, split at distance `δ` (L2391–L2397). -/
lemma row_rem (a : ℝ) (ha : 0 ≤ a) (δ : ℝ) (hδ : 0 < δ) (hsmall : a * b * δ ^ (-s) ≤ 1)
    (z : OneParticle d) :
    ∫⁻ v, ENNReal.ofReal |a * euG s b z v - (1 - Real.exp (-(a * euG s b z v)))| ∂σ ≤
      ENNReal.ofReal (Q * (a * b * euω d s δ) + (a * b * δ ^ (-s)) ^ 2) := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have hc0 : 0 ≤ (a * b * δ ^ (-s)) ^ 2 := sq_nonneg _
  have h := row_transl σ Q hσQ (fun w => (a * b) * (Metric.ball (0 : OneParticle d) δ).indicator
      (fun w => ‖w‖ ^ (-s)) w) (fun w => mul_nonneg hab (ballK_nonneg s δ w))
      ((a * b * δ ^ (-s)) ^ 2) hc0 z
      (fun v => a * euG s b z v - (1 - Real.exp (-(a * euG s b z v)))) (fun v => by
        set g := a * euG s b z v with hgdef
        have hg0 : 0 ≤ g := mul_nonneg ha (euG_nonneg hb z v)
        have hgv : g = (a * b) * ‖v - z‖ ^ (-s) := by
          rw [hgdef]; unfold euG; rw [norm_sub_rev]; ring
        have e1 := Real.one_sub_le_exp_neg g
        have e2 := Real.exp_le_one_iff.2 (neg_nonpos.2 hg0)
        by_cases hv : v - z ∈ Metric.ball (0 : OneParticle d) δ
        · rw [Set.indicator_of_mem hv, ← hgv]
          rw [abs_le]; constructor <;> nlinarith
        · rw [Set.indicator_of_notMem hv, mul_zero, zero_add]
          rw [Metric.mem_ball, dist_zero_right, not_lt] at hv
          have hle : g ≤ a * b * δ ^ (-s) := by
            rw [hgv]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hδ hv (neg_nonpos.2 hs.le)) hab
          have hx : |-g| ≤ 1 := by rw [abs_neg, abs_of_nonneg hg0]; linarith
          have key := Real.abs_exp_sub_one_sub_id_le hx
          have heq : g - (1 - Real.exp (-g)) = Real.exp (-g) - 1 - -g := by ring
          rw [heq]
          refine key.trans ?_
          rw [neg_sq]
          exact pow_le_pow_left₀ hg0 hle 2)
  beta_reduce at h
  have e : ∫⁻ w, ENNReal.ofReal ((a * b) * (Metric.ball (0 : OneParticle d) δ).indicator
      (fun w => ‖w‖ ^ (-s)) w) = ENNReal.ofReal ((a * b) * euω d s δ) :=
    lintegral_ballK hd hs.le hsd δ (a * b) hab
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hQ, ← ENNReal.ofReal_add (mul_nonneg hQ (mul_nonneg hab
    (euω_nonneg s δ))) hc0]

/-- `K_a H_X`, the product kernel. -/
noncomputable def kaFail (s b K u : ℝ) (M N : ℕ) (a : ℝ) (X : Fin N → OneParticle d)
    (z v : OneParticle d) : ℝ :=
  (1 - Real.exp (-(a * euG s b z v))) *
    failK (fun j (x : OneParticle d) => dyadicIndex j x) (gridLevel s N)
      (fun j => bulkCap K u M N j) X z v

include hσQ hd hs hsd hb hQ in
/-- Row mass of `K_a H_X`: `≤ Q a b ω(√d L₀)` (L2398–L2400). -/
lemma row_kaFail (K : ℝ) (hK : 0 < K) (u : ℝ) (hu : 0 < u) (M N : ℕ) (hN : 0 < N)
    (a : ℝ) (ha : 0 ≤ a) (X : Fin N → OneParticle d) (z : OneParticle d) :
    ∫⁻ v, ENNReal.ofReal |kaFail s b K u M N a X z v| ∂σ ≤
      ENNReal.ofReal (Q * (a * b * euω d s (Real.sqrt d * (2 / K) ^ (1 / u)))) := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  set rad := Real.sqrt d * (2 / K) ^ (1 / u)
  have h := row_transl σ Q hσQ (fun w => (a * b) * (Metric.ball (0 : OneParticle d) rad).indicator
      (fun w => ‖w‖ ^ (-s)) w) (fun w => mul_nonneg hab (ballK_nonneg s rad w)) 0 le_rfl z
      (fun v => kaFail s b K u M N a X z v) (fun v => by
        set g := a * euG s b z v with hgdef
        have hg0 : 0 ≤ g := mul_nonneg ha (euG_nonneg hb z v)
        have hgv : g = (a * b) * ‖v - z‖ ^ (-s) := by
          rw [hgdef]; unfold euG; rw [norm_sub_rev]; ring
        have e1 := Real.one_sub_le_exp_neg g
        have e2 := Real.exp_le_one_iff.2 (neg_nonpos.2 hg0)
        have hF := failK_mem (fun j (x : OneParticle d) => dyadicIndex j x) (gridLevel s N)
          (fun j => bulkCap K u M N j) X z v
        have hI := mul_nonneg hab (ballK_nonneg s rad (v - z))
        unfold kaFail
        rw [add_zero, abs_of_nonneg (mul_nonneg (by linarith) hF.1)]
        by_cases h0 : failK (fun j (x : OneParticle d) => dyadicIndex j x) (gridLevel s N)
            (fun j => bulkCap K u M N j) X z v = 0
        · rw [h0, mul_zero]; exact hI
        obtain ⟨j, hj, hjv⟩ := failK_cell (fun j (x : OneParticle d) => dyadicIndex j x)
          (gridLevel s N) (fun j => bulkCap K u M N j) X h0
        have hjk := (Finset.mem_filter.1 hj).2
        have hnorm := dyadicIndex_norm_lt hd j v z hjv
        have hlev := bulkCap_level_le K hK M N hN u hu j hjk
        have hmem : v - z ∈ Metric.ball (0 : OneParticle d) rad := by
          rw [Metric.mem_ball, dist_zero_right]
          exact hnorm.trans_le (mul_le_mul_of_nonneg_left hlev (Real.sqrt_nonneg _))
        rw [Set.indicator_of_mem hmem, ← hgv]
        calc (1 - Real.exp (-g)) * _ ≤ (1 - Real.exp (-g)) * 1 :=
              mul_le_mul_of_nonneg_left hF.2 (by linarith)
          _ ≤ g := by linarith)
  beta_reduce at h
  have e : ∫⁻ w, ENNReal.ofReal ((a * b) * (Metric.ball (0 : OneParticle d) rad).indicator
      (fun w => ‖w‖ ^ (-s)) w) = ENNReal.ofReal ((a * b) * euω d s rad) :=
    lintegral_ballK hd hs.le hsd rad (a * b) hab
  rw [e, ENNReal.ofReal_zero, add_zero] at h
  refine h.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hQ]

lemma bulkCap_two_le {K u : ℝ} {M N : ℕ} (hM : 2 ≤ M) (j : ℕ) : 2 ≤ bulkCap K u M N j :=
  hM.trans (le_max_left _ _)

include hb in
/-- Pointwise `0 ≤ maskT ≤ aG + 1_{U_z}`, `U_z` the union of the cells of `z` at the levels with
`k_j ≤ N + 1` (`0 ≤ T ≤ K_a + H_X`). -/
lemma maskT_le (K u : ℝ) (M N : ℕ) (hM : 2 ≤ M) (a : ℝ) (ha : 0 ≤ a)
    (X : Fin N → OneParticle d) (z v : OneParticle d) :
    maskT (euG s b) a (eadm d s K u M N) X z v ≤
      a * euG s b z v + (⋃ j ∈ (Finset.range (gridLevel s N + 1)).filter
        (fun j => bulkCap K u M N j ≤ N + 1),
          (fun x : OneParticle d => dyadicIndex j x) ⁻¹' {dyadicIndex j z}).indicator 1 v := by
  have hG0 : 0 ≤ euG s b z v := euG_nonneg hb z v
  have haG : 0 ≤ a * euG s b z v := mul_nonneg ha hG0
  have hI : 0 ≤ (⋃ j ∈ (Finset.range (gridLevel s N + 1)).filter
      (fun j => bulkCap K u M N j ≤ N + 1),
        (fun x : OneParticle d => dyadicIndex j x) ⁻¹' {dyadicIndex j z}).indicator
      (1 : OneParticle d → ℝ) v := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hK1 := Real.one_sub_le_exp_neg (a * euG s b z v)
  have hnest : ∀ j j' (z v : OneParticle d), j' ≤ j → dyadicIndex j z = dyadicIndex j v →
      dyadicIndex j' z = dyadicIndex j' v := fun j j' z v hj h => dyadicIndex_nest j j' z v hj h
  have hk2 : ∀ j, 2 ≤ bulkCap K u M N j := bulkCap_two_le hM
  unfold maskT insA gibbsT
  by_cases hz : eadm d s K u M N (N + 1) (addPt X z)
  · by_cases hv : eadm d s K u M N (N + 1) (addPt X v)
    · rw [if_pos hz, if_pos hv]
      by_cases hzv : eadm d s K u M N (N + 2) (addPt (addPt X z) v)
      · rw [if_pos hzv, neg_mul]; linarith
      · rw [if_neg hzv]
        have h1 := failK_eq_one_of_not_adm (fun j (x : OneParticle d) => dyadicIndex j x)
          (gridLevel s N) (fun j => bulkCap K u M N j) hnest hk2 X hz hv hzv
        obtain ⟨j, hj, hjv⟩ := failK_cell (fun j (x : OneParticle d) => dyadicIndex j x)
          (gridLevel s N) (fun j => bulkCap K u M N j) X (z := z) (v := v) (by rw [h1]; norm_num)
        have hmem : v ∈ ⋃ j ∈ (Finset.range (gridLevel s N + 1)).filter
            (fun j => bulkCap K u M N j ≤ N + 1),
              (fun x : OneParticle d => dyadicIndex j x) ⁻¹' {dyadicIndex j z} := by
          simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
          exact ⟨j, hj, hjv⟩
        rw [Set.indicator_of_mem hmem, Pi.one_apply]; linarith
    · rw [if_neg hv, mul_zero, zero_mul]; linarith
  · rw [if_neg hz, zero_mul, zero_mul]; linarith

include hσQ hb hd hs hsd hQ in
/-- Row mass of the masked kernel: `≤ aΓ + ∑_{j ≤ J, k_j ≤ N+1} Q 2^{-jd}`. -/
lemma row_maskT (K u : ℝ) (M N : ℕ) (hM : 2 ≤ M) (a : ℝ) (ha : 0 ≤ a)
    (X : Fin N → OneParticle d) (z : OneParticle d) :
    ∫⁻ v, ENNReal.ofReal |maskT (euG s b) a (eadm d s K u M N) X z v| ∂σ ≤
      ENNReal.ofReal (a * euΓ d s b Q + ∑ j ∈ (Finset.range (gridLevel s N + 1)).filter
        (fun j => bulkCap K u M N j ≤ N + 1), Q * ((2 : ℝ) ^ j)⁻¹ ^ d) := by
  set S := (Finset.range (gridLevel s N + 1)).filter (fun j => bulkCap K u M N j ≤ N + 1)
  set U := ⋃ j ∈ S, (fun x : OneParticle d => dyadicIndex j x) ⁻¹' {dyadicIndex j z}
  have hU : MeasurableSet U := Finset.measurableSet_biUnion _ fun j _ =>
    (measurable_dyadicIndex j) (measurableSet_singleton _)
  have hG0 : ∀ v, 0 ≤ a * euG s b z v := fun v => mul_nonneg ha (euG_nonneg hb z v)
  have hpt : ∀ v, ENNReal.ofReal |maskT (euG s b) a (eadm d s K u M N) X z v| ≤
      ENNReal.ofReal |a * euG s b z v| + U.indicator 1 v := by
    intro v
    have hm := maskT_mem (euG s b) a (eadm d s K u M N) ha (fun x y => euG_nonneg hb x y) X z v
    have hle := maskT_le (s := s) hb K u M N hM a ha X z v
    rw [abs_of_nonneg hm.1, abs_of_nonneg (hG0 v)]
    by_cases hv : v ∈ U
    · rw [Set.indicator_of_mem hv, Pi.one_apply]
      exact (ENNReal.ofReal_le_one.2 hm.2).trans le_add_self
    · rw [Set.indicator_of_notMem hv, add_zero]
      rw [Set.indicator_of_notMem hv, add_zero] at hle
      exact ENNReal.ofReal_le_ofReal hle
  have hcell : ∀ j ∈ S, σ ((fun x : OneParticle d => dyadicIndex j x) ⁻¹' {dyadicIndex j z}) ≤
      ENNReal.ofReal (Q * ((2 : ℝ) ^ j)⁻¹ ^ d) := fun j _ =>
    sigma_cell_le σ Q hσQ hQ j (dyadicIndex j z)
  calc ∫⁻ v, ENNReal.ofReal |maskT (euG s b) a (eadm d s K u M N) X z v| ∂σ
      ≤ ∫⁻ v, (ENNReal.ofReal |a * euG s b z v| + U.indicator 1 v) ∂σ := lintegral_mono hpt
    _ = ∫⁻ v, ENNReal.ofReal |a * euG s b z v| ∂σ + σ U := by
        rw [lintegral_add_right _ (measurable_one.indicator hU), lintegral_indicator_one hU]
    _ ≤ ENNReal.ofReal (a * euΓ d s b Q) + ∑ j ∈ S, ENNReal.ofReal (Q * ((2 : ℝ) ^ j)⁻¹ ^ d) :=
        add_le_add (row_aG σ Q hσQ hd hs hsd hb hQ a ha z)
          ((measure_biUnion_finset_le S _).trans (Finset.sum_le_sum hcell))
    _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity), ← ENNReal.ofReal_add
          (mul_nonneg ha (euΓ_nonneg s hb hQ)) (Finset.sum_nonneg fun j _ => by positivity)]

include hσQ hb hd hs hsd hQ in
/-- **Upper kernel bound** `⟨F, T_X F⟩ ≤ D ‖F‖²`, `D = aΓ + ∑_{j ≤ J, k_j ≤ N+1} Q 2^{-jd}`
(the upper half of `pr:euclidean-bulk#kernel-bounds`). -/
theorem kernel_upper (K u : ℝ) (M N : ℕ) (hM : 2 ≤ M) (a : ℝ) (ha : 0 ≤ a)
    (X : Fin N → OneParticle d) (F : OneParticle d → ℝ) (hFm : Measurable F)
    (hF2 : Integrable (fun z => F z ^ 2) σ) :
    kform σ (maskT (euG s b) a (eadm d s K u M N) X) F F ≤
      (a * euΓ d s b Q + ∑ j ∈ (Finset.range (gridLevel s N + 1)).filter
        (fun j => bulkCap K u M N j ≤ N + 1), Q * ((2 : ℝ) ^ j)⁻¹ ^ d) * ∫ z, F z ^ 2 ∂σ := by
  set k := maskT (euG s b) a (eadm d s K u M N) X with hk
  set Mx := a * euΓ d s b Q + ∑ j ∈ (Finset.range (gridLevel s N + 1)).filter
    (fun j => bulkCap K u M N j ≤ N + 1), Q * ((2 : ℝ) ^ j)⁻¹ ^ d
  have hM0 : 0 ≤ Mx := add_nonneg (mul_nonneg ha (euΓ_nonneg s hb hQ))
    (Finset.sum_nonneg fun j _ => by positivity)
  have hmT := measurable_maskT (euG s b) a (eadm d s K u M N) (measurable_euG s b)
    (fun n => measurableSet_eadm s K u M N n) (N := N)
  have hmeas : Measurable fun p : OneParticle d × OneParticle d => k p.1 p.2 :=
    hmT.comp (f := fun p : OneParticle d × OneParticle d => (X, p))
      (measurable_const.prodMk measurable_id)
  have hrow : ∀ z, ∫⁻ v, ENNReal.ofReal |k z v| ∂σ ≤ ENNReal.ofReal Mx :=
    row_maskT σ Q hσQ hd hs hsd hb hQ K u M N hM a ha X
  have hsymm : ∀ z v, k z v = k v z := maskT_symm (euG s b) a (eadm d s K u M N)
    (euG_symm s b) (occAdm_perm _ _ _) X
  have hcol : ∀ v, ∫⁻ z, ENNReal.ofReal |k z v| ∂σ ≤ ENNReal.ofReal Mx := fun v =>
    (le_of_eq (lintegral_congr fun z => by rw [hsymm z v])).trans (hrow v)
  have h := schur_kform σ k hmeas Mx hM0 hrow hcol F hFm hF2
  exact (le_abs_self _).trans h.2

include hσQ hb hd hs hsd hQ in
/-- **Lower kernel bound** `⟨F, T_X F⟩ ≥ -ε ‖F‖²`, `ε = 2 Q a b ω(δ) + (a b δ^{-s})²`,
`δ = √d L₀`, `L₀ = (2/K)^{1/u}` (the lower half of `pr:euclidean-bulk#kernel-bounds`), from
`T = aG - (aG - K_a) + H_X - K_a H_X` on individually allowed pairs, given `aG ⪰ 0` on `L²(σ)`. -/
theorem kernel_lower (K : ℝ) (hK : 0 < K) (u : ℝ) (hu : 0 < u) (M N : ℕ) (hM : 2 ≤ M)
    (hN : 0 < N) (a : ℝ) (ha : 0 ≤ a)
    (hsmall : a * b * (Real.sqrt d * (2 / K) ^ (1 / u)) ^ (-s) ≤ 1)
    (hpsd : ∀ F : OneParticle d → ℝ, Measurable F → Integrable (fun z => F z ^ 2) σ →
      0 ≤ kform σ (fun z v => a * euG s b z v) F F)
    (X : Fin N → OneParticle d) (F : OneParticle d → ℝ) (hFm : Measurable F)
    (hF2 : Integrable (fun z => F z ^ 2) σ) :
    -(2 * (Q * (a * b * euω d s (Real.sqrt d * (2 / K) ^ (1 / u)))) +
        (a * b * (Real.sqrt d * (2 / K) ^ (1 / u)) ^ (-s)) ^ 2) * ∫ z, F z ^ 2 ∂σ ≤
      kform σ (maskT (euG s b) a (eadm d s K u M N) X) F F := by
  set rad := Real.sqrt d * (2 / K) ^ (1 / u) with hrad
  have hrad0 : 0 < rad := mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hd))
    (Real.rpow_pos_of_pos (by positivity) _)
  have hadm := fun n => measurableSet_eadm (d := d) s K u M N n
  have hGm := measurable_euG (d := d) s b
  have hGs := euG_symm (d := d) s b
  have hnest : ∀ j j' (z v : OneParticle d), j' ≤ j → dyadicIndex j z = dyadicIndex j v →
      dyadicIndex j' z = dyadicIndex j' v := fun j j' z v hj h => dyadicIndex_nest j j' z v hj h
  have hk2 : ∀ j, 2 ≤ bulkCap K u M N j := bulkCap_two_le hM
  set A := insA (eadm d s K u M N) X
  have hAm : Measurable A := measurable_insA (eadm d s K u M N) hadm X
  set Ft : OneParticle d → ℝ := fun z => A z * F z
  have hFtm : Measurable Ft := hAm.mul hFm
  have hsq : ∀ z, Ft z ^ 2 ≤ F z ^ 2 := by
    intro z
    rcases insA_mem (eadm d s K u M N) X z with h | h <;> simp [Ft, A, h, sq_nonneg]
  have hFt2 : Integrable (fun z => Ft z ^ 2) σ :=
    hF2.mono' (hFtm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsq z)
  have hFtF : ∫ z, Ft z ^ 2 ∂σ ≤ ∫ z, F z ^ 2 ∂σ := integral_mono hFt2 hF2 hsq
  have hFt1 : Integrable Ft σ :=
    ((memLp_two_iff_integrable_sq hFtm.aestronglyMeasurable).2 hFt2).integrable one_le_two
  -- the four kernels
  set kG : OneParticle d → OneParticle d → ℝ := fun z v => a * euG s b z v
  set kR : OneParticle d → OneParticle d → ℝ := fun z v =>
    a * euG s b z v - (1 - Real.exp (-(a * euG s b z v)))
  set kF := failK (fun j (x : OneParticle d) => dyadicIndex j x) (gridLevel s N)
    (fun j => bulkCap K u M N j) X
  set kW := kaFail s b K u M N a X
  have hkGm : Measurable fun p : OneParticle d × OneParticle d => kG p.1 p.2 :=
    hGm.const_mul a
  have hkRm : Measurable fun p : OneParticle d × OneParticle d => kR p.1 p.2 :=
    (hGm.const_mul a).sub (measurable_const.sub (hGm.const_mul a).neg.exp)
  have hkFm : Measurable fun p : OneParticle d × OneParticle d => kF p.1 p.2 :=
    measurable_failK (fun j (x : OneParticle d) => dyadicIndex j x) (gridLevel s N)
      (fun j => bulkCap K u M N j) (fun j => measurable_dyadicIndex j) X
  have hkWm : Measurable fun p : OneParticle d × OneParticle d => kW p.1 p.2 :=
    (measurable_const.sub (hGm.const_mul a).neg.exp).mul hkFm
  have hΓ0 := euΓ_nonneg (d := d) s hb hQ
  have hω0 := euω_nonneg (d := d) s rad
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have sG := schur_kform σ kG hkGm _ (mul_nonneg ha hΓ0)
    (row_aG σ Q hσQ hd hs hsd hb hQ a ha)
    (fun y => (le_of_eq (lintegral_congr fun x => by simp only [kG, hGs x y])).trans
      (row_aG σ Q hσQ hd hs hsd hb hQ a ha y)) Ft hFtm hFt2
  have sR := schur_kform σ kR hkRm _ (add_nonneg (mul_nonneg hQ (mul_nonneg hab hω0))
      (sq_nonneg _))
    (row_rem σ Q hσQ hd hs hsd hb hQ a ha rad hrad0 hsmall)
    (fun y => (le_of_eq (lintegral_congr fun x => by simp only [kR, hGs x y])).trans
      (row_rem σ Q hσQ hd hs hsd hb hQ a ha rad hrad0 hsmall y)) Ft hFtm hFt2
  have sW := schur_kform σ kW hkWm _ (mul_nonneg hQ (mul_nonneg hab hω0))
    (row_kaFail σ Q hσQ hd hs hsd hb hQ K hK u hu M N hN a ha X)
    (fun y => (le_of_eq (lintegral_congr fun x => by
      simp only [kW, kaFail, hGs x y, failK_symm (fun j (x : OneParticle d) => dyadicIndex j x)
        (gridLevel s N) (fun j => bulkCap K u M N j) X x y])).trans
      (row_kaFail σ Q hσQ hd hs hsd hb hQ K hK u hu M N hN a ha X y))
    Ft hFtm hFt2
  have iF := kform_integrable σ kF hkFm (fun z v => by
      have := failK_mem (fun j (x : OneParticle d) => dyadicIndex j x) (gridLevel s N)
        (fun j => bulkCap K u M N j) X z v
      rw [abs_le]; constructor <;> linarith) Ft Ft hFtm hFtm hFt2 hFt2
  -- pointwise decomposition
  have hpt : ∀ p : OneParticle d × OneParticle d,
      F p.1 * maskT (euG s b) a (eadm d s K u M N) X p.1 p.2 * F p.2 =
        (Ft p.1 * kG p.1 p.2 * Ft p.2 - Ft p.1 * kR p.1 p.2 * Ft p.2) +
          (Ft p.1 * kF p.1 p.2 * Ft p.2 - Ft p.1 * kW p.1 p.2 * Ft p.2) := by
    rintro ⟨z, v⟩
    simp only [Ft, A, kG, kR, kF, kW, kaFail, maskT, insA, gibbsT]
    by_cases hz : eadm d s K u M N (N + 1) (addPt X z)
    · by_cases hv : eadm d s K u M N (N + 1) (addPt X v)
      · rw [if_pos hz, if_pos hv]
        by_cases hzv : eadm d s K u M N (N + 2) (addPt (addPt X z) v)
        · rw [if_pos hzv, failK_eq_zero_of_adm (fun j (x : OneParticle d) => dyadicIndex j x)
            (gridLevel s N) (fun j => bulkCap K u M N j) X hzv, neg_mul]
          ring
        · rw [if_neg hzv, failK_eq_one_of_not_adm (fun j (x : OneParticle d) => dyadicIndex j x)
            (gridLevel s N) (fun j => bulkCap K u M N j) hnest hk2 X hz hv hzv]
          ring
      · rw [if_neg hv]; ring
    · rw [if_neg hz]; ring
  have hsplit : kform σ (maskT (euG s b) a (eadm d s K u M N) X) F F =
      (kform σ kG Ft Ft - kform σ kR Ft Ft) + (kform σ kF Ft Ft - kform σ kW Ft Ft) := by
    unfold kform
    simp_rw [hpt]
    rw [← integral_sub sG.1 sR.1, ← integral_sub iF sW.1]
    exact integral_add (sG.1.sub sR.1) (iF.sub sW.1)
  have hG : 0 ≤ kform σ kG Ft Ft := hpsd Ft hFtm hFt2
  have hF := kform_failK_nonneg (fun j (x : OneParticle d) => dyadicIndex j x) (gridLevel s N)
    (fun j => bulkCap K u M N j) (fun j => measurable_dyadicIndex j) σ X Ft hFt1
  have hR := (le_abs_self _).trans sR.2
  have hW := (le_abs_self _).trans sW.2
  have hε : 0 ≤ 2 * (Q * (a * b * euω d s rad)) + (a * b * rad ^ (-s)) ^ 2 :=
    add_nonneg (mul_nonneg zero_le_two (mul_nonneg hQ (mul_nonneg hab hω0))) (sq_nonneg _)
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_left hFtF hε]

end Euclid

end RieszPoincare.Providers.EuclidReplGap
