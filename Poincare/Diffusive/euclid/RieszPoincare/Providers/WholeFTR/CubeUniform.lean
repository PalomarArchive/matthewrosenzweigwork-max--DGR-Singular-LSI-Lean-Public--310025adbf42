import RieszPoincare.Providers.WholeFTR.CubeMoment
import RieszPoincare.Providers.CubePoincare.Convex

set_option autoImplicit false

/-!
# `pr:euclidean-bulk#uniform-cube-poincare` (source L2269–L2312)

* bounded-ratio Poincaré on a cube `Q_r` (L2297–L2300, L2311–L2312): the density `e^{-V}` has
  ratio at most `e^{A₁ + G r√d + Λ d r²/2}` on `Q_r` (`eq:wellbounds`, `V(0) = 0`), and the
  Lebesgue Poincaré inequality on the closed convex cube (`CubePoincare.convex_poincare`) applies;
* for `R ≥ R₀` (`C'/R₀² ≤ 1/2`): split `Q_R = Q_{R₀} ∪ (Q_R \ Q_{R₀})`, use the cube Poincaré on
  `Q_{R₀}` and the moment bound `eq:eu-cube-moment` outside, and absorb (L2294–L2310);
* for `1 ≤ R < R₀`: the bounded-ratio Poincaré on `Q_R` directly (L2311–L2312).

Route note: the bounded-oscillation case uses the explicit bounds `−A₁ ≤ V ≤ G|x| + Λ|x|²/2`
of `eq:wellbounds` (which give the oscillation bound on `Q_R` directly) in place of the
oscillation lemma.
-/

open MeasureTheory Filter Topology Metric Set ProbabilityTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.WholeFTR

open RieszPoincare.Providers.EuclidBulk
open RieszPoincare.EuclidMacro (refDensity wellA1 neg_wellA1_le le_quadratic)

variable {d : ℕ}

/-- The closed cube `[-r,r]^d`. -/
def closedCube (d : ℕ) (r : ℝ) : Set (OneParticle d) := {x | ∀ k, |x k| ≤ r}

theorem openCube_subset_closedCube (r : ℝ) : openCube d r ⊆ closedCube d r :=
  fun _ hx k => (hx k).le

theorem isClosed_closedCube (r : ℝ) : IsClosed (closedCube d r) := by
  have : closedCube d r = ⋂ k, {x : OneParticle d | |x k| ≤ r} := by
    ext x; simp [closedCube]
  rw [this]
  exact isClosed_iInter fun k => isClosed_le
    (continuous_abs.comp ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _))) continuous_const

theorem closedCube_subset_closedBall {r : ℝ} (hr : 0 ≤ r) :
    closedCube d r ⊆ closedBall (0 : OneParticle d) (r * Real.sqrt d) := by
  intro y hy
  rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have h : ∑ i, ‖y i‖ ^ 2 ≤ (d : ℝ) * r ^ 2 := by
    calc ∑ i, ‖y i‖ ^ 2 ≤ ∑ _i : Fin d, r ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
      _ = (d : ℝ) * r ^ 2 := by simp
  calc Real.sqrt (∑ i, ‖y i‖ ^ 2) ≤ Real.sqrt ((d : ℝ) * r ^ 2) := Real.sqrt_le_sqrt h
    _ = r * Real.sqrt d := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr, mul_comm]

theorem isCompact_closedCube {r : ℝ} (hr : 0 ≤ r) : IsCompact (closedCube d r) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_closedCube r)
    (closedCube_subset_closedBall hr)

theorem convex_closedCube (r : ℝ) : Convex ℝ (closedCube d r) := by
  intro x hx y hy a b ha hb hab k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc |a * x k + b * y k| ≤ |a * x k| + |b * y k| := abs_add_le _ _
    _ = a * |x k| + b * |y k| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left (hx k) ha)
        (mul_le_mul_of_nonneg_left (hy k) hb)
    _ = r := by rw [← add_mul, hab, one_mul]

theorem isOpen_openCube (r : ℝ) : IsOpen (openCube d r) := by
  have : openCube d r = ⋂ k, {x : OneParticle d | |x k| < r} := by
    ext x; simp [openCube]
  rw [this]
  exact isOpen_iInter_of_finite fun k => isOpen_lt
    (continuous_abs.comp ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _))) continuous_const

theorem convex_openCube (r : ℝ) : Convex ℝ (openCube d r) := by
  intro x hx y hy a b ha hb hab k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : |a * x k + b * y k| ≤ a * |x k| + b * |y k| := by
    calc |a * x k + b * y k| ≤ |a * x k| + |b * y k| := abs_add_le _ _
      _ = a * |x k| + b * |y k| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · subst ha0
    have : b = 1 := by linarith
    subst this
    linarith [hy k]
  · have h2 : a * |x k| < a * r := mul_lt_mul_of_pos_left (hx k) ha0
    have h3 : b * |y k| ≤ b * r := mul_le_mul_of_nonneg_left (hy k).le hb
    have : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
    linarith

theorem closedCube_subset_closure {r : ℝ} (hr : 0 < r) :
    closedCube d r ⊆ closure (openCube d r) := by
  intro x hx
  have hT : Tendsto (fun t : ℝ => t • x) (𝓝[<] 1) (𝓝 x) := by
    have hc : Continuous fun t : ℝ => t • x := continuous_id.smul continuous_const
    have h := hc.tendsto (1 : ℝ)
    simp only [one_smul] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hT ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht k
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht.1]
  calc t * |x k| ≤ t * r := mul_le_mul_of_nonneg_left (hx k) ht.1.le
    _ < r := by nlinarith [ht.2]

theorem openCube_ae_eq_closedCube {r : ℝ} (hr : 0 < r) :
    openCube d r =ᵐ[volume] closedCube d r := by
  refine ae_eq_of_subset_of_measure_ge (openCube_subset_closedCube r) ?_
    (measurableSet_openCube r).nullMeasurableSet ((isCompact_closedCube hr.le).measure_lt_top).ne
  have hfr := (convex_openCube (d := d) r).addHaar_frontier volume
  have hsub : closedCube d r ⊆ openCube d r ∪ frontier (openCube d r) := by
    intro x hx
    by_cases h : x ∈ openCube d r
    · exact Or.inl h
    · exact Or.inr ⟨closedCube_subset_closure hr hx, by rwa [(isOpen_openCube r).interior_eq]⟩
  calc volume (closedCube d r) ≤ volume (openCube d r ∪ frontier (openCube d r)) :=
        measure_mono hsub
    _ ≤ volume (openCube d r) + volume (frontier (openCube d r)) := measure_union_le _ _
    _ = volume (openCube d r) := by rw [hfr, add_zero]

/-- **Bounded-ratio Poincaré on `Q_r`** (L2297–L2300, L2311–L2312). -/
theorem weighted_cube_poincare {w h : OneParticle d → ℝ} (hh : ContDiff ℝ ∞ h)
    (hw : Continuous w) {r : ℝ} (hr : 0 < r) {wlo whi : ℝ} (hwlo : 0 < wlo)
    (hlo : ∀ x ∈ openCube d r, wlo ≤ w x) (hhi : ∀ x ∈ openCube d r, w x ≤ whi) :
    ∃ c : ℝ, ∫ x in openCube d r, (h x - c) ^ 2 * w x ≤
      whi / wlo * (2 ^ d * (2 * (r * Real.sqrt d)) ^ 2) *
        ∫ x in openCube d r, ‖gradient h x‖ ^ 2 * w x := by
  set K := closedCube d r
  set Q := openCube d r
  set D := 2 * (r * Real.sqrt d)
  set c := ⨍ y in K, h y
  have h0Q : (0 : OneParticle d) ∈ Q := fun k => by simp [hr]
  have hwhi : 0 < whi := lt_of_lt_of_le hwlo ((hlo 0 h0Q).trans (hhi 0 h0Q))
  have hK0 : volume K ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (measure_ball_pos volume (0 : OneParticle d) hr) ?_)
    exact measure_mono ((ball_subset_openCube r).trans (openCube_subset_closedCube r))
  have hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D := by
    intro x hx y hy
    have hxy : x - y ∈ closedCube d (2 * r) := fun k => by
      simp only [PiLp.sub_apply]
      calc |x k - y k| ≤ |x k| + |y k| := abs_sub _ _
        _ ≤ r + r := add_le_add (hx k) (hy k)
        _ = 2 * r := by ring
    have := closedCube_subset_closedBall (by positivity) hxy
    rw [mem_closedBall, dist_zero_right] at this
    simp only [D]; linarith
  have hP := CubePoincare.convex_poincare (isCompact_closedCube hr.le) (convex_closedCube r) hK0 hD
    h (hh.of_le (by simp))
  rw [Fintype.card_fin] at hP
  have hae := openCube_ae_eq_closedCube (d := d) hr
  have hcont1 : Continuous fun x => (h x - c) ^ 2 := (hh.continuous.sub continuous_const).pow 2
  have hcont2 : Continuous fun x => ‖gradient h x‖ ^ 2 :=
    (continuous_gradient_of_contDiff hh).norm.pow 2
  refine ⟨c, ?_⟩
  calc ∫ x in Q, (h x - c) ^ 2 * w x ≤ ∫ x in Q, (h x - c) ^ 2 * whi := by
        refine setIntegral_mono_on (integrableOn_openCube (hcont1.mul hw) hr.le)
          (integrableOn_openCube (hcont1.mul continuous_const) hr.le) (measurableSet_openCube r)
          fun x hx => mul_le_mul_of_nonneg_left (hhi x hx) (sq_nonneg _)
    _ = whi * ∫ x in K, (h x - c) ^ 2 := by
        rw [integral_mul_const, Measure.restrict_congr_set hae, mul_comm]
    _ ≤ whi * (2 ^ d * D ^ 2 * ∫ x in K, ‖gradient h x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hP hwhi.le
    _ = whi * (2 ^ d * D ^ 2) * ∫ x in Q, ‖gradient h x‖ ^ 2 := by
        rw [Measure.restrict_congr_set hae]; ring
    _ ≤ whi * (2 ^ d * D ^ 2) * ∫ x in Q, wlo⁻¹ * (‖gradient h x‖ ^ 2 * w x) := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
          (integrableOn_openCube hcont2 hr.le)
          ((integrableOn_openCube (hcont2.mul hw) hr.le).const_mul _) (measurableSet_openCube r)
          fun x hx => ?_) (by positivity)
        have h1 : 1 ≤ wlo⁻¹ * w x := (one_le_inv_mul₀ hwlo).2 (hlo x hx)
        have h2 : 0 ≤ ‖gradient h x‖ ^ 2 := sq_nonneg _
        calc ‖gradient h x‖ ^ 2 = ‖gradient h x‖ ^ 2 * 1 := (mul_one _).symm
          _ ≤ ‖gradient h x‖ ^ 2 * (wlo⁻¹ * w x) := mul_le_mul_of_nonneg_left h1 h2
          _ = wlo⁻¹ * (‖gradient h x‖ ^ 2 * w x) := by ring
    _ = whi / wlo * (2 ^ d * D ^ 2) * ∫ x in Q, ‖gradient h x‖ ^ 2 * w x := by
        rw [integral_const_mul]; ring

/-- The bounded-ratio constant `K(r)` for the centred class. -/
noncomputable def cubeRatioConst (d : ℕ) (lam Lam C₀ r : ℝ) : ℝ :=
  Real.exp (wellA1 lam Lam C₀) /
      Real.exp (-(Real.sqrt (2 * Lam * wellA1 lam Lam C₀) * (r * Real.sqrt d) +
        Lam / 2 * (r * Real.sqrt d) ^ 2)) *
    (2 ^ d * (2 * (r * Real.sqrt d)) ^ 2)

theorem cubeRatioConst_mono {lam Lam C₀ : ℝ} (hLam : 0 < Lam) {r r' : ℝ} (hr : 0 ≤ r)
    (hrr : r ≤ r') : cubeRatioConst d lam Lam C₀ r ≤ cubeRatioConst d lam Lam C₀ r' := by
  unfold cubeRatioConst
  have hs : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hG : 0 ≤ Real.sqrt (2 * Lam * wellA1 lam Lam C₀) := Real.sqrt_nonneg _
  have h1 : r * Real.sqrt d ≤ r' * Real.sqrt d := mul_le_mul_of_nonneg_right hrr hs
  have h0 : 0 ≤ r * Real.sqrt d := mul_nonneg hr hs
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · refine div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) (Real.exp_le_exp.2 ?_)
    have := pow_le_pow_left₀ h0 h1 2
    nlinarith
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- The weighted Poincaré inequality on `Q_r` for the centred class with constant `K(r)`. -/
theorem class_cube_poincare {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam) (hC₀ : 0 ≤ C₀)
    {V : OneParticle d → ℝ} (hV : WholeMain.SmoothWellClass d lam Lam C₀ V) (h0 : V 0 = 0)
    {h : OneParticle d → ℝ} (hh : ContDiff ℝ ∞ h) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, ∫ x in openCube d r, (h x - c) ^ 2 * Real.exp (-V x) ≤
      cubeRatioConst d lam Lam C₀ r *
        ∫ x in openCube d r, ‖gradient h x‖ ^ 2 * Real.exp (-V x) := by
  obtain ⟨hV1, hV2, hV3⟩ := hV
  set G := Real.sqrt (2 * Lam * wellA1 lam Lam C₀)
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hwc : Continuous fun x => Real.exp (-V x) := hV1.continuous.neg.rexp
  refine weighted_cube_poincare (w := fun x => Real.exp (-V x)) hh hwc hr (Real.exp_pos _)
    (fun x hx => ?_) (fun x hx => ?_)
  · rw [Real.exp_le_exp, neg_le_neg_iff]
    have hn := norm_le_of_mem_openCube hr.le hx
    have hup := le_quadratic hV1 hlam hLam hC₀ hV2 hV3 h0 x
    have := pow_le_pow_left₀ (norm_nonneg x) hn 2
    nlinarith
  · rw [Real.exp_le_exp]
    have := neg_wellA1_le hV1 hlam hLam.le hC₀ hV2 hV3 h0 x
    linarith

/-- The uniform weighted Poincaré inequality on every `Q_R`, `R ≥ 1` (L2294–L2312). -/
theorem class_uniform_cube_poincare {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam)
    (hC₀ : 0 ≤ C₀) :
    ∃ CP : ℝ, 0 ≤ CP ∧ ∀ V : OneParticle d → ℝ, WholeMain.SmoothWellClass d lam Lam C₀ V →
      V 0 = 0 → ∀ R : ℝ, 1 ≤ R → ∀ h : OneParticle d → ℝ, ContDiff ℝ ∞ h →
      ∃ c : ℝ, ∫ x in openCube d R, (h x - c) ^ 2 * Real.exp (-V x) ≤
        CP * ∫ x in openCube d R, ‖gradient h x‖ ^ 2 * Real.exp (-V x) := by
  set C' := momConst d lam C₀
  have hC' : 0 ≤ C' := by unfold C' momConst; positivity
  set R₀ := max 1 (Real.sqrt (2 * C'))
  have hR₀1 : 1 ≤ R₀ := le_max_left _ _
  have hR₀0 : 0 < R₀ := by linarith
  have hR₀2 : C' / R₀ ^ 2 ≤ 1 / 2 := by
    have h1 : Real.sqrt (2 * C') ≤ R₀ := le_max_right _ _
    have h2 : 2 * C' ≤ R₀ ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [div_le_iff₀ (by positivity)]; linarith
  set K₀ := cubeRatioConst d lam Lam C₀ R₀
  have hK₀ : 0 ≤ K₀ := by unfold K₀ cubeRatioConst; positivity
  refine ⟨2 * K₀ + 1, by positivity, fun V hV h0 R hR h hh => ?_⟩
  have hVc : Continuous V := hV.1.continuous
  have hw : Continuous fun x => Real.exp (-V x) := hVc.neg.rexp
  rcases le_or_gt R R₀ with hRR | hRR
  · obtain ⟨c, hc⟩ := class_cube_poincare hlam hLam hC₀ hV h0 hh (by linarith : (0 : ℝ) < R)
    refine ⟨c, hc.trans (mul_le_mul_of_nonneg_right ?_ (setIntegral_nonneg
      (measurableSet_openCube R) fun x _ => by positivity))⟩
    have := cubeRatioConst_mono (d := d) (lam := lam) (C₀ := C₀) hLam (by linarith) hRR
    linarith
  · obtain ⟨c, hc⟩ := class_cube_poincare hlam hLam hC₀ hV h0 hh hR₀0
    refine ⟨c, ?_⟩
    have hR0 : 0 < R := by linarith
    set u : OneParticle d → ℝ := fun x => h x - c
    have hu : ContDiff ℝ ∞ u := hh.sub contDiff_const
    have hgu : ∀ x, gradient u x = gradient h x := fun x => by
      simp only [gradient, u, fderiv_sub_const]
    have hcU : Continuous fun x => u x ^ 2 * Real.exp (-V x) := (hu.continuous.pow 2).mul hw
    have hcE : Continuous fun x => ‖gradient h x‖ ^ 2 * Real.exp (-V x) :=
      ((continuous_gradient_of_contDiff hh).norm.pow 2).mul hw
    have hcM : Continuous fun x => ‖x‖ ^ 2 * u x ^ 2 * Real.exp (-V x) :=
      ((continuous_norm.pow 2).mul (hu.continuous.pow 2)).mul hw
    set T := ∫ x in openCube d R, u x ^ 2 * Real.exp (-V x)
    set E := ∫ x in openCube d R, ‖gradient h x‖ ^ 2 * Real.exp (-V x)
    have hsub : openCube d R₀ ⊆ openCube d R := openCube_mono hRR.le
    have hsplit := integral_diff (μ := volume) (measurableSet_openCube R₀)
      (integrableOn_openCube hcU hR0.le) hsub
    -- inner cube
    have hin : ∫ x in openCube d R₀, u x ^ 2 * Real.exp (-V x) ≤ K₀ * E := by
      refine hc.trans (mul_le_mul_of_nonneg_left ?_ hK₀)
      exact setIntegral_mono_set (integrableOn_openCube hcE hR0.le)
        (ae_of_all _ fun x => by positivity) (Eventually.of_forall hsub)
    -- outer shell, via the moment bound
    have hmom := cube_moment hV.1 hu hlam hC₀ hV.2.2 hR0
    simp_rw [hgu] at hmom
    have hout : ∫ x in openCube d R \ openCube d R₀, u x ^ 2 * Real.exp (-V x) ≤
        (T + E) / 2 := by
      have hmeas := (measurableSet_openCube (d := d) R).diff (measurableSet_openCube R₀)
      calc ∫ x in openCube d R \ openCube d R₀, u x ^ 2 * Real.exp (-V x)
          ≤ ∫ x in openCube d R \ openCube d R₀,
              (R₀ ^ 2)⁻¹ * (‖x‖ ^ 2 * u x ^ 2 * Real.exp (-V x)) := by
            refine setIntegral_mono_on ((integrableOn_openCube hcU hR0.le).mono_set diff_subset)
              (((integrableOn_openCube hcM hR0.le).mono_set diff_subset).const_mul _) hmeas
              fun x hx => ?_
            have hn := le_norm_of_notMem_openCube hx.2
            have hn2 : R₀ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hR₀0.le hn 2
            have h1 : 1 ≤ (R₀ ^ 2)⁻¹ * ‖x‖ ^ 2 := (one_le_inv_mul₀ (by positivity)).2 hn2
            have hpos : 0 ≤ u x ^ 2 * Real.exp (-V x) := by positivity
            calc u x ^ 2 * Real.exp (-V x) = 1 * (u x ^ 2 * Real.exp (-V x)) := (one_mul _).symm
              _ ≤ ((R₀ ^ 2)⁻¹ * ‖x‖ ^ 2) * (u x ^ 2 * Real.exp (-V x)) :=
                  mul_le_mul_of_nonneg_right h1 hpos
              _ = (R₀ ^ 2)⁻¹ * (‖x‖ ^ 2 * u x ^ 2 * Real.exp (-V x)) := by ring
        _ ≤ ∫ x in openCube d R, (R₀ ^ 2)⁻¹ * (‖x‖ ^ 2 * u x ^ 2 * Real.exp (-V x)) :=
            setIntegral_mono_set ((integrableOn_openCube hcM hR0.le).const_mul _)
              (ae_of_all _ fun x => by positivity) (Eventually.of_forall diff_subset)
        _ = (R₀ ^ 2)⁻¹ * ∫ x in openCube d R, ‖x‖ ^ 2 * u x ^ 2 * Real.exp (-V x) :=
            integral_const_mul _ _
        _ ≤ (R₀ ^ 2)⁻¹ * (C' * ∫ x in openCube d R,
              (u x ^ 2 + ‖gradient h x‖ ^ 2) * Real.exp (-V x)) :=
            mul_le_mul_of_nonneg_left hmom (by positivity)
        _ = C' / R₀ ^ 2 * (T + E) := by
            have hsum : ∫ x in openCube d R, (u x ^ 2 + ‖gradient h x‖ ^ 2) * Real.exp (-V x) =
                T + E := by
              simp_rw [add_mul]
              exact integral_add (integrableOn_openCube hcU hR0.le)
                (integrableOn_openCube hcE hR0.le)
            rw [hsum]
            ring
        _ ≤ 1 / 2 * (T + E) := by
            refine mul_le_mul_of_nonneg_right hR₀2 ?_
            have : 0 ≤ T := setIntegral_nonneg (measurableSet_openCube R) fun x _ => by positivity
            have : 0 ≤ E := setIntegral_nonneg (measurableSet_openCube R) fun x _ => by positivity
            linarith
        _ = (T + E) / 2 := by ring
    have hT : T = (∫ x in openCube d R₀, u x ^ 2 * Real.exp (-V x)) +
        ∫ x in openCube d R \ openCube d R₀, u x ^ 2 * Real.exp (-V x) := by
      rw [hsplit]; ring
    show T ≤ (2 * K₀ + 1) * E
    linarith

/-- Integrals against the conditioning of `q_V dx` on a measurable set. -/
theorem integral_cond_refLaw {V : OneParticle d → ℝ} (hVc : Continuous V)
    {Q : Set (OneParticle d)} (hQ : MeasurableSet Q) (F : OneParticle d → ℝ) :
    ∫ x, F x ∂(cond (refLaw (refDensity V)) Q) =
      ((refLaw (refDensity V)) Q)⁻¹.toReal * (ReferencePartition V (fun _ => 1))⁻¹ *
        ∫ x in Q, F x * Real.exp (-V x) := by
  have hVm := hVc.measurable
  rw [refLaw_refDensity]
  unfold ProbabilityTheory.cond
  rw [integral_smul_measure, smul_eq_mul, ReferenceLaw, restrict_withDensity hQ,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ =>
      ENNReal.ofReal_lt_top)]
  have hZ : 0 ≤ ReferencePartition V (fun _ => 1) :=
    integral_nonneg fun x => by positivity
  have e : ∀ x, (ENNReal.ofReal ((ReferencePartition V (fun _ => 1))⁻¹ *
      ((fun _ => (1 : ℝ)) x * Real.exp (-V x)))).toReal • F x =
      (ReferencePartition V (fun _ => 1))⁻¹ * (F x * Real.exp (-V x)) := fun x => by
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]; ring
  simp_rw [e]
  rw [integral_const_mul, ← mul_assoc]

/-- **`pr:euclidean-bulk#uniform-cube-poincare`** (L2269–L2312). -/
theorem uniformCubePoincare : UniformCubePoincareStmt := by
  intro d lam Lam C₀ hd hlam hLam hC₀
  obtain ⟨CP, hCP0, hCP⟩ := class_uniform_cube_poincare (d := d) hlam hLam hC₀
  obtain ⟨qh, Cg, m, hm, -, -, -, -, hmass⟩ := referenceDensityBounds d lam Lam C₀ hd hlam hLam hC₀
  refine ⟨CP, fun q hq R hR h hh => ?_⟩
  have hmq := hmass q hq
  obtain ⟨V, hV, h0, rfl⟩ := hq
  have hint := integrable_exp_neg_of_class hlam hLam hC₀ hV h0
  have hprob : IsProbabilityMeasure (refLaw (refDensity V)) := by
    rw [refLaw_refDensity]
    exact (Norm.gibbsLaw_isProbability (N := 2) (by omega) one_pos le_rfl V hint).2.2.2.1
  have hQm : MeasurableSet (openCube d R) := measurableSet_openCube R
  have hμQ : refLaw (refDensity V) (openCube d R) ≠ 0 := by
    intro h0'
    have h1 : (refLaw (refDensity V)).real (openCube d 1) ≤
        (refLaw (refDensity V)).real (openCube d R) := measureReal_mono (openCube_mono hR)
    have h2 : (refLaw (refDensity V)).real (openCube d R) = 0 := by
      rw [measureReal_def, h0', ENNReal.toReal_zero]
    linarith
  have : IsProbabilityMeasure (cond (refLaw (refDensity V)) (openCube d R)) :=
    cond_isProbabilityMeasure hμQ
  obtain ⟨c, hc⟩ := hCP V hV h0 R hR h hh
  set κ := (refLaw (refDensity V) (openCube d R))⁻¹.toReal *
    (ReferencePartition V (fun _ => 1))⁻¹
  have hκ : 0 ≤ κ := mul_nonneg ENNReal.toReal_nonneg
    (inv_nonneg.2 (integral_nonneg fun x => by positivity))
  have hhm : AEStronglyMeasurable h (cond (refLaw (refDensity V)) (openCube d R)) :=
    hh.continuous.aestronglyMeasurable
  rw [← variance_sub_const hhm c]
  refine (variance_le_expectation_sq
    (hh.continuous.sub continuous_const).aestronglyMeasurable).trans ?_
  have e1 := integral_cond_refLaw hV.1.continuous hQm (fun x => (h x - c) ^ 2)
  have e2 := integral_cond_refLaw hV.1.continuous hQm (fun x => ‖gradient h x‖ ^ 2)
  show ∫ x, (h x - c) ^ 2 ∂(cond (refLaw (refDensity V)) (openCube d R)) ≤
    CP * ∫ x, ‖gradient h x‖ ^ 2 ∂(cond (refLaw (refDensity V)) (openCube d R))
  rw [e1, e2]
  calc κ * ∫ x in openCube d R, (h x - c) ^ 2 * Real.exp (-V x)
      ≤ κ * (CP * ∫ x in openCube d R, ‖gradient h x‖ ^ 2 * Real.exp (-V x)) :=
        mul_le_mul_of_nonneg_left hc hκ
    _ = CP * (κ * ∫ x in openCube d R, ‖gradient h x‖ ^ 2 * Real.exp (-V x)) := by ring

end RieszPoincare.Providers.WholeFTR
