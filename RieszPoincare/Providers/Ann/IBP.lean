module

public import RieszPoincare.Providers.Ann.GHat

@[expose] public section

/-!
# Torus integration by parts against the singular kernel (tool for `lem:ann#fourier-coefficient`)

* `integral_fderiv_shortLift_eq_zero`: `∫_{𝕋} ∂_e F = 0` for a `C¹` lattice-invariant `F`
  (translation invariance of Haar measure and differentiation under the integral);
* the periodic cutoff `cut r = χ(ϑ / r²)`, `ϑ(y) = ∑_j (1 - cos 2πy_j)` (smooth, lattice invariant,
  `= 1` near the lattice, `|∂_e cut r(y)| ≤ C‖e‖/|y|` on the centred cell, uniformly in `r`);
* `ibp_cut`: `∫ (∂_e V) u = -∫ V ∂_e u` for `u` smooth and `V` smooth off the lattice, under an
  integrable domination of `u ∂V`, `V ∂u` and `u V / |y|` (the boundary terms of the source's
  argument at L589–L591 vanish by dominated convergence).
-/

open MeasureTheory Set Filter Real Topology
open scoped ContDiff

namespace RieszPoincare.Providers.Ann

open RieszPoincare.Providers.TorusPair RieszPoincareDraft

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- Lattice invariance of a function on the lift. -/
def LatInv {α : Type*} (F : (E d) → α) : Prop :=
  ∀ y p : E d, torusProj d p = 0 → F (y + p) = F y

lemma LatInv.eq_of_proj {α : Type*} {F : (E d) → α} (hF : LatInv F) {y z : E d}
    (h : torusProj d y = torusProj d z) : F y = F z := by
  have hp : torusProj d (z - y) = 0 := by rw [torusProj_sub, h, sub_self]
  have := hF y (z - y) hp
  rw [add_sub_cancel] at this
  exact this.symm

lemma LatInv.fderiv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : (E d) → G}
    (hF : LatInv F) : LatInv (fderiv ℝ F) := fun y p hp => by
  rw [← fderiv_comp_add_right]
  congr 1
  funext x
  exact hF x p hp

lemma LatInv.comp {α β : Type*} {F : (E d) → α} (hF : LatInv F) (f : α → β) :
    LatInv (fun y => f (F y)) := fun y p hp => by simp only [hF y p hp]

/-- The closed centred cell. -/
def cell (d : ℕ) : Set (E d) := {y | ∀ j, |y j| ≤ 1 / 2}

lemma isCompact_cell : IsCompact (cell d) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have : cell d = ⋂ j, {y : E d | |y j| ≤ 1 / 2} := by ext y; simp [cell]
    rw [this]
    exact isClosed_iInter fun j =>
      isClosed_le (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous))
        continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : E d)) (r := √d)).subset fun y hy => ?_
    simpa using norm_le_sqrt_of_half hy

lemma LatInv.exists_bound {G : Type*} [NormedAddCommGroup G] {F : (E d) → G} (hF : LatInv F)
    (hc : Continuous F) : ∃ C, ∀ y, ‖F y‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_cell.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun y => ?_⟩
  rw [hF.eq_of_proj (torusProj_shortLift (torusProj d y)).symm]
  exact hC _ (abs_shortLift_le _)

/-- `∫_{𝕋} ∂_e F(x̃) dx = 0` for a `C¹` lattice-invariant `F`. -/
theorem integral_fderiv_shortLift_eq_zero {F : (E d) → ℂ} (hF : ContDiff ℝ 1 F)
    (hinv : LatInv F) (e : E d) :
    ∫ x, fderiv ℝ F (shortLift d x) e = 0 := by
  haveI := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  set Φ : ℝ → ℂ := fun t => ∫ x, F (shortLift d x + t • e) with hΦ
  have hconst : ∀ t, Φ t = Φ 0 := by
    intro t
    have hX : ∀ x, F (shortLift d x + t • e) = F (shortLift d (torusProj d (t • e) + x)) := by
      intro x
      apply hinv.eq_of_proj
      rw [torusProj_add, torusProj_shortLift, torusProj_shortLift, add_comm]
    simp only [hΦ, hX, zero_smul, add_zero]
    exact integral_add_left_eq_self (fun x => F (shortLift d x)) _
  have hcd : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hinv.fderiv.exists_bound hcd
  obtain ⟨B, hB⟩ := hinv.exists_bound hF.continuous
  have hdiff : ∀ y, HasFDerivAt F (fderiv ℝ F y) y := fun y =>
    (hF.differentiable one_ne_zero y).hasFDerivAt
  have hint0 : Integrable (fun x => F (shortLift d x + (0 : ℝ) • e)) volume :=
    Integrable.of_bound ((hF.continuous.comp (continuous_add_const _)).measurable.comp
      measurable_shortLift).aestronglyMeasurable B (Eventually.of_forall fun x => hB _)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure
      (UnitAddTorus (Fin d)))) (x₀ := (0 : ℝ)) (s := univ) univ_mem
    (F := fun t x => F (shortLift d x + t • e))
    (F' := fun t x => fderiv ℝ F (shortLift d x + t • e) e)
    (bound := fun _ => C * ‖e‖)
    (Eventually.of_forall fun t =>
      ((hF.continuous.comp (continuous_add_const (t • e))).measurable.comp
        measurable_shortLift).aestronglyMeasurable)
    hint0
    (((hcd.clm_apply continuous_const).comp (continuous_add_const ((0 : ℝ) • e))).measurable.comp
        measurable_shortLift).aestronglyMeasurable
    (Eventually.of_forall fun x t _ => (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)))
    (integrable_const _)
    (Eventually.of_forall fun x t _ => by
      have h1 : HasDerivAt (fun t : ℝ => shortLift d x + t • e) e t := by
        simpa using ((hasDerivAt_id t).smul_const e).const_add (shortLift d x)
      exact (hdiff _).comp_hasDerivAt t h1)
  have h2 : HasDerivAt Φ 0 0 := by
    have : Φ = fun _ => Φ 0 := funext hconst
    rw [this]; exact hasDerivAt_const _ _
  have := key.2.unique h2
  simpa using this

/-! ### The periodic cutoff -/

/-- `ϑ(y) = ∑_j (1 - cos 2π y_j)`: smooth, lattice invariant, comparable to `|ỹ|²`. -/
noncomputable def theta (y : E d) : ℝ := ∑ j, (1 - Real.cos (2 * π * y j))

lemma theta_nonneg (y : E d) : 0 ≤ theta y :=
  Finset.sum_nonneg fun j _ => by linarith [Real.cos_le_one (2 * π * y j)]

lemma int_of_torusProj_eq_zero {p : E d} (hp : torusProj d p = 0) (j : Fin d) :
    ∃ n : ℤ, p j = n := by
  have h := congrFun hp j
  change ((p j : ℝ) : UnitAddCircle) = 0 at h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp h
  exact ⟨n, by rw [← hn]; simp⟩

lemma theta_latInv : LatInv (theta (d := d)) := fun y p hp => by
  unfold theta
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨n, hn⟩ := int_of_torusProj_eq_zero hp j
  have : 2 * π * (y + p) j = 2 * π * y j + n * (2 * π) := by
    simp only [PiLp.add_apply, hn]; ring
  rw [this, Real.cos_add_int_mul_two_pi]

lemma contDiff_theta : ContDiff ℝ ∞ (theta (d := d)) := by
  unfold theta
  refine ContDiff.sum fun j _ => contDiff_const.sub (Real.contDiff_cos.comp
    (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)))

lemma theta_le (y : E d) : theta y ≤ 2 * π ^ 2 * ‖y‖ ^ 2 := by
  unfold theta
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have := Real.one_sub_sq_div_two_le_cos (x := 2 * π * y j)
  rw [Real.norm_eq_abs, sq_abs]
  nlinarith

lemma theta_ge {y : E d} (hy : y ∈ cell d) : 8 * ‖y‖ ^ 2 ≤ theta y := by
  unfold theta
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : |y j| ≤ 1 / 2 := hy j
  have habs : |2 * π * y j| ≤ π := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    nlinarith [Real.pi_pos]
  have := Real.cos_le_one_sub_mul_cos_sq habs
  rw [Real.norm_eq_abs, sq_abs]
  have hpi : 0 < π := Real.pi_pos
  have : 2 / π ^ 2 * (2 * π * y j) ^ 2 = 8 * y j ^ 2 := by field_simp; ring
  linarith

lemma theta_pos_of_cell {y : E d} (hy : y ∈ cell d) (hy0 : y ≠ 0) : 0 < theta y := by
  have := theta_ge hy
  have : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  nlinarith

lemma hasFDerivAt_theta (y : E d) :
    HasFDerivAt (theta (d := d))
      (∑ j, (2 * π * Real.sin (2 * π * y j)) • (EuclideanSpace.proj (𝕜 := ℝ) j : (E d) →L[ℝ] ℝ))
      y := by
  unfold theta
  refine HasFDerivAt.fun_sum fun j _ => ?_
  have h1 : HasFDerivAt (fun y : E d => 2 * π * y j)
      ((2 * π) • (EuclideanSpace.proj (𝕜 := ℝ) j : (E d) →L[ℝ] ℝ)) y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j : (E d) →L[ℝ] ℝ).hasFDerivAt).const_mul (2 * π)
  have h2 := HasFDerivAt.const_sub ((Real.hasDerivAt_cos (2 * π * y j)).comp_hasFDerivAt y h1) 1
  refine HasFDerivAt.congr_fderiv h2 ?_
  rw [neg_smul, neg_neg, smul_smul]
  congr 1
  ring

lemma abs_sum_mul_le (a : Fin d → ℝ) (v : E d) :
    |∑ j, a j * v j| ≤ √(∑ j, a j ^ 2) * ‖v‖ := by
  have h := abs_real_inner_le_norm (WithLp.toLp 2 a : E d) v
  have hinner : inner ℝ (WithLp.toLp 2 a : E d) v = ∑ j, a j * v j := by
    simp [PiLp.inner_apply, mul_comm]
  rw [hinner] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

lemma abs_fderiv_theta_le (y v : E d) :
    |fderiv ℝ theta y v| ≤ √(8 * π ^ 2 * theta y) * ‖v‖ := by
  rw [(hasFDerivAt_theta y).fderiv]
  have he : (∑ j, (2 * π * Real.sin (2 * π * y j)) •
      (EuclideanSpace.proj (𝕜 := ℝ) j : (E d) →L[ℝ] ℝ)) v =
      ∑ j, (2 * π * Real.sin (2 * π * y j)) * v j := by
    simp
  rw [he]
  refine (abs_sum_mul_le _ v).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_)
    (norm_nonneg _))
  unfold theta
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hs := Real.sin_sq_add_cos_sq (2 * π * y j)
  have hc1 := Real.cos_le_one (2 * π * y j)
  have hc2 := Real.neg_one_le_cos (2 * π * y j)
  have : Real.sin (2 * π * y j) ^ 2 ≤ 2 * (1 - Real.cos (2 * π * y j)) := by nlinarith
  nlinarith [Real.pi_pos]

/-- `χ(u) = 1` for `u ≤ 1`, `= 0` for `u ≥ 2`. -/
noncomputable def chi (u : ℝ) : ℝ := Real.smoothTransition (2 - u)

lemma contDiff_chi : ContDiff ℝ ∞ chi :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

lemma chi_of_le {u : ℝ} (hu : u ≤ 1) : chi u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma chi_of_ge {u : ℝ} (hu : 2 ≤ u) : chi u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma chi_nonneg (u : ℝ) : 0 ≤ chi u := Real.smoothTransition.nonneg _
lemma chi_le_one (u : ℝ) : chi u ≤ 1 := Real.smoothTransition.le_one _

lemma deriv_chi_of_gt {u : ℝ} (hu : 2 < u) : deriv chi u = 0 := by
  have : chi =ᶠ[𝓝 u] fun _ => 0 :=
    (eventually_gt_nhds hu).mono fun v hv => chi_of_ge hv.le
  rw [this.deriv_eq]; simp

lemma deriv_chi_of_lt {u : ℝ} (hu : u < 1) : deriv chi u = 0 := by
  have : chi =ᶠ[𝓝 u] fun _ => 1 :=
    (eventually_lt_nhds hu).mono fun v hv => chi_of_le hv.le
  rw [this.deriv_eq]; simp

lemma exists_deriv_chi_bound : ∃ M, 0 ≤ M ∧ ∀ u, |deriv chi u| ≤ M := by
  have hc : Continuous (deriv chi) := contDiff_chi.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun u => ?_⟩
  by_cases h1 : u < 1
  · rw [deriv_chi_of_lt h1]; simp
  by_cases h2 : 2 < u
  · rw [deriv_chi_of_gt h2]; simp
  push Not at h1 h2
  exact (hM u ⟨h1, h2⟩).trans (le_max_left _ _)

/-- The periodic cutoff `cut r = χ(ϑ/r²)`. -/
noncomputable def cut (r : ℝ) (y : E d) : ℝ := chi (theta y / r ^ 2)

lemma contDiff_cut (r : ℝ) : ContDiff ℝ ∞ (cut (d := d) r) :=
  contDiff_chi.comp (contDiff_theta.div_const _)

lemma cut_latInv (r : ℝ) : LatInv (cut (d := d) r) :=
  theta_latInv.comp (fun u => chi (u / r ^ 2))

lemma hasFDerivAt_cut (r : ℝ) (y : E d) :
    HasFDerivAt (cut r) ((deriv chi (theta y / r ^ 2) / r ^ 2) • fderiv ℝ theta y) y := by
  have h1 := HasFDerivAt.mul_const (hasFDerivAt_theta (d := d) y) ((r ^ 2)⁻¹)
  have h2 := HasDerivAt.comp_hasFDerivAt y
    ((contDiff_chi.differentiable (by simp) (theta y * (r ^ 2)⁻¹)).hasDerivAt) h1
  rw [(hasFDerivAt_theta y).fderiv]
  have := HasFDerivAt.congr_fderiv h2 (show _ = (deriv chi (theta y / r ^ 2) / r ^ 2) •
    (∑ j, (2 * π * Real.sin (2 * π * y j)) • (EuclideanSpace.proj (𝕜 := ℝ) j : (E d) →L[ℝ] ℝ))
    from by rw [smul_smul]; congr 1)
  exact this

lemma cut_eq_zero_of_gt {r : ℝ} {y : E d} (h : 2 * r ^ 2 < theta y) (hr : 0 < r) : cut r y = 0 :=
  chi_of_ge (by rw [le_div_iff₀ (by positivity)]; linarith)

lemma fderiv_cut_eq_zero_of_gt {r : ℝ} {y : E d} (h : 2 * r ^ 2 < theta y) (hr : 0 < r) :
    fderiv ℝ (cut r) y = 0 := by
  rw [(hasFDerivAt_cut r y).fderiv, deriv_chi_of_gt (by rw [lt_div_iff₀ (by positivity)]; linarith)]
  simp

lemma cut_eq_one_of_lt {r : ℝ} {y : E d} (h : theta y < r ^ 2) (hr : 0 < r) : cut r y = 1 :=
  chi_of_le (by rw [div_le_iff₀ (by positivity)]; linarith)

/-- `|∂_v cut r(y)| ≤ C‖v‖/|y|` on the centred cell, uniformly in `r > 0`. -/
lemma exists_fderiv_cut_bound : ∃ C, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ y : E d, y ∈ cell d → y ≠ 0 →
    ∀ v : E d, |fderiv ℝ (cut r) y v| ≤ C * ‖v‖ / ‖y‖ := by
  obtain ⟨M, hM0, hM⟩ := exists_deriv_chi_bound
  refine ⟨4 * π * M, by positivity, fun r hr y hy hy0 v => ?_⟩
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  by_cases hgt : 2 * r ^ 2 < theta y
  · rw [fderiv_cut_eq_zero_of_gt hgt hr]; simp; positivity
  push Not at hgt
  rw [(hasFDerivAt_cut r y).fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul,
    abs_div, abs_of_pos (by positivity : (0 : ℝ) < r ^ 2)]
  have h1 := abs_fderiv_theta_le y v
  have hth : 8 * ‖y‖ ^ 2 ≤ theta y := theta_ge hy
  have hyr : ‖y‖ ≤ r / 2 := by nlinarith [norm_nonneg y]
  have hsq : √(8 * π ^ 2 * theta y) ≤ 4 * π * r := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.pi_pos]
  have hM' := hM (theta y / r ^ 2)
  calc |deriv chi (theta y / r ^ 2)| / r ^ 2 * |fderiv ℝ theta y v|
      ≤ M / r ^ 2 * (4 * π * r * ‖v‖) := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_right hsq (norm_nonneg _))
    _ = 4 * π * M * ‖v‖ / r := by field_simp
    _ ≤ 4 * π * M * ‖v‖ / ‖y‖ := by
        gcongr
        linarith


lemma shortLift_mem_cell (x : UnitAddTorus (Fin d)) : shortLift d x ∈ cell d :=
  abs_shortLift_le x

lemma ae_ne_zero (hd : 1 ≤ d) : ∀ᵐ x : UnitAddTorus (Fin d), x ≠ 0 := by
  have := torus_singleton_null (d := d) hd
  rw [measure_eq_zero_iff_ae_notMem] at this
  exact this

/-- **Integration by parts against a function smooth off the lattice**:
`∫ (∂_e V) u = -∫ V ∂_e u`, for `u` `C¹` and lattice invariant, `V` `C¹` off the lattice and
lattice invariant, when `|∂_e V| |u|`, `|V| |∂_e u|` and `|V| |u| / |ỹ|` have a common integrable
majorant (the cutoff boundary terms then vanish by dominated convergence). -/
theorem ibp_cut (hd : 1 ≤ d) {u : (E d) → ℂ} {V : (E d) → ℝ} (hu : ContDiff ℝ 1 u)
    (huL : LatInv u) (hV : ContDiffOn ℝ 1 V {y | 0 < theta y}) (hVL : LatInv V)
    (hVm : Measurable V) (e : E d) {H : UnitAddTorus (Fin d) → ℝ} (hH : Integrable H)
    (hdom : ∀ x : UnitAddTorus (Fin d), x ≠ 0 →
      |fderiv ℝ V (shortLift d x) e| * ‖u (shortLift d x)‖ ≤ H x ∧
      |V (shortLift d x)| * ‖fderiv ℝ u (shortLift d x) e‖ ≤ H x ∧
      |V (shortLift d x)| * ‖u (shortLift d x)‖ / ‖shortLift d x‖ ≤ H x) :
    ∫ x, (fderiv ℝ V (shortLift d x) e) • u (shortLift d x) =
      -∫ x, V (shortLift d x) • fderiv ℝ u (shortLift d x) e := by
  haveI := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  obtain ⟨Cη, hCη0, hCη⟩ := exists_fderiv_cut_bound (d := d)
  set r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hrdef
  have hr : ∀ n, 0 < r n := fun n => by positivity
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set Fn : ℕ → (E d) → ℂ := fun n y => ((1 - cut (r n) y) * V y) • u y with hFn
  have hopen : IsOpen {y : E d | 0 < theta y} :=
    isOpen_lt continuous_const contDiff_theta.continuous
  have hcutd : ∀ n (y : E d), HasFDerivAt (cut (r n)) (fderiv ℝ (cut (r n)) y) y := fun n y =>
    ((contDiff_cut (r n)).differentiable (by simp) y).hasFDerivAt
  have hVd : ∀ y : E d, 0 < theta y → HasFDerivAt V (fderiv ℝ V y) y := fun y hy =>
    ((hV.contDiffAt (hopen.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
  have hud : ∀ y : E d, HasFDerivAt u (fderiv ℝ u y) y := fun y =>
    (hu.differentiable one_ne_zero y).hasFDerivAt
  have hFd : ∀ n (y : E d), 0 < theta y → fderiv ℝ (Fn n) y e =
      ((1 - cut (r n) y) * V y) • fderiv ℝ u y e +
        ((1 - cut (r n) y) * fderiv ℝ V y e - V y * fderiv ℝ (cut (r n)) y e) • u y := by
    intro n y hy
    have h1 := HasFDerivAt.mul (HasFDerivAt.const_sub (hcutd n y) 1) (hVd y hy)
    have h2 := HasFDerivAt.smul h1 (hud y)
    have h2' : HasFDerivAt (Fn n) _ y := h2
    rw [h2'.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.neg_apply, smul_eq_mul]
    congr 2
    ring
  have hFC : ∀ n, ContDiff ℝ 1 (Fn n) := fun n => by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : theta y < r n ^ 2
    · have hev : Fn n =ᶠ[𝓝 y] fun _ => 0 := by
        have hU : IsOpen {z : E d | theta z < r n ^ 2} :=
          isOpen_lt contDiff_theta.continuous continuous_const
        filter_upwards [hU.mem_nhds hy] with z hz
        simp only [hFn, cut_eq_one_of_lt hz (hr n), sub_self, zero_mul, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · push Not at hy
      have hy0 : 0 < theta y := lt_of_lt_of_le (by have := hr n; positivity) hy
      exact ((contDiffAt_const.sub ((contDiff_cut (r n)).contDiffAt.of_le (by simp))).mul
        (hV.contDiffAt (hopen.mem_nhds hy0))).smul hu.contDiffAt
  have hFL : ∀ n, LatInv (Fn n) := fun n y p hp => by
    simp only [hFn, cut_latInv (r n) y p hp, hVL y p hp, huL y p hp]
  have hzero : ∀ n, ∫ x, fderiv ℝ (Fn n) (shortLift d x) e = 0 := fun n =>
    integral_fderiv_shortLift_eq_zero (hFC n) (hFL n) e
  set f : UnitAddTorus (Fin d) → ℂ := fun x =>
    (fderiv ℝ V (shortLift d x) e) • u (shortLift d x) +
      V (shortLift d x) • fderiv ℝ u (shortLift d x) e with hf
  have hθ : ∀ x : UnitAddTorus (Fin d), x ≠ 0 → 0 < theta (shortLift d x) := fun x hx =>
    theta_pos_of_cell (shortLift_mem_cell x) (shortLift_ne_zero hx)
  have hlim : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      Tendsto (fun n => fderiv ℝ (Fn n) (shortLift d x) e) atTop (𝓝 (f x)) := by
    filter_upwards [ae_ne_zero hd] with x hx
    have hpos := hθ x hx
    have hsmall : ∀ᶠ n in atTop, 2 * r n ^ 2 < theta (shortLift d x) := by
      have : Tendsto (fun n => 2 * r n ^ 2) atTop (𝓝 0) := by
        simpa using (hr0.pow 2).const_mul 2
      exact this.eventually (eventually_lt_nhds hpos)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsmall] with n hn
    rw [hFd n _ hpos, cut_eq_zero_of_gt hn (hr n), fderiv_cut_eq_zero_of_gt hn (hr n)]
    simp only [hf, sub_zero, one_mul, ContinuousLinearMap.zero_apply, mul_zero]
    rw [add_comm]
  have hbound : ∀ n, ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      ‖fderiv ℝ (Fn n) (shortLift d x) e‖ ≤ (2 + Cη * ‖e‖) * H x := by
    intro n
    filter_upwards [ae_ne_zero hd] with x hx
    set y := shortLift d x
    obtain ⟨h1, h2, h3⟩ := hdom x hx
    have hy0 : y ≠ 0 := shortLift_ne_zero hx
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hc0 := chi_nonneg (theta y / r n ^ 2)
    have hc1 := chi_le_one (theta y / r n ^ 2)
    have hcut : |1 - cut (r n) y| ≤ 1 := by
      simp only [cut]; rw [abs_le]; constructor <;> linarith
    have hDc := hCη (r n) (hr n) y (shortLift_mem_cell x) hy0 e
    rw [hFd n y (hθ x hx)]
    have hH0 : 0 ≤ H x := le_trans (by positivity) h1
    have hA : ‖((1 - cut (r n) y) * V y) • fderiv ℝ u y e‖ ≤ H x := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      calc |1 - cut (r n) y| * |V y| * ‖fderiv ℝ u y e‖ ≤ 1 * |V y| * ‖fderiv ℝ u y e‖ := by
            gcongr
        _ ≤ H x := by rw [one_mul]; exact h2
    have hB : ‖((1 - cut (r n) y) * fderiv ℝ V y e - V y * fderiv ℝ (cut (r n)) y e) • u y‖ ≤
        H x + Cη * ‖e‖ * H x := by
      rw [norm_smul, Real.norm_eq_abs]
      have hq : |V y| * ‖u y‖ ≤ ‖y‖ * H x := by
        rw [div_le_iff₀ hny] at h3; linarith
      calc |(1 - cut (r n) y) * fderiv ℝ V y e - V y * fderiv ℝ (cut (r n)) y e| * ‖u y‖
          ≤ (|fderiv ℝ V y e| + |V y| * (Cη * ‖e‖ / ‖y‖)) * ‖u y‖ := by
            gcongr
            refine (abs_sub _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]; nlinarith [abs_nonneg (fderiv ℝ V y e)]
            · rw [abs_mul]; gcongr
        _ = |fderiv ℝ V y e| * ‖u y‖ + Cη * ‖e‖ * (|V y| * ‖u y‖) / ‖y‖ := by ring
        _ ≤ H x + Cη * ‖e‖ * (‖y‖ * H x) / ‖y‖ := by gcongr
        _ = H x + Cη * ‖e‖ * H x := by field_simp
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ H x + (H x + Cη * ‖e‖ * H x) := add_le_add hA hB
      _ = (2 + Cη * ‖e‖) * H x := by ring
  have hmeas : ∀ n, AEStronglyMeasurable (fun x => fderiv ℝ (Fn n) (shortLift d x) e) volume :=
    fun n => ((measurable_fderiv_apply_const ℝ (Fn n) e).comp measurable_shortLift).aestronglyMeasurable
  have hT := tendsto_integral_of_dominated_convergence (fun x => (2 + Cη * ‖e‖) * H x) hmeas
    (hH.const_mul _) hbound hlim
  have hf0 : ∫ x, f x = 0 := by
    have : Tendsto (fun n => ∫ x, fderiv ℝ (Fn n) (shortLift d x) e) atTop (𝓝 0) := by
      simp only [hzero]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hT this
  have hi1 : Integrable (fun x => (fderiv ℝ V (shortLift d x) e) • u (shortLift d x)) volume := by
    refine hH.mono' ((((measurable_fderiv_apply_const ℝ V e).comp measurable_shortLift).smul
      (hu.continuous.measurable.comp measurable_shortLift)).aestronglyMeasurable) ?_
    filter_upwards [ae_ne_zero hd] with x hx
    rw [norm_smul, Real.norm_eq_abs]; exact (hdom x hx).1
  have hi2 : Integrable (fun x => V (shortLift d x) • fderiv ℝ u (shortLift d x) e) volume := by
    refine hH.mono' (((hVm.comp measurable_shortLift).smul
      ((measurable_fderiv_apply_const ℝ u e).comp measurable_shortLift)).aestronglyMeasurable) ?_
    filter_upwards [ae_ne_zero hd] with x hx
    rw [norm_smul, Real.norm_eq_abs]; exact (hdom x hx).2.1
  rw [hf, integral_add hi1 hi2] at hf0
  exact eq_neg_of_add_eq_zero_left hf0

end RieszPoincare.Providers.Ann
