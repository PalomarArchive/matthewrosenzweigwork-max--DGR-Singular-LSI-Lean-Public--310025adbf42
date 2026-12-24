module

public import RieszPoincare.Providers.SmoothCase.MacroBnd.Interfaces

@[expose] public section

set_option autoImplicit false

/-!
# `eq:macrobnd#zero-beta-case` (source L781–L787)

If a probability `μ` on `𝕋^d` satisfies `|∫ div v dμ| ≤ L_b ∫ |v| dμ` for every smooth field `v`
(`eq:weak` at `β = 0`), then `μ(A) ≤ exp(L_b diam 𝕋^d) m(A)` for every Borel set `A`.

Proof-route deviation (same mathematics, no heat kernel): instead of smoothing `μ` by the heat
kernel and bounding `|∇ log ρ_ε| ≤ L_b`, we smooth the *test function*.  For a smooth `φ ≥ 0`
and `w ∈ ℝ^d`, `F(t) = ∫ φ(x + t w) dμ(x)` has `F'(t) = ∫ div(φ(· + t w) w) dμ`, so
`|F'| ≤ L_b |w| F` and Grönwall gives `∫ φ dμ ≤ e^{L_b|w|} ∫ φ(x + w) dμ(x)` (this is the
oscillation bound `osc log ρ ≤ L_b |w|` of the source, in dual form).  Averaging over the
translation `w` (centred representative, `|w| ≤ diam = √d/2`) and Fubini give
`∫ φ dμ ≤ e^{L_b diam} ∫ φ dm` ("normalization").  Trigonometric polynomials
(Stone–Weierstrass) extend this to continuous `φ ≥ 0`, and outer approximation of closed sets
plus inner regularity give the set bound ("weak convergence").
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff BoundedContinuousFunction

namespace RieszPoincare.Providers.SmoothCase.MBZeroDens

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Macro
open RieszPoincare.Providers.SmoothCase.MacroBnd RieszPoincare.Providers.TorusPair

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-! ### Lifts and periodicity -/

lemma proj_rep (x : UnitAddTorus (Fin d)) : torusProj d (torusRep d x) = x :=
  RieszPoincare.Providers.TorusKernel.torusProj_torusRep d x

/-- The lift of `x ↦ φ(x + c)` is `z ↦ ψ(z + c̃)`. -/
lemma lift_shift (φ : UnitAddTorus (Fin d) → ℝ) (c : E d) (z : E d) :
    φ (torusProj d z + torusProj d c) = φ (torusProj d (z + c)) := by
  rw [torusProj_add]

/-- The derivative of a periodic lift is determined by the point of the torus. -/
lemma fderiv_lift_eq_rep (φ : UnitAddTorus (Fin d) → ℝ) (y : E d) :
    fderiv ℝ (fun z => φ (torusProj d z)) y =
      fderiv ℝ (fun z => φ (torusProj d z)) (torusRep d (torusProj d y)) := by
  set k : E d := y - torusRep d (torusProj d y)
  have hk : torusProj d k = 0 := by
    simp only [k, torusProj_sub, proj_rep, sub_self]
  have hfun : (fun z => φ (torusProj d (z - k))) = fun z => φ (torusProj d z) := by
    funext z; rw [torusProj_sub, hk, sub_zero]
  have h := fderiv_comp_sub (𝕜 := ℝ) (f := fun z => φ (torusProj d z)) (x := y) k
  rw [hfun] at h
  rw [h]
  congr 1
  simp only [k, sub_sub_cancel]

/-- The derivative of a smooth periodic lift is uniformly bounded. -/
lemma exists_bound_fderiv_lift {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : ContDiff ℝ ∞ (fun z => φ (torusProj d z))) :
    ∃ C : ℝ, ∀ y, ‖fderiv ℝ (fun z => φ (torusProj d z)) y‖ ≤ C := by
  have hc : Continuous (fderiv ℝ (fun z => φ (torusProj d z))) :=
    hφ.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := (RieszPoincare.Providers.TorusKernel.unitBox_compact d).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨C, fun y => by
    rw [fderiv_lift_eq_rep]
    exact hC _ (RieszPoincare.Providers.TorusKernel.torusRep_mem_unitBox d _)⟩

/-- The divergence of the field `x ↦ φ(x + c̃) w` is `Dψ(x̃ + c̃) w`. -/
lemma torusDiv_shift_smul {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : ContDiff ℝ ∞ (fun z => φ (torusProj d z))) (c w : E d) (x : UnitAddTorus (Fin d)) :
    torusDiv (fun x => φ (x + torusProj d c) • w) x =
      fderiv ℝ (fun z => φ (torusProj d z)) (torusRep d x + c) w := by
  set ψ : (E d) → ℝ := fun z => φ (torusProj d z)
  have hψd : Differentiable ℝ ψ := hφ.differentiable (by simp)
  unfold torusDiv
  have hj : ∀ j : Fin d, (fun z => (φ (torusProj d z + torusProj d c) • w) j) =
      fun z => w j * ψ (z + c) := by
    intro j; funext z
    simp only [ψ, PiLp.smul_apply, smul_eq_mul, lift_shift]
    ring
  have hder : ∀ j : Fin d, fderiv ℝ (fun z => w j * ψ (z + c)) (torusRep d x) =
      w j • fderiv ℝ ψ (torusRep d x + c) := by
    intro j
    have h1 : DifferentiableAt ℝ (fun z => ψ (z + c)) (torusRep d x) :=
      (differentiableAt_comp_add_right c).2 (hψd _)
    rw [fderiv_const_mul h1, fderiv_comp_add_right]
  simp only [hj, hder, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [RieszPoincare.Providers.TorusIBP.clm_apply_eq_sum (fderiv ℝ ψ (torusRep d x + c)) w]

/-- A continuous periodic lift is bounded. -/
lemma exists_bound_lift {ψ : (E d) → ℝ} (hc : Continuous ψ)
    (hper : ∀ y, ψ y = ψ (torusRep d (torusProj d y))) : ∃ C : ℝ, ∀ y, |ψ y| ≤ C := by
  obtain ⟨C, hC⟩ := (RieszPoincare.Providers.TorusKernel.unitBox_compact d).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨C, fun y => by
    rw [hper, ← Real.norm_eq_abs]
    exact hC _ (RieszPoincare.Providers.TorusKernel.torusRep_mem_unitBox d _)⟩

lemma lift_per (φ : UnitAddTorus (Fin d) → ℝ) (y : E d) :
    φ (torusProj d y) = φ (torusProj d (torusRep d (torusProj d y))) := by
  rw [proj_rep]

lemma integrable_of_continuous {f : UnitAddTorus (Fin d) → ℝ} (hf : Continuous f)
    (ν : Measure (UnitAddTorus (Fin d))) [IsFiniteMeasure ν] : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- **Grönwall along a translation** (dual form of `|∇ log ρ| ≤ L_b`): for a smooth `φ ≥ 0` and
`w ∈ ℝ^d`, `∫ φ dμ ≤ e^{L_b |w|} ∫ φ(x + w) dμ(x)`. -/
theorem integral_le_exp_mul_integral_shift {Lb : ℝ} (_hLb : 0 ≤ Lb) (μ : EmpSpace d)
    (hμ : ∀ v : UnitAddTorus (Fin d) → E d, SmoothField v →
      |∫ x, torusDiv v x ∂μ.toMeasure| ≤ Lb * ∫ x, ‖v x‖ ∂μ.toMeasure)
    {φ : UnitAddTorus (Fin d) → ℝ} (hφ : ContDiff ℝ ∞ (fun z => φ (torusProj d z)))
    (hφ0 : ∀ x, 0 ≤ φ x) (w : E d) :
    ∫ x, φ x ∂μ.toMeasure ≤
      Real.exp (Lb * ‖w‖) * ∫ x, φ (x + torusProj d w) ∂μ.toMeasure := by
  set ψ : (E d) → ℝ := fun z => φ (torusProj d z) with hψdef
  have hψc : Continuous ψ := hφ.continuous
  have hψd : Differentiable ℝ ψ := hφ.differentiable (by simp)
  obtain ⟨C, hC⟩ := exists_bound_fderiv_lift hφ
  obtain ⟨B, hB⟩ := exists_bound_lift hψc (lift_per φ)
  have hrep := RieszPoincare.Providers.TorusKernel.torusRep_measurable d
  have hval : ∀ (t : ℝ) (x : UnitAddTorus (Fin d)),
      ψ (torusRep d x + t • w) = φ (x + torusProj d (t • w)) := by
    intro t x
    simp only [ψ, torusProj_add, proj_rep]
  set F : ℝ → ℝ := fun t => ∫ x, ψ (torusRep d x + t • w) ∂μ.toMeasure with hFdef
  set F' : ℝ → ℝ := fun t => ∫ x, fderiv ℝ ψ (torusRep d x + t • w) w ∂μ.toMeasure with hF'def
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable (fun x => ψ (torusRep d x + t • w)) μ.toMeasure :=
    fun t => ((hψc.comp (continuous_add_const (t • w))).measurable.comp hrep).aestronglyMeasurable
  have hint : ∀ t : ℝ, Integrable (fun x => ψ (torusRep d x + t • w)) μ.toMeasure := fun t =>
    Integrable.mono' (integrable_const B) (hmeas t)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB _)
  have hDc : Continuous (fderiv ℝ ψ) := hφ.continuous_fderiv (by simp)
  have hderiv : ∀ t, HasDerivAt F (F' t) t := by
    intro t
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.toMeasure) (x₀ := t)
      (s := univ) univ_mem
      (F := fun t x => ψ (torusRep d x + t • w))
      (F' := fun t x => fderiv ℝ ψ (torusRep d x + t • w) w)
      (bound := fun _ => C * ‖w‖)
      (Eventually.of_forall hmeas) (hint t)
      (((hDc.clm_apply continuous_const).comp (continuous_add_const (t • w))).measurable.comp
        hrep).aestronglyMeasurable
      (Eventually.of_forall fun x s _ => (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)))
      (integrable_const _)
      (Eventually.of_forall fun x s _ => by
        have h1 : HasDerivAt (fun s : ℝ => torusRep d x + s • w) w s := by
          simpa using ((hasDerivAt_id s).smul_const w).const_add (torusRep d x)
        exact (hψd _).hasFDerivAt.comp_hasDerivAt s h1)
    exact key.2
  -- the derivative is the divergence of a smooth field
  have hF'le : ∀ t, |F' t| ≤ Lb * ‖w‖ * F t := by
    intro t
    set v : UnitAddTorus (Fin d) → E d := fun x => φ (x + torusProj d (t • w)) • w with hvdef
    have hv : SmoothField v := by
      unfold SmoothField
      have : (fun z => v (torusProj d z)) = fun z => ψ (z + t • w) • w := by
        funext z; simp only [v, ψ, torusProj_add]
      rw [this]
      exact (hφ.comp (contDiff_id.add contDiff_const)).smul contDiff_const
    have hdiv : ∀ x, torusDiv v x = fderiv ℝ ψ (torusRep d x + t • w) w :=
      fun x => torusDiv_shift_smul hφ (t • w) w x
    have hnorm : ∀ x, ‖v x‖ = ‖w‖ * ψ (torusRep d x + t • w) := by
      intro x
      rw [hval]
      show ‖φ (x + torusProj d (t • w)) • w‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ0 _), mul_comm]
    have h := hμ v hv
    simp only [hdiv, hnorm] at h
    rw [integral_const_mul] at h
    simpa only [F', F, mul_assoc] using h
  -- Grönwall: `H(s) = e^{K s} F(s)` is monotone
  set K : ℝ := Lb * ‖w‖ with hK
  have hH : Monotone (fun s => Real.exp (K * s) * F s) := by
    refine monotone_of_hasDerivAt_nonneg (f' := fun s => K * Real.exp (K * s) * F s +
      Real.exp (K * s) * F' s) (fun s => ?_) (fun s => ?_)
    · have h1 : HasDerivAt (fun s => Real.exp (K * s)) (Real.exp (K * s) * K) s := by
        simpa using ((hasDerivAt_id s).const_mul K).exp
      show HasDerivAt _ (K * Real.exp (K * s) * F s + Real.exp (K * s) * F' s) s
      exact (h1.mul (hderiv s)).congr_deriv (by ring)
    · have h1 := hF'le s
      have h2 := neg_abs_le (F' s)
      have he := Real.exp_pos (K * s)
      show 0 ≤ K * Real.exp (K * s) * F s + Real.exp (K * s) * F' s
      nlinarith
  have h01 := hH (show (0 : ℝ) ≤ 1 by norm_num)
  simp only [mul_zero, Real.exp_zero, one_mul, mul_one] at h01
  have hF0 : F 0 = ∫ x, φ x ∂μ.toMeasure := by
    simp only [F, zero_smul, add_zero, ψ, proj_rep]
  have hF1 : F 1 = ∫ x, φ (x + torusProj d w) ∂μ.toMeasure := by
    simp only [F, one_smul, ψ, torusProj_add, proj_rep]
  rw [← hF0, ← hF1]
  exact h01

lemma norm_shortLift_le_diam (y : UnitAddTorus (Fin d)) : ‖shortLift d y‖ ≤ torusDiam d := by
  unfold torusDiam
  have h := norm_sq_le_of_half (abs_shortLift_le y)
  have h2 : 2 * ‖shortLift d y‖ ≤ Real.sqrt d := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
    nlinarith
  linarith

/-- **Normalization**: `∫ φ dμ ≤ e^{L_b diam} ∫ φ dm` for continuous `φ ≥ 0` with smooth lift. -/
theorem integral_le_of_smooth {Lb : ℝ} (hLb : 0 ≤ Lb) (μ : EmpSpace d)
    (hμ : ∀ v : UnitAddTorus (Fin d) → E d, SmoothField v →
      |∫ x, torusDiv v x ∂μ.toMeasure| ≤ Lb * ∫ x, ‖v x‖ ∂μ.toMeasure)
    {φ : UnitAddTorus (Fin d) → ℝ} (hφc : Continuous φ)
    (hφ : ContDiff ℝ ∞ (fun z => φ (torusProj d z))) (hφ0 : ∀ x, 0 ≤ φ x) :
    ∫ x, φ x ∂μ.toMeasure ≤ Real.exp (Lb * torusDiam d) * ∫ x, φ x := by
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  set C := Real.exp (Lb * torusDiam d)
  have hpt : ∀ y : UnitAddTorus (Fin d),
      ∫ x, φ x ∂μ.toMeasure ≤ C * ∫ x, φ (x + y) ∂μ.toMeasure := by
    intro y
    have h := integral_le_exp_mul_integral_shift hLb μ hμ hφ hφ0 (shortLift d y)
    rw [torusProj_shortLift] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x => hφ0 _))
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (norm_shortLift_le_diam y) hLb)
  set f : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ := fun y x => φ (x + y)
  have hfc : Continuous (Function.uncurry f) :=
    hφc.comp (continuous_snd.add continuous_fst)
  obtain ⟨B, hB⟩ : ∃ B, ∀ x, |φ x| ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_univ (X := UnitAddTorus (Fin d))).exists_bound_of_continuousOn
      hφc.continuousOn
    exact ⟨B, fun x => by rw [← Real.norm_eq_abs]; exact hB x (mem_univ _)⟩
  have hfi : Integrable (Function.uncurry f)
      ((volume : Measure (UnitAddTorus (Fin d))).prod μ.toMeasure) :=
    Integrable.mono' (integrable_const B) hfc.aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]; exact hB _)
  have hswap := integral_integral_swap hfi
  have hinner : ∀ x : UnitAddTorus (Fin d), ∫ y, f y x = ∫ y, φ y := fun x =>
    integral_add_left_eq_self φ x
  calc ∫ x, φ x ∂μ.toMeasure = ∫ _y : UnitAddTorus (Fin d), ∫ x, φ x ∂μ.toMeasure := by
        rw [integral_const]; simp
    _ ≤ ∫ y : UnitAddTorus (Fin d), C * ∫ x, f y x ∂μ.toMeasure :=
        integral_mono (integrable_const _) (hfi.integral_prod_left.const_mul C) hpt
    _ = C * ∫ x, (∫ y, f y x) ∂μ.toMeasure := by
        rw [integral_const_mul]; congr 1
    _ = C * ∫ x, φ x := by
        congr 1
        have : (fun x => ∫ y, f y x) = fun _ => ∫ y, φ y := funext hinner
        rw [this, integral_const]; simp

/-! ### Trigonometric polynomials have smooth lifts -/

lemma contDiff_mFourier_lift (n : Fin d → ℤ) :
    ContDiff ℝ ∞ (fun z : E d => UnitAddTorus.mFourier n (torusProj d z)) := by
  have hfun : (fun z : E d => UnitAddTorus.mFourier n (torusProj d z)) = fun z =>
      ∏ j, Complex.exp (2 * Real.pi * Complex.I * (n j : ℂ) * ((z j : ℝ) : ℂ) / ((1 : ℝ) : ℂ)) := by
    funext z
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusProj, fourier_coe_apply]
  rw [hfun]
  refine contDiff_prod fun j _ => ?_
  refine Complex.contDiff_exp.comp ?_
  refine ContDiff.div_const (contDiff_const.mul ?_) _
  have hj : ContDiff ℝ ∞ (fun z : E d => z j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j).contDiff
  exact Complex.ofRealCLM.contDiff.comp hj

lemma contDiff_lift_of_mem_span {f : C(UnitAddTorus (Fin d), ℂ)}
    (hf : f ∈ Submodule.span ℂ (range (UnitAddTorus.mFourier (d := Fin d)))) :
    ContDiff ℝ ∞ (fun z : E d => f (torusProj d z)) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    exact contDiff_mFourier_lift n
  | zero => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : E d => (0 : ℂ)))
  | add x y _ _ hx hy => simpa using hx.add hy
  | smul a x _ hx => simpa using (contDiff_const (c := a)).mul hx

/-- **Continuous tests**: `∫ φ dμ ≤ e^{L_b diam} ∫ φ dm` for every continuous `φ ≥ 0`. -/
theorem integral_le_of_continuous {Lb : ℝ} (hLb : 0 ≤ Lb) (μ : EmpSpace d)
    (hμ : ∀ v : UnitAddTorus (Fin d) → E d, SmoothField v →
      |∫ x, torusDiv v x ∂μ.toMeasure| ≤ Lb * ∫ x, ‖v x‖ ∂μ.toMeasure)
    {φ : UnitAddTorus (Fin d) → ℝ} (hφc : Continuous φ) (hφ0 : ∀ x, 0 ≤ φ x) :
    ∫ x, φ x ∂μ.toMeasure ≤ Real.exp (Lb * torusDiam d) * ∫ x, φ x := by
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  set C := Real.exp (Lb * torusDiam d) with hCdef
  have hC : 0 < C := Real.exp_pos _
  have key : ∀ ε : ℝ, 0 < ε → ∫ x, φ x ∂μ.toMeasure ≤ C * (∫ x, φ x) + C * (2 * ε) := by
    intro ε hε
    set f : C(UnitAddTorus (Fin d), ℂ) := ⟨fun x => (φ x : ℂ), Complex.continuous_ofReal.comp hφc⟩
    have hf : f ∈ closure (Submodule.span ℂ (range (UnitAddTorus.mFourier (d := Fin d))) :
        Set C(UnitAddTorus (Fin d), ℂ)) := by
      rw [← Submodule.topologicalClosure_coe, UnitAddTorus.span_mFourier_closure_eq_top]
      exact Submodule.mem_top
    obtain ⟨b, hb, hfb⟩ := Metric.mem_closure_iff.1 hf ε hε
    set q : UnitAddTorus (Fin d) → ℝ := fun x => (b x).re + ε with hqdef
    have hclose : ∀ x, |φ x - (b x).re| < ε := by
      intro x
      have h1 : ‖f x - b x‖ < ε := lt_of_le_of_lt (by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist x) hfb
      have h2 : φ x - (b x).re = (f x - b x).re := by simp [f]
      rw [h2]
      exact lt_of_le_of_lt (Complex.abs_re_le_norm _) h1
    have hqc : Continuous q := (Complex.continuous_re.comp b.continuous).add continuous_const
    have hqs : ContDiff ℝ ∞ (fun z => q (torusProj d z)) :=
      (Complex.reCLM.contDiff.comp (contDiff_lift_of_mem_span hb)).add contDiff_const
    have hφq : ∀ x, φ x ≤ q x := fun x => by
      have := (abs_lt.1 (hclose x)); simp only [q]; linarith
    have hq0 : ∀ x, 0 ≤ q x := fun x => (hφ0 x).trans (hφq x)
    have hqφ : ∀ x, q x ≤ φ x + 2 * ε := fun x => by
      have := (abs_lt.1 (hclose x)); simp only [q]; linarith
    have h1 : ∫ x, φ x ∂μ.toMeasure ≤ ∫ x, q x ∂μ.toMeasure :=
      integral_mono (integrable_of_continuous hφc _) (integrable_of_continuous hqc _) hφq
    have h2 := integral_le_of_smooth hLb μ hμ hqc hqs hq0
    have h3 : ∫ x, q x ≤ ∫ x, (φ x + 2 * ε) :=
      integral_mono (integrable_of_continuous hqc _)
        (integrable_of_continuous (hφc.add continuous_const) _) hqφ
    rw [integral_add (integrable_of_continuous hφc _) (integrable_const _), integral_const] at h3
    rw [probReal_univ, one_smul] at h3
    calc ∫ x, φ x ∂μ.toMeasure ≤ C * ∫ x, q x := h1.trans h2
      _ ≤ C * ((∫ x, φ x) + 2 * ε) := mul_le_mul_of_nonneg_left h3 hC.le
      _ = _ := by ring
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have := key (δ / (2 * C)) (by positivity)
  have hcalc : C * (2 * (δ / (2 * C))) = δ := by field_simp
  rw [hcalc] at this
  exact this

/-- **`eq:macrobnd#zero-beta-case`** (L781–L787): `|∫ div v dμ| ≤ L_b ∫ |v| dμ` for all smooth
`v` implies `μ(A) ≤ exp(L_b diam 𝕋^d) m(A)` for every Borel `A`. -/
theorem zeroBetaCase : ZeroBetaCaseStmt := by
  intro d _hd Lb hLb μ hμ A hA
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  set C := Real.exp (Lb * torusDiam d)
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have hlin : ∀ f : UnitAddTorus (Fin d) →ᵇ ℝ≥0,
      ∫⁻ x, (f x : ℝ≥0∞) ∂μ.toMeasure ≤ ENNReal.ofReal C * ∫⁻ x, (f x : ℝ≥0∞) := by
    intro f
    have hfc : Continuous (fun x => (f x : ℝ)) := NNReal.continuous_coe.comp f.continuous
    rw [lintegral_coe_eq_integral _ (integrable_of_continuous hfc _),
      lintegral_coe_eq_integral _ (integrable_of_continuous hfc _), ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal
      (integral_le_of_continuous hLb μ hμ hfc fun x => (f x).2)
  have hclosed : ∀ K : Set (UnitAddTorus (Fin d)), IsClosed K →
      μ.toMeasure K ≤ ENNReal.ofReal C * volume K := by
    intro K hK
    have hlim := ENNReal.Tendsto.const_mul
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq hK
        (volume : Measure (UnitAddTorus (Fin d))))
      (Or.inr ENNReal.ofReal_ne_top : (volume K ≠ 0) ∨ ENNReal.ofReal C ≠ ⊤)
    exact ge_of_tendsto' hlim fun n =>
      (HasOuterApproxClosed.measure_le_lintegral hK μ.toMeasure n).trans (hlin _)
  rw [hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top _ _)]
  refine iSup_le fun K => iSup_le fun hKA => iSup_le fun hK => ?_
  exact (hclosed K hK).trans (by gcongr)

end RieszPoincare.Providers.SmoothCase.MBZeroDens
