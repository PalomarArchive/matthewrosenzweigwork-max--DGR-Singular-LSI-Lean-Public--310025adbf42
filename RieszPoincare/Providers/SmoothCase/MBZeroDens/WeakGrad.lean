module

public import RieszPoincare.Providers.SmoothCase.MBZeroDens.DensityBasics

@[expose] public section

set_option autoImplicit false

/-!
# The weak gradient of `g * ρ` (part of `eq:macrobnd#density-regularity`, L725–L733)

For `ρ ∈ L²` and `L²` functions `h_j` with `ĥ_j(ℓ) = 2πi ℓ_j ĝ(ℓ) ρ̂(ℓ)`, the field
`G = (Re h_j)_j` is the distributional gradient of `g * ρ = BackgroundPotential g ρ`:
`∫ (g * ρ) div v dm = -∫ G·v dm` for every smooth field `v`.  Route: Fubini moves the convolution
onto `div v` (`K = g̃ * div v`, bounded), Parseval against `ρ`, the convolution identity
`K̂ = ĝ (div v)^`, `(∂_j v_j)^(ℓ) = 2πi ℓ_j v̂_j(ℓ)`, and Parseval for `∫ G_j v_j`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff ComplexConjugate RealInnerProductSpace

namespace RieszPoincare.Providers.SmoothCase.MBZeroDens

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase.Macro
open RieszPoincare.Providers.SmoothCase.MacroBnd RieszPoincare.Providers.TorusPair UnitAddTorus

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- `ĝ(ℓ)` as a real number: `0` at `ℓ = 0`, `a (2π|ℓ|)^{s-d}` otherwise. -/
noncomputable def gam (d : ℕ) (s a : ℝ) (ℓ : Fin d → ℤ) : ℝ :=
  if ℓ = 0 then 0 else a * (2 * Real.pi * ‖freqVec ℓ‖) ^ (s - d)

lemma mFourierCoeff_rieszKernel (hd : 2 ≤ d) {s : ℝ} (hsd : s < (d : ℝ)) (a : ℝ)
    (ℓ : Fin d → ℤ) :
    mFourierCoeff (fun z => (RieszKernel d s a 0 z : ℂ)) ℓ = (gam d s a ℓ : ℂ) := by
  have h := RieszPoincare.Providers.Ann.gHat_eq hd hsd a ℓ
  unfold RieszPoincare.Providers.Ann.gHat at h
  rw [h, gam]
  split_ifs <;> simp

/-- The field `G = (Re h_j)_j`. -/
noncomputable def fieldOf (h : Fin d → UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d)) :
    E d :=
  WithLp.toLp 2 (fun j => (h j x).re)

lemma norm_sq_fieldOf (h : Fin d → UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d)) :
    ‖fieldOf h x‖ ^ 2 = ∑ j, (h j x).re ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [fieldOf]

lemma measurable_fieldOf {h : Fin d → UnitAddTorus (Fin d) → ℂ}
    (hm : ∀ j, StronglyMeasurable (h j)) : Measurable (fieldOf h) :=
  (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_lambda _ fun j => Complex.measurable_re.comp (hm j).measurable)

lemma memLp_fieldOf {h : Fin d → UnitAddTorus (Fin d) → ℂ}
    (hm : ∀ j, StronglyMeasurable (h j)) (h2 : ∀ j, MemLp (h j) 2) :
    MemLp (fieldOf h) 2 ∧ ∫ x, ‖fieldOf h x‖ ^ 2 ≤ ∑ j, ∫ x, ‖h j x‖ ^ 2 := by
  have hsq : ∀ j, Integrable (fun x => ‖h j x‖ ^ 2) := fun j =>
    (memLp_two_iff_integrable_sq_norm (hm j).aestronglyMeasurable).1 (h2 j)
  have hre : ∀ j, Integrable (fun x => (h j x).re ^ 2) := fun j =>
    (hsq j).mono' ((Complex.measurable_re.comp (hm j).measurable).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have := Complex.abs_re_le_norm (h j x)
        nlinarith [abs_nonneg (h j x).re, sq_abs (h j x).re])
  have hint : Integrable (fun x => ‖fieldOf h x‖ ^ 2) := by
    simp only [norm_sq_fieldOf]
    exact integrable_finsetSum _ fun j _ => hre j
  refine ⟨(memLp_two_iff_integrable_sq_norm (measurable_fieldOf hm).aestronglyMeasurable).2 hint, ?_⟩
  simp only [norm_sq_fieldOf]
  rw [integral_finsetSum _ fun j _ => hre j]
  refine Finset.sum_le_sum fun j _ => integral_mono (hre j) (hsq j) fun x => ?_
  have := Complex.abs_re_le_norm (h j x)
  nlinarith [abs_nonneg (h j x).re, sq_abs (h j x).re]

/-- Real Parseval: `∑ ‖ĥ(ℓ)‖² = ∫ ‖h‖²`. -/
lemma hasSum_norm_sq {h : UnitAddTorus (Fin d) → ℂ} (h2 : MemLp h 2) :
    HasSum (fun ℓ => ‖mFourierCoeff h ℓ‖ ^ 2) (∫ x, ‖h x‖ ^ 2) := by
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  have key := Complex.hasSum_re (hasSum_inner_of_memLp h2 h2)
  have hi : Integrable (fun x => conj (h x) * h x) := by
    have := h2.integrable_mul (p := 2) (q := 2) h2.star
    simpa [Pi.mul_def, mul_comm] using this
  have hre := integral_re hi
  simp only [RCLike.re_to_complex] at hre
  rw [← hre] at key
  convert key using 1
  · funext ℓ; rw [Complex.conj_mul']; norm_cast
  · congr 1; funext x; rw [Complex.conj_mul']; norm_cast

/-- **Weak gradient of `g * ρ`.** -/
theorem hasWeakGrad_of_coeff (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) {ρ : UnitAddTorus (Fin d) → ℝ} (hρm : Measurable ρ) (hρ2 : MemLp ρ 2)
    {h : Fin d → UnitAddTorus (Fin d) → ℂ} (hm : ∀ j, StronglyMeasurable (h j))
    (h2 : ∀ j, MemLp (h j) 2)
    (hcoef : ∀ j ℓ, mFourierCoeff (h j) ℓ = 2 * Real.pi * Complex.I * (ℓ j : ℂ) *
      (gam d s a ℓ : ℂ) * mFourierCoeff (fun x => (ρ x : ℂ)) ℓ) :
    HasWeakGrad (BackgroundPotential (RieszKernel d s a 0) ρ) (fieldOf h) := by
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  set g := RieszKernel d s a 0 with hgdef
  obtain ⟨hgm, hgi, hgev, -⟩ :=
    RieszPoincare.Providers.TorusKernel.rieszKernel_facts d hd s a hs hsd ha
  have hρ1 : Integrable ρ := hρ2.integrable (by norm_num)
  have hu : BackgroundPotential g ρ = fun x => ∫ t, ρ t * g (x - t) := by
    funext x
    simp only [BackgroundPotential, convolution_def, ContinuousLinearMap.mul_apply']
  have hdom := integrable_sub_abs hgm hgi hρm hρ1
  have hΦ : Integrable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      ρ p.1 * g (p.2 - p.1)) ((volume : Measure (UnitAddTorus (Fin d))).prod volume) :=
    hdom.mono' ((hρm.comp measurable_fst).mul
      (hgm.comp (measurable_snd.sub measurable_fst))).aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_mul])
  have hG := memLp_fieldOf hm h2
  refine ⟨?_, hG.1.integrable (by norm_num), fun v hv => ?_⟩
  · rw [hu]; exact hΦ.integral_prod_right
  -- the divergence as a function of the representative
  set W : (E d) → ℝ := fun z => ∑ j, fderiv ℝ (fun z => v (torusProj d z) j) z
    (EuclideanSpace.single j 1) with hWdef
  have hvj : ∀ j, ContDiff ℝ ∞ (fun z => v (torusProj d z) j) := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j).contDiff.comp hv
  have hWc : Continuous W := continuous_finsetSum _ fun j _ =>
    ((hvj j).continuous_fderiv (by simp)).clm_apply continuous_const
  set w : UnitAddTorus (Fin d) → ℝ := torusDiv v with hwdef
  have hwW : ∀ x, w x = W (torusRep d x) := fun x => rfl
  obtain ⟨Bw, hBw⟩ := exists_bound_comp_rep hWc
  have hwB : ∀ x, |w x| ≤ Bw := fun x => by rw [hwW, ← Real.norm_eq_abs]; exact hBw x
  have hwm : Measurable w := (stronglyMeasurable_comp_rep hWc).measurable
  -- Fubini: `∫ (g * ρ) w = ∫ ρ K`
  set K : UnitAddTorus (Fin d) → ℝ := fun t => ∫ x, g (x - t) * w x with hKdef
  set f : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ := fun t x => ρ t * g (x - t) * w x
  have hfi : Integrable (Function.uncurry f)
      ((volume : Measure (UnitAddTorus (Fin d))).prod volume) := by
    refine (hdom.const_mul Bw).mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact (((hρm.comp measurable_fst).mul (hgm.comp (measurable_snd.sub measurable_fst))).mul
        (hwm.comp measurable_snd)).aestronglyMeasurable
    · simp only [Function.uncurry, f, Real.norm_eq_abs, abs_mul]
      have := hwB p.2
      have h0 : 0 ≤ |ρ p.1| * |g (p.2 - p.1)| := by positivity
      nlinarith
  have hLHS : ∫ x, BackgroundPotential g ρ x * w x = ∫ t, ρ t * K t := by
    rw [hu]
    have e1 : ∀ x, (∫ t, ρ t * g (x - t)) * w x = ∫ t, f t x := fun x => by
      rw [← integral_mul_const]
    have e2 : ∀ t, ∫ x, f t x = ρ t * K t := fun t => by
      rw [hKdef, ← integral_const_mul]
      congr 1; funext x; simp only [f]; ring
    simp only [e1]
    rw [← integral_integral_swap hfi]
    simp only [e2]
  -- `K` is bounded and measurable
  have hKm : StronglyMeasurable K := by
    have : StronglyMeasurable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
        g (p.2 - p.1) * w p.2) :=
      ((hgm.comp (measurable_snd.sub measurable_fst)).mul (hwm.comp measurable_snd)).stronglyMeasurable
    exact this.integral_prod_right'
  have hKB : ∀ t, ‖K t‖ ≤ Bw * ∫ x, |g x| := by
    intro t
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_sub_right_eq_self (fun x => |g x|) t, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      ((hgi.abs.comp_sub_right t).const_mul Bw) (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    rw [mul_comm Bw]
    exact mul_le_mul_of_nonneg_left (hwB x) (abs_nonneg _)
  -- Parseval against `ρ`
  have hρc2 : MemLp (fun x => (ρ x : ℂ)) 2 := hρ2.ofReal
  have hKc2 : MemLp (fun t => (K t : ℂ)) 2 :=
    MemLp.of_bound (Complex.measurable_ofReal.comp hKm.measurable).aestronglyMeasurable
      (Bw * ∫ x, |g x|) (Eventually.of_forall fun t => by rw [Complex.norm_real]; exact hKB t)
  have P1 := Complex.hasSum_re (hasSum_inner_of_memLp hρc2 hKc2)
  have hP1val : (∫ x, conj ((ρ x : ℂ)) * (K x : ℂ)).re = ∫ t, ρ t * K t := by
    have : (fun x => conj ((ρ x : ℂ)) * (K x : ℂ)) = fun x => ((ρ x * K x : ℝ) : ℂ) := by
      funext x; rw [Complex.conj_ofReal]; push_cast; ring
    rw [this, integral_complex_ofReal, Complex.ofReal_re]
  rw [hP1val] at P1
  -- coefficients of `K` and of `div v`
  set vh : Fin d → (Fin d → ℤ) → ℂ := fun j ℓ => mFourierCoeff (fun x => (v x j : ℂ)) ℓ
  have hwc : ∀ ℓ, mFourierCoeff (fun x => (w x : ℂ)) ℓ =
      ∑ j, 2 * Real.pi * Complex.I * (ℓ j : ℂ) * vh j ℓ := by
    intro ℓ
    have hsplit : (fun x => (w x : ℂ)) = fun x => ∑ j,
        ((fderiv ℝ (fun z => v (torusProj d z) j) (torusRep d x) (EuclideanSpace.single j 1) : ℝ)
          : ℂ) := by
      funext x; rw [hwW, hWdef]; push_cast; rfl
    have hcj : ∀ j, Continuous (fun z => ((fderiv ℝ (fun z => v (torusProj d z) j) z
        (EuclideanSpace.single j 1) : ℝ) : ℂ)) := fun j =>
      Complex.continuous_ofReal.comp (((hvj j).continuous_fderiv (by simp)).clm_apply
        continuous_const)
    rw [hsplit, RieszPoincare.Providers.Ann.mFourierCoeff_eq]
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ =>
      ((integrable_comp_rep (hcj j) volume).bdd_mul (mFourier (-ℓ)).continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => (norm_mFourier_pt _ x).le))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd' := mFourierCoeff_fderiv (Ψ := fun x => v x j) (hvj j) j ℓ
    rw [RieszPoincare.Providers.Ann.mFourierCoeff_eq] at hd'
    exact hd'
  have hKc : ∀ ℓ, mFourierCoeff (fun t => (K t : ℂ)) ℓ =
      (gam d s a ℓ : ℂ) * ∑ j, 2 * Real.pi * Complex.I * (ℓ j : ℂ) * vh j ℓ := by
    intro ℓ
    rw [mFourierCoeff_conv hgm hgi hgev hwm hwB ℓ, mFourierCoeff_rieszKernel hd hsd a ℓ, hwc]
  -- Parseval for each component of `G`
  have hvj2 : ∀ j, MemLp (fun x => (v x j : ℂ)) 2 := fun j => by
    have hc : Continuous (fun z => ((v (torusProj d z) j : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (hvj j).continuous
    have := memLp_comp_rep hc 2 (volume : Measure (UnitAddTorus (Fin d)))
    simpa only [proj_rep] using this
  have P2 : ∀ j, HasSum (fun ℓ => (conj (vh j ℓ) * mFourierCoeff (h j) ℓ).re)
      (∫ x, v x j * (h j x).re) := by
    intro j
    have key := Complex.hasSum_re (hasSum_inner_of_memLp (hvj2 j) (h2 j))
    have hi : Integrable (fun x => conj ((v x j : ℝ) : ℂ) * h j x) := by
      have := (hvj2 j).star.integrable_mul (p := 2) (q := 2) (h2 j)
      simpa [Pi.mul_def] using this
    have hre := integral_re hi
    simp only [RCLike.re_to_complex] at hre
    have hval : (∫ x, conj (((v x j : ℝ) : ℂ)) * h j x).re = ∫ x, v x j * (h j x).re := by
      rw [← hre]
      congr 1; funext x
      simp [Complex.mul_re]
    rw [hval] at key
    exact key
  have P2s := hasSum_sum (s := Finset.univ) fun j _ => P2 j
  have hRHS : ∫ x, ⟪fieldOf h x, v x⟫ = ∑ j, ∫ x, v x j * (h j x).re := by
    have hij : ∀ j, Integrable (fun x => v x j * (h j x).re) := fun j => by
      have hc : Continuous (fun z => v (torusProj d z) j) := (hvj j).continuous
      obtain ⟨Bj, hBj⟩ := exists_bound_comp_rep hc
      have hvm : AEStronglyMeasurable (fun x => v x j) volume := by
        have := (stronglyMeasurable_comp_rep hc).aestronglyMeasurable
          (μ := (volume : Measure (UnitAddTorus (Fin d))))
        simpa only [proj_rep] using this
      have hb : ∀ x, ‖v x j‖ ≤ Bj := fun x => by
        have := hBj x; simpa only [proj_rep] using this
      exact ((h2 j).integrable (by norm_num)).re.bdd_mul hvm (Eventually.of_forall hb)
    rw [← integral_finsetSum _ fun j _ => hij j]
    congr 1
  -- termwise identity
  have hterm : ∀ ℓ : Fin d → ℤ,
      (conj (mFourierCoeff (fun x => (ρ x : ℂ)) ℓ) * mFourierCoeff (fun t => (K t : ℂ)) ℓ).re =
        -∑ j, (conj (vh j ℓ) * mFourierCoeff (h j) ℓ).re := by
    intro ℓ
    rw [hKc, Finset.mul_sum, Finset.mul_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcoef j ℓ]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
      Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have P1' : HasSum (fun ℓ => (conj (mFourierCoeff (fun x => (ρ x : ℂ)) ℓ) *
      mFourierCoeff (fun t => (K t : ℂ)) ℓ).re) (-∑ j, ∫ x, v x j * (h j x).re) := by
    simp only [hterm]
    exact P2s.neg
  have huniq := P1.unique P1'
  rw [hLHS, huniq, hRHS]

end RieszPoincare.Providers.SmoothCase.MBZeroDens
