module

public import RieszPoincare.Providers.SmoothCase.MBZeroDens.ZeroBeta
public import RieszPoincare.Providers.Ann.GHat

@[expose] public section

set_option autoImplicit false

/-!
# Fourier tools on `𝕋^d` for `eq:macrobnd#density-regularity`

Internal helpers (no graph node of their own):
* functions `x ↦ P(x̃)` with `P` continuous on `ℝ^d` are bounded, measurable, integrable, `L^p`;
* the torus fundamental theorem `∫ ∂_w Q = 0` for a smooth periodic lift;
* `(∂_j Ψ)^(n) = 2πi n_j Ψ̂(n)` for smooth `Ψ`;
* Parseval for `L²` functions;
* the convolution identity `(g̃ * w)^(n) = ĝ(-n) ŵ(n)` for `K(t) = ∫ g(x - t) w(x) dx`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace RieszPoincare.Providers.SmoothCase.MBZeroDens

open RieszPoincareDraft RieszPoincare.Providers.TorusPair UnitAddTorus

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

section Rep

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
lemma exists_bound_comp_rep {P : (E d) → F} (hP : Continuous P) :
    ∃ C : ℝ, ∀ x : UnitAddTorus (Fin d), ‖P (torusRep d x)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (RieszPoincare.Providers.TorusKernel.unitBox_compact d).exists_bound_of_continuousOn
    hP.continuousOn
  exact ⟨C, fun x => hC _ (RieszPoincare.Providers.TorusKernel.torusRep_mem_unitBox d x)⟩

omit [NormedSpace ℝ F] in
lemma stronglyMeasurable_comp_rep {P : (E d) → F} (hP : Continuous P) :
    StronglyMeasurable (fun x : UnitAddTorus (Fin d) => P (torusRep d x)) :=
  hP.stronglyMeasurable.comp_measurable (RieszPoincare.Providers.TorusKernel.torusRep_measurable d)

omit [NormedSpace ℝ F] in
lemma integrable_comp_rep {P : (E d) → F} (hP : Continuous P)
    (ν : Measure (UnitAddTorus (Fin d))) [IsFiniteMeasure ν] :
    Integrable (fun x => P (torusRep d x)) ν := by
  obtain ⟨C, hC⟩ := exists_bound_comp_rep hP
  exact Integrable.mono' (integrable_const C) (stronglyMeasurable_comp_rep hP).aestronglyMeasurable
    (Eventually.of_forall hC)

omit [NormedSpace ℝ F] in
lemma memLp_comp_rep {P : (E d) → F} (hP : Continuous P) (p : ℝ≥0∞)
    (ν : Measure (UnitAddTorus (Fin d))) [IsFiniteMeasure ν] :
    MemLp (fun x => P (torusRep d x)) p ν := by
  obtain ⟨C, hC⟩ := exists_bound_comp_rep hP
  exact MemLp.of_bound (stronglyMeasurable_comp_rep hP).aestronglyMeasurable C
    (Eventually.of_forall hC)

lemma fderiv_lift_eq_rep' (Q : UnitAddTorus (Fin d) → F) (y : E d) :
    fderiv ℝ (fun z => Q (torusProj d z)) y =
      fderiv ℝ (fun z => Q (torusProj d z)) (torusRep d (torusProj d y)) := by
  set k : E d := y - torusRep d (torusProj d y)
  have hk : torusProj d k = 0 := by
    simp only [k, torusProj_sub, proj_rep, sub_self]
  have hfun : (fun z => Q (torusProj d (z - k))) = fun z => Q (torusProj d z) := by
    funext z; rw [torusProj_sub, hk, sub_zero]
  have h := fderiv_comp_sub (𝕜 := ℝ) (f := fun z => Q (torusProj d z)) (x := y) k
  rw [hfun] at h
  rw [h]
  congr 1
  simp only [k, sub_sub_cancel]

/-- **Torus fundamental theorem**: `∫_{𝕋^d} DQ(x̃) w dm = 0` for a smooth periodic lift. -/
lemma integral_fderiv_lift_eq_zero [CompleteSpace F] {Q : UnitAddTorus (Fin d) → F}
    (hQ : ContDiff ℝ ∞ (fun z => Q (torusProj d z))) (w : E d) :
    ∫ x, fderiv ℝ (fun z => Q (torusProj d z)) (torusRep d x) w = 0 := by
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  set P : (E d) → F := fun z => Q (torusProj d z) with hPdef
  have hPc : Continuous P := hQ.continuous
  have hPd : Differentiable ℝ P := hQ.differentiable (by simp)
  have hDc : Continuous (fderiv ℝ P) := hQ.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ : ∃ C, ∀ y, ‖fderiv ℝ P y‖ ≤ C := by
    obtain ⟨C, hC⟩ := exists_bound_comp_rep hDc
    exact ⟨C, fun y => by rw [hPdef, fderiv_lift_eq_rep']; exact hC _⟩
  set Φ : ℝ → F := fun t => ∫ x, P (torusRep d x + t • w) with hΦ
  have hconst : ∀ t, Φ t = Φ 0 := by
    intro t
    have h1 : ∀ s : ℝ, ∀ x, P (torusRep d x + s • w) = Q (x + torusProj d (s • w)) := by
      intro s x; simp only [P, torusProj_add, proj_rep]
    simp only [Φ, h1]
    rw [integral_add_right_eq_self (fun x => Q x) (torusProj d (t • w)),
      integral_add_right_eq_self (fun x => Q x)]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (UnitAddTorus (Fin d)))) (x₀ := (0 : ℝ)) (s := univ) univ_mem
    (F := fun t x => P (torusRep d x + t • w))
    (F' := fun t x => fderiv ℝ P (torusRep d x + t • w) w)
    (bound := fun _ => C * ‖w‖)
    (Eventually.of_forall fun t =>
      (stronglyMeasurable_comp_rep (hPc.comp (continuous_add_const (t • w)))).aestronglyMeasurable)
    (integrable_comp_rep (hPc.comp (continuous_add_const _)) _)
    (stronglyMeasurable_comp_rep ((hDc.clm_apply continuous_const).comp
      (continuous_add_const ((0 : ℝ) • w)))).aestronglyMeasurable
    (Eventually.of_forall fun x t _ => (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)))
    (integrable_const _)
    (Eventually.of_forall fun x t _ => by
      have h1 : HasDerivAt (fun s : ℝ => torusRep d x + s • w) w t := by
        simpa using ((hasDerivAt_id t).smul_const w).const_add (torusRep d x)
      exact (hPd _).hasFDerivAt.comp_hasDerivAt t h1)
  have h2 : HasDerivAt Φ 0 0 := by
    have : Φ = fun _ => Φ 0 := funext hconst
    rw [this]; exact hasDerivAt_const _ _
  have := key.2.unique h2
  simpa using this

end Rep

/-! ### Characters -/

lemma fourier_sub_pt (k : ℤ) (a b : AddCircle (1 : ℝ)) :
    fourier k (a - b) = fourier k a * fourier (-k) b := by
  simp only [fourier_apply, sub_eq_add_neg, smul_add, smul_neg, neg_smul, AddCircle.toCircle_add,
    Circle.coe_mul]

lemma mFourier_sub_pt (m : Fin d → ℤ) (x y : UnitAddTorus (Fin d)) :
    mFourier m (x - y) = mFourier m x * mFourier (-m) y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.sub_apply, Pi.neg_apply, fourier_sub_pt,
    Finset.prod_mul_distrib]

lemma norm_mFourier_pt (m : Fin d → ℤ) (x : UnitAddTorus (Fin d)) : ‖mFourier m x‖ = 1 :=
  RieszPoincare.Providers.Ann.norm_mFourier_apply m x

lemma mFourier_lift_eq_exp (n : Fin d → ℤ) (z : E d) :
    mFourier n (torusProj d z) =
      Complex.exp (∑ j, 2 * Real.pi * Complex.I * (n j : ℂ) * ((z j : ℝ) : ℂ)) := by
  simp only [mFourier, ContinuousMap.coe_mk, torusProj, fourier_coe_apply, Complex.exp_sum]
  simp

/-- The linear form `z ↦ 2πi n·z`. -/
noncomputable def freqCLM (n : Fin d → ℤ) : (E d) →L[ℝ] ℂ :=
  ∑ j, (2 * Real.pi * Complex.I * (n j : ℂ)) • (Complex.ofRealCLM.comp (EuclideanSpace.proj j))

lemma freqCLM_apply (n : Fin d → ℤ) (z : E d) :
    freqCLM n z = ∑ j, 2 * Real.pi * Complex.I * (n j : ℂ) * ((z j : ℝ) : ℂ) := by
  simp [freqCLM, smul_eq_mul]

lemma freqCLM_single (n : Fin d → ℤ) (j : Fin d) :
    freqCLM n (EuclideanSpace.single j 1) = 2 * Real.pi * Complex.I * (n j : ℂ) := by
  rw [freqCLM_apply, Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp

lemma hasFDerivAt_mFourier_lift (n : Fin d → ℤ) (z : E d) :
    HasFDerivAt (fun z : E d => mFourier n (torusProj d z))
      (mFourier n (torusProj d z) • freqCLM n) z := by
  have hfun : (fun z : E d => mFourier n (torusProj d z)) = fun z => Complex.exp (freqCLM n z) := by
    funext z; rw [mFourier_lift_eq_exp, freqCLM_apply]
  have he : mFourier n (torusProj d z) = Complex.exp (freqCLM n z) := by
    rw [mFourier_lift_eq_exp, freqCLM_apply]
  rw [hfun, he]
  exact (freqCLM n).hasFDerivAt.cexp

/-- **Fourier coefficients of a derivative**: `(∂_j Ψ)^(n) = 2πi n_j Ψ̂(n)`. -/
theorem mFourierCoeff_fderiv {Ψ : UnitAddTorus (Fin d) → ℝ}
    (hΨ : ContDiff ℝ ∞ (fun z => Ψ (torusProj d z))) (j : Fin d) (n : Fin d → ℤ) :
    mFourierCoeff (fun x => ((fderiv ℝ (fun z => Ψ (torusProj d z)) (torusRep d x)
        (EuclideanSpace.single j 1) : ℝ) : ℂ)) n =
      2 * Real.pi * Complex.I * (n j : ℂ) * mFourierCoeff (fun x => (Ψ x : ℂ)) n := by
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  set ψ : (E d) → ℝ := fun z => Ψ (torusProj d z) with hψdef
  set e : (E d) := EuclideanSpace.single j 1
  set Ef : (E d) → ℂ := fun z => mFourier (-n) (torusProj d z) with hEf
  set Q : UnitAddTorus (Fin d) → ℂ := fun x => mFourier (-n) x * (Ψ x : ℂ) with hQdef
  have hψd : Differentiable ℝ ψ := hΨ.differentiable (by simp)
  have hQ : ContDiff ℝ ∞ (fun z => Q (torusProj d z)) :=
    (contDiff_mFourier_lift (-n)).mul (Complex.ofRealCLM.contDiff.comp hΨ)
  have h0 := integral_fderiv_lift_eq_zero hQ e
  set c : ℂ := 2 * Real.pi * Complex.I * ((-n) j : ℂ)
  set A : (E d) → ℂ := fun z => c * (Ef z * (ψ z : ℂ))
  set B : (E d) → ℂ := fun z => Ef z * ((fderiv ℝ ψ z e : ℝ) : ℂ)
  have hD : ∀ z, fderiv ℝ (fun z => Q (torusProj d z)) z e = A z + B z := by
    intro z
    have h1 := hasFDerivAt_mFourier_lift (-n) z
    have h2 : HasFDerivAt (fun z => ((ψ z : ℝ) : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ ψ z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z (hψd z).hasFDerivAt
    have h3 : HasFDerivAt (fun z => mFourier (-n) (torusProj d z) * ((ψ z : ℝ) : ℂ)) _ z :=
      h1.mul h2
    have hfun : (fun z => Q (torusProj d z)) =
        fun z => mFourier (-n) (torusProj d z) * ((ψ z : ℝ) : ℂ) := rfl
    rw [hfun, h3.fderiv]
    simp only [A, B, Ef, add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, freqCLM_single, c, e]
    ring
  have hAc : Continuous A :=
    continuous_const.mul ((contDiff_mFourier_lift (-n)).continuous.mul
      (Complex.continuous_ofReal.comp hΨ.continuous))
  have hBc : Continuous B :=
    (contDiff_mFourier_lift (-n)).continuous.mul (Complex.continuous_ofReal.comp
      ((hΨ.continuous_fderiv (by simp)).clm_apply continuous_const))
  simp only [hD] at h0
  rw [integral_add (integrable_comp_rep hAc _) (integrable_comp_rep hBc _)] at h0
  have hA : ∫ x, A (torusRep d x) = c * mFourierCoeff (fun x => (Ψ x : ℂ)) n := by
    rw [integral_const_mul, RieszPoincare.Providers.Ann.mFourierCoeff_eq]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Ef, ψ, proj_rep]
  have hB : ∫ x, B (torusRep d x) = mFourierCoeff (fun x => ((fderiv ℝ ψ (torusRep d x) e : ℝ) : ℂ)) n := by
    rw [RieszPoincare.Providers.Ann.mFourierCoeff_eq]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [B, Ef, proj_rep]
  rw [← hB]
  have : ∫ x, B (torusRep d x) = -∫ x, A (torusRep d x) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h0
  rw [this, hA]
  simp only [c, Pi.neg_apply, Int.cast_neg]
  ring

/-! ### Parseval -/

/-- **Parseval** for `L²` functions on `𝕋^d`. -/
theorem hasSum_inner_of_memLp {f h : UnitAddTorus (Fin d) → ℂ} (hf : MemLp f 2) (hh : MemLp h 2) :
    HasSum (fun n => conj (mFourierCoeff f n) * mFourierCoeff h n) (∫ x, conj (f x) * h x) := by
  rw [RieszPoincare.Providers.Ann.volume_eq_pi_haar] at hf hh ⊢
  have key := hasSum_prod_mFourierCoeff (hf.toLp f) (hh.toLp h)
  have ef : ∀ n, mFourierCoeff (hf.toLp f) n = mFourierCoeff f n := fun n =>
    integral_congr_ae (by filter_upwards [hf.coeFn_toLp] with x hx; rw [hx])
  have eh : ∀ n, mFourierCoeff (hh.toLp h) n = mFourierCoeff h n := fun n =>
    integral_congr_ae (by filter_upwards [hh.coeFn_toLp] with x hx; rw [hx])
  have ei : ∫ x, conj (hf.toLp f x) * hh.toLp h x
        ∂(Measure.pi fun _ : Fin d => AddCircle.haarAddCircle (T := 1)) =
      ∫ x, conj (f x) * h x ∂(Measure.pi fun _ : Fin d => AddCircle.haarAddCircle (T := 1)) :=
    integral_congr_ae ((hf.coeFn_toLp.and hh.coeFn_toLp).mono fun x hx => by
      simp only [hx.1, hx.2])
  have key' : HasSum (fun n => conj (mFourierCoeff (hf.toLp f) n) * mFourierCoeff (hh.toLp h) n)
      (∫ x, conj (hf.toLp f x) * hh.toLp h x
        ∂(Measure.pi fun _ : Fin d => AddCircle.haarAddCircle (T := 1))) := key
  simp only [ef, eh, ei] at key'
  exact key'

/-! ### Convolution -/

lemma fourier_add_pt (k : ℤ) (a b : AddCircle (1 : ℝ)) :
    fourier k (a + b) = fourier k a * fourier k b := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

lemma mFourier_add_pt (m : Fin d → ℤ) (x y : UnitAddTorus (Fin d)) :
    mFourier m (x + y) = mFourier m x * mFourier m y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_add_pt,
    Finset.prod_mul_distrib]

lemma integrable_sub_abs {g : UnitAddTorus (Fin d) → ℝ} (hgm : Measurable g) (hgi : Integrable g)
    {a : UnitAddTorus (Fin d) → ℝ} (ham : Measurable a) (hai : Integrable a) :
    Integrable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) => |a p.1| * |g (p.2 - p.1)|)
      ((volume : Measure (UnitAddTorus (Fin d))).prod volume) := by
  have hm : AEStronglyMeasurable
      (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) => |a p.1| * |g (p.2 - p.1)|)
      ((volume : Measure (UnitAddTorus (Fin d))).prod volume) :=
    ((ham.comp measurable_fst).abs.mul
      (hgm.comp (measurable_snd.sub measurable_fst)).abs).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  refine ⟨Eventually.of_forall fun t => ?_, ?_⟩
  · show Integrable (fun x => |a t| * |g (x - t)|) volume
    exact (hgi.abs.comp_sub_right t).const_mul _
  · have h : ∀ t : UnitAddTorus (Fin d),
        ∫ x, ‖|a t| * |g (x - t)|‖ = |a t| * ∫ x, |g x| := by
      intro t
      simp only [Real.norm_eq_abs, abs_mul, abs_abs]
      rw [integral_const_mul, integral_sub_right_eq_self (fun x => |g x|) t]
    simp only [h]
    exact hai.abs.mul_const _

/-- **Convolution theorem**: for `K(t) = ∫ g(x - t) w(x) dx`, `K̂(n) = ĝ(-n) ŵ(n)`. -/
theorem mFourierCoeff_conv {g w : UnitAddTorus (Fin d) → ℝ} (hgm : Measurable g)
    (hgi : Integrable g) (hgev : ∀ x, g (-x) = g x) (hwm : Measurable w) {B : ℝ}
    (hwB : ∀ x, |w x| ≤ B) (n : Fin d → ℤ) :
    mFourierCoeff (fun t => ((∫ x, g (x - t) * w x : ℝ) : ℂ)) n =
      mFourierCoeff (fun x => (g x : ℂ)) n * mFourierCoeff (fun x => (w x : ℂ)) n := by
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  set f : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℂ := fun t x =>
    mFourier (-n) t * ((g (x - t) : ℝ) : ℂ) * ((w x : ℝ) : ℂ) with hf
  have hdom := integrable_sub_abs hgm hgi (measurable_const (a := (1 : ℝ)))
    (integrable_const (1 : ℝ))
  have hfi : Integrable (Function.uncurry f)
      ((volume : Measure (UnitAddTorus (Fin d))).prod volume) := by
    refine Integrable.mono' (hdom.const_mul B) ?_ (Eventually.of_forall fun p => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      show Measurable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
        mFourier (-n) p.1 * ((g (p.2 - p.1) : ℝ) : ℂ) * ((w p.2 : ℝ) : ℂ))
      exact (((mFourier (-n)).continuous.measurable.comp measurable_fst).mul
        (Complex.measurable_ofReal.comp (hgm.comp (measurable_snd.sub measurable_fst)))).mul
          (Complex.measurable_ofReal.comp (hwm.comp measurable_snd))
    · simp only [Function.uncurry, f, norm_mul, norm_mFourier_pt, Complex.norm_real,
        Real.norm_eq_abs, one_mul, abs_one]
      have := hwB p.2
      have h0 : 0 ≤ |g (p.2 - p.1)| := abs_nonneg _
      nlinarith
  have hL : mFourierCoeff (fun t => ((∫ x, g (x - t) * w x : ℝ) : ℂ)) n =
      ∫ t, ∫ x, f t x := by
    rw [RieszPoincare.Providers.Ann.mFourierCoeff_eq]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [f]
    rw [← integral_complex_ofReal, ← integral_const_mul]
    congr 1; funext x; push_cast; ring
  rw [hL, integral_integral_swap hfi]
  have hinner : ∀ x, ∫ t, f t x = mFourier (-n) x * ((w x : ℝ) : ℂ) *
      mFourierCoeff (fun x => (g x : ℂ)) n := by
    intro x
    have h1 : ∀ t, f t x = mFourier (-n) x * ((w x : ℝ) : ℂ) *
        (mFourier (-n) (t - x) * ((g (t - x) : ℝ) : ℂ)) := by
      intro t
      have hc : mFourier (-n) t = mFourier (-n) (t - x) * mFourier (-n) x := by
        rw [← mFourier_add_pt, sub_add_cancel]
      have hg : g (x - t) = g (t - x) := by rw [← hgev, neg_sub]
      simp only [f, hc, hg]; ring
    simp only [h1]
    rw [integral_const_mul]
    congr 1
    rw [integral_sub_right_eq_self (fun s => mFourier (-n) s * ((g s : ℝ) : ℂ)) x,
      RieszPoincare.Providers.Ann.mFourierCoeff_eq]
  simp only [hinner]
  rw [integral_mul_const, mul_comm]
  congr 1
  rw [RieszPoincare.Providers.Ann.mFourierCoeff_eq]

end RieszPoincare.Providers.SmoothCase.MBZeroDens
