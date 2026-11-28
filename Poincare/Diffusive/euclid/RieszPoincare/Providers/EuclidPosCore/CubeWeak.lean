import RieszPoincare.Providers.EuclidPosCore.Mollify
import RieszPoincare.Providers.CubePoincare.Scaled

/-!
# Cube Poincaré inequality for functions with a weak `L²_loc` gradient

`cube_double_le`: if `f ∈ L¹_loc` has weak gradient `H` with `‖H‖² ∈ L¹_loc`, then on a cube
`Q = a + [0,r]^d` whose unit neighbourhood lies in `T`,
`∬_{Q×Q} (f(x) − f(y))² ≤ 2 r^d r² ∫_T ‖H‖²`.

Proof: the smooth case is the audited `cube_poincare` (`CubePoincare/Scaled.lean`) rewritten in
double-integral form; for `f`, apply it to `mollify n f`, whose gradient is the mollified `H`
(`fderiv_mollify_apply`), bound `‖∇(mollify n f)‖² ≤ mollify n ‖H‖²` (Jensen) and
`∫_Q mollify n ‖H‖² ≤ ∫_T ‖H‖²`, then pass to the limit by Fatou (`mollify n f → f` a.e.).
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.EuclidPosCore

open RieszPoincare.EuclidStationary RieszPoincare.Providers.CubePoincare

variable {d : ℕ}

lemma isCompact_cube (a : OneParticle d) (r : ℝ) : IsCompact (cube a r) := by
  have : cube a r = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' (univ.pi fun i => Icc (a i) (a i + r)) := by
    ext x; simp [cube, Pi.le_def, forall_and, EuclideanSpace.equiv]
  rw [this]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.2
    (isCompact_univ_pi fun i => isCompact_Icc)

lemma measureReal_cube' (a : OneParticle d) {r : ℝ} (hr : 0 < r) :
    volume.real (cube a r) = r ^ d := by
  rw [measureReal_cube a hr, Fintype.card_fin]

/-- The double-integral form of the cube Poincaré inequality for `C¹` functions. -/
lemma double_le_of_contDiff {g : OneParticle d → ℝ} (hg : ContDiff ℝ 1 g) (a : OneParticle d)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ p in cube a r ×ˢ cube a r, ENNReal.ofReal ((g p.1 - g p.2) ^ 2) ≤
      ENNReal.ofReal (2 * r ^ d * r ^ 2 * ∫ x in cube a r, ‖gradient g x‖ ^ 2) := by
  set Q := cube a r with hQ
  have hQc : IsCompact Q := isCompact_cube a r
  have hQm : MeasurableSet Q := measurableSet_cube a r
  have hgc : Continuous g := hg.continuous
  set V := volume.real Q with hV
  have hV' : V = r ^ d := measureReal_cube' a hr
  have hVpos : 0 < V := by rw [hV']; positivity
  have hpoin := cube_poincare a hr g hg
  rw [← hQ] at hpoin
  set A := ∫ x in Q, g x ^ 2 with hA
  set B := ∫ x in Q, g x with hB
  have i1 : IntegrableOn g Q := hgc.continuousOn.integrableOn_compact hQc
  have i2 : IntegrableOn (fun x => g x ^ 2) Q := (hgc.pow 2).continuousOn.integrableOn_compact hQc
  have i0 : IntegrableOn (fun _ : OneParticle d => (1 : ℝ)) Q :=
    continuous_const.continuousOn.integrableOn_compact hQc
  -- the product integral
  have hprodc : Continuous fun p : OneParticle d × OneParticle d => (g p.1 - g p.2) ^ 2 := by
    fun_prop
  have iP : IntegrableOn (fun p : OneParticle d × OneParticle d => (g p.1 - g p.2) ^ 2)
      (Q ×ˢ Q) (volume.prod volume) :=
    hprodc.continuousOn.integrableOn_compact (hQc.prod hQc)
  have hinner : ∀ x, ∫ y in Q, (g x - g y) ^ 2 = V * g x ^ 2 - 2 * g x * B + A := by
    intro x
    have e : (fun y => (g x - g y) ^ 2) = fun y =>
        (g x ^ 2 * 1 - 2 * g x * g y) + g y ^ 2 := by funext y; ring
    have ja : IntegrableOn (fun y => g x ^ 2 * 1 - 2 * g x * g y) Q :=
      (i0.const_mul _).sub (i1.const_mul _)
    rw [e, integral_add ja i2,
      integral_sub (i0.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul,
      setIntegral_const, smul_eq_mul, mul_one]
    ring
  have hI : ∫ p in Q ×ˢ Q, (g p.1 - g p.2) ^ 2 ∂(volume.prod volume) = 2 * V * A - 2 * B ^ 2 := by
    rw [setIntegral_prod _ iP]
    simp only [hinner]
    have e : (fun x => V * g x ^ 2 - 2 * g x * B + A) = fun x =>
        (V * g x ^ 2 - (2 * B) * g x) + A * 1 := by funext x; ring
    have ja : IntegrableOn (fun x => V * g x ^ 2 - (2 * B) * g x) Q :=
      (i2.const_mul _).sub (i1.const_mul _)
    have jb : IntegrableOn (fun _ : OneParticle d => A * 1) Q := i0.const_mul _
    rw [e, integral_add ja jb,
      integral_sub (i2.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, setIntegral_const, smul_eq_mul, mul_one]
    ring
  -- the variance
  have havg : ⨍ y in Q, g y = B / V := by
    rw [setAverage_eq, smul_eq_mul, div_eq_inv_mul]
  have hvar : ∫ x in Q, (g x - ⨍ y in Q, g y) ^ 2 = A - B ^ 2 / V := by
    rw [havg]
    have e : (fun x => (g x - B / V) ^ 2) = fun x =>
        (g x ^ 2 - (2 * (B / V)) * g x) + (B / V) ^ 2 * 1 := by funext x; ring
    have ja : IntegrableOn (fun x => g x ^ 2 - (2 * (B / V)) * g x) Q := i2.sub (i1.const_mul _)
    have jb : IntegrableOn (fun _ : OneParticle d => (B / V) ^ 2 * 1) Q := i0.const_mul _
    rw [e, integral_add ja jb,
      integral_sub i2 (i1.const_mul _), integral_const_mul, integral_const_mul,
      setIntegral_const, smul_eq_mul, mul_one]
    field_simp
    ring
  have hle : 2 * V * A - 2 * B ^ 2 ≤ 2 * r ^ d * r ^ 2 * ∫ x in Q, ‖gradient g x‖ ^ 2 := by
    rw [hvar] at hpoin
    have h2 : 2 * V * A - 2 * B ^ 2 = 2 * V * (A - B ^ 2 / V) := by
      field_simp
    rw [h2, ← hV']
    calc 2 * V * (A - B ^ 2 / V) ≤ 2 * V * (r ^ 2 * ∫ x in Q, ‖gradient g x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hpoin (mul_nonneg (by norm_num) hVpos.le)
      _ = _ := by ring
  rw [Measure.volume_eq_prod, ← ofReal_integral_eq_lintegral_ofReal iP
    (ae_of_all _ fun p => sq_nonneg _), hI]
  exact ENNReal.ofReal_le_ofReal hle

lemma mollify_mono (n : ℕ) {f g : OneParticle d → ℝ} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) (h : ∀ t, f t ≤ g t) (x : OneParticle d) :
    mollify n f x ≤ mollify n g x := by
  rw [mollify_apply, mollify_apply]
  exact integral_mono (integrable_eta_mul hf n x) (integrable_eta_mul hg n x)
    fun t => mul_le_mul_of_nonneg_left (h t) (eta_nonneg _ _)

lemma mollify_const_mul (n : ℕ) (k : OneParticle d → ℝ) (c : ℝ) (x : OneParticle d) :
    mollify n (fun t => c * k t) x = c * mollify n k x := by
  rw [mollify_apply, mollify_apply, ← integral_const_mul]
  congr 1; ext t; ring

/-- `‖∇(mollify n f)‖² ≤ mollify n ‖H‖²`. -/
lemma norm_gradient_mollify_sq_le {f : OneParticle d → ℝ} {H : OneParticle d → OneParticle d}
    (hf : LocallyIntegrable f volume) (hHm : AEStronglyMeasurable H volume)
    (hH1 : LocallyIntegrable (fun x => ‖H x‖) volume)
    (hH2 : LocallyIntegrable (fun x => ‖H x‖ ^ 2) volume)
    (hweak : ∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ w : OneParticle d, ∫ x, fderiv ℝ ψ x w * f x = -∫ x, ψ x * ⟪H x, w⟫)
    (n : ℕ) (x : OneParticle d) :
    ‖gradient (mollify n f) x‖ ^ 2 ≤ mollify n (fun t => ‖H t‖ ^ 2) x := by
  have hb : ‖fderiv ℝ (mollify n f) x‖ ≤ mollify n (fun t => ‖H t‖) x := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mollify_nonneg n (fun t => norm_nonneg _) x)
      fun w => ?_
    rw [fderiv_mollify_apply hf w (fun ψ hψ hψs => hweak ψ hψ hψs w) n x, Real.norm_eq_abs]
    have hHc : LocallyIntegrable (fun t => ‖w‖ * ‖H t‖) volume := hH1.smul ‖w‖
    have hbd : ∀ t, |⟪H t, w⟫| ≤ ‖w‖ * ‖H t‖ := fun t => by
      rw [mul_comm]; exact abs_real_inner_le_norm _ _
    have hHwa : LocallyIntegrable (fun t => |⟪H t, w⟫|) volume :=
      hHc.mono (continuous_abs.comp_aestronglyMeasurable
        (hHm.inner aestronglyMeasurable_const)) (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖w‖ * ‖H t‖)]
        exact hbd t)
    refine (abs_mollify_le n _ x).trans ?_
    rw [mul_comm, ← mollify_const_mul]
    exact mollify_mono n hHwa hHc hbd x
  rw [← norm_fderiv_eq_norm_gradient]
  calc ‖fderiv ℝ (mollify n f) x‖ ^ 2 ≤ mollify n (fun t => ‖H t‖) x ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ ≤ mollify n (fun t => ‖H t‖ ^ 2) x := sq_mollify_le n hH1 hH2 x

/-- **Cube Poincaré for weak gradients**, double-integral form. -/
theorem cube_double_le {f : OneParticle d → ℝ} {H : OneParticle d → OneParticle d}
    (hf : LocallyIntegrable f volume) (hHm : AEStronglyMeasurable H volume)
    (hH2 : LocallyIntegrable (fun x => ‖H x‖ ^ 2) volume)
    (hweak : ∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ w : OneParticle d, ∫ x, fderiv ℝ ψ x w * f x = -∫ x, ψ x * ⟪H x, w⟫)
    (a : OneParticle d) {r : ℝ} (hr : 0 < r) (T : Set (OneParticle d)) (hTm : MeasurableSet T)
    (hT : ∀ x ∈ cube a r, ∀ t, dist x t < 1 → t ∈ T) :
    ∫⁻ p in cube a r ×ˢ cube a r, ENNReal.ofReal ((f p.1 - f p.2) ^ 2) ≤
      ENNReal.ofReal (2 * r ^ d * r ^ 2) * ∫⁻ t in T, ENNReal.ofReal (‖H t‖ ^ 2) := by
  set Q := cube a r with hQ
  have hQm : MeasurableSet Q := measurableSet_cube a r
  have hQc : IsCompact Q := isCompact_cube a r
  have hH21 : LocallyIntegrable (fun x => ‖H x‖ ^ 2 + 1) volume :=
    hH2.add (locallyIntegrable_const (1 : ℝ))
  have hH1 : LocallyIntegrable (fun x => ‖H x‖) volume :=
    hH21.mono hHm.norm (ae_of_all _ fun x => by
      simp only [Real.norm_eq_abs, abs_norm]
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖H x‖ ^ 2 + 1)]
      nlinarith [norm_nonneg (H x)])
  set C := ENNReal.ofReal (2 * r ^ d * r ^ 2) * ∫⁻ t in T, ENNReal.ofReal (‖H t‖ ^ 2)
  -- bound for each mollification
  have hn : ∀ n : ℕ, ∫⁻ p in Q ×ˢ Q,
      ENNReal.ofReal ((mollify n f p.1 - mollify n f p.2) ^ 2) ≤ C := by
    intro n
    have hgc : ContDiff ℝ ∞ (mollify n f) := contDiff_mollify n hf
    refine (double_le_of_contDiff (hgc.of_le (by simp)) a hr).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' le_rfl ?_
    calc ENNReal.ofReal (∫ x in Q, ‖gradient (mollify n f) x‖ ^ 2)
        ≤ ∫⁻ x in Q, ENNReal.ofReal (‖gradient (mollify n f) x‖ ^ 2) :=
          ofReal_integral_le_lintegral fun _ => sq_nonneg _
      _ ≤ ∫⁻ x in Q, ENNReal.ofReal (mollify n (fun t => ‖H t‖ ^ 2) x) :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal
            (norm_gradient_mollify_sq_le hf hHm hH1 hH2 hweak n x)
      _ ≤ ∫⁻ t in T, ENNReal.ofReal (‖H t‖ ^ 2) :=
          lintegral_mollify_le n (fun t => sq_nonneg _) (hHm.norm.aemeasurable.pow_const 2)
            Q T hQm hTm hT
  -- Fatou
  have hae := mollify_tendsto_ae hf
  have h1 : ∀ᵐ p ∂(volume.prod volume : Measure (OneParticle d × OneParticle d)),
      Tendsto (fun n => mollify n f p.1) atTop (𝓝 (f p.1)) :=
    Measure.quasiMeasurePreserving_fst.ae hae
  have h2 : ∀ᵐ p ∂(volume.prod volume : Measure (OneParticle d × OneParticle d)),
      Tendsto (fun n => mollify n f p.2) atTop (𝓝 (f p.2)) :=
    Measure.quasiMeasurePreserving_snd.ae hae
  have hlim : ∀ᵐ p ∂((volume : Measure (OneParticle d × OneParticle d)).restrict (Q ×ˢ Q)),
      ENNReal.ofReal ((f p.1 - f p.2) ^ 2) = liminf (fun n =>
        ENNReal.ofReal ((mollify n f p.1 - mollify n f p.2) ^ 2)) atTop := by
    refine ae_restrict_of_ae ?_
    rw [Measure.volume_eq_prod]
    filter_upwards [h1, h2] with p hp1 hp2
    refine (Tendsto.liminf_eq ?_).symm
    exact (ENNReal.continuous_ofReal.tendsto _).comp ((hp1.sub hp2).pow 2)
  calc ∫⁻ p in Q ×ˢ Q, ENNReal.ofReal ((f p.1 - f p.2) ^ 2)
      = ∫⁻ p in Q ×ˢ Q, liminf (fun n =>
          ENNReal.ofReal ((mollify n f p.1 - mollify n f p.2) ^ 2)) atTop :=
        lintegral_congr_ae hlim
    _ ≤ liminf (fun n => ∫⁻ p in Q ×ˢ Q,
          ENNReal.ofReal ((mollify n f p.1 - mollify n f p.2) ^ 2)) atTop := by
        refine lintegral_liminf_le' fun n => ?_
        have hc : Continuous (mollify n f) := (contDiff_mollify n hf).continuous
        exact (ENNReal.continuous_ofReal.comp
          (((hc.comp continuous_fst).sub (hc.comp continuous_snd)).pow 2)).measurable.aemeasurable
    _ ≤ C := liminf_le_of_frequently_le' (Frequently.of_forall hn)

end RieszPoincare.EuclidPosCore
