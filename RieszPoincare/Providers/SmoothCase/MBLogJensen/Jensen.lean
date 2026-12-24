module

public import RieszPoincare.Providers.SmoothCase.MBLogJensen.LipRep

@[expose] public section

set_option autoImplicit false

/-!
# `eq:macrobnd#jensen-sup-bound` (L838–L853)

`JensenSupBoundStmt`: if `h = log ρ + β g * ρ` has `∇h = F` with `|F| ≤ L_b`, then `h` has an
`L_b`-Lipschitz representative (`lipschitz_rep`), and `ρ ≤ exp(L_b diam 𝕋^d + β G₀)` a.e.

Route: `∫ log ρ ≤ ∫ (ρ - 1) = 0` (`log x ≤ x - 1`, the source's Jensen step), `∫ g * ρ = ∫ρ ∫g = 0`
(`∫ g = 0` from the predecessor `RieszL1Foundation`), so the representative takes a value `≤ 0`
somewhere and is `≤ L_b diam` everywhere; `g * ρ ≥ -G₀` pointwise.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal Convolution

namespace RieszPoincare.Providers.SmoothCase.MBLogJensen

open RieszPoincareDraft RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusKernel
open RieszPoincare.Providers.SmoothCase.Macro RieszPoincare.Providers.SmoothCase.MacroBnd

variable {d : ℕ}

/-- A density of a probability measure has integral one. -/
lemma integral_density_eq_one {μ : EmpSpace d} {ρ : UnitAddTorus (Fin d) → ℝ}
    (hden : IsDensity μ ρ) : ∫ x, ρ x = 1 := by
  obtain ⟨hm, h0, heq⟩ := hden
  have h1 : μ.toMeasure univ = 1 := measure_univ
  rw [heq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm.aestronglyMeasurable, h1]
  simp

/-- **`eq:macrobnd#jensen-sup-bound`** (L838–L853). -/
theorem jensenSupBound : JensenSupBoundStmt := by
  intro d hd s a hs hsd ha μ ρ F β Lb G₀ hβ hLb hden hρ2 hρpos hlog2 hG₀ hFm hFb hW
  haveI := torus_volume_isProbability d
  set g := RieszKernel d s a 0 with hgdef
  set P := BackgroundPotential g ρ with hPdef
  obtain ⟨h', hlip, hae⟩ := lipschitz_rep hLb hW hFb
  refine ⟨⟨h', hlip, hae⟩, ?_⟩
  have hs0 : 0 ≤ s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨c, -, hfound⟩ := RieszL1Foundation d hd s a hs0 hsd ha
  obtain ⟨-, hgi, hg0, -⟩ := hfound 0 le_rfl
  have hρi : Integrable ρ := hρ2.integrable one_le_two
  have hρ1 := integral_density_eq_one hden
  have hli : Integrable (fun x => Real.log (ρ x)) := hlog2.integrable one_le_two
  have hPi : Integrable P := hρi.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hgi
  have hPint : ∫ x, P x = 0 := by
    have := integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ) (μ := volume) (ν := volume)
      hρi hgi
    have e : (fun x => P x) = fun x => (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x := rfl
    rw [e, this, hg0]
    simp
  have hlogle : ∫ x, Real.log (ρ x) ≤ 0 := by
    have h1 : ∫ x, Real.log (ρ x) ≤ ∫ x, (ρ x - 1) :=
      integral_mono_ae hli (hρi.sub (integrable_const 1))
        (hρpos.mono fun x hx => by have := Real.log_le_sub_one_of_pos hx; linarith)
    rw [integral_sub hρi (integrable_const 1), hρ1] at h1
    simp at h1
    linarith
  have hmean : ∫ x, (Real.log (ρ x) + β * P x) ≤ 0 := by
    rw [integral_add hli (hPi.const_mul β), integral_const_mul, hPint, mul_zero, add_zero]
    exact hlogle
  have hh'int : Integrable h' := hW.1.congr hae.symm
  have hh'mean : ∫ x, h' x = ∫ x, (Real.log (ρ x) + β * P x) := integral_congr_ae hae
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, h' p₀ ≤ 0 := by
    by_contra hcon
    push_neg at hcon
    have hsupp : Function.support h' = univ := eq_univ_of_forall fun p => (hcon p).ne'
    have hpos : 0 < ∫ x, h' x :=
      (integral_pos_iff_support_of_nonneg (fun x => (hcon x).le) hh'int).mpr
        (by rw [hsupp, measure_univ]; exact one_pos)
    linarith
  have hbound : ∀ x, h' x ≤ Lb * torusDiam d := fun x => by
    have h1 := (abs_le.mp (hlip x p₀)).2
    have h2 := mul_le_mul_of_nonneg_left (torusDist_le_diam x p₀) hLb
    linarith
  have hG₀nn : 0 ≤ G₀ := by
    have := hG₀ 0
    simp [hgdef, RieszKernel] at this
    linarith
  have hPlow : ∀ x, -G₀ ≤ P x := fun x => by
    have hPx : P x = ∫ t, ρ t * g (x - t) := rfl
    rw [hPx]
    by_cases hint : Integrable (fun t => ρ t * g (x - t))
    · calc -G₀ = ∫ t, ρ t * (-G₀) := by rw [integral_mul_const, hρ1, one_mul]
        _ ≤ ∫ t, ρ t * g (x - t) :=
          integral_mono (hρi.mul_const _) hint
            (fun t => mul_le_mul_of_nonneg_left (hG₀ _) (hden.2.1 t))
    · rw [integral_undef hint]
      linarith
  filter_upwards [hae, hρpos] with x hx hpos
  have h1 : Real.log (ρ x) + β * P x ≤ Lb * torusDiam d := by
    have := hbound x
    rw [hx] at this
    exact this
  have h2 : β * (-G₀) ≤ β * P x := mul_le_mul_of_nonneg_left (hPlow x) hβ
  have h3 : Real.log (ρ x) ≤ Lb * torusDiam d + β * G₀ := by linarith
  calc ρ x = Real.exp (Real.log (ρ x)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp (Lb * torusDiam d + β * G₀) := Real.exp_le_exp.mpr h3

end RieszPoincare.Providers.SmoothCase.MBLogJensen
