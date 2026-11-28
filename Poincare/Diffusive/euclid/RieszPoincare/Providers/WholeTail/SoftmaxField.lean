import Tablet.ParticlePosition
import RieszPoincare.Providers.WholeTail.LogMaxConsequences
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# The softmax outward field of `prop:whole-tail` (source L2032–L2033, L2178–L2179)

`R(x) = ⟨x⟩ = (1+|x|²)^{1/2}`, `W = ∑ᵢ e^{aR(xᵢ)}`, `pᵢ = e^{aR(xᵢ)}/W`, and the
configuration field `Yᵢ = pᵢ ∇R(xᵢ) = pᵢ xᵢ / R(xᵢ)`.  The field is `C^∞`.
-/

namespace RieszPoincare.WholeTail

open scoped ContDiff

variable {d N : ℕ}

/-- `R(x) = ⟨x⟩ = (1 + |x|²)^{1/2}`. -/
noncomputable def bracket (x : OneParticle d) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)

lemma one_le_bracket (x : OneParticle d) : 1 ≤ bracket x := by
  unfold bracket
  calc (1 : ℝ) = Real.sqrt 1 := by simp
    _ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖x‖])

lemma bracket_pos (x : OneParticle d) : 0 < bracket x :=
  lt_of_lt_of_le one_pos (one_le_bracket x)

lemma contDiff_bracket : ContDiff ℝ ∞ (bracket (d := d)) := by
  unfold bracket
  refine (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x => ?_
  positivity

/-- The radii `Rᵢ = R(xᵢ)` of a configuration. -/
noncomputable def radii (X : ParticleConfig d N) : Fin N → ℝ :=
  fun i => bracket (ParticlePosition X i)

/-- The softmax field `Yᵢ = pᵢ ∇R(xᵢ) = pᵢ xᵢ/R(xᵢ)`. -/
noncomputable def softmaxField (a : ℝ) (X : ParticleConfig d N) : ParticleConfig d N :=
  WithLp.toLp 2 fun ik : Fin N × Fin d =>
    softmaxWeight a (radii X) ik.1 * (X ik / bracket (ParticlePosition X ik.1))

lemma softmaxField_apply (a : ℝ) (X : ParticleConfig d N) (ik : Fin N × Fin d) :
    softmaxField a X ik =
      softmaxWeight a (radii X) ik.1 * (X ik / bracket (ParticlePosition X ik.1)) := rfl

lemma contDiff_particlePosition (i : Fin N) :
    ContDiff ℝ ∞ fun X : ParticleConfig d N => ParticlePosition X i := by
  unfold ParticlePosition
  refine contDiff_piLp' 2 fun k => ?_
  exact contDiff_piLp_apply 2

lemma contDiff_radius (i : Fin N) :
    ContDiff ℝ ∞ fun X : ParticleConfig d N => radii X i :=
  contDiff_bracket.comp (contDiff_particlePosition i)

lemma contDiff_softmaxNorm (a : ℝ) :
    ContDiff ℝ ∞ fun X : ParticleConfig d N => softmaxNorm a (radii X) := by
  unfold softmaxNorm
  exact ContDiff.sum fun i _ => (contDiff_const.mul (contDiff_radius i)).exp

lemma contDiff_softmaxWeight (hN : 0 < N) (a : ℝ) (i : Fin N) :
    ContDiff ℝ ∞ fun X : ParticleConfig d N => softmaxWeight a (radii X) i := by
  unfold softmaxWeight
  exact ((contDiff_const.mul (contDiff_radius i)).exp).div (contDiff_softmaxNorm a)
    fun X => (softmaxNorm_pos hN a _).ne'

theorem contDiff_softmaxField (hN : 0 < N) (a : ℝ) :
    ContDiff ℝ ∞ (softmaxField (d := d) (N := N) a) := by
  refine contDiff_piLp' 2 fun ik => ?_
  simp only [softmaxField_apply]
  refine (contDiff_softmaxWeight hN a ik.1).mul ?_
  refine ContDiff.div ?_ (contDiff_radius ik.1) fun X => (bracket_pos _).ne'
  exact contDiff_piLp_apply 2

end RieszPoincare.WholeTail
