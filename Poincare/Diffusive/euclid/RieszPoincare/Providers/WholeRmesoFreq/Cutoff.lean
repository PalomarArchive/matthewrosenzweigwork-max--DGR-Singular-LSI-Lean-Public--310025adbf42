import RieszPoincare.Providers.WholeTail.Kraichnan.CutoffField
import RieszPoincare.Providers.EuclidIBP.Corollaries

set_option autoImplicit false

/-!
# A globally smooth extension of the transverse family above frequency `λ` (E-27)

`cutL λ k = cutχ(λ⁻¹ k)` is `C^∞`, `= 1` for `|k| ≥ λ` and `= 0` for `|k| < λ/2`.  The configuration
field `cfgL λ (k, X)_i = cutL λ k · w_{k,m,b}(x_i)` is jointly `C²` (for `h ∈ C²`) and its slice
at `|k| ≥ λ` is the common deformation of `envField`.  (Same construction as
`WholeTail.Kraichnan.cfgField`, with the cutoff rescaled to the threshold `λ`.)
-/

open Set Filter Topology
open RieszPoincare.EuclidIBP
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.Providers.WholeRmesoFreq

open RieszPoincare.WholeTail.Kraichnan

variable {n : ℕ}

/-- `cutL λ k = cutχ(λ⁻¹ k)`. -/
noncomputable def cutL (lam : ℝ) (k : EuclideanSpace ℝ (Fin (n + 1))) : ℝ := cutχ (lam⁻¹ • k)

lemma cutL_eq_one {lam : ℝ} (hlam : 0 < lam) {k : EuclideanSpace ℝ (Fin (n + 1))}
    (hk : lam ≤ ‖k‖) : cutL lam k = 1 := by
  unfold cutL
  refine cutχ_eq_one ?_
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlam, inv_mul_eq_div, le_div_iff₀ hlam]
  linarith

lemma cutL_eq_zero {lam : ℝ} (hlam : 0 < lam) {k : EuclideanSpace ℝ (Fin (n + 1))}
    (hk : ‖lam⁻¹ • k‖ < 1 / 2) : cutL lam k = 0 :=
  let _ := hlam
  cutχ_eq_zero hk

lemma contDiff_cutL (lam : ℝ) : ContDiff ℝ ∞ (cutL (n := n) lam) :=
  contDiff_cutχ.comp (contDiff_const_smul _)

/-- Cutting off (at `λ`) a map smooth on `{k ≠ 0}` gives a globally smooth map. -/
lemma contDiff_cutL_mul {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {m : ℕ}
    {lam : ℝ} (hlam : 0 < lam) {Φ : EuclideanSpace ℝ (Fin (n + 1)) × Z → ℝ}
    (hΦ : ∀ p : EuclideanSpace ℝ (Fin (n + 1)) × Z, p.1 ≠ 0 → ContDiffAt ℝ m Φ p) :
    ContDiff ℝ m (fun p : EuclideanSpace ℝ (Fin (n + 1)) × Z => cutL lam p.1 * Φ p) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p.1 = 0
  · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    have hopen : {q : EuclideanSpace ℝ (Fin (n + 1)) × Z | ‖lam⁻¹ • q.1‖ < 1 / 2} ∈ 𝓝 p := by
      refine (isOpen_lt (continuous_norm.comp ((continuous_const_smul _).comp continuous_fst))
        continuous_const).mem_nhds ?_
      simp [hp]
    filter_upwards [hopen] with q hq
    simp [cutL_eq_zero hlam hq]
  · exact (((contDiff_cutL lam).of_le (by exact_mod_cast le_top)).comp contDiff_fst).contDiffAt.mul
      (hΦ p hp)

/-- The cut-off configuration field `(k, X) ↦ (cutL λ k · w_{k,m,b}(x_i))_i`. -/
noncomputable def cfgL {N : ℕ} (lam ξ : ℝ) (h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (m : Fin (n + 1)) (b : Bool)
    (p : EuclideanSpace ℝ (Fin (n + 1)) × ParticleConfig (n + 1) N) : ParticleConfig (n + 1) N :=
  WithLp.toLp 2 fun ij : Fin N × Fin (n + 1) =>
    cutL lam p.1 * fieldCoord ξ h m b ij.2 (p.1, ParticlePosition p.2 ij.1)

/-- On `|k| ≥ λ` the slice of the cut-off family is the common deformation of `envField`. -/
lemma cfgL_slice {N : ℕ} {lam : ℝ} (hlam : 0 < lam) (ξ : ℝ)
    (h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (m : Fin (n + 1)) (b : Bool)
    {k : EuclideanSpace ℝ (Fin (n + 1))} (hk : lam ≤ ‖k‖) :
    (fun X => cfgL (N := N) lam ξ h m b (k, X)) = commonField (envField n ξ h k m b) := by
  funext X
  ext ij
  simp only [cfgL, cutL_eq_one hlam hk, one_mul, fieldCoord_eq]
  rfl

/-- **Joint `C²`** of the cut-off family (for `h ∈ C²`). -/
theorem contDiff_cfgL {N : ℕ} {lam : ℝ} (hlam : 0 < lam) {ξ : ℝ}
    {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hh : ContDiff ℝ 2 h)
    (m : Fin (n + 1)) (b : Bool) : ContDiff ℝ 2 (cfgL (N := N) lam ξ h m b) := by
  refine contDiff_piLp' 2 fun ij => ?_
  simp only [cfgL]
  have hpos : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ParticleConfig (n + 1) N =>
      (p.1, ParticlePosition p.2 ij.1)) := by
    refine contDiff_fst.prodMk ?_
    unfold ParticlePosition
    exact PiLp.contDiff_toLp.comp (contDiff_pi.mpr fun k =>
      (contDiff_piLp_apply 2 (i := (ij.1, k))).comp contDiff_snd)
  exact contDiff_cutL_mul (m := 2) hlam fun p hp => by
    have := (contDiffAt_fieldCoord (ξ := ξ) hh m b ij.2
      (q := (p.1, ParticlePosition p.2 ij.1)) hp).comp p hpos.contDiffAt
    exact_mod_cast this

end RieszPoincare.Providers.WholeRmesoFreq
