import RieszPoincare.Providers.WholeTail.Kraichnan.EnvelopeFields
import RieszPoincare.Providers.WholeTail.Kraichnan.ParamPartial
import Tablet.ParticlePosition
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# A globally smooth extension of the envelope field family

`cutχ(k) = smoothTransition(4|k|² − 1)` is `C^∞`, `= 1` for `|k| ≥ 1`, `= 0` for `|k| ≤ 1/2`.
The configuration field `cfgField(k, X)_i = cutχ(k) · w_{k,m,c}(xᵢ)` is jointly `C²` on
`ℝ^d × (ℝ^d)^N` (for `h ∈ C²`) and equals the common deformation of `envField` on `|k| ≥ 1`.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.WholeTail.Kraichnan

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- Smooth cutoff `cutχ(k) = smoothTransition(4|k|² − 1)`. -/
noncomputable def cutχ (k : E n) : ℝ := Real.smoothTransition (4 * ‖k‖ ^ 2 - 1)

lemma cutχ_eq_one {k : E n} (hk : 1 ≤ ‖k‖) : cutχ k = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith)

lemma cutχ_eq_zero {k : E n} (hk : ‖k‖ < 1 / 2) : cutχ k = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg k])

lemma contDiff_cutχ : ContDiff ℝ ∞ (cutχ (n := n)) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)

/-- Cutting off a map smooth on `{k ≠ 0}` gives a globally smooth map. -/
lemma contDiff_cut_mul {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {m : ℕ}
    {Φ : (E n) × Z → ℝ} (hΦ : ∀ p : (E n) × Z, p.1 ≠ 0 → ContDiffAt ℝ m Φ p) :
    ContDiff ℝ m (fun p : (E n) × Z => cutχ p.1 * Φ p) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p.1 = 0
  · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    have hopen : {q : (E n) × Z | ‖q.1‖ < 1 / 2} ∈ 𝓝 p := by
      refine (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).mem_nhds ?_
      simp [hp]
    filter_upwards [hopen] with q hq
    simp [cutχ_eq_zero hq]
  · exact ((contDiff_cutχ.of_le (by exact_mod_cast le_top)).comp contDiff_fst).contDiffAt.mul
      (hΦ p hp)

/-- Coordinate `j` of `w_{k,m,c}(x)` without the cutoff. -/
noncomputable def fieldCoord (ξ : ℝ) (h : (E n) → ℝ) (m : Fin (n + 1)) (c : Bool) (j : Fin (n + 1))
    (q : (E n) × (E n)) : ℝ :=
  ‖q.1‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ) / 2) * h q.2 * trig c ⟪q.1, q.2⟫ *
    ((EuclideanSpace.single m (1 : ℝ) : E n) j - ⟪q.1, EuclideanSpace.single m 1⟫ / ‖q.1‖ ^ 2 * q.1 j)

lemma fieldCoord_eq (ξ : ℝ) (h : (E n) → ℝ) (m : Fin (n + 1)) (c : Bool) (j : Fin (n + 1))
    (k x : E n) : fieldCoord ξ h m c j (k, x) = (envField n ξ h k m c x) j := by
  simp [fieldCoord, envField, transv, smul_eq_mul]

lemma contDiffAt_fieldCoord {ξ : ℝ} {h : (E n) → ℝ} (hh : ContDiff ℝ 2 h) (m : Fin (n + 1))
    (c : Bool) (j : Fin (n + 1)) {q : (E n) × (E n)} (hq : q.1 ≠ 0) :
    ContDiffAt ℝ 2 (fieldCoord ξ h m c j) q := by
  have hk : ContDiffAt ℝ 2 (fun q : (E n) × (E n) => ‖q.1‖) q :=
    (contDiffAt_norm ℝ hq).comp q contDiff_fst.contDiffAt
  have hnz : ‖q.1‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hpow : ContDiffAt ℝ 2 (fun q : (E n) × (E n) => ‖q.1‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ) / 2)) q :=
    hk.rpow_const_of_ne hnz
  have hin : ContDiff ℝ 2 (fun q : (E n) × (E n) => ⟪q.1, q.2⟫) := contDiff_fst.inner ℝ contDiff_snd
  have htrig : ContDiff ℝ 2 (fun q : (E n) × (E n) => trig c ⟪q.1, q.2⟫) := by
    cases c
    · exact Real.contDiff_sin.comp hin
    · exact Real.contDiff_cos.comp hin
  have hcoord : ∀ l : Fin (n + 1), ContDiff ℝ 2 (fun q : (E n) × (E n) => q.1 l) := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp contDiff_fst
  have hsq : ContDiffAt ℝ 2 (fun q : (E n) × (E n) => ‖q.1‖ ^ 2) q :=
    ((contDiff_norm_sq ℝ).comp contDiff_fst).contDiffAt
  have htr : ContDiffAt ℝ 2 (fun q : (E n) × (E n) =>
      (EuclideanSpace.single m (1 : ℝ) : E n) j - ⟪q.1, EuclideanSpace.single m 1⟫ / ‖q.1‖ ^ 2 * q.1 j) q :=
    contDiffAt_const.sub ((((contDiff_fst.inner ℝ contDiff_const).contDiffAt).div hsq
      (pow_ne_zero 2 hnz)).mul (hcoord j).contDiffAt)
  unfold fieldCoord
  exact ((hpow.mul (hh.comp contDiff_snd).contDiffAt).mul htrig.contDiffAt).mul htr

/-- The cut-off configuration field `(k, X) ↦ (cutχ(k) w_{k,m,c}(xᵢ))ᵢ`. -/
noncomputable def cfgField {N : ℕ} (ξ : ℝ) (h : (E n) → ℝ) (m : Fin (n + 1)) (c : Bool)
    (p : (E n) × ParticleConfig (n + 1) N) : ParticleConfig (n + 1) N :=
  WithLp.toLp 2 fun ij : Fin N × Fin (n + 1) =>
    cutχ p.1 * fieldCoord ξ h m c ij.2 (p.1, ParticlePosition p.2 ij.1)

/-- On `|k| ≥ 1` the cut-off field is the common deformation of `envField`. -/
lemma cfgField_eq {N : ℕ} (ξ : ℝ) (h : (E n) → ℝ) (m : Fin (n + 1)) (c : Bool) {k : E n}
    (hk : 1 ≤ ‖k‖) (X : ParticleConfig (n + 1) N) (ij : Fin N × Fin (n + 1)) :
    cfgField ξ h m c (k, X) ij = (envField n ξ h k m c (ParticlePosition X ij.1)) ij.2 := by
  simp [cfgField, cutχ_eq_one hk, fieldCoord_eq]

/-- **Joint `C²`** of the cut-off field family (for `h ∈ C²`). -/
theorem contDiff_cfgField {N : ℕ} {ξ : ℝ} {h : (E n) → ℝ} (hh : ContDiff ℝ 2 h)
    (m : Fin (n + 1)) (c : Bool) : ContDiff ℝ 2 (cfgField (N := N) ξ h m c) := by
  refine contDiff_piLp' 2 fun ij => ?_
  simp only [cfgField]
  have hpos : ContDiff ℝ 2 (fun p : (E n) × ParticleConfig (n + 1) N =>
      (p.1, ParticlePosition p.2 ij.1)) := by
    refine contDiff_fst.prodMk ?_
    unfold ParticlePosition
    exact PiLp.contDiff_toLp.comp (contDiff_pi.mpr fun k =>
      (contDiff_piLp_apply 2 (i := (ij.1, k))).comp contDiff_snd)
  exact contDiff_cut_mul (m := 2) fun p hp => by
    have := (contDiffAt_fieldCoord (ξ := ξ) hh m c ij.2
      (q := (p.1, ParticlePosition p.2 ij.1)) hp).comp p hpos.contDiffAt
    exact_mod_cast this

end RieszPoincare.WholeTail.Kraichnan
