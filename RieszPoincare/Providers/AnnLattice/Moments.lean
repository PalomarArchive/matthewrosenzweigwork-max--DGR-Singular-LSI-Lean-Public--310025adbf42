module

public import RieszPoincare.Providers.AnnLattice.Riemann

@[expose] public section

/-!
# Continuum annular moments (`lem:ann#high-frequency`, continuum part)

On the unit annulus `annE d = {1 ≤ |y| ≤ 2}`, rotation invariance (reflections are measure
preserving) gives, for every unit vector `u`,
`∫ (|y|² - (p+3)(u·y)² + (p+2)(u·y)⁴/|y|²) dy = α (d-1)(d-p)/3 > 0`,
where `α = ∫ y₁⁴/|y|² dy`.  This is the source's spherical-mean computation
`E[(1-v²)((p+2)v²-1)] = -(d-1)(d-p)/(d(d+2))`, done with Lebesgue integrals.
-/

open Real Finset MeasureTheory Filter Topology

namespace RieszPoincare.Providers.AnnLattice

open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.Ann

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- `1 / max(|κ|², 1/4)`: equal to `|κ|^{-2}` for `|κ| ≥ 1/2`, continuous everywhere. -/
noncomputable def cutInv (κ : E d) : ℝ := (max (‖κ‖ ^ 2) (1 / 4))⁻¹

@[fun_prop]
lemma continuous_cutInv : Continuous (cutInv (d := d)) :=
  ((continuous_norm.pow 2).max continuous_const).inv₀
    (fun _ => (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne')

lemma cutInv_nonneg (κ : E d) : 0 ≤ cutInv κ := by unfold cutInv; positivity

lemma cutInv_of_le {κ : E d} (h : 1 / 2 ≤ ‖κ‖) : cutInv κ = (‖κ‖ ^ 2)⁻¹ := by
  rw [cutInv, max_eq_left]; nlinarith

/-- The quartic angular integrand of the high-frequency range. -/
noncomputable def gHigh (p : ℝ) (u κ : E d) : ℝ :=
  ‖κ‖ ^ 2 - (p + 3) * inner ℝ u κ ^ 2 + (p + 2) * (inner ℝ u κ ^ 4 * cutInv κ)

@[fun_prop]
lemma continuous_gHigh (p : ℝ) : Continuous (fun x : (E d) × (E d) => gHigh p x.1 x.2) := by
  unfold gHigh; fun_prop

lemma measurableSet_annE : MeasurableSet (annE d) := isClosed_annE.measurableSet

lemma integrableOn_annE {f : (E d) → ℝ} (hf : Continuous f) : IntegrableOn f (annE d) :=
  hf.continuousOn.integrableOn_compact isCompact_annE

/-- Transfer between the coordinate annulus and the Euclidean annulus. -/
lemma integral_annP (h : (E d) → ℝ) :
    ∫ x in annP d, h (WithLp.toLp 2 x) = ∫ y in annE d, h y :=
  (PiLp.volume_preserving_toLp (Fin d)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding h (annE d)

lemma preimage_annE (T : (E d) ≃ₗᵢ[ℝ] (E d)) : T ⁻¹' annE d = annE d := by
  ext y; simp [annE, T.norm_map]

lemma integral_annE_comp (T : (E d) ≃ₗᵢ[ℝ] (E d)) (h : (E d) → ℝ) :
    ∫ y in annE d, h (T y) = ∫ y in annE d, h y := by
  have := T.measurePreserving.setIntegral_preimage_emb T.toHomeomorph.measurableEmbedding h
    (annE d)
  rwa [preimage_annE] at this

/-- Rotation invariance: integrals of `g(u·y, |y|)` do not depend on the unit vector `u`. -/
lemma integral_dir_indep (g : ℝ → ℝ → ℝ) {u v : E d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∫ y in annE d, g (inner ℝ u y) ‖y‖ = ∫ y in annE d, g (inner ℝ v y) ‖y‖ := by
  by_cases huv : u = v
  · rw [huv]
  set K : Submodule ℝ (E d) := (ℝ ∙ (u - v))ᗮ
  have hT : K.reflection u = v := Submodule.reflection_sub (by rw [hu, hv])
  have hpt : ∀ y, g (inner ℝ v y) ‖y‖ = g (inner ℝ u (K.reflection y)) ‖K.reflection y‖ := by
    intro y
    rw [LinearIsometryEquiv.norm_map]
    congr 1
    calc inner ℝ v y = inner ℝ (K.reflection u) (K.reflection (K.reflection y)) := by
          rw [hT, K.reflection_reflection]
      _ = inner ℝ u (K.reflection y) := LinearIsometryEquiv.inner_map_map _ _ _
  simp_rw [hpt]
  exact (integral_annE_comp K.reflection (fun y => g (inner ℝ u y) ‖y‖)).symm

/-- Coordinate unit vectors. -/
noncomputable abbrev eV (i : Fin d) : E d := EuclideanSpace.single i (1 : ℝ)

lemma inner_eV (i : Fin d) (y : E d) : inner ℝ (eV i) y = y i := by
  simp [eV, EuclideanSpace.inner_single_left]

lemma norm_eV (i : Fin d) : ‖eV i‖ = 1 := by simp [eV]

lemma sum_inner_eV_sq (y : E d) : ∑ i, inner ℝ (eV i) y ^ 2 = ‖y‖ ^ 2 := by
  simp only [inner_eV, EuclideanSpace.real_norm_sq_eq]

/-- `α = ∫ (u·y)⁴/|y|²` for any unit `u`. -/
noncomputable def alpha4 (d : ℕ) (hd : 1 ≤ d) : ℝ :=
  ∫ y in annE d, inner ℝ (eV (⟨0, hd⟩ : Fin d)) y ^ 4 * cutInv y

lemma integral_quartic (hd : 1 ≤ d) {u : E d} (hu : ‖u‖ = 1) :
    ∫ y in annE d, inner ℝ u y ^ 4 * cutInv y = alpha4 d hd :=
  integral_dir_indep (fun t r => t ^ 4 * (max (r ^ 2) (1 / 4))⁻¹) hu (norm_eV _)

lemma integral_quadratic (hd : 1 ≤ d) {u : E d} (hu : ‖u‖ = 1) :
    ∫ y in annE d, inner ℝ u y ^ 2 =
      ∫ y in annE d, inner ℝ (eV (⟨0, hd⟩ : Fin d)) y ^ 2 :=
  integral_dir_indep (fun t _ => t ^ 2) hu (norm_eV _)

/-- Mixed fourth moments: `∫ y_i² y_j² / |y|² = α/3` for `i ≠ j`. -/
lemma integral_mixed (hd : 1 ≤ d) {i j : Fin d} (hij : i ≠ j) :
    ∫ y in annE d, inner ℝ (eV i) y ^ 2 * inner ℝ (eV j) y ^ 2 * cutInv y = alpha4 d hd / 3 := by
  set s : ℝ := (Real.sqrt 2)⁻¹ with hs
  have hs2 : s ^ 2 = 1 / 2 := by rw [hs, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  set up : E d := s • (eV i + eV j)
  set um : E d := s • (eV i - eV j)
  have hij' : inner ℝ (eV i) (eV j) = 0 := by rw [inner_eV]; simp [eV, hij.symm]
  have hji' : inner ℝ (eV j) (eV i) = 0 := by rw [inner_eV]; simp [eV, hij]
  have hii : inner ℝ (eV i) (eV i) = (1 : ℝ) := by rw [inner_eV]; simp [eV]
  have hjj : inner ℝ (eV j) (eV j) = (1 : ℝ) := by rw [inner_eV]; simp [eV]
  have hup : ‖up‖ = 1 := by
    have : ‖up‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [up, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, hij',
        hji', hii, hjj, RCLike.conj_to_real]
      nlinarith [hs2]
    nlinarith [norm_nonneg up]
  have hum : ‖um‖ = 1 := by
    have : ‖um‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [um, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, hij',
        hji', hii, hjj, RCLike.conj_to_real]
      nlinarith [hs2]
    nlinarith [norm_nonneg um]
  have hpt : ∀ y : E d, inner ℝ (eV i) y ^ 2 * inner ℝ (eV j) y ^ 2 * cutInv y =
      (2 * (inner ℝ up y ^ 4 * cutInv y) + 2 * (inner ℝ um y ^ 4 * cutInv y) -
        inner ℝ (eV i) y ^ 4 * cutInv y - inner ℝ (eV j) y ^ 4 * cutInv y) / 6 := by
    intro y
    simp only [up, um, inner_smul_left, inner_add_left, inner_sub_left, RCLike.conj_to_real]
    have h4 : s ^ 4 = 1 / 4 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]; norm_num
    have : (s * (inner ℝ (eV i) y + inner ℝ (eV j) y)) ^ 4 =
        s ^ 4 * (inner ℝ (eV i) y + inner ℝ (eV j) y) ^ 4 := by ring
    have h' : (s * (inner ℝ (eV i) y - inner ℝ (eV j) y)) ^ 4 =
        s ^ 4 * (inner ℝ (eV i) y - inner ℝ (eV j) y) ^ 4 := by ring
    rw [this, h', h4]
    ring
  simp_rw [hpt]
  have hc : ∀ w : E d, Continuous fun y : E d => inner ℝ w y ^ 4 * cutInv y := fun w => by
    fun_prop
  rw [integral_div, integral_sub, integral_sub, integral_add, integral_const_mul,
    integral_const_mul, integral_quartic hd hup, integral_quartic hd hum,
    integral_quartic hd (norm_eV i), integral_quartic hd (norm_eV j)]
  · ring
  all_goals first
    | exact integrableOn_annE (hc _)
    | exact (integrableOn_annE (hc _)).const_mul _
    | exact ((integrableOn_annE (hc _)).const_mul _).add ((integrableOn_annE (hc _)).const_mul _)
    | exact (((integrableOn_annE (hc _)).const_mul _).add
        ((integrableOn_annE (hc _)).const_mul _)).sub (integrableOn_annE (hc _))

lemma integral_mixed_all (hd : 1 ≤ d) (i j : Fin d) :
    ∫ y in annE d, inner ℝ (eV i) y ^ 2 * inner ℝ (eV j) y ^ 2 * cutInv y =
      alpha4 d hd / 3 + if i = j then 2 * alpha4 d hd / 3 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [if_true]
    have := integral_quartic hd (norm_eV i)
    rw [← this]
    have : ∀ y : E d, inner ℝ (eV i) y ^ 2 * inner ℝ (eV i) y ^ 2 * cutInv y =
        inner ℝ (eV i) y ^ 4 * cutInv y := fun y => by ring
    simp_rw [this]; ring
  · rw [integral_mixed hd hij, if_neg hij, add_zero]

/-- `∫ |y|² = α d (d+2)/3`. -/
lemma integral_normSq (hd : 1 ≤ d) :
    ∫ y in annE d, ‖y‖ ^ 2 = alpha4 d hd * d * (d + 2) / 3 := by
  have hpt : ∀ y ∈ annE d, ‖y‖ ^ 2 =
      ∑ i, ∑ j, inner ℝ (eV i) y ^ 2 * inner ℝ (eV j) y ^ 2 * cutInv y := by
    intro y hy
    have h1 : 1 ≤ ‖y‖ := hy.1
    rw [cutInv_of_le (by linarith)]
    have hy0 : ‖y‖ ^ 2 ≠ 0 := by positivity
    calc ‖y‖ ^ 2 = (‖y‖ ^ 2 * ‖y‖ ^ 2) * (‖y‖ ^ 2)⁻¹ := by field_simp
      _ = (∑ i, inner ℝ (eV i) y ^ 2) * (∑ j, inner ℝ (eV j) y ^ 2) * (‖y‖ ^ 2)⁻¹ := by
          rw [sum_inner_eV_sq]
      _ = _ := by
          rw [Finset.sum_mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
  have hinner : ∀ i : Fin d, ∫ y in annE d,
      ∑ j, inner ℝ (eV i) y ^ 2 * inner ℝ (eV j) y ^ 2 * cutInv y =
      ∑ j, ∫ y in annE d, inner ℝ (eV i) y ^ 2 * inner ℝ (eV j) y ^ 2 * cutInv y :=
    fun i => integral_finsetSum _ (fun j _ => integrableOn_annE (by fun_prop))
  rw [setIntegral_congr_fun measurableSet_annE hpt, integral_finsetSum]
  · simp_rw [hinner, integral_mixed_all hd]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, nsmul_eq_mul]
    ring
  · intro i _
    exact integrable_finsetSum _ (fun j _ => integrableOn_annE (by fun_prop))

lemma integral_quadratic_eq (hd : 1 ≤ d) {u : E d} (hu : ‖u‖ = 1) :
    ∫ y in annE d, inner ℝ u y ^ 2 = alpha4 d hd * (d + 2) / 3 := by
  have hsum : ∫ y in annE d, ‖y‖ ^ 2 = ∑ i : Fin d, ∫ y in annE d, inner ℝ (eV i) y ^ 2 := by
    rw [← integral_finsetSum _ (fun i _ => integrableOn_annE (by fun_prop))]
    simp_rw [sum_inner_eV_sq]
  simp_rw [fun i => integral_quadratic hd (u := eV i) (norm_eV i)] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    integral_normSq hd] at hsum
  rw [integral_quadratic hd hu]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  field_simp at hsum ⊢
  linarith

lemma volume_annE_pos (hd : 1 ≤ d) : 0 < volume.real (annE d) := by
  set v : E d := (3 / 2 : ℝ) • eV (⟨0, hd⟩ : Fin d)
  have hv : ‖v‖ = 3 / 2 := by simp [v, norm_smul]
  have hsub : Metric.ball v (1 / 2) ⊆ annE d := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have h1 := norm_sub_norm_le y v
    have h2 := norm_sub_norm_le v y
    rw [norm_sub_rev v y] at h2
    constructor <;> linarith
  have hpos : 0 < volume (annE d) :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume v (by norm_num)) (measure_mono hsub)
  exact ENNReal.toReal_pos hpos.ne' isCompact_annE.measure_lt_top.ne

lemma alpha4_pos (hd : 1 ≤ d) : 0 < alpha4 d hd := by
  have h1 : volume.real (annE d) ≤ ∫ y in annE d, ‖y‖ ^ 2 := by
    have := setIntegral_mono_on (μ := volume) (s := annE d) (f := fun _ => (1 : ℝ))
      (g := fun y : E d => ‖y‖ ^ 2) (integrableOn_annE continuous_const)
      (integrableOn_annE (by fun_prop)) measurableSet_annE
      (fun y hy => by have : 1 ≤ ‖y‖ := hy.1; nlinarith)
    simpa [setIntegral_const] using this
  rw [integral_normSq hd] at h1
  have h2 := volume_annE_pos hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  by_contra hneg
  push Not at hneg
  have : alpha4 d hd * d * (d + 2) / 3 ≤ 0 := by
    have : 0 ≤ (d : ℝ) * (d + 2) / 3 := by positivity
    nlinarith
  linarith

/-- **Continuum quartic moment** (`lem:ann#high-frequency`, spherical-mean step). -/
theorem integral_gHigh (hd : 1 ≤ d) (p : ℝ) {u : E d} (hu : ‖u‖ = 1) :
    ∫ y in annE d, gHigh p u y = alpha4 d hd * ((d : ℝ) - 1) * ((d : ℝ) - p) / 3 := by
  unfold gHigh
  rw [integral_add, integral_sub, integral_const_mul, integral_const_mul,
    integral_quartic hd hu, integral_quadratic_eq hd hu, integral_normSq hd]
  · ring
  all_goals first
    | exact integrableOn_annE (by fun_prop)
    | exact (integrableOn_annE (by fun_prop)).sub (integrableOn_annE (by fun_prop))

end RieszPoincare.Providers.AnnLattice
