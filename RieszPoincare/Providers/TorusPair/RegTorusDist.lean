module

public import RieszPoincare.Providers.TorusPair.CovarianceNorm
public import RieszPoincare.Providers.TorusKernel.KernelRegularity
public import RieszPoincare.Providers.TorusKernel.Insertion
public import RieszPoincare.Providers.TorusIBP.FirstOrder
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

@[expose] public section

/-!
# Torus distance and Gibbs integrability of `ρ^{-t}` (inputs to `eq:regularity-moment`)

* `shortLift d x ∈ [-1/2, 1/2)^d` is the centred representative of `x ∈ 𝕋^d`;
* `torusDist x y` is the Euclidean torus distance, defined as the infimum of `‖z‖` over all
  lifts `z ∈ ℝ^d` of `x - y`; `torusDist_eq` identifies it with `‖shortLift (x - y)‖`;
* `integrable_torusDist_rpow`: for `t < d`, `i ≠ j`, fixed `N` and `β ≥ 0` and a bounded
  reference `q`, the pair function `ρ_{ij}^{-t}` is integrable for the canonical (Gibbs) law of
  the periodic Riesz kernel (manuscript L533–L535: "integrable at fixed `N, β` against the
  bounded Gibbs density since `t < d`").  Proved here, not assumed.
-/

open MeasureTheory Real Set Filter
open scoped ENNReal

namespace RieszPoincare.Providers.TorusPair

open RieszPoincareDraft RieszPoincare.Providers.TorusIBP RieszPoincare.Providers.TorusKernel

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- The centred representative `x̃ ∈ [-1/2, 1/2)^d` of `x ∈ 𝕋^d`. -/
noncomputable def shortLift (d : ℕ) (x : UnitAddTorus (Fin d)) : E d :=
  WithLp.toLp 2 (fun j => (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) (x j) : ℝ))

lemma torusProj_shortLift (x : UnitAddTorus (Fin d)) : torusProj d (shortLift d x) = x := by
  funext j
  simp only [torusProj, shortLift]
  exact AddCircle.coe_equivIco

lemma abs_shortLift_le (x : UnitAddTorus (Fin d)) (j : Fin d) : |shortLift d x j| ≤ 1 / 2 := by
  have h := (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) (x j)).2
  simp only [Set.mem_Ico] at h
  simp only [shortLift, PiLp.toLp_apply]
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

lemma measurable_shortLift : Measurable (shortLift d) := by
  have h : Measurable (fun x : UnitAddTorus (Fin d) => fun j =>
      (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) (x j) : ℝ)) :=
    measurable_pi_lambda _ fun j =>
      (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) (-(1 / 2))).measurable).comp
        (measurable_pi_apply j)
  exact (PiLp.continuous_toLp 2 _).measurable.comp h

lemma torusProj_sub (y z : E d) : torusProj d (y - z) = torusProj d y - torusProj d z := by
  funext j
  simp [torusProj, AddCircle.coe_sub]

lemma torusProj_add (y z : E d) : torusProj d (y + z) = torusProj d y + torusProj d z := by
  funext j
  simp [torusProj, AddCircle.coe_add]

lemma torusProj_neg (y : E d) : torusProj d (-y) = -torusProj d y := by
  funext j
  simp [torusProj]

/-- Two lifts of the same torus point differ by an integer vector. -/
lemma exists_int_of_torusProj_eq {z w : E d} (h : torusProj d z = torusProj d w) :
    ∃ n : Fin d → ℤ, ∀ j, z j - w j = n j := by
  have hj : ∀ j, ((z j - w j : ℝ) : UnitAddCircle) = 0 := fun j => by
    rw [AddCircle.coe_sub]
    have := congrFun h j
    simp only [torusProj] at this
    rw [this, sub_self]
  choose n hn using fun j => (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 (hj j)
  exact ⟨n, fun j => by rw [← hn j]; simp⟩

lemma abs_le_abs_add_int {c : ℝ} (hc : |c| ≤ 1 / 2) (n : ℤ) : |c| ≤ |c + n| := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have h2 := abs_sub (c + n) c
    simp only [add_sub_cancel_left] at h2
    linarith

/-- A lift with all coordinates in `[-1/2, 1/2]` is a shortest lift. -/
lemma norm_le_of_half {c z : E d} (hc : ∀ j, |c j| ≤ 1 / 2) (hz : torusProj d z = torusProj d c) :
    ‖c‖ ≤ ‖z‖ := by
  obtain ⟨n, hn⟩ := exists_int_of_torusProj_eq hz
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := abs_le_abs_add_int (hc j) (n j)
  have : z j = c j + n j := by linarith [hn j]
  rw [this]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

lemma norm_shortLift_le {x : UnitAddTorus (Fin d)} {z : E d} (hz : torusProj d z = x) :
    ‖shortLift d x‖ ≤ ‖z‖ :=
  norm_le_of_half (abs_shortLift_le x) (by rw [hz, torusProj_shortLift])

/-- The (Euclidean) torus distance: the least norm of a lift of `x - y`. -/
noncomputable def torusDist (x y : UnitAddTorus (Fin d)) : ℝ :=
  ⨅ z : {z : E d // torusProj d z = x - y}, ‖(z : E d)‖

lemma torusDist_eq (x y : UnitAddTorus (Fin d)) : torusDist x y = ‖shortLift d (x - y)‖ := by
  unfold torusDist
  haveI : Nonempty {z : E d // torusProj d z = x - y} := ⟨⟨_, torusProj_shortLift _⟩⟩
  apply le_antisymm
  · exact ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩
      (⟨_, torusProj_shortLift _⟩ : {z : E d // torusProj d z = x - y})
  · exact le_ciInf fun z => norm_shortLift_le z.2

lemma torusDist_nonneg (x y : UnitAddTorus (Fin d)) : 0 ≤ torusDist x y := by
  rw [torusDist_eq]; exact norm_nonneg _

lemma torusDist_comm (x y : UnitAddTorus (Fin d)) : torusDist x y = torusDist y x := by
  have key : ∀ x y : UnitAddTorus (Fin d), torusDist x y ≤ torusDist y x := fun x y => by
    rw [torusDist_eq, torusDist_eq]
    refine (norm_shortLift_le (z := -shortLift d (y - x)) ?_).trans (by rw [norm_neg])
    rw [torusProj_neg, torusProj_shortLift, neg_sub]
  exact le_antisymm (key x y) (key y x)

lemma norm_sq_le_of_half {c : E d} (hc : ∀ j, |c j| ≤ 1 / 2) : ‖c‖ ^ 2 ≤ d / 4 := by
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ j, ‖c j‖ ^ 2 ≤ ∑ _j : Fin d, (1 / 4 : ℝ) := Finset.sum_le_sum fun j _ => by
        rw [Real.norm_eq_abs, sq_abs]
        have := hc j
        nlinarith [abs_nonneg (c j), sq_abs (c j)]
    _ = d / 4 := by simp; ring

lemma torusDist_le_sqrt (x y : UnitAddTorus (Fin d)) : torusDist x y ≤ √(d : ℝ) := by
  rw [torusDist_eq, Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg _)]
  have h := norm_sq_le_of_half (abs_shortLift_le (x - y))
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith

lemma shortLift_ne_zero {x : UnitAddTorus (Fin d)} (hx : x ≠ 0) : shortLift d x ≠ 0 := by
  intro h
  apply hx
  rw [← torusProj_shortLift x, h]
  funext j
  simp [torusProj]

lemma torusDist_pos {x y : UnitAddTorus (Fin d)} (hxy : x ≠ y) : 0 < torusDist x y := by
  rw [torusDist_eq]
  exact norm_pos_iff.mpr (shortLift_ne_zero (sub_ne_zero.mpr hxy))

/-- The representative difference is the shortest lift plus an integer vector. -/
lemma torusRep_sub_eq (x y : UnitAddTorus (Fin d)) :
    ∃ n : Fin d → ℤ, torusRep d x - torusRep d y =
      shortLift d (x - y) + WithLp.toLp 2 (fun j => (n j : ℝ)) := by
  have h : torusProj d (torusRep d x - torusRep d y) = torusProj d (shortLift d (x - y)) := by
    rw [torusProj_sub, torusProj_torusRep, torusProj_torusRep, torusProj_shortLift]
  obtain ⟨n, hn⟩ := exists_int_of_torusProj_eq h
  refine ⟨n, ?_⟩
  ext j
  simp only [PiLp.add_apply, PiLp.toLp_apply]
  linarith [hn j]

/-! ### Integrability on the torus -/

/-- The coordinatewise covering map `ℝ^d → 𝕋^d`. -/
def coverMap (d : ℕ) (y : Fin d → ℝ) : UnitAddTorus (Fin d) := fun j => (y j : UnitAddCircle)

lemma measurePreserving_coverMap : MeasurePreserving (coverMap d)
    (Measure.pi fun _ : Fin d => (volume : Measure ℝ).restrict (Ioc (-(1 / 2)) (-(1 / 2) + 1)))
    (volume : Measure (UnitAddTorus (Fin d))) :=
  measurePreserving_pi _ (fun _ => volume) fun _ => UnitAddCircle.measurePreserving_mk (-(1 / 2))

lemma norm_shortLift_coverMap {y : Fin d → ℝ} (hy : ∀ j, y j ∈ Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1)) :
    ‖shortLift d (coverMap d y)‖ = ‖(WithLp.toLp 2 y : E d)‖ := by
  have hproj : torusProj d (WithLp.toLp 2 y) = coverMap d y := rfl
  refine le_antisymm (norm_shortLift_le hproj) (norm_le_of_half (fun j => ?_) ?_)
  · have := hy j
    simp only [Set.mem_Ioc] at this
    simp only [PiLp.toLp_apply]
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  · rw [torusProj_shortLift, hproj]

/-- `∫_{𝕋^d} |x̃|^{-t} dx < ∞` for `t < d`. -/
theorem lintegral_shortLift_rpow_lt_top (hd : 1 ≤ d) {t : ℝ} (ht : t < d) :
    ∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal (‖shortLift d x‖ ^ (-t)) < ∞ := by
  set I : Set ℝ := Ioc (-(1 / 2)) (-(1 / 2) + 1)
  have hF : Measurable fun z : E d => ENNReal.ofReal (‖z‖ ^ (-t)) :=
    (continuous_norm.measurable.pow_const _).ennreal_ofReal
  have hF' : Measurable fun x : UnitAddTorus (Fin d) => ENNReal.ofReal (‖shortLift d x‖ ^ (-t)) :=
    hF.comp measurable_shortLift
  rw [← measurePreserving_coverMap.lintegral_comp hF']
  rw [← Measure.restrict_pi_pi]
  have hbox : MeasurableSet (Set.univ.pi fun _ : Fin d => I) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hae : ∀ᵐ y ∂((Measure.pi fun _ : Fin d => (volume : Measure ℝ)).restrict
      (Set.univ.pi fun _ => I)),
      ENNReal.ofReal (‖shortLift d (coverMap d y)‖ ^ (-t)) =
        ENNReal.ofReal (‖(WithLp.toLp 2 y : E d)‖ ^ (-t)) := by
    filter_upwards [ae_restrict_mem hbox] with y hy
    rw [norm_shortLift_coverMap fun j => hy j (mem_univ j)]
  rw [lintegral_congr_ae hae]
  set r : ℝ := d + 1
  have hsub : (Set.univ.pi fun _ : Fin d => I) ⊆
      (WithLp.toLp 2 : (Fin d → ℝ) → E d) ⁻¹' Metric.ball 0 r := by
    intro y hy
    simp only [Set.mem_preimage, mem_ball_zero_iff]
    have hc : ∀ j, |(WithLp.toLp 2 y : E d) j| ≤ 1 / 2 := fun j => by
      have := hy j (mem_univ j)
      simp only [I, Set.mem_Ioc] at this
      simp only [PiLp.toLp_apply]
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    have h2 := norm_sq_le_of_half hc
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith [norm_nonneg (WithLp.toLp 2 y : E d)]
  refine lt_of_le_of_lt (lintegral_mono_set hsub) ?_
  have e : ∫⁻ y in (WithLp.toLp 2 : (Fin d → ℝ) → E d) ⁻¹' Metric.ball 0 r,
      ENNReal.ofReal (‖(WithLp.toLp 2 y : E d)‖ ^ (-t)) ∂(Measure.pi fun _ => volume) =
      ∫⁻ z in Metric.ball (0 : E d) r, ENNReal.ofReal (‖z‖ ^ (-t)) :=
    (PiLp.volume_preserving_toLp (Fin d)).setLIntegral_comp_preimage measurableSet_ball hF
  rw [e]
  have hint : IntegrableOn (fun z : E d => ‖z‖ ^ (-t)) (Metric.ball 0 r) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := t) (by simpa using hd)
      (by simpa using ht) (ae_of_all _ fun z => ?_)
      (continuous_norm.measurable.pow_const _).aestronglyMeasurable
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact hint.lintegral_lt_top

/-- Two-label marginal of Haar measure: `∫ F(x_i - x_j) dX = ∫ F` (`i ≠ j`). -/
lemma lintegral_sub_pair {n : ℕ} (F : UnitAddTorus (Fin d) → ℝ≥0∞) (hF : Measurable F)
    (i : Fin (n + 1)) (j' : Fin n) :
    ∫⁻ X, F (X i - X (i.succAbove j'))
        ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure (UnitAddTorus (Fin d)))) =
      ∫⁻ x, F x := by
  have hfm : Measurable fun X : Fin (n + 1) → UnitAddTorus (Fin d) => F (X i - X (i.succAbove j')) :=
    hF.comp ((measurable_pi_apply i).sub (measurable_pi_apply _))
  rw [(lintegral_insertNth (volume : Measure (UnitAddTorus (Fin d))) i hfm).2]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  simp_rw [lintegral_sub_right_eq_self F]
  haveI := torus_volume_isProbability d
  rw [lintegral_const, measure_univ, mul_one]

/-- Pair integrability for the flat (Haar) measure on configurations. -/
theorem lintegral_pair_rpow_lt_top (hd : 1 ≤ d) {N : ℕ} {t : ℝ} (ht : t < d) {i j : Fin N}
    (hij : i ≠ j) :
    ∫⁻ X : Configuration d N, ENNReal.ofReal (torusDist (X i) (X j) ^ (-t)) < ∞ := by
  set F : UnitAddTorus (Fin d) → ℝ≥0∞ := fun x => ENNReal.ofReal (‖shortLift d x‖ ^ (-t))
  have hFm : Measurable F :=
    ((continuous_norm.measurable.pow_const _).comp measurable_shortLift).ennreal_ofReal
  have key : ∀ (n : ℕ) (i : Fin (n + 1)) (j' : Fin n),
      ∫⁻ X : Configuration d (n + 1), F (X i - X (i.succAbove j')) < ∞ := fun n i j' => by
    have := lintegral_sub_pair F hFm i j'
    exact this ▸ lintegral_shortLift_rpow_lt_top hd ht
  have hrw : ∀ X : Configuration d N,
      ENNReal.ofReal (torusDist (X i) (X j) ^ (-t)) = F (X i - X j) := fun X => by
    simp only [F, torusDist_eq]
  simp only [hrw]
  rcases N with _ | n
  · exact absurd i.2 (Nat.not_lt_zero _)
  · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
    exact key n i j'

/-- **Gibbs integrability of `ρ^{-t}` at fixed `N, β`** (manuscript L533–L535): for `t < d`,
`β ≥ 0`, a measurable reference `0 ≤ q ≤ Q` and `i ≠ j`, the function `ρ_{ij}^{-t}` is
integrable for the canonical law of the periodic Riesz kernel. -/
theorem integrable_torusDist_rpow (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s)
    (hsd : s < (d : ℝ)) (ha : 0 < a) {N : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {q : UnitAddTorus (Fin d) → ℝ} (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x) {Q : ℝ}
    (hqQ : ∀ x, q x ≤ Q) {t : ℝ} (ht : t < d) {i j : Fin N} (hij : i ≠ j) :
    Integrable (fun X : Configuration d N => torusDist (X i) (X j) ^ (-t))
      (CanonicalLaw (N := N) (RieszKernel d s a 0) q β) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hgm, -, -, c, hc, hgc⟩ := rieszKernel_facts d hd s a hs hsd ha
  set g := RieszKernel d s a 0
  set W : Configuration d N → ℝ := GibbsWeight g q β
  have hWm : Measurable W := gibbsWeight_measurable g q hgm hqm β
  have hW0 : ∀ X, 0 ≤ W X := fun X =>
    mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun i _ => hq0 _)
  set M : ℝ := Real.exp (β * c * N) * Q ^ N
  have hQ0 : 0 ≤ Q := (hq0 0).trans (hqQ 0)
  have hWM : ∀ X, W X ≤ M := fun X => by
    have hA := pairEnergy_lower g c hc (fun x => by linarith [hgc x]) X
    have hex : Real.exp (-β * PairEnergy g X) ≤ Real.exp (β * c * N) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hA hβ]
    have hP : ProductDensity q X ≤ Q ^ N := by
      unfold ProductDensity
      calc ∏ i, q (X i) ≤ ∏ _i : Fin N, Q :=
            Finset.prod_le_prod (fun i _ => hq0 _) fun i _ => hqQ _
        _ = Q ^ N := by simp
    exact mul_le_mul hex hP (Finset.prod_nonneg fun i _ => hq0 _) (Real.exp_nonneg _)
  set Z := ∫ Y, W Y ∂(volume : Measure (Configuration d N))
  have hZ0 : 0 ≤ Z⁻¹ := inv_nonneg.mpr (integral_nonneg hW0)
  set F : Configuration d N → ℝ := fun X => torusDist (X i) (X j) ^ (-t)
  have hFm : Measurable F := by
    simp only [F, torusDist_eq]
    exact (continuous_norm.measurable.pow_const _).comp
      (measurable_shortLift.comp ((measurable_pi_apply i).sub (measurable_pi_apply j)))
  have hF0 : ∀ X, 0 ≤ F X := fun X => Real.rpow_nonneg (torusDist_nonneg _ _) _
  have hFi : Integrable F (volume : Measure (Configuration d N)) := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hF0)]
    exact lintegral_pair_rpow_lt_top hd1 ht hij
  have hdens : CanonicalLaw (N := N) g q β = (volume : Measure (Configuration d N)).withDensity
      (fun X => ENNReal.ofReal (W X / Z)) := rfl
  rw [hdens, integrable_withDensity_ofReal (hWm.div_const Z) (fun X => div_nonneg (hW0 X)
    (integral_nonneg hW0))]
  refine Integrable.mono' (hFi.const_mul (M * Z⁻¹)) ((hWm.div_const Z).mul hFm).aestronglyMeasurable
    (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (hW0 X) (integral_nonneg hW0)) (hF0 X)),
    div_eq_mul_inv]
  have := mul_le_mul_of_nonneg_right (hWM X) hZ0
  exact mul_le_mul_of_nonneg_right (by linarith) (hF0 X)

end RieszPoincare.Providers.TorusPair
