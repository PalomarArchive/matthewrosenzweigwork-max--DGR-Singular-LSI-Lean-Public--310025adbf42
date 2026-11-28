import RieszPoincare.Providers.EuclidCondVar.WeightedGrid
import RieszPoincare.Providers.EuclidBulkCore.JComparison

/-!
# `eq:eu-grid-increments` from `#admissible-local-bounds` and `eq:eu-weighted-grid` (E-19)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §4.3, L2467–L2490.

`gridIncrements_of_adm : AdmissibleLocalBoundsStmt → GridIncrementsStmt`.  The source's steps:
`Var_ν g ≤ ∫ |g - m|² dν` with `m = ∑ p_C a_C`; the within-cell part is
`∫_C |g - a_C|² dν = (2 v_C)^{-1} ∫_C ∫_C |g(x) - g(z)|²`; the between-cell part
`∑ v_C |a_C - m|² ≤ C₀ Var_p(a)` is bounded by `eq:eu-weighted-grid`, and
`|a_C - a_{C'}|² ≤ (v_C v_{C'})^{-1} ∫_C ∫_{C'} |g(x) - g(z)|²` (Jensen).  Only the cell-mass bounds
`c p_C ≤ v_C ≤ C₀ p_C` of `#admissible-local-bounds` are used; the neighbour-mass comparison of the
source is replaced by the symmetry of the double integral (a minor route deviation).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.EuclidCondVar

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.EuclidBulkCore

/-! ### Double integrals of increments -/

section Double

variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν] {g : α → ℝ}
  (hg : Measurable g) {cg : ℝ} (hgc : ∀ x, |g x| ≤ cg)

/-- `∫_S ∫_{S'} |g(x) - g(z)|² dν(z) dν(x)`. -/
noncomputable def dbl (g : α → ℝ) (S S' : Set α) : ℝ :=
  ∫ x in S, ∫ z in S', (g x - g z) ^ 2 ∂ν ∂ν

include hg hgc in
lemma integrable_of_bdd (μ : Measure α) [IsFiniteMeasure μ] : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable cg
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hgc x)

include hg hgc in
lemma integrable_sq_of_bdd (μ : Measure α) [IsFiniteMeasure μ] :
    Integrable (fun x => g x ^ 2) μ :=
  Integrable.of_bound (hg.pow_const 2).aestronglyMeasurable (cg ^ 2)
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgc x) 2)

include hg hgc in
/-- `dbl S S' = ν(S') Q_S - 2 G_S G_{S'} + ν(S) Q_{S'}`. -/
lemma dbl_eq (S S' : Set α) :
    dbl ν g S S' = ν.real S' * ∫ x in S, g x ^ 2 ∂ν -
      2 * (∫ x in S, g x ∂ν) * (∫ x in S', g x ∂ν) + ν.real S * ∫ x in S', g x ^ 2 ∂ν := by
  have hi := integrable_of_bdd hg hgc
  have hi2 := integrable_sq_of_bdd hg hgc
  have hinner : ∀ x, ∫ z in S', (g x - g z) ^ 2 ∂ν =
      g x ^ 2 * ν.real S' - 2 * g x * ∫ z in S', g z ∂ν + ∫ z in S', g z ^ 2 ∂ν := by
    intro x
    have e : (fun z => (g x - g z) ^ 2) = fun z => (g x ^ 2 - 2 * g x * g z) + g z ^ 2 := by
      funext z; ring
    have i1 : Integrable (fun z => g x ^ 2 - 2 * g x * g z) (ν.restrict S') :=
      (integrable_const _).sub ((hi _).const_mul _)
    have i2 : Integrable (fun z => 2 * g x * g z) (ν.restrict S') := (hi _).const_mul _
    have i3 : Integrable (fun _ : α => g x ^ 2) (ν.restrict S') := integrable_const _
    rw [e, integral_add i1 (hi2 _), integral_sub i3 i2, integral_const_mul,
      setIntegral_const, smul_eq_mul, mul_comm (ν.real S')]
  unfold dbl
  simp_rw [hinner]
  have j1 : Integrable (fun x => g x ^ 2 * ν.real S') (ν.restrict S) := (hi2 _).mul_const _
  have j2 : Integrable (fun x => 2 * g x * ∫ z in S', g z ∂ν) (ν.restrict S) :=
    ((hi _).const_mul _).mul_const _
  have j3 : Integrable (fun x => g x ^ 2 * ν.real S' - 2 * g x * ∫ z in S', g z ∂ν)
      (ν.restrict S) := j1.sub j2
  have j4 : Integrable (fun _ : α => ∫ z in S', g z ^ 2 ∂ν) (ν.restrict S) := integrable_const _
  rw [integral_add j3 j4, integral_sub j1 j2, integral_mul_const, integral_mul_const,
    integral_const_mul, setIntegral_const, smul_eq_mul]
  ring

omit [IsFiniteMeasure ν] in
lemma dbl_nonneg (S S' : Set α) : 0 ≤ dbl ν g S S' :=
  integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

include hg hgc in
lemma dbl_comm (S S' : Set α) : dbl ν g S S' = dbl ν g S' S := by
  rw [dbl_eq ν hg hgc, dbl_eq ν hg hgc]; ring

include hg hgc in
/-- Cauchy–Schwarz on a set: `G_S² ≤ ν(S) Q_S`. -/
lemma sq_setIntegral_le (S : Set α) :
    (∫ x in S, g x ∂ν) ^ 2 ≤ ν.real S * ∫ x in S, g x ^ 2 ∂ν := by
  have h := dbl_nonneg ν (g := g) S S
  rw [dbl_eq ν hg hgc] at h
  linarith

include hg hgc in
/-- Within a cell: `∫_S |g - a_S|² dν = dbl S S / (2 ν(S))`, `a_S = G_S / ν(S)`. -/
lemma setIntegral_sub_mean_sq (S : Set α) (hv : 0 < ν.real S) :
    ∫ x in S, (g x - (∫ y in S, g y ∂ν) / ν.real S) ^ 2 ∂ν = dbl ν g S S / (2 * ν.real S) := by
  have hi := integrable_of_bdd hg hgc
  have hi2 := integrable_sq_of_bdd hg hgc
  set a := (∫ y in S, g y ∂ν) / ν.real S
  have e : (fun x => (g x - a) ^ 2) = fun x => (g x ^ 2 - 2 * a * g x) + a ^ 2 := by
    funext x; ring
  have i1 : Integrable (fun x => g x ^ 2 - 2 * a * g x) (ν.restrict S) :=
    (hi2 _).sub ((hi _).const_mul _)
  have i2 : Integrable (fun x => 2 * a * g x) (ν.restrict S) := (hi _).const_mul _
  have i3 : Integrable (fun _ : α => a ^ 2) (ν.restrict S) := integrable_const _
  rw [e, integral_add i1 i3, integral_sub (hi2 _) i2, integral_const_mul, setIntegral_const,
    smul_eq_mul, dbl_eq ν hg hgc]
  simp only [a]
  field_simp
  ring

include hg hgc in
/-- Jensen between cells: `|a_S - a_{S'}|² ≤ dbl S S' / (ν(S) ν(S'))`. -/
lemma sq_mean_sub_le (S S' : Set α) (hv : 0 < ν.real S) (hv' : 0 < ν.real S') :
    ((∫ y in S, g y ∂ν) / ν.real S - (∫ y in S', g y ∂ν) / ν.real S') ^ 2 ≤
      dbl ν g S S' / (ν.real S * ν.real S') := by
  set G := ∫ y in S, g y ∂ν
  set G' := ∫ y in S', g y ∂ν
  set v := ν.real S
  set v' := ν.real S'
  have h1 : G ^ 2 / v ≤ ∫ x in S, g x ^ 2 ∂ν := by
    rw [div_le_iff₀ hv]; linarith [sq_setIntegral_le ν hg hgc S]
  have h2 : G' ^ 2 / v' ≤ ∫ x in S', g x ^ 2 ∂ν := by
    rw [div_le_iff₀ hv']; linarith [sq_setIntegral_le ν hg hgc S']
  have e : (G / v - G' / v') ^ 2 * (v * v') = v' * (G ^ 2 / v) - 2 * G * G' + v * (G' ^ 2 / v') := by
    field_simp; ring
  rw [le_div_iff₀ (mul_pos hv hv'), e, dbl_eq ν hg hgc]
  nlinarith [mul_le_mul_of_nonneg_left h1 hv'.le, mul_le_mul_of_nonneg_left h2 hv.le]

end Double

/-! ### The model -/

variable {d N : ℕ}

lemma measurable_q_of_family {𝒬 : Set (OneParticle d → ℝ)} {qh Cg CP m : ℝ}
    (hF : BulkReferenceFamily d 𝒬 qh Cg CP m) {q : OneParticle d → ℝ} (hq : q ∈ 𝒬) :
    Measurable q :=
  measurable_of_log (hF.1 q hq).1 (hF.1 q hq).2.2

/-- The ball of radius `l/2` around the center of a box cell lies in the cell and in `Ω`. -/
lemma ball_subset_inter_cell {R L : ℕ} {κ : Fin d → ℤ} (hκ : κ ∈ cellBox d R L) :
    Metric.ball (cellCenter L κ) (side L / 2) ⊆ openCube d (R : ℝ) ∩ dyadicCell d L κ := by
  set l := side L
  have h2 : (2 : ℝ) ^ L * l = 1 := by unfold l side; exact mul_inv_cancel₀ (by positivity)
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  unfold cellBox at hκ
  rw [Fintype.mem_piFinset] at hκ
  have hk : ∀ k, (κ k : ℝ) * l < y k ∧ y k < ((κ k : ℝ) + 1) * l := by
    intro k
    have := PiLp.norm_apply_le (y - cellCenter L κ) k
    rw [Real.norm_eq_abs] at this
    simp only [PiLp.sub_apply, cellCenter] at this
    have h3 := abs_lt.1 (this.trans_lt hy)
    constructor <;> nlinarith [h3.1, h3.2]
  refine ⟨fun k => ?_, ?_⟩
  · have hb := hκ k
    rw [Finset.mem_Ico] at hb
    have hlo : -((R : ℝ) * 2 ^ L) ≤ κ k := by exact_mod_cast hb.1
    have hhi : (κ k : ℝ) + 1 ≤ (R : ℝ) * 2 ^ L := by exact_mod_cast hb.2
    obtain ⟨k1, k2⟩ := hk k
    rw [abs_lt]
    have e1 : (R : ℝ) = (R : ℝ) * 2 ^ L * l := by rw [mul_assoc, h2, mul_one]
    constructor
    · nlinarith
    · nlinarith
  · show dyadicIndex L y = κ
    funext k
    obtain ⟨k1, k2⟩ := hk k
    simp only [dyadicIndex]
    rw [Int.floor_eq_iff]
    have e1 : (κ k : ℝ) = (κ k : ℝ) * l * 2 ^ L := by rw [mul_assoc, mul_comm l, h2, mul_one]
    have e2 : (κ k : ℝ) + 1 = ((κ k : ℝ) + 1) * l * 2 ^ L := by
      rw [mul_assoc, mul_comm l, h2, mul_one]
    constructor
    · have : (κ k : ℝ) * l * 2 ^ L ≤ y k * 2 ^ L := by nlinarith
      linarith
    · have : y k * 2 ^ L < ((κ k : ℝ) + 1) * l * 2 ^ L := by nlinarith
      linarith

/-- Cells of the box have positive `σ`-mass. -/
lemma bulkSigma_cell_pos {𝒬 : Set (OneParticle d → ℝ)} {qh Cg CP m : ℝ} (hm : 0 < m)
    (hF : BulkReferenceFamily d 𝒬 qh Cg CP m) {q : OneParticle d → ℝ} (hq : q ∈ 𝒬)
    (N L : ℕ) {κ : Fin d → ℤ} (hκ : κ ∈ cellBox d (bulkRadius N) L) :
    0 < (bulkSigma d N q).real (dyadicCell d L κ) := by
  obtain ⟨hq0, hq1, -⟩ := hF.1 q hq
  have := RieszPoincare.Providers.TagEuclid.referenceLaw_isProbability q (fun x => (hq0 x).le) hq1
  set R := bulkRadius N
  set Ω := openCube d (R : ℝ)
  set l := side L
  have hl : 0 < l := by unfold l side; positivity
  have h2 : (2 : ℝ) ^ L * l = 1 := by unfold l side; exact mul_inv_cancel₀ (by positivity)
  have hball := ball_subset_inter_cell (d := d) (R := R) hκ
  have hΩ := refLaw_openCube_ne_zero hm hF hq N
  have hpos : 0 < refLaw q (Ω ∩ dyadicCell d L κ) := by
    refine lt_of_lt_of_le ?_ (measure_mono hball)
    rw [refLaw, RieszPoincare.Providers.TagEuclid.referenceLaw_eq q hq1,
      withDensity_apply _ measurableSet_ball,
      lintegral_pos_iff_support (f := fun x => ENNReal.ofReal (q x))
        (ENNReal.measurable_ofReal.comp (measurable_q_of_family hF hq))]
    have : Function.support (fun x => ENNReal.ofReal (q x)) = Set.univ :=
      Set.eq_univ_of_forall fun x => by simp [hq0 x]
    rw [this, Measure.restrict_apply_univ]
    exact Metric.measure_ball_pos _ _ (by positivity)
  rw [measureReal_def, bulkSigma, cond_apply (measurableSet_openCube _)]
  refine ENNReal.toReal_pos (mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) hpos.ne')
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hΩ) (measure_ne_top _ _))

lemma tagPot_nonneg' {s b β : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (i : Fin N)
    (X : Fin N → OneParticle d) (z : OneParticle d) : 0 ≤ tagPot s b β i X z :=
  mul_nonneg (div_nonneg hβ (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg hb (Real.rpow_nonneg (norm_nonneg _) _))

/-- `ν_Y` is a probability measure. -/
lemma isProbability_tagLaw {s b β : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) {q : OneParticle d → ℝ}
    [IsProbabilityMeasure (bulkSigma d N q)] (i : Fin N) (X : Fin N → OneParticle d) :
    IsProbabilityMeasure (tagLaw d N s b β q i X) := by
  have hw : Measurable fun z => Real.exp (-tagPot s b β i X z) :=
    ((measurable_tagPot s b β i).comp (f := fun z => (X, z)) (by fun_prop)).neg.exp
  have h := weight_mul_variance (bulkSigma d N q) hw (g := fun _ => (0 : ℝ)) measurable_const
    (fun z => Real.exp_pos _)
    (fun z => Real.exp_le_one_iff.2 (by linarith [tagPot_nonneg' (s := s) hb hβ i X z]))
    (c := 0) (fun _ => by simp)
  have hZ0 := integral_weight_pos (bulkSigma d N q) hw (fun z => Real.exp_pos _)
    (fun z => Real.exp_le_one_iff.2 (by linarith [tagPot_nonneg' (s := s) hb hβ i X z]))
  have hwi : Integrable (fun z => Real.exp (-tagPot s b β i X z)) (bulkSigma d N q) :=
    integrable_of_abs_le _ hw (C := 1) fun z => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by linarith [tagPot_nonneg' (s := s) hb hβ i X z])
  constructor
  unfold tagLaw tagZ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hwi.div_const _)
      (ae_of_all _ fun x => div_nonneg (Real.exp_pos _).le hZ0.le),
    integral_div, div_self hZ0.ne', ENNReal.ofReal_one]

lemma tagLaw_ae_mem {s b β : ℝ} (q : OneParticle d → ℝ) (i : Fin N) (X : Fin N → OneParticle d) :
    ∀ᵐ x ∂tagLaw d N s b β q i X, x ∈ openCube d (bulkRadius N) :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_bulkSigma_mem N q)

/-- Partition of an integral over the box cells, for a measure carried by `(-R,R)^d`. -/
lemma integral_eq_sum_cells (R L : ℕ) (μ : Measure (OneParticle d)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ openCube d R) {f : OneParticle d → ℝ} (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∑ κ ∈ cellBox d R L, ∫ x in dyadicCell d L κ, f x ∂μ := by
  simp_rw [← integral_indicator (measurableSet_dyadicCell d L _)]
  rw [← integral_finsetSum _ fun κ _ => hf.indicator (measurableSet_dyadicCell d L κ)]
  refine integral_congr_ae (hμ.mono fun x hx => ?_)
  show f x = ∑ κ ∈ cellBox d R L, (dyadicCell d L κ).indicator f x
  rw [Finset.sum_eq_single (dyadicIndex L x)]
  · exact (Set.indicator_of_mem (show x ∈ dyadicCell d L (dyadicIndex L x) from rfl) _).symm
  · intro κ _ hκ
    exact Set.indicator_of_notMem (fun h => hκ h.symm) _
  · intro h; exact absurd (dyadicIndex_mem_cellBox L hx) h

/-! ### The grid increment inequality -/

/-- **`eq:eu-grid-increments`** (L2467–L2490) from the cell-mass bounds of
`#admissible-local-bounds` and `eq:eu-weighted-grid`. -/
theorem gridIncrements_of_adm (hA : AdmissibleLocalBoundsStmt) : GridIncrementsStmt := by
  intro d s b B u 𝒬 qh Cg CP m hset K hK M hM D
  obtain ⟨-, hA2⟩ := hA d s b B u 𝒬 qh Cg CP m hset K hK M hM
  obtain ⟨c, C₀, hc, N₀, hcell⟩ := hA2 D
  obtain ⟨CW, hCW0, hW⟩ := weightedGrid_all d s b u 𝒬 qh Cg CP m hset
  set C₀' := max C₀ 0
  refine ⟨1 / c + 2 * C₀' * CW / c ^ 2, N₀, by positivity, ?_⟩
  intro N hN β hβ hβB q hq i X hX g hg ⟨cg, hgc⟩
  obtain ⟨-, -, -, hb, -, -, hm, hF⟩ := hset
  have hσ := isProbability_bulkSigma hm hF hq N
  have hν := isProbability_tagLaw (s := s) hb.le hβ (q := q) i X
  set J := gridLevel s N + D with hJ
  set R := bulkRadius N with hR
  set box := cellBox d R J with hbox
  set σ := bulkSigma d N q with hσdef
  set ν := tagLaw d N s b β q i X with hνdef
  set l := side J with hl
  set p : (Fin d → ℤ) → ℝ := fun κ => σ.real (dyadicCell d J κ) with hp
  set v : (Fin d → ℤ) → ℝ := fun κ => ν.real (dyadicCell d J κ) with hv
  set G : (Fin d → ℤ) → ℝ := fun κ => ∫ x in dyadicCell d J κ, g x ∂ν with hG
  set a : (Fin d → ℤ) → ℝ := fun κ => G κ / v κ with ha
  set Δ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ :=
    fun κ κ' => dbl ν g (dyadicCell d J κ) (dyadicCell d J κ') with hΔ
  set mp := ∑ κ ∈ box, p κ * a κ with hmp
  have hp0 : ∀ κ ∈ box, 0 < p κ := fun κ hκ => bulkSigma_cell_pos hm hF hq N J hκ
  have hbnd := fun κ hκ => hcell N hN β hβ hβB q hq i X hX κ hκ
  have hv0 : ∀ κ ∈ box, 0 < v κ := fun κ hκ =>
    lt_of_lt_of_le (mul_pos hc (hp0 κ hκ)) (hbnd κ hκ).1
  have hvC : ∀ κ ∈ box, v κ ≤ C₀' * p κ := fun κ hκ =>
    (hbnd κ hκ).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hp0 κ hκ).le)
  have hΔ0 : ∀ κ κ', 0 ≤ Δ κ κ' := fun κ κ' => dbl_nonneg ν _ _
  have hl1 : 1 ≤ l⁻¹ ^ 2 := by
    rw [hl, side, inv_inv]; exact one_le_pow₀ (one_le_pow₀ (by norm_num))
  -- (1) variance against the constant `mp`
  have h1 : Var[g; ν] ≤ ∫ x, (g x - mp) ^ 2 ∂ν := by
    rw [← variance_sub_const hg.aestronglyMeasurable mp]
    have := variance_le_expectation_sq (μ := ν) (X := fun x => g x - mp)
      (hg.sub measurable_const).aestronglyMeasurable
    simpa [Pi.pow_apply] using this
  -- (2) split over cells, (3) within/between
  have hint : Integrable (fun x => (g x - mp) ^ 2) ν :=
    integrable_sq_of_bdd (hg.sub measurable_const) (cg := cg + |mp|)
      (fun x => (abs_sub _ _).trans (by linarith [hgc x])) ν
  have h2 : ∫ x, (g x - mp) ^ 2 ∂ν ≤
      ∑ κ ∈ box, (2 * (Δ κ κ / (2 * v κ)) + 2 * (v κ * (a κ - mp) ^ 2)) := by
    rw [integral_eq_sum_cells R J ν (tagLaw_ae_mem q i X) hint]
    refine Finset.sum_le_sum fun κ hκ => ?_
    have hw := setIntegral_sub_mean_sq ν hg hgc (dyadicCell d J κ) (hv0 κ hκ)
    have hi1 : Integrable (fun x => (g x - a κ) ^ 2) (ν.restrict (dyadicCell d J κ)) :=
      integrable_sq_of_bdd (hg.sub measurable_const) (cg := cg + |a κ|)
        (fun x => (abs_sub _ _).trans (by linarith [hgc x])) _
    calc ∫ x in dyadicCell d J κ, (g x - mp) ^ 2 ∂ν
        ≤ ∫ x in dyadicCell d J κ, (2 * (g x - a κ) ^ 2 + 2 * (a κ - mp) ^ 2) ∂ν := by
          refine integral_mono (hint.restrict) ((hi1.const_mul 2).add (integrable_const _))
            fun x => ?_
          nlinarith [sq_nonneg (g x - 2 * a κ + mp)]
      _ = 2 * (Δ κ κ / (2 * v κ)) + 2 * (v κ * (a κ - mp) ^ 2) := by
          rw [integral_add (hi1.const_mul 2) (integrable_const _), integral_const_mul,
            setIntegral_const, smul_eq_mul, hw]
          ring
  -- within-cell part
  have hwithin : ∑ κ ∈ box, 2 * (Δ κ κ / (2 * v κ)) ≤ 1 / c * ∑ κ ∈ box, (p κ)⁻¹ * Δ κ κ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun κ hκ => ?_
    have hvp : c * p κ ≤ v κ := (hbnd κ hκ).1
    have hcp := mul_pos hc (hp0 κ hκ)
    rw [show 2 * (Δ κ κ / (2 * v κ)) = Δ κ κ / v κ by field_simp]
    calc Δ κ κ / v κ ≤ Δ κ κ / (c * p κ) := div_le_div_of_nonneg_left (hΔ0 κ κ) hcp hvp
      _ = 1 / c * ((p κ)⁻¹ * Δ κ κ) := by field_simp
  -- between-cell part
  have hbetween : ∑ κ ∈ box, 2 * (v κ * (a κ - mp) ^ 2) ≤
      2 * C₀' * CW / c ^ 2 * l⁻¹ ^ 2 *
        ∑ κ ∈ box, ∑ κ' ∈ box.filter (cellNbr κ), (p κ)⁻¹ * Δ κ κ' := by
    have hA : ∑ κ ∈ box, v κ * (a κ - mp) ^ 2 ≤ C₀' * ∑ κ ∈ box, p κ * (a κ - mp) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun κ hκ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hvC κ hκ) (sq_nonneg _)
    have hWG := hW N J q hq a
    have hJ1 : ∀ κ ∈ box, ∀ κ' ∈ box, p κ * (a κ - a κ') ^ 2 ≤ 1 / c ^ 2 * ((p κ')⁻¹ * Δ κ' κ) := by
      intro κ hκ κ' hκ'
      have hj := sq_mean_sub_le ν hg hgc (dyadicCell d J κ) (dyadicCell d J κ')
        (hv0 κ hκ) (hv0 κ' hκ')
      have hsym : Δ κ κ' = Δ κ' κ := dbl_comm ν hg hgc _ _
      have hpk := hp0 κ hκ
      have hpk' := hp0 κ' hκ'
      have hvv : c * p κ * (c * p κ') ≤ v κ * v κ' :=
        mul_le_mul (hbnd κ hκ).1 (hbnd κ' hκ').1 (mul_pos hc hpk').le (hv0 κ hκ).le
      calc p κ * (a κ - a κ') ^ 2 ≤ p κ * (Δ κ κ' / (v κ * v κ')) :=
            mul_le_mul_of_nonneg_left hj hpk.le
        _ ≤ p κ * (Δ κ κ' / (c * p κ * (c * p κ'))) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (hΔ0 _ _)
              (mul_pos (mul_pos hc hpk) (mul_pos hc hpk')) hvv) hpk.le
        _ = 1 / c ^ 2 * ((p κ')⁻¹ * Δ κ' κ) := by
            rw [hsym]; field_simp
    have hB : ∑ κ ∈ box, ∑ κ' ∈ box.filter (cellNbr κ), p κ * (a κ - a κ') ^ 2 ≤
        1 / c ^ 2 * ∑ κ ∈ box, ∑ κ' ∈ box.filter (cellNbr κ), (p κ)⁻¹ * Δ κ κ' := by
      have hre : ∑ κ ∈ box, ∑ κ' ∈ box.filter (cellNbr κ), (p κ')⁻¹ * Δ κ' κ =
          ∑ κ ∈ box, ∑ κ' ∈ box.filter (cellNbr κ), (p κ)⁻¹ * Δ κ κ' := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun κ' _ => ?_
        have : cellNbr κ' κ ↔ cellNbr κ κ' := by
          unfold cellNbr
          refine ⟨fun ⟨h1, h2⟩ => ⟨Ne.symm h1, fun k => by rw [abs_sub_comm]; exact h2 k⟩,
            fun ⟨h1, h2⟩ => ⟨Ne.symm h1, fun k => by rw [abs_sub_comm]; exact h2 k⟩⟩
        simp only [this]
      rw [← hre, Finset.mul_sum]
      refine Finset.sum_le_sum fun κ hκ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun κ' hκ' => hJ1 κ hκ κ' (Finset.mem_filter.1 hκ').1
    have hWG' : ∑ κ ∈ box, p κ * (a κ - mp) ^ 2 ≤
        CW * l⁻¹ ^ 2 * ∑ κ ∈ box, ∑ κ' ∈ box.filter (cellNbr κ), p κ * (a κ - a κ') ^ 2 := hWG
    have hS0 : 0 ≤ ∑ κ ∈ box, ∑ κ' ∈ box.filter (cellNbr κ), (p κ)⁻¹ * Δ κ κ' :=
      Finset.sum_nonneg fun κ _ => Finset.sum_nonneg fun κ' _ =>
        mul_nonneg (inv_nonneg.2 measureReal_nonneg) (hΔ0 _ _)
    rw [← Finset.mul_sum]
    calc 2 * ∑ κ ∈ box, v κ * (a κ - mp) ^ 2
        ≤ 2 * (C₀' * (CW * l⁻¹ ^ 2 *
            (1 / c ^ 2 * ∑ κ ∈ box, ∑ κ' ∈ box.filter (cellNbr κ), (p κ)⁻¹ * Δ κ κ'))) := by
          gcongr
          refine hA.trans (mul_le_mul_of_nonneg_left (hWG'.trans ?_) (le_max_right _ _))
          gcongr
      _ = _ := by ring
  -- assemble
  set Full := ∑ κ ∈ box, ∑ κ' ∈ box.filter (fun κ' => cellNbr κ κ' ∨ κ' = κ),
    (p κ)⁻¹ * Δ κ κ' with hFull
  have hdiag : ∑ κ ∈ box, (p κ)⁻¹ * Δ κ κ ≤ Full := by
    refine Finset.sum_le_sum fun κ hκ => ?_
    exact Finset.single_le_sum (f := fun κ' => (p κ)⁻¹ * Δ κ κ')
      (fun κ' _ => mul_nonneg (inv_nonneg.2 measureReal_nonneg) (hΔ0 _ _))
      (Finset.mem_filter.2 ⟨hκ, Or.inr rfl⟩)
  have hnbr : ∑ κ ∈ box, ∑ κ' ∈ box.filter (cellNbr κ), (p κ)⁻¹ * Δ κ κ' ≤ Full := by
    refine Finset.sum_le_sum fun κ _ => ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun κ' hκ' => ?_)
      fun κ' _ _ => mul_nonneg (inv_nonneg.2 measureReal_nonneg) (hΔ0 _ _)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hκ'
    exact Finset.mem_filter.2 ⟨h1, Or.inl h2⟩
  have hFull0 : 0 ≤ Full := Finset.sum_nonneg fun κ _ => Finset.sum_nonneg fun κ' _ =>
    mul_nonneg (inv_nonneg.2 measureReal_nonneg) (hΔ0 _ _)
  have hgoal : Var[g; ν] ≤ (1 / c + 2 * C₀' * CW / c ^ 2) * l⁻¹ ^ 2 * Full := by
    have hsplit := h1.trans h2
    rw [Finset.sum_add_distrib] at hsplit
    have e1 : 1 / c * ∑ κ ∈ box, (p κ)⁻¹ * Δ κ κ ≤ 1 / c * (l⁻¹ ^ 2 * Full) :=
      mul_le_mul_of_nonneg_left (hdiag.trans (le_mul_of_one_le_left hFull0 hl1)) (by positivity)
    have e2 : 2 * C₀' * CW / c ^ 2 * l⁻¹ ^ 2 *
        ∑ κ ∈ box, ∑ κ' ∈ box.filter (cellNbr κ), (p κ)⁻¹ * Δ κ κ' ≤
        2 * C₀' * CW / c ^ 2 * l⁻¹ ^ 2 * Full :=
      mul_le_mul_of_nonneg_left hnbr (by positivity)
    nlinarith [hwithin, hbetween]
  exact hgoal

end RieszPoincare.Providers.EuclidCondVar
