module

public import Mathlib.Analysis.BoxIntegral.UnitPartition
public import RieszPoincare.Providers.Ann.Low

@[expose] public section

/-!
# Riemann sums over the lattice annulus

The annulus `{k ∈ ℤ^d : R ≤ |k| ≤ 2R}` rescaled by `1/R` is the set of points of the unit annulus
`annP d = {1 ≤ |x| ≤ 2}` on the lattice `R⁻¹ ℤ^d`.  Mathlib's `tendsto_tsum_div_pow_atTop_integral`
gives the convergence of the corresponding Riemann sums for a fixed continuous function; we upgrade
it to uniform convergence over a compact family of parameters (`riemann_uniform`).
-/

open Real Finset MeasureTheory Filter Topology Bornology
open scoped Pointwise

namespace RieszPoincare.Providers.AnnLattice

open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.Ann

variable {d : ℕ}

/-- The closed annulus `{1 ≤ |y| ≤ 2}` in `EuclideanSpace ℝ (Fin d)`. -/
def annE (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {y | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ 2}

/-- The same annulus in the coordinates `Fin d → ℝ`. -/
def annP (d : ℕ) : Set (Fin d → ℝ) := WithLp.toLp 2 ⁻¹' annE d

lemma isClosed_annE : IsClosed (annE d) :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

lemma isCompact_annE : IsCompact (annE d) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_annE
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 2) |>.subset ?_)
  intro y hy
  simpa [Metric.mem_closedBall, dist_zero_right] using hy.2

lemma annP_eq_image : annP d = WithLp.ofLp '' annE d := by
  ext x
  constructor
  · intro hx; exact ⟨WithLp.toLp 2 x, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact hy

lemma isCompact_annP : IsCompact (annP d) := by
  rw [annP_eq_image]
  exact isCompact_annE.image (PiLp.continuous_ofLp 2 _)

lemma isBounded_annP : IsBounded (annP d) := isCompact_annP.isBounded

lemma measurableSet_annP : MeasurableSet (annP d) :=
  (isClosed_annE.preimage (PiLp.continuous_toLp 2 _)).measurableSet

lemma volume_frontier_annP (hd : 1 ≤ d) : volume (frontier (annP d)) = 0 := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set g : (Fin d → ℝ) → ℝ := fun x => ‖WithLp.toLp 2 x‖ with hg
  have hgc : Continuous g := continuous_norm.comp (PiLp.continuous_toLp 2 _)
  have hset : annP d = {x | (1 : ℝ) ≤ g x} ∩ {x | g x ≤ 2} := rfl
  have hsub : frontier (annP d) ⊆ (WithLp.toLp 2 ⁻¹' Metric.sphere 0 1) ∪
      (WithLp.toLp 2 ⁻¹' Metric.sphere 0 2) := by
    rw [hset]
    refine (frontier_inter_subset _ _).trans ?_
    rintro x (⟨hx, -⟩ | ⟨-, hx⟩)
    · left
      have := frontier_le_subset_eq continuous_const hgc hx
      simp only [Set.mem_preimage, mem_sphere_zero_iff_norm]
      exact this.symm
    · right
      have := frontier_le_subset_eq hgc continuous_const hx
      simp only [Set.mem_preimage, mem_sphere_zero_iff_norm]
      exact this
  have hmp := PiLp.volume_preserving_toLp (Fin d)
  have h1 : volume (WithLp.toLp 2 ⁻¹' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) = 0 := by
    rw [hmp.measure_preimage Metric.isClosed_sphere.measurableSet.nullMeasurableSet]
    exact Measure.addHaar_sphere _ _ _
  have h2 : volume (WithLp.toLp 2 ⁻¹' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 2) = 0 := by
    rw [hmp.measure_preimage Metric.isClosed_sphere.measurableSet.nullMeasurableSet]
    exact Measure.addHaar_sphere _ _ _
  exact measure_mono_null hsub (measure_union_null h1 h2)

/-! ### The lattice points -/

/-- The rescaled lattice point `k / R`. -/
noncomputable def latPt (R : ℕ) (k : Fin d → ℤ) : Fin d → ℝ := fun j => (k j : ℝ) / R

lemma toLp_latPt (R : ℕ) (k : Fin d → ℤ) :
    WithLp.toLp 2 (latPt R k) = (R : ℝ)⁻¹ • freqVec k := by
  ext j
  simp [latPt, freqVec, div_eq_inv_mul]

lemma norm_toLp_latPt {R : ℕ} (hR : 1 ≤ R) (k : Fin d → ℤ) :
    ‖WithLp.toLp 2 (latPt R k)‖ = ‖freqVec k‖ / R := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  rw [toLp_latPt, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR0, inv_mul_eq_div]

lemma latPt_injective {R : ℕ} (hR : 1 ≤ R) : Function.Injective (latPt (d := d) R) := by
  intro k k' h
  have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  ext j
  have := congrFun h j
  simp only [latPt] at this
  rw [div_left_inj' hR0] at this
  exact_mod_cast this

lemma latPt_mem_annP_iff {R : ℕ} (hR : 1 ≤ R) (k : Fin d → ℤ) :
    latPt R k ∈ annP d ↔ k ∈ annulus d R := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  show (1 ≤ ‖WithLp.toLp 2 (latPt R k)‖ ∧ ‖WithLp.toLp 2 (latPt R k)‖ ≤ 2) ↔ _
  rw [norm_toLp_latPt hR, mem_annulus, le_div_iff₀ hR0, div_le_iff₀ hR0, one_mul]

/-- The lattice points of the rescaled annulus are exactly the `k / R`, `k ∈ annulus d R`. -/
lemma annP_inter_lattice {R : ℕ} (hR : 1 ≤ R) :
    annP d ∩ (R : ℝ)⁻¹ • Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d))) =
      ((annulus d R).image (latPt R) : Set (Fin d → ℝ)) := by
  haveI : NeZero R := ⟨by omega⟩
  have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  ext x
  simp only [Set.mem_inter_iff, Finset.coe_image, Set.mem_image, Finset.mem_coe]
  rw [← Submodule.coe_pointwise_smul, SetLike.mem_coe,
    BoxIntegral.unitPartition.mem_smul_span_iff]
  constructor
  · rintro ⟨hx, hL⟩
    choose k hk using hL
    have hxk : x = latPt R k := by
      ext j
      simp only [latPt, eq_intCast] at hk ⊢
      rw [hk j]; field_simp
    refine ⟨k, ?_, hxk.symm⟩
    rw [← latPt_mem_annP_iff hR, ← hxk]; exact hx
  · rintro ⟨k, hk, rfl⟩
    refine ⟨(latPt_mem_annP_iff hR k).2 hk, fun j => ⟨k j, ?_⟩⟩
    simp only [latPt, eq_intCast]
    field_simp

/-- Bridge between the Finset lattice sum and Mathlib's `tsum` Riemann sum. -/
lemma sum_annulus_eq_tsum {R : ℕ} (hR : 1 ≤ R) (F : (Fin d → ℝ) → ℝ) :
    ∑ k ∈ annulus d R, F (latPt R k) =
      ∑' x : ↑(annP d ∩ (R : ℝ)⁻¹ • Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))), F x := by
  classical
  rw [annP_inter_lattice hR, Finset.tsum_subtype', Finset.sum_image]
  intro a _ b _ h
  exact latPt_injective hR h

/-- Pointwise Riemann convergence on the lattice annulus. -/
lemma tendsto_riemann_annulus (hd : 1 ≤ d) {F : (Fin d → ℝ) → ℝ} (hF : Continuous F) :
    Tendsto (fun R : ℕ => (∑ k ∈ annulus d R, F (latPt R k)) / (R : ℝ) ^ d) atTop
      (𝓝 (∫ x in annP d, F x)) := by
  have h := tendsto_tsum_div_pow_atTop_integral (annP d) F hF isBounded_annP measurableSet_annP
    (volume_frontier_annP hd)
  rw [Fintype.card_fin] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  rw [sum_annulus_eq_tsum hR]

/-- Crude count: `#annulus ≤ (5R)^d`. -/
lemma card_annulus_le {R : ℕ} (hR : 1 ≤ R) : ((annulus d R).card : ℝ) ≤ (5 * (R : ℝ)) ^ d := by
  have h1 : (annulus d R).card ≤ (intBox d (2 * R)).card := Finset.card_filter_le _ _
  have h2 : (intBox d (2 * R)).card = (4 * R + 1) ^ d := by
    simp only [intBox, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ,
      Fintype.card_fin]
    congr 1
    omega
  have h3 : ((annulus d R).card : ℝ) ≤ ((4 * R + 1 : ℕ) : ℝ) ^ d := by
    rw [← Nat.cast_pow, ← h2]; exact_mod_cast h1
  refine h3.trans (pow_le_pow_left₀ (by positivity) ?_ d)
  have : (1 : ℝ) ≤ R := by exact_mod_cast hR
  push_cast; linarith

/-- **Uniform Riemann convergence** over a compact family of parameters. -/
theorem riemann_uniform (hd : 1 ≤ d) {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {F : X → (Fin d → ℝ) → ℝ} (hF : Continuous (Function.uncurry F))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ x ∈ K,
      |(∑ k ∈ annulus d R, F x (latPt R k)) / (R : ℝ) ^ d - ∫ y in annP d, F x y| ≤ ε := by
  set V : ℝ := volume.real (annP d) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set C : ℝ := (5 : ℝ) ^ d with hC
  have hC0 : 0 < C := by positivity
  set η : ℝ := ε / (3 * (C + V + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hηC : η * C ≤ ε / 3 := by
    rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hηV : η * V ≤ ε / 3 := by
    rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hcont : ∀ x, Continuous (F x) := fun x => hF.comp (Continuous.prodMk_right x)
  -- local uniform approximation
  have hloc : ∀ x₀ ∈ K, ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, ∀ y ∈ annP d, |F x y - F x₀ y| < η := by
    intro x₀ _
    have hu : {p : ℝ × ℝ | dist p.1 p.2 < η} ∈ uniformity ℝ := Metric.dist_mem_uniformity hη0
    obtain ⟨v, hv, hvp⟩ := IsCompact.mem_uniformity_of_prod (s := Set.univ) isCompact_annP
      hF.continuousOn (Set.mem_univ x₀) hu
    rw [nhdsWithin_univ] at hv
    exact ⟨v, hv, fun x hx y hy => by simpa [Real.dist_eq] using hvp x hx y hy⟩
  choose! U hU hUb using hloc
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover U hU
  have hev : ∀ x₀ ∈ t, ∀ᶠ R : ℕ in atTop,
      |(∑ k ∈ annulus d R, F x₀ (latPt R k)) / (R : ℝ) ^ d - ∫ y in annP d, F x₀ y| ≤ ε / 3 := by
    intro x₀ _
    have := (tendsto_riemann_annulus hd (hcont x₀))
    have hball := (Metric.tendsto_nhds.1 this) (ε / 3) (by positivity)
    filter_upwards [hball] with R hR
    rw [Real.dist_eq] at hR; exact hR.le
  filter_upwards [(Filter.eventually_all_finset t).2 hev, eventually_ge_atTop 1] with R hR hR1
  intro x hx
  obtain ⟨x₀, hx₀t, hxU⟩ : ∃ x₀ ∈ t, x ∈ U x₀ := by
    have := hcov hx; simpa using this
  have hx₀K := htK x₀ hx₀t
  have hRpos : (0 : ℝ) < (R : ℝ) ^ d := by
    have : (0 : ℝ) < R := by exact_mod_cast hR1
    positivity
  -- lattice part
  have hsum : |(∑ k ∈ annulus d R, F x (latPt R k)) / (R : ℝ) ^ d -
      (∑ k ∈ annulus d R, F x₀ (latPt R k)) / (R : ℝ) ^ d| ≤ ε / 3 := by
    rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hRpos, div_le_iff₀ hRpos]
    calc |∑ k ∈ annulus d R, (F x (latPt R k) - F x₀ (latPt R k))|
        ≤ ∑ k ∈ annulus d R, |F x (latPt R k) - F x₀ (latPt R k)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ annulus d R, η := by
          refine sum_le_sum fun k hk => ?_
          exact (hUb x₀ hx₀K x hxU _ ((latPt_mem_annP_iff hR1 k).2 hk)).le
      _ = (annulus d R).card * η := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (5 * (R : ℝ)) ^ d * η := by
          gcongr; exact card_annulus_le hR1
      _ = η * C * (R : ℝ) ^ d := by rw [hC, mul_pow]; ring
      _ ≤ ε / 3 * (R : ℝ) ^ d := by gcongr
  -- integral part
  have hint : |(∫ y in annP d, F x₀ y) - ∫ y in annP d, F x y| ≤ ε / 3 := by
    have hi1 : IntegrableOn (F x) (annP d) := (hcont x).continuousOn.integrableOn_compact
      isCompact_annP
    have hi0 : IntegrableOn (F x₀) (annP d) := (hcont x₀).continuousOn.integrableOn_compact
      isCompact_annP
    rw [← integral_sub hi0 hi1]
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := annP d)
      (f := fun y => F x₀ y - F x y) (C := η) isCompact_annP.measure_lt_top
      (fun y hy => by
        rw [Real.norm_eq_abs, abs_sub_comm]; exact (hUb x₀ hx₀K x hxU y hy).le)
    rw [Real.norm_eq_abs] at this
    exact this.trans hηV
  have h3 := hR x₀ hx₀t
  calc _ = |((∑ k ∈ annulus d R, F x (latPt R k)) / (R : ℝ) ^ d -
        (∑ k ∈ annulus d R, F x₀ (latPt R k)) / (R : ℝ) ^ d) +
        ((∑ k ∈ annulus d R, F x₀ (latPt R k)) / (R : ℝ) ^ d - ∫ y in annP d, F x₀ y) +
        ((∫ y in annP d, F x₀ y) - ∫ y in annP d, F x y)| := by ring_nf
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add hsum h3)) hint)
    _ = ε := by ring

end RieszPoincare.Providers.AnnLattice
