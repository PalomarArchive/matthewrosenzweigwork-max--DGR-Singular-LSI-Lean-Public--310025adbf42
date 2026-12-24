module

public import RieszPoincare.Providers.TorusCrs.PeriodicRieszLocalExpansion
public import RieszPoincare.Providers.TorusKernel.KernelRegularity
public import RieszPoincare.Providers.BulkCube.Defs
public import Tablet.CanonicalLaw

@[expose] public section

/-!
# Kernel bridge for `lem:periodic-bulk-cube` on the torus (App. A, L4749–L4754, L4852–L4855)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, App. A,
paragraph "Fixed particle number on the torus" (L4743–L4766) and the block step L4852–L4855:

> On the difference set of its lift, the periodic kernel differs from `c_{d,s}|x-y|^{-s}` by a
> bounded function, since the difference extends across zero and the difference set stays a
> fixed distance from every other lattice point. Lemma `lem:periodic-bulk-cube` therefore
> applies on each `Q^n`, including the background as a bounded-ratio multiplier.

Contents.
* `kernel_sub_local_bounded`: for `δ > 0` the function `g(y) - c_{d,s}|y|^{-s}`
  (`g = RieszKernel d s κ 0` lifted, `c_{d,s} = localCoeff d s κ` of `TorusCrs`) is bounded on
  `{y : |y_a| ≤ 1 - δ ∀ a}` (near `0` by `kernel_local_decomposition`/`localRemainder_bounds`,
  away from `0` by continuity off the lattice on a compact set).
* `clampQ`: the clamp of `q` to `[q₋, q₊]`; it agrees with `q` a.e. when the bounds hold a.e.,
  and then the canonical law is unchanged (`canonicalLaw_congr_ae`).
* `cubeMult`: the multiplier `e^{-β N⁻¹ ∑_{i<j}(g - c|·|^{-s})(x_i - x_j)} ∏_i q(x_i)`;
  `gibbsWeight_lift` factorises the lifted Gibbs weight as
  `e^{-rieszInteraction (β N⁻¹ c_{d,s}) s X} · cubeMult X`, and `cubeMult_ratio` bounds its ratio
  on every box with sides at most `1 - δ`.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace RieszPoincare.Providers.PeriodicBulk.Assembly

open RieszPoincare.Providers.TorusCrs RieszPoincare.Providers.BulkCube

/-! ### The kernel minus its singular part is bounded on lifted difference sets -/

lemma torusLift_zero (d : ℕ) : TorusLift d 0 = 0 := by
  funext j
  simp [TorusLift]

lemma rieszKernel_zero (d : ℕ) (s κ : ℝ) : RieszKernel d s κ 0 0 = 0 := by
  simp [RieszKernel]

/-- Points of the closed cube `{|y_a| ≤ 1 - δ}` (`δ > 0`) are not nonzero lattice points. -/
lemma ne_lattice_of_abs_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (y : EuclideanSpace ℝ (Fin d))
    (hy : ∀ a, |y a| ≤ 1 - δ) (hy0 : y ≠ 0) (n : Fin d → ℤ) :
    y ≠ WithLp.toLp 2 (fun j => (n j : ℝ)) := by
  intro h
  apply hy0
  ext j
  have hj := hy j
  rw [h] at hj
  have h1 : |(n j : ℝ)| < 1 := by simp only at hj; linarith
  have h2 : n j = 0 := by
    rw [← Int.cast_abs] at h1
    have : |n j| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.mp this
  rw [h]
  simp [h2]

/-- **Kernel bridge** (L4749–L4752): on `{y : |y_a| ≤ 1 - δ ∀ a}` the lifted periodic kernel
differs from `c_{d,s} |y|^{-s}` by a bounded function. (At `y = 0` both terms vanish by the
conventions `RieszKernel … 0 0 = 0` and `0 ^ (-s) = 0`.) -/
theorem kernel_sub_local_bounded (d : ℕ) (s κ : ℝ) (hs : 0 < s) (hsd : s < (d : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : EuclideanSpace ℝ (Fin d), (∀ a, |y a| ≤ 1 - δ) →
      |RieszKernel d s κ 0 (TorusLift d y) - localCoeff d s κ * ‖y‖ ^ (-s)| ≤ C := by
  obtain ⟨C0, hC0, hC0b⟩ := localRemainder_bounds d s κ hs hsd
  set K : Set (EuclideanSpace ℝ (Fin d)) := {y | (∀ a, |y a| ≤ 1 - δ) ∧ 1 / 2 ≤ ‖y‖} with hKdef
  have hKc : IsCompact K := by
    have hbox : IsCompact ((WithLp.toLp 2) '' (univ.pi fun _ : Fin d => Icc (-1 : ℝ) 1) :
        Set (EuclideanSpace ℝ (Fin d))) :=
      (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
    refine hbox.of_isClosed_subset ?_ ?_
    · have hKeq : K = (⋂ a : Fin d, {y : EuclideanSpace ℝ (Fin d) | |y a| ≤ 1 - δ}) ∩
          {y | 1 / 2 ≤ ‖y‖} := by
        ext y; simp [hKdef, Set.mem_iInter]
      rw [hKeq]
      refine IsClosed.inter ?_ (isClosed_le continuous_const continuous_norm)
      exact isClosed_iInter fun a =>
        isClosed_le ((continuous_apply (A := fun _ : Fin d => ℝ) a).comp
          (PiLp.continuous_ofLp 2 _)).abs continuous_const
    · intro y hy
      refine ⟨WithLp.ofLp y, fun a _ => ?_, by simp⟩
      have := hy.1 a
      rw [abs_le] at this
      exact ⟨by linarith, by linarith⟩
  have hF : ContinuousOn (fun y : EuclideanSpace ℝ (Fin d) =>
      RieszKernel d s κ 0 (TorusLift d y) - localCoeff d s κ * ‖y‖ ^ (-s)) K := by
    refine ContinuousOn.sub ?_ ?_
    · refine (periodicRiesz_smooth_offLattice d s κ hsd).continuousOn.mono ?_
      intro y hy
      have hy0 : y ≠ 0 := by
        intro h; have := hy.2; rw [h, norm_zero] at this; norm_num at this
      exact fun n => ne_lattice_of_abs_le hδ y hy.1 hy0 n
    · refine continuousOn_const.mul (continuous_norm.continuousOn.rpow_const ?_)
      intro y hy
      left
      have := hy.2
      intro h; rw [h] at this; norm_num at this
  obtain ⟨C1, hC1⟩ := hKc.exists_bound_of_continuousOn hF
  refine ⟨max C0 C1, le_max_of_le_left hC0, fun y hy => ?_⟩
  by_cases hy2 : ‖y‖ < 1 / 2
  · by_cases hy0 : y = 0
    · subst hy0
      rw [torusLift_zero, rieszKernel_zero, norm_zero,
        Real.zero_rpow (neg_ne_zero.2 hs.ne')]
      simp only [mul_zero, sub_zero, abs_zero]
      exact le_max_of_le_left hC0
    · have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy0
      rw [kernel_local_decomposition d s κ hs hsd y hpos (by linarith), add_sub_cancel_left]
      have := (hC0b y (by simpa using hy2.le)).1
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
  · have hyK : y ∈ K := ⟨hy, by linarith⟩
    have := hC1 y hyK
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_right _ _)

/-! ### Clamping the background on a null set -/

/-- The clamp `max q₋ (min q q₊)` of a background `q`. -/
noncomputable def clampQ {d : ℕ} (ql qh : ℝ) (q : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  max ql (min (q x) qh)

lemma measurable_clampQ {d : ℕ} (ql qh : ℝ) {q : UnitAddTorus (Fin d) → ℝ} (hq : Measurable q) :
    Measurable (clampQ ql qh q) :=
  measurable_const.max (hq.min measurable_const)

lemma clampQ_ge {d : ℕ} (ql qh : ℝ) (q : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    ql ≤ clampQ ql qh q x := le_max_left _ _

lemma clampQ_le {d : ℕ} {ql qh : ℝ} (hlh : ql ≤ qh) (q : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : clampQ ql qh q x ≤ qh :=
  max_le hlh (min_le_right _ _)

lemma clampQ_ae_eq {d : ℕ} {ql qh : ℝ} {q : UnitAddTorus (Fin d) → ℝ}
    (hb : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))), ql ≤ q x ∧ q x ≤ qh) :
    clampQ ql qh q =ᵐ[volume] q := by
  filter_upwards [hb] with x hx
  simp only [clampQ, min_eq_left hx.2, max_eq_right hx.1]

/-- Changing the background on a null set changes neither the Gibbs weight (a.e.) nor the
canonical law. -/
lemma gibbsWeight_congr_ae {d N : ℕ} (g : UnitAddTorus (Fin d) → ℝ) {q q' : UnitAddTorus (Fin d) → ℝ}
    (hqq : q =ᵐ[volume] q') (β : ℝ) :
    GibbsWeight (N := N) g q β =ᵐ[(volume : Measure (Configuration d N))]
      GibbsWeight (N := N) g q' β := by
  have h : ∀ i : Fin N, ∀ᵐ X ∂(volume : Measure (Configuration d N)), q (X i) = q' (X i) :=
    fun i => (Measure.tendsto_eval_ae_ae
      (μ := fun _ : Fin N => (volume : Measure (UnitAddTorus (Fin d)))) (i := i)).eventually hqq
  filter_upwards [Filter.eventually_all.2 h] with X hX
  simp only [GibbsWeight, ProductDensity, hX]

lemma canonicalLaw_congr_ae {d N : ℕ} (g : UnitAddTorus (Fin d) → ℝ)
    {q q' : UnitAddTorus (Fin d) → ℝ} (hqq : q =ᵐ[volume] q') (β : ℝ) :
    CanonicalLaw (N := N) g q β = CanonicalLaw (N := N) g q' β := by
  have h := gibbsWeight_congr_ae (N := N) g hqq β
  unfold CanonicalLaw NormalizedTilt
  rw [integral_congr_ae h]
  refine withDensity_congr_ae ?_
  filter_upwards [h] with X hX
  rw [hX]

/-! ### The multiplier of the lifted Gibbs weight -/

variable {d N : ℕ}

/-- `∑_{i<j} (g - c_{d,s}|·|^{-s})(x_i - x_j)` on the lift. -/
noncomputable def localPairDev (s κ : ℝ) (X : EuclideanSpace ℝ (Fin N × Fin d)) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if i < j then
    (RieszKernel d s κ 0 (TorusLift d (particle X i - particle X j)) -
      localCoeff d s κ * ‖particle X i - particle X j‖ ^ (-s)) else 0

/-- The multiplier `m(X) = e^{-β N⁻¹ ∑_{i<j}(g - c|·|^{-s})(x_i-x_j)} ∏_i q(x_i)` on the lift. -/
noncomputable def cubeMult (s κ β : ℝ) (q : UnitAddTorus (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin N × Fin d)) : ℝ :=
  Real.exp (-(β * (N : ℝ)⁻¹ * localPairDev s κ X)) * ∏ i : Fin N, q (TorusLift d (particle X i))

lemma configurationLift_apply (X : EuclideanSpace ℝ (Fin N × Fin d)) (i : Fin N) :
    ConfigurationLift d N X i = TorusLift d (particle X i) := rfl

lemma configurationLift_sub (X : EuclideanSpace ℝ (Fin N × Fin d)) (i j : Fin N) :
    ConfigurationLift d N X i - ConfigurationLift d N X j =
      TorusLift d (particle X i - particle X j) := by
  funext a
  simp [ConfigurationLift, TorusLift, particle]

/-- **Factorisation of the lifted Gibbs weight**: `W(X) = e^{-H_A(X)} m(X)` with
`A = β N⁻¹ c_{d,s}`. -/
theorem gibbsWeight_lift (s κ β : ℝ) (q : UnitAddTorus (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin N × Fin d)) :
    GibbsWeight (N := N) (RieszKernel d s κ 0) q β (ConfigurationLift d N X) =
      Real.exp (-rieszInteraction (β * (N : ℝ)⁻¹ * localCoeff d s κ) s X) *
        cubeMult s κ β q X := by
  unfold GibbsWeight cubeMult PairEnergy ProductDensity rieszInteraction localPairDev
  simp_rw [configurationLift_sub, configurationLift_apply]
  rw [← mul_assoc (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2
  have : ∀ i j : Fin N, (if i < j then RieszKernel d s κ 0 (TorusLift d (particle X i - particle X j))
      else 0) = localCoeff d s κ * (if i < j then ‖particle X i - particle X j‖ ^ (-s) else 0) +
      (if i < j then (RieszKernel d s κ 0 (TorusLift d (particle X i - particle X j)) -
        localCoeff d s κ * ‖particle X i - particle X j‖ ^ (-s)) else 0) := by
    intro i j; split_ifs <;> ring
  simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma measurable_rieszKernel (hd : 2 ≤ d) {s : ℝ} (κ : ℝ) (hs : 0 ≤ s) (hsd : s < (d : ℝ))
    (hκ : 0 < κ) : Measurable (RieszKernel d s κ 0) := by
  obtain ⟨c, -, h⟩ := RieszL1Foundation d hd s κ hs hsd hκ
  exact (h 0 le_rfl).1

/-- `RieszL1Foundation`: the kernel is bounded below. -/
lemma rieszKernel_lower (hd : 2 ≤ d) {s : ℝ} (κ : ℝ) (hs : 0 ≤ s) (hsd : s < (d : ℝ))
    (hκ : 0 < κ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, -c ≤ RieszKernel d s κ 0 x := by
  obtain ⟨c, hc, h⟩ := RieszL1Foundation d hd s κ hs hsd hκ
  exact ⟨c, hc, (h 0 le_rfl).2.2.2.2.1⟩

lemma measurable_cubeMult (hd : 2 ≤ d) (s κ β : ℝ) (hs : 0 ≤ s) (hsd : s < (d : ℝ))
    (hκ : 0 < κ) {q : UnitAddTorus (Fin d) → ℝ} (hq : Measurable q) :
    Measurable (cubeMult (N := N) s κ β q) := by
  have hg := measurable_rieszKernel hd κ hs hsd hκ
  have hlift : Measurable (TorusLift d) :=
    (RieszPoincare.Providers.TorusCrs.lift_continuous d).measurable
  have hpart : ∀ i : Fin N, Measurable fun X : EuclideanSpace ℝ (Fin N × Fin d) => particle X i :=
    fun i => (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_lambda _ fun a => (measurable_pi_apply (i, a)).comp
        (PiLp.continuous_ofLp 2 _).measurable)
  unfold cubeMult localPairDev
  refine (Measurable.exp ?_).mul (Finset.measurable_prod _ fun i _ => hq.comp (hlift.comp (hpart i)))
  refine (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => ?_)).neg
  refine Measurable.ite (MeasurableSet.const _) ?_ measurable_const
  exact (hg.comp (hlift.comp ((hpart i).sub (hpart j)))).sub
    (measurable_const.mul (((hpart i).sub (hpart j)).norm.pow_const _))

/-- Coordinates of a pair difference in a box with sides `≤ 1 - δ` are bounded by `1 - δ`. -/
lemma abs_particle_sub_le {b L : Fin d → ℝ} {δ : ℝ} (hL : ∀ a, 0 ≤ L a ∧ L a ≤ 1 - δ)
    {X : EuclideanSpace ℝ (Fin N × Fin d)} (hX : X ∈ boxConfig b L) (i j : Fin N) (a : Fin d) :
    |(particle X i - particle X j) a| ≤ 1 - δ := by
  have hi := hX (i, a)
  have hj := hX (j, a)
  simp only [particle, PiLp.sub_apply] at hi hj ⊢
  rw [abs_le]
  constructor <;> linarith [hi.1, hi.2, hj.1, hj.2, (hL a).2]

lemma abs_localPairDev_le {s κ δ C : ℝ} (hC : 0 ≤ C)
    (hCb : ∀ y : EuclideanSpace ℝ (Fin d), (∀ a, |y a| ≤ 1 - δ) →
      |RieszKernel d s κ 0 (TorusLift d y) - localCoeff d s κ * ‖y‖ ^ (-s)| ≤ C)
    {b L : Fin d → ℝ} (hL : ∀ a, 0 ≤ L a ∧ L a ≤ 1 - δ)
    {X : EuclideanSpace ℝ (Fin N × Fin d)} (hX : X ∈ boxConfig b L) :
    |localPairDev s κ X| ≤ (N : ℝ) ^ 2 * C := by
  unfold localPairDev
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i j : Fin N, |(if i < j then (RieszKernel d s κ 0 (TorusLift d (particle X i -
      particle X j)) - localCoeff d s κ * ‖particle X i - particle X j‖ ^ (-s)) else 0)| ≤ C := by
    intro i j
    split_ifs
    · exact hCb _ (abs_particle_sub_le hL hX i j)
    · simpa using hC
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => this i j).trans
    (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Bounded-ratio multiplier** (L4752–L4754): on a box with sides `≤ 1 - δ`, for `0 ≤ β ≤ B`
and `q₋ ≤ q ≤ q₊` pointwise, `m(X) ≤ e^{2BNC} (q₊/q₋)^N m(Y)`. -/
theorem cubeMult_ratio {s κ δ C B β ql qh : ℝ} (hC : 0 ≤ C)
    (hCb : ∀ y : EuclideanSpace ℝ (Fin d), (∀ a, |y a| ≤ 1 - δ) →
      |RieszKernel d s κ 0 (TorusLift d y) - localCoeff d s κ * ‖y‖ ^ (-s)| ≤ C)
    (hβ0 : 0 ≤ β) (hβB : β ≤ B) (hql : 0 < ql) {q : UnitAddTorus (Fin d) → ℝ}
    (hqb : ∀ x, ql ≤ q x ∧ q x ≤ qh)
    {b L : Fin d → ℝ} (hL : ∀ a, 0 ≤ L a ∧ L a ≤ 1 - δ)
    {X Y : EuclideanSpace ℝ (Fin N × Fin d)} (hX : X ∈ boxConfig b L) (hY : Y ∈ boxConfig b L) :
    cubeMult s κ β q X ≤
      (Real.exp (2 * B * N * C) * (qh / ql) ^ N) * cubeMult s κ β q Y := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hX' := abs_localPairDev_le hC hCb hL hX
  have hY' := abs_localPairDev_le hC hCb hL hY
  rw [abs_le] at hX' hY'
  have hBN : 0 ≤ B := hβ0.trans hβB
  -- exponent bounds: `|β N⁻¹ dev| ≤ B N C`
  have key : ∀ Z : EuclideanSpace ℝ (Fin N × Fin d),
      -((N : ℝ) ^ 2 * C) ≤ localPairDev s κ Z → localPairDev s κ Z ≤ (N : ℝ) ^ 2 * C →
      |β * (N : ℝ)⁻¹ * localPairDev s κ Z| ≤ B * N * C := by
    intro Z h1 h2
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · subst hN0; simp
    have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ β * (N : ℝ)⁻¹)]
    have habs : |localPairDev s κ Z| ≤ (N : ℝ) ^ 2 * C := abs_le.2 ⟨h1, h2⟩
    calc β * (N : ℝ)⁻¹ * |localPairDev s κ Z| ≤ B * (N : ℝ)⁻¹ * ((N : ℝ) ^ 2 * C) := by
          gcongr
      _ = B * N * C := by field_simp
  have kX := abs_le.1 (key X hX'.1 hX'.2)
  have kY := abs_le.1 (key Y hY'.1 hY'.2)
  have hpX : ∏ i : Fin N, q (TorusLift d (particle X i)) ≤ qh ^ N := by
    calc ∏ i : Fin N, q (TorusLift d (particle X i)) ≤ ∏ _i : Fin N, qh :=
          Finset.prod_le_prod (fun i _ => hql.le.trans (hqb _).1) fun i _ => (hqb _).2
      _ = qh ^ N := by simp
  have hpY : ql ^ N ≤ ∏ i : Fin N, q (TorusLift d (particle Y i)) := by
    calc ql ^ N = ∏ _i : Fin N, ql := by simp
      _ ≤ ∏ i : Fin N, q (TorusLift d (particle Y i)) :=
          Finset.prod_le_prod (fun i _ => hql.le) fun i _ => (hqb _).1
  have hqlN : 0 < ql ^ N := pow_pos hql N
  unfold cubeMult
  calc Real.exp (-(β * (N : ℝ)⁻¹ * localPairDev s κ X)) * ∏ i : Fin N, q (TorusLift d (particle X i))
      ≤ Real.exp (B * N * C) * qh ^ N := by
        gcongr
        · exact Finset.prod_nonneg fun i _ => hql.le.trans (hqb _).1
        · linarith [kX.1, kX.2]
    _ = (Real.exp (2 * B * N * C) * (qh / ql) ^ N) * (Real.exp (-(B * N * C)) * ql ^ N) := by
        have e : Real.exp (2 * B * N * C) * Real.exp (-(B * N * C)) = Real.exp (B * N * C) := by
          rw [← Real.exp_add]; ring_nf
        calc Real.exp (B * N * C) * qh ^ N
            = (Real.exp (2 * B * N * C) * Real.exp (-(B * N * C))) * ((qh / ql) ^ N * ql ^ N) := by
              rw [e, div_pow, div_mul_cancel₀ _ hqlN.ne']
          _ = _ := by ring
    _ ≤ (Real.exp (2 * B * N * C) * (qh / ql) ^ N) *
        (Real.exp (-(β * (N : ℝ)⁻¹ * localPairDev s κ Y)) *
          ∏ i : Fin N, q (TorusLift d (particle Y i))) := by
        have h0 : 0 ≤ Real.exp (2 * B * N * C) * (qh / ql) ^ N := by
          have : 0 ≤ qh / ql := div_nonneg (hql.le.trans ((hqb 0).1.trans (hqb 0).2)) hql.le
          positivity
        exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.2 (by linarith [kY.1]))
          hpY hqlN.le (Real.exp_pos _).le) h0

lemma cubeMult_pos {s κ β ql : ℝ} (hql : 0 < ql) {q : UnitAddTorus (Fin d) → ℝ}
    (hq : ∀ x, ql ≤ q x) (X : EuclideanSpace ℝ (Fin N × Fin d)) :
    0 < cubeMult (N := N) s κ β q X :=
  mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ => hql.trans_le (hq _))

end RieszPoincare.Providers.PeriodicBulk.Assembly
