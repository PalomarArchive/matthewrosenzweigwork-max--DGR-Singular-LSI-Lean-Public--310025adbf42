module

public import RieszPoincare.Providers.Misc.BallPoincare.Euclidean

@[expose] public section

/-!
# Poincaré inequality on compact convex sets and on balls

* `convex_poincare`: for a compact convex `K ⊆ EuclideanSpace ℝ ι` of positive volume and
  diameter at most `D`, `∫_K (f - ⨍_K f)² ≤ 2^(card ι) D² ∫_K ‖∇f‖²`.
* `ball_poincare`: on a closed ball of radius `R > 0`,
  `∫_B (f - ⨍_B f)² ≤ 2^(card ι + 2) R² ∫_B ‖∇f‖²`.

Proof: segment integral `|f x - f y|² ≤ D² ∫₀¹ |∇f(y + t(x-y))|² dt`, Fubini, and the affine
change of variables `z ↦ (1-s)w + s z` with `s ≥ 1/2` (Jacobian `s^n ≥ 2^(-n)`).
-/

set_option autoImplicit false

open MeasureTheory Function Set Metric

namespace RieszPoincare.Providers.CubePoincare

variable {ι : Type*} [Fintype ι]

/-! ### Moved verbatim from `CubePoincare/Scaled.lean` (only these two are used here) -/

open Module in
/-- Affine change of variables `x = a + r • z` for the Lebesgue integral. -/
lemma integral_affine (ψ : EuclideanSpace ℝ ι → ℝ) (a : EuclideanSpace ℝ ι) {r : ℝ}
    (hr : r ≠ 0) :
    ∫ x, ψ x = |r ^ Fintype.card ι| * ∫ z, ψ (a + r • z) := by
  have h1 := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ ι)))
    (fun w => ψ (a + w)) r
  rw [integral_add_left_eq_self] at h1
  rw [h1, finrank_euclideanSpace, smul_eq_mul, ← mul_assoc, abs_inv,
    mul_inv_cancel₀ (abs_ne_zero.2 (pow_ne_zero _ hr)), one_mul]

lemma norm_gradient_eq (f : EuclideanSpace ℝ ι → ℝ) (z : EuclideanSpace ℝ ι) :
    ‖gradient f z‖ = ‖fderiv ℝ f z‖ := by
  simp [gradient]

/-- Normalised Lebesgue measure on a set `K`, as a measure on the subtype. -/
noncomputable def unifK (K : Set (EuclideanSpace ℝ ι)) : Measure K :=
  (volume K)⁻¹ • Measure.comap Subtype.val volume

lemma integral_unifK {K : Set (EuclideanSpace ℝ ι)} (hKm : MeasurableSet K)
    (φ : EuclideanSpace ℝ ι → ℝ) :
    ∫ z, φ z ∂(unifK K) = (volume.real K)⁻¹ * ∫ z in K, φ z := by
  rw [unifK, integral_smul_measure, integral_subtype_comap hKm, smul_eq_mul, ENNReal.toReal_inv]
  rfl

lemma isProbabilityMeasure_unifK {K : Set (EuclideanSpace ℝ ι)} (hKm : MeasurableSet K)
    (hK0 : volume K ≠ 0) (hKf : volume K ≠ ⊤) : IsProbabilityMeasure (unifK K) := by
  constructor
  have h := map_comap_subtype_coe hKm (volume : Measure (EuclideanSpace ℝ ι))
  have : Measure.comap (Subtype.val : K → EuclideanSpace ℝ ι) volume (univ : Set K) =
      (Measure.map (Subtype.val : K → EuclideanSpace ℝ ι) (Measure.comap
        (Subtype.val : K → EuclideanSpace ℝ ι) volume)) univ := by
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]; rfl
  rw [unifK, Measure.smul_apply, this, h, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hK0 hKf]

/-- `cvar ≤ ∬ (F x - F y)²` for a probability measure. -/
lemma cvar_le_double {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {F : α → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ x, |F x| ≤ M) :
    cvar μ F ≤ ∫ x, ∫ y, (F x - F y) ^ 2 ∂μ ∂μ := by
  have hFi : Integrable F μ := integrable_of_bdd hF hM
  have hb : ∀ x y, |F x - F y| ≤ M + M := fun x y =>
    (abs_sub _ _).trans (add_le_add (hM x) (hM y))
  have hb2 : ∀ x y, |(F x - F y) ^ 2| ≤ (M + M) ^ 2 := fun x y => by
    simpa using abs_sq_sub_le (c := 0) (hb x y)
  have hm2 : Measurable fun p : α × α => (F p.1 - F p.2) ^ 2 :=
    ((hF.comp measurable_fst).sub (hF.comp measurable_snd)).pow_const 2
  refine integral_mono ?_ ?_ fun x => ?_
  · exact integrable_of_bdd ((hF.sub_const _).pow_const 2) fun x =>
      abs_sq_sub_le (c := ∫ y, F y ∂μ) (hM x)
  · exact integrable_of_bdd hm2.stronglyMeasurable.integral_prod_right'.measurable
      fun x => abs_integral_le_of_bdd μ fun y => hb2 x y
  · have : F x - ∫ y, F y ∂μ = ∫ y, (F x - F y) ∂μ := by
      rw [integral_sub (integrable_const _) hFi, integral_const]; simp
    rw [this]
    exact sq_integral_le μ (measurable_const.sub hF) fun y => hb x y

section ConvexSet

variable {K : Set (EuclideanSpace ℝ ι)}

/-- Change of variables `z ↦ (1-s) w + s z` on the normalised measure of a convex set. -/
lemma integral_unifK_affine_le (hK : IsCompact K) (hKc : Convex ℝ K)
    {G : EuclideanSpace ℝ ι → ℝ} (hGc : Continuous G) (hG0 : ∀ x, 0 ≤ G x)
    {w : EuclideanSpace ℝ ι} (hw : w ∈ K) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∫ z, G ((1 - s) • w + s • (z : EuclideanSpace ℝ ι)) ∂(unifK K) ≤
      (s ^ Fintype.card ι)⁻¹ * ∫ z, G z ∂(unifK K) := by
  have hKm : MeasurableSet K := hK.measurableSet
  set ψ := K.indicator G with hψ
  have hψi : Integrable ψ := (hGc.continuousOn.integrableOn_compact hK).integrable_indicator hKm
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x => indicator_nonneg (fun y _ => hG0 y) x
  set a := (1 - s) • w
  have hcomp : Integrable (fun z => ψ (a + s • z)) :=
    (hψi.comp_add_left a).comp_smul hs0.ne'
  have hle : ∫ z in K, G (a + s • z) ≤ ∫ z, ψ (a + s • z) := by
    rw [← integral_indicator hKm]
    refine integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun z => indicator_nonneg (fun y _ => hG0 _) z) hcomp
      (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ K
    · have hmem : a + s • z ∈ K := hKc hw hz (by linarith) hs0.le (by ring)
      simp [indicator_of_mem hz, hψ, indicator_of_mem hmem]
    · simp only [indicator_of_notMem hz]
      exact hψ0 _
  have hcv := integral_affine ψ a hs0.ne'
  have hpos : 0 < s ^ Fintype.card ι := pow_pos hs0 _
  rw [abs_of_pos hpos] at hcv
  have hψK : ∫ x, ψ x = ∫ x in K, G x := integral_indicator hKm
  rw [integral_unifK hKm (fun x => G (a + s • x)), integral_unifK hKm G]
  have hV : 0 ≤ (volume.real K)⁻¹ := inv_nonneg.2 measureReal_nonneg
  calc (volume.real K)⁻¹ * ∫ z in K, G (a + s • z)
      ≤ (volume.real K)⁻¹ * ∫ z, ψ (a + s • z) := mul_le_mul_of_nonneg_left hle hV
    _ = (volume.real K)⁻¹ * ((s ^ Fintype.card ι)⁻¹ * ∫ x in K, G x) := by
        rw [← hψK, hcv]; field_simp
    _ = (s ^ Fintype.card ι)⁻¹ * ((volume.real K)⁻¹ * ∫ z in K, G z) := by ring

/-- **Poincaré inequality on a compact convex set** of positive volume and diameter `≤ D`. -/
theorem convex_poincare (hK : IsCompact K) (hKc : Convex ℝ K) (hK0 : volume K ≠ 0) {D : ℝ}
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (f : EuclideanSpace ℝ ι → ℝ) (hf : ContDiff ℝ 1 f) :
    ∫ x in K, (f x - ⨍ y in K, f y) ^ 2 ≤
      2 ^ Fintype.card ι * D ^ 2 * ∫ x in K, ‖gradient f x‖ ^ 2 := by
  set n := Fintype.card ι
  have hKm : MeasurableSet K := hK.measurableSet
  have hKf : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have := isProbabilityMeasure_unifK hKm hK0 hKf
  set P := unifK K
  have hV : 0 < volume.real K := ENNReal.toReal_pos hK0 hKf
  have hfc : Continuous f := hf.continuous
  have hdf : ∀ z, HasFDerivAt f (fderiv ℝ f z) z :=
    fun z => (hf.differentiable (by norm_num) z).hasFDerivAt
  have hcf' : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  set G : EuclideanSpace ℝ ι → ℝ := fun x => ‖fderiv ℝ f x‖ ^ 2 with hG
  have hGc : Continuous G := hcf'.norm.pow 2
  have hG0 : ∀ x, 0 ≤ G x := fun x => sq_nonneg _
  obtain ⟨Cf, hCf⟩ := hK.exists_bound_of_continuousOn hfc.continuousOn
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn hcf'.continuousOn
  obtain ⟨CG, hCG⟩ := hK.exists_bound_of_continuousOn hGc.continuousOn
  have hD0 : 0 ≤ D := by
    rcases nonempty_of_measure_ne_zero hK0 with ⟨x, hx⟩
    exact (norm_nonneg _).trans (hD x hx x hx)
  have hC10 : ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ C1 := fun x hx => by simpa using hC1 x hx
  have hseg : ∀ (x y : EuclideanSpace ℝ ι) (t : ℝ), x ∈ K → y ∈ K → t ∈ I01 →
      y + t • (x - y) ∈ K := fun x y t hx hy ht => hKc.add_smul_sub_mem hy hx ht
  -- the triple integral
  set H : K × K × I01 → ℝ := fun q => G (q.2.1 + (q.2.2 : ℝ) • ((q.1 : EuclideanSpace ℝ ι) - q.2.1))
    with hH
  -- the segment bound
  have hsegb : ∀ x y : K, ((f x - f y) ^ 2 : ℝ) ≤ D ^ 2 * ∫ t, H (x, y, t) ∂ν01 := by
    intro x y
    simp only [hH]
    set v : EuclideanSpace ℝ ι := (x : EuclideanSpace ℝ ι) - y
    set γ' : ℝ → ℝ := fun t => fderiv ℝ f (y + t • v) v
    have hγ : ∀ t, HasDerivAt (fun t : ℝ => f (y + t • v)) (γ' t) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => (y : EuclideanSpace ℝ ι) + t • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add (y : EuclideanSpace ℝ ι)
      exact (hdf _).comp_hasDerivAt t h1
    have hγc : Continuous γ' :=
      (hcf'.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
        continuous_const
    have hftc : f x - f y = ∫ t, γ' t ∂ν01 := by
      rw [integral_ν01, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hγ t)
          (hγc.intervalIntegrable 0 1)]
      simp [v]
    have hγb : ∀ t : I01, |γ' t| ≤ C1 * D := by
      intro t
      have hmem := hseg x y t x.2 y.2 t.2
      calc |γ' t| = ‖fderiv ℝ f (y + (t : ℝ) • v) v‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ f (y + (t : ℝ) • v)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C1 * D := mul_le_mul (hC10 _ hmem) (hD x x.2 y y.2) (norm_nonneg _)
            ((norm_nonneg _).trans (hC10 _ hmem))
    have hγm : Measurable fun t : I01 => γ' t := (hγc.comp continuous_subtype_val).measurable
    rw [hftc]
    refine (sq_integral_le ν01 hγm hγb).trans ?_
    rw [← integral_const_mul]
    refine integral_mono ?_ ?_ fun t => ?_
    · exact integrable_of_bdd (hγm.pow_const 2) fun t => by
        simpa using abs_sq_sub_le (c := 0) (hγb t)
    · refine integrable_of_bdd (M := D ^ 2 * CG) ?_ fun t => ?_
      · exact (continuous_const.mul (hGc.comp (continuous_const.add
          (continuous_subtype_val.smul continuous_const)))).measurable
      · have hmem := hseg x y t x.2 y.2 t.2
        rw [abs_mul, abs_of_nonneg (sq_nonneg D)]
        exact mul_le_mul_of_nonneg_left (by simpa using hCG _ hmem) (sq_nonneg D)
    · have hmem := hseg x y t x.2 y.2 t.2
      have h1 : |γ' t| ≤ ‖fderiv ℝ f (y + (t : ℝ) • v)‖ * D :=
        ((Real.norm_eq_abs _).symm.le.trans (ContinuousLinearMap.le_opNorm _ _)).trans
          (mul_le_mul_of_nonneg_left (hD x x.2 y y.2) (norm_nonneg _))
      calc γ' t ^ 2 = |γ' t| ^ 2 := (sq_abs _).symm
        _ ≤ (‖fderiv ℝ f (y + (t : ℝ) • v)‖ * D) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = D ^ 2 * G (y + (t : ℝ) • v) := by rw [hG]; ring
  have hHc : Continuous H := hGc.comp (by fun_prop)
  have hHb : ∀ q, |H q| ≤ CG := fun q => by
    simpa using hCG _ (hseg q.1 q.2.1 q.2.2 q.1.2 q.2.1.2 q.2.2.2)
  have hHm : Measurable H := hHc.measurable
  have hGK : ∀ z : K, |G z| ≤ CG := fun z => by simpa using hCG z z.2
  have hfix : ∀ t : I01, ∫ x, ∫ y, H (x, y, t) ∂P ∂P ≤ 2 ^ n * ∫ z, G z ∂P := by
    intro t
    have hGP : 0 ≤ ∫ z, G z ∂P := integral_nonneg fun z => hG0 _
    have hint2 : Integrable (uncurry fun (x : K) (y : K) => H (x, y, t)) (P.prod P) :=
      integrable_of_bdd (hHm.comp (measurable_fst.prodMk (measurable_snd.prodMk
        measurable_const))) fun p => hHb _
    rcases le_or_gt (1 / 2 : ℝ) t with ht | ht
    · -- integrate first in `x`, with coefficient `t ≥ 1/2`
      rw [integral_integral_swap hint2]
      have hb : ∀ y : K, ∫ x, H (x, y, t) ∂P ≤ 2 ^ n * ∫ z, G z ∂P := by
        intro y
        have h1 := integral_unifK_affine_le hK hKc hGc hG0 y.2 (s := t) (by linarith) t.2.2
        have heq : ∀ x : K, H (x, y, t) = G ((1 - (t : ℝ)) • (y : EuclideanSpace ℝ ι) +
            (t : ℝ) • (x : EuclideanSpace ℝ ι)) := by
          intro x; simp only [hH]; congr 1; module
        simp_rw [heq]
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ hGP)
        rw [← inv_pow]
        exact pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) (by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith) n
      calc ∫ y, ∫ x, H (x, y, t) ∂P ∂P ≤ ∫ y, 2 ^ n * ∫ z, G z ∂P ∂P := by
            refine integral_mono ?_ (integrable_const _) hb
            exact integrable_of_bdd ((hHm.comp ((measurable_snd.prodMk (measurable_fst.prodMk
              measurable_const)))).stronglyMeasurable.integral_prod_right'.measurable)
              fun y => abs_integral_le_of_bdd P fun x => hHb _
        _ = 2 ^ n * ∫ z, G z ∂P := by simp
    · -- integrate first in `y`, with coefficient `1 - t > 1/2`
      have hb : ∀ x : K, ∫ y, H (x, y, t) ∂P ≤ 2 ^ n * ∫ z, G z ∂P := by
        intro x
        have h1 := integral_unifK_affine_le hK hKc hGc hG0 x.2 (s := 1 - t) (by linarith)
          (by linarith [t.2.1])
        have heq : ∀ y : K, H (x, y, t) = G ((1 - (1 - (t : ℝ))) • (x : EuclideanSpace ℝ ι) +
            (1 - (t : ℝ)) • (y : EuclideanSpace ℝ ι)) := by
          intro y; simp only [hH]; congr 1; module
        simp_rw [heq]
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ hGP)
        rw [← inv_pow]
        exact pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) (by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith) n
      calc ∫ x, ∫ y, H (x, y, t) ∂P ∂P ≤ ∫ x, 2 ^ n * ∫ z, G z ∂P ∂P := by
            refine integral_mono ?_ (integrable_const _) hb
            exact integrable_of_bdd ((hHm.comp ((measurable_fst.prodMk (measurable_snd.prodMk
              measurable_const)))).stronglyMeasurable.integral_prod_right'.measurable)
              fun y => abs_integral_le_of_bdd P fun x => hHb _
        _ = 2 ^ n * ∫ z, G z ∂P := by simp
  -- assemble
  have hF'm : Measurable fun z : K => f z := (hfc.comp continuous_subtype_val).measurable
  have hF'b : ∀ z : K, |f z| ≤ Cf := fun z => by simpa using hCf z z.2
  have step1 := cvar_le_double P hF'm hF'b
  have step2 : ∫ x, ∫ y, (f x - f y) ^ 2 ∂P ∂P ≤
      ∫ x, ∫ y, D ^ 2 * ∫ t, H (x, y, t) ∂ν01 ∂P ∂P := by
    have hbd2 : ∀ x y : K, |((f x - f y) ^ 2 : ℝ)| ≤ (Cf + Cf) ^ 2 := fun x y => by
      simpa using abs_sq_sub_le (c := 0)
        ((abs_sub _ _).trans (add_le_add (hF'b x) (hF'b y)))
    have hm2 : Measurable fun p : K × K => ((f p.1 - f p.2) ^ 2 : ℝ) :=
      ((hF'm.comp measurable_fst).sub (hF'm.comp measurable_snd)).pow_const 2
    have hmH : Measurable fun p : (K × K) × I01 => H (p.1.1, p.1.2, p.2) :=
      hHm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    have hmI : Measurable fun p : K × K => D ^ 2 * ∫ t, H (p.1, p.2, t) ∂ν01 :=
      measurable_const.mul hmH.stronglyMeasurable.integral_prod_right'.measurable
    have hbI : ∀ p : K × K, |D ^ 2 * ∫ t, H (p.1, p.2, t) ∂ν01| ≤ D ^ 2 * CG := fun p => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg D)]
      exact mul_le_mul_of_nonneg_left (abs_integral_le_of_bdd ν01 fun t => hHb _) (sq_nonneg D)
    refine integral_mono ?_ ?_ fun x => ?_
    · exact integrable_of_bdd hm2.stronglyMeasurable.integral_prod_right'.measurable
        fun x => abs_integral_le_of_bdd P fun y => hbd2 x y
    · exact integrable_of_bdd hmI.stronglyMeasurable.integral_prod_right'.measurable
        fun x => abs_integral_le_of_bdd P fun y => hbI (x, y)
    · have hA : Measurable fun y : K => ((f x - f y) ^ 2 : ℝ) :=
        (measurable_const.sub hF'm).pow_const 2
      have hHx : Measurable fun p : K × I01 => H (x, p.1, p.2) :=
        hHm.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
      have hB : Measurable fun y : K => D ^ 2 * ∫ t, H (x, y, t) ∂ν01 :=
        hHx.stronglyMeasurable.integral_prod_right'.measurable.const_mul _
      exact integral_mono (integrable_of_bdd hA fun y => hbd2 x y)
        (integrable_of_bdd hB fun y => hbI (x, y)) fun y => hsegb x y
  have step3 : ∫ x, ∫ y, D ^ 2 * ∫ t, H (x, y, t) ∂ν01 ∂P ∂P ≤
      D ^ 2 * (2 ^ n * ∫ z, G z ∂P) := by
    simp_rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg D)
    -- swap the `t` integral outward
    have hsw1 : ∀ x : K, ∫ y, ∫ t, H (x, y, t) ∂ν01 ∂P = ∫ t, ∫ y, H (x, y, t) ∂P ∂ν01 := by
      intro x
      refine integral_integral_swap (integrable_of_bdd ?_ fun p => hHb _)
      exact hHm.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
    simp_rw [hsw1]
    have hsw2 : ∫ x, ∫ t, ∫ y, H (x, y, t) ∂P ∂ν01 ∂P = ∫ t, ∫ x, ∫ y, H (x, y, t) ∂P ∂P ∂ν01 := by
      refine integral_integral_swap (integrable_of_bdd ?_ fun p => abs_integral_le_of_bdd P
        fun y => hHb _)
      exact (hHm.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk
        measurable_fst.snd))).stronglyMeasurable.integral_prod_right'.measurable
    rw [hsw2]
    calc ∫ t, ∫ x, ∫ y, H (x, y, t) ∂P ∂P ∂ν01 ≤ ∫ t, 2 ^ n * ∫ z, G z ∂P ∂ν01 := by
          refine integral_mono ?_ (integrable_const _) hfix
          refine integrable_of_bdd ?_ fun t => abs_integral_le_of_bdd P fun x =>
            abs_integral_le_of_bdd P fun y => hHb _
          have hm3 : Measurable fun q : (I01 × K) × K => H (q.1.2, q.2, q.1.1) :=
            hHm.comp (measurable_fst.snd.prodMk (measurable_snd.prodMk measurable_fst.fst))
          have hm4 : Measurable fun q : I01 × K => ∫ y, H (q.2, y, q.1) ∂P :=
            hm3.stronglyMeasurable.integral_prod_right'.measurable
          exact hm4.stronglyMeasurable.integral_prod_right'.measurable
      _ = 2 ^ n * ∫ z, G z ∂P := by simp
  have hmain : cvar P (fun z : K => f z) ≤ 2 ^ n * D ^ 2 * ∫ z, G z ∂P := by
    have := step1.trans (step2.trans step3)
    linarith
  -- translate back to set integrals over `K`
  have hmean : ⨍ y in K, f y = ∫ z, f z ∂P := by
    rw [setAverage_eq, integral_unifK hKm, smul_eq_mul]
  have hL : ∫ x in K, (f x - ⨍ y in K, f y) ^ 2 = volume.real K * cvar P (fun z : K => f z) := by
    rw [cvar, hmean, integral_unifK hKm (fun x => (f x - ∫ z, f z ∂P) ^ 2), ← mul_assoc,
      mul_inv_cancel₀ hV.ne', one_mul]
  have hR : ∫ x in K, ‖gradient f x‖ ^ 2 = volume.real K * ∫ z, G z ∂P := by
    rw [integral_unifK hKm G, ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
    simp only [hG, norm_gradient_eq]
  rw [hL, hR]
  calc volume.real K * cvar P (fun z : K => f z)
      ≤ volume.real K * (2 ^ n * D ^ 2 * ∫ z, G z ∂P) := mul_le_mul_of_nonneg_left hmain hV.le
    _ = 2 ^ n * D ^ 2 * (volume.real K * ∫ z, G z ∂P) := by ring

end ConvexSet

/-- **Poincaré inequality on a ball**: for `B = closedBall c R`, `R > 0`,
`∫_B (f - ⨍_B f)² ≤ 2^(card ι + 2) R² ∫_B ‖∇f‖²`. -/
theorem ball_poincare (c : EuclideanSpace ℝ ι) {R : ℝ} (hR : 0 < R)
    (f : EuclideanSpace ℝ ι → ℝ) (hf : ContDiff ℝ 1 f) :
    ∫ x in closedBall c R, (f x - ⨍ y in closedBall c R, f y) ^ 2 ≤
      2 ^ (Fintype.card ι + 2) * R ^ 2 * ∫ x in closedBall c R, ‖gradient f x‖ ^ 2 := by
  have hD : ∀ x ∈ closedBall c R, ∀ y ∈ closedBall c R, ‖x - y‖ ≤ 2 * R := by
    intro x hx y hy
    rw [mem_closedBall, dist_eq_norm] at hx hy
    calc ‖x - y‖ = ‖(x - c) - (y - c)‖ := by congr 1; abel
      _ ≤ ‖x - c‖ + ‖y - c‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith
  have h := convex_poincare (isCompact_closedBall c R) (convex_closedBall c R)
    (measure_closedBall_pos volume c hR).ne' hD f hf
  calc _ ≤ _ := h
    _ = 2 ^ (Fintype.card ι + 2) * R ^ 2 * ∫ x in closedBall c R, ‖gradient f x‖ ^ 2 := by
      ring

lemma ball_ae_eq_closedBall (c : EuclideanSpace ℝ ι) {R : ℝ} (hR : 0 < R) :
    ball c R =ᵐ[volume] closedBall c R := by
  refine ae_eq_of_subset_of_measure_ge ball_subset_closedBall ?_ measurableSet_ball.nullMeasurableSet
    measure_closedBall_lt_top.ne
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : closedBall c R = ball c R := by
      ext x
      have : x = c := Subsingleton.elim _ _
      simp [this, hR, hR.le]
    rw [this]
  · exact (Measure.addHaar_closedBall_eq_addHaar_ball volume c R).le

/-- **Poincaré inequality on an open ball** `B = ball c R`, `R > 0`:
`∫_B (f - ⨍_B f)² ≤ 2^(card ι + 2) R² ∫_B ‖∇f‖²`. -/
theorem ball_poincare_open (c : EuclideanSpace ℝ ι) {R : ℝ} (hR : 0 < R)
    (f : EuclideanSpace ℝ ι → ℝ) (hf : ContDiff ℝ 1 f) :
    ∫ x in ball c R, (f x - ⨍ y in ball c R, f y) ^ 2 ≤
      2 ^ (Fintype.card ι + 2) * R ^ 2 * ∫ x in ball c R, ‖gradient f x‖ ^ 2 := by
  rw [Measure.restrict_congr_set (ball_ae_eq_closedBall c hR)]
  exact ball_poincare c hR f hf

end RieszPoincare.Providers.CubePoincare
