module

public import RieszPoincare.Providers.BulkCube.Kernel
public import RieszPoincare.Providers.Planar.OrderedDisplacement
public import RieszPoincare.Providers.Misc.BallPoincare.Convex

@[expose] public section

/-!
# Segment estimate and weight comparison along the displacement
(nodes `lem:periodic-bulk-cube#ordered-displacement`, `#segment-estimate`; App. A, L4670–L4698)

* `kern_pair_order`: the prescribed coordinate orders give `γ |z_a| ≤ (v_i - v_j)_a z_a`
  for `z = x_i - x_j` (L4672–L4678).
* `interaction_segment_le`: along `X_t = (1-t)X + tV`, `0 ≤ t ≤ 1/2`,
  `H(X_t) ≤ H(X) + D n² (γ/2)^{-s}` (L4679–L4689), via `Planar.ordered_displacement_pair`.
* `segment_sq_le`: `|f(X) - f(X_{1/2})|² ≤ ½ |V - X|² ∫₀^{1/2} |∇f(X_t)|² dt` (L4693–L4698).
-/

set_option autoImplicit false

open MeasureTheory Set

namespace RieszPoincare.Providers.BulkCube

variable {n d : ℕ}

lemma particle_sub (X Y : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    particle (X - Y) i = particle X i - particle Y i := rfl

lemma particle_segment (X V : EuclideanSpace ℝ (Fin n × Fin d)) (t : ℝ) (i : Fin n) :
    particle ((1 - t) • X + t • V) i = (1 - t) • particle X i + t • particle V i := rfl

/-- The prescribed coordinate orders (L4672–L4678). -/
lemma kern_pair_order {X V : EuclideanSpace ℝ (Fin n × Fin d)} (h : kern X V ≠ 0)
    {i j : Fin n} (hij : i ≠ j) (a : Fin d) :
    gam n * |(particle X i - particle X j) a| ≤
      (particle V i - particle V j) a * (particle X i - particle X j) a := by
  obtain ⟨_, hord⟩ := kern_ne_zero_props h
  have hγ := gam_pos n
  simp only [PiLp.sub_apply, particle_apply]
  rcases lexBefore_total X a hij with hl | hl
  · have h1 := hord a i j hl
    have h2 := lexBefore_le X a hl
    rw [abs_of_nonpos (by linarith)]
    nlinarith
  · have h1 := hord a j i hl
    have h2 := lexBefore_le X a hl
    rw [abs_of_nonneg (by linarith)]
    nlinarith

/-- One pair: `|z_t|^{-s} ≤ |z|^{-s} + (γ/2)^{-s}` (L4679–L4686). -/
lemma pair_rpow_segment_le {X V : EuclideanSpace ℝ (Fin n × Fin d)} (h : kern X V ≠ 0)
    {i j : Fin n} (hij : i ≠ j) (hne : particle X i ≠ particle X j) {s : ℝ} (hs : 0 < s)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ‖particle ((1 - t) • X + t • V) i - particle ((1 - t) • X + t • V) j‖ ^ (-s) ≤
      ‖particle X i - particle X j‖ ^ (-s) + (gam n / 2) ^ (-s) := by
  set z := particle X i - particle X j
  set w := particle V i - particle V j
  have hz : z ≠ 0 := sub_ne_zero.2 hne
  have heq : particle ((1 - t) • X + t • V) i - particle ((1 - t) • X + t • V) j =
      (1 - t) • z + t • w := by
    rw [particle_segment, particle_segment]; simp only [z, w, smul_sub]; abel
  rw [heq]
  have hγ := gam_pos n
  obtain ⟨hA, hB⟩ := Planar.ordered_displacement_pair (gam n) hγ.le z w
    (fun a => kern_pair_order h hij a) hz t ht0 ht1
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hns : -s ≤ 0 := by linarith
  have h0 : 0 ≤ ‖z‖ ^ (-s) := Real.rpow_nonneg (norm_nonneg _) _
  have h1 : 0 ≤ (gam n / 2) ^ (-s) := Real.rpow_nonneg (by linarith) _
  rcases le_or_gt ‖z‖ (gam n) with hle | hlt
  · have := Real.rpow_le_rpow_of_nonpos hzpos (hA hle) hns
    linarith
  · have := Real.rpow_le_rpow_of_nonpos (by linarith) (hB hlt) hns
    linarith

/-- **Weight comparison** `H(X_t) ≤ H(X) + D n² (γ/2)^{-s}` for a collision-free `X`, a target
`V` of the kernel and `0 ≤ t ≤ 1/2` (L4686–L4689). -/
lemma interaction_segment_le {X V : EuclideanSpace ℝ (Fin n × Fin d)} (hk : kern X V ≠ 0)
    (hX : ∀ i j : Fin n, i ≠ j → particle X i ≠ particle X j) {A D s : ℝ} (hA : 0 ≤ A)
    (hAD : A ≤ D) (hs : 0 < s) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    rieszInteraction A s ((1 - t) • X + t • V) ≤
      rieszInteraction A s X + D * n ^ 2 * (gam n / 2) ^ (-s) := by
  set K := (gam n / 2) ^ (-s)
  have hK : 0 ≤ K := Real.rpow_nonneg (by linarith [gam_pos n]) _
  unfold rieszInteraction
  have hsum : (∑ i : Fin n, ∑ j : Fin n, if i < j then
        ‖particle ((1 - t) • X + t • V) i - particle ((1 - t) • X + t • V) j‖ ^ (-s) else 0) ≤
      (∑ i : Fin n, ∑ j : Fin n, if i < j then ‖particle X i - particle X j‖ ^ (-s) else 0) +
        n ^ 2 * K := by
    have hpt : ∀ i j : Fin n, (if i < j then
        ‖particle ((1 - t) • X + t • V) i - particle ((1 - t) • X + t • V) j‖ ^ (-s) else 0) ≤
        (if i < j then ‖particle X i - particle X j‖ ^ (-s) else 0) + K := by
      intro i j
      split_ifs with hij
      · exact pair_rpow_segment_le hk hij.ne (hX i j hij.ne) hs ht0 ht1
      · simpa using hK
    calc _ ≤ ∑ i : Fin n, ∑ j : Fin n,
          ((if i < j then ‖particle X i - particle X j‖ ^ (-s) else 0) + K) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
  have hS0 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      (if i < j then ‖particle X i - particle X j‖ ^ (-s) else 0) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact Real.rpow_nonneg (norm_nonneg _) _
      · exact le_rfl
  have hnK : 0 ≤ (n : ℝ) ^ 2 * K := by positivity
  calc A * _ ≤ A * ((∑ i : Fin n, ∑ j : Fin n,
          if i < j then ‖particle X i - particle X j‖ ^ (-s) else 0) + n ^ 2 * K) :=
        mul_le_mul_of_nonneg_left hsum hA
    _ ≤ _ := by nlinarith

/-- `(∫₀^b g)² ≤ b ∫₀^b g²` (Cauchy–Schwarz). -/
lemma sq_intervalIntegral_le {g : ℝ → ℝ} (hg : Continuous g) {b : ℝ} (hb : 0 ≤ b) :
    (∫ t in (0 : ℝ)..b, g t) ^ 2 ≤ b * ∫ t in (0 : ℝ)..b, g t ^ 2 := by
  set m := ∫ t in (0 : ℝ)..b, g t
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..b, (b * g t - m) ^ 2 :=
    intervalIntegral.integral_nonneg hb fun t _ => sq_nonneg _
  have hexp : ∫ t in (0 : ℝ)..b, (b * g t - m) ^ 2 =
      b ^ 2 * (∫ t in (0 : ℝ)..b, g t ^ 2) - 2 * b * m * m + m ^ 2 * b := by
    have e : ∀ t, (b * g t - m) ^ 2 = (b ^ 2 * g t ^ 2 - 2 * b * m * g t) + m ^ 2 := by
      intro t; ring
    simp_rw [e]
    have i1 : IntervalIntegrable (fun t => b ^ 2 * g t ^ 2) volume 0 b :=
      (continuous_const.mul (hg.pow 2)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => 2 * b * m * g t) volume 0 b :=
      (continuous_const.mul hg).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const,
      intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, m]
    ring
  rw [hexp] at hnn
  rcases hb.eq_or_lt with h0 | hpos
  · subst h0; simp [m]
  · have : b * m ^ 2 ≤ b * (b * ∫ t in (0 : ℝ)..b, g t ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left this hpos

/-- **Segment estimate** (L4693–L4698): with `X_t = (1-t)X + tV`,
`|f(X) - f(X_{1/2})|² ≤ ½ |V - X|² ∫₀^{1/2} |∇f(X_t)|² dt`. -/
lemma segment_sq_le {ι : Type*} [Fintype ι] (f : EuclideanSpace ℝ ι → ℝ) (hf : ContDiff ℝ 1 f)
    (X V : EuclideanSpace ℝ ι) :
    (f X - f ((1 - 1 / 2 : ℝ) • X + (1 / 2 : ℝ) • V)) ^ 2 ≤
      1 / 2 * ‖V - X‖ ^ 2 *
        ∫ t in (0 : ℝ)..(1 / 2), ‖gradient f ((1 - t) • X + t • V)‖ ^ 2 := by
  have hdf : ∀ z, HasFDerivAt f (fderiv ℝ f z) z :=
    fun z => (hf.differentiable (by norm_num) z).hasFDerivAt
  have hcf' : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  set v := V - X
  have hpath : ∀ t : ℝ, (1 - t) • X + t • V = X + t • v := by
    intro t; simp only [v, smul_sub]; module
  set γ' : ℝ → ℝ := fun t => fderiv ℝ f (X + t • v) v
  have hγ : ∀ t, HasDerivAt (fun t : ℝ => f (X + t • v)) (γ' t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => X + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add X
    exact (hdf _).comp_hasDerivAt t h1
  have hγc : Continuous γ' :=
    (hcf'.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const
  have hftc : f (X + (1 / 2 : ℝ) • v) - f X = ∫ t in (0 : ℝ)..(1 / 2), γ' t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hγ t)
      (hγc.intervalIntegrable _ _)]
    simp
  have hG : Continuous fun t : ℝ => ‖fderiv ℝ f (X + t • v)‖ ^ 2 :=
    ((hcf'.comp (continuous_const.add (continuous_id.smul continuous_const))).norm).pow 2
  rw [hpath, sub_sq', show (f X) ^ 2 + f (X + (1 / 2 : ℝ) • v) ^ 2 -
      2 * f X * f (X + (1 / 2 : ℝ) • v) = (f (X + (1 / 2 : ℝ) • v) - f X) ^ 2 by ring, hftc]
  simp_rw [hpath, CubePoincare.norm_gradient_eq]
  refine (sq_intervalIntegral_le hγc (by norm_num)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by norm_num) ((hγc.pow 2).intervalIntegrable _ _)
    ((continuous_const.mul hG).intervalIntegrable _ _) fun t _ => ?_
  have h1 : |γ' t| ≤ ‖fderiv ℝ f (X + t • v)‖ * ‖v‖ :=
    (Real.norm_eq_abs _).symm.le.trans (ContinuousLinearMap.le_opNorm _ _)
  calc γ' t ^ 2 = |γ' t| ^ 2 := (sq_abs _).symm
    _ ≤ (‖fderiv ℝ f (X + t • v)‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = ‖v‖ ^ 2 * ‖fderiv ℝ f (X + t • v)‖ ^ 2 := by ring

end RieszPoincare.Providers.BulkCube
