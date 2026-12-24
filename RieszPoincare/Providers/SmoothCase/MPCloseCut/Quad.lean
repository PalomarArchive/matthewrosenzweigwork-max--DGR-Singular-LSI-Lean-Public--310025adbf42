module

public import RieszPoincare.Providers.SmoothCase.MPCloseCut.Family

@[expose] public section

set_option autoImplicit false

/-!
# The three estimates behind `eq:close` (source §2.5, L1080–L1104)

For the localized family `v = |k|^{-(d+ξ)/2} h φ(2πk·x) P_k e_a` and `y = x - z`:

* `quad_le` — the increment `v(x) - v(y) = (α_v + ε_v) P_k e_a` splits into the complete
  homogeneous increment multiplied by `h(x)` (`α_v`) and the variation of the amplitude
  (`ε_v`); with `(α+ε)² ≤ α² + η α² + (1+η⁻¹) ε²` against `|B(u,u)| ≤ M|u|²`,
  `∑_v B(Δv, Δv) ≤ h(x)² ∑_{|k|≥R} S_{w_k}(z) : B + M(η ∑α² + (1+η⁻¹) ∑ε²)`, with
  `∑ α² ≤ 4d h(x)² ∑ w_k(1 - cos 2πk·z)` and `∑ ε² ≤ 2d (h(x)-h(y))² ∑ w_k`;
* `high_eq_sub_low`, `abs_low_le` — the retained frequencies are the complete family minus the
  omitted ones `|k| < R`, whose contribution is `≤ 4π² d M |z|² ∑_{|k|<R} w_k |k|²`;
* `norm_accel_sub_le` — `|W(x) - W(y)| ≤ d |F(x) - F(y)| ∑_{|k|≥R} w_k`, `F = h∇h`
  (since `W = ∑_v (v·∇)v = ∑_k w_k ∑_a F(P_k e_a) P_k e_a`).
-/

open Real Finset
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.SmoothCase.MPCloseCut

open RieszPoincareDraft RieszPoincare.Providers.TorusPair
open RieszPoincare.Providers.SmoothCase.MiddleCore RieszPoincare.Providers.SmoothCase.MidFreq

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

lemma freqVec_high_ne_zero {R : ℝ} (hR : 1 ≤ R) (k : HighFreq d R) : freqVec k.1 ≠ 0 := by
  intro h
  have := k.2
  rw [h, norm_zero] at this
  linarith

lemma norm_projPerp_single_le (k : E d) (a : Fin d) :
    ‖projPerp k (EuclideanSpace.single a (1 : ℝ))‖ ≤ 1 := by
  refine ((projPerp k).le_opNorm _).trans ?_
  rw [EuclideanSpace.norm_single, norm_one, mul_one]
  exact norm_projPerp_le _

lemma abs_bilin_projPerp_le (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) {M : ℝ}
    (hB : ∀ u, |B u u| ≤ M * ‖u‖ ^ 2) (hM : 0 ≤ M) (k : E d) (a : Fin d) :
    |B (projPerp k (EuclideanSpace.single a 1)) (projPerp k (EuclideanSpace.single a 1))| ≤ M := by
  refine (hB _).trans (mul_le_of_le_one_right hM ?_)
  exact pow_le_one₀ (norm_nonneg _) (norm_projPerp_single_le k a)

lemma HL_sub_abs_le_one (j : ℕ) (c : UnitAddTorus (Fin d)) (x y : E d) :
    |HL d j c x - HL d j c y| ≤ 1 := by
  have := HL_nonneg j c x; have := HL_nonneg j c y
  have := HL_le_one j c x; have := HL_le_one j c y
  rw [abs_le]; constructor <;> linarith

/-! ### The increment -/

/-- The complete homogeneous increment times `h(x)`. -/
noncomputable def alphaL (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (v : LocIdx d R)
    (x z : E d) : ℝ :=
  HL d j c x * lamK d ξ v.1.1 *
    (trigF v.2.2 (2 * π * ⟪freqVec v.1.1, x⟫) - trigF v.2.2 (2 * π * ⟪freqVec v.1.1, x - z⟫))

/-- The variation of the amplitude. -/
noncomputable def epsL (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (v : LocIdx d R)
    (x z : E d) : ℝ :=
  (HL d j c x - HL d j c (x - z)) * lamK d ξ v.1.1 * trigF v.2.2 (2 * π * ⟪freqVec v.1.1, x - z⟫)

lemma incr_eq (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (v : LocIdx d R) (x z : E d) :
    locField d j c ξ R v (torusProj d x) - locField d j c ξ R v (torusProj d (x - z)) =
      (alphaL j c ξ v x z + epsL j c ξ v x z) • wv v := by
  rw [locField_lift, locField_lift, ← sub_smul]
  congr 1
  unfold phiL alphaL epsL
  ring

lemma quad_incr (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (v : LocIdx d R) (x z : E d)
    (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) :
    B (locField d j c ξ R v (torusProj d x) - locField d j c ξ R v (torusProj d (x - z)))
        (locField d j c ξ R v (torusProj d x) - locField d j c ξ R v (torusProj d (x - z))) =
      (alphaL j c ξ v x z + epsL j c ξ v x z) ^ 2 * B (wv v) (wv v) := by
  rw [incr_eq]
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma angle_sub (k x z : E d) :
    2 * π * ⟪k, x⟫ - 2 * π * ⟪k, x - z⟫ = 2 * π * ⟪k, z⟫ := by
  rw [inner_sub_right]; ring

lemma alphaL_sq_le (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (v : LocIdx d R)
    (x z : E d) :
    alphaL j c ξ v x z ^ 2 ≤ (HL d j c x ^ 2 * 2) *
      (rieszWeight d ξ v.1.1 * (1 - Real.cos (2 * π * ⟪freqVec v.1.1, z⟫))) := by
  have h := trig_sq_le v.2.2 (2 * π * ⟪freqVec v.1.1, x⟫) (2 * π * ⟪freqVec v.1.1, x - z⟫)
  rw [angle_sub] at h
  have e : alphaL j c ξ v x z ^ 2 = (HL d j c x ^ 2 * rieszWeight d ξ v.1.1) *
      (trigF v.2.2 (2 * π * ⟪freqVec v.1.1, x⟫) -
        trigF v.2.2 (2 * π * ⟪freqVec v.1.1, x - z⟫)) ^ 2 := by
    unfold alphaL; rw [← lamK_sq]; ring
  rw [e]
  have := rieszWeight_nonneg ξ v.1.1
  calc _ ≤ (HL d j c x ^ 2 * rieszWeight d ξ v.1.1) *
        (2 * (1 - Real.cos (2 * π * ⟪freqVec v.1.1, z⟫))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

lemma alphaL_sq_le4 (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (v : LocIdx d R)
    (x z : E d) : alphaL j c ξ v x z ^ 2 ≤ 4 * rieszWeight d ξ v.1.1 := by
  refine (alphaL_sq_le j c ξ v x z).trans ?_
  have h1 : HL d j c x ^ 2 ≤ 1 := pow_le_one₀ (HL_nonneg j c x) (HL_le_one j c x)
  have h2 := Real.neg_one_le_cos (2 * π * ⟪freqVec v.1.1, z⟫)
  have h3 := one_sub_cos_nonneg (2 * π * ⟪freqVec v.1.1, z⟫)
  have hw := rieszWeight_nonneg ξ v.1.1
  have h4 : 0 ≤ HL d j c x ^ 2 := sq_nonneg _
  have h5 : rieszWeight d ξ v.1.1 * (1 - Real.cos (2 * π * ⟪freqVec v.1.1, z⟫)) ≤
      2 * rieszWeight d ξ v.1.1 := by nlinarith
  have h6 : 0 ≤ rieszWeight d ξ v.1.1 * (1 - Real.cos (2 * π * ⟪freqVec v.1.1, z⟫)) :=
    mul_nonneg hw h3
  nlinarith

lemma epsL_sq_le (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (v : LocIdx d R)
    (x z : E d) :
    epsL j c ξ v x z ^ 2 ≤ (HL d j c x - HL d j c (x - z)) ^ 2 * rieszWeight d ξ v.1.1 := by
  have e : epsL j c ξ v x z ^ 2 = ((HL d j c x - HL d j c (x - z)) ^ 2 * rieszWeight d ξ v.1.1) *
      trigF v.2.2 (2 * π * ⟪freqVec v.1.1, x - z⟫) ^ 2 := by
    unfold epsL; rw [← lamK_sq]; ring
  rw [e]
  have := rieszWeight_nonneg ξ v.1.1
  exact mul_le_of_le_one_right (by positivity) (trigF_sq_le_one _ _)

lemma epsL_sq_le1 (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (v : LocIdx d R)
    (x z : E d) : epsL j c ξ v x z ^ 2 ≤ 1 * rieszWeight d ξ v.1.1 := by
  refine (epsL_sq_le j c ξ v x z).trans (mul_le_mul_of_nonneg_right ?_ (rieszWeight_nonneg ξ _))
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (HL_sub_abs_le_one j c _ _)

/-- `(α+ε)² b ≤ α² b + M(η α² + (1 + η⁻¹) ε²)` for `|b| ≤ M`. -/
lemma quad_split (α ε bb M η : ℝ) (hb : |bb| ≤ M) (hη : 0 < η) :
    (α + ε) ^ 2 * bb ≤ α ^ 2 * bb + M * (η * α ^ 2 + (1 + η⁻¹) * ε ^ 2) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hb
  have key : η * |α| ^ 2 + η⁻¹ * |ε| ^ 2 - 2 * |α| * |ε| = η⁻¹ * (η * |α| - |ε|) ^ 2 := by
    field_simp
    ring
  have h1 : 2 * |α| * |ε| ≤ η * α ^ 2 + η⁻¹ * ε ^ 2 := by
    have : 0 ≤ η⁻¹ * (η * |α| - |ε|) ^ 2 := by positivity
    rw [sq_abs, sq_abs] at key
    linarith
  have h2 : |2 * α * ε + ε ^ 2| ≤ 2 * |α| * |ε| + ε ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg ε)]
  have h3 : (2 * α * ε + ε ^ 2) * bb ≤ (η * α ^ 2 + (1 + η⁻¹) * ε ^ 2) * M := by
    calc (2 * α * ε + ε ^ 2) * bb ≤ |(2 * α * ε + ε ^ 2) * bb| := le_abs_self _
      _ = |2 * α * ε + ε ^ 2| * |bb| := abs_mul _ _
      _ ≤ (2 * |α| * |ε| + ε ^ 2) * M := mul_le_mul h2 hb (abs_nonneg _) (by positivity)
      _ ≤ (η * α ^ 2 + η⁻¹ * ε ^ 2 + ε ^ 2) * M := by gcongr
      _ = _ := by ring
  have e : (α + ε) ^ 2 * bb = α ^ 2 * bb + (2 * α * ε + ε ^ 2) * bb := by ring
  rw [e]
  linarith

/-- Fibre of the main term: `∑_{a,b} α² B(P_k e_a, P_k e_a) = h(x)² S_{w_k}(z) : B`. -/
lemma fiber_main {R : ℝ} (hR : 1 ≤ R) (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) (x z : E d)
    (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) (k : HighFreq d R) :
    ∑ p : Fin d × Bool, alphaL j c ξ ((k, p) : LocIdx d R) x z ^ 2 *
        B (wv ((k, p) : LocIdx d R)) (wv ((k, p) : LocIdx d R)) =
      HL d j c x ^ 2 * hessPair (covTerm (rieszWeight d ξ) z k.1) B := by
  rw [Fintype.sum_prod_type, hessPair_covTerm (freqVec_high_ne_zero hR k), Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool]
  simp only [alphaL, wv]
  have h := trig_pair (2 * π * ⟪freqVec k.1, x⟫) (2 * π * ⟪freqVec k.1, x - z⟫)
  rw [angle_sub] at h
  have hl := lamK_sq ξ k.1
  linear_combination (HL d j c x ^ 2 * lamK d ξ k.1 ^ 2 *
      B (projPerp (freqVec k.1) (EuclideanSpace.single a 1))
        (projPerp (freqVec k.1) (EuclideanSpace.single a 1))) * h +
    (HL d j c x ^ 2 * (2 * (1 - Real.cos (2 * π * ⟪freqVec k.1, z⟫))) *
      B (projPerp (freqVec k.1) (EuclideanSpace.single a 1))
        (projPerp (freqVec k.1) (EuclideanSpace.single a 1))) * hl

/-- **Quadratic term** of `eq:close`. -/
theorem quad_le (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {R : ℝ} (hR : 1 ≤ R) (j : ℕ)
    (c : UnitAddTorus (Fin d)) (x z : E d) (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ u, |B u u| ≤ M * ‖u‖ ^ 2) {η : ℝ} (hη : 0 < η) :
    ∑' v : LocIdx d R,
        B (locField d j c ξ R v (torusProj d x) - locField d j c ξ R v (torusProj d (x - z)))
          (locField d j c ξ R v (torusProj d x) - locField d j c ξ R v (torusProj d (x - z))) ≤
      HL d j c x ^ 2 * ∑' k : HighFreq d R, hessPair (covTerm (rieszWeight d ξ) z k.1) B +
      M * (η * (4 * d * HL d j c x ^ 2 * ∑' k : HighFreq d R,
          rieszWeight d ξ k.1 * (1 - Real.cos (2 * π * ⟪freqVec k.1, z⟫))) +
        (1 + η⁻¹) * (2 * d * (HL d j c x - HL d j c (x - z)) ^ 2 *
          ∑' k : HighFreq d R, rieszWeight d ξ k.1)) := by
  simp only [quad_incr]
  set α : LocIdx d R → ℝ := fun v => alphaL j c ξ v x z with hα
  set ε : LocIdx d R → ℝ := fun v => epsL j c ξ v x z with hε
  set bb : LocIdx d R → ℝ := fun v => B (wv v) (wv v) with hbbdef
  have hbb : ∀ v, |bb v| ≤ M := fun v => abs_bilin_projPerp_le B hB hM _ _
  have hα4 : ∀ v, α v ^ 2 ≤ 4 * rieszWeight d ξ v.1.1 := fun v => alphaL_sq_le4 j c ξ v x z
  have hε1 : ∀ v, ε v ^ 2 ≤ 1 * rieszWeight d ξ v.1.1 := fun v => epsL_sq_le1 j c ξ v x z
  have hw : ∀ v : LocIdx d R, 0 ≤ rieszWeight d ξ v.1.1 := fun v => rieszWeight_nonneg ξ _
  have sα2 : Summable fun v => α v ^ 2 := summable_locIdx_of_le hd hξ _ 4 fun v => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hα4 v
  have sε2 : Summable fun v => ε v ^ 2 := summable_locIdx_of_le hd hξ _ 1 fun v => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hε1 v
  have sαb : Summable fun v => α v ^ 2 * bb v := summable_locIdx_of_le hd hξ _ (4 * M) fun v => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc α v ^ 2 * |bb v| ≤ (4 * rieszWeight d ξ v.1.1) * M :=
          mul_le_mul (hα4 v) (hbb v) (abs_nonneg _) (by have := hw v; positivity)
      _ = _ := by ring
  have s1 : Summable fun v => (α v + ε v) ^ 2 * bb v :=
    summable_locIdx_of_le hd hξ _ (10 * M) fun v => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have h2 : (α v + ε v) ^ 2 ≤ 10 * rieszWeight d ξ v.1.1 := by
        nlinarith [sq_nonneg (α v - ε v), hα4 v, hε1 v]
      calc (α v + ε v) ^ 2 * |bb v| ≤ (10 * rieszWeight d ξ v.1.1) * M :=
            mul_le_mul h2 (hbb v) (abs_nonneg _) (by have := hw v; positivity)
        _ = _ := by ring
  have s2 : Summable fun v => α v ^ 2 * bb v + M * (η * α v ^ 2 + (1 + η⁻¹) * ε v ^ 2) :=
    sαb.add (((sα2.mul_left η).add (sε2.mul_left _)).mul_left M)
  have hle := Summable.tsum_le_tsum (fun v => quad_split (α v) (ε v) (bb v) M η (hbb v) hη) s1 s2
  rw [sαb.tsum_add (((sα2.mul_left η).add (sε2.mul_left _)).mul_left M), tsum_mul_left,
    (sα2.mul_left η).tsum_add (sε2.mul_left _), tsum_mul_left, tsum_mul_left] at hle
  -- the main term
  have hmain : ∑' v, α v ^ 2 * bb v =
      HL d j c x ^ 2 * ∑' k : HighFreq d R, hessPair (covTerm (rieszWeight d ξ) z k.1) B := by
    rw [tsum_locIdx _ sαb, ← tsum_mul_left]
    congr 1
    funext k
    exact fiber_main hR j c ξ x z B k
  -- the α-sum
  have hA : ∑' v, α v ^ 2 ≤ 4 * d * HL d j c x ^ 2 * ∑' k : HighFreq d R,
      rieszWeight d ξ k.1 * (1 - Real.cos (2 * π * ⟪freqVec k.1, z⟫)) := by
    have hg : ∀ k : HighFreq d R, |(HL d j c x ^ 2 * 2) *
        (rieszWeight d ξ k.1 * (1 - Real.cos (2 * π * ⟪freqVec k.1, z⟫)))| ≤
        4 * rieszWeight d ξ k.1 := fun k => by
      have h1 : HL d j c x ^ 2 ≤ 1 := pow_le_one₀ (HL_nonneg j c x) (HL_le_one j c x)
      have h2 := Real.neg_one_le_cos (2 * π * ⟪freqVec k.1, z⟫)
      have h3 := one_sub_cos_nonneg (2 * π * ⟪freqVec k.1, z⟫)
      have hwk := rieszWeight_nonneg ξ k.1
      have h6 : 0 ≤ rieszWeight d ξ k.1 * (1 - Real.cos (2 * π * ⟪freqVec k.1, z⟫)) :=
        mul_nonneg hwk h3
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    have hsg : Summable fun v : LocIdx d R => (HL d j c x ^ 2 * 2) *
        (rieszWeight d ξ v.1.1 * (1 - Real.cos (2 * π * ⟪freqVec v.1.1, z⟫))) :=
      summable_locIdx_of_le hd hξ _ 4 fun v => by rw [Real.norm_eq_abs]; exact hg v.1
    calc ∑' v, α v ^ 2 ≤ ∑' v : LocIdx d R, (HL d j c x ^ 2 * 2) *
          (rieszWeight d ξ v.1.1 * (1 - Real.cos (2 * π * ⟪freqVec v.1.1, z⟫))) :=
          Summable.tsum_le_tsum (fun v => alphaL_sq_le j c ξ v x z) sα2 hsg
      _ = (2 * d) * ∑' k : HighFreq d R, (HL d j c x ^ 2 * 2) *
          (rieszWeight d ξ k.1 * (1 - Real.cos (2 * π * ⟪freqVec k.1, z⟫))) :=
          tsum_locIdx_const hd hξ (fun k => (HL d j c x ^ 2 * 2) *
            (rieszWeight d ξ k.1 * (1 - Real.cos (2 * π * ⟪freqVec k.1, z⟫)))) 4 hg
      _ = _ := by rw [tsum_mul_left]; ring
  -- the ε-sum
  have hE : ∑' v, ε v ^ 2 ≤ 2 * d * (HL d j c x - HL d j c (x - z)) ^ 2 *
      ∑' k : HighFreq d R, rieszWeight d ξ k.1 := by
    have hg : ∀ k : HighFreq d R, |(HL d j c x - HL d j c (x - z)) ^ 2 * rieszWeight d ξ k.1| ≤
        1 * rieszWeight d ξ k.1 := fun k => by
      have h1 : (HL d j c x - HL d j c (x - z)) ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (HL_sub_abs_le_one j c _ _)
      have hwk := rieszWeight_nonneg ξ k.1
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right h1 hwk
    have hsg : Summable fun v : LocIdx d R =>
        (HL d j c x - HL d j c (x - z)) ^ 2 * rieszWeight d ξ v.1.1 :=
      summable_locIdx_of_le hd hξ _ 1 fun v => by rw [Real.norm_eq_abs]; exact hg v.1
    calc ∑' v, ε v ^ 2 ≤ ∑' v : LocIdx d R,
          (HL d j c x - HL d j c (x - z)) ^ 2 * rieszWeight d ξ v.1.1 :=
          Summable.tsum_le_tsum (fun v => epsL_sq_le j c ξ v x z) sε2 hsg
      _ = (2 * d) * ∑' k : HighFreq d R,
          (HL d j c x - HL d j c (x - z)) ^ 2 * rieszWeight d ξ k.1 :=
          tsum_locIdx_const hd hξ (fun k =>
            (HL d j c x - HL d j c (x - z)) ^ 2 * rieszWeight d ξ k.1) 1 hg
      _ = _ := by rw [tsum_mul_left]; ring
  rw [hmain] at hle
  refine hle.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hM))
  exact add_le_add (mul_le_mul_of_nonneg_left hA hη.le)
    (mul_le_mul_of_nonneg_left hE (by positivity))

/-! ### Retained = complete − omitted frequencies -/

theorem high_eq_sub_low (hd : 2 ≤ d) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (R : ℝ) (z : E d)
    (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) :
    ∑' k : HighFreq d R, hessPair (covTerm (rieszWeight d ξ) z k.1) B =
      hessPair (covS (rieszWeight d ξ) z) B -
        ∑' k : ↥({k | R ≤ ‖freqVec k‖} : Set (Fin d → ℤ))ᶜ,
          hessPair (covTerm (rieszWeight d ξ) z k) B := by
  have hs := hasSum_hessPair_covTerm hd hξ0 hξ2 z B
  have h := hs.summable.tsum_subtype_add_tsum_subtype_compl {k | R ≤ ‖freqVec k‖}
  rw [hs.tsum_eq] at h
  have e : (∑' k : HighFreq d R, hessPair (covTerm (rieszWeight d ξ) z k.1) B) =
      ∑' k : ↥({k | R ≤ ‖freqVec k‖} : Set (Fin d → ℤ)),
        hessPair (covTerm (rieszWeight d ξ) z k) B := rfl
  rw [e]
  linarith

lemma abs_hessPair_covTerm_le (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ u, |B u u| ≤ M * ‖u‖ ^ 2) {ξ : ℝ} (z : E d) (k : Fin d → ℤ) :
    |hessPair (covTerm (rieszWeight d ξ) z k) B| ≤
      4 * π ^ 2 * d * M * ‖z‖ ^ 2 * (rieszWeight d ξ k * ‖freqVec k‖ ^ 2) := by
  have hw := rieszWeight_nonneg ξ k
  by_cases hk : freqVec k = 0
  · rw [covTerm, hessPair_smul, hk, inner_zero_left, mul_zero, Real.cos_zero, sub_self, mul_zero,
      zero_mul, abs_zero]
    positivity
  · rw [hessPair_covTerm hk, abs_mul]
    set θ := 2 * π * ⟪freqVec k, z⟫
    have hc : 1 - Real.cos θ ≤ 2 * π ^ 2 * (‖freqVec k‖ ^ 2 * ‖z‖ ^ 2) := by
      have h1 : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
      have h2 : ⟪freqVec k, z⟫ ^ 2 ≤ (‖freqVec k‖ * ‖z‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      have : θ ^ 2 / 2 = 2 * π ^ 2 * ⟪freqVec k, z⟫ ^ 2 := by simp only [θ]; ring
      rw [this] at h1
      nlinarith [Real.pi_pos]
    have hc0 := one_sub_cos_nonneg θ
    have hS : |∑ a, B (projPerp (freqVec k) (EuclideanSpace.single a 1))
        (projPerp (freqVec k) (EuclideanSpace.single a 1))| ≤ d * M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ a, |B (projPerp (freqVec k) (EuclideanSpace.single a 1))
            (projPerp (freqVec k) (EuclideanSpace.single a 1))| ≤ ∑ _a : Fin d, M :=
            Finset.sum_le_sum fun a _ => abs_bilin_projPerp_le B hB hM _ a
        _ = d * M := by simp
    rw [abs_of_nonneg (by positivity)]
    calc 2 * rieszWeight d ξ k * (1 - Real.cos θ) *
          |∑ a, B (projPerp (freqVec k) (EuclideanSpace.single a 1))
            (projPerp (freqVec k) (EuclideanSpace.single a 1))| ≤
        2 * rieszWeight d ξ k * (2 * π ^ 2 * (‖freqVec k‖ ^ 2 * ‖z‖ ^ 2)) * (d * M) := by
          gcongr
      _ = _ := by ring

lemma summable_abs_low (hd : 2 ≤ d) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (z : E d)
    (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) (s : Set (Fin d → ℤ)) :
    Summable (fun k : ↥sᶜ => ‖hessPair (covTerm (rieszWeight d ξ) z k) B‖) := by
  have hs := (hasSum_hessPair_covTerm hd hξ0 hξ2 z B).summable
  have hs' : Summable (fun k : ↥sᶜ => hessPair (covTerm (rieszWeight d ξ) z k) B) :=
    hs.subtype sᶜ
  exact hs'.norm

lemma sum_low_le {ξ : ℝ} {R CL : ℝ}
    (hCL : ∀ F : Finset (Fin d → ℤ), (∀ k ∈ F, ‖freqVec k‖ < R) →
      ∑ k ∈ F, rieszWeight d ξ k * ‖freqVec k‖ ^ 2 ≤ CL * R ^ (2 - ξ))
    (z : E d) (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ u, |B u u| ≤ M * ‖u‖ ^ 2) (s : Set (Fin d → ℤ))
    (hsR : ∀ k, k ∉ s → ‖freqVec k‖ < R) (F : Finset ↥sᶜ) :
    ∑ k ∈ F, ‖hessPair (covTerm (rieszWeight d ξ) z k.1) B‖ ≤
      4 * π ^ 2 * d * M * ‖z‖ ^ 2 * (CL * R ^ (2 - ξ)) := by
  set G : Finset (Fin d → ℤ) := F.map (Function.Embedding.subtype (fun x => x ∈ sᶜ)) with hG
  have hF : ∀ k ∈ G, ‖freqVec k‖ < R := by
    intro k hk
    obtain ⟨k', -, hk'⟩ := Finset.mem_map.1 hk
    rw [← hk']
    exact hsR k'.1 k'.2
  have hc : 0 ≤ 4 * π ^ 2 * (d : ℝ) * M * ‖z‖ ^ 2 := by
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * π ^ 2) hd0) hM)
      (sq_nonneg ‖z‖)
  have h1 : ∀ k ∈ F, ‖hessPair (covTerm (rieszWeight d ξ) z k.1) B‖ ≤
      4 * π ^ 2 * d * M * ‖z‖ ^ 2 * (rieszWeight d ξ k.1 * ‖freqVec k.1‖ ^ 2) := by
    intro k _
    rw [Real.norm_eq_abs]
    exact abs_hessPair_covTerm_le B hM hB z k.1
  have h2 : ∑ k ∈ F, 4 * π ^ 2 * d * M * ‖z‖ ^ 2 *
      (rieszWeight d ξ k.1 * ‖freqVec k.1‖ ^ 2) =
      4 * π ^ 2 * d * M * ‖z‖ ^ 2 * ∑ k ∈ G, rieszWeight d ξ k * ‖freqVec k‖ ^ 2 := by
    rw [← Finset.mul_sum, hG, Finset.sum_map]
    rfl
  have h3 := mul_le_mul_of_nonneg_left (hCL G hF) hc
  exact (Finset.sum_le_sum h1).trans (h2.le.trans h3)

/-- **Omitted frequencies**: `|∑_{|k|<R} S_{w_k}(z) : B| ≤ 4π² d M |z|² C_L R^{2-ξ}`. -/
theorem abs_low_le (hd : 2 ≤ d) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) {R CL : ℝ}
    (hCL : ∀ F : Finset (Fin d → ℤ), (∀ k ∈ F, ‖freqVec k‖ < R) →
      ∑ k ∈ F, rieszWeight d ξ k * ‖freqVec k‖ ^ 2 ≤ CL * R ^ (2 - ξ))
    (z : E d) (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ u, |B u u| ≤ M * ‖u‖ ^ 2) (s : Set (Fin d → ℤ))
    (hsR : ∀ k, k ∉ s → ‖freqVec k‖ < R) :
    |∑' k : ↥sᶜ, hessPair (covTerm (rieszWeight d ξ) z k) B| ≤
      4 * π ^ 2 * d * M * ‖z‖ ^ 2 * (CL * R ^ (2 - ξ)) := by
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (summable_abs_low hd hξ0 hξ2 z B s)).trans
    (Real.tsum_le_of_sum_le (fun k => norm_nonneg _) (sum_low_le hCL z B hM hB s hsR))

/-! ### The acceleration term -/

/-- `(v·∇)v` for one member, through `F = h ∇h`. -/
noncomputable def gW (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (v : LocIdx d R)
    (u : E d) : E d :=
  (rieszWeight d ξ v.1.1 * trigF v.2.2 (2 * π * ⟪freqVec v.1.1, u⟫) ^ 2 * FH j c u (wv v)) • wv v

lemma accel_eq (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (hR : 1 ≤ R) (v : LocIdx d R)
    (u : E d) :
    fderiv ℝ (fun y' => locField d j c ξ R v (torusProj d y')) u
        (locField d j c ξ R v (torusProj d u)) = gW j c ξ v u := by
  rw [fderiv_vL_self j c ξ hR v u]
  unfold gW
  congr 1
  unfold phiL psiL FH
  rw [ContinuousLinearMap.smul_apply, smul_eq_mul, ← lamK_sq]
  ring

lemma norm_gW_le (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (v : LocIdx d R) (u : E d) :
    ‖gW j c ξ v u‖ ≤ ‖FH j c u‖ * rieszWeight d ξ v.1.1 := by
  unfold gW
  have hw := rieszWeight_nonneg ξ v.1.1
  have hT := trigF_sq_le_one v.2.2 (2 * π * ⟪freqVec v.1.1, u⟫)
  have hT0 := sq_nonneg (trigF v.2.2 (2 * π * ⟪freqVec v.1.1, u⟫))
  have hwv : ‖wv v‖ ≤ 1 := norm_wv_le v
  have hF : |FH j c u (wv v)| ≤ ‖FH j c u‖ := by
    rw [← Real.norm_eq_abs]
    exact ((FH j c u).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hwv)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg hT0]
  calc rieszWeight d ξ v.1.1 * trigF v.2.2 (2 * π * ⟪freqVec v.1.1, u⟫) ^ 2 * |FH j c u (wv v)| *
        ‖wv v‖ ≤ rieszWeight d ξ v.1.1 * 1 * ‖FH j c u‖ * 1 := by gcongr
    _ = _ := by ring

/-- **Acceleration increment**: `|W(x) - W(y)| ≤ d |F(x) - F(y)| ∑_{|k|≥R} w_k`. -/
theorem norm_accel_sub_le (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {R : ℝ} (hR : 1 ≤ R) (j : ℕ)
    (c : UnitAddTorus (Fin d)) (x y : E d) :
    ‖(∑' v : LocIdx d R, fderiv ℝ (fun y' => locField d j c ξ R v (torusProj d y')) x
          (locField d j c ξ R v (torusProj d x))) -
        ∑' v : LocIdx d R, fderiv ℝ (fun y' => locField d j c ξ R v (torusProj d y')) y
          (locField d j c ξ R v (torusProj d y))‖ ≤
      d * ‖FH j c x - FH j c y‖ * ∑' k : HighFreq d R, rieszWeight d ξ k.1 := by
  simp only [accel_eq j c ξ hR]
  have hs : ∀ u, Summable fun v : LocIdx d R => gW j c ξ v u := fun u =>
    summable_locIdx_of_le hd hξ _ ‖FH j c u‖ fun v => norm_gW_le j c ξ v u
  rw [← (hs x).tsum_sub (hs y), tsum_locIdx _ ((hs x).sub (hs y))]
  have hfib : ∀ k : HighFreq d R, ∑ p : Fin d × Bool,
      (gW j c ξ ((k, p) : LocIdx d R) x - gW j c ξ ((k, p) : LocIdx d R) y) =
      ∑ a, (rieszWeight d ξ k.1 * (FH j c x - FH j c y)
          (projPerp (freqVec k.1) (EuclideanSpace.single a 1))) •
        projPerp (freqVec k.1) (EuclideanSpace.single a 1) := by
    intro k
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_bool]
    simp only [gW, wv]
    rw [← sub_smul, ← sub_smul, ← add_smul, ContinuousLinearMap.sub_apply]
    congr 1
    have hx := trig_sq_add (2 * π * ⟪freqVec k.1, x⟫)
    have hy := trig_sq_add (2 * π * ⟪freqVec k.1, y⟫)
    linear_combination (rieszWeight d ξ k.1 *
        FH j c x (projPerp (freqVec k.1) (EuclideanSpace.single a 1))) * hx -
      (rieszWeight d ξ k.1 * FH j c y (projPerp (freqVec k.1) (EuclideanSpace.single a 1))) * hy
  have hnf : ∀ k : HighFreq d R, ‖∑ p : Fin d × Bool,
      (gW j c ξ ((k, p) : LocIdx d R) x - gW j c ξ ((k, p) : LocIdx d R) y)‖ ≤
      d * ‖FH j c x - FH j c y‖ * rieszWeight d ξ k.1 := by
    intro k
    rw [hfib]
    refine (norm_sum_le _ _).trans ?_
    have hw := rieszWeight_nonneg ξ k.1
    have hb : ∀ a ∈ (univ : Finset (Fin d)), ‖(rieszWeight d ξ k.1 * (FH j c x - FH j c y)
        (projPerp (freqVec k.1) (EuclideanSpace.single a 1))) •
          projPerp (freqVec k.1) (EuclideanSpace.single a 1)‖ ≤
        ‖FH j c x - FH j c y‖ * rieszWeight d ξ k.1 := fun a _ => by
      have hP := norm_projPerp_single_le (freqVec k.1) a
      have hF : |(FH j c x - FH j c y) (projPerp (freqVec k.1) (EuclideanSpace.single a 1))| ≤
          ‖FH j c x - FH j c y‖ := by
        rw [← Real.norm_eq_abs]
        exact ((FH j c x - FH j c y).le_opNorm _).trans
          (mul_le_of_le_one_right (norm_nonneg _) hP)
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
      calc rieszWeight d ξ k.1 *
            |(FH j c x - FH j c y) (projPerp (freqVec k.1) (EuclideanSpace.single a 1))| *
            ‖projPerp (freqVec k.1) (EuclideanSpace.single a 1)‖ ≤
          rieszWeight d ξ k.1 * ‖FH j c x - FH j c y‖ * 1 := by gcongr
        _ = _ := by ring
    calc _ ≤ ∑ _a : Fin d, ‖FH j c x - FH j c y‖ * rieszWeight d ξ k.1 :=
          Finset.sum_le_sum hb
      _ = _ := by simp; ring
  obtain ⟨Wt, -, hW⟩ := rieszWeight_sum_le hd hξ
  have hsW : Summable fun k : HighFreq d R => rieszWeight d ξ k.1 :=
    (summable_of_sum_le (fun k => rieszWeight_nonneg ξ k) hW).subtype _
  have hsn : Summable fun k : HighFreq d R => ‖∑ p : Fin d × Bool,
      (gW j c ξ ((k, p) : LocIdx d R) x - gW j c ξ ((k, p) : LocIdx d R) y)‖ :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hnf (hsW.mul_left _)
  calc _ ≤ _ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' k : HighFreq d R, d * ‖FH j c x - FH j c y‖ * rieszWeight d ξ k.1 :=
        Summable.tsum_le_tsum hnf hsn (hsW.mul_left _)
    _ = _ := tsum_mul_left

end RieszPoincare.Providers.SmoothCase.MPCloseCut
