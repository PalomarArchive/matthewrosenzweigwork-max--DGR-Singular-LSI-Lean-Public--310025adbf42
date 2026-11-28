import RieszPoincare.Providers.WholeRmesoDrift.Shell

set_option autoImplicit false

/-!
# The profile `h = (1 + |x−c|²/r²)^{-d/4}` (source L3012–L3013, L3027–L3028)

`h = Q^{-d/4}`, `Q(x) = 1 + |x−c|²/r²`, `χ = h² = Q^{-d/2}`.  Proved here:
* explicit first and second derivatives of `h`;
* `|∇h| ≤ (d/(4r)) h`, `|Δh| ≤ (d² + d) h/r²` (the `|∇^ℓ h| ≤ C h/r^ℓ` bounds, `ℓ = 1, 2`);
* comparability `Q(x) ≤ 17 Q(y)` for `|x − y| ≤ r + |x−c|/2`, hence `χ(y) ≤ 17^{d/2} χ(x)`;
* Lipschitz bounds `|h(x) − h(y)| ≤ C h(x)|x−y|/r` and
  `|h∇h(x)·g − h∇h(y)·g| ≤ C χ(x)|g||x−y|/r²` for `|x − y| ≤ r`.
-/

open Real
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.WholeRmesoDrift

open RieszPoincare.Providers.WholeRmeso

variable {d : ℕ}

/-- `Q(x) = 1 + |x−c|²/r²`. -/
noncomputable def Qf (j : ℕ) (c x : OneParticle d) : ℝ := 1 + ‖x - c‖ ^ 2 / side j ^ 2

lemma one_le_Qf (j : ℕ) (c x : OneParticle d) : 1 ≤ Qf j c x := by
  unfold Qf; have := side_pos j; have : 0 ≤ ‖x - c‖ ^ 2 / side j ^ 2 := by positivity
  linarith

lemma Qf_pos (j : ℕ) (c x : OneParticle d) : 0 < Qf j c x := one_pos.trans_le (one_le_Qf j c x)

lemma profH_eq_Qf (j : ℕ) (c x : OneParticle d) : profH j c x = Qf j c x ^ (-(d : ℝ) / 4) := rfl

lemma chiP_eq_Qf (j : ℕ) (c x : OneParticle d) : chiP j c x = Qf j c x ^ (-(d : ℝ) / 2) := by
  rw [chiP_eq]; rfl

lemma profH_pos (j : ℕ) (c x : OneParticle d) : 0 < profH j c x := by
  rw [profH_eq_Qf]; exact Real.rpow_pos_of_pos (Qf_pos j c x) _

lemma chiP_eq_sq (j : ℕ) (c x : OneParticle d) : chiP j c x = profH j c x ^ 2 := rfl

lemma hasFDerivAt_Qf (j : ℕ) (c x : OneParticle d) :
    HasFDerivAt (Qf j c) ((2 / side j ^ 2) • innerSL ℝ (x - c)) x := by
  have h1 := ((hasFDerivAt_id x).sub_const c).norm_sq
  have h2 := (h1.mul_const ((side j ^ 2)⁻¹)).const_add 1
  have e : Qf j c = fun y => 1 + ‖id y - c‖ ^ 2 * (side j ^ 2)⁻¹ := by
    funext y; simp [Qf, div_eq_mul_inv]
  rw [e]
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [id, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, ContinuousLinearMap.id_apply]
  push_cast; ring

lemma contDiff_Qf (j : ℕ) (c : OneParticle d) : ContDiff ℝ ∞ (Qf j c) := by
  unfold Qf
  exact contDiff_const.add (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).div_const _)

lemma contDiff_profH (j : ℕ) (c : OneParticle d) : ContDiff ℝ ∞ (profH j c) := by
  have : profH j c = fun x => Qf j c x ^ (-(d : ℝ) / 4) := rfl
  rw [this]
  exact (contDiff_Qf j c).rpow_const_of_ne fun x => (Qf_pos j c x).ne'

/-- `∇h = −(d/(2r²)) Q^{-d/4-1} (x − c)`. -/
lemma hasFDerivAt_profH (j : ℕ) (c x : OneParticle d) :
    HasFDerivAt (profH j c)
      ((-((d : ℝ) / (2 * side j ^ 2)) * Qf j c x ^ (-(d : ℝ) / 4 - 1)) • innerSL ℝ (x - c)) x := by
  have h := (hasFDerivAt_Qf j c x).rpow_const (p := -(d : ℝ) / 4) (Or.inl (Qf_pos j c x).ne')
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul]
  have := side_pos j
  field_simp
  ring

lemma fderiv_profH_apply (j : ℕ) (c x v : OneParticle d) :
    fderiv ℝ (profH j c) x v =
      -((d : ℝ) / (2 * side j ^ 2)) * Qf j c x ^ (-(d : ℝ) / 4 - 1) * ⟪x - c, v⟫ := by
  rw [(hasFDerivAt_profH j c x).fderiv]
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul]

lemma fderiv_profH_eq (j : ℕ) (c : OneParticle d) :
    fderiv ℝ (profH j c) = fun x =>
      (-((d : ℝ) / (2 * side j ^ 2)) * Qf j c x ^ (-(d : ℝ) / 4 - 1)) • innerSL ℝ (x - c) :=
  funext fun x => (hasFDerivAt_profH j c x).fderiv

/-- Second derivative of `h` along `u`. -/
lemma fderiv_fderiv_profH_apply (j : ℕ) (c x u : OneParticle d) :
    fderiv ℝ (fderiv ℝ (profH j c)) x u u =
      (d : ℝ) / (2 * side j ^ 2) * ((d : ℝ) / 4 + 1) * (2 / side j ^ 2) *
          Qf j c x ^ (-(d : ℝ) / 4 - 2) * ⟪x - c, u⟫ ^ 2 -
        (d : ℝ) / (2 * side j ^ 2) * Qf j c x ^ (-(d : ℝ) / 4 - 1) * ‖u‖ ^ 2 := by
  have hQ := Qf_pos j c x
  have hg : HasFDerivAt (fun y => -((d : ℝ) / (2 * side j ^ 2)) * Qf j c y ^ (-(d : ℝ) / 4 - 1))
      (-((d : ℝ) / (2 * side j ^ 2)) • (((-(d : ℝ) / 4 - 1) * Qf j c x ^ (-(d : ℝ) / 4 - 1 - 1)) •
        ((2 / side j ^ 2) • innerSL ℝ (x - c)))) x :=
    ((hasFDerivAt_Qf j c x).rpow_const (Or.inl hQ.ne')).const_mul _
  have hL : HasFDerivAt (fun y : OneParticle d => innerSL ℝ (y - c))
      (innerSL ℝ : OneParticle d →L[ℝ] OneParticle d →L[ℝ] ℝ) x := by
    have h := (innerSL ℝ : OneParticle d →L[ℝ] OneParticle d →L[ℝ] ℝ).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const c)
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  have hS : HasFDerivAt (fun y => (-((d : ℝ) / (2 * side j ^ 2)) *
      Qf j c y ^ (-(d : ℝ) / 4 - 1)) • innerSL ℝ (y - c)) _ x := hg.smul hL
  rw [fderiv_profH_eq, hS.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
  have e2 : (-(d : ℝ) / 4 - 1 - 1) = -(d : ℝ) / 4 - 2 := by ring
  rw [e2, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  ring

lemma sum_inner_single_sq (z : OneParticle d) :
    ∑ a : Fin d, ⟪z, (EuclideanSpace.single a (1 : ℝ) : OneParticle d)⟫ ^ 2 = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [EuclideanSpace.inner_single_right]; simp

/-- The Laplacian of `h`. -/
lemma laplacian_profH (j : ℕ) (c x : OneParticle d) :
    ∑ a, fderiv ℝ (fderiv ℝ (profH j c)) x (EuclideanSpace.single a 1) (EuclideanSpace.single a 1) =
      (d : ℝ) / (2 * side j ^ 2) * ((d : ℝ) / 4 + 1) * (2 / side j ^ 2) *
          Qf j c x ^ (-(d : ℝ) / 4 - 2) * ‖x - c‖ ^ 2 -
        (d : ℝ) / (2 * side j ^ 2) * Qf j c x ^ (-(d : ℝ) / 4 - 1) * d := by
  simp_rw [fderiv_fderiv_profH_apply]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_inner_single_sq]
  simp

lemma rpow_sub_le (j : ℕ) (c x : OneParticle d) (e t : ℝ) (ht : 0 ≤ t) :
    Qf j c x ^ (e - t) ≤ Qf j c x ^ e :=
  Real.rpow_le_rpow_of_exponent_le (one_le_Qf j c x) (by linarith)

lemma norm_sq_div_le_Qf (j : ℕ) (c x : OneParticle d) : ‖x - c‖ ^ 2 / side j ^ 2 ≤ Qf j c x := by
  unfold Qf; linarith

/-- `‖∇h(x)‖ ≤ (d/(4r)) h(x)`. -/
lemma norm_fderiv_profH_le (j : ℕ) (c x : OneParticle d) :
    ‖fderiv ℝ (profH j c) x‖ ≤ (d : ℝ) / 4 * profH j c x / side j := by
  have hr := side_pos j
  have hQ := Qf_pos j c x
  rw [(hasFDerivAt_profH j c x).fderiv, norm_smul, innerSL_apply_norm, Real.norm_eq_abs,
    abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_pos (by positivity), profH_eq_Qf]
  have hsplit : Qf j c x ^ (-(d : ℝ) / 4 - 1) = Qf j c x ^ (-(d : ℝ) / 4) * (Qf j c x)⁻¹ := by
    rw [Real.rpow_sub hQ, Real.rpow_one, div_eq_mul_inv]
  rw [hsplit]
  have hkey : ‖x - c‖ / side j ≤ Qf j c x / 2 := by
    unfold Qf
    have h := sq_nonneg (‖x - c‖ / side j - 1)
    have e : ‖x - c‖ ^ 2 / side j ^ 2 = (‖x - c‖ / side j) ^ 2 := by rw [div_pow]
    rw [e]; nlinarith
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hh : 0 ≤ Qf j c x ^ (-(d : ℝ) / 4) := by positivity
  calc (d : ℝ) / (2 * side j ^ 2) * (Qf j c x ^ (-(d : ℝ) / 4) * (Qf j c x)⁻¹) * ‖x - c‖
      = (d : ℝ) / (2 * side j) * Qf j c x ^ (-(d : ℝ) / 4) * (Qf j c x)⁻¹ *
          (‖x - c‖ / side j) := by
        field_simp
    _ ≤ (d : ℝ) / (2 * side j) * Qf j c x ^ (-(d : ℝ) / 4) * (Qf j c x)⁻¹ * (Qf j c x / 2) := by
        gcongr
    _ = (d : ℝ) / 4 * Qf j c x ^ (-(d : ℝ) / 4) / side j := by field_simp; ring

/-- `|Δh(x)| ≤ (d² + d) h(x)/r²`. -/
lemma abs_laplacian_profH_le (j : ℕ) (c x : OneParticle d) :
    |∑ a, fderiv ℝ (fderiv ℝ (profH j c)) x (EuclideanSpace.single a 1)
        (EuclideanSpace.single a 1)| ≤ ((d : ℝ) ^ 2 + d) * profH j c x / side j ^ 2 := by
  have hr := side_pos j
  have hQ := Qf_pos j c x
  have hQ1 := one_le_Qf j c x
  rw [laplacian_profH, profH_eq_Qf]
  set Q := Qf j c x
  set r := side j
  set ρ := ‖x - c‖
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set H := Q ^ (-(d : ℝ) / 4)
  have hH : 0 ≤ H := by positivity
  have e1 : Q ^ (-(d : ℝ) / 4 - 1) = H * Q⁻¹ := by
    rw [Real.rpow_sub hQ, Real.rpow_one, div_eq_mul_inv]
  have e2 : Q ^ (-(d : ℝ) / 4 - 2) = H * Q⁻¹ * Q⁻¹ := by
    rw [show -(d : ℝ) / 4 - 2 = (-(d : ℝ) / 4 - 1) - 1 by ring, Real.rpow_sub hQ, Real.rpow_one,
      e1, div_eq_mul_inv]
  rw [e1, e2]
  have hQi : Q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQ1
  have hQi0 : 0 ≤ Q⁻¹ := by positivity
  have hρQ : ρ ^ 2 * Q⁻¹ ≤ r ^ 2 := by
    have := norm_sq_div_le_Qf j c x
    rw [div_le_iff₀ (by positivity)] at this
    rw [mul_inv_le_iff₀ hQ]; linarith
  have t1 : 0 ≤ (d : ℝ) / (2 * r ^ 2) * ((d : ℝ) / 4 + 1) * (2 / r ^ 2) * (H * Q⁻¹ * Q⁻¹) * ρ ^ 2 :=
    by positivity
  have t1' : (d : ℝ) / (2 * r ^ 2) * ((d : ℝ) / 4 + 1) * (2 / r ^ 2) * (H * Q⁻¹ * Q⁻¹) * ρ ^ 2 ≤
      (d : ℝ) * ((d : ℝ) / 4 + 1) * H / r ^ 2 := by
    have : (d : ℝ) / (2 * r ^ 2) * ((d : ℝ) / 4 + 1) * (2 / r ^ 2) * (H * Q⁻¹ * Q⁻¹) * ρ ^ 2 =
        (d : ℝ) * ((d : ℝ) / 4 + 1) * H / r ^ 2 * (Q⁻¹ * (ρ ^ 2 * Q⁻¹ / r ^ 2)) := by
      field_simp
    rw [this]
    have h1 : ρ ^ 2 * Q⁻¹ / r ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hρQ
    have h2 : Q⁻¹ * (ρ ^ 2 * Q⁻¹ / r ^ 2) ≤ 1 := by
      calc Q⁻¹ * (ρ ^ 2 * Q⁻¹ / r ^ 2) ≤ 1 * 1 :=
            mul_le_mul hQi h1 (by positivity) zero_le_one
        _ = 1 := by ring
    have : 0 ≤ (d : ℝ) * ((d : ℝ) / 4 + 1) * H / r ^ 2 := by positivity
    nlinarith
  have t2 : 0 ≤ (d : ℝ) / (2 * r ^ 2) * (H * Q⁻¹) * d := by positivity
  have t2' : (d : ℝ) / (2 * r ^ 2) * (H * Q⁻¹) * d ≤ (d : ℝ) ^ 2 / 2 * H / r ^ 2 := by
    have : (d : ℝ) / (2 * r ^ 2) * (H * Q⁻¹) * d = (d : ℝ) ^ 2 / 2 * H / r ^ 2 * Q⁻¹ := by
      field_simp
    rw [this]
    have : 0 ≤ (d : ℝ) ^ 2 / 2 * H / r ^ 2 := by positivity
    nlinarith
  rw [abs_le]
  have hfin : (d : ℝ) * ((d : ℝ) / 4 + 1) * H / r ^ 2 + (d : ℝ) ^ 2 / 2 * H / r ^ 2 ≤
      ((d : ℝ) ^ 2 + d) * H / r ^ 2 := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith
  constructor <;> linarith

/-! ### Comparability and Lipschitz bounds -/

/-- `Q(x) ≤ 17 Q(y)` when `|x − y| ≤ r + |x − c|/2`. -/
lemma Qf_le_of_near (j : ℕ) (c : OneParticle d) {x y : OneParticle d}
    (hxy : ‖x - y‖ ≤ side j + ‖x - c‖ / 2) : Qf j c x ≤ 17 * Qf j c y := by
  have hr := side_pos j
  have hab : ‖x - c‖ ≤ ‖y - c‖ + side j + ‖x - c‖ / 2 := by
    calc ‖x - c‖ = ‖(x - y) + (y - c)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖x - y‖ + ‖y - c‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hb : 0 ≤ ‖y - c‖ := norm_nonneg _
  have ha : 0 ≤ ‖x - c‖ := norm_nonneg _
  have key : ‖x - c‖ ^ 2 ≤ 16 * side j ^ 2 + 16 * ‖y - c‖ ^ 2 := by
    have : ‖x - c‖ ≤ 2 * ‖y - c‖ + 2 * side j := by linarith
    nlinarith [sq_nonneg (‖y - c‖ - side j)]
  unfold Qf
  have hr2 : 0 < side j ^ 2 := by positivity
  have h1 : ‖x - c‖ ^ 2 / side j ^ 2 ≤ 16 + 16 * (‖y - c‖ ^ 2 / side j ^ 2) := by
    rw [div_le_iff₀ hr2, add_mul, mul_assoc, div_mul_cancel₀ _ hr2.ne']; linarith
  have : 0 ≤ ‖y - c‖ ^ 2 / side j ^ 2 := by positivity
  linarith

/-- `χ(y) ≤ 17^{d/2} χ(x)` when `|x − y| ≤ r + |x − c|/2`. -/
lemma chiP_le_of_near (j : ℕ) (c : OneParticle d) {x y : OneParticle d}
    (hxy : ‖x - y‖ ≤ side j + ‖x - c‖ / 2) :
    chiP j c y ≤ (17 : ℝ) ^ ((d : ℝ) / 2) * chiP j c x := by
  rw [chiP_eq_Qf, chiP_eq_Qf]
  have h := Qf_le_of_near j c hxy
  have hQx := Qf_pos j c x
  have hQy := Qf_pos j c y
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc Qf j c y ^ (-(d : ℝ) / 2) ≤ (Qf j c x / 17) ^ (-(d : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    _ = (17 : ℝ) ^ ((d : ℝ) / 2) * Qf j c x ^ (-(d : ℝ) / 2) := by
        rw [Real.div_rpow hQx.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
        ring_nf

/-- `h(y) ≤ 17^{d/4} h(x)` when `|x − y| ≤ r + |x − c|/2`. -/
lemma profH_le_of_near (j : ℕ) (c : OneParticle d) {x y : OneParticle d}
    (hxy : ‖x - y‖ ≤ side j + ‖x - c‖ / 2) :
    profH j c y ≤ (17 : ℝ) ^ ((d : ℝ) / 4) * profH j c x := by
  rw [profH_eq_Qf, profH_eq_Qf]
  have h := Qf_le_of_near j c hxy
  have hQx := Qf_pos j c x
  have hQy := Qf_pos j c y
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc Qf j c y ^ (-(d : ℝ) / 4) ≤ (Qf j c x / 17) ^ (-(d : ℝ) / 4) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    _ = (17 : ℝ) ^ ((d : ℝ) / 4) * Qf j c x ^ (-(d : ℝ) / 4) := by
        rw [Real.div_rpow hQx.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
        ring_nf

/-- Mean value bound on the closed ball `B̄(x, |y − x|)`. -/
lemma mvt_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : OneParticle d → F}
    (hf : Differentiable ℝ f) {x y : OneParticle d} {C : ℝ}
    (hC : ∀ z, ‖z - x‖ ≤ ‖y - x‖ → ‖fderiv ℝ f z‖ ≤ C) : ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  refine (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf z) (fun z hz => hC z ?_) (Metric.mem_closedBall_self (norm_nonneg _)) ?_
  · simpa [dist_eq_norm] using hz
  · simp [dist_eq_norm]

/-- `|h(x) − h(y)| ≤ (d/4) 17^{d/4} h(x) |x−y|/r` for `|x − y| ≤ r`. -/
lemma abs_profH_sub_le (j : ℕ) (c : OneParticle d) {x y : OneParticle d} (hxy : ‖x - y‖ ≤ side j) :
    |profH j c x - profH j c y| ≤
      (d : ℝ) / 4 * (17 : ℝ) ^ ((d : ℝ) / 4) * profH j c x * ‖x - y‖ / side j := by
  have hr := side_pos j
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdiff : Differentiable ℝ (profH j c) := (contDiff_profH j c).differentiable (by simp)
  have h := mvt_ball (f := profH j c) hdiff (x := x) (y := y)
    (C := (d : ℝ) / 4 * ((17 : ℝ) ^ ((d : ℝ) / 4) * profH j c x) / side j) fun z hz => by
      refine (norm_fderiv_profH_le j c z).trans ?_
      have hz' : ‖x - z‖ ≤ side j + ‖x - c‖ / 2 := by
        rw [norm_sub_rev]; have := norm_nonneg (x - c); rw [norm_sub_rev y x] at hz; linarith
      have := profH_le_of_near j c hz'
      gcongr
  rw [← Real.norm_eq_abs, norm_sub_rev, ← norm_sub_rev y x]
  refine h.trans (le_of_eq ?_)
  rw [norm_sub_rev]; ring

/-- `ψ_g(z) = Q(z)^{-(d/2+1)} ⟪z − c, g⟫`. -/
noncomputable def psiG (j : ℕ) (c g z : OneParticle d) : ℝ :=
  Qf j c z ^ (-((d : ℝ) / 2 + 1)) * ⟪z - c, g⟫

/-- `h(z) · ∇h(z)·g = −(d/(2r²)) ψ_g(z)`. -/
lemma profH_mul_fderiv (j : ℕ) (c z g : OneParticle d) :
    profH j c z * fderiv ℝ (profH j c) z g = -((d : ℝ) / (2 * side j ^ 2)) * psiG j c g z := by
  rw [fderiv_profH_apply, profH_eq_Qf]
  unfold psiG
  have hQ := Qf_pos j c z
  have : Qf j c z ^ (-(d : ℝ) / 4) * Qf j c z ^ (-(d : ℝ) / 4 - 1) =
      Qf j c z ^ (-((d : ℝ) / 2 + 1)) := by
    rw [← Real.rpow_add hQ]; congr 1; ring
  rw [← this]; ring

lemma hasFDerivAt_psiG (j : ℕ) (c g z : OneParticle d) :
    HasFDerivAt (psiG j c g)
      ((⟪z - c, g⟫ * ((-((d : ℝ) / 2 + 1)) * Qf j c z ^ (-((d : ℝ) / 2 + 1) - 1) *
          (2 / side j ^ 2))) • innerSL ℝ (z - c) +
        Qf j c z ^ (-((d : ℝ) / 2 + 1)) • innerSL ℝ g) z := by
  have h1 := (hasFDerivAt_Qf j c z).rpow_const (p := -((d : ℝ) / 2 + 1))
    (Or.inl (Qf_pos j c z).ne')
  have h2 : HasFDerivAt (fun y : OneParticle d => ⟪y - c, g⟫) (innerSL ℝ g) z := by
    have h := ((innerSL ℝ g).hasFDerivAt (x := z - c)).comp z ((hasFDerivAt_id z).sub_const c)
    rw [ContinuousLinearMap.comp_id] at h
    have e : (fun y : OneParticle d => ⟪y - c, g⟫) = (⇑(innerSL ℝ g) ∘ fun x => id x - c) := by
      funext y; simp [real_inner_comm]
    rw [e]; exact h
  have h3 := h1.mul h2
  refine h3.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, innerSL_apply_apply,
    smul_eq_mul]
  ring

lemma norm_fderiv_psiG_le (j : ℕ) (c g z : OneParticle d) :
    ‖fderiv ℝ (psiG j c g) z‖ ≤ ((d : ℝ) + 3) * chiP j c z * ‖g‖ := by
  have hr := side_pos j
  have hQ := Qf_pos j c z
  have hQ1 := one_le_Qf j c z
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [(hasFDerivAt_psiG j c g z).fderiv]
  set Q := Qf j c z
  set ρ := ‖z - c‖
  set P := Q ^ (-((d : ℝ) / 2 + 1))
  have hP : 0 ≤ P := by positivity
  have eP : Q ^ (-((d : ℝ) / 2 + 1) - 1) = P * Q⁻¹ := by
    rw [Real.rpow_sub hQ, Real.rpow_one, div_eq_mul_inv]
  have hχ : P ≤ chiP j c z := by
    rw [chiP_eq_Qf]
    exact Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
  have hρQ : ρ ^ 2 * Q⁻¹ ≤ side j ^ 2 := by
    have := norm_sq_div_le_Qf j c z
    rw [div_le_iff₀ (by positivity)] at this
    rw [mul_inv_le_iff₀ hQ]; linarith
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, innerSL_apply_norm, innerSL_apply_norm, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hP, eP]
  have hin : |⟪z - c, g⟫| ≤ ρ * ‖g‖ := abs_real_inner_le_norm _ _
  have t1 : |⟪z - c, g⟫ * ((-((d : ℝ) / 2 + 1)) * (P * Q⁻¹) * (2 / side j ^ 2))| * ρ ≤
      ((d : ℝ) + 2) * P * ‖g‖ := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2 + 1),
      abs_of_nonneg (by positivity : 0 ≤ P * Q⁻¹), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / side j ^ 2)]
    calc |⟪z - c, g⟫| * (((d : ℝ) / 2 + 1) * (P * Q⁻¹) * (2 / side j ^ 2)) * ρ
        ≤ ρ * ‖g‖ * (((d : ℝ) / 2 + 1) * (P * Q⁻¹) * (2 / side j ^ 2)) * ρ := by gcongr
      _ = ((d : ℝ) + 2) * P * ‖g‖ * (ρ ^ 2 * Q⁻¹ / side j ^ 2) := by field_simp; try ring
      _ ≤ ((d : ℝ) + 2) * P * ‖g‖ * 1 := by
          gcongr
          rw [div_le_one (by positivity)]; exact hρQ
      _ = _ := by ring
  have hg := norm_nonneg g
  nlinarith [mul_le_mul_of_nonneg_right hχ hg]

/-- `|h∇h(x)·g − h∇h(y)·g| ≤ (d/(2r²))(d+3)17^{d/2} χ(x) |g| |x − y|` for `|x − y| ≤ r`. -/
lemma abs_profH_accel_sub_le (j : ℕ) (c g : OneParticle d) {x y : OneParticle d}
    (hxy : ‖x - y‖ ≤ side j) :
    |profH j c x * fderiv ℝ (profH j c) x g - profH j c y * fderiv ℝ (profH j c) y g| ≤
      (d : ℝ) / (2 * side j ^ 2) * ((d : ℝ) + 3) * (17 : ℝ) ^ ((d : ℝ) / 2) * chiP j c x * ‖g‖ *
        ‖x - y‖ := by
  have hr := side_pos j
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [profH_mul_fderiv, profH_mul_fderiv, ← mul_sub, abs_mul, abs_neg,
    abs_of_nonneg (by positivity)]
  have hdiff : Differentiable ℝ (psiG j c g) := fun z => (hasFDerivAt_psiG j c g z).differentiableAt
  have h := mvt_ball (f := psiG j c g) hdiff (x := x) (y := y)
    (C := ((d : ℝ) + 3) * ((17 : ℝ) ^ ((d : ℝ) / 2) * chiP j c x) * ‖g‖) fun z hz => by
      refine (norm_fderiv_psiG_le j c g z).trans ?_
      have hz' : ‖x - z‖ ≤ side j + ‖x - c‖ / 2 := by
        rw [norm_sub_rev]; have := norm_nonneg (x - c); rw [norm_sub_rev y x] at hz; linarith
      have := chiP_le_of_near j c hz'
      gcongr
  rw [← Real.norm_eq_abs, norm_sub_rev, ← norm_sub_rev y x]
  calc (d : ℝ) / (2 * side j ^ 2) * ‖psiG j c g y - psiG j c g x‖
      ≤ (d : ℝ) / (2 * side j ^ 2) *
          (((d : ℝ) + 3) * ((17 : ℝ) ^ ((d : ℝ) / 2) * chiP j c x) * ‖g‖ * ‖y - x‖) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [norm_sub_rev]; ring

end RieszPoincare.Providers.WholeRmesoDrift
