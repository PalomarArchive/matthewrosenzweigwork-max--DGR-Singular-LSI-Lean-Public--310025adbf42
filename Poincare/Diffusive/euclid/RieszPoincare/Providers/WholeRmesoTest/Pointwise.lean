import RieszPoincare.Providers.WholeRmesoTest.Frequency

set_option autoImplicit false

/-!
# Pointwise derivative costs of `h_Q = f √w_Q` (source L3153–L3183)

With `D h_Q(Y) = √w_Q (D f(Y) + (f/2) D log w_Q(Y))` (`fderiv_hQ_apply`), for a configuration
vector `Y` with `‖Y‖ ≤ M₁` and `|Y_i| ≤ M₂`:
* `|h_Q D h_Q(Y)| ≤ w_Q (|f| ‖Df‖ M₁ + (f²/2) G M₂)` (`hQ_mul_fderiv_le`),
* `(D h_Q(Y))² ≤ w_Q (2‖Df‖² M₁² + (f²/2) G² M₂²)` (`fderiv_hQ_sq_le`),
where `G` bounds `D log w_Q`.  The field bounds: `|W|² ≤ 2C_W² r² χ` (`norm_W_sq_le`, using `d ≥ 2`),
and the components of the local fields `|v(x_i)| ≤ 2|k|^{-(d+ξ)/2} h(x_i)` (`norm_locField_le`).
-/

open MeasureTheory Real

namespace RieszPoincare.Providers.WholeRmesoTest

open RieszPoincare.Providers.WholeRmeso RieszPoincare.Providers.WholeMain
  RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail RieszPoincare.EuclidIBP

variable {d N : ℕ}

lemma pos_commonField (v : OneParticle d → OneParticle d) (X : ParticleConfig d N) (i : Fin N) :
    ParticlePosition (commonField v X) i = v (ParticlePosition X i) := by
  ext k; simp [commonField, configEquiv, ParticlePosition]

lemma norm_sq_config (Y : ParticleConfig d N) :
    ‖Y‖ ^ 2 = ∑ i, ‖ParticlePosition Y i‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, ParticlePosition]
  exact Fintype.sum_prod_type _

lemma norm_config_le {Y : ParticleConfig d N} {S : ℝ}
    (h : ∑ i, ‖ParticlePosition Y i‖ ^ 2 ≤ S) : ‖Y‖ ≤ √S := by
  rw [← norm_sq_config] at h
  calc ‖Y‖ = √(‖Y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √S := Real.sqrt_le_sqrt h

/-! ### The two algebraic bounds -/

lemma hQ_mul_fderiv_le {u a T : ℝ} {j : ℕ} {κ : Fin d → ℤ} (hκ : κ ∈ cands d u a T j)
    {f : ParticleConfig d N → ℝ} {X : ParticleConfig d N} (hf : DifferentiableAt ℝ f X)
    {D : ParticleConfig d N →L[ℝ] ℝ} (hD : HasFDerivAt (logW u a T j κ) D X) {G : ℝ}
    (hG : GradBd D G) (Y : ParticleConfig d N) {M₁ M₂ : ℝ} (hM₁ : ‖Y‖ ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hY : ∀ i, ‖ParticlePosition Y i‖ ≤ M₂) :
    |hQ u a T j κ f X * fderiv ℝ (hQ u a T j κ f) X Y| ≤
      wQ u a T j κ X * (|f X| * ‖fderiv ℝ f X‖ * M₁ + f X ^ 2 / 2 * (G * M₂)) := by
  have e1 : hQ u a T j κ f X = f X * Real.exp (logW u a T j κ X * 2⁻¹) :=
    congrFun (hQ_eq_exp hκ f) X
  rw [wQ_eq_exp hκ, ← exp_half_sq (logW u a T j κ X), e1, fderiv_hQ_apply hκ hf hD Y]
  set e := Real.exp (logW u a T j κ X * 2⁻¹)
  have he : 0 < e := Real.exp_pos _
  have h1 : |fderiv ℝ f X Y| ≤ ‖fderiv ℝ f X‖ * M₁ := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left hM₁ (norm_nonneg _))
  have h2 : |D Y| ≤ G * M₂ := hG Y M₂ hM₂ hY
  have eq : f X * e * (e * (fderiv ℝ f X Y + f X / 2 * D Y)) =
      e ^ 2 * (f X * fderiv ℝ f X Y + f X ^ 2 / 2 * D Y) := by ring
  rw [eq, abs_mul, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hf2 : (0 : ℝ) ≤ f X ^ 2 / 2 := by positivity
  calc |f X * fderiv ℝ f X Y + f X ^ 2 / 2 * D Y|
      ≤ |f X * fderiv ℝ f X Y| + |f X ^ 2 / 2 * D Y| := abs_add_le _ _
    _ = |f X| * |fderiv ℝ f X Y| + f X ^ 2 / 2 * |D Y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hf2]
    _ ≤ |f X| * (‖fderiv ℝ f X‖ * M₁) + f X ^ 2 / 2 * (G * M₂) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left h2 hf2)
    _ = _ := by ring

lemma fderiv_hQ_sq_le {u a T : ℝ} {j : ℕ} {κ : Fin d → ℤ} (hκ : κ ∈ cands d u a T j)
    {f : ParticleConfig d N → ℝ} {X : ParticleConfig d N} (hf : DifferentiableAt ℝ f X)
    {D : ParticleConfig d N →L[ℝ] ℝ} (hD : HasFDerivAt (logW u a T j κ) D X) {G : ℝ}
    (hG : GradBd D G) (Y : ParticleConfig d N) {M₁ M₂ : ℝ} (hM₁ : ‖Y‖ ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hY : ∀ i, ‖ParticlePosition Y i‖ ≤ M₂) :
    (fderiv ℝ (hQ u a T j κ f) X Y) ^ 2 ≤
      wQ u a T j κ X * (2 * ‖fderiv ℝ f X‖ ^ 2 * M₁ ^ 2 + f X ^ 2 / 2 * (G * M₂) ^ 2) := by
  rw [wQ_eq_exp hκ, ← exp_half_sq (logW u a T j κ X), fderiv_hQ_apply hκ hf hD Y]
  set e := Real.exp (logW u a T j κ X * 2⁻¹)
  have h1 : |fderiv ℝ f X Y| ≤ ‖fderiv ℝ f X‖ * M₁ := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left hM₁ (norm_nonneg _))
  have h2 : |D Y| ≤ G * M₂ := hG Y M₂ hM₂ hY
  have s1 : (fderiv ℝ f X Y) ^ 2 ≤ ‖fderiv ℝ f X‖ ^ 2 * M₁ ^ 2 := by
    rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have s2 : (D Y) ^ 2 ≤ (G * M₂) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  set A := fderiv ℝ f X Y
  set B := D Y
  have key : (A + f X / 2 * B) ^ 2 ≤ 2 * ‖fderiv ℝ f X‖ ^ 2 * M₁ ^ 2 +
      f X ^ 2 / 2 * (G * M₂) ^ 2 := by
    have h3 : (A + f X / 2 * B) ^ 2 ≤ 2 * A ^ 2 + 2 * (f X / 2 * B) ^ 2 := by
      nlinarith [sq_nonneg (A - f X / 2 * B)]
    have h4 : 2 * (f X / 2 * B) ^ 2 = f X ^ 2 / 2 * B ^ 2 := by ring
    have h5 : f X ^ 2 / 2 * B ^ 2 ≤ f X ^ 2 / 2 * (G * M₂) ^ 2 :=
      mul_le_mul_of_nonneg_left s2 (by positivity)
    linarith
  calc (e * (A + f X / 2 * B)) ^ 2 = e ^ 2 * (A + f X / 2 * B) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)

/-! ### Field bounds -/

lemma RX_chi_sq_le (hd : 2 ≤ d) (j : ℕ) (c x : OneParticle d) :
    (RX j c x * chiP j c x) ^ 2 ≤ 2 * side j ^ 2 * chiP j c x := by
  have hr := side_pos j
  set Q := 1 + ‖x - c‖ ^ 2 / side j ^ 2 with hQ
  have hQ1 : 1 ≤ Q := by
    have : 0 ≤ ‖x - c‖ ^ 2 / side j ^ 2 := by positivity
    linarith
  have hχ : chiP j c x = Q ^ (-(d : ℝ) / 2) := chiP_eq j c x
  have hχ0 := chiP_nonneg j c x
  have hQχ : Q * chiP j c x ≤ 1 := by
    rw [hχ, mul_comm, ← Real.rpow_add_one (by positivity : Q ≠ 0)]
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith)
  have hrQ : side j ^ 2 * Q = side j ^ 2 + ‖x - c‖ ^ 2 := by
    rw [hQ]; field_simp
  have hRX : RX j c x ^ 2 ≤ 2 * (side j ^ 2 * Q) := by
    rw [hrQ]; unfold RX; nlinarith [sq_nonneg (side j - ‖x - c‖)]
  calc (RX j c x * chiP j c x) ^ 2 = RX j c x ^ 2 * chiP j c x ^ 2 := by ring
    _ ≤ 2 * (side j ^ 2 * Q) * chiP j c x ^ 2 := mul_le_mul_of_nonneg_right hRX (sq_nonneg _)
    _ = 2 * side j ^ 2 * (Q * chiP j c x) * chiP j c x := by ring
    _ ≤ 2 * side j ^ 2 * 1 * chiP j c x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQχ (by positivity)) hχ0
    _ = _ := by ring

lemma norm_W_sq_le (hd : 2 ≤ d) {CW : ℝ} (hCW : 0 ≤ CW) {j : ℕ} {c : OneParticle d}
    {W : OneParticle d → OneParticle d} (hW : FieldProps CW j c W) (x : OneParticle d) :
    ‖W x‖ ^ 2 ≤ 2 * CW ^ 2 * side j ^ 2 * chiP j c x := by
  have h1 : ‖W x‖ ≤ CW * (RX j c x * chiP j c x) := by rw [← mul_assoc]; exact hW.2.1 x
  have h0 : 0 ≤ RX j c x * chiP j c x :=
    mul_nonneg (add_nonneg (side_pos j).le (norm_nonneg _)) (chiP_nonneg j c x)
  calc ‖W x‖ ^ 2 ≤ (CW * (RX j c x * chiP j c x)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = CW ^ 2 * (RX j c x * chiP j c x) ^ 2 := by ring
    _ ≤ CW ^ 2 * (2 * side j ^ 2 * chiP j c x) :=
        mul_le_mul_of_nonneg_left (RX_chi_sq_le hd j c x) (sq_nonneg _)
    _ = _ := by ring

lemma norm_W_le (hd : 2 ≤ d) {CW : ℝ} (hCW : 0 ≤ CW) {j : ℕ} {c : OneParticle d}
    {W : OneParticle d → OneParticle d} (hW : FieldProps CW j c W) (x : OneParticle d) :
    ‖W x‖ ≤ 2 * CW * side j := by
  have h1 := norm_W_sq_le hd hCW hW x
  have h2 : 2 * CW ^ 2 * side j ^ 2 * chiP j c x ≤ (2 * CW * side j) ^ 2 := by
    have := chiP_le_one j c x
    have : 0 ≤ 2 * CW ^ 2 * side j ^ 2 := by positivity
    nlinarith
  have hp : 0 ≤ 2 * CW * side j := by have := side_pos j; positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hp two_ne_zero).1 (h1.trans h2)

/-! ### Local fields -/

lemma abs_trig_le (b : Bool) (t : ℝ) : |Kraichnan.trig b t| ≤ 1 := by
  cases b
  · exact Real.abs_sin_le_one t
  · exact Real.abs_cos_le_one t

lemma norm_transvD_le (k : OneParticle d) (m : Fin d) : ‖transvD k m‖ ≤ 2 := by
  unfold transvD
  have he : ‖(EuclideanSpace.single m (1 : ℝ) : OneParticle d)‖ = 1 := by simp
  refine (norm_sub_le _ _).trans ?_
  rw [he, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖k‖ ^ 2)]
  have hi := abs_real_inner_le_norm k (EuclideanSpace.single m (1 : ℝ))
  rw [he, mul_one] at hi
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hk' : 0 < ‖k‖ := norm_pos_iff.2 hk
    have : |inner ℝ k (EuclideanSpace.single m (1 : ℝ))| / ‖k‖ ^ 2 * ‖k‖ ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      nlinarith
    linarith

lemma norm_locField_le (ξ : ℝ) (j : ℕ) (c k : OneParticle d) (m : Fin d) (b : Bool)
    (x : OneParticle d) :
    ‖locField ξ j c k m b x‖ ≤ 2 * ‖k‖ ^ (-((d : ℝ) + ξ) / 2) * profH j c x := by
  unfold locField
  rw [norm_smul, Real.norm_eq_abs]
  have hA : 0 ≤ ‖k‖ ^ (-((d : ℝ) + ξ) / 2) := Real.rpow_nonneg (norm_nonneg _) _
  have hh := profH_nonneg j c x
  rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hh]
  have ht := abs_trig_le b (inner ℝ k x)
  have hT := norm_transvD_le k m
  calc ‖k‖ ^ (-((d : ℝ) + ξ) / 2) * profH j c x * |Kraichnan.trig b (inner ℝ k x)| *
        ‖transvD k m‖ ≤ ‖k‖ ^ (-((d : ℝ) + ξ) / 2) * profH j c x * 1 * 2 := by gcongr
    _ = _ := by ring

lemma rpow_half_sq {t : ℝ} (ht : 0 ≤ t) (p : ℝ) : (t ^ (-p / 2)) ^ 2 = t ^ (-p) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; congr 1; push_cast; ring

end RieszPoincare.Providers.WholeRmesoTest
