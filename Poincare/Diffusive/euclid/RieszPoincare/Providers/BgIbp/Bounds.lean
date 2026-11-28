import RieszPoincare.Providers.BgIbp.Identity
import RieszPoincare.Providers.WholeTail.PairGradient
import RieszPoincare.Providers.WholeTail.OutwardDriftBounds

set_option autoImplicit false

/-!
# Generic bounds for the terms of `eq:eu-background-ibp`

Source L3402–L3418 (the identity), L3432–L3437 (the acceleration correction), L3609–L3640
(the local pair split `Zᵢ − Z_k = γᵢ(uᵢ − u_k) + (γᵢ − γ_k)u_k`, `|Z|`, `∑|Z|²`, `Z·u`, `Z·∇V₀`).

For a background `w` with `‖∇w‖ ≤ L` and an arbitrary `C¹` covariance `γ`:
* `norm_gField_le`: `|Z(x)| ≤ |γ(x)| L`;
* `norm_gField_sub_le`: `|Z(x) − Z(y)| ≤ |γ(x)| |∇w(x) − ∇w(y)| + |γ(x) − γ(y)| L`
  (the split of L3609, generalising the audited `norm_bgField_sub_le` decomposition);
* `abs_gAccel_le`: `|∇γ·∇w| ≤ |∇γ| L`;
* `pt_well_le`, `pt_test_le`, `pt_pair_le`, `pt_accel_le`: pointwise majorants of the four
  right-hand integrands of `gbg_identity` (the pair one off collisions);
* `gbg_abs_le`: the integrated bound
  `|E[F² ∑ᵢ(γΔb + ½∇γ·∇b)(xᵢ)]| ≤ E A₁ + 2 E A₂ + E A₃ + ½ E A₄` for any integrable
  majorants `Aₖ` of the four terms (the pair majorant only `P`-a.e.).
-/

open MeasureTheory Set Filter Topology
open RieszPoincare.EuclidIBP
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.Providers.BgIbp

open RieszPoincare.WholeTail RieszPoincare.WholeTail.Kraichnan RieszPoincare.Providers.PConfining

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-! ### One-particle bounds -/

lemma norm_gField_le {γ w : (E n) → ℝ} {L : ℝ} (hw : ∀ x, ‖fderiv ℝ w x‖ ≤ L) (x : E n) :
    ‖gField γ w x‖ ≤ |γ x| * L := by
  rw [gField, norm_smul, Real.norm_eq_abs, norm_gradient_eq']
  exact mul_le_mul_of_nonneg_left (hw x) (abs_nonneg _)

/-- The pair split `Z(x) − Z(y) = γ(x)(∇w(x) − ∇w(y)) + (γ(x) − γ(y))∇w(y)` (L3609). -/
lemma norm_gField_sub_le {γ w : (E n) → ℝ} {L : ℝ} (hw : ∀ x, ‖fderiv ℝ w x‖ ≤ L)
    (x y : E n) :
    ‖gField γ w x - gField γ w y‖ ≤
      |γ x| * ‖fderiv ℝ w x - fderiv ℝ w y‖ + |γ x - γ y| * L := by
  have hdec : gField γ w x - gField γ w y =
      γ x • (gradient w x - gradient w y) + (γ x - γ y) • gradient w y := by
    simp only [gField, smul_sub, sub_smul]; abel
  rw [hdec]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_gradient_sub_eq,
    norm_gradient_eq']
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hw y) (abs_nonneg _))

lemma abs_gAccel_le {γ w : (E n) → ℝ} {L : ℝ} (hw : ∀ x, ‖fderiv ℝ w x‖ ≤ L) (x : E n) :
    |gAccel γ w x| ≤ ‖fderiv ℝ γ x‖ * L := by
  unfold gAccel
  refine ((fderiv ℝ γ x).le_opNorm (gradient w x)).trans ?_
  rw [norm_gradient_eq']
  exact mul_le_mul_of_nonneg_left (hw x) (norm_nonneg _)

/-! ### Pointwise majorants of the four terms -/

lemma particlePosition_neg' (v : ParticleConfig (n + 1) N) (i : Fin N) :
    ParticlePosition (-v) i = -ParticlePosition v i := by
  ext k; rfl

/-- `|⟨∇(βH), v⟩| ≤ (coupling/N) ∑_{i<j} |xᵢ−xⱼ|^{-s-1}|vᵢ − vⱼ|` off collisions. -/
lemma abs_inner_gradient_pair_le {s coupling : ℝ} (hs : 0 < s) (hc : 0 ≤ coupling)
    {X : ParticleConfig (n + 1) N} (hX : X ∉ CollisionSet (n + 1) N)
    (v : ParticleConfig (n + 1) N) :
    |⟪gradient (PairInteraction (N := N) s coupling 0) X, v⟫| ≤
      coupling / N * ∑ i : Fin N, ∑ j : Fin N, if i < j then
        ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s - 1) *
          ‖ParticlePosition v i - ParticlePosition v j‖ else 0 := by
  have hup := neg_inner_gradient_pair_le hs hc hX v
  have hlo := neg_inner_gradient_pair_le hs hc hX (-v)
  have hT : (∑ i : Fin N, ∑ j : Fin N, if i < j then
      ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s - 1) *
        ‖ParticlePosition (-v) i - ParticlePosition (-v) j‖ else 0) =
      ∑ i : Fin N, ∑ j : Fin N, if i < j then
        ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s - 1) *
          ‖ParticlePosition v i - ParticlePosition v j‖ else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [particlePosition_neg', particlePosition_neg', neg_sub_neg,
      norm_sub_rev (ParticlePosition v j)]
  rw [hT, inner_neg_right, neg_neg] at hlo
  exact abs_le.mpr ⟨by linarith, hlo⟩

/-- Well term: `|F² ∑ᵢ Zᵢ·∇(V₀ − w)(xᵢ)| ≤ F² ∑ᵢ |γᵢ| L (|∇V₀(xᵢ)| + L)`. -/
lemma pt_well_le {V₀ w γ : (E n) → ℝ} {L : ℝ} (hV₀ : Differentiable ℝ V₀)
    (hwd : Differentiable ℝ w) (hw : ∀ x, ‖fderiv ℝ w x‖ ≤ L)
    (F : ParticleConfig (n + 1) N → ℝ) (X : ParticleConfig (n + 1) N) :
    |F X ^ 2 * ∑ i, ⟪ParticlePosition (commonField (N := N) (gField γ w) X) i,
        gradient (fun x => V₀ x - w x) (ParticlePosition X i)⟫| ≤
      F X ^ 2 * ∑ i, |γ (ParticlePosition X i)| * L *
        (‖gradient V₀ (ParticlePosition X i)‖ + L) := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [particlePosition_commonField]
  set x := ParticlePosition X i
  have hg : gradient (fun x => V₀ x - w x) x = gradient V₀ x - gradient w x := by
    have h1 : fderiv ℝ (fun x => V₀ x - w x) x = fderiv ℝ V₀ x - fderiv ℝ w x :=
      fderiv_fun_sub (hV₀ x) (hwd x)
    simp only [gradient, h1, map_sub]
  rw [hg]
  refine (abs_real_inner_le_norm _ _).trans ?_
  refine (mul_le_mul (norm_gField_le hw x) (norm_sub_le _ _) (norm_nonneg _)
    (by have := (norm_nonneg _).trans (hw x); positivity)).trans ?_
  rw [norm_gradient_eq' w x]
  have hL : 0 ≤ L := (norm_nonneg _).trans (hw x)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hw x)) (by positivity)

/-- Test term: `|F ⟨∇F, Y⟩| ≤ |F| |∇F| L (∑ᵢ γᵢ²)^{1/2}`. -/
lemma pt_test_le {w γ : (E n) → ℝ} {L : ℝ} (hw : ∀ x, ‖fderiv ℝ w x‖ ≤ L)
    (F : ParticleConfig (n + 1) N → ℝ) (X : ParticleConfig (n + 1) N) :
    |F X * ⟪gradient F X, commonField (N := N) (gField γ w) X⟫| ≤
      |F X| * ‖gradient F X‖ * (L * √(∑ i, γ (ParticlePosition X i) ^ 2)) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hw 0)
  have hY : ‖commonField (N := N) (gField γ w) X‖ ≤ L * √(∑ i, γ (ParticlePosition X i) ^ 2) := by
    have hsq : ‖commonField (N := N) (gField γ w) X‖ ^ 2 ≤
        (L * √(∑ i, γ (ParticlePosition X i) ^ 2)) ^ 2 := by
      rw [norm_sq_config, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [particlePosition_commonField]
      have h := norm_gField_le (γ := γ) hw (ParticlePosition X i)
      have h0 := norm_nonneg (gField γ w (ParticlePosition X i))
      calc ‖gField γ w (ParticlePosition X i)‖ ^ 2 ≤ (|γ (ParticlePosition X i)| * L) ^ 2 :=
            pow_le_pow_left₀ h0 h 2
        _ = L ^ 2 * γ (ParticlePosition X i) ^ 2 := by rw [mul_pow, sq_abs]; ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  rw [abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_left hY (norm_nonneg _)

/-- Pair term, off collisions: `|F² ⟨∇(βH), Y⟩| ≤ F² (coupling/N) ∑_{i<j} ρ^{-s-1}
(|γᵢ| |∇w(xᵢ) − ∇w(xⱼ)| + |γᵢ − γⱼ| L)`. -/
lemma pt_pair_le {w γ : (E n) → ℝ} {L : ℝ} (hw : ∀ x, ‖fderiv ℝ w x‖ ≤ L) {s coupling : ℝ}
    (hs : 0 < s) (hc : 0 ≤ coupling) (F : ParticleConfig (n + 1) N → ℝ)
    {X : ParticleConfig (n + 1) N} (hX : X ∉ CollisionSet (n + 1) N) :
    |F X ^ 2 * ⟪gradient (PairInteraction (N := N) s coupling 0) X,
        commonField (N := N) (gField γ w) X⟫| ≤
      F X ^ 2 * (coupling / N * ∑ i : Fin N, ∑ j : Fin N, if i < j then
        ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s - 1) *
          (|γ (ParticlePosition X i)| *
              ‖fderiv ℝ w (ParticlePosition X i) - fderiv ℝ w (ParticlePosition X j)‖ +
            |γ (ParticlePosition X i) - γ (ParticlePosition X j)| * L) else 0) := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((abs_inner_gradient_pair_le hs hc hX _).trans ?_)
    (sq_nonneg _)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
    (by positivity)
  split_ifs
  · rw [particlePosition_commonField, particlePosition_commonField]
    exact mul_le_mul_of_nonneg_left (norm_gField_sub_le hw _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  · exact le_rfl

/-- Acceleration term: `|F² ∑ᵢ ∇γ·∇w(xᵢ)| ≤ F² L ∑ᵢ |∇γ(xᵢ)|`. -/
lemma pt_accel_le {w γ : (E n) → ℝ} {L : ℝ} (hw : ∀ x, ‖fderiv ℝ w x‖ ≤ L)
    (F : ParticleConfig (n + 1) N → ℝ) (X : ParticleConfig (n + 1) N) :
    |F X ^ 2 * ∑ i, gAccel γ w (ParticlePosition X i)| ≤
      F X ^ 2 * (L * ∑ i, ‖fderiv ℝ γ (ParticlePosition X i)‖) := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)) (sq_nonneg _)
  rw [mul_comm L]; exact abs_gAccel_le hw _

/-! ### The integrated bound -/

lemma abs_integral_le_of' {α : Type*} [MeasurableSpace α] {μ : Measure α} {g h : α → ℝ}
    (hg : Integrable g μ) (hh : Integrable h μ) (hle : ∀ᵐ x ∂μ, |g x| ≤ h x) :
    |∫ x, g x ∂μ| ≤ ∫ x, h x ∂μ :=
  (abs_integral_le_integral_abs).trans (integral_mono_ae hg.abs hh hle)

/-- **Generic bound for `eq:eu-background-ibp`.**  For integrable majorants `A₁,…,A₄` of the
well, test, pair (`P`-a.e.) and acceleration terms,
`|E[F² ∑ᵢ(γΔw + ½∇γ·∇w)(xᵢ)]| ≤ E A₁ + 2 E A₂ + E A₃ + ½ E A₄`. -/
theorem gbg_abs_le (hN : 0 < N) {s coupling : ℝ} (hs : 0 < s) (hc : 0 ≤ coupling)
    {V₀ w γ : (E n) → ℝ} (hV₀ : ContDiff ℝ 1 V₀) (hw : ContDiff ℝ 2 w) (hγ : ContDiff ℝ 1 γ)
    {F : ParticleConfig (n + 1) N → ℝ} (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F)
    {A₁ A₂ A₃ A₄ : ParticleConfig (n + 1) N → ℝ}
    (hA₁ : Integrable A₁ (GibbsLaw (N := N) (ReferenceLaw (fun x => V₀ x - w x) (fun _ => 1))
      s coupling 0))
    (hA₂ : Integrable A₂ (GibbsLaw (N := N) (ReferenceLaw (fun x => V₀ x - w x) (fun _ => 1))
      s coupling 0))
    (hA₃ : Integrable A₃ (GibbsLaw (N := N) (ReferenceLaw (fun x => V₀ x - w x) (fun _ => 1))
      s coupling 0))
    (hA₄ : Integrable A₄ (GibbsLaw (N := N) (ReferenceLaw (fun x => V₀ x - w x) (fun _ => 1))
      s coupling 0))
    (h₁ : ∀ X, |F X ^ 2 * ∑ i, ⟪ParticlePosition (commonField (N := N) (gField γ w) X) i,
      gradient (fun x => V₀ x - w x) (ParticlePosition X i)⟫| ≤ A₁ X)
    (h₂ : ∀ X, |F X * ⟪gradient F X, commonField (N := N) (gField γ w) X⟫| ≤ A₂ X)
    (h₃ : ∀ᵐ X ∂(GibbsLaw (N := N) (ReferenceLaw (fun x => V₀ x - w x) (fun _ => 1))
      s coupling 0), |F X ^ 2 * ⟪gradient (PairInteraction (N := N) s coupling 0) X,
        commonField (N := N) (gField γ w) X⟫| ≤ A₃ X)
    (h₄ : ∀ X, |F X ^ 2 * ∑ i, gAccel γ w (ParticlePosition X i)| ≤ A₄ X) :
    |∫ X, F X ^ 2 * ∑ i, gSecond γ w (ParticlePosition X i)
        ∂(GibbsLaw (N := N) (ReferenceLaw (fun x => V₀ x - w x) (fun _ => 1)) s coupling 0)| ≤
      ∫ X, A₁ X ∂(GibbsLaw (N := N) (ReferenceLaw (fun x => V₀ x - w x) (fun _ => 1))
          s coupling 0) +
        2 * ∫ X, A₂ X ∂(GibbsLaw (N := N) (ReferenceLaw (fun x => V₀ x - w x) (fun _ => 1))
          s coupling 0) +
        ∫ X, A₃ X ∂(GibbsLaw (N := N) (ReferenceLaw (fun x => V₀ x - w x) (fun _ => 1))
          s coupling 0) +
        1 / 2 * ∫ X, A₄ X ∂(GibbsLaw (N := N) (ReferenceLaw (fun x => V₀ x - w x) (fun _ => 1))
          s coupling 0) := by
  obtain ⟨-, i1, i2, i3, i4, hid⟩ := gbg_identity hN hs hc hV₀ hw hγ hF hFc
  rw [hid]
  have e1 := abs_integral_le_of' i1 hA₁ (Eventually.of_forall h₁)
  have e2 := abs_integral_le_of' i2 hA₂ (Eventually.of_forall h₂)
  have e3 := abs_integral_le_of' i3 hA₃ h₃
  have e4 := abs_integral_le_of' i4 hA₄ (Eventually.of_forall h₄)
  set a := ∫ X, F X ^ 2 * ∑ i, ⟪ParticlePosition (commonField (N := N) (gField γ w) X) i,
      gradient (fun x => V₀ x - w x) (ParticlePosition X i)⟫
      ∂(GibbsLaw (N := N) (ReferenceLaw (fun x => V₀ x - w x) (fun _ => 1)) s coupling 0)
  set b := ∫ X, F X * ⟪gradient F X, commonField (N := N) (gField γ w) X⟫
      ∂(GibbsLaw (N := N) (ReferenceLaw (fun x => V₀ x - w x) (fun _ => 1)) s coupling 0)
  set c := ∫ X, F X ^ 2 * ⟪gradient (PairInteraction (N := N) s coupling 0) X,
      commonField (N := N) (gField γ w) X⟫
      ∂(GibbsLaw (N := N) (ReferenceLaw (fun x => V₀ x - w x) (fun _ => 1)) s coupling 0)
  set e := ∫ X, F X ^ 2 * ∑ i, gAccel γ w (ParticlePosition X i)
      ∂(GibbsLaw (N := N) (ReferenceLaw (fun x => V₀ x - w x) (fun _ => 1)) s coupling 0)
  have := abs_le.1 e1; have := abs_le.1 e2; have := abs_le.1 e3; have := abs_le.1 e4
  rw [abs_le]; constructor <;> linarith

end RieszPoincare.Providers.BgIbp
