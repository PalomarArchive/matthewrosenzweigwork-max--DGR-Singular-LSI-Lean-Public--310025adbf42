module

public import RieszPoincare.Providers.SmoothCase.MidFreq.Potential
public import RieszPoincare.Providers.SmoothCase.MiddleCore.Assembly

@[expose] public section

set_option autoImplicit false

/-!
# Per-member bounds of the localized family by `w_k = |k|^{-d-ξ}` (source L1070–L1075)

For every member `v` of `locField d j c ξ R` (with constants depending only on `d, s, a, b, j, c`):
* `|D_v div D_v| ≤ w_k N C` (`v·∇ div v` carries no `|k|`, L1047–L1053);
* `|D_v² U(X)| ≤ w_k (N A₀ + β N⁻¹ ∑_{i<k} (A₁ ρ_{ik}^{-s-1} + A₂ ρ_{ik}^{-s-2}))` off collisions
  (the summed pair terms are dominated by `C(|D²g| + |∇g|)`, L1071–L1073);
* `|D_v F|² ≤ w_k N C_F` for a smooth test `F`.
-/

open MeasureTheory Real Set Filter Topology Finset
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.SmoothCase.MidFreq

open RieszPoincareDraft RieszPoincare.Providers.TorusIBP RieszPoincare.Providers.TorusKernel
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.SmoothCase.MiddleCore

variable {d N : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

lemma abs_pairSum_le {f g : Fin N → Fin N → ℝ} (h : ∀ i k, i < k → |f i k| ≤ g i k) :
    |∑ i, ∑ k, (if i < k then f i k else 0)| ≤ ∑ i, ∑ k, (if i < k then g i k else 0) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  split_ifs with hik
  · exact h i k hik
  · simp

/-- Kernel derivative bounds at the difference of `[0,1)^d` representatives. -/
lemma kernel_bounds_rep (hd : 2 ≤ d) {s a : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ)) (ha : 0 < a) :
    ∃ G₁ G₂ : ℝ, 0 ≤ G₁ ∧ 0 ≤ G₂ ∧ ∀ x y : UnitAddTorus (Fin d), x ≠ y →
      ‖fderiv ℝ (fun z : E d => RieszKernel d s a 0 (torusProj d z))
          (torusRep d x - torusRep d y)‖ ≤ G₁ * torusDist x y ^ (-(s + 1)) ∧
      ∀ u : E d, |fderiv ℝ (fderiv ℝ (fun z : E d => RieszKernel d s a 0 (torusProj d z)))
          (torusRep d x - torusRep d y) u u| ≤
        (d : ℝ) ^ 2 * G₂ * torusDist x y ^ (-(s + 2)) * ‖u‖ ^ 2 := by
  obtain ⟨G₁, hG₁, h1⟩ := kernel_D1_cell_bound hd hs0 hsd ha
  obtain ⟨G₂, hG₂, h2⟩ := kernel_D2_cell_bound hd hs0 hsd ha
  refine ⟨G₁, G₂, hG₁, hG₂, fun x y hxy => ?_⟩
  obtain ⟨n, hn⟩ := torusRep_sub_eq x y
  set G : (E d) → ℝ := fun z => RieszKernel d s a 0 (torusProj d z)
  have hF : ∀ z, G (z + WithLp.toLp 2 (fun j => (n j : ℝ))) = G z := fun z =>
    lift_periodic (RieszKernel d s a 0) n z
  have hz0 : shortLift d (x - y) ≠ 0 := shortLift_ne_zero (sub_ne_zero.mpr hxy)
  have hc := abs_shortLift_le (x - y)
  rw [hn, fderiv_periodic hF, fderiv_fderiv_periodic hF, torusDist_eq]
  refine ⟨h1 _ hz0 hc, fun u => ?_⟩
  have := abs_bilin_le_of_entries (fderiv ℝ (fderiv ℝ G) (shortLift d (x - y)))
    (M := G₂ * ‖shortLift d (x - y)‖ ^ (-s - 2)) (fun i k => h2 _ hz0 hc i k) u
  have e : -s - 2 = -(s + 2) := by ring
  rw [e] at this
  calc _ ≤ (d : ℝ) ^ 2 * (G₂ * ‖shortLift d (x - y)‖ ^ (-(s + 2))) * ‖u‖ ^ 2 := this
    _ = _ := by ring

/-- `|D_v div D_v| ≤ w_k N C`. -/
theorem abs_divDer_le (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (v : LocIdx d R) (X : Configuration d N),
      |commonDeriv (locField d j c ξ R v) (commonDiv (N := N) (locField d j c ξ R v)) X| ≤
        rieszWeight d ξ v.1.1 * (N * C) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hprof⟩ := exists_profile_bounds j c (d := d)
  refine ⟨C₂, hC₂, fun N v X => ?_⟩
  rw [commonDeriv_commonDiv_locField j c ξ hR v X]
  have hl := lamK_nonneg ξ v.1.1 (d := d)
  have hterm : ∀ i, |lamK d ξ v.1.1 * trigF v.2.2 (2 * π * ⟪freqVec v.1.1, torusRep d (X i)⟫) *
      (phiL d j c ξ v (torusRep d (X i)) *
        fderiv ℝ (fderiv ℝ (HL d j c)) (torusRep d (X i)) (wv v) (wv v))| ≤
      rieszWeight d ξ v.1.1 * C₂ := fun i => by
    have h1 := abs_trigF_le v.2.2 (2 * π * ⟪freqVec v.1.1, torusRep d (X i)⟫)
    have h2 := abs_phiL_le j c ξ v (torusRep d (X i))
    have h3 := (hprof (X i)).2 (wv v) (wv v)
    have hw := norm_wv_le v
    have h3' : |fderiv ℝ (fderiv ℝ (HL d j c)) (torusRep d (X i)) (wv v) (wv v)| ≤ C₂ :=
      h3.trans (by
        calc C₂ * ‖wv v‖ * ‖wv v‖ ≤ C₂ * 1 * 1 := by gcongr
          _ = C₂ := by ring)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hl, ← lamK_sq]
    calc lamK d ξ v.1.1 * |trigF v.2.2 (2 * π * ⟪freqVec v.1.1, torusRep d (X i)⟫)| *
          (|phiL d j c ξ v (torusRep d (X i))| *
            |fderiv ℝ (fderiv ℝ (HL d j c)) (torusRep d (X i)) (wv v) (wv v)|)
        ≤ lamK d ξ v.1.1 * 1 * (lamK d ξ v.1.1 * C₂) := by gcongr
      _ = _ := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |_| ≤ ∑ _i : Fin N, rieszWeight d ξ v.1.1 * C₂ := Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by simp; ring

/-- `|D_v F|² ≤ w_k N C_F²`. -/
theorem sq_commonDeriv_le (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ}
    {F : Configuration d N → ℝ} {CF : ℝ} (hCF : ∀ X, ‖CoordinateGradient F X‖ ≤ CF)
    (v : LocIdx d R) (X : Configuration d N) :
    commonDeriv (locField d j c ξ R v) F X ^ 2 ≤ rieszWeight d ξ v.1.1 * (N * CF ^ 2) := by
  have hcf : ‖commonField (N := N) (locField d j c ξ R v) X‖ ^ 2 ≤ N * lamK d ξ v.1.1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have : ∀ i : Fin N, ∑ a : Fin d, ‖commonField (N := N) (locField d j c ξ R v) X (i, a)‖ ^ 2
        = ‖locField d j c ξ R v (X i)‖ ^ 2 := fun i => by
      rw [EuclideanSpace.norm_sq_eq]; rfl
    simp only [this]
    calc ∑ i, ‖locField d j c ξ R v (X i)‖ ^ 2 ≤ ∑ _i : Fin N, lamK d ξ v.1.1 ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
            (norm_locField_le j c ξ v _) 2
      _ = _ := by simp
  have h1 : |commonDeriv (locField d j c ξ R v) F X| ≤
      ‖CoordinateGradient F X‖ * ‖commonField (N := N) (locField d j c ξ R v) X‖ :=
    abs_real_inner_le_norm _ _
  have h0 : 0 ≤ CF := (norm_nonneg _).trans (hCF X)
  rw [← sq_abs, ← lamK_sq]
  calc |commonDeriv (locField d j c ξ R v) F X| ^ 2
      ≤ (‖CoordinateGradient F X‖ * ‖commonField (N := N) (locField d j c ξ R v) X‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = ‖CoordinateGradient F X‖ ^ 2 * ‖commonField (N := N) (locField d j c ξ R v) X‖ ^ 2 := by
        ring
    _ ≤ CF ^ 2 * (N * lamK d ξ v.1.1 ^ 2) := by gcongr; exact hCF X
    _ = _ := by ring

/-- `|D_v² U| ≤ w_k M(X)` off collisions. -/
theorem abs_secondU_le (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) {β : ℝ} (hβ : 0 ≤ β) {b : UnitAddTorus (Fin d) → ℝ}
    (hb : ContDiff ℝ ∞ (fun z => b (torusProj d z))) (j : ℕ) (c : UnitAddTorus (Fin d))
    (ξ : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ A₀ A₁ A₂ : ℝ, 0 ≤ A₀ ∧ 0 ≤ A₁ ∧ 0 ≤ A₂ ∧ ∀ (N : ℕ) (v : LocIdx d R)
      (X : Configuration d N), X ∉ CollisionSet d N →
      |commonDeriv (locField d j c ξ R v)
          (commonDeriv (locField d j c ξ R v) (Upot d s a N β b)) X| ≤
        rieszWeight d ξ v.1.1 * (N * A₀ + β * ((N : ℝ)⁻¹ * ∑ i, ∑ k, if i < k then
          A₁ * torusDist (X i) (X k) ^ (-(s + 1)) + A₂ * torusDist (X i) (X k) ^ (-(s + 2))
          else 0)) := by
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨C₁, C₂, hC₁, hC₂, hprof⟩ := exists_profile_bounds j c (d := d)
  obtain ⟨B₁, B₂, hB₁, hB₂, hbb⟩ := exists_box_bounds hb
  obtain ⟨G₁, G₂, hG₁, hG₂, hker⟩ := kernel_bounds_rep hd hs0 hsd ha
  refine ⟨B₁ * C₁ + B₂, 2 * C₁ * G₁, 4 * (d : ℝ) ^ 2 * G₂, by positivity, by positivity,
    by positivity, fun N v X hX => ?_⟩
  set w := rieszWeight d ξ v.1.1
  set lam := lamK d ξ v.1.1
  set V := locField d j c ξ R v
  have hl0 : 0 ≤ lam := lamK_nonneg ξ _
  have hlw : lam ^ 2 = w := lamK_sq ξ _
  have hw0 : 0 ≤ w := by rw [← hlw]; positivity
  have hV : ∀ x, ‖V x‖ ≤ lam := norm_locField_le j c ξ v
  have hst : ∀ x, ‖fderiv ℝ (fun z => V (torusProj d z)) (torusRep d x) (V x)‖ ≤ w * C₁ :=
    fun x => by
      have h := fderiv_vL_self j c ξ hR v (torusRep d x)
      rw [torusProj_torusRep] at h
      rw [h, norm_smul, Real.norm_eq_abs, abs_mul]
      have h1 := abs_phiL_le j c ξ v (torusRep d x)
      have h2 := abs_psiL_le j c ξ v (torusRep d x) (hprof x).1
      have h3 := norm_wv_le v
      calc |phiL d j c ξ v (torusRep d x)| * |psiL d j c ξ v (torusRep d x)| * ‖wv v‖
          ≤ lam * (lam * C₁) * 1 := by gcongr
        _ = w * C₁ := by rw [← hlw]; ring
  rw [← upot_eq, commonDeriv2_potential_general hsd (fun x => Real.exp (b x)) b
    (fun x => Real.log_exp _) hb V (contDiff_locField_lift j c ξ v) hX]
  -- one-body part
  have hone : |∑ i, (fderiv ℝ (fun z => b (torusProj d z)) (torusRep d (X i))
        (fderiv ℝ (fun z => V (torusProj d z)) (torusRep d (X i)) (V (X i))) +
      fderiv ℝ (fderiv ℝ (fun z => b (torusProj d z))) (torusRep d (X i)) (V (X i)) (V (X i)))|
      ≤ w * (N * (B₁ * C₁ + B₂)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |_| ≤ ∑ _i : Fin N, w * (B₁ * C₁ + B₂) := Finset.sum_le_sum fun i _ => by
          refine (abs_add_le _ _).trans ?_
          have e1 : |fderiv ℝ (fun z => b (torusProj d z)) (torusRep d (X i))
              (fderiv ℝ (fun z => V (torusProj d z)) (torusRep d (X i)) (V (X i)))| ≤
              B₁ * (w * C₁) := by
            rw [← Real.norm_eq_abs]
            refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
            exact mul_le_mul (hbb (X i)).1 (hst (X i)) (norm_nonneg _) hB₁
          have e2 := (hbb (X i)).2 (V (X i)) (V (X i))
          have e2' : B₂ * ‖V (X i)‖ * ‖V (X i)‖ ≤ B₂ * w := by
            rw [← hlw, sq, ← mul_assoc]
            have := hV (X i)
            gcongr
          linarith
      _ = _ := by simp; ring
  -- pair part
  have hpair : |∑ i, ∑ k, (if i < k then
        (fderiv ℝ (fun z => RieszKernel d s a 0 (torusProj d z))
            (torusRep d (X i) - torusRep d (X k))
            (fderiv ℝ (fun z => V (torusProj d z)) (torusRep d (X i)) (V (X i)) -
              fderiv ℝ (fun z => V (torusProj d z)) (torusRep d (X k)) (V (X k))) +
          fderiv ℝ (fderiv ℝ (fun z => RieszKernel d s a 0 (torusProj d z)))
            (torusRep d (X i) - torusRep d (X k)) (V (X i) - V (X k)) (V (X i) - V (X k)))
        else 0)| ≤
      w * ∑ i, ∑ k, (if i < k then 2 * C₁ * G₁ * torusDist (X i) (X k) ^ (-(s + 1)) +
          4 * (d : ℝ) ^ 2 * G₂ * torusDist (X i) (X k) ^ (-(s + 2)) else 0) := by
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    refine abs_pairSum_le fun i k hik => ?_
    have hne : X i ≠ X k := fun h => hX ⟨i, k, hik, h⟩
    obtain ⟨k1, k2⟩ := hker (X i) (X k) hne
    have hρ : 0 ≤ torusDist (X i) (X k) ^ (-(s + 1)) := by
      have := torusDist_nonneg (X i) (X k); positivity
    have hρ2 : 0 ≤ torusDist (X i) (X k) ^ (-(s + 2)) := by
      have := torusDist_nonneg (X i) (X k); positivity
    refine (abs_add_le _ _).trans ?_
    have t1 : |fderiv ℝ (fun z => RieszKernel d s a 0 (torusProj d z))
        (torusRep d (X i) - torusRep d (X k))
        (fderiv ℝ (fun z => V (torusProj d z)) (torusRep d (X i)) (V (X i)) -
          fderiv ℝ (fun z => V (torusProj d z)) (torusRep d (X k)) (V (X k)))| ≤
        w * (2 * C₁ * G₁ * torusDist (X i) (X k) ^ (-(s + 1))) := by
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have hd2 := (norm_sub_le _ _).trans (add_le_add (hst (X i)) (hst (X k)))
      calc _ ≤ G₁ * torusDist (X i) (X k) ^ (-(s + 1)) * (w * C₁ + w * C₁) :=
            mul_le_mul k1 hd2 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have t2 : |fderiv ℝ (fderiv ℝ (fun z => RieszKernel d s a 0 (torusProj d z)))
        (torusRep d (X i) - torusRep d (X k)) (V (X i) - V (X k)) (V (X i) - V (X k))| ≤
        w * (4 * (d : ℝ) ^ 2 * G₂ * torusDist (X i) (X k) ^ (-(s + 2))) := by
      refine (k2 _).trans ?_
      have hδ : ‖V (X i) - V (X k)‖ ≤ 2 * lam :=
        (norm_sub_le _ _).trans (by linarith [hV (X i), hV (X k)])
      have hδ2 : ‖V (X i) - V (X k)‖ ^ 2 ≤ 4 * w := by
        rw [← hlw]
        calc ‖V (X i) - V (X k)‖ ^ 2 ≤ (2 * lam) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hδ 2
          _ = 4 * lam ^ 2 := by ring
      calc (d : ℝ) ^ 2 * G₂ * torusDist (X i) (X k) ^ (-(s + 2)) * ‖V (X i) - V (X k)‖ ^ 2
          ≤ (d : ℝ) ^ 2 * G₂ * torusDist (X i) (X k) ^ (-(s + 2)) * (4 * w) := by gcongr
        _ = _ := by ring
    linarith
  -- combine
  have hNinv : 0 ≤ (N : ℝ)⁻¹ := by positivity
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_of_nonneg hβ, abs_mul, abs_of_nonneg hNinv]
  have hp2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpair hNinv) hβ
  have e : w * (N * (B₁ * C₁ + B₂) + β * ((N : ℝ)⁻¹ * ∑ i, ∑ k, if i < k then
      2 * C₁ * G₁ * torusDist (X i) (X k) ^ (-(s + 1)) +
        4 * (d : ℝ) ^ 2 * G₂ * torusDist (X i) (X k) ^ (-(s + 2)) else 0)) =
      w * (N * (B₁ * C₁ + B₂)) + β * ((N : ℝ)⁻¹ * (w * ∑ i, ∑ k, if i < k then
      2 * C₁ * G₁ * torusDist (X i) (X k) ^ (-(s + 1)) +
        4 * (d : ℝ) ^ 2 * G₂ * torusDist (X i) (X k) ^ (-(s + 2)) else 0)) := by ring
  rw [e]
  linarith

end RieszPoincare.Providers.SmoothCase.MidFreq
