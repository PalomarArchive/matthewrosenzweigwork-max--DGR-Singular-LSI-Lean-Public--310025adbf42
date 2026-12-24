module

public import RieszPoincare.Providers.SmoothCase.MicroLevel.Level
public import RieszPoincare.Providers.SmoothCase.DensityBounds

@[expose] public section

set_option autoImplicit false

/-!
# `eq:microsum`, per-level estimate: assembly (source L1515–L1530)

INTERNAL PROVIDER STATEMENT (no frozen counterpart).

`microLevel_of_parts : WidthsStmt → ApplyDiluteStmt → ViolationProbStmt → Micro.MicroLevelStmt`:
the unconditioning `eq:microsum#unconditioning` (`level_bound`: fibre inequality from the
conditional Poincaré bound and the conditional violation probability, disintegration over the
mobile set, averaging over widths, summation over tiles) followed by the scale arithmetic
`ℓ² ≤ 4 r^{2α_mic}` and `ℓ^{-d} p(r) ≤ C^{M+1} r^{(1-α_mic)(d-u)M - d}` (L1528–L1530).
Combined with `Micro.microsum_of_level` this gives `MicrosumStmt`.
-/

open MeasureTheory Finset Set
open scoped ENNReal

namespace RieszPoincare.Providers.SmoothCase.MicroLevel

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.PeriodicBulk
  RieszPoincare.Providers.PeriodicBulk.Assembly3 RieszPoincare.Providers.PeriodicBulk.Assembly4
  RieszPoincare.Providers.PeriodicBulk.Assembly5

/-- `ℓ = 2^{-⌊α j⌋}` lies in `[r^α, 2 r^α]`, `r = 2^{-j}` (L1421). -/
lemma ell_bounds {αm : ℝ} (hα0 : 0 ≤ αm) (j : ℕ) :
    (((2 : ℝ) ^ j)⁻¹) ^ αm ≤ ell αm j ∧ ell αm j ≤ 2 * (((2 : ℝ) ^ j)⁻¹) ^ αm := by
  have hx0 : 0 ≤ αm * j := by positivity
  have h1 : ((tileLevel αm j : ℕ) : ℝ) ≤ αm * j := Nat.floor_le hx0
  have h2 : αm * j < ((tileLevel αm j : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have er : (((2 : ℝ) ^ j)⁻¹) ^ αm = (2 : ℝ) ^ (-(αm * j)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
    ring_nf
  have el : ell αm j = (2 : ℝ) ^ (-((tileLevel αm j : ℕ) : ℝ)) := by
    rw [ell, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
  rw [er, el]
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · have : (2 : ℝ) * (2 : ℝ) ^ (-(αm * j)) = (2 : ℝ) ^ (1 - αm * j) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_neg (by norm_num)]
      ring
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

lemma tileLevel_le {αm : ℝ} (hα0 : 0 ≤ αm) (hα1 : αm ≤ 1) (j : ℕ) : tileLevel αm j ≤ j := by
  have h1 : ((tileLevel αm j : ℕ) : ℝ) ≤ αm * j := Nat.floor_le (by positivity)
  have h2 : αm * (j : ℝ) ≤ j := by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  exact_mod_cast h1.trans h2

/-- The second-moment coefficient (L1528–L1530):
`ℓ^{-d} · C (ℓ/r)^d [C (r/ℓ)^{e}]^M ≤ C^{M+1} r^{(1-α) e M - d}` for `r^α ≤ ℓ`. -/
lemma scale_arith {r ℓ αm e Cv : ℝ} (M d : ℕ) (hr0 : 0 < r) (hlo : r ^ αm ≤ ℓ) (he : 0 ≤ e)
    (hCv : 0 ≤ Cv) :
    (ℓ⁻¹) ^ d * (Cv * (ℓ / r) ^ d * (Cv * (r / ℓ) ^ e) ^ M) ≤
      Cv ^ (M + 1) * r ^ ((1 - αm) * e * M - d) := by
  have hrα : 0 < r ^ αm := Real.rpow_pos_of_pos hr0 _
  have hℓ0 : 0 < ℓ := hrα.trans_le hlo
  have h1 : (ℓ⁻¹) ^ d * (ℓ / r) ^ d = r ^ (-(d : ℝ)) := by
    rw [← mul_pow, Real.rpow_neg hr0.le, Real.rpow_natCast, ← inv_pow]
    congr 1
    field_simp
  have hq : r / ℓ ≤ r ^ (1 - αm) := by
    rw [Real.rpow_sub hr0, Real.rpow_one]
    exact div_le_div_of_nonneg_left hr0.le hrα hlo
  have h2 : ((r / ℓ) ^ e) ^ M ≤ r ^ ((1 - αm) * e * M) := by
    have h3 : (r / ℓ) ^ e ≤ r ^ ((1 - αm) * e) := by
      rw [Real.rpow_mul hr0.le]
      exact Real.rpow_le_rpow (by positivity) hq he
    calc ((r / ℓ) ^ e) ^ M ≤ (r ^ ((1 - αm) * e)) ^ M :=
          pow_le_pow_left₀ (by positivity) h3 M
      _ = r ^ ((1 - αm) * e * M) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
  calc (ℓ⁻¹) ^ d * (Cv * (ℓ / r) ^ d * (Cv * (r / ℓ) ^ e) ^ M)
      = Cv ^ (M + 1) * (((ℓ⁻¹) ^ d * (ℓ / r) ^ d) * ((r / ℓ) ^ e) ^ M) := by
        rw [mul_pow]; ring
    _ ≤ Cv ^ (M + 1) * (r ^ (-(d : ℝ)) * r ^ ((1 - αm) * e * M)) := by
        rw [h1]
        gcongr
    _ = Cv ^ (M + 1) * r ^ ((1 - αm) * e * M - d) := by
        rw [← Real.rpow_add hr0]; ring_nf

/-- **`eq:microsum` per-level estimate from the parts** (L1515–L1530). -/
theorem microLevel_of_parts (hWid : WidthsStmt) (hAD : ApplyDiluteStmt)
    (hVP : ViolationProbStmt) : Micro.MicroLevelStmt := by
  intro d hd s a B L κ α hs hsd ha hL z η hz hzη hηu
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  set u : ℝ := ((d : ℝ) + s) / 2 with hu
  have hu0 : 0 < u := by rw [hu]; linarith
  have hden : 0 < (2 * s + 3 + 1) * u - s := by nlinarith
  have hz0 : 0 < z := lt_trans (div_pos (by linarith) hden) hz
  have hη0 : 0 < η := hz0.trans hzη
  set αm := z / η with hαm
  have hα0 : 0 < αm := div_pos hz0 hη0
  have hα1 : αm < 1 := by rw [hαm, div_lt_one hη0]; exact hzη
  refine ⟨1, 1, fun K hK M hM haM => ?_⟩
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨c₀, C₁, hc₀, hC₁, hW⟩ := hWid d u K αm 5 M hu0 hK0 hα0 hα1 le_rfl
  obtain ⟨Cad, hCad, N₁, hA⟩ := hAD d hd s a B L κ α K M hs hsd ha hL hK0 z η hz hzη hηu
    c₀ C₁ 5 hc₀ hC₁ le_rfl
  obtain ⟨Cv, hCv, N₂, hV⟩ := hVP d s K M hs0 hsd (by linarith) hM z η hz0 hzη C₁ Cad hC₁ hCad
  refine ⟨256 * 6 ^ d * Cad + 4 * Cv ^ (M + 1), by positivity, max N₁ N₂, ?_⟩
  intro N hN hN2 β hβ hβB b b₁ b₂ b₃ c₀' hr f hf hsym j hj hrj
  have hN₁ : N₁ ≤ N := le_of_max_le_left hN
  have hN₂ : N₂ ≤ N := le_of_max_le_right hN
  -- the reference density
  obtain ⟨hbm, hbb⟩ := smoothRef_bounds hL hr
  set q : UnitAddTorus (Fin d) → ℝ := fun y => Real.exp (b y) with hqdef
  have hqm : Measurable q := Real.measurable_exp.comp hbm
  have hq : ∀ y, 0 ≤ q y ∧ q y ≤ Real.exp (densBound d L) := fun y =>
    ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 (hbb y).2⟩
  have hq1 : 0 < ∫ y, q y := by rw [hqdef, hr.1]; exact one_pos
  set i := tileLevel αm j with hi
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹ with hrdef
  set ℓ : ℝ := ell αm j with hℓdef
  have hr0 : 0 < r := by positivity
  have hℓeq : ℓ = ((2 : ℝ) ^ i)⁻¹ := rfl
  obtain ⟨hℓlo, hℓhi⟩ := ell_bounds hα0.le j
  have hij : i ≤ j := tileLevel_le hα0.le hα1.le j
  set D := Dpop N u ℓ with hD
  set p : ℝ := Cv * (ℓ / r) ^ d * (Cv * (r / ℓ) ^ ((d : ℝ) - u)) ^ M with hp
  have hℓ0 : 0 < ℓ := by rw [hℓeq]; positivity
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hgm := Assembly.measurable_rieszKernel hd a hs0.le hsd ha
  obtain ⟨cg, hcg, hgl⟩ := Assembly.rieszKernel_lower hd a hs0.le hsd ha
  obtain ⟨-, hfm, ⟨Mf, hMf⟩, -, ⟨Me, hMe⟩⟩ := Assembly.smoothCore_lift hf
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  set W := GibbsWeight (N := N) (RieszKernel d s a 0) q β with hWdef
  have hWm : Measurable W :=
    RieszPoincare.Providers.TorusKernel.gibbsWeight_measurable _ q hgm hqm β
  have hW0 : ∀ Z, 0 ≤ W Z := fun Z =>
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (hq _).1)
  have hWb : ∀ Z, W Z ≤ Real.exp (β * cg * N) * Real.exp (densBound d L) ^ N :=
    fun Z => gibbsWeight_le _ q hcg hgl hq hβ Z
  have hlev := level_bound (N := N) hd hs0.le hsd ha hqm hq hq1 hβ (K := K) (M := M) (u := u)
    (j := j) (i := i) hij (ρU := 5 * ℓ / 2) (δ := c₀ * ℓ / D) (nmax := C₁ * D) hf hCad hp0
    (fun x X hX => hW N j X hX x) ?_
  · -- the scale arithmetic
    have hE0 : 0 ≤ energy f (smoothLaw d s a N β b) := integral_nonneg fun X => sq_nonneg _
    have hQ0 : 0 ≤ ∫ X, f X ^ 2 ∂(smoothLaw d s a N β b) := integral_nonneg fun X => sq_nonneg _
    have hℓ2 : ℓ ^ 2 ≤ 4 * r ^ (2 * αm) := by
      have h := pow_le_pow_left₀ hℓ0.le hℓhi 2
      have e : (2 * r ^ αm) ^ 2 = 4 * r ^ (2 * αm) := by
        rw [mul_pow, ← Real.rpow_natCast (r ^ αm), ← Real.rpow_mul hr0.le]
        norm_num; ring_nf
      linarith
    have hcoef : ((2 : ℝ) ^ i) ^ d * p ≤ Cv ^ (M + 1) *
        r ^ ((1 - αm) * ((d : ℝ) - u) * M - d) := by
      have h := scale_arith M d hr0 hℓlo (by rw [hu]; linarith) hCv (ℓ := ℓ) (αm := αm)
        (e := (d : ℝ) - u)
      rwa [hℓeq, inv_inv, ← hℓeq] at h
    have hrα : 0 ≤ r ^ (2 * αm) := by positivity
    have hra : 0 ≤ r ^ ((1 - αm) * ((d : ℝ) - u) * M - d) := by positivity
    refine hlev.trans ?_
    rw [← hℓeq]
    have k1 : 64 * 6 ^ d * Cad * ℓ ^ 2 ≤ (256 * 6 ^ d * Cad + 4 * Cv ^ (M + 1)) * r ^ (2 * αm) := by
      have : 64 * 6 ^ d * Cad * ℓ ^ 2 ≤ 64 * 6 ^ d * Cad * (4 * r ^ (2 * αm)) := by gcongr
      have h4 : 0 ≤ 4 * Cv ^ (M + 1) * r ^ (2 * αm) := by positivity
      linarith
    have k2 : 4 * ((2 : ℝ) ^ i) ^ d * p ≤ (256 * 6 ^ d * Cad + 4 * Cv ^ (M + 1)) *
        r ^ ((1 - αm) * ((d : ℝ) - u) * M - d) := by
      have h4 : 0 ≤ 256 * 6 ^ d * Cad * r ^ ((1 - αm) * ((d : ℝ) - u) * M - d) := by positivity
      have h5 := mul_le_mul_of_nonneg_left hcoef (by norm_num : (0 : ℝ) ≤ 4)
      linarith
    have e1 : energy f (smoothLaw d s a N β b) =
        ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂(CanonicalLaw (RieszKernel d s a 0) q β) := rfl
    rw [e1] at hE0 ⊢
    have m1 := mul_le_mul_of_nonneg_right k1 hE0
    have m2 := mul_le_mul_of_nonneg_right k2 hQ0
    linarith [m1, m2]
  · -- the fibre inequality at every tile, width and permitted datum
    intro x w hw S hS X hXS hXP
    have hext := ext_of_mobileSet_eq hXS
    have hcard : (S.card : ℝ) ≤ C₁ * D := by rw [← hXS]; exact hXP.1
    obtain ⟨hPoin, hdens⟩ := hA N hN₁ hN2 β hβ hβB b b₁ b₂ b₃ c₀' hr j hj hrj x w hw S
      (Finset.card_pos.2 hS) X hXS hXP
    set E := mobileEvent S (cen i fun a => (x a : ℕ)) (w / 2) with hEdef
    have hEm : MeasurableSet E := by
      have e : E = ⋂ k ∈ S, {Y : Configuration d N | ‖Y k - cen i (fun a => (x a : ℕ))‖ ≤ w / 2} := by
        ext Y; simp [hEdef, mobileEvent]
      rw [e]
      exact MeasurableSet.biInter S.countable_toSet fun k _ => measurableSet_le
        ((continuous_norm.comp ((continuous_apply k).sub continuous_const)).measurable)
        measurable_const
    have hVm : Measurable fun Y => W (blockMerge S X Y) := hWm.comp (measurable_blockMerge_right S X)
    have hprob := hV N hN₂ j hrj x w hw S hcard X hext (fun Y => W (blockMerge S X Y)) hVm
      (fun Y => hW0 _) hdens
    have hAm : MeasurableSet {Y : Configuration d N | blockMerge S X Y ∈
        {Z | tileViol K M N u j i x Z}} :=
      (measurableSet_tileViol K M N u j i x).preimage (measurable_blockMerge_right S X)
    have hfr := fibre_real (μ := (volume : Measure (Configuration d N))) hEm hAm
      (hfm.comp (measurable_blockMerge_right S X)) hVm
      ((measurable_grS hf S).comp (measurable_blockMerge_right S X))
      (fun Y => hMf _) (fun Y => hW0 _) (fun Y => hWb _) (fun Y => grS_nonneg _ _ _)
      (fun Y => (blockGradient_le f S _).trans (hMe _)) hp0 (hPoin f hf hsym) hprob
    refine hfr.trans (le_of_eq ?_)
    have iG : Integrable (fun Y => grS f S (blockMerge S X Y) * W (blockMerge S X Y))
        (volume.restrict E) := by
      refine (integrable_of_abs_le (((measurable_grS hf S).comp
        (measurable_blockMerge_right S X)).mul hVm) (M := Me * (Real.exp (β * cg * N) *
          Real.exp (densBound d L) ^ N)) fun Y => ?_)
      rw [abs_of_nonneg (mul_nonneg (grS_nonneg _ _ _) (hW0 _))]
      exact mul_le_mul ((blockGradient_le f S _).trans (hMe _)) (hWb _) (hW0 _)
        ((grS_nonneg f S X).trans ((blockGradient_le f S X).trans (hMe X)))
    have iF : Integrable (fun Y => f (blockMerge S X Y) ^ 2 * W (blockMerge S X Y))
        (volume.restrict E) :=
      integrable_of_abs_le (((hfm.comp (measurable_blockMerge_right S X)).pow_const 2).mul hVm)
        fun Y => abs_sq_mul_le (hMf _) (hW0 _) (hWb _)
    have e : (fun Y => (2 * Cad * w ^ 2 * grS f S (blockMerge S X Y) +
        2 * p * f (blockMerge S X Y) ^ 2) * W (blockMerge S X Y)) =
        fun Y => (2 * Cad * w ^ 2) * (grS f S (blockMerge S X Y) * W (blockMerge S X Y)) +
          (2 * p) * (f (blockMerge S X Y) ^ 2 * W (blockMerge S X Y)) := by
      funext Y; ring
    rw [e, integral_add (iG.const_mul _) (iF.const_mul _), integral_const_mul,
      integral_const_mul]
    simp only [Function.comp_apply]
    ring

/-- **`eq:microsum` from the parts** (L1515–L1545): `microLevel_of_parts` then the dyadic
summation `Micro.microsum_of_level`. -/
theorem microsum_of_parts (hWid : WidthsStmt) (hAD : ApplyDiluteStmt)
    (hVP : ViolationProbStmt) : MicrosumStmt :=
  Micro.microsum_of_level (microLevel_of_parts hWid hAD hVP)

end RieszPoincare.Providers.SmoothCase.MicroLevel
