import RieszPoincare.Providers.EuclidCondVar.CellBounds

/-!
# Density ratio on cells and the cell average of the Riesz kernel (E-19)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §4.3, L2438–L2441:
"For neighboring cells or any fixed multiple enlargement, the one-body density varies by a
bounded ratio since `R_N h = O(1)`", and the bound of the `σ(· | C)`-average of `U_Y`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.EuclidCondVar

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.EuclidBulkCore

variable {d : ℕ}

/-! ### `R_N l_N → 0` -/

lemma side_le_one (L : ℕ) : side L ≤ 1 := by
  unfold side; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

lemma side_pos (L : ℕ) : 0 < side L := by unfold side; positivity

lemma side_add_le (L D : ℕ) : side (L + D) ≤ side L := by
  unfold side
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

/-- For every `D` and `K₁ ≥ 0`, eventually `K₁ (1 + d R_N + d) · 2 d l_N ≤ 1`. -/
lemma eventually_radius_side {s : ℝ} (hs : 0 < s) (D : ℕ) {K₁ : ℝ} (hK₁ : 0 ≤ K₁) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      K₁ * (1 + d * (bulkRadius N : ℝ) + d) * (2 * d * side (gridLevel s N + D)) ≤ 1 := by
  have hs' : 0 < 1 / s := one_div_pos.2 hs
  set c3 : ℝ := (3 : ℝ) ^ (1 / s) with hc3
  have hc30 : 0 < c3 := by positivity
  set ε : ℝ := 1 / ((1 + d) * c3 * (4 * d * K₁ + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hx : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ x in atTop, ‖Real.log x ^ (2 : ℝ)‖ ≤ ε * ‖x ^ (1 / s)‖ :=
    (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hs').def hε0
  have h2 : ∀ᶠ x : ℝ in atTop, (1 + 3 * d) / ε ≤ x ^ (1 / s) :=
    (tendsto_rpow_atTop hs').eventually_ge_atTop _
  have h3 := (hx.eventually h1).and ((hx.eventually h2).and (eventually_ge_atTop 1))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h3
  refine ⟨max N₀ 1, le_max_right _ _, fun N hN => ?_⟩
  obtain ⟨hA, hB, hN1⟩ := hN₀ N (le_of_max_le_left hN)
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  set x : ℝ := (N : ℝ) + 2 with hxdef
  have hx0 : 0 < x := by positivity
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hA' : Real.log x ^ 2 ≤ ε * x ^ (1 / s) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog0 _),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _), Real.rpow_two] at hA
    exact hA
  have hB' : 1 + 3 * d ≤ ε * x ^ (1 / s) := by
    rw [div_le_iff₀ hε0] at hB; linarith
  -- the radius
  have hR : (1 + d * (bulkRadius N : ℝ) + d) ≤ (1 + d) * ε * x ^ (1 / s) := by
    have := bulkRadius_le N
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith [mul_le_mul_of_nonneg_left this hd0, mul_le_mul_of_nonneg_left hA' hd0]
  -- the side
  have hside : side (gridLevel s N + D) ≤ 2 * ((N : ℝ) ^ (1 / s))⁻¹ := by
    refine (side_add_le _ D).trans ?_
    have := lt_two_pow_gridLevel (s := s) hN1
    unfold side
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1 : ℝ) = (N : ℝ) ^ (1 / s) * ((N : ℝ) ^ (1 / s))⁻¹ :=
          (mul_inv_cancel₀ (by positivity)).symm
      _ ≤ (2 * 2 ^ gridLevel s N) * ((N : ℝ) ^ (1 / s))⁻¹ := by gcongr
      _ = 2 * ((N : ℝ) ^ (1 / s))⁻¹ * 2 ^ gridLevel s N := by ring
  have hxN : x ^ (1 / s) ≤ c3 * (N : ℝ) ^ (1 / s) := by
    rw [hc3, ← Real.mul_rpow (by norm_num) hN0.le]
    exact Real.rpow_le_rpow hx0.le (by rw [hxdef]; linarith) hs'.le
  have hNs : 0 < (N : ℝ) ^ (1 / s) := by positivity
  have hfin : (1 + d) * ε * x ^ (1 / s) * (2 * ((N : ℝ) ^ (1 / s))⁻¹) ≤
      2 * (1 + d) * ε * c3 := by
    rw [show (1 + d) * ε * x ^ (1 / s) * (2 * ((N : ℝ) ^ (1 / s))⁻¹) =
      2 * (1 + d) * ε * (x ^ (1 / s) / (N : ℝ) ^ (1 / s)) by ring]
    gcongr
    rw [div_le_iff₀ hNs]; linarith
  have hS0 : 0 ≤ side (gridLevel s N + D) := (side_pos _).le
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc K₁ * (1 + d * (bulkRadius N : ℝ) + d) * (2 * d * side (gridLevel s N + D))
      ≤ K₁ * ((1 + d) * ε * x ^ (1 / s)) * (2 * d * (2 * ((N : ℝ) ^ (1 / s))⁻¹)) := by
        gcongr
    _ = 2 * d * K₁ * ((1 + d) * ε * x ^ (1 / s) * (2 * ((N : ℝ) ^ (1 / s))⁻¹)) := by ring
    _ ≤ 2 * d * K₁ * (2 * (1 + d) * ε * c3) := by gcongr
    _ = 4 * d * K₁ / (4 * d * K₁ + 1) := by rw [hε]; field_simp; ring
    _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith

/-! ### Density ratio -/

/-- For `N` large, `q` varies by at most `e` on `B̄(c_C, d l)` for every box cell `C`. -/
theorem density_ratio {s b u : ℝ} {𝒬 : Set (OneParticle d → ℝ)} {qh Cg CP m : ℝ}
    (hset : BulkSetting d s b u 𝒬 qh Cg CP m) (D : ℕ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ q ∈ 𝒬,
      ∀ κ ∈ cellBox d (bulkRadius N) (gridLevel s N + D),
      ∀ z ∈ closedBall (cellCenter (gridLevel s N + D) κ) (d * side (gridLevel s N + D)),
      ∀ w ∈ closedBall (cellCenter (gridLevel s N + D) κ) (d * side (gridLevel s N + D)),
        q z ≤ Real.exp 1 * q w := by
  obtain ⟨hd, hs, -, -, -, -, -, hF⟩ := hset
  set Cg' := max Cg 0
  obtain ⟨N₀, hN₀1, hN₀⟩ := eventually_radius_side (d := d) hs D (le_max_right Cg 0)
  refine ⟨N₀, hN₀1, fun N hN q hq κ hκ z hz w hw => ?_⟩
  set L := gridLevel s N + D
  set l := side L
  set c := cellCenter L κ
  set R := (bulkRadius N : ℝ)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hl0 := side_pos L
  have hl1 := side_le_one L
  obtain ⟨hq0, -, hlip⟩ := hF.1 q hq
  set Lc := Cg' * (1 + d * R + d)
  have hcR : ‖c‖ ≤ d * R := norm_cellCenter_le hκ
  have hL : ∀ᵐ x, x ∈ closedBall c (d * l) →
      ‖fderiv ℝ (fun y => Real.log (q y)) x‖ ≤ Lc := by
    filter_upwards [hF.2.2.2.1 q hq] with x hx hxS
    rw [← norm_gradient_eq']
    have hxn : ‖x‖ ≤ d * R + d := by
      have := norm_sub_norm_le x c
      rw [mem_closedBall, dist_eq_norm] at hxS
      nlinarith
    refine hx.trans ((mul_le_mul_of_nonneg_right (le_max_left Cg 0) (by positivity)).trans ?_)
    exact mul_le_mul_of_nonneg_left (by linarith) (le_max_right Cg 0)
  have hint : (interior (closedBall c (d * l))).Nonempty :=
    ⟨c, ball_subset_interior_closedBall (mem_ball_self (by positivity))⟩
  have hosc := RieszPoincare.EuclidKernelPSD.abs_sub_le_of_ae_norm_fderiv_le
    (convex_closedBall c (d * l)) hint hlip hL hz hw
  have hzw : ‖z - w‖ ≤ 2 * d * l := by
    rw [mem_closedBall, dist_eq_norm] at hz hw
    have := norm_sub_le (z - c) (w - c)
    rw [show z - c - (w - c) = z - w by abel] at this
    linarith [norm_sub_rev w c]
  have hL0 : 0 ≤ Lc := by positivity
  have h1 : Real.log (q z) - Real.log (q w) ≤ 1 := by
    have := hN₀ N hN
    calc Real.log (q z) - Real.log (q w) ≤ |Real.log (q z) - Real.log (q w)| := le_abs_self _
      _ ≤ Lc * ‖z - w‖ := hosc
      _ ≤ Lc * (2 * d * l) := mul_le_mul_of_nonneg_left hzw hL0
      _ ≤ 1 := this
  calc q z = Real.exp (Real.log (q z)) := (Real.exp_log (hq0 z)).symm
    _ ≤ Real.exp (1 + Real.log (q w)) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp 1 * q w := by rw [Real.exp_add, Real.exp_log (hq0 w)]

/-! ### Cell average of the Riesz kernel -/

/-- `I₁ = ∫_{|w|<1} |w|^{-s} dw`. -/
noncomputable def unitRiesz (d : ℕ) (s : ℝ) : ℝ :=
  ∫ w, (ball (0 : OneParticle d) 1).indicator (fun w => ‖w‖ ^ (-s)) w

/-- The cell-average constant `max(2^s, e² (2d)^{d-s} 2^d d^s I₁ / |B₁|)`. -/
noncomputable def cellConst (d : ℕ) (s : ℝ) : ℝ :=
  max (2 ^ s) (Real.exp 1 ^ 2 * (2 * d) ^ ((d : ℝ) - s) * 2 ^ d * (d : ℝ) ^ s * unitRiesz d s /
    (volume (ball (0 : OneParticle d) 1)).toReal)

lemma unitRiesz_nonneg (s : ℝ) : 0 ≤ unitRiesz d s :=
  integral_nonneg fun w => Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) w

/-- **Cell average**: `∫_C |z - y|^{-s} dσ(z) ≤ A₁ (|c_C - y| ∨ l)^{-s} σ(C)` when `q` varies by
at most `e` on `B̄(c_C, d l)`. -/
theorem cell_avg_le (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) {q : OneParticle d → ℝ}
    (hq0 : ∀ x, 0 < q x) (hq1 : ∫ x, q x = 1) (hqm : Measurable q) (N L : ℕ)
    {κ : Fin d → ℤ} (hκ : κ ∈ cellBox d (bulkRadius N) L)
    (hρ : ∀ z ∈ closedBall (cellCenter L κ) (d * side L),
      ∀ w ∈ closedBall (cellCenter L κ) (d * side L), q z ≤ Real.exp 1 * q w)
    (y : OneParticle d) :
    ∫⁻ z in dyadicCell d L κ, ENNReal.ofReal (‖z - y‖ ^ (-s)) ∂bulkSigma d N q ≤
      ENNReal.ofReal (cellConst d s * (max ‖cellCenter L κ - y‖ (side L)) ^ (-s)) *
        bulkSigma d N q (dyadicCell d L κ) := by
  set c := cellCenter L κ with hc
  set l := side L with hl
  set C := dyadicCell d L κ with hC
  have hCm : MeasurableSet C := measurableSet_dyadicCell d L κ
  have hl0 : 0 < l := side_pos L
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdl : l ≤ d * l := by nlinarith
  have hzc : ∀ z ∈ C, ‖z - c‖ ≤ d * (l / 2) := fun z hz => norm_sub_center_le hz
  have hmeasf : Measurable fun z : OneParticle d => ENNReal.ofReal (‖z - y‖ ^ (-s)) :=
    ENNReal.measurable_ofReal.comp ((continuous_id.sub continuous_const).norm.measurable.pow_const _)
  have hK1 : (2 : ℝ) ^ s ≤ cellConst d s := le_max_left _ _
  have ht0 : 0 ≤ (max ‖c - y‖ l) ^ (-s) := Real.rpow_nonneg (le_max_of_le_right hl0.le) _
  by_cases hfar : d * l ≤ ‖c - y‖
  · -- far sites: pointwise
    have hcy0 : 0 < ‖c - y‖ := lt_of_lt_of_le (by positivity) hfar
    have hmax : max ‖c - y‖ l = ‖c - y‖ := max_eq_left (hdl.trans hfar)
    have hpt : ∀ z ∈ C, ENNReal.ofReal (‖z - y‖ ^ (-s)) ≤
        ENNReal.ofReal (2 ^ s * ‖c - y‖ ^ (-s)) := by
      intro z hz
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ‖c - y‖ ≤ ‖c - z‖ + ‖z - y‖ := by
        have := norm_add_le (c - z) (z - y)
        rwa [show c - z + (z - y) = c - y by abel] at this
      have h2 : ‖c - y‖ / 2 ≤ ‖z - y‖ := by
        have := hzc z hz; rw [norm_sub_rev] at this; nlinarith
      calc ‖z - y‖ ^ (-s) ≤ (‖c - y‖ / 2) ^ (-s) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)
        _ = 2 ^ s * ‖c - y‖ ^ (-s) := by
            rw [Real.div_rpow hcy0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              div_inv_eq_mul, mul_comm]
    calc ∫⁻ z in C, ENNReal.ofReal (‖z - y‖ ^ (-s)) ∂bulkSigma d N q
        ≤ ∫⁻ _z in C, ENNReal.ofReal (2 ^ s * ‖c - y‖ ^ (-s)) ∂bulkSigma d N q :=
          setLIntegral_mono' hCm hpt
      _ = ENNReal.ofReal (2 ^ s * ‖c - y‖ ^ (-s)) * bulkSigma d N q C := setLIntegral_const _ _
      _ ≤ _ := by
          rw [hmax]
          gcongr
  · -- near sites
    push Not at hfar
    have hq0' : ∀ x, 0 ≤ q x := fun x => (hq0 x).le
    set μ := refLaw q with hμ
    have := RieszPoincare.Providers.TagEuclid.referenceLaw_isProbability q hq0' hq1
    set Ω := openCube d (bulkRadius N : ℝ) with hΩ
    set e := Real.exp 1 with he
    have he0 : 0 < e := Real.exp_pos 1
    have hCball : ∀ z ∈ C, z ∈ closedBall c (d * l) := fun z hz => by
      rw [mem_closedBall, dist_eq_norm]; have := hzc z hz; nlinarith
    have hcmem : c ∈ closedBall c (d * l) := mem_closedBall_self (by positivity)
    -- (P1)
    have hP1 : ∫⁻ z in C, ENNReal.ofReal (‖z - y‖ ^ (-s)) ∂bulkSigma d N q ≤
        (μ Ω)⁻¹ * (ENNReal.ofReal (e * q c) *
          ENNReal.ofReal ((2 * d * l) ^ ((d : ℝ) - s) * unitRiesz d s)) := by
      refine (sigma_setLIntegral_le hq1 hqm N hCm hmeasf).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hsub : C ⊆ ball y (2 * d * l) := fun z hz => by
        rw [mem_ball, dist_eq_norm]
        have h1 := norm_add_le (z - c) (c - y)
        rw [show z - c + (c - y) = z - y by abel] at h1
        have := hzc z hz
        nlinarith
      calc ∫⁻ z in C, ENNReal.ofReal (q z) * ENNReal.ofReal (‖z - y‖ ^ (-s))
          ≤ ∫⁻ z in C, ENNReal.ofReal (e * q c) * ENNReal.ofReal (‖z - y‖ ^ (-s)) :=
            setLIntegral_mono' hCm fun z hz => by
              gcongr
              exact hρ z (hCball z hz) c hcmem
        _ = ENNReal.ofReal (e * q c) * ∫⁻ z in C, ENNReal.ofReal (‖z - y‖ ^ (-s)) :=
            lintegral_const_mul _ hmeasf
        _ ≤ ENNReal.ofReal (e * q c) * ∫⁻ z in ball y (2 * d * l), ENNReal.ofReal (‖z - y‖ ^ (-s)) :=
            mul_le_mul_of_nonneg_left (lintegral_mono_set hsub) zero_le
        _ = _ := by rw [lintegral_ball_rpow hd hsd y (by positivity)]; rfl
    -- (P2)
    have : Nontrivial (OneParticle d) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    set V := (volume (ball (0 : OneParticle d) 1)).toReal with hV
    have hV0 : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne'
      measure_ball_lt_top.ne
    have hP2 : (μ Ω)⁻¹ * (ENNReal.ofReal (e⁻¹ * q c) * ENNReal.ofReal ((l / 2) ^ d * V)) ≤
        bulkSigma d N q C := by
      rw [bulkSigma, cond_apply (measurableSet_openCube _)]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      refine le_trans ?_ (measure_mono (ball_subset_inter_cell hκ))
      rw [refLaw_eq_withDensity hq1, withDensity_apply _ measurableSet_ball]
      calc ENNReal.ofReal (e⁻¹ * q c) * ENNReal.ofReal ((l / 2) ^ d * V)
          = ∫⁻ _z in ball c (l / 2), ENNReal.ofReal (e⁻¹ * q c) := by
            rw [setLIntegral_const, Measure.addHaar_ball volume c (by positivity),
              finrank_euclideanSpace_fin, hV,
              ENNReal.ofReal_mul (pow_nonneg (by positivity) _ : (0 : ℝ) ≤ (l / 2) ^ d),
              ENNReal.ofReal_toReal measure_ball_lt_top.ne]
        _ ≤ ∫⁻ z in ball c (l / 2), ENNReal.ofReal (q z) :=
            setLIntegral_mono' measurableSet_ball fun z hz => by
              refine ENNReal.ofReal_le_ofReal ?_
              have hz' : z ∈ closedBall c (d * l) := by
                rw [mem_ball] at hz; rw [mem_closedBall]; nlinarith
              have := hρ c hcmem z hz'
              rw [inv_mul_le_iff₀ he0]; exact this
    -- real comparison
    set t := (max ‖c - y‖ l) ^ (-s) with ht
    have hmaxle : max ‖c - y‖ l ≤ d * l := max_le hfar.le hdl
    have htge : (d * l) ^ (-s) ≤ t :=
      Real.rpow_le_rpow_of_nonpos (lt_max_of_lt_right hl0) hmaxle (by linarith)
    set An := e ^ 2 * (2 * d) ^ ((d : ℝ) - s) * 2 ^ d * (d : ℝ) ^ s * unitRiesz d s / V with hAn
    have hAnK : An ≤ cellConst d s := le_max_right _ _
    have hI0 := unitRiesz_nonneg (d := d) s
    have hd0 : (0 : ℝ) < d := by linarith
    have hkey : e * q c * ((2 * d * l) ^ ((d : ℝ) - s) * unitRiesz d s) =
        An * (d * l) ^ (-s) * (e⁻¹ * q c * ((l / 2) ^ d * V)) := by
      have e1 : (2 * d * l) ^ ((d : ℝ) - s) = (2 * d) ^ ((d : ℝ) - s) * (l ^ d * l ^ (-s)) := by
        rw [Real.mul_rpow (by positivity) hl0.le, Real.rpow_sub hl0, Real.rpow_natCast,
          Real.rpow_neg hl0.le, div_eq_mul_inv]
      have e2 : (d * l : ℝ) ^ (-s) = ((d : ℝ) ^ s)⁻¹ * l ^ (-s) := by
        rw [Real.mul_rpow hd0.le hl0.le, Real.rpow_neg hd0.le]
      have hds : (0 : ℝ) < (d : ℝ) ^ s := Real.rpow_pos_of_pos hd0 s
      rw [e1, e2, hAn, div_pow]
      field_simp
    have hY0 : 0 ≤ e⁻¹ * q c * ((l / 2) ^ d * V) :=
      mul_nonneg (mul_nonneg (inv_nonneg.2 he0.le) (hq0 c).le)
        (mul_nonneg (pow_nonneg (by positivity) _) hV0.le)
    have hAn0 : 0 ≤ An := by
      rw [hAn]; exact div_nonneg (mul_nonneg (by positivity) hI0) hV0.le
    have hreal : e * q c * ((2 * d * l) ^ ((d : ℝ) - s) * unitRiesz d s) ≤
        cellConst d s * t * (e⁻¹ * q c * ((l / 2) ^ d * V)) := by
      rw [hkey]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hAnK htge (by positivity) (le_trans hAn0 hAnK))
        hY0
    -- assemble
    calc ∫⁻ z in C, ENNReal.ofReal (‖z - y‖ ^ (-s)) ∂bulkSigma d N q
        ≤ (μ Ω)⁻¹ * (ENNReal.ofReal (e * q c) *
          ENNReal.ofReal ((2 * d * l) ^ ((d : ℝ) - s) * unitRiesz d s)) := hP1
      _ ≤ (μ Ω)⁻¹ * (ENNReal.ofReal (cellConst d s * t) *
          (ENNReal.ofReal (e⁻¹ * q c) * ENNReal.ofReal ((l / 2) ^ d * V))) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [← ENNReal.ofReal_mul (mul_nonneg he0.le (hq0 c).le : 0 ≤ e * q c),
            ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 he0.le) (hq0 c).le : 0 ≤ e⁻¹ * q c),
            ← ENNReal.ofReal_mul (mul_nonneg (le_trans hAn0 hAnK) ht0)]
          exact ENNReal.ofReal_le_ofReal (by linarith [hreal])
      _ = ENNReal.ofReal (cellConst d s * t) *
          ((μ Ω)⁻¹ * (ENNReal.ofReal (e⁻¹ * q c) * ENNReal.ofReal ((l / 2) ^ d * V))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hP2 zero_le

end RieszPoincare.Providers.EuclidCondVar
