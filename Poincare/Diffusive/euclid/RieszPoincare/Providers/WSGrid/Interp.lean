import RieszPoincare.Providers.WSGrid.Basic
import RieszPoincare.Providers.EuclidCondVar.CellBounds

/-!
# Step 3: the unclamped weighted grid on `ℤ^d` (E-44)

Source: `eq:eu-weighted-grid` (L2443–L2466) with "the multilinear grid interpolant requires no
boundary clamping" (L3702–L3703).  `wsUnclampedGridPI : WSUnclampedGridPIStmt`.

Route (as in `EuclidCondVar/WeightedGrid`, E-19): instead of the multilinear interpolant, the smooth
partition-of-unity interpolant `S a(y) = ∑_{κ ∈ E} a_κ ∏_k θ(2^L y_k - κ_k - 1/2)` of a finitely
supported array (`a = 0` off `E`).  It is `C^∞` and compactly supported, so `OneBodyPI` applies
directly (no cutoff/mollification; see `Steps.lean`).  On a cell `C_c` only the `3^d` indices of
`cellNbhd c` contribute, and their weights sum to one, giving `|S a - a_c|² ≤ 3^d T_c` and
`|∇ S a|² ≤ (Lθ d)² 3^d 4^L T_c` with `T_c = ∑_{c' ∈ cellNbhd c} |a_c - a_{c'}|²`.

COPY-ADAPTED (same root): `contDiff_interpE`, `interpE_sub`, `sq_interpE_sub_le`,
`sq_norm_gradient_interpE_le` are adapted from `contDiff_smoothInterp`, `smoothInterp_sub`,
`sq_smoothInterp_sub_le`, `sq_norm_gradient_le` and the proof of `weightedGrid_all` in
`RieszPoincare/Providers/EuclidCondVar/WeightedGrid.lean`
(sha256 `4969e585790401e467a89e1fece89953d25c911ef76822c3d9277f21e472f8a2`).  Substitutions:
`extBox d R L ↦ E` (arbitrary finite support), `a (clampIdx R L κ) ↦ a κ` (no clamping),
`openCube`/`cellBox` membership ↦ none (partition of unity on `cellNbhd c` for `NearCell`
points, `sum_weight_cellNbhd`), `nbrSum ↦ nbrT` (`cellNbhd`, constant `9^d ↦ 3^d`), the family
Poincaré inequality on `bulkSigma` ↦ `OneBodyPI C₁ b` on `bpRef b`, finite box sums ↦ `ℝ≥0∞`
tsums over all cells (Tonelli).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.WSGrid

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.BoundedProfile
open RieszPoincare.Providers.WholeSpaceBulk RieszPoincare.Providers.WSLarge
open RieszPoincare.Providers.EuclidBulkCore (side)
open RieszPoincare.Providers.EuclidCondVar (bump bump_nonneg bump_le_one bump_eq_zero_of_le
  bump_eq_zero_of_ge contDiff_bump exists_lipschitz_bump cw weight weight_nonneg weight_le_one
  NearCell weight_eq_zero_of_not_mem nearCell_self nearCell_of_dist abs_weight_sub_le
  norm_gradient_eq' norm_le_coord')

variable {d : ℕ}

/-! ### The interpolant -/

/-- `S a(y) = ∑_{κ ∈ E} a_κ w_κ(y)` (no clamping). -/
noncomputable def interpE (L : ℕ) (E : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℝ)
    (y : OneParticle d) : ℝ :=
  ∑ κ ∈ E, a κ * weight L κ y

lemma contDiff_interpE (L : ℕ) (E : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℝ) :
    ContDiff ℝ ∞ (interpE L E a) := by
  unfold interpE
  refine ContDiff.sum fun κ _ => contDiff_const.mul ?_
  unfold weight
  refine contDiff_prod fun k _ => ?_
  have hk : ContDiff ℝ ∞ (fun y : OneParticle d => y k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k : OneParticle d →L[ℝ] ℝ).contDiff
  unfold cw
  exact contDiff_bump.comp (((contDiff_const.mul hk).sub contDiff_const).sub contDiff_const)

lemma weight_eq_zero_of_far (L : ℕ) (κ : Fin d → ℤ) {y : OneParticle d} {k : Fin d}
    (hy : (|(κ k : ℝ)| + 2) / 2 ^ L < |y k|) : weight L κ y = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  unfold cw
  have h2 : (0 : ℝ) < 2 ^ L := by positivity
  rw [div_lt_iff₀ h2] at hy
  have hk1 := neg_abs_le (κ k : ℝ)
  have hk2 := le_abs_self (κ k : ℝ)
  rcases le_or_gt 0 (y k) with h | h
  · rw [abs_of_nonneg h] at hy
    exact bump_eq_zero_of_ge (by nlinarith)
  · rw [abs_of_neg h] at hy
    exact bump_eq_zero_of_le (by nlinarith)

lemma hasCompactSupport_interpE (L : ℕ) (E : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℝ) :
    HasCompactSupport (interpE L E a) := by
  set ρ : ℝ := (∑ κ ∈ E, ∑ k, |(κ k : ℝ)| + 2) / 2 ^ L with hρ
  refine HasCompactSupport.intro (K := Metric.closedBall 0 (d * ρ)) (isCompact_closedBall _ _)
    fun y hy => ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  obtain ⟨k, hk⟩ : ∃ k, ρ < |y k| := by
    by_contra h
    push Not at h
    exact hy (norm_le_coord' h)
  refine Finset.sum_eq_zero fun κ hκ => ?_
  rw [weight_eq_zero_of_far L κ (k := k) ?_, mul_zero]
  refine lt_of_le_of_lt ?_ hk
  rw [hρ]
  gcongr
  calc |(κ k : ℝ)| ≤ ∑ k, |(κ k : ℝ)| :=
        Finset.single_le_sum (f := fun k => |(κ k : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ k)
    _ ≤ ∑ κ ∈ E, ∑ k, |(κ k : ℝ)| :=
        Finset.single_le_sum (f := fun κ : Fin d → ℤ => ∑ k, |(κ k : ℝ)|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hκ

/-! ### Partition of unity on a neighbourhood -/

lemma sum_cw_three (L : ℕ) (n : ℤ) (t : ℝ) (h1 : (n : ℝ) - 1 / 2 < (2 : ℝ) ^ L * t)
    (h2 : (2 : ℝ) ^ L * t < n + 3 / 2) :
    ∑ m ∈ Finset.Icc (n - 1) (n + 1), cw L m t = 1 := by
  have e : Finset.Icc (n - 1) (n + 1) = {n - 1, n, n + 1} := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [e, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  unfold cw bump
  push_cast
  set τ := (2 : ℝ) ^ L * t
  rw [Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ τ - (n - 1) - 1 / 2 + 1 by linarith),
    Real.smoothTransition.zero_of_nonpos (show τ - (n + 1) - 1 / 2 ≤ 0 by linarith)]
  ring_nf

lemma sum_weight_cellNbhd (L : ℕ) {c : Fin d → ℤ} {y : OneParticle d} (hy : NearCell L c y) :
    ∑ κ ∈ cellNbhd c, weight L κ y = 1 := by
  unfold cellNbhd weight
  rw [show (∑ κ ∈ Fintype.piFinset (fun k : Fin d => Finset.Icc (c k - 1) (c k + 1)),
      ∏ k, cw L (κ k) (y k)) = ∏ k, ∑ n ∈ Finset.Icc (c k - 1) (c k + 1), cw L n (y k) from
    (Finset.prod_univ_sum (fun k : Fin d => Finset.Icc (c k - 1) (c k + 1))
      (fun k n => cw L n (y k))).symm]
  exact Finset.prod_eq_one fun k _ => sum_cw_three L (c k) (y k) (hy k).1 (hy k).2

/-- Near a cell, `S a` only sees the neighbourhood (finite support of `a` on `E`). -/
lemma interpE_eq_nbhd (L : ℕ) {E : Finset (Fin d → ℤ)} {a : (Fin d → ℤ) → ℝ}
    (ha : ∀ κ ∉ E, a κ = 0) {c : Fin d → ℤ} {y : OneParticle d} (hy : NearCell L c y) :
    interpE L E a y = ∑ κ ∈ cellNbhd c, a κ * weight L κ y := by
  unfold interpE
  have h1 : ∑ κ ∈ E ∩ cellNbhd c, a κ * weight L κ y = ∑ κ ∈ E, a κ * weight L κ y :=
    Finset.sum_subset Finset.inter_subset_left fun κ hE hn => by
      have : κ ∉ cellNbhd c := fun h => hn (Finset.mem_inter.2 ⟨hE, h⟩)
      rw [weight_eq_zero_of_not_mem L hy this, mul_zero]
  have h2 : ∑ κ ∈ E ∩ cellNbhd c, a κ * weight L κ y = ∑ κ ∈ cellNbhd c, a κ * weight L κ y :=
    Finset.sum_subset Finset.inter_subset_right fun κ hn hE => by
      have : κ ∉ E := fun h => hE (Finset.mem_inter.2 ⟨h, hn⟩)
      rw [ha κ this, zero_mul]
  rw [← h1, h2]

lemma interpE_sub (L : ℕ) {E : Finset (Fin d → ℤ)} {a : (Fin d → ℤ) → ℝ}
    (ha : ∀ κ ∉ E, a κ = 0) {c : Fin d → ℤ} {y : OneParticle d} (hy : NearCell L c y) :
    interpE L E a y - a c = ∑ κ ∈ cellNbhd c, (a κ - a c) * weight L κ y := by
  rw [interpE_eq_nbhd L ha hy]
  have h1 := sum_weight_cellNbhd L hy
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, mul_one]

/-- `T_c = ∑_{c' ∈ cellNbhd c} (a_c - a_{c'})²`. -/
noncomputable def nbrT (a : (Fin d → ℤ) → ℝ) (c : Fin d → ℤ) : ℝ :=
  ∑ κ ∈ cellNbhd c, (a c - a κ) ^ 2

lemma nbrT_nonneg (a : (Fin d → ℤ) → ℝ) (c : Fin d → ℤ) : 0 ≤ nbrT a c :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma card_cellNbhd (c : Fin d → ℤ) : ((cellNbhd c).card : ℝ) = 3 ^ d := by
  rw [cellNbhd, Fintype.card_piFinset]
  simp only [Int.card_Icc]
  have : ∀ k : Fin d, (c k + 1 + 1 - (c k - 1)).toNat = 3 := fun k => by omega
  simp [this]

lemma sum_cellNbhd_sq_le (a : (Fin d → ℤ) → ℝ) (c : Fin d → ℤ) :
    (∑ κ ∈ cellNbhd c, |a κ - a c|) ^ 2 ≤ (3 : ℝ) ^ d * nbrT a c := by
  refine (sq_sum_le_card_mul_sum_sq).trans ?_
  rw [card_cellNbhd]
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [sq_abs]; ring

lemma abs_sum_nbhd_le {c : Fin d → ℤ} (F G : (Fin d → ℤ) → ℝ) (hFG : ∀ κ, |F κ| ≤ G κ) :
    |∑ κ ∈ cellNbhd c, F κ| ≤ ∑ κ ∈ cellNbhd c, G κ :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun κ _ => hFG κ)

/-- Pointwise value bound: `(S a(x) - a_{C(x)})² ≤ 3^d T_{C(x)}`. -/
lemma sq_interpE_sub_le (L : ℕ) {E : Finset (Fin d → ℤ)} {a : (Fin d → ℤ) → ℝ}
    (ha : ∀ κ ∉ E, a κ = 0) (x : OneParticle d) :
    (interpE L E a x - a (dyadicIndex L x)) ^ 2 ≤ (3 : ℝ) ^ d * nbrT a (dyadicIndex L x) := by
  set c := dyadicIndex L x
  rw [interpE_sub L ha (nearCell_self L x)]
  have hb : |∑ κ ∈ cellNbhd c, (a κ - a c) * weight L κ x| ≤ ∑ κ ∈ cellNbhd c, |a κ - a c| := by
    refine abs_sum_nbhd_le _ _ fun κ => ?_
    rw [abs_mul, abs_of_nonneg (weight_nonneg L κ x)]
    exact mul_le_of_le_one_right (abs_nonneg _) (weight_le_one L κ x)
  calc _ = |∑ κ ∈ cellNbhd c, (a κ - a c) * weight L κ x| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ κ ∈ cellNbhd c, |a κ - a c|) ^ 2 := by gcongr
    _ ≤ _ := sum_cellNbhd_sq_le a c

/-- Pointwise gradient bound: `|∇S a(x)|² ≤ (Lθ d)² 3^d 4^L T_{C(x)}`. -/
lemma sq_norm_gradient_interpE_le (L : ℕ) {E : Finset (Fin d → ℤ)} {a : (Fin d → ℤ) → ℝ}
    (ha : ∀ κ ∉ E, a κ = 0) {Lθ : NNReal} (hL : LipschitzWith Lθ bump) (x : OneParticle d) :
    ‖gradient (interpE L E a) x‖ ^ 2 ≤
      ((Lθ : ℝ) * d) ^ 2 * 3 ^ d * ((2 : ℝ) ^ L) ^ 2 * nbrT a (dyadicIndex L x) := by
  set c := dyadicIndex L x
  set B : ℝ := (Lθ * 2 ^ L * d) with hB
  have hB0 : 0 ≤ B := by positivity
  set Kx : ℝ := B * ∑ κ ∈ cellNbhd c, |a κ - a c| with hKx
  have hKx0 : 0 ≤ Kx := mul_nonneg hB0 (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hlip : ∀ᶠ y in 𝓝 x,
      ‖interpE L E a y - interpE L E a x‖ ≤ Kx * ‖y - x‖ := by
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ L)⁻¹ / 2 := by positivity
    filter_upwards [Metric.ball_mem_nhds x hpos] with y hyb
    rw [Metric.mem_ball, dist_eq_norm] at hyb
    have hnear := nearCell_of_dist L x y hyb
    have e : interpE L E a y - interpE L E a x =
        ∑ κ ∈ cellNbhd c, (a κ - a c) * (weight L κ y - weight L κ x) := by
      have h1 := interpE_sub L ha hnear
      have h2 := interpE_sub L ha (nearCell_self L x)
      rw [show interpE L E a y - interpE L E a x =
        (interpE L E a y - a c) - (interpE L E a x - a c) by ring, h1, h2,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun κ _ => by ring
    rw [Real.norm_eq_abs, e, hKx, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine abs_sum_nbhd_le _ _ fun κ => ?_
    rw [abs_mul]
    calc |a κ - a c| * |weight L κ y - weight L κ x|
        ≤ |a κ - a c| * (B * ‖y - x‖) :=
          mul_le_mul_of_nonneg_left (abs_weight_sub_le L hL κ x y) (abs_nonneg _)
      _ = B * (|a κ - a c| * ‖y - x‖) := by ring
  have hder : ‖fderiv ℝ (interpE L E a) x‖ ≤ Kx := norm_fderiv_le_of_lip' ℝ hKx0 hlip
  rw [norm_gradient_eq']
  calc ‖fderiv ℝ (interpE L E a) x‖ ^ 2 ≤ Kx ^ 2 := by gcongr
    _ = B ^ 2 * (∑ κ ∈ cellNbhd c, |a κ - a c|) ^ 2 := by rw [hKx, mul_pow]
    _ ≤ B ^ 2 * ((3 : ℝ) ^ d * nbrT a c) := by gcongr; exact sum_cellNbhd_sq_le a c
    _ = _ := by rw [hB]; ring

/-! ### Step functions on the whole grid (Tonelli) -/

lemma lintegral_step_eq (L : ℕ) (σ : Measure (OneParticle d)) [IsFiniteMeasure σ]
    (H : (Fin d → ℤ) → ℝ) :
    ∫⁻ x, ENNReal.ofReal (H (dyadicIndex L x)) ∂σ =
      ∑' γ, ENNReal.ofReal (σ.real (dyadicCell d L γ)) * ENNReal.ofReal (H γ) := by
  rw [lintegral_eq_tsum_cells L σ]
  refine tsum_congr fun γ => ?_
  rw [setLIntegral_congr_fun (measurableSet_dyadicCell d L γ)
    (fun x hx => by rw [show dyadicIndex L x = γ from hx]), setLIntegral_const,
    ofReal_measureReal, mul_comm]

/-! ### The weighted grid inequality -/

/-- **Step 3** (`eq:eu-weighted-grid` on `ℤ^d`, unclamped). -/
theorem wsUnclampedGridPI : WSUnclampedGridPIStmt := by
  intro d _hd C₁
  obtain ⟨Lθ, hL⟩ := exists_lipschitz_bump
  set KK : ℝ := ((Lθ : ℝ) * d) ^ 2 * 3 ^ d with hKK
  have hKK0 : 0 ≤ KK := by positivity
  set C₁' := max C₁ 0 with hC₁'
  have hC₁'0 : 0 ≤ C₁' := le_max_right _ _
  refine ⟨2 * 3 ^ d + 2 * C₁' * KK, by positivity, ?_⟩
  intro b hbm hint hPI Lv a E ha
  have hσ : IsProbabilityMeasure (bpRef b) := bpRef_isProb hint
  set σ := bpRef b with hσdef
  set φ := interpE Lv E a with hφdef
  set m := ∫ x, φ x ∂σ with hm
  refine ⟨m, ?_⟩
  set A : OneParticle d → ℝ := fun x => a (dyadicIndex Lv x) with hAdef
  have hAm : Measurable A := (measurable_of_countable a).comp (measurable_dyadicIndex_ws Lv)
  have hφc : Continuous φ := (contDiff_interpE Lv E a).continuous
  set T := nbrT a with hT
  set P : ℝ := (2 : ℝ) ^ Lv with hP
  have hP1 : (1 : ℝ) ≤ P ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  set S := ∑' γ : Fin d → ℤ, ENNReal.ofReal (σ.real (dyadicCell d Lv γ)) * ENNReal.ofReal (T γ)
    with hS
  -- the RHS sum is `S`
  have hRHS : ∑' γ : Fin d → ℤ, ∑ γ' ∈ cellNbhd γ,
      ENNReal.ofReal (σ.real (dyadicCell d Lv γ) * (a γ - a γ') ^ 2) = S := by
    refine tsum_congr fun γ => ?_
    rw [hT, nbrT, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ' _ => ENNReal.ofReal_mul measureReal_nonneg
  -- step integrals
  have hstep : ∀ K' : ℝ, 0 ≤ K' →
      ∫⁻ x, ENNReal.ofReal (K' * T (dyadicIndex Lv x)) ∂σ = ENNReal.ofReal K' * S := by
    intro K' hK'
    rw [lintegral_step_eq Lv σ (fun γ => K' * T γ), hS, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun γ => ?_
    rw [ENNReal.ofReal_mul hK']; ring
  -- (i) value term
  have hval : ∫⁻ x, ENNReal.ofReal ((A x - φ x) ^ 2) ∂σ ≤ ENNReal.ofReal (3 ^ d) * S := by
    rw [← hstep _ (by positivity)]
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    have := sq_interpE_sub_le Lv ha x
    calc (A x - φ x) ^ 2 = (φ x - a (dyadicIndex Lv x)) ^ 2 := by simp only [hAdef]; ring
      _ ≤ _ := this
  -- (ii) the one-body Poincaré inequality
  set Bφ : ℝ := ∑ κ ∈ E, |a κ| with hBφ
  have hbound : ∀ y, |φ y| ≤ Bφ := fun y => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun κ _ => ?_)
    rw [abs_mul, abs_of_nonneg (weight_nonneg Lv κ y)]
    exact mul_le_of_le_one_right (abs_nonneg _) (weight_le_one Lv κ y)
  have hint2 : Integrable (fun x => (φ x - m) ^ 2) σ := by
    refine Integrable.of_bound ((hφc.sub continuous_const).pow 2).aestronglyMeasurable
      ((Bφ + |m|) ^ 2) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    have : |φ y - m| ≤ Bφ + |m| := (abs_sub _ _).trans (by linarith [hbound y])
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hPIφ := hPI φ (contDiff_interpE Lv E a) (hasCompactSupport_interpE Lv E a)
  unfold LawVariance at hPIφ
  rw [variance_eq_integral hφc.measurable.aemeasurable] at hPIφ
  have hgrad : ENNReal.ofReal (∫ x, ‖gradient φ x‖ ^ 2 ∂σ) ≤
      ∫⁻ x, ENNReal.ofReal (‖gradient φ x‖ ^ 2) ∂σ := by
    by_cases hi : Integrable (fun x => ‖gradient φ x‖ ^ 2) σ
    · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => sq_nonneg _)]
    · rw [integral_undef hi, ENNReal.ofReal_zero]; exact zero_le
  have hvar : ∫⁻ x, ENNReal.ofReal ((φ x - m) ^ 2) ∂σ ≤
      ENNReal.ofReal C₁' * (ENNReal.ofReal (KK * P ^ 2) * S) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun x => sq_nonneg _)]
    have hI0 : 0 ≤ ∫ x, ‖gradient φ x‖ ^ 2 ∂σ := integral_nonneg fun x => sq_nonneg _
    calc ENNReal.ofReal (∫ x, (φ x - m) ^ 2 ∂σ)
        ≤ ENNReal.ofReal (C₁' * ∫ x, ‖gradient φ x‖ ^ 2 ∂σ) :=
          ENNReal.ofReal_le_ofReal (hPIφ.trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hI0))
      _ = ENNReal.ofReal C₁' * ENNReal.ofReal (∫ x, ‖gradient φ x‖ ^ 2 ∂σ) :=
          ENNReal.ofReal_mul hC₁'0
      _ ≤ ENNReal.ofReal C₁' * ∫⁻ x, ENNReal.ofReal (KK * P ^ 2 * T (dyadicIndex Lv x)) ∂σ := by
          refine mul_le_mul_right (hgrad.trans (lintegral_mono fun x =>
            ENNReal.ofReal_le_ofReal ?_)) _
          have := sq_norm_gradient_interpE_le Lv ha hL x
          calc ‖gradient φ x‖ ^ 2 ≤ _ := this
            _ = KK * P ^ 2 * T (dyadicIndex Lv x) := by rw [hKK, hP, hT]
      _ = _ := by rw [hstep _ (by positivity)]
  -- assemble
  have hmA : Measurable fun x => ENNReal.ofReal ((A x - φ x) ^ 2) :=
    ENNReal.measurable_ofReal.comp ((hAm.sub hφc.measurable).pow_const 2)
  have hmφ : Measurable fun x => ENNReal.ofReal ((φ x - m) ^ 2) :=
    ENNReal.measurable_ofReal.comp ((hφc.measurable.sub measurable_const).pow_const 2)
  have hsplit : ∫⁻ x, ENNReal.ofReal ((A x - m) ^ 2) ∂σ ≤
      2 * ∫⁻ x, ENNReal.ofReal ((A x - φ x) ^ 2) ∂σ +
        2 * ∫⁻ x, ENNReal.ofReal ((φ x - m) ^ 2) ∂σ := by
    rw [← lintegral_const_mul _ hmA, ← lintegral_const_mul _ hmφ,
      ← lintegral_add_left (hmA.const_mul _)]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (A x - 2 * φ x + m)])
  show ∫⁻ x, ENNReal.ofReal ((A x - m) ^ 2) ∂σ ≤ _
  rw [hRHS]
  refine hsplit.trans ((add_le_add (mul_le_mul_right hval 2) (mul_le_mul_right hvar 2)).trans ?_)
  have hside : (side Lv)⁻¹ = P := by rw [side, inv_inv]
  have e1 : 2 * (ENNReal.ofReal (3 ^ d) * S) = ENNReal.ofReal (2 * 3 ^ d) * S := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_assoc]
  have e2 : 2 * (ENNReal.ofReal C₁' * (ENNReal.ofReal (KK * P ^ 2) * S)) =
      ENNReal.ofReal (2 * C₁' * (KK * P ^ 2)) * S := by
    rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 * C₁' by positivity),
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat]
    ring
  rw [hside, e1, e2, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) S
  have h3 : (3 : ℝ) ^ d ≤ 3 ^ d * P ^ 2 := le_mul_of_one_le_right (by positivity) hP1
  nlinarith

end RieszPoincare.Providers.WSGrid
