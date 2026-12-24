module

public import RieszPoincare.Providers.SmoothCase.MacroBnd.CutoffKernel

@[expose] public section

set_option autoImplicit false

/-!
# `eq:macrobnd#diagonal-cutoff` (L684–L697)

`diagonalCutoff : DiagonalCutoffStmt` — PROVED.  For a kernel `K` continuous off `0` with
`|K(z)| ≤ C_K(1 + |z|^{-s})` and `β > 0`: near the diagonal `|K| ≤ 2 C_K r^{u-s} ρ^{-u}`
(`ρ < r ≤ 1`, `s < u`), so the `u`-moment bounds of `eq:macrobnd#limit-u-energy` give the
near-diagonal estimates for large `N` and for the limit; the far part `K (1 - χ_r)` is continuous
and vanishes at `0`, so its pair integrals pass to the empirical limit by weak convergence; an
`ε/3` argument (`r → 0`) passes the full pair integrals.
-/

open MeasureTheory Filter Topology Set Finset
open scoped ENNReal NNReal BoundedContinuousFunction ContDiff

namespace RieszPoincare.Providers.SmoothCase.MacroBnd

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Macro
open RieszPoincare.Providers.TorusPair

variable {d : ℕ}

/-- Collisions are null for the smooth law. -/
theorem ae_noCollision (hd : 2 ≤ d) {s a : ℝ} {N : ℕ} {β : ℝ} {b : UnitAddTorus (Fin d) → ℝ} :
    ∀ᵐ X ∂(smoothLaw d s a N β b), ∀ i j, i ≠ j → X i ≠ X j := by
  have h0 := TorusIBP.canonicalLaw_collisionSet (N := N) (by omega : 1 ≤ d)
    (RieszKernel d s a 0) (fun x => Real.exp (b x)) β
  rw [ae_iff]
  refine measure_mono_null (fun X hX => ?_) h0
  have hX' : ¬ ∀ i j, i ≠ j → X i ≠ X j := hX
  push Not at hX'
  obtain ⟨i, j, hij, hX⟩ := hX'
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, hX⟩
  · exact ⟨j, i, h, hX.symm⟩

theorem rpow_neg_le_one_add {ρ s u : ℝ} (hρ : 0 ≤ ρ) (hs : 0 < s) (hsu : s ≤ u) :
    ρ ^ (-s) ≤ 1 + ρ ^ (-u) := by
  rcases hρ.eq_or_lt with h | h
  · subst h; rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]; norm_num
  · have hu0 : 0 ≤ ρ ^ (-u) := Real.rpow_nonneg h.le _
    rcases le_total ρ 1 with h1 | h1
    · have := Real.rpow_le_rpow_of_exponent_ge h h1 (by linarith : -u ≤ -s)
      linarith
    · have := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith : -s ≤ 0)
      linarith

/-- Near the diagonal: `|K(z)| ≤ 2 C_K r^{u-s} ρ^{-u}` for `0 < ρ < r ≤ 1`. -/
theorem abs_K_near_le {s u CK : ℝ} {K : UnitAddTorus (Fin d) → ℝ}
    (hKb : ∀ z, |K z| ≤ CK * (1 + torusDist z 0 ^ (-s))) (hs : 0 < s) (hsu : s < u)
    {r : ℝ} (hr1 : r ≤ 1) {z : UnitAddTorus (Fin d)} (hρ0 : 0 < torusDist z 0)
    (hρr : torusDist z 0 < r) :
    |K z| ≤ 2 * CK * r ^ (u - s) * torusDist z 0 ^ (-u) := by
  set ρ := torusDist z 0
  have hCK := ck_nonneg hKb hs
  have h1 : 1 ≤ ρ ^ (-s) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ0 (by linarith) (by linarith)
  have h2 : ρ ^ (-s) = ρ ^ (u - s) * ρ ^ (-u) := by
    rw [← Real.rpow_add hρ0]; congr 1; ring
  have h3 : ρ ^ (u - s) ≤ r ^ (u - s) := Real.rpow_le_rpow hρ0.le hρr.le (by linarith)
  have h4 : 0 ≤ ρ ^ (-u) := Real.rpow_nonneg hρ0.le _
  calc |K z| ≤ CK * (1 + ρ ^ (-s)) := hKb z
    _ ≤ CK * (2 * ρ ^ (-s)) := mul_le_mul_of_nonneg_left (by linarith) hCK
    _ = 2 * CK * (ρ ^ (u - s) * ρ ^ (-u)) := by rw [h2]; ring
    _ ≤ 2 * CK * (r ^ (u - s) * ρ ^ (-u)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 h4) (by positivity)
    _ = _ := by ring

/-- `ℝ≥0∞` form of the near-diagonal bound (valid also on the diagonal). -/
theorem ofReal_K_near_le {s u CK : ℝ} {K : UnitAddTorus (Fin d) → ℝ}
    (hKb : ∀ z, |K z| ≤ CK * (1 + torusDist z 0 ^ (-s))) (hs : 0 < s) (hsu : s < u)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (z : UnitAddTorus (Fin d)) :
    ENNReal.ofReal (if torusDist z 0 < r then |K z| else 0) ≤
      ENNReal.ofReal (2 * CK * r ^ (u - s)) * (ENNReal.ofReal (torusDist z 0)) ^ (-u) := by
  have hCK := ck_nonneg hKb hs
  split_ifs with h
  · rcases (torusDist_nonneg z 0).eq_or_lt with h0 | h0
    · rw [← h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith)]
      rcases hCK.eq_or_lt with hc | hc
      · have := hKb z
        rw [← h0, Real.zero_rpow (by linarith), add_zero, mul_one, ← hc] at this
        rw [abs_nonpos_iff.1 this, abs_zero, ENNReal.ofReal_zero]; exact zero_le
      · rw [ENNReal.mul_top (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)]
        exact le_top
    · rw [ENNReal.ofReal_rpow_of_pos h0, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (abs_K_near_le hKb hs hsu hr1 h0 h)
  · rw [ENNReal.ofReal_zero]; exact zero_le

/-- The real `u`-power kernel is `μ ⊗ μ`-integrable for `μ` of finite `u`-energy. -/
theorem integrable_rpow_prod {u : ℝ} (hu : 0 < u) {μ : EmpSpace d} (hμ : uEnergy u μ ≠ ⊤) :
    Integrable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      torusDist p.1 p.2 ^ (-u)) (μ.toMeasure.prod μ.toMeasure) := by
  have hmeasE : Measurable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      (ENNReal.ofReal (torusDist p.1 p.2)) ^ (-u)) :=
    (ENNReal.continuous_rpow_const.comp
      (ENNReal.continuous_ofReal.comp continuous_torusDist)).measurable
  refine ⟨(continuous_torusDist.measurable.pow_const _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => Real.rpow_nonneg
    (torusDist_nonneg _ _) _)]
  refine lt_of_le_of_lt ?_ hμ.lt_top
  rw [uEnergy, ← lintegral_prod _ hmeasE.aemeasurable]
  refine lintegral_mono fun p => ?_
  rcases (torusDist_nonneg p.1 p.2).eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith), ENNReal.ofReal_zero]; exact zero_le
  · rw [ENNReal.ofReal_rpow_of_pos h]

theorem integrable_K_prod {s u CK : ℝ} {K : UnitAddTorus (Fin d) → ℝ} (hK : ContinuousOn K {0}ᶜ)
    (hKb : ∀ z, |K z| ≤ CK * (1 + torusDist z 0 ^ (-s))) (hs : 0 < s) (hsu : s ≤ u)
    {μ : EmpSpace d} (hμ : uEnergy u μ ≠ ⊤) :
    Integrable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) => K (p.1 - p.2))
      (μ.toMeasure.prod μ.toMeasure) := by
  have hCK := ck_nonneg hKb hs
  have hR := ((integrable_rpow_prod (by linarith) hμ).add (integrable_const 2)).const_mul CK
  refine hR.mono' (((measurable_of_continuousOn_compl hK).comp
    (measurable_fst.sub measurable_snd)).aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  refine (hKb _).trans (mul_le_mul_of_nonneg_left ?_ hCK)
  rw [torusDist_sub_zero]
  have := rpow_neg_le_one_add (torusDist_nonneg p.1 p.2) hs hsu
  simp only [Pi.add_apply]
  linarith

/-- `|∬ K(x - y) - ∬ K_far(x - y)| ≤ 2 C_K r^{u-s} E_u(μ)` for `μ` of finite `u`-energy. -/
theorem abs_pair_sub_far_le {s u CK : ℝ} {K : UnitAddTorus (Fin d) → ℝ}
    (hK : ContinuousOn K {0}ᶜ) (hKb : ∀ z, |K z| ≤ CK * (1 + torusDist z 0 ^ (-s)))
    (hs : 0 < s) (hsu : s < u) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {μ : EmpSpace d} (hμ : uEnergy u μ ≠ ⊤) :
    |(∫ x, ∫ y, K (x - y) ∂μ.toMeasure ∂μ.toMeasure) - pairFun (kfar K r) μ| ≤
      2 * CK * r ^ (u - s) * (uEnergy u μ).toReal := by
  have hCK := ck_nonneg hKb hs
  have hKi := integrable_K_prod hK hKb hs hsu.le hμ
  have hFi : Integrable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      kfar K r (p.1 - p.2)) (μ.toMeasure.prod μ.toMeasure) :=
    (diffBCF (continuous_kfar hK hr)).integrable _
  have hmeasE : Measurable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      (ENNReal.ofReal (torusDist p.1 p.2)) ^ (-u)) :=
    (ENNReal.continuous_rpow_const.comp
      (ENNReal.continuous_ofReal.comp continuous_torusDist)).measurable
  rw [← integral_prod _ hKi, pairFun, ← integral_sub hKi hFi]
  refine (abs_integral_le_integral_abs).trans ?_
  have hgi : Integrable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      |K (p.1 - p.2) - kfar K r (p.1 - p.2)|) (μ.toMeasure.prod μ.toMeasure) := (hKi.sub hFi).abs
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => abs_nonneg _)
    hgi.aestronglyMeasurable]
  have hle : ∫⁻ p, ENNReal.ofReal |K (p.1 - p.2) - kfar K r (p.1 - p.2)|
      ∂(μ.toMeasure.prod μ.toMeasure) ≤
      ENNReal.ofReal (2 * CK * r ^ (u - s)) * uEnergy u μ := by
    rw [uEnergy, ← lintegral_prod _ hmeasE.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun p => ?_
    refine (ENNReal.ofReal_le_ofReal (abs_sub_kfar_le K hr _)).trans ?_
    have := ofReal_K_near_le hKb hs hsu hr hr1 (p.1 - p.2)
    rwa [torusDist_sub_zero] at this ⊢
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ) hle).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

theorem rSeq_le_one (n : ℕ) : rSeq n ≤ 1 := by
  unfold rSeq
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem tendsto_rSeq_rpow {e : ℝ} (he : 0 < e) : Tendsto (fun n => rSeq n ^ e) atTop (𝓝 0) := by
  have := ((Real.continuousAt_rpow_const 0 e (Or.inr he.le)).tendsto).comp tendsto_rSeq
  rwa [Real.zero_rpow he.ne'] at this

theorem abs_pairFun_le {H : UnitAddTorus (Fin d) → ℝ} {M : ℝ} (hH : ∀ z, |H z| ≤ M)
    (μ : EmpSpace d) : |pairFun H μ| ≤ M := by
  have := norm_integral_le_of_norm_le_const (μ := μ.toMeasure.prod μ.toMeasure)
    (f := fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) => H (p.1 - p.2))
    (Eventually.of_forall fun p => (Real.norm_eq_abs _).trans_le (hH _))
  simpa [pairFun] using this

/-- Termwise near-diagonal sums. -/
theorem nearSum_le {n : ℕ} {s u CK : ℝ} {K : UnitAddTorus (Fin d) → ℝ}
    (hKb : ∀ z, |K z| ≤ CK * (1 + torusDist z 0 ^ (-s))) (hs : 0 < s) (hsu : s < u)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (X : Fin n → UnitAddTorus (Fin d))
    (hX : ∀ i j, i ≠ j → X i ≠ X j) :
    ∑ i, ∑ j, (if i ≠ j ∧ torusDist (X i) (X j) < r then |K (X i - X j)| else 0) ≤
      2 * CK * r ^ (u - s) *
        ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-u) else 0) := by
  have hCK := ck_nonneg hKb hs
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  · by_cases hρ : torusDist (X i) (X j) < r
    · rw [if_pos ⟨hij, hρ⟩, if_pos hij]
      have h := abs_K_near_le hKb hs hsu hr1 (z := X i - X j)
        (by rw [torusDist_sub_zero]; exact torusDist_pos (hX i j hij))
        (by rwa [torusDist_sub_zero])
      rwa [torusDist_sub_zero] at h
    · rw [if_neg (fun h => hρ h.2), if_pos hij]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (torusDist_nonneg _ _) _)

theorem abs_offSum_sub_le {n : ℕ} {K : UnitAddTorus (Fin d) → ℝ} {r : ℝ} (hr : 0 < r)
    (X : Fin n → UnitAddTorus (Fin d)) :
    |∑ i, ∑ j, (if i ≠ j then K (X i - X j) - kfar K r (X i - X j) else 0)| ≤
      ∑ i, ∑ j, (if i ≠ j ∧ torusDist (X i) (X j) < r then |K (X i - X j)| else 0) := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  by_cases hij : i = j
  · simp [hij]
  · rw [if_pos hij]
    have h := abs_sub_kfar_le K hr (X i - X j)
    rw [torusDist_sub_zero] at h
    refine h.trans ?_
    by_cases hρ : torusDist (X i) (X j) < r
    · rw [if_pos hρ, if_pos ⟨hij, hρ⟩]
    · rw [if_neg hρ, if_neg (fun h => hρ h.2)]

theorem abs_offSum_le {n : ℕ} {s CK : ℝ} {K : UnitAddTorus (Fin d) → ℝ}
    (hKb : ∀ z, |K z| ≤ CK * (1 + torusDist z 0 ^ (-s))) (hs : 0 < s)
    (X : Fin n → UnitAddTorus (Fin d)) :
    |∑ i, ∑ j, (if i ≠ j then K (X i - X j) else 0)| ≤
      CK * (n : ℝ) ^ 2 + CK * ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-s) else 0) := by
  have hCK : 0 ≤ CK := ck_nonneg hKb hs
  have e : CK * (n : ℝ) ^ 2 + CK * ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-s) else 0)
      = ∑ i : Fin n, ∑ j : Fin n,
          (CK + CK * (if i ≠ j then torusDist (X i) (X j) ^ (-s) else 0)) := by
    simp only [sum_add_distrib, mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  by_cases hij : i = j
  · simp [hij, hCK]
  · rw [if_pos hij, if_pos hij]
    have := hKb (X i - X j)
    rw [torusDist_sub_zero] at this
    linarith

/-- **`eq:macrobnd#diagonal-cutoff`** (L684–L697). -/
theorem diagonalCutoff : DiagonalCutoffStmt := by
  intro d hd s a B L κ α hs hsd ha hL N β b b₁ b₂ b₃ c₀ f φ Q βlim hML hβ
  obtain ⟨CU, hCU⟩ := limitUEnergy d hd s a B L κ α hs hsd ha hL βlim hβ
  obtain ⟨hA, hlint, hfin, -⟩ := hCU N β b b₁ b₂ b₃ c₀ f φ Q hML
  obtain ⟨hbad, -, hconv, -⟩ := hML
  obtain ⟨-, hN2, hβk, href, hcore, -, -, hnorm, -⟩ := hbad
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  set u : ℝ := ((d : ℝ) + s) / 2 with hu_def
  have hsu : s < u := by rw [hu_def]; linarith
  have hu : 0 < u := by linarith
  have hud : u < d := by rw [hu_def]; linarith
  set CU' := max CU 0 with hCU'
  have hCU'0 : 0 ≤ CU' := le_max_right _ _
  refine ⟨2 * CU', fun K CK hK hKb => ?_⟩
  have hCK := ck_nonneg hKb hs0
  have hKm := measurable_of_continuousOn_compl hK
  -- the near-diagonal bound at each index
  have hnear : ∀ k (r : ℝ), 0 < r → r ≤ 1 →
      ((N (φ k) : ℝ) ^ 2)⁻¹ * ∫ X, f (φ k) X ^ 2 *
        ∑ i, ∑ j, (if i ≠ j ∧ torusDist (X i) (X j) < r then |K (X i - X j)| else 0)
        ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))) ≤
      2 * CK * r ^ (u - s) * (((N (φ k) : ℝ) ^ 2)⁻¹ * ∫ X, f (φ k) X ^ 2 *
        ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-u) else 0)
        ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k)))) := by
    intro k r hr hr1
    have hIu := integrable_sq_offDiag (p := u) hd hs hsd ha (hβk (φ k)).1 (href (φ k))
      (hcore (φ k)) hud
    have hle : ∫ X, f (φ k) X ^ 2 *
        ∑ i, ∑ j, (if i ≠ j ∧ torusDist (X i) (X j) < r then |K (X i - X j)| else 0)
        ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))) ≤
        ∫ X, 2 * CK * r ^ (u - s) * (f (φ k) X ^ 2 *
          ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-u) else 0))
          ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun X => mul_nonneg (sq_nonneg _)
        (sum_nonneg fun i _ => sum_nonneg fun j _ => by split_ifs <;> simp))
        (hIu.const_mul _) ?_
      filter_upwards [ae_noCollision hd] with X hX
      have := nearSum_le hKb hs0 hsu hr hr1 X hX
      calc f (φ k) X ^ 2 *
            ∑ i, ∑ j, (if i ≠ j ∧ torusDist (X i) (X j) < r then |K (X i - X j)| else 0)
          ≤ f (φ k) X ^ 2 * (2 * CK * r ^ (u - s) *
            ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-u) else 0)) :=
            mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ = _ := by ring
    rw [integral_const_mul] at hle
    calc _ ≤ ((N (φ k) : ℝ) ^ 2)⁻¹ * (2 * CK * r ^ (u - s) * ∫ X, f (φ k) X ^ 2 *
          ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-u) else 0)
          ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k)))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ := by ring
  have hconst : ∀ r : ℝ, 0 < r → 2 * CK * r ^ (u - s) * CU ≤ 2 * CU' * CK * r ^ (u - s) :=
    fun r hr => by
      have h1 : 0 ≤ 2 * CK * r ^ (u - s) := by positivity
      have := mul_le_mul_of_nonneg_left (le_max_left CU 0) h1
      linarith
  refine ⟨fun r hr hr1 => ⟨?_, ?_⟩, fun F => ?_⟩
  · -- near-diagonal bound for large `N`
    filter_upwards [hA] with k hk
    refine (hnear k r hr hr1).trans ?_
    exact (mul_le_mul_of_nonneg_left hk (by positivity)).trans (hconst r hr)
  · -- near-diagonal bound for the limit
    calc ∫⁻ μ, ∫⁻ x, ∫⁻ y, ENNReal.ofReal
            (if torusDist x y < r then |K (x - y)| else 0) ∂μ.toMeasure ∂μ.toMeasure
            ∂(Q : Measure (EmpSpace d))
        ≤ ∫⁻ μ, ENNReal.ofReal (2 * CK * r ^ (u - s)) * uEnergy u μ
            ∂(Q : Measure (EmpSpace d)) := by
          refine lintegral_mono fun μ => ?_
          rw [uEnergy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun x => ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun y => ?_
          have := ofReal_K_near_le hKb hs0 hsu hr hr1 (x - y)
          rwa [torusDist_sub_zero] at this
      _ = ENNReal.ofReal (2 * CK * r ^ (u - s)) * ∫⁻ μ, uEnergy u μ ∂(Q : Measure (EmpSpace d)) :=
          lintegral_const_mul _ (measurable_uEnergy hu)
      _ ≤ ENNReal.ofReal (2 * CK * r ^ (u - s)) * ENNReal.ofReal CU := by gcongr
      _ ≤ ENNReal.ofReal (2 * CU' * CK * r ^ (u - s)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hconst r hr)
  · -- passage to the limit
    set Ψ : EmpSpace d → ℝ := fun μ => ∫ x, ∫ y, K (x - y) ∂μ.toMeasure ∂μ.toMeasure with hΨ
    have hEint : Integrable (fun μ => (uEnergy u μ).toReal) (Q : Measure (EmpSpace d)) :=
      integrable_toReal_of_lintegral_ne_top (measurable_uEnergy hu).aemeasurable
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint)
    have hEle : ∫ μ, (uEnergy u μ).toReal ∂(Q : Measure (EmpSpace d)) ≤ CU' := by
      rw [integral_toReal (measurable_uEnergy hu).aemeasurable (hfin.mono fun μ h => h.lt_top)]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans (le_of_eq ENNReal.toReal_ofReal')
    have hdiff : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ᵐ μ ∂(Q : Measure (EmpSpace d)),
        |Ψ μ - pairFun (kfar K r) μ| ≤ 2 * CK * r ^ (u - s) * (uEnergy u μ).toReal :=
      fun r hr hr1 => hfin.mono fun μ hμ => abs_pair_sub_far_le hK hKb hs0 hsu hr hr1 hμ
    have hΨmeas : AEStronglyMeasurable Ψ (Q : Measure (EmpSpace d)) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun n => pairFun (kfar K (rSeq n)))
        (fun n => (continuous_pairFun (continuous_kfar hK (rSeq_pos n))).aestronglyMeasurable) ?_
      have hall : ∀ᵐ μ ∂(Q : Measure (EmpSpace d)), ∀ n,
          |Ψ μ - pairFun (kfar K (rSeq n)) μ| ≤
            2 * CK * rSeq n ^ (u - s) * (uEnergy u μ).toReal :=
        ae_all_iff.2 fun n => hdiff _ (rSeq_pos n) (rSeq_le_one n)
      filter_upwards [hall] with μ hμ
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun n => 2 * CK * rSeq n ^ (u - s) * (uEnergy u μ).toReal)
        (fun n => norm_nonneg _) (fun n => ?_) ?_
      · rw [Real.norm_eq_abs, abs_sub_comm]; exact hμ n
      · have := ((tendsto_rSeq_rpow (by linarith : 0 < u - s)).const_mul (2 * CK)).mul_const
          (uEnergy u μ).toReal
        simpa using this
    have hΨint : Integrable Ψ (Q : Measure (EmpSpace d)) := by
      refine ((integrable_const (CK * (1 + (1 / 2) ^ (-s)))).add
        (hEint.const_mul (2 * CK * 1 ^ (u - s)))).mono' hΨmeas ?_
      filter_upwards [hdiff 1 one_pos le_rfl] with μ hμ
      have h1 := abs_pairFun_le (abs_kfar_le hKb hs0 one_pos) μ
      rw [Real.norm_eq_abs]
      have : |Ψ μ| ≤ |Ψ μ - pairFun (kfar K 1) μ| + |pairFun (kfar K 1) μ| := by
        have := abs_add_le (Ψ μ - pairFun (kfar K 1) μ) (pairFun (kfar K 1) μ)
        rwa [sub_add_cancel] at this
      simp only [Pi.add_apply]
      linarith
    have hFΨ : Integrable (fun μ => F μ * Ψ μ) (Q : Measure (EmpSpace d)) :=
      hΨint.bdd_mul (c := ‖F‖) F.continuous.aestronglyMeasurable
        (ae_of_all _ fun μ => F.norm_coe_le_norm μ)
    set M : ℝ := ‖F‖ * (2 * CK) * CU' with hM
    have hM0 : 0 ≤ M := by positivity
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n, hn⟩ := (((tendsto_rSeq_rpow (by linarith : 0 < u - s)).const_mul (M + 1)).eventually
      (gt_mem_nhds (by rw [mul_zero]; positivity : (M + 1) * 0 < ε / 3))).exists
    set r := rSeq n with hr_def
    have hr := rSeq_pos n
    have hr1 := rSeq_le_one n
    have hMr : M * r ^ (u - s) < ε / 3 := by
      have : 0 ≤ r ^ (u - s) := Real.rpow_nonneg hr.le _
      nlinarith
    set G : EmpSpace d →ᵇ ℝ := F * pairFunBCF (continuous_kfar hK hr) with hG
    have hGapp : ∀ μ, G μ = F μ * pairFun (kfar K r) μ := fun μ => rfl
    obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.1 (hconv G) (ε / 3) (by positivity)
    obtain ⟨k₂, hk₂⟩ := eventually_atTop.1 hA
    refine ⟨max k₁ k₂, fun k hk => ?_⟩
    have hk1 := hk₁ k (le_of_max_le_left hk)
    have hk2 := hk₂ k (le_of_max_le_right hk)
    set P := smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k)) with hP
    have hn0 : N (φ k) ≠ 0 := by have := hN2 (φ k); omega
    have hNpos : (0 : ℝ) < (N (φ k) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ N (φ k) := by exact_mod_cast (show 1 ≤ N (φ k) by omega)
      positivity
    have hfS' : ContDiff ℝ ∞ (fun y => f (φ k) (ConfigurationLift d (N (φ k)) y)) := hcore (φ k)
    have hfm : Measurable (f (φ k)) := measurable_of_lift hfS'.continuous
    have hI2 := integrable_sq_smoothCore hd hs hsd ha (hβk (φ k)).1 (href (φ k)) (hcore (φ k))
    have hIs := integrable_sq_offDiag (p := s) hd hs hsd ha (hβk (φ k)).1 (href (φ k))
      (hcore (φ k)) hsd
    have hIu := integrable_sq_offDiag (p := u) hd hs hsd ha (hβk (φ k)).1 (href (φ k))
      (hcore (φ k)) hud
    -- integrability of the prelimit integrand
    have hSm : Measurable (fun X : Configuration d (N (φ k)) =>
        ∑ i, ∑ j, (if i ≠ j then K (X i - X j) else 0)) :=
      Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => by
        by_cases hij : i ≠ j
        · simp only [if_pos hij]
          exact hKm.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
        · simp only [if_neg hij]; exact measurable_const
    have hAint : Integrable (fun X => f (φ k) X ^ 2 * F (emp X) *
        (((N (φ k) : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, (if i ≠ j then K (X i - X j) else 0))) P := by
      refine (((hI2.const_mul (CK * (N (φ k) : ℝ) ^ 2)).add (hIs.const_mul CK)).const_mul
        (‖F‖ * ((N (φ k) : ℝ) ^ 2)⁻¹)).mono'
        (((hfm.pow_const 2).mul (F.continuous.measurable.comp measurable_emp)).mul
          (measurable_const.mul hSm)).aestronglyMeasurable (Eventually.of_forall fun X => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((N (φ k) : ℝ) ^ 2)⁻¹)]
      have h1 := abs_offSum_le hKb hs0 X
      have h2 : |F (emp X)| ≤ ‖F‖ := F.norm_coe_le_norm _
      have h3 : 0 ≤ ((N (φ k) : ℝ) ^ 2)⁻¹ := by positivity
      calc f (φ k) X ^ 2 * |F (emp X)| * (((N (φ k) : ℝ) ^ 2)⁻¹ *
            |∑ i, ∑ j, (if i ≠ j then K (X i - X j) else 0)|)
          ≤ f (φ k) X ^ 2 * ‖F‖ * (((N (φ k) : ℝ) ^ 2)⁻¹ * (CK * (N (φ k) : ℝ) ^ 2 +
            CK * ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-s) else 0))) := by
            gcongr
        _ = _ := by simp only [Pi.add_apply]; ring
    have hBint : Integrable (fun X => f (φ k) X ^ 2 * G (emp X)) P :=
      hI2.mul_bdd (c := ‖G‖) (G.continuous.measurable.comp measurable_emp).aestronglyMeasurable
        (ae_of_all _ fun X => G.norm_coe_le_norm _)
    -- prelimit difference
    have hAB : |∫ X, f (φ k) X ^ 2 * F (emp X) *
        (((N (φ k) : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, (if i ≠ j then K (X i - X j) else 0)) ∂P -
        ∫ X, f (φ k) X ^ 2 * G (emp X) ∂P| ≤ M * r ^ (u - s) := by
      rw [← integral_sub hAint hBint]
      refine (abs_integral_le_integral_abs).trans ?_
      have hle : ∫ X, |f (φ k) X ^ 2 * F (emp X) *
          (((N (φ k) : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, (if i ≠ j then K (X i - X j) else 0)) -
          f (φ k) X ^ 2 * G (emp X)| ∂P ≤
          ∫ X, ‖F‖ * (2 * CK * r ^ (u - s)) * (((N (φ k) : ℝ) ^ 2)⁻¹ *
            (f (φ k) X ^ 2 * ∑ i, ∑ j,
              (if i ≠ j then torusDist (X i) (X j) ^ (-u) else 0))) ∂P := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun X => abs_nonneg _)
          ((hIu.const_mul _).const_mul _) ?_
        filter_upwards [ae_noCollision hd] with X hX
        rw [hGapp, pairFun_emp hn0 (continuous_kfar hK hr)]
        have hdiag : ∑ i, ∑ j, kfar K r (X i - X j) =
            ∑ i, ∑ j, (if i ≠ j then kfar K r (X i - X j) else 0) := by
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          by_cases hij : i = j
          · subst hij; rw [sub_self, kfar_zero K hr, if_neg (not_not.2 rfl)]
          · rw [if_pos hij]
        have e : f (φ k) X ^ 2 * F (emp X) *
            (((N (φ k) : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, (if i ≠ j then K (X i - X j) else 0)) -
            f (φ k) X ^ 2 * (F (emp X) * (((N (φ k) : ℝ) ^ 2)⁻¹ *
              ∑ i, ∑ j, kfar K r (X i - X j))) =
            f (φ k) X ^ 2 * F (emp X) * ((N (φ k) : ℝ) ^ 2)⁻¹ *
              ∑ i, ∑ j, (if i ≠ j then K (X i - X j) - kfar K r (X i - X j) else 0) := by
          rw [hdiag]
          have : ∑ i, ∑ j, (if i ≠ j then K (X i - X j) - kfar K r (X i - X j) else 0) =
              ∑ i, ∑ j, (if i ≠ j then K (X i - X j) else 0) -
                ∑ i, ∑ j, (if i ≠ j then kfar K r (X i - X j) else 0) := by
            rw [← sum_sub_distrib]
            refine sum_congr rfl fun i _ => ?_
            rw [← sum_sub_distrib]
            refine sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
          rw [this]; ring
        rw [e, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((N (φ k) : ℝ) ^ 2)⁻¹)]
        have h1 := (abs_offSum_sub_le hr X).trans (nearSum_le hKb hs0 hsu hr hr1 X hX)
        have h2 : |F (emp X)| ≤ ‖F‖ := F.norm_coe_le_norm _
        calc f (φ k) X ^ 2 * |F (emp X)| * ((N (φ k) : ℝ) ^ 2)⁻¹ *
              |∑ i, ∑ j, (if i ≠ j then K (X i - X j) - kfar K r (X i - X j) else 0)|
            ≤ f (φ k) X ^ 2 * ‖F‖ * ((N (φ k) : ℝ) ^ 2)⁻¹ * (2 * CK * r ^ (u - s) *
              ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-u) else 0)) := by gcongr
          _ = _ := by ring
      refine hle.trans ?_
      rw [integral_const_mul, integral_const_mul]
      have hk2' : ((N (φ k) : ℝ) ^ 2)⁻¹ * ∫ X, f (φ k) X ^ 2 *
          ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-u) else 0) ∂P ≤ CU' :=
        hk2.trans (le_max_left _ _)
      rw [hM]
      have h0 : 0 ≤ ‖F‖ * (2 * CK * r ^ (u - s)) := by positivity
      calc ‖F‖ * (2 * CK * r ^ (u - s)) * (((N (φ k) : ℝ) ^ 2)⁻¹ * ∫ X, f (φ k) X ^ 2 *
            ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-u) else 0) ∂P)
          ≤ ‖F‖ * (2 * CK * r ^ (u - s)) * CU' := mul_le_mul_of_nonneg_left hk2' h0
        _ = _ := by ring
    -- limit difference
    have hLL : |∫ μ, G μ ∂(Q : Measure (EmpSpace d)) -
        ∫ μ, F μ * Ψ μ ∂(Q : Measure (EmpSpace d))| ≤ M * r ^ (u - s) := by
      rw [← integral_sub (G.integrable _) hFΨ]
      refine (abs_integral_le_integral_abs).trans ?_
      have hle : ∫ μ, |G μ - F μ * Ψ μ| ∂(Q : Measure (EmpSpace d)) ≤
          ∫ μ, ‖F‖ * (2 * CK * r ^ (u - s)) * (uEnergy u μ).toReal
            ∂(Q : Measure (EmpSpace d)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun μ => abs_nonneg _)
          (hEint.const_mul _) ?_
        filter_upwards [hdiff r hr hr1] with μ hμ
        rw [hGapp, ← mul_sub, abs_mul, abs_sub_comm]
        have h2 : |F μ| ≤ ‖F‖ := F.norm_coe_le_norm _
        calc |F μ| * |Ψ μ - pairFun (kfar K r) μ|
            ≤ ‖F‖ * (2 * CK * r ^ (u - s) * (uEnergy u μ).toReal) :=
              mul_le_mul h2 hμ (abs_nonneg _) (norm_nonneg _)
          _ = _ := by ring
      refine hle.trans ?_
      rw [integral_const_mul, hM]
      have h0 : 0 ≤ ‖F‖ * (2 * CK * r ^ (u - s)) := by positivity
      calc ‖F‖ * (2 * CK * r ^ (u - s)) * ∫ μ, (uEnergy u μ).toReal ∂(Q : Measure (EmpSpace d))
          ≤ ‖F‖ * (2 * CK * r ^ (u - s)) * CU' := mul_le_mul_of_nonneg_left hEle h0
        _ = _ := by ring
    rw [Real.dist_eq] at hk1 ⊢
    have hk1' : |∫ X, f (φ k) X ^ 2 * G (emp X) ∂P - ∫ μ, G μ ∂(Q : Measure (EmpSpace d))| <
        ε / 3 := hk1
    have := abs_sub_le (∫ X, f (φ k) X ^ 2 * F (emp X) *
        (((N (φ k) : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, (if i ≠ j then K (X i - X j) else 0)) ∂P)
      (∫ X, f (φ k) X ^ 2 * G (emp X) ∂P) (∫ μ, F μ * Ψ μ ∂(Q : Measure (EmpSpace d)))
    have := abs_sub_le (∫ X, f (φ k) X ^ 2 * G (emp X) ∂P)
      (∫ μ, G μ ∂(Q : Measure (EmpSpace d))) (∫ μ, F μ * Ψ μ ∂(Q : Measure (EmpSpace d)))
    linarith

end RieszPoincare.Providers.SmoothCase.MacroBnd
