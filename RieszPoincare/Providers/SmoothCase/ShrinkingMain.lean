module

public import RieszPoincare.Providers.SmoothCase.Shrinking

@[expose] public section

set_option autoImplicit false

/-!
# `thm:scoreextension#shrinking-levels` (source L1560–L1564), conditional on `eq:middle` and
`eq:microsum`
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace RieszPoincare.Providers.SmoothCase

/-- `eq:exponents` (L1406–L1416): the interval `A/((A+1)u - s) < z < η < 1/u` is nonempty
because `s < u`. -/
theorem exists_exponents {s u : ℝ} (hs : 0 < s) (hsu : s < u) :
    ∃ z η : ℝ, (2 * s + 3) / ((2 * s + 3 + 1) * u - s) < z ∧ z < η ∧ η < 1 / u := by
  have hu0 : 0 < u := by linarith
  have hden : 0 < (2 * s + 3 + 1) * u - s := by nlinarith
  have hlohi : (2 * s + 3) / ((2 * s + 3 + 1) * u - s) < 1 / u := by
    rw [div_lt_div_iff₀ hden hu0]; nlinarith
  set lo := (2 * s + 3) / ((2 * s + 3 + 1) * u - s)
  exact ⟨(2 * lo + 1 / u) / 3, (lo + 2 * (1 / u)) / 3, by linarith, by linarith, by linarith⟩

/-- **`thm:scoreextension#shrinking-levels`** from `eq:middle` and `eq:microsum`. -/
theorem shrinkingLevels_of_parts (hmid : MiddleStmt) (hmic : MicrosumStmt) :
    ShrinkingLevelsStmt := by
  intro d hd s a B L κ α hs hsd ha hL
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hsu : s < ((d : ℝ) + s) / 2 := by linarith
  have hud : ((d : ℝ) + s) / 2 < d := by linarith
  have hu0 : 0 < ((d : ℝ) + s) / 2 := by linarith
  -- `eq:exponents`
  obtain ⟨z, η, hz, hzη, hηhi⟩ := exists_exponents hs0 hsu
  have hz0 : 0 < z := lt_trans (div_pos (by linarith) (by nlinarith)) hz
  have hη0 : 0 < η := hz0.trans hzη
  have hαm1 : z / η < 1 := (div_lt_one hη0).mpr hzη
  have hθ : 0 < (d : ℝ) - ((d : ℝ) + s) / 2 := by linarith
  have h1α : 0 < (1 - z / η) * ((d : ℝ) - ((d : ℝ) + s) / 2) := mul_pos (by linarith) hθ
  obtain ⟨K₁, M₁, hmid'⟩ := hmid d hd s a B L κ α hs hsd ha hL η hη0 hηhi
  obtain ⟨K₂, M₂, hmic'⟩ := hmic d hd s a B L κ α hs hsd ha hL z η hz hzη hηhi
  -- `thm:scoreextension#parameter-choice`: `M` with `a_M > 0`
  refine ⟨max K₁ K₂, max M₁ (max M₂ (⌈(d : ℝ) / ((1 - z / η) *
    ((d : ℝ) - ((d : ℝ) + s) / 2))⌉₊ + 1)), fun K hK M hM N β b b₁ b₂ b₃ c₀ f hseq ε hε => ?_⟩
  have hK₁ : K₁ ≤ K := le_trans (le_max_left _ _) hK
  have hK₂ : K₂ ≤ K := le_trans (le_max_right _ _) hK
  have hM₁ : M₁ ≤ M := le_trans (le_max_left _ _) hM
  have hM₂ : M₂ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hM₃ : ⌈(d : ℝ) / ((1 - z / η) * ((d : ℝ) - ((d : ℝ) + s) / 2))⌉₊ + 1 ≤ M :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  have haM : 0 < (1 - z / η) * ((d : ℝ) - ((d : ℝ) + s) / 2) * M - d := by
    have h1 := Nat.le_ceil ((d : ℝ) / ((1 - z / η) * ((d : ℝ) - ((d : ℝ) + s) / 2)))
    have h2 : ((⌈(d : ℝ) / ((1 - z / η) * ((d : ℝ) - ((d : ℝ) + s) / 2))⌉₊ + 1 : ℕ) : ℝ) ≤ M := by
      exact_mod_cast hM₃
    push_cast at h2
    have h3 : (d : ℝ) / ((1 - z / η) * ((d : ℝ) - ((d : ℝ) + s) / 2)) < M := by linarith
    rw [div_lt_iff₀ h1α] at h3
    linarith
  obtain ⟨r₀s, hr₀s, C₁, hC₁, hmidK⟩ := hmid' K hK₁ M hM₁
  obtain ⟨C₂, hC₂, N₀, hmicK⟩ := hmic' K hK₂ M hM₂ haM
  -- the tail `∑_{2^{-j} ≤ r₀} [(1+j)^{-2} + r^δ]`
  have hδ : 0 < ((d : ℝ) - ((d : ℝ) + s) / 2) / 2 := by linarith
  have hρ0 : 0 ≤ (2 : ℝ) ^ (-(((d : ℝ) - ((d : ℝ) + s) / 2) / 2)) := by positivity
  have hρ1 : (2 : ℝ) ^ (-(((d : ℝ) - ((d : ℝ) + s) / 2) / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have htail : Tendsto (fun j : ℕ => C₁ * (2 / ((j : ℝ) + 1) +
      ((2 : ℝ) ^ (-(((d : ℝ) - ((d : ℝ) + s) / 2) / 2))) ^ j /
        (1 - (2 : ℝ) ^ (-(((d : ℝ) - ((d : ℝ) + s) / 2) / 2))))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => 2 / ((j : ℝ) + 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have := h0.const_mul (2 : ℝ)
      simp only [mul_zero] at this
      refine this.congr fun j => ?_
      ring
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).div_const
      (1 - (2 : ℝ) ^ (-(((d : ℝ) - ((d : ℝ) + s) / 2) / 2)))
    simpa using (h1.add h2).const_mul C₁
  obtain ⟨j₁, hj₁⟩ := (htail.eventually (gt_mem_nhds (half_pos hε))).exists
  refine ⟨min r₀s ((2 : ℝ) ^ j₁)⁻¹, lt_min hr₀s (by positivity), fun r₀ hr₀ hr₀le => ?_⟩
  obtain ⟨hNt, hN2, hβ, href, hf, hsym, -, hnorm, hE⟩ := hseq
  -- the `N`-dependent terms tend to zero (`N → ∞` first)
  have hγ : 0 < 1 - η * (((d : ℝ) + s) / 2) := by
    have := (lt_div_iff₀ hu0).mp hηhi
    linarith
  have hNr : ∀ c : ℝ, 0 < c → Tendsto (fun k => (N k : ℝ) ^ (-c)) atTop (𝓝 0) := fun c hc =>
    (tendsto_rpow_neg_atTop hc).comp (tendsto_natCast_atTop_atTop.comp hNt)
  have hlev := (tendsto_hLevel_pow hs0 hγ).comp hNt
  have hk : Tendsto (fun k =>
      C₂ * (N k : ℝ) ^ (-(2 * (z / η) * η)) * energy (f k) (smoothLaw d s a (N k) (β k) (b k)) +
      C₂ * (N k : ℝ) ^ (-(η * ((1 - z / η) * ((d : ℝ) - ((d : ℝ) + s) / 2) * M - d))) * 1 +
      C₁ * (((hLevel s (N k) : ℝ) + 1) ^ 7 * (N k : ℝ) ^ (-(1 - η * (((d : ℝ) + s) / 2))) +
        4 / 3 * energy (f k) (smoothLaw d s a (N k) (β k) (b k)))) atTop (𝓝 0) := by
    have h1 := ((hNr (2 * (z / η) * η) (by positivity)).const_mul C₂).mul hE
    have h2 := ((hNr _ (mul_pos hη0 haM)).const_mul C₂).mul_const 1
    have h3 := (hlev.add (hE.const_mul (4 / 3))).const_mul C₁
    simpa using (h1.add h2).add h3
  filter_upwards [hk.eventually (gt_mem_nhds (half_pos hε)), tendsto_atTop.mp hNt N₀]
    with k hk1 hk2
  have hP := smoothLaw_isProbability hd hs hsd ha (N := N k) (hβ k).1 (href k).1
  have hE0 : 0 ≤ energy (f k) (smoothLaw d s a (N k) (β k) (b k)) :=
    integral_nonneg fun X => sq_nonneg _
  have hmicb := hmicK (N k) hk2 (hN2 k) (β k) (hβ k).1 (hβ k).2 (b k) (b₁ k) (b₂ k) (b₃ k)
    (c₀ k) (href k) (f k) (hf k) (hsym k)
  rw [hnorm k] at hmicb
  have hbound := setIntegral_shrinkViol_bound (integrable_sq_of_smoothCore (hf k) _)
    (fun X => sq_nonneg _) (by have := hN2 k; omega) hu0 hδ hC₁ hE0 j₁
    (hr₀le.trans (min_le_right _ _)) (hr₀le.trans (min_le_left _ _)) hmicb
    (fun j hj hlo hhi => hmidK (N k) (hN2 k) (β k) (hβ k).1 (hβ k).2 (b k) (b₁ k) (b₂ k) (b₃ k)
      (c₀ k) (href k) (f k) (hf k) (hnorm k) j hj hlo hhi)
  simp only [mul_add] at hbound hj₁ hk1 ⊢
  linarith

end RieszPoincare.Providers.SmoothCase
