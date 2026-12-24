module

public import Mathlib

@[expose] public section

/-!
# Superharmonic mean-value bound in zonal coordinates (dimension `d + 2`)

For `0 < p < d` the function `|x|^{-p}` is superharmonic in `ℝ^{d+2}`
(source L2624–L2636, `pr:macroeu#multiplier-compact-range`).  We prove the quantitative
zonal form used for `eq:eumult`: with `Q(σ,θ) = a² + σ² + 2aσ cos θ` and `0 < r < a`,
`∫₀^π sin^d θ · Q(r,θ)^{-p/2} dθ ≤ a^{-p} S - κ r²`,  `S = ∫₀^π sin^d`.

Proof route (deviation from the source's divergence theorem on balls): a two-dimensional
divergence identity in polar coordinates `(σ, θ)`, integrated by two one-dimensional
fundamental theorems of calculus and Fubini on a rectangle.
-/

open Real MeasureTheory Set intervalIntegral Function

namespace RieszPoincare.EuclidLimReg

/-- `Q(σ,θ) = a² + σ² + 2aσ cos θ = |a e + σ ω|²` with `cos θ = e·ω`. -/
noncomputable def qf (a σ θ : ℝ) : ℝ := a ^ 2 + σ ^ 2 + 2 * a * σ * cos θ

lemma qf_ge {a σ : ℝ} (θ : ℝ) (ha : 0 ≤ a) (hσ : 0 ≤ σ) : (a - σ) ^ 2 ≤ qf a σ θ := by
  unfold qf; nlinarith [neg_one_le_cos θ, mul_nonneg ha hσ]

lemma qf_le {a σ : ℝ} (θ : ℝ) (ha : 0 ≤ a) (hσ : 0 ≤ σ) : qf a σ θ ≤ (a + σ) ^ 2 := by
  unfold qf; nlinarith [cos_le_one θ, mul_nonneg ha hσ]

lemma qf_pos {a σ : ℝ} (θ : ℝ) (ha : 0 < a) (hσ : 0 ≤ σ) (hσa : σ < a) : 0 < qf a σ θ :=
  lt_of_lt_of_le (pow_pos (sub_pos.2 hσa) 2) (qf_ge θ ha.le hσ)

@[fun_prop]
lemma Continuous.qf {α : Type*} [TopologicalSpace α] {f g h : α → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous (fun x => qf (f x) (g x) (h x)) := by
  unfold RieszPoincare.EuclidLimReg.qf; fun_prop

lemma qf_symm (a σ θ : ℝ) : qf a σ θ = qf σ a θ := by unfold qf; ring

lemma hasDerivAt_qf_fst (a σ θ : ℝ) :
    HasDerivAt (fun σ => qf a σ θ) (2 * σ + 2 * a * cos θ) σ := by
  have h := (((hasDerivAt_id σ).mul (hasDerivAt_id σ)).const_add (a ^ 2)).add
    ((hasDerivAt_id σ).const_mul (2 * a * cos θ))
  have e : (fun σ => qf a σ θ) = fun x => a ^ 2 + id x * id x + 2 * a * cos θ * id x := by
    funext x; simp only [qf, id]; ring
  rw [e]; exact h.congr_deriv (by simp only [id]; ring)

lemma hasDerivAt_qf_snd (a σ θ : ℝ) :
    HasDerivAt (fun θ => qf a σ θ) (-(2 * a * σ * sin θ)) θ := by
  have h := ((hasDerivAt_cos θ).const_mul (2 * a * σ)).const_add (a ^ 2 + σ ^ 2)
  have e : (fun θ => qf a σ θ) = fun x => a ^ 2 + σ ^ 2 + 2 * a * σ * cos x := by
    funext x; rfl
  rw [e]; exact h.congr_deriv (by ring)

lemma continuousOn_qf_rpow {a τ : ℝ} (ha : 0 < a) (hτ : τ < a) (e : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ => qf a z.1 z.2 ^ e) (Icc 0 τ ×ˢ univ) := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  exact ContinuousAt.rpow_const (f := fun z : ℝ × ℝ => qf a z.1 z.2) (by unfold qf; fun_prop)
    (Or.inl (qf_pos z.2 ha hz.1.1 (lt_of_le_of_lt hz.1.2 hτ)).ne')

/-- Fubini for interval integrals of a function continuous on the closed rectangle. -/
lemma intervalIntegral_swap {u : ℝ → ℝ → ℝ} {a b c e : ℝ} (hab : a ≤ b) (hce : c ≤ e)
    (hu : ContinuousOn (uncurry u) (Icc a b ×ˢ Icc c e)) :
    ∫ x in a..b, ∫ y in c..e, u x y = ∫ y in c..e, ∫ x in a..b, u x y := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hce]
  apply MeasureTheory.integral_integral_swap
  rw [Measure.prod_restrict]
  have : IntegrableOn (uncurry u) (Icc a b ×ˢ Icc c e) (volume.prod volume) :=
    hu.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact this.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)


/-- Slices of a function continuous on `Icc 0 τ ×ˢ univ`. -/
lemma contOn_slice_fst {u : ℝ → ℝ → ℝ} {τ : ℝ} (hu : ContinuousOn (uncurry u) (Icc 0 τ ×ˢ univ))
    (θ : ℝ) : ContinuousOn (fun σ => u σ θ) (Icc 0 τ) :=
  hu.comp (Continuous.continuousOn (by fun_prop : Continuous fun σ : ℝ => (σ, θ)))
    (fun _ hσ => ⟨hσ, trivial⟩)

lemma cont_slice_snd {u : ℝ → ℝ → ℝ} {τ : ℝ} (hu : ContinuousOn (uncurry u) (Icc 0 τ ×ˢ univ))
    {σ : ℝ} (hσ : σ ∈ Icc 0 τ) : Continuous (fun θ => u σ θ) :=
  continuousOn_univ.1 (hu.comp (Continuous.continuousOn (by fun_prop : Continuous fun θ : ℝ => (σ, θ)))
    (fun _ _ => ⟨hσ, trivial⟩))

/-- A parametric interval integral of a function continuous on `Icc 0 τ ×ˢ univ` is
continuous on `Icc 0 τ`. -/
lemma contOn_param {u : ℝ → ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hu : ContinuousOn (uncurry u) (Icc 0 τ ×ˢ univ)) (c e : ℝ) :
    ContinuousOn (fun σ => ∫ θ in c..e, u σ θ) (Icc 0 τ) := by
  let v : ℝ → ℝ → ℝ := fun σ θ => u (projIcc 0 τ hτ σ) θ
  have hπ : Continuous (fun z : ℝ × ℝ => ((projIcc 0 τ hτ z.1 : ℝ), z.2)) :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  have hv : Continuous (uncurry v) :=
    hu.comp_continuous hπ (fun z => ⟨(projIcc 0 τ hτ z.1).2, trivial⟩)
  have hc : Continuous (fun σ => ∫ θ in c..e, v σ θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hv c e
  refine hc.continuousOn.congr (fun σ hσ => ?_)
  simp [v, projIcc_of_mem hτ hσ]

/-! ### The divergence identity -/

section Divergence

variable (d : ℕ) (p a : ℝ)

/-- Radial flux `σ^{d+1} sin^d θ · ∂_σ Q^{-p/2}`. -/
noncomputable def fluxR (σ θ : ℝ) : ℝ :=
  -p * σ ^ (d + 1) * sin θ ^ d * (σ + a * cos θ) * qf a σ θ ^ (-p / 2 - 1)

/-- Angular flux `σ^d sin^{d+1} θ · (2a) · (Q^{-p/2})'`. -/
noncomputable def fluxA (σ θ : ℝ) : ℝ :=
  -p * a * σ ^ d * sin θ ^ (d + 1) * qf a σ θ ^ (-p / 2 - 1)

/-- `σ^{d+1} sin^d θ · Δ_{d+2}|x|^{-p}`, with `Δ_{d+2}|x|^{-p} = -p(d-p)|x|^{-p-2}`. -/
noncomputable def lapTerm (σ θ : ℝ) : ℝ :=
  -p * (d - p) * σ ^ (d + 1) * sin θ ^ d * qf a σ θ ^ (-p / 2 - 1)

/-- `∂_σ fluxR`. -/
noncomputable def dFluxR (σ θ : ℝ) : ℝ :=
  -p * σ ^ (d + 1) * sin θ ^ d * (σ + a * cos θ) *
      ((2 * σ + 2 * a * cos θ) * (-p / 2 - 1) * qf a σ θ ^ (-p / 2 - 1 - 1)) +
    (-p * ((d + 1 : ℝ) * σ ^ d) * sin θ ^ d * (σ + a * cos θ) + -p * σ ^ (d + 1) * sin θ ^ d) *
      qf a σ θ ^ (-p / 2 - 1)

/-- `∂_θ fluxA`. -/
noncomputable def dFluxA (σ θ : ℝ) : ℝ :=
  -p * a * σ ^ d * ((d + 1 : ℝ) * sin θ ^ d * cos θ) * qf a σ θ ^ (-p / 2 - 1) +
    -p * a * σ ^ d * sin θ ^ (d + 1) *
      (-(2 * a * σ * sin θ) * (-p / 2 - 1) * qf a σ θ ^ (-p / 2 - 1 - 1))

variable {d p a}

lemma hasDerivAt_fluxR {σ θ : ℝ} (hQ : 0 < qf a σ θ) :
    HasDerivAt (fun σ => fluxR d p a σ θ) (dFluxR d p a σ θ) σ := by
  have hA : HasDerivAt (fun x : ℝ => x ^ (d + 1)) ((d + 1 : ℝ) * σ ^ d) σ := by
    simpa using hasDerivAt_pow (d + 1) σ
  have hB : HasDerivAt (fun x : ℝ => x + a * cos θ) 1 σ := (hasDerivAt_id σ).add_const _
  have hC := (hasDerivAt_qf_fst a σ θ).rpow_const (p := -p / 2 - 1) (Or.inl hQ.ne')
  have h := (((hA.const_mul (-p)).mul_const (sin θ ^ d)).mul hB).mul hC
  unfold fluxR dFluxR
  exact h.congr_deriv (by simp only [Pi.mul_apply]; ring)

lemma hasDerivAt_fluxA {σ θ : ℝ} (hQ : 0 < qf a σ θ) :
    HasDerivAt (fun θ => fluxA d p a σ θ) (dFluxA d p a σ θ) θ := by
  have hA : HasDerivAt (fun x : ℝ => sin x ^ (d + 1)) ((d + 1 : ℝ) * sin θ ^ d * cos θ) θ := by
    have := (hasDerivAt_sin θ).pow (d + 1)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at this
    exact this
  have hC := (hasDerivAt_qf_snd a σ θ).rpow_const (p := -p / 2 - 1) (Or.inl hQ.ne')
  have h := (hA.const_mul (-p * a * σ ^ d)).mul hC
  unfold fluxA dFluxA
  exact h.congr_deriv (by ring)

/-- The pointwise divergence identity `∂_σ fluxR - ∂_θ fluxA = lapTerm`. -/
lemma dFluxR_sub_dFluxA {σ θ : ℝ} (hQ : 0 < qf a σ θ) :
    dFluxR d p a σ θ - dFluxA d p a σ θ = lapTerm d p a σ θ := by
  have hsc := sin_sq_add_cos_sq θ
  have hw : qf a σ θ ^ (-p / 2 - 1) = qf a σ θ ^ (-p / 2 - 1 - 1) * qf a σ θ := by
    rw [← Real.rpow_add_one hQ.ne']; ring_nf
  unfold dFluxR dFluxA lapTerm
  rw [hw]
  set Z := qf a σ θ ^ (-p / 2 - 1 - 1)
  have hQd : qf a σ θ = a ^ 2 + σ ^ 2 + 2 * a * σ * cos θ := rfl
  set Q := qf a σ θ
  linear_combination (-p * (p + 2) * sin θ ^ d * σ ^ (d + 1) * Z) * hQd +
    (p * (p + 2) * sin θ ^ d * σ ^ (d + 1) * Z * a ^ 2) * hsc

variable {τ : ℝ}

lemma contOn_dFluxR (ha : 0 < a) (hτ : τ < a) :
    ContinuousOn (uncurry (dFluxR d p a)) (Icc 0 τ ×ˢ univ) := by
  intro z hz
  have hQ : qf a z.1 z.2 ≠ 0 := (qf_pos z.2 ha hz.1.1 (lt_of_le_of_lt hz.1.2 hτ)).ne'
  apply ContinuousAt.continuousWithinAt
  simp only [uncurry_def, dFluxR]
  fun_prop (disch := exact Or.inl hQ)

lemma contOn_dFluxA (ha : 0 < a) (hτ : τ < a) :
    ContinuousOn (uncurry (dFluxA d p a)) (Icc 0 τ ×ˢ univ) := by
  intro z hz
  have hQ : qf a z.1 z.2 ≠ 0 := (qf_pos z.2 ha hz.1.1 (lt_of_le_of_lt hz.1.2 hτ)).ne'
  apply ContinuousAt.continuousWithinAt
  simp only [uncurry_def, dFluxA]
  fun_prop (disch := exact Or.inl hQ)

lemma contOn_lapTerm (ha : 0 < a) (hτ : τ < a) :
    ContinuousOn (uncurry (lapTerm d p a)) (Icc 0 τ ×ˢ univ) := by
  intro z hz
  have hQ : qf a z.1 z.2 ≠ 0 := (qf_pos z.2 ha hz.1.1 (lt_of_le_of_lt hz.1.2 hτ)).ne'
  apply ContinuousAt.continuousWithinAt
  simp only [uncurry_def, lapTerm]
  fun_prop (disch := exact Or.inl hQ)

lemma integral_fluxR_eq (ha : 0 < a) (hτ0 : 0 ≤ τ) (hτ : τ < a) :
    ∫ θ in (0)..π, fluxR d p a τ θ = ∫ σ in (0)..τ, ∫ θ in (0)..π, lapTerm d p a σ θ := by
  have hQ : ∀ σ ∈ Icc 0 τ, ∀ θ, 0 < qf a σ θ := fun σ hσ θ =>
    qf_pos θ ha hσ.1 (lt_of_le_of_lt hσ.2 hτ)
  have h1 : ∀ θ, fluxR d p a τ θ = ∫ σ in (0)..τ, dFluxR d p a σ θ := by
    intro θ
    rw [integral_eq_sub_of_hasDerivAt (f := fun σ => fluxR d p a σ θ)]
    · simp [fluxR]
    · intro σ hσ; rw [uIcc_of_le hτ0] at hσ; exact hasDerivAt_fluxR (hQ σ hσ θ)
    · exact (contOn_slice_fst (contOn_dFluxR ha hτ) θ).intervalIntegrable_of_Icc hτ0
  have hsw := intervalIntegral_swap (u := dFluxR d p a) hτ0 pi_pos.le
    ((contOn_dFluxR ha hτ).mono (prod_mono subset_rfl (subset_univ _)))
  calc ∫ θ in (0)..π, fluxR d p a τ θ
      = ∫ θ in (0)..π, ∫ σ in (0)..τ, dFluxR d p a σ θ := by simp_rw [← h1]
    _ = ∫ σ in (0)..τ, ∫ θ in (0)..π, dFluxR d p a σ θ := hsw.symm
    _ = ∫ σ in (0)..τ, ((∫ θ in (0)..π, lapTerm d p a σ θ) +
          ∫ θ in (0)..π, dFluxA d p a σ θ) := by
        apply integral_congr; intro σ hσ; rw [uIcc_of_le hτ0] at hσ
        simp only
        rw [← integral_add ((cont_slice_snd (contOn_lapTerm ha hτ) hσ).intervalIntegrable _ _)
          ((cont_slice_snd (contOn_dFluxA ha hτ) hσ).intervalIntegrable _ _)]
        apply integral_congr; intro θ _
        simp only
        linarith [dFluxR_sub_dFluxA (d := d) (p := p) (hQ σ hσ θ)]
    _ = ∫ σ in (0)..τ, ∫ θ in (0)..π, lapTerm d p a σ θ := by
        apply integral_congr; intro σ hσ; rw [uIcc_of_le hτ0] at hσ
        simp only
        rw [integral_eq_sub_of_hasDerivAt (f := fun θ => fluxA d p a σ θ)
          (fun θ _ => hasDerivAt_fluxA (hQ σ hσ θ))
          ((cont_slice_snd (contOn_dFluxA ha hτ) hσ).intervalIntegrable _ _)]
        simp [fluxA]

/-- `S_d = ∫₀^π sin^d θ dθ`. -/
noncomputable def sinInt (d : ℕ) : ℝ := ∫ θ in (0)..π, sin θ ^ d

lemma sinInt_pos (d : ℕ) : 0 < sinInt d := integral_sin_pow_pos d

/-- The lower bound constant `K = ((2a)²)^{-p/2-1}` for `Q^{-p/2-1}` when `σ ≤ a`. -/
lemma qf_rpow_ge {σ θ : ℝ} (hp : 0 < p) (ha : 0 < a) (hσ0 : 0 ≤ σ) (hσ : σ < a) :
    ((2 * a) ^ 2) ^ (-p / 2 - 1) ≤ qf a σ θ ^ (-p / 2 - 1) := by
  apply Real.rpow_le_rpow_of_nonpos (qf_pos θ ha hσ0 hσ)
  · calc qf a σ θ ≤ (a + σ) ^ 2 := qf_le θ ha.le hσ0
      _ ≤ (2 * a) ^ 2 := by nlinarith
  · linarith

lemma integral_fluxR_le (hp : 0 < p) (hpd : p < d) (ha : 0 < a) (hτ0 : 0 ≤ τ) (hτ : τ < a) :
    ∫ θ in (0)..π, fluxR d p a τ θ ≤
      -(p * (d - p) * ((2 * a) ^ 2) ^ (-p / 2 - 1) * sinInt d) * (τ ^ (d + 2) / (d + 2)) := by
  set K := ((2 * a) ^ 2) ^ (-p / 2 - 1)
  rw [integral_fluxR_eq ha hτ0 hτ]
  calc ∫ σ in (0)..τ, ∫ θ in (0)..π, lapTerm d p a σ θ
      ≤ ∫ σ in (0)..τ, -(p * (d - p) * K * sinInt d) * σ ^ (d + 1) := by
        apply integral_mono_on hτ0 ((contOn_param hτ0 (contOn_lapTerm ha hτ) _ _).intervalIntegrable_of_Icc hτ0)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
        intro σ hσ
        have hint : ∫ θ in (0)..π, -(p * (d - p) * K * σ ^ (d + 1)) * sin θ ^ d =
            -(p * (d - p) * K * sinInt d) * σ ^ (d + 1) := by
          rw [intervalIntegral.integral_const_mul, sinInt]; ring
        rw [← hint]
        apply integral_mono_on pi_pos.le ((cont_slice_snd (contOn_lapTerm ha hτ) hσ).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
        intro θ hθ
        have hs : 0 ≤ sin θ ^ d := pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) d
        have hc : 0 ≤ p * (d - p) * σ ^ (d + 1) * sin θ ^ d := by
          have : 0 ≤ (d : ℝ) - p := by linarith
          have := pow_nonneg hσ.1 (d + 1)
          positivity
        have hK := qf_rpow_ge (θ := θ) hp ha hσ.1 (lt_of_le_of_lt hσ.2 hτ)
        unfold lapTerm
        nlinarith [mul_le_mul_of_nonneg_left hK hc]
    _ = -(p * (d - p) * K * sinInt d) * (τ ^ (d + 2) / (d + 2)) := by
        rw [intervalIntegral.integral_const_mul, integral_pow]; push_cast; ring

variable (d p a) in
/-- The `σ`-derivative of `sin^d θ · Q^{-p/2}`. -/
noncomputable def gradTerm (σ θ : ℝ) : ℝ :=
  sin θ ^ d * ((2 * σ + 2 * a * cos θ) * (-p / 2) * qf a σ θ ^ (-p / 2 - 1))

lemma contOn_gradTerm (ha : 0 < a) (hτ : τ < a) :
    ContinuousOn (uncurry (gradTerm d p a)) (Icc 0 τ ×ˢ univ) := by
  intro z hz
  have hQ : qf a z.1 z.2 ≠ 0 := (qf_pos z.2 ha hz.1.1 (lt_of_le_of_lt hz.1.2 hτ)).ne'
  apply ContinuousAt.continuousWithinAt
  simp only [uncurry_def, gradTerm]
  fun_prop (disch := exact Or.inl hQ)

lemma integral_gradTerm_le (hp : 0 < p) (hpd : p < d) (ha : 0 < a) (hτ0 : 0 < τ) (hτ : τ < a) :
    ∫ θ in (0)..π, gradTerm d p a τ θ ≤
      -(p * (d - p) * ((2 * a) ^ 2) ^ (-p / 2 - 1) * sinInt d / (d + 2)) * τ := by
  have h := integral_fluxR_le hp hpd ha hτ0.le hτ
  have he : ∫ θ in (0)..π, fluxR d p a τ θ = τ ^ (d + 1) * ∫ θ in (0)..π, gradTerm d p a τ θ := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_congr; intro θ _
    simp only [fluxR, gradTerm]; ring
  rw [he] at h
  have hpos : 0 < τ ^ (d + 1) := pow_pos hτ0 _
  have h2 : τ ^ (d + 1) * ∫ θ in (0)..π, gradTerm d p a τ θ ≤
      τ ^ (d + 1) * (-(p * (d - p) * ((2 * a) ^ 2) ^ (-p / 2 - 1) * sinInt d / (d + 2)) * τ) := by
    refine h.trans (le_of_eq ?_)
    have : (d : ℝ) + 2 ≠ 0 := by positivity
    field_simp; ring
  exact le_of_mul_le_mul_left h2 hpos

/-- **Quantitative superharmonic mean-value bound** (zonal form, `0 < r < a`). -/
theorem zonal_mean_le (hp : 0 < p) (hpd : p < d) (ha : 0 < a) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < a) :
    ∫ θ in (0)..π, sin θ ^ d * qf a r θ ^ (-p / 2) ≤
      a ^ (-p) * sinInt d -
        p * (d - p) * ((2 * a) ^ 2) ^ (-p / 2 - 1) * sinInt d / (2 * (d + 2)) * r ^ 2 := by
  set C := p * (d - p) * ((2 * a) ^ 2) ^ (-p / 2 - 1) * sinInt d / (d + 2)
  have hQ : ∀ σ ∈ Icc 0 r, ∀ θ, 0 < qf a σ θ := fun σ hσ θ =>
    qf_pos θ ha hσ.1 (lt_of_le_of_lt hσ.2 hr)
  have ha2 : (a ^ 2) ^ (-p / 2) = a ^ (-p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; congr 1; push_cast; ring
  have hq0 : ∀ θ, qf a 0 θ = a ^ 2 := fun θ => by simp [qf]
  have hcont : ∀ σ, σ ∈ Icc 0 r → Continuous (fun θ => sin θ ^ d * qf a σ θ ^ (-p / 2)) := by
    intro σ hσ
    refine continuous_iff_continuousAt.2 (fun θ => ?_)
    have : qf a σ θ ≠ 0 := (hQ σ hσ θ).ne'
    fun_prop (disch := exact Or.inl this)
  have hdiff : (∫ θ in (0)..π, sin θ ^ d * qf a r θ ^ (-p / 2)) - a ^ (-p) * sinInt d =
      ∫ θ in (0)..π, ∫ σ in (0)..r, gradTerm d p a σ θ := by
    have h0 : a ^ (-p) * sinInt d = ∫ θ in (0)..π, sin θ ^ d * qf a 0 θ ^ (-p / 2) := by
      simp_rw [hq0, ha2, sinInt]; rw [← intervalIntegral.integral_const_mul]; simp_rw [mul_comm]
    have hsub := intervalIntegral.integral_sub (μ := volume) (a := 0) (b := π)
      ((hcont r ⟨hr0, le_rfl⟩).intervalIntegrable 0 π) ((hcont 0 ⟨le_rfl, hr0⟩).intervalIntegrable 0 π)
    rw [h0, ← hsub]
    apply integral_congr; intro θ _
    simp only
    rw [integral_eq_sub_of_hasDerivAt (f := fun σ => sin θ ^ d * qf a σ θ ^ (-p / 2))]
    · intro σ hσ; rw [uIcc_of_le hr0] at hσ
      exact ((hasDerivAt_qf_fst a σ θ).rpow_const (p := -p / 2) (Or.inl (hQ σ hσ θ).ne')).const_mul _
    · exact (contOn_slice_fst (contOn_gradTerm ha hr) θ).intervalIntegrable_of_Icc hr0
  have hsw := intervalIntegral_swap (u := gradTerm d p a) hr0 pi_pos.le
    ((contOn_gradTerm ha hr).mono (prod_mono subset_rfl (subset_univ _)))
  have hbound : ∫ σ in (0)..r, ∫ θ in (0)..π, gradTerm d p a σ θ ≤ ∫ σ in (0)..r, -C * σ := by
    apply integral_mono_on_of_le_Ioo hr0
      ((contOn_param hr0 (contOn_gradTerm ha hr) _ _).intervalIntegrable_of_Icc hr0)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
    intro σ hσ
    exact integral_gradTerm_le hp hpd ha hσ.1 (hσ.2.trans hr)
  have hval : ∫ σ in (0)..r, -C * σ = -(C / 2) * r ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have : (∫ θ in (0)..π, sin θ ^ d * qf a r θ ^ (-p / 2)) - a ^ (-p) * sinInt d ≤
      -(C / 2) * r ^ 2 := by
    rw [hdiff]
    calc _ = ∫ σ in (0)..r, ∫ θ in (0)..π, gradTerm d p a σ θ := hsw.symm
      _ ≤ _ := hbound
      _ = _ := hval
  have hC : C / 2 = p * (d - p) * ((2 * a) ^ 2) ^ (-p / 2 - 1) * sinInt d / (2 * (d + 2)) := by
    simp only [C]; rw [div_div]; congr 1; ring
  rw [← hC]; linarith

end Divergence

end RieszPoincare.EuclidLimReg
