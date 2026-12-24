module

public import RieszPoincare.Providers.SmoothCase.MacroBnd.Interfaces

@[expose] public section

set_option autoImplicit false

/-!
# `eq:regularity-moment#u-moment` for the smooth reference class; `eq:weak#small-beta-singular`

* `uMoment_smoothRef` — the audited `TorusPair.regularity_u_moment` restated for references in
  `SmoothRef` (`b = b₁ + b₂ + b₃ + c₀`) and the law `smoothLaw` (one constant for the class:
  the `b₃ = 0` alternative is covered by the exponent `α' = 1`).
* `smallBetaSingular : SmallBetaSingularStmt` — PROVED (L759–L767).  Proof-route deviation:
  instead of Hölder, the pointwise absorption `ρ^{-s} ≤ ε ρ^{-u} + C_ε` (`s < u`) with the
  `β`-weighted `u`-moment; the conclusion is the same.
-/

open MeasureTheory Filter Topology Set Finset
open scoped ENNReal NNReal ContDiff

namespace RieszPoincare.Providers.SmoothCase.MacroBnd

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Macro
open RieszPoincare.Providers.TorusPair

variable {d : ℕ}

/-- The smooth law in the `c + b₁ + b₂ + b₃` form of the regularity moment. -/
lemma smoothRef_exp_eq {s L κ α : ℝ} {b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ} {c₀ : ℝ}
    (h : SmoothRef d s L κ α b b₁ b₂ b₃ c₀) :
    (fun x => Real.exp (c₀ + b₁ x + b₂ x + b₃ x)) = fun x => Real.exp (b x) :=
  funext fun x => by rw [h.2.1 x]; congr 1; ring

lemma smoothRef_contDiff {s L κ α : ℝ} {b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ} {c₀ : ℝ}
    (h : SmoothRef d s L κ α b b₁ b₂ b₃ c₀) :
    ContDiff ℝ ∞ (fun z => b (torusProj d z)) := by
  have e : (fun z => b (torusProj d z)) =
      fun z => b₁ (torusProj d z) + b₂ (torusProj d z) + b₃ (torusProj d z) + c₀ :=
    funext fun z => h.2.1 _
  rw [e]
  exact ((h.2.2.1.add h.2.2.2.1).add h.2.2.2.2.1).add contDiff_const

/-- **`eq:regularity-moment#u-moment` for `SmoothRef`.** -/
theorem uMoment_smoothRef (hd : 2 ≤ d) {s a B L κ α : ℝ} (hs : (d : ℝ) - 2 < s)
    (hsd : s < (d : ℝ)) (ha : 0 < a) (hL : 0 ≤ L) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ (b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (c₀ : ℝ), SmoothRef d s L κ α b b₁ b₂ b₃ c₀ →
      ∀ f ∈ SmoothCore d N, ∫ X, f X ^ 2 ∂(smoothLaw d s a N β b) = 1 →
        β / (N : ℝ) ^ 2 * ∫ X, f X ^ 2 *
            ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-(((d : ℝ) + s) / 2)) else 0)
            ∂(smoothLaw d s a N β b) ≤
          C * (1 + energy f (smoothLaw d s a N β b)) := by
  set α' : ℝ := if 0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < d then α else 1 with hα'
  have hα'v : 0 ≤ α' ∧ α' ≤ 1 ∧ s + 1 - α' < d := by
    by_cases h : 0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < d
    · rw [hα', if_pos h]; exact h
    · rw [hα', if_neg h]; exact ⟨zero_le_one, le_rfl, by linarith⟩
  obtain ⟨C, hC⟩ := regularity_u_moment hd L.toNNReal hs hsd ha hα'v.1 hα'v.2.1 hα'v.2.2
    (B := B) (κ := κ)
  refine ⟨C, fun N hN β hβ hβB b b₁ b₂ b₃ c₀ href f hf hm => ?_⟩
  obtain ⟨hi0, hbs, h1, h2, h3, hL1, hL2, hL3, hΔ, hD2, h3alt⟩ := href
  have hLc : ((L.toNNReal : ℝ≥0) : ℝ) = L := Real.coe_toNNReal L hL
  have hH : 0 < α' → ∀ z z', ‖fderiv ℝ (fun z => b₃ (torusProj d z)) z -
      fderiv ℝ (fun z => b₃ (torusProj d z)) z'‖ ≤ (L.toNNReal : ℝ) * ‖z - z'‖ ^ α' := by
    intro hα0 z z'
    rcases h3alt with h0 | ⟨ha0, ha1, had, hHo⟩
    · subst h0
      have e0 : (fun z => (0 : UnitAddTorus (Fin d) → ℝ) (torusProj d z)) = fun _ => (0 : ℝ) :=
        rfl
      rw [e0]
      simpa using (by positivity : (0 : ℝ) ≤ (L.toNNReal : ℝ) * ‖z - z'‖ ^ α')
    · have he : α' = α := by rw [hα', if_pos ⟨ha0, ha1, had⟩]
      rw [he] at hα0 ⊢
      rw [hLc]
      exact (hHo hα0).2 z z'
  have hq := smoothRef_exp_eq ⟨hi0, hbs, h1, h2, h3, hL1, hL2, hL3, hΔ, hD2, h3alt⟩
  have key := hC N hN β hβ hβB c₀ b₁ b₂ b₃ h1 h2 h3 hL1 hL2 hL3 hΔ hD2 hH f hf
  simp only [hq] at key
  exact key hm

/-- Off-diagonal power sums against `f²` are integrable for `p < d`. -/
lemma integrable_sq_offDiag (hd : 2 ≤ d) {s a L κ α : ℝ} (hs : (d : ℝ) - 2 < s)
    (hsd : s < (d : ℝ)) (ha : 0 < a) {N : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ} {c₀ : ℝ} (href : SmoothRef d s L κ α b b₁ b₂ b₃ c₀)
    {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N) {p : ℝ} (hp : p < d) :
    Integrable (fun X : Configuration d N => f X ^ 2 *
      ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-p) else 0)) (smoothLaw d s a N β b) := by
  obtain ⟨-, hq0, -, hqm, Q, hqQ⟩ := expRef_facts (smoothRef_contDiff href)
  have hfS' : ContDiff ℝ ∞ (fun y => f (ConfigurationLift d N y)) := hf
  have hfc : Continuous (fun y => f (ConfigurationLift d N y)) := hfS'.continuous
  have hfm : Measurable f := measurable_of_lift hfc
  obtain ⟨Cf, hCf⟩ := exists_abs_le_of_lift hfc
  refine integrable_sq_mul hfm hCf (integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun k _ => ?_)
  by_cases h : i ≠ k
  · simp only [if_pos h]
    exact integrable_torusDist_rpow hd hs hsd ha hβ hqm (fun x => (hq0 x).le) hqQ hp h
  · simp only [if_neg h]; exact integrable_zero _ _ _

lemma integrable_sq_smoothCore (hd : 2 ≤ d) {s a L κ α : ℝ} (hs : (d : ℝ) - 2 < s)
    (hsd : s < (d : ℝ)) (ha : 0 < a) {N : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ} {c₀ : ℝ} (href : SmoothRef d s L κ α b b₁ b₂ b₃ c₀)
    {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N) :
    Integrable (fun X : Configuration d N => f X ^ 2) (smoothLaw d s a N β b) := by
  obtain ⟨-, hq0, -, -, Q, hqQ⟩ := expRef_facts (smoothRef_contDiff href)
  have : IsFiniteMeasure (smoothLaw d s a N β b) :=
    isFiniteMeasure_canonicalLaw hd hs hsd ha hβ (fun x => (hq0 x).le) hqQ
  have hfS' : ContDiff ℝ ∞ (fun y => f (ConfigurationLift d N y)) := hf
  have hfc : Continuous (fun y => f (ConfigurationLift d N y)) := hfS'.continuous
  have hfm : Measurable f := measurable_of_lift hfc
  obtain ⟨Cf, hCf⟩ := exists_abs_le_of_lift hfc
  exact integrable_of_abs_le (hfm.pow_const 2) (C := Cf ^ 2) fun X => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hCf X) 2

/-- The absorbed one-step bound: `β N^{-2} E[f² ∑ ρ^{-s}] ≤ ε β N^{-2} E[f² ∑ ρ^{-u}] + β C_ε`. -/
lemma singular_absorb (hd : 2 ≤ d) {s a L κ α : ℝ} (hs : (d : ℝ) - 2 < s)
    (hsd : s < (d : ℝ)) (ha : 0 < a) {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    {b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ} {c₀ : ℝ} (href : SmoothRef d s L κ α b b₁ b₂ b₃ c₀)
    {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N)
    (hm : ∫ X, f X ^ 2 ∂(smoothLaw d s a N β b) = 1) {ε Cε : ℝ} (hCε : 0 ≤ Cε)
    (habs : ∀ r : ℝ, 0 ≤ r → r ^ (-s) ≤ ε * r ^ (-(((d : ℝ) + s) / 2)) + Cε) :
    β / (N : ℝ) ^ 2 * ∫ X, f X ^ 2 *
        ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-s) else 0) ∂(smoothLaw d s a N β b) ≤
      ε * (β / (N : ℝ) ^ 2 * ∫ X, f X ^ 2 *
        ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-(((d : ℝ) + s) / 2)) else 0)
          ∂(smoothLaw d s a N β b)) + β * Cε := by
  set P := smoothLaw d s a N β b
  set u : ℝ := ((d : ℝ) + s) / 2
  have hud : u < d := by simp only [u]; linarith
  have hIs := integrable_sq_offDiag (p := s) hd hs hsd ha hβ href hf hsd
  have hIu := integrable_sq_offDiag (p := u) hd hs hsd ha hβ href hf hud
  have hI2 := integrable_sq_smoothCore hd hs hsd ha hβ href hf
  have hNR : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    positivity
  have hpt : ∀ X : Configuration d N, f X ^ 2 *
      ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-s) else 0) ≤
      ε * (f X ^ 2 * ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-u) else 0)) +
        Cε * (N : ℝ) ^ 2 * f X ^ 2 := fun X => by
    have hsum : ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-s) else 0) ≤
        ε * ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-u) else 0) +
          Cε * (N : ℝ) ^ 2 := by
      have h1 : ∀ i k : Fin N, (if i ≠ k then torusDist (X i) (X k) ^ (-s) else 0) ≤
          ε * (if i ≠ k then torusDist (X i) (X k) ^ (-u) else 0) + Cε := fun i k => by
        split_ifs
        · exact habs _ (torusDist_nonneg _ _)
        · simpa using hCε
      calc ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-s) else 0)
          ≤ ∑ i : Fin N, ∑ k : Fin N,
              (ε * (if i ≠ k then torusDist (X i) (X k) ^ (-u) else 0) + Cε) :=
            sum_le_sum fun i _ => sum_le_sum fun k _ => h1 i k
        _ = ε * ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-u) else 0) +
              Cε * (N : ℝ) ^ 2 := by
            simp only [sum_add_distrib, mul_sum, sum_const, card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            ring
    calc f X ^ 2 * ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-s) else 0)
        ≤ f X ^ 2 * (ε * ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-u) else 0) +
          Cε * (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = _ := by ring
  have hint : ∫ X, f X ^ 2 *
        ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-s) else 0) ∂P ≤
      ∫ X, (ε * (f X ^ 2 * ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-u) else 0)) +
        Cε * (N : ℝ) ^ 2 * f X ^ 2) ∂P :=
    integral_mono hIs ((hIu.const_mul ε).add (hI2.const_mul (Cε * (N : ℝ) ^ 2))) hpt
  rw [integral_add (hIu.const_mul ε) (hI2.const_mul _), integral_const_mul, integral_const_mul,
    hm] at hint
  have hk : 0 ≤ β / (N : ℝ) ^ 2 := by positivity
  calc β / (N : ℝ) ^ 2 * ∫ X, f X ^ 2 *
        ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-s) else 0) ∂P
      ≤ β / (N : ℝ) ^ 2 * (ε * ∫ X, f X ^ 2 *
          ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-u) else 0) ∂P +
          Cε * (N : ℝ) ^ 2 * 1) := mul_le_mul_of_nonneg_left hint hk
    _ = _ := by field_simp

/-- **`eq:weak#small-beta-singular`** (L759–L767). -/
theorem smallBetaSingular : SmallBetaSingularStmt := by
  intro d hd s a B L κ α hs hsd ha hL N β b b₁ b₂ b₃ c₀ f hbad φ hφ hβ0
  obtain ⟨C, hC⟩ := uMoment_smoothRef hd hs hsd ha hL (B := B) (κ := κ) (α := α)
  obtain ⟨-, hN2, hβ, href, hcore, -, -, hnorm, hE⟩ := hbad
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 ≤ s := by linarith
  have hsu : s < ((d : ℝ) + s) / 2 := by linarith
  have hEφ := hE.comp hφ.tendsto_atTop
  -- nonnegativity
  have hT0 : ∀ k, 0 ≤ β (φ k) / (N (φ k) : ℝ) ^ 2 * ∫ X, f (φ k) X ^ 2 *
      ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-s) else 0)
      ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))) := fun k => by
    refine mul_nonneg (div_nonneg (hβ _).1 (by positivity)) (integral_nonneg fun X => ?_)
    refine mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => sum_nonneg fun j _ => ?_)
    split_ifs
    · exact Real.rpow_nonneg (torusDist_nonneg _ _) _
    · exact le_rfl
  refine tendsto_order.2 ⟨fun c hc => Eventually.of_forall fun k => hc.trans_le (hT0 k),
    fun δ hδ => ?_⟩
  set M : ℝ := |C| * 2 + 1 with hM
  have hM0 : 0 < M := by positivity
  set ε : ℝ := δ / (2 * M) with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨Cε, hCε, habs⟩ := rpow_absorb hs0 hsu hε
  have hβC : Tendsto (fun k => β (φ k) * Cε) atTop (𝓝 0) := by
    simpa using hβ0.mul_const Cε
  filter_upwards [hβC.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 2)),
    hEφ.eventually (ge_mem_nhds zero_lt_one)] with k hk1 hk2
  have hNk : 1 ≤ N (φ k) := by have := hN2 (φ k); omega
  have h1 := singular_absorb hd hs hsd ha hNk (hβ (φ k)).1 (href (φ k)) (hcore (φ k))
    (hnorm (φ k)) hCε habs
  have h2 := hC (N (φ k)) (hN2 (φ k)) (β (φ k)) (hβ (φ k)).1 (hβ (φ k)).2 _ _ _ _ _
    (href (φ k)) (f (φ k)) (hcore (φ k)) (hnorm (φ k))
  have hE0 : 0 ≤ energy (f (φ k)) (smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))) :=
    integral_nonneg fun X => sq_nonneg _
  simp only [Function.comp] at hk2
  have h3 : C * (1 + energy (f (φ k)) (smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k)))) ≤
      |C| * 2 := by
    calc C * (1 + energy (f (φ k)) (smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))))
        ≤ |C| * (1 + energy (f (φ k)) (smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k)))) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
      _ ≤ |C| * 2 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
  have h4 : ε * (|C| * 2) < δ / 2 := by
    rw [hε_def]
    have : δ / (2 * M) * (|C| * 2) = δ / 2 * ((|C| * 2) / M) := by field_simp
    rw [this]
    refine mul_lt_of_lt_one_right (by positivity) ((div_lt_one hM0).2 (by rw [hM]; linarith))
  calc _ ≤ _ := h1
    _ ≤ ε * (|C| * 2) + β (φ k) * Cε :=
        by linarith [mul_le_mul_of_nonneg_left (h2.trans h3) hε.le]
    _ < δ / 2 + δ / 2 := add_lt_add h4 hk1
    _ = δ := by ring

end RieszPoincare.Providers.SmoothCase.MacroBnd
