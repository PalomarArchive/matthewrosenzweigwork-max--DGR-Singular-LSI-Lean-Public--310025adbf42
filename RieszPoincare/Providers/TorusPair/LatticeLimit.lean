module

public import RieszPoincare.Providers.TorusPair.LatticeLimitPrep

@[expose] public section

/-!
# Lattice-to-continuum limit (`lem:pair#lattice-limit`, manuscript L448–L456)

`r^{-ξ} S_w(r e₀) → Q(e₀)` uniformly in unit `e₀` as `r → 0` (as bilinear forms on the unit
ball, i.e. in operator norm), with `w_k = |k|^{-d-ξ}` and `Q` the continuum covariance
`contQform`.  Proof: annular cutoff; the tails `|rk| < a`, `|rk| > A` are `O((a+r)^{2-ξ})`,
`O(A^{-ξ})` (`lattice_tail_bound`); the continuum tails vanish by dominated convergence; on the
annulus the jointly continuous integrand is uniformly continuous, and Riemann sums converge
(`riemann_error`).
-/

open MeasureTheory Real Finset Filter Topology
open scoped RealInnerProductSpace

namespace RieszPoincare.Providers.TorusPair

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- The continuum tail integral of the majorant. -/
noncomputable def tailInt (d : ℕ) (ξ a A : ℝ) : ℝ :=
  ∫ p : E d, majorant d ξ p * (if ‖p‖ < a ∨ A < ‖p‖ then 1 else 0)

lemma measurable_majorant (ξ : ℝ) : Measurable (majorant d ξ) := by
  unfold majorant
  exact (measurable_norm.pow_const _).mul (measurable_const.min (measurable_norm.pow_const 2))

lemma measurable_badInd (a A : ℝ) :
    Measurable (fun p : E d => if ‖p‖ < a ∨ A < ‖p‖ then (1 : ℝ) else 0) :=
  Measurable.ite ((measurableSet_lt measurable_norm measurable_const).union
    (measurableSet_lt measurable_const measurable_norm)) measurable_const measurable_const

lemma majorant_zero (ξ : ℝ) : majorant d ξ 0 = 0 := by simp [majorant]

theorem tendsto_tailInt (hd : 1 ≤ d) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) :
    Tendsto (fun n : ℕ => tailInt d ξ (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have hm := integrable_majorant (d := d) hd hξ0 hξ2
  have := tendsto_integral_of_dominated_convergence (μ := (volume : Measure (E d)))
    (F := fun n : ℕ => fun p : E d => majorant d ξ p *
      (if ‖p‖ < 1 / ((n : ℝ) + 1) ∨ (n : ℝ) + 1 < ‖p‖ then 1 else 0))
    (f := fun _ => 0) (majorant d ξ)
    (fun n => ((measurable_majorant ξ).mul (measurable_badInd _ _)).aestronglyMeasurable) hm
    (fun n => Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (majorant_nonneg _ _)
        (by split_ifs <;> norm_num))]
      exact mul_le_of_le_one_right (majorant_nonneg _ _) (by split_ifs <;> norm_num))
    (Eventually.of_forall fun p => by
      rcases eq_or_ne p 0 with rfl | hp
      · simp [majorant_zero]
      have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hp
      refine tendsto_const_nhds.congr' ?_
      have h1 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ ‖p‖ := by
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ‖p‖)
        filter_upwards [eventually_ge_atTop N] with n hn
        rw [div_le_iff₀ (by positivity)]
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        rw [div_lt_iff₀ hpn] at hN
        nlinarith
      have h2 : ∀ᶠ n : ℕ in atTop, ‖p‖ ≤ (n : ℝ) + 1 := by
        obtain ⟨N, hN⟩ := exists_nat_gt ‖p‖
        filter_upwards [eventually_ge_atTop N] with n hn
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      filter_upwards [h1, h2] with n hn1 hn2
      rw [if_neg (by push_neg; exact ⟨hn1, hn2⟩), mul_zero])
  simpa [tailInt] using this

/-- **lem:pair#lattice-limit.**  For `d ≥ 2`, `0 < ξ < 2`, `w_k = |k|^{-d-ξ}`:
`r^{-ξ} S_w(r e₀) → Q(e₀)` uniformly in unit `e₀` as `r → 0`, in the form: for every `ε > 0`
there is `r₀ > 0` such that for `0 < r < r₀`, every unit `e₀` and all `‖u‖, ‖v‖ ≤ 1`,
`|r^{-ξ} ⟨u, S_w(r e₀) v⟩ - ⟨u, Q(e₀) v⟩| ≤ ε`. -/
theorem lattice_limit (hd : 2 ≤ d) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) :
    ∀ ε > 0, ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r < r₀ → ∀ e u v : E d, ‖e‖ = 1 → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      |r ^ (-ξ) * ⟪u, covS (rieszWeight d ξ) (r • e) v⟫ - contQform d ξ e u v| ≤ ε := by
  intro ε hε
  have hd1 : 1 ≤ d := by omega
  set Bm : ℝ := 8 * (1 + π ^ 2) with hBm
  have hBm0 : 0 < Bm := by positivity
  obtain ⟨K, hK0, hK⟩ := lattice_tail_bound (d := d) hd1 hξ0 hξ2
  -- choose the annulus
  have hT1 : Tendsto (fun n : ℕ => (2 / ((n : ℝ) + 1)) ^ (2 - ξ)) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / 2) atTop atTop :=
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_div_const two_pos
    have := (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 2 - ξ)).comp h
    refine this.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  have hT2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-ξ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hξ0).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hT : Tendsto (fun n : ℕ => Bm * K * ((2 / ((n : ℝ) + 1)) ^ (2 - ξ) +
      ((n : ℝ) + 1) ^ (-ξ))) atTop (𝓝 0) := by
    simpa using (hT1.add hT2).const_mul (Bm * K)
  have hJ : Tendsto (fun n : ℕ => Bm * tailInt d ξ (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) atTop
      (𝓝 0) := by simpa using (tendsto_tailInt hd1 hξ0 hξ2).const_mul Bm
  obtain ⟨n, hn1, hn2⟩ := ((tendsto_order.1 hT).2 (ε / 4) (by positivity)).and
    ((tendsto_order.1 hJ).2 (ε / 4) (by positivity)) |>.exists
  set a : ℝ := 1 / ((n : ℝ) + 1) with ha_def
  set A : ℝ := (n : ℝ) + 1 with hA_def
  have ha : 0 < a := by positivity
  have hA : 0 < A := by positivity
  -- uniform continuity on the compact parameter/annulus set
  set Θ : Set ((E d) × (E d) × (E d)) :=
    Metric.sphere 0 1 ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)
  have hΘ : IsCompact Θ := (isCompact_sphere 0 1).prod
    ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1))
  set KK := Θ ×ˢ Metric.closedBall (0 : E d) (2 * A + 1)
  have hKK : IsCompact KK := hΘ.prod (isCompact_closedBall _ _)
  set H : ((E d) × (E d) × (E d)) × (E d) → ℝ :=
    fun x => contIntegrand d ξ x.1.1 x.1.2.1 x.1.2.2 x.2 * annCut a A x.2
  have hH : Continuous H := continuous_cutIntegrand ξ ha
  set V : ℝ := (volume : Measure (E d)).real (Metric.closedBall 0 (2 * A + √d))
  have hV : 0 ≤ V := measureReal_nonneg
  set η : ℝ := ε / (8 * (V + 1))
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuousOn_iff.1
    (hKK.uniformContinuousOn_of_continuous hH.continuousOn) η hη
  set δ' := min (δ / 2) 1
  have hδ' : 0 < δ' := by positivity
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  refine ⟨min (min a 1) (min (δ' / (√d + 1)) (A / (2 * √d + 1))), by positivity, ?_⟩
  intro r hr hr0 e u v he hu hv
  have hra : r ≤ a := (lt_of_lt_of_le hr0 ((min_le_left _ _).trans (min_le_left _ _))).le
  have hr1 : r ≤ 1 := (lt_of_lt_of_le hr0 ((min_le_left _ _).trans (min_le_right _ _))).le
  have hrδ : √d * r ≤ δ' := by
    have h := lt_of_lt_of_le hr0 ((min_le_right _ _).trans (min_le_left _ _))
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith
  have hrA : 2 * √d * r ≤ A := by
    have h := lt_of_lt_of_le hr0 ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith
  have he1 : ‖e‖ ≤ 1 := he.le
  have hθ : ((e, u, v) : (E d) × (E d) × (E d)) ∈ Θ := by
    refine ⟨?_, ?_, ?_⟩ <;> simpa
  -- the integrand pieces
  set f : (E d) → ℝ := fun p => 2 * contIntegrand d ξ e u v p
  set G : (E d) → ℝ := fun p => f p * annCut a A p
  have hfb : ∀ p, |f p| ≤ Bm * majorant d ξ p := fun p => by
    simp only [f, abs_mul, abs_two, hBm]
    have := abs_contIntegrand_le ξ he1 hu hv p
    nlinarith
  have hfi : Integrable f :=
    ((Q_integral_formula hd hξ0 hξ2).1 e u v).const_mul 2
  have hGi : Integrable G := hfi.mono
    (hfi.aestronglyMeasurable.mul (continuous_annCut a A).aestronglyMeasurable)
    (Eventually.of_forall fun p => by
      simp only [G, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by
        rw [Real.norm_eq_abs, abs_of_nonneg (annCut_nonneg a A p)]; exact annCut_le_one a A p))
  have hGc : Continuous G := by
    have : G = fun p => 2 * H ((e, u, v), p) := funext fun p => by simp [G, f, H]; ring
    rw [this]; exact continuous_const.mul (hH.comp (Continuous.prodMk_right _))
  have hGsupp : ∀ p, 2 * A < ‖p‖ → G p = 0 := fun p hp => by
    simp only [G]; rw [annCut_large hA hp.le, mul_zero]
  -- oscillation of G
  have hosc : ∀ p q : E d, ‖p - q‖ ≤ δ' → |G p - G q| ≤ 2 * η := by
    intro p q hpq
    have hpq1 : ‖p - q‖ ≤ 1 := hpq.trans (min_le_right _ _)
    by_cases hp : ‖p‖ ≤ 2 * A + 1
    · by_cases hq : ‖q‖ ≤ 2 * A + 1
      · have hx : (((e, u, v), p) : ((E d) × (E d) × (E d)) × (E d)) ∈ KK :=
          ⟨hθ, by simpa using hp⟩
        have hy : (((e, u, v), q) : ((E d) × (E d) × (E d)) × (E d)) ∈ KK :=
          ⟨hθ, by simpa using hq⟩
        have hdist : dist (((e, u, v), p) : ((E d) × (E d) × (E d)) × (E d)) ((e, u, v), q) < δ := by
          rw [Prod.dist_eq, dist_self, dist_eq_norm]
          simp only [zero_le, max_eq_right (norm_nonneg _)]
          exact lt_of_le_of_lt (hpq.trans (min_le_left _ _)) (by linarith)
        have := hUC _ hx _ hy hdist
        rw [Real.dist_eq] at this
        simp only [G, f, H] at this ⊢
        rw [show 2 * contIntegrand d ξ e u v p * annCut a A p -
            2 * contIntegrand d ξ e u v q * annCut a A q =
            2 * (contIntegrand d ξ e u v p * annCut a A p -
              contIntegrand d ξ e u v q * annCut a A q) by ring, abs_mul, abs_two]
        linarith
      · push_neg at hq
        have h1 : G q = 0 := hGsupp q (by linarith)
        have h2 : G p = 0 := hGsupp p (by
          have := norm_sub_norm_le q p
          rw [norm_sub_rev] at hpq1
          linarith)
        rw [h1, h2]; simp; positivity
    · push_neg at hp
      have h1 : G p = 0 := hGsupp p (by linarith)
      have h2 : G q = 0 := hGsupp q (by
        have := norm_sub_norm_le p q
        linarith)
      rw [h1, h2]; simp; positivity
  -- the finite-sum estimate
  set M : ℕ := ⌈2 * A / r⌉₊
  have hM : 2 * A < r * (M + 1) := by
    have h := Nat.le_ceil (2 * A / r)
    rw [div_le_iff₀ hr] at h
    nlinarith
  have hRiem := riemann_error hr hr1 (by positivity : (0 : ℝ) ≤ 2 * η) G hGc hGsupp hosc hrδ hM
  have hRiem' : |r ^ d * ∑ k ∈ intBox d M, G (r • freqVec k) - ∫ p, G p| ≤ ε / 4 := by
    refine hRiem.trans ?_
    have : 2 * η * V ≤ ε / 4 := by
      simp only [η]
      rw [show 2 * (ε / (8 * (V + 1))) * V = ε / 4 * (V / (V + 1)) by field_simp; ring]
      exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by positivity)]; linarith)
    simpa [V] using this
  -- integral tail
  have hInt : |(∫ p, f p) - ∫ p, G p| ≤ ε / 4 := by
    rw [← integral_sub hfi hGi]
    have hb : Integrable (fun p => Bm * (majorant d ξ p *
        (if ‖p‖ < a ∨ A < ‖p‖ then 1 else 0))) :=
      ((integrable_majorant hd1 hξ0 hξ2).mono'
        ((measurable_majorant ξ).mul (measurable_badInd a A)).aestronglyMeasurable
        (Eventually.of_forall fun p => by
          simp only [Pi.mul_apply]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (majorant_nonneg _ _)
            (by split_ifs <;> norm_num))]
          exact mul_le_of_le_one_right (majorant_nonneg _ _) (by split_ifs <;> norm_num))).const_mul Bm
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hb (Eventually.of_forall fun p => ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      simp only [G]
      rw [show f p - f p * annCut a A p = f p * (1 - annCut a A p) by ring, abs_mul,
        abs_of_nonneg (by linarith [annCut_le_one a A p] : (0 : ℝ) ≤ 1 - annCut a A p)]
      calc |f p| * (1 - annCut a A p) ≤ (Bm * majorant d ξ p) *
            (if ‖p‖ < a ∨ A < ‖p‖ then 1 else 0) :=
            mul_le_mul (hfb p) (one_sub_annCut_le ha hA p)
              (by linarith [annCut_le_one a A p]) (mul_nonneg hBm0.le (majorant_nonneg _ _))
        _ = _ := by ring
    · rw [integral_const_mul]
      exact hn2.le
  -- lattice tail
  have hTail : ∀ F : Finset (Fin d → ℤ),
      |∑ k ∈ F, r ^ d * (f (r • freqVec k) * (1 - annCut a A (r • freqVec k)))| ≤ ε / 4 := by
    intro F
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ F, |r ^ d * (f (r • freqVec k) * (1 - annCut a A (r • freqVec k)))|
        ≤ ∑ k ∈ F, Bm * (r ^ d * majorant d ξ (r • freqVec k) *
          (if ‖r • freqVec k‖ < a ∨ A < ‖r • freqVec k‖ then 1 else 0)) := by
          refine sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < r ^ d),
            abs_of_nonneg (by linarith [annCut_le_one a A (r • freqVec k)] :
              (0 : ℝ) ≤ 1 - annCut a A (r • freqVec k))]
          have h1 := hfb (r • freqVec k)
          have h2 := one_sub_annCut_le ha hA (r • freqVec k)
          have h3 : 0 ≤ 1 - annCut a A (r • freqVec k) := by
            linarith [annCut_le_one a A (r • freqVec k)]
          have h4 := majorant_nonneg ξ (r • freqVec k)
          have h5 : (0 : ℝ) ≤ r ^ d := by positivity
          calc r ^ d * (|f (r • freqVec k)| * (1 - annCut a A (r • freqVec k)))
              ≤ r ^ d * ((Bm * majorant d ξ (r • freqVec k)) *
                (if ‖r • freqVec k‖ < a ∨ A < ‖r • freqVec k‖ then 1 else 0)) := by
                gcongr
              _ = _ := by ring
      _ = Bm * ∑ k ∈ F, r ^ d * majorant d ξ (r • freqVec k) *
          (if ‖r • freqVec k‖ < a ∨ A < ‖r • freqVec k‖ then 1 else 0) := by rw [mul_sum]
      _ ≤ Bm * (K * ((a + r) ^ (2 - ξ) + A ^ (-ξ))) := by
          gcongr; exact hK a A r ha hr hrA F
      _ ≤ Bm * (K * ((2 / ((n : ℝ) + 1)) ^ (2 - ξ) + ((n : ℝ) + 1) ^ (-ξ))) := by
          have hle : a + r ≤ 2 / ((n : ℝ) + 1) := by
            have : 2 / ((n : ℝ) + 1) = a + a := by simp only [a]; ring
            linarith
          have hpow : (a + r) ^ (2 - ξ) ≤ (2 / ((n : ℝ) + 1)) ^ (2 - ξ) :=
            Real.rpow_le_rpow (by positivity) hle (by linarith)
          gcongr
      _ ≤ ε / 4 := by rw [← mul_assoc]; exact hn1.le
  -- assemble: finite sums
  have hfin : ∀ F : Finset (Fin d → ℤ), intBox d M ⊆ F →
      |∑ k ∈ F, r ^ d * f (r • freqVec k) - contQform d ξ e u v| ≤ ε := by
    intro F hF
    have hsplit : ∑ k ∈ F, r ^ d * f (r • freqVec k) =
        r ^ d * ∑ k ∈ intBox d M, G (r • freqVec k) +
        ∑ k ∈ F, r ^ d * (f (r • freqVec k) * (1 - annCut a A (r • freqVec k))) := by
      have h1 : ∑ k ∈ F, r ^ d * G (r • freqVec k) = ∑ k ∈ intBox d M, r ^ d * G (r • freqVec k) := by
        symm
        refine sum_subset hF fun k _ hk => ?_
        rw [hGsupp _ (by
          have := le_norm_freqVec_of_not_mem hk
          rw [norm_smul_freqVec hr]
          nlinarith), mul_zero]
      rw [mul_sum, ← h1, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      simp only [G]; ring
    have hQ : contQform d ξ e u v = ∫ p, f p := by
      simp only [contQform, f]; rw [integral_const_mul]
    rw [hsplit, hQ]
    have h3 := abs_add_three (r ^ d * ∑ k ∈ intBox d M, G (r • freqVec k) - ∫ p, G p)
      (∑ k ∈ F, r ^ d * (f (r • freqVec k) * (1 - annCut a A (r • freqVec k))))
      ((∫ p, G p) - ∫ p, f p)
    have h4 : |(∫ p, G p) - ∫ p, f p| ≤ ε / 4 := by rw [abs_sub_comm]; exact hInt
    have hT := hTail F
    have heq : r ^ d * ∑ k ∈ intBox d M, G (r • freqVec k) +
        ∑ k ∈ F, r ^ d * (f (r • freqVec k) * (1 - annCut a A (r • freqVec k))) - ∫ p, f p =
        (r ^ d * ∑ k ∈ intBox d M, G (r • freqVec k) - ∫ p, G p) +
        (∑ k ∈ F, r ^ d * (f (r • freqVec k) * (1 - annCut a A (r • freqVec k)))) +
        ((∫ p, G p) - ∫ p, f p) := by ring
    rw [heq]
    linarith
  -- pass to the limit
  have hsum := pair_covS_eq_tsum hd hξ0 hξ2 hr e u v
  have ht : Tendsto (fun F : Finset (Fin d → ℤ) => ∑ k ∈ F, r ^ d * f (r • freqVec k)) atTop
      (𝓝 (r ^ (-ξ) * ⟪u, covS (rieszWeight d ξ) (r • e) v⟫)) := hsum
  have hclosed : IsClosed {x : ℝ | |x - contQform d ξ e u v| ≤ ε} :=
    isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  exact hclosed.mem_of_tendsto ht ((eventually_ge_atTop (intBox d M)).mono fun F hF => hfin F hF)

end RieszPoincare.Providers.TorusPair
