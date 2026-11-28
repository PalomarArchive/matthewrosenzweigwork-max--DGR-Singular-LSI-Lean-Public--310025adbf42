import RieszPoincare.Providers.BgIbp.Interfaces

set_option autoImplicit false

/-!
# `PRmesoStmt` from the V₀-part and the b-part

* `drift_sub` — exact split of the cell drift integrand, off collisions:
  `Drift(V₀ − w) = Drift(V₀) − bgCell` (from the integrated `dD_energy_first` and
  `fieldIdentitiesStep`; no Hessian bound on `w` is used).
* `pRmeso_of_pSummedSelection : PSummedSelectionStep → PRmesoStmt` — copy-adapted from
  `WholeRmeso.rmeso_of_steps` (`Providers/WholeRmeso/Assembly.lean`, sha256
  03bfe5d63270557ed1a0eb16c4ceddbd86057ce6994bac05402f9ffb09707775).  Substitutions: name and
  statement (`RsoftStep → SummedSelectionStep → RmesoStmt` ↦
  `PSummedSelectionStep → PRmesoStmt`); the `intro` list gains `L α hL hα0 hα1 hsα`; `hR` ↦ the
  proved `rsoft`; `hSS d s b B Lam hd …` ↦ `hSS d s b B Lam L α hd … hL hα0 hα1 hsα …`; `side_pos` ↦ `WholeRmeso.side_pos`
  (disambiguation, since `WholeRmesoDrift` is also open).
  Everything else is verbatim.
* `pSummedSelection_of_parts : PDriftGainStep → PBgLocalStep → PSummedSelectionStep` —
  skeleton of `WholeRmeso.summedSelection_of_core` (`CoreAssembly.lean`, sha256
  96ec187eec66da3816aa23f0dfd9009d5f8669db7eb34d74371054df84250ab8), with the proved
  `fieldStep`, `frequencyLimitStep` (via `cell_step`), `WholeRmesoTest.testCost_main` (any finite
  law), `drift_sub`, the reserved gain of `PDriftGainStep` cancelled against the gain allowance of
  `PBgLocalStep` (its integrability is proved by domination).
* `pRmeso_of_parts : PDriftGainStep → PBgLocalStep → PRmesoStmt`.
-/

open MeasureTheory Real Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.BgIbp

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP RieszPoincare.Providers.WholeRmeso
open RieszPoincare.Providers.WholeRmesoDrift RieszPoincare.Providers.Rperturb

variable {n N : ℕ}

local notation "Eu" n => EuclideanSpace ℝ (Fin (n + 1))

/-- Exact split of the cell drift integrand: `Drift(V₀ − w) = Drift(V₀) − bgCell`. -/
theorem drift_sub (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) {lam : ℝ} (hlam : 0 < lam)
    (j : ℕ) (c : Eu n) {V₀ w : (Eu n) → ℝ} (hV₀ : ContDiff ℝ 2 V₀) (hw : ContDiff ℝ 2 w) {s : ℝ}
    (hs : 0 < s) (coupling q : ℝ) (W : (Eu n) → Eu n) {X : ParticleConfig (n + 1) N}
    (hX : coupling = 0 ∨ X ∉ CollisionSet (n + 1) N) :
    dD (gibbsEnergy (n + 1) N (fun x => V₀ x - w x) s coupling) (commonField W) X +
        q * (famSum lam (fun k m b' =>
            dD (dD (gibbsEnergy (n + 1) N (fun x => V₀ x - w x) s coupling)
              (commonField (locField ξ j c k m b'))) (commonField (locField ξ j c k m b')) X) -
          famSum lam (fun k m b' => dD (cdiv (commonField (N := N) (locField ξ j c k m b')))
            (commonField (locField ξ j c k m b')) X)) =
      (dD (gibbsEnergy (n + 1) N V₀ s coupling) (commonField W) X +
        q * (famSum lam (fun k m b' =>
            dD (dD (gibbsEnergy (n + 1) N V₀ s coupling)
              (commonField (locField ξ j c k m b'))) (commonField (locField ξ j c k m b')) X) -
          famSum lam (fun k m b' => dD (cdiv (commonField (N := N) (locField ξ j c k m b')))
            (commonField (locField ξ j c k m b')) X))) -
        bgCell n ξ lam q j c w W X := by
  have hV : ContDiff ℝ 2 (fun x => V₀ x - w x) := hV₀.sub hw
  have hV₀d : Differentiable ℝ V₀ := hV₀.differentiable two_ne_zero
  have hwd : Differentiable ℝ w := hw.differentiable two_ne_zero
  rw [dD_energy_first (hV.differentiable two_ne_zero) s coupling W hX,
    dD_energy_first hV₀d s coupling W hX,
    (fieldIdentitiesStep n N hn ξ hξ0 hξ2 lam hlam j c _ hV s coupling hs X hX).1,
    (fieldIdentitiesStep n N hn ξ hξ0 hξ2 lam hlam j c _ hV₀ s coupling hs X hX).1]
  have h1 : fderiv ℝ (fun x => V₀ x - w x) = fun y => fderiv ℝ V₀ y - fderiv ℝ w y := by
    funext y; exact fderiv_fun_sub (hV₀d y) (hwd y)
  have hD₀ : Differentiable ℝ (fderiv ℝ V₀) :=
    (hV₀.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hDw : Differentiable ℝ (fderiv ℝ w) :=
    (hw.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have h2 : fderiv ℝ (fun y => fderiv ℝ V₀ y - fderiv ℝ w y) =
      fun y => fderiv ℝ (fderiv ℝ V₀) y - fderiv ℝ (fderiv ℝ w) y := by
    funext y; exact fderiv_fun_sub (hD₀ y) (hDw y)
  have hg : gradient (fun x => V₀ x - w x) = fun y => gradient V₀ y - gradient w y := by
    funext y; simp only [gradient, h1, map_sub]
  unfold bgCell lap
  simp only [h1, h2, hg, sub_apply, map_sub, Finset.sum_sub_distrib,
    mul_sub, Finset.sum_add_distrib, Finset.mul_sum, mul_add]
  ring

theorem pRmeso_of_pSummedSelection (hSS : PSummedSelectionStep) : PRmesoStmt := by
  intro d s b B Lam L α hd hs1 hs2 hb hLam hL hα0 hα1 hsα K hK M a ha T η hη hηu N βs Vs g hseq hwell ε hε
  set u := wholeU d s with hu_def
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hu0 : 0 < u := by simp only [u, wholeU]; linarith
  have hus : s < u := by simp only [u, wholeU]; linarith
  have hu1 : 1 ≤ u := by simp only [u, wholeU]; linarith
  have hηu' : η * u < 1 := by rwa [lt_div_iff₀ hu0] at hηu
  have hη1 : η ≤ 1 := by nlinarith
  obtain ⟨C₀, hC₀, hR'⟩ := rsoft d u K a T η M hu0 hK ha hη hηu'
  obtain ⟨δ, ξ, mexp, hδ, hξ, hmξ, r₁, hr₁, C₁, hC₁, hS'⟩ :=
    hSS d s b B Lam L α hd hs1 hs2 hb hLam hL hα0 hα1 hsα a T η ha hη hηu
  obtain ⟨hNmono, hN2, hβ, hgsm, hnorm, hE⟩ := hseq
  have hB : 0 ≤ B := (hβ 0).1.trans (hβ 0).2
  set t := tailTerm C₁ B δ ξ s u mexp
  have ht0 : ∀ j, 0 ≤ t j := fun j => tailTerm_nonneg hC₁ hB mexp j
  have hts : Summable t := summable_tailTerm hC₁ hB hδ (by linarith) hus hs0.le
  -- choice of `r₀ = 2^{-j₀}`
  have hev : ∀ᶠ j₀ in atTop, C₀ * ∑' i, t (i + j₀) < ε / 2 ∧ side j₀ ≤ r₁ := by
    have h1 : Tendsto (fun j₀ => C₀ * ∑' i, t (i + j₀)) atTop (𝓝 0) := by
      simpa using (tendsto_sum_nat_add t).const_mul C₀
    have h2 : Tendsto side atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    exact (h1.eventually (gt_mem_nhds (by linarith))).and
      (h2.eventually (ge_mem_nhds hr₁))
  obtain ⟨j₀, hj₀, hj₀r⟩ := hev.exists
  refine ⟨side j₀, WholeRmeso.side_pos j₀, ?_⟩
  -- the `N`-dependent part
  have hNt : Tendsto (fun k => ((N k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hNmono.tendsto_atTop
  have hlog := (tendsto_logPow_mul_rpow (ε := 1 - η * u) (by linarith)).comp hNt
  have hlim : Tendsto (fun k => C₀ * C₁ * (2 * ((1 + Real.log (N k) / Real.log 2) ^ 7 *
      ((N k : ℕ) : ℝ) ^ (-(1 - η * u)))) +
      2 * C₀ * C₁ * (2 * PhysicalEnergy (wholeLaw d (N k) s b (βs k) (Vs k)) (g k)))
      atTop (𝓝 0) := by
    have := ((hlog.const_mul 2).const_mul (C₀ * C₁)).add
      ((hE.const_mul 2).const_mul (2 * C₀ * C₁))
    simpa using this
  filter_upwards [hlim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))] with k hk
  -- fixed `k`
  set n := N k
  have hn2 : 2 ≤ n := hN2 k
  have hn1 : 1 ≤ n := by omega
  set P := wholeLaw d n s b (βs k) (Vs k)
  have : IsProbabilityMeasure P :=
    isProbability_of_norm (by omega) hn1 hs0 hb.le (hβ k).1 (hnorm k)
  have hgc : Continuous (g k) := (hgsm k).1.continuous
  set S := (Finset.range (n + 1)).filter fun j => (n : ℝ) ^ (-η) ≤ side j ∧ side j ≤ side j₀
  have hSmem : ∀ j ∈ S, (n : ℝ) ^ (-η) ≤ side j ∧ side j ≤ side j₀ := fun j hj =>
    (Finset.mem_filter.1 hj).2
  have hpos : ∀ j ∈ S, 0 < mr n u j := fun j hj => by
    have := one_le_mr hn1 hu0.le hηu' (hSmem j hj).1; linarith
  have hmeso := testMeasure_meso_le (s := s) (K := K) (M := M) (r₀ := side j₀) hn1 P (g k) hgc
    (hgsm k).2 hC₀ S
    (fun j hj X hA hF => hR' n j hn1 (hSmem j hj).1 X hA hF)
    (fun j _ hlo hhi => by
      refine Finset.mem_filter.2 ⟨?_, hlo, hhi⟩
      rw [Finset.mem_range]
      -- `2^j ≤ n^η ≤ n`
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have h1 : (2 : ℝ) ^ j ≤ (n : ℝ) ^ η := by
        have := inv_anti₀ (Real.rpow_pos_of_pos hn0 _) hlo
        rwa [inv_inv, Real.rpow_neg hn0.le, inv_inv] at this
      have h2 : (n : ℝ) ^ η ≤ n := by
        calc (n : ℝ) ^ η ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hη1
          _ = n := Real.rpow_one _
      have h3 : (j : ℝ) < (2 : ℝ) ^ j := by exact_mod_cast Nat.lt_two_pow_self
      have : (j : ℝ) < n := by linarith
      have : j < n := by exact_mod_cast this
      omega)
    hpos
  refine hmeso.trans (ENNReal.ofReal_le_ofReal ?_)
  set E := PhysicalEnergy P (g k)
  have hE0 : 0 ≤ E := integral_nonneg fun X => sq_nonneg _
  -- per-level bound
  have hlev : ∀ j ∈ S, C₀ * ((JJ j ^ 2)⁻¹ * ∫ X, g k X ^ 2 ∂P +
      (mr n u j)⁻¹ * ∑ κ ∈ cands d u a T j, ∫ X, g k X ^ 2 * (wQ u a T j κ X * nQ j κ X) ∂P) ≤
      C₀ * t j + C₀ * C₁ * ((JJ j ^ 6 + 1) / mr n u j) + 2 * C₀ * C₁ * (side j ^ 2 * E) := by
    intro j hj
    have hcore := hS' n hn2 (βs k) (hβ k).1 (hβ k).2 (Vs k) (hwell k) (g k) (hgsm k).1
      (hgsm k).2 j (hSmem j hj).1 ((hSmem j hj).2.trans hj₀r)
    rw [hnorm k] at hcore ⊢
    exact level_arith hC₀ hC₁ (one_le_mr hn1 hu0.le hηu' (hSmem j hj).1) hE0
      (WholeRmeso.side_pos j).le hcore
  refine (Finset.sum_le_sum hlev).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  -- the three sums
  have hS1 : ∑ j ∈ S, t j ≤ ∑' i, t (i + j₀) := by
    refine sum_le_tail ht0 hts S j₀ fun j hj => ?_
    refine le_of_not_gt fun hlt => ?_
    have : side j₀ < side j := by
      unfold side
      exact inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by norm_num) hlt)
    linarith [(hSmem j hj).2]
  have hS2 := sum_J6_div_mr_le hn1 hη.le hη1 hu0.le S fun j hj => (hSmem j hj).1
  have hS3 : ∑ j ∈ S, side j ^ 2 * E ≤ 2 * E := by
    rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (sum_side_sq_le S) hE0
  have hk' : C₀ * C₁ * (2 * ((1 + Real.log n / Real.log 2) ^ 7 * (n : ℝ) ^ (-(1 - η * u)))) +
      2 * C₀ * C₁ * (2 * E) < ε / 2 := hk
  have hCC : 0 ≤ C₀ * C₁ := mul_nonneg hC₀ hC₁
  have e1 := mul_le_mul_of_nonneg_left hS1 hC₀
  have e2 := mul_le_mul_of_nonneg_left hS2 hCC
  have e3 := mul_le_mul_of_nonneg_left hS3 (by positivity : 0 ≤ 2 * C₀ * C₁)
  nlinarith
end RieszPoincare.Providers.BgIbp
