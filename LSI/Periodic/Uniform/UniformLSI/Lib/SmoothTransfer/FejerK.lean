module

public import Mathlib
public import UniformLSI.Lib.SmoothTransfer.Fourier
public import UniformLSI.Lib.CondPI.Approx
public import UniformLSI.Lib.Poincare.TorusFourier

/-!
# Fejér smoothing of the kernel

`K_n = F_n * K`, `K_n(z) = ∫ F_n(u) K(z - u) dm(u)`, with `F_n` the Fejér kernel. Then
`K_n = Σ_{m ∈ box} w_n(m) K̂(m) e_m` with weights `0 ≤ w_n ≤ 1` even in `m`;
`K_n(x - x') = w_n(0) K̂(0) + Σ_{m ∈ M_n} λ_m cas_m(x) cas_m(x')` with
`cas_m = Re e_m + Im e_m`, `λ_m = w_n(m) K̂(m) > 0` over a symmetric finite set `M_n ∌ 0`;
`K_n * r = K * r'` for the probability `r' = (F_n * r) m`; `|K_n| ≤ sup |K|`; `K_n → K` pointwise.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace UniformLSI.Lib.SmoothTransfer

open UniformLSI UniformLSI.Lib.CondPI

variable {d : ℕ}

/-- `K_n(z) = ∫ F_n(u) K(z - u) dm(u)`. -/
noncomputable def kfej (n : ℕ) (K : Torus d → ℝ) (z : Torus d) : ℝ :=
  ∫ u, fejer n u * K (z - u) ∂torusHaar d

/-- `cas_m = Re e_m + Im e_m`. -/
noncomputable def cas (m : Fin d → ℤ) (x : Torus d) : ℝ :=
  (UnitAddTorus.mFourier m x).re + (UnitAddTorus.mFourier m x).im

/-- Index pairs `(a, b) ∈ {0..n}^d × {0..n}^d`. -/
noncomputable def fbox (n : ℕ) : Finset (Fin d → ℕ × ℕ) :=
  Fintype.piFinset fun _ => Finset.range (n + 1) ×ˢ Finset.range (n + 1)

/-- `a - b`. -/
def fdiff (x : Fin d → ℕ × ℕ) : Fin d → ℤ := fun j => ((x j).1 : ℤ) - (x j).2

/-- Frequencies `{-n..n}^d`. -/
noncomputable def mbox (n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

/-- Fejér weight `w_n(m) = #{(a, b) : a - b = m} / (n+1)^d`. -/
noncomputable def fw (n : ℕ) (m : Fin d → ℤ) : ℝ :=
  ((fbox n).filter fun x => fdiff x = m).card * (1 / (n + 1 : ℝ)) ^ d

/-- The feature frequencies `{m ∈ box : m ≠ 0, w_n(m) K̂(m) > 0}`. -/
noncomputable def fset (n : ℕ) (K : Torus d → ℝ) : Finset (Fin d → ℤ) :=
  (mbox n).filter fun m => m ≠ 0 ∧ 0 < fw n m * fcoef K m

/-! ### Fejér weights -/

theorem fdiff_mem_mbox {n : ℕ} {x : Fin d → ℕ × ℕ} (hx : x ∈ fbox n) : fdiff x ∈ mbox n := by
  simp only [fbox, mbox, Fintype.mem_piFinset, Finset.mem_product, Finset.mem_range,
    Finset.mem_Icc] at hx ⊢
  intro j
  have := hx j
  simp only [fdiff]
  omega

theorem neg_mem_mbox {n : ℕ} {m : Fin d → ℤ} (hm : m ∈ mbox n) : -m ∈ mbox n := by
  simp only [mbox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply] at hm ⊢
  intro j
  have := hm j
  omega

theorem fw_nonneg (n : ℕ) (m : Fin d → ℤ) : 0 ≤ fw n m := by
  unfold fw; positivity

theorem fw_le_one (n : ℕ) (m : Fin d → ℤ) : fw n m ≤ 1 := by
  unfold fw
  have hcard : ((fbox n).filter fun x => fdiff x = m).card ≤ (n + 1) ^ d := by
    have h := Finset.card_le_card_of_injOn (fun x : Fin d → ℕ × ℕ => fun j => (x j).1)
      (t := Fintype.piFinset fun _ : Fin d => Finset.range (n + 1))
      (s := (fbox n).filter fun x => fdiff x = m) (fun x hx => by
        simp only [Finset.coe_filter, fbox, Fintype.mem_piFinset, Finset.mem_product,
          Finset.mem_range, Set.mem_ofPred_eq] at hx
        simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
        exact fun j => (hx.1 j).1) (fun x hx y hy hxy => by
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
        funext j
        have h1 := congrFun hxy j
        have h2 := congrFun hx.2 j
        have h3 := congrFun hy.2 j
        simp only [fdiff] at h1 h2 h3
        refine Prod.ext h1 ?_
        omega)
    simpa [Fintype.card_piFinset] using h
  have h1 : (((fbox n).filter fun x => fdiff x = m).card : ℝ) ≤ (n + 1 : ℝ) ^ d := by
    exact_mod_cast hcard
  calc (((fbox n).filter fun x => fdiff x = m).card : ℝ) * (1 / (n + 1 : ℝ)) ^ d
      ≤ (n + 1 : ℝ) ^ d * (1 / (n + 1 : ℝ)) ^ d :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 1 := by rw [← mul_pow, mul_one_div_cancel (by positivity), one_pow]

theorem fw_neg (n : ℕ) (m : Fin d → ℤ) : fw n (-m) = fw n m := by
  unfold fw
  congr 2
  refine Finset.card_nbij' (fun x j => (x j).swap) (fun x j => (x j).swap) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, fbox, Fintype.mem_piFinset, Finset.mem_product,
      Finset.mem_range, Set.mem_ofPred_eq] at hx ⊢
    refine ⟨fun j => ⟨(hx.1 j).2, (hx.1 j).1⟩, ?_⟩
    funext j
    have := congrFun hx.2 j
    simp only [fdiff, Prod.fst_swap, Prod.snd_swap, Pi.neg_apply] at this ⊢
    omega
  · intro x hx
    simp only [Finset.coe_filter, fbox, Fintype.mem_piFinset, Finset.mem_product,
      Finset.mem_range, Set.mem_ofPred_eq] at hx ⊢
    refine ⟨fun j => ⟨(hx.1 j).2, (hx.1 j).1⟩, ?_⟩
    funext j
    have := congrFun hx.2 j
    simp only [fdiff, Prod.fst_swap, Prod.snd_swap, Pi.neg_apply] at this ⊢
    omega
  · intro x _; simp
  · intro x _; simp

theorem lam_neg (n : ℕ) (K : Torus d → ℝ) (m : Fin d → ℤ) :
    fw n (-m) * fcoef K (-m) = fw n m * fcoef K m := by
  rw [fw_neg, fcoef_neg]

theorem neg_mem_fset {n : ℕ} {K : Torus d → ℝ} {m : Fin d → ℤ} (hm : m ∈ fset n K) :
    -m ∈ fset n K := by
  simp only [fset, Finset.mem_filter] at hm ⊢
  exact ⟨neg_mem_mbox hm.1, neg_ne_zero.2 hm.2.1, by rw [lam_neg]; exact hm.2.2⟩

theorem ne_zero_of_mem_fset {n : ℕ} {K : Torus d → ℝ} {m : Fin d → ℤ} (hm : m ∈ fset n K) :
    m ≠ 0 := (Finset.mem_filter.1 hm).2.1

theorem lam_pos_of_mem_fset {n : ℕ} {K : Torus d → ℝ} {m : Fin d → ℤ} (hm : m ∈ fset n K) :
    0 < fw n m * fcoef K m := (Finset.mem_filter.1 hm).2.2

/-- Sums over a negation-closed set of odd terms vanish. -/
theorem sum_odd_eq_zero (M : Finset (Fin d → ℤ)) (hM : ∀ m ∈ M, -m ∈ M) (f : (Fin d → ℤ) → ℝ)
    (hf : ∀ m, f (-m) = -f m) : ∑ m ∈ M, f m = 0 := by
  have h : ∑ m ∈ M, f m = ∑ m ∈ M, f (-m) :=
    Finset.sum_nbij' (fun m => -m) (fun m => -m) (fun m hm => hM m hm) (fun m hm => hM m hm)
      (fun m _ => neg_neg m) (fun m _ => neg_neg m) (fun m _ => by rw [neg_neg])
  simp only [hf, Finset.sum_neg_distrib] at h
  linarith

/-! ### Expansion of the Fejér kernel -/

theorem fejer_eq_sum (n : ℕ) (z : Torus d) :
    (fejer n z : ℂ) = ∑ x ∈ fbox n,
      (((1 / (n + 1 : ℝ)) ^ d : ℝ) : ℂ) * UnitAddTorus.mFourier (fdiff x) z := by
  unfold fejer
  rw [Complex.ofReal_prod]
  have h1 : ∀ j, (fejer1 n (z j) : ℂ) = ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
      (1 / (n + 1 : ℂ)) * fourier ((p.1 : ℤ) - p.2) (z j) := fun j => by
    rw [fejer1_eq_sum, Finset.sum_product]
  simp_rw [h1]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  rfl

/-! ### Basic properties of `K_n` -/

section Basic

variable {K : Torus d → ℝ}

theorem integrable_fejer_mul_sub (hKc : Continuous K) (n : ℕ) (z : Torus d) :
    Integrable (fun u => fejer n u * K (z - u)) (torusHaar d) := by
  obtain ⟨C, -, hC⟩ := exists_bound_fejer (d := d) n
  obtain ⟨M, -, hM⟩ := exists_abs_le_of_continuous hKc
  refine Integrable.of_bound ((continuous_fejer n).mul
    (hKc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable (C * M)
    (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC u) (hM _) (abs_nonneg _) ((abs_nonneg _).trans (hC u))

theorem abs_kfej_le (hKc : Continuous K) {M : ℝ} (hKM : ∀ x, |K x| ≤ M) (n : ℕ) (z : Torus d) :
    |kfej n K z| ≤ M := by
  unfold kfej
  calc |∫ u, fejer n u * K (z - u) ∂torusHaar d|
      ≤ ∫ u, |fejer n u * K (z - u)| ∂torusHaar d := abs_integral_le_integral_abs
    _ ≤ ∫ u, fejer n u * M ∂torusHaar d := by
        refine integral_mono (integrable_fejer_mul_sub hKc n z).abs
          ((integrable_of_integral_eq_one (integral_fejer n)).mul_const M) fun u => ?_
        rw [abs_mul, abs_of_nonneg (fejer_nonneg n u)]
        exact mul_le_mul_of_nonneg_left (hKM _) (fejer_nonneg n u)
    _ = M := by rw [integral_mul_const, integral_fejer, one_mul]

theorem continuous_kfej (hKc : Continuous K) (n : ℕ) : Continuous (kfej n K) := by
  obtain ⟨C, -, hC⟩ := exists_bound_fejer (d := d) n
  obtain ⟨M, -, hM⟩ := exists_abs_le_of_continuous hKc
  refine continuous_of_dominated (bound := fun _ => C * M)
    (fun z => (integrable_fejer_mul_sub hKc n z).aestronglyMeasurable)
    (fun z => Eventually.of_forall fun u => ?_) (integrable_const _)
    (Eventually.of_forall fun u => (continuous_const.mul
      (hKc.comp (continuous_id.sub continuous_const))))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC u) (hM _) (abs_nonneg _) ((abs_nonneg _).trans (hC u))

/-- `K_n → K` pointwise. -/
theorem tendsto_kfej (hKc : Continuous K) (z : Torus d) :
    Tendsto (fun n => kfej n K z) atTop (𝓝 (K z)) := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_of_continuous hKc
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδK⟩ := Metric.continuous_iff.1 hKc z (ε / 2) (by linarith)
  obtain ⟨n0, hn0⟩ := exists_nat_gt (2 * M * (d * (1 / (4 * δ ^ 2))) / (ε / 2))
  refine ⟨n0, fun n hn => ?_⟩
  have hfar : MeasurableSet {u : Torus d | δ ≤ ‖u‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  have hFi := integrable_of_integral_eq_one (integral_fejer (d := d) n)
  have hIi : Integrable (Set.indicator {u : Torus d | δ ≤ ‖u‖} (fejer n)) (torusHaar d) :=
    hFi.indicator hfar
  have hpt : ∀ u, |fejer n u * (K (z - u) - K z)| ≤
      ε / 2 * fejer n u + 2 * M * Set.indicator {u : Torus d | δ ≤ ‖u‖} (fejer n) u := by
    intro u
    rw [abs_mul, abs_of_nonneg (fejer_nonneg n u)]
    by_cases hu : δ ≤ ‖u‖
    · rw [Set.indicator_of_mem (show u ∈ {u : Torus d | δ ≤ ‖u‖} from hu)]
      have h1 : |K (z - u) - K z| ≤ 2 * M := by
        have := hM (z - u); have := hM z
        rw [abs_le] at *
        constructor <;> linarith
      have h2 := fejer_nonneg n u
      nlinarith
    · rw [Set.indicator_of_notMem (show u ∉ {u : Torus d | δ ≤ ‖u‖} from hu), mul_zero,
        add_zero, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (fejer_nonneg n u)
      have : dist (z - u) z < δ := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact lt_of_not_ge hu
      exact (Real.dist_eq _ _ ▸ hδK _ this).le
  have heq : kfej n K z - K z = ∫ u, fejer n u * (K (z - u) - K z) ∂torusHaar d := by
    unfold kfej
    simp_rw [mul_sub]
    rw [integral_sub (integrable_fejer_mul_sub hKc n z) (hFi.mul_const _), integral_mul_const,
      integral_fejer, one_mul]
  rw [Real.dist_eq, heq]
  have hind := integral_indicator_fejer_le (d := d) n hδ
  calc |∫ u, fejer n u * (K (z - u) - K z) ∂torusHaar d|
      ≤ ∫ u, |fejer n u * (K (z - u) - K z)| ∂torusHaar d := abs_integral_le_integral_abs
    _ ≤ ∫ u, (ε / 2 * fejer n u + 2 * M *
          Set.indicator {u : Torus d | δ ≤ ‖u‖} (fejer n) u) ∂torusHaar d := by
        refine integral_mono ?_ ((hFi.const_mul _).add (hIi.const_mul _)) hpt
        exact ((integrable_fejer_mul_sub hKc n z).sub (hFi.mul_const (K z))).abs.congr
          (Eventually.of_forall fun u => by simp only [Pi.sub_apply, mul_sub])
    _ = ε / 2 + 2 * M * ∫ u, Set.indicator {u : Torus d | δ ≤ ‖u‖} (fejer n) u ∂torusHaar d := by
        rw [integral_add (hFi.const_mul _) (hIi.const_mul _), integral_const_mul,
          integral_const_mul, integral_fejer, mul_one]
    _ ≤ ε / 2 + 2 * M * (d * (1 / (4 * (n + 1) * δ ^ 2))) := by gcongr
    _ < ε := by
        have hn1 : (n0 : ℝ) < n + 1 := by
          have : (n0 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        have hpos : 0 < (n : ℝ) + 1 := by positivity
        have key : 2 * M * (d * (1 / (4 * (n + 1) * δ ^ 2))) =
            2 * M * (d * (1 / (4 * δ ^ 2))) / (n + 1) := by
          field_simp
        rw [key]
        have h3 : 2 * M * (d * (1 / (4 * δ ^ 2))) / (n + 1) < ε / 2 := by
          rw [div_lt_iff₀ hpos]
          have := (div_lt_iff₀ (by linarith : (0 : ℝ) < ε / 2)).1 hn0
          nlinarith
        linarith

end Basic

end UniformLSI.Lib.SmoothTransfer
