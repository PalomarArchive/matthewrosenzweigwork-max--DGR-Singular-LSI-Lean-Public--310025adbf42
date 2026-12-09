module

public import Mathlib
public import UniformLSI.Lib.Sparse.Factor
public import UniformLSI.Lib.Mobile.ChartQuadEx
public import UniformLSI.Lib.Port.Collision
public import UniformLSI.Lib.PosSplit.ShortProfile

/-!
# The fibre annulus inequality

On `Config d 2` with weight `W = q₀(u₀) q₁(u₁) e^{-V}`, `V = fibV S_ε λ O X z`:
`λ c ℓ^{-d} ∫_{ℓ ≤ r < 2ℓ} v² W ≤ C_B ∫ |∇v|² W + λ (2|O| + 1) C₂ ∫ v² W`.
-/

@[expose] public section

open MeasureTheory Filter Topology Matrix
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Sparse

open UniformLSI UniformLSI.Lib.Calculus UniformLSI.Lib.Mobile UniformLSI.Lib.GroundState
open UniformLSI.Lib.ReplGap UniformLSI.Lib.PosSplit

noncomputable section

variable {d : ℕ}

/-- The fibre annulus `{ℓ ≤ r(u₀ - u₁) < 2ℓ}`. -/
def annSet (ℓ : ℝ) : Set (Config d 2) :=
  {u | ℓ ≤ torusDist (u 0 - u 1) ∧ torusDist (u 0 - u 1) < 2 * ℓ}

theorem measurableSet_annSet (ℓ : ℝ) : MeasurableSet (annSet (d := d) ℓ) := by
  have hc : Continuous fun u : Config d 2 => torusDist (u 0 - u 1) :=
    continuous_torusDist.comp ((continuous_apply 0).sub (continuous_apply 1))
  exact (measurableSet_le measurable_const hc.measurable).inter
    (measurableSet_lt hc.measurable measurable_const)

theorem ae_ne_two (hd : 1 ≤ d) : ∀ᵐ u ∂configHaar d 2, u 0 ≠ u 1 := by
  rw [ae_iff]
  simpa using Port.configHaar_pairDiagonal (N := 2) hd (i := 0) (j := 1) (by decide)

/-- **Fibre annulus inequality.** -/
theorem fibre_ineq (d : ℕ) (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 1 < p) {R : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1 / 16) (qlo qhi : ℝ) (hqlo : 0 < qlo) (hqlh : qlo ≤ qhi) :
    ∃ c1 CB C2 : ℝ, 0 < c1 ∧ 0 ≤ CB ∧ 0 ≤ C2 ∧
      ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) ≤ R ^ 2 → ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 / 16 →
      Real.sqrt ε ≤ 2 * ℓ → ∀ q0 q1 : Torus d → ℝ, Measurable q0 → Measurable q1 →
      (∀ x, qlo ≤ q0 x ∧ q0 x ≤ qhi) → (∀ x, qlo ≤ q1 x ∧ q1 x ≤ qhi) →
      ∀ lam : ℝ, 0 ≤ lam → ∀ {N : ℕ} (O : Finset (Fin N)) (X : Config d N) (z : Torus d)
        (v : Config d 2 → ℝ) (hv : IsSmoothTest v),
        lam * c1 * ℓ ^ (-(d : ℝ)) * ∫ u, (annSet ℓ).indicator (fun u => v u ^ 2 *
            (qprod q0 q1 u * Real.exp (-fibV (shortKernel d ((d : ℝ) - 2) a p R ε) lam O X z u)))
            u ∂configHaar d 2 ≤
          CB * ∫ u, ‖labeledGradient v hv u‖ ^ 2 *
            (qprod q0 q1 u * Real.exp (-fibV (shortKernel d ((d : ℝ) - 2) a p R ε) lam O X z u))
            ∂configHaar d 2 +
          lam * (2 * O.card + 1) * C2 * ∫ u, v u ^ 2 *
            (qprod q0 q1 u * Real.exp (-fibV (shortKernel d ((d : ℝ) - 2) a p R ε) lam O X z u))
            ∂configHaar d 2 := by
  obtain ⟨Cb, -, b, hb⟩ := exists_chartQuad d
  obtain ⟨L, hL1, Hpc⟩ := pair_curv d hd ha hp hR hb
  obtain ⟨CE, hCE0, hCE⟩ := Eblock_entry_bound hb
  obtain ⟨CEn, hCEn0, hEn⟩ := Eell_norm_bound d hb
  have hqhi : 0 < qhi := hqlo.trans_le hqlh
  set M : ℝ := (CE * d ^ 2 * qhi + CEn * qhi) / qlo ^ 2 with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hMq : M * qlo ^ 2 = CE * d ^ 2 * qhi + CEn * qhi := by
    rw [hMdef]; field_simp
  obtain ⟨c1, C3, hc1, hC3, Hc⟩ := Hpc CE qlo qhi M hCE0 hqlo hqlh hM0
    (by rw [hMq]; nlinarith [mul_nonneg hCEn0 hqhi.le])
    (fun ℓ hℓ hℓ1 y i j => hCE ℓ hℓ hℓ1 L hL1 y i j)
  obtain ⟨K, hK0, HK⟩ := short_lapE_le d hd ha hp hR
  set CB : ℝ := M / qlo + CEn / qlo ^ 2 with hCB
  set C2 : ℝ := C3 + M / qlo * K with hC2
  refine ⟨c1, CB, C2, hc1, by positivity, by positivity, ?_⟩
  intro ε hε hεR ℓ hℓ hℓ16 hsq q0 q1 h0 h1 hq0 hq1 lam hlam N O X z v hv
  have hε1 : (ε : ℝ) ≤ 1 := by nlinarith
  set S := shortKernel d ((d : ℝ) - 2) a p R ε with hSdef
  have hS : IsSmoothTest fun Y : Config d 1 => S (Y 0) :=
    Replace.isSmoothTest_short d hd a hp hR hε
  have hS0 : ∀ x, 0 ≤ S x := (Replace.short_facts d hd ha hp hR ε).2.1
  set V := fibV S lam O X z with hVdef
  have hV : IsSmoothTest V := isSmoothTest_fibV hS lam O X z
  have hV0 : ∀ u, 0 ≤ V u := fun u => by
    rw [hVdef, fibV_eq]
    have := Finset.sum_nonneg fun k (_ : k ∈ O) => hS0 (u 0 - X k)
    have := Finset.sum_nonneg fun k (_ : k ∈ O) => hS0 (u 1 - X k)
    have := hS0 (u 0 - u 1)
    have := hS0 (u 1 - z)
    positivity
  have hq0b : ∀ x, |q0 x| ≤ qhi := fun x => by
    rw [abs_of_nonneg (hqlo.le.trans (hq0 x).1)]; exact (hq0 x).2
  have hq1b : ∀ x, |q1 x| ≤ qhi := fun x => by
    rw [abs_of_nonneg (hqlo.le.trans (hq1 x).1)]; exact (hq1 x).2
  have hqm : Measurable (qprod q0 q1) :=
    (h0.comp (measurable_pi_apply 0)).mul (h1.comp (measurable_pi_apply 1))
  have hqp0 : ∀ u, 0 ≤ qprod q0 q1 u := fun u =>
    mul_nonneg (hqlo.le.trans (hq0 _).1) (hqlo.le.trans (hq1 _).1)
  have hqp : ∀ u, qprod q0 q1 u ≤ qhi ^ 2 := fun u => by
    rw [sq]; exact mul_le_mul (hq0 _).2 (hq1 _).2 (hqlo.le.trans (hq1 _).1) hqhi.le
  have hEn' : ∀ (y : Cover d 2) (ξ : Fin 2 × Fin d → ℝ),
      |ξ ⬝ᵥ Eell d 2 b (4 * ℓ) L y *ᵥ ξ| ≤ CEn * (ξ ⬝ᵥ ξ) := fun y ξ =>
    hEn 2 (4 * ℓ) L (by positivity) (by linarith) hL1 y ξ
  have hMn : CEn * qhi ≤ M * qlo ^ 2 := by
    rw [hMq]; nlinarith [mul_nonneg hCE0 hqhi.le, sq_nonneg (d : ℝ)]
  have hBnd := Bmat_bounds (b := b) (ℓ := ℓ) (L := L) hqlo hq0 hq1 hEn' hMn hM0
  have hI := ibp_square_completion (B := Bmat b ℓ L M q0 q1) (q := qprod q0 q1) (C := CB)
    (qp := qhi ^ 2) (measurable_Bmat hb hℓ hℓ16 hL1 h0 h1) hqm hqp0 hqp
    (ae_of_all _ (Bmat_symm hb hℓ hℓ16 hL1)) (ae_of_all _ fun u ξ => (hBnd u ξ).1)
    (ae_of_all _ fun u ξ => (hBnd u ξ).2)
    (fun φ hφ c' => Bmat_div hb hℓ hℓ16 hL1 hqlo h0 h1 hq0 hq1 φ hφ c') hV hv
  have hmain := hI.1.trans hI.2
  -- the weight
  set W : Config d 2 → ℝ := fun u => qprod q0 q1 u * Real.exp (-V u) with hW
  have hWm : Measurable W := hqm.mul (measurable_of_isSmoothTest hV).neg.exp
  have hW0 : ∀ u, 0 ≤ W u := fun u => mul_nonneg (hqp0 u) (Real.exp_pos _).le
  have hWb : BM W := ⟨hWm, qhi ^ 2, fun u => by
    rw [abs_of_nonneg (hW0 u)]
    calc qprod q0 q1 u * Real.exp (-V u) ≤ qhi ^ 2 * 1 :=
          mul_le_mul (hqp u) (Real.exp_le_one_iff.2 (by linarith [hV0 u])) (Real.exp_pos _).le
            (by positivity)
      _ = qhi ^ 2 := mul_one _⟩
  have hvb : BM v := ⟨measurable_of_isSmoothTest hv, exists_bound_of_isSmoothTest hv⟩
  have hv2W : BM fun u => v u ^ 2 * W u := (hvb.pow 2).mul hWb
  -- the Hessian contraction is bounded
  have hBe : ∀ u c c', |Bmat b ℓ L M q0 q1 u c c'| ≤ |CB| := fun u c c' =>
    abs_entry_le (Bmat_symm hb hℓ hℓ16 hL1 u) (fun ξ => (hBnd u ξ).1) (fun ξ => (hBnd u ξ).2) c c'
  have hBH : BM fun u => ∑ c, ∑ c', Bmat b ℓ L M q0 q1 u c c' * hessEntry V u c c' := by
    refine BM.sum _ fun c _ => BM.sum _ fun c' _ => ?_
    refine BM.mul ⟨measurable_Bmat hb hℓ hℓ16 hL1 h0 h1 c c', |CB|, fun u => hBe u c c'⟩ ?_
    exact ⟨measurable_of_isSmoothTest (isSmoothTest_hessEntry hV c c'),
      exists_bound_of_isSmoothTest (isSmoothTest_hessEntry hV c c')⟩
  -- pointwise lower bound
  have hlap : ∀ t : Torus d, ∑ i, hessT S t i i ≤ K := fun t => HK ε hε (torusRep d t)
  have hpt : ∀ u : Config d 2, u 0 ≠ u 1 →
      lam * c1 * ℓ ^ (-(d : ℝ)) * (if ℓ ≤ torusDist (u 0 - u 1) ∧
        torusDist (u 0 - u 1) < 2 * ℓ then 1 else 0) - lam * (2 * O.card + 1) * C2 ≤
      -∑ c, ∑ c', Bmat b ℓ L M q0 q1 u c c' * hessEntry V u c c' := by
    intro u hu
    rw [hVdef, neg_contract_fibV hS hb hℓ hℓ16 M q0 q1 lam O X z u]
    have hpc := Hc ε hε hε1 ℓ hℓ hℓ16 hsq (coverRep u) (q0 (u 0)) (q1 (u 1)) (hq0 _).1 (hq0 _).2
      (hq1 _).1 (hq1 _).2 (by rwa [coverProj_coverRep])
    rw [coverProj_coverRep] at hpc
    have hSA : ∑ l ∈ O, ∑ i, hessT S (u 0 - X l) i i ≤ O.card * K := by
      calc ∑ l ∈ O, ∑ i, hessT S (u 0 - X l) i i ≤ ∑ _l ∈ O, K :=
            Finset.sum_le_sum fun l _ => hlap _
        _ = O.card * K := by simp
    have hSB : ∑ l ∈ O, ∑ i, hessT S (u 1 - X l) i i ≤ O.card * K := by
      calc ∑ l ∈ O, ∑ i, hessT S (u 1 - X l) i i ≤ ∑ _l ∈ O, K :=
            Finset.sum_le_sum fun l _ => hlap _
        _ = O.card * K := by simp
    have hSZ := hlap (u 1 - z)
    have hm0 : M / q0 (u 0) ≤ M / qlo := div_le_div_of_nonneg_left hM0 hqlo (hq0 _).1
    have hm1 : M / q1 (u 1) ≤ M / qlo := div_le_div_of_nonneg_left hM0 hqlo (hq1 _).1
    have hm0' : 0 ≤ M / q0 (u 0) := div_nonneg hM0 (hqlo.le.trans (hq0 _).1)
    have hm1' : 0 ≤ M / q1 (u 1) := div_nonneg hM0 (hqlo.le.trans (hq1 _).1)
    have hcK : 0 ≤ (O.card : ℝ) * K := by positivity
    have t1 : lam * (M / q0 (u 0)) * ∑ l ∈ O, ∑ i, hessT S (u 0 - X l) i i ≤
        lam * (M / qlo) * (O.card * K) := by
      calc lam * (M / q0 (u 0)) * ∑ l ∈ O, ∑ i, hessT S (u 0 - X l) i i
          ≤ lam * (M / q0 (u 0)) * (O.card * K) :=
            mul_le_mul_of_nonneg_left hSA (mul_nonneg hlam hm0')
        _ ≤ lam * (M / qlo) * (O.card * K) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm0 hlam) hcK
    have t2 : lam * (M / q1 (u 1)) * (∑ l ∈ O, ∑ i, hessT S (u 1 - X l) i i +
        ∑ i, hessT S (u 1 - z) i i) ≤ lam * (M / qlo) * (O.card * K + K) := by
      calc lam * (M / q1 (u 1)) * (∑ l ∈ O, ∑ i, hessT S (u 1 - X l) i i +
            ∑ i, hessT S (u 1 - z) i i)
          ≤ lam * (M / q1 (u 1)) * (O.card * K + K) :=
            mul_le_mul_of_nonneg_left (add_le_add hSB hSZ) (mul_nonneg hlam hm1')
        _ ≤ lam * (M / qlo) * (O.card * K + K) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 hlam) (by positivity)
    have t3 := mul_le_mul_of_nonneg_left hpc hlam
    have t4 : lam * C3 ≤ lam * (2 * O.card + 1) * C3 := by
      have h := mul_nonneg (mul_nonneg hlam hC3) (Nat.cast_nonneg (α := ℝ) O.card)
      have e : lam * (2 * O.card + 1) * C3 = lam * C3 + 2 * (lam * C3 * O.card) := by ring
      rw [e]; linarith
    have e : lam * (2 * O.card + 1) * C2 =
        lam * (2 * O.card + 1) * C3 + lam * (M / qlo) * (O.card * K + (O.card * K + K)) := by
      rw [hC2]; ring
    rw [e]
    have e2 : lam * (c1 * ℓ ^ (-(d : ℝ)) * (if ℓ ≤ torusDist (u 0 - u 1) ∧
        torusDist (u 0 - u 1) < 2 * ℓ then 1 else 0) - C3) =
        lam * c1 * ℓ ^ (-(d : ℝ)) * (if ℓ ≤ torusDist (u 0 - u 1) ∧
        torusDist (u 0 - u 1) < 2 * ℓ then 1 else 0) - lam * C3 := by ring
    rw [e2] at t3
    linarith [t1, t2, t3, t4]
  -- integrate
  have hL : ∫ u, (lam * c1 * ℓ ^ (-(d : ℝ)) * (if ℓ ≤ torusDist (u 0 - u 1) ∧
        torusDist (u 0 - u 1) < 2 * ℓ then 1 else 0) - lam * (2 * O.card + 1) * C2) *
        (v u ^ 2 * W u) ∂configHaar d 2 ≤
      ∫ u, (-(v u ^ 2 * ∑ c, ∑ c', Bmat b ℓ L M q0 q1 u c c' * hessEntry V u c c')) *
        (qprod q0 q1 u * Real.exp (-V u)) ∂configHaar d 2 := by
    refine integral_mono_ae ?_ ?_ ?_
    · have hind : BM fun u : Config d 2 => (if ℓ ≤ torusDist (u 0 - u 1) ∧
          torusDist (u 0 - u 1) < 2 * ℓ then (1 : ℝ) else 0) := by
        refine ⟨?_, 1, fun u => ?_⟩
        · have : (fun u : Config d 2 => (if ℓ ≤ torusDist (u 0 - u 1) ∧
              torusDist (u 0 - u 1) < 2 * ℓ then (1 : ℝ) else 0)) =
              (annSet ℓ).indicator (fun _ => 1) := by
            funext u; simp [Set.indicator_apply, annSet]
          rw [this]
          exact measurable_const.indicator (measurableSet_annSet ℓ)
        · dsimp only
          split_ifs <;> simp
      exact ((((BM.const _).mul hind).sub (BM.const _)).mul hv2W).integrable
    · exact ((hvb.pow 2).mul hBH).neg.mul hWb |>.integrable
    · filter_upwards [ae_ne_two (by omega : 1 ≤ d)] with u hu
      have h := hpt u hu
      have hvw : 0 ≤ v u ^ 2 * W u := mul_nonneg (sq_nonneg _) (hW0 u)
      calc (lam * c1 * ℓ ^ (-(d : ℝ)) * (if ℓ ≤ torusDist (u 0 - u 1) ∧
            torusDist (u 0 - u 1) < 2 * ℓ then 1 else 0) - lam * (2 * O.card + 1) * C2) *
            (v u ^ 2 * W u)
          ≤ (-∑ c, ∑ c', Bmat b ℓ L M q0 q1 u c c' * hessEntry V u c c') * (v u ^ 2 * W u) :=
            mul_le_mul_of_nonneg_right h hvw
        _ = _ := by rw [hW]; ring
  have hsplit : ∫ u, (lam * c1 * ℓ ^ (-(d : ℝ)) * (if ℓ ≤ torusDist (u 0 - u 1) ∧
        torusDist (u 0 - u 1) < 2 * ℓ then 1 else 0) - lam * (2 * O.card + 1) * C2) *
        (v u ^ 2 * W u) ∂configHaar d 2 =
      lam * c1 * ℓ ^ (-(d : ℝ)) * ∫ u, (annSet ℓ).indicator (fun u => v u ^ 2 * W u) u
        ∂configHaar d 2 - lam * (2 * O.card + 1) * C2 * ∫ u, v u ^ 2 * W u ∂configHaar d 2 := by
    have e : ∀ u, (lam * c1 * ℓ ^ (-(d : ℝ)) * (if ℓ ≤ torusDist (u 0 - u 1) ∧
        torusDist (u 0 - u 1) < 2 * ℓ then 1 else 0) - lam * (2 * O.card + 1) * C2) *
        (v u ^ 2 * W u) = lam * c1 * ℓ ^ (-(d : ℝ)) *
          (annSet ℓ).indicator (fun u => v u ^ 2 * W u) u -
          lam * (2 * O.card + 1) * C2 * (v u ^ 2 * W u) := fun u => by
      simp only [Set.indicator_apply, annSet, Set.mem_ofPred_eq]
      split_ifs <;> ring
    simp_rw [e]
    rw [integral_sub ((hv2W.integrable.indicator (measurableSet_annSet ℓ)).const_mul _)
      (hv2W.integrable.const_mul _), integral_const_mul, integral_const_mul]
  rw [hsplit] at hL
  have := hL.trans hmain
  simp only [hW] at this
  linarith

end

end UniformLSI.Lib.Sparse
