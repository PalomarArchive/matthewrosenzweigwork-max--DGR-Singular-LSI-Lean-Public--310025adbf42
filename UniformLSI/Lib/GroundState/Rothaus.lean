module

public import Mathlib
public import UniformLSI.Frozen.EntropyExt
public import UniformLSI.Lib.Ext.EntropyDuality
public import UniformLSI.Lib.Ext.EntropyDualitySup
public import UniformLSI.Lib.LSI.Entropy
public import UniformLSI.Lib.GroundState.Comparison
public import UniformLSI.Lib.GroundState.RothausBounded

/-!
# Rothaus' inequality

`Ent_μ(f²) ≤ Ent_μ((f - μf)²) + 2 Var_μ(f)` for `f ∈ L²(μ)`, `μ` a probability measure on an
arbitrary measurable space.

With `z = f - μf`, the regularised bounded bound `entR_sq_add_le` applies to the truncations
`z_n = (-M_n) ∨ (z ∧ M_n)`; truncation does not increase `μ(φ_c(z²))` for
`φ_c(y) = y log(y/c) - y + c`, `c = μ(z²) ≤ M_n²`, and `μ(φ_c(z²)) = Ent_μ(z²)`; the left side
passes to the limit by lower semicontinuity of the entropy in `L¹` (`Ext.entropyExt_le_liminf`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.GroundState

open UniformLSI UniformLSI.Lib.LSI

/-- Truncation at level `M`. -/
noncomputable def clampM (M t : ℝ) : ℝ := max (-M) (min t M)

theorem abs_clampM_le_M {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |clampM M t| ≤ M := by
  unfold clampM
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

theorem clampM_of_abs_le {M t : ℝ} (h : |t| ≤ M) : clampM M t = t := by
  unfold clampM
  have h1 := abs_le.1 h
  rw [min_eq_left h1.2, max_eq_right h1.1]

theorem clampM_cases {M : ℝ} (hM : 0 ≤ M) (t : ℝ) :
    clampM M t = t ∨ (clampM M t ^ 2 = M ^ 2 ∧ M ^ 2 ≤ t ^ 2) := by
  by_cases h : |t| ≤ M
  · exact Or.inl (clampM_of_abs_le h)
  · right
    replace h := not_le.1 h
    have hsq : M ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs t]; exact pow_le_pow_left₀ hM h.le 2
    unfold clampM
    rcases lt_abs.1 h with h1 | h1
    · rw [min_eq_right h1.le, max_eq_right (by linarith)]; exact ⟨rfl, hsq⟩
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; exact ⟨by ring, hsq⟩

theorem abs_clampM_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |clampM M t| ≤ |t| := by
  rcases clampM_cases hM t with h | ⟨h1, h2⟩
  · rw [h]
  · rw [← sq_le_sq, h1]; exact h2

/-- `φ_c(y) = y log y - y log c - y + c`. -/
noncomputable def phiC (c y : ℝ) : ℝ := y * Real.log y - y * Real.log c - y + c

theorem phiC_le_of_le {c K y : ℝ} (hc : 0 < c) (hcK : c ≤ K) (hKy : K ≤ y) :
    phiC c K ≤ phiC c y := by
  have hK : 0 < K := hc.trans_le hcK
  have hg := xlogx_sub_le y K (hK.le.trans hKy) hK
  have hl : Real.log c ≤ Real.log K := Real.log_le_log hc hcK
  have : 0 ≤ (y - K) * (Real.log K - Real.log c) :=
    mul_nonneg (by linarith) (by linarith)
  unfold phiC
  nlinarith

theorem phiC_clampM_le {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hcM : c ≤ M ^ 2) (t : ℝ) :
    phiC c (clampM M t ^ 2) ≤ phiC c (t ^ 2) := by
  rcases clampM_cases hM t with h | ⟨h1, h2⟩
  · rw [h]
  · rw [h1]; exact phiC_le_of_le hc hcM h2

section Rothaus

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem entR_le_integral_phiC {G : Ω → ℝ} (hG0 : ∀ x, 0 ≤ G x) (hGi : Integrable G μ)
    (hGl : Integrable (fun x => G x * Real.log (G x)) μ) {c : ℝ} (hc : 0 < c) :
    entR μ G ≤ ∫ x, phiC c (G x) ∂μ := by
  have e1 : Integrable (fun x => G x * Real.log (G x) - G x * Real.log c) μ :=
    hGl.sub (hGi.mul_const _)
  have e2 : Integrable (fun x => G x * Real.log (G x) - G x * Real.log c - G x) μ := e1.sub hGi
  have h : ∫ x, phiC c (G x) ∂μ = ∫ x, G x * Real.log (G x) ∂μ -
      (∫ x, G x ∂μ) * Real.log c - ∫ x, G x ∂μ + c := by
    simp only [phiC]
    rw [integral_add e2 (integrable_const c), integral_sub e1 hGi,
      integral_sub hGl (hGi.mul_const _), integral_mul_const, integral_const]
    simp
  rw [h, entR]
  have := xlogx_sub_le (∫ x, G x ∂μ) c (integral_nonneg hG0) hc
  linarith

theorem entropyExt_const_eq_zero (c : ℝ≥0) (hFm : AEMeasurable (fun _ : Ω => c) μ) :
    entropyExt μ (fun _ => c) hFm = 0 := by
  rw [Ext.entropyExt_of_integrable μ _ hFm (integrable_const _)]
  simp

theorem rothaus_of_measurable {f : Ω → ℝ} (hfm : Measurable f) (hf : MemLp f 2 μ) :
    entropyExt μ (fun x => (f x ^ 2).toNNReal) (hfm.pow_const 2).real_toNNReal.aemeasurable ≤
      entropyExt μ (fun x => ((f x - ∫ y, f y ∂μ) ^ 2).toNNReal)
        ((hfm.sub_const _).pow_const 2).real_toNNReal.aemeasurable + 2 * evariance f μ := by
  set a := ∫ y, f y ∂μ with ha
  set z : Ω → ℝ := fun x => f x - a with hzdef
  have hzm : Measurable z := hfm.sub_const a
  have hzL : MemLp z 2 μ := hf.sub (memLp_const a)
  have hz2 : Integrable (fun x => z x ^ 2) μ := hzL.integrable_sq
  have hz1 : Integrable z μ := hzL.integrable one_le_two
  set σ2 := ∫ x, z x ^ 2 ∂μ with hσ2
  have hσ0 : 0 ≤ σ2 := integral_nonneg fun x => sq_nonneg _
  have hvar : evariance f μ = ENNReal.ofReal σ2 := by
    rw [← ofReal_variance hf, variance_eq_integral hfm.aemeasurable]
  set Ez := entropyExt μ (fun x => (z x ^ 2).toNNReal)
    ((hfm.sub_const _).pow_const 2).real_toNNReal.aemeasurable with hEz
  by_cases htop : Ez = ⊤
  · rw [htop, top_add]; exact le_top
  have hc2 : ∀ x, ((z x ^ 2).toNNReal : ℝ) = z x ^ 2 := fun x => Real.coe_toNNReal _ (sq_nonneg _)
  have hzl : Integrable (fun x => z x ^ 2 * Real.log (z x ^ 2)) μ := by
    by_contra hni
    exact htop ((entropyExt_eq_top_iff μ _ _).2 (by simpa only [hc2] using hni))
  have hEval : Ez.toReal = ∫ x, z x ^ 2 * Real.log (z x ^ 2) ∂μ - σ2 * Real.log σ2 := by
    rw [hEz, entropyExt_toReal_of_integrable μ _ _ (by simpa only [hc2] using hzl)]
    simp only [hc2, ← hσ2]
  have hfa : ∀ x, f x = a + z x := fun x => by simp [hzdef]
  have hfsq : ∀ x, ((f x ^ 2).toNNReal : ℝ) = (a + z x) ^ 2 := fun x => by
    rw [Real.coe_toNNReal _ (sq_nonneg _), hfa]
  -- degenerate case
  rcases hσ0.eq_or_lt with hσz | hσp
  · have hae : (fun x => z x ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hz2).1 hσz.symm
    have hae' : (fun x => (f x ^ 2).toNNReal) =ᵐ[μ] fun _ => (a ^ 2).toNNReal := by
      filter_upwards [hae] with x hx
      have hx0 : z x = 0 := by simpa using hx
      rw [hfa x, hx0, add_zero]
    rw [Ext.entropyExt_congr_ae μ _ _ _ aemeasurable_const hae', entropyExt_const_eq_zero]
    exact zero_le
  -- truncations
  set M : ℕ → ℝ := fun n => (n : ℝ) + 1 + Real.sqrt σ2 with hM
  have hM0 : ∀ n, 0 ≤ M n := fun n => by positivity
  have hσM : ∀ n, σ2 ≤ M n ^ 2 := fun n => by
    have h1 : Real.sqrt σ2 ≤ M n := by simp only [hM]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    calc σ2 = Real.sqrt σ2 ^ 2 := (Real.sq_sqrt hσ0).symm
      _ ≤ M n ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  set zn : ℕ → Ω → ℝ := fun n x => clampM (M n) (z x) with hzn
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδ
  have hδp : ∀ n, 0 < δ n := fun n => by positivity
  set Fn : ℕ → Ω → ℝ := fun n x => (a + zn n x) ^ 2 + δ n ^ 2 with hFn
  have hznm : ∀ n, Measurable (zn n) := fun n =>
    measurable_const.max (hzm.min measurable_const)
  have hznb : ∀ n x, |zn n x| ≤ M n := fun n x => abs_clampM_le_M (hM0 n) _
  have hFnm : ∀ n, Measurable (Fn n) := fun n =>
    ((measurable_const.add (hznm n)).pow_const 2).add_const _
  have hFn0 : ∀ n x, 0 ≤ Fn n x := fun n x => by positivity
  have hFnK : ∀ n x, Fn n x ≤ (|a| + M n) ^ 2 + δ n ^ 2 := fun n x => by
    have h1 : |a + zn n x| ≤ |a| + M n := (abs_add_le _ _).trans (by linarith [hznb n x])
    have h2 : (a + zn n x) ^ 2 ≤ (|a| + M n) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    simp only [hFn]; linarith
  -- the bound for each `n`
  have hbound : ∀ n, entR μ (Fn n) ≤ Ez.toReal + 2 * σ2 := by
    intro n
    have hb := entR_sq_add_le (μ := μ) (hznm n) (hznb n) a (hδp n)
    have hzn2i : Integrable (fun x => zn n x ^ 2) μ :=
      integrable_comp_of_bounded (Φ := fun t => t ^ 2) (by fun_prop) (hznm n) (hznb n)
    have hzn2l : Integrable (fun x => zn n x ^ 2 * Real.log (zn n x ^ 2)) μ :=
      integrable_comp_of_bounded (Φ := fun t => t ^ 2 * Real.log (t ^ 2))
        (by fun_prop) (hznm n) (hznb n)
    have h1 := entR_le_integral_phiC (μ := μ) (G := fun x => zn n x ^ 2)
      (fun x => sq_nonneg _) hzn2i hzn2l hσp
    have hphi_z : Integrable (fun x => phiC σ2 (z x ^ 2)) μ := by
      have e1 : Integrable (fun x => z x ^ 2 * Real.log (z x ^ 2) - z x ^ 2 * Real.log σ2) μ :=
        hzl.sub (hz2.mul_const _)
      exact (e1.sub hz2).add (integrable_const σ2)
    have hphi_zn : Integrable (fun x => phiC σ2 (zn n x ^ 2)) μ :=
      integrable_comp_of_bounded (Φ := fun t => phiC σ2 (t ^ 2))
        (by unfold phiC; fun_prop) (hznm n) (hznb n)
    have h2 : ∫ x, phiC σ2 (zn n x ^ 2) ∂μ ≤ ∫ x, phiC σ2 (z x ^ 2) ∂μ :=
      integral_mono hphi_zn hphi_z fun x => phiC_clampM_le hσp (hM0 n) (hσM n) _
    have h3 : ∫ x, phiC σ2 (z x ^ 2) ∂μ = Ez.toReal := by
      rw [hEval]
      have e1 : Integrable (fun x => z x ^ 2 * Real.log (z x ^ 2) - z x ^ 2 * Real.log σ2) μ :=
        hzl.sub (hz2.mul_const _)
      have e2 : Integrable (fun x => z x ^ 2 * Real.log (z x ^ 2) - z x ^ 2 * Real.log σ2 -
          z x ^ 2) μ := e1.sub hz2
      simp only [phiC]
      rw [integral_add e2 (integrable_const σ2), integral_sub e1 hz2,
        integral_sub hzl (hz2.mul_const _), integral_mul_const, integral_const, ← hσ2]
      simp
    have h4 : ∫ x, zn n x ^ 2 ∂μ ≤ σ2 :=
      integral_mono hzn2i hz2 fun x => by
        simp only [hzn]
        rw [← sq_abs, ← sq_abs (z x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampM_le (hM0 n) _) 2
    have hFe : Fn n = fun x => (a + zn n x) ^ 2 + δ n ^ 2 := rfl
    rw [hFe]
    linarith
  -- each entropy is bounded
  have hEntn : ∀ n, entropyExt μ (fun x => (Fn n x).toNNReal)
      (hFnm n).real_toNNReal.aemeasurable ≤ ENNReal.ofReal (Ez.toReal + 2 * σ2) := fun n => by
    rw [entropyExt_eq_ofReal_entR μ (Fn n) (hFnm n) (hFn0 n) (hFnK n)]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  -- `L¹` convergence of `Fn n` to `f²`
  have hFi : Integrable (fun x => (((f x ^ 2).toNNReal : ℝ≥0) : ℝ)) μ := by
    simp only [Real.coe_toNNReal _ (sq_nonneg _)]
    exact hf.integrable_sq
  have hFni : ∀ n, Integrable (fun x => (((Fn n x).toNNReal : ℝ≥0) : ℝ)) μ := fun n => by
    simp only [Real.coe_toNNReal _ (hFn0 n _)]
    exact integrable_of_bdd_meas (hFnm n) (C := (|a| + M n) ^ 2 + δ n ^ 2) fun x => by
      rw [abs_of_nonneg (hFn0 n x)]; exact hFnK n x
  have hconv : Tendsto (fun n => ∫ x, |(((Fn n x).toNNReal : ℝ≥0) : ℝ) -
      (((f x ^ 2).toNNReal : ℝ≥0) : ℝ)| ∂μ) atTop (𝓝 0) := by
    simp only [Real.coe_toNNReal _ (hFn0 _ _), hfsq]
    have hbnd : Integrable (fun x => 4 * |a| * |z x| + 4 * z x ^ 2 + 1) μ :=
      ((hz1.abs.const_mul _).add (hz2.const_mul _)).add (integrable_const 1)
    have h := tendsto_integral_of_dominated_convergence
      (μ := μ) (F := fun n x => |Fn n x - (a + z x) ^ 2|) (f := fun _ => (0 : ℝ))
      (fun x => 4 * |a| * |z x| + 4 * z x ^ 2 + 1)
      (fun n => ((((hFnm n).sub ((measurable_const.add hzm).pow_const 2)).abs)).aestronglyMeasurable)
      hbnd (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · simpa using h
    · -- domination
      rw [Real.norm_eq_abs, abs_abs]
      have hzz := abs_clampM_le (hM0 n) (z x)
      have hd1 : δ n ^ 2 ≤ 1 := by
        have : δ n ≤ 1 := by
          simp only [hδ]
          rw [div_le_one (by positivity)]
          linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
        nlinarith [hδp n]
      have heq : Fn n x - (a + z x) ^ 2 = (zn n x - z x) * (2 * a + zn n x + z x) + δ n ^ 2 := by
        simp only [hFn]; ring
      rw [heq]
      have hA : |zn n x - z x| ≤ 2 * |z x| := by
        have := abs_sub (zn n x) (z x)
        simp only [hzn] at this ⊢
        linarith
      have hB : |2 * a + zn n x + z x| ≤ 2 * |a| + 2 * |z x| := by
        have h1 := abs_add_le (2 * a + zn n x) (z x)
        have h2 := abs_add_le (2 * a) (zn n x)
        have h3 : |2 * a| = 2 * |a| := by rw [abs_mul]; norm_num
        simp only [hzn] at h1 h2 ⊢
        linarith
      calc |(zn n x - z x) * (2 * a + zn n x + z x) + δ n ^ 2|
          ≤ |zn n x - z x| * |2 * a + zn n x + z x| + δ n ^ 2 := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_of_nonneg (sq_nonneg (δ n))]
        _ ≤ (2 * |z x|) * (2 * |a| + 2 * |z x|) + 1 :=
            add_le_add (mul_le_mul hA hB (abs_nonneg _) (by positivity)) hd1
        _ = 4 * |a| * |z x| + 4 * z x ^ 2 + 1 := by rw [mul_add, ← sq_abs (z x)]; ring
    · -- pointwise limit
      obtain ⟨N, hN⟩ := exists_nat_ge |z x|
      have hev : (fun n => |Fn n x - (a + z x) ^ 2|) =ᶠ[atTop] fun n => δ n ^ 2 := by
        filter_upwards [eventually_ge_atTop N] with n hn
        have hle : |z x| ≤ M n := by
          simp only [hM]
          have : (N : ℝ) ≤ n := by exact_mod_cast hn
          linarith [Real.sqrt_nonneg σ2]
        simp only [hFn, hzn, clampM_of_abs_le hle, add_sub_cancel_left]
        exact abs_of_nonneg (sq_nonneg _)
      have hδlim : Tendsto (fun n => δ n ^ 2) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
        simpa [hδ] using this
      exact hδlim.congr' hev.symm
  have hlsc := Ext.entropyExt_le_liminf (μ := μ) (fun n x => (Fn n x).toNNReal)
    (fun n => (hFnm n).real_toNNReal.aemeasurable) (fun x => (f x ^ 2).toNNReal)
    (hfm.pow_const 2).real_toNNReal.aemeasurable hFi hFni hconv
  refine hlsc.trans ((liminf_le_of_frequently_le' (Frequently.of_forall hEntn)).trans ?_)
  rw [hvar, ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal htop,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

theorem rothaus {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    entropyExt μ (fun x => (f x ^ 2).toNNReal)
        (hf.aestronglyMeasurable.aemeasurable.pow_const 2).real_toNNReal ≤
      entropyExt μ (fun x => ((f x - ∫ y, f y ∂μ) ^ 2).toNNReal)
        ((hf.aestronglyMeasurable.aemeasurable.sub_const _).pow_const 2).real_toNNReal +
      2 * evariance f μ := by
  set g := hf.aestronglyMeasurable.aemeasurable.mk f with hg
  have hgm : Measurable g := hf.aestronglyMeasurable.aemeasurable.measurable_mk
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hgL : MemLp g 2 μ := hf.ae_eq hfg
  have hint : ∫ y, f y ∂μ = ∫ y, g y ∂μ := integral_congr_ae hfg
  have h1 : entropyExt μ (fun x => (f x ^ 2).toNNReal)
      (hf.aestronglyMeasurable.aemeasurable.pow_const 2).real_toNNReal =
      entropyExt μ (fun x => (g x ^ 2).toNNReal) (hgm.pow_const 2).real_toNNReal.aemeasurable :=
    Ext.entropyExt_congr_ae μ _ _ _ _ (hfg.mono fun x hx => by simp only [hx])
  have h2 : entropyExt μ (fun x => ((f x - ∫ y, f y ∂μ) ^ 2).toNNReal)
      ((hf.aestronglyMeasurable.aemeasurable.sub_const _).pow_const 2).real_toNNReal =
      entropyExt μ (fun x => ((g x - ∫ y, g y ∂μ) ^ 2).toNNReal)
        ((hgm.sub_const _).pow_const 2).real_toNNReal.aemeasurable :=
    Ext.entropyExt_congr_ae μ _ _ _ _ (hfg.mono fun x hx => by simp only [hx, hint])
  have h3 : evariance f μ = evariance g μ := by
    unfold evariance
    rw [hint]
    exact lintegral_congr_ae (hfg.mono fun x hx => by simp only [hx])
  rw [h1, h2, h3]
  exact rothaus_of_measurable hgm hgL

end Rothaus

end UniformLSI.Lib.GroundState

end
