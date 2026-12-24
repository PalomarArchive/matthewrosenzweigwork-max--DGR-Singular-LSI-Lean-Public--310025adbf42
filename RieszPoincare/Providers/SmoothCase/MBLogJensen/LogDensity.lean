module

public import RieszPoincare.Providers.SmoothCase.MBLogJensen.Poincare
public import RieszPoincare.Providers.SmoothCase.MBLogJensen.Jensen

@[expose] public section

set_option autoImplicit false

/-!
# `eq:macrobnd#log-density-H1` (L807–L837)

`LogDensityH1Stmt`: if `∇ρ = ρ b` with `b = F - β∇g * ρ`, `|F| ≤ L_b`, `ρ` a probability density
in `L²` and `∇g * ρ ∈ L²`, then `ρ > 0` a.e., `log ρ ∈ L²`, `∇ log ρ = b` and
`∇(log ρ + β g * ρ) = F`.

Route (as in the source): `u_δ = log(ρ + δ)` has `∇u_δ = ρ b / (ρ + δ)` (`ChainRule`), so by the
torus Poincaré inequality (`Poincare`) `‖u_δ - ū_δ‖₂² ≤ (4π²)⁻¹ ‖b‖₂²`; the means are bounded
using the set `{ρ ≥ 1/2}` of positive measure, so `u_δ` is bounded in `L²` uniformly in
`δ ∈ (0, 1]`.  Hence `{ρ = 0}` is null, `log ρ ∈ L²` (Fatou), and dominated convergence gives
`∇ log ρ = b`; the last clause is linearity.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff RealInnerProductSpace Real

namespace RieszPoincare.Providers.SmoothCase.MBLogJensen

open RieszPoincareDraft RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusKernel
open RieszPoincare.Providers.SmoothCase.Macro RieszPoincare.Providers.SmoothCase.MacroBnd

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

lemma abs_log_add_le_of_pos {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    |Real.log (r + δ)| ≤ |Real.log r| + r + 1 := by
  have h1 : Real.log r ≤ Real.log (r + δ) := Real.log_le_log hr (by linarith)
  have h2 : Real.log (r + δ) ≤ r + δ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  rw [abs_le]
  constructor
  · have := neg_abs_le (Real.log r); linarith
  · have := abs_nonneg (Real.log r); linarith

/-- **Uniform `L²` bound** for `log(ρ + δ)`, `δ ∈ (0, 1]`. -/
theorem log_add_L2_bound {ρ : UnitAddTorus (Fin d) → ℝ} {b : UnitAddTorus (Fin d) → E d}
    (hρm : Measurable ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∫ x, ρ x = 1) (hρ2 : MemLp ρ 2)
    (hb2 : MemLp b 2) (hW : HasWeakGrad ρ (fun x => ρ x • b x)) :
    ∃ K, ∀ δ, 0 < δ → δ ≤ 1 →
      MemLp (fun x => Real.log (ρ x + δ)) 2 ∧ ∫ x, Real.log (ρ x + δ) ^ 2 ≤ K := by
  haveI := torus_volume_isProbability d
  have hρi : Integrable ρ := hρ2.integrable one_le_two
  have hbn2 : Integrable fun x => ‖b x‖ ^ 2 :=
    (memLp_two_iff_integrable_sq hb2.norm.aestronglyMeasurable).1 hb2.norm
  set A := (4 * π ^ 2)⁻¹ * ∫ x, ‖b x‖ ^ 2 with hA
  have hA0 : 0 ≤ A := mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
  set Eh : Set (UnitAddTorus (Fin d)) := {x | (1 / 2 : ℝ) ≤ ρ x} with hEh
  have hEm : MeasurableSet Eh := measurableSet_le measurable_const hρm
  have hκ : 0 < volume.real Eh := by
    by_contra hneg
    have h0 : volume Eh = 0 := by
      have h' : (volume Eh).toReal = 0 := le_antisymm (not_lt.mp hneg) ENNReal.toReal_nonneg
      rcases ENNReal.toReal_eq_zero_iff _ |>.mp h' with h | h
      · exact h
      · exact absurd h (measure_ne_top _ _)
    have hae : ∀ᵐ x, ρ x ≤ 1 / 2 := by
      rw [ae_iff]
      refine measure_mono_null (fun x hx => ?_) h0
      simp only [mem_setOf_eq, not_le] at hx
      exact hx.le
    have := integral_mono_ae hρi (integrable_const (1 / 2 : ℝ)) hae
    simp at this
    linarith
  set κ := volume.real Eh with hκdef
  set L0 := Real.log (1 / 2) with hL0
  set mlow := L0 - max 1 (A / κ) with hmlow
  set M := max 1 |mlow| with hM
  refine ⟨2 * A + 2 * M ^ 2, fun δ hδ hδ1 => ?_⟩
  set u : UnitAddTorus (Fin d) → ℝ := fun x => Real.log (ρ x + δ) with hu
  have hum : Measurable u := (hρm.add_const δ).log
  have hu2 : MemLp u 2 := by
    refine (hρ2.add (memLp_const (|Real.log δ| + δ))).of_le hum.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity [hρ0 x])]
    have := abs_log_add_le (hρ0 x) hδ
    linarith
  refine ⟨hu2, ?_⟩
  have hWu := hasWeakGrad_log_add hρm hρ0 hW hδ
  set w : UnitAddTorus (Fin d) → E d := fun x => (ρ x + δ)⁻¹ • (ρ x • b x) with hw
  have hwb : ∀ x, ‖w x‖ ≤ ‖b x‖ := fun x => by
    have hpos : 0 < ρ x + δ := by linarith [hρ0 x]
    simp only [hw, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ0 x),
      abs_of_pos (inv_pos.mpr hpos)]
    rw [← mul_assoc]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [inv_mul_le_iff₀ hpos]
    linarith
  have hw2 : MemLp w 2 := hb2.of_le hWu.2.1.aestronglyMeasurable (ae_of_all _ hwb)
  have hP := poincare_torus hu2 hw2 hWu
  have hPA : ∫ x, (u x - ∫ y, u y) ^ 2 ≤ A := by
    refine hP.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) hbn2
      (ae_of_all _ fun x => pow_le_pow_left₀ (norm_nonneg _) (hwb x) 2)
  set m := ∫ y, u y with hm
  have hui : Integrable u := hu2.integrable one_le_two
  have hu2i : Integrable fun x => u x ^ 2 := (memLp_two_iff_integrable_sq hu2.aestronglyMeasurable).1 hu2
  have hd2 : MemLp (fun x => u x - m) 2 := hu2.sub (memLp_const m)
  have hd2i : Integrable fun x => (u x - m) ^ 2 := (memLp_two_iff_integrable_sq hd2.aestronglyMeasurable).1 hd2
  have hmup : m ≤ 1 := by
    refine (integral_mono hui hρi fun x => ?_).trans hρ1.le
    have := Real.log_le_sub_one_of_pos (show 0 < ρ x + δ by linarith [hρ0 x])
    simp only [hu]
    linarith
  have hmlo : mlow ≤ m := by
    by_contra hlt
    push_neg at hlt
    set t := L0 - m with ht
    have htt : max 1 (A / κ) < t := by rw [hmlow] at hlt; linarith
    have ht1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) htt
    have htA : A / κ < t := lt_of_le_of_lt (le_max_right _ _) htt
    have hind : ∀ x, Eh.indicator (fun _ => t ^ 2) x ≤ (u x - m) ^ 2 := fun x => by
      by_cases hx : x ∈ Eh
      · rw [Set.indicator_of_mem hx]
        have hx' : (1 / 2 : ℝ) ≤ ρ x := hx
        have h1 : L0 ≤ u x := Real.log_le_log (by norm_num) (by linarith)
        have h2 : t ≤ u x - m := by rw [ht]; linarith
        nlinarith
      · rw [Set.indicator_of_notMem hx]; positivity
    have hle := integral_mono ((integrable_const _).indicator hEm) hd2i hind
    rw [integral_indicator_const _ hEm, smul_eq_mul] at hle
    have h3 : A < κ * t := by rw [div_lt_iff₀ hκ] at htA; linarith
    have h4 : κ * t ≤ κ * t ^ 2 := by nlinarith
    linarith
  have hmM : m ^ 2 ≤ M ^ 2 := by
    have h1 : |m| ≤ M := by
      rw [abs_le]
      constructor
      · have := neg_abs_le mlow
        have := le_max_right 1 |mlow|
        linarith
      · have := le_max_left 1 |mlow|; linarith
    have := sq_abs m
    nlinarith [abs_nonneg m]
  have hpt : ∀ x, u x ^ 2 ≤ 2 * (u x - m) ^ 2 + 2 * m ^ 2 := fun x => by
    nlinarith [sq_nonneg (u x - 2 * m)]
  calc ∫ x, Real.log (ρ x + δ) ^ 2 = ∫ x, u x ^ 2 := rfl
    _ ≤ ∫ x, (2 * (u x - m) ^ 2 + 2 * m ^ 2) :=
        integral_mono hu2i ((hd2i.const_mul 2).add (integrable_const _)) hpt
    _ = 2 * (∫ x, (u x - m) ^ 2) + 2 * m ^ 2 := by
        rw [integral_add (hd2i.const_mul 2) (integrable_const _), integral_const_mul,
          integral_const]
        simp
    _ ≤ 2 * A + 2 * M ^ 2 := by linarith

/-- **`eq:macrobnd#log-density-H1`** (L807–L837). -/
theorem logDensityH1 : LogDensityH1Stmt := by
  intro d hd s a hs hsd ha μ ρ G F β Lb hβ hLb hden hρ2 hG2 hWg hFm hFb hWρ
  haveI := torus_volume_isProbability d
  have hρm : Measurable ρ := hden.1
  have hρ0 : ∀ x, 0 ≤ ρ x := hden.2.1
  have hρ1 := integral_density_eq_one hden
  have hρi : Integrable ρ := hρ2.integrable one_le_two
  have hF2 : MemLp F 2 := MemLp.of_bound hFm.aestronglyMeasurable Lb (ae_of_all _ hFb)
  have hFi : Integrable F := hF2.integrable one_le_two
  have hGi : Integrable G := hG2.integrable one_le_two
  set b : UnitAddTorus (Fin d) → E d := fun x => F x - β • G x with hb
  have hb2 : MemLp b 2 := hF2.sub (hG2.const_smul β)
  have hbi : Integrable b := hb2.integrable one_le_two
  obtain ⟨K, hK⟩ := log_add_L2_bound hρm hρ0 hρ1 hρ2 hb2 hWρ
  have hK0 : 0 ≤ K := (integral_nonneg fun _ => sq_nonneg _).trans (hK 1 one_pos le_rfl).2
  -- positivity a.e.
  have hpos : ∀ᵐ x, 0 < ρ x := by
    set Z : Set (UnitAddTorus (Fin d)) := {x | ρ x = 0} with hZ
    have hZm : MeasurableSet Z := measurableSet_eq_fun hρm measurable_const
    have hZ0 : volume Z = 0 := by
      by_contra hne
      have hz : 0 < volume.real Z := ENNReal.toReal_pos hne (measure_ne_top _ _)
      set R := K / volume.real Z + 1 with hR
      have hR1 : 1 ≤ R := by have := div_nonneg hK0 hz.le; linarith
      set δ := Real.exp (-R) with hδ
      have hδ0 : 0 < δ := Real.exp_pos _
      have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      obtain ⟨hm2, hKδ⟩ := hK δ hδ0 hδ1
      have hind : ∀ x, Z.indicator (fun _ => R ^ 2) x ≤ Real.log (ρ x + δ) ^ 2 := fun x => by
        by_cases hx : x ∈ Z
        · rw [Set.indicator_of_mem hx]
          have : ρ x = 0 := hx
          rw [this, zero_add, hδ, Real.log_exp, neg_sq]
        · rw [Set.indicator_of_notMem hx]; positivity
      have hle := integral_mono ((integrable_const _).indicator hZm)
        ((memLp_two_iff_integrable_sq hm2.aestronglyMeasurable).1 hm2) hind
      rw [integral_indicator_const _ hZm, smul_eq_mul] at hle
      have h1 : K < volume.real Z * R := by
        rw [hR, mul_add, mul_one, mul_div_cancel₀ K hz.ne']; linarith
      have h2 : volume.real Z * R ≤ volume.real Z * R ^ 2 := by nlinarith
      linarith
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hZ0
    simp only [mem_setOf_eq, not_lt] at hx
    exact le_antisymm hx (hρ0 x)
  -- the sequence `δ_n = 1/(n+1)`
  set δn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδn
  have hδn0 : ∀ n, 0 < δn n := fun n => by positivity
  have hδn1 : ∀ n, δn n ≤ 1 := fun n => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hδnt : Tendsto δn atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : ∀ᵐ x, Tendsto (fun n => Real.log (ρ x + δn n)) atTop (𝓝 (Real.log (ρ x))) := by
    filter_upwards [hpos] with x hx
    have h1 : Tendsto (fun n => ρ x + δn n) atTop (𝓝 (ρ x)) := by
      simpa using (tendsto_const_nhds (x := ρ x)).add hδnt
    exact ((Real.continuousAt_log hx.ne').tendsto).comp h1
  -- `log ρ ∈ L²` by Fatou
  have hlogm : Measurable fun x => Real.log (ρ x) := hρm.log
  have hlin : ∫⁻ x, ENNReal.ofReal (Real.log (ρ x) ^ 2) ≤ ENNReal.ofReal K := by
    calc ∫⁻ x, ENNReal.ofReal (Real.log (ρ x) ^ 2)
        = ∫⁻ x, liminf (fun n => ENNReal.ofReal (Real.log (ρ x + δn n) ^ 2)) atTop := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlim] with x hx
          exact (((ENNReal.continuous_ofReal.tendsto _).comp (hx.pow 2)).liminf_eq).symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (Real.log (ρ x + δn n) ^ 2)) atTop :=
          lintegral_liminf_le fun n => (((hρm.add_const _).log).pow_const 2).ennreal_ofReal
      _ ≤ ENNReal.ofReal K := by
          refine Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
          obtain ⟨hm2, hKn⟩ := hK _ (hδn0 n) (hδn1 n)
          rw [← ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq hm2.aestronglyMeasurable).1 hm2)
            (ae_of_all _ fun _ => sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hKn
  have hlog2 : MemLp (fun x => Real.log (ρ x)) 2 := by
    rw [memLp_two_iff_integrable_sq hlogm.aestronglyMeasurable]
    refine ⟨(hlogm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
    exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
  have hlogi : Integrable fun x => Real.log (ρ x) := hlog2.integrable one_le_two
  -- `∇ log ρ = b`
  have hWlog : HasWeakGrad (fun x => Real.log (ρ x)) b := by
    refine ⟨hlogi, hbi, fun v hv => ?_⟩
    obtain ⟨hvm, hdm, ⟨Cv, hCv⟩, ⟨Cd, hCd⟩⟩ := smoothField_bounds hv
    have hCd0 : 0 ≤ Cd := (abs_nonneg _).trans (hCd 0)
    have hWn := fun n => hasWeakGrad_log_add hρm hρ0 hWρ (hδn0 n)
    have hL : Tendsto (fun n => ∫ x, Real.log (ρ x + δn n) * torusDiv v x) atTop
        (𝓝 (∫ x, Real.log (ρ x) * torusDiv v x)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x => (|Real.log (ρ x)| + ρ x + 1) * Cd)
        (fun n => (((hρm.add_const _).log).mul hdm).aestronglyMeasurable)
        (((hlogi.abs.add hρi).add (integrable_const 1)).mul_const Cd)
        (fun n => ?_) ?_
      · filter_upwards [hpos] with x hx
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul (abs_log_add_le_of_pos hx (hδn0 n) (hδn1 n)) (hCd x) (abs_nonneg _)
          (by positivity)
      · filter_upwards [hlim] with x hx
        exact hx.mul_const _
    have hR : Tendsto (fun n => ∫ x, ⟪(ρ x + δn n)⁻¹ • (ρ x • b x), v x⟫) atTop
        (𝓝 (∫ x, ⟪b x, v x⟫)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖b x‖ * Cv)
        (fun n => (hWn n).2.1.aestronglyMeasurable.inner hvm.aestronglyMeasurable)
        (hbi.norm.mul_const Cv) (fun n => ae_of_all _ fun x => ?_) ?_
      · have hpos' : 0 < ρ x + δn n := by linarith [hρ0 x, hδn0 n]
        refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ (hCv x) (norm_nonneg _)
          (norm_nonneg _))
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ0 x),
          abs_of_pos (inv_pos.mpr hpos')]
        rw [← mul_assoc]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        rw [inv_mul_le_iff₀ hpos']
        linarith [hδn0 n]
      · filter_upwards [hpos] with x hx
        have h1 : Tendsto (fun n => ρ x + δn n) atTop (𝓝 (ρ x)) := by
          simpa using (tendsto_const_nhds (x := ρ x)).add hδnt
        have h2 : Tendsto (fun n => (ρ x + δn n)⁻¹ * ρ x) atTop (𝓝 1) := by
          have := (h1.inv₀ hx.ne').mul_const (ρ x)
          rwa [inv_mul_cancel₀ hx.ne'] at this
        have h3 := Filter.Tendsto.inner (𝕜 := ℝ) (h2.smul_const (b x))
          (tendsto_const_nhds (x := v x))
        simp only [one_smul] at h3
        refine h3.congr fun n => ?_
        rw [smul_smul]
    have hAB : ∫ x, Real.log (ρ x) * torusDiv v x = -∫ x, ⟪b x, v x⟫ := by
      have hL' : Tendsto (fun n => -∫ x, ⟪(ρ x + δn n)⁻¹ • (ρ x • b x), v x⟫) atTop
          (𝓝 (∫ x, Real.log (ρ x) * torusDiv v x)) := by
        refine hL.congr fun n => ?_
        exact (hWn n).2.2 v hv
      exact tendsto_nhds_unique hL' hR.neg
    exact hAB
  refine ⟨hpos, hlog2, hWlog, ?_⟩
  -- `∇(log ρ + β g * ρ) = F`
  refine ⟨hlogi.add (hWg.1.const_mul β), hFi, fun v hv => ?_⟩
  obtain ⟨hvm, hdm, ⟨Cv, hCv⟩, ⟨Cd, hCd⟩⟩ := smoothField_bounds hv
  have hdb : ∀ᵐ x, ‖torusDiv v x‖ ≤ Cd := ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hCd x
  have i1 : Integrable fun x => Real.log (ρ x) * torusDiv v x :=
    hlogi.mul_bdd hdm.aestronglyMeasurable hdb
  have i2 : Integrable fun x => BackgroundPotential (RieszKernel d s a 0) ρ x * torusDiv v x :=
    hWg.1.mul_bdd hdm.aestronglyMeasurable hdb
  have hinI : ∀ {W : UnitAddTorus (Fin d) → E d}, Integrable W →
      Integrable fun t => ⟪W t, v t⟫ := fun {W} hWi =>
    Integrable.mono' (hWi.norm.mul_const Cv)
      (hWi.aestronglyMeasurable.inner hvm.aestronglyMeasurable)
      (ae_of_all _ fun t => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hCv t) (norm_nonneg _)))
  have h1 : ∫ x, Real.log (ρ x) * torusDiv v x = -∫ x, ⟪b x, v x⟫ := hWlog.2.2 v hv
  have h2 : ∫ x, BackgroundPotential (RieszKernel d s a 0) ρ x * torusDiv v x =
      -∫ x, ⟪G x, v x⟫ := hWg.2.2 v hv
  have e1 : ∫ x, (Real.log (ρ x) + β * BackgroundPotential (RieszKernel d s a 0) ρ x) *
      torusDiv v x = (∫ x, Real.log (ρ x) * torusDiv v x) +
        β * ∫ x, BackgroundPotential (RieszKernel d s a 0) ρ x * torusDiv v x := by
    rw [← integral_const_mul, ← integral_add i1 (i2.const_mul β)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    ring
  have e2 : ∫ x, ⟪b x, v x⟫ = (∫ x, ⟪F x, v x⟫) - β * ∫ x, ⟪G x, v x⟫ := by
    rw [← integral_const_mul, ← integral_sub (hinI hFi) ((hinI hGi).const_mul β)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hb, inner_sub_left, real_inner_smul_left]
  rw [e1, h1, h2, e2]
  ring

end RieszPoincare.Providers.SmoothCase.MBLogJensen
