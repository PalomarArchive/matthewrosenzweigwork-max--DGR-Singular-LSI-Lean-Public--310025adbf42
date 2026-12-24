module

public import Mathlib
public import UniformLSI.Lib.PosSplit.ShortProfile
public import UniformLSI.Lib.PosSplit.ProfileProps

/-!
# (2.6): `h * h ≤ D a_h h` for the short kernel

For `h = 1 - e^{-b S_{R,ε}}`, the profile comparability `S(z) ≤ λ S(x)` for `|z| ≥ |x|/2` gives
`h(z) ≤ λ h(x)`, hence `h(u) h(x-u) ≤ λ h(x) (h(u) + h(x-u))` and `h * h ≤ 2 λ a_h h` a.e.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.PosSplit

open UniformLSI UniformLSI.Lib.Kernel UniformLSI.Lib.Port UniformLSI.Lib.SmallStrength

noncomputable section

variable {d : ℕ} {s a : ℝ} {p : ℕ}

/-- comparability of the short kernel at comparable distances. -/
theorem short_comp (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a) (hp : ((d : ℝ) - s) / 2 < p) :
    ∃ lam : ℝ, 1 ≤ lam ∧ ∀ R : ℝ, 0 < R → R ≤ 1 / 16 → ∀ ε : ℝ≥0, (ε : ℝ) ≤ R ^ 2 →
      ∀ x z : Torus d, x ≠ 0 → torusDist x ≤ 2 * torusDist z →
        shortKernel d s a p R ε z ≤ lam * shortKernel d s a p R ε x := by
  obtain ⟨c, C, hc, hcC, hprof⟩ := short_profile_aux (d := d) (p := p) hs hsd ha hp
  set K : ℝ := 4 ^ (s / 2) * 4 ^ p with hK
  have hK1 : 1 ≤ K := by
    have h1 : (1 : ℝ) ≤ 4 ^ (s / 2) := Real.one_le_rpow (by norm_num) (by linarith)
    have h2 : (1 : ℝ) ≤ 4 ^ p := one_le_pow₀ (by norm_num)
    rw [hK]; nlinarith
  have hC0 : 0 < C := lt_of_lt_of_le hc hcC
  refine ⟨C * K / c, ?_, ?_⟩
  · rw [le_div_iff₀ hc]
    nlinarith
  · intro R hR hR16 ε hεR x z hx hxz
    have hrx := torusDist_pos hx
    have hz : z ≠ 0 := by
      intro h
      rw [h] at hxz
      have : torusDist (0 : Torus d) = 0 := (torusDist_eq_zero_iff _).mpr rfl
      rw [this] at hxz
      linarith
    have hVx := V_pos (ε := ε) (x := x) (Or.inr hx)
    obtain ⟨hxl, -⟩ := hprof R hR hR16 ε hεR x (Or.inr hx)
    obtain ⟨-, hzu⟩ := hprof R hR hR16 ε hεR z (Or.inr hz)
    have hε0 : (0 : ℝ) ≤ ε := ε.2
    have hV4 : (torusDist x ^ 2 + ε) / 4 ≤ torusDist z ^ 2 + ε := by
      have : torusDist x ^ 2 ≤ 4 * torusDist z ^ 2 := by nlinarith [torusDist_nonneg z]
      linarith
    have h1 := profile_anti (s := s) (p := p) hR (by positivity : 0 < (torusDist x ^ 2 + ε) / 4) hV4
    have h2 := profile_quarter (s := s) (p := p) hs hR hVx
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    calc shortKernel d s a p R ε z * c
        ≤ C * profile s p R (Real.sqrt (torusDist z ^ 2 + ε)) * c :=
          mul_le_mul_of_nonneg_right hzu hc.le
      _ ≤ C * (K * profile s p R (Real.sqrt (torusDist x ^ 2 + ε))) * c := by
          gcongr
          exact h1.trans h2
      _ = C * K * (c * profile s p R (Real.sqrt (torusDist x ^ 2 + ε))) := by ring
      _ ≤ C * K * shortKernel d s a p R ε x := by gcongr

theorem short_convolution_aux (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a)
    (hp : ((d : ℝ) - s) / 2 < p) :
    ∃ D : ℝ, 0 < D ∧ ∀ R : ℝ, 0 < R → R ≤ 1 / 16 → ∀ ε : ℝ≥0, (ε : ℝ) ≤ R ^ 2 →
      ∀ b : ℝ, 0 ≤ b → ∀ᵐ x ∂torusHaar d,
        convH (fun y => b * shortKernel d s a p R ε y) x ≤
          D * aH (fun y => b * shortKernel d s a p R ε y) *
            hFun (fun y => b * shortKernel d s a p R ε y) x := by
  obtain ⟨lam, hlam, hcomp⟩ := short_comp (d := d) (p := p) hs hsd ha hp
  refine ⟨2 * lam, by linarith, ?_⟩
  intro R hR hR16 ε hεR b hb
  set v : Torus d → ℝ := fun y => b * shortKernel d s a p R ε y with hv
  have hS0 : ∀ y, 0 ≤ shortKernel d s a p R ε y := fun y => shortKernel_nonneg ha hsd p R ε y
  have hh0 : ∀ u, 0 ≤ hFun v u := by
    intro u
    unfold hFun
    have : 0 ≤ v u := mul_nonneg hb (hS0 u)
    have := Real.exp_le_one_iff.mpr (by linarith : -v u ≤ 0)
    linarith
  have hh1 : ∀ u, hFun v u ≤ 1 := by
    intro u
    unfold hFun
    have := Real.exp_pos (-v u)
    linarith
  have hhm : Measurable (hFun v) := by
    unfold hFun
    exact measurable_const.sub (Real.measurable_exp.comp
      ((measurable_const.mul (measurable_shortKernel s a p R ε)).neg))
  have : (torusHaar d).IsAddHaarMeasure := by unfold torusHaar; infer_instance
  have : (torusHaar d).Regular := inferInstance
  have : (torusHaar d).IsNegInvariant := inferInstance
  have hint : Integrable (hFun v) (torusHaar d) :=
    Integrable.of_bound hhm.aestronglyMeasurable 1
      (Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (hh0 u)]; exact hh1 u)
  have hsubm : ∀ x : Torus d, Measurable (fun u : Torus d => hFun v (x - u)) := fun x =>
    hhm.comp (continuous_const.sub continuous_id).measurable
  have hint' : ∀ x : Torus d, Integrable (fun u => hFun v (x - u)) (torusHaar d) := fun x =>
    Integrable.of_bound (hsubm x).aestronglyMeasurable 1
      (Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (hh0 _)]; exact hh1 _)
  -- the pointwise bound `h(z) ≤ λ h(x)`
  have hcompH : ∀ x z : Torus d, x ≠ 0 → torusDist x ≤ 2 * torusDist z →
      hFun v z ≤ lam * hFun v x := by
    intro x z hx hxz
    have hS := hcomp R hR hR16 ε hεR x z hx hxz
    unfold hFun
    have h1 : Real.exp (-(lam * (b * shortKernel d s a p R ε x))) ≤
        Real.exp (-(b * shortKernel d s a p R ε z)) := by
      rw [Real.exp_le_exp, neg_le_neg_iff]
      calc b * shortKernel d s a p R ε z ≤ b * (lam * shortKernel d s a p R ε x) :=
            mul_le_mul_of_nonneg_left hS hb
        _ = _ := by ring
    have h2 := one_sub_exp_mul_le (lam := lam) hlam
      (mul_nonneg hb (hS0 x) : 0 ≤ b * shortKernel d s a p R ε x)
    show 1 - Real.exp (-(b * shortKernel d s a p R ε z)) ≤
      lam * (1 - Real.exp (-(b * shortKernel d s a p R ε x)))
    linarith
  filter_upwards [ae_ne_zero (d := d) hd] with x hx
  have hpt : ∀ u : Torus d, hFun v u * hFun v (x - u) ≤
      lam * hFun v x * (hFun v (x - u) + hFun v u) := by
    intro u
    have htri : torusDist x ≤ torusDist u + torusDist (x - u) := by
      have := torusDist_add_le u (x - u)
      rwa [add_sub_cancel] at this
    have hx0 := hh0 x
    have hu0 := hh0 u
    have hxu0 := hh0 (x - u)
    by_cases hcase : torusDist x ≤ 2 * torusDist u
    · have h1 := hcompH x u hx hcase
      calc hFun v u * hFun v (x - u) ≤ (lam * hFun v x) * hFun v (x - u) :=
            mul_le_mul_of_nonneg_right h1 hxu0
        _ ≤ lam * hFun v x * (hFun v (x - u) + hFun v u) := by
            have : 0 ≤ lam * hFun v x := mul_nonneg (by linarith) hx0
            nlinarith
    · have hcase' : torusDist x ≤ 2 * torusDist (x - u) := by
        push Not at hcase
        linarith
      have h1 := hcompH x (x - u) hx hcase'
      calc hFun v u * hFun v (x - u) ≤ hFun v u * (lam * hFun v x) :=
            mul_le_mul_of_nonneg_left h1 hu0
        _ ≤ lam * hFun v x * (hFun v (x - u) + hFun v u) := by
            have : 0 ≤ lam * hFun v x := mul_nonneg (by linarith) hx0
            nlinarith
  have hprodm : Measurable (fun u => hFun v u * hFun v (x - u)) := hhm.mul (hsubm x)
  have hprod : Integrable (fun u => hFun v u * hFun v (x - u)) (torusHaar d) :=
    Integrable.of_bound hprodm.aestronglyMeasurable 1 (Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (mul_nonneg (hh0 _) (hh0 _))]
      calc hFun v u * hFun v (x - u) ≤ 1 * 1 :=
            mul_le_mul (hh1 u) (hh1 _) (hh0 _) zero_le_one
        _ = 1 := one_mul 1)
  have hrhs : Integrable (fun u => lam * hFun v x * (hFun v (x - u) + hFun v u))
      (torusHaar d) := ((hint' x).add hint).const_mul _
  have hshift : ∫ u, hFun v (x - u) ∂torusHaar d = ∫ u, hFun v u ∂torusHaar d :=
    integral_sub_left_eq_self (hFun v) (torusHaar d) x
  calc convH v x = ∫ u, hFun v u * hFun v (x - u) ∂torusHaar d := rfl
    _ ≤ ∫ u, lam * hFun v x * (hFun v (x - u) + hFun v u) ∂torusHaar d :=
        integral_mono hprod hrhs hpt
    _ = lam * hFun v x * (∫ u, hFun v (x - u) ∂torusHaar d + ∫ u, hFun v u ∂torusHaar d) := by
        rw [integral_const_mul, integral_add (hint' x) hint]
    _ = 2 * lam * aH v * hFun v x := by rw [hshift]; unfold aH; ring

end

end UniformLSI.Lib.PosSplit
