module

public import Mathlib
public import UniformLSI.Lib.SmallStrength.Site

/-!
# The functions `h`, `h * h`, `h_*` and the weight `w`

Pure real analysis on the torus: `0 ≤ h ≤ 1`, evenness of `h` and `h * h`, the
representative `hs = max {h, (h*h)/(D a_h)}` (equal to `h` a.e., and dominating `(h*h)/(D a_h)`
everywhere) and the weight `w(u) = hs(u - z₀) + a_h`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace UniformLSI.Lib.SmallStrength

open UniformLSI

noncomputable section

variable {d : ℕ}

structure VOk (v : Torus d → ℝ) : Prop where
  vm : Measurable v
  v0 : ∀ x, 0 ≤ v x
  ve : ∀ x, v (-x) = v x
  vi : Integrable v (torusHaar d)

theorem Data.Ok.vok {ι : Type*} {G : Data d ι} {M : ℝ} (hG : G.Ok M) : VOk G.v :=
  ⟨hG.vm, hG.v0, hG.ve, hG.vi⟩

variable {v : Torus d → ℝ}

theorem measurable_hFun (hv : VOk v) : Measurable (hFun v) :=
  measurable_const.sub (Real.measurable_exp.comp hv.vm.neg)

theorem hFun_nonneg (hv : VOk v) (x : Torus d) : 0 ≤ hFun v x := by
  unfold hFun
  have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hv.v0 x))
  linarith

theorem hFun_le_one (v : Torus d → ℝ) (x : Torus d) : hFun v x ≤ 1 := by
  unfold hFun
  have := Real.exp_pos (-v x)
  linarith

theorem hFun_le_v (v : Torus d → ℝ) (x : Torus d) : hFun v x ≤ v x := by
  unfold hFun
  have := Real.add_one_le_exp (-v x)
  linarith

theorem hFun_even (hv : VOk v) (x : Torus d) : hFun v (-x) = hFun v x := by
  unfold hFun; rw [hv.ve]

theorem abs_hFun_le (hv : VOk v) (x : Torus d) : |hFun v x| ≤ 1 := by
  rw [abs_of_nonneg (hFun_nonneg hv x)]; exact hFun_le_one v x

theorem integrable_hFun (hv : VOk v) : Integrable (hFun v) (torusHaar d) :=
  integrable_of_bdd (measurable_hFun hv) 1 (abs_hFun_le hv)

theorem integrable_hFun_sub (hv : VOk v) (c : Torus d) :
    Integrable (fun u => hFun v (u - c)) (torusHaar d) := (integrable_hFun hv).comp_sub_right c

theorem aH_nonneg (hv : VOk v) : 0 ≤ aH v := integral_nonneg (hFun_nonneg hv)

theorem aH_le_a₁ (hv : VOk v) : aH v ≤ a₁ v :=
  integral_mono (integrable_hFun hv) hv.vi (hFun_le_v v)

theorem aH_le_one (hv : VOk v) : aH v ≤ 1 := by
  have := integral_mono (integrable_hFun hv) (integrable_const (1 : ℝ)) (hFun_le_one v)
  simpa [aH] using this

theorem integral_hFun_sub (c : Torus d) : ∫ u, hFun v (u - c) ∂torusHaar d = aH v :=
  integral_sub_right_eq_self (hFun v) c

theorem measurable_convInt (hv : VOk v) :
    Measurable (fun p : Torus d × Torus d => hFun v p.2 * hFun v (p.1 - p.2)) :=
  ((measurable_hFun hv).comp measurable_snd).mul
    ((measurable_hFun hv).comp (measurable_fst.sub measurable_snd))

theorem integrable_conv (hv : VOk v) (x : Torus d) :
    Integrable (fun u => hFun v u * hFun v (x - u)) (torusHaar d) :=
  integrable_of_bdd ((measurable_hFun hv).mul ((measurable_hFun hv).comp (measurable_const.sub measurable_id)))
    1 fun u => by
      rw [abs_mul]
      calc |hFun v u| * |hFun v (x - u)| ≤ 1 * 1 :=
            mul_le_mul (abs_hFun_le hv u) (abs_hFun_le hv _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1

theorem measurable_convH (hv : VOk v) : Measurable (convH v : Torus d → ℝ) :=
  (measurable_convInt hv).stronglyMeasurable.integral_prod_right'.measurable

theorem convH_nonneg (hv : VOk v) (x : Torus d) : 0 ≤ convH v x :=
  integral_nonneg fun u => mul_nonneg (hFun_nonneg hv u) (hFun_nonneg hv _)

theorem convH_le_aH (hv : VOk v) (x : Torus d) : convH v x ≤ aH v := by
  refine integral_mono (integrable_conv hv x) (integrable_hFun hv) fun u => ?_
  calc hFun v u * hFun v (x - u) ≤ hFun v u * 1 :=
        mul_le_mul_of_nonneg_left (hFun_le_one v _) (hFun_nonneg hv u)
    _ = hFun v u := mul_one _

theorem convH_eq_int (hv : VOk v) (x z : Torus d) :
    convH v (z - x) = ∫ u, hFun v (u - x) * hFun v (u - z) ∂torusHaar d := by
  unfold convH
  rw [← integral_sub_right_eq_self (fun u => hFun v u * hFun v (z - x - u)) x]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only
  congr 1
  rw [← hFun_even hv]
  congr 1
  abel

theorem convH_even (hv : VOk v) (y : Torus d) : convH v (-y) = convH v y := by
  have h1 := convH_eq_int hv 0 y
  have h2 := convH_eq_int hv y 0
  simp only [sub_zero, zero_sub] at h1 h2
  rw [h2, h1]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => mul_comm _ _)

/-- `h_* = max {h, (h*h)/(D a_h)}` -/
def hs (v : Torus d → ℝ) (D : ℝ) (x : Torus d) : ℝ := max (hFun v x) (convH v x / (D * aH v))

theorem measurable_hs (hv : VOk v) (D : ℝ) : Measurable (hs v D) :=
  (measurable_hFun hv).max ((measurable_convH hv).div_const _)

theorem hFun_le_hs (D : ℝ) (x : Torus d) : hFun v x ≤ hs v D x := le_max_left _ _

theorem hs_nonneg (hv : VOk v) (D : ℝ) (x : Torus d) : 0 ≤ hs v D x :=
  (hFun_nonneg hv x).trans (hFun_le_hs D x)

theorem hs_le_one (hv : VOk v) {D : ℝ} (hD : 1 ≤ D) (x : Torus d) : hs v D x ≤ 1 := by
  refine max_le (hFun_le_one v x) (div_le_one_of_le₀ ?_ (mul_nonneg (by linarith) (aH_nonneg hv)))
  calc convH v x ≤ aH v := convH_le_aH hv x
    _ ≤ D * aH v := by nlinarith [aH_nonneg hv]

theorem hs_even (hv : VOk v) (D : ℝ) (x : Torus d) : hs v D (-x) = hs v D x := by
  unfold hs; rw [hFun_even hv, convH_even hv]

theorem convH_le_hs (hv : VOk v) {D : ℝ} (hD : 1 ≤ D) (x : Torus d) :
    convH v x ≤ D * aH v * hs v D x := by
  rcases (aH_nonneg hv).eq_or_lt with h0 | hpos
  · have := convH_le_aH hv x
    rw [← h0] at this ⊢
    simpa using this
  · have hDa : 0 < D * aH v := mul_pos (by linarith) hpos
    have : convH v x / (D * aH v) ≤ hs v D x := le_max_right _ _
    rwa [div_le_iff₀ hDa, mul_comm] at this

theorem ae_hs_eq (hv : VOk v) {D : ℝ} (hD : 1 ≤ D)
    (hconv : ∀ᵐ x ∂torusHaar d, convH v x ≤ D * aH v * hFun v x) :
    ∀ᵐ x ∂torusHaar d, hs v D x = hFun v x := by
  filter_upwards [hconv] with x hx
  unfold hs
  refine max_eq_left ?_
  rcases (aH_nonneg hv).eq_or_lt with h0 | hpos
  · rw [← h0]; simpa using hFun_nonneg hv x
  · have hDa : 0 < D * aH v := mul_pos (by linarith) hpos
    rw [div_le_iff₀ hDa, mul_comm]; exact hx

theorem ae_hs_eq_sub (hv : VOk v) {D : ℝ} (hD : 1 ≤ D)
    (hconv : ∀ᵐ x ∂torusHaar d, convH v x ≤ D * aH v * hFun v x) (c : Torus d) :
    ∀ᵐ u ∂torusHaar d, hs v D (u - c) = hFun v (u - c) :=
  (measurePreserving_sub_right (torusHaar d) c).quasiMeasurePreserving.ae (ae_hs_eq hv hD hconv)

/-- the weight -/
def ww (v : Torus d → ℝ) (D : ℝ) (z₀ : Torus d) (u : Torus d) : ℝ := hs v D (u - z₀) + aH v

theorem measurable_ww (hv : VOk v) (D : ℝ) (z₀ : Torus d) : Measurable (ww v D z₀) :=
  ((measurable_hs hv D).comp (measurable_id.sub measurable_const)).add measurable_const

theorem aH_le_ww (hv : VOk v) (D : ℝ) (z₀ u : Torus d) : aH v ≤ ww v D z₀ u := by
  unfold ww; linarith [hs_nonneg hv D (u - z₀)]

theorem ww_nonneg (hv : VOk v) (D : ℝ) (z₀ u : Torus d) : 0 ≤ ww v D z₀ u :=
  (aH_nonneg hv).trans (aH_le_ww hv D z₀ u)

theorem ww_le_two (hv : VOk v) {D : ℝ} (hD : 1 ≤ D) (z₀ u : Torus d) : ww v D z₀ u ≤ 2 := by
  unfold ww; linarith [hs_le_one hv hD (u - z₀), aH_le_one hv]

theorem hFun_sub_le_ww (hv : VOk v) (D : ℝ) (z₀ u : Torus d) : hFun v (z₀ - u) ≤ ww v D z₀ u := by
  have : hFun v (z₀ - u) = hFun v (u - z₀) := by
    rw [← hFun_even hv, neg_sub]
  rw [this]
  unfold ww
  linarith [hFun_le_hs (v := v) D (u - z₀), aH_nonneg hv]

theorem convH_le_ww (hv : VOk v) {D : ℝ} (hD : 1 ≤ D) (z₀ c : Torus d) :
    convH v (c - z₀) ≤ D * aH v * ww v D z₀ c := by
  have h1 := convH_le_hs hv hD (c - z₀)
  unfold ww
  have : 0 ≤ D * aH v := mul_nonneg (by linarith) (aH_nonneg hv)
  nlinarith [aH_nonneg hv]

theorem integrable_ww (hv : VOk v) {D : ℝ} (hD : 1 ≤ D) (z₀ : Torus d) :
    Integrable (ww v D z₀) (torusHaar d) :=
  integrable_of_bdd (measurable_ww hv D z₀) 2 fun u => by
    rw [abs_of_nonneg (ww_nonneg hv D z₀ u)]; exact ww_le_two hv hD z₀ u

theorem integral_hs_sub (hv : VOk v) {D : ℝ} (hD : 1 ≤ D)
    (hconv : ∀ᵐ x ∂torusHaar d, convH v x ≤ D * aH v * hFun v x) (z₀ : Torus d) :
    ∫ u, hs v D (u - z₀) ∂torusHaar d = aH v := by
  rw [integral_congr_ae ((ae_hs_eq_sub hv hD hconv z₀)), integral_hFun_sub]

theorem integral_ww (hv : VOk v) {D : ℝ} (hD : 1 ≤ D)
    (hconv : ∀ᵐ x ∂torusHaar d, convH v x ≤ D * aH v * hFun v x) (z₀ : Torus d) :
    ∫ u, ww v D z₀ u ∂torusHaar d = 2 * aH v := by
  unfold ww
  have hi : Integrable (fun u => hs v D (u - z₀)) (torusHaar d) :=
    integrable_of_bdd ((measurable_hs hv D).comp (measurable_id.sub measurable_const)) 1 fun u => by
      rw [abs_of_nonneg (hs_nonneg hv D _)]; exact hs_le_one hv hD _
  rw [integral_add hi (integrable_const _), integral_hs_sub hv hD hconv]
  simp; ring

/-- `∫ w(u) h(u - c) du = (h*h)(c - z₀) + a_h²` -/
theorem integral_ww_mul_hFun (hv : VOk v) {D : ℝ} (hD : 1 ≤ D)
    (hconv : ∀ᵐ x ∂torusHaar d, convH v x ≤ D * aH v * hFun v x) (z₀ c : Torus d) :
    ∫ u, ww v D z₀ u * hFun v (u - c) ∂torusHaar d = convH v (c - z₀) + aH v ^ 2 := by
  have hb1 : Integrable (fun u => hs v D (u - z₀) * hFun v (u - c)) (torusHaar d) :=
    integrable_of_bdd (((measurable_hs hv D).comp (measurable_id.sub measurable_const)).mul
      ((measurable_hFun hv).comp (measurable_id.sub measurable_const))) 1 fun u => by
      rw [abs_mul, abs_of_nonneg (hs_nonneg hv D _), abs_of_nonneg (hFun_nonneg hv _)]
      calc hs v D (u - z₀) * hFun v (u - c) ≤ 1 * 1 :=
            mul_le_mul (hs_le_one hv hD _) (hFun_le_one v _) (hFun_nonneg hv _) zero_le_one
        _ = 1 := one_mul 1
  have hb2 : Integrable (fun u => aH v * hFun v (u - c)) (torusHaar d) :=
    (integrable_hFun_sub hv c).const_mul _
  have : (fun u => ww v D z₀ u * hFun v (u - c)) =
      fun u => hs v D (u - z₀) * hFun v (u - c) + aH v * hFun v (u - c) := by
    funext u; unfold ww; ring
  rw [this, integral_add hb1 hb2, integral_const_mul, integral_hFun_sub,
    integral_congr_ae ((ae_hs_eq_sub hv hD hconv z₀).mono fun u hu => by rw [hu]),
    ← convH_eq_int hv z₀ c]
  ring

end

end UniformLSI.Lib.SmallStrength
