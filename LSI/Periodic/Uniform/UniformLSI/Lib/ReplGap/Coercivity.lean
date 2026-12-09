module

public import Mathlib
public import UniformLSI.Lib.ReplGap.Incr
public import UniformLSI.Lib.ReplGap.Swap

/-!
# Replacement dynamics: the functions `r`, `η` and the coercivity estimate (2.13)

`r(t) = ∫ (tg - 1 + e^{-tg})`, `η(t) = r(t)/t`: `r ≥ 0`, `N r(β/N) = β η(β/N)`, `η` is monotone
on `[0, ∞)` with `η(0+) = 0`, and `r(t) ≤ t² ‖g‖₂²/2`. Then
`(e^{-Bq₊c} - 2q₊(Bc/N + Bη(B/N))) 𝓔_J(f) ≤ ‖L_J f‖²`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace UniformLSI.Lib.ReplGap

open UniformLSI UniformLSI.Lib.CondPI

variable {d N : ℕ}

/-! ### Elementary inequalities for `x - 1 + e^{-x}` -/

/-- Slopes of the concave function `1 - e^{-x}` decrease: `a (1 - e^{-b}) ≤ b (1 - e^{-a})`. -/
theorem slope_one_sub_exp_neg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a * (1 - Real.exp (-b)) ≤ b * (1 - Real.exp (-a)) := by
  have hb : 0 < b := ha.trans_le hab
  have hθ0 : 0 ≤ a / b := (div_pos ha hb).le
  have hθ1 : 0 ≤ 1 - a / b := sub_nonneg.2 ((div_le_one hb).2 hab)
  have h := convexOn_exp.2 (Set.mem_univ (-b)) (Set.mem_univ 0) hθ0 hθ1 (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  have e : a / b * -b = -a := by field_simp
  rw [e] at h
  have h2 := mul_le_mul_of_nonneg_left h hb.le
  have e2 : b * (a / b * Real.exp (-b) + (1 - a / b)) = a * Real.exp (-b) + (b - a) := by
    field_simp
  rw [e2] at h2
  linarith

theorem psi_le_sq {x : ℝ} (hx : 0 ≤ x) : x - 1 + Real.exp (-x) ≤ x ^ 2 := by
  have h1 := Real.add_one_le_exp x
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-x)
  have h4 : (x + 1) * Real.exp (-x) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h1 h3.le).trans_eq h2
  have h5 := Real.add_one_le_exp (-x)
  nlinarith

theorem psi_le_sq_half {x : ℝ} (hx : 0 ≤ x) : x - 1 + Real.exp (-x) ≤ x ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-x)
  have hA : 0 < 1 + x + x ^ 2 / 2 := by positivity
  have h4 : Real.exp (-x) * (1 + x + x ^ 2 / 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h1 h3.le).trans_eq h2
  have h5 : 1 ≤ (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) := by nlinarith [sq_nonneg (x ^ 2)]
  have h6 : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := le_of_mul_le_mul_right (h4.trans h5) hA
  linarith

/-! ### `r` and `η` -/

section Eta

variable {g : Torus d → ℝ}

theorem integrable_psi (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hgi : Integrable g (torusHaar d)) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x => t * g x - 1 + Real.exp (-(t * g x))) (torusHaar d) :=
  ((hgi.const_mul t).sub (integrable_const 1)).add (bm_expNeg hgm hg0 ht).integrable

theorem rfun_div_eq {t : ℝ} :
    rfun g t / t = ∫ x, (t * g x - 1 + Real.exp (-(t * g x))) / t ∂torusHaar d := by
  unfold rfun
  rw [integral_div]

theorem etaFun_nonneg' (t : ℝ) : 0 ≤ etaFun g t := by
  unfold etaFun
  split_ifs with h
  · exact div_nonneg (rfun_nonneg' t) h.le
  · exact le_rfl

theorem natCast_mul_rfun' {β : ℝ} (hβ : 0 ≤ β) :
    (N : ℝ) * rfun g (β / N) = β * etaFun g (β / N) := by
  unfold etaFun
  split_ifs with h
  · have hN : (N : ℝ) ≠ 0 := by
      rintro hN; rw [hN, div_zero] at h; exact lt_irrefl _ h
    have hβ0 : β ≠ 0 := by
      rintro hβ0; rw [hβ0, zero_div] at h; exact lt_irrefl _ h
    field_simp
  · have h0 : β / N = 0 := le_antisymm (not_lt.1 h) (div_nonneg hβ (Nat.cast_nonneg _))
    have hr : rfun g 0 = 0 := by unfold rfun; simp
    rw [h0, hr]
    ring

theorem psi_div_le {s t v : ℝ} (hs : 0 < s) (hst : s ≤ t) (hv : 0 ≤ v) :
    (s * v - 1 + Real.exp (-(s * v))) / s ≤ (t * v - 1 + Real.exp (-(t * v))) / t := by
  have ht : 0 < t := hs.trans_le hst
  rw [div_le_div_iff₀ hs ht]
  have key : s * (1 - Real.exp (-(t * v))) ≤ t * (1 - Real.exp (-(s * v))) := by
    rcases hv.eq_or_lt with hv0 | hv0
    · subst hv0; simp
    · have h := slope_one_sub_exp_neg (mul_pos hs hv0) (mul_le_mul_of_nonneg_right hst hv)
      have h' : v * (s * (1 - Real.exp (-(t * v)))) ≤ v * (t * (1 - Real.exp (-(s * v)))) := by
        nlinarith
      exact le_of_mul_le_mul_left h' hv0
  nlinarith

theorem etaFun_monotoneOn' (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hgi : Integrable g (torusHaar d)) : MonotoneOn (etaFun g) (Set.Ici 0) := by
  intro s hs t ht hst
  rcases (Set.mem_Ici.1 hs).eq_or_lt with hs0 | hs0
  · subst hs0
    have : etaFun g 0 = 0 := by unfold etaFun; simp
    rw [this]; exact etaFun_nonneg' t
  · have ht0 : 0 < t := hs0.trans_le hst
    unfold etaFun
    simp only [hs0, ht0, ↓reduceIte]
    rw [rfun_div_eq, rfun_div_eq]
    exact integral_mono ((integrable_psi hgm hg0 hgi hs0.le).div_const s)
      ((integrable_psi hgm hg0 hgi ht0.le).div_const t)
      fun x => psi_div_le hs0 hst (hg0 x)

theorem tendsto_etaFun' (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hgi : Integrable g (torusHaar d)) : Tendsto (etaFun g) (𝓝[>] 0) (𝓝 0) := by
  have hev : (fun t => ∫ x, (t * g x - 1 + Real.exp (-(t * g x))) / t ∂torusHaar d) =ᶠ[𝓝[>] 0]
      etaFun g := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    unfold etaFun
    simp only [Set.mem_Ioi.1 ht, ↓reduceIte]
    rw [rfun_div_eq]
  refine Tendsto.congr' hev ?_
  have h0 : (𝓝 (0 : ℝ)) = 𝓝 (∫ _x : Torus d, (0 : ℝ) ∂torusHaar d) := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hgi ?_
  · exact Eventually.of_forall fun t =>
      ((((hgm.const_mul t).sub measurable_const).add
        (hgm.const_mul t).neg.exp).div_const t).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine Eventually.of_forall fun x => ?_
    have ht0 : 0 < t := ht
    have hψ := psi_nonneg (g := g) t x
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hψ ht0.le), div_le_iff₀ ht0]
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ht0.le (hg0 x)))
    nlinarith
  · refine Eventually.of_forall fun x => ?_
    have hup : Tendsto (fun t : ℝ => t * g x ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => t * g x ^ 2) (𝓝 0) (𝓝 (0 * g x ^ 2)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_nonneg (psi_nonneg t x) (le_of_lt ht)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht
      rw [div_le_iff₀ ht0]
      have := psi_le_sq (mul_nonneg ht0.le (hg0 x))
      nlinarith

theorem rfun_le_sq' (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hg2 : MemLp g 2 (torusHaar d)) {t : ℝ} (ht : 0 ≤ t) :
    rfun g t ≤ t ^ 2 * (∫ x, g x ^ 2 ∂torusHaar d) / 2 := by
  have hgi : Integrable g (torusHaar d) := hg2.integrable (by norm_num)
  have h2 : Integrable (fun x => g x ^ 2) (torusHaar d) := hg2.integrable_sq
  have e : t ^ 2 * (∫ x, g x ^ 2 ∂torusHaar d) / 2 = ∫ x, t ^ 2 / 2 * g x ^ 2 ∂torusHaar d := by
    rw [integral_const_mul]; ring
  rw [e]
  refine integral_mono (integrable_psi hgm hg0 hgi ht) (h2.const_mul _) fun x => ?_
  have := psi_le_sq_half (mul_nonneg ht (hg0 x))
  dsimp only
  nlinarith

end Eta

/-! ### Coercivity -/

section Coercivity

variable {g : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ} {qp : ℝ}

theorem Std.coercivity (hs : Std g β q qp) (hgF : FourierNonneg g) {B : ℝ} (hβB : β ≤ B)
    {f : Config d N → ℝ} (hf : BM f) :
    (Real.exp (-(B * qp * ∫ x, g x ∂torusHaar d)) -
        2 * qp * (B * (∫ x, g x ∂torusHaar d) / N + B * etaFun g (B / N))) *
        jumpEnergy g β q f ≤
      ∫ X, jumpGen g β q f X ^ 2 ∂repLaw g β q := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have hE : jumpEnergy g β q f = 0 := by unfold jumpEnergy jumpGen; simp
    rw [hE, mul_zero]
    exact integral_nonneg fun X => sq_nonneg _
  have hqp : 0 ≤ qp := (hs.q0 ⟨0, hN⟩ 0).trans (hs.qle ⟨0, hN⟩ 0)
  have hE0 := hs.jumpEnergy_nonneg hf
  rw [hs.integral_jumpGen_sq_eq hf]
  have hD := hs.diag_ge hβB hf
  have hS : 0 ≤ ∑ i, ∑ j, (if i ≠ j then ∫ X, ∫ z, ∫ v, Real.exp (-(β / N * g (z - v))) *
      incr g β q f X i z * incr g β q f X j v ∂torusHaar d ∂torusHaar d ∂repLaw g β q
      else 0) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split_ifs with hij
    · rw [hs.cross_swap hf hij]
      refine mul_nonneg (by norm_num) (integral_nonneg fun X => integral_nonneg fun z =>
        integral_nonneg fun v => ?_)
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (siteWeight_nonneg hs.q0 X i z)) (siteWeight_nonneg hs.q0 X j v)) (sq_nonneg _)
    · exact le_rfl
  have hC := hs.convolution_bound hgF hf
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hc0 : 0 ≤ ∫ x, g x ∂torusHaar d := integral_nonneg hs.g0
  have hB0 : 0 ≤ B := hs.β0.trans hβB
  have hcmp : 2 * qp * ((N : ℝ) * rfun g (β / N) + β / N * ∫ x, g x ∂torusHaar d) ≤
      2 * qp * (B * (∫ x, g x ∂torusHaar d) / N + B * etaFun g (B / N)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [natCast_mul_rfun' hs.β0]
    have h1 : β / N * (∫ x, g x ∂torusHaar d) ≤ B * (∫ x, g x ∂torusHaar d) / N := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hβB hc0) hNpos.le
    have hm := etaFun_monotoneOn' hs.gm hs.g0 hs.gi
      (Set.mem_Ici.2 (div_nonneg hs.β0 hNpos.le)) (Set.mem_Ici.2 (div_nonneg hB0 hNpos.le))
      (div_le_div_of_nonneg_right hβB hNpos.le)
    have h2 : β * etaFun g (β / N) ≤ B * etaFun g (B / N) :=
      mul_le_mul hβB hm (etaFun_nonneg' _) hB0
    linarith
  have hprod := mul_le_mul_of_nonneg_right hcmp hE0
  nlinarith

end Coercivity

/-! ### Public statements -/

section Public

variable {g : Torus d → ℝ}

theorem natCast_mul_rfun {β : ℝ} (hβ : 0 ≤ β) :
    (N : ℝ) * rfun g (β / N) = β * etaFun g (β / N) :=
  natCast_mul_rfun' hβ

/-- `t ↦ (tv - 1 + e^{-tv})/t` increases for `v ≥ 0`, hence `η` is monotone on `[0, ∞)`. -/
theorem etaFun_monotoneOn (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hgi : Integrable g (torusHaar d)) : MonotoneOn (etaFun g) (Set.Ici 0) :=
  etaFun_monotoneOn' hgm hg0 hgi

/-- `η(0+) = 0` (dominated convergence). -/
theorem tendsto_etaFun (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hgi : Integrable g (torusHaar d)) : Tendsto (etaFun g) (𝓝[>] 0) (𝓝 0) :=
  tendsto_etaFun' hgm hg0 hgi

/-- `r(t) ≤ t² ‖g‖₂² / 2`. -/
theorem rfun_le_sq (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hg2 : MemLp g 2 (torusHaar d)) {t : ℝ} (ht : 0 ≤ t) :
    rfun g t ≤ t ^ 2 * (∫ x, g x ^ 2 ∂torusHaar d) / 2 :=
  rfun_le_sq' hgm hg0 hg2 ht

/-- (2.13) for a general kernel. -/
theorem coercivity (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hge : ∀ x, g (-x) = g x) (hgi : Integrable g (torusHaar d)) (hgF : FourierNonneg g)
    {β B : ℝ} (hβ0 : 0 ≤ β) (hβB : β ≤ B) {q : Fin N → Torus d → ℝ} {qp : ℝ}
    (hqm : ∀ i, Measurable (q i)) (hq : ∀ i z, 0 ≤ q i z ∧ q i z ≤ qp)
    (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1)
    {f : Config d N → ℝ} (hfm : Measurable f) (hfb : ∃ C, ∀ X, |f X| ≤ C) :
    (Real.exp (-(B * qp * ∫ x, g x ∂torusHaar d)) -
        2 * qp * (B * (∫ x, g x ∂torusHaar d) / N + B * etaFun g (B / N))) *
        jumpEnergy g β q f ≤
      ∫ X, jumpGen g β q f X ^ 2 ∂repLaw g β q :=
  (Std.of hgm hg0 hge hgi hβ0 hqm hq hq1).coercivity hgF hβB ⟨hfm, hfb⟩

end Public

end UniformLSI.Lib.ReplGap
