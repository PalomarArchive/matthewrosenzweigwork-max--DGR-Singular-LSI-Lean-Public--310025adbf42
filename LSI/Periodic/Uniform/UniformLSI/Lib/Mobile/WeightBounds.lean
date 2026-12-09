module

public import Mathlib
public import UniformLSI.Lib.Mobile.CoverBlock

/-!
# Uniform derivative bounds for the chart weights
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
open Matrix

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.PosSplit

noncomputable section

/-- A positive `C²` function whose first and second derivatives are dominated by itself. -/
def Good {d : ℕ} (f : Eucl d → ℝ) (G H : ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ (∀ y, 0 < f y) ∧ (∀ y, ‖fderiv ℝ f y‖ ≤ G * f y) ∧
    ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ H * f y

theorem rpow_sub_one_mul {u p : ℝ} (hu : 0 < u) : u ^ (p - 1) * u = u ^ p := by
  rw [Real.rpow_sub_one hu.ne', div_mul_cancel₀ _ hu.ne']

theorem rpow_sub_two_mul {u p : ℝ} (hu : 0 < u) : u ^ (p - 2) * u ^ 2 = u ^ p := by
  have e : p - 2 = (p - 1) - 1 := by ring
  rw [e, Real.rpow_sub_one hu.ne', Real.rpow_sub_one hu.ne']
  field_simp

theorem fderiv_apply_hasFDerivAt {d : ℕ} {f : Eucl d → ℝ} (hf : ContDiff ℝ 2 f) (y w : Eucl d) :
    HasFDerivAt (fun x => fderiv ℝ f x w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ f) y)) y := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) y
  exact (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp y h1.hasFDerivAt

theorem Good_rpow {d : ℕ} {u : Eucl d → ℝ} {G H : ℝ} (hu : Good u G H) (hG : 0 ≤ G) (hH : 0 ≤ H)
    (p : ℝ) :
    Good (fun y => u y ^ p) (|p| * G) (|p| * |p - 1| * G ^ 2 + |p| * H) := by
  obtain ⟨hc, hpos, h1, h2⟩ := hu
  have hdu : ∀ y, DifferentiableAt ℝ u y := fun y => (hc.differentiable (by norm_num)) y
  have hc2 : ContDiff ℝ 2 (fun y => u y ^ p) := hc.rpow_const_of_ne (fun y => (hpos y).ne')
  have hder : ∀ y w, fderiv ℝ (fun x => u x ^ p) y w = p * u y ^ (p - 1) * fderiv ℝ u y w := by
    intro y w
    have := (hdu y).hasFDerivAt.rpow_const (p := p) (Or.inl (hpos y).ne')
    rw [this.fderiv]
    simp [mul_assoc]
  refine ⟨hc2, fun y => Real.rpow_pos_of_pos (hpos y) _, fun y => ?_, fun y => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by have := hpos y; positivity) fun w => ?_
    rw [hder, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hpos y) _)]
    have hw : |fderiv ℝ u y w| ≤ G * u y * ‖w‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (h1 y) (norm_nonneg _))
    calc |p| * u y ^ (p - 1) * |fderiv ℝ u y w| ≤ |p| * u y ^ (p - 1) * (G * u y * ‖w‖) :=
          mul_le_mul_of_nonneg_left hw (by have := hpos y; positivity)
      _ = |p| * G * (u y ^ (p - 1) * u y) * ‖w‖ := by ring
      _ = _ := by rw [rpow_sub_one_mul (hpos y)]
  · have hu1 := hpos y
    have hD2 : ∀ a w, fderiv ℝ (fderiv ℝ (fun x => u x ^ p)) y a w =
        p * (p - 1) * u y ^ (p - 2) * (fderiv ℝ u y a * fderiv ℝ u y w) +
          p * u y ^ (p - 1) * fderiv ℝ (fderiv ℝ u) y a w := by
      intro a w
      rw [← fderiv_apply_vec hc2]
      have e : (fun x => fderiv ℝ (fun x => u x ^ p) x w) =
          fun x => p * u x ^ (p - 1) * fderiv ℝ u x w := funext fun x => hder x w
      rw [e]
      have hA : HasFDerivAt (fun x => p * u x ^ (p - 1))
          (p • ((p - 1) * u y ^ (p - 1 - 1)) • fderiv ℝ u y) y :=
        ((hdu y).hasFDerivAt.rpow_const (p := p - 1) (Or.inl hu1.ne')).const_mul p
      have hB := fderiv_apply_hasFDerivAt hc y w
      have hAB := hA.mul hB
      rw [show (fun x => p * u x ^ (p - 1) * fderiv ℝ u x w) =
        ((fun x => p * u x ^ (p - 1)) * fun x => fderiv ℝ u x w) from rfl, hAB.fderiv]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply]
      have : p - 1 - 1 = p - 2 := by ring
      rw [this]
      ring
    have hK : 0 ≤ |p| * |p - 1| * G ^ 2 + |p| * H := by positivity
    refine ContinuousLinearMap.opNorm_le_bound _ (by have := hpos y; positivity) fun a => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by have := hpos y; positivity) fun w => ?_
    rw [hD2, Real.norm_eq_abs]
    have ha : |fderiv ℝ u y a| ≤ G * u y * ‖a‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (h1 y) (norm_nonneg _))
    have hw : |fderiv ℝ u y w| ≤ G * u y * ‖w‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (h1 y) (norm_nonneg _))
    have hh : |fderiv ℝ (fderiv ℝ u) y a w| ≤ H * u y * ‖a‖ * ‖w‖ := by
      have e1 : ‖fderiv ℝ (fderiv ℝ u) y a w‖ ≤ ‖fderiv ℝ (fderiv ℝ u) y a‖ * ‖w‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have e2 : ‖fderiv ℝ (fderiv ℝ u) y a‖ ≤ ‖fderiv ℝ (fderiv ℝ u) y‖ * ‖a‖ :=
        ContinuousLinearMap.le_opNorm _ _
      rw [← Real.norm_eq_abs]
      calc _ ≤ ‖fderiv ℝ (fderiv ℝ u) y a‖ * ‖w‖ := e1
        _ ≤ (‖fderiv ℝ (fderiv ℝ u) y‖ * ‖a‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right e2 (norm_nonneg _)
        _ ≤ (H * u y * ‖a‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h2 y) (norm_nonneg _)) (norm_nonneg _)
    have hp2 : 0 < u y ^ (p - 2) := Real.rpow_pos_of_pos hu1 _
    have hp1 : 0 < u y ^ (p - 1) := Real.rpow_pos_of_pos hu1 _
    have t1 : |p * (p - 1) * u y ^ (p - 2) * (fderiv ℝ u y a * fderiv ℝ u y w)| ≤
        |p| * |p - 1| * G ^ 2 * u y ^ p * ‖a‖ * ‖w‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hp2]
      have hab : |fderiv ℝ u y a| * |fderiv ℝ u y w| ≤ (G * u y * ‖a‖) * (G * u y * ‖w‖) :=
        mul_le_mul ha hw (abs_nonneg _) (by have := hpos y; positivity)
      calc |p| * |p - 1| * u y ^ (p - 2) * (|fderiv ℝ u y a| * |fderiv ℝ u y w|)
          ≤ |p| * |p - 1| * u y ^ (p - 2) * ((G * u y * ‖a‖) * (G * u y * ‖w‖)) :=
            mul_le_mul_of_nonneg_left hab (by positivity)
        _ = |p| * |p - 1| * G ^ 2 * (u y ^ (p - 2) * u y ^ 2) * ‖a‖ * ‖w‖ := by ring
        _ = _ := by rw [rpow_sub_two_mul hu1]
    have t2 : |p * u y ^ (p - 1) * fderiv ℝ (fderiv ℝ u) y a w| ≤
        |p| * H * u y ^ p * ‖a‖ * ‖w‖ := by
      rw [abs_mul, abs_mul, abs_of_pos hp1]
      calc |p| * u y ^ (p - 1) * |fderiv ℝ (fderiv ℝ u) y a w|
          ≤ |p| * u y ^ (p - 1) * (H * u y * ‖a‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left hh (by positivity)
        _ = |p| * H * (u y ^ (p - 1) * u y) * ‖a‖ * ‖w‖ := by ring
        _ = _ := by rw [rpow_sub_one_mul hu1]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ |p| * |p - 1| * G ^ 2 * u y ^ p * ‖a‖ * ‖w‖ + |p| * H * u y ^ p * ‖a‖ * ‖w‖ :=
          add_le_add t1 t2
      _ = _ := by ring

theorem fderiv_translate {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (hg : Differentiable ℝ g) (c z : E) :
    fderiv ℝ (fun x => g (x - c)) z = fderiv ℝ g (z - c) := by
  have := (hg (z - c)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c)
  rw [show (fun x => g (x - c)) = g ∘ fun x => id x - c from rfl, this.fderiv]
  simp

theorem Good_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Eucl d → ℝ) {G H : ℝ}
    (hf : ∀ k ∈ s, Good (f k) G H) (hG : 0 ≤ G) (hH : 0 ≤ H) :
    Good (fun y => 1 + ∑ k ∈ s, f k y) G H := by
  have hc : ∀ k ∈ s, ContDiff ℝ 2 (f k) := fun k hk => (hf k hk).1
  have hd : ∀ k ∈ s, ∀ y, DifferentiableAt ℝ (f k) y :=
    fun k hk y => ((hc k hk).differentiable (by norm_num)) y
  have hd1 : ∀ k ∈ s, ∀ y, DifferentiableAt ℝ (fderiv ℝ (f k)) y := fun k hk y =>
    ((((hc k hk).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) y)
  have hfd : ∀ y, fderiv ℝ (fun y => 1 + ∑ k ∈ s, f k y) y = ∑ k ∈ s, fderiv ℝ (f k) y := by
    intro y
    rw [fderiv_const_add, fderiv_fun_sum (fun k hk => hd k hk y)]
  have hnn : ∀ y, 0 ≤ ∑ k ∈ s, f k y := fun y =>
    Finset.sum_nonneg fun k hk => (hf k hk).2.1 y |>.le
  refine ⟨contDiff_const.add (ContDiff.sum hc), fun y => by linarith [hnn y], fun y => ?_, fun y => ?_⟩
  · rw [hfd]
    calc ‖∑ k ∈ s, fderiv ℝ (f k) y‖ ≤ ∑ k ∈ s, ‖fderiv ℝ (f k) y‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ s, G * f k y := Finset.sum_le_sum fun k hk => (hf k hk).2.2.1 y
      _ = G * ∑ k ∈ s, f k y := by rw [Finset.mul_sum]
      _ ≤ G * (1 + ∑ k ∈ s, f k y) := mul_le_mul_of_nonneg_left (by linarith) hG
  · have e : fderiv ℝ (fun y => 1 + ∑ k ∈ s, f k y) = fun y => ∑ k ∈ s, fderiv ℝ (f k) y :=
      funext hfd
    rw [e, fderiv_fun_sum (fun k hk => hd1 k hk y)]
    calc ‖∑ k ∈ s, fderiv ℝ (fderiv ℝ (f k)) y‖ ≤ ∑ k ∈ s, ‖fderiv ℝ (fderiv ℝ (f k)) y‖ :=
          norm_sum_le s (fun k => fderiv ℝ (fderiv ℝ (f k)) y)
      _ ≤ ∑ k ∈ s, H * f k y := Finset.sum_le_sum fun k hk => (hf k hk).2.2.2 y
      _ = H * ∑ k ∈ s, f k y := by rw [Finset.mul_sum]
      _ ≤ H * (1 + ∑ k ∈ s, f k y) := mul_le_mul_of_nonneg_left (by linarith) hH

theorem Good_u {d : ℕ} {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) {lm : ℝ} (hlm : 0 < lm)
    (c : Eucl d) :
    Good (fun z => 1 + b (liftE d (z - c)) / lm ^ 2) (Cb / (2 * lm)) (Cb / lm ^ 2) := by
  have hCb : 0 ≤ Cb := by
    have h := hb.hess 0
    exact le_trans (by positivity) h
  have hBs : ContDiff ℝ ∞ (Ae b) := Ae_contDiff hb.smooth
  have hB2 : ContDiff ℝ 2 (Ae b) := hBs.of_le (by norm_num)
  have hBd : Differentiable ℝ (Ae b) := hBs.differentiable (by simp)
  have hBd1 : Differentiable ℝ (fderiv ℝ (Ae b)) :=
    ((hB2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
  have hfun : (fun z => 1 + b (liftE d (z - c)) / lm ^ 2) =
      fun z => 1 + (1 / lm ^ 2) * Ae b (z - c) := by
    funext z; simp only [Ae]; ring
  have hl2 : 0 < lm ^ 2 := by positivity
  have hh : ∀ y, HasFDerivAt (fun z => Ae b (z - c)) (fderiv ℝ (Ae b) (y - c)) y := by
    intro y
    have hd : DifferentiableAt ℝ (fun z => Ae b (z - c)) y :=
      (hBd.comp (differentiable_id.sub_const c)) y
    rw [← fderiv_translate _ hBd c y]; exact hd.hasFDerivAt
  have hh2 : ∀ y, HasFDerivAt (fun z => fderiv ℝ (Ae b) (z - c))
      (fderiv ℝ (fderiv ℝ (Ae b)) (y - c)) y := by
    intro y
    have hd : DifferentiableAt ℝ (fun z => fderiv ℝ (Ae b) (z - c)) y :=
      (hBd1.comp (differentiable_id.sub_const c)) y
    rw [← fderiv_translate _ hBd1 c y]; exact hd.hasFDerivAt
  have hder : ∀ y, fderiv ℝ (fun z => 1 + (1 / lm ^ 2) * Ae b (z - c)) y =
      (1 / lm ^ 2) • fderiv ℝ (Ae b) (y - c) := fun y => ((hh y).const_mul _).const_add 1 |>.fderiv
  rw [hfun]
  refine ⟨contDiff_const.add (contDiff_const.mul (hB2.comp (contDiff_id.sub contDiff_const))),
    fun y => ?_, fun y => ?_, fun y => ?_⟩
  · have := hb.b_nonneg (liftE d (y - c))
    have h2 : 0 ≤ (1 / lm ^ 2) * Ae b (y - c) := mul_nonneg (by positivity) this
    linarith
  · beta_reduce
    rw [hder, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hg : ‖fderiv ℝ (Ae b) (y - c)‖ ≤ Cb * Real.sqrt (Ae b (y - c)) := hb.grad (y - c)
    have hBn : 0 ≤ Ae b (y - c) := hb.b_nonneg _
    set B := Ae b (y - c) with hBdef
    have hs : Real.sqrt B / lm ≤ (1 + (1 / lm ^ 2) * B) / 2 := by
      have h1 : (Real.sqrt B / lm) ^ 2 = (1 / lm ^ 2) * B := by
        rw [div_pow, Real.sq_sqrt hBn]; ring
      nlinarith [sq_nonneg (Real.sqrt B / lm - 1)]
    calc 1 / lm ^ 2 * ‖fderiv ℝ (Ae b) (y - c)‖ ≤ 1 / lm ^ 2 * (Cb * Real.sqrt B) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ = Cb / lm * (Real.sqrt B / lm) := by field_simp
      _ ≤ Cb / lm * ((1 + (1 / lm ^ 2) * B) / 2) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by field_simp
  · beta_reduce
    have e : fderiv ℝ (fun z => 1 + (1 / lm ^ 2) * Ae b (z - c)) =
        fun y => (1 / lm ^ 2) • fderiv ℝ (Ae b) (y - c) := funext hder
    rw [e, fderiv_fun_const_smul (hh2 y).differentiableAt, (hh2 y).fderiv]
    have h2 : ‖(1 / lm ^ 2) • fderiv ℝ (fderiv ℝ (Ae b)) (y - c)‖ ≤ 1 / lm ^ 2 * Cb := by
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (hb.hess (y - c)) (by positivity)
    have hBn := hb.b_nonneg (liftE d (y - c))
    have hu : 1 ≤ 1 + (1 / lm ^ 2) * Ae b (y - c) := by
      have : 0 ≤ (1 / lm ^ 2) * Ae b (y - c) := mul_nonneg (by positivity) hBn
      linarith
    calc _ ≤ 1 / lm ^ 2 * Cb := h2
      _ = Cb / lm ^ 2 * 1 := by ring
      _ ≤ Cb / lm ^ 2 * (1 + (1 / lm ^ 2) * Ae b (y - c)) :=
          mul_le_mul_of_nonneg_left hu (by positivity)

theorem Good.mono {d : ℕ} {f : Eucl d → ℝ} {G H G' H' : ℝ} (h : Good f G H) (hG : G ≤ G')
    (hH : H ≤ H') : Good f G' H' :=
  ⟨h.1, h.2.1, fun y => (h.2.2.1 y).trans (mul_le_mul_of_nonneg_right hG (h.2.1 y).le),
    fun y => (h.2.2.2 y).trans (mul_le_mul_of_nonneg_right hH (h.2.1 y).le)⟩

theorem Good_phi {d : ℕ} {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) {lm : ℝ}
    (hlm : 0 < lm) (c : Eucl d) :
    Good (fun z => (1 + b (liftE d (z - c)) / lm ^ 2) ^ (-(((d : ℝ) + 1) / 2)))
      ((((d : ℝ) + 1) / 2) * (Cb / (2 * lm)))
      ((((d : ℝ) + 1) / 2) * ((((d : ℝ) + 1) / 2) + 1) * (Cb / (2 * lm)) ^ 2 +
        (((d : ℝ) + 1) / 2) * (Cb / lm ^ 2)) := by
  have hCb : 0 ≤ Cb := by
    have h := hb.hess 0
    exact le_trans (by positivity) h
  have he : 0 ≤ ((d : ℝ) + 1) / 2 := by positivity
  have h := Good_rpow (Good_u hb hlm c) (by positivity) (by positivity) (-(((d : ℝ) + 1) / 2))
  have habs : |-(((d : ℝ) + 1) / 2)| = ((d : ℝ) + 1) / 2 := by rw [abs_neg, abs_of_nonneg he]
  have habs1 : |-(((d : ℝ) + 1) / 2) - 1| = ((d : ℝ) + 1) / 2 + 1 := by
    rw [show -(((d : ℝ) + 1) / 2) - 1 = -(((d : ℝ) + 1) / 2 + 1) by ring, abs_neg,
      abs_of_nonneg (by linarith)]
  rw [habs, habs1] at h
  exact h

theorem Good_Hs {d m : ℕ} {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) {lm : ℝ}
    (hlm : 0 < lm) (S : Finset (Fin m)) (y0 : Cover d m) :
    Good (fun z => (1 + ∑ k ∈ S, (1 + b (liftE d (z - posE y0 k)) / lm ^ 2) ^
        (-(((d : ℝ) + 1) / 2))) ^ (-1 : ℝ))
      ((((d : ℝ) + 1) / 2 * (Cb / (2 * lm))))
      (2 * ((((d : ℝ) + 1) / 2) * (Cb / (2 * lm))) ^ 2 +
        ((((d : ℝ) + 1) / 2) * ((((d : ℝ) + 1) / 2) + 1) * (Cb / (2 * lm)) ^ 2 +
          (((d : ℝ) + 1) / 2) * (Cb / lm ^ 2))) := by
  have hCb : 0 ≤ Cb := by
    have h := hb.hess 0
    exact le_trans (by positivity) h
  have hs := Good_sum S (fun k z => (1 + b (liftE d (z - posE y0 k)) / lm ^ 2) ^
      (-(((d : ℝ) + 1) / 2))) (fun k _ => Good_phi hb hlm (posE y0 k))
    (by positivity) (by positivity)
  have h := Good_rpow hs (by positivity) (by positivity) (-1)
  have a1 : |(-1 : ℝ)| = 1 := by norm_num
  have a2 : |(-1 : ℝ) - 1| = 2 := by norm_num
  rw [a1, a2] at h
  refine h.mono (by linarith) (by linarith)

theorem weight_bounds (d : ℕ) {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) :
    ∃ A0 : ℝ, 0 ≤ A0 ∧ ∀ (m : ℕ) (X : Config d m) (i j : Fin m) (ℓ L : ℝ), 0 < ℓ → 1 ≤ L →
      WeightBound d (aW b ℓ L X i j) A0 ℓ L := by
  have hCb : 0 ≤ Cb := by
    have h := hb.hess 0
    exact le_trans (by positivity) h
  set e : ℝ := ((d : ℝ) + 1) / 2 with hedef
  have he : 0 ≤ e := by positivity
  set g : ℝ := e * (Cb / 2) with hg
  refine ⟨g + (2 * g ^ 2 + (e * (e + 1) * (Cb / 2) ^ 2 + e * Cb)), by positivity, ?_⟩
  intro m X i j ℓ L hℓ hL
  obtain ⟨y0, rfl⟩ : ∃ y0 : Cover d m, coverProj y0 = X :=
    ⟨coverRep X, UniformLSI.Lib.Calculus.coverProj_coverRep X⟩
  have hlm : 0 < L * ℓ := by positivity
  have hGood := Good_Hs hb hlm ((Finset.univ.erase i).erase j) y0
  have hAe : (fun z : Eucl d => aW b ℓ L (coverProj y0) i j (liftE d z)) =
      fun z => (1 + ∑ k ∈ (Finset.univ.erase i).erase j,
        (1 + b (liftE d (z - posE y0 k)) / (L * ℓ) ^ 2) ^ (-(((d : ℝ) + 1) / 2))) ^ (-1 : ℝ) := by
    funext z
    rw [aW_eq_Hs, Real.rpow_neg_one]
    rfl
  refine ⟨isSmoothTorus_aW hb ℓ L y0 i j, fun x => ?_, fun y => ?_, fun y => ?_⟩
  · exact inv_pos.mpr (lt_of_lt_of_le one_pos (nW_ge_one hb ℓ L _ i j x))
  · have h1 := hGood.2.2.1 y
    rw [← hAe] at h1
    rw [← hedef] at h1
    refine h1.trans ?_
    have hp : 0 < aW b ℓ L (coverProj y0) i j (liftE d y) :=
      inv_pos.mpr (lt_of_lt_of_le one_pos (nW_ge_one hb ℓ L _ i j _))
    set a := aW b ℓ L (coverProj y0) i j (liftE d y)
    have hgg : 0 ≤ g := by positivity
    have e1 : e * (Cb / (2 * (L * ℓ))) * a = g * a / (L * ℓ) := by
      rw [hg]; field_simp
    rw [e1]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hp.le) hlm.le
    have : 0 ≤ 2 * g ^ 2 + (e * (e + 1) * (Cb / 2) ^ 2 + e * Cb) := by positivity
    linarith
  · have h1 := hGood.2.2.2 y
    rw [← hAe] at h1
    rw [← hedef] at h1
    refine h1.trans ?_
    have hp : 0 < aW b ℓ L (coverProj y0) i j (liftE d y) :=
      inv_pos.mpr (lt_of_lt_of_le one_pos (nW_ge_one hb ℓ L _ i j _))
    set a := aW b ℓ L (coverProj y0) i j (liftE d y)
    have hgg : 0 ≤ g := by positivity
    have e1 : (2 * (e * (Cb / (2 * (L * ℓ)))) ^ 2 + (e * (e + 1) * (Cb / (2 * (L * ℓ))) ^ 2 +
        e * (Cb / (L * ℓ) ^ 2))) * a =
        (2 * g ^ 2 + (e * (e + 1) * (Cb / 2) ^ 2 + e * Cb)) * a / (L * ℓ) ^ 2 := by
      rw [hg]; field_simp
    rw [e1]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hp.le) (by positivity)
    linarith

end

end UniformLSI.Lib.Mobile
