module

public import Mathlib
public import UniformLSI.Lib.Seeds.ShortLap
public import UniformLSI.Lib.PosSplit.Gauss
public import UniformLSI.Lib.PosSplit.WBar
public import UniformLSI.Lib.PosSplit.ProfileComp

/-!
# Profile, doubling and ball bounds for the Coulomb short kernel

The instance `G = shortKernel d (d - 2) a p R ε` (`ε ≤ R²`): the two-sided profile bound by
`(|x|² + ε)^{-(d-2)/2}` on the torus (with `R` fixed, so the constants depend on `R`), the uniform
mass bound, `LapBound`, the doubling property for `ε > 0` and the ball bound by the heat kernel.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace UniformLSI.Lib.Seeds

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState
  UniformLSI.Lib.Kernel

theorem hs_profile (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (p : ℕ) (hp : 1 < p) {R : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1 / 16) :
    ∃ c C M K : ℝ, 0 < c ∧ c ≤ C ∧ 0 ≤ M ∧ ∀ ε : ℝ≥0, (ε : ℝ) ≤ R ^ 2 →
      (∀ x : Torus d, (ε ≠ 0 ∨ x ≠ 0) →
        c * (torusDist x ^ 2 + (ε : ℝ)) ^ (-(((d : ℝ) - 2) / 2)) ≤
            shortKernel d ((d : ℝ) - 2) a p R ε x ∧
          shortKernel d ((d : ℝ) - 2) a p R ε x ≤
            C * (torusDist x ^ 2 + (ε : ℝ)) ^ (-(((d : ℝ) - 2) / 2))) ∧
        ∫ x, shortKernel d ((d : ℝ) - 2) a p R ε x ∂torusHaar d ≤ M ∧
          LapBound (shortKernel d ((d : ℝ) - 2) a p R ε) ε K a := by
  have h3d : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 ≤ (d : ℝ) - 2 := by linarith
  have hspos : 0 < (d : ℝ) - 2 := by linarith
  have hsd : (d : ℝ) - 2 < d := by linarith
  have hpR : ((d : ℝ) - ((d : ℝ) - 2)) / 2 < p := by
    have : ((d : ℝ) - ((d : ℝ) - 2)) / 2 = 1 := by ring
    rw [this]; exact_mod_cast hp
  obtain ⟨c', C', hc', hcC', hprof⟩ := short_profile d ((d : ℝ) - 2) a (by omega) hs hsd ha p hpR
  obtain ⟨K, hK⟩ := short_lapBound (d := d) (by omega) a ha p hp hR
  have hVmax : 0 < (d : ℝ) / 4 + R ^ 2 := by positivity
  have hw0 : 0 < wbar p R ((d : ℝ) / 4 + R ^ 2) := wbar_pos hR hVmax
  have hw1 : wbar p R ((d : ℝ) / 4 + R ^ 2) ≤ 1 := wbar_le_one hR hVmax
  obtain ⟨_, hS0, _, _, _⟩ :=
    shortKernel_regular d ((d : ℝ) - 2) a (by omega) hs hsd ha p hpR hR 0
  have hM : 0 ≤ shortMass d ((d : ℝ) - 2) a p R := by
    unfold shortMass
    exact integral_nonneg (hS0)
  refine ⟨c' * wbar p R ((d : ℝ) / 4 + R ^ 2), C', shortMass d ((d : ℝ) - 2) a p R, K,
    mul_pos hc' hw0, (mul_le_of_le_one_right hc'.le hw1).trans hcC', hM, fun ε hεR => ?_⟩
  refine ⟨fun x hx => ?_, ?_, hK ε⟩
  · have hV : 0 < torusDist x ^ 2 + (ε : ℝ) := by
      rcases hx with h | h
      · have : (0 : ℝ) < ε := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h)
        positivity
      · have := torusDist_pos h
        positivity
    obtain ⟨h1, h2⟩ := hprof R hR hR1 ε hεR x hx
    rw [profile_pos_eq hspos hR hV, neg_div] at h1 h2
    have hP : 0 ≤ (torusDist x ^ 2 + (ε : ℝ)) ^ (-(((d : ℝ) - 2) / 2)) :=
      Real.rpow_nonneg hV.le _
    have hVle : torusDist x ^ 2 + (ε : ℝ) ≤ (d : ℝ) / 4 + R ^ 2 := by
      have := torusDist_sq_le x
      linarith
    have hwlo := wbar_anti (p := p) hR hV hVle
    have hwhi := wbar_le_one (p := p) hR hV
    have hC' : 0 ≤ C' := hc'.le.trans hcC'
    constructor
    · have := mul_le_mul_of_nonneg_left hwlo (mul_nonneg hc'.le hP)
      nlinarith
    · have := mul_le_mul_of_nonneg_left hwhi (mul_nonneg hC' hP)
      nlinarith
  · exact (shortKernel_regular d ((d : ℝ) - 2) a (by omega) hs hsd ha p hpR hR ε).2.2.2.2.le

theorem doubling_of_profile {d : ℕ} {G : Torus d → ℝ} {s c C ε : ℝ} (hs : 0 ≤ s) (hc : 0 < c)
    (hε : 0 < ε)
    (hprof : ∀ x : Torus d, c * (torusDist x ^ 2 + ε) ^ (-(s / 2)) ≤ G x ∧
      G x ≤ C * (torusDist x ^ 2 + ε) ^ (-(s / 2))) :
    Doubling G (2 ^ s * C / c) := by
  intro x y z hxy
  have hP : ∀ w : Torus d, 0 < torusDist w ^ 2 + ε := fun w => by positivity
  have hP0 : 0 < (torusDist (0 : Torus d) ^ 2 + ε) ^ (-(s / 2)) := Real.rpow_pos_of_pos (hP 0) _
  have hCc : c ≤ C := le_of_mul_le_mul_right ((hprof 0).1.trans (hprof 0).2) hP0
  have hCnn : 0 ≤ C := hc.le.trans hCc
  have hu := hP (x - z)
  have hv := hP (y - z)
  have h1 : torusDist (y - z) ^ 2 ≤ (2 * torusDist (x - z)) ^ 2 :=
    pow_le_pow_left₀ (torusDist_nonneg _) hxy 2
  have huv : torusDist (y - z) ^ 2 + ε ≤ 4 * (torusDist (x - z) ^ 2 + ε) := by nlinarith
  have h2s : 0 < (2 : ℝ) ^ s := by positivity
  have hexp : (torusDist (x - z) ^ 2 + ε) ^ (-(s / 2)) ≤
      2 ^ s * (torusDist (y - z) ^ 2 + ε) ^ (-(s / 2)) := by
    have h3 : (4 * (torusDist (x - z) ^ 2 + ε)) ^ (-(s / 2)) ≤
        (torusDist (y - z) ^ 2 + ε) ^ (-(s / 2)) :=
      Real.rpow_le_rpow_of_nonpos hv huv (by linarith)
    have h4 : (4 * (torusDist (x - z) ^ 2 + ε)) ^ (-(s / 2)) =
        ((2 : ℝ) ^ s)⁻¹ * (torusDist (x - z) ^ 2 + ε) ^ (-(s / 2)) := by
      rw [Real.mul_rpow (by norm_num) hu.le, ← Real.rpow_neg (by norm_num)]
      congr 1
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    rw [h4] at h3
    calc (torusDist (x - z) ^ 2 + ε) ^ (-(s / 2))
        = 2 ^ s * (((2 : ℝ) ^ s)⁻¹ * (torusDist (x - z) ^ 2 + ε) ^ (-(s / 2))) := by
          field_simp
      _ ≤ 2 ^ s * (torusDist (y - z) ^ 2 + ε) ^ (-(s / 2)) :=
          mul_le_mul_of_nonneg_left h3 h2s.le
  calc G (x - z) ≤ C * (torusDist (x - z) ^ 2 + ε) ^ (-(s / 2)) := (hprof _).2
    _ ≤ C * (2 ^ s * (torusDist (y - z) ^ 2 + ε) ^ (-(s / 2))) :=
        mul_le_mul_of_nonneg_left hexp hCnn
    _ = (2 ^ s * C / c) * (c * (torusDist (y - z) ^ 2 + ε) ^ (-(s / 2))) := by
        field_simp
    _ ≤ (2 ^ s * C / c) * G (y - z) :=
        mul_le_mul_of_nonneg_left (hprof _).1 (div_nonneg (mul_nonneg h2s.le hCnn) hc.le)

theorem hs_doubling (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (p : ℕ) (hp : 1 < p) {R : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1 / 16) :
    ∃ D : ℝ, 0 < D ∧ ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) ≤ R ^ 2 →
      Doubling (shortKernel d ((d : ℝ) - 2) a p R ε) D := by
  obtain ⟨c, C, M, K, hc, hcC, hM, h⟩ := hs_profile d hd a ha p hp hR hR1
  have h3d : (3 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨2 ^ ((d : ℝ) - 2) * C / c, div_pos (mul_pos (by positivity) (hc.trans_le hcC)) hc,
    fun ε hε hεR => ?_⟩
  exact doubling_of_profile (by linarith) hc (NNReal.coe_pos.2 hε)
    (fun x => (h ε hεR).1 x (Or.inl hε.ne'))

theorem replacement_core_bounds (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (p : ℕ) (hp : 1 < p)
    {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1 / 16) :
    ∃ M K C : ℝ, 0 ≤ M ∧ 0 ≤ C ∧ ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) ≤ R ^ 2 →
      ∫ x, shortKernel d ((d : ℝ) - 2) a p R ε x ∂torusHaar d ≤ M ∧
      LapBound (shortKernel d ((d : ℝ) - 2) a p R ε) ε K a ∧
      ∀ x : Torus d, torusDist x ≤ Real.sqrt ε →
        shortKernel d ((d : ℝ) - 2) a p R ε x ≤ C * (1 + min 1 (ε : ℝ) * hk d (ε : ℝ) x) ∧
        C * (1 + min 1 (ε : ℝ) * hk d (ε : ℝ) x) ≤ C * (1 + hk d (ε : ℝ) x) := by
  obtain ⟨c, C, M, K, hc, hcC, hM, h⟩ := hs_profile d hd a ha p hp hR hR1
  have h3d : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set κ0 : ℝ := (4 * Real.pi) ^ (-((d : ℝ) / 2)) * Real.exp (-(1 / 4)) with hκ0
  have hκ0pos : 0 < κ0 := by positivity
  refine ⟨M, K, C / κ0, hM, div_nonneg (hc.le.trans hcC) hκ0pos.le, fun ε hε hεR => ?_⟩
  obtain ⟨hprof, hint, hlap⟩ := h ε hεR
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  have hR2 : R ^ 2 ≤ 1 := by nlinarith
  have hε1 : (ε : ℝ) ≤ 1 := hεR.trans hR2
  refine ⟨hint, hlap, fun x hx => ⟨?_, ?_⟩⟩
  · have hxε : torusDist x ^ 2 ≤ ε := by
      have := pow_le_pow_left₀ (torusDist_nonneg x) hx 2
      rwa [Real.sq_sqrt hε'.le] at this
    obtain ⟨_, hupp⟩ := hprof x (Or.inl hε.ne')
    have hP : (torusDist x ^ 2 + (ε : ℝ)) ^ (-(((d : ℝ) - 2) / 2)) ≤
        (ε : ℝ) ^ (-(((d : ℝ) - 2) / 2)) :=
      Real.rpow_le_rpow_of_nonpos hε' (by nlinarith [sq_nonneg (torusDist x)])
        (by linarith)
    have hC0 : 0 ≤ C := hc.le.trans hcC
    have hpow : (ε : ℝ) ^ (-(((d : ℝ) - 2) / 2)) = ε * (ε : ℝ) ^ (-((d : ℝ) / 2)) := by
      have e : -(((d : ℝ) - 2) / 2) = 1 + (-((d : ℝ) / 2)) := by ring
      rw [e, Real.rpow_add hε', Real.rpow_one]
    have hhk := hk_lower (d := d) hε' x
    have hexp : Real.exp (-(1 / 4)) ≤ Real.exp (-(torusDist x ^ 2 / (4 * (ε : ℝ)))) := by
      apply Real.exp_le_exp.2
      have : torusDist x ^ 2 / (4 * (ε : ℝ)) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    have hhk2 : κ0 * (ε : ℝ) ^ (-((d : ℝ) / 2)) ≤ hk d (ε : ℝ) x := by
      refine le_trans ?_ hhk
      rw [hκ0]
      have hpos : 0 < (4 * Real.pi) ^ (-((d : ℝ) / 2)) * (ε : ℝ) ^ (-((d : ℝ) / 2)) := by positivity
      calc (4 * Real.pi) ^ (-((d : ℝ) / 2)) * Real.exp (-(1 / 4)) * (ε : ℝ) ^ (-((d : ℝ) / 2))
          = ((4 * Real.pi) ^ (-((d : ℝ) / 2)) * (ε : ℝ) ^ (-((d : ℝ) / 2))) * Real.exp (-(1 / 4)) := by
            ring
        _ ≤ ((4 * Real.pi) ^ (-((d : ℝ) / 2)) * (ε : ℝ) ^ (-((d : ℝ) / 2))) *
            Real.exp (-(torusDist x ^ 2 / (4 * (ε : ℝ)))) :=
            mul_le_mul_of_nonneg_left hexp hpos.le
    have hmin : min 1 (ε : ℝ) = ε := min_eq_right hε1
    rw [hmin]
    have hS : shortKernel d ((d : ℝ) - 2) a p R ε x ≤ C * (ε * (ε : ℝ) ^ (-((d : ℝ) / 2))) := by
      calc shortKernel d ((d : ℝ) - 2) a p R ε x
          ≤ C * (torusDist x ^ 2 + (ε : ℝ)) ^ (-(((d : ℝ) - 2) / 2)) := hupp
        _ ≤ C * (ε : ℝ) ^ (-(((d : ℝ) - 2) / 2)) := mul_le_mul_of_nonneg_left hP hC0
        _ = C * (ε * (ε : ℝ) ^ (-((d : ℝ) / 2))) := by rw [hpow]
    have h5 : (ε : ℝ) * ((ε : ℝ) ^ (-((d : ℝ) / 2))) ≤ (ε : ℝ) * hk d (ε : ℝ) x / κ0 := by
      rw [le_div_iff₀ hκ0pos]
      have := mul_le_mul_of_nonneg_left hhk2 hε'.le
      linarith
    calc shortKernel d ((d : ℝ) - 2) a p R ε x
        ≤ C * (ε * (ε : ℝ) ^ (-((d : ℝ) / 2))) := hS
      _ ≤ C * ((ε : ℝ) * hk d (ε : ℝ) x / κ0) := mul_le_mul_of_nonneg_left h5 hC0
      _ = C / κ0 * ((ε : ℝ) * hk d (ε : ℝ) x) := by field_simp
      _ ≤ C / κ0 * (1 + (ε : ℝ) * hk d (ε : ℝ) x) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hC0 hκ0pos.le)
  · have hk0 : 0 < hk d (ε : ℝ) x := hk_pos hε' x
    have hmin : min 1 (ε : ℝ) ≤ 1 := min_le_left _ _
    have hC0 : 0 ≤ C / κ0 := div_nonneg (hc.le.trans hcC) hκ0pos.le
    refine mul_le_mul_of_nonneg_left ?_ hC0
    nlinarith

end UniformLSI.Lib.Seeds

end
