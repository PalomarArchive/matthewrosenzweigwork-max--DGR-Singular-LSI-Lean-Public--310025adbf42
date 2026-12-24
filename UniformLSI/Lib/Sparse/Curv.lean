module

public import Mathlib
public import UniformLSI.Lib.Sparse.Kern
public import UniformLSI.Lib.Mobile.CoverCurv
public import UniformLSI.Lib.Mobile.CoverNorm
public import UniformLSI.Lib.Mobile.BlockEst
public import UniformLSI.Lib.Mobile.IBP

/-!
# Pointwise two-label curvature

For the unweighted radial pair block at scale `4ℓ` and the short core `S_ε`, the pair part of
`-B : D²V` is at least `c ℓ^{-d} 1_{ℓ ≤ r < 2ℓ} - C`, whenever `√ε ≤ 2ℓ`.
-/

@[expose] public section

open MeasureTheory Filter Topology Matrix
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

namespace UniformLSI.Lib.Sparse

open UniformLSI UniformLSI.Lib.Calculus UniformLSI.Lib.Mobile UniformLSI.Lib.GroundState
open UniformLSI.Lib.PosSplit

noncomputable section

variable {d : ℕ}

theorem abs_entry_of_quad {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {C : ℝ}
    (hC0 : 0 ≤ C) (hs : A.transpose = A) (hq : ∀ ξ : ι → ℝ, |ξ ⬝ᵥ A *ᵥ ξ| ≤ C * (ξ ⬝ᵥ ξ))
    (i j : ι) : |A i j| ≤ 3 * C := by
  set A' : Matrix ι ι ℝ := A + C • (1 : Matrix ι ι ℝ) with hA'
  have hs' : A'.transpose = A' := by
    rw [hA', Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hs]
  have hq' : ∀ ξ : ι → ℝ, ξ ⬝ᵥ A' *ᵥ ξ = ξ ⬝ᵥ A *ᵥ ξ + C * (ξ ⬝ᵥ ξ) := by
    intro ξ
    rw [hA', Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
  have h0 : ∀ ξ : ι → ℝ, 0 ≤ ξ ⬝ᵥ A' *ᵥ ξ := fun ξ => by
    rw [hq']
    have := hq ξ
    linarith [neg_abs_le (ξ ⬝ᵥ A *ᵥ ξ)]
  have h1 : ∀ ξ : ι → ℝ, ξ ⬝ᵥ A' *ᵥ ξ ≤ (2 * C) * (ξ ⬝ᵥ ξ) := fun ξ => by
    rw [hq']
    have := hq ξ
    linarith [le_abs_self (ξ ⬝ᵥ A *ᵥ ξ)]
  have h := abs_entry_le hs' h0 h1 i j
  have e : A i j = A' i j - C * (1 : Matrix ι ι ℝ) i j := by
    simp [hA']
  rw [e, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * C)] at *
  have h1ij : |(1 : Matrix ι ι ℝ) i j| ≤ 1 := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  calc |A' i j - C * (1 : Matrix ι ι ℝ) i j| ≤ |A' i j| + |C * (1 : Matrix ι ι ℝ) i j| :=
        abs_sub _ _
    _ ≤ 2 * C + C * 1 := by
        rw [abs_mul, abs_of_nonneg hC0]
        exact add_le_add h (mul_le_mul_of_nonneg_left h1ij hC0)
    _ = 3 * C := by ring

/-- Entry bound for the two-label block. -/
theorem Eblock_entry_bound {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) :
    ∃ CE : ℝ, 0 ≤ CE ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 / 4 → ∀ L : ℝ, 1 ≤ L → ∀ (y : Cover d 2)
      (i j : Fin d), |Eblock d 2 b ℓ L y 0 1 i j| ≤ CE := by
  obtain ⟨C, hC0, hC⟩ := Eell_norm_bound d hb
  refine ⟨3 * C, by positivity, fun ℓ hℓ hℓ1 L hL y i j => ?_⟩
  have h := abs_entry_of_quad hC0 (Eell_symm hb 2 hℓ hℓ1 hL y) (hC 2 ℓ L hℓ hℓ1 hL y) (0, i) (1, j)
  have e : Eell d 2 b ℓ L y (0, i) (1, j) = Eblock d 2 b ℓ L y 0 1 i j := by
    simp [Eell]
  rwa [e] at h

theorem pairO_empty : ((Finset.univ : Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide

theorem aW_two (b : Torus d → ℝ) (ℓ L : ℝ) (X : Config d 2) (z : Torus d) :
    aW b ℓ L X 0 1 z = 1 := by
  simp [aW, nW, pairO_empty]

theorem fprof2_nonneg (t : ℝ) : 0 ≤ fprof2 t := by
  unfold fprof2
  split_ifs with h
  · have : 0 ≤ 1 - t := by linarith
    positivity
  · exact le_rfl

theorem gaussMass_nonneg (τ r : ℝ) (hτ : 0 < τ) : 0 ≤ gaussMass d τ r :=
  setIntegral_nonneg Metric.isOpen_ball.measurableSet fun z _ => gaussE_nonneg d hτ z

theorem liftE_posE_sub' (y : Cover d 2) :
    liftE d (posE y 0 - posE y 1) = coverProj y 0 - coverProj y 1 := by
  rw [liftE_sub]; rfl

/-- **Pointwise pair curvature.** -/
theorem pair_curv (d : ℕ) (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 1 < p) {R : ℝ}
    (hR : 0 < R) {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ CE qlo qhi M : ℝ, 0 ≤ CE → 0 < qlo → qlo ≤ qhi → 0 ≤ M →
      CE * d ^ 2 * qhi ≤ M * qlo ^ 2 →
      (∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 / 4 → ∀ (y : Cover d 2) (i j : Fin d),
        |Eblock d 2 b ℓ L y 0 1 i j| ≤ CE) →
      ∃ c1 C3 : ℝ, 0 < c1 ∧ 0 ≤ C3 ∧ ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) ≤ 1 → ∀ ℓ : ℝ, 0 < ℓ →
        ℓ ≤ 1 / 16 → Real.sqrt ε ≤ 2 * ℓ → ∀ (y : Cover d 2) (qa qb : ℝ), qlo ≤ qa → qa ≤ qhi →
        qlo ≤ qb → qb ≤ qhi → coverProj y 0 ≠ coverProj y 1 →
        c1 * ℓ ^ (-(d : ℝ)) *
            (if ℓ ≤ torusDist (coverProj y 0 - coverProj y 1) ∧
              torusDist (coverProj y 0 - coverProj y 1) < 2 * ℓ then 1 else 0) - C3 ≤
          -(M * (1 / qa + 1 / qb)) *
              ∑ i, hessT (shortKernel d ((d : ℝ) - 2) a p R ε)
                (coverProj y 0 - coverProj y 1) i i +
            2 / (qa * qb) * ∑ i, ∑ j, Eblock d 2 b (4 * ℓ) L y 0 1 i j *
              hessT (shortKernel d ((d : ℝ) - 2) a p R ε) (coverProj y 0 - coverProj y 1) i j := by
  obtain ⟨L1, c, hL1, hc, Hc⟩ := Eell_curvature d hd a ha hb
  obtain ⟨L2, c', hL2, hc', Ha⟩ := Eell_curvature_annulus d hd a ha hb
  refine ⟨max L1 L2, hL1.trans (le_max_left _ _), ?_⟩
  intro CE qlo qhi M hCE hqlo hqlh hM hMq hE
  obtain ⟨CR, hCR, HR⟩ := short_hess_chart d hd ha hp hR
  obtain ⟨K, hK0, HK⟩ := short_lapE_le d hd ha hp hR
  obtain ⟨g0, hg0, Hg⟩ := gaussMass_lower d (by omega)
  have hqhi : 0 < qhi := hqlo.trans_le hqlh
  set c1 : ℝ := 2 * g0 * c' * 2 ^ (-(d : ℝ)) / qhi ^ 2 with hc1
  set C3 : ℝ := 2 * M * K / qlo + 2 * M * d * CR / qlo + 2 * d ^ 2 * CE * CR / qlo ^ 2 with hC3
  refine ⟨c1, C3, by positivity, by positivity, ?_⟩
  intro ε hε hε1 ℓ hℓ hℓ16 hsq y qa qb h1 h2 h3 h4 hne
  set S := shortKernel d ((d : ℝ) - 2) a p R ε with hS
  set t := coverProj y 0 - coverProj y 1 with ht
  set r := torusDist t with hr
  set w := torusRep d t with hwdef
  have hw : ‖w‖ = r := (torusRep_spec d t).2
  have hwt : liftE d w = t := (torusRep_spec d t).1
  have ht0 : t ≠ 0 := sub_ne_zero.mpr hne
  have hw0 : w ≠ 0 := fun h => ht0 (by rw [← hwt, h, liftE_zero'])
  have hr0 : 0 < r := by rw [← hw]; exact norm_pos_iff.mpr hw0
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hqa : 0 < qa := hqlo.trans_le h1
  have hqb : 0 < qb := hqlo.trans_le h3
  set lap := ∑ i, hessT S t i i with hlap
  have hlapK : lap ≤ K := HK ε hε w
  set s1 : ℝ := 1 / qa + 1 / qb with hs1
  have hs1lo : 2 / qhi ≤ s1 := by
    have : 1 / qhi ≤ 1 / qa := one_div_le_one_div_of_le hqa h2
    have : 1 / qhi ≤ 1 / qb := one_div_le_one_div_of_le hqb h4
    rw [hs1]; linarith [show 2 / qhi = 1 / qhi + 1 / qhi by ring]
  have hs1hi : s1 ≤ 2 / qlo := by
    have : 1 / qa ≤ 1 / qlo := one_div_le_one_div_of_le hqlo h1
    have : 1 / qb ≤ 1 / qlo := one_div_le_one_div_of_le hqlo h3
    rw [hs1]; linarith [show 2 / qlo = 1 / qlo + 1 / qlo by ring]
  have hs10 : 0 ≤ s1 := le_trans (by positivity) hs1lo
  set k : ℝ := 2 / (qa * qb) with hk
  have hk0 : 0 ≤ k := by positivity
  have hklo : k ≤ 2 / qlo ^ 2 := by
    rw [hk]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    rw [sq]; exact mul_le_mul h1 h3 hqlo.le hqa.le
  have hkhi : 2 / qhi ^ 2 ≤ k := by
    rw [hk]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    rw [sq]; exact mul_le_mul h2 h4 hqb.le hqhi.le
  have hMK : -(M * s1) * lap ≥ -(2 * M * K / qlo) := by
    have e1 : M * s1 * lap ≤ M * s1 * K := mul_le_mul_of_nonneg_left hlapK (by positivity)
    have e2 : M * s1 * K ≤ M * (2 / qlo) * K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1hi hM) hK0
    have e3 : M * (2 / qlo) * K = 2 * M * K / qlo := by ring
    linarith
  have hC3a : 2 * M * K / qlo ≤ C3 := by
    rw [hC3]
    have : 0 ≤ 2 * M * d * CR / qlo := by positivity
    have : 0 ≤ 2 * d ^ 2 * CE * CR / qlo ^ 2 := by positivity
    linarith
  by_cases hfar : 4 * ℓ ≤ r
  · -- far: the block vanishes
    have hE0 : ∀ i j, Eblock d 2 b (4 * ℓ) (max L1 L2) y 0 1 i j = 0 := by
      intro i j
      have hz := Eblk_zero_of_far (d := d) (by positivity : (0 : ℝ) < 4 * ℓ) (by linarith)
        (isSmoothTorus_aW hb (4 * ℓ) (max L1 L2) y 0 1) (posE y 0) (posE y 1)
        (by rw [liftE_posE_sub']; exact hfar)
      unfold Eblock
      rw [hz]; rfl
    have hann : ¬(ℓ ≤ r ∧ r < 2 * ℓ) := fun h => by linarith [h.2]
    rw [Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => by rw [hE0 i j, zero_mul])),
      mul_zero, add_zero, ite_eq_right_iff.2 (fun h => absurd h hann), mul_zero, zero_sub]
    linarith
  replace hfar : r < 4 * ℓ := lt_of_not_ge hfar
  have hw4 : ‖w‖ ≤ 1 / 4 := by rw [hw]; linarith
  set N2 : Fin d → Fin d → ℝ := fun i j => fderiv ℝ (fderiv ℝ (newtonHeat d a ε)) w
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) with hN2
  set γ : ℝ := gaussE d ε w with hγ
  have hγ0 : 0 ≤ γ := gaussE_nonneg d hε' w
  have hH : ∀ i j, |hessT S t i j - N2 i j| ≤ CR := fun i j =>
    HR ε hε hε1 w hw4 i j
  set E' : Fin d → Fin d → ℝ := fun i j => Eblock d 2 b (4 * ℓ) (max L1 L2) y 0 1 i j
    with hE'def
  have hEb : ∀ i j, |E' i j| ≤ CE := fun i j =>
    hE (4 * ℓ) (by positivity) (by linarith) y i j
  -- the Laplacian
  set SR : ℝ := ∑ i, (hessT S t i i - N2 i i) with hSR
  have elap : lap = -(a * γ) + SR := by
    rw [hlap, hSR, Finset.sum_sub_distrib, hN2]
    simp only
    rw [newtonHeat_trace hd a hε' hw0]
    ring
  have hSRb : |SR| ≤ d * CR := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |hessT S t i i - N2 i i| ≤ ∑ _i : Fin d, CR := Finset.sum_le_sum fun i _ => hH i i
      _ = d * CR := by simp
  -- the contraction
  set Φc : ℝ := ∑ i, ∑ j, E' i j * fderiv ℝ (fderiv ℝ (newtonPot d a)) w
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) with hΦc
  set Qw : ℝ := ∑ i, ∑ j, E' i j * (w i * w j / ‖w‖ ^ 2) with hQw
  set SER : ℝ := ∑ i, ∑ j, E' i j * (hessT S t i j - N2 i j) with hSER
  have econ : ∑ i, ∑ j, E' i j * hessT S t i j =
      gaussMass d ε ‖w‖ * Φc - a * γ * Qw + SER := by
    have h := newtonHeat_contract hd a hε' hw0 (fun i j => E' i j)
    have e2 : ∑ i, ∑ j, E' i j * hessT S t i j =
        ∑ i, ∑ j, E' i j * N2 i j + SER := by
      rw [hSER, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e2, hN2]
    simp only
    rw [h]
  have hwi : ∀ i, |w i| ≤ ‖w‖ := fun i => by
    have := EuclideanSpace.norm_eq w
    rw [this, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have : (w i) ^ 2 = ‖w i‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    rw [this]
    exact Finset.single_le_sum (f := fun j => ‖w j‖ ^ 2) (fun j _ => by positivity)
      (Finset.mem_univ i)
  have hQwb : |Qw| ≤ d ^ 2 * CE := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hn2 : 0 < ‖w‖ ^ 2 := by positivity
    calc ∑ i, |∑ j, E' i j * (w i * w j / ‖w‖ ^ 2)|
        ≤ ∑ i, ∑ j, |E' i j * (w i * w j / ‖w‖ ^ 2)| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, CE := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          have hq1 : |w i * w j / ‖w‖ ^ 2| ≤ 1 := by
            rw [abs_div, abs_mul, abs_of_pos hn2, div_le_one hn2, sq]
            exact mul_le_mul (hwi i) (hwi j) (abs_nonneg _) (norm_nonneg _)
          calc |E' i j| * |w i * w j / ‖w‖ ^ 2| ≤ CE * 1 :=
                mul_le_mul (hEb i j) hq1 (abs_nonneg _) hCE
            _ = CE := mul_one _
      _ = d ^ 2 * CE := by simp; ring
  have hSERb : |SER| ≤ d ^ 2 * CE * CR := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |∑ j, E' i j * (hessT S t i j - N2 i j)|
        ≤ ∑ i, ∑ j, |E' i j * (hessT S t i j - N2 i j)| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, CE * CR := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hEb i j) (hH i j) (abs_nonneg _) hCE
      _ = d ^ 2 * CE * CR := by simp; ring
  -- curvature of the Newton part
  have hdist : torusDist (coverProj y 0 - coverProj y 1) = r := rfl
  have hΦ0 : 0 ≤ Φc := by
    have key := Hc 2 (4 * ℓ) (max L1 L2) (by positivity) (by linarith) (le_max_left _ _) y 0 1
      (by decide) r hdist hr0 (by linarith)
    rw [aW_two, aW_two] at key
    have : 0 ≤ c * ((1 + 1) / 2) * (r ^ 2 / (4 * ℓ) ^ 2 * fprof2 (r ^ 2 / (4 * ℓ) ^ 2)) *
        r ^ (-(d : ℝ)) := by
      have := fprof2_nonneg (r ^ 2 / (4 * ℓ) ^ 2)
      have : 0 ≤ r ^ (-(d : ℝ)) := Real.rpow_nonneg hr0.le _
      positivity
    exact this.trans key
  have hgm0 : 0 ≤ gaussMass d ε ‖w‖ := gaussMass_nonneg _ _ hε'
  -- assemble
  have hbr : 0 ≤ M * s1 - k * Qw := by
    have e1 : k * Qw ≤ (2 / qlo ^ 2) * (d ^ 2 * CE) := by
      calc k * Qw ≤ k * |Qw| := mul_le_mul_of_nonneg_left (le_abs_self _) hk0
        _ ≤ (2 / qlo ^ 2) * (d ^ 2 * CE) :=
            mul_le_mul hklo hQwb (abs_nonneg _) (by positivity)
    have e2 : (2 / qlo ^ 2) * (d ^ 2 * CE) ≤ M * (2 / qhi) := by
      rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ (by positivity) hqhi]
      linarith only [hMq]
    have e3 : M * (2 / qhi) ≤ M * s1 := mul_le_mul_of_nonneg_left hs1lo hM
    linarith
  have hT1 : 0 ≤ a * γ * (M * s1 - k * Qw) := by positivity
  have hT2 : M * s1 * SR ≤ 2 * M * d * CR / qlo := by
    calc M * s1 * SR ≤ M * s1 * |SR| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ ≤ M * (2 / qlo) * (d * CR) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs1hi hM) hSRb (abs_nonneg _) (by positivity)
      _ = 2 * M * d * CR / qlo := by ring
  have hT3 : -(2 * d ^ 2 * CE * CR / qlo ^ 2) ≤ k * SER := by
    have : k * |SER| ≤ (2 / qlo ^ 2) * (d ^ 2 * CE * CR) :=
      mul_le_mul hklo hSERb (abs_nonneg _) (by positivity)
    have : -(k * |SER|) ≤ k * SER := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) hk0
    have e : (2 / qlo ^ 2) * (d ^ 2 * CE * CR) = 2 * d ^ 2 * CE * CR / qlo ^ 2 := by ring
    linarith
  have hT4 : c1 * ℓ ^ (-(d : ℝ)) * (if ℓ ≤ r ∧ r < 2 * ℓ then 1 else 0) ≤
      k * (gaussMass d ε ‖w‖ * Φc) := by
    split_ifs with hann
    · -- annulus
      have key := Ha 2 (4 * ℓ) (max L1 L2) (by positivity) (by linarith) (le_max_right _ _) y 0 1
        (by decide) r hdist (by linarith [hann.1]) (by linarith [hann.2])
      rw [aW_two, aW_two] at key
      have hrd : (2 * ℓ) ^ (-(d : ℝ)) ≤ r ^ (-(d : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hr0 hann.2.le (by simp)
      have e2 : (2 * ℓ) ^ (-(d : ℝ)) = 2 ^ (-(d : ℝ)) * ℓ ^ (-(d : ℝ)) :=
        Real.mul_rpow (by norm_num) hℓ.le
      have hΦl : c' * 2 ^ (-(d : ℝ)) * ℓ ^ (-(d : ℝ)) ≤ Φc := by
        calc c' * 2 ^ (-(d : ℝ)) * ℓ ^ (-(d : ℝ)) = c' * (2 * ℓ) ^ (-(d : ℝ)) := by
              rw [e2]; ring
          _ ≤ c' * r ^ (-(d : ℝ)) := mul_le_mul_of_nonneg_left hrd hc'.le
          _ = c' * ((1 + 1) / 2) * r ^ (-(d : ℝ)) := by ring
          _ ≤ Φc := key
      have hgm : g0 ≤ gaussMass d ε ‖w‖ := by
        refine Hg ε ‖w‖ hε' ?_ (norm_nonneg _)
        have h2l : 2 * ℓ ≤ 2 * ‖w‖ := by rw [hw]; linarith [hann.1]
        have hsq2 : (ε : ℝ) = Real.sqrt ε ^ 2 := (Real.sq_sqrt hε'.le).symm
        calc (ε : ℝ) = Real.sqrt ε ^ 2 := hsq2
          _ ≤ (2 * ‖w‖) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hsq.trans h2l) 2
          _ = 4 * ‖w‖ ^ 2 := by ring
      have hpos1 : 0 ≤ c' * 2 ^ (-(d : ℝ)) * ℓ ^ (-(d : ℝ)) := by
        have : 0 ≤ (2 : ℝ) ^ (-(d : ℝ)) := Real.rpow_nonneg (by norm_num) _
        have : 0 ≤ ℓ ^ (-(d : ℝ)) := Real.rpow_nonneg hℓ.le _
        positivity
      calc c1 * ℓ ^ (-(d : ℝ)) * 1 =
            (2 / qhi ^ 2) * (g0 * (c' * 2 ^ (-(d : ℝ)) * ℓ ^ (-(d : ℝ)))) := by
            rw [hc1]; ring
        _ ≤ k * (gaussMass d ε ‖w‖ * Φc) :=
            mul_le_mul hkhi (mul_le_mul hgm hΦl hpos1 hgm0) (by positivity) hk0
    · rw [mul_zero]; positivity
  rw [elap, econ]
  calc c1 * ℓ ^ (-(d : ℝ)) * (if ℓ ≤ r ∧ r < 2 * ℓ then 1 else 0) - C3
      ≤ k * (gaussMass d ε ‖w‖ * Φc) - (2 * M * d * CR / qlo + 2 * d ^ 2 * CE * CR / qlo ^ 2) := by
        rw [hC3]
        have : 0 ≤ 2 * M * K / qlo := by positivity
        linarith
    _ ≤ -(M * s1) * (-(a * γ) + SR) + k * (gaussMass d ε ‖w‖ * Φc - a * γ * Qw + SER) := by
        have eR : -(M * s1) * (-(a * γ) + SR) + k * (gaussMass d ε ‖w‖ * Φc - a * γ * Qw + SER) =
            a * γ * (M * s1 - k * Qw) - M * s1 * SR + k * (gaussMass d ε ‖w‖ * Φc) + k * SER := by
          ring
        rw [eR]
        linarith
end

end UniformLSI.Lib.Sparse
