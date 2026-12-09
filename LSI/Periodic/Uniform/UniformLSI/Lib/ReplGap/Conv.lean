module

public import Mathlib
public import UniformLSI.Lib.ReplGap.Energy

/-!
# Replacement dynamics: convolution forms on the torus

For an integrable even kernel `k` and bounded measurable `F, G` on `𝕋^d`, the bilinear form
`⟨F, k ∗ G⟩ = ∫ F(z) ∫ k(z - v) G(v) dv dz`:

* Schur/Young: `⟨F, k ∗ F⟩ ≤ (∫ k) ‖F‖²` for `k ≥ 0`;
* Fourier positivity: `⟨F, k ∗ F⟩ ≥ 0` when every Fourier coefficient of `k` is nonnegative
  (Parseval, and `(k ∗ F)^ = k̂ F̂`);
* the bounds `-r(t) ‖F‖² ≤ ⟨F, T F⟩ ≤ t c ‖F‖²` for `T` the convolution by `1 - e^{-t g}`,
  and the off-diagonal bound for a family `F_1, …, F_N`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ComplexConjugate

namespace UniformLSI.Lib.ReplGap

open UniformLSI UniformLSI.Lib.CondPI

variable {d N : ℕ}

/-! ### The bilinear convolution form -/

/-- `⟨F, k ∗ G⟩ = ∫ F(z) ∫ k(z - v) G(v) dv dz`. -/
noncomputable def bilK (k F G : Torus d → ℝ) : ℝ :=
  ∫ z, F z * ∫ v, k (z - v) * G v ∂torusHaar d ∂torusHaar d

section Kernel

variable {k l F G : Torus d → ℝ}

theorem integrable_kernel_prod (hkm : Measurable k) (hki : Integrable k (torusHaar d)) :
    Integrable (fun p : Torus d × Torus d => k (p.1 - p.2))
      ((torusHaar d).prod (torusHaar d)) := by
  have hm : Measurable (fun p : Torus d × Torus d => k (p.1 - p.2)) :=
    hkm.comp (measurable_fst.sub measurable_snd)
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun v => hki.comp_sub_right v, ?_⟩
  refine (integrable_const (∫ z, ‖k z‖ ∂torusHaar d)).congr (Eventually.of_forall fun v => ?_)
  exact (integral_sub_right_eq_self (fun z => ‖k z‖) v).symm

theorem integrable_kernel_mul' (hkm : Measurable k) (hki : Integrable k (torusHaar d))
    {H : Torus d × Torus d → ℝ} (hH : BM H) :
    Integrable (fun p : Torus d × Torus d => k (p.1 - p.2) * H p)
      ((torusHaar d).prod (torusHaar d)) := by
  obtain ⟨C, -, hC⟩ := hH.exists_bound
  exact (integrable_kernel_prod hkm hki).mul_bdd hH.1.aestronglyMeasurable
    (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hC p)

theorem integrable_kernel_mul (hkm : Measurable k) (hki : Integrable k (torusHaar d))
    (hF : BM F) (hG : BM G) :
    Integrable (fun p : Torus d × Torus d => k (p.1 - p.2) * (F p.1 * G p.2))
      ((torusHaar d).prod (torusHaar d)) :=
  integrable_kernel_mul' hkm hki (H := fun p => F p.1 * G p.2)
    ((hF.comp measurable_fst).mul (hG.comp measurable_snd))

theorem kernel_slice_eq (hke : ∀ x, k (-x) = k x) (z : Torus d) :
    (fun v => k (z - v)) = fun v => k (v - z) :=
  funext fun v => by rw [← neg_sub, hke]

theorem integrable_kernel_slice (hke : ∀ x, k (-x) = k x) (hki : Integrable k (torusHaar d))
    (z : Torus d) : Integrable (fun v => k (z - v)) (torusHaar d) := by
  rw [kernel_slice_eq hke z]
  exact hki.comp_sub_right z

theorem integral_kernel_slice (hke : ∀ x, k (-x) = k x) (z : Torus d) :
    ∫ v, k (z - v) ∂torusHaar d = ∫ v, k v ∂torusHaar d := by
  rw [kernel_slice_eq hke z]
  exact integral_sub_right_eq_self k z

theorem bm_convK (hkm : Measurable k) (hke : ∀ x, k (-x) = k x)
    (hki : Integrable k (torusHaar d)) (hF : BM F) :
    BM (fun z => ∫ v, k (z - v) * F v ∂torusHaar d) := by
  obtain ⟨C, -, hC⟩ := hF.exists_bound
  have hm : Measurable (fun p : Torus d × Torus d => k (p.1 - p.2) * F p.2) :=
    (hkm.comp (measurable_fst.sub measurable_snd)).mul (hF.1.comp measurable_snd)
  refine ⟨hm.stronglyMeasurable.integral_prod_right'.measurable,
    C * ∫ v, |k v| ∂torusHaar d, fun z => ?_⟩
  have hke' : ∀ x, |k (-x)| = |k x| := fun x => by rw [hke]
  calc |∫ v, k (z - v) * F v ∂torusHaar d| ≤ ∫ v, |k (z - v) * F v| ∂torusHaar d :=
        abs_integral_le_integral_abs
    _ ≤ ∫ v, C * |k (z - v)| ∂torusHaar d :=
        integral_mono_of_nonneg (Eventually.of_forall fun v => abs_nonneg _)
          ((integrable_kernel_slice hke hki z).abs.const_mul C)
          (Eventually.of_forall fun v => by
            dsimp only
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hC v) (abs_nonneg _))
    _ = C * ∫ v, |k v| ∂torusHaar d := by
        rw [integral_const_mul]
        congr 1
        exact integral_kernel_slice (k := fun x => |k x|) hke' z

theorem bilK_eq_prod (hkm : Measurable k) (hki : Integrable k (torusHaar d)) (hF : BM F)
    (hG : BM G) :
    bilK k F G = ∫ p, k (p.1 - p.2) * (F p.1 * G p.2) ∂((torusHaar d).prod (torusHaar d)) := by
  rw [integral_prod _ (integrable_kernel_mul hkm hki hF hG)]
  unfold bilK
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only
  ring

theorem bilK_sub (hkm : Measurable k) (hki : Integrable k (torusHaar d)) (hlm : Measurable l)
    (hli : Integrable l (torusHaar d)) (hF : BM F) (hG : BM G) (a : ℝ) :
    bilK (fun x => a * k x - l x) F G = a * bilK k F G - bilK l F G := by
  rw [bilK_eq_prod (k := fun x => a * k x - l x) ((hkm.const_mul a).sub hlm)
      ((hki.const_mul a).sub hli) hF hG, bilK_eq_prod hkm hki hF hG,
    bilK_eq_prod hlm hli hF hG, ← integral_const_mul,
    ← integral_sub ((integrable_kernel_mul hkm hki hF hG).const_mul a)
      (integrable_kernel_mul hlm hli hF hG)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  ring

theorem bilK_sum (hkm : Measurable k) (hki : Integrable k (torusHaar d)) {ι : Type*}
    [Fintype ι] {F : ι → Torus d → ℝ} (hF : ∀ i, BM (F i)) :
    bilK k (fun z => ∑ i, F i z) (fun z => ∑ i, F i z) = ∑ i, ∑ j, bilK k (F i) (F j) := by
  have hS : BM (fun z => ∑ i, F i z) := BM.sum _ fun i _ => hF i
  rw [bilK_eq_prod hkm hki hS hS,
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      bilK_eq_prod hkm hki (hF i) (hF j)]
  have e1 : ∀ i, ∑ j, ∫ p, k (p.1 - p.2) * (F i p.1 * F j p.2)
      ∂((torusHaar d).prod (torusHaar d)) =
      ∫ p, ∑ j, k (p.1 - p.2) * (F i p.1 * F j p.2) ∂((torusHaar d).prod (torusHaar d)) :=
    fun i => (integral_finsetSum _ fun j _ => integrable_kernel_mul hkm hki (hF i) (hF j)).symm
  rw [Finset.sum_congr rfl fun i _ => e1 i, ← integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => integrable_kernel_mul hkm hki (hF i) (hF j)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _

/-- Schur/Young: `⟨F, k ∗ F⟩ ≤ (∫ k) ‖F‖²` for an even nonnegative integrable kernel. -/
theorem bilK_self_le (hkm : Measurable k) (hk0 : ∀ x, 0 ≤ k x) (hke : ∀ x, k (-x) = k x)
    (hki : Integrable k (torusHaar d)) (hF : BM F) :
    bilK k F F ≤ (∫ x, k x ∂torusHaar d) * ∫ z, F z ^ 2 ∂torusHaar d := by
  have hA : Integrable (fun p : Torus d × Torus d => k (p.1 - p.2) * F p.1 ^ 2)
      ((torusHaar d).prod (torusHaar d)) :=
    integrable_kernel_mul' hkm hki (H := fun p => F p.1 ^ 2) ((hF.pow 2).comp measurable_fst)
  have hB : Integrable (fun p : Torus d × Torus d => k (p.1 - p.2) * F p.2 ^ 2)
      ((torusHaar d).prod (torusHaar d)) :=
    integrable_kernel_mul' hkm hki (H := fun p => F p.2 ^ 2) ((hF.pow 2).comp measurable_snd)
  have eA : ∫ p, k (p.1 - p.2) * F p.1 ^ 2 ∂((torusHaar d).prod (torusHaar d)) =
      (∫ x, k x ∂torusHaar d) * ∫ z, F z ^ 2 ∂torusHaar d := by
    rw [integral_prod _ hA, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [integral_mul_const, integral_kernel_slice hke z]
  have eB : ∫ p, k (p.1 - p.2) * F p.2 ^ 2 ∂((torusHaar d).prod (torusHaar d)) =
      (∫ x, k x ∂torusHaar d) * ∫ z, F z ^ 2 ∂torusHaar d := by
    rw [integral_prod_symm _ hB, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only
    rw [integral_mul_const, integral_sub_right_eq_self k v]
  calc bilK k F F
      = ∫ p, k (p.1 - p.2) * (F p.1 * F p.2) ∂((torusHaar d).prod (torusHaar d)) :=
        bilK_eq_prod hkm hki hF hF
    _ ≤ ∫ p, (1 / 2 * (k (p.1 - p.2) * F p.1 ^ 2) + 1 / 2 * (k (p.1 - p.2) * F p.2 ^ 2))
          ∂((torusHaar d).prod (torusHaar d)) :=
        integral_mono (integrable_kernel_mul hkm hki hF hF)
          ((hA.const_mul _).add (hB.const_mul _)) fun p => by
          dsimp only
          have h := mul_nonneg (hk0 (p.1 - p.2)) (sq_nonneg (F p.1 - F p.2))
          have e : 1 / 2 * (k (p.1 - p.2) * F p.1 ^ 2) + 1 / 2 * (k (p.1 - p.2) * F p.2 ^ 2) -
              k (p.1 - p.2) * (F p.1 * F p.2) =
              1 / 2 * (k (p.1 - p.2) * (F p.1 - F p.2) ^ 2) := by ring
          linarith
    _ = (∫ x, k x ∂torusHaar d) * ∫ z, F z ^ 2 ∂torusHaar d := by
        rw [integral_add (hA.const_mul _) (hB.const_mul _), integral_const_mul,
          integral_const_mul, eA, eB]
        ring

end Kernel

/-! ### Fourier positivity -/

section Fourier

variable {k F : Torus d → ℝ}

theorem mFourier_add_apply (n : Fin d → ℤ) (x y : Torus d) :
    UnitAddTorus.mFourier n (x + y) = UnitAddTorus.mFourier n x * UnitAddTorus.mFourier n y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

theorem norm_mFourier_le (n : Fin d → ℤ) (x : Torus d) :
    ‖UnitAddTorus.mFourier n x‖ ≤ 1 :=
  (ContinuousMap.norm_coe_le_norm _ x).trans_eq UnitAddTorus.mFourier_norm

/-- `(k ∗ F)^ = k̂ F̂`. -/
theorem mFourierCoeff_convK (hkm : Measurable k) (hki : Integrable k (torusHaar d)) (hF : BM F)
    (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun z => ((∫ v, k (z - v) * F v ∂torusHaar d : ℝ) : ℂ)) n =
      UnitAddTorus.mFourierCoeff (fun x => (k x : ℂ)) n *
        UnitAddTorus.mFourierCoeff (fun x => (F x : ℂ)) n := by
  set e := UnitAddTorus.mFourier (-n) with he
  have hI : Integrable (fun p : Torus d × Torus d => e p.1 * ((k (p.1 - p.2) * F p.2 : ℝ) : ℂ))
      ((torusHaar d).prod (torusHaar d)) := by
    have h1 : Integrable (fun p : Torus d × Torus d => k (p.1 - p.2) * F p.2)
        ((torusHaar d).prod (torusHaar d)) :=
      integrable_kernel_mul' hkm hki (H := fun p => F p.2) (hF.comp measurable_snd)
    exact h1.ofReal.bdd_mul (e.continuous.measurable.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => norm_mFourier_le _ _)
  have inner : ∀ v, ∫ z, e z * ((k (z - v) * F v : ℝ) : ℂ) ∂torusHaar d =
      (e v * (F v : ℂ)) * ∫ w, e w * (k w : ℂ) ∂torusHaar d := by
    intro v
    rw [← integral_add_right_eq_self (fun z => e z * ((k (z - v) * F v : ℝ) : ℂ)) v,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [he, mFourier_add_apply, add_sub_cancel_right]
    push_cast
    ring
  show ∫ z, e z • ((∫ v, k (z - v) * F v ∂torusHaar d : ℝ) : ℂ) ∂torusHaar d =
    (∫ x, e x • (k x : ℂ) ∂torusHaar d) * ∫ x, e x • (F x : ℂ) ∂torusHaar d
  simp only [smul_eq_mul]
  have step : ∀ z, e z * ((∫ v, k (z - v) * F v ∂torusHaar d : ℝ) : ℂ) =
      ∫ v, e z * ((k (z - v) * F v : ℝ) : ℂ) ∂torusHaar d := fun z => by
    rw [integral_const_mul, integral_complex_ofReal]
  simp_rw [step]
  rw [integral_integral_swap (f := fun z v => e z * ((k (z - v) * F v : ℝ) : ℂ)) hI]
  simp_rw [inner]
  rw [integral_mul_const, mul_comm]

/-- Fourier positivity: `⟨F, k ∗ F⟩ ≥ 0` when `k̂ ≥ 0`. -/
theorem bilK_self_nonneg (hkm : Measurable k) (hke : ∀ x, k (-x) = k x)
    (hki : Integrable k (torusHaar d)) (hkF : FourierNonneg k) (hF : BM F) :
    0 ≤ bilK k F F := by
  have hGb := bm_convK hkm hke hki hF
  obtain ⟨CF, -, hCF⟩ := hF.exists_bound
  obtain ⟨CG, -, hCG⟩ := hGb.exists_bound
  have memF : MemLp (fun x => (F x : ℂ)) 2 (torusHaar d) :=
    MemLp.of_bound (Complex.measurable_ofReal.comp hF.1).aestronglyMeasurable CF
      (Eventually.of_forall fun x => by simpa using hCF x)
  have memG : MemLp (fun x => ((∫ v, k (x - v) * F v ∂torusHaar d : ℝ) : ℂ)) 2 (torusHaar d) :=
    MemLp.of_bound (Complex.measurable_ofReal.comp hGb.1).aestronglyMeasurable CG
      (Eventually.of_forall fun x => by simpa using hCG x)
  have hP : HasSum (fun n => conj (UnitAddTorus.mFourierCoeff
        (memF.toLp (fun x => (F x : ℂ))) n) *
      UnitAddTorus.mFourierCoeff
        (memG.toLp (fun x => ((∫ v, k (x - v) * F v ∂torusHaar d : ℝ) : ℂ))) n)
      (∫ t, conj (memF.toLp (fun x => (F x : ℂ)) t) *
        memG.toLp (fun x => ((∫ v, k (x - v) * F v ∂torusHaar d : ℝ) : ℂ)) t ∂torusHaar d) :=
    UnitAddTorus.hasSum_prod_mFourierCoeff _ _
  have cF : ∀ n, UnitAddTorus.mFourierCoeff (memF.toLp (fun x => (F x : ℂ))) n =
      UnitAddTorus.mFourierCoeff (fun x => (F x : ℂ)) n := by
    intro n
    show ∫ t, UnitAddTorus.mFourier (-n) t • memF.toLp (fun x => (F x : ℂ)) t ∂torusHaar d =
      ∫ t, UnitAddTorus.mFourier (-n) t • (F t : ℂ) ∂torusHaar d
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp memF] with x hx
    rw [hx]
  have cG : ∀ n, UnitAddTorus.mFourierCoeff
      (memG.toLp (fun x => ((∫ v, k (x - v) * F v ∂torusHaar d : ℝ) : ℂ))) n =
      UnitAddTorus.mFourierCoeff (fun x => ((∫ v, k (x - v) * F v ∂torusHaar d : ℝ) : ℂ)) n := by
    intro n
    show ∫ t, UnitAddTorus.mFourier (-n) t •
        memG.toLp (fun x => ((∫ v, k (x - v) * F v ∂torusHaar d : ℝ) : ℂ)) t ∂torusHaar d =
      ∫ t, UnitAddTorus.mFourier (-n) t • ((∫ v, k (t - v) * F v ∂torusHaar d : ℝ) : ℂ)
        ∂torusHaar d
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp memG] with x hx
    rw [hx]
  have hI : ∫ t, conj (memF.toLp (fun x => (F x : ℂ)) t) *
      memG.toLp (fun x => ((∫ v, k (x - v) * F v ∂torusHaar d : ℝ) : ℂ)) t ∂torusHaar d =
      ((bilK k F F : ℝ) : ℂ) := by
    unfold bilK
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp memF, MemLp.coeFn_toLp memG] with x hx hy
    rw [hx, hy]
    simp
  have hre := Complex.hasSum_re hP
  rw [hI, Complex.ofReal_re] at hre
  refine hre.nonneg fun n => ?_
  rw [cF, cG, mFourierCoeff_convK hkm hki hF]
  have e : conj (UnitAddTorus.mFourierCoeff (fun x => (F x : ℂ)) n) *
      (UnitAddTorus.mFourierCoeff (fun x => (k x : ℂ)) n *
        UnitAddTorus.mFourierCoeff (fun x => (F x : ℂ)) n) =
      UnitAddTorus.mFourierCoeff (fun x => (k x : ℂ)) n *
        ((Complex.normSq (UnitAddTorus.mFourierCoeff (fun x => (F x : ℂ)) n) : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
    ring
  rw [e, Complex.re_mul_ofReal]
  exact mul_nonneg (Complex.nonneg_iff.mp (hkF n)).1 (Complex.normSq_nonneg _)

end Fourier

/-! ### The operator `T` -/

section ConvOp

variable {g : Torus d → ℝ}

theorem measurable_expKer (hgm : Measurable g) (t : ℝ) :
    Measurable (fun x => 1 - Real.exp (-(t * g x))) :=
  measurable_const.sub ((hgm.const_mul t).neg.exp)

theorem expKer_nonneg (hg0 : ∀ x, 0 ≤ g x) {t : ℝ} (ht : 0 ≤ t) (x : Torus d) :
    0 ≤ 1 - Real.exp (-(t * g x)) :=
  sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ht (hg0 x))))

theorem expKer_le_one (x : Torus d) (t : ℝ) : 1 - Real.exp (-(t * g x)) ≤ 1 := by
  have := Real.exp_pos (-(t * g x)); linarith

theorem bm_expKer (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) {t : ℝ} (ht : 0 ≤ t) :
    BM (fun x => 1 - Real.exp (-(t * g x))) :=
  ⟨measurable_expKer hgm t, 1, fun x => by
    rw [abs_of_nonneg (expKer_nonneg hg0 ht x)]; exact expKer_le_one x t⟩

theorem expKer_even (hge : ∀ x, g (-x) = g x) (t : ℝ) (x : Torus d) :
    1 - Real.exp (-(t * g (-x))) = 1 - Real.exp (-(t * g x)) := by
  rw [hge]

theorem psi_nonneg (t : ℝ) (x : Torus d) : 0 ≤ t * g x - 1 + Real.exp (-(t * g x)) := by
  have := Real.add_one_le_exp (-(t * g x)); linarith

theorem inner_convOp_eq (F : Torus d → ℝ) (t : ℝ) :
    ∫ z, F z * convOp g t F z ∂torusHaar d = bilK (fun x => 1 - Real.exp (-(t * g x))) F F :=
  rfl

theorem inner_convOp_eq' (F G : Torus d → ℝ) (t : ℝ) :
    ∫ z, F z * convOp g t G z ∂torusHaar d = bilK (fun x => 1 - Real.exp (-(t * g x))) F G :=
  rfl

theorem bm_convOp (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hge : ∀ x, g (-x) = g x) {t : ℝ}
    (ht : 0 ≤ t) {F : Torus d → ℝ} (hF : BM F) : BM (convOp g t F) :=
  bm_convK (k := fun x => 1 - Real.exp (-(t * g x))) (measurable_expKer hgm t)
    (expKer_even hge t) (bm_expKer hgm hg0 ht).integrable hF

theorem rfun_nonneg' (t : ℝ) : 0 ≤ rfun g t :=
  integral_nonneg fun x => psi_nonneg t x

theorem inner_convOp_le' (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hge : ∀ x, g (-x) = g x)
    (hgi : Integrable g (torusHaar d)) {t : ℝ} (ht : 0 ≤ t) {F : Torus d → ℝ} (hF : BM F) :
    ∫ z, F z * convOp g t F z ∂torusHaar d ≤
      t * (∫ x, g x ∂torusHaar d) * ∫ z, F z ^ 2 ∂torusHaar d := by
  rw [inner_convOp_eq]
  have hk := bm_expKer hgm hg0 ht
  refine (bilK_self_le hk.1 (expKer_nonneg hg0 ht) (expKer_even hge t) hk.integrable hF).trans
    (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun z => sq_nonneg _))
  rw [← integral_const_mul]
  exact integral_mono hk.integrable (hgi.const_mul t) fun x => by
    have := Real.add_one_le_exp (-(t * g x)); dsimp only; linarith

theorem inner_convOp_ge' (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hge : ∀ x, g (-x) = g x)
    (hgi : Integrable g (torusHaar d)) (hgF : FourierNonneg g) {t : ℝ} (ht : 0 ≤ t)
    {F : Torus d → ℝ} (hF : BM F) :
    -(rfun g t * ∫ z, F z ^ 2 ∂torusHaar d) ≤ ∫ z, F z * convOp g t F z ∂torusHaar d := by
  have hk := bm_expKer hgm hg0 ht
  have hψm : Measurable (fun x => t * g x - 1 + Real.exp (-(t * g x))) :=
    ((hgm.const_mul t).sub measurable_const).add (hgm.const_mul t).neg.exp
  have hψi : Integrable (fun x => t * g x - 1 + Real.exp (-(t * g x))) (torusHaar d) := by
    have : (fun x => t * g x - 1 + Real.exp (-(t * g x))) =
        fun x => t * g x - (1 - Real.exp (-(t * g x))) := funext fun x => by ring
    rw [this]
    exact (hgi.const_mul t).sub hk.integrable
  have hsplit : (fun x => 1 - Real.exp (-(t * g x))) =
      fun x => t * g x - (t * g x - 1 + Real.exp (-(t * g x))) := funext fun x => by ring
  rw [inner_convOp_eq, hsplit, bilK_sub hgm hgi hψm hψi hF hF t]
  have h1 : 0 ≤ bilK g F F := bilK_self_nonneg hgm hge hgi hgF hF
  have h2 := bilK_self_le hψm (psi_nonneg t) (fun x => by simp only [hge]) hψi hF
  have h3 : ∫ x, (t * g x - 1 + Real.exp (-(t * g x))) ∂torusHaar d = rfun g t := rfl
  rw [h3] at h2
  linarith [mul_nonneg ht h1]

theorem sum_ne_inner_convOp_ge' (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hge : ∀ x, g (-x) = g x) (hgi : Integrable g (torusHaar d)) (hgF : FourierNonneg g)
    {t : ℝ} (ht : 0 ≤ t) {F : Fin N → Torus d → ℝ} (hF : ∀ i, BM (F i)) :
    -((N * rfun g t + t * ∫ x, g x ∂torusHaar d) * ∑ i, ∫ z, F i z ^ 2 ∂torusHaar d) ≤
      ∑ i, ∑ j, if i ≠ j then ∫ z, F i z * convOp g t (F j) z ∂torusHaar d else 0 := by
  have hk := bm_expKer hgm hg0 ht
  set B : Fin N → Fin N → ℝ := fun i j => ∫ z, F i z * convOp g t (F j) z ∂torusHaar d with hB
  have hS : BM (fun z => ∑ i, F i z) := BM.sum _ fun i _ => hF i
  -- all pairs
  have hall : ∑ i, ∑ j, B i j = ∫ z, (∑ i, F i z) * convOp g t (fun z => ∑ i, F i z) z
      ∂torusHaar d := by
    rw [inner_convOp_eq, bilK_sum hk.1 hk.integrable hF]
    rfl
  have hge1 := inner_convOp_ge' hgm hg0 hge hgi hgF ht hS
  rw [← hall] at hge1
  -- `‖∑ F_i‖² ≤ N ∑ ‖F_i‖²`
  have hsq : ∫ z, (∑ i, F i z) ^ 2 ∂torusHaar d ≤ N * ∑ i, ∫ z, F i z ^ 2 ∂torusHaar d := by
    rw [← integral_finsetSum _ fun i _ => ((hF i).pow 2).integrable, ← integral_const_mul]
    refine integral_mono (hS.pow 2).integrable
      ((BM.sum _ fun i _ => (hF i).pow 2).integrable.const_mul _) fun z => ?_
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => F i z)
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have hr := rfun_nonneg' (g := g) t
  have hdiag : ∀ i, B i i ≤ t * (∫ x, g x ∂torusHaar d) * ∫ z, F i z ^ 2 ∂torusHaar d :=
    fun i => inner_convOp_le' hgm hg0 hge hgi ht (hF i)
  have hite : ∀ i, (∑ j, if i ≠ j then B i j else 0) = ∑ j, B i j - B i i := by
    intro i
    rw [← Finset.sum_filter, Finset.filter_ne, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  have e1 : (∑ i, ∑ j, if i ≠ j then B i j else 0) = ∑ i, ∑ j, B i j - ∑ i, B i i := by
    rw [Finset.sum_congr rfl fun i _ => hite i, Finset.sum_sub_distrib]
  have e2 : ∑ i, B i i ≤ t * (∫ x, g x ∂torusHaar d) * ∑ i, ∫ z, F i z ^ 2 ∂torusHaar d := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hdiag i
  show -((N * rfun g t + t * ∫ x, g x ∂torusHaar d) * ∑ i, ∫ z, F i z ^ 2 ∂torusHaar d) ≤
    ∑ i, ∑ j, if i ≠ j then B i j else 0
  rw [e1]
  have e3 : rfun g t * ∫ z, (∑ i, F i z) ^ 2 ∂torusHaar d ≤
      rfun g t * (N * ∑ i, ∫ z, F i z ^ 2 ∂torusHaar d) :=
    mul_le_mul_of_nonneg_left hsq hr
  nlinarith

end ConvOp

/-! ### Public statements -/

section Public

variable {g : Torus d → ℝ}

/-- `T ≤ t c I` (Young; `0 ≤ 1 - e^{-tg} ≤ tg`). -/
theorem inner_convOp_le (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hge : ∀ x, g (-x) = g x) (hgi : Integrable g (torusHaar d)) {t : ℝ} (ht : 0 ≤ t)
    {F : Torus d → ℝ} (hFm : Measurable F) (hFb : ∃ C, ∀ z, |F z| ≤ C) :
    ∫ z, F z * convOp g t F z ∂torusHaar d ≤
      t * (∫ x, g x ∂torusHaar d) * ∫ z, F z ^ 2 ∂torusHaar d :=
  inner_convOp_le' hgm hg0 hge hgi ht ⟨hFm, hFb⟩

/-- `T ≥ -r(t) I` (Fourier positivity of `g`, Young, `0 ≤ tg - 1 + e^{-tg}`). -/
theorem inner_convOp_ge (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hge : ∀ x, g (-x) = g x) (hgi : Integrable g (torusHaar d)) (hgF : FourierNonneg g)
    {t : ℝ} (ht : 0 ≤ t) {F : Torus d → ℝ} (hFm : Measurable F) (hFb : ∃ C, ∀ z, |F z| ≤ C) :
    -(rfun g t * ∫ z, F z ^ 2 ∂torusHaar d) ≤ ∫ z, F z * convOp g t F z ∂torusHaar d :=
  inner_convOp_ge' hgm hg0 hge hgi hgF ht ⟨hFm, hFb⟩

/-- Off-diagonal sum: all pairs first, `‖∑ F_i‖² ≤ N ∑ ‖F_i‖²`, then subtract the diagonal. -/
theorem sum_ne_inner_convOp_ge (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hge : ∀ x, g (-x) = g x) (hgi : Integrable g (torusHaar d)) (hgF : FourierNonneg g)
    {t : ℝ} (ht : 0 ≤ t) {F : Fin N → Torus d → ℝ} (hFm : ∀ i, Measurable (F i))
    (hFb : ∃ C, ∀ i z, |F i z| ≤ C) :
    -((N * rfun g t + t * ∫ x, g x ∂torusHaar d) * ∑ i, ∫ z, F i z ^ 2 ∂torusHaar d) ≤
      ∑ i, ∑ j, if i ≠ j then ∫ z, F i z * convOp g t (F j) z ∂torusHaar d else 0 := by
  obtain ⟨C, hC⟩ := hFb
  exact sum_ne_inner_convOp_ge' hgm hg0 hge hgi hgF ht fun i => ⟨hFm i, C, hC i⟩

theorem rfun_nonneg (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hgi : Integrable g (torusHaar d)) (t : ℝ) : 0 ≤ rfun g t := by
  -- `hgm`, `hg0`, `hgi` are part of the statement; `r ≥ 0` holds pointwise.
  have _ : Measurable g := hgm
  have _ : ∀ x, 0 ≤ g x := hg0
  have _ : Integrable g (torusHaar d) := hgi
  exact rfun_nonneg' t

end Public

end UniformLSI.Lib.ReplGap
