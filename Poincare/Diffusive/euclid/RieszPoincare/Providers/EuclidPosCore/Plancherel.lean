import RieszPoincare.Providers.EuclidPosCore.Mollify
import RieszPoincare.Providers.EuclidFourier.AbsCont
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# `PlancherelStep`: `ρ ∈ L²` and the `L²` translation bound

Source: L2701–L2707 (`μ̂ ∈ L²`, `ρ ∈ H^{1−p/2}`).  Only the inequality
`∫ f² ≤ K ∫ |f̂|²` is needed (any constant `K = K(d)`), and it is proved without an `L²` Fourier
transform:

* `pair_fun`: `∬ f(x) f(y) (∫ m(ℓ) cos⟨x−y,ℓ⟩ dℓ) = ∫ m |f̂|²` for integrable real `f`, `m`
  (signed version of E-20's `pair_fourier`);
* `plancherel_le`: for `h` bounded, continuous, integrable, test against the Gaussian kernel
  `a^{d/2} e^{-a|x−y|²}` and let `a → ∞` (dominated convergence after scaling);
* `fourSq_mollify_le`: `|(f*η)^| ≤ |f̂|`; `fourSq_translate`: `|(f(·−z) − f)^|² = (2−2cos⟨z,ℓ⟩)|f̂|²`;
* Fatou along `mollify n ρ → ρ` a.e.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal Real

namespace RieszPoincare.EuclidPosCore

open RieszPoincare.EuclidStationary RieszPoincare.EuclidFourier RieszPoincare.EuclidMacroCore

variable {d : ℕ}

/-- `∫ f cos⟨x,ℓ⟩`. -/
noncomputable def cosF (f : OneParticle d → ℝ) (ℓ : OneParticle d) : ℝ :=
  ∫ x, f x * Real.cos ⟪x, ℓ⟫

/-- `∫ f sin⟨x,ℓ⟩`. -/
noncomputable def sinF (f : OneParticle d → ℝ) (ℓ : OneParticle d) : ℝ :=
  ∫ x, f x * Real.sin ⟪x, ℓ⟫

/-- `|f̂(ℓ)|²`. -/
noncomputable def fourSq (f : OneParticle d → ℝ) (ℓ : OneParticle d) : ℝ :=
  cosF f ℓ ^ 2 + sinF f ℓ ^ 2

lemma fourSq_nonneg (f : OneParticle d → ℝ) (ℓ : OneParticle d) : 0 ≤ fourSq f ℓ := by
  unfold fourSq; positivity

lemma integrable_mul_cos {f : OneParticle d → ℝ} (hf : Integrable f) (ℓ : OneParticle d) :
    Integrable fun x => f x * Real.cos ⟪x, ℓ⟫ :=
  hf.mul_bdd (by fun_prop : Continuous fun x : OneParticle d => Real.cos ⟪x, ℓ⟫).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

lemma integrable_mul_sin {f : OneParticle d → ℝ} (hf : Integrable f) (ℓ : OneParticle d) :
    Integrable fun x => f x * Real.sin ⟪x, ℓ⟫ :=
  hf.mul_bdd (by fun_prop : Continuous fun x : OneParticle d => Real.sin ⟪x, ℓ⟫).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)

/-- `|f̂(ℓ)|² = ∬ f(x) f(y) cos⟨x−y,ℓ⟩`. -/
lemma fourSq_eq_prod {f : OneParticle d → ℝ} (hf : Integrable f) (ℓ : OneParticle d) :
    fourSq f ℓ = ∫ p, f p.1 * f p.2 * Real.cos ⟪p.1 - p.2, ℓ⟫ ∂(volume.prod volume) := by
  have e : ∀ p : OneParticle d × OneParticle d, f p.1 * f p.2 * Real.cos ⟪p.1 - p.2, ℓ⟫ =
      (f p.1 * Real.cos ⟪p.1, ℓ⟫) * (f p.2 * Real.cos ⟪p.2, ℓ⟫) +
        (f p.1 * Real.sin ⟪p.1, ℓ⟫) * (f p.2 * Real.sin ⟪p.2, ℓ⟫) := by
    intro p; rw [inner_sub_left, Real.cos_sub]; ring
  simp_rw [e]
  rw [integral_add ((integrable_mul_cos hf ℓ).mul_prod (integrable_mul_cos hf ℓ))
      ((integrable_mul_sin hf ℓ).mul_prod (integrable_mul_sin hf ℓ)),
    integral_prod_mul (fun x : OneParticle d => f x * Real.cos ⟪x, ℓ⟫)
      (fun x => f x * Real.cos ⟪x, ℓ⟫),
    integral_prod_mul (fun x : OneParticle d => f x * Real.sin ⟪x, ℓ⟫)
      (fun x => f x * Real.sin ⟪x, ℓ⟫)]
  simp only [fourSq, cosF, sinF]; ring

lemma fourSq_le_sq_integral {f : OneParticle d → ℝ} (hf : Integrable f) (hf0 : ∀ x, 0 ≤ f x)
    (ℓ : OneParticle d) : fourSq f ℓ ≤ (∫ x, f x) ^ 2 := by
  rw [fourSq_eq_prod hf, sq, ← integral_prod_mul]
  refine integral_mono ?_ (hf.mul_prod hf) fun p => ?_
  · refine (hf.mul_prod hf).mul_bdd (by fun_prop : Continuous fun p : OneParticle d ×
      OneParticle d => Real.cos ⟪p.1 - p.2, ℓ⟫).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  · have h0 : 0 ≤ f p.1 * f p.2 := mul_nonneg (hf0 _) (hf0 _)
    calc f p.1 * f p.2 * Real.cos ⟪p.1 - p.2, ℓ⟫ ≤ f p.1 * f p.2 * 1 :=
          mul_le_mul_of_nonneg_left (Real.cos_le_one _) h0
      _ = f p.1 * f p.2 := mul_one _

/-- **Signed Fourier pairing.** -/
lemma pair_fun {f m : OneParticle d → ℝ} (hf : Integrable f) (hm : Integrable m) :
    ∫ p, f p.1 * f p.2 * (∫ ℓ, m ℓ * Real.cos ⟪p.1 - p.2, ℓ⟫) ∂(volume.prod volume) =
      ∫ ℓ, m ℓ * fourSq f ℓ := by
  have hF : Integrable (Function.uncurry fun (p : OneParticle d × OneParticle d)
      (ℓ : OneParticle d) => f p.1 * f p.2 * (m ℓ * Real.cos ⟪p.1 - p.2, ℓ⟫))
      ((volume.prod volume).prod volume) := by
    refine ((hf.norm.mul_prod hf.norm).mul_prod hm.norm).mono' ?_ ?_
    · exact (((hf.mul_prod hf).aestronglyMeasurable.comp_fst).mul
        (hm.aestronglyMeasurable.comp_snd.mul (by fun_prop : Continuous fun q :
          (OneParticle d × OneParticle d) × OneParticle d =>
            Real.cos ⟪q.1.1 - q.1.2, q.2⟫).aestronglyMeasurable))
    · refine ae_of_all _ fun q => ?_
      show ‖f q.1.1 * f q.1.2 * (m q.2 * Real.cos ⟪q.1.1 - q.1.2, q.2⟫)‖ ≤
        ‖f q.1.1‖ * ‖f q.1.2‖ * ‖m q.2‖
      simp only [norm_mul]
      have := Real.abs_cos_le_one ⟪q.1.1 - q.1.2, q.2⟫
      rw [← Real.norm_eq_abs] at this
      have h0 : 0 ≤ ‖f q.1.1‖ * ‖f q.1.2‖ * ‖m q.2‖ := by positivity
      calc ‖f q.1.1‖ * ‖f q.1.2‖ * (‖m q.2‖ * ‖Real.cos ⟪q.1.1 - q.1.2, q.2⟫‖)
          = ‖f q.1.1‖ * ‖f q.1.2‖ * ‖m q.2‖ * ‖Real.cos ⟪q.1.1 - q.1.2, q.2⟫‖ := by ring
        _ ≤ ‖f q.1.1‖ * ‖f q.1.2‖ * ‖m q.2‖ * 1 := mul_le_mul_of_nonneg_left this h0
        _ = _ := mul_one _
  have e1 : ∀ p : OneParticle d × OneParticle d,
      f p.1 * f p.2 * (∫ ℓ, m ℓ * Real.cos ⟪p.1 - p.2, ℓ⟫) =
        ∫ ℓ, f p.1 * f p.2 * (m ℓ * Real.cos ⟪p.1 - p.2, ℓ⟫) := fun p =>
    (integral_const_mul _ _).symm
  simp_rw [e1]
  rw [integral_integral_swap hF]
  refine integral_congr_ae (ae_of_all _ fun ℓ => ?_)
  simp only
  rw [fourSq_eq_prod hf ℓ, ← integral_const_mul]
  congr 1; ext p; ring

/-- Gaussian pairing in Fourier form. -/
lemma gauss_pair {f : OneParticle d → ℝ} (hf : Integrable f) {a : ℝ} (ha : 0 < a) :
    ∫ p, f p.1 * f p.2 * Real.exp (-a * ‖p.1 - p.2‖ ^ 2) ∂(volume.prod volume) =
      ∫ ℓ, (4 * π * a) ^ (-((d : ℝ) / 2)) * Real.exp (-(1 / (4 * a)) * ‖ℓ‖ ^ 2) *
        fourSq f ℓ := by
  have hm : Integrable (fun ℓ : OneParticle d =>
      (4 * π * a) ^ (-((d : ℝ) / 2)) * Real.exp (-(1 / (4 * a)) * ‖ℓ‖ ^ 2)) :=
    (integrable_gauss' (by positivity)).const_mul _
  rw [← pair_fun hf hm]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only
  rw [gauss_eq_integral ha (p.1 - p.2)]

lemma continuous_cosF {f : OneParticle d → ℝ} (hf : Integrable f) : Continuous (cosF f) :=
  continuous_of_dominated (fun ℓ => (integrable_mul_cos hf ℓ).aestronglyMeasurable)
    (fun ℓ => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    hf.abs (ae_of_all _ fun x => by fun_prop)

lemma continuous_sinF {f : OneParticle d → ℝ} (hf : Integrable f) : Continuous (sinF f) :=
  continuous_of_dominated (fun ℓ => (integrable_mul_sin hf ℓ).aestronglyMeasurable)
    (fun ℓ => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    hf.abs (ae_of_all _ fun x => by fun_prop)

lemma continuous_fourSq {f : OneParticle d → ℝ} (hf : Integrable f) : Continuous (fourSq f) :=
  ((continuous_cosF hf).pow 2).add ((continuous_sinF hf).pow 2)

/-- The Plancherel constant. -/
noncomputable def plancherelK (d : ℕ) : ℝ := (4 * π) ^ (-((d : ℝ) / 2)) / π ^ ((d : ℝ) / 2)

lemma plancherelK_pos : 0 < plancherelK d := by unfold plancherelK; positivity

/-- **Plancherel inequality** for bounded continuous integrable functions. -/
theorem plancherel_le {h : OneParticle d → ℝ} (hc : Continuous h) (hi : Integrable h)
    {B : ℝ} (hB : ∀ x, |h x| ≤ B) :
    ∫⁻ x, ENNReal.ofReal (h x ^ 2) ≤
      ENNReal.ofReal (plancherelK d) * ∫⁻ ℓ, ENNReal.ofReal (fourSq h ℓ) := by
  by_cases hI : ∫⁻ ℓ, ENNReal.ofReal (fourSq h ℓ) = ⊤
  · rw [hI, ENNReal.mul_top (by simpa using plancherelK_pos (d := d))]; exact le_top
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hFi : Integrable (fourSq h) :=
    integrable_of_abs_le (continuous_fourSq hi).aestronglyMeasurable
      (ae_of_all _ fun ℓ => le_of_eq (abs_of_nonneg (fourSq_nonneg h ℓ))) (lt_top_iff_ne_top.2 hI)
  have hh2 : Integrable fun x => h x ^ 2 := by
    have := hi.mul_bdd (c := B) hc.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hB x)
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only; ring
  -- the Gaussian-smoothed functions
  set a : ℕ → ℝ := fun n => (n : ℝ) + 1 with ha
  have hapos : ∀ n, 0 < a n := fun n => by positivity
  set R : ℕ → ℝ := fun n => (Real.sqrt (a n))⁻¹ with hR
  set g : ℕ → OneParticle d → ℝ := fun n x =>
    ∫ w, h (x + R n • w) * Real.exp (-1 * ‖w‖ ^ 2) with hg
  have hgauss1 : Integrable fun w : OneParticle d => Real.exp (-1 * ‖w‖ ^ 2) :=
    integrable_gauss' one_pos
  -- (a) pointwise limit
  have hglim : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (h x * π ^ ((d : ℝ) / 2))) := by
    intro x
    have hRt : Tendsto R atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => Real.sqrt (a n)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _
          tendsto_natCast_atTop_atTop)
      exact h1.inv_tendsto_atTop
    have hlim : h x * π ^ ((d : ℝ) / 2) = ∫ w, h (x + (0 : ℝ) • w) * Real.exp (-1 * ‖w‖ ^ 2) := by
      simp only [zero_smul, add_zero]
      rw [integral_const_mul, integral_gauss_eq one_pos, div_one]
    rw [hlim]
    show Tendsto (fun n => ∫ w, h (x + R n • w) * Real.exp (-1 * ‖w‖ ^ 2)) atTop _
    have hmeas : ∀ n, AEStronglyMeasurable
        (fun w : OneParticle d => h (x + R n • w) * Real.exp (-1 * ‖w‖ ^ 2)) volume := by
      intro n
      have h1 : Continuous fun w : OneParticle d => h (x + R n • w) :=
        hc.comp (continuous_const.add (continuous_id.const_smul (R n)))
      have h2 : Continuous fun w : OneParticle d => Real.exp (-1 * ‖w‖ ^ 2) := by fun_prop
      exact (h1.mul h2).aestronglyMeasurable
    refine tendsto_integral_of_dominated_convergence (fun w => B * Real.exp (-1 * ‖w‖ ^ 2))
      hmeas (hgauss1.const_mul B)
      (fun n => ae_of_all _ fun w => ?_) (ae_of_all _ fun w => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hB _) (Real.exp_pos _).le
    · refine Tendsto.mul ?_ tendsto_const_nhds
      exact (hc.tendsto _).comp (tendsto_const_nhds.add (hRt.smul_const w))
  -- (b) scaling: `g n x = (√a)^d ∫ h(y) e^{-a|x−y|²} dy`
  have hgscale : ∀ n x, g n x =
      Real.sqrt (a n) ^ d * ∫ y, h y * Real.exp (-a n * ‖x - y‖ ^ 2) := by
    intro n x
    have hsa : 0 < Real.sqrt (a n) := Real.sqrt_pos.2 (hapos n)
    have h1 : ∫ y, h y * Real.exp (-a n * ‖x - y‖ ^ 2) =
        ∫ u, h (x + u) * Real.exp (-a n * ‖u‖ ^ 2) := by
      rw [← integral_add_left_eq_self (fun y => h y * Real.exp (-a n * ‖x - y‖ ^ 2)) x]
      congr 1; ext u
      simp
    have h2 := Measure.integral_comp_smul (μ := (volume : Measure (OneParticle d)))
      (fun u => h (x + u) * Real.exp (-a n * ‖u‖ ^ 2)) (R n)
    have e : ∀ w : OneParticle d, -a n * ‖R n • w‖ ^ 2 = -1 * ‖w‖ ^ 2 := by
      intro w
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hR, inv_pow,
        Real.sq_sqrt (hapos n).le]
      have hne := (hapos n).ne'
      field_simp
    simp only [e] at h2
    rw [hg]
    simp only
    rw [h2, h1, finrank_euclideanSpace_fin, smul_eq_mul, hR, inv_pow, inv_inv,
      abs_of_pos (pow_pos hsa d)]
  -- (c) the pairing bound
  have hpair : ∀ n, ∫ x, h x * g n x ≤
      (4 * π) ^ (-((d : ℝ) / 2)) * ∫ ℓ, fourSq h ℓ := by
    intro n
    have hsa : 0 < Real.sqrt (a n) := Real.sqrt_pos.2 (hapos n)
    have hprodi : Integrable (fun p : OneParticle d × OneParticle d =>
        h p.1 * h p.2 * Real.exp (-a n * ‖p.1 - p.2‖ ^ 2)) (volume.prod volume) := by
      have hb : ∀ p : OneParticle d × OneParticle d,
          ‖Real.exp (-a n * ‖p.1 - p.2‖ ^ 2)‖ ≤ 1 := by
        intro p
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        have := hapos n
        nlinarith [sq_nonneg ‖p.1 - p.2‖]
      exact (hi.mul_prod hi).mul_bdd (c := 1) (by fun_prop : Continuous fun p : OneParticle d ×
        OneParticle d => Real.exp (-a n * ‖p.1 - p.2‖ ^ 2)).aestronglyMeasurable
        (ae_of_all _ hb)
    have e1 : ∫ x, h x * g n x = Real.sqrt (a n) ^ d *
        ∫ p, h p.1 * h p.2 * Real.exp (-a n * ‖p.1 - p.2‖ ^ 2) ∂(volume.prod volume) := by
      have hx : ∀ x, h x * g n x = Real.sqrt (a n) ^ d *
          ∫ y, h x * h y * Real.exp (-a n * ‖x - y‖ ^ 2) := by
        intro x
        calc h x * g n x = Real.sqrt (a n) ^ d *
              (h x * ∫ y, h y * Real.exp (-a n * ‖x - y‖ ^ 2)) := by rw [hgscale]; ring
          _ = _ := by rw [← integral_const_mul]; simp only [mul_assoc]
      rw [integral_congr_ae (ae_of_all _ hx), integral_const_mul, integral_prod _ hprodi]
    rw [e1, gauss_pair hi (hapos n)]
    have hc0 : (4 * π * a n) ^ (-((d : ℝ) / 2)) * Real.sqrt (a n) ^ d =
        (4 * π) ^ (-((d : ℝ) / 2)) := by
      rw [Real.mul_rpow (by positivity) (hapos n).le, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (hapos n).le, mul_assoc, ← Real.rpow_add (hapos n)]
      have : -((d : ℝ) / 2) + 1 / 2 * (d : ℝ) = 0 := by ring
      rw [this, Real.rpow_zero, mul_one]
    have hle : ∫ ℓ, (4 * π * a n) ^ (-((d : ℝ) / 2)) * Real.exp (-(1 / (4 * a n)) * ‖ℓ‖ ^ 2) *
        fourSq h ℓ ≤ ∫ ℓ, (4 * π * a n) ^ (-((d : ℝ) / 2)) * fourSq h ℓ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun ℓ => ?_) (hFi.const_mul _)
        (ae_of_all _ fun ℓ => ?_)
      · have := fourSq_nonneg h ℓ; positivity
      · have h1 : Real.exp (-(1 / (4 * a n)) * ‖ℓ‖ ^ 2) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 < 1 / (4 * a n) := by have := hapos n; positivity
          nlinarith [sq_nonneg ‖ℓ‖]
        have h2 := fourSq_nonneg h ℓ
        have h3 : 0 ≤ (4 * π * a n) ^ (-((d : ℝ) / 2)) := by have := hapos n; positivity
        calc (4 * π * a n) ^ (-((d : ℝ) / 2)) * Real.exp (-(1 / (4 * a n)) * ‖ℓ‖ ^ 2) *
              fourSq h ℓ ≤ (4 * π * a n) ^ (-((d : ℝ) / 2)) * 1 * fourSq h ℓ := by gcongr
          _ = _ := by ring
    calc Real.sqrt (a n) ^ d * ∫ ℓ, (4 * π * a n) ^ (-((d : ℝ) / 2)) *
          Real.exp (-(1 / (4 * a n)) * ‖ℓ‖ ^ 2) * fourSq h ℓ
        ≤ Real.sqrt (a n) ^ d * ∫ ℓ, (4 * π * a n) ^ (-((d : ℝ) / 2)) * fourSq h ℓ :=
          mul_le_mul_of_nonneg_left hle (pow_nonneg hsa.le _)
      _ = (4 * π) ^ (-((d : ℝ) / 2)) * ∫ ℓ, fourSq h ℓ := by
          rw [integral_const_mul, ← mul_assoc, mul_comm (Real.sqrt (a n) ^ d), hc0]
  -- (d) the limit
  have hlimint : Tendsto (fun n => ∫ x, h x * g n x) atTop
      (𝓝 (∫ x, h x * (h x * π ^ ((d : ℝ) / 2)))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |h x| * (B * π ^ ((d : ℝ) / 2)))
      (fun n => ?_) (hi.abs.mul_const _) (fun n => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => tendsto_const_nhds.mul (hglim x))
    · refine hi.aestronglyMeasurable.mul ?_
      rw [show g n = fun x => Real.sqrt (a n) ^ d *
        ∫ y, h y * Real.exp (-a n * ‖x - y‖ ^ 2) from funext (hgscale n)]
      refine (Continuous.aestronglyMeasurable ?_)
      refine continuous_const.mul (continuous_of_dominated (bound := fun y => |h y|)
        (fun x => (hi.aestronglyMeasurable.mul (by fun_prop : Continuous fun y : OneParticle d =>
          Real.exp (-a n * ‖x - y‖ ^ 2)).aestronglyMeasurable))
        (fun x => ae_of_all _ fun y => ?_) hi.abs (ae_of_all _ fun y => by fun_prop))
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_of_le_one_right (abs_nonneg _) ?_
        rw [Real.exp_le_one_iff]
        have := hapos n; nlinarith [sq_nonneg ‖x - y‖]
    · rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |g n x| ≤ ∫ w, |h (x + R n • w) * Real.exp (-1 * ‖w‖ ^ 2)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ w, B * Real.exp (-1 * ‖w‖ ^ 2) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun w => abs_nonneg _)
              (hgauss1.const_mul B) (ae_of_all _ fun w => ?_)
            dsimp only
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_right (hB _) (Real.exp_pos _).le
        _ = B * π ^ ((d : ℝ) / 2) := by
            rw [integral_const_mul, integral_gauss_eq one_pos, div_one]
  have hfin : (∫ x, h x ^ 2) * π ^ ((d : ℝ) / 2) ≤
      (4 * π) ^ (-((d : ℝ) / 2)) * ∫ ℓ, fourSq h ℓ := by
    have e : ∫ x, h x * (h x * π ^ ((d : ℝ) / 2)) = (∫ x, h x ^ 2) * π ^ ((d : ℝ) / 2) := by
      rw [← integral_mul_const]; congr 1; ext x; ring
    rw [← e]
    exact le_of_tendsto' hlimint hpair
  have hpd : 0 < π ^ ((d : ℝ) / 2) := by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hh2 (ae_of_all _ fun x => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ (fourSq_nonneg h)),
    ← ENNReal.ofReal_mul plancherelK_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [plancherelK, div_mul_eq_mul_div, le_div_iff₀ hpd]
  exact hfin

end RieszPoincare.EuclidPosCore
