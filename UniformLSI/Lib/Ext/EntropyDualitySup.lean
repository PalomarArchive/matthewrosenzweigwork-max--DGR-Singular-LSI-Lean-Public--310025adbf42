module

public import Mathlib
public import UniformLSI.Frozen.EntropyExt
public import UniformLSI.Lib.Port.Entropy
public import UniformLSI.Lib.Ext.EntropyDuality

/-!
# Entropy duality, part 2: the sup formula and `L¹` lower semicontinuity

Namespace `UniformLSI.Lib.Ext`; statements about the frozen `UniformLSI.entropyExt`.
* `entropyExt_eq_iSup`: `Ent_μ(F) = ⨆ h bounded, ∫ e^h ≤ 1, ofReal (∫ F h)` (including the case `⊤`).
* `entropyExt_le_liminf`: lower semicontinuity under `L¹` convergence.
The proof of `Ent ≤ sup` uses the normalized truncations `h_n = log e_n - log ∫ e_n`, where
`e_n = min (e^n) (max F e^{-n})`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Ext

open UniformLSI

/-! ### Real truncation -/

/-- Two-sided truncation `min (e^n) (max g e^{-n})`; always in `[e^{-n}, e^n]`. -/
noncomputable def etR (g : ℝ) (n : ℕ) : ℝ := min (Real.exp n) (max g (Real.exp (-n)))

theorem etR_pos (g : ℝ) (n : ℕ) : 0 < etR g n :=
  lt_min (Real.exp_pos _) (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _))

theorem exp_neg_le_etR (g : ℝ) (n : ℕ) : Real.exp (-n) ≤ etR g n := by
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  exact le_min (Real.exp_le_exp.mpr (by linarith)) (le_max_right _ _)

theorem etR_le_exp (g : ℝ) (n : ℕ) : etR g n ≤ Real.exp n := min_le_left _ _

theorem etR_le_add_one {g : ℝ} (hg : 0 ≤ g) (n : ℕ) : etR g n ≤ g + 1 := by
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have he1 : Real.exp (-(n:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact (min_le_right _ _).trans (max_le (by linarith) (by linarith))

theorem abs_log_etR_le {g : ℝ} (hg : 0 < g) (n : ℕ) : |Real.log (etR g n)| ≤ |Real.log g| := by
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have he1 : Real.exp (-(n:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he2 : 1 ≤ Real.exp (n:ℝ) := Real.one_le_exp hn0
  rcases le_or_gt 1 g with h1 | h1
  · have hE1 : 1 ≤ etR g n := le_min he2 (h1.trans (le_max_left _ _))
    have hE2 : etR g n ≤ g := (min_le_right _ _).trans (max_le le_rfl (he1.trans h1))
    have l1 : 0 ≤ Real.log (etR g n) := Real.log_nonneg hE1
    have l2 : Real.log (etR g n) ≤ Real.log g := Real.log_le_log (etR_pos g n) hE2
    rw [abs_of_nonneg l1, abs_of_nonneg (l1.trans l2)]; exact l2
  · have hy : max g (Real.exp (-n)) ≤ 1 := max_le h1.le he1
    have hE : etR g n = max g (Real.exp (-n)) := min_eq_right (hy.trans he2)
    have hE2 : etR g n ≤ 1 := by rw [hE]; exact hy
    have hE1 : g ≤ etR g n := by rw [hE]; exact le_max_left _ _
    have l1 : Real.log (etR g n) ≤ 0 := Real.log_nonpos (etR_pos g n).le hE2
    have l2 : Real.log g ≤ Real.log (etR g n) := Real.log_le_log hg hE1
    rw [abs_of_nonpos l1, abs_of_nonpos (l2.trans l1)]; linarith

theorem abs_log_etR_le_nat (g : ℝ) (n : ℕ) : |Real.log (etR g n)| ≤ n := by
  rw [abs_le]
  constructor
  · have := (Real.le_log_iff_exp_le (etR_pos g n)).mpr (exp_neg_le_etR g n)
    linarith
  · have := (Real.log_le_iff_le_exp (etR_pos g n)).mpr (etR_le_exp g n)
    linarith

theorem neg_exp_le_mul_log_etR {g : ℝ} (hg : 0 ≤ g) (n : ℕ) :
    -Real.exp (-1) ≤ g * Real.log (etR g n) := by
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have he2 : 1 ≤ Real.exp (n:ℝ) := Real.one_le_exp hn0
  have hexp := Real.exp_pos (-1)
  rcases hg.eq_or_lt with hg0 | hg
  · rw [← hg0]; simp; exact hexp.le
  · rcases le_or_gt 1 g with h1 | h1
    · have hE1 : 1 ≤ etR g n := le_min he2 (h1.trans (le_max_left _ _))
      have := mul_nonneg hg.le (Real.log_nonneg hE1)
      linarith
    · have hE1 : g ≤ etR g n := le_min (h1.le.trans he2) (le_max_left _ _)
      have l2 : Real.log g ≤ Real.log (etR g n) := Real.log_le_log hg hE1
      have l3 := mul_le_mul_of_nonneg_left l2 hg.le
      have y := young_aux (m := 1) (a := g) (b := -1) one_pos hg.le
      simp only [Real.log_one, zero_mul, sub_zero, one_mul] at y
      linarith

theorem tendsto_etR {g : ℝ} (hg : 0 ≤ g) : Tendsto (fun n : ℕ => etR g n) atTop (𝓝 g) := by
  have h1 : Tendsto (fun n : ℕ => Real.exp (-(n:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => max g (Real.exp (-(n:ℝ)))) atTop (𝓝 g) := by
    have := (tendsto_const_nhds (x := g)).max h1
    rwa [max_eq_left hg] at this
  have h3 : ∀ᶠ n : ℕ in atTop, etR g n = max g (Real.exp (-(n:ℝ))) := by
    have : Tendsto (fun n : ℕ => Real.exp (n:ℝ)) atTop atTop :=
      Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [this.eventually_ge_atTop (g + 1)] with n hn
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have he1 : Real.exp (-(n:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact min_eq_right ((max_le (by linarith) (by linarith)).trans hn)
  exact h2.congr' (h3.mono fun n h => h.symm)

theorem neg_exp_le_mul_log {g : ℝ} (hg : 0 ≤ g) : -Real.exp (-1) ≤ g * Real.log g := by
  have y := young_aux (m := 1) (a := g) (b := -1) one_pos hg
  simp only [Real.log_one, zero_mul, sub_zero, one_mul] at y
  linarith

theorem tendsto_mul_log_etR {g : ℝ} (hg : 0 ≤ g) :
    Tendsto (fun n : ℕ => g * Real.log (etR g n)) atTop (𝓝 (g * Real.log g)) := by
  rcases hg.eq_or_lt with hg0 | hg
  · rw [← hg0]; simp
  · exact tendsto_const_nhds.mul ((tendsto_etR hg.le).log hg.ne')

/-! ### Measure-theoretic assembly -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem measurable_etR {G : Ω → ℝ} (hG : Measurable G) (n : ℕ) :
    Measurable fun x => etR (G x) n :=
  measurable_const.min (hG.max measurable_const)

theorem integrable_etR {G : Ω → ℝ} (hG : Measurable G) (n : ℕ) :
    Integrable (fun x => etR (G x) n) μ :=
  Integrable.mono' (integrable_const (Real.exp n)) (measurable_etR hG n).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (etR_pos _ _).le]; exact etR_le_exp _ _)

/-- Normalizing constants `Z_n = ∫ e_n`. -/
noncomputable def Zn (μ : Measure Ω) (G : Ω → ℝ) (n : ℕ) : ℝ := ∫ x, etR (G x) n ∂μ

theorem Zn_pos {G : Ω → ℝ} (hG : Measurable G) (n : ℕ) : 0 < Zn μ G n := by
  have := integral_mono (integrable_const (Real.exp (-(n:ℝ)))) (integrable_etR (μ := μ) hG n)
    (fun x => exp_neg_le_etR (G x) n)
  simp only [integral_const, probReal_univ, one_smul] at this
  exact lt_of_lt_of_le (Real.exp_pos _) this

theorem Zn_le {G : Ω → ℝ} (hG : Measurable G) (hG0 : ∀ x, 0 ≤ G x) (hGi : Integrable G μ) (n : ℕ) :
    Zn μ G n ≤ (∫ x, G x ∂μ) + 1 := by
  have hI : Integrable (fun x => G x + 1) μ := hGi.add (integrable_const (1:ℝ))
  have := integral_mono (integrable_etR (μ := μ) hG n) hI
    (fun x => etR_le_add_one (hG0 x) n)
  rw [integral_add hGi (integrable_const _)] at this
  unfold Zn
  simpa using this

theorem tendsto_Zn {G : Ω → ℝ} (hG : Measurable G) (hG0 : ∀ x, 0 ≤ G x) (hGi : Integrable G μ) :
    Tendsto (Zn μ G) atTop (𝓝 (∫ x, G x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => G x + 1)
    (fun n => (measurable_etR hG n).aestronglyMeasurable) (hGi.add (integrable_const (1:ℝ)))
    (fun n => Filter.Eventually.of_forall fun x => ?_)
    (Filter.Eventually.of_forall fun x => tendsto_etR (hG0 x))
  rw [Real.norm_of_nonneg (etR_pos _ _).le]
  exact etR_le_add_one (hG0 x) n

/-- The normalized logarithmic truncations. -/
noncomputable def hApprox (μ : Measure Ω) (G : Ω → ℝ) (n : ℕ) (x : Ω) : ℝ :=
  Real.log (etR (G x) n) - Real.log (Zn μ G n)

omit [IsProbabilityMeasure μ] in
theorem measurable_hApprox {G : Ω → ℝ} (hG : Measurable G) (n : ℕ) :
    Measurable (hApprox μ G n) :=
  ((measurable_etR hG n).log).sub measurable_const

omit [IsProbabilityMeasure μ] in
theorem bdd_hApprox (G : Ω → ℝ) (n : ℕ) : ∃ C, ∀ x, |hApprox μ G n x| ≤ C :=
  ⟨n + |Real.log (Zn μ G n)|, fun _ => (abs_sub _ _).trans
    (add_le_add (abs_log_etR_le_nat _ n) le_rfl)⟩

theorem integral_exp_hApprox {G : Ω → ℝ} (hG : Measurable G) (n : ℕ) :
    ∫ x, Real.exp (hApprox μ G n x) ∂μ = 1 := by
  have hZ := Zn_pos (μ := μ) hG n
  have : (fun x => Real.exp (hApprox μ G n x)) = fun x => etR (G x) n / Zn μ G n := by
    funext x
    simp only [hApprox]
    rw [Real.exp_sub, Real.exp_log (etR_pos _ _), Real.exp_log hZ]
  rw [this, integral_div]
  exact div_self hZ.ne'

omit [IsProbabilityMeasure μ] in
theorem integrable_mul_log_etR {G : Ω → ℝ} (hG : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hGi : Integrable G μ) (n : ℕ) :
    Integrable (fun x => G x * Real.log (etR (G x) n)) μ := by
  refine Integrable.mono' (hGi.const_mul (n : ℝ))
    (hG.aestronglyMeasurable.mul (measurable_etR hG n).log.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hG0 x), mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_log_etR_le_nat _ n) (hG0 x)

omit [IsProbabilityMeasure μ] in
theorem integral_mul_hApprox {G : Ω → ℝ} (hG : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hGi : Integrable G μ) (n : ℕ) :
    ∫ x, G x * hApprox μ G n x ∂μ =
      ∫ x, G x * Real.log (etR (G x) n) ∂μ - (∫ x, G x ∂μ) * Real.log (Zn μ G n) := by
  have : (fun x => G x * hApprox μ G n x) =
      fun x => G x * Real.log (etR (G x) n) - Real.log (Zn μ G n) * G x := by
    funext x; simp only [hApprox]; ring
  rw [this, integral_sub (integrable_mul_log_etR hG hG0 hGi n) (hGi.const_mul _),
    integral_const_mul]
  ring

omit [IsProbabilityMeasure μ] in
theorem integrable_mul_bdd {G : Ω → ℝ} (hG : Integrable G μ) {h : Ω → ℝ} (hm : Measurable h)
    {C : ℝ} (hC : ∀ x, |h x| ≤ C) : Integrable (fun x => G x * h x) μ := by
  refine Integrable.mono' (hG.norm.mul_const C)
    (hG.aestronglyMeasurable.mul hm.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs (h x)]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

/-! ### The dual supremum -/

/-- The dual supremum `⨆ h, ofReal (∫ F h)` over bounded measurable `h` with `∫ e^h ≤ 1`. -/
noncomputable def dualSup (μ : Measure Ω) (F : Ω → ℝ≥0) : ℝ≥0∞ :=
  ⨆ (h : Ω → ℝ) (_ : Measurable h) (_ : ∃ C, ∀ x, |h x| ≤ C) (_ : ∫ x, Real.exp (h x) ∂μ ≤ 1),
    ENNReal.ofReal (∫ x, (F x : ℝ) * h x ∂μ)

omit [IsProbabilityMeasure μ] in
theorem le_dualSup (F : Ω → ℝ≥0) (h : Ω → ℝ) (hm : Measurable h) (hb : ∃ C, ∀ x, |h x| ≤ C)
    (h1 : ∫ x, Real.exp (h x) ∂μ ≤ 1) :
    ENNReal.ofReal (∫ x, (F x : ℝ) * h x ∂μ) ≤ dualSup μ F :=
  le_iSup_of_le h (le_iSup_of_le hm (le_iSup_of_le hb (le_iSup_of_le h1 le_rfl)))

theorem ofReal_integral_mul_le_entropyExt (F : Ω → ℝ≥0) (hFm : AEMeasurable F μ)
    (h : Ω → ℝ) (hm : Measurable h) (hb : ∃ C, ∀ x, |h x| ≤ C)
    (h1 : ∫ x, Real.exp (h x) ∂μ ≤ 1) :
    ENNReal.ofReal (∫ x, (F x : ℝ) * h x ∂μ) ≤ entropyExt μ F hFm := by
  by_cases hFlog : Integrable (fun x => (F x : ℝ) * Real.log (F x)) μ
  · exact ENNReal.ofReal_le_of_le_toReal (entropyExt_ge_integral_mul μ F hFm hFlog h hm hb h1)
  · rw [entropyExt_of_not_integrable μ F hFm hFlog]; exact le_top

theorem dualSup_le_entropyExt (F : Ω → ℝ≥0) (hFm : AEMeasurable F μ) :
    dualSup μ F ≤ entropyExt μ F hFm :=
  iSup_le fun h => iSup_le fun hm => iSup_le fun hb => iSup_le fun h1 =>
    ofReal_integral_mul_le_entropyExt F hFm h hm hb h1

omit [IsProbabilityMeasure μ] in
theorem dualSup_congr_ae (F F' : Ω → ℝ≥0) (hae : F =ᵐ[μ] F') : dualSup μ F = dualSup μ F' := by
  unfold dualSup
  refine iSup_congr fun h => iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => ?_
  congr 1
  exact integral_congr_ae (hae.mono fun x hx => by simp [hx])

/-- The hard direction for measurable `F`. -/
theorem entropyExt_le_dualSup_of_measurable (F : Ω → ℝ≥0) (hFmeas : Measurable F)
    (hF : Integrable (fun x => (F x : ℝ)) μ) :
    entropyExt μ F hFmeas.aemeasurable ≤ dualSup μ F := by
  set G : Ω → ℝ := fun x => (F x : ℝ) with hGdef
  have hG : Measurable G := hFmeas.coe_nnreal_real
  have hG0 : ∀ x, 0 ≤ G x := fun x => (F x).2
  set m : ℝ := ∫ x, G x ∂μ with hmdef
  have hm0 : 0 ≤ m := integral_nonneg hG0
  have hΦ : ∀ n, ENNReal.ofReal (∫ x, G x * hApprox μ G n x ∂μ) ≤ dualSup μ F := fun n =>
    le_dualSup F _ (measurable_hApprox hG n) (bdd_hApprox G n)
      (integral_exp_hApprox hG n).le
  by_cases hFlog : Integrable (fun x => G x * Real.log (G x)) μ
  · rw [entropyExt_of_integrable μ F _ hFlog]
    -- convergence of the approximants
    have hA : Tendsto (fun n => ∫ x, G x * Real.log (etR (G x) n) ∂μ) atTop
        (𝓝 (∫ x, G x * Real.log (G x) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => |G x * Real.log (G x)|)
        (fun n => (hG.mul (measurable_etR hG n).log).aestronglyMeasurable) hFlog.abs
        (fun n => Filter.Eventually.of_forall fun x => ?_)
        (Filter.Eventually.of_forall fun x => tendsto_mul_log_etR (hG0 x))
      rcases (hG0 x).eq_or_lt with h0 | h0
      · simp [← h0]
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h0]
        exact mul_le_mul_of_nonneg_left (abs_log_etR_le h0 n) h0.le
    have hB : Tendsto (fun n => m * Real.log (Zn μ G n)) atTop (𝓝 (m * Real.log m)) := by
      rcases hm0.eq_or_lt with h0 | h0
      · simp [← h0]
      · exact tendsto_const_nhds.mul ((tendsto_Zn hG hG0 hF).log h0.ne')
    have hT : Tendsto (fun n => ∫ x, G x * hApprox μ G n x ∂μ) atTop
        (𝓝 (∫ x, G x * Real.log (G x) ∂μ - m * Real.log m)) := by
      have := hA.sub hB
      refine this.congr fun n => ?_
      rw [integral_mul_hApprox hG hG0 hF n]
    exact le_of_tendsto' (ENNReal.tendsto_ofReal hT) hΦ
  · rw [entropyExt_of_not_integrable μ F _ hFlog]
    rw [top_le_iff]
    by_contra hS
    set K : ℝ := (dualSup μ F).toReal with hK
    have hΦK : ∀ n, ∫ x, G x * hApprox μ G n x ∂μ ≤ K := fun n =>
      (ENNReal.ofReal_le_iff_le_toReal hS).mp (hΦ n)
    set c : ℝ := Real.exp (-1) with hc
    have hcpos : 0 < c := Real.exp_pos _
    -- uniform upper bound of the truncated integrals
    have hbound : ∀ n, ∫ x, G x * Real.log (etR (G x) n) ∂μ ≤ K + m * Real.log (m + 1) := by
      intro n
      have h1 := integral_mul_hApprox hG hG0 hF n
      have h2 : Real.log (Zn μ G n) ≤ Real.log (m + 1) :=
        Real.log_le_log (Zn_pos hG n) (Zn_le hG hG0 hF n)
      have h3 := mul_le_mul_of_nonneg_left h2 hm0
      have := hΦK n
      linarith
    -- Fatou
    have hmeasn : ∀ n, Measurable fun x => G x * Real.log (etR (G x) n) + c := fun n =>
      (hG.mul (measurable_etR hG n).log).add_const c
    have hnn : ∀ n x, 0 ≤ G x * Real.log (etR (G x) n) + c := fun n x => by
      have := neg_exp_le_mul_log_etR (hG0 x) n; linarith
    have hint : ∀ n, Integrable (fun x => G x * Real.log (etR (G x) n) + c) μ := fun n =>
      (integrable_mul_log_etR hG hG0 hF n).add (integrable_const c)
    have hlim : ∀ x, Tendsto (fun n => ENNReal.ofReal (G x * Real.log (etR (G x) n) + c)) atTop
        (𝓝 (ENNReal.ofReal (G x * Real.log (G x) + c))) := fun x =>
      (ENNReal.tendsto_ofReal ((tendsto_mul_log_etR (hG0 x)).add_const c))
    have hfatou := lintegral_liminf_le (μ := μ) (u := (atTop : Filter ℕ))
      (f := fun n x => ENNReal.ofReal (G x * Real.log (etR (G x) n) + c))
      (fun n => (hmeasn n).ennreal_ofReal)
    have hlimeq : ∀ x, liminf (fun n => ENNReal.ofReal (G x * Real.log (etR (G x) n) + c)) atTop
        = ENNReal.ofReal (G x * Real.log (G x) + c) := fun x => (hlim x).liminf_eq
    simp_rw [hlimeq] at hfatou
    have hle : ∀ n, ∫⁻ x, ENNReal.ofReal (G x * Real.log (etR (G x) n) + c) ∂μ ≤
        ENNReal.ofReal (K + m * Real.log (m + 1) + c) := by
      intro n
      rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (Filter.Eventually.of_forall (hnn n))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_add (integrable_mul_log_etR hG hG0 hF n) (integrable_const c)]
      simp only [integral_const, probReal_univ, one_smul]
      linarith [hbound n]
    have hfin : ∫⁻ x, ENNReal.ofReal (G x * Real.log (G x) + c) ∂μ ≠ ⊤ := by
      exact ne_top_of_le_ne_top (b := ENNReal.ofReal (K + m * Real.log (m + 1) + c))
        ENNReal.ofReal_ne_top
        (hfatou.trans (liminf_le_of_frequently_le' (Filter.Frequently.of_forall hle)))
    have hGl : Integrable (fun x => G x * Real.log (G x) + c) μ :=
      (lintegral_ofReal_ne_top_iff_integrable
        ((hG.mul hG.log).add_const c).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          have := neg_exp_le_mul_log (hG0 x)
          show (0:ℝ) ≤ G x * Real.log (G x) + c
          linarith)).mp hfin
    exact hFlog ((hGl.sub (integrable_const c)).congr
      (Filter.Eventually.of_forall fun x => by simp))


theorem entropyExt_eq_dualSup (F : Ω → ℝ≥0) (hFm : AEMeasurable F μ)
    (hF : Integrable (fun x => (F x : ℝ)) μ) : entropyExt μ F hFm = dualSup μ F := by
  refine le_antisymm ?_ (dualSup_le_entropyExt F hFm)
  have hae : F =ᵐ[μ] hFm.mk F := hFm.ae_eq_mk
  have hF' : Integrable (fun x => ((hFm.mk F x : ℝ≥0) : ℝ)) μ :=
    hF.congr (hae.mono fun x hx => by simp [hx])
  rw [entropyExt_congr_ae μ F (hFm.mk F) hFm hFm.measurable_mk.aemeasurable hae,
    dualSup_congr_ae F (hFm.mk F) hae]
  exact entropyExt_le_dualSup_of_measurable _ hFm.measurable_mk hF'

variable (μ) in
/-- **Variational (sup) formula** for the extended entropy, including the value `⊤`. -/
theorem entropyExt_eq_iSup (F : Ω → ℝ≥0) (hFm : AEMeasurable F μ)
    (hF : Integrable (fun x => (F x : ℝ)) μ) :
    entropyExt μ F hFm = ⨆ (h : Ω → ℝ) (_ : Measurable h) (_ : ∃ C, ∀ x, |h x| ≤ C)
      (_ : ∫ x, Real.exp (h x) ∂μ ≤ 1), ENNReal.ofReal (∫ x, (F x : ℝ) * h x ∂μ) :=
  entropyExt_eq_dualSup F hFm hF

variable (μ) in
/-- **Lower semicontinuity of the entropy under `L¹` convergence.** -/
theorem entropyExt_le_liminf (Fn : ℕ → Ω → ℝ≥0) (hFnm : ∀ n, AEMeasurable (Fn n) μ)
    (F : Ω → ℝ≥0) (hFm : AEMeasurable F μ) (hF : Integrable (fun x => (F x : ℝ)) μ)
    (hFn : ∀ n, Integrable (fun x => (Fn n x : ℝ)) μ)
    (hconv : Tendsto (fun n => ∫ x, |(Fn n x : ℝ) - F x| ∂μ) atTop (𝓝 0)) :
    entropyExt μ F hFm ≤ liminf (fun n => entropyExt μ (Fn n) (hFnm n)) atTop := by
  rw [entropyExt_eq_iSup μ F hFm hF]
  refine iSup_le fun h => iSup_le fun hm => iSup_le fun hb => iSup_le fun h1 => ?_
  obtain ⟨C, hC⟩ := hb
  have hint : ∀ n, Integrable (fun x => (Fn n x : ℝ) * h x) μ := fun n =>
    integrable_mul_bdd (hFn n) hm hC
  have hint0 : Integrable (fun x => (F x : ℝ) * h x) μ := integrable_mul_bdd hF hm hC
  have key : ∀ n, ‖(∫ x, (Fn n x : ℝ) * h x ∂μ) - ∫ x, (F x : ℝ) * h x ∂μ‖ ≤
      |C| * ∫ x, |(Fn n x : ℝ) - F x| ∂μ := by
    intro n
    rw [← integral_sub (hint n) hint0, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (((hFn n).sub hF).abs.const_mul |C|)
      (Filter.Eventually.of_forall fun x => ?_)
    have : (Fn n x : ℝ) * h x - (F x : ℝ) * h x = ((Fn n x : ℝ) - F x) * h x := by ring
    rw [this, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC x).trans (le_abs_self C)) (abs_nonneg _)
  have hlim : Tendsto (fun n => ∫ x, (Fn n x : ℝ) * h x ∂μ) atTop (𝓝 (∫ x, (F x : ℝ) * h x ∂μ)) := by
    refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm key ?_)
    simpa using hconv.const_mul |C|
  have hle : ∀ n, ENNReal.ofReal (∫ x, (Fn n x : ℝ) * h x ∂μ) ≤ entropyExt μ (Fn n) (hFnm n) :=
    fun n => ofReal_integral_mul_le_entropyExt (Fn n) (hFnm n) h hm ⟨C, hC⟩ h1
  calc ENNReal.ofReal (∫ x, (F x : ℝ) * h x ∂μ)
      = liminf (fun n => ENNReal.ofReal (∫ x, (Fn n x : ℝ) * h x ∂μ)) atTop :=
        (ENNReal.tendsto_ofReal hlim).liminf_eq.symm
    _ ≤ _ := liminf_le_liminf (Filter.Eventually.of_forall hle)

end UniformLSI.Lib.Ext
