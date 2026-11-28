import RieszPoincare.Providers.EuclidBulkCore.GibbsForm
import RieszPoincare.Providers.EuclidBulk.OneLabel

/-!
# `pr:euclidean-bulk#J-comparison` (E-13)

Source L2505–L2509: "For `p = P^Ω(𝒜_N)`, drop the old–new interaction and insertion restrictions
from `pJ(f)`, retaining admissibility of the deleted exterior `Y`.  The old endpoint has law `ν_Y`,
and the resulting weight at the new endpoint is `e^{-U_Y(z)} dσ(z) = Z_Y dν_Y(z)`.  Thus
`pJ(f) ≤ ∑_i E_{P^Ω_{-i}}[1{Y admissible} Z_Y Var_{ν_Y} f]`."

Proof: `p E_{P*} = E_{P^Ω}[1_{𝒜_N} ·]`; `b_X(z) ≤ e^{-U_Y(z)}` and `X ∈ 𝒜_N ⇒ Y` admissible;
the Gibbs form `P^Ω = κ gasW σ^{⊗N}` (`cubeLaw_eq_smul`) disintegrates label `i` as
`gasW(X) = gasW(Y) e^{-U_Y(x_i)}`, and
`∫∫ e^{-U_Y(x)} e^{-U_Y(z)} |g(z) - g(x)|² dσ dσ = 2 Z_Y² Var_{ν_Y} g` (`double_incr_eq`).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace RieszPoincare.Providers.EuclidBulkCore

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.TagEuclid

/-! ### A weighted variance identity -/

section Weighted

variable {α : Type*} [MeasurableSpace α] (σ : Measure α) [IsProbabilityMeasure σ]

lemma integrable_of_abs_le {h : α → ℝ} (hm : Measurable h) {C : ℝ} (hC : ∀ x, |h x| ≤ C) :
    Integrable h σ :=
  Integrable.of_bound hm.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)

variable {w g : α → ℝ} (hw : Measurable w) (hg : Measurable g) (hw0 : ∀ x, 0 < w x)
  (hw1 : ∀ x, w x ≤ 1) {c : ℝ} (hgc : ∀ x, |g x| ≤ c)

include hw hw0 hw1 in
lemma integral_weight_pos : 0 < ∫ x, w x ∂σ := by
  have hi : Integrable w σ := integrable_of_abs_le σ hw (C := 1) fun x => by
    rw [abs_of_pos (hw0 x)]; exact hw1 x
  rw [integral_pos_iff_support_of_nonneg (fun x => (hw0 x).le) hi]
  have : Function.support w = Set.univ :=
    Set.eq_univ_of_forall fun x => (hw0 x).ne'
  rw [this, measure_univ]
  exact one_pos

include hw hw0 hw1 hg hgc in
/-- `Z Var_ν g = ∫ w g² - (∫ w g)² / Z` for `ν = (w/Z) σ`, `Z = ∫ w dσ`. -/
lemma weight_mul_variance :
    (∫ x, w x ∂σ) * Var[g; σ.withDensity fun z => ENNReal.ofReal (w z / ∫ x, w x ∂σ)] =
      ∫ x, w x * g x ^ 2 ∂σ - (∫ x, w x * g x ∂σ) ^ 2 / ∫ x, w x ∂σ := by
  set Z := ∫ x, w x ∂σ with hZ
  have hZ0 := integral_weight_pos σ hw hw0 hw1
  have hwi : Integrable w σ := integrable_of_abs_le σ hw (C := 1) fun x => by
    rw [abs_of_pos (hw0 x)]; exact hw1 x
  set ν := σ.withDensity fun z => ENNReal.ofReal (w z / Z)
  have hdm : Measurable fun z => ENNReal.ofReal (w z / Z) :=
    ENNReal.measurable_ofReal.comp (hw.div_const _)
  have hint : ∀ h : α → ℝ, ∫ x, h x ∂ν = ∫ x, w x / Z * h x ∂σ := by
    intro h
    rw [integral_withDensity_eq_integral_toReal_smul hdm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (div_nonneg (hw0 x).le hZ0.le)]
  have hν : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hwi.div_const _)
        (Filter.Eventually.of_forall fun x => div_nonneg (hw0 x).le hZ0.le),
      integral_div, div_self hZ0.ne', ENNReal.ofReal_one]⟩
  have hmem : MemLp g 2 ν := MemLp.of_bound hg.aestronglyMeasurable c
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hgc x)
  rw [variance_eq_sub hmem, hint, hint]
  have h1 : ∫ x, w x / Z * (g ^ 2) x ∂σ = (∫ x, w x * g x ^ 2 ∂σ) / Z := by
    rw [← integral_div]; congr 1; funext x; simp only [Pi.pow_apply]; ring
  have h2 : ∫ x, w x / Z * g x ∂σ = (∫ x, w x * g x ∂σ) / Z := by
    rw [← integral_div]; congr 1; funext x; ring
  rw [h1, h2]
  have hZne : Z ≠ 0 := hZ0.ne'
  field_simp

include hw hw0 hw1 hg hgc in
/-- **Double increment identity**:
`∫∫ w(x) w(z) |g(z) - g(x)|² dσ dσ = 2 Z (Z Var_ν g)`. -/
lemma double_incr_eq :
    ∫⁻ x, ENNReal.ofReal (w x) * ∫⁻ z, ENNReal.ofReal (w z * (g z - g x) ^ 2) ∂σ ∂σ =
      ENNReal.ofReal (2 * ((∫ x, w x ∂σ) *
        ((∫ x, w x ∂σ) * Var[g; σ.withDensity fun z => ENNReal.ofReal (w z / ∫ x, w x ∂σ)]))) := by
  rw [weight_mul_variance σ hw hg hw0 hw1 hgc]
  set Z := ∫ x, w x ∂σ with hZ
  set A₁ := ∫ x, w x * g x ∂σ with hA₁
  set A₂ := ∫ x, w x * g x ^ 2 ∂σ with hA₂
  have hZ0 := integral_weight_pos σ hw hw0 hw1
  have hwb : ∀ x, |w x| ≤ 1 := fun x => by rw [abs_of_pos (hw0 x)]; exact hw1 x
  have hwi : Integrable w σ := integrable_of_abs_le σ hw hwb
  have hwgi : Integrable (fun x => w x * g x) σ :=
    integrable_of_abs_le σ (hw.mul hg) (C := c) fun x => by
      rw [abs_mul]; nlinarith [hwb x, hgc x, abs_nonneg (w x), abs_nonneg (g x)]
  have hwg2i : Integrable (fun x => w x * g x ^ 2) σ :=
    integrable_of_abs_le σ (hw.mul (hg.pow_const 2)) (C := c ^ 2) fun x => by
      rw [abs_mul, abs_pow]
      have : |g x| ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hgc x) 2
      nlinarith [hwb x, abs_nonneg (w x), sq_nonneg (|g x|)]
  -- the inner integral
  have hinner : ∀ x, ∫ z, w z * (g z - g x) ^ 2 ∂σ = A₂ - 2 * g x * A₁ + g x ^ 2 * Z := by
    intro x
    have : (fun z => w z * (g z - g x) ^ 2) =
        fun z => w z * g z ^ 2 - 2 * g x * (w z * g z) + g x ^ 2 * w z := by
      funext z; ring
    have e1 : ∫ z, (w z * g z ^ 2 - 2 * g x * (w z * g z) + g x ^ 2 * w z) ∂σ =
        ∫ z, (w z * g z ^ 2 - 2 * g x * (w z * g z)) ∂σ + ∫ z, g x ^ 2 * w z ∂σ :=
      integral_add (hwg2i.sub (hwgi.const_mul _)) (hwi.const_mul _)
    have e2 : ∫ z, (w z * g z ^ 2 - 2 * g x * (w z * g z)) ∂σ =
        ∫ z, w z * g z ^ 2 ∂σ - ∫ z, 2 * g x * (w z * g z) ∂σ :=
      integral_sub hwg2i (hwgi.const_mul _)
    rw [this, e1, e2, integral_const_mul, integral_const_mul]
  have hinner_nn : ∀ x, 0 ≤ ∫ z, w z * (g z - g x) ^ 2 ∂σ := fun x =>
    integral_nonneg fun z => mul_nonneg (hw0 z).le (sq_nonneg _)
  have hincr_i : ∀ x, Integrable (fun z => w z * (g z - g x) ^ 2) σ := fun x =>
    integrable_of_abs_le σ (hw.mul ((hg.sub measurable_const).pow_const 2)) (C := (2 * c) ^ 2)
      fun z => by
        rw [abs_mul, abs_pow]
        have h1 : |g z - g x| ≤ 2 * c := (abs_sub _ _).trans (by linarith [hgc z, hgc x])
        have : |g z - g x| ^ 2 ≤ (2 * c) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        nlinarith [hwb z, abs_nonneg (w z), sq_nonneg (|g z - g x|)]
  have hstep : ∀ x, ENNReal.ofReal (w x) * ∫⁻ z, ENNReal.ofReal (w z * (g z - g x) ^ 2) ∂σ =
      ENNReal.ofReal (w x * (A₂ - 2 * g x * A₁ + g x ^ 2 * Z)) := by
    intro x
    rw [← ofReal_integral_eq_lintegral_ofReal (hincr_i x)
      (Filter.Eventually.of_forall fun z => mul_nonneg (hw0 z).le (sq_nonneg _)),
      ← ENNReal.ofReal_mul (hw0 x).le, hinner]
  rw [lintegral_congr hstep]
  have houter_i : Integrable (fun x => w x * (A₂ - 2 * g x * A₁ + g x ^ 2 * Z)) σ := by
    have : (fun x => w x * (A₂ - 2 * g x * A₁ + g x ^ 2 * Z)) =
        fun x => A₂ * w x - 2 * A₁ * (w x * g x) + Z * (w x * g x ^ 2) := by
      funext x; ring
    rw [this]
    exact ((hwi.const_mul _).sub (hwgi.const_mul _)).add (hwg2i.const_mul _)
  rw [← ofReal_integral_eq_lintegral_ofReal houter_i (Filter.Eventually.of_forall fun x => by
    show 0 ≤ w x * (A₂ - 2 * g x * A₁ + g x ^ 2 * Z)
    rw [← hinner]; exact mul_nonneg (hw0 x).le (hinner_nn x))]
  congr 1
  have : (fun x => w x * (A₂ - 2 * g x * A₁ + g x ^ 2 * Z)) =
      fun x => A₂ * w x - 2 * A₁ * (w x * g x) + Z * (w x * g x ^ 2) := by
    funext x; ring
  have e1 : ∫ x, (A₂ * w x - 2 * A₁ * (w x * g x) + Z * (w x * g x ^ 2)) ∂σ =
      ∫ x, (A₂ * w x - 2 * A₁ * (w x * g x)) ∂σ + ∫ x, Z * (w x * g x ^ 2) ∂σ :=
    integral_add ((hwi.const_mul _).sub (hwgi.const_mul _)) (hwg2i.const_mul _)
  have e2 : ∫ x, (A₂ * w x - 2 * A₁ * (w x * g x)) ∂σ =
      ∫ x, A₂ * w x ∂σ - ∫ x, 2 * A₁ * (w x * g x) ∂σ :=
    integral_sub (hwi.const_mul _) (hwgi.const_mul _)
  rw [this, e1, e2, integral_const_mul, integral_const_mul, integral_const_mul]
  have hZne : Z ≠ 0 := hZ0.ne'
  rw [← hZ, ← hA₁, ← hA₂]
  field_simp
  ring

end Weighted

/-! ### Measurability and invariance -/

section Model

variable {d N : ℕ}

lemma measurable_tagPot (s b β : ℝ) (i : Fin N) :
    Measurable fun p : (Fin N → OneParticle d) × OneParticle d => tagPot s b β i p.1 p.2 := by
  unfold tagPot euG
  refine measurable_const.mul (Finset.measurable_sum _ fun j _ => measurable_const.mul ?_)
  exact (measurable_snd.sub ((measurable_pi_apply j).comp measurable_fst)).norm.pow_const _

lemma measurableSet_extAdm (s K u : ℝ) (M : ℕ) (i : Fin N) :
    MeasurableSet {X : Fin N → OneParticle d | extAdm s K u M i X} := by
  have h : {X : Fin N → OneParticle d | extAdm s K u M i X} =
      ⋂ j : ℕ, ⋂ (_ : (N : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ j)⁻¹), ⋂ κ : Fin d → ℤ,
        {X : Fin N → OneParticle d |
          (Finset.univ.filter fun l => l ≠ i ∧ dyadicIndex j (X l) = κ).card ≤
            bulkCap K u M N j} := by
    ext X; simp [extAdm]
  rw [h]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun κ => ?_
  have hm : Measurable fun X : Fin N → OneParticle d =>
      (Finset.univ.filter fun l => l ≠ i ∧ dyadicIndex j (X l) = κ).card := by
    simp_rw [Finset.card_filter]
    refine Finset.measurable_sum _ fun l _ => Measurable.ite ?_ measurable_const measurable_const
    have : {X : Fin N → OneParticle d | l ≠ i ∧ dyadicIndex j (X l) = κ} =
        {_X | l ≠ i} ∩ (fun X : Fin N → OneParticle d => X l) ⁻¹' dyadicCell d j κ := rfl
    rw [this]
    exact (MeasurableSet.const _).inter (measurable_pi_apply l (measurableSet_dyadicCell d j κ))
  exact hm measurableSet_Iic

lemma tagPot_update (s b β : ℝ) (i : Fin N) (X : Fin N → OneParticle d) (y z : OneParticle d) :
    tagPot s b β i (Function.update X i y) z = tagPot s b β i X z := by
  unfold tagPot
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma tagZ_update (s b β : ℝ) (q : OneParticle d → ℝ) (i : Fin N) (X : Fin N → OneParticle d)
    (y : OneParticle d) : tagZ d N s b β q i (Function.update X i y) = tagZ d N s b β q i X := by
  unfold tagZ; simp_rw [tagPot_update]

lemma tagLaw_update (s b β : ℝ) (q : OneParticle d → ℝ) (i : Fin N) (X : Fin N → OneParticle d)
    (y : OneParticle d) : tagLaw d N s b β q i (Function.update X i y) = tagLaw d N s b β q i X := by
  unfold tagLaw; simp_rw [tagPot_update, tagZ_update]

lemma tagVar_update (s b β : ℝ) (q : OneParticle d → ℝ) (f : (Fin N → OneParticle d) → ℝ)
    (i : Fin N) (X : Fin N → OneParticle d) (y : OneParticle d) :
    tagVar d N s b β q f i (Function.update X i y) = tagVar d N s b β q f i X := by
  unfold tagVar; simp_rw [tagLaw_update, Function.update_idem]

lemma extAdm_update (s K u : ℝ) (M : ℕ) (i : Fin N) (X : Fin N → OneParticle d)
    (y : OneParticle d) : extAdm s K u M i (Function.update X i y) ↔ extAdm s K u M i X := by
  unfold extAdm
  have : ∀ j κ, (Finset.univ.filter fun l => l ≠ i ∧ dyadicIndex j (Function.update X i y l) = κ) =
      Finset.univ.filter fun l => l ≠ i ∧ dyadicIndex j (X l) = κ := by
    intro j κ
    refine Finset.filter_congr fun l _ => ?_
    constructor
    · rintro ⟨hl, h⟩; exact ⟨hl, by rwa [Function.update_of_ne hl] at h⟩
    · rintro ⟨hl, h⟩; exact ⟨hl, by rwa [Function.update_of_ne hl]⟩
  simp_rw [this]

lemma extAdm_of_adm (s K u : ℝ) (M : ℕ) (i : Fin N) {X : Fin N → OneParticle d}
    (hX : X ∈ admPi d N s K u M) : extAdm s K u M i X := by
  intro j hj κ
  refine le_trans (Finset.card_le_card fun l hl => ?_) (hX j hj κ)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  exact hl.2

lemma insRate_le (s b β K u : ℝ) (M : ℕ) (hb : 0 ≤ b) (hβ : 0 ≤ β) (i : Fin N)
    (X : Fin N → OneParticle d) (z : OneParticle d) :
    insRate s b β K u M X z ≤ Real.exp (-tagPot s b β i X z) := by
  unfold insRate tagPot
  have hG : ∀ j, 0 ≤ euG s b z (X j) := fun j => mul_nonneg hb (Real.rpow_nonneg (norm_nonneg _) _)
  have hsum : ∑ j ∈ Finset.univ.erase i, euG s b z (X j) ≤ ∑ j, euG s b z (X j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => hG j
  have ha : 0 ≤ β / N := div_nonneg hβ (Nat.cast_nonneg _)
  calc Real.exp (-(β / N * ∑ j, euG s b z (X j))) * _
      ≤ Real.exp (-(β / N * ∑ j, euG s b z (X j))) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        split_ifs <;> norm_num
    _ ≤ _ := by
        rw [mul_one, Real.exp_le_exp]
        exact neg_le_neg (mul_le_mul_of_nonneg_left hsum ha)

lemma tagW_eq {n : ℕ} (s b β : ℝ) (i : Fin (n + 1)) (Y : Fin n → OneParticle d)
    (x z : OneParticle d) :
    tagW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) z Y =
      ENNReal.ofReal (Real.exp (-tagPot s b β i (ins i x Y) z)) := by
  unfold tagW tagPot
  congr 3
  congr 1
  have h := Fin.sum_univ_succAbove (fun j => euG s b z (ins i x Y j)) i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  have h2 := add_left_cancel h
  rw [h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ins_eq, Fin.insertNth_apply_succAbove]
  rfl

end Model

/-! ### Real integrals bounded by lower integrals -/

lemma ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {h : α → ℝ} (h0 : ∀ x, 0 ≤ h x) :
    ENNReal.ofReal (∫ x, h x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (h x) ∂μ := by
  by_cases hm : AEStronglyMeasurable h μ
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0) hm]
    exact ENNReal.ofReal_toReal_le
  · rw [integral_non_aestronglyMeasurable hm, ENNReal.ofReal_zero]
    exact bot_le

/-! ### The comparison -/

section Comparison

variable {d : ℕ}

/-- Disintegration of label `i` under `gasW σ^{⊗(n+1)}`. -/
lemma lintegral_gas_disint {n : ℕ} (σ : Measure (OneParticle d)) [IsProbabilityMeasure σ]
    (s b θ : ℝ) (i : Fin (n + 1)) (H : (Fin (n + 1) → OneParticle d) → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ X, H X * gasW (rieszG s b) θ X ∂(Measure.pi fun _ : Fin (n + 1) => σ) =
      ∫⁻ Y, gasW (rieszG s b) θ Y * ∫⁻ x, tagW (rieszG s b) θ x Y * H (ins i x Y) ∂σ
        ∂(Measure.pi fun _ : Fin n => σ) := by
  have h := lintegral_insert_ext σ (rieszG s b) (measurable_rieszG s b) (rieszG_symm s b)
    (θ := θ) i (fun _ => 1) measurable_const H hH
  simp only [one_mul] at h
  rw [h]
  have hmeas : Measurable (Function.uncurry fun (x : OneParticle d) (Y : Fin n → OneParticle d) =>
      H (ins i x Y) * (gasW (rieszG s b) θ Y * tagW (rieszG s b) θ x Y)) :=
    (hH.comp (measurable_ins i)).mul
      (((measurable_gasW _ (measurable_rieszG s b) θ n).comp measurable_snd).mul
        (measurable_tagW _ (measurable_rieszG s b) θ n))
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine lintegral_congr fun Y => ?_
  rw [← lintegral_const_mul]
  · refine lintegral_congr fun x => ?_
    ring
  · exact (measurable_tagW _ (measurable_rieszG s b) θ n).comp
      (f := fun x => (x, Y)) (by fun_prop) |>.mul
      ((hH.comp (measurable_ins i)).comp (f := fun x => (x, Y)) (by fun_prop))

/-- The integrand `Φ_i` (old–new increments weighted by `e^{-U_Y}`, exterior admissible). -/
noncomputable def phiI (d N : ℕ) (s b β K u : ℝ) (M : ℕ) (q : OneParticle d → ℝ)
    (f : (Fin N → OneParticle d) → ℝ) (i : Fin N) (X : Fin N → OneParticle d) : ℝ≥0∞ :=
  {X | extAdm s K u M i X}.indicator (fun X => ∫⁻ z, ENNReal.ofReal
    (Real.exp (-tagPot s b β i X z) * (f (Function.update X i z) - f X) ^ 2)
      ∂bulkSigma d N q) X

/-- The integrand `Ψ_i = 1{Y adm} Z_Y Var_{ν_Y} f`. -/
noncomputable def psiI (d N : ℕ) (s b β K u : ℝ) (M : ℕ) (q : OneParticle d → ℝ)
    (f : (Fin N → OneParticle d) → ℝ) (i : Fin N) (X : Fin N → OneParticle d) : ℝ≥0∞ :=
  ENNReal.ofReal ({X | extAdm s K u M i X}.indicator
    (fun X => tagZ d N s b β q i X * tagVar d N s b β q f i X) X)

variable {N : ℕ}

lemma tagZ_mul_tagVar_eq {s b β : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) {q : OneParticle d → ℝ}
    [IsProbabilityMeasure (bulkSigma d N q)] {f : (Fin N → OneParticle d) → ℝ}
    (hfm : Measurable f) {c : ℝ} (hc : ∀ X, |f X| ≤ c) (i : Fin N) (X : Fin N → OneParticle d) :
    tagZ d N s b β q i X * tagVar d N s b β q f i X =
      ∫ z, Real.exp (-tagPot s b β i X z) * f (Function.update X i z) ^ 2 ∂bulkSigma d N q -
        (∫ z, Real.exp (-tagPot s b β i X z) * f (Function.update X i z) ∂bulkSigma d N q) ^ 2 /
          tagZ d N s b β q i X := by
  have hU : ∀ z, 0 ≤ tagPot s b β i X z := fun z =>
    mul_nonneg (div_nonneg hβ (Nat.cast_nonneg _)) (Finset.sum_nonneg fun j _ =>
      mul_nonneg hb (Real.rpow_nonneg (norm_nonneg _) _))
  exact weight_mul_variance (bulkSigma d N q)
    ((measurable_tagPot s b β i).comp (f := fun z => (X, z)) (by fun_prop)).neg.exp
    (hfm.comp (measurable_update' (a := i) |>.comp (f := fun z => (X, z)) (by fun_prop)))
    (fun z => Real.exp_pos _) (fun z => Real.exp_le_one_iff.2 (by linarith [hU z]))
    (fun z => hc _)

lemma measurable_psiI {s b β K u : ℝ} {M : ℕ} (hb : 0 ≤ b) (hβ : 0 ≤ β)
    {q : OneParticle d → ℝ} [IsProbabilityMeasure (bulkSigma d N q)]
    {f : (Fin N → OneParticle d) → ℝ} (hfm : Measurable f) {c : ℝ} (hc : ∀ X, |f X| ≤ c)
    (i : Fin N) : Measurable (psiI d N s b β K u M q f i) := by
  have hw : Measurable fun p : (Fin N → OneParticle d) × OneParticle d =>
      Real.exp (-tagPot s b β i p.1 p.2) := (measurable_tagPot s b β i).neg.exp
  have hg : Measurable fun p : (Fin N → OneParticle d) × OneParticle d =>
      f (Function.update p.1 i p.2) := hfm.comp measurable_update'
  have h2 : Measurable fun X : Fin N → OneParticle d =>
      ∫ z, Real.exp (-tagPot s b β i X z) * f (Function.update X i z) ^ 2 ∂bulkSigma d N q :=
    (StronglyMeasurable.integral_prod_right' (f := fun p => Real.exp (-tagPot s b β i p.1 p.2) *
      f (Function.update p.1 i p.2) ^ 2) (hw.mul (hg.pow_const 2)).stronglyMeasurable).measurable
  have h1 : Measurable fun X : Fin N → OneParticle d =>
      ∫ z, Real.exp (-tagPot s b β i X z) * f (Function.update X i z) ∂bulkSigma d N q :=
    (StronglyMeasurable.integral_prod_right' (f := fun p => Real.exp (-tagPot s b β i p.1 p.2) *
      f (Function.update p.1 i p.2)) (hw.mul hg).stronglyMeasurable).measurable
  have h0 : Measurable fun X : Fin N → OneParticle d => tagZ d N s b β q i X :=
    (StronglyMeasurable.integral_prod_right' (f := fun p => Real.exp (-tagPot s b β i p.1 p.2))
      hw.stronglyMeasurable).measurable
  have hform : (fun X => tagZ d N s b β q i X * tagVar d N s b β q f i X) = fun X =>
      ∫ z, Real.exp (-tagPot s b β i X z) * f (Function.update X i z) ^ 2 ∂bulkSigma d N q -
        (∫ z, Real.exp (-tagPot s b β i X z) * f (Function.update X i z) ∂bulkSigma d N q) ^ 2 /
          tagZ d N s b β q i X := by
    funext X; exact tagZ_mul_tagVar_eq hb hβ hfm hc i X
  unfold psiI
  rw [hform]
  exact ENNReal.measurable_ofReal.comp
    ((h2.sub ((h1.pow_const 2).div h0)).indicator (measurableSet_extAdm s K u M i))

lemma measurable_phiI {s b β K u : ℝ} {M : ℕ} {q : OneParticle d → ℝ}
    [IsProbabilityMeasure (bulkSigma d N q)] {f : (Fin N → OneParticle d) → ℝ} (hfm : Measurable f) (i : Fin N) :
    Measurable (phiI d N s b β K u M q f i) := by
  have hw : Measurable fun p : (Fin N → OneParticle d) × OneParticle d =>
      Real.exp (-tagPot s b β i p.1 p.2) := (measurable_tagPot s b β i).neg.exp
  have hg : Measurable fun p : (Fin N → OneParticle d) × OneParticle d =>
      f (Function.update p.1 i p.2) := hfm.comp measurable_update'
  unfold phiI
  refine Measurable.indicator ?_ (measurableSet_extAdm s K u M i)
  exact Measurable.lintegral_prod_right' (f := fun p => ENNReal.ofReal
    (Real.exp (-tagPot s b β i p.1 p.2) * (f (Function.update p.1 i p.2) - f p.1) ^ 2))
    (ENNReal.measurable_ofReal.comp (hw.mul ((hg.sub (hfm.comp measurable_fst)).pow_const 2)))

/-- The fibre computation: for a fixed exterior `Y`,
`∫ e^{-U_Y(x)} Φ_i(Y, x) dσ(x) ≤ 2 ∫ e^{-U_Y(x)} Ψ_i(Y, x) dσ(x)`. -/
lemma fiber_bound {n : ℕ} {s b β K u : ℝ} {M : ℕ} (hb : 0 ≤ b) (hβ : 0 ≤ β)
    {q : OneParticle d → ℝ} [IsProbabilityMeasure (bulkSigma d (n + 1) q)]
    {f : (Fin (n + 1) → OneParticle d) → ℝ} (hfm : Measurable f) {c : ℝ}
    (hc : ∀ X, |f X| ≤ c) (i : Fin (n + 1)) (Y : Fin n → OneParticle d) :
    ∫⁻ x, tagW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) x Y *
        phiI d (n + 1) s b β K u M q f i (ins i x Y) ∂bulkSigma d (n + 1) q ≤
      2 * ∫⁻ x, tagW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) x Y *
        psiI d (n + 1) s b β K u M q f i (ins i x Y) ∂bulkSigma d (n + 1) q := by
  set σ := bulkSigma d (n + 1) q
  set X₀ := ins i (0 : OneParticle d) Y with hX₀
  have hins : ∀ x, ins i x Y = Function.update X₀ i x := fun x => (update_ins i 0 x Y).symm
  set w : OneParticle d → ℝ := fun z => Real.exp (-tagPot s b β i X₀ z) with hwdef
  set g : OneParticle d → ℝ := fun z => f (Function.update X₀ i z) with hgdef
  have hU : ∀ z, 0 ≤ tagPot s b β i X₀ z := fun z =>
    mul_nonneg (div_nonneg hβ (Nat.cast_nonneg _)) (Finset.sum_nonneg fun j _ =>
      mul_nonneg hb (Real.rpow_nonneg (norm_nonneg _) _))
  have hwm : Measurable w :=
    ((measurable_tagPot s b β i).comp (f := fun z => (X₀, z)) (by fun_prop)).neg.exp
  have hgm : Measurable g :=
    hfm.comp (measurable_update' (a := i) |>.comp (f := fun z => (X₀, z)) (by fun_prop))
  have hw0 : ∀ z, 0 < w z := fun z => Real.exp_pos _
  have hw1 : ∀ z, w z ≤ 1 := fun z => Real.exp_le_one_iff.2 (by linarith [hU z])
  have hgc : ∀ z, |g z| ≤ c := fun z => hc _
  have htag : ∀ x, tagW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) x Y = ENNReal.ofReal (w x) :=
    fun x => tagW_eq s b β i Y 0 x
  have hphi : ∀ x, phiI d (n + 1) s b β K u M q f i (ins i x Y) =
      {X | extAdm s K u M i X}.indicator (fun _ =>
        ∫⁻ z, ENNReal.ofReal (w z * (g z - g x) ^ 2) ∂σ) X₀ := by
    intro x
    unfold phiI
    rw [hins x]
    by_cases hX : extAdm s K u M i X₀
    · rw [Set.indicator_of_mem ((extAdm_update s K u M i X₀ x).2 hX),
        Set.indicator_of_mem (show X₀ ∈ {X | extAdm s K u M i X} from hX)]
      refine lintegral_congr fun z => ?_
      simp only [hwdef, hgdef, tagPot_update, Function.update_idem]
    · rw [Set.indicator_of_notMem (show Function.update X₀ i x ∉ {X | extAdm s K u M i X} from
        fun h => hX ((extAdm_update s K u M i X₀ x).1 h)),
        Set.indicator_of_notMem (show X₀ ∉ {X | extAdm s K u M i X} from hX)]
  have hpsi : ∀ x, psiI d (n + 1) s b β K u M q f i (ins i x Y) =
      psiI d (n + 1) s b β K u M q f i X₀ := by
    intro x
    unfold psiI
    rw [hins x]
    by_cases hX : extAdm s K u M i X₀
    · rw [Set.indicator_of_mem ((extAdm_update s K u M i X₀ x).2 hX),
        Set.indicator_of_mem (show X₀ ∈ {X | extAdm s K u M i X} from hX), tagZ_update,
        tagVar_update]
    · rw [Set.indicator_of_notMem (show Function.update X₀ i x ∉ {X | extAdm s K u M i X} from
        fun h => hX ((extAdm_update s K u M i X₀ x).1 h)),
        Set.indicator_of_notMem (show X₀ ∉ {X | extAdm s K u M i X} from hX)]
  simp_rw [htag, hphi, hpsi]
  by_cases hX : extAdm s K u M i X₀
  · have hXm : X₀ ∈ {X | extAdm s K u M i X} := hX
    simp only [Set.indicator_of_mem hXm]
    rw [double_incr_eq σ hwm hgm hw0 hw1 hgc]
    have hZ : ∫ x, w x ∂σ = tagZ d (n + 1) s b β q i X₀ := rfl
    have hV : Var[g; σ.withDensity fun z => ENNReal.ofReal (w z / ∫ x, w x ∂σ)] =
        tagVar d (n + 1) s b β q f i X₀ := rfl
    rw [hV, hZ]
    unfold psiI
    rw [Set.indicator_of_mem hXm, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    have hZ0 : 0 ≤ tagZ d (n + 1) s b β q i X₀ := integral_nonneg fun z => (Real.exp_pos _).le
    have hV0 : 0 ≤ tagVar d (n + 1) s b β q f i X₀ := variance_nonneg _ _
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_abs_le σ hwm (C := 1) fun x => by
        rw [abs_of_pos (hw0 x)]; exact hw1 x) (Filter.Eventually.of_forall fun x => (hw0 x).le),
      hZ, ← ENNReal.ofReal_mul hZ0, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num)]
  · have hXm : X₀ ∉ {X | extAdm s K u M i X} := hX
    simp only [Set.indicator_of_notMem hXm, mul_zero, lintegral_zero]
    exact bot_le

end Comparison

/-- **`pr:euclidean-bulk#J-comparison`** (L2505–L2509). -/
theorem jComparison : JComparisonStmt := by
  intro d s b B u 𝒬 qh Cg CP m hset K _hK M N hN β hβ _hβB q hq f hfm hfb
  obtain ⟨hd, hs, _hsd, hb, _hsu, _hud, hm, hF⟩ := hset
  obtain ⟨hq0, hq1, -⟩ := hF.1 q hq
  obtain ⟨c, hc⟩ := hfb
  have hrefP := referenceLaw_isProbability q (fun x => (hq0 x).le) hq1
  have hΩ : refLaw q (openCube d (bulkRadius N)) ≠ 0 := by
    have h1 : m ≤ (refLaw q).real (openCube d 1) := hF.2.2.2.2.2 q hq
    have hR : (1 : ℝ) ≤ bulkRadius N := by
      unfold bulkRadius; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈Real.log ((N : ℝ) + 2) ^ 2⌉₊]
    have hsub : openCube d 1 ⊆ openCube d (bulkRadius N) := fun x hx k => (hx k).trans_le hR
    intro h0
    have : (refLaw q).real (openCube d 1) = 0 := by
      rw [measureReal_def, measure_mono_null hsub h0, ENNReal.toReal_zero]
    linarith
  have hσ : IsProbabilityMeasure (bulkSigma d N q) := by
    unfold bulkSigma; exact cond_isProbabilityMeasure hΩ
  obtain ⟨κ, hκ⟩ := cubeLaw_eq_smul (N := N) (by omega) hs hb hβ (fun x => (hq0 x).le) hq1 hΩ
  have hcubeF : IsFiniteMeasure (cubeLaw d N s b β q) := by unfold cubeLaw; infer_instance
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  set σ := bulkSigma d (n + 1) q with hσdef
  set cube := cubeLaw d (n + 1) s b β q with hcubedef
  set h : Fin (n + 1) → (Fin (n + 1) → OneParticle d) → ℝ := fun i X =>
    ∫ z, insRate s b β K u M X z * (f (Function.update X i z) - f X) ^ 2 ∂σ with hhdef
  have hrate0 : ∀ (X : Fin (n + 1) → OneParticle d) (z : OneParticle d),
      0 ≤ insRate s b β K u M X z := fun X z => by
    unfold insRate; split_ifs <;> positivity
  have hh0 : ∀ i X, 0 ≤ h i X := fun i X =>
    integral_nonneg fun z => mul_nonneg (hrate0 X z) (sq_nonneg _)
  have hA := measurableSet_admPi (d := d) (N := n + 1) s K u M
  have hstep : ∀ i : Fin (n + 1), cube.real (admPi d (n + 1) s K u M) *
      ((1 / 2 : ℝ) * ∫ X, h i X ∂starLaw d (n + 1) s b β K u M q) =
      (1 / 2 : ℝ) * ∫ X, (admPi d (n + 1) s K u M).indicator (h i) X ∂cube := by
    intro i
    rw [mul_left_comm, starLaw, ← hcubedef, real_mul_integral_cond, integral_indicator hA]
  rw [replJ, Finset.mul_sum]
  refine (congrArg ENNReal.ofReal (Finset.sum_congr rfl fun i _ => hstep i)).trans_le ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ =>
    mul_nonneg (by norm_num) (integral_nonneg fun X => Set.indicator_nonneg (fun X _ => hh0 i X) X)]
  refine Finset.sum_le_sum fun i _ => ?_
  -- step a: real integral to `Φ_i`
  have ha : ENNReal.ofReal ((1 / 2 : ℝ) * ∫ X, (admPi d (n + 1) s K u M).indicator (h i) X ∂cube) ≤
      ENNReal.ofReal (1 / 2) * ∫⁻ X, phiI d (n + 1) s b β K u M q f i X ∂cube := by
    rw [ENNReal.ofReal_mul (by norm_num)]
    refine mul_le_mul_right ((ofReal_integral_le_lintegral cube fun X =>
      Set.indicator_nonneg (fun X _ => hh0 i X) X).trans (lintegral_mono fun X => ?_)) _
    by_cases hX : X ∈ admPi d (n + 1) s K u M
    · rw [Set.indicator_of_mem hX]
      unfold phiI
      rw [Set.indicator_of_mem (show X ∈ {X | extAdm s K u M i X} from
        extAdm_of_adm s K u M i hX)]
      refine (ofReal_integral_le_lintegral σ fun z =>
        mul_nonneg (hrate0 X z) (sq_nonneg _)).trans (lintegral_mono fun z => ?_)
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (insRate_le s b β K u M hb.le hβ i X z) (sq_nonneg _))
    · rw [Set.indicator_of_notMem hX, ENNReal.ofReal_zero]; exact bot_le
  refine ha.trans ?_
  -- step b: the Gibbs form
  have hW := measurable_gasW' (d := d) (N := n + 1) s b (β / ((n + 1 : ℕ) : ℝ))
  have hΦ := measurable_phiI (s := s) (b := b) (β := β) (K := K) (u := u) (M := M) (q := q) hfm i
  have hΨ := measurable_psiI (s := s) (b := b) (β := β) (K := K) (u := u) (M := M) (q := q)
    hb.le hβ hfm hc i
  rw [show (∫⁻ X, ENNReal.ofReal ({X | extAdm s K u M i X}.indicator
      (fun X => tagZ d (n + 1) s b β q i X * tagVar d (n + 1) s b β q f i X) X) ∂cube) =
      ∫⁻ X, psiI d (n + 1) s b β K u M q f i X ∂cube from rfl]
  rw [hκ, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ hW hΦ, lintegral_withDensity_eq_lintegral_mul _ hW hΨ,
    smul_eq_mul, smul_eq_mul]
  -- step c: disintegrate label `i`
  have hdis : ∀ H : (Fin (n + 1) → OneParticle d) → ℝ≥0∞, Measurable H →
      ∫⁻ X, ((gasW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) :
        (Fin (n + 1) → OneParticle d) → ℝ≥0∞) * H) X ∂(Measure.pi fun _ => σ) =
      ∫⁻ Y, gasW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) Y *
        ∫⁻ x, tagW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) x Y * H (ins i x Y) ∂σ
        ∂(Measure.pi fun _ : Fin n => σ) := by
    intro H hH
    rw [← lintegral_gas_disint σ s b _ i H hH]
    exact lintegral_congr fun X => mul_comm _ _
  rw [hdis _ hΦ, hdis _ hΨ]
  have hc2 : ∫⁻ Y, gasW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) Y *
        ∫⁻ x, tagW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) x Y *
          phiI d (n + 1) s b β K u M q f i (ins i x Y) ∂σ ∂(Measure.pi fun _ : Fin n => σ) ≤
      2 * ∫⁻ Y, gasW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) Y *
        ∫⁻ x, tagW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) x Y *
          psiI d (n + 1) s b β K u M q f i (ins i x Y) ∂σ ∂(Measure.pi fun _ : Fin n => σ) := by
    rw [← lintegral_const_mul' _ _ (by norm_num)]
    refine lintegral_mono fun Y => ?_
    rw [mul_left_comm]
    exact mul_le_mul_right (fiber_bound hb.le hβ hfm hc i Y) _
  calc ENNReal.ofReal (1 / 2) * (κ * ∫⁻ Y, _ ∂(Measure.pi fun _ : Fin n => σ))
      ≤ ENNReal.ofReal (1 / 2) * (κ * (2 * ∫⁻ Y, gasW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) Y *
        ∫⁻ x, tagW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) x Y *
          psiI d (n + 1) s b β K u M q f i (ins i x Y) ∂σ ∂(Measure.pi fun _ : Fin n => σ))) :=
        mul_le_mul_right (mul_le_mul_right hc2 _) _
    _ = κ * ∫⁻ Y, gasW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) Y *
        ∫⁻ x, tagW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) x Y *
          psiI d (n + 1) s b β K u M q f i (ins i x Y) ∂σ ∂(Measure.pi fun _ : Fin n => σ) := by
        have h2 : ENNReal.ofReal (1 / 2) * 2 = 1 := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
        calc _ = (ENNReal.ofReal (1 / 2) * 2) * (κ * ∫⁻ Y, gasW (rieszG s b)
              (β / ((n + 1 : ℕ) : ℝ)) Y * ∫⁻ x, tagW (rieszG s b) (β / ((n + 1 : ℕ) : ℝ)) x Y *
                psiI d (n + 1) s b β K u M q f i (ins i x Y) ∂σ
                ∂(Measure.pi fun _ : Fin n => σ)) := by ring
          _ = _ := by rw [h2, one_mul]

end RieszPoincare.Providers.EuclidBulkCore
