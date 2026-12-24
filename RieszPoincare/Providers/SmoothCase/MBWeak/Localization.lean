module

public import RieszPoincare.Providers.SmoothCase.MBWeak.Separation

@[expose] public section

set_option autoImplicit false

/-!
# `eq:weak#localization` (L774–L779)

`localization : LocalizationStmt` — PROVED.

* For each smooth `v`, the defect `μ ↦ weakDefect` is `Π`-integrable (for `β > 0` through the
  pair functional of `integrable_pairInt2`, using `∫ E_u dΠ < ∞`), and `ae_nonneg_of_cylinder`
  localizes the cylinder-averaged inequality to `Π`-a.e. `μ`.
* A countable `C¹`-dense family of smooth fields (`exists_dense_fields`: the `C¹` data
  `(ṽ, Dṽ)` on the unit box lie in the second-countable space `C([0,1]^d, ℝ^d × L(ℝ^d))`) and the
  pair bound (`abs_pairK_le`: `|pairK w| ≤ C_g ‖Dw̃‖_∞ |x - y|^{-s}`, finite `s`-energy) extend
  the inequality from the family to every smooth field on one full-measure set.
-/

open MeasureTheory Filter Topology Set Finset
open scoped ENNReal NNReal BoundedContinuousFunction ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.SmoothCase.MBWeak

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Macro
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.SmoothCase.MacroBnd
open RieszPoincare.Providers.TorusKernel

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-! ### A countable `C¹`-dense family of smooth fields -/

/-- The unit box `[0,1]^d` as a compact space. -/
abbrev Box (d : ℕ) := ↥(unitBox d)

instance : CompactSpace (Box d) := isCompact_iff_compactSpace.1 (unitBox_compact d)

/-- `C¹` data `(ṽ, Dṽ)` of a field. -/
abbrev FieldData (d : ℕ) := (E d) × ((E d) →L[ℝ] (E d))

/-- The `C¹` data of a smooth field on the unit box. -/
noncomputable def c1Data {v : UnitAddTorus (Fin d) → E d} (hv : SmoothField v) :
    C(Box d, FieldData d) :=
  ⟨fun z => (v (torusProj d z), fderiv ℝ (fun z => v (torusProj d z)) z),
    (hv.continuous.prodMk (smoothField_continuous_fderiv hv)).comp continuous_subtype_val⟩

theorem exists_dense_fields :
    ∃ vs : ℕ → UnitAddTorus (Fin d) → E d, (∀ n, SmoothField (vs n)) ∧
      ∀ v : UnitAddTorus (Fin d) → E d, SmoothField v → ∀ ε > 0, ∃ n, ∀ z : E d,
        ‖v (torusProj d z) - vs n (torusProj d z)‖ ≤ ε ∧
        ‖fderiv ℝ (fun z => v (torusProj d z)) z -
          fderiv ℝ (fun z => vs n (torusProj d z)) z‖ ≤ ε := by
  set S : Set C(Box d, FieldData d) :=
    {F | ∃ v : UnitAddTorus (Fin d) → E d, ∃ hv : SmoothField v, c1Data hv = F} with hS
  have h0 : SmoothField (fun _ : UnitAddTorus (Fin d) => (0 : E d)) := contDiff_const
  have hne : Nonempty S := ⟨⟨c1Data h0, _, h0, rfl⟩⟩
  obtain ⟨w, hw⟩ := TopologicalSpace.exists_dense_seq S
  choose vs hvs hJ using fun n => (w n).2
  refine ⟨vs, hvs, fun v hv ε hε => ?_⟩
  have hxS : (⟨c1Data hv, v, hv, rfl⟩ : S) ∈ closure (Set.range w) := by
    rw [hw.closure_range]; exact mem_univ _
  have hx : c1Data hv ∈ closure (Set.range fun n => (w n : C(Box d, FieldData d))) :=
    map_mem_closure continuous_subtype_val hxS (by rintro _ ⟨n, rfl⟩; exact ⟨n, rfl⟩)
  obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.1 hx
  have hU := Metric.tendstoUniformly_iff.1
    (ContinuousMap.tendsto_iff_tendstoUniformly.1 hlim) ε hε
  obtain ⟨k, hk⟩ := hU.exists
  obtain ⟨n, hn'⟩ := hseq k
  have hn : ∀ z' : Box d, dist (c1Data hv z') (c1Data (hvs n) z') < ε := fun z' => by
    rw [hJ n]; simp only at hn'; rw [hn']; exact hk z'
  refine ⟨n, fun z => ?_⟩
  set z' : Box d := ⟨torusRep d (torusProj d z), torusRep_mem_unitBox d _⟩
  have h1 := (hn z').le
  simp only [c1Data, ContinuousMap.coe_mk, Prod.dist_eq, dist_eq_norm, z', torusProj_torusRep,
    fderiv_lift_torusRep'] at h1
  exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1⟩

/-! ### The pair bound for differences of fields -/

theorem integrable_rpow_s_prod {s u : ℝ} (hs0 : 0 < s) (hsu : s < u) {μ : EmpSpace d}
    (hμ : uEnergy u μ ≠ ⊤) :
    Integrable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      torusDist p.1 p.2 ^ (-s)) (μ.toMeasure.prod μ.toMeasure) := by
  refine ((integrable_rpow_prod (by linarith) hμ).add (integrable_const 1)).mono'
    (continuous_torusDist.measurable.pow_const _).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (torusDist_nonneg _ _) _)]
  have := rpow_neg_le_one_add (torusDist_nonneg p.1 p.2) hs0 hsu.le
  simp only [Pi.add_apply]; linarith

theorem pairK_sub (s a : ℝ) (v w : UnitAddTorus (Fin d) → E d) (x y : UnitAddTorus (Fin d)) :
    pairK s a v x y - pairK s a w x y = pairK s a (fun x => v x - w x) x y := by
  unfold pairK
  rw [← inner_sub_left]
  congr 1
  exact sub_sub_sub_comm _ _ _ _

theorem norm_fderiv_field_sub_le {v w : UnitAddTorus (Fin d) → E d} (hv : SmoothField v)
    (hw : SmoothField w) {ε : ℝ} (hε : ∀ z, ‖fderiv ℝ (fun z => v (torusProj d z)) z -
      fderiv ℝ (fun z => w (torusProj d z)) z‖ ≤ ε) (z : E d) :
    ‖fderiv ℝ (fun z => (fun x => v x - w x) (torusProj d z)) z‖ ≤ ε := by
  have h := fderiv_fun_sub (smoothField_differentiable hv z) (smoothField_differentiable hw z)
  have e : (fun z => (fun x => v x - w x) (torusProj d z)) =
      fun z => v (torusProj d z) - w (torusProj d z) := rfl
  rw [e, h]
  exact hε z

theorem abs_pairInt_sub_le (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) {Cg : ℝ} (hCg0 : 0 ≤ Cg)
    (hCg : ∀ x : UnitAddTorus (Fin d), x ≠ 0 →
      ‖gradG d s a x‖ ≤ Cg * torusDist x 0 ^ (-(s + 1)))
    {u : ℝ} (hsu : s < u) {μ : EmpSpace d} (hμ : uEnergy u μ ≠ ⊤)
    {v w : UnitAddTorus (Fin d) → E d} (hv : SmoothField v) (hw : SmoothField w) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ∀ z, ‖fderiv ℝ (fun z => v (torusProj d z)) z -
      fderiv ℝ (fun z => w (torusProj d z)) z‖ ≤ ε) :
    |pairInt s a v μ - pairInt s a w μ| ≤
      Cg * ε * ∫ p, torusDist p.1 p.2 ^ (-s) ∂(μ.toMeasure.prod μ.toMeasure) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  obtain ⟨Cv, hCv⟩ := exists_pairK_bound hd hs hsd ha hv
  obtain ⟨Cw, hCw⟩ := exists_pairK_bound hd hs hsd ha hw
  have hvi : Integrable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      pairK s a v p.1 p.2) (μ.toMeasure.prod μ.toMeasure) :=
    integrable_K2_prod (measurable_pairK s a (smoothField_continuous hv)) hCv hs0 hsu.le hμ
  have hwi : Integrable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      pairK s a w p.1 p.2) (μ.toMeasure.prod μ.toMeasure) :=
    integrable_K2_prod (measurable_pairK s a (smoothField_continuous hw)) hCw hs0 hsu.le hμ
  have hsi := integrable_rpow_s_prod hs0 hsu hμ
  have hdiff : Differentiable ℝ (fun z => (fun x => v x - w x) (torusProj d z)) :=
    (smoothField_differentiable hv).sub (smoothField_differentiable hw)
  unfold pairInt
  rw [← integral_prod (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      pairK s a v p.1 p.2) hvi,
    ← integral_prod (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      pairK s a w p.1 p.2) hwi, ← integral_sub hvi hwi, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (ae_of_all _ fun p => abs_nonneg _) (hsi.const_mul _) (ae_of_all _ fun p => ?_))
  have h := abs_pairK_le (w := fun x => v x - w x) hCg0 hCg hdiff hε0
    (norm_fderiv_field_sub_le hv hw hε) p.1 p.2
  rw [← pairK_sub] at h
  exact h

/-! ### Localization for a single field -/

theorem ae_weak_of_cylinder (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s)
    (hsd : s < (d : ℝ)) (ha : 0 < a) {Q : ProbabilityMeasure (EmpSpace d)} {βlim Lb : ℝ}
    (hβ0 : 0 ≤ βlim)
    (hU : 0 < βlim →
      ∫⁻ μ, uEnergy (((d : ℝ) + s) / 2) μ ∂(Q : Measure (EmpSpace d)) < ⊤)
    {v : UnitAddTorus (Fin d) → E d} (hv : SmoothField v)
    (hcyl : ∀ Φ : EmpSpace d → ℝ, IsCylinder Φ → (∀ μ, 0 ≤ Φ μ) →
      |∫ μ, Φ μ * weakDefect s a βlim v μ ∂(Q : Measure (EmpSpace d))| ≤
        Lb * ∫ μ, Φ μ * ∫ x, ‖v x‖ ∂μ.toMeasure ∂(Q : Measure (EmpSpace d))) :
    ∀ᵐ μ ∂(Q : Measure (EmpSpace d)),
      |weakDefect s a βlim v μ| ≤ Lb * ∫ x, ‖v x‖ ∂μ.toMeasure := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hsu : s < ((d : ℝ) + s) / 2 := by linarith
  have hvc := smoothField_continuous hv
  set DB : EmpSpace d →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun μ => ∫ x, torusDiv v x ∂μ.toMeasure,
      continuous_integral_emp (smoothField_continuous_torusDiv hv)⟩ with hDB
  set MB : EmpSpace d →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun μ => ∫ x, ‖v x‖ ∂μ.toMeasure, continuous_integral_emp hvc.norm⟩ with hMB
  have hMint : Integrable (fun μ : EmpSpace d => ∫ x, ‖v x‖ ∂μ.toMeasure)
      (Q : Measure (EmpSpace d)) := MB.integrable _
  have hDint : Integrable (fun μ => weakDefect s a βlim v μ) (Q : Measure (EmpSpace d)) := by
    rcases hβ0.eq_or_lt with h0 | hpos
    · subst h0
      refine (DB.integrable _).congr (ae_of_all _ fun μ => ?_)
      simp [hDB, weakDefect]
    · obtain ⟨Cv, hCv⟩ := exists_pairK_bound hd hs hsd ha hv
      have hP := integrable_pairInt2 (measurable_pairK s a hvc) (continuousOn_pairK hsd hvc) hCv
        hs0 hsu (Q : Measure (EmpSpace d)) (hU hpos).ne
      exact (DB.integrable _).sub (hP.const_mul (βlim / 2))
  have hside : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ᵐ μ ∂(Q : Measure (EmpSpace d)),
      0 ≤ Lb * ∫ x, ‖v x‖ ∂μ.toMeasure - σ * weakDefect s a βlim v μ := by
    intro σ hσ
    refine ae_nonneg_of_cylinder ((hMint.const_mul Lb).sub (hDint.const_mul σ))
      fun Φ hΦ hΦ0 => ?_
    have hΦc := isCylinder_continuous hΦ
    set ΦB : EmpSpace d →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨Φ, hΦc⟩
    have hΦb : ∀ᵐ μ ∂(Q : Measure (EmpSpace d)), ‖Φ μ‖ ≤ ‖ΦB‖ :=
      ae_of_all _ fun μ => ΦB.norm_coe_le_norm μ
    have i1 : Integrable (fun μ => Φ μ * ∫ x, ‖v x‖ ∂μ.toMeasure) (Q : Measure (EmpSpace d)) :=
      hMint.bdd_mul hΦc.aestronglyMeasurable hΦb
    have i2 : Integrable (fun μ => Φ μ * weakDefect s a βlim v μ) (Q : Measure (EmpSpace d)) :=
      hDint.bdd_mul hΦc.aestronglyMeasurable hΦb
    have e : ∫ μ, Φ μ * (Lb * ∫ x, ‖v x‖ ∂μ.toMeasure - σ * weakDefect s a βlim v μ)
        ∂(Q : Measure (EmpSpace d)) =
        Lb * ∫ μ, Φ μ * ∫ x, ‖v x‖ ∂μ.toMeasure ∂(Q : Measure (EmpSpace d)) -
          σ * ∫ μ, Φ μ * weakDefect s a βlim v μ ∂(Q : Measure (EmpSpace d)) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (i1.const_mul _)
        (i2.const_mul _)]
      refine integral_congr_ae (ae_of_all _ fun μ => ?_)
      ring
    have hc := hcyl Φ hΦ hΦ0
    show 0 ≤ ∫ μ, Φ μ * (Lb * ∫ x, ‖v x‖ ∂μ.toMeasure - σ * weakDefect s a βlim v μ)
      ∂(Q : Measure (EmpSpace d))
    rw [e]
    rcases hσ with rfl | rfl
    · have := le_abs_self (∫ μ, Φ μ * weakDefect s a βlim v μ ∂(Q : Measure (EmpSpace d)))
      linarith
    · have := neg_abs_le (∫ μ, Φ μ * weakDefect s a βlim v μ ∂(Q : Measure (EmpSpace d)))
      linarith
  filter_upwards [hside 1 (Or.inl rfl), hside (-1) (Or.inr rfl)] with μ h1 h2
  rw [abs_le]
  constructor <;> linarith

/-! ### The node -/

/-- **`eq:weak#localization`** (L774–L779). -/
theorem localization : LocalizationStmt := by
  intro d hd s a hs hsd ha Q βlim Lb hβ0 hLb hU hcyl
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  set u : ℝ := ((d : ℝ) + s) / 2 with hu_def
  have hsu : s < u := by rw [hu_def]; linarith
  have hu : 0 < u := by linarith
  obtain ⟨vs, hvs, hdense⟩ := exists_dense_fields (d := d)
  obtain ⟨Cg, hCg0, hCg⟩ := exists_gradG_bound hd hs0 hsd ha
  have hall : ∀ᵐ μ ∂(Q : Measure (EmpSpace d)), ∀ n,
      |weakDefect s a βlim (vs n) μ| ≤ Lb * ∫ x, ‖vs n x‖ ∂μ.toMeasure :=
    ae_all_iff.2 fun n => ae_weak_of_cylinder hd hs hsd ha hβ0 hU (hvs n) (hcyl _ (hvs n))
  have hfin : ∀ᵐ μ ∂(Q : Measure (EmpSpace d)), 0 < βlim → uEnergy u μ ≠ ⊤ := by
    by_cases hpos : 0 < βlim
    · filter_upwards [ae_lt_top (measurable_uEnergy hu) (hU hpos).ne] with μ hμ _
      exact hμ.ne
    · exact ae_of_all _ fun μ h => absurd h hpos
  filter_upwards [hall, hfin] with μ hμ hμE
  intro v hv
  -- the constant in front of `ε`
  set Is : ℝ := ∫ p, torusDist p.1 p.2 ^ (-s) ∂(μ.toMeasure.prod μ.toMeasure) with hIs
  have hIs0 : 0 ≤ Is := integral_nonneg fun p => Real.rpow_nonneg (torusDist_nonneg _ _) _
  set K : ℝ := Lb + d + βlim / 2 * Cg * Is with hK
  have hK0 : 0 ≤ K := by positivity
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε : ℝ := δ / (K + 1) with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨n, hn⟩ := hdense v hv ε hε
  have hvc := smoothField_continuous hv
  have hwc := smoothField_continuous (hvs n)
  -- the mass term
  have hM : |∫ x, ‖v x‖ ∂μ.toMeasure - ∫ x, ‖vs n x‖ ∂μ.toMeasure| ≤ ε := by
    have i1 : Integrable (fun x => ‖v x‖) μ.toMeasure :=
      (BoundedContinuousFunction.mkOfCompact ⟨_, hvc.norm⟩).integrable _
    have i2 : Integrable (fun x => ‖vs n x‖) μ.toMeasure :=
      (BoundedContinuousFunction.mkOfCompact ⟨_, hwc.norm⟩).integrable _
    rw [← integral_sub i1 i2, ← Real.norm_eq_abs]
    have := norm_integral_le_of_norm_le_const (μ := μ.toMeasure)
      (f := fun x => ‖v x‖ - ‖vs n x‖) (C := ε) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        refine (abs_norm_sub_norm_le _ _).trans ?_
        have := (hn (torusRep d x)).1
        rwa [torusProj_torusRep] at this)
    simpa using this
  -- the divergence term
  have hdiv : |∫ x, torusDiv v x ∂μ.toMeasure - ∫ x, torusDiv (vs n) x ∂μ.toMeasure| ≤ d * ε := by
    have i1 : Integrable (torusDiv v) μ.toMeasure :=
      (BoundedContinuousFunction.mkOfCompact ⟨_, smoothField_continuous_torusDiv hv⟩).integrable _
    have i2 : Integrable (torusDiv (vs n)) μ.toMeasure :=
      (BoundedContinuousFunction.mkOfCompact
        ⟨_, smoothField_continuous_torusDiv (hvs n)⟩).integrable _
    rw [← integral_sub i1 i2, ← Real.norm_eq_abs]
    have := norm_integral_le_of_norm_le_const (μ := μ.toMeasure)
      (f := fun x => torusDiv v x - torusDiv (vs n) x) (C := d * ε) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        exact abs_torusDiv_sub_le hv (hvs n) (fun z => (hn z).2) x)
    simpa using this
  -- the pair term
  have hpair : |βlim / 2 * pairInt s a v μ - βlim / 2 * pairInt s a (vs n) μ| ≤
      βlim / 2 * Cg * Is * ε := by
    rcases hβ0.eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      have := abs_pairInt_sub_le hd hs hsd ha hCg0 hCg hsu (hμE hpos) hv (hvs n) hε.le
        (fun z => (hn z).2)
      calc βlim / 2 * |pairInt s a v μ - pairInt s a (vs n) μ|
          ≤ βlim / 2 * (Cg * ε * Is) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
  have hD : |weakDefect s a βlim v μ - weakDefect s a βlim (vs n) μ| ≤
      d * ε + βlim / 2 * Cg * Is * ε := by
    unfold weakDefect
    have e : ∫ x, torusDiv v x ∂μ.toMeasure - βlim / 2 * pairInt s a v μ -
        (∫ x, torusDiv (vs n) x ∂μ.toMeasure - βlim / 2 * pairInt s a (vs n) μ) =
        (∫ x, torusDiv v x ∂μ.toMeasure - ∫ x, torusDiv (vs n) x ∂μ.toMeasure) -
          (βlim / 2 * pairInt s a v μ - βlim / 2 * pairInt s a (vs n) μ) := by ring
    rw [e]
    exact (abs_sub _ _).trans (add_le_add hdiv hpair)
  have hμn := hμ n
  have h1 : |weakDefect s a βlim v μ| ≤ |weakDefect s a βlim (vs n) μ| +
      |weakDefect s a βlim v μ - weakDefect s a βlim (vs n) μ| := by
    have := abs_add_le (weakDefect s a βlim (vs n) μ)
      (weakDefect s a βlim v μ - weakDefect s a βlim (vs n) μ)
    rwa [add_sub_cancel] at this
  have h2 : Lb * ∫ x, ‖vs n x‖ ∂μ.toMeasure ≤ Lb * ∫ x, ‖v x‖ ∂μ.toMeasure + Lb * ε := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (∫ x, ‖v x‖ ∂μ.toMeasure -
      ∫ x, ‖vs n x‖ ∂μ.toMeasure)]) hLb
  have hKε : K * ε ≤ δ := by
    rw [hε_def, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have : |weakDefect s a βlim v μ| ≤ Lb * ∫ x, ‖v x‖ ∂μ.toMeasure + K * ε := by
    rw [hK]; nlinarith
  linarith

end RieszPoincare.Providers.SmoothCase.MBWeak
