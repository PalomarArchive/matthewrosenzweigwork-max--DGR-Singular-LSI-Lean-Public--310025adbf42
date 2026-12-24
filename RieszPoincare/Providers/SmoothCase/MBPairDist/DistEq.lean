module

public import RieszPoincare.Providers.SmoothCase.MBPairDist.Basic

@[expose] public section

set_option autoImplicit false

/-!
# `eq:macrobnd#distributional-equation` (source L799–L806)

The dual form of `eq:weak`: the functional `Λ(v) = β ∫ v·G ρ dm - ∫ div v dμ` on smooth fields is
bounded by `L_b ∫ |v| dμ`.  Route (the source's "dual form of eq:weak"; `L¹`–`L^∞` duality is
replaced by Hilbert-space duality, a proof-route detail):
* Hahn–Banach with the sublinear functional `w ↦ L_b ∫ |w| dμ` extends `Λ` (factored through the
  classes of smooth fields) to all of `L²(μ; ℝ^d)`;
* the extension is continuous (`∫|w| dμ ≤ ‖w‖_{L²(μ)}`), so the Riesz representation gives
  `F₀ ∈ L²(μ; ℝ^d)` with `Λ(w) = ∫ F₀·w dμ`;
* testing with `w = 1_{|F₀| > L_b} F₀/|F₀|` gives `|F₀| ≤ L_b` `μ`-a.e.; truncation gives `F`.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff RealInnerProductSpace ENNReal

namespace RieszPoincare.Providers.SmoothCase.MBPairDist

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.MacroBnd
open RieszPoincare.Providers.SmoothCase.Macro
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusKernel

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

section Duality

variable (m : Measure (UnitAddTorus (Fin d))) [IsProbabilityMeasure m]

/-- `∫ |w| dm ≤ ‖w‖_{L²(m)}` for a probability measure. -/
theorem integral_norm_le_L2 (w : Lp (E d) 2 m) : ∫ x, ‖w x‖ ∂m ≤ ‖w‖ := by
  have h1 : eLpNorm w 1 m ≤ eLpNorm w 2 m := by
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := m) (f := w) (p := 1) (q := 2)
      (by norm_num) (Lp.aestronglyMeasurable w)
    simpa using this
  have hne : eLpNorm w 2 m ≠ (⊤ : ℝ≥0∞) := Lp.eLpNorm_ne_top w
  rw [Lp.norm_def, integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable w),
    ← eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable w)]
  exact ENNReal.toReal_mono hne h1

theorem integrable_norm_L2 (w : Lp (E d) 2 m) : Integrable (fun x => ‖w x‖) m :=
  ((Lp.memLp w).integrable (by norm_num)).norm

/-- The sublinear functional `w ↦ L ∫ |w| dm` on `L²(m)`. -/
noncomputable def l1Gauge (L : ℝ) (w : Lp (E d) 2 m) : ℝ := L * ∫ x, ‖w x‖ ∂m

theorem l1Gauge_smul (L c : ℝ) (hc : 0 < c) (w : Lp (E d) 2 m) :
    l1Gauge m L (c • w) = c * l1Gauge m L w := by
  unfold l1Gauge
  have h : ∫ x, ‖(c • w) x‖ ∂m = c * ∫ x, ‖w x‖ ∂m := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c w] with x hx
    rw [hx, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc.le]
  rw [h]; ring

theorem l1Gauge_add (L : ℝ) (hL : 0 ≤ L) (w w' : Lp (E d) 2 m) :
    l1Gauge m L (w + w') ≤ l1Gauge m L w + l1Gauge m L w' := by
  unfold l1Gauge
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hL
  rw [← integral_add (integrable_norm_L2 m w) (integrable_norm_L2 m w')]
  refine integral_mono_ae (integrable_norm_L2 m _)
    ((integrable_norm_L2 m w).add (integrable_norm_L2 m w')) ?_
  filter_upwards [Lp.coeFn_add w w'] with x hx
  rw [hx, Pi.add_apply]
  exact norm_add_le _ _

theorem l1Gauge_neg (L : ℝ) (w : Lp (E d) 2 m) : l1Gauge m L (-w) = l1Gauge m L w := by
  unfold l1Gauge
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg w] with x hx
  rw [hx, Pi.neg_apply, norm_neg]

/-- **Abstract duality step.** A linear functional `Λ` on smooth fields with
`|Λ v| ≤ L ∫ |v| dm` is represented by a measurable `F` with `|F| ≤ L` everywhere:
`Λ v = ∫ F·v dm`. -/
theorem exists_bounded_representative (L : ℝ) (hL : 0 ≤ L)
    (Λ : smoothFields d →ₗ[ℝ] ℝ) (hΛ : ∀ v : smoothFields d, |Λ v| ≤ L * ∫ x, ‖(v : _ → E d) x‖ ∂m) :
    ∃ F : UnitAddTorus (Fin d) → E d, Measurable F ∧ (∀ x, ‖F x‖ ≤ L) ∧
      ∀ v : smoothFields d, Λ v = ∫ x, ⟪F x, (v : _ → E d) x⟫ ∂m := by
  -- the class map `T : smoothFields → L²(m)`
  let T : smoothFields d →ₗ[ℝ] Lp (E d) 2 m :=
    { toFun := fun v => (sf_memLp v.2 m 2).toLp v
      map_add' := fun v w => by
        simp only [Submodule.coe_add]
        exact MemLp.toLp_add _ _
      map_smul' := fun c v => by
        simp only [Submodule.coe_smul, RingHom.id_apply]
        exact MemLp.toLp_const_smul _ _ }
  have hT : ∀ v : smoothFields d, (T v : _ → E d) =ᵐ[m] v := fun v => MemLp.coeFn_toLp (sf_memLp v.2 m 2)
  have hnormT : ∀ v : smoothFields d, ∫ x, ‖(v : _ → E d) x‖ ∂m = ∫ x, ‖T v x‖ ∂m := fun v =>
    integral_congr_ae (by filter_upwards [hT v] with x hx; rw [hx])
  have hker : LinearMap.ker T ≤ LinearMap.ker Λ := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have h0 : ∫ x, ‖(v : _ → E d) x‖ ∂m = 0 := by
      rw [hnormT v, hv]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero (E d) 2 m] with x hx
      rw [hx]; simp
    have := hΛ v
    rw [h0, mul_zero] at this
    exact abs_nonpos_iff.mp this
  let f0 : LinearMap.range T →ₗ[ℝ] ℝ :=
    ((LinearMap.ker T).liftQ Λ hker).comp T.quotKerEquivRange.symm.toLinearMap
  have hf0 : ∀ v : smoothFields d, f0 ⟨T v, LinearMap.mem_range_self T v⟩ = Λ v := by
    intro v
    simp only [f0, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  let fp : Lp (E d) 2 m →ₗ.[ℝ] ℝ := ⟨LinearMap.range T, f0⟩
  obtain ⟨g, hg, hgN⟩ := exists_extension_of_le_sublinear fp (l1Gauge m L)
    (fun c hc w => l1Gauge_smul m L c hc w) (fun w w' => l1Gauge_add m L hL w w') (by
      rintro ⟨w, v, rfl⟩
      change f0 ⟨T v, _⟩ ≤ l1Gauge m L (T v)
      rw [hf0 v, l1Gauge, ← hnormT v]
      exact (le_abs_self _).trans (hΛ v))
  have hgabs : ∀ w, |g w| ≤ l1Gauge m L w := fun w => by
    refine abs_le.2 ⟨?_, hgN w⟩
    have := hgN (-w)
    rw [map_neg, l1Gauge_neg] at this
    linarith
  have hgT : ∀ v : smoothFields d, g (T v) = Λ v := fun v => by
    have := hg ⟨T v, LinearMap.mem_range_self T v⟩
    rw [← hf0 v]; exact this
  -- continuity and Riesz representation
  let gc : StrongDual ℝ (Lp (E d) 2 m) := g.mkContinuous L fun w => by
    rw [Real.norm_eq_abs]
    exact (hgabs w).trans (mul_le_mul_of_nonneg_left (integral_norm_le_L2 m w) hL)
  set F₀ : Lp (E d) 2 m := (InnerProductSpace.toDual ℝ (Lp (E d) 2 m)).symm gc
  have hF₀ : ∀ w : Lp (E d) 2 m, g w = ∫ x, ⟪F₀ x, w x⟫ ∂m := fun w => by
    rw [← L2.inner_def, InnerProductSpace.toDual_symm_apply]
    rfl
  -- a measurable representative
  have hF₀m := Lp.aestronglyMeasurable F₀
  set F₁ := hF₀m.mk F₀
  have hF₁m : Measurable F₁ := hF₀m.stronglyMeasurable_mk.measurable
  have hF₁e : (F₀ : _ → E d) =ᵐ[m] F₁ := hF₀m.ae_eq_mk
  have hF₁int : Integrable (fun x => ‖F₁ x‖) m :=
    (integrable_norm_L2 m F₀).congr (by filter_upwards [hF₁e] with x hx; rw [hx])
  -- the pointwise bound
  set A := {x | L < ‖F₁ x‖}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hF₁m.norm
  set w₀ : UnitAddTorus (Fin d) → E d := A.indicator fun x => ‖F₁ x‖⁻¹ • F₁ x
  have hw₀m : Measurable w₀ :=
    (((hF₁m.norm).inv).smul hF₁m).indicator hA
  have hw₀b : ∀ x, ‖w₀ x‖ ≤ 1 := fun x => by
    simp only [w₀, Set.indicator]
    split_ifs
    · rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one
    · simp
  have hw₀L : MemLp w₀ 2 m := MemLp.of_bound hw₀m.aestronglyMeasurable 1
    (Eventually.of_forall hw₀b)
  set W := hw₀L.toLp w₀
  have hWe : (W : _ → E d) =ᵐ[m] w₀ := MemLp.coeFn_toLp _
  have hpair : ∀ x, ⟪F₁ x, w₀ x⟫ = A.indicator (fun x => ‖F₁ x‖) x := fun x => by
    simp only [w₀, Set.indicator]
    split_ifs with hx
    · have hpos : 0 < ‖F₁ x‖ := lt_of_le_of_lt hL hx
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    · simp
  have hnw : ∀ x, ‖w₀ x‖ = A.indicator (fun _ => (1 : ℝ)) x := fun x => by
    simp only [w₀, Set.indicator]
    split_ifs with hx
    · have hpos : 0 < ‖F₁ x‖ := lt_of_le_of_lt hL hx
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    · simp
  have hgW : g W = ∫ x, A.indicator (fun x => ‖F₁ x‖) x ∂m := by
    rw [hF₀ W]
    refine integral_congr_ae ?_
    filter_upwards [hWe, hF₁e] with x hx hx'
    rw [hx, hx', hpair]
  have hNW : l1Gauge m L W = ∫ x, A.indicator (fun _ => L) x ∂m := by
    rw [l1Gauge, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hWe] with x hx
    rw [hx, hnw]
    simp only [Set.indicator]
    split_ifs <;> simp
  have hle : ∫ x, A.indicator (fun x => ‖F₁ x‖ - L) x ∂m ≤ 0 := by
    have h1 := (le_abs_self _).trans (hgabs W)
    rw [hgW, hNW] at h1
    have hi1 : Integrable (A.indicator fun x => ‖F₁ x‖) m := hF₁int.indicator hA
    have hi2 : Integrable (A.indicator fun _ => L) m := (integrable_const L).indicator hA
    have : A.indicator (fun x => ‖F₁ x‖ - L) =
        A.indicator (fun x => ‖F₁ x‖) - A.indicator (fun _ => L) := by
      funext x; simp only [Set.indicator, Pi.sub_apply]; split_ifs <;> simp
    rw [this, integral_sub' hi1 hi2]
    linarith
  have hnn : 0 ≤ᵐ[m] A.indicator (fun x => ‖F₁ x‖ - L) :=
    Eventually.of_forall fun x => by
      simp only [Set.indicator, Pi.zero_apply]
      split_ifs with hx
      · exact sub_nonneg.2 (le_of_lt hx)
      · exact le_rfl
  have hint : Integrable (A.indicator fun x => ‖F₁ x‖ - L) m :=
    (hF₁int.sub (integrable_const L)).indicator hA
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1
    (le_antisymm hle (integral_nonneg_of_ae hnn))
  have hbd : ∀ᵐ x ∂m, ‖F₁ x‖ ≤ L := by
    filter_upwards [hz] with x hx
    by_contra hcon
    push Not at hcon
    have hxA : x ∈ A := hcon
    simp only [Set.indicator_of_mem hxA, Pi.zero_apply] at hx
    linarith
  -- truncation
  refine ⟨fun x => if ‖F₁ x‖ ≤ L then F₁ x else 0, ?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_le hF₁m.norm measurable_const) hF₁m measurable_const
  · intro x
    dsimp only
    split_ifs with h
    · exact h
    · simpa using hL
  · intro v
    rw [← hgT v, hF₀ (T v)]
    refine integral_congr_ae ?_
    filter_upwards [hT v, hF₁e, hbd] with x hx hx' hx''
    rw [hx, hx', if_pos hx'']

end Duality


/-! ### The node -/

theorem integral_density {μ : EmpSpace d} {ρ : UnitAddTorus (Fin d) → ℝ} (hρ : IsDensity μ ρ)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (h : UnitAddTorus (Fin d) → Y) :
    ∫ x, h x ∂μ.toMeasure = ∫ x, ρ x • h x := by
  rw [hρ.2.2, integral_withDensity_eq_integral_toReal_smul hρ.1.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (hρ.2.1 x)]

theorem integrable_pairing_density {ρ : UnitAddTorus (Fin d) → ℝ} (hρm : Measurable ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x)
    {G : UnitAddTorus (Fin d) → E d} (hGm : AEStronglyMeasurable G volume)
    (hρG : Integrable (fun x => ρ x * ‖G x‖)) {v : UnitAddTorus (Fin d) → E d}
    (hv : SmoothField v) : Integrable (fun x => ⟪v x, G x⟫ * ρ x) := by
  obtain ⟨M, -, hM⟩ := sf_exists_bound hv
  refine Integrable.mono' (hρG.const_mul M)
    (((sf_measurable hv).aestronglyMeasurable.inner hGm).mul hρm.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (hρ0 x)]
  calc ‖⟪v x, G x⟫‖ * ρ x ≤ (M * ‖G x‖) * ρ x := by
        refine mul_le_mul_of_nonneg_right ?_ (hρ0 x)
        exact (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
    _ = M * (ρ x * ‖G x‖) := by ring

/-- **`eq:macrobnd#distributional-equation`** (L799–L806). -/
theorem distributionalEq : DistributionalEqStmt := by
  intro d _hd μ ρ G β Lb _hβ hLb hρ hρ2 hG2 hρG hweak
  haveI := torus_volume_isProbability d
  obtain ⟨hρm, hρ0, hρe⟩ := id hρ
  have hρint : Integrable ρ := hρ2.integrable one_le_two
  have hP := fun (v : UnitAddTorus (Fin d) → E d) (hv : SmoothField v) =>
    integrable_pairing_density hρm hρ0 hG2.aestronglyMeasurable hρG hv
  let Λ : smoothFields d →ₗ[ℝ] ℝ :=
    { toFun := fun v => β * (∫ x, ⟪(v : _ → E d) x, G x⟫ * ρ x) -
        ∫ x, torusDiv (v : _ → E d) x ∂μ.toMeasure
      map_add' := fun v w => by
        simp only [Submodule.coe_add, Pi.add_apply, inner_add_left, add_mul]
        have e1 : ∫ x, (⟪(v : _ → E d) x, G x⟫ * ρ x + ⟪(w : _ → E d) x, G x⟫ * ρ x) =
            (∫ x, ⟪(v : _ → E d) x, G x⟫ * ρ x) + ∫ x, ⟪(w : _ → E d) x, G x⟫ * ρ x :=
          integral_add (hP _ v.2) (hP _ w.2)
        rw [e1]
        have : (fun x => torusDiv ((v : _ → E d) + (w : _ → E d)) x) =
            fun x => torusDiv (v : _ → E d) x + torusDiv (w : _ → E d) x :=
          funext (torusDiv_add v.2 w.2)
        rw [this, integral_add (sf_integrable_div v.2 _) (sf_integrable_div w.2 _)]
        ring
      map_smul' := fun c v => by
        simp only [Submodule.coe_smul, Pi.smul_apply, inner_smul_left, RingHom.id_apply,
          smul_eq_mul]
        have : (fun x => torusDiv (c • (v : _ → E d)) x) =
            fun x => c * torusDiv (v : _ → E d) x := funext (torusDiv_smul c v.2)
        rw [this, integral_const_mul]
        simp only [conj_trivial, mul_assoc]
        rw [integral_const_mul]
        ring }
  have hΛ : ∀ v : smoothFields d, |Λ v| ≤ Lb * ∫ x, ‖(v : _ → E d) x‖ ∂μ.toMeasure := by
    intro v
    have h := hweak v v.2
    rw [← abs_neg]
    convert h using 2
    simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  obtain ⟨F, hFm, hFb, hFΛ⟩ := exists_bounded_representative μ.toMeasure Lb hLb Λ hΛ
  refine ⟨F, hFm, hFb, hρint, ?_, ?_⟩
  · have h1 : Integrable (fun x => ρ x • F x) :=
      Integrable.mono' (hρint.const_mul Lb) (hρm.aestronglyMeasurable.smul hFm.aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [norm_smul, Real.norm_of_nonneg (hρ0 x), mul_comm]
          exact mul_le_mul_of_nonneg_right (hFb x) (hρ0 x))
    have h2 : Integrable (fun x => ρ x • (β • G x)) :=
      Integrable.mono' (hρG.const_mul |β|) (hρm.aestronglyMeasurable.smul
        (hG2.aestronglyMeasurable.const_smul β)) (Eventually.of_forall fun x => by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (hρ0 x), Real.norm_eq_abs]
          exact le_of_eq (by ring))
    refine (h1.sub h2).congr (Eventually.of_forall fun x => ?_)
    simp [smul_sub]
  · intro v hv
    have hΛv := hFΛ ⟨v, hv⟩
    simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk] at hΛv
    rw [integral_density hρ, integral_density hρ] at hΛv
    simp only [smul_eq_mul] at hΛv
    obtain ⟨M, -, hM⟩ := sf_exists_bound hv
    have hFv : Integrable (fun x => ρ x * ⟪F x, v x⟫) :=
      Integrable.mono' (hρint.const_mul (Lb * M))
        (hρm.aestronglyMeasurable.mul
          (hFm.aestronglyMeasurable.inner (sf_measurable hv).aestronglyMeasurable))
        (Eventually.of_forall fun x => by
          rw [norm_mul, Real.norm_of_nonneg (hρ0 x)]
          have : ‖⟪F x, v x⟫‖ ≤ Lb * M := (norm_inner_le_norm _ _).trans
            (mul_le_mul (hFb x) (hM x) (norm_nonneg _) hLb)
          nlinarith [hρ0 x])
    have hexp : (fun x => ⟪ρ x • (F x - β • G x), v x⟫) =
        fun x => ρ x * ⟪F x, v x⟫ - β * (⟪v x, G x⟫ * ρ x) := by
      funext x
      rw [inner_smul_left, inner_sub_left, inner_smul_left, real_inner_comm (G x) (v x)]
      simp only [conj_trivial]
      ring
    rw [hexp, integral_sub hFv ((hP v hv).const_mul β), integral_const_mul]
    linarith

end RieszPoincare.Providers.SmoothCase.MBPairDist
