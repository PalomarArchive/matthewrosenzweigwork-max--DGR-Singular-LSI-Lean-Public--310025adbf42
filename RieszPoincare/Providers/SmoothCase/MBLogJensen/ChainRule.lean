module

public import RieszPoincare.Providers.SmoothCase.MBLogJensen.MollTorus

@[expose] public section

set_option autoImplicit false

/-!
# Chain rule `∇ log(ρ + δ) = ∇ρ / (ρ + δ)` on `𝕋^d`

Part of `eq:macrobnd#log-density-H1` (L807–L837).  For `ρ ≥ 0` with `∇ρ = V ∈ L¹` weakly and
`δ > 0`: `HasWeakGrad (log(ρ + δ)) ((ρ + δ)⁻¹ V)`.  Route: torus mollification `ρ_n = K_n ⋆ ρ`
(smooth lift, `∇ρ_n = K_n ⋆ V`), smooth torus integration by parts for `log(ρ_n + δ)`, and the
limit `n → ∞` (`L¹` convergence of `K_n ⋆ ρ`, `K_n ⋆ V`; a.e. convergence along a subsequence
and dominated convergence).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff RealInnerProductSpace Convolution

namespace RieszPoincare.Providers.SmoothCase.MBLogJensen

open RieszPoincareDraft RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusKernel
open RieszPoincare.Providers.SmoothCase.MacroBnd (HasWeakGrad SmoothField)

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

lemma abs_log_add_le {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) :
    |Real.log (r + δ)| ≤ |Real.log δ| + r + δ := by
  have h1 : Real.log δ ≤ Real.log (r + δ) := Real.log_le_log hδ (by linarith)
  have h2 : Real.log (r + δ) ≤ r + δ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  rw [abs_le]
  constructor
  · have := neg_abs_le (Real.log δ); linarith
  · linarith [abs_nonneg (Real.log δ)]

lemma abs_log_add_sub_le {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ) :
    |Real.log (a + δ) - Real.log (b + δ)| ≤ |a - b| / δ := by
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      Real.log (a + δ) - Real.log (b + δ) ≤ |a - b| / δ := fun a b ha hb => by
    rw [← Real.log_div (by linarith) (by linarith)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) hδ]
    have := le_abs_self (a - b)
    have h3 : a + δ - (b + δ) = a - b := by ring
    rw [h3]
    nlinarith [abs_nonneg (a - b)]
  rw [abs_le]
  constructor
  · have := key b a hb ha; rw [abs_sub_comm] at this; linarith
  · exact key a b ha hb

lemma abs_inv_add_sub_le {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ) :
    |(a + δ)⁻¹ - (b + δ)⁻¹| ≤ 2 / δ := by
  have h1 : 0 < (a + δ)⁻¹ := inv_pos.mpr (by linarith)
  have h2 : 0 < (b + δ)⁻¹ := inv_pos.mpr (by linarith)
  have h3 : (a + δ)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (by linarith)
  have h4 : (b + δ)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (by linarith)
  rw [abs_le, div_eq_mul_inv]
  constructor <;> linarith

/-- `L¹` convergence gives an a.e. convergent subsequence. -/
lemma exists_subseq_ae {X : Type*} [NormedAddCommGroup X] {f : ℕ → UnitAddTorus (Fin d) → X}
    {g : UnitAddTorus (Fin d) → X} (hf : ∀ n, Integrable (f n)) (hg : Integrable g)
    (h : Tendsto (fun n => ∫ t, ‖f n t - g t‖) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ t, Tendsto (fun i => f (ns i) t) atTop (𝓝 (g t)) := by
  refine TendstoInMeasure.exists_seq_tendsto_ae ?_
  refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (fun n => (hf n).aestronglyMeasurable)
    hg.aestronglyMeasurable ?_
  have e : ∀ n, eLpNorm (f n - g) 1 volume = ENNReal.ofReal (∫ t, ‖f n t - g t‖) := fun n => by
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm
      ((hf n).sub hg)]
    rfl
  simp_rw [e]
  rw [← ENNReal.ofReal_zero]
  exact ENNReal.tendsto_ofReal h

lemma moll_nonneg {ρ : UnitAddTorus (Fin d) → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x) (n : ℕ)
    (p : UnitAddTorus (Fin d)) : 0 ≤ moll n ρ p := by
  rw [moll_apply]
  exact integral_nonneg fun t => smul_nonneg (Kn_nonneg _ _) (hρ0 t)

/-- **Chain rule for `log(ρ + δ)`.** -/
theorem hasWeakGrad_log_add {ρ : UnitAddTorus (Fin d) → ℝ} {V : UnitAddTorus (Fin d) → E d}
    (hρm : Measurable ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (hW : HasWeakGrad ρ V) {δ : ℝ} (hδ : 0 < δ) :
    HasWeakGrad (fun x => Real.log (ρ x + δ)) (fun x => (ρ x + δ)⁻¹ • V x) := by
  haveI := torus_volume_isProbability d
  have hρi : Integrable ρ := hW.1
  have hVi : Integrable V := hW.2.1
  have hlogi : ∀ {r : UnitAddTorus (Fin d) → ℝ}, Measurable r → Integrable r → (∀ x, 0 ≤ r x) →
      Integrable fun x => Real.log (r x + δ) := fun {r} hrm hri hr0 =>
    Integrable.mono' ((hri.add (integrable_const δ)).add (integrable_const |Real.log δ|))
      ((hrm.add_const δ).log).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        have := abs_log_add_le (hr0 x) hδ
        simp only [Pi.add_apply]
        linarith)
  have hinvm : Measurable fun x => (ρ x + δ)⁻¹ := (hρm.add_const δ).inv
  have hinvb : ∀ x, ‖(ρ x + δ)⁻¹‖ ≤ δ⁻¹ := fun x => by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hρ0 x]))]
    exact inv_anti₀ hδ (by linarith [hρ0 x])
  have hGi : Integrable fun x => (ρ x + δ)⁻¹ • V x :=
    hVi.bdd_smul δ⁻¹ hinvm.aestronglyMeasurable (ae_of_all _ hinvb)
  refine ⟨hlogi hρm hρi hρ0, hGi, fun v hv => ?_⟩
  obtain ⟨hvm, hdm, ⟨Cv, hCv⟩, ⟨Cd, hCd⟩⟩ := smoothField_bounds hv
  -- mollified objects
  set ρn : ℕ → UnitAddTorus (Fin d) → ℝ := fun n => moll n ρ with hρn
  set Vn : ℕ → UnitAddTorus (Fin d) → E d := fun n => moll n V with hVn
  have hρn0 : ∀ n t, 0 ≤ ρn n t := fun n t => moll_nonneg hρ0 n t
  have hρni : ∀ n, Integrable (ρn n) := fun n => moll_integrable n hρi
  have hVni : ∀ n, Integrable (Vn n) := fun n => moll_integrable n hVi
  have hρnm : ∀ n, Measurable (ρn n) := fun n => by
    set R := psi d n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y => ρ (torusProj d y)
    have hR : ContDiff ℝ 1 R := (moll_fderiv hW hρm n).1
    have : ρn n = R ∘ torusRep d := funext fun t => by
      have := moll_lift n hρm.stronglyMeasurable (torusRep d t)
      rw [torusProj_torusRep] at this
      exact this
    rw [this]; exact hR.continuous.measurable.comp (torusRep_measurable d)
  -- integration by parts at level `n`
  have hIBP : ∀ n, ∫ t, Real.log (ρn n t + δ) * torusDiv v t =
      -∫ t, (ρn n t + δ)⁻¹ * ⟪Vn n t, v t⟫ := by
    intro n
    set R := psi d n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y => ρ (torusProj d y) with hRdef
    obtain ⟨hR, hRd⟩ := moll_fderiv hW hρm n
    have hRlift : ∀ z, R z = ρn n (torusProj d z) := fun z => by
      simp only [hρn]; rw [moll_lift n hρm.stronglyMeasurable]
    have hR0 : ∀ z, 0 < R z + δ := fun z => by rw [hRlift]; linarith [hρn0 n (torusProj d z)]
    have hRper : Per R := fun y k hk => by
      rw [hRlift, hRlift, TorusPair.torusProj_add, hk, add_zero]
    set U : (E d) → ℝ := fun z => Real.log (R z + δ) with hU
    have hUc : ContDiff ℝ 1 U := (hR.add contDiff_const).log fun z => (hR0 z).ne'
    have hUper : Per U := fun y k hk => by simp only [hU, hRper y k hk]
    have hUd : ∀ z e, fderiv ℝ U z e = (R z + δ)⁻¹ * ⟪Vn n (torusProj d z), e⟫ := by
      intro z e
      have hRz : HasFDerivAt (fun z => R z + δ) (fderiv ℝ R z) z :=
        ((hR.differentiable one_ne_zero z).hasFDerivAt).add_const δ
      rw [(hRz.log (hR0 z).ne').fderiv]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      rw [hRd z e]
    have := integral_mul_torusDiv hUc hUper hv
    have e1 : ∀ t, U (torusRep d t) = Real.log (ρn n t + δ) := fun t => by
      simp only [hU, hRlift, torusProj_torusRep]
    have e2 : ∀ t, fderiv ℝ U (torusRep d t) (v t) = (ρn n t + δ)⁻¹ * ⟪Vn n t, v t⟫ :=
      fun t => by rw [hUd, hRlift, torusProj_torusRep]
    simp only [e1, e2] at this
    exact this
  -- convergence
  obtain ⟨ns, hns, hae⟩ := exists_subseq_ae hρni hρi (moll_tendsto_L1 hρi)
  have hL1ρ : Tendsto (fun i => ∫ t, ‖ρn (ns i) t - ρ t‖) atTop (𝓝 0) :=
    (moll_tendsto_L1 hρi).comp hns.tendsto_atTop
  have hL1V : Tendsto (fun i => ∫ t, ‖Vn (ns i) t - V t‖) atTop (𝓝 0) :=
    (moll_tendsto_L1 hVi).comp hns.tendsto_atTop
  have hCd0 : 0 ≤ Cd := (abs_nonneg _).trans (hCd 0)
  have hCv0 : 0 ≤ Cv := (norm_nonneg _).trans (hCv 0)
  -- left side
  have hA : Tendsto (fun i => ∫ t, Real.log (ρn (ns i) t + δ) * torusDiv v t) atTop
      (𝓝 (∫ t, Real.log (ρ t + δ) * torusDiv v t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_)
      ((hL1ρ.const_mul (Cd / δ)).trans_eq (by rw [mul_zero]))
    have hi1 : Integrable fun t => Real.log (ρn (ns i) t + δ) * torusDiv v t :=
      (hlogi (hρnm _) (hρni _) (hρn0 _)).mul_bdd hdm.aestronglyMeasurable
        (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hCd t)
    have hi2 : Integrable fun t => Real.log (ρ t + δ) * torusDiv v t :=
      (hlogi hρm hρi hρ0).mul_bdd hdm.aestronglyMeasurable
        (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hCd t)
    rw [← integral_sub hi1 hi2, ← integral_const_mul]
    refine norm_integral_le_of_norm_le
      ((((hρni _).sub hρi).norm).const_mul _) (ae_of_all _ fun t => ?_)
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := abs_log_add_sub_le (hρn0 (ns i) t) (hρ0 t) hδ
    have h2 := hCd t
    calc |Real.log (ρn (ns i) t + δ) - Real.log (ρ t + δ)| * |torusDiv v t|
        ≤ (|ρn (ns i) t - ρ t| / δ) * Cd :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = Cd / δ * ‖ρn (ns i) t - ρ t‖ := by rw [Real.norm_eq_abs]; ring
  -- right side
  have hB : Tendsto (fun i => ∫ t, (ρn (ns i) t + δ)⁻¹ * ⟪Vn (ns i) t, v t⟫) atTop
      (𝓝 (∫ t, (ρ t + δ)⁻¹ * ⟪V t, v t⟫)) := by
    have hinvn : ∀ n t, ‖(ρn n t + δ)⁻¹‖ ≤ δ⁻¹ := fun n t => by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hρn0 n t]))]
      exact inv_anti₀ hδ (by linarith [hρn0 n t])
    have hinnI : ∀ {W : UnitAddTorus (Fin d) → E d}, Integrable W →
        Integrable fun t => ⟪W t, v t⟫ := fun {W} hWi =>
      Integrable.mono' (hWi.norm.mul_const Cv)
        (hWi.aestronglyMeasurable.inner hvm.aestronglyMeasurable)
        (ae_of_all _ fun t => (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hCv t) (norm_nonneg _)))
    have hP : ∀ {r : UnitAddTorus (Fin d) → ℝ} {W : UnitAddTorus (Fin d) → E d},
        Measurable r → (∀ t, 0 ≤ r t) → Integrable W →
        Integrable fun t => (r t + δ)⁻¹ * ⟪W t, v t⟫ := fun {r} {W} hrm hr0 hWi =>
      (hinnI hWi).bdd_mul (c := δ⁻¹) ((hrm.add_const δ).inv.aestronglyMeasurable)
        (ae_of_all _ fun t => by
          rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hr0 t]))]
          exact inv_anti₀ hδ (by linarith [hr0 t]))
    -- split
    have hsplit : ∀ i, ∫ t, (ρn (ns i) t + δ)⁻¹ * ⟪Vn (ns i) t, v t⟫ =
        (∫ t, (ρn (ns i) t + δ)⁻¹ * ⟪Vn (ns i) t - V t, v t⟫) +
          ∫ t, (ρn (ns i) t + δ)⁻¹ * ⟪V t, v t⟫ := fun i => by
      have hX : Integrable fun t => (ρn (ns i) t + δ)⁻¹ * ⟪Vn (ns i) t - V t, v t⟫ :=
        hP (hρnm _) (hρn0 _) ((hVni _).sub hVi)
      have hY : Integrable fun t => (ρn (ns i) t + δ)⁻¹ * ⟪V t, v t⟫ := hP (hρnm _) (hρn0 _) hVi
      rw [← integral_add hX hY]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [inner_sub_left]
      ring
    simp_rw [hsplit]
    rw [show (∫ t, (ρ t + δ)⁻¹ * ⟪V t, v t⟫) = 0 + ∫ t, (ρ t + δ)⁻¹ * ⟪V t, v t⟫ by ring]
    have T1 : Tendsto (fun i => ∫ t, (ρn (ns i) t + δ)⁻¹ * ⟪Vn (ns i) t - V t, v t⟫) atTop
        (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_)
        ((hL1V.const_mul (δ⁻¹ * Cv)).trans_eq (by rw [mul_zero]))
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le ((((hVni _).sub hVi).norm).const_mul _)
        (ae_of_all _ fun t => ?_)
      rw [norm_mul]
      calc ‖(ρn (ns i) t + δ)⁻¹‖ * ‖⟪Vn (ns i) t - V t, v t⟫‖
          ≤ δ⁻¹ * (‖Vn (ns i) t - V t‖ * Cv) :=
            mul_le_mul (hinvn _ t) ((norm_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (hCv t) (norm_nonneg _))) (norm_nonneg _)
              (inv_nonneg.mpr hδ.le)
        _ = δ⁻¹ * Cv * ‖Vn (ns i) t - V t‖ := by ring
    have T2 : Tendsto (fun i => ∫ t, (ρn (ns i) t + δ)⁻¹ * ⟪V t, v t⟫) atTop
        (𝓝 (∫ t, (ρ t + δ)⁻¹ * ⟪V t, v t⟫)) := by
      refine tendsto_integral_of_dominated_convergence (fun t => δ⁻¹ * (‖V t‖ * Cv))
        (fun i => (hP (hρnm _) (hρn0 _) hVi).aestronglyMeasurable)
        ((hVi.norm.mul_const Cv).const_mul _)
        (fun i => ae_of_all _ fun t => by
          rw [norm_mul]
          exact mul_le_mul (hinvn _ t) ((norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hCv t) (norm_nonneg _))) (norm_nonneg _)
            (inv_nonneg.mpr hδ.le))
        ?_
      filter_upwards [hae] with t ht
      refine Tendsto.mul_const _ ?_
      exact ((ht.add_const δ).inv₀ (by linarith [hρ0 t]))
    exact T1.add T2
  have hAB : ∫ t, Real.log (ρ t + δ) * torusDiv v t = -∫ t, (ρ t + δ)⁻¹ * ⟪V t, v t⟫ := by
    have hB' := hB.neg
    have hA' : Tendsto (fun i => -∫ t, (ρn (ns i) t + δ)⁻¹ * ⟪Vn (ns i) t, v t⟫) atTop
        (𝓝 (∫ t, Real.log (ρ t + δ) * torusDiv v t)) := by
      simpa only [hIBP] using hA
    exact tendsto_nhds_unique hA' hB'
  rw [hAB]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [real_inner_smul_left]

end RieszPoincare.Providers.SmoothCase.MBLogJensen
