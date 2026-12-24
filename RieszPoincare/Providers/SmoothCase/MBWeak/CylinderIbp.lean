module

public import RieszPoincare.Providers.SmoothCase.MBWeak.Assembly

@[expose] public section

set_option autoImplicit false

/-!
# `eq:weak#cylinder-ibp` (L735–L758)

`cylinderIbp : CylinderIbpStmt` — PROVED.  `eq:first` (the audited `TorusIBP.torus_ibp_first`)
for `h = f_N² Φ(μ_N)` and the common field `(v(x_i))_i`, divided by `N`:

* `D_v U = -∑_i ∇b(x_i)·v(x_i) + β N⁻¹ ∑_{i<j} (v(x_i) - v(x_j))·∇g(x_i - x_j)`
  (`TorusPair.commonDeriv_potential`, collision-free configurations), and
  `∑_{i<j} = ½ ∑_{i≠j}` by symmetry of the pair kernel: the pair normalisation is `β/(2N²)`;
* the one-body term is bounded by `L_b ∫|v| dμ_N` inside the nonnegative weight, `L_b = 3L`;
* `D_v(f²Φ) = 2fΦ D_v f + f² D_vΦ`; `|D_v f| ≤ |∇f| √N ‖v‖_∞` and Cauchy–Schwarz give
  `2‖Φ‖‖v‖ N^{-1/2} E_P(f)^{1/2}`; `|D_vΦ(μ_N)| ≤ C(Φ, v)` gives `C/N`.
-/

open MeasureTheory Filter Topology Set Finset
open scoped ENNReal NNReal BoundedContinuousFunction ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.SmoothCase.MBWeak

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Macro
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.SmoothCase.MacroBnd
open RieszPoincare.Providers.TorusIBP RieszPoincare.Providers.TorusKernel

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-! ### Symmetrization of pair sums -/

theorem sum_offDiag_eq_two_mul {n : ℕ} (F : Fin n → Fin n → ℝ) (hF : ∀ i j, F j i = F i j) :
    ∑ i, ∑ j, (if i ≠ j then F i j else 0) = 2 * ∑ i, ∑ j, (if i < j then F i j else 0) := by
  have h1 : ∀ i j, (if i ≠ j then F i j else 0) =
      (if i < j then F i j else 0) + (if j < i then F i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have h2 : ∑ i, ∑ j, (if j < i then F i j else 0) = ∑ i, ∑ j, (if i < j then F i j else 0) := by
    rw [Finset.sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hF]
  simp_rw [h1, sum_add_distrib]
  rw [h2]; ring

/-- The pair term of `D_v U` in terms of `pairK`. -/
theorem pairSum_lt_eq (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (v : UnitAddTorus (Fin d) → E d) {n : ℕ} (X : Fin n → UnitAddTorus (Fin d)) :
    ∑ i, ∑ j, (if i < j then fderiv ℝ (fun z => RieszKernel d s a 0 (torusProj d z))
        (torusRep d (X i) - torusRep d (X j)) (v (X i) - v (X j)) else 0) =
      (1 / 2) * ∑ i, ∑ j, (if i ≠ j then pairK s a v (X i) (X j) else 0) := by
  rw [sum_offDiag_eq_two_mul _ fun i j => pairK_comm hd hs hsd ha v (X i) (X j)]
  rw [← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs
  · have hg : gradG d s a (X i - X j) = gradient (fun z => RieszKernel d s a 0 (torusProj d z))
        (torusRep d (X i) - torusRep d (X j)) := by
      rw [← gradG_proj, torusProj_sub, torusProj_torusRep, torusProj_torusRep]
    unfold pairK
    rw [hg, real_inner_comm, inner_gradient_eq]
  · rfl

/-! ### Cylinder weights on configurations -/

/-- The lift of `Φ(μ_N)` is smooth and its derivative along the common field `(v(x_i))_i` is
bounded uniformly in `N` (L746–L752). -/
theorem cylinder_deriv_bound {Φ : EmpSpace d → ℝ} (hΦ : IsCylinder Φ)
    {v : UnitAddTorus (Fin d) → E d} (hv : SmoothField v) :
    ∃ Cd, 0 ≤ Cd ∧ ∀ N : ℕ, N ≠ 0 →
      ContDiff ℝ ∞ (fun y : LiftSpace d N => Φ (emp (ConfigurationLift d N y))) ∧
      ∀ y : LiftSpace d N, |fderiv ℝ (fun y => Φ (emp (ConfigurationLift d N y))) y
        (commonField v (ConfigurationLift d N y))| ≤ Cd := by
  obtain ⟨m, φ, ψ, hφ, hψ, hΦe⟩ := hΦ
  have hψc : ∀ i, Continuous (ψ i) := fun i => continuous_of_smoothLift (hψ i)
  choose M0 hM00 hM0 using fun i => exists_norm_lift_le (F := fun z => ψ i (torusProj d z))
    (hψ i).continuous (fun z => by simp only [torusProj_torusRep])
  choose M1 hM10 hM1 using fun i => exists_norm_lift_le
    (F := fderiv ℝ (fun z => ψ i (torusProj d z))) ((hψ i).continuous_fderiv (by simp))
    (fun z => (fderiv_lift_torusRep' (ψ i) z).symm)
  set R : ℝ := ∑ i, M0 i with hR
  have hR0 : 0 ≤ R := sum_nonneg fun i _ => hM00 i
  obtain ⟨Mφ, hMφ⟩ := (isCompact_closedBall (0 : Fin m → ℝ) R).exists_bound_of_continuousOn
    (hφ.continuous_fderiv (by simp)).continuousOn
  obtain ⟨Mv0, hMv00, hMv0⟩ := smoothField_exists_norm_le hv
  set M1s : ℝ := ∑ i, M1 i with hM1s
  have hM1s0 : 0 ≤ M1s := sum_nonneg fun i _ => hM10 i
  refine ⟨max Mφ 0 * (M1s * Mv0), by positivity, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  set Ψ : LiftSpace d N → Fin m → ℝ := fun y a =>
    (N : ℝ)⁻¹ * ∑ i, ψ a (torusProj d (labelProj d N i y)) with hΨ
  have he : (fun y : LiftSpace d N => Φ (emp (ConfigurationLift d N y))) = fun y => φ (Ψ y) := by
    funext y
    rw [hΦe]
    congr 1
    funext a
    rw [integral_emp hN (hψc a)]
    simp only [Ψ, configLift_label]
  have hΨa : ∀ a, ContDiff ℝ ∞ (fun y : LiftSpace d N =>
      (N : ℝ)⁻¹ * ∑ i, ψ a (torusProj d (labelProj d N i y))) := fun a =>
    contDiff_const.mul (ContDiff.sum fun i _ => (hψ a).comp (labelProj d N i).contDiff)
  have hΨs : ContDiff ℝ ∞ Ψ := contDiff_pi.2 hΨa
  refine ⟨by rw [he]; exact hφ.comp hΨs, fun y => ?_⟩
  rw [he]
  set V := commonField v (ConfigurationLift d N y)
  have hDa : ∀ a, HasFDerivAt (fun y : LiftSpace d N =>
      (N : ℝ)⁻¹ * ∑ i, ψ a (torusProj d (labelProj d N i y)))
      ((N : ℝ)⁻¹ • ∑ i, (fderiv ℝ (fun z => ψ a (torusProj d z)) (labelProj d N i y)).comp
        (labelProj d N i)) y := fun a =>
    (HasFDerivAt.fun_sum (u := Finset.univ)
      (A := fun i y => ψ a (torusProj d (labelProj d N i y))) fun i _ =>
      (((hψ a).differentiable (by simp)) _).hasFDerivAt.comp y
      (labelProj d N i).hasFDerivAt).const_mul _
  have hDΨ : HasFDerivAt Ψ (ContinuousLinearMap.pi fun a => (N : ℝ)⁻¹ • ∑ i,
      (fderiv ℝ (fun z => ψ a (torusProj d z)) (labelProj d N i y)).comp (labelProj d N i)) y :=
    hasFDerivAt_pi.2 hDa
  have hD := ((hφ.differentiable (by simp)) (Ψ y)).hasFDerivAt.comp y hDΨ
  rw [show (fun y => φ (Ψ y)) = φ ∘ Ψ from rfl, hD.fderiv, ContinuousLinearMap.comp_apply]
  set W := (ContinuousLinearMap.pi fun a => (N : ℝ)⁻¹ • ∑ i,
      (fderiv ℝ (fun z => ψ a (torusProj d z)) (labelProj d N i y)).comp (labelProj d N i)) V
  have hW : ‖W‖ ≤ M1s * Mv0 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    have e : W a = (N : ℝ)⁻¹ * ∑ i, fderiv ℝ (fun z => ψ a (torusProj d z))
        (labelProj d N i y) (v (ConfigurationLift d N y i)) := by
      simp only [W, V, ContinuousLinearMap.pi_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, labelProj_commonField,
        smul_eq_mul]
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hNpos)]
    have hterm : ∀ i, |fderiv ℝ (fun z => ψ a (torusProj d z)) (labelProj d N i y)
        (v (ConfigurationLift d N y i))| ≤ M1 a * Mv0 := fun i => by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ _ _).le_opNorm _).trans
        (mul_le_mul (hM1 a _) (hMv0 _) (norm_nonneg _) (hM10 a))
    calc (N : ℝ)⁻¹ * |∑ i, fderiv ℝ (fun z => ψ a (torusProj d z)) (labelProj d N i y)
          (v (ConfigurationLift d N y i))|
        ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, M1 a * Mv0 :=
          mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun i _ => hterm i)) (by positivity)
      _ = M1 a * Mv0 := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
      _ ≤ M1s * Mv0 := mul_le_mul_of_nonneg_right
          (single_le_sum (fun i _ => hM10 i) (mem_univ a)) hMv00
  have hΨy : Ψ y ∈ Metric.closedBall (0 : Fin m → ℝ) R := by
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg hR0).2 fun a => ?_
    rw [Real.norm_eq_abs]
    simp only [Ψ]
    rw [abs_mul, abs_of_pos (inv_pos.2 hNpos)]
    have hterm : ∀ i, |ψ a (torusProj d (labelProj d N i y))| ≤ M0 a := fun i => by
      rw [← Real.norm_eq_abs]; exact hM0 a _
    calc (N : ℝ)⁻¹ * |∑ i, ψ a (torusProj d (labelProj d N i y))|
        ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, M0 a :=
          mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun i _ => hterm i)) (by positivity)
      _ = M0 a := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
      _ ≤ R := single_le_sum (fun i _ => hM00 i) (mem_univ a)
  rw [← Real.norm_eq_abs]
  refine ((fderiv ℝ φ (Ψ y)).le_opNorm W).trans ?_
  exact mul_le_mul ((hMφ _ hΨy).trans (le_max_left _ _)) hW (norm_nonneg _) (le_max_right _ _)

/-! ### Cauchy–Schwarz -/

theorem integral_abs_mul_norm_le {n : ℕ} {P : Measure (Configuration d n)} [IsFiniteMeasure P]
    {F : Configuration d n → ℝ} {G : Configuration d n → EuclideanSpace ℝ (Fin n × Fin d)}
    (hFm : Measurable F) (hGm : Measurable G) {CF CG : ℝ} (hCF : ∀ X, |F X| ≤ CF)
    (hCG : ∀ X, ‖G X‖ ≤ CG) :
    ∫ X, |F X| * ‖G X‖ ∂P ≤ Real.sqrt (∫ X, F X ^ 2 ∂P) * Real.sqrt (∫ X, ‖G X‖ ^ 2 ∂P) := by
  have hF2 : MemLp (fun X => |F X|) (ENNReal.ofReal 2) P :=
    MemLp.of_bound hFm.abs.aestronglyMeasurable CF
      (ae_of_all _ fun X => by rw [Real.norm_eq_abs, abs_abs]; exact hCF X)
  have hG2 : MemLp (fun X => ‖G X‖) (ENNReal.ofReal 2) P :=
    MemLp.of_bound hGm.norm.aestronglyMeasurable CG
      (ae_of_all _ fun X => by rw [Real.norm_eq_abs, abs_norm]; exact hCG X)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) Real.HolderConjugate.two_two
    (ae_of_all _ fun X => abs_nonneg (F X)) (ae_of_all _ fun X => norm_nonneg (G X)) hF2 hG2
  simp only [Real.rpow_two, sq_abs] at h
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  exact h

/-! ### The node -/

theorem norm_fderiv_ref_le {s L κ α : ℝ} (hL : 0 ≤ L) {b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ}
    {c₀ : ℝ} (href : SmoothRef d s L κ α b b₁ b₂ b₃ c₀) (z : E d) :
    ‖fderiv ℝ (fun z => b (torusProj d z)) z‖ ≤ 3 * L := by
  obtain ⟨-, hbs, -, -, -, hL1, hL2, hL3, -⟩ := href
  have e : (fun z => b (torusProj d z)) = fun z => (b₁ ∘ torusProj d) z + (b₂ ∘ torusProj d) z +
      (b₃ ∘ torusProj d) z + c₀ := funext fun z => hbs _
  have hlip := ((hL1.add hL2).add hL3).add (LipschitzWith.const (α := E d) c₀)
  rw [e]
  refine (norm_fderiv_le_of_lipschitz ℝ hlip).trans (le_of_eq ?_)
  simp only [NNReal.coe_add, Real.coe_toNNReal L hL, NNReal.coe_zero]
  ring

/-- **`eq:weak#cylinder-ibp`** (L735–L758). -/
theorem cylinderIbp : CylinderIbpStmt := by
  intro d hd s a B L κ α hs hsd ha hL v hv
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  refine ⟨exists_pairK_bound hd hs hsd ha hv, ?_⟩
  intro Φ hΦ hΦ0 MΦ Mv hMΦ hMv
  obtain ⟨Cd, hCd0, hCd⟩ := cylinder_deriv_bound hΦ hv
  refine ⟨Cd, fun N hN β hβ hβB b b₁ b₂ b₃ c₀ href f hf hnorm => ?_⟩
  have hMΦ0 : 0 ≤ MΦ := (hΦ0 (emp (fun _ : Fin 1 => (0 : UnitAddTorus (Fin d))))).trans (hMΦ _)
  have hMv0 : 0 ≤ Mv := (norm_nonneg _).trans (hMv 0)
  have hN0 : N ≠ 0 := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hb := smoothRef_contDiff href
  obtain ⟨hqs, hq0, hlog, hqm, Qb, hqQ⟩ := expRef_facts hb
  have : IsFiniteMeasure (smoothLaw d s a N β b) :=
    isFiniteMeasure_canonicalLaw hd hs hsd ha hβ (fun x => (hq0 x).le) hqQ
  obtain ⟨hΦs, hΦd⟩ := hCd N hN0
  have hfS : ContDiff ℝ ∞ (fun y => f (ConfigurationLift d N y)) := hf
  have hf1 : ContDiff ℝ 1 (fun y => f (ConfigurationLift d N y)) :=
    hfS.of_le (by exact_mod_cast le_top)
  have hfm : Measurable f := measurable_of_lift hfS.continuous
  obtain ⟨Cf, hCf⟩ := exists_abs_le_of_lift hfS.continuous
  obtain ⟨CG, hCG⟩ := exists_norm_coordinateGradient_le hf1
  have hGm := measurable_coordinateGradient hf1
  have hvc := smoothField_continuous hv
  have hΦc := isCylinder_continuous hΦ
  have hΦem : Measurable (fun X : Configuration d N => Φ (emp X)) :=
    hΦc.measurable.comp measurable_emp
  set h : Configuration d N → ℝ := fun X => f X ^ 2 * Φ (emp X) with hh_def
  have hh1 : ContDiff ℝ 1 (fun y => h (ConfigurationLift d N y)) :=
    ((hfS.pow 2).mul hΦs).of_le (by exact_mod_cast le_top)
  have hv1 : ContDiff ℝ 1 (fun z => v (torusProj d z)) := hv.of_le (by exact_mod_cast le_top)
  obtain ⟨i1, i2, i3, heq⟩ := torus_ibp_first (N := N) hd hs0 hsd ha hβ
    (fun x => Real.exp (b x)) (hqs.of_le (by exact_mod_cast le_top)) hq0 h hh1
    (commonField v) (contDiff_commonField_lift hv1)
  rw [commonField_eq v (smoothField_differentiable hv)] at i2 heq
  set U : Configuration d N → ℝ := fun X =>
    -∑ i, Real.log (Real.exp (b (X i))) + β * PairEnergy (RieszKernel d s a 0) X with hU_def
  set S : Configuration d N → ℝ := fun X =>
    ∑ i, ∑ j, (if i ≠ j then pairK s a v (X i) (X j) else 0) with hS_def
  set ob : Configuration d N → ℝ := fun X =>
    ∑ i, fderiv ℝ (fun z => b (torusProj d z)) (torusRep d (X i)) (v (X i)) with hob_def
  have i2' : Integrable (fun X => h X * commonDiv v X) (smoothLaw d s a N β b) := i2
  have i3' : Integrable (fun X => h X * inner ℝ (CoordinateGradient U X) (commonField v X))
      (smoothLaw d s a N β b) := i3
  have heq' : ∫ X, inner ℝ (CoordinateGradient h X) (commonField v X) ∂(smoothLaw d s a N β b) =
      -∫ X, h X * (commonDiv v X - inner ℝ (CoordinateGradient U X) (commonField v X))
        ∂(smoothLaw d s a N β b) := heq
  -- `D_v U` off collisions
  have hUX : ∀ X, X ∉ CollisionSet d N → inner ℝ (CoordinateGradient U X) (commonField v X) =
      -ob X + β / (2 * N) * S X := fun X hX => by
    have := commonDeriv_potential hsd (fun x => Real.exp (b x)) b hlog hb v hX (a := a) (β := β)
    unfold commonDeriv at this
    rw [this, pairSum_lt_eq hd hs hsd ha v X]
    simp only [hob_def, hS_def]
    field_simp
  -- the one-body term
  have hgradb : Measurable (gradient (fun z => b (torusProj d z))) :=
    (InnerProductSpace.toDual ℝ (E d)).symm.continuous.measurable.comp (measurable_fderiv ℝ _)
  have hobm : Measurable ob := by
    have e : ob = fun X => ∑ i, ⟪gradient (fun z => b (torusProj d z)) (torusRep d (X i)),
        v (X i)⟫ := funext fun X => by simp only [hob_def, inner_gradient_eq]
    rw [e]
    exact Finset.measurable_sum _ fun i _ =>
      ((hgradb.comp (torusRep_measurable d)).comp (measurable_pi_apply i)).inner
        (hvc.measurable.comp (measurable_pi_apply i))
  have hob : ∀ X, |ob X| ≤ 3 * L * ∑ i, ‖v (X i)‖ := fun X => by
    simp only [hob_def]
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ _ _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_ref_le hL href _) (norm_nonneg _))
  have hh0 : ∀ X, 0 ≤ h X := fun X => mul_nonneg (sq_nonneg _) (hΦ0 _)
  have hhm : Measurable h := (hfm.pow_const 2).mul hΦem
  have hhob : Integrable (fun X => h X * ob X) (smoothLaw d s a N β b) := by
    refine integrable_of_abs_le (hhm.mul hobm) (C := Cf ^ 2 * MΦ * (3 * L * (N * Mv)))
      fun X => ?_
    rw [abs_mul, abs_of_nonneg (hh0 X)]
    have h1 : h X ≤ Cf ^ 2 * MΦ := by
      simp only [hh_def]
      have : f X ^ 2 ≤ Cf ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hCf X) 2
      exact mul_le_mul this (hMΦ _) (hΦ0 _) ((sq_nonneg _).trans this)
    have h2 : |ob X| ≤ 3 * L * (N * Mv) := (hob X).trans (mul_le_mul_of_nonneg_left
      ((sum_le_sum fun i _ => hMv (X i)).trans (by simp)) (by positivity))
    exact mul_le_mul h1 h2 (abs_nonneg _) ((hh0 X).trans h1)
  have i23 : Integrable (fun X => h X * (commonDiv v X -
      inner ℝ (CoordinateGradient U X) (commonField v X))) (smoothLaw d s a N β b) :=
    (i2'.sub i3').congr (ae_of_all _ fun X => by simp only [Pi.sub_apply]; ring)
  -- the left side
  have hLHS : ∫ X, f X ^ 2 * Φ (emp X) * ((N : ℝ)⁻¹ * ∑ i, torusDiv v (X i) -
      β / (2 * (N : ℝ) ^ 2) * ∑ i, ∑ j, (if i ≠ j then pairK s a v (X i) (X j) else 0))
      ∂(smoothLaw d s a N β b) =
      (N : ℝ)⁻¹ * (-∫ X, inner ℝ (CoordinateGradient h X) (commonField v X)
        ∂(smoothLaw d s a N β b)) - (N : ℝ)⁻¹ * ∫ X, h X * ob X ∂(smoothLaw d s a N β b) := by
    rw [heq', neg_neg, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (i23.const_mul _) (hhob.const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [ae_not_collision_canonical (N := N) (by omega : 1 ≤ d)
      (RieszKernel d s a 0) (fun x => Real.exp (b x)) β] with X hX
    rw [hUX X hX]
    simp only [hh_def, hS_def, commonDiv]
    field_simp
    ring
  -- the derivative of the weight
  have hderiv : ∀ X, inner ℝ (CoordinateGradient h X) (commonField v X) =
      2 * f X * commonDeriv v f X * Φ (emp X) + f X ^ 2 *
        fderiv ℝ (fun y => Φ (emp (ConfigurationLift d N y))) (configRep d N X)
          (commonField v X) := fun X => by
    rw [inner_coordinateGradient]
    set y := configRep d N X
    have e : (fun z => h (ConfigurationLift d N z)) = fun z =>
        (f (ConfigurationLift d N z) * f (ConfigurationLift d N z)) *
          Φ (emp (ConfigurationLift d N z)) := funext fun z => by simp only [hh_def, sq]
    have hfd : DifferentiableAt ℝ (fun z => f (ConfigurationLift d N z)) y :=
      hfS.differentiable (by simp) y
    have hΦdd : DifferentiableAt ℝ (fun z => Φ (emp (ConfigurationLift d N z))) y :=
      hΦs.differentiable (by simp) y
    rw [e, ((hfd.hasFDerivAt.fun_mul hfd.hasFDerivAt).fun_mul hΦdd.hasFDerivAt).fderiv]
    have hcd : commonDeriv v f X = fderiv ℝ (fun z => f (ConfigurationLift d N z)) y
        (commonField v X) := by
      unfold commonDeriv; rw [inner_coordinateGradient]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hcd,
      y, lift_configRep]
    ring
  have hV : ∀ X : Configuration d N, ‖commonField v X‖ ≤ Real.sqrt N * Mv := fun X => by
    have h1 : ‖commonField v X‖ ^ 2 ≤ N * Mv ^ 2 := by
      rw [norm_sq_commonField]
      calc ∑ i, ‖v (X i)‖ ^ 2 ≤ ∑ _i : Fin N, Mv ^ 2 :=
            sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hMv _) 2
        _ = N * Mv ^ 2 := by simp
    have h2 := Real.abs_le_sqrt h1
    rw [abs_of_nonneg (norm_nonneg _), Real.sqrt_mul hNpos.le, Real.sqrt_sq hMv0] at h2
    exact h2
  have hpt : ∀ X, |inner ℝ (CoordinateGradient h X) (commonField v X)| ≤
      2 * MΦ * (Real.sqrt N * Mv) * (|f X| * ‖CoordinateGradient f X‖) + Cd * f X ^ 2 :=
    fun X => by
    rw [hderiv X]
    have h1 : |commonDeriv v f X| ≤ ‖CoordinateGradient f X‖ * (Real.sqrt N * Mv) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hV X) (norm_nonneg _))
    have h2 := hΦd (configRep d N X)
    rw [lift_configRep] at h2
    have hΦX : |Φ (emp X)| ≤ MΦ := by rw [abs_of_nonneg (hΦ0 _)]; exact hMΦ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (f X)),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have e1 : 2 * |f X| * |commonDeriv v f X| * |Φ (emp X)| ≤
        2 * |f X| * (‖CoordinateGradient f X‖ * (Real.sqrt N * Mv)) * MΦ := by
      gcongr
    have e2 : f X ^ 2 * |fderiv ℝ (fun y => Φ (emp (ConfigurationLift d N y)))
        (configRep d N X) (commonField v X)| ≤ f X ^ 2 * Cd :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    nlinarith
  -- integrability of the bounds
  have iFG : Integrable (fun X => |f X| * ‖CoordinateGradient f X‖) (smoothLaw d s a N β b) :=
    integrable_of_abs_le (hfm.abs.mul hGm.norm) (C := Cf * CG) fun X => by
      rw [abs_mul, abs_abs, abs_norm]
      exact mul_le_mul (hCf X) (hCG X) (norm_nonneg _) ((abs_nonneg _).trans (hCf X))
  have iF2 := integrable_sq_of_smoothCore hf (smoothLaw d s a N β b)
  have hCS := integral_abs_mul_norm_le (P := smoothLaw d s a N β b) hfm hGm hCf hCG
  rw [hnorm, Real.sqrt_one, one_mul] at hCS
  have hI1 : |∫ X, inner ℝ (CoordinateGradient h X) (commonField v X) ∂(smoothLaw d s a N β b)| ≤
      2 * MΦ * (Real.sqrt N * Mv) * Real.sqrt (energy f (smoothLaw d s a N β b)) + Cd := by
    have iSum : Integrable (fun X => 2 * MΦ * (Real.sqrt N * Mv) *
        (|f X| * ‖CoordinateGradient f X‖) + Cd * f X ^ 2) (smoothLaw d s a N β b) :=
      (iFG.const_mul _).add (iF2.const_mul _)
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_of_nonneg (ae_of_all _ fun X => abs_nonneg _)
      iSum (ae_of_all _ fun X => hpt X)).trans ?_
    rw [integral_add (iFG.const_mul _) (iF2.const_mul _), integral_const_mul, integral_const_mul,
      hnorm, mul_one]
    have : 0 ≤ 2 * MΦ * (Real.sqrt N * Mv) := by positivity
    have := mul_le_mul_of_nonneg_left hCS this
    linarith
  have hI2 : |∫ X, h X * ob X ∂(smoothLaw d s a N β b)| ≤
      N * (3 * L * ∫ X, f X ^ 2 * Φ (emp X) * ((N : ℝ)⁻¹ * ∑ i, ‖v (X i)‖)
        ∂(smoothLaw d s a N β b)) := by
    have iR : Integrable (fun X => f X ^ 2 * Φ (emp X) * ((N : ℝ)⁻¹ * ∑ i, ‖v (X i)‖))
        (smoothLaw d s a N β b) :=
      integrable_of_abs_le ((hhm.mul (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
        (hvc.measurable.comp (measurable_pi_apply i)).norm))))
        (C := Cf ^ 2 * MΦ * Mv) fun X => by
        rw [abs_mul, abs_of_nonneg (hh0 X), abs_of_nonneg (by positivity)]
        have h1 : f X ^ 2 * Φ (emp X) ≤ Cf ^ 2 * MΦ := by
          have : f X ^ 2 ≤ Cf ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hCf X) 2
          exact mul_le_mul this (hMΦ _) (hΦ0 _) ((sq_nonneg _).trans this)
        have h2 : (N : ℝ)⁻¹ * ∑ i, ‖v (X i)‖ ≤ Mv := by
          calc (N : ℝ)⁻¹ * ∑ i, ‖v (X i)‖ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, Mv :=
                mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hMv _) (by positivity)
            _ = Mv := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
        exact mul_le_mul h1 h2 (by positivity) ((hh0 X).trans h1)
    refine (abs_integral_le_integral_abs).trans ?_
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun X => abs_nonneg _)
      ((iR.const_mul _).const_mul _) (ae_of_all _ fun X => ?_)
    dsimp only
    rw [abs_mul, abs_of_nonneg (hh0 X)]
    have := mul_le_mul_of_nonneg_left (hob X) (hh0 X)
    simp only [hh_def] at this ⊢
    calc f X ^ 2 * Φ (emp X) * |ob X| ≤ f X ^ 2 * Φ (emp X) * (3 * L * ∑ i, ‖v (X i)‖) := this
      _ = _ := by field_simp
  rw [hLHS]
  have hsq : (N : ℝ)⁻¹ * Real.sqrt N = 1 / Real.sqrt N := by
    have hs : Real.sqrt N ≠ 0 := (Real.sqrt_pos.2 hNpos).ne'
    rw [eq_div_iff hs, mul_assoc, Real.mul_self_sqrt hNpos.le, inv_mul_cancel₀ hNpos.ne']
  have hE : 0 ≤ Real.sqrt (energy f (smoothLaw d s a N β b)) := Real.sqrt_nonneg _
  calc |(N : ℝ)⁻¹ * -∫ X, inner ℝ (CoordinateGradient h X) (commonField v X)
          ∂(smoothLaw d s a N β b) - (N : ℝ)⁻¹ * ∫ X, h X * ob X ∂(smoothLaw d s a N β b)|
      ≤ (N : ℝ)⁻¹ * |∫ X, inner ℝ (CoordinateGradient h X) (commonField v X)
          ∂(smoothLaw d s a N β b)| + (N : ℝ)⁻¹ * |∫ X, h X * ob X ∂(smoothLaw d s a N β b)| := by
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.2 hNpos)]
    _ ≤ (N : ℝ)⁻¹ * (2 * MΦ * (Real.sqrt N * Mv) *
          Real.sqrt (energy f (smoothLaw d s a N β b)) + Cd) +
        (N : ℝ)⁻¹ * (N * (3 * L * ∫ X, f X ^ 2 * Φ (emp X) * ((N : ℝ)⁻¹ * ∑ i, ‖v (X i)‖)
          ∂(smoothLaw d s a N β b))) := by gcongr
    _ = 3 * L * ∫ X, f X ^ 2 * Φ (emp X) * ((N : ℝ)⁻¹ * ∑ i, ‖v (X i)‖)
          ∂(smoothLaw d s a N β b) +
        2 * MΦ * Mv * ((N : ℝ)⁻¹ * Real.sqrt N) *
          Real.sqrt (energy f (smoothLaw d s a N β b)) + Cd / N := by
        field_simp
        ring
    _ = _ := by rw [hsq]; ring

end RieszPoincare.Providers.SmoothCase.MBWeak
