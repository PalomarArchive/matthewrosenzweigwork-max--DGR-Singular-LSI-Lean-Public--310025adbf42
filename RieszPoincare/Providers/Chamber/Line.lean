module

public import RieszPoincare.Providers.Chamber.Sort
public import RieszPoincare.Providers.Misc.BallPoincare.Cube

@[expose] public section

/-!
# Cube Poincaré inequality for the pulled-back test `f ∘ sortMap`

* `cvar_ν01_le_of_off_countable`: one-dimensional Poincaré inequality on `[0,1]` (constant `1`)
  for a continuous function differentiable off a countable set with bounded measurable derivative.
* `cvar_cube_le_of_line`: its Efron–Stein tensorization on `[0,1]^ι`.
* `hasDerivAt_sortMap_line`: along a coordinate line, off the finitely many ties,
  `f ∘ sortMap` has derivative `lineDeriv` (the partial of `f` at the sorted point in the
  rank-permuted direction); `sum_lineDeriv_sq`: the squared line derivatives sum to `|∇f|² ∘ sortMap`.
* `cvar_cube_sortMap_le`: `Var_cube (f ∘ sortMap) ≤ ∫_cube |∇f|² ∘ sortMap`.
-/

set_option autoImplicit false

open MeasureTheory Function Set Filter Topology
open RieszPoincare.Providers.CubePoincare

namespace RieszPoincare.Providers.Chamber

/-- One-dimensional Poincaré inequality on `[0,1]`, constant `1`, for a continuous function that
is differentiable off a countable set with bounded measurable derivative. -/
theorem cvar_ν01_le_of_off_countable {u u' : ℝ → ℝ} (hu : Continuous u) {T : Set ℝ}
    (hT : T.Countable) (hd : ∀ x ∉ T, HasDerivAt u (u' x) x) (hm : Measurable u') {C : ℝ}
    (hC : ∀ x ∈ I01, |u' x| ≤ C) :
    cvar ν01 (fun s => u s) ≤ ∫ s in I01, u' s ^ 2 := by
  have hint' : IntegrableOn u' I01 := by
    refine Integrable.mono' (g := fun _ => C) (integrable_const C) hm.aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall fun x hx => by rw [Real.norm_eq_abs]; exact hC x hx)
  set A := ∫ s in I01, |u' s| with hAdef
  have hA : ∀ s ∈ I01, ∀ t ∈ I01, |u s - u t| ≤ A := by
    intro s hs t ht
    rw [← integral_eq_of_hasDerivAt_off_countable u u' hT hu.continuousOn
      (fun x hx => hd x hx.2) ((hint'.mono_set (uIcc_subset_Icc ht hs)).intervalIntegrable)]
    have h1 := intervalIntegral.norm_integral_le_integral_norm_uIoc (f := u') (a := t) (b := s)
      (μ := volume)
    simp only [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    exact setIntegral_mono_set hint'.abs
      (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc ht hs)).eventuallyLE
  obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu.continuousOn (s := I01))
  have hAsq : A ^ 2 ≤ ∫ s in I01, u' s ^ 2 := by
    rw [hAdef, ← integral_ν01, ← integral_ν01]
    have := sq_integral_le ν01 (F := fun s : I01 => |u' s|)
      (hm.abs.comp measurable_subtype_coe) (M := C)
      (fun s => by rw [abs_abs]; exact hC s s.2)
    simpa [sq_abs] using this
  have hint : Integrable (fun t : I01 => u t) ν01 :=
    integrable_of_bdd (hu.measurable.comp measurable_subtype_coe)
      (M := Cu) fun t => by simpa [Real.norm_eq_abs] using hCu t t.2
  set m := ∫ t, u t ∂ν01
  have hpt : ∀ s : I01, |(u s - m) ^ 2| ≤ A ^ 2 := by
    intro s
    have hs : u s - m = ∫ t : I01, (u s - u t) ∂ν01 := by
      rw [integral_sub (integrable_const _) hint, integral_const]; simp [m]
    have h1 : |u s - m| ≤ A := by
      rw [hs]; exact abs_integral_le_of_bdd ν01 fun t => hA s s.2 t t.2
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  refine le_trans ?_ hAsq
  exact (le_abs_self _).trans (abs_integral_le_of_bdd ν01 hpt)

/-- Efron–Stein tensorization of `cvar_ν01_le_of_off_countable`: a cube Poincaré inequality with
constant `1` for a continuous `F` whose coordinate-line derivatives `D · p` exist off countable
sets and are measurable and bounded on the cube. -/
theorem cvar_cube_le_of_line {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (ι → ℝ) → ℝ)
    (hF : Continuous F) (D : (ι → ℝ) → ι → ℝ) (hDm : ∀ p, Measurable fun y => D y p) {C : ℝ}
    (hDb : ∀ p, ∀ x : ι → I01, |D (cubeIncl x) p| ≤ C)
    (hline : ∀ y p, ∃ T : Set ℝ, T.Countable ∧
      ∀ r ∉ T, HasDerivAt (fun r => F (update y p r)) (D (update y p r) p) r) :
    cvar (Measure.pi fun _ : ι => ν01) (fun x => F (cubeIncl x)) ≤
      ∑ p, ∫ x, D (cubeIncl x) p ^ 2 ∂(Measure.pi fun _ : ι => ν01) := by
  obtain ⟨M, hM⟩ := exists_bound_cube hF
  have hFm : Measurable fun x => F (cubeIncl x) := (hF.comp continuous_cubeIncl).measurable
  refine (cvar_pi_le ν01 _ hFm M hM).trans (Finset.sum_le_sum fun p _ => ?_)
  set g : (ι → ℝ) → ℝ := fun y => D y p ^ 2 with hg
  have hgm : Measurable fun x : ι → I01 => g (cubeIncl x) :=
    ((hDm p).pow_const 2).comp continuous_cubeIncl.measurable
  have hgb : ∀ x : ι → I01, |g (cubeIncl x)| ≤ C ^ 2 := by
    intro x
    simp only [hg, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hDb p x) 2
  have hpt : ∀ x : ι → I01, cvar ν01 (fun s => F (cubeIncl (update x p s))) ≤
      ∫ s, g (cubeIncl (update x p s)) ∂ν01 := by
    intro x
    simp only [cubeIncl_update]
    obtain ⟨T, hT, hd⟩ := hline (cubeIncl x) p
    have h1 := cvar_ν01_le_of_off_countable (u := fun r => F (update (cubeIncl x) p r))
      (u' := fun r => D (update (cubeIncl x) p r) p)
      (hF.comp (continuous_const.update p continuous_id)) hT hd
      ((hDm p).comp (continuous_const.update p continuous_id).measurable) (C := C)
      (fun r hr => by
        have := hDb p (update x p ⟨r, hr⟩)
        rwa [cubeIncl_update] at this)
    rw [← integral_ν01] at h1
    exact h1
  have hupd_m : Measurable fun q : (ι → I01) × I01 => update q.1 p q.2 := measurable_update'
  calc ∫ x, cvar ν01 (fun s => F (cubeIncl (update x p s))) ∂(Measure.pi fun _ : ι => ν01)
      ≤ ∫ x, ∫ s, g (cubeIncl (update x p s)) ∂ν01 ∂(Measure.pi fun _ : ι => ν01) := by
        refine integral_mono ?_ ?_ hpt
        · exact integrable_of_bdd (measurable_cvar ν01 (Φ := fun q : (ι → I01) × I01 =>
            F (cubeIncl (update q.1 p q.2))) (hFm.comp hupd_m))
            fun x => abs_cvar_le ν01 fun s => hM _
        · refine integrable_of_bdd ?_ fun x => abs_integral_le_of_bdd ν01 fun s => hgb _
          exact ((hgm.comp hupd_m).stronglyMeasurable.integral_prod_right').measurable
    _ = ∫ x, g (cubeIncl x) ∂(Measure.pi fun _ : ι => ν01) :=
        integral_integral_update ν01 p (g := fun x => g (cubeIncl x)) (integrable_of_bdd hgm hgb)

section Sorting

variable {n d : ℕ} (j0 : Fin d)

/-- Derivative of `f ∘ sortMap` along the coordinate line `p` (valid off ties): the partial
derivative of `f` at the sorted point in the direction of the coordinate that `p` is sent to. -/
noncomputable def lineDeriv (f : (Fin n × Fin d → ℝ) → ℝ) (y : Fin n × Fin d → ℝ)
    (p : Fin n × Fin d) : ℝ :=
  fderiv ℝ f (sortMap j0 y) (Pi.single ((liftPerm j0 (sortPerm j0 y)).symm p) 1)

lemma hasDerivAt_sortMap_line {f : (Fin n × Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (y : Fin n × Fin d → ℝ) (p : Fin n × Fin d) (r : ℝ) (hr : ∀ k, k ≠ p.1 → y (k, j0) ≠ r) :
    HasDerivAt (fun r' => f (sortMap j0 (update y p r'))) (lineDeriv j0 f (update y p r) p) r := by
  set τ := sortPerm j0 (update y p r) with hτ
  have hev : (fun r' => f (sortMap j0 (update y p r'))) =ᶠ[𝓝 r]
      fun r' => f (update (y ∘ liftPerm j0 τ) ((liftPerm j0 τ).symm p) r') := by
    filter_upwards [sortPerm_update_eventually j0 y p r hr] with r' hr'
    simp only [sortMap, hr', hτ, ← update_comp_equiv]
  have hval : update (y ∘ liftPerm j0 τ) ((liftPerm j0 τ).symm p) r = sortMap j0 (update y p r) := by
    simp only [sortMap, ← hτ, ← update_comp_equiv]
  have h := (hf _).hasFDerivAt.comp_hasDerivAt r
    (hasDerivAt_update (y ∘ liftPerm j0 τ) ((liftPerm j0 τ).symm p) r)
  rw [hval] at h
  exact h.congr_of_eventuallyEq hev

lemma sum_lineDeriv_sq (f : (Fin n × Fin d → ℝ) → ℝ) (y : Fin n × Fin d → ℝ) :
    ∑ p, lineDeriv j0 f y p ^ 2 = ∑ q, (fderiv ℝ f (sortMap j0 y) (Pi.single q 1)) ^ 2 :=
  Equiv.sum_comp (liftPerm j0 (sortPerm j0 y)).symm
    (fun q => (fderiv ℝ f (sortMap j0 y) (Pi.single q 1)) ^ 2)

lemma measurable_lineDeriv {f : (Fin n × Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (p : Fin n × Fin d) : Measurable fun y => lineDeriv j0 f y p :=
  measurable_of_sortPerm j0
    (G := fun τ y => fderiv ℝ f (y ∘ liftPerm j0 τ) (Pi.single ((liftPerm j0 τ).symm p) 1))
    fun _ => (((hf.continuous_fderiv one_ne_zero).comp
      (continuous_pi fun _ => continuous_apply _)).clm_apply continuous_const).measurable

lemma sortMap_cubeIncl (x : Fin n × Fin d → I01) :
    sortMap j0 (cubeIncl x) = cubeIncl (x ∘ liftPerm j0 (sortPerm j0 (cubeIncl x))) := rfl

/-- **Cube Poincaré for the pulled-back test**: `Var_cube (f ∘ sortMap) ≤ ∫_cube |∇f|² ∘ sortMap`. -/
theorem cvar_cube_sortMap_le {f : (Fin n × Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    cvar (Measure.pi fun _ : Fin n × Fin d => ν01) (fun x => f (sortMap j0 (cubeIncl x))) ≤
      ∫ x, ∑ q, (fderiv ℝ f (sortMap j0 (cubeIncl x)) (Pi.single q 1)) ^ 2
        ∂(Measure.pi fun _ : Fin n × Fin d => ν01) := by
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  obtain ⟨C, hC⟩ := exists_bound_cube (φ := fun z => ∑ q, |fderiv ℝ f z (Pi.single q 1)|)
    (continuous_finsetSum _ fun q _ =>
      ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).abs)
  have hDb : ∀ p, ∀ x : Fin n × Fin d → I01, |lineDeriv j0 f (cubeIncl x) p| ≤ C := by
    intro p x
    have h := hC (x ∘ liftPerm j0 (sortPerm j0 (cubeIncl x)))
    rw [← sortMap_cubeIncl] at h
    refine le_trans ?_ ((le_abs_self _).trans h)
    exact Finset.single_le_sum (f := fun q => |fderiv ℝ f (sortMap j0 (cubeIncl x)) (Pi.single q 1)|)
      (fun q _ => abs_nonneg _) (Finset.mem_univ _)
  have key := cvar_cube_le_of_line (fun y => f (sortMap j0 y))
    (hfd.continuous.comp (continuous_sortMap j0)) (lineDeriv j0 f) (measurable_lineDeriv j0 hf)
    hDb (fun y p => ⟨Set.range fun k : Fin n => y (k, j0), Set.countable_range _,
      fun r hr => hasDerivAt_sortMap_line j0 hfd y p r fun k _ h => hr ⟨k, h⟩⟩)
  refine key.trans (le_of_eq ?_)
  have hint : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin d)), Integrable
      (fun x => lineDeriv j0 f (cubeIncl x) p ^ 2) (Measure.pi fun _ : Fin n × Fin d => ν01) :=
    fun p _ => integrable_of_bdd
      (((measurable_lineDeriv j0 hf p).pow_const 2).comp continuous_cubeIncl.measurable)
      (M := C ^ 2) fun x => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hDb p x) 2
  rw [← integral_finsetSum _ hint]
  simp only [sum_lineDeriv_sq]

end Sorting

end RieszPoincare.Providers.Chamber
