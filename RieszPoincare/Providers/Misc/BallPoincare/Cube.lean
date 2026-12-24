module

public import RieszPoincare.Providers.Misc.BallPoincare.EfronStein

@[expose] public section

/-!
# Neumann Poincaré inequality on the unit cube

`∫_Q (f - ⨍_Q f)² ≤ ∫_Q ‖∇f‖²` on `Q = [0,1]^ι ⊆ EuclideanSpace ℝ ι`, for every finite index
type `ι`, with constant `1` independent of `ι` (graph node `lem:dilute#cube-poincare`).
Proof: the one-dimensional bound `Var u ≤ ∫₀¹ u'²` and the Efron–Stein inequality.
-/

set_option autoImplicit false

open MeasureTheory Function Set

namespace RieszPoincare.Providers.CubePoincare

/-- The unit interval as a set. -/
abbrev I01 : Set ℝ := Icc 0 1

/-- Uniform probability on the unit interval, as a measure on the subtype. -/
noncomputable def ν01 : Measure I01 := Measure.comap Subtype.val volume

instance : IsProbabilityMeasure ν01 := by
  constructor
  have h := map_comap_subtype_coe (measurableSet_Icc : MeasurableSet I01) (volume : Measure ℝ)
  have : ν01 univ = (Measure.map Subtype.val ν01) univ := by
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]; rfl
  rw [this, ν01, h]
  simp

lemma integral_ν01 (φ : ℝ → ℝ) : ∫ s, φ s ∂ν01 = ∫ s in I01, φ s :=
  integral_subtype_comap measurableSet_Icc φ

/-- One-dimensional Poincaré inequality on `[0,1]` with constant `1`. -/
theorem cvar_ν01_le {u u' : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : Continuous u') :
    cvar ν01 (fun s => u s) ≤ ∫ s in I01, u' s ^ 2 := by
  have hcont : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  set A := ∫ s in I01, |u' s| with hAdef
  have hA : ∀ s ∈ I01, ∀ t ∈ I01, |u s - u t| ≤ A := by
    intro s hs t ht
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hu x)
      (hu'.intervalIntegrable t s)]
    have h1 := intervalIntegral.norm_integral_le_integral_norm_uIoc (f := u') (a := t) (b := s) (μ := volume)
    simp only [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    exact setIntegral_mono_set (hu'.abs.integrableOn_Icc)
      (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc ht hs)).eventuallyLE
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu'.continuousOn (s := I01))
  obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.continuousOn (s := I01))
  have hAsq : A ^ 2 ≤ ∫ s in I01, u' s ^ 2 := by
    rw [hAdef, ← integral_ν01, ← integral_ν01]
    have := sq_integral_le ν01 (F := fun s : I01 => |u' s|)
      (hu'.abs.measurable.comp measurable_subtype_coe) (M := C)
      (fun s => by rw [abs_abs]; simpa [Real.norm_eq_abs] using hC s s.2)
    simpa [sq_abs] using this
  have hint : Integrable (fun t : I01 => u t) ν01 :=
    integrable_of_bdd (hcont.measurable.comp measurable_subtype_coe)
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

section Cube

variable {ι : Type*}

/-- The inclusion of the unit cube `ι → [0,1]` into `ι → ℝ`. -/
def cubeIncl (x : ι → I01) : ι → ℝ := fun i => x i

lemma continuous_cubeIncl : Continuous (cubeIncl (ι := ι)) :=
  continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

lemma cubeIncl_mem (x : ι → I01) : cubeIncl x ∈ Set.univ.pi fun _ : ι => I01 :=
  fun i _ => (x i).2

lemma cubeIncl_update [DecidableEq ι] (x : ι → I01) (i : ι) (s : I01) :
    cubeIncl (update x i s) = update (cubeIncl x) i (s : ℝ) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [cubeIncl]
  · simp [cubeIncl, hj]

lemma exists_bound_cube [Fintype ι] {φ : (ι → ℝ) → ℝ} (hφ : Continuous φ) :
    ∃ C, ∀ x : ι → I01, |φ (cubeIncl x)| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_univ_pi fun _ : ι => isCompact_Icc (a := (0 : ℝ)) (b := 1)
    ).exists_bound_of_continuousOn hφ.continuousOn
  exact ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC _ (cubeIncl_mem x)⟩

/-- Poincaré inequality on the unit cube in coordinates, with constant `1`. -/
theorem cvar_cube_le [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ) (f' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] ℝ))
    (hf : ∀ y, HasFDerivAt f (f' y) y) (hf' : Continuous f') :
    cvar (Measure.pi fun _ : ι => ν01) (fun x => f (cubeIncl x)) ≤
      ∑ i, ∫ x, (f' (cubeIncl x) (Pi.single i 1)) ^ 2 ∂(Measure.pi fun _ : ι => ν01) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun y => (hf y).continuousAt
  obtain ⟨M, hM⟩ := exists_bound_cube hfc
  have hFm : Measurable fun x => f (cubeIncl x) := (hfc.comp continuous_cubeIncl).measurable
  refine (cvar_pi_le ν01 _ hFm M hM).trans (Finset.sum_le_sum fun i _ => ?_)
  set g : (ι → ℝ) → ℝ := fun y => (f' y (Pi.single i 1)) ^ 2 with hg
  have hgc : Continuous g := ((hf'.clm_apply continuous_const).pow 2)
  obtain ⟨Cg, hCg⟩ := exists_bound_cube hgc
  have hgm : Measurable fun x : ι → I01 => g (cubeIncl x) :=
    (hgc.comp continuous_cubeIncl).measurable
  -- pointwise one-dimensional bound
  have hpt : ∀ x : ι → I01, cvar ν01 (fun s => f (cubeIncl (update x i s))) ≤
      ∫ s, g (cubeIncl (update x i s)) ∂ν01 := by
    intro x
    simp only [cubeIncl_update]
    have h1 := cvar_ν01_le (u := fun r => f (update (cubeIncl x) i r))
      (u' := fun r => f' (update (cubeIncl x) i r) (Pi.single i 1))
      (fun r => (hf _).comp_hasDerivAt r (hasDerivAt_update (cubeIncl x) i r))
      ((hf'.comp (continuous_const.update i continuous_id)).clm_apply continuous_const)
    rw [← integral_ν01] at h1
    exact h1
  have hupd_m : Measurable fun p : (ι → I01) × I01 => update p.1 i p.2 := measurable_update'
  calc ∫ x, cvar ν01 (fun s => f (cubeIncl (update x i s))) ∂(Measure.pi fun _ : ι => ν01)
      ≤ ∫ x, ∫ s, g (cubeIncl (update x i s)) ∂ν01 ∂(Measure.pi fun _ : ι => ν01) := by
        refine integral_mono ?_ ?_ hpt
        · exact integrable_of_bdd (measurable_cvar ν01 (Φ := fun p : (ι → I01) × I01 =>
            f (cubeIncl (update p.1 i p.2))) (hFm.comp hupd_m))
            fun x => abs_cvar_le ν01 fun s => hM _
        · refine integrable_of_bdd ?_ fun x => abs_integral_le_of_bdd ν01 fun s => hCg _
          exact ((hgm.comp hupd_m).stronglyMeasurable.integral_prod_right').measurable
    _ = ∫ x, g (cubeIncl x) ∂(Measure.pi fun _ : ι => ν01) :=
        integral_integral_update ν01 i (g := fun x => g (cubeIncl x)) (integrable_of_bdd hgm hCg)

end Cube

end RieszPoincare.Providers.CubePoincare
