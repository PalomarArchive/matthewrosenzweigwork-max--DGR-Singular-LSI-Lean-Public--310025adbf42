module

public import RieszPoincare.Providers.PlanarCount.Common
public import RieszPoincare.Providers.TorusPair.RegTorusDist
public import RieszPoincare.Providers.TorusCrs.PeriodicRieszLocalExpansion

@[expose] public section

/-!
# Derivatives along a coordinate line (App. B, `lm:count#ibp-justification`)

Case-independent line calculus for `lm:count`:
* `hasDerivAt_line_smoothCore`: a `SmoothCore` function along the line `θ = o u` in coordinate
  `(i, k)` has derivative `o · ∂_{(i,k)} f` (the frozen `CoordinateGradient`);
* `kdir g k x`: the `k`-th partial derivative of the kernel `g` at `x ∈ 𝕋^d`, computed at the
  centred lift; `hasDerivAt_kernel_line`, `hasDerivAt_kernel_line'`;
* `pairDrift g k X i = ∂_{θ_{i,k}} PairEnergy g X` and `hasDerivAt_pairEnergy_line` on
  collision-free lines; `sum_mul_pairDrift` (pair form of `∑ V_i ∂_i H`);
* `ae_lineCollisionFree`: for `d ≥ 2`, a.e. line in coordinate `(i,k)` avoids all collisions.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal ContDiff
open RieszPoincareDraft (torusProj)
open RieszPoincare.Providers.TorusIBP (configRep LiftSpace LiftInv liftInv_comp_lift)
open RieszPoincare.Providers.TorusPair (shortLift torusProj_shortLift)

namespace RieszPoincare.Providers.PlanarCount

variable {d N : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-! ### `SmoothCore` functions along a line -/

/-- The lift-space path of the line `θ ↦ lineCfg X i k θ`. -/
noncomputable def linePath (X : Configuration d N) (i : Fin N) (k : Fin d) (θ : ℝ) :
    LiftSpace d N :=
  configRep d N X + (θ - configRep d N X (i, k)) • EuclideanSpace.single (i, k) (1 : ℝ)

lemma configLift_linePath (X : Configuration d N) (i : Fin N) (k : Fin d) (θ : ℝ) :
    ConfigurationLift d N (linePath X i k θ) = lineCfg X i k (θ : UnitAddCircle) := by
  funext j m
  simp only [ConfigurationLift, linePath, PiLp.add_apply, PiLp.smul_apply,
    EuclideanSpace.single_apply, smul_eq_mul, RieszPoincare.Providers.TorusIBP.configRep_apply,
    lineCfg]
  by_cases hj : j = i
  · subst hj
    by_cases hm : m = k
    · subst hm; simp
    · simp [hm, AddCircle.coe_equivIco]
  · simp [hj, AddCircle.coe_equivIco]

lemma hasDerivAt_linePath (X : Configuration d N) (i : Fin N) (k : Fin d) (o u : ℝ) :
    HasDerivAt (fun u : ℝ => linePath X i k (o * u))
      (o • EuclideanSpace.single (i, k) (1 : ℝ)) u := by
  unfold linePath
  have h1 : HasDerivAt (fun u : ℝ => o * u - configRep d N X (i, k)) o u := by
    simpa using ((hasDerivAt_id u).const_mul o).sub_const (configRep d N X (i, k))
  exact (h1.smul_const (EuclideanSpace.single (i, k) (1 : ℝ))).const_add _

/-- A `SmoothCore` function along the oriented line `θ = o u` in coordinate `(i,k)`. -/
theorem hasDerivAt_line_smoothCore {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N)
    (X : Configuration d N) (i : Fin N) (k : Fin d) (o u : ℝ) :
    HasDerivAt (fun u : ℝ => f (lineCfg X i k ((o * u : ℝ) : UnitAddCircle)))
      (o * CoordinateGradient f (lineCfg X i k ((o * u : ℝ) : UnitAddCircle)) (i, k)) u := by
  set F : LiftSpace d N → ℝ := fun y => f (ConfigurationLift d N y) with hFdef
  have hF : ContDiff ℝ ∞ F := hf
  have hfun : (fun u : ℝ => f (lineCfg X i k ((o * u : ℝ) : UnitAddCircle))) =
      fun u => F (linePath X i k (o * u)) := by
    funext u; simp only [hFdef, configLift_linePath]
  rw [hfun]
  have hd := ((hF.differentiable (by simp)) (linePath X i k (o * u))).hasFDerivAt.comp_hasDerivAt
    u (hasDerivAt_linePath X i k o u)
  refine hd.congr_deriv ?_
  have hinv := (liftInv_comp_lift (d := d) (N := N) f).fderivInv.eq_rep (linePath X i k (o * u))
  change fderiv ℝ F (linePath X i k (o * u)) (o • EuclideanSpace.single (i, k) (1 : ℝ)) = _
  rw [hinv, configLift_linePath, map_smul, smul_eq_mul]
  rfl

theorem contDiff_line_smoothCore {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N)
    (X : Configuration d N) (i : Fin N) (k : Fin d) (o : ℝ) :
    ContDiff ℝ ∞ (fun u : ℝ => f (lineCfg X i k ((o * u : ℝ) : UnitAddCircle))) := by
  have hF : ContDiff ℝ ∞ (fun y => f (ConfigurationLift d N y)) := hf
  have hfun : (fun u : ℝ => f (lineCfg X i k ((o * u : ℝ) : UnitAddCircle))) =
      fun u => f (ConfigurationLift d N (linePath X i k (o * u))) := by
    funext u; simp only [configLift_linePath]
  rw [hfun]
  refine hF.comp ?_
  unfold linePath
  exact contDiff_const.add (((contDiff_const.mul contDiff_id).sub contDiff_const).smul
    contDiff_const)

/-! ### Kernel partial derivatives along a line -/

/-- `k`-th partial derivative of `g` at `x ∈ 𝕋^d` (computed at the centred lift). -/
noncomputable def kdir (g : UnitAddTorus (Fin d) → ℝ) (k : Fin d) (x : UnitAddTorus (Fin d)) :
    ℝ :=
  fderiv ℝ (fun y : E d => g (torusProj d y)) (shortLift d x) (EuclideanSpace.single k (1 : ℝ))

lemma measurable_kdir (g : UnitAddTorus (Fin d) → ℝ) (k : Fin d) : Measurable (kdir g k) :=
  (measurable_fderiv_apply_const ℝ (fun y : E d => g (torusProj d y))
    (EuclideanSpace.single k (1 : ℝ))).comp RieszPoincare.Providers.TorusPair.measurable_shortLift

lemma fderiv_comp_torusProj_eq (g : UnitAddTorus (Fin d) → ℝ) {y y' : E d}
    (h : torusProj d y = torusProj d y') :
    fderiv ℝ (fun z : E d => g (torusProj d z)) y = fderiv ℝ (fun z : E d => g (torusProj d z)) y' := by
  have hinv : (fun z : E d => g (torusProj d (z + (y' - y)))) = fun z => g (torusProj d z) := by
    funext z
    rw [RieszPoincare.Providers.TorusPair.torusProj_add,
      RieszPoincare.Providers.TorusPair.torusProj_sub, h, sub_self, add_zero]
  have := fderiv_comp_add_right (𝕜 := ℝ) (f := fun z : E d => g (torusProj d z)) (x := y)
    (y' - y)
  rw [hinv, add_sub_cancel] at this
  exact this

/-- Core line lemma: `u ↦ g(π(y₀ + κ u e_k))`, off the lattice. -/
theorem hasDerivAt_kernel_path (g : UnitAddTorus (Fin d) → ℝ)
    (hg : ∀ y : E d, torusProj d y ≠ 0 → DifferentiableAt ℝ (fun z : E d => g (torusProj d z)) y)
    (y₀ : E d) (k : Fin d) (κ u : ℝ)
    (hne : torusProj d (y₀ + (κ * u) • EuclideanSpace.single k (1 : ℝ)) ≠ 0) :
    HasDerivAt (fun u : ℝ => g (torusProj d (y₀ + (κ * u) • EuclideanSpace.single k (1 : ℝ))))
      (κ * kdir g k (torusProj d (y₀ + (κ * u) • EuclideanSpace.single k (1 : ℝ)))) u := by
  set y := y₀ + (κ * u) • EuclideanSpace.single k (1 : ℝ)
  have hpath : HasDerivAt (fun u : ℝ => y₀ + (κ * u) • EuclideanSpace.single k (1 : ℝ))
      (κ • EuclideanSpace.single k (1 : ℝ)) u := by
    have := ((hasDerivAt_id u).const_mul κ).smul_const (EuclideanSpace.single k (1 : ℝ))
    simpa using this.const_add y₀
  have hd := (hg y hne).hasFDerivAt.comp_hasDerivAt u hpath
  refine hd.congr_deriv ?_
  unfold kdir
  rw [fderiv_comp_torusProj_eq g (torusProj_shortLift (torusProj d y)).symm]
  simp [map_smul]

lemma torusProj_line (x₀ c : UnitAddTorus (Fin d)) (k : Fin d) (θ : ℝ) :
    torusProj d ((shortLift d x₀ - shortLift d c - (shortLift d x₀ k) • EuclideanSpace.single k 1) +
        θ • EuclideanSpace.single k (1 : ℝ)) =
      Function.update x₀ k (θ : UnitAddCircle) - c := by
  funext m
  have hx := congrFun (torusProj_shortLift x₀) m
  have hc := congrFun (torusProj_shortLift c) m
  simp only [torusProj] at hx hc ⊢
  by_cases hm : m = k
  · subst hm
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single_apply,
      if_true, smul_eq_mul, mul_one, Function.update_self, Pi.sub_apply]
    rw [show shortLift d x₀ m - shortLift d c m - shortLift d x₀ m + θ = θ - shortLift d c m by ring,
      AddCircle.coe_sub, hc]
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single_apply, hm,
      if_false, smul_eq_mul, mul_zero, add_zero, sub_zero, Function.update_of_ne hm,
      Pi.sub_apply]
    rw [AddCircle.coe_sub, hx, hc]

lemma torusProj_line' (x₀ c : UnitAddTorus (Fin d)) (k : Fin d) (θ : ℝ) :
    torusProj d ((shortLift d c - shortLift d x₀ + (shortLift d x₀ k) • EuclideanSpace.single k 1) +
        (-1 * θ) • EuclideanSpace.single k (1 : ℝ)) =
      c - Function.update x₀ k (θ : UnitAddCircle) := by
  have h := torusProj_line x₀ c k θ
  have hneg : (shortLift d c - shortLift d x₀ + (shortLift d x₀ k) • EuclideanSpace.single k 1) +
      (-1 * θ) • EuclideanSpace.single k (1 : ℝ) =
      -((shortLift d x₀ - shortLift d c - (shortLift d x₀ k) • EuclideanSpace.single k 1) +
        θ • EuclideanSpace.single k (1 : ℝ)) := by
    simp only [neg_mul, one_mul, neg_smul]; abel
  rw [hneg, RieszPoincare.Providers.TorusPair.torusProj_neg, h, neg_sub]

/-- `u ↦ g(x₀[k ↦ o u] - c)`. -/
theorem hasDerivAt_kernel_line (g : UnitAddTorus (Fin d) → ℝ)
    (hg : ∀ y : E d, torusProj d y ≠ 0 → DifferentiableAt ℝ (fun z : E d => g (torusProj d z)) y)
    (x₀ c : UnitAddTorus (Fin d)) (k : Fin d) (o u : ℝ)
    (hne : Function.update x₀ k ((o * u : ℝ) : UnitAddCircle) - c ≠ 0) :
    HasDerivAt (fun u : ℝ => g (Function.update x₀ k ((o * u : ℝ) : UnitAddCircle) - c))
      (o * kdir g k (Function.update x₀ k ((o * u : ℝ) : UnitAddCircle) - c)) u := by
  have h := hasDerivAt_kernel_path g hg
    (shortLift d x₀ - shortLift d c - (shortLift d x₀ k) • EuclideanSpace.single k 1) k o u
    (by rw [torusProj_line]; exact hne)
  simp only [torusProj_line] at h
  exact h

/-- `u ↦ g(c - x₀[k ↦ o u])`. -/
theorem hasDerivAt_kernel_line' (g : UnitAddTorus (Fin d) → ℝ)
    (hg : ∀ y : E d, torusProj d y ≠ 0 → DifferentiableAt ℝ (fun z : E d => g (torusProj d z)) y)
    (x₀ c : UnitAddTorus (Fin d)) (k : Fin d) (o u : ℝ)
    (hne : c - Function.update x₀ k ((o * u : ℝ) : UnitAddCircle) ≠ 0) :
    HasDerivAt (fun u : ℝ => g (c - Function.update x₀ k ((o * u : ℝ) : UnitAddCircle)))
      (-o * kdir g k (c - Function.update x₀ k ((o * u : ℝ) : UnitAddCircle))) u := by
  have h := hasDerivAt_kernel_path g hg
    (shortLift d c - shortLift d x₀ + (shortLift d x₀ k) • EuclideanSpace.single k 1) k (-o) u
    (by rw [show -o * u = -1 * (o * u) by ring, torusProj_line']; exact hne)
  simp only [show -o * u = -1 * (o * u) by ring, torusProj_line'] at h
  have hfun : (fun u : ℝ => g (torusProj d ((shortLift d c - shortLift d x₀ +
      (shortLift d x₀ k) • EuclideanSpace.single k 1) + (-o * u) • EuclideanSpace.single k 1))) =
      fun u : ℝ => g (c - Function.update x₀ k ((o * u : ℝ) : UnitAddCircle)) := by
    funext u; rw [show -o * u = -1 * (o * u) by ring, torusProj_line']
  rw [hfun] at h
  exact h

/-! ### The pair energy along a line -/

/-- `∂_{θ_{i,k}} PairEnergy g X` (off collisions). -/
noncomputable def pairDrift (g : UnitAddTorus (Fin d) → ℝ) (k : Fin d) (X : Configuration d N)
    (i : Fin N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ a : Fin N, ∑ b : Fin N,
    if a < b then ((if a = i then 1 else 0) - (if b = i then 1 else 0)) * kdir g k (X a - X b)
    else 0

/-- The line through `X` in coordinate `(i,k)` avoids all collisions. -/
def LineCollisionFree (X : Configuration d N) (i : Fin N) (k : Fin d) : Prop :=
  ∀ j, j ≠ i → ∀ θ : UnitAddCircle, Function.update (X i) k θ ≠ X j

theorem hasDerivAt_pairEnergy_line (g : UnitAddTorus (Fin d) → ℝ)
    (hg : ∀ y : E d, torusProj d y ≠ 0 → DifferentiableAt ℝ (fun z : E d => g (torusProj d z)) y)
    (X : Configuration d N) (i : Fin N) (k : Fin d) (hX : LineCollisionFree X i k) (o u : ℝ) :
    HasDerivAt (fun u : ℝ => PairEnergy g (lineCfg X i k ((o * u : ℝ) : UnitAddCircle)))
      (o * pairDrift g k (lineCfg X i k ((o * u : ℝ) : UnitAddCircle)) i) u := by
  unfold PairEnergy pairDrift
  set Z : ℝ → Configuration d N := fun u => lineCfg X i k ((o * u : ℝ) : UnitAddCircle) with hZ
  have hterm : ∀ a b : Fin N, HasDerivAt
      (fun u => if a < b then g (Z u a - Z u b) else 0)
      (o * (if a < b then ((if a = i then 1 else 0) - (if b = i then 1 else 0)) *
        kdir g k (Z u a - Z u b) else 0)) u := by
    intro a b
    by_cases hab : a < b
    · simp only [hab, if_true]
      by_cases ha : a = i
      · subst ha
        have hb : b ≠ a := ne_of_gt hab
        simp only [if_true, hb, if_false, sub_zero, one_mul]
        have hZa : ∀ u, Z u a = Function.update (X a) k ((o * u : ℝ) : UnitAddCircle) :=
          fun u => lineCfg_apply_self X a k _
        have hZb : ∀ u, Z u b = X b := fun u => lineCfg_apply_ne X k _ hb
        simp only [hZa, hZb]
        exact hasDerivAt_kernel_line g hg (X a) (X b) k o u
          (sub_ne_zero.2 (hX b hb _))
      · by_cases hb : b = i
        · subst hb
          simp only [ha, if_false, if_true, zero_sub, neg_one_mul]
          have hZa : ∀ u, Z u a = X a := fun u => lineCfg_apply_ne X k _ ha
          have hZb : ∀ u, Z u b = Function.update (X b) k ((o * u : ℝ) : UnitAddCircle) :=
            fun u => lineCfg_apply_self X b k _
          simp only [hZa, hZb]
          have := hasDerivAt_kernel_line' g hg (X b) (X a) k o u
            (sub_ne_zero.2 (hX a ha _).symm)
          refine this.congr_deriv ?_
          ring
        · simp only [ha, hb, if_false, sub_zero, zero_mul, mul_zero]
          have hZa : ∀ u, Z u a = X a := fun u => lineCfg_apply_ne X k _ ha
          have hZb : ∀ u, Z u b = X b := fun u => lineCfg_apply_ne X k _ hb
          simp only [hZa, hZb]
          exact hasDerivAt_const _ _
    · simp only [hab, if_false, mul_zero]
      exact hasDerivAt_const _ _
  have hsum := HasDerivAt.sum (u := Finset.univ) fun a _ =>
    HasDerivAt.sum (u := Finset.univ) fun b _ => hterm a b
  have := hsum.const_mul (N : ℝ)⁻¹
  refine (this.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [hZ, ← Finset.mul_sum]; ring
  · exact Eventually.of_forall fun u => by simp only [Finset.sum_apply]; rfl

/-- Pair form of `∑_i V_i ∂_i H`. -/
theorem sum_mul_pairDrift (g : UnitAddTorus (Fin d) → ℝ) (k : Fin d) (X : Configuration d N)
    (V : Fin N → ℝ) :
    ∑ i, V i * pairDrift g k X i =
      (N : ℝ)⁻¹ * ∑ a : Fin N, ∑ b : Fin N,
        if a < b then (V a - V b) * kdir g k (X a - X b) else 0 := by
  unfold pairDrift
  have key : ∀ a b : Fin N, ∑ i, V i * (if a < b then ((if a = i then 1 else 0) -
      (if b = i then 1 else 0)) * kdir g k (X a - X b) else 0) =
      if a < b then (V a - V b) * kdir g k (X a - X b) else 0 := by
    intro a b
    by_cases hab : a < b
    · simp only [hab, if_true, sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul,
        zero_mul, mul_ite, mul_zero]
      simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
    · simp [hab]
  have h1 : ∀ i, V i * ((N : ℝ)⁻¹ * ∑ a : Fin N, ∑ b : Fin N,
      (if a < b then ((if a = i then 1 else 0) - (if b = i then 1 else 0)) *
        kdir g k (X a - X b) else 0)) =
      (N : ℝ)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, V i * (if a < b then ((if a = i then 1 else 0) -
        (if b = i then 1 else 0)) * kdir g k (X a - X b) else 0) := fun i => by
    rw [Finset.mul_sum, Finset.mul_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => key a b

/-! ### Almost every line is collision-free (`d ≥ 2`) -/

theorem ae_coord_ne {i j : Fin N} (hij : i ≠ j) (m : Fin d) :
    ∀ᵐ X : Configuration d N, X i m ≠ X j m := by
  have hS : MeasurableSet {X : Configuration d N | X i m = X j m} :=
    measurableSet_eq_fun ((measurable_pi_apply m).comp (measurable_pi_apply i))
      ((measurable_pi_apply m).comp (measurable_pi_apply j))
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [← lintegral_indicator_one hS,
    lintegral_eq_lintegral_circle_line ((measurable_one.indicator hS)) i m]
  have : ∀ X : Configuration d N, ∫⁻ θ : UnitAddCircle,
      {X : Configuration d N | X i m = X j m}.indicator 1 (lineCfg X i m θ) = 0 := by
    intro X
    have hset : ∀ θ : UnitAddCircle,
        {X : Configuration d N | X i m = X j m}.indicator (1 : Configuration d N → ℝ≥0∞)
          (lineCfg X i m θ) = ({X j m} : Set UnitAddCircle).indicator 1 θ := by
      intro θ
      simp only [Set.indicator, Set.mem_setOf_eq, Set.mem_singleton_iff, lineCfg_apply_self,
        Pi.one_apply,
        Function.update_self, lineCfg_apply_ne X m θ (Ne.symm hij)]
    simp only [hset]
    rw [lintegral_indicator_one (measurableSet_singleton _)]
    exact measure_singleton _
  simp [this]

theorem ae_lineCollisionFree (hd : 2 ≤ d) (i : Fin N) (k : Fin d) :
    ∀ᵐ X : Configuration d N, LineCollisionFree X i k := by
  obtain ⟨m, hm⟩ : ∃ m : Fin d, m ≠ k := by
    by_cases hk : (k : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
  have h : ∀ᵐ X : Configuration d N, ∀ j : Fin N, j ≠ i → X i m ≠ X j m := by
    rw [ae_all_iff]; intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun X h => absurd hj h
    · exact (ae_coord_ne (Ne.symm hj) m).mono fun X hX _ => hX
  filter_upwards [h] with X hX j hj θ heq
  apply hX j hj
  have := congrFun heq m
  simpa [Function.update_of_ne hm] using this

end RieszPoincare.Providers.PlanarCount
