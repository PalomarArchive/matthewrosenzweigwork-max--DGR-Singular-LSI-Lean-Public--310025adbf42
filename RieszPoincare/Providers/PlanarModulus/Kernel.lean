module

public import RieszPoincare.Providers.PlanarModulus.Velocity
public import RieszPoincare.Providers.TorusCrs.PeriodicRieszLocalExpansion
public import Tablet.PairEnergy

@[expose] public section

/-!
# Kernel input for the B.4 interaction bound (`eq:rough-pair-drift`, `ext:crs` replacement)

For the frozen periodic kernel `g = RieszKernel d s a 0`, lifted `g̃ = g ∘ torusProj`:
* `minImage w ∈ [-1/2, 1/2)^d`: the minimal-image lift of `w ∈ 𝕋^d`;
* `kDer u = ∂_k g̃ (u)`: the derivative in the ordering direction;
* `hasDerivAt_pairEnergy_line`: at a collision-free configuration, the own-coordinate derivative
  `∂_{t_i} H_N` (`partialEnergy`) is `N⁻¹ ∑_{a<b} D_i(a,b)` with
  `D_i(a,b) = ∂_k g̃(z_{ab})` if `a = i`, `-∂_k g̃(z_{ab})` if `b = i`, `0` otherwise,
  `z_{ab} = minImage (x_a - x_b)`;
* `kDer_near` (from `TorusCrs.periodicRiesz_localBounds`, the internal replacement of
  `ext:crs#periodic-riesz-local-expansion`): `|∂_k g̃(u) + c s |u|^{-s-2} u_k| ≤ C` for
  `0 < |u| < 1/2`, `c > 0`;
* `kDer_far`: `|∂_k g̃(u)| ≤ C_{r₀}` on `{u ∈ [-1/2,1/2]^d, |u| ≥ r₀}` (L5412–L5415).
-/

set_option autoImplicit false

open Finset MeasureTheory Set Filter
open scoped Topology ContDiff
open RieszPoincareDraft (torusProj)

namespace RieszPoincare.Providers.PlanarModulus

/-! ### Minimal-image lifts -/

section MinImage
variable {d : ℕ}

/-- Minimal-image lift of `w ∈ 𝕋^d`, coordinates in `[-1/2, 1/2)`. -/
noncomputable def minImage (w : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun m => (AddCircle.equivIco (1 : ℝ) (-1 / 2) (w m) : ℝ))

lemma minImage_apply (w : UnitAddTorus (Fin d)) (m : Fin d) :
    minImage w m = (AddCircle.equivIco (1 : ℝ) (-1 / 2) (w m) : ℝ) := rfl

lemma minImage_mem (w : UnitAddTorus (Fin d)) (m : Fin d) :
    -1 / 2 ≤ minImage w m ∧ minImage w m < 1 / 2 := by
  have h := (AddCircle.equivIco (1 : ℝ) (-1 / 2) (w m)).2
  refine ⟨h.1, ?_⟩
  rw [minImage_apply]
  exact lt_of_lt_of_eq h.2 (by norm_num)

lemma abs_minImage_le (w : UnitAddTorus (Fin d)) (m : Fin d) : |minImage w m| ≤ 1 / 2 := by
  have := minImage_mem w m
  rw [abs_le]; constructor <;> linarith

lemma coe_minImage (w : UnitAddTorus (Fin d)) (m : Fin d) :
    ((minImage w m : ℝ) : UnitAddCircle) = w m :=
  AddCircle.coe_equivIco

lemma torusProj_minImage (w : UnitAddTorus (Fin d)) : torusProj d (minImage w) = w := by
  funext m
  exact coe_minImage w m

lemma torusProj_add (x y : EuclideanSpace ℝ (Fin d)) :
    torusProj d (x + y) = torusProj d x + torusProj d y := by
  funext m
  simp [torusProj]

lemma minImage_ne_zero {w : UnitAddTorus (Fin d)} (hw : w ≠ 0) : minImage w ≠ 0 := by
  intro h
  apply hw
  rw [← torusProj_minImage w, h]
  funext m
  simp [torusProj]

lemma norm_minImage_component_le (w : UnitAddTorus (Fin d)) (m : Fin d) :
    |minImage w m| ≤ ‖minImage w‖ := by
  have := PiLp.norm_apply_le (minImage w) m
  simpa [Real.norm_eq_abs] using this

end MinImage

/-! ### The lifted kernel and its directional derivative -/

section Kernel
variable {d : ℕ}

/-- `g̃ = g ∘ torusProj`. -/
noncomputable def gLift (d : ℕ) (s a : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  RieszKernel d s a 0 (torusProj d y)

/-- `∂_k g̃ (u)`. -/
noncomputable def kDer (d : ℕ) (s a : ℝ) (k : Fin d) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ (gLift d s a) u (EuclideanSpace.single k 1)

/-- An open set avoiding the lattice and containing all nonzero minimal images. -/
def goodSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {z | 0 < ‖z‖ ∧ ∀ m, |z m| < 3 / 4}

lemma isOpen_goodSet : IsOpen (goodSet d) := by
  have h1 : IsOpen {z : EuclideanSpace ℝ (Fin d) | 0 < ‖z‖} :=
    isOpen_lt continuous_const continuous_norm
  have h2 : IsOpen {z : EuclideanSpace ℝ (Fin d) | ∀ m, |z m| < 3 / 4} := by
    have : {z : EuclideanSpace ℝ (Fin d) | ∀ m, |z m| < 3 / 4} =
        ⋂ m, {z : EuclideanSpace ℝ (Fin d) | |z m| < 3 / 4} := by
      ext z; simp
    rw [this]
    exact isOpen_iInter_of_finite fun m =>
      isOpen_lt ((continuous_apply m).comp (PiLp.continuous_ofLp 2 _)).abs continuous_const
  exact h1.inter h2

lemma goodSet_subset_offLattice :
    goodSet d ⊆ {y | ∀ n : Fin d → ℤ, y ≠ WithLp.toLp 2 (fun j => (n j : ℝ))} := by
  intro y hy n hyn
  have h0 : ∀ m, n m = 0 := by
    intro m
    have := hy.2 m
    rw [hyn] at this
    simp only [PiLp.toLp_apply] at this
    have h' : |((n m : ℤ) : ℝ)| < 1 := by linarith
    have : |n m| < 1 := by exact_mod_cast h'
    exact Int.abs_lt_one_iff.1 this
  have : y = 0 := by
    rw [hyn]; ext m; simp [h0 m]
  have := hy.1
  rw [‹y = 0›, norm_zero] at this
  exact lt_irrefl _ this

lemma contDiffOn_gLift {s a : ℝ} (hsd : s < (d : ℝ)) :
    ContDiffOn ℝ ∞ (gLift d s a) (goodSet d) :=
  (TorusCrs.periodicRiesz_smooth_offLattice d s a hsd).mono goodSet_subset_offLattice

lemma differentiableAt_gLift {s a : ℝ} (hsd : s < (d : ℝ)) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ goodSet d) : DifferentiableAt ℝ (gLift d s a) y :=
  ((contDiffOn_gLift hsd).contDiffAt (isOpen_goodSet.mem_nhds hy)).differentiableAt
    (by simp)

lemma minImage_mem_goodSet {w : UnitAddTorus (Fin d)} (hw : w ≠ 0) : minImage w ∈ goodSet d :=
  ⟨norm_pos_iff.2 (minImage_ne_zero hw), fun m => (abs_minImage_le w m).trans_lt (by norm_num)⟩

/-- Near field (from `TorusCrs.periodicRiesz_localBounds`). -/
theorem kDer_near (hd : 2 ≤ d) {s a : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    (k : Fin d) :
    ∃ c > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin d), 0 < ‖u‖ → ‖u‖ < 1 / 2 →
      |kDer d s a k u + c * s * ‖u‖ ^ (-s - 2) * u k| ≤ C := by
  obtain ⟨c, hc, C, hC, hb⟩ := TorusCrs.periodicRiesz_localBounds d hd s a hs hsd ha
  refine ⟨c, hc, C, hC, fun u hu0 hu => ?_⟩
  have h := (hb u hu0 hu).2.1
  set L := fderiv ℝ (fun z => RieszKernel d s a 0 (torusProj d z)) u +
    (c * s * ‖u‖ ^ (-s - 2)) • innerSL ℝ u
  have hle : ‖L (EuclideanSpace.single k 1)‖ ≤ ‖L‖ * ‖EuclideanSpace.single k (1 : ℝ)‖ :=
    L.le_opNorm _
  have hn : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by simp
  have hval : L (EuclideanSpace.single k 1) = kDer d s a k u + c * s * ‖u‖ ^ (-s - 2) * u k := by
    simp only [L, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, smul_eq_mul, kDer]
    simp only [RCLike.conj_to_real, one_mul]
    rfl
  rw [hval, hn, mul_one, Real.norm_eq_abs] at hle
  exact hle.trans h

/-- Far field: the derivative is bounded on `{u ∈ [-1/2,1/2]^d : ‖u‖ ≥ r₀}`. -/
theorem kDer_far {s a : ℝ} (hsd : s < (d : ℝ)) (k : Fin d) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin d), (∀ m, |u m| ≤ 1 / 2) → r₀ ≤ ‖u‖ →
      |kDer d s a k u| ≤ C := by
  set K : Set (EuclideanSpace ℝ (Fin d)) := {u | (∀ m, |u m| ≤ 1 / 2) ∧ r₀ ≤ ‖u‖}
  have hKsub : K ⊆ goodSet d := fun u hu =>
    ⟨hr₀.trans_le hu.2, fun m => (hu.1 m).trans_lt (by norm_num)⟩
  have hKb : K ⊆ Metric.closedBall 0 (Real.sqrt d) := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    calc ∑ m, ‖u m‖ ^ 2 ≤ ∑ _m : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [Real.norm_eq_abs, sq_abs]
          have := hu.1 m
          nlinarith [abs_nonneg (u m), sq_abs (u m)]
      _ = d := by simp
  have hKc : IsClosed K := by
    have h1 : IsClosed {u : EuclideanSpace ℝ (Fin d) | ∀ m, |u m| ≤ 1 / 2} := by
      have : {u : EuclideanSpace ℝ (Fin d) | ∀ m, |u m| ≤ 1 / 2} =
          ⋂ m, {u : EuclideanSpace ℝ (Fin d) | |u m| ≤ 1 / 2} := by ext u; simp
      rw [this]
      exact isClosed_iInter fun m =>
        isClosed_le ((continuous_apply m).comp (PiLp.continuous_ofLp 2 _)).abs continuous_const
    exact h1.inter (isClosed_le continuous_const continuous_norm)
  have hK : IsCompact K := (isCompact_closedBall _ _).of_isClosed_subset hKc hKb
  have hcont : ContinuousOn (fderiv ℝ (gLift d s a)) K :=
    ((contDiffOn_gLift hsd).continuousOn_fderiv_of_isOpen isOpen_goodSet (by simp)).mono hKsub
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, fun u hu1 hu2 => ?_⟩
  have h := hC u ⟨hu1, hu2⟩
  have hle := (fderiv ℝ (gLift d s a) u).le_opNorm (EuclideanSpace.single k (1 : ℝ))
  have hn : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by simp
  rw [hn, mul_one] at hle
  rw [← Real.norm_eq_abs]
  exact hle.trans (h.trans (le_max_left _ _))

end Kernel

/-! ### The own-coordinate derivative of the pair energy -/

section Line
variable {d N : ℕ}

lemma lineCfg_apply_ne (X : Configuration d N) {i j : Fin N} (k : Fin d) (t : ℝ) (h : j ≠ i) :
    lineCfg X i k t j = X j := by
  simp [lineCfg, Function.update_of_ne h]

lemma lineCfg_apply_self (X : Configuration d N) (i : Fin N) (k : Fin d) (t : ℝ) :
    lineCfg X i k t i = Function.update (X i) k (t : UnitAddCircle) := by
  simp [lineCfg]

/-- `x_i(t) - x_b = π(z_{ib} + (t - t_i) e_k)`. -/
lemma lineCfg_sub_right (X : Configuration d N) (i b : Fin N) (k : Fin d) (t : ℝ) :
    Function.update (X i) k (t : UnitAddCircle) - X b =
      torusProj d (minImage (X i - X b) + (t - coordT k X i) • EuclideanSpace.single k 1) := by
  funext m
  simp only [torusProj, Pi.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hm : m = k
  · subst hm
    simp only [Function.update_self, EuclideanSpace.single_apply, if_true, mul_one]
    rw [AddCircle.coe_add, AddCircle.coe_sub, coe_minImage, coe_coordT]
    simp only [Pi.sub_apply]
    abel
  · simp only [Function.update_of_ne hm, EuclideanSpace.single_apply, if_neg hm, mul_zero,
      add_zero]
    rw [coe_minImage]
    rfl

/-- `x_a - x_i(t) = π(z_{ai} - (t - t_i) e_k)`. -/
lemma lineCfg_sub_left (X : Configuration d N) (a i : Fin N) (k : Fin d) (t : ℝ) :
    X a - Function.update (X i) k (t : UnitAddCircle) =
      torusProj d (minImage (X a - X i) - (t - coordT k X i) • EuclideanSpace.single k 1) := by
  funext m
  simp only [torusProj, Pi.sub_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hm : m = k
  · subst hm
    simp only [Function.update_self, EuclideanSpace.single_apply, if_true, mul_one]
    rw [AddCircle.coe_sub, AddCircle.coe_sub, coe_minImage, coe_coordT]
    simp only [Pi.sub_apply]
    abel
  · simp only [Function.update_of_ne hm, EuclideanSpace.single_apply, if_neg hm, mul_zero,
      sub_zero]
    rw [coe_minImage]
    rfl

lemma hasDerivAt_gLift_line {s a : ℝ} (hsd : s < (d : ℝ)) (k : Fin d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ goodSet d) (τ σ : ℝ) :
    HasDerivAt (fun t => gLift d s a (u + (σ * (t - τ)) • EuclideanSpace.single k 1))
      (σ * kDer d s a k u) τ := by
  have hf : HasDerivAt (fun t : ℝ => u + (σ * (t - τ)) • EuclideanSpace.single k (1 : ℝ))
      (σ • EuclideanSpace.single k (1 : ℝ)) τ := by
    have h1 : HasDerivAt (fun t : ℝ => σ * (t - τ)) σ τ := by
      simpa using ((hasDerivAt_id τ).sub_const τ).const_mul σ
    exact (h1.smul_const (EuclideanSpace.single k (1 : ℝ))).const_add u
  have hg := (differentiableAt_gLift (a := a) hsd hu).hasFDerivAt
  have := hg.comp_hasDerivAt_of_eq τ hf (by simp)
  simpa [kDer, Function.comp_def, map_smul, smul_eq_mul] using this

/-- `∂_{t_i} H_N` along the line through `X` (L5065–L5076). -/
noncomputable def partialEnergy (g : UnitAddTorus (Fin d) → ℝ) (X : Configuration d N)
    (i : Fin N) (k : Fin d) : ℝ :=
  deriv (fun t => PairEnergy g (lineCfg X i k t)) (coordT k X i)

/-- The pair contribution `D_i(a,b)` to `∂_{t_i} H_N`. -/
noncomputable def pairD (s a : ℝ) (k : Fin d) (X : Configuration d N) (i x y : Fin N) : ℝ :=
  if x = i then kDer d s a k (minImage (X x - X y))
  else if y = i then -kDer d s a k (minImage (X x - X y)) else 0

theorem hasDerivAt_pairEnergy_line {s a : ℝ} (hsd : s < (d : ℝ))
    (X : Configuration d N) (hcf : ∀ x y, x ≠ y → X x ≠ X y) (i : Fin N) (k : Fin d) :
    HasDerivAt (fun t => PairEnergy (RieszKernel d s a 0) (lineCfg X i k t))
      ((N : ℝ)⁻¹ * ∑ x, ∑ y, if x < y then pairD s a k X i x y else 0) (coordT k X i) := by
  unfold PairEnergy
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => ?_)
  by_cases hxy : x < y
  · simp only [if_pos hxy]
    have hne : x ≠ y := hxy.ne
    unfold pairD
    by_cases hx : x = i
    · subst hx
      rw [if_pos rfl]
      have hy : y ≠ x := hne.symm
      have hfun : (fun t => RieszKernel d s a 0 (lineCfg X x k t x - lineCfg X x k t y)) =
          fun t => gLift d s a (minImage (X x - X y) +
            (1 * (t - coordT k X x)) • EuclideanSpace.single k 1) := by
        funext t
        rw [lineCfg_apply_self, lineCfg_apply_ne X k t hy, lineCfg_sub_right, one_mul]
        rfl
      rw [hfun]
      have := hasDerivAt_gLift_line (a := a) hsd k
        (minImage_mem_goodSet (sub_ne_zero.2 (hcf x y hne))) (coordT k X x) 1
      simpa using this
    · rw [if_neg hx]
      by_cases hy : y = i
      · subst hy
        rw [if_pos rfl]
        have hfun : (fun t => RieszKernel d s a 0 (lineCfg X y k t x - lineCfg X y k t y)) =
            fun t => gLift d s a (minImage (X x - X y) +
              (-1 * (t - coordT k X y)) • EuclideanSpace.single k 1) := by
          funext t
          rw [lineCfg_apply_self, lineCfg_apply_ne X k t hx, lineCfg_sub_left, neg_one_mul,
            neg_smul, ← sub_eq_add_neg]
          rfl
        rw [hfun]
        have := hasDerivAt_gLift_line (a := a) hsd k
          (minImage_mem_goodSet (sub_ne_zero.2 (hcf x y hne))) (coordT k X y) (-1)
        simpa using this
      · rw [if_neg hy]
        have hfun : (fun t => RieszKernel d s a 0 (lineCfg X i k t x - lineCfg X i k t y)) =
            fun _ => RieszKernel d s a 0 (X x - X y) := by
          funext t
          rw [lineCfg_apply_ne X k t hx, lineCfg_apply_ne X k t hy]
        rw [hfun]
        exact hasDerivAt_const _ _
  · simp only [if_neg hxy]
    exact hasDerivAt_const _ _

theorem partialEnergy_eq {s a : ℝ} (hsd : s < (d : ℝ))
    (X : Configuration d N) (hcf : ∀ x y, x ≠ y → X x ≠ X y) (i : Fin N) (k : Fin d) :
    partialEnergy (RieszKernel d s a 0) X i k =
      (N : ℝ)⁻¹ * ∑ x, ∑ y, if x < y then pairD s a k X i x y else 0 :=
  (hasDerivAt_pairEnergy_line hsd X hcf i k).deriv

lemma sum_V_pairD (V : Fin N → ℝ) (x y : Fin N) (hxy : x ≠ y) (K : ℝ) :
    ∑ i, V i * (if x = i then K else if y = i then -K else 0) = (V x - V y) * K := by
  have : ∀ i, V i * (if x = i then K else if y = i then -K else 0) =
      (if x = i then V i * K else 0) + (if y = i then V i * (-K) else 0) := by
    intro i
    by_cases h1 : x = i <;> by_cases h2 : y = i
    · exact absurd (h1.trans h2.symm) hxy
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

/-- `∑_i V_i ∂_{t_i} H_N = N⁻¹ ∑_{a<b} (V_a - V_b) ∂_k g̃(z_{ab})`. -/
theorem sum_mul_partialEnergy {s a : ℝ} (hsd : s < (d : ℝ))
    (X : Configuration d N) (hcf : ∀ x y, x ≠ y → X x ≠ X y) (k : Fin d) (V : Fin N → ℝ) :
    ∑ i, V i * partialEnergy (RieszKernel d s a 0) X i k =
      (N : ℝ)⁻¹ * ∑ x, ∑ y, if x < y then
        (V x - V y) * kDer d s a k (minImage (X x - X y)) else 0 := by
  set F : Fin N → Fin N → Fin N → ℝ := fun i x y => if x < y then pairD s a k X i x y else 0
  have key : ∀ x y, ∑ i, V i * F i x y =
      if x < y then (V x - V y) * kDer d s a k (minImage (X x - X y)) else 0 := by
    intro x y
    by_cases hxy : x < y
    · simp only [F, if_pos hxy]
      unfold pairD
      exact sum_V_pairD V x y hxy.ne _
    · simp [F, if_neg hxy]
  have e1 : ∀ i, V i * partialEnergy (RieszKernel d s a 0) X i k =
      (N : ℝ)⁻¹ * ∑ x, ∑ y, V i * F i x y := by
    intro i
    rw [partialEnergy_eq hsd X hcf i k,
      show ∀ c S : ℝ, V i * (c * S) = c * (V i * S) from fun c S => by ring, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
  simp_rw [e1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => key x y

end Line

end RieszPoincare.Providers.PlanarModulus
