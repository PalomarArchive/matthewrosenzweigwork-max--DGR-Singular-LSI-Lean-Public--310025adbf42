module

/-
The block lift `EuclideanSpace ℝ (Fin |S| × Fin d) → Configuration d N` through `S ≃ Fin |S|`,
with the exterior labels frozen (App. A, L4835–L4856):

> Given `X_{S^c}`, write `μ` for the original Gibbs conditional restricted to `Q^S` ...
> `≤ C_{K,M} l^{d+2} E_μ[∑_{k ∈ S} |∇_k f|²]`.

INTERNAL PROVIDER STATEMENTS (no frozen counterpart). `n = S.card`, `(blockEquiv S) : S ≃ Fin n`.

* `blockInsert S X Z` (`Z : Configuration d n`) writes `Z` into the labels of `S`, keeping
  `X_{S^c}`; `blockMerge S X Y = blockInsert S X (blockRestrict S Y)`;
* `measurePreserving_blockRestrict`: `Y ↦ Y_S` pushes `m^{⊗N}` to `m^{⊗n}`; hence
  `lintegral_blockMerge_eq_insert`: `∫⁻ G(X^{S←Y}) dm^{⊗N}(Y) = ∫⁻ G(blockInsert S X Z) dm^{⊗n}(Z)`;
* `blockLift S X y = blockInsert S X (ConfigurationLift d n y)`, which equals
  `ConfigurationLift d N (blockEmbed S (liftSection X) y)` for an affine isometric embedding;
* `blockLift_gradient_sq` (chain rule): for `f ∈ SmoothCore d N`,
  `‖∇(f ∘ blockLift S X)(y)‖² = ∑_{k ∈ S} ∑_a (∇f)(blockLift S X y)_{k,a}²
   ≤ ‖CoordinateGradient f (blockLift S X y)‖²`, and `f ∘ blockLift S X` is `C¹`.
-/
public import RieszPoincare.Providers.PeriodicBulk.Assembly3.BlockDisint
public import RieszPoincare.Providers.PeriodicBulk.Assembly.Transport

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly3

open MeasureTheory Finset
open scoped ENNReal ContDiff

variable {d N : ℕ}

/-- The order-preserving enumeration `S ≃ Fin |S|` (inverse of `Finset.orderIsoOfFin`). -/
noncomputable def blockEquiv (S : Finset (Fin N)) : S ≃ Fin S.card :=
  (S.orderIsoOfFin rfl).symm.toEquiv

lemma blockEquiv_symm_lt_iff (S : Finset (Fin N)) (a b : Fin S.card) :
    ((blockEquiv S).symm a : Fin N) < (blockEquiv S).symm b ↔ a < b := by
  have : (blockEquiv S).symm = (S.orderIsoOfFin rfl).toEquiv := rfl
  rw [this]
  exact (S.orderIsoOfFin rfl).lt_iff_lt

/-- Write `Z` into the labels of `S` (through `S ≃ Fin |S|`), keeping `X` on `S^c`. -/
noncomputable def blockInsert (S : Finset (Fin N)) (X : Configuration d N) (Z : Configuration d S.card) :
    Configuration d N :=
  fun k => if h : k ∈ S then Z ((blockEquiv S) ⟨k, h⟩) else X k

/-- The labels of `Y` in `S`, as a configuration of `|S|` points. -/
noncomputable def blockRestrict (S : Finset (Fin N)) (Y : Configuration d N) : Configuration d S.card :=
  fun j => Y ((blockEquiv S).symm j)

lemma blockMerge_eq_blockInsert (S : Finset (Fin N)) (X Y : Configuration d N) :
    blockMerge S X Y = blockInsert S X (blockRestrict S Y) := by
  funext k
  unfold blockMerge blockInsert blockRestrict
  split_ifs with h
  · simp
  · rfl

lemma measurable_blockRestrict (S : Finset (Fin N)) :
    Measurable (blockRestrict (d := d) S) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

lemma measurable_blockInsert (S : Finset (Fin N)) (X : Configuration d N) :
    Measurable (blockInsert (d := d) S X) := by
  refine measurable_pi_lambda _ fun k => ?_
  unfold blockInsert
  by_cases h : k ∈ S
  · simp only [h, dif_pos]; exact measurable_pi_apply _
  · simp only [h, dif_neg, not_false_eq_true]; exact measurable_const

lemma prod_dite_mem_equivFin {M : Type*} [CommMonoid M] (S : Finset (Fin N)) (ψ : Fin S.card → M) :
    ∏ k : Fin N, (if h : k ∈ S then ψ ((blockEquiv S) ⟨k, h⟩) else 1) = ∏ j, ψ j := by
  classical
  calc ∏ k : Fin N, (if h : k ∈ S then ψ ((blockEquiv S) ⟨k, h⟩) else 1)
      = ∏ k ∈ S, (if h : k ∈ S then ψ ((blockEquiv S) ⟨k, h⟩) else 1) :=
        (Finset.prod_subset (subset_univ S) fun k _ hk => by simp [hk]).symm
    _ = ∏ x : S, (if h : (x : Fin N) ∈ S then ψ ((blockEquiv S) ⟨x, h⟩) else 1) :=
        (Finset.prod_coe_sort S _).symm
    _ = ∏ x : S, ψ ((blockEquiv S) x) := Fintype.prod_congr _ _ fun x => by simp [x.2]
    _ = ∏ j, ψ j := (blockEquiv S).prod_comp ψ

/-- `Y ↦ Y_S` pushes `m^{⊗N}` forward to `m^{⊗|S|}`. -/
theorem measurePreserving_blockRestrict (S : Finset (Fin N)) :
    MeasurePreserving (blockRestrict (d := d) S) volume volume := by
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  refine ⟨measurable_blockRestrict S, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_blockRestrict S) (MeasurableSet.univ_pi hs)]
  have hpre : blockRestrict (d := d) S ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun k : Fin N => if h : k ∈ S then s ((blockEquiv S) ⟨k, h⟩) else Set.univ) := by
    ext Y
    simp only [Set.mem_preimage, Set.mem_univ_pi, blockRestrict]
    constructor
    · intro hY k
      split_ifs with h
      · simpa using hY ((blockEquiv S) ⟨k, h⟩)
      · exact Set.mem_univ _
    · intro hY j
      have := hY ((blockEquiv S).symm j)
      rw [dif_pos ((blockEquiv S).symm j).2] at this
      simpa using this
  rw [hpre, show (volume : Measure (Configuration d N)) =
      Measure.pi fun _ : Fin N => (volume : Measure (UnitAddTorus (Fin d))) from rfl,
    Measure.pi_pi]
  rw [← prod_dite_mem_equivFin S (fun j => (volume : Measure (UnitAddTorus (Fin d))) (s j))]
  refine Fintype.prod_congr _ _ fun k => ?_
  split_ifs <;> simp [measure_univ]

/-- `∫⁻ G(X^{S←Y}) dm^{⊗N}(Y) = ∫⁻ G(blockInsert S X Z) dm^{⊗|S|}(Z)`. -/
theorem lintegral_blockMerge_eq_insert (S : Finset (Fin N)) (X : Configuration d N)
    (G : Configuration d N → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ Y, G (blockMerge S X Y) = ∫⁻ Z, G (blockInsert S X Z) := by
  simp_rw [blockMerge_eq_blockInsert]
  exact (measurePreserving_blockRestrict S).lintegral_comp (hG.comp (measurable_blockInsert S X))

/-- The Bochner form of `lintegral_blockMerge_eq_insert`. -/
theorem integral_blockMerge_eq_insert (S : Finset (Fin N)) (X : Configuration d N)
    (G : Configuration d N → ℝ) (hG : Measurable G) :
    ∫ Y, G (blockMerge S X Y) = ∫ Z, G (blockInsert S X Z) := by
  simp_rw [blockMerge_eq_blockInsert]
  have mp := measurePreserving_blockRestrict (d := d) S
  rw [← mp.map_eq]
  exact (integral_map mp.measurable.aemeasurable
    (hG.comp (measurable_blockInsert S X)).aestronglyMeasurable).symm

/-! ### The block lift and its chain rule -/

/-- The linear block embedding `ℝ^{|S|×d} → ℝ^{N×d}` (zero off `S`). -/
noncomputable def blockEmbedL (S : Finset (Fin N)) :
    EuclideanSpace ℝ (Fin S.card × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N × Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 fun p =>
        if h : p.1 ∈ S then y ((blockEquiv S) ⟨p.1, h⟩, p.2) else 0
      map_add' := fun y z => by
        ext p
        simp only [PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c y => by
        ext p
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

/-- The affine block embedding: `y` on `S`, `x₀` on `S^c`. -/
noncomputable def blockEmbed (S : Finset (Fin N)) (x₀ : EuclideanSpace ℝ (Fin N × Fin d))
    (y : EuclideanSpace ℝ (Fin S.card × Fin d)) : EuclideanSpace ℝ (Fin N × Fin d) :=
  WithLp.toLp 2 (fun p => if p.1 ∈ S then 0 else x₀ p) + blockEmbedL S y

lemma blockEmbed_apply (S : Finset (Fin N)) (x₀ : EuclideanSpace ℝ (Fin N × Fin d))
    (y : EuclideanSpace ℝ (Fin S.card × Fin d)) (p : Fin N × Fin d) :
    blockEmbed S x₀ y p = if h : p.1 ∈ S then y ((blockEquiv S) ⟨p.1, h⟩, p.2) else x₀ p := by
  simp only [blockEmbed, blockEmbedL, PiLp.add_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> simp

/-- The block lift `y ↦ X^{S ← lift y}`. -/
noncomputable def blockLift (S : Finset (Fin N)) (X : Configuration d N)
    (y : EuclideanSpace ℝ (Fin S.card × Fin d)) : Configuration d N :=
  blockInsert S X (ConfigurationLift d S.card y)

lemma blockLift_eq (S : Finset (Fin N)) (X : Configuration d N)
    (y : EuclideanSpace ℝ (Fin S.card × Fin d)) :
    blockLift S X y = ConfigurationLift d N (blockEmbed S (Assembly.liftSection X) y) := by
  funext k a
  simp only [blockLift, blockInsert, ConfigurationLift, blockEmbed_apply]
  split_ifs with h
  · rfl
  · have := congrFun (congrFun (Assembly.configurationLift_liftSection X) k) a
    simpa [ConfigurationLift] using this.symm

lemma blockEmbedL_single (S : Finset (Fin N)) (j : Fin S.card) (a : Fin d) :
    blockEmbedL (d := d) S (EuclideanSpace.single (j, a) 1) =
      EuclideanSpace.single (((blockEquiv S).symm j : Fin N), a) 1 := by
  ext ⟨k, b⟩
  simp only [blockEmbedL, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : k ∈ S
  · rw [dif_pos h, PiLp.single_apply, PiLp.single_apply]
    refine if_congr ?_ rfl rfl
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rw [← h1]
      simp
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      have : (⟨k, h⟩ : S) = (blockEquiv S).symm j := Subtype.ext h1
      rw [this, Equiv.apply_symm_apply]
  · rw [dif_neg h, PiLp.single_apply, if_neg]
    intro hk
    simp only [Prod.mk.injEq] at hk
    exact h (hk.1 ▸ ((blockEquiv S).symm j).2)

/-- **Chain rule for the block lift**: for `f ∈ SmoothCore d N`, `f ∘ blockLift S X` is `C¹` and
`‖∇(f ∘ blockLift S X)(y)‖² = ∑_{k ∈ S} ∑_a (CoordinateGradient f (blockLift S X y))_{k,a}²`. -/
theorem blockLift_gradient_sq {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N)
    (S : Finset (Fin N)) (X : Configuration d N) (y : EuclideanSpace ℝ (Fin S.card × Fin d)) :
    ContDiff ℝ 1 (fun y => f (blockLift S X y)) ∧
    ‖gradient (fun y => f (blockLift S X y)) y‖ ^ 2 =
      ∑ k ∈ S, ∑ a : Fin d, (CoordinateGradient f (blockLift S X y) (k, a)) ^ 2 := by
  classical
  set F : EuclideanSpace ℝ (Fin N × Fin d) → ℝ := fun z => f (ConfigurationLift d N z)
  have hF : ContDiff ℝ 1 F := (Assembly.smoothCore_lift hf).1
  set x₀ := Assembly.liftSection X
  set c : EuclideanSpace ℝ (Fin N × Fin d) := WithLp.toLp 2 (fun p => if p.1 ∈ S then 0 else x₀ p)
  have hEq : (fun y => f (blockLift S X y)) = fun y => F (c + blockEmbedL S y) := by
    funext y; simp only [blockLift_eq, F]; rfl
  have hA : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin S.card × Fin d) => c + blockEmbedL S y) :=
    contDiff_const.add (blockEmbedL S).contDiff
  refine ⟨by rw [hEq]; exact hF.comp hA, ?_⟩
  set z := c + blockEmbedL S y with hzdef
  have hD : HasFDerivAt (fun y => F (c + blockEmbedL S y))
      ((fderiv ℝ F z).comp (blockEmbedL S)) y := by
    have h1 := (hF.differentiable one_ne_zero z).hasFDerivAt
    exact h1.comp y ((blockEmbedL S).hasFDerivAt.const_add c)
  have hgrad : ∀ k a, CoordinateGradient f (blockLift S X y) (k, a) =
      fderiv ℝ F z (EuclideanSpace.single (k, a) 1) := by
    intro k a
    have hz : z = blockEmbed S x₀ y := rfl
    rw [blockLift_eq, hz]
    simp only [CoordinateGradient]
    change fderiv ℝ F (Assembly.liftSection (ConfigurationLift d N (blockEmbed S x₀ y)))
      (EuclideanSpace.single (k, a) 1) = _
    rw [Assembly.fderiv_lift_periodic]
  rw [hEq, RieszPoincare.Providers.CubePoincare.norm_gradient_sq, hD.fderiv,
    Fintype.sum_prod_type]
  simp_rw [hgrad]
  calc ∑ j, ∑ a, ((fderiv ℝ F z).comp (blockEmbedL S) (EuclideanSpace.single (j, a) 1)) ^ 2
      = ∑ j, ∑ a, (fderiv ℝ F z
          (EuclideanSpace.single (((blockEquiv S).symm j : Fin N), a) 1)) ^ 2 :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by
          rw [ContinuousLinearMap.comp_apply, blockEmbedL_single]
    _ = ∑ x : S, ∑ a, (fderiv ℝ F z (EuclideanSpace.single ((x : Fin N), a) 1)) ^ 2 :=
        (blockEquiv S).symm.sum_comp (fun x : S => ∑ a : Fin d,
          (fderiv ℝ F z (EuclideanSpace.single ((x : Fin N), a) 1)) ^ 2)
    _ = _ := Finset.sum_coe_sort S (fun k => ∑ a : Fin d,
          (fderiv ℝ F z (EuclideanSpace.single (k, a) 1)) ^ 2)

/-- The block gradient is dominated by the full gradient. -/
lemma blockGradient_le (f : Configuration d N → ℝ) (S : Finset (Fin N)) (Z : Configuration d N) :
    ∑ k ∈ S, ∑ a : Fin d, (CoordinateGradient f Z (k, a)) ^ 2 ≤ ‖CoordinateGradient f Z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S) fun k _ _ => ?_
  exact Finset.sum_nonneg fun a _ => sq_nonneg _

end RieszPoincare.Providers.PeriodicBulk.Assembly3
