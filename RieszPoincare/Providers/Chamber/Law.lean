module

public import RieszPoincare.Providers.Chamber.Line

@[expose] public section

/-!
# The sorted law is the normalized chamber law (`lem:dilute#chamber-poincare`, L1344–L1346)

Sorting the first coordinates of a uniform point of the unit cube `[0,1]^(Fin n × Fin d)` (and
keeping the transverse coordinates in their slots) produces the normalized uniform law on the
ordered chamber `{x ∈ [0,1]^(n d) : x (1, j0) < ⋯ < x (n, j0)}`. The cube is, up to the null tie
set, the disjoint union of the `n!` permuted chambers, on each of which `sortMap` is a
volume-preserving coordinate permutation.
-/

set_option autoImplicit false

open MeasureTheory Function Set Filter Topology
open RieszPoincare.Providers.CubePoincare

namespace RieszPoincare.Providers.Chamber

variable {n d : ℕ} (j0 : Fin d)

/-- The unit cube in flat coordinates. -/
def cubeSet (n d : ℕ) : Set (Fin n × Fin d → ℝ) := univ.pi fun _ => I01

/-- The ordered chamber (first coordinate `j0`) inside the unit cube. -/
def chamberJ : Set (Fin n × Fin d → ℝ) :=
  {x | (∀ p, x p ∈ Icc (0 : ℝ) 1) ∧ StrictMono (firstCoords j0 x)}

/-- The permuted chamber `{t_{τ 1} < ⋯ < t_{τ n}}` inside the cube. -/
def permChamber (τ : Equiv.Perm (Fin n)) : Set (Fin n × Fin d → ℝ) :=
  {x | (∀ p, x p ∈ Icc (0 : ℝ) 1) ∧ StrictMono (firstCoords j0 x ∘ τ)}

lemma measurableSet_strictMono_firstCoords (τ : Equiv.Perm (Fin n)) :
    MeasurableSet {x : Fin n × Fin d → ℝ | StrictMono (firstCoords j0 x ∘ τ)} := by
  refine measurableSet_setOfPred.2 (Measurable.forall fun a => Measurable.forall fun b =>
    Measurable.imp measurable_const ?_)
  exact measurableSet_setOfPred.1 (measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _))

lemma measurableSet_cube_pred :
    MeasurableSet {x : Fin n × Fin d → ℝ | ∀ p, x p ∈ Icc (0 : ℝ) 1} := by
  have : {x : Fin n × Fin d → ℝ | ∀ p, x p ∈ Icc (0 : ℝ) 1} = cubeSet n d := by
    ext x; exact ⟨fun h p _ => h p, fun h p => h p (mem_univ _)⟩
  rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Icc

lemma measurableSet_permChamber (τ : Equiv.Perm (Fin n)) : MeasurableSet (permChamber j0 τ) :=
  (measurableSet_cube_pred (n := n) (d := d)).inter (measurableSet_strictMono_firstCoords j0 τ)

lemma measurableSet_chamberJ : MeasurableSet (chamberJ (n := n) j0) := by
  have := measurableSet_permChamber (n := n) j0 (Equiv.refl _)
  simpa [permChamber, chamberJ] using this

/-- The coordinate permutation `x ↦ x ∘ liftPerm τ` preserves volume. -/
lemma measurePreserving_comp_liftPerm (τ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n × Fin d → ℝ => x ∘ liftPerm j0 τ) volume volume := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin n × Fin d => ℝ) (liftPerm j0 τ).symm
  have heq : (fun x : Fin n × Fin d → ℝ => x ∘ liftPerm j0 τ) =
      MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin d => ℝ) (liftPerm j0 τ).symm := by
    funext x q
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n × Fin d => ℝ)
      (liftPerm j0 τ).symm x (liftPerm j0 τ q)
    simpa using this.symm
  rw [heq]; exact h

lemma preimage_chamberJ (τ : Equiv.Perm (Fin n)) :
    (fun x : Fin n × Fin d → ℝ => x ∘ liftPerm j0 τ) ⁻¹' chamberJ j0 = permChamber j0 τ := by
  ext x
  simp only [mem_preimage, chamberJ, permChamber, mem_ofPred_eq, firstCoords_comp_liftPerm]
  refine and_congr ⟨fun h p => ?_, fun h p => h _⟩ Iff.rfl
  simpa using h ((liftPerm j0 τ).symm p)

lemma sortMap_of_mem_permChamber {τ : Equiv.Perm (Fin n)} {x : Fin n × Fin d → ℝ}
    (hx : x ∈ permChamber j0 τ) : sortMap j0 x = x ∘ liftPerm j0 τ := by
  simp only [sortMap, sortPerm, sort_eq_of_strictMono hx.2]

/-- Ties between first coordinates are null. -/
lemma volume_tie {a b : Fin n} (hab : a ≠ b) :
    volume {x : Fin n × Fin d → ℝ | x (a, j0) = x (b, j0)} = 0 := by
  set ℓ : (Fin n × Fin d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin d => ℝ) (a, j0) -
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin d => ℝ) (b, j0)
  have hset : {x : Fin n × Fin d → ℝ | x (a, j0) = x (b, j0)} = (LinearMap.ker ℓ : Set _) := by
    ext x; simp [ℓ, sub_eq_zero]
  rw [hset]
  refine Measure.addHaar_submodule _ _ fun htop => ?_
  have hmem : (Pi.single (a, j0) 1 : Fin n × Fin d → ℝ) ∈ LinearMap.ker ℓ := by
    rw [htop]; trivial
  have hne : (a, j0) ≠ (b, j0) := fun h => hab (Prod.ext_iff.1 h).1
  simp [ℓ, hne.symm] at hmem

/-- The cube splits, up to a null set, into the disjoint permuted chambers. -/
lemma volume_inter_cube (A : Set (Fin n × Fin d → ℝ)) (hA : MeasurableSet A) :
    volume (A ∩ cubeSet n d) = ∑ τ : Equiv.Perm (Fin n), volume (A ∩ permChamber j0 τ) := by
  set N : Set (Fin n × Fin d → ℝ) :=
    ⋃ a : Fin n, ⋃ b : Fin n, ⋃ (_ : a ≠ b), {x | x (a, j0) = x (b, j0)} with hN
  have hN0 : volume N = 0 :=
    measure_iUnion_null fun a => measure_iUnion_null fun b => measure_iUnion_null fun hab =>
      volume_tie j0 hab
  have hdisj : Pairwise (Disjoint on fun τ : Equiv.Perm (Fin n) => A ∩ permChamber j0 τ) := by
    intro τ τ' hne
    refine Set.disjoint_left.2 fun x hx hx' => hne ?_
    rw [← sort_eq_of_strictMono hx.2.2, ← sort_eq_of_strictMono hx'.2.2]
  rw [← tsum_fintype (L := .unconditional _), ← measure_iUnion hdisj fun τ => hA.inter (measurableSet_permChamber j0 τ)]
  refine le_antisymm (measure_mono_ae ?_) (measure_mono ?_)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hxN hx
    change x ∈ A ∩ cubeSet n d at hx
    change x ∈ ⋃ τ, A ∩ permChamber j0 τ
    simp only [mem_iUnion]
    refine ⟨Tuple.sort (firstCoords j0 x), hx.1, fun p => hx.2 p (mem_univ _), ?_⟩
    refine (Tuple.monotone_sort _).strictMono_of_injective ?_
    refine Function.Injective.comp (fun a b hab => ?_) (Equiv.injective _)
    by_contra hne
    exact hxN (by simp only [hN, mem_iUnion]; exact ⟨a, b, hne, hab⟩)
  · refine iUnion_subset fun τ => ?_
    rintro x ⟨hxA, hxc, -⟩
    exact ⟨hxA, fun p _ => hxc p⟩

lemma volume_preimage_sortMap_inter_cube (B : Set (Fin n × Fin d → ℝ)) (hB : MeasurableSet B) :
    volume (sortMap j0 ⁻¹' B ∩ cubeSet n d) =
      (Fintype.card (Equiv.Perm (Fin n)) : ENNReal) * volume (B ∩ chamberJ j0) := by
  rw [volume_inter_cube j0 _ (hB.preimage (continuous_sortMap j0).measurable)]
  have h : ∀ τ : Equiv.Perm (Fin n), volume (sortMap j0 ⁻¹' B ∩ permChamber j0 τ) =
      volume (B ∩ chamberJ j0) := by
    intro τ
    have hset : sortMap j0 ⁻¹' B ∩ permChamber j0 τ =
        (fun x : Fin n × Fin d → ℝ => x ∘ liftPerm j0 τ) ⁻¹' (B ∩ chamberJ j0) := by
      rw [preimage_inter, preimage_chamberJ]
      ext x
      simp only [mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by rwa [← sortMap_of_mem_permChamber j0 h2], h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by rwa [sortMap_of_mem_permChamber j0 h2], h2⟩
    rw [hset]
    exact (measurePreserving_comp_liftPerm j0 τ).measure_preimage
      (hB.inter (measurableSet_chamberJ j0)).nullMeasurableSet
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma volume_cubeSet : volume (cubeSet n d) = 1 := by
  rw [cubeSet, volume_pi_pi]; simp

/-- The chamber has volume `1 / n!`. -/
lemma volume_chamberJ : volume (chamberJ (n := n) j0) = ((Nat.factorial n : ℕ) : ENNReal)⁻¹ := by
  have h := volume_preimage_sortMap_inter_cube (n := n) j0 univ MeasurableSet.univ
  rw [preimage_univ, univ_inter, univ_inter, volume_cubeSet, Fintype.card_perm,
    Fintype.card_fin] at h
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h.symm)

lemma map_cubeIncl :
    (Measure.pi fun _ : Fin n × Fin d => ν01).map cubeIncl = volume.restrict (cubeSet n d) := by
  have h1 : ν01.map Subtype.val = volume.restrict I01 :=
    map_comap_subtype_coe measurableSet_Icc volume
  have : SigmaFinite (ν01.map Subtype.val) := by rw [h1]; infer_instance
  have h2 := Measure.pi_map_pi (μ := fun _ : Fin n × Fin d => ν01) (f := fun _ => Subtype.val)
    (fun _ => measurable_subtype_coe.aemeasurable)
  change (Measure.pi fun _ : Fin n × Fin d => ν01).map (fun x i => Subtype.val (x i)) = _
  rw [h2, h1, cubeSet, volume_pi, Measure.restrict_pi_pi]

/-- **Sorted-law identity**: sorting the first coordinates of a uniform cube point gives the
normalized uniform law on the chamber. -/
theorem map_sortMap_cube :
    (volume.restrict (cubeSet n d)).map (sortMap j0) =
      (volume (chamberJ (n := n) j0))⁻¹ • volume.restrict (chamberJ j0) := by
  ext B hB
  rw [Measure.map_apply (continuous_sortMap j0).measurable hB, Measure.restrict_apply
    (hB.preimage (continuous_sortMap j0).measurable), volume_preimage_sortMap_inter_cube j0 B hB,
    Measure.smul_apply, Measure.restrict_apply hB, volume_chamberJ, inv_inv, Fintype.card_perm,
    Fintype.card_fin, smul_eq_mul]

end RieszPoincare.Providers.Chamber
