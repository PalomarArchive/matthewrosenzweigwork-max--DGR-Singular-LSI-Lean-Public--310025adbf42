import RieszPoincare.Providers.LD4.Steps
import RieszPoincare.Providers.LD4.CylIdentity
import RieszPoincare.Providers.EuclidLimFirst.FiniteN

set_option autoImplicit false

/-!
# LD4-F, part F2: empirical expansion of the tag-centred measure (E-65)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, L3887–L3899.

* `tagMeasure X` is the empirical probability of the shifted configuration
  `(xⱼ − x₁)ⱼ` (`tagMeasure_eq_empiricalProb`), so for every `ψ` and every `F`
  `∫ψ dμ̃ = N⁻¹∑ψ(xⱼ−x₁)` and `∬F d(μ̃⊗μ̃) = N⁻²∑ᵢ∑ⱼF(xᵢ−x₁, xⱼ−x₁)`.

* `inner_gradient_pair_tagField`: off collisions (or at `β = 0`),
  `⟨∇(PairInteraction s (s·b·β) 0), Y⟩ = β/(2N)∑ᵢ∑ⱼ q_v(xᵢ−x₁, xⱼ−x₁)` with
  `Yᵢ = v(xᵢ − x₁)` and `q_v(x,y) = ⟨v(x)−v(y), ∇g(x−y)⟩` (L3896–L3899).
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.LD4F

open RieszPoincare.Providers.BPFixed RieszPoincare.Providers.LD4
open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore RieszPoincare.EuclidLimFirst

variable {d N : ℕ}

/-- The shifted configuration `(xⱼ − x₁)ⱼ` (tag = label `0`). -/
noncomputable def tagShift (hN : 0 < N) (X : ParticleConfig d N) : ParticleConfig d N :=
  WithLp.toLp 2 fun ik : Fin N × Fin d => X ik - X (⟨0, hN⟩, ik.2)

theorem particlePosition_tagShift (hN : 0 < N) (X : ParticleConfig d N) (j : Fin N) :
    ParticlePosition (tagShift hN X) j = ParticlePosition X j - ParticlePosition X ⟨0, hN⟩ := by
  ext k; simp [tagShift, ParticlePosition]

theorem tagMeasure_eq_empiricalProb (hN : 0 < N) (X : ParticleConfig d N) :
    tagMeasure X = (empiricalProb (tagShift hN X) : Measure (OneParticle d)) := by
  unfold tagMeasure
  rw [dif_pos hN, empiricalProb_coe hN, Finset.smul_sum]
  simp only [particlePosition_tagShift]

/-- `∫ψ dμ̃ = N⁻¹∑ⱼψ(xⱼ − x₁)` for every `ψ`. -/
theorem integral_tagMeasure (hN : 0 < N) (X : ParticleConfig d N) (ψ : OneParticle d → ℝ) :
    ∫ x, ψ x ∂(tagMeasure X) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, ψ (ParticlePosition X j - ParticlePosition X ⟨0, hN⟩) := by
  rw [tagMeasure_eq_empiricalProb hN, integral_empirical hN]
  simp only [particlePosition_tagShift]

/-- `∬F d(μ̃⊗μ̃) = N⁻²∑ᵢ∑ⱼF(xᵢ−x₁, xⱼ−x₁)` for every `F`. -/
theorem integral_prod_tagMeasure (hN : 0 < N) (X : ParticleConfig d N)
    (F : OneParticle d × OneParticle d → ℝ) :
    ∫ p, F p ∂((tagMeasure X).prod (tagMeasure X)) =
      ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
        F (ParticlePosition X i - ParticlePosition X ⟨0, hN⟩,
          ParticlePosition X j - ParticlePosition X ⟨0, hN⟩) := by
  rw [tagMeasure_eq_empiricalProb hN, integral_prod_empirical hN]
  simp only [particlePosition_tagShift]

/-- **R4**: the two divergence carriers agree. -/
theorem divergence_eq_spatialDiv (v : OneParticle d → OneParticle d) :
    divergence v = spatialDiv v := by
  funext x
  rw [divergence_eq]
  rfl

/-- **The pair term in tagged form** (source L3896–L3899).  Off collisions (or at `β = 0`),
`⟨∇(β H_N), Y⟩ = β/(2N)∑ᵢ∑ⱼ q_v(xᵢ−x₁, xⱼ−x₁)`.

Copy-adaptation of the `hpair` block of `EuclidLimFirst.natCast_mul_Tfun`
(`RieszPoincare/Providers/EuclidLimFirst/FiniteN.lean`, sha256
`bea2c3aee22e49c2643316221fe12e50dae8c09aaf1decfd4a20a900edc8e0d7`, L195–L232).  Substitutions:
`commonField v` ↦ `tagField hN v` (`particlePosition_commonField'` ↦
`particlePosition_tagField`); the pair points `(xᵢ, xⱼ)` ↦ `(xᵢ−x₁, xⱼ−x₁)` with the extra
rewrite `(xᵢ−x₁)−(xⱼ−x₁) = xᵢ−xⱼ` (`sub_sub_sub_cancel_right`); coupling `β*b*s` ↦ `s*bds*β`. -/
theorem inner_gradient_pair_tagField (hN : 0 < N) {s bds β : ℝ} (hs : 0 < s) (hbds : 0 < bds)
    (v : OneParticle d → OneParticle d) {X : ParticleConfig d N}
    (hX : β = 0 ∨ X ∉ CollisionSet d N) :
    ⟪gradient (PairInteraction (N := N) s (s * bds * β) 0) X, tagField hN v X⟫ =
      β / (2 * N) * ∑ i : Fin N, ∑ j : Fin N,
        pairForce s bds v (ParticlePosition X i - ParticlePosition X ⟨0, hN⟩,
          ParticlePosition X j - ParticlePosition X ⟨0, hN⟩) := by
  set r : Fin N → OneParticle d := fun i => ParticlePosition X i - ParticlePosition X ⟨0, hN⟩
    with hr
  rcases hX with h | h
  · subst h
    have : PairInteraction (d := d) (N := N) s (s * bds * 0) 0 = fun _ => 0 := by
      funext Y; simp [PairInteraction]
    rw [this]; simp
  · rw [inner_gradient_pair_eq hs h]
    simp only [particlePosition_tagField]
    have hsym : ∀ i j : Fin N, pairForce s bds v (r i, r j) = pairForce s bds v (r j, r i) :=
      fun i j => (pairForce_symm s bds v _ _).symm
    have hdiag : ∑ i : Fin N, ∑ j : Fin N, pairForce s bds v (r i, r j) =
        ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then pairForce s bds v (r i, r j) else 0) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hS : ∑ i : Fin N, ∑ j : Fin N, (if i < j then pairForce s bds v (r i, r j) else 0) =
        bds * s * ∑ i : Fin N, ∑ j : Fin N, if i < j then
          -(‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s - 2) *
            ⟪ParticlePosition X i - ParticlePosition X j, v (r i) - v (r j)⟫) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i < j
      · have hne : r i ≠ r j := fun he => h ⟨i, j, hij, sub_left_injective he⟩
        have hrr : r i - r j = ParticlePosition X i - ParticlePosition X j :=
          sub_sub_sub_cancel_right _ _ _
        simp only [hij, if_true]
        rw [pairForce_of_ne s bds v hne, hrr,
          real_inner_comm (ParticlePosition X i - ParticlePosition X j)]
        ring
      · simp [hij]
    rw [hdiag, sum_ne_eq_two_mul_sum_lt _ hsym, hS]
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
    ring

end RieszPoincare.Providers.LD4F
