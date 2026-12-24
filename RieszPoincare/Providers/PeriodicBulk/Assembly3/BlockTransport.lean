module

/-
The block Poincaré inequality on the torus (App. A, L4835–L4856): transport of `block_poincare`
from the lifted block box `Q^S ⊆ ℝ^{|S|×d}` to the configurations `X^{S←Y}`, `Y_S ∈ lift(Q)^S`.

INTERNAL PROVIDER STATEMENTS (no frozen counterpart).

* `setIntegral_blockMerge_box`: for a box `Q = ∏_a [b_a, b_a + L_a]` with sides `< 1`,
  `∫_{Y_S ∈ lift(Q^S)} G(X^{S←Y}) dm^{⊗N}(Y) = ∫_{Q^S} G(blockLift S X y) dy`;
* `block_poincare_torus`: with `E = {Y : Y_S ∈ lift(Q^S)}` and the Gibbs weight `W`,
  `∫_E (f(X^{S←Y}) - m_f)² W(X^{S←Y}) dY ≤ C l² ∫_E ∑_{k∈S} |∇_k f(X^{S←Y})|² W(X^{S←Y}) dY`,
  `m_f = ∫_E f W / ∫_E W` (the unnormalised form of `Var_μ f ≤ C l² E_μ[∑_{k∈S}|∇_k f|²]` for
  the block conditional `μ` restricted to `Q^S`).
-/
public import RieszPoincare.Providers.PeriodicBulk.Assembly3.BlockPoincare

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly3

open MeasureTheory Finset
open RieszPoincare.Providers.BulkCube RieszPoincare.Providers.TorusCrs
open RieszPoincare.Providers.PeriodicBulk.Assembly

variable {d N : ℕ}

/-- The block event `{Y : Y_S ∈ lift(Q)^S}` for the box `Q = ∏_a [b_a, b_a + L_a]`. -/
def blockBoxEvent (S : Finset (Fin N)) (b L : Fin d → ℝ) : Set (Configuration d N) :=
  blockRestrict S ⁻¹' liftImage (N := S.card) (fun p => b p.2) (fun p => L p.2)

lemma measurableSet_blockBoxEvent (S : Finset (Fin N)) (b L : Fin d → ℝ) :
    MeasurableSet (blockBoxEvent (d := d) S b L) :=
  (measurableSet_liftImage _ _).preimage (measurable_blockRestrict S)

/-- **Transport of block integrals.** -/
theorem setIntegral_blockMerge_box (S : Finset (Fin N)) (X : Configuration d N)
    {b L : Fin d → ℝ} (hL : ∀ a, L a < 1) (G : Configuration d N → ℝ) (hG : Measurable G) :
    ∫ Y in blockBoxEvent S b L, G (blockMerge S X Y) =
      ∫ y in boxConfig (n := S.card) b L, G (blockLift S X y) := by
  set E := liftImage (N := S.card) (d := d) (fun p => b p.2) (fun p => L p.2)
  have hE : MeasurableSet E := measurableSet_liftImage _ _
  have mp := measurePreserving_blockRestrict (d := d) S
  have hGi : Measurable fun Z => G (blockInsert S X Z) := hG.comp (measurable_blockInsert S X)
  rw [← integral_indicator (measurableSet_blockBoxEvent S b L)]
  have hcomp : (blockBoxEvent S b L).indicator (fun Y => G (blockMerge S X Y)) =
      fun Y => E.indicator (fun Z => G (blockInsert S X Z)) (blockRestrict S Y) := by
    funext Y
    simp only [blockBoxEvent, Set.indicator, Set.mem_preimage, blockMerge_eq_blockInsert]
    rfl
  rw [hcomp, ← integral_map mp.measurable.aemeasurable
    (hGi.indicator hE).aestronglyMeasurable, mp.map_eq, integral_indicator hE]
  exact (setIntegral_lift_box (fun p => hL p.2) (fun Z => G (blockInsert S X Z))
    hGi.aestronglyMeasurable).symm

lemma measurable_coordinateGradient_apply {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N)
    (p : Fin N × Fin d) : Measurable fun Z => CoordinateGradient f Z p := by
  have hF : ContDiff ℝ 1 (fun z => f (ConfigurationLift d N z)) := (smoothCore_lift hf).1
  have hc : Continuous fun z => fderiv ℝ (fun z => f (ConfigurationLift d N z)) z
      (EuclideanSpace.single p 1) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact hc.measurable.comp measurable_liftSection

/-- **Block Poincaré inequality on the torus** (L4835–L4856). -/
theorem block_poincare_torus (hd : 2 ≤ d) {s κ : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ))
    (hκ : 0 < κ) (n₀ : ℕ) (B ql qh D Γ : ℝ) (hql : 0 < ql) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ q : UnitAddTorus (Fin d) → ℝ, Measurable q → (∀ x, ql ≤ q x ∧ q x ≤ qh) →
      ∀ S : Finset (Fin N), S.card ≤ n₀ → ∀ X : Configuration d N,
      ∀ l : ℝ, 0 < l → l ≤ 1 / 2 → ∀ b L : Fin d → ℝ, (∀ a, l / 2 ≤ L a ∧ L a ≤ l) →
      β * (N : ℝ)⁻¹ * localCoeff d s κ * l ^ (-s) ≤ D →
      (∀ y ∈ boxConfig (n := S.card) b L,
        |β * (N : ℝ)⁻¹ * crossSum (RieszKernel d s κ 0) S X y| ≤ Γ) →
      ∀ f ∈ SmoothCore d N,
        ∫ Y in blockBoxEvent S b L, (f (blockMerge S X Y) -
            (∫ Y' in blockBoxEvent S b L, f (blockMerge S X Y') *
              GibbsWeight (RieszKernel d s κ 0) q β (blockMerge S X Y')) /
            ∫ Y' in blockBoxEvent S b L,
              GibbsWeight (RieszKernel d s κ 0) q β (blockMerge S X Y')) ^ 2 *
            GibbsWeight (RieszKernel d s κ 0) q β (blockMerge S X Y) ≤
          C * l ^ 2 * ∫ Y in blockBoxEvent S b L,
            (∑ k ∈ S, ∑ a : Fin d, (CoordinateGradient f (blockMerge S X Y) (k, a)) ^ 2) *
              GibbsWeight (RieszKernel d s κ 0) q β (blockMerge S X Y) := by
  obtain ⟨C, hC0, hC⟩ := block_poincare hd hs hsd hκ n₀ B ql qh D Γ hql
  refine ⟨C, hC0, ?_⟩
  intro N hN β hβ0 hβB q hqm hqb S hS X l hl hl2 b L hL hAD hΓ f hf
  have hL1 : ∀ a, L a < 1 := fun a => by linarith [(hL a).2]
  have hgm := measurable_rieszKernel hd κ hs.le hsd hκ
  have hWm : Measurable (GibbsWeight (N := N) (RieszKernel d s κ 0) q β) :=
    RieszPoincare.Providers.TorusKernel.gibbsWeight_measurable _ q hgm hqm β
  have hfm : Measurable f := (smoothCore_lift hf).2.1
  have hgr : Measurable fun Z : Configuration d N =>
      ∑ k ∈ S, ∑ a : Fin d, (CoordinateGradient f Z (k, a)) ^ 2 :=
    Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun a _ =>
      (measurable_coordinateGradient_apply hf (k, a)).pow_const 2
  rw [setIntegral_blockMerge_box S X hL1
      (fun Z => f Z * GibbsWeight (RieszKernel d s κ 0) q β Z) (hfm.mul hWm),
    setIntegral_blockMerge_box S X hL1 (fun Z => GibbsWeight (RieszKernel d s κ 0) q β Z) hWm]
  set μf := (∫ y in boxConfig (n := S.card) b L, f (blockLift S X y) *
      GibbsWeight (RieszKernel d s κ 0) q β (blockLift S X y)) /
    ∫ y in boxConfig (n := S.card) b L, GibbsWeight (RieszKernel d s κ 0) q β (blockLift S X y)
  rw [setIntegral_blockMerge_box S X hL1 (fun Z => (f Z - μf) ^ 2 *
      GibbsWeight (RieszKernel d s κ 0) q β Z) (((hfm.sub measurable_const).pow_const 2).mul hWm),
    setIntegral_blockMerge_box S X hL1 (fun Z => (∑ k ∈ S, ∑ a : Fin d,
      (CoordinateGradient f Z (k, a)) ^ 2) * GibbsWeight (RieszKernel d s κ 0) q β Z)
      (hgr.mul hWm)]
  exact hC N hN β hβ0 hβB q hqm hqb S hS X l hl hl2 b L hL hAD hΓ f hf

end RieszPoincare.Providers.PeriodicBulk.Assembly3
