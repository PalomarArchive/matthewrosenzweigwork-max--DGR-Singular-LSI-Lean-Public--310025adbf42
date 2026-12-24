module

public import RieszPoincare.Providers.SmoothCase.MicroDilute.Euclid
public import RieszPoincare.Providers.SmoothCase.MicroDilute.FieldMain
public import RieszPoincare.Providers.PeriodicBulk.Assembly3.BlockTransport

@[expose] public section

set_option autoImplicit false

/-!
# Rescaling `J_w^S` to the unit box (`eq:microsum#apply-dilute`, L1484–L1486)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart).

> After rescaling to the unit cube, the internal kernel `w^s G(wy) = c_{d,s}|y|^{-s} + O(w^s)` ...

The mobile labels `S` range over `J_w = {‖· - c‖ ≤ ρ}` (`ρ = w/2`). With the lifted box
`b = ĉ - ρ`, side `2ρ`, and the affine chart `T Y = b + 2ρ Y` of the unit box:

* `mobileEvent_eq`: `mobileEvent S c ρ` is the lifted block box event (`cubeAt` = closed ball);
* `setIntegral_mobileEvent`: `∫_{J_w^S} Φ(X^{S←Y}) dY = (2ρ)^{|S| d} ∫_{[0,1]^{|S|×d}} Φ(blockLift(T Y)) dY`;
* `gibbsWeight_affine`: `W(blockLift(T Y)) = e^{-H_A(Y)} · blockMult(T Y) · outConst` with
  `A = β N⁻¹ c_{d,s} (2ρ)^{-s}` (the pure Riesz part of the internal kernel; the bounded remainder

  makes the kernel hypothesis of `lem:dilute` hold with `C₀ = 0`);
* `symm_blockLift_affine`, `gradient_blockLift_affine`: symmetry and chain rule for
  `F(Y) = f(blockLift(T Y))`.
-/

open MeasureTheory Finset
open RieszPoincare.Providers.TorusCrs RieszPoincare.Providers.PeriodicBulk
  RieszPoincare.Providers.PeriodicBulk.Assembly RieszPoincare.Providers.PeriodicBulk.Assembly3
  RieszPoincare.Providers.PeriodicBulk.Assembly5 RieszPoincare.Providers.BulkCube
  RieszPoincare.Providers.SmoothCase.MicroLevel RieszPoincare.Providers.Chamber
  RieszPoincare.Providers.SmoothCase.Micro

namespace RieszPoincare.Providers.SmoothCase.MicroDilute

variable {d N : ℕ}

lemma mem_cubeAt_iff {c x : UnitAddTorus (Fin d)} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    x ∈ cubeAt c ρ ↔ ‖x - c‖ ≤ ρ := by
  refine ⟨norm_sub_le_of_mem_cubeAt hρ, fun hx a => ?_⟩
  set v : UnitAddTorus (Fin d) := x - c with hv
  have hva := (abs_centeredRep_le v a).trans hx
  rw [abs_le] at hva
  refine ⟨cRep c a + centeredRep v a, ⟨by linarith, by linarith⟩, ?_⟩
  rw [AddCircle.coe_add, coe_cRep]
  have h2 : ((centeredRep v a : ℝ) : UnitAddCircle) = v a := by
    have := congrFun (torusLift_centeredRep v) a
    simpa [TorusLift] using this
  rw [h2]
  simp [v]

lemma mobileEvent_eq (S : Finset (Fin N)) (c : UnitAddTorus (Fin d)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    mobileEvent S c ρ = blockBoxEvent S (fun a => cRep c a - ρ) (fun _ => 2 * ρ) := by
  ext Y
  rw [mem_blockBoxEvent_cube]
  simp only [mobileEvent, Set.mem_setOf_eq, mem_cubeAt_iff hρ]

/-- The affine chart of the unit box onto the lifted `J_w`-box. -/
noncomputable abbrev chartT {n : ℕ} (c : UnitAddTorus (Fin d)) (ρ : ℝ)
    (Y : EuclideanSpace ℝ (Fin n × Fin d)) : EuclideanSpace ℝ (Fin n × Fin d) :=
  shiftVec (fun a => cRep c a - ρ) + (2 * ρ) • Y

lemma chartT_mem {n : ℕ} (c : UnitAddTorus (Fin d)) {ρ : ℝ} (hρ : 0 < ρ)
    {Y : EuclideanSpace ℝ (Fin n × Fin d)} (hY : Y ∈ box01 n d) :
    chartT c ρ Y ∈ boxConfig (n := n) (fun a => cRep c a - ρ) (fun _ => 2 * ρ) := by
  rw [mem_box_affine (by linarith : (0 : ℝ) < 2 * ρ)]
  have e : (fun _ : Fin d => 2 * ρ / (2 * ρ)) = fun _ => (1 : ℝ) :=
    funext fun _ => div_self (by positivity)
  rw [e]; exact hY

/-- **Transport of `J_w^S`-integrals to the unit box.** -/
theorem setIntegral_mobileEvent (S : Finset (Fin N)) (X : Configuration d N)
    (c : UnitAddTorus (Fin d)) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : 2 * ρ < 1)
    (Φ : Configuration d N → ℝ) (hΦ : Measurable Φ) :
    ∫ Y in mobileEvent S c ρ, Φ (blockMerge S X Y) =
      (2 * ρ) ^ Fintype.card (Fin S.card × Fin d) *
        ∫ Y in box01 S.card d, Φ (blockLift S X (chartT c ρ Y)) := by
  rw [mobileEvent_eq S c hρ.le, setIntegral_blockMerge_box S X (fun _ => hρ1) Φ hΦ,
    setIntegral_box_affine _ _ (by linarith : (0 : ℝ) < 2 * ρ)]
  have e : (fun _ : Fin d => 2 * ρ / (2 * ρ)) = fun _ => (1 : ℝ) :=
    funext fun _ => div_self (by positivity)
  rw [e]

/-- **Factorisation of the rescaled block weight.** -/
theorem gibbsWeight_affine {s a : ℝ}
    (hg : ∀ x, RieszKernel d s a 0 (-x) = RieszKernel d s a 0 x) (β : ℝ)
    (q : UnitAddTorus (Fin d) → ℝ) (S : Finset (Fin N)) (X : Configuration d N)
    (c : UnitAddTorus (Fin d)) {ρ : ℝ} (hρ : 0 < ρ) (Y : EuclideanSpace ℝ (Fin S.card × Fin d)) :
    GibbsWeight (RieszKernel d s a 0) q β (blockLift S X (chartT c ρ Y)) =
      Real.exp (-rieszInteraction (β * (N : ℝ)⁻¹ * localCoeff d s a * (2 * ρ) ^ (-s)) s Y) *
        (blockMult s a β q S X (chartT c ρ Y) * outConst s a β q S X) := by
  rw [gibbsWeight_blockLift hg, chartT, rieszInteraction_affine _ (by linarith : (0 : ℝ) < 2 * ρ)]
  ring

lemma particle_chartT_permP {n : ℕ} (c : UnitAddTorus (Fin d)) (ρ : ℝ)
    (σ : Equiv.Perm (Fin n)) (x : Fin n × Fin d → ℝ) (i : Fin n) :
    particle (chartT c ρ (WithLp.toLp 2 (permP σ x) : EuclideanSpace ℝ (Fin n × Fin d))) i =
      particle (chartT c ρ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n × Fin d))) (σ i) := by
  ext a
  simp [particle, shiftVec, permP]

/-- **Symmetry of the rescaled test.** -/
theorem symm_blockLift_affine {f : Configuration d N → ℝ}
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) (Z : Configuration d N), f (Z ∘ σ) = f Z)
    (S : Finset (Fin N)) (X : Configuration d N) (c : UnitAddTorus (Fin d)) (ρ : ℝ)
    (σ : Equiv.Perm (Fin S.card)) (x : Fin S.card × Fin d → ℝ) :
    f (blockLift S X (chartT c ρ (WithLp.toLp 2 (permP σ x)))) =
      f (blockLift S X (chartT c ρ (WithLp.toLp 2 x))) := by
  classical
  set σ' : Equiv.Perm (Fin N) := σ.extendDomain (blockEquiv S).symm with hσ'
  have key : blockLift S X (chartT c ρ (WithLp.toLp 2 (permP σ x))) =
      blockLift S X (chartT c ρ (WithLp.toLp 2 x)) ∘ σ' := by
    funext k
    by_cases hk : k ∈ S
    · obtain ⟨b, rfl⟩ : ∃ b, (((blockEquiv S).symm b : S) : Fin N) = k :=
        ⟨blockEquiv S ⟨k, hk⟩, by simp⟩
      rw [Function.comp_apply, hσ', Equiv.Perm.extendDomain_apply_image,
        blockLift_apply_symm, blockLift_apply_symm, particle_chartT_permP]
    · rw [Function.comp_apply, hσ', Equiv.Perm.extendDomain_apply_not_subtype _ _ hk,
        blockLift_apply_of_not_mem S X _ hk, blockLift_apply_of_not_mem S X _ hk]
  rw [key, hsym]

/-- **Chain rule for the rescaled test**: `|∇F(Y)|² = (2ρ)² ∑_{k∈S} |∇_k f|²`. -/
theorem gradient_blockLift_affine {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N)
    (S : Finset (Fin N)) (X : Configuration d N) (c : UnitAddTorus (Fin d)) {ρ : ℝ} (hρ : 0 < ρ)
    (Y : EuclideanSpace ℝ (Fin S.card × Fin d)) :
    ContDiff ℝ 1 (fun Y => f (blockLift S X (chartT c ρ Y))) ∧
    ‖gradient (fun Y => f (blockLift S X (chartT c ρ Y))) Y‖ ^ 2 =
      (2 * ρ) ^ 2 * ∑ k ∈ S, ∑ a : Fin d,
        (CoordinateGradient f (blockLift S X (chartT c ρ Y)) (k, a)) ^ 2 := by
  have h1 := (blockLift_gradient_sq hf S X (chartT c ρ Y))
  have hC : ContDiff ℝ 1 (fun y => f (blockLift S X y)) := h1.1
  refine ⟨hC.comp (contDiff_const.add (contDiff_id.const_smul _)), ?_⟩
  have h2 := norm_gradient_affine (fun a => cRep c a - ρ) (by linarith : (0 : ℝ) < 2 * ρ)
    (fun y => f (blockLift S X y)) hC Y
  rw [show (fun Y => f (blockLift S X (chartT c ρ Y))) =
      fun Z => f (blockLift S X (shiftVec (fun a => cRep c a - ρ) + (2 * ρ) • Z)) from rfl,
    h2, mul_pow, ← h1.2]

end RieszPoincare.Providers.SmoothCase.MicroDilute
