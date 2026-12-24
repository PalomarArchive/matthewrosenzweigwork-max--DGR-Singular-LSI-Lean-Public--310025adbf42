module

/-
The torus kernel bound `G(z) ≤ C(1 + |z|^{-s})` on the whole torus (App. A, L4358–L4361):

> We use that `G ∈ L¹(m)`, ... and that near zero it differs from a positive multiple of
> `|z|^{-s}` by a bounded function. In particular `G(z) ≤ C(1 + |z|^{-s})`.

INTERNAL PROVIDER STATEMENT (no frozen counterpart). `|z|` is the sup-norm `‖z‖` of
`UnitAddTorus (Fin d)` (distance to the nearest lattice point in each coordinate); it is at most
the Euclidean distance of the centred representative, so the bound in the sup-norm is the stronger
form. Proof: the centred representative `y ∈ [-1/2, 1/2)^d` of `z` satisfies `‖z‖ ≤ ‖y‖`;
`kernel_sub_local_bounded` (with `δ = 1/2`) bounds `g(z) - c_{d,s}‖y‖^{-s}`, and
`rieszKernel_lower` bounds `g` below. The bound is stated for `|g|`.
-/
public import RieszPoincare.Providers.PeriodicBulk.Assembly.KernelBridge

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly3

open MeasureTheory
open RieszPoincare.Providers.TorusCrs RieszPoincare.Providers.PeriodicBulk.Assembly

variable {d : ℕ}

/-- The centred representative `y ∈ [-1/2, 1/2)^d` of `z ∈ 𝕋^d`. -/
noncomputable def centeredRep (z : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun a => (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) (z a) : ℝ)

lemma centeredRep_abs_le (z : UnitAddTorus (Fin d)) (a : Fin d) : |centeredRep z a| ≤ 1 / 2 := by
  have h := (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) (z a)).2
  simp only [Set.mem_Ico] at h
  simp only [centeredRep]
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

lemma torusLift_centeredRep (z : UnitAddTorus (Fin d)) : TorusLift d (centeredRep z) = z := by
  funext a
  simp [TorusLift, centeredRep]

lemma norm_le_norm_centeredRep (z : UnitAddTorus (Fin d)) : ‖z‖ ≤ ‖centeredRep z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_
  have h1 : ‖z a‖ = |centeredRep z a| := by
    conv_lhs => rw [← torusLift_centeredRep z]
    simp only [TorusLift]
    rw [AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero]
    simpa using centeredRep_abs_le z a
  rw [h1, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le _ a

/-- **Torus kernel bound** (L4358–L4361): `|g(z)| ≤ C (1 + ‖z‖^{-s})` on the whole torus, with
`‖·‖` the sup-norm of `𝕋^d`. -/
theorem rieszKernel_abs_le (hd : 2 ≤ d) {s κ : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ))
    (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : UnitAddTorus (Fin d),
      |RieszKernel d s κ 0 z| ≤ C * (1 + ‖z‖ ^ (-s)) := by
  obtain ⟨C1, hC1, hC1b⟩ := kernel_sub_local_bounded d s κ hs hsd (δ := 1 / 2) (by norm_num)
  obtain ⟨c0, hc0, hlow⟩ := rieszKernel_lower hd κ hs.le hsd hκ
  have hcs := localCoeff_pos d s κ hs hsd hκ
  refine ⟨c0 + C1 + localCoeff d s κ, by positivity, fun z => ?_⟩
  have hp : 0 ≤ ‖z‖ ^ (-s) := Real.rpow_nonneg (norm_nonneg _) _
  rcases (norm_nonneg z).eq_or_lt with h0 | hpos
  · have hz : z = 0 := norm_eq_zero.1 h0.symm
    rw [hz, rieszKernel_zero, abs_zero]
    positivity
  set y := centeredRep z
  have hy : ∀ a, |y a| ≤ 1 - 1 / 2 := fun a => by
    have := centeredRep_abs_le z a; linarith
  have hb := hC1b y hy
  rw [torusLift_centeredRep] at hb
  have hyz : ‖y‖ ^ (-s) ≤ ‖z‖ ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos hpos (norm_le_norm_centeredRep z) (by linarith)
  have hup : RieszKernel d s κ 0 z ≤ C1 + localCoeff d s κ * ‖z‖ ^ (-s) := by
    have := (abs_le.1 hb).2
    nlinarith [mul_le_mul_of_nonneg_left hyz hcs.le]
  rw [abs_le]
  constructor
  · nlinarith [hlow z, mul_nonneg (add_nonneg (add_nonneg hc0 hC1) hcs.le) hp]
  · nlinarith [mul_nonneg hc0 hp, mul_nonneg hC1 hp]

end RieszPoincare.Providers.PeriodicBulk.Assembly3
