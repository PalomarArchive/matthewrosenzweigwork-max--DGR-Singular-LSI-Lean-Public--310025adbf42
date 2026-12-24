module

public import RieszPoincare.Providers.SmoothCase.MicroDilute.Transport

@[expose] public section

set_option autoImplicit false

/-!
# The multiplier's logarithmic oscillation (`eq:microsum#apply-dilute`, L1478–L1483)

INTERNAL PROVIDER STATEMENT (no frozen counterpart).

> Given such data, the positions of all mobile labels range freely over `J_w`. The total
> logarithmic oscillation of their exterior and one-body multiplier is at most
> `C D (L_b ℓ + (D^{s+1}+D)/(Nℓ^s)) ≤ CΓ`.

`blockMult_osc`: on the lifted `J_w`-box (side `2ρ ≤ 1/2`), the block multiplier
`blockMult = e^{-βN⁻¹(dev + cross)} ∏_a e^{b(y_a)}` has
`log blockMult(y) - log blockMult(y') ≤ 2βN⁻¹ n² C_k + β n Φ + n · 3L · d · 2ρ`, where
`|g - c_{d,s}|·|^{-s}| ≤ C_k` on short differences (`kernel_sub_local_bounded`; the bounded
remainder of the internal kernel), `Φ` bounds the exterior-field oscillation
(`ExteriorFieldStmt`), and `b` is `3L`-Lipschitz on lifts.
-/

open MeasureTheory Finset
open RieszPoincare.Providers.TorusCrs RieszPoincare.Providers.PeriodicBulk
  RieszPoincare.Providers.PeriodicBulk.Assembly RieszPoincare.Providers.PeriodicBulk.Assembly3
  RieszPoincare.Providers.PeriodicBulk.Assembly5 RieszPoincare.Providers.BulkCube
  RieszPoincare.Providers.SmoothCase.MicroLevel

namespace RieszPoincare.Providers.SmoothCase.MicroDilute

variable {d N : ℕ}

lemma box_coord_diff {n : ℕ} {bv Lv : Fin d → ℝ} {y y' : EuclideanSpace ℝ (Fin n × Fin d)}
    (hy : y ∈ boxConfig bv Lv) (hy' : y' ∈ boxConfig bv Lv) (i j : Fin n) (a : Fin d) :
    |y (i, a) - y' (j, a)| ≤ Lv a := by
  have h1 := hy (i, a)
  have h2 := hy' (j, a)
  simp only [Set.mem_Icc] at h1 h2
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma abs_localPairDev_le {s a Ck : ℝ}
    (hCk : ∀ y : EuclideanSpace ℝ (Fin d), (∀ b, |y b| ≤ 1 - 1 / 2) →
      |RieszKernel d s a 0 (TorusLift d y) - localCoeff d s a * ‖y‖ ^ (-s)| ≤ Ck)
    (hCk0 : 0 ≤ Ck) {n : ℕ} (y : EuclideanSpace ℝ (Fin n × Fin d))
    (hy : ∀ i j b, |(particle y i - particle y j) b| ≤ 1 / 2) :
    |localPairDev (N := n) s a y| ≤ (n : ℝ) ^ 2 * Ck := by
  unfold localPairDev
  have hT : ∀ i j : Fin n, |(if i < j then (RieszKernel d s a 0
      (TorusLift d (particle y i - particle y j)) - localCoeff d s a *
        ‖particle y i - particle y j‖ ^ (-s)) else 0)| ≤ Ck := by
    intro i j
    split_ifs
    · exact hCk _ fun b => by linarith [hy i j b]
    · rw [abs_zero]; exact hCk0
  calc _ ≤ ∑ i : Fin n, |∑ j : Fin n, (if i < j then (RieszKernel d s a 0
        (TorusLift d (particle y i - particle y j)) - localCoeff d s a *
          ‖particle y i - particle y j‖ ^ (-s)) else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, Ck := Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hT i j)
    _ = (n : ℝ) ^ 2 * Ck := by simp; ring

lemma b_lift_sub_le {L : ℝ} (hL : 0 ≤ L) {b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ} {c₀' : ℝ}
    (hb : ∀ x, b x = b₁ x + b₂ x + b₃ x + c₀')
    (hL₁ : LipschitzWith L.toNNReal (b₁ ∘ RieszPoincareDraft.torusProj d))
    (hL₂ : LipschitzWith L.toNNReal (b₂ ∘ RieszPoincareDraft.torusProj d))
    (hL₃ : LipschitzWith L.toNNReal (b₃ ∘ RieszPoincareDraft.torusProj d))
    (v v' : EuclideanSpace ℝ (Fin d)) :
    b (TorusLift d v) - b (TorusLift d v') ≤ 3 * L * ‖v - v'‖ := by
  have hLc : ((L.toNNReal : NNReal) : ℝ) = L := Real.coe_toNNReal L hL
  have h1 := hL₁.dist_le_mul v v'
  have h2 := hL₂.dist_le_mul v v'
  have h3 := hL₃.dist_le_mul v v'
  rw [hLc, Real.dist_eq, dist_eq_norm] at h1 h2 h3
  have e : ∀ w : EuclideanSpace ℝ (Fin d), b (TorusLift d w) =
      (b₁ ∘ RieszPoincareDraft.torusProj d) w + (b₂ ∘ RieszPoincareDraft.torusProj d) w +
        (b₃ ∘ RieszPoincareDraft.torusProj d) w + c₀' := fun w => hb _
  rw [e, e]
  have := (abs_le.1 h1).2
  have := (abs_le.1 h2).2
  have := (abs_le.1 h3).2
  linarith

/-- **Log-oscillation of the block multiplier** on the lifted `J_w`-box. -/
theorem blockMult_osc {s a β L Ck Φ : ℝ} {b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ} {c₀' : ℝ}
    (hN : 0 < N) (hβ : 0 ≤ β) (hL : 0 ≤ L) (hb : ∀ x, b x = b₁ x + b₂ x + b₃ x + c₀')
    (hL₁ : LipschitzWith L.toNNReal (b₁ ∘ RieszPoincareDraft.torusProj d))
    (hL₂ : LipschitzWith L.toNNReal (b₂ ∘ RieszPoincareDraft.torusProj d))
    (hL₃ : LipschitzWith L.toNNReal (b₃ ∘ RieszPoincareDraft.torusProj d))
    (hCk : ∀ y : EuclideanSpace ℝ (Fin d), (∀ b, |y b| ≤ 1 - 1 / 2) →
      |RieszKernel d s a 0 (TorusLift d y) - localCoeff d s a * ‖y‖ ^ (-s)| ≤ Ck)
    (hCk0 : 0 ≤ Ck) (S : Finset (Fin N)) (X : Configuration d N) (c : UnitAddTorus (Fin d))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : 2 * ρ ≤ 1 / 2)
    (hcross : ∀ v v' : UnitAddTorus (Fin d), ‖v - c‖ ≤ ρ → ‖v' - c‖ ≤ ρ →
      (N : ℝ)⁻¹ * ∑ k ∈ Sᶜ, (RieszKernel d s a 0 (v - X k) - RieszKernel d s a 0 (v' - X k)) ≤ Φ)
    {y y' : EuclideanSpace ℝ (Fin S.card × Fin d)}
    (hy : y ∈ boxConfig (n := S.card) (fun a => cRep c a - ρ) (fun _ => 2 * ρ))
    (hy' : y' ∈ boxConfig (n := S.card) (fun a => cRep c a - ρ) (fun _ => 2 * ρ)) :
    blockMult s a β (fun x => Real.exp (b x)) S X y ≤
      Real.exp (2 * β * (N : ℝ)⁻¹ * (S.card : ℝ) ^ 2 * Ck + β * S.card * Φ +
        S.card * (3 * L * (d * (2 * ρ)))) * blockMult s a β (fun x => Real.exp (b x)) S X y' := by
  have hexp : ∀ z : EuclideanSpace ℝ (Fin S.card × Fin d),
      blockMult s a β (fun x => Real.exp (b x)) S X z =
        Real.exp (-(β * (N : ℝ)⁻¹ * (localPairDev (N := S.card) s a z +
          crossSum (RieszKernel d s a 0) S X z)) +
          ∑ i : Fin S.card, b (TorusLift d (particle z i))) := by
    intro z
    unfold blockMult
    rw [Real.exp_add, Real.exp_sum]
  rw [hexp y, hexp y', ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  -- the pair deviation
  have hpd : ∀ z ∈ boxConfig (n := S.card) (fun a => cRep c a - ρ) (fun _ => 2 * ρ),
      |localPairDev (N := S.card) s a z| ≤ (S.card : ℝ) ^ 2 * Ck := by
    intro z hz
    refine abs_localPairDev_le hCk hCk0 z fun i j b => ?_
    have := box_coord_diff hz hz i j b
    simp only [PiLp.sub_apply, particle_apply]
    linarith
  have hdev : localPairDev (N := S.card) s a y' - localPairDev (N := S.card) s a y ≤
      2 * ((S.card : ℝ) ^ 2 * Ck) := by
    have h1 := (abs_le.1 (hpd y hy)).1
    have h2 := (abs_le.1 (hpd y' hy')).2
    linarith
  -- the exterior field
  have hmemc : ∀ z ∈ boxConfig (n := S.card) (fun a => cRep c a - ρ) (fun _ => 2 * ρ), ∀ i,
      ‖TorusLift d (particle z i) - c‖ ≤ ρ := fun z hz i =>
    norm_sub_le_of_mem_cubeAt hρ0.le (torusLift_particle_mem_cubeAt c ρ hz i)
  have hcr : crossSum (RieszKernel d s a 0) S X y' - crossSum (RieszKernel d s a 0) S X y ≤
      S.card * (N * Φ) := by
    unfold crossSum
    rw [← Finset.sum_sub_distrib]
    calc _ = ∑ i : Fin S.card, (N : ℝ) * ((N : ℝ)⁻¹ * ∑ k ∈ Sᶜ,
          (RieszKernel d s a 0 (TorusLift d (particle y' i) - X k) -
            RieszKernel d s a 0 (TorusLift d (particle y i) - X k))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hN.ne'), one_mul,
            Finset.sum_sub_distrib]
      _ ≤ ∑ _i : Fin S.card, (N : ℝ) * Φ := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hcross _ _ (hmemc y' hy' i) (hmemc y hy i))
            (Nat.cast_nonneg N)
      _ = S.card * (N * Φ) := by simp
  -- the one-body factor
  have hbb : ∑ i : Fin S.card, b (TorusLift d (particle y i)) -
      ∑ i : Fin S.card, b (TorusLift d (particle y' i)) ≤ S.card * (3 * L * (d * (2 * ρ))) := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ _i : Fin S.card, 3 * L * (d * (2 * ρ)) := Finset.sum_le_sum fun i _ => by
          refine (b_lift_sub_le hL hb hL₁ hL₂ hL₃ _ _).trans ?_
          refine mul_le_mul_of_nonneg_left (norm_le_of_abs_le _ (by positivity) fun a => ?_)
            (by positivity)
          have := box_coord_diff hy hy' i i a
          simpa using this
      _ = S.card * (3 * L * (d * (2 * ρ))) := by simp
  have hβN : 0 ≤ β * (N : ℝ)⁻¹ := by positivity
  have h1 := mul_le_mul_of_nonneg_left hdev hβN
  have h2 := mul_le_mul_of_nonneg_left hcr hβN
  have e2 : β * (N : ℝ)⁻¹ * (S.card * (N * Φ)) = β * S.card * Φ := by
    field_simp
  rw [e2] at h2
  have e1 : β * (N : ℝ)⁻¹ * (2 * ((S.card : ℝ) ^ 2 * Ck)) = 2 * β * (N : ℝ)⁻¹ * (S.card : ℝ) ^ 2 * Ck := by
    ring
  rw [e1] at h1
  nlinarith

end RieszPoincare.Providers.SmoothCase.MicroDilute
