module

public import RieszPoincare.Providers.SmoothCase.MPBgIbp.PhiSum

@[expose] public section

set_option autoImplicit false

/-!
# Core of `BackgroundIBPStep` for fixed data

`bg_core`: for fixed `N, β, b_ℓ, f, j` with the derived bounds, the integrability conjunct
and `∑_Q E[h_Q²(∑_i ibpBody(x_i) + c_g β G_Q)] ≥ -C errMain - C(r²√(m_r E) + r J³)`, from
`cube_ibp` (identity), `phi_point` (the `Φ` part) and `test_sum` (test-derivative terms).
-/

open MeasureTheory Finset Real
open scoped ContDiff

namespace RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint.BgIbp

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
open RieszPoincare.Providers.SmoothCase.MiddleCore RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusIBP RieszPoincareDraft

variable {d : ℕ}

theorem bg_core {N j mexp : ℕ} {s a t L B β cg c₁ a₀ CA C₁ C₂ C₃ p Csh CSc : ℝ}
    (hd : 2 ≤ d) (hsd : s < (d : ℝ)) (hs : (d : ℝ) - 2 < s) (ha : 0 < a) (hs0 : 0 < s)
    (hst : s < t) (htd : t < (d : ℝ))
    (hps : p ≤ s + 1) (hpt : p ≤ t) (hL : 0 ≤ L) (hβ0 : 0 ≤ β) (hβB : β ≤ B) (hN : 1 ≤ N)
    {b b₂ b₃ : UnitAddTorus (Fin d) → ℝ} (hb : ContDiff ℝ ∞ (fun z => b (torusProj d z)))
    (hb₂ : ContDiff ℝ ∞ (fun z => b₂ (torusProj d z)))
    (hb₃ : ContDiff ℝ ∞ (fun z => b₃ (torusProj d z)))
    (hbL : ∀ p, ‖fderiv ℝ (fun z => b (torusProj d z)) p‖ ≤ 3 * L)
    (h₂L : ∀ p, ‖fderiv ℝ (fun z => b₂ (torusProj d z)) p‖ ≤ L)
    (h₃L : ∀ p, ‖fderiv ℝ (fun z => b₃ (torusProj d z)) p‖ ≤ L)
    (hA0 : 0 ≤ a₀ * (((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t)) * aJ d (2 + s - t) (locRad mexp j))
    (hAle : a₀ * (((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t)) * aJ d (2 + s - t) (locRad mexp j) ≤
      CA * (((2 : ℝ) ^ j)⁻¹) ^ 2) (hCA0 : 0 ≤ CA)
    (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂) (hC₃0 : 0 ≤ C₃)
    (hC₁ : ∀ z : EuclideanSpace ℝ (Fin d), z ≠ 0 → (∀ j, |z j| ≤ 1 / 2) →
      ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => RieszKernel d s a 0 (torusProj d y)) z‖ ≤
        C₁ * ‖z‖ ^ (-(s + 1)))
    (hC₂ : ∀ w z : EuclideanSpace ℝ (Fin d), z ≠ 0 → (∀ j, |z j| ≤ 1 / 2) →
      -(C₂ * (1 + ‖z‖ ^ (-s))) ≤
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => RieszKernel d s a 0 (torusProj d y)) z
        (gradient (fun z => b₂ (torusProj d z)) (w + z) - gradient (fun z => b₂ (torusProj d z)) w))
    (hC₃ : ∀ w z : EuclideanSpace ℝ (Fin d), z ≠ 0 → (∀ j, |z j| ≤ 1 / 2) →
      -(C₃ * ‖z‖ ^ (-p)) ≤
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => RieszKernel d s a 0 (torusProj d y)) z
        (gradient (fun z => b₃ (torusProj d z)) (w + z) - gradient (fun z => b₃ (torusProj d z)) w))
    (hc₁ : 0 < c₁) (hεr : c₁ * ((2 : ℝ) ^ j)⁻¹ / (1 + (j : ℝ)) ^ mexp ≤ ((2 : ℝ) ^ j)⁻¹)
    (hKr : ((2 : ℝ) ^ j)⁻¹ * (CA * (2 * C₂ + C₃ + 2 * Cchi d * C₁ * L)) ≤ cg)
    (hCsh0 : 0 ≤ Csh) (hsh : ∀ (c : UnitAddTorus (Fin d)) (X : Configuration d N),
      ∑ l, chiP d j c (X l) ≤ Csh * Lx d (((d : ℝ) + s) / 2) j X * mr N (((d : ℝ) + s) / 2) j)
    (hCSc0 : 0 ≤ CSc)
    (hshell : ∀ (X : Configuration d N) (i : Fin N),
      ∑ k, (if c₁ * ((2 : ℝ) ^ j)⁻¹ / (1 + (j : ℝ)) ^ mexp < pairRho X i k then
        pairRho X i k ^ (-(s + 1)) else 0) ≤
        CSc * Lx d (((d : ℝ) + s) / 2) j X * N * (((2 : ℝ) ^ j)⁻¹) ^ (((d : ℝ) + s) / 2) *
          (c₁ * ((2 : ℝ) ^ j)⁻¹ / (1 + (j : ℝ)) ^ mexp) ^ (-(s + 1)))
    {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N)
    (hf1 : ∫ X, f X ^ 2 ∂(smoothLaw d s a N β b) = 1) :
    (∀ κ' : Fin d → ℤ, Integrable (fun X => hQ d ((d + s) / 2) j κ' f X ^ 2 *
      (∑ i, ibpBodyAt d j κ' s t mexp a₀ b₂ b₃ (torusRep d (X i)) +
        cg * (β * closeGain d j (cellCenter d j κ') s t c₁ mexp X)))
      (smoothLaw d s a N β b)) ∧
    -((CPhi d s L C₁ CA Csh CSc c₁ + 4 * (CA * L) *
          (√Csh + 3 / 2 * MidTestCost.K1 d (((d : ℝ) + s) / 2))) *
        errMain d s B (2 + s - t) mexp N j +
      (CPhi d s L C₁ CA Csh CSc c₁ + 4 * (CA * L) *
          (√Csh + 3 / 2 * MidTestCost.K1 d (((d : ℝ) + s) / 2))) *
        ((((2 : ℝ) ^ j)⁻¹) ^ 2 * √(mr N ((d + s) / 2) j * energy f (smoothLaw d s a N β b)) +
          ((2 : ℝ) ^ j)⁻¹ * (1 + (j : ℝ)) ^ 3)) ≤
      ∑ κ' ∈ cellBox d j, ∫ X, hQ d ((d + s) / 2) j κ' f X ^ 2 *
        (∑ i, ibpBodyAt d j κ' s t mexp a₀ b₂ b₃ (torusRep d (X i)) +
          cg * (β * closeGain d j (cellCenter d j κ') s t c₁ mexp X))
        ∂(smoothLaw d s a N β b) := by
  have hd1 : 1 ≤ d := by omega
  have hr0 : (0 : ℝ) < ((2 : ℝ) ^ j)⁻¹ := by positivity
  have hrq : ((2 : ℝ) ^ j)⁻¹ * (2 : ℝ) ^ j = 1 := by field_simp
  have hu0 : (0 : ℝ) ≤ ((d : ℝ) + s) / 2 := by linarith
  obtain ⟨hq, hq0, -, hqm, Q, hqQ⟩ := expRef_facts hb
  have hP : IsFiniteMeasure (smoothLaw d s a N β b) :=
    isFiniteMeasure_canonicalLaw hd hs hsd ha hβ0 (fun x => (hq0 x).le) hqQ
  have hcube := fun κ' : Fin d → ℤ => cube_ibp (N := N) hd hs hsd ha hβ0 hb hb₂ hb₃ j
    (cellCenter d j κ') (2 + s - t) (locRad mexp j) (a₀ * (((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t)))
    cg (closeGain d j (cellCenter d j κ') s t c₁ mexp)
    (integrable_closeGain hd hs hsd ha hβ0 hb htd j (cellCenter d j κ') c₁ mexp)
    (hQ_mem_smoothCore (((d : ℝ) + s) / 2) j κ' hf)
  refine ⟨fun κ' => (hcube κ').1, ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ,
      A = a₀ * (((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t)) * aJ d (2 + s - t) (locRad mexp j) :=
    ⟨_, rfl⟩
  rw [← hA] at hA0 hAle
  have hsplit : ∑ κ' ∈ cellBox d j, ∫ X, hQ d ((d + s) / 2) j κ' f X ^ 2 *
      (∑ i, ibpBodyAt d j κ' s t mexp a₀ b₂ b₃ (torusRep d (X i)) +
        cg * (β * closeGain d j (cellCenter d j κ') s t c₁ mexp X)) ∂(smoothLaw d s a N β b) =
      ∑ κ' ∈ cellBox d j, (∫ X, hQ d ((d + s) / 2) j κ' f X ^ 2 *
          PhiF d j (cellCenter d j κ') s a t N β b b₂ b₃ A cg c₁ mexp X ∂(smoothLaw d s a N β b) -
        2 * ∫ X, hQ d ((d + s) / 2) j κ' f X *
          commonDeriv (bgField d j (cellCenter d j κ') A b₂) (hQ d ((d + s) / 2) j κ' f) X
            ∂(smoothLaw d s a N β b) -
        2 * ∫ X, hQ d ((d + s) / 2) j κ' f X *
          commonDeriv (bgField d j (cellCenter d j κ') A b₃) (hQ d ((d + s) / 2) j κ' f) X
            ∂(smoothLaw d s a N β b)) := by
    subst hA
    exact Finset.sum_congr rfl fun κ' _ => (hcube κ').2.2.2.2
  have hintΦ : ∀ κ' : Fin d → ℤ, Integrable (fun X => hQ d ((d + s) / 2) j κ' f X ^ 2 *
      PhiF d j (cellCenter d j κ') s a t N β b b₂ b₃ A cg c₁ mexp X) (smoothLaw d s a N β b) := by
    subst hA; exact fun κ' => (hcube κ').2.1
  have hint₂ : ∀ κ' : Fin d → ℤ, Integrable (fun X => hQ d ((d + s) / 2) j κ' f X *
      commonDeriv (bgField d j (cellCenter d j κ') A b₂) (hQ d ((d + s) / 2) j κ' f) X)
      (smoothLaw d s a N β b) := by
    subst hA; exact fun κ' => (hcube κ').2.2.1
  have hint₃ : ∀ κ' : Fin d → ℤ, Integrable (fun X => hQ d ((d + s) / 2) j κ' f X *
      commonDeriv (bgField d j (cellCenter d j κ') A b₃) (hQ d ((d + s) / 2) j κ' f) X)
      (smoothLaw d s a N β b) := by
    subst hA; exact fun κ' => (hcube κ').2.2.2.1
  clear hcube
  -- (1) the `Φ` part
  have iF2 : Integrable (fun X => f X ^ 2) (smoothLaw d s a N β b) :=
    integrable_sq_of_smoothCore hf _
  have hlow1 : -(CPhi d s L C₁ CA Csh CSc c₁ * errMain d s B (2 + s - t) mexp N j) ≤
      ∑ κ' ∈ cellBox d j, ∫ X, hQ d ((d + s) / 2) j κ' f X ^ 2 *
          PhiF d j (cellCenter d j κ') s a t N β b b₂ b₃ A cg c₁ mexp X
            ∂(smoothLaw d s a N β b) := by
    rw [← integral_finsetSum _ fun κ' _ => hintΦ κ']
    have iL : Integrable (fun X => -(f X ^ 2 *
        (CPhi d s L C₁ CA Csh CSc c₁ * errMain d s B (2 + s - t) mexp N j)))
        (smoothLaw d s a N β b) :=
      (iF2.mul_const (CPhi d s L C₁ CA Csh CSc c₁ * errMain d s B (2 + s - t) mexp N j)).neg
    have hmono := integral_mono_ae iL
      (integrable_finsetSum _ fun κ' _ => hintΦ κ') (by
        filter_upwards [ae_not_collision_canonical hd1 (RieszKernel d s a 0)
          (fun x => Real.exp (b x)) β] with X hX
        have := phi_point (B := B) hd1 hsd hs hs0 hst hps hpt hL hβ0 hβB hN hb hbL h₂L h₃L hA0
          hAle hCA0 hC₁0 hC₂0 hC₃0 hC₁ hC₂ hC₃ hc₁ hεr hKr hCsh0 hsh hCSc0 hshell f hX
        linarith)
    rw [integral_neg, integral_mul_const, hf1, one_mul] at hmono
    exact hmono
  -- (2) the test-derivative terms
  have hT : ∀ (bl : UnitAddTorus (Fin d) → ℝ),
      (∀ y, ‖fderiv ℝ (fun z => bl (torusProj d z)) y‖ ≤ L) →
      (∀ κ', Integrable (fun X => hQ d ((d + s) / 2) j κ' f X *
        commonDeriv (bgField d j (cellCenter d j κ') A bl) (hQ d ((d + s) / 2) j κ' f) X)
        (smoothLaw d s a N β b)) →
      ∑ κ' ∈ cellBox d j, |∫ X, hQ d ((d + s) / 2) j κ' f X *
        commonDeriv (bgField d j (cellCenter d j κ') A bl) (hQ d ((d + s) / 2) j κ' f) X
          ∂(smoothLaw d s a N β b)| ≤
        CA * L * (√Csh + 3 / 2 * MidTestCost.K1 d (((d : ℝ) + s) / 2)) *
          ((((2 : ℝ) ^ j)⁻¹) ^ 2 * √(mr N ((d + s) / 2) j * energy f (smoothLaw d s a N β b)) +
            ((2 : ℝ) ^ j)⁻¹ * (1 + (j : ℝ)) ^ 3) := by
    intro bl hbl hint
    have h := test_sum hu0 hN hCsh0 (K := A * L) (by positivity) hsh
      (fun κ' => bgField d j (cellCenter d j κ') A bl)
      (fun κ' x => norm_bgField_le j _ hA0 hbl x) hf (smoothLaw d s a N β b) hint
    rw [hf1] at h
    exact h.trans (test_scalar hA0 hAle hrq hr0 hL hCsh0 (mr_nonneg _ _ _)
      (integral_nonneg fun X => sq_nonneg _) (MidTestCost.K1_nonneg _ _) (by positivity))
  have hT₂ := hT b₂ h₂L hint₂
  have hT₃ := hT b₃ h₃L hint₃
  -- (3) combine
  have hB0 : 0 ≤ B := hβ0.trans hβB
  have hEM := errMain_nonneg (d := d) (s := s) (ξ := 2 + s - t) hB0 mexp N j
  have hK1 := MidTestCost.K1_nonneg d (((d : ℝ) + s) / 2)
  have hCP : 0 ≤ CPhi d s L C₁ CA Csh CSc c₁ := by unfold CPhi; positivity
  rw [hsplit, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  generalize ∑ κ' ∈ cellBox d j, ∫ X, hQ d ((d + s) / 2) j κ' f X ^ 2 *
      PhiF d j (cellCenter d j κ') s a t N β b b₂ b₃ A cg c₁ mexp X ∂(smoothLaw d s a N β b) = S₀
    at hlow1 ⊢
  have hI₂ := Finset.sum_le_sum fun κ' (_ : κ' ∈ cellBox d j) => le_abs_self (∫ X,
    hQ d ((d + s) / 2) j κ' f X *
      commonDeriv (bgField d j (cellCenter d j κ') A b₂) (hQ d ((d + s) / 2) j κ' f) X
        ∂(smoothLaw d s a N β b))
  have hI₃ := Finset.sum_le_sum fun κ' (_ : κ' ∈ cellBox d j) => le_abs_self (∫ X,
    hQ d ((d + s) / 2) j κ' f X *
      commonDeriv (bgField d j (cellCenter d j κ') A b₃) (hQ d ((d + s) / 2) j κ' f) X
        ∂(smoothLaw d s a N β b))
  have hTq : 0 ≤ ((2 : ℝ) ^ j)⁻¹ ^ 2 * √(mr N ((d + s) / 2) j * energy f (smoothLaw d s a N β b)) +
      ((2 : ℝ) ^ j)⁻¹ * (1 + (j : ℝ)) ^ 3 := by positivity
  generalize ((2 : ℝ) ^ j)⁻¹ ^ 2 * √(mr N ((d + s) / 2) j * energy f (smoothLaw d s a N β b)) +
      ((2 : ℝ) ^ j)⁻¹ * (1 + (j : ℝ)) ^ 3 = Tq at hT₂ hT₃ hTq ⊢
  generalize errMain d s B (2 + s - t) mexp N j = EM at hlow1 hEM ⊢
  have hX0 : 0 ≤ CA * L * (√Csh + 3 / 2 * MidTestCost.K1 d (((d : ℝ) + s) / 2)) := by positivity
  have p1 : 0 ≤ CA * L * (√Csh + 3 / 2 * MidTestCost.K1 d (((d : ℝ) + s) / 2)) * EM :=
    mul_nonneg hX0 hEM
  have p2 : 0 ≤ CPhi d s L C₁ CA Csh CSc c₁ * Tq := mul_nonneg hCP hTq
  linarith

end RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint.BgIbp
