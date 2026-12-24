module

public import RieszPoincare.Providers.PlanarCount.DirBins
public import RieszPoincare.Providers.PlanarMain.Interfaces
public import RieszPoincare.Providers.Misc.CanonicalLawProb

@[expose] public section

/-!
# `lm:count` in the smoothed directional case (App. B.3): `CountDirectionalSmoothStmt`

Assembly of `eq:rough-count` (L5183–L5256): summing the line integration by parts over the
particles, the divergence lower bound (`eq:rough-a-occupation`) and the pair-drift lower bound
(`eq:rough-drift-lower`) give, with `r = 1/J`, `λ = η log J`, `Z = ∫ w`,
`e^{-L} r^{η-1} Z E_P[f² (n_* - 1/η)_+] ≤ C_L N Z + 6 e^L √N ∫ w |f| |∇f|`,
and Cauchy–Schwarz under `P` concludes with `C = e^L max(C_L, 6 e^L)`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Finset
open scoped ENNReal ContDiff Topology
open RieszPoincare.Providers.Planar (binIndex)

namespace RieszPoincare.Providers.PlanarCount

variable {d N : ℕ}

lemma measurable_binMax (J : ℕ) (k₀ : Fin d) :
    Measurable fun X : Configuration d N =>
      (RieszPoincare.Providers.PlanarMain.binMax J k₀ X : ℝ) := by
  have : (fun X : Configuration d N => (RieszPoincare.Providers.PlanarMain.binMax J k₀ X : ℝ)) =
      (fun b : Fin N → ℤ => ((((Finset.range J).sup fun ℓ =>
        (Finset.univ.filter fun i => b i = (ℓ : ℤ)).card) : ℕ) : ℝ)) ∘
        (fun X i => RieszPoincare.Providers.PlanarMain.binIdx J (X i k₀)) := rfl
  rw [this]
  refine (measurable_of_countable _).comp (measurable_pi_lambda _ fun i => ?_)
  unfold RieszPoincare.Providers.PlanarMain.binIdx
  exact Int.measurable_floor.comp (measurable_const.mul (measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp
      ((measurable_pi_apply k₀).comp (measurable_pi_apply i)))))

lemma binMax_le (J : ℕ) (k₀ : Fin d) (X : Configuration d N) :
    RieszPoincare.Providers.PlanarMain.binMax J k₀ X ≤ N := by
  unfold RieszPoincare.Providers.PlanarMain.binMax RieszPoincare.Providers.PlanarMain.binCount
  refine Finset.sup_le fun ℓ _ => ?_
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The occupation term `(n_* - 1/η)_+` is bounded and measurable. -/
lemma bdd_maxBin (J : ℕ) (k₀ : Fin d) {η : ℝ} (hη : 0 < η) :
    Bdd (fun X : Configuration d N =>
      max ((RieszPoincare.Providers.PlanarMain.binMax J k₀ X : ℝ) - 1 / η) 0) ∧
    Measurable (fun X : Configuration d N =>
      max ((RieszPoincare.Providers.PlanarMain.binMax J k₀ X : ℝ) - 1 / η) 0) := by
  refine ⟨⟨N, fun X => ?_⟩, ((measurable_binMax J k₀).sub measurable_const).max measurable_const⟩
  have h1 : (RieszPoincare.Providers.PlanarMain.binMax J k₀ X : ℝ) ≤ N := by
    exact_mod_cast binMax_le J k₀ X
  have h2 : 0 < 1 / η := by positivity
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith) (Nat.cast_nonneg N)

/-- Pointwise (a.e.) lower bound for `∑_i H_i` in terms of `n_*`. -/
theorem ae_low_le_sum (d : ℕ) (hd : 2 ≤ d) (s A B : ℝ) (hs : 0 < s) (hs1 : s < 1) (hA : 0 < A)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hb : ∀ (k : Fin d) (x : UnitAddTorus (Fin d)), x ≠ 0 →
      (‖RieszPoincare.Providers.TorusPair.shortLift d x‖ < 1 / 2 →
        |kdir (RieszKernel d s A 0) k x + c * s *
          ‖RieszPoincare.Providers.TorusPair.shortLift d x‖ ^ (-s - 2) *
            RieszPoincare.Providers.TorusPair.shortLift d x k| ≤ C) ∧
      |kdir (RieszKernel d s A 0) k x| ≤
        C + c * s * ‖RieszPoincare.Providers.TorusPair.shortLift d x‖ ^ (-s - 1))
    {β : ℝ} (hβ : 0 ≤ β) (hβB : β ≤ B) (q : UnitAddTorus (Fin d) → ℝ) (hq0 : ∀ x, 0 < q x)
    (k₀ : Fin d) (σ : ℝ → ℝ) (hσc : Continuous σ) (hσ0 : ∀ t, 0 ≤ σ t)
    (hσp : Function.Periodic σ 1) {L : ℝ} (hσL : (∫ t in (0 : ℝ)..1, σ t) ≤ L)
    {o : ℝ} (ho : o = 1 ∨ o = -1) (J : ℕ) [NeZero J] {η : ℝ} (hη : 0 < η)
    (hlogJ : 0 < Real.log J) (f : Configuration d N → ℝ) :
    ∀ᵐ X ∂(volume : Measure (Configuration d N)),
      GibbsWeight (RieszKernel d s A 0) q β X * (f X ^ 2 *
        (Real.exp (-L) * J * Real.exp (-(η * Real.log J)) *
          max ((RieszPoincare.Providers.PlanarMain.binMax J k₀ X : ℝ) - 1 / η) 0 -
            N * dirConst s B L c C) -
        2 * (3 * Real.exp L) * Real.sqrt N * (|f X| * ‖CoordinateGradient f X‖)) ≤
      ∑ i, lineIntegrand (RieszKernel d s A 0) q β f σ o k₀ J (η * Real.log J) i X := by
  have hlam : 0 < η * Real.log J := mul_pos hη hlogJ
  filter_upwards [ae_offGrid (N := N) J k₀, ae_coord_distinct (N := N) k₀] with X hgrid hdist
  have hinj := oCoord_injective ho k₀ X hdist
  have hgr := fun j => oCoord_not_mem_binGrid ho k₀ X (NeZero.pos J) j (hgrid j)
  obtain ⟨ℓ₀, hℓ₀⟩ := binMax_le_binCount ho k₀ X hgrid
  have key := sum_lineIntegrand_lower d hd s A B hs hs1 hA hc hC hb hβ hβB q hq0 k₀ σ hσc hσ0
    hσp hσL ho J (η * Real.log J) hlam f X hinj hgr ℓ₀
  refine le_trans ?_ key
  have hw0 : 0 ≤ GibbsWeight (RieszKernel d s A 0) q β X :=
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ => (hq0 _).le)
  apply mul_le_mul_of_nonneg_left _ hw0
  have hl : Real.log J / (η * Real.log J) = 1 / η := by field_simp
  have hmax : max ((RieszPoincare.Providers.PlanarMain.binMax J k₀ X : ℝ) - 1 / η) 0 ≤
      max (RieszPoincare.Providers.Planar.binCount (fun k => binIndex J (oCoord o k₀ X k)) ℓ₀ -
        Real.log J / (η * Real.log J)) 0 := by
    rw [hl]; exact max_le_max (by linarith) le_rfl
  have hK : 0 ≤ Real.exp (-L) * J * Real.exp (-(η * Real.log J)) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hmax hK
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (f X))
  linarith

/-- **Volume form of the counting inequality**:
`K ∫ w f² (n_* - 1/η)_+ ≤ N C_L ∫ w f² + 6 e^L √N ∫ w |f| |∇f|`, `K = e^{-L} J e^{-λ}`. -/
theorem count_volume (d : ℕ) (hd : 2 ≤ d) (s A B : ℝ) (hs : 0 < s) (hs1 : s < 1) (hA : 0 < A)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hb : ∀ (k : Fin d) (x : UnitAddTorus (Fin d)), x ≠ 0 →
      (‖RieszPoincare.Providers.TorusPair.shortLift d x‖ < 1 / 2 →
        |kdir (RieszKernel d s A 0) k x + c * s *
          ‖RieszPoincare.Providers.TorusPair.shortLift d x‖ ^ (-s - 2) *
            RieszPoincare.Providers.TorusPair.shortLift d x k| ≤ C) ∧
      |kdir (RieszKernel d s A 0) k x| ≤
        C + c * s * ‖RieszPoincare.Providers.TorusPair.shortLift d x‖ ^ (-s - 1))
    {β : ℝ} (hβ : 0 ≤ β) (hβB : β ≤ B) (q : UnitAddTorus (Fin d) → ℝ) (hqm : Measurable q)
    (hq0 : ∀ x, 0 < q x) {qhi : ℝ} (hqhi : ∀ x, q x ≤ qhi) (k₀ : Fin d)
    (hqs : ∀ y : UnitAddTorus (Fin d),
      ContDiff ℝ ∞ (fun t : ℝ => q (Function.update y k₀ (t : UnitAddCircle))))
    (σ : ℝ → ℝ) (hσc : Continuous σ) (hσ0 : ∀ t, 0 ≤ σ t)
    (hσp : Function.Periodic σ 1) {L : ℝ} (hσL : (∫ t in (0 : ℝ)..1, σ t) ≤ L)
    {o : ℝ} (ho : o = 1 ∨ o = -1)
    (hgood : ∀ᵐ y : UnitAddTorus (Fin d), ∀ t : ℝ, -σ t ≤
      o * deriv (fun t : ℝ => Real.log (q (Function.update y k₀ (t : UnitAddCircle)))) t)
    (J : ℕ) [NeZero J] {η : ℝ} (hη : 0 < η) (hlogJ : 0 < Real.log J)
    {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N) :
    Real.exp (-L) * J * Real.exp (-(η * Real.log J)) *
        (∫ X, GibbsWeight (RieszKernel d s A 0) q β X * (f X ^ 2 *
          max ((RieszPoincare.Providers.PlanarMain.binMax J k₀ X : ℝ) - 1 / η) 0)) ≤
      N * dirConst s B L c C * (∫ X, GibbsWeight (RieszKernel d s A 0) q β X * f X ^ 2) +
        2 * (3 * Real.exp L) * Real.sqrt N *
          (∫ X, GibbsWeight (RieszKernel d s A 0) q β X * (|f X| * ‖CoordinateGradient f X‖)) := by
  have hsd : s < (d : ℝ) := by
    have : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
    linarith
  obtain ⟨c₀, hc₀, hR⟩ := RieszL1Foundation d hd s A hs.le hsd hA
  obtain ⟨hgm, -, -, -, hgl, -⟩ := hR 0 le_rfl
  have hHint : ∀ i, Integrable (lineIntegrand (RieszKernel d s A 0) q β f σ o k₀ J
      (η * Real.log J) i) := fun i =>
    integrable_lineIntegrand σ hσc hσ0 hσp ho hd hs hs1 hA q hqm (fun x => (hq0 x).le) hqhi hβ
      hf k₀ J _ i
  have hsumInt : ∫ X, ∑ i, lineIntegrand (RieszKernel d s A 0) q β f σ o k₀ J
      (η * Real.log J) i X ≤ 0 := by
    rw [integral_finsetSum _ fun i _ => hHint i]
    exact Finset.sum_nonpos fun i _ => integral_lineIntegrand_nonpos σ hσc hσ0 hσp ho hd hs hs1
      hA q hqm hq0 hqhi hβ k₀ hqs hgood hf J _ i
  obtain ⟨hfb, hgb, -⟩ := smoothCore_bdd hf
  have hfm := measurable_of_smoothCore hf
  have hwb := gibbsWeight_bdd (N := N) (RieszKernel d s A 0) q hc₀ hgl (fun x => (hq0 x).le) hqhi hβ
  have hwm := measurable_gibbsWeight (N := N) (RieszKernel d s A 0) q hgm hqm β
  obtain ⟨hmaxb, hmaxm⟩ := bdd_maxBin (N := N) J k₀ hη
  have hf2b : Bdd fun X => f X ^ 2 := by
    obtain ⟨C', hC'⟩ := hfb.mul hfb
    exact ⟨C', fun X => by simpa only [sq] using hC' X⟩
  have habsb : Bdd fun X => |f X| := by
    obtain ⟨C', hC'⟩ := hfb
    exact ⟨C', fun X => by rw [abs_abs]; exact hC' X⟩
  have hI1 := Bdd.integrable (μ := volume) (hwb.mul (hf2b.mul hmaxb))
    (hwm.mul ((hfm.pow_const 2).mul hmaxm))
  have hI2 := Bdd.integrable (μ := volume) (hwb.mul hf2b) (hwm.mul (hfm.pow_const 2))
  have hI3 := Bdd.integrable (μ := volume) (hwb.mul (habsb.mul hgb))
    (hwm.mul ((_root_.continuous_abs.measurable.comp hfm).mul (measurable_norm_coordGrad f)))
  have hA2 : Integrable fun X => (Real.exp (-L) * J * Real.exp (-(η * Real.log J))) * (GibbsWeight (RieszKernel d s A 0) q β X * (f X ^ 2 *
      max ((RieszPoincare.Providers.PlanarMain.binMax J k₀ X : ℝ) - 1 / η) 0)) :=
    hI1.const_mul (Real.exp (-L) * J * Real.exp (-(η * Real.log J)))
  have hA3 : Integrable fun X => (N : ℝ) * dirConst s B L c C *
      (GibbsWeight (RieszKernel d s A 0) q β X * f X ^ 2) := hI2.const_mul _
  have hA4 : Integrable fun X => 2 * (3 * Real.exp L) * Real.sqrt N *
      (GibbsWeight (RieszKernel d s A 0) q β X * (|f X| * ‖CoordinateGradient f X‖)) :=
    hI3.const_mul _
  have hA1 : Integrable fun X => (Real.exp (-L) * J * Real.exp (-(η * Real.log J))) * (GibbsWeight (RieszKernel d s A 0) q β X * (f X ^ 2 *
      max ((RieszPoincare.Providers.PlanarMain.binMax J k₀ X : ℝ) - 1 / η) 0)) -
      N * dirConst s B L c C * (GibbsWeight (RieszKernel d s A 0) q β X * f X ^ 2) :=
    hA2.sub hA3
  have hlow := ae_low_le_sum d hd s A B hs hs1 hA hc hC hb hβ hβB q hq0 k₀ σ hσc hσ0 hσp hσL ho
    J hη hlogJ f (N := N)
  have hA5 : Integrable fun X => (Real.exp (-L) * J * Real.exp (-(η * Real.log J))) *
      (GibbsWeight (RieszKernel d s A 0) q β X * (f X ^ 2 *
        max ((RieszPoincare.Providers.PlanarMain.binMax J k₀ X : ℝ) - 1 / η) 0)) -
      N * dirConst s B L c C * (GibbsWeight (RieszKernel d s A 0) q β X * f X ^ 2) -
      2 * (3 * Real.exp L) * Real.sqrt N *
        (GibbsWeight (RieszKernel d s A 0) q β X * (|f X| * ‖CoordinateGradient f X‖)) :=
    hA1.sub hA4
  have hmono := (integral_mono_ae hA5 (integrable_finsetSum _ fun i _ => hHint i)
    (hlow.mono fun X hX => le_trans (le_of_eq (by ring)) hX)).trans hsumInt
  rw [integral_sub hA1 hA4, integral_sub hA2 hA3, integral_const_mul, integral_const_mul,
    integral_const_mul] at hmono
  linarith

/-- Final real-number step: from the volume inequality to `eq:rough-count`. -/
lemma count_final_algebra {K I₁ I₂ I₃ Z LHS E C₁ M L N J η : ℝ} (hK : 0 < K) (hZ : 0 < Z)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hE : 0 ≤ E) (hJ : 0 < J)
    (hKdef : K = Real.exp (-L) * J * Real.exp (-(η * Real.log J)))
    (hmain : K * I₁ ≤ N * C₁ * I₂ + 2 * (3 * M) * Real.sqrt N * I₃)
    (hI₂ : I₂ = Z) (hI₃ : I₃ ≤ Z * Real.sqrt E) (hLHS : LHS = Z⁻¹ * I₁) :
    LHS ≤ Real.exp L * max C₁ (2 * (3 * M)) * J⁻¹ ^ (1 - η) * (N + Real.sqrt (N * E)) := by
  have hs0 : (0 : ℝ) ≤ 2 * (3 * M) * Real.sqrt N := by positivity
  have h1 : K * I₁ ≤ Z * (N * C₁ + 2 * (3 * M) * (Real.sqrt N * Real.sqrt E)) := by
    have := mul_le_mul_of_nonneg_left hI₃ hs0
    rw [hI₂] at hmain
    calc K * I₁ ≤ N * C₁ * Z + 2 * (3 * M) * Real.sqrt N * I₃ := hmain
      _ ≤ N * C₁ * Z + 2 * (3 * M) * Real.sqrt N * (Z * Real.sqrt E) := by linarith
      _ = Z * (N * C₁ + 2 * (3 * M) * (Real.sqrt N * Real.sqrt E)) := by ring
  have h2 : LHS ≤ K⁻¹ * (N * C₁ + 2 * (3 * M) * (Real.sqrt N * Real.sqrt E)) := by
    rw [hLHS, inv_mul_le_iff₀ hZ, ← mul_assoc, mul_comm Z K⁻¹, mul_assoc, le_inv_mul_iff₀ hK]
    linarith
  have hKinv : K⁻¹ = Real.exp L * J⁻¹ ^ (1 - η) := by
    rw [hKdef]
    rw [show Real.exp (-(η * Real.log J)) = J ^ (-η) by
      rw [Real.rpow_def_of_pos hJ]; ring_nf]
    rw [Real.inv_rpow hJ.le, mul_inv, mul_inv, Real.exp_neg, inv_inv]
    rw [show (J ^ (1 - η))⁻¹ = J⁻¹ * (J ^ (-η))⁻¹ by
      rw [show (1 - η) = 1 + -η by ring, Real.rpow_add hJ, Real.rpow_one, mul_inv]]
    ring
  rw [hKinv, ← Real.sqrt_mul hN] at h2
  refine h2.trans ?_
  have hJr' : 0 ≤ J⁻¹ ^ (1 - η) := Real.rpow_nonneg (inv_nonneg.2 hJ.le) _
  have hsq : 0 ≤ Real.sqrt (N * E) := Real.sqrt_nonneg _
  have hm1 : N * C₁ ≤ N * max C₁ (2 * (3 * M)) := mul_le_mul_of_nonneg_left (le_max_left _ _) hN
  have hm2 : 2 * (3 * M) * Real.sqrt (N * E) ≤ max C₁ (2 * (3 * M)) * Real.sqrt (N * E) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hsq
  have hfin : N * C₁ + 2 * (3 * M) * Real.sqrt (N * E) ≤
      max C₁ (2 * (3 * M)) * (N + Real.sqrt (N * E)) := by linarith
  have hpos : 0 ≤ Real.exp L * J⁻¹ ^ (1 - η) := mul_nonneg (Real.exp_pos _).le hJr'
  calc Real.exp L * J⁻¹ ^ (1 - η) * (N * C₁ + 2 * (3 * M) * Real.sqrt (N * E))
      ≤ Real.exp L * J⁻¹ ^ (1 - η) * (max C₁ (2 * (3 * M)) * (N + Real.sqrt (N * E))) :=
        mul_le_mul_of_nonneg_left hfin hpos
    _ = Real.exp L * max C₁ (2 * (3 * M)) * J⁻¹ ^ (1 - η) * (N + Real.sqrt (N * E)) := by ring

/-- Cauchy–Schwarz under a probability measure: `E[|f| |∇f|] ≤ √(E f²) √(E |∇f|²)`. -/
lemma cs_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {F G : Ω → ℝ} (hF : Measurable F) (hG : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hFb : Bdd F) (hGb : Bdd G) :
    ∫ x, |F x| * G x ∂P ≤ Real.sqrt (∫ x, F x ^ 2 ∂P) * Real.sqrt (∫ x, G x ^ 2 ∂P) := by
  obtain ⟨Cf, hCf⟩ := hFb
  obtain ⟨Cg, hCg⟩ := hGb
  have hm1 : MemLp (fun x => |F x|) (ENNReal.ofReal 2) P :=
    MemLp.of_bound (_root_.continuous_abs.measurable.comp hF).aestronglyMeasurable Cf
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_abs]; exact hCf x)
  have hm2 : MemLp G (ENNReal.ofReal 2) P :=
    MemLp.of_bound hG.aestronglyMeasurable Cg
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hCg x)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => abs_nonneg (F x)) (Eventually.of_forall hG0) hm1 hm2
  simp only [Real.rpow_two, sq_abs] at h
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  exact h

/-- **`lm:count`, smoothed directional case** (App. B.3, L5183–L5256):
`CountDirectionalSmoothStmt`. -/
theorem countDirectionalSmooth : RieszPoincare.Providers.PlanarMain.CountDirectionalSmoothStmt := by
  intro d hd s A B qlo qhi hs hs1 hA hqlo L hL η hη hη1
  have hsd : s < (d : ℝ) := by
    have : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
    linarith
  obtain ⟨c, hc, C, hC, hb⟩ := kdir_bounds d hd s A hs hsd hA
  refine ⟨Real.exp L * max (dirConst s B L c C) (2 * (3 * Real.exp L)),
    mul_nonneg (Real.exp_pos _).le (le_max_of_le_right (by positivity)), ?_⟩
  intro N hN β hβ hβB q hqm hq1 hqb k₀ o ho σ hσc hσp hσ0 hσL hqs hgood
  unfold RieszPoincare.Providers.PlanarMain.CountingEstimate
  intro J hJ f hf hf1
  haveI : NeZero J := ⟨by omega⟩
  have hq0 : ∀ x, 0 < q x := fun x => hqlo.trans_le (hqb x).1
  have hqhi : ∀ x, q x ≤ qhi := fun x => (hqb x).2
  obtain ⟨c₀, hc₀, hR⟩ := RieszL1Foundation d hd s A hs.le hsd hA
  obtain ⟨hgm, -, -, -, hgl, -⟩ := hR 0 le_rfl
  obtain ⟨-, hZpos, hPprob⟩ :=
    RieszPoincare.Providers.Misc.gibbsWeight_normalizer_of_pos (N := N) (RieszKernel d s A 0) q
      hgm c₀ hc₀ hgl (fun x => (hq0 x).le) (by rw [hq1]; norm_num) β hβ
  have hwm := measurable_gibbsWeight (N := N) (RieszKernel d s A 0) q hgm hqm β
  have hw0 : ∀ X, 0 ≤ GibbsWeight (N := N) (RieszKernel d s A 0) q β X := fun X =>
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ => (hq0 _).le)
  have hPw : ∀ h : Configuration d N → ℝ,
      ∫ X, h X ∂(CanonicalLaw (N := N) (RieszKernel d s A 0) q β) =
        (∫ X, GibbsWeight (N := N) (RieszKernel d s A 0) q β X)⁻¹ *
          ∫ X, GibbsWeight (N := N) (RieszKernel d s A 0) q β X * h X := by
    intro h
    unfold CanonicalLaw NormalizedTilt
    rw [RieszPoincare.Providers.TorusIBP.integral_withDensity_ofReal
      (hwm.div_const _) (fun X => div_nonneg (hw0 X) hZpos.le) h, ← integral_const_mul]
    congr 1; funext X; ring
  have hJr : (2 : ℝ) ≤ J := by exact_mod_cast hJ
  have hlogJ : 0 < Real.log J := Real.log_pos (by linarith)
  have hvol := count_volume d hd s A B hs hs1 hA hc hC hb hβ hβB q hqm hq0 hqhi k₀ hqs σ hσc hσ0
    hσp hσL ho hgood J hη hlogJ hf (N := N)
  obtain ⟨hfb, hgb, -⟩ := smoothCore_bdd hf
  have hfm := measurable_of_smoothCore hf
  have hCS := @cs_prob _ _ _ hPprob f (fun X => ‖CoordinateGradient f X‖) hfm
    (measurable_norm_coordGrad f) (fun X => norm_nonneg _) hfb hgb
  rw [hf1, Real.sqrt_one, one_mul] at hCS
  have hI₂ : ∫ X, GibbsWeight (N := N) (RieszKernel d s A 0) q β X * f X ^ 2 =
      ∫ X, GibbsWeight (N := N) (RieszKernel d s A 0) q β X := by
    have := hPw (fun X => f X ^ 2)
    rw [hf1] at this
    have hZne := hZpos.ne'
    field_simp at this
    linarith
  have hI₃ : ∫ X, GibbsWeight (N := N) (RieszKernel d s A 0) q β X *
        (|f X| * ‖CoordinateGradient f X‖) ≤
      (∫ X, GibbsWeight (N := N) (RieszKernel d s A 0) q β X) *
        Real.sqrt (∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂(CanonicalLaw (N := N)
          (RieszKernel d s A 0) q β)) := by
    have := hPw (fun X => |f X| * ‖CoordinateGradient f X‖)
    have hZne := hZpos.ne'
    have e : ∫ X, GibbsWeight (N := N) (RieszKernel d s A 0) q β X *
        (|f X| * ‖CoordinateGradient f X‖) =
        (∫ X, GibbsWeight (N := N) (RieszKernel d s A 0) q β X) *
          ∫ X, |f X| * ‖CoordinateGradient f X‖ ∂(CanonicalLaw (N := N)
            (RieszKernel d s A 0) q β) := by
      rw [this, ← mul_assoc, mul_inv_cancel₀ hZne, one_mul]
    rw [e]
    exact mul_le_mul_of_nonneg_left hCS hZpos.le
  exact count_final_algebra (by positivity) hZpos (Real.exp_pos _).le (Nat.cast_nonneg N)
    (integral_nonneg fun X => sq_nonneg _) (by linarith) rfl hvol hI₂ hI₃ (hPw _)

end RieszPoincare.Providers.PlanarCount
