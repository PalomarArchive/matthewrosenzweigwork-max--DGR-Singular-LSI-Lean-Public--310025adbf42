module

public import RieszPoincare.Providers.TorusPair.RegBackground

@[expose] public section

/-!
# The summed second-order inequality and the full background bound

* `second_divfree`: `eq:second` for one divergence-free common deformation, keeping the
  integrability facts proved upstream (`torus_general_second`).
* `family_second_bound`: `eq:second` summed over a finite symmetric shear family, rewritten
  through `family_sum_D2U` and bounded by `sec:pair#shear-energy-bound`:
  `E[f² a ∑_i Δb(x_i)] - E[f² β N⁻¹ ∑_{i<j} S^K_w : D²G] ≤ |ι| W N E(f)`.
* `background_lower`: lower bound on `E[f² A ∑_i Δb(x_i)]` for `b = c + b₁ + b₂ + b₃` under the
  hypotheses of `thm:scoreextension` (smooth summands), with a constant depending only on
  `d, s, a, κ, L, α`.
-/

open MeasureTheory Real Set Filter Topology Finset
open scoped ContDiff RealInnerProductSpace ENNReal NNReal

namespace RieszPoincare.Providers.TorusPair

open RieszPoincareDraft RieszPoincare.Providers.TorusIBP RieszPoincare.Providers.TorusKernel

variable {d N : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- `eq:second` for a divergence-free common deformation, with integrability. -/
theorem second_divfree (hd : 2 ≤ d) {s a β : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (hβ : 0 ≤ β) (q : UnitAddTorus (Fin d) → ℝ)
    (hq : ContDiff ℝ 2 (fun z => q (TorusLift d z))) (hq0 : ∀ x, 0 < q x)
    (v : UnitAddTorus (Fin d) → E d) (hv : ContDiff ℝ 2 (fun z => v (torusProj d z)))
    (hdiv : ∀ x, torusDiv v x = 0)
    (f : Configuration d N → ℝ) (hf : ContDiff ℝ 1 (fun y => f (ConfigurationLift d N y))) :
    let P := CanonicalLaw (N := N) (RieszKernel d s a 0) q β
    let U : Configuration d N → ℝ := fun X =>
      -∑ i, Real.log (q (X i)) + β * PairEnergy (RieszKernel d s a 0) X
    Integrable (fun X => f X ^ 2 * commonDeriv v (commonDeriv v U) X) P ∧
    Integrable (fun X => commonDeriv v f X ^ 2) P ∧
    ∫ X, -(f X ^ 2 * commonDeriv v (commonDeriv v U) X) ∂P ≤ ∫ X, commonDeriv v f X ^ 2 ∂P := by
  intro P U
  obtain ⟨i1, i2, -, -, h2⟩ := torus_general_second (N := N) hd hs hsd ha hβ q hq hq0 f hf
    (commonField v) (contDiff_commonField_lift hv)
  rw [commonField_eq v (hv.differentiable two_ne_zero)] at i1 h2
  have h0 : commonDiv (N := N) v = fun _ => 0 := funext fun X => by simp [commonDiv, hdiv]
  rw [h0] at i1 h2
  simp only [coordinateGradient_zero, inner_zero_left, zero_sub] at i1 h2
  refine ⟨i1.neg.congr (ae_of_all _ fun X => ?_), i2, ?_⟩
  · simp only [Pi.neg_apply, mul_neg, neg_neg]; rfl
  · refine le_of_eq_of_le ?_ h2
    congr 1; funext X; simp only [mul_neg]; rfl

/-- **eq:second summed over a finite symmetric shear family.** -/
theorem family_second_bound {ι : Type*} [Fintype ι] (hd : 2 ≤ d) {s a β : ℝ}
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a) (hβ : 0 ≤ β)
    (b : UnitAddTorus (Fin d) → ℝ) (hb : ContDiff ℝ ∞ (fun z => b (torusProj d z)))
    (K : Finset (Fin d → ℤ)) (hK : (0 : Fin d → ℤ) ∉ K) (Ev : (Fin d → ℤ) → ι → E d)
    (hE : ∀ k, Orthonormal ℝ (Ev k)) (hcard : Fintype.card ι + 1 = d)
    (hEk : ∀ k i, ⟪Ev k i, freqVec k⟫ = 0) (w : (Fin d → ℤ) → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hflip : ∀ k ∈ K, ∀ i, flipAt i k ∈ K ∧ w (flipAt i k) = w k)
    (hswap : ∀ k ∈ K, ∀ i j, k ∘ Equiv.swap i j ∈ K ∧ w (k ∘ Equiv.swap i j) = w k)
    {W : ℝ} (hW : ∑ k ∈ K, w k ≤ W)
    (f : Configuration d N → ℝ) (hf : ContDiff ℝ 1 (fun y => f (ConfigurationLift d N y))) :
    let P := CanonicalLaw (N := N) (RieszKernel d s a 0) (fun x => Real.exp (b x)) β
    let Hp : Configuration d N → ℝ := fun X => β * ((N : ℝ)⁻¹ * ∑ i, ∑ j, if i < j then
      hessPair (covSK w K (shortLift d (X i - X j)))
        (fderiv ℝ (fderiv ℝ (fun z => RieszKernel d s a 0 (torusProj d z)))
          (shortLift d (X i - X j))) else 0)
    Integrable (fun X => f X ^ 2 * (covScalar d K w *
      ∑ i, lapl (fun z => b (torusProj d z)) (torusRep d (X i)))) P ∧
    Integrable (fun X => f X ^ 2 * Hp X) P ∧
    ∫ X, f X ^ 2 * (covScalar d K w * ∑ i, lapl (fun z => b (torusProj d z)) (torusRep d (X i))) ∂P -
        ∫ X, f X ^ 2 * Hp X ∂P ≤
      Fintype.card ι * W * N * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P := by
  intro P Hp
  have hd1 : 1 ≤ d := by omega
  have hs0 : 0 < s := by have : (2 : ℝ) ≤ d := (by exact_mod_cast hd); linarith
  set q : UnitAddTorus (Fin d) → ℝ := fun x => Real.exp (b x)
  obtain ⟨hq, hq0, hqb, hqm, Q, hqQ⟩ := expRef_facts hb
  have : IsFiniteMeasure P :=
    isFiniteMeasure_canonicalLaw hd hs hsd ha hβ (fun x => (hq0 x).le) hqQ
  set U : Configuration d N → ℝ := fun X =>
    -∑ i, Real.log (q (X i)) + β * PairEnergy (RieszKernel d s a 0) X
  set V := shearFamily K Ev w
  have hfm : Measurable f := measurable_of_lift hf.continuous
  obtain ⟨Cf, hCf⟩ := exists_abs_le_of_lift hf.continuous
  obtain ⟨Cg, hCg⟩ := exists_norm_coordinateGradient_le hf
  have hgm := measurable_coordinateGradient hf
  have hg2 : Integrable (fun X => ‖CoordinateGradient f X‖ ^ 2) P :=
    integrable_of_abs_le (hgm.norm.pow_const 2) (C := Cg ^ 2) fun X => by
      rw [abs_pow, abs_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (hCg X) 2
  -- per-field second-order inequality
  have hper : ∀ v' : K × ι × Bool,
      Integrable (fun X => f X ^ 2 * commonDeriv (V v') (commonDeriv (V v') U) X) P ∧
      Integrable (fun X => commonDeriv (V v') f X ^ 2) P ∧
      ∫ X, -(f X ^ 2 * commonDeriv (V v') (commonDeriv (V v') U) X) ∂P ≤
        ∫ X, commonDeriv (V v') f X ^ 2 ∂P := fun v' => by
    obtain ⟨h1, h2, -⟩ := shearFamily_member K Ev hEk w hw v'
    exact second_divfree (N := N) hd hs0 hsd ha hβ q (hq.of_le (by norm_cast)) hq0 (V v')
      (h1.of_le (by norm_cast)) h2 f hf
  -- the background term is bounded and measurable
  have hlc : Continuous (lapl (fun z => b (torusProj d z))) := by
    unfold lapl
    have hc : Continuous (fderiv ℝ (fderiv ℝ (fun z => b (torusProj d z)))) :=
      (hb.fderiv_right (m := 1) (by norm_cast)).continuous_fderiv (by simp)
    exact continuous_finsetSum _ fun j _ => (hc.clm_apply continuous_const).clm_apply
      continuous_const
  obtain ⟨Cl, hCl⟩ := exists_abs_le_torusRep (d := d) hlc
  have hBm : Measurable (fun X : Configuration d N => covScalar d K w *
      ∑ i, lapl (fun z => b (torusProj d z)) (torusRep d (X i))) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ => measurable_torusRep_comp hlc i)
  have hBbd : ∀ X : Configuration d N, |covScalar d K w *
      ∑ i, lapl (fun z => b (torusProj d z)) (torusRep d (X i))| ≤ |covScalar d K w| * (N * Cl) :=
    fun X => by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
      calc ∑ i, |lapl (fun z => b (torusProj d z)) (torusRep d (X i))| ≤ ∑ _i : Fin N, Cl :=
            sum_le_sum fun i _ => hCl _
        _ = N * Cl := by simp
  have hfB : Integrable (fun X => f X ^ 2 * (covScalar d K w *
      ∑ i, lapl (fun z => b (torusProj d z)) (torusRep d (X i)))) P :=
    integrable_sq_mul hfm hCf (integrable_of_abs_le hBm hBbd)
  -- pointwise identity
  have hsum : ∀ᵐ X ∂P, ∑ v', -(f X ^ 2 * commonDeriv (V v') (commonDeriv (V v') U) X) =
      f X ^ 2 * (covScalar d K w * ∑ i, lapl (fun z => b (torusProj d z)) (torusRep d (X i))) -
        f X ^ 2 * Hp X := by
    filter_upwards [ae_not_collision_canonical hd1 (RieszKernel d s a 0) q β] with X hX
    rw [sum_neg_distrib, ← mul_sum]
    have := family_sum_D2U (N := N) (a := a) (β := β) hsd q b hqb hb K hK Ev hE hcard hEk w hw hflip hswap hX
    rw [show (∑ v', commonDeriv (V v') (commonDeriv (V v') U) X) = _ from this]
    simp only [Hp]
    ring
  have hLint : Integrable (fun X => ∑ v', -(f X ^ 2 * commonDeriv (V v') (commonDeriv (V v') U) X)) P :=
    integrable_finsetSum _ fun v' _ => (hper v').1.neg
  have hHp : Integrable (fun X => f X ^ 2 * Hp X) P :=
    (hfB.sub hLint).congr (by filter_upwards [hsum] with X hX; simp only [Pi.sub_apply]; linarith)
  refine ⟨hfB, hHp, ?_⟩
  have hE' : ∀ k i, ‖Ev k i‖ = 1 := fun k i => (hE k).1 i
  have henergy := (shearFamily_energy_bound (N := N) K Ev hE' w hw hW).2 f
  calc ∫ X, f X ^ 2 * (covScalar d K w *
        ∑ i, lapl (fun z => b (torusProj d z)) (torusRep d (X i))) ∂P - ∫ X, f X ^ 2 * Hp X ∂P
      = ∫ X, ∑ v', -(f X ^ 2 * commonDeriv (V v') (commonDeriv (V v') U) X) ∂P := by
        rw [← integral_sub hfB hHp]
        exact (integral_congr_ae hsum).symm
    _ = ∑ v', ∫ X, -(f X ^ 2 * commonDeriv (V v') (commonDeriv (V v') U) X) ∂P :=
        integral_finsetSum _ fun v' _ => (hper v').1.neg
    _ ≤ ∑ v', ∫ X, commonDeriv (V v') f X ^ 2 ∂P := sum_le_sum fun v' _ => (hper v').2.2
    _ = ∫ X, ∑ v', commonDeriv (V v') f X ^ 2 ∂P :=
        (integral_finsetSum _ fun v' _ => (hper v').2.1).symm
    _ ≤ ∫ X, (Fintype.card ι * W) * N * ‖CoordinateGradient f X‖ ^ 2 ∂P :=
        integral_mono (integrable_finsetSum _ fun v' _ => (hper v').2.1)
          (hg2.const_mul _) fun X => henergy X
    _ = Fintype.card ι * W * N * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P := by
        rw [integral_const_mul]

/-! ### Background bound for `b = c + b₁ + b₂ + b₃` -/

lemma hasFDerivAt_sum4 {B₁ B₂ B₃ : (E d) → ℝ} (h₁ : Differentiable ℝ B₁)
    (h₂ : Differentiable ℝ B₂) (h₃ : Differentiable ℝ B₃) (c : ℝ) (p : E d) :
    fderiv ℝ (fun z => c + B₁ z + B₂ z + B₃ z) p = fderiv ℝ B₁ p + fderiv ℝ B₂ p + fderiv ℝ B₃ p := by
  have h := ((((hasFDerivAt_const c p).add (h₁ p).hasFDerivAt).add (h₂ p).hasFDerivAt).add
    (h₃ p).hasFDerivAt).fderiv
  rw [zero_add] at h
  exact h

lemma lapl_sum4 {B₁ B₂ B₃ : (E d) → ℝ} (h₁ : ContDiff ℝ ∞ B₁) (h₂ : ContDiff ℝ ∞ B₂)
    (h₃ : ContDiff ℝ ∞ B₃) (c : ℝ) (p : E d) :
    lapl (fun z => c + B₁ z + B₂ z + B₃ z) p = lapl B₁ p + lapl B₂ p + lapl B₃ p := by
  have hf : fderiv ℝ (fun z => c + B₁ z + B₂ z + B₃ z) =
      fun p => fderiv ℝ B₁ p + fderiv ℝ B₂ p + fderiv ℝ B₃ p :=
    funext (hasFDerivAt_sum4 (h₁.differentiable (by simp)) (h₂.differentiable (by simp))
      (h₃.differentiable (by simp)) c)
  have hd : ∀ {B : (E d) → ℝ}, ContDiff ℝ ∞ B → Differentiable ℝ (fderiv ℝ B) := fun hB =>
    (hB.fderiv_right (m := 1) (by norm_cast)).differentiable (by simp)
  have h2 : fderiv ℝ (fun p => fderiv ℝ B₁ p + fderiv ℝ B₂ p + fderiv ℝ B₃ p) p =
      fderiv ℝ (fderiv ℝ B₁) p + fderiv ℝ (fderiv ℝ B₂) p + fderiv ℝ (fderiv ℝ B₃) p :=
    ((((hd h₁) p).hasFDerivAt.add ((hd h₂) p).hasFDerivAt).add ((hd h₃) p).hasFDerivAt).fderiv
  unfold lapl
  rw [hf, h2, ← sum_add_distrib, ← sum_add_distrib]
  rfl

/-- **Background source lower bound** (`thm:scoreextension` hypotheses with smooth summands;
`eq:score-oneibp`, `#one-body-terms`, `sec:pair#b2-pair-source`, `sec:pair#b3-pair-source`, and
the `b₁` bound `a ∑ Δb₁ ≥ -aκN`).  The constant depends only on `d, s, a, κ, L, α`. -/
theorem background_lower (hd : 2 ≤ d) {s a κ α : ℝ} (L : ℝ≥0) (hs : (d : ℝ) - 2 < s)
    (hsd : s < (d : ℝ)) (ha : 0 < a) (hα0 : 0 ≤ α) (hαd : s + 1 - α < d) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (N : ℕ) (β : ℝ), 0 ≤ β →
    ∀ (c : ℝ) (b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ),
      ContDiff ℝ ∞ (fun z => b₁ (torusProj d z)) →
      ContDiff ℝ ∞ (fun z => b₂ (torusProj d z)) →
      ContDiff ℝ ∞ (fun z => b₃ (torusProj d z)) →
      LipschitzWith L (fun z => b₁ (torusProj d z)) →
      LipschitzWith L (fun z => b₂ (torusProj d z)) →
      LipschitzWith L (fun z => b₃ (torusProj d z)) →
      (∀ z, -κ ≤ lapl (fun z => b₁ (torusProj d z)) z) →
      (∀ z u, fderiv ℝ (fderiv ℝ (fun z => b₂ (torusProj d z))) z u u ≤ κ * ‖u‖ ^ 2) →
      (0 < α → ∀ z z', ‖fderiv ℝ (fun z => b₃ (torusProj d z)) z -
        fderiv ℝ (fun z => b₃ (torusProj d z)) z'‖ ≤ L * ‖z - z'‖ ^ α) →
      ∀ (A : ℝ), 0 ≤ A → ∀ f : Configuration d N → ℝ,
      ContDiff ℝ 1 (fun y => f (ConfigurationLift d N y)) →
      let P := CanonicalLaw (N := N) (RieszKernel d s a 0)
        (fun x => Real.exp (c + b₁ x + b₂ x + b₃ x)) β
      Integrable (fun X => f X ^ 2 * (A * ∑ i,
        lapl (fun z => c + b₁ (torusProj d z) + b₂ (torusProj d z) + b₃ (torusProj d z))
          (torusRep d (X i)))) P ∧
      -(A * κ * N * ∫ X, f X ^ 2 ∂P) -
          2 * (N * (A * L) ^ 2 * ∫ X, f X ^ 2 ∂P + ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P) -
          2 * (N * (3 * L) * (A * L) * ∫ X, f X ^ 2 ∂P) -
          A * Cb * β * (N : ℝ)⁻¹ * ∫ X, f X ^ 2 * ∑ i, ∑ j, (if i < j then
            2 + torusDist (X i) (X j) ^ (-s) + torusDist (X i) (X j) ^ (-(s + 1 - α)) else 0) ∂P ≤
        ∫ X, f X ^ 2 * (A * ∑ i,
          lapl (fun z => c + b₁ (torusProj d z) + b₂ (torusProj d z) + b₃ (torusProj d z))
            (torusRep d (X i))) ∂P := by
  have hs0 : 0 < s := by have : (2 : ℝ) ≤ d := (by exact_mod_cast hd); linarith
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C2, hC2, h2⟩ := b2_pair_source hd hs0 hsd ha κ L L.2
  obtain ⟨C3, hC3, h3⟩ := b3_pair_source hd hs0 hsd ha hα0 L L.2
  refine ⟨C2 + C3, by positivity, ?_⟩
  intro N β hβ c b₁ b₂ b₃ hb₁ hb₂ hb₃ hL₁ hL₂ hL₃ hΔ₁ hD₂ hH₃ A hA f hf P
  set B₁ : (E d) → ℝ := fun z => b₁ (torusProj d z)
  set B₂ : (E d) → ℝ := fun z => b₂ (torusProj d z)
  set B₃ : (E d) → ℝ := fun z => b₃ (torusProj d z)
  set b : UnitAddTorus (Fin d) → ℝ := fun x => c + b₁ x + b₂ x + b₃ x
  have hb : ContDiff ℝ ∞ (fun z => b (torusProj d z)) :=
    ((contDiff_const.add hb₁).add hb₂).add hb₃
  have hg : ∀ {B : (E d) → ℝ}, LipschitzWith L B → ∀ p, ‖fderiv ℝ B p‖ ≤ L := fun hB p =>
    norm_fderiv_le_of_lipschitz ℝ hB
  have hbL : ∀ p, ‖fderiv ℝ (fun z => b (torusProj d z)) p‖ ≤ 3 * L := fun p => by
    have e : fderiv ℝ (fun z => b (torusProj d z)) p =
        fderiv ℝ B₁ p + fderiv ℝ B₂ p + fderiv ℝ B₃ p :=
      hasFDerivAt_sum4 (hb₁.differentiable (by simp)) (hb₂.differentiable (by simp))
        (hb₃.differentiable (by simp)) c p
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le (fderiv ℝ B₁ p) (fderiv ℝ B₂ p)
    linarith [hg hL₁ p, hg hL₂ p, hg hL₃ p]
  obtain ⟨hq, hq0, hqb, hqm, Q, hqQ⟩ := expRef_facts hb
  have : IsFiniteMeasure P :=
    isFiniteMeasure_canonicalLaw hd hs hsd ha hβ (fun x => (hq0 x).le) hqQ
  have hfm : Measurable f := measurable_of_lift hf.continuous
  obtain ⟨Cf, hCf⟩ := exists_abs_le_of_lift hf.continuous
  have hf2 : Integrable (fun X => f X ^ 2) P :=
    integrable_of_abs_le (hfm.pow_const 2) (C := Cf ^ 2) fun X => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hCf X) 2
  -- the three summands
  obtain ⟨i₂, l₂⟩ := score_term_lower (N := N) hd hs hsd ha hβ b hb hbL b₂ hb₂ (hg hL₂)
    (pl := s) hsd (fun w z hz hc => h2 B₂ hb₂ (hg hL₂) hD₂ w z hz hc) hA f hf
  obtain ⟨i₃, l₃⟩ := score_term_lower (N := N) hd hs hsd ha hβ b hb hbL b₃ hb₃ (hg hL₃)
    (Cl := C3) (pl := s + 1 - α) hαd (fun w z hz hc => by
      have := (abs_le.1 (h3 B₃ (hg hL₃) hH₃ w z hz hc)).1
      have h0 : 0 ≤ C3 := hC3
      have h1 : 0 ≤ ‖z‖ ^ (-(s + 1 - α)) := by positivity
      nlinarith) hA f hf
  -- the `b₁` part
  have hlc : Continuous (lapl B₁) := by
    unfold lapl
    have hc : Continuous (fderiv ℝ (fderiv ℝ B₁)) :=
      (hb₁.fderiv_right (m := 1) (by norm_cast)).continuous_fderiv (by simp)
    exact continuous_finsetSum _ fun j _ => (hc.clm_apply continuous_const).clm_apply
      continuous_const
  obtain ⟨Cl, hCl⟩ := exists_abs_le_torusRep (d := d) hlc
  have hm₁ : Measurable (fun X : Configuration d N => A * ∑ i, lapl B₁ (torusRep d (X i))) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ => measurable_torusRep_comp hlc i)
  have i₁ : Integrable (fun X => f X ^ 2 * (A * ∑ i, lapl B₁ (torusRep d (X i)))) P :=
    integrable_sq_mul hfm hCf (integrable_of_abs_le hm₁ (C := |A| * (N * Cl)) fun X => by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
      calc ∑ i, |lapl B₁ (torusRep d (X i))| ≤ ∑ _i : Fin N, Cl := sum_le_sum fun i _ => hCl _
        _ = N * Cl := by simp)
  have l₁ : -(A * κ * N * ∫ X, f X ^ 2 ∂P) ≤
      ∫ X, f X ^ 2 * (A * ∑ i, lapl B₁ (torusRep d (X i))) ∂P := by
    rw [← integral_const_mul, ← integral_neg]
    refine integral_mono (hf2.const_mul _).neg i₁ fun X => ?_
    have hsum : -(κ * N) ≤ ∑ i, lapl B₁ (torusRep d (X i)) := by
      calc -(κ * N) = ∑ _i : Fin N, -κ := by simp; ring
        _ ≤ _ := sum_le_sum fun i _ => hΔ₁ _
    have h0 : 0 ≤ f X ^ 2 := sq_nonneg _
    have := mul_le_mul_of_nonneg_left hsum hA
    simp only
    nlinarith
  -- split the Laplacian
  have hsplit : ∀ X : Configuration d N, f X ^ 2 * (A * ∑ i,
      lapl (fun z => c + b₁ (torusProj d z) + b₂ (torusProj d z) + b₃ (torusProj d z))
        (torusRep d (X i))) =
      f X ^ 2 * (A * ∑ i, lapl B₁ (torusRep d (X i))) +
      f X ^ 2 * (A * ∑ i, lapl B₂ (torusRep d (X i))) +
      f X ^ 2 * (A * ∑ i, lapl B₃ (torusRep d (X i))) := fun X => by
    have e : ∀ p, lapl (fun z => c + b₁ (torusProj d z) + b₂ (torusProj d z) +
        b₃ (torusProj d z)) p = lapl B₁ p + lapl B₂ p + lapl B₃ p := fun p =>
      lapl_sum4 hb₁ hb₂ hb₃ c p
    simp only [e, sum_add_distrib]
    ring
  have i₁₂ : Integrable (fun X => f X ^ 2 * (A * ∑ i, lapl B₁ (torusRep d (X i))) +
      f X ^ 2 * (A * ∑ i, lapl B₂ (torusRep d (X i)))) P := i₁.add i₂
  have iall : Integrable (fun X => f X ^ 2 * (A * ∑ i, lapl B₁ (torusRep d (X i))) +
      f X ^ 2 * (A * ∑ i, lapl B₂ (torusRep d (X i))) +
      f X ^ 2 * (A * ∑ i, lapl B₃ (torusRep d (X i)))) P := i₁₂.add i₃
  refine ⟨iall.congr (ae_of_all _ fun X => (hsplit X).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ hsplit), integral_add i₁₂ i₃, integral_add i₁ i₂]
  -- compare the pair integrals
  set S₂ : Configuration d N → ℝ := fun X => ∑ i, ∑ j,
    (if i < j then 1 + torusDist (X i) (X j) ^ (-s) else 0)
  set S₃ : Configuration d N → ℝ := fun X => ∑ i, ∑ j,
    (if i < j then 1 + torusDist (X i) (X j) ^ (-(s + 1 - α)) else 0)
  set Sa : Configuration d N → ℝ := fun X => ∑ i, ∑ j, (if i < j then
    2 + torusDist (X i) (X j) ^ (-s) + torusDist (X i) (X j) ^ (-(s + 1 - α)) else 0)
  have hSa : Integrable (fun X => f X ^ 2 * Sa X) P := by
    refine integrable_sq_mul hfm hCf (integrable_pairSum fun i j hij => ?_)
    exact ((integrable_const 2).add (integrable_torusDist_rpow hd hs hsd ha hβ hqm
      (fun x => (hq0 x).le) hqQ hsd hij.ne)).add (integrable_torusDist_rpow hd hs hsd ha hβ hqm
      (fun x => (hq0 x).le) hqQ hαd hij.ne)
  have hS₂ : Integrable (fun X => f X ^ 2 * S₂ X) P := integrable_sq_mul hfm hCf
    (integrable_pairPow hd hs hsd ha hβ hqm (fun x => (hq0 x).le) hqQ hsd 1)
  have hS₃ : Integrable (fun X => f X ^ 2 * S₃ X) P := integrable_sq_mul hfm hCf
    (integrable_pairPow hd hs hsd ha hβ hqm (fun x => (hq0 x).le) hqQ hαd 1)
  have hmono : ∀ (S : Configuration d N → ℝ), Integrable (fun X => f X ^ 2 * S X) P →
      (∀ X, S X ≤ Sa X) → ∫ X, f X ^ 2 * S X ∂P ≤ ∫ X, f X ^ 2 * Sa X ∂P := fun S hS hle =>
    integral_mono hS hSa fun X => mul_le_mul_of_nonneg_left (hle X) (sq_nonneg _)
  have hle₂ : ∫ X, f X ^ 2 * S₂ X ∂P ≤ ∫ X, f X ^ 2 * Sa X ∂P := hmono _ hS₂ fun X => by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split_ifs
    · have : 0 ≤ torusDist (X i) (X j) ^ (-(s + 1 - α)) :=
        Real.rpow_nonneg (torusDist_nonneg _ _) _
      linarith
    · rfl
  have hle₃ : ∫ X, f X ^ 2 * S₃ X ∂P ≤ ∫ X, f X ^ 2 * Sa X ∂P := hmono _ hS₃ fun X => by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split_ifs
    · have : 0 ≤ torusDist (X i) (X j) ^ (-s) := Real.rpow_nonneg (torusDist_nonneg _ _) _
      linarith
    · rfl
  have hk : 0 ≤ A * β * (N : ℝ)⁻¹ := by positivity
  have e2 := mul_le_mul_of_nonneg_left hle₂ (mul_nonneg hk hC2)
  have e3 := mul_le_mul_of_nonneg_left hle₃ (mul_nonneg hk hC3)
  linarith [l₁, l₂, l₃]

end RieszPoincare.Providers.TorusPair
