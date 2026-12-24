module

public import RieszPoincare.Providers.TorusPair.RegScoreIBP

@[expose] public section

/-!
# Lower bound for one background source (`eq:score-oneibp` + `#one-body-terms` +
pair-source bound)

For `q = e^b`, a smooth summand `b_ℓ` with `|∇b_ℓ| ≤ L`, `|∇b| ≤ L_b`, a scalar `A ≥ 0` and a
pointwise pair-source bound `∇g(z)·(∇b_ℓ(w+z) - ∇b_ℓ(w)) ≥ -C_ℓ(1 + |z|^{-p})` on the cell:
`E[f² A ∑_i Δb_ℓ(x_i)] ≥ -(N A²L² E[f²] + E(f)) - N L_b A L E[f²]
    - A C_ℓ β N⁻¹ E[f² ∑_{i<j}(1 + ρ_{ij}^{-p})]`.
-/

open MeasureTheory Real Set Filter Topology Finset
open scoped ContDiff RealInnerProductSpace ENNReal NNReal

namespace RieszPoincare.Providers.TorusPair

open RieszPoincareDraft RieszPoincare.Providers.TorusIBP RieszPoincare.Providers.TorusKernel

variable {d N : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- Facts about the reference `q = e^b` for a smooth periodic `b`. -/
lemma expRef_facts {b : UnitAddTorus (Fin d) → ℝ} (hb : ContDiff ℝ ∞ (fun z => b (torusProj d z))) :
    ContDiff ℝ ∞ (fun z => Real.exp (b (TorusLift d z))) ∧ (∀ x, 0 < Real.exp (b x)) ∧
    (∀ x, Real.log (Real.exp (b x)) = b x) ∧ Measurable (fun x => Real.exp (b x)) ∧
    ∃ Q, ∀ x, Real.exp (b x) ≤ Q := by
  have hrep : ∀ x, b x = (fun z => b (torusProj d z)) (torusRep d x) := fun x => by
    simp only [torusProj_torusRep]
  obtain ⟨Cb, hCb⟩ := exists_abs_le_torusRep (d := d) hb.continuous
  refine ⟨Real.contDiff_exp.comp hb, fun x => Real.exp_pos _, fun x => Real.log_exp _, ?_,
    Real.exp Cb, fun x => ?_⟩
  · have : (fun x => Real.exp (b x)) = fun x => Real.exp ((fun z => b (torusProj d z)) (torusRep d x)) :=
      funext fun x => by rw [← hrep]
    rw [this]
    exact Real.measurable_exp.comp (hb.continuous.measurable.comp (torusRep_measurable d))
  · rw [hrep]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hCb x))

/-- Pointwise pair inequality at a collision-free pair, read on the shortest lift. -/
lemma pair_term_lower {s a : ℝ} (bl : UnitAddTorus (Fin d) → ℝ) {A Cl pl : ℝ} (hA : 0 ≤ A)
    (hpair : ∀ w z : E d, z ≠ 0 → (∀ j, |z j| ≤ 1 / 2) → -(Cl * (1 + ‖z‖ ^ (-pl))) ≤
      fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y)) z
        (gradient (fun z => bl (torusProj d z)) (w + z) - gradient (fun z => bl (torusProj d z)) w))
    {x y : UnitAddTorus (Fin d)} (hxy : x ≠ y) :
    -(A * (Cl * (1 + torusDist x y ^ (-pl)))) ≤
      fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y))
        (torusRep d x - torusRep d y) (gradField A bl x - gradField A bl y) := by
  obtain ⟨n, hn⟩ := torusRep_sub_eq x y
  set zs := shortLift d (x - y)
  set nv : E d := WithLp.toLp 2 (fun j => (n j : ℝ))
  have hx : torusRep d x = (torusRep d y + zs) + nv := by rw [add_assoc, ← hn]; abel
  have hgx : gradField A bl x = A • gradient (fun z => bl (torusProj d z)) (torusRep d y + zs) := by
    unfold gradField; rw [hx, gradient_lift_shift]
  have hD : fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y))
      (torusRep d x - torusRep d y) = fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y)) zs := by
    rw [hn]; exact fderiv_periodic (fun w => lift_periodic _ n w) zs
  rw [hD, hgx, gradField, ← smul_sub, map_smul, smul_eq_mul, torusDist_eq]
  have hz : zs ≠ 0 := shortLift_ne_zero (sub_ne_zero.mpr hxy)
  have := hpair (torusRep d y) zs hz (abs_shortLift_le _)
  nlinarith

/-- **Background summand lower bound** (`eq:score-oneibp` with its one-body and pair bounds). -/
theorem score_term_lower (hd : 2 ≤ d) {s a β : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (hβ : 0 ≤ β) (b : UnitAddTorus (Fin d) → ℝ)
    (hb : ContDiff ℝ ∞ (fun z => b (torusProj d z))) {Lb : ℝ}
    (hbL : ∀ p, ‖fderiv ℝ (fun z => b (torusProj d z)) p‖ ≤ Lb)
    (bl : UnitAddTorus (Fin d) → ℝ) (hbl : ContDiff ℝ ∞ (fun z => bl (torusProj d z))) {L : ℝ}
    (hblL : ∀ p, ‖fderiv ℝ (fun z => bl (torusProj d z)) p‖ ≤ L) {Cl pl : ℝ} (hpl : pl < d)
    (hpair : ∀ w z : E d, z ≠ 0 → (∀ j, |z j| ≤ 1 / 2) → -(Cl * (1 + ‖z‖ ^ (-pl))) ≤
      fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y)) z
        (gradient (fun z => bl (torusProj d z)) (w + z) - gradient (fun z => bl (torusProj d z)) w))
    {A : ℝ} (hA : 0 ≤ A) (f : Configuration d N → ℝ)
    (hf : ContDiff ℝ 1 (fun y => f (ConfigurationLift d N y))) :
    let P := CanonicalLaw (N := N) (RieszKernel d s a 0) (fun x => Real.exp (b x)) β
    Integrable (fun X => f X ^ 2 * (A * ∑ i, lapl (fun z => bl (torusProj d z))
      (torusRep d (X i)))) P ∧
    -(N * (A * L) ^ 2 * ∫ X, f X ^ 2 ∂P + ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P) -
        N * Lb * (A * L) * ∫ X, f X ^ 2 ∂P -
        A * Cl * β * (N : ℝ)⁻¹ * ∫ X, f X ^ 2 * ∑ i, ∑ j,
          (if i < j then 1 + torusDist (X i) (X j) ^ (-pl) else 0) ∂P ≤
      ∫ X, f X ^ 2 * (A * ∑ i, lapl (fun z => bl (torusProj d z)) (torusRep d (X i))) ∂P := by
  intro P
  have hd1 : 1 ≤ d := by omega
  have hs0 : 0 < s := by have : (2 : ℝ) ≤ d := (by exact_mod_cast hd); linarith
  set q : UnitAddTorus (Fin d) → ℝ := fun x => Real.exp (b x)
  obtain ⟨hq, hq0, hqb, hqm, Q, hqQ⟩ := expRef_facts hb
  haveI : IsFiniteMeasure P :=
    isFiniteMeasure_canonicalLaw hd hs hsd ha hβ (fun x => (hq0 x).le) hqQ
  set U : Configuration d N → ℝ := fun X =>
    -∑ i, Real.log (q (X i)) + β * PairEnergy (RieszKernel d s a 0) X
  set v := gradField A bl
  set G : (E d) → ℝ := fun y => RieszKernel d s a 0 (torusProj d y)
  have hfm : Measurable f := measurable_of_lift hf.continuous
  obtain ⟨Cf, hCf⟩ := exists_abs_le_of_lift hf.continuous
  obtain ⟨Cg, hCg⟩ := exists_norm_coordinateGradient_le hf
  have hgm := measurable_coordinateGradient hf
  have hf2 : Integrable (fun X => f X ^ 2) P :=
    integrable_of_abs_le (hfm.pow_const 2) (C := Cf ^ 2) fun X => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hCf X) 2
  have hg2 : Integrable (fun X => ‖CoordinateGradient f X‖ ^ 2) P :=
    integrable_of_abs_le (hgm.norm.pow_const 2) (C := Cg ^ 2) fun X => by
      rw [abs_pow, abs_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (hCg X) 2
  obtain ⟨i2, i1, i3, heq⟩ := score_oneibp (N := N) hd hs0 hsd ha hβ q (hq.of_le (by simp)) hq0
    bl hbl A f hf
  refine ⟨i2, ?_⟩
  -- the field is bounded by `A L`
  have hvK : ∀ x, ‖v x‖ ≤ A * L := fun x => by
    simp only [v, gradField, norm_smul, Real.norm_of_nonneg hA, norm_gradient_eq]
    exact mul_le_mul_of_nonneg_left (hblL _) hA
  -- (a) the first one-body term
  have ha1 : 2 * ∫ X, f X * commonDeriv v f X ∂P ≤
      N * (A * L) ^ 2 * ∫ X, f X ^ 2 ∂P + ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hf2.const_mul _) hg2]
    refine integral_mono (i1.const_mul 2) ((hf2.const_mul _).add hg2) fun X => ?_
    have := two_abs_mul_commonDeriv_le f v hvK X
    have h' := le_abs_self (f X * commonDeriv v f X)
    simp only
    nlinarith
  -- (b) split `D_v U` into the one-body and pair parts
  set O : Configuration d N → ℝ := fun X =>
    -∑ i, fderiv ℝ (fun z => b (torusProj d z)) (torusRep d (X i)) (v (X i))
  set Pp : Configuration d N → ℝ := fun X =>
    β * ((N : ℝ)⁻¹ * ∑ i, ∑ j, if i < j then
      fderiv ℝ G (torusRep d (X i) - torusRep d (X j)) (v (X i) - v (X j)) else 0)
  have hsplit : ∀ᵐ X ∂P, f X ^ 2 * commonDeriv v U X = f X ^ 2 * O X + f X ^ 2 * Pp X := by
    filter_upwards [ae_not_collision_canonical hd1 (RieszKernel d s a 0) q β] with X hX
    rw [commonDeriv_potential hsd q b hqb hb v hX]
    simp only [O, Pp, G]; ring
  have hφc : Continuous (fun r : E d => fderiv ℝ (fun z => b (torusProj d z)) r
      (A • gradient (fun z => bl (torusProj d z)) r)) := by
    have h1 : Continuous (fderiv ℝ (fun z => b (torusProj d z))) := hb.continuous_fderiv (by simp)
    have h2 : Continuous (fun r => gradient (fun z => bl (torusProj d z)) r) :=
      (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp (hbl.continuous_fderiv (by simp))
    exact h1.clm_apply (h2.const_smul A)
  have hOm : Measurable O := by
    refine (Finset.measurable_sum _ fun i _ => ?_).neg
    exact measurable_torusRep_comp hφc i
  have hObd : ∀ X, |O X| ≤ N * Lb * (A * L) := fun X => by
    rw [abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |fderiv ℝ (fun z => b (torusProj d z)) (torusRep d (X i)) (v (X i))|
        ≤ ∑ _i : Fin N, Lb * (A * L) := sum_le_sum fun i _ => by
          rw [← Real.norm_eq_abs]
          refine ((fderiv ℝ _ _).le_opNorm _).trans ?_
          exact mul_le_mul (hbL _) (hvK _) (norm_nonneg _) ((norm_nonneg _).trans (hbL 0))
      _ = N * Lb * (A * L) := by simp; ring
  have hfO : Integrable (fun X => f X ^ 2 * O X) P := integrable_sq_mul hfm hCf
    (integrable_of_abs_le hOm hObd)
  have hfP : Integrable (fun X => f X ^ 2 * Pp X) P :=
    (i3.sub hfO).congr (by filter_upwards [hsplit] with X hX; simp only [Pi.sub_apply]; linarith)
  have hDU : ∫ X, f X ^ 2 * commonDeriv v U X ∂P =
      ∫ X, f X ^ 2 * O X ∂P + ∫ X, f X ^ 2 * Pp X ∂P := by
    rw [integral_congr_ae hsplit, integral_add hfO hfP]
  have hO : -(N * Lb * (A * L) * ∫ X, f X ^ 2 ∂P) ≤ ∫ X, f X ^ 2 * O X ∂P := by
    rw [← integral_const_mul, ← integral_neg]
    refine integral_mono (hf2.const_mul _).neg hfO fun X => ?_
    have := (abs_le.1 (hObd X)).1
    have h2 : 0 ≤ f X ^ 2 := sq_nonneg _
    simp only
    nlinarith
  -- the pair part
  set S : Configuration d N → ℝ := fun X => ∑ i, ∑ j,
    (if i < j then 1 + torusDist (X i) (X j) ^ (-pl) else 0)
  have hSi : Integrable S P := integrable_pairPow hd hs hsd ha hβ hqm (fun x => (hq0 x).le) hqQ hpl 1
  have hfS : Integrable (fun X => f X ^ 2 * S X) P := integrable_sq_mul hfm hCf hSi
  have hPp : -(A * Cl * β * (N : ℝ)⁻¹ * ∫ X, f X ^ 2 * S X ∂P) ≤ ∫ X, f X ^ 2 * Pp X ∂P := by
    rw [← integral_const_mul, ← integral_neg]
    refine integral_mono_ae (hfS.const_mul _).neg hfP ?_
    filter_upwards [ae_not_collision_canonical hd1 (RieszKernel d s a 0) q β] with X hX
    have hpt : -(A * Cl * ((N : ℝ)⁻¹ * S X)) ≤ (N : ℝ)⁻¹ * ∑ i, ∑ j, if i < j then
        fderiv ℝ G (torusRep d (X i) - torusRep d (X j)) (v (X i) - v (X j)) else 0 := by
      have hN : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
      have hS : -(A * Cl * S X) ≤ ∑ i, ∑ j, if i < j then
          fderiv ℝ G (torusRep d (X i) - torusRep d (X j)) (v (X i) - v (X j)) else 0 := by
        simp only [S, mul_sum, ← sum_neg_distrib]
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        split_ifs with hij
        · have hne : X i ≠ X j := fun h => hX ⟨i, j, hij, h⟩
          have := pair_term_lower (s := s) (a := a) bl hA hpair hne
          linarith
        · simp
      nlinarith
    have h2 : 0 ≤ f X ^ 2 := sq_nonneg _
    simp only [Pp]
    nlinarith [mul_le_mul_of_nonneg_left hpt hβ]
  rw [heq, hDU]
  linarith

end RieszPoincare.Providers.TorusPair
