import RieszPoincare.Providers.PAnnular.ShearPert

set_option autoImplicit false

/-!
# `PAnnularShearStep`, proved

`shearPert_aux` is copy-adapted from `shearFinite_aux` of the same-root audited
`RieszPoincare/Providers/EuclidFourier/ShearFinite.lean` (sha256
89c4a2364ff0872534dc2db84452dbada27b1d01c333b24957fd951c5bdc2d1f).  Substitutions:
* `V` ↦ `V₀ − w`, `hH` (on `V`) ↦ `hH` on `V₀`, `sum_gLP_ge` ↦ `sum_gLP_ge_pert`;
* the integrand of `(III)` gains `+ ∑ᵢ bgk w k xᵢ`, integrated by `integral_bgk` to
  `γ ∑ᵢ Δw(xᵢ)`, `γ = |A_R| n/(n+1)`; the integrability block `(I)` is split off as
  `integrable_pairNegT` (same proof, coupling only `≥ 0`);
* the final arithmetic of `(V)` adds `|γ E[f²∑Δw]| ≤ |γ| Qb` (`bg_bound`), `|γ| ≤ |A_R|`.
`pAnnularShear` then fixes the constants: `|∇V₀| ≤ G⟨x⟩` (`EuclidMacro.norm_gradient_le`,
`G = wellGradConst λ Λ C₀`) and the first moment (`PFixedScale.pFirstMoment_bound`).
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff

namespace RieszPoincare.Providers.PAnnular

open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore RieszPoincare.EuclidFourier
open RieszPoincare.EuclidLimReg RieszPoincare.EuclidIBP RieszPoincare.WholeTail
open RieszPoincare.WholeTail.Kraichnan RieszPoincare.Providers.BgIbp
open RieszPoincare.Providers.Rperturb RieszPoincare.Providers.WholeMain
open RieszPoincare.Providers.PFixedScale

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- Integrability of `f² ∑_{i≠j} negT` (block `(I)` of `shearFinite_aux`). -/
lemma integrable_pairNegT (hN : 0 < N) {s c R : ℝ} (hs : 0 < s) (hsd : s < ((n + 1 : ℕ) : ℝ))
    (hc : 0 ≤ c) (hR0 : 0 < R) {V : OneParticle (n + 1) → ℝ} (hV1 : ContDiff ℝ 1 V)
    {f : ParticleConfig (n + 1) N → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable (fun X => f X ^ 2 * pairNegT s R X)
      (GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s c 0) := by
  have hf2c : HasCompactSupport fun X => f X ^ 2 := by
    have : (fun X => f X ^ 2) = fun X => f X * f X := funext fun X => sq _
    rw [this]; exact hfc.mul_left
  unfold pairNegT
  simp_rw [Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [ne_eq, hij, not_false_eq_true, if_true]
    have hb' := integrable_gibbs_mul_rpow hN hs hc hV1 (hf.pow 2) hf2c hij hsd
    refine (hb'.const_mul (cK (n + 1) s * (2 * R) ^ 2)).mono' ?_ ?_
    · exact ((hf.pow 2).measurable.mul ((measurable_negT s R).comp
        ((EuclidFourier.continuous_particlePosition i).sub
          (EuclidFourier.continuous_particlePosition j)).measurable)).aestronglyMeasurable
    · refine Eventually.of_forall fun X => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have := abs_negT_le hs (d := n + 1) (by omega) hR0
        (ParticlePosition X i - ParticlePosition X j)
      calc f X ^ 2 * |negT s R (ParticlePosition X i - ParticlePosition X j)|
          ≤ f X ^ 2 * (cK (n + 1) s * (2 * R) ^ 2 *
            ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s)) :=
            mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ = _ := by simp only [Pi.pow_apply]; ring

/-- **Finite-`N` annular straight-shear bound for `V = V₀ − w`**, dimension `n + 1`,
`N ≥ 2`, `β > 0`. -/
theorem shearPert_aux (hN2 : 2 ≤ N) {s b Lam β R L α t₀ G : ℝ} (hs : 0 < s)
    (hsd : s < ((n + 1 : ℕ) : ℝ)) (hb : 0 < b) (hβ : 0 < β) (hα0 : 0 ≤ α)
    (ht : s + 1 - α ≤ t₀) (htd : t₀ < ((n + 1 : ℕ) : ℝ)) (hG0 : 0 ≤ G)
    {V₀ w : OneParticle (n + 1) → ℝ} (hV₀ : ContDiff ℝ 2 V₀)
    (hH : ∀ x u, fderiv ℝ (fderiv ℝ V₀) x u u ≤ Lam * ‖u‖ ^ 2)
    (hG : ∀ x, ‖gradient V₀ x‖ ≤ G * bracket x) (hw : SmoothBackground (n + 1) L α w)
    {f : ParticleConfig (n + 1) N → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hR : 1 ≤ R) :
    β * b * ∫ X, f X ^ 2 * pairNegT s R X ∂(macroLaw (n + 1) N s b β (fun x => V₀ x - w x)) ≤
      2 * N * (N * n * (PhysicalEnergy (macroLaw (n + 1) N s b β (fun x => V₀ x - w x)) f +
          Lam * ∫ X, f X ^ 2 ∂(macroLaw (n + 1) N s b β (fun x => V₀ x - w x))) +
        (L * (G * N * ∫ X, f X ^ 2 * empiricalPairing X bracket
            ∂(macroLaw (n + 1) N s b β (fun x => V₀ x - w x)) +
          N * L * ∫ X, f X ^ 2 ∂(macroLaw (n + 1) N s b β (fun x => V₀ x - w x))) +
        L * N * (∫ X, f X ^ 2 ∂(macroLaw (n + 1) N s b β (fun x => V₀ x - w x)) +
          PhysicalEnergy (macroLaw (n + 1) N s b β (fun x => V₀ x - w x)) f) +
        2 * L * b * s * (β / N) *
          (∫ X, f X ^ 2 * distinctPairSum t₀ X ∂(macroLaw (n + 1) N s b β (fun x => V₀ x - w x)) +
            (N : ℝ) ^ 2 * ∫ X, f X ^ 2 ∂(macroLaw (n + 1) N s b β (fun x => V₀ x - w x))))) := by
  have hw2 : ContDiff ℝ 2 w := hw.1.of_le (by norm_cast)
  have hL : 0 ≤ L := (norm_nonneg _).trans (hw.2.1 0)
  have hbg := bg_bound (N := N) (by omega) hs hb hβ hα0 ht htd hV₀ hG hw hf hfc
    (γ := volume.real (freqAnnulus (d := n + 1) R) * ((n : ℝ) / (n + 1)))
  set V : OneParticle (n + 1) → ℝ := fun x => V₀ x - w x with hVdef
  have hV : ContDiff ℝ 2 V := hV₀.sub hw2
  set P := macroLaw (n + 1) N s b β V with hPdef
  have hP : P = GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (β * b * s) 0 := rfl
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 < β * b * s := by positivity
  have hR0 : 0 < R := by linarith
  set S := freqAnnulus (d := n + 1) R with hSdef
  have hAm : MeasurableSet S := measurableSet_freqAnnulus R
  set Vol := volume.real S with hVol
  have hVol0 : 0 < Vol := volume_freqAnnulus_pos' hR0
  set γ : ℝ := Vol * ((n : ℝ) / (n + 1)) with hγ
  have hV1 : ContDiff ℝ 1 V := hV.of_le one_le_two
  have hcc : ∀ g : ParticleConfig (n + 1) N → ℝ, Continuous g → HasCompactSupport g →
      Integrable g P := by
    intro g hg hgc
    have := integrable_gibbs_mul_rpow hN hs hc.le hV1 hg hgc (i := ⟨0, by omega⟩)
      (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff]) (t := 0) (by positivity)
    have e : (fun X : ParticleConfig (n + 1) N => g X * ‖ParticlePosition X ⟨0, by omega⟩ -
        ParticlePosition X ⟨1, by omega⟩‖ ^ (-(0 : ℝ))) = g := by funext X; simp
    rw [e] at this; exact this
  have hf2c : HasCompactSupport fun X => f X ^ 2 := by
    have : (fun X => f X ^ 2) = fun X => f X * f X := funext fun X => sq _
    rw [this]; exact hfc.mul_left
  have hf2 : Integrable (fun X => f X ^ 2) P := hcc _ (hf.continuous.pow 2) hf2c
  have hpairI : Integrable (fun X => f X ^ 2 * pairNegT s R X) P :=
    integrable_pairNegT hN hs hsd hc.le hR0 hV1 hf.continuous hfc
  have hlapc : Continuous fun X : ParticleConfig (n + 1) N =>
      ∑ i, lap w (ParticlePosition X i) :=
    continuous_finsetSum _ fun i _ => (continuous_lap hw2).comp (EuclidFourier.continuous_particlePosition i)
  have hlapI : Integrable (fun X => f X ^ 2 * ∑ i, lap w (ParticlePosition X i)) P :=
    hcc _ ((hf.continuous.pow 2).mul hlapc) hf2c.mul_right
  -- (II) second-order inequalities
  have hper : ∀ m c,
      Integrable (fun X => ∫ k in S,
        gLP (gibbsEnergy (n + 1) N V s (β * b * s)) f (commonField (wF k m c)) X) P ∧
      Integrable (fun X => ∫ k in S, gR1 f (commonField (wF k m c)) X) P ∧
      ∫ X, (∫ k in S, gLP (gibbsEnergy (n + 1) N V s (β * b * s)) f (commonField (wF k m c)) X)
        ∂P ≤ ∫ X, (∫ k in S, gR1 f (commonField (wF k m c)) X) ∂P ∧
      ∀ᵐ X ∂P,
        IntegrableOn (fun k => gLP (gibbsEnergy (n + 1) N V s (β * b * s)) f
          (commonField (wF k m c)) X) S ∧
        IntegrableOn (fun k => gR1 f (commonField (wF k m c)) X) S :=
    fun m c => per_mc (n := n) hN hs hc.le hV hR hf hfc m c
  have hcoll : ∀ᵐ X ∂P, X ∉ CollisionSet (n + 1) N :=
    measure_eq_zero_iff_ae_notMem.1 (gibbsLaw_collisionSet_eq_zero hN hs hc V hV.continuous)
  have hall : ∀ᵐ X ∂P, ∀ m c,
      IntegrableOn (fun k => gLP (gibbsEnergy (n + 1) N V s (β * b * s)) f
        (commonField (wF k m c)) X) S ∧
      IntegrableOn (fun k => gR1 f (commonField (wF k m c)) X) S := by
    rw [ae_all_iff]; intro m; rw [ae_all_iff]; intro c; exact (hper m c).2.2.2
  set κ : ℝ := β * b * s / N / s with hκ
  have hκ' : κ = β * b / N := by rw [hκ]; field_simp
  -- (III) lower bound for the left side
  have hlow : ∀ᵐ X ∂P, f X ^ 2 * (Vol * (κ * (pairNegT s R X / 2)) - Vol * (N * (Lam * n)) +
      γ * ∑ i, lap w (ParticlePosition X i)) ≤
      ∑ m, ∑ c, ∫ k in S, gLP (gibbsEnergy (n + 1) N V s (β * b * s)) f
        (commonField (wF k m c)) X := by
    filter_upwards [hcoll, hall] with X hX hXi
    have hsum : ∑ m, ∑ c, ∫ k in S, gLP (gibbsEnergy (n + 1) N V s (β * b * s)) f
        (commonField (wF k m c)) X = ∫ k in S, ∑ m, ∑ c,
          gLP (gibbsEnergy (n + 1) N V s (β * b * s)) f (commonField (wF k m c)) X := by
      rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun c _ => (hXi m c).1]
      simp_rw [integral_finsetSum _ fun c _ => (hXi _ c).1]
    have hQI : IntegrableOn (fun k => ∑ i : Fin N, ∑ j : Fin N,
        (if i < j then shearK s k (ParticlePosition X i - ParticlePosition X j) else 0)) S := by
      refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
      split_ifs
      · exact integrableOn_shearK hs _
      · exact integrableOn_zero
    haveI : IsFiniteMeasure (volume.restrict S) :=
      isFiniteMeasure_restrict.2 (volume_freqAnnulus_lt_top R).ne
    have hBI : IntegrableOn (fun k => ∑ i, bgk w k (ParticlePosition X i)) S :=
      integrable_finsetSum _ fun i _ => integrableOn_bgk w hR0 _
    have hlhs : f X ^ 2 * (Vol * (κ * (pairNegT s R X / 2)) - Vol * (N * (Lam * n)) +
        γ * ∑ i, lap w (ParticlePosition X i)) =
        ∫ k in S, f X ^ 2 * (κ * ∑ i : Fin N, ∑ j : Fin N,
          (if i < j then shearK s k (ParticlePosition X i - ParticlePosition X j) else 0) -
          N * (Lam * n) + ∑ i, bgk w k (ParticlePosition X i)) := by
      have j1 := integral_add ((hQI.const_mul κ).sub (integrable_const ((N : ℝ) * (Lam * n))))
        hBI
      have j2 := integral_sub (hQI.const_mul κ) (integrable_const ((N : ℝ) * (Lam * n)))
      simp only [Pi.sub_apply, Pi.add_apply] at j1 j2
      rw [integral_const_mul, j1, j2, integral_const_mul,
        integral_Q hs hR0 X, setIntegral_const, smul_eq_mul, ← hVol,
        integral_finsetSum _ fun i _ => integrableOn_bgk w hR0 _]
      simp_rw [integral_bgk w hR0]
      rw [hγ, Finset.mul_sum]
      ring
    rw [hsum, hlhs]
    refine setIntegral_mono_on ((((hQI.const_mul κ).sub (integrable_const _)).add hBI).const_mul _)
      (integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun c _ => (hXi m c).1) hAm
      fun k hk => ?_
    exact sum_gLP_ge_pert hV₀ hw2 hs.ne' hH (ne_zero_of_mem_freqAnnulus hR0 hk) f hX
  -- (IV) upper bound for the right side
  have hup : ∀ᵐ X ∂P, ∑ m, ∑ c, ∫ k in S, gR1 f (commonField (wF k m c)) X ≤
      Vol * (N * n * ‖gradient f X‖ ^ 2) := by
    filter_upwards [hall] with X hXi
    haveI : IsFiniteMeasure (volume.restrict S) :=
      isFiniteMeasure_restrict.2 (volume_freqAnnulus_lt_top R).ne
    have hsumR : ∑ m, ∑ c, ∫ k in S, gR1 f (commonField (wF k m c)) X =
        ∫ k in S, ∑ m, ∑ c, gR1 f (commonField (wF k m c)) X := by
      rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun c _ => (hXi m c).2]
      simp_rw [integral_finsetSum _ fun c _ => (hXi _ c).2]
    rw [hsumR]
    calc ∫ k in S, ∑ m, ∑ c, gR1 f (commonField (wF k m c)) X
        ≤ ∫ _k in S, (N * n * ‖gradient f X‖ ^ 2 : ℝ) :=
          setIntegral_mono_on (integrable_finsetSum _ fun m _ =>
            integrable_finsetSum _ fun c _ => (hXi m c).2) (integrable_const _) hAm
            fun k hk => sum_sq_dD_le (ne_zero_of_mem_freqAnnulus hR0 hk) X
      _ = _ := by rw [setIntegral_const, smul_eq_mul, ← hVol]
  -- (V) integrate
  have hgI : Integrable (fun X => ‖gradient f X‖ ^ 2) P :=
    hcc _ (continuous_gradient_sq hf) (hasCompactSupport_gradient_sq hfc)
  have hLsum : ∫ X, (∑ m, ∑ c, ∫ k in S, gLP (gibbsEnergy (n + 1) N V s (β * b * s)) f
      (commonField (wF k m c)) X) ∂P = ∑ m, ∑ c, ∫ X, (∫ k in S,
        gLP (gibbsEnergy (n + 1) N V s (β * b * s)) f (commonField (wF k m c)) X) ∂P := by
    rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun c _ => (hper m c).1]
    simp_rw [integral_finsetSum _ fun c _ => (hper _ c).1]
  have hRsum : ∫ X, (∑ m, ∑ c, ∫ k in S, gR1 f (commonField (wF k m c)) X) ∂P =
      ∑ m, ∑ c, ∫ X, (∫ k in S, gR1 f (commonField (wF k m c)) X) ∂P := by
    rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun c _ => (hper m c).2.1]
    simp_rw [integral_finsetSum _ fun c _ => (hper _ c).2.1]
  have hmid : ∑ m, ∑ c, ∫ X, (∫ k in S, gLP (gibbsEnergy (n + 1) N V s (β * b * s)) f
      (commonField (wF k m c)) X) ∂P ≤
      ∑ m, ∑ c, ∫ X, (∫ k in S, gR1 f (commonField (wF k m c)) X) ∂P :=
    Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun c _ => (hper m c).2.2.1
  have hLI : Integrable (fun X => f X ^ 2 * (Vol * (κ * (pairNegT s R X / 2)) -
      Vol * (N * (Lam * n)) + γ * ∑ i, lap w (ParticlePosition X i))) P := by
    have := ((hpairI.const_mul (Vol * κ / 2)).sub (hf2.const_mul (Vol * (N * (Lam * n))))).add
      (hlapI.const_mul γ)
    refine this.congr (Eventually.of_forall fun X => ?_)
    simp only [Pi.sub_apply, Pi.add_apply]; ring
  have hA : ∫ X, f X ^ 2 * (Vol * (κ * (pairNegT s R X / 2)) - Vol * (N * (Lam * n)) +
      γ * ∑ i, lap w (ParticlePosition X i)) ∂P ≤
      ∫ X, (∑ m, ∑ c, ∫ k in S, gLP (gibbsEnergy (n + 1) N V s (β * b * s)) f
        (commonField (wF k m c)) X) ∂P :=
    integral_mono_ae hLI
      (integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun c _ => (hper m c).1) hlow
  have hB : ∫ X, (∑ m, ∑ c, ∫ k in S, gR1 f (commonField (wF k m c)) X) ∂P ≤
      ∫ X, Vol * (N * n * ‖gradient f X‖ ^ 2) ∂P :=
    integral_mono_ae (integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun c _ =>
      (hper m c).2.1) (hgI.const_mul _ |>.const_mul _) hup
  have hAval : ∫ X, f X ^ 2 * (Vol * (κ * (pairNegT s R X / 2)) - Vol * (N * (Lam * n)) +
      γ * ∑ i, lap w (ParticlePosition X i)) ∂P =
      Vol * κ / 2 * ∫ X, f X ^ 2 * pairNegT s R X ∂P -
        Vol * (N * (Lam * n)) * ∫ X, f X ^ 2 ∂P +
        γ * ∫ X, f X ^ 2 * ∑ i, lap w (ParticlePosition X i) ∂P := by
    have j1 := integral_add ((hpairI.const_mul (Vol * κ / 2)).sub
      (hf2.const_mul (Vol * (N * (Lam * n))))) (hlapI.const_mul γ)
    have j2 := integral_sub (hpairI.const_mul (Vol * κ / 2)) (hf2.const_mul (Vol * (N * (Lam * n))))
    simp only [Pi.sub_apply, Pi.add_apply] at j1 j2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← j2, ← j1]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only; ring
  have hBval : ∫ X, Vol * (N * n * ‖gradient f X‖ ^ 2) ∂P =
      Vol * (N * n) * PhysicalEnergy P f := by
    rw [PhysicalEnergy, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [EuclideanGradient]; ring
  have key : Vol * κ / 2 * ∫ X, f X ^ 2 * pairNegT s R X ∂P -
      Vol * (N * (Lam * n)) * ∫ X, f X ^ 2 ∂P +
      γ * ∫ X, f X ^ 2 * ∑ i, lap w (ParticlePosition X i) ∂P ≤
        Vol * (N * n) * PhysicalEnergy P f := by
    linarith [hA, hB, hLsum, hRsum, hmid]
  -- the background term
  set Qb : ℝ := L * (G * N * ∫ X, f X ^ 2 * empiricalPairing X bracket ∂P +
          N * L * ∫ X, f X ^ 2 ∂P) +
        L * N * (∫ X, f X ^ 2 ∂P + PhysicalEnergy P f) +
        2 * L * b * s * (β / N) *
          (∫ X, f X ^ 2 * distinctPairSum t₀ X ∂P + (N : ℝ) ^ 2 * ∫ X, f X ^ 2 ∂P) with hQb
  have hF0 : 0 ≤ ∫ X, f X ^ 2 ∂P := integral_nonneg fun X => sq_nonneg _
  have hE0 : 0 ≤ PhysicalEnergy P f := integral_nonneg fun X => sq_nonneg _
  have hEm0 : 0 ≤ ∫ X, f X ^ 2 * empiricalPairing X bracket ∂P := by
    refine integral_nonneg fun X => mul_nonneg (sq_nonneg _) ?_
    unfold empiricalPairing
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      (zero_le_one.trans (one_le_bracket _)))
  have hEd0 : 0 ≤ ∫ X, f X ^ 2 * distinctPairSum t₀ X ∂P :=
    integral_nonneg fun X => mul_nonneg (sq_nonneg _) (distinctPairSum_nonneg t₀ X)
  have hQb0 : 0 ≤ Qb := by
    have h1 : 0 ≤ β / N := by positivity
    positivity
  have hγle : |γ| ≤ Vol := by
    rw [abs_of_nonneg (by positivity), hγ]
    have : (n : ℝ) / (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  have hbg' : -(γ * ∫ X, f X ^ 2 * ∑ i, lap w (ParticlePosition X i) ∂P) ≤ Vol * Qb := by
    have h1 := (neg_le_abs _).trans hbg
    exact h1.trans (mul_le_mul_of_nonneg_right hγle hQb0)
  have key2 : Vol * (κ / 2 * ∫ X, f X ^ 2 * pairNegT s R X ∂P) ≤
      Vol * (N * n * (PhysicalEnergy P f + Lam * ∫ X, f X ^ 2 ∂P) + Qb) := by
    linarith [key, hbg']
  have key3 := le_of_mul_le_mul_left key2 hVol0
  rw [hκ'] at key3
  have e : β * b * ∫ X, f X ^ 2 * pairNegT s R X ∂P =
      2 * N * (β * b / N / 2 * ∫ X, f X ^ 2 * pairNegT s R X ∂P) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left key3 (by positivity)

/-- **`PAnnularShearStep`.** -/
theorem pAnnularShear : PAnnularShearStep := by
  intro d s b B lam Lam C₀ L α hP hB0 t₀ ht1 ht2
  have hP' := hP
  obtain ⟨⟨hd, hs1, hsd, hb, hlam, hLam, hC₀⟩, hL, hα0, hα1, hsα⟩ := hP'
  have hs : 0 < s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have ht : s + 1 - α ≤ t₀ := (le_max_right _ _).trans ht1.le
  obtain ⟨Cm, hCm⟩ := pFirstMoment_bound hP hB0
  set G := wellGradConst lam Lam C₀ with hGdef
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  set Cm' := max Cm 0 with hCm'
  have hCm'0 : 0 ≤ Cm' := le_max_right _ _
  refine ⟨2 * ((d : ℝ) - 1) * (1 + Lam) + 2 * L * G * Cm' + 2 * L ^ 2 + 2 * L +
    4 * L * b * s * B + 4 * L * b * s, ?_⟩
  intro N hN2 β hβ0 hβB V₀ w hV₀ h0 hw hw0 f hf hfc R hR
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hcast : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
  rw [hcast]
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hR0 : 0 < R := by linarith
  set P := macroLaw (n + 1) N s b β (pertWell V₀ w) with hPdef
  have hPeq : P = macroLaw (n + 1) N s b β (fun x => V₀ x - w x) := rfl
  have hV₀2 : ContDiff ℝ 2 V₀ := hV₀.1.of_le (by norm_cast)
  have hw2 : ContDiff ℝ 2 w := hw.1.of_le (by norm_cast)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_cast)
  have hV1 : ContDiff ℝ 1 (fun x => V₀ x - w x) := (hV₀2.sub hw2).of_le one_le_two
  refine ⟨integrable_pairNegT hN hs hsd (by positivity) hR0 hV1 hf.continuous hfc, ?_⟩
  have hF0 : 0 ≤ ∫ X, f X ^ 2 ∂P := integral_nonneg fun X => sq_nonneg _
  have hE0 : 0 ≤ PhysicalEnergy P f := integral_nonneg fun X => sq_nonneg _
  have hEd0 : 0 ≤ ∫ X, f X ^ 2 * distinctPairSum t₀ X ∂P :=
    integral_nonneg fun X => mul_nonneg (sq_nonneg _) (distinctPairSum_nonneg t₀ X)
  have hL0 : 0 ≤ L := hL
  have hCpos : 0 ≤ 2 * (n : ℝ) * (1 + Lam) + 2 * L * G * Cm' + 2 * L ^ 2 + 2 * L +
      4 * L * b * s * B + 4 * L * b * s := by positivity
  have hN2' : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
  rcases hβ0.eq_or_lt with hβz | hβpos
  · rw [← hβz]
    simp only [zero_mul, add_zero]
    exact mul_nonneg hCpos (mul_nonneg hN2' (add_nonneg hF0 hE0))
  -- first moment
  have hEm : ∫ X, f X ^ 2 * empiricalPairing X bracket ∂P ≤
      Cm' * (∫ X, f X ^ 2 ∂P + PhysicalEnergy P f) := by
    have h := hCm N hN2 β hβ0 hβB (pertWell V₀ w) ⟨V₀, w, hV₀, h0, hw, hw0, rfl⟩ f hf hfc
    have hnn : ∀ X, 0 ≤ f X ^ 2 * empiricalPairing X bracket := fun X => by
      refine mul_nonneg (sq_nonneg _) ?_
      unfold empiricalPairing
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
        (zero_le_one.trans (one_le_bracket _)))
    have hm : AEStronglyMeasurable (fun X => f X ^ 2 * empiricalPairing X bracket) P := by
      refine ((hf.continuous.pow 2).mul ?_).aestronglyMeasurable
      unfold empiricalPairing
      refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
      unfold bracket
      exact (continuous_const.add
        ((EuclidFourier.continuous_particlePosition i).norm.pow 2)).sqrt
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hm]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have hG : ∀ x, ‖gradient V₀ x‖ ≤ G * bracket x := fun x =>
    norm_gradient_le hV₀.1 hlam hLam hC₀ hV₀.2.1 hV₀.2.2 h0 x
  have hmain := shearPert_aux hN2 hs hsd hb hβpos hα0 ht ht2 hG0 hV₀2 hV₀.2.1 hG hw hf1 hfc hR
  rw [← hPeq] at hmain
  refine hmain.trans ?_
  set F := ∫ X, f X ^ 2 ∂P with hF
  set En := PhysicalEnergy P f with hEn
  set Ed := ∫ X, f X ^ 2 * distinctPairSum t₀ X ∂P with hEd
  set Em := ∫ X, f X ^ 2 * empiricalPairing X bracket ∂P with hEmdef
  set X0 := (N : ℝ) ^ 2 * (F + En) with hX0
  have hX : 0 ≤ X0 := by positivity
  have hβEd : 0 ≤ β * Ed := by positivity
  have hLbs : 0 ≤ 4 * L * b * s := by positivity
  have h1 : 2 * (N : ℝ) * ((N : ℝ) * n * (En + Lam * F)) ≤ 2 * n * (1 + Lam) * X0 := by
    have := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hN2') (add_nonneg hF0 (mul_nonneg hLam.le hE0))
    rw [hX0]; linarith
  have h2 : 2 * (N : ℝ) * (L * (G * N * Em)) ≤ 2 * L * G * Cm' * X0 := by
    have := mul_le_mul_of_nonneg_left hEm (by positivity : (0 : ℝ) ≤ 2 * L * G * N ^ 2)
    rw [hX0]; linarith
  have h3 : 2 * (N : ℝ) * (L * (N * L * F)) ≤ 2 * L ^ 2 * X0 := by
    have := mul_nonneg (mul_nonneg (sq_nonneg L) hN2') hE0
    rw [hX0]; linarith
  have h4 : 2 * (N : ℝ) * (L * N * (F + En)) ≤ 2 * L * X0 := by rw [hX0]; linarith
  have hβN : 2 * N * (2 * L * b * s * (β / N) * (Ed + (N : ℝ) ^ 2 * F)) =
      4 * L * b * s * (β * Ed) + 4 * L * b * s * β * ((N : ℝ) ^ 2 * F) := by
    field_simp; ring
  have hβF : 4 * L * b * s * β * ((N : ℝ) ^ 2 * F) ≤ 4 * L * b * s * B * X0 := by
    have h2 : (N : ℝ) ^ 2 * F ≤ X0 := by
      rw [hX0]; linarith [mul_nonneg hN2' hE0]
    have h3 : 0 ≤ (N : ℝ) ^ 2 * F := by positivity
    calc 4 * L * b * s * β * ((N : ℝ) ^ 2 * F) ≤ 4 * L * b * s * B * ((N : ℝ) ^ 2 * F) := by
          gcongr
      _ ≤ _ := by gcongr
  have h6 : 4 * L * b * s * (β * Ed) ≤
      (2 * (n : ℝ) * (1 + Lam) + 2 * L * G * Cm' + 2 * L ^ 2 + 2 * L +
        4 * L * b * s * B + 4 * L * b * s) * (β * Ed) := by
    have : 0 ≤ 2 * (n : ℝ) * (1 + Lam) + 2 * L * G * Cm' + 2 * L ^ 2 + 2 * L +
        4 * L * b * s * B := by positivity
    have h := mul_nonneg this hβEd
    linarith
  have h7 : 0 ≤ 4 * L * b * s * X0 := mul_nonneg hLbs hX
  have hsplit : 2 * (N : ℝ) * ((N : ℝ) * n * (En + Lam * F) + (L * (G * N * Em + N * L * F) +
      L * N * (F + En) + 2 * L * b * s * (β / N) * (Ed + (N : ℝ) ^ 2 * F))) =
      2 * (N : ℝ) * ((N : ℝ) * n * (En + Lam * F)) + 2 * (N : ℝ) * (L * (G * N * Em)) +
        2 * (N : ℝ) * (L * (N * L * F)) + 2 * (N : ℝ) * (L * N * (F + En)) +
        2 * N * (2 * L * b * s * (β / N) * (Ed + (N : ℝ) ^ 2 * F)) := by ring
  rw [hsplit, hβN]
  have hR : (2 * (n : ℝ) * (1 + Lam) + 2 * L * G * Cm' + 2 * L ^ 2 + 2 * L +
      4 * L * b * s * B + 4 * L * b * s) * (X0 + β * Ed) =
      2 * n * (1 + Lam) * X0 + 2 * L * G * Cm' * X0 + 2 * L ^ 2 * X0 + 2 * L * X0 +
        4 * L * b * s * B * X0 + 4 * L * b * s * X0 +
        (2 * (n : ℝ) * (1 + Lam) + 2 * L * G * Cm' + 2 * L ^ 2 + 2 * L +
          4 * L * b * s * B + 4 * L * b * s) * (β * Ed) := by ring
  rw [hR]
  linarith [h1, h2, h3, h4, hβF, h6, h7]

end RieszPoincare.Providers.PAnnular
