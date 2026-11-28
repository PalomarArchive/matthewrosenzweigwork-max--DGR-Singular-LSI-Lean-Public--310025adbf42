import RieszPoincare.Providers.LD4F.CylCalculus
import RieszPoincare.Providers.BPLimit.Hess

set_option autoImplicit false

/-!
# LD4-F `LD4FiniteNStep` (E-65; source L3900–L3917)

Proof of `LD4.LD4FiniteNStep`.  At fixed level `N = N_k` (`integral_cylW_ldIntegrand_le`),
apply N1 (`LD4.taggedCylIdentity`) with `f = g_k`, the configuration-side cylinder weight
`G = cylG = cylW ∘ μ̃` (`cylW_tagMeasure`) and `c = 1`, and divide by `N`:

* `∫ div v dμ̃ = N⁻¹(divY + div v(0))` (`integral_tagMeasure`, `divergence_eq_spatialDiv`);
* `(β/2)∬q_v d(μ̃⊗μ̃) = N⁻¹⟨∇(βH_N), Y⟩` off collisions (`inner_gradient_pair_tagField`;
  collisions are `P`-null for `β > 0`, and both sides vanish at `β = 0`);
* the mark term: `|∑ᵢ v(xᵢ−x₁)·∇b(xᵢ)| ≤ L∑ᵢ|v(xᵢ−x₁)|` since `‖∇b‖ ≤ L` (Lipschitz, with

  `−L⟨μ̃,|v|⟩`;
* the errors: `|div v(0)|·‖Φ‖∞/N`; `|D_Y G| ≤ C_G` uniformly (`exists_bound_inner_gradient_cylG`),
  giving `C_G/N`; and the `f`-derivative `(2/N)|E[fG D_Y f]| ≤ ‖Φ‖∞‖v‖∞(1 + ℰ)/√N`, using
  `|f||∇f| ≤ (f² + |∇f|²)/2`, `E f² = 1` and `|Y| ≤ √N‖v‖∞`.  This carries the factor `‖G‖∞`

  `ℰ_k → 0` (only boundedness is needed) and `N_k → ∞` give `ε_k → 0`.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.LD4F

open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.BPFixed
open RieszPoincare.Providers.LD4 RieszPoincare.Providers.BPLimit
open RieszPoincare.Providers.WholeMain (testMeasure)
open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore RieszPoincare.EuclidLimFirst
open RieszPoincare.EuclidIBP

variable {d N : ℕ}

/-- `|Y| ≤ √N‖v‖∞` for the tagged field.

Copy-adaptation of `EuclidLimFirst.norm_commonField_le`
(`RieszPoincare/Providers/EuclidLimFirst/FiniteN.lean`, sha256
`bea2c3aee22e49c2643316221fe12e50dae8c09aaf1decfd4a20a900edc8e0d7`).  Substitutions:
`commonField v` ↦ `tagField hN v`, `particlePosition_commonField'` ↦ `particlePosition_tagField`,
`norm_sq_config` ↦ `RieszPoincare.WholeTail.norm_sq_config`. -/
theorem norm_tagField_le (hN : 0 < N) {v : OneParticle d → OneParticle d} {V : ℝ}
    (hV : ∀ x, ‖v x‖ ≤ V) (X : ParticleConfig d N) :
    ‖tagField hN v X‖ ≤ Real.sqrt N * V := by
  have hV0 : 0 ≤ V := (norm_nonneg _).trans (hV 0)
  have h2 : ‖tagField hN v X‖ ^ 2 ≤ (Real.sqrt N * V) ^ 2 := by
    rw [RieszPoincare.WholeTail.norm_sq_config, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    calc ∑ i, ‖ParticlePosition (tagField hN v X) i‖ ^ 2 ≤ ∑ _i : Fin N, V ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            rw [particlePosition_tagField]
            exact pow_le_pow_left₀ (norm_nonneg _) (hV _) 2
      _ = N * V ^ 2 := by simp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-- The mark bound `|⟨v, ∇b(x)⟩| ≤ L|v|` for an `L`-Lipschitz `b`, `L ≥ 0`. -/
theorem abs_inner_gradient_le {b : OneParticle d → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : LipschitzWith L.toNNReal b) (w x : OneParticle d) :
    |⟪w, gradient b x⟫| ≤ L * ‖w‖ := by
  rw [real_inner_comm, inner_gradient_eq_fderiv, ← Real.norm_eq_abs]
  refine ((fderiv ℝ b x).le_opNorm w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hlip
  rwa [Real.coe_toNNReal _ hL] at this

/-- **LD4-F at a fixed level `N`** (conditional helper: the test, the drift and the weight are
explicit, the bound `C_G` on `D_Y G` is a premise discharged by
`exists_bound_inner_gradient_cylG`). -/
theorem integral_cylW_ldIntegrand_le (hN : 0 < N) (hd : 0 < d) {s bds β L σ : ℝ}
    (hs : 0 < s) (hbds : 0 < bds) (hβ : 0 ≤ β) (hL : 0 ≤ L) (hσ : |σ| ≤ 1)
    {b : OneParticle d → ℝ} (hb : ContDiff ℝ 1 b) (hlip : LipschitzWith L.toNNReal b)
    (hb1 : ∫ x, Real.exp (b x) = 1)
    {v : OneParticle d → OneParticle d} (hv : ContDiff ℝ 1 v) {V : ℝ} (hV : ∀ x, ‖v x‖ ≤ V)
    {f : ParticleConfig d N → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hf1 : ∫ X, f X ^ 2 ∂(bpLaw d N s bds β b) = 1)
    {n : ℕ} {φ : Fin n → OneParticle d → ℝ} {Φ : (Fin n → ℝ) → ℝ}
    (hφ : ∀ l, ContDiff ℝ 1 (φ l) ∧ ∀ x, 0 ≤ φ l x) (hΦ : ContDiff ℝ 1 Φ)
    {M : ℝ} (hM : ∀ y, Φ y ≤ M) (hΦ0 : ∀ y, 0 ≤ Φ y)
    {CG : ℝ} (hCG : ∀ X, |⟪gradient (cylG hN φ Φ) X, tagField hN v X⟫| ≤ CG) :
    ∫ X, cylW φ Φ (tagMeasure X) * ldIntegrand s bds β L σ v (tagMeasure X)
        ∂(testMeasure (bpLaw d N s bds β b) f) ≤
      (N : ℝ)⁻¹ * (M * |spatialDiv v 0| + CG +
        Real.sqrt N * (M * V * (1 + PhysicalEnergy (bpLaw d N s bds β b) f))) := by
  set P := bpLaw d N s bds β b with hPdef
  have hc : 0 ≤ s * bds * β := by positivity
  have : IsProbabilityMeasure P :=
    (RieszPoincare.Providers.Norm.gibbsLaw_expRef_isProbability (N := N) hd hs hc b hb1).1
  set G := cylG hN φ Φ with hGdef
  have hG : ContDiff ℝ 1 G := contDiff_cylG hN (fun l => (hφ l).1) hΦ
  have hG0 : ∀ X, 0 ≤ G X := fun X => hΦ0 _
  have hGM : ∀ X, G X ≤ M := fun X => hM _
  have hM0 : 0 ≤ M := (hΦ0 0).trans (hM 0)
  have hGc : ∀ X, 0 < G X + 1 := fun X => by linarith [hG0 X]
  obtain ⟨iW, iP, E⟩ := taggedCylIdentity hd hN hs hc b hb hb1 v hv f hf hfc G hG zero_le_one hGc
  set Y := tagField hN v with hYdef
  set rel : Fin N → ParticleConfig d N → OneParticle d :=
    fun j X => ParticlePosition X j - ParticlePosition X ⟨0, hN⟩ with hrel
  set wellY : ParticleConfig d N → ℝ := fun X =>
    ∑ i, ⟪v (ParticlePosition X i - ParticlePosition X ⟨0, hN⟩),
      gradient b (ParticlePosition X i)⟫ with hwellY
  set pairY : ParticleConfig d N → ℝ := fun X =>
    ⟪gradient (PairInteraction (N := N) s (s * bds * β) 0) X, Y X⟫ with hpairY
  set divY : ParticleConfig d N → ℝ := fun X =>
    ∑ i, spatialDiv v (ParticlePosition X i - ParticlePosition X ⟨0, hN⟩) - spatialDiv v 0
    with hdivY
  set nv : ParticleConfig d N → ℝ := fun X =>
    ∑ j, ‖v (ParticlePosition X j - ParticlePosition X ⟨0, hN⟩)‖ with hnv
  have iW' : Integrable (fun X => f X ^ 2 * G X * wellY X) P := iW
  have iP' : Integrable (fun X => f X ^ 2 * G X * pairY X) P := iP
  have E' : -∫ X, f X ^ 2 * G X * wellY X ∂P
      = ∫ X, f X ^ 2 * G X * divY X ∂P
        + 2 * ∫ X, f X * G X * ⟪gradient f X, Y X⟫ ∂P
        + ∫ X, f X ^ 2 * ⟪gradient G X, Y X⟫ ∂P
        - ∫ X, f X ^ 2 * G X * pairY X ∂P := E
  -- continuity and integrability
  have hrelC : ∀ j, Continuous (rel j) := fun j =>
    (RieszPoincare.WholeTail.contDiff_particlePosition j).continuous.sub
      (RieszPoincare.WholeTail.contDiff_particlePosition _).continuous
  have hfC : Continuous f := hf.continuous
  have hGC : Continuous G := hG.continuous
  have hYC : Continuous Y := (contDiff_tagField hN hv).continuous
  have hDC : Continuous divY :=
    (continuous_finsetSum _ fun i _ => (continuous_spatialDiv hv).comp (hrelC i)).sub
      continuous_const
  have hnvC : Continuous nv :=
    continuous_finsetSum _ fun j _ => (hv.continuous.comp (hrelC j)).norm
  have hIf : Continuous fun X => ⟪gradient f X, Y X⟫ := continuous_inner_gradient_field hf hYC
  have hIG : Continuous fun X => ⟪gradient G X, Y X⟫ := continuous_inner_gradient_field hG hYC
  have hgradC : Continuous fun X => ‖gradient f X‖ := by
    have : Continuous fun X => (InnerProductSpace.toDual ℝ (ParticleConfig d N)).symm
        (fderiv ℝ f X) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
    exact this.norm
  have hgradc : HasCompactSupport fun X => ‖gradient f X‖ := by
    have h1 : HasCompactSupport fun X => (InnerProductSpace.toDual ℝ (ParticleConfig d N)).symm
        (fderiv ℝ f X) :=
      (hfc.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ (ParticleConfig d N)).symm)
        (map_zero _)
    exact h1.norm
  have iDiv : Integrable (fun X => f X ^ 2 * G X * divY X) P := by
    have := integrable_mul_of_compact (P := P) hfC hfc (hfC.mul (hGC.mul hDC))
    refine this.congr (ae_of_all _ fun X => ?_); simp only [Pi.mul_apply]; ring
  have iG : Integrable (fun X => f X ^ 2 * G X) P := by
    have := integrable_mul_of_compact (P := P) hfC hfc (hfC.mul hGC)
    refine this.congr (ae_of_all _ fun X => ?_); simp only [Pi.mul_apply]; ring
  have iNv : Integrable (fun X => f X ^ 2 * G X * nv X) P := by
    have := integrable_mul_of_compact (P := P) hfC hfc (hfC.mul (hGC.mul hnvC))
    refine this.congr (ae_of_all _ fun X => ?_); simp only [Pi.mul_apply]; ring
  have iF : Integrable (fun X => f X * G X * ⟪gradient f X, Y X⟫) P := by
    have := integrable_mul_of_compact (P := P) hfC hfc (hGC.mul hIf)
    refine this.congr (ae_of_all _ fun X => ?_); simp only [Pi.mul_apply]; ring
  have iDG : Integrable (fun X => f X ^ 2 * ⟪gradient G X, Y X⟫) P := by
    have := integrable_mul_of_compact (P := P) hfC hfc (hfC.mul hIG)
    refine this.congr (ae_of_all _ fun X => ?_); simp only [Pi.mul_apply]; ring
  have iF2 : Integrable (fun X => f X ^ 2) P := by
    have := integrable_mul_of_compact (P := P) hfC hfc hfC
    refine this.congr (ae_of_all _ fun X => ?_); ring
  have iGr2 : Integrable (fun X => ‖gradient f X‖ ^ 2) P := by
    have := integrable_mul_of_compact (P := P) hgradC hgradc hgradC
    refine this.congr (ae_of_all _ fun X => ?_); ring
  -- the pointwise identity, off collisions (or at `β = 0`)
  have hcoll : ∀ᵐ X ∂P, β = 0 ∨ X ∉ CollisionSet d N := by
    rcases hβ.eq_or_lt with h0 | hpos
    · exact Eventually.of_forall fun X => Or.inl h0.symm
    · have hnull : P (CollisionSet d N) = 0 :=
        RieszPoincare.EuclidIBP.gibbsLaw_collisionSet_eq_zero hN hs (by positivity)
          (fun x => -b x) hb.continuous.neg
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with X hX using Or.inr hX
  have hae : ∀ᵐ X ∂P,
      f X ^ 2 * (cylW φ Φ (tagMeasure X) * ldIntegrand s bds β L σ v (tagMeasure X)) =
        (N : ℝ)⁻¹ * (σ * (f X ^ 2 * G X * divY X) + σ * spatialDiv v 0 * (f X ^ 2 * G X)
          - σ * (f X ^ 2 * G X * pairY X) - L * (f X ^ 2 * G X * nv X)) := by
    filter_upwards [hcoll] with X hX
    have hp := inner_gradient_pair_tagField hN hs hbds v hX
    simp only [pairForce] at hp
    rw [cylW_tagMeasure hN Φ (fun l => (hφ l).2) X]
    unfold ldIntegrand ldDefect
    rw [integral_tagMeasure hN X, integral_tagMeasure hN X, integral_prod_tagMeasure hN X,
      divergence_eq_spatialDiv]
    simp only [hpairY, hdivY, hnv, hYdef, hp]
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
    ring
  have i1 : Integrable (fun X => σ * (f X ^ 2 * G X * divY X)
      + σ * spatialDiv v 0 * (f X ^ 2 * G X)) P :=
    (iDiv.const_mul σ).add (iG.const_mul _)
  have i2 : Integrable (fun X => σ * (f X ^ 2 * G X * divY X)
      + σ * spatialDiv v 0 * (f X ^ 2 * G X) - σ * (f X ^ 2 * G X * pairY X)) P :=
    i1.sub (iP'.const_mul σ)
  rw [integral_testMeasure P hfC, integral_congr_ae hae, integral_const_mul,
    integral_sub i2 (iNv.const_mul L), integral_sub i1 (iP'.const_mul σ),
    integral_add (iDiv.const_mul σ) (iG.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul]
  -- the mark term is nonpositive
  have hmark : 0 ≤ σ * ∫ X, f X ^ 2 * G X * wellY X ∂P + L * ∫ X, f X ^ 2 * G X * nv X ∂P := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (iW'.const_mul σ)
      (iNv.const_mul L)]
    refine integral_nonneg fun X => ?_
    have hw : |wellY X| ≤ L * nv X := by
      simp only [hwellY, hnv, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => abs_inner_gradient_le hL hlip _ _)
    have hsw : |σ * wellY X| ≤ L * nv X := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hσ).trans hw
    have hfg : 0 ≤ f X ^ 2 * G X := mul_nonneg (sq_nonneg _) (hG0 X)
    have : σ * (f X ^ 2 * G X * wellY X) + L * (f X ^ 2 * G X * nv X) =
        (f X ^ 2 * G X) * (σ * wellY X + L * nv X) := by ring
    rw [this]
    exact mul_nonneg hfg (by linarith [neg_abs_le (σ * wellY X)])
  -- the error terms
  have hσx : ∀ x : ℝ, |σ * x| ≤ |x| := fun x => by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hσ
  have hIG0 : 0 ≤ ∫ X, f X ^ 2 * G X ∂P :=
    integral_nonneg fun X => mul_nonneg (sq_nonneg _) (hG0 X)
  have hIGM : ∫ X, f X ^ 2 * G X ∂P ≤ M := by
    calc ∫ X, f X ^ 2 * G X ∂P ≤ ∫ X, M * f X ^ 2 ∂P :=
          integral_mono iG (iF2.const_mul M) fun X => by
            simp only; rw [mul_comm M]
            exact mul_le_mul_of_nonneg_left (hGM X) (sq_nonneg _)
      _ = M := by rw [integral_const_mul, hf1, mul_one]
  have hDG : |∫ X, f X ^ 2 * ⟪gradient G X, Y X⟫ ∂P| ≤ CG := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ X, f X ^ 2 * ⟪gradient G X, Y X⟫ ∂P‖ ≤ ∫ X, CG * f X ^ 2 ∂P :=
          norm_integral_le_of_norm_le (iF2.const_mul CG) (ae_of_all _ fun X => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm CG]
            exact mul_le_mul_of_nonneg_left (hCG X) (sq_nonneg _))
      _ = CG := by rw [integral_const_mul, hf1, mul_one]
  set ℰ := PhysicalEnergy P f with hℰ
  have hℰ' : ℰ = ∫ X, ‖gradient f X‖ ^ 2 ∂P := rfl
  have hFb : |∫ X, f X * G X * ⟪gradient f X, Y X⟫ ∂P| ≤
      M * (Real.sqrt N * V) / 2 * (1 + ℰ) := by
    rw [← Real.norm_eq_abs]
    have hc0 : 0 ≤ M * (Real.sqrt N * V) / 2 := by
      have := (norm_nonneg _).trans (hV 0); positivity
    have i3 : Integrable (fun X => f X ^ 2 + ‖gradient f X‖ ^ 2) P := iF2.add iGr2
    have i4 : Integrable (fun X => M * (Real.sqrt N * V) / 2 * (f X ^ 2 + ‖gradient f X‖ ^ 2))
        P := i3.const_mul (M * (Real.sqrt N * V) / 2)
    calc ‖∫ X, f X * G X * ⟪gradient f X, Y X⟫ ∂P‖
        ≤ ∫ X, M * (Real.sqrt N * V) / 2 * (f X ^ 2 + ‖gradient f X‖ ^ 2) ∂P :=
          norm_integral_le_of_norm_le i4 (ae_of_all _ fun X => by
            rw [Real.norm_eq_abs]
            have hi : |⟪gradient f X, Y X⟫| ≤ ‖gradient f X‖ * (Real.sqrt N * V) :=
              (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (norm_tagField_le hN hV X) (norm_nonneg _))
            have h2 : |f X| * ‖gradient f X‖ ≤ (f X ^ 2 + ‖gradient f X‖ ^ 2) / 2 := by
              nlinarith [sq_nonneg (|f X| - ‖gradient f X‖), sq_abs (f X)]
            calc |f X * G X * ⟪gradient f X, Y X⟫| = |f X| * G X * |⟪gradient f X, Y X⟫| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (hG0 X)]
              _ ≤ |f X| * M * (‖gradient f X‖ * (Real.sqrt N * V)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (hGM X) (abs_nonneg _)) hi
                    (abs_nonneg _) (mul_nonneg (abs_nonneg _) hM0)
              _ = M * (Real.sqrt N * V) * (|f X| * ‖gradient f X‖) := by ring
              _ ≤ M * (Real.sqrt N * V) * ((f X ^ 2 + ‖gradient f X‖ ^ 2) / 2) :=
                  mul_le_mul_of_nonneg_left h2 (by linarith)
              _ = M * (Real.sqrt N * V) / 2 * (f X ^ 2 + ‖gradient f X‖ ^ 2) := by ring)
      _ = M * (Real.sqrt N * V) / 2 * (1 + ℰ) := by
          rw [integral_const_mul, integral_add iF2 iGr2, hf1, hℰ']
  have hsd : σ * spatialDiv v 0 * ∫ X, f X ^ 2 * G X ∂P ≤ M * |spatialDiv v 0| := by
    calc σ * spatialDiv v 0 * ∫ X, f X ^ 2 * G X ∂P
        ≤ |σ * (spatialDiv v 0 * ∫ X, f X ^ 2 * G X ∂P)| := by rw [← mul_assoc]; exact le_abs_self _
      _ ≤ |spatialDiv v 0 * ∫ X, f X ^ 2 * G X ∂P| := hσx _
      _ = |spatialDiv v 0| * ∫ X, f X ^ 2 * G X ∂P := by rw [abs_mul, abs_of_nonneg hIG0]
      _ ≤ |spatialDiv v 0| * M := mul_le_mul_of_nonneg_left hIGM (abs_nonneg _)
      _ = M * |spatialDiv v 0| := mul_comm _ _
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hNr.le)
  have e1 := neg_abs_le (σ * ∫ X, f X * G X * ⟪gradient f X, Y X⟫ ∂P)
  have e2 := hσx (∫ X, f X * G X * ⟪gradient f X, Y X⟫ ∂P)
  have e3 := neg_abs_le (σ * ∫ X, f X ^ 2 * ⟪gradient G X, Y X⟫ ∂P)
  have e4 := hσx (∫ X, f X ^ 2 * ⟪gradient G X, Y X⟫ ∂P)
  have hfin : M * (Real.sqrt N * V) / 2 * (1 + ℰ) * 2 = Real.sqrt N * (M * V * (1 + ℰ)) := by
    ring
  set Idiv := ∫ X, f X ^ 2 * G X * divY X ∂P
  set Ipair := ∫ X, f X ^ 2 * G X * pairY X ∂P
  set Iwell := ∫ X, f X ^ 2 * G X * wellY X ∂P
  set Inv := ∫ X, f X ^ 2 * G X * nv X ∂P
  set IF := ∫ X, f X * G X * ⟪gradient f X, Y X⟫ ∂P
  set IDG := ∫ X, f X ^ 2 * ⟪gradient G X, Y X⟫ ∂P
  set IG := ∫ X, f X ^ 2 * G X ∂P
  have hE2 : Idiv - Ipair = -Iwell - 2 * IF - IDG := by linarith
  have hkey : σ * Idiv + σ * spatialDiv v 0 * IG - σ * Ipair - L * Inv =
      -(σ * Iwell + L * Inv) - 2 * (σ * IF) - σ * IDG + σ * spatialDiv v 0 * IG := by
    linear_combination σ * hE2
  rw [hkey]
  linarith

end RieszPoincare.Providers.LD4F
