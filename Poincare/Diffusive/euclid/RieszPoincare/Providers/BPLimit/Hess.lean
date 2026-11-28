import RieszPoincare.Providers.BPLimit.Interfaces
import RieszPoincare.Providers.EuclidMacroCore.EuMoment
import RieszPoincare.Providers.EuclidFourier.ShearFinite
import RieszPoincare.Providers.BPDrift.Hessian
import RieszPoincare.Providers.BoundedProfile.FailingTest

set_option autoImplicit false

/-!
# LD-1H: the shear bounds under the lower-Hessian alternative (E-55)

`bpShearMomentHess : BPShearMomentHessStep` (source L3780–L3790: "Under the lower-Hessian bound
each one-body source is bounded below by `−CκN`").

The BP law is the macroscopic law with well `V = −b` (`bpLaw_eq_macroLaw`, coupling
`s·b_{d,s}·β = β·b_{d,s}·s`).  `HessLowerAlt κ b` gives `D²(−b) ≤ κ` pointwise
(`BPDrift.hess_neg_le`), and `|∇b| ≤ L` gives `−b ∈ SmoothWell d 0 L Λ` with
`Λ = max(κ, L, 1)` (`smoothWell_neg`).  No confinement is needed: the second clause of
`SmoothWell` holds with `λ = 0, C₀ = L`, and `finiteCutoff_bound` places no sign condition on `λ`.

* **Moment** (`bpMoment_hess`): copy-adapted from the same-root audited
  `RieszPoincare/Providers/EuclidMacroCore/EuMoment.lean` (theorem `euMoment`, file sha256
  062c5ea645d0a0164a0f3f72aadde91cce9a985a752a267628bed1764acc7000).  Substitutions:
  * the statement: the `EuMomentStmt` binders are replaced by `BPParams`, `t ∈ (s,d)` and the BP
    data, and the right side `C(ℰ + (Λ+β)E f²)` by `K(E f² + ℰ)`;
  * the well: `Λ' := max Lam (wellGradConst …)` and `κ := Λ'/Lam` are replaced by
    `Λ := max (max κ L) 1`, `hSW := smoothWell_of_wellAssumptions …` by `smoothWell_neg …`, and
    the probability argument (`ray_lower_bound`, `integrable_exp_neg`) by `bpLaw_isProbability`;
  * `K` is rebuilt with `B' = max B 0` in place of `Lam + β`, and `eumoment_arith` is replaced
    by `moment_arith`;
  * the law is rewritten to `macroLaw … (−b)` first (`bpLaw_eq_macroLaw`).
  The lemmas `eumoment_pt` and `distinctPairSum_le` are used as they are.
* **Annulus** (`bpAnnular_hess`): from the audited `EuclidFourier.shearFinite_aux` with
  `Lam = max κ 0` for `β > 0`.  Integrability (needed also at `β = 0`) is `integrable_sq_pairNegT`,
  copied from step (I) of the proof of `shearFinite_aux` (same file, `EuclidFourier/ShearFinite.lean`,
  sha256 89c4a2364ff0872534dc2db84452dbada27b1d01c333b24957fd951c5bdc2d1f).  Substitutions: `hc.le` replaced by `hc`, `hf.continuous`
  replaced by `hf`, and the surrounding `have` turned into a lemma.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.BPLimit

open RieszPoincare.Providers.BoundedProfile
open RieszPoincare.Providers.WholeMain (testMeasure)
open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore RieszPoincare.EuclidFourier
open RieszPoincare.WholeTail RieszPoincare.WholeTail.Kraichnan

variable {d : ℕ}

lemma bpLaw_eq_macroLaw (N : ℕ) (s bds β : ℝ) (b : OneParticle d → ℝ) :
    bpLaw d N s bds β b = macroLaw d N s bds β (fun x => -b x) := by
  rw [macroLaw, show β * bds * s = s * bds * β by ring]

lemma norm_gradient_eq' {f : OneParticle d → ℝ} (x : OneParticle d) :
    ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  simp [gradient]

/-- `−b` is a `SmoothWell` with `λ = 0`, `C₀ = L`, `Λ ≥ max(κ, L)`. -/
lemma smoothWell_neg {b : OneParticle d → ℝ} {L κ Λ : ℝ} (hb : ContDiff ℝ ∞ b) (hL : 0 ≤ L)
    (hLip : LipschitzWith L.toNNReal b)
    (hH : ∀ x u, fderiv ℝ (fderiv ℝ fun y => -b y) x u u ≤ κ * ‖u‖ ^ 2)
    (hκΛ : κ ≤ Λ) (hLΛ : L ≤ Λ) : SmoothWell d 0 L Λ (fun y => -b y) := by
  have hg : ∀ x, ‖gradient (fun y => -b y) x‖ ≤ L := fun x => by
    have e : fderiv ℝ (fun y => -b y) x = -fderiv ℝ b x := fderiv_neg
    rw [norm_gradient_eq', e, norm_neg]
    have := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hLip
    rwa [Real.coe_toNNReal _ hL] at this
  refine ⟨hb.neg, fun x => ?_, fun x => ?_, fun x u => ?_⟩
  · have hbr : 0 < bracket x := lt_of_lt_of_le one_pos (one_le_bracket x)
    have h1 : ‖gradient (bracket (d := d)) x‖ ≤ 1 := by
      rw [gradient_bracket, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hbr,
        inv_mul_le_iff₀ hbr, mul_one]
      calc ‖x‖ = |‖x‖| := (abs_of_nonneg (norm_nonneg _)).symm
        _ ≤ bracket x := Real.abs_le_sqrt (by linarith)
    have h2 := abs_real_inner_le_norm (gradient (fun y => -b y) x)
      (gradient (bracket (d := d)) x)
    have h3 : ‖gradient (fun y => -b y) x‖ * ‖gradient (bracket (d := d)) x‖ ≤ L :=
      (mul_le_mul (hg x) h1 (norm_nonneg _) hL).trans (le_of_eq (mul_one L))
    have := (abs_le.1 (h2.trans h3)).1
    linarith
  · exact (hg x).trans (hLΛ.trans (le_mul_of_one_le_right (hL.trans hLΛ) (one_le_bracket x)))
  · exact (hH x u).trans (mul_le_mul_of_nonneg_right hκΛ (sq_nonneg _))

/-- Final arithmetic of `bpMoment_hess`. -/
lemma moment_arith {A ci Λ β B b C c' En I0 n : ℝ} (hA : 0 ≤ A) (hci : 0 ≤ ci) (hΛ : 0 ≤ Λ)
    (hβ : 0 ≤ β) (hβB : β ≤ B) (hb : 0 ≤ b) (hC : 0 ≤ C) (hc' : 0 ≤ c') (hEn : 0 ≤ En)
    (hI0 : 0 ≤ I0) (hn : 0 ≤ n) :
    A * ((n + 1) * ci * (2 * En) + ci * Λ * ((n + 1) * I0) + 2 * β * b * C * I0) +
        β * c' * I0 ≤
      (A * (2 * (n + 1) * ci + ci * Λ * (n + 1) + 2 * B * b * C) + B * c') * (I0 + En) := by
  have hB : 0 ≤ B := hβ.trans hβB
  have hBβ : 0 ≤ B - β := by linarith
  have e : (A * (2 * (n + 1) * ci + ci * Λ * (n + 1) + 2 * B * b * C) + B * c') * (I0 + En) -
      (A * ((n + 1) * ci * (2 * En) + ci * Λ * ((n + 1) * I0) + 2 * β * b * C * I0) +
        β * c' * I0) =
      A * (2 * (n + 1) * ci) * I0 + A * (ci * Λ * (n + 1)) * En +
        A * (2 * b * C) * ((B - β) * I0 + B * En) + c' * ((B - β) * I0 + B * En) := by ring
  have hX : 0 ≤ (B - β) * I0 + B * En := add_nonneg (mul_nonneg hBβ hI0) (mul_nonneg hB hEn)
  have h1 : 0 ≤ A * (2 * (n + 1) * ci) * I0 := by positivity
  have h2 : 0 ≤ A * (ci * Λ * (n + 1)) * En := by positivity
  have h3 : 0 ≤ A * (2 * b * C) * ((B - β) * I0 + B * En) := by positivity
  have h4 : 0 ≤ c' * ((B - β) * I0 + B * En) := by positivity
  linarith

/-- **The `t`-moment under the lower-Hessian alternative** (`eq:eumoment` for the well `−b`). -/
theorem bpMoment_hess {s bds B L κ t : ℝ} (hP : BPParams d s bds) (hst : s < t)
    (htd : t < d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ b : OneParticle d → ℝ, ContDiff ℝ ∞ b → 0 ≤ L → LipschitzWith L.toNNReal b →
      ∫ x, Real.exp (b x) = 1 → HessLowerAlt κ b →
    ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ENNReal.ofReal (β / (N : ℝ) ^ 2) *
          ∫⁻ X, ENNReal.ofReal (f X ^ 2 * distinctPairSum t X) ∂(bpLaw d N s bds β b)
        ≤ ENNReal.ofReal (K * (∫ X, f X ^ 2 ∂(bpLaw d N s bds β b) +
            PhysicalEnergy (bpLaw d N s bds β b) f)) := by
  obtain ⟨hd, hs, hsd, hb⟩ := hP
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 0 < s := by push_cast at hs; linarith
  set ξ : ℝ := 2 + s - t with hξ
  have hcast : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
  have hξ0 : 0 < ξ := by rw [hξ]; rw [hcast] at hs htd; linarith
  have hξ2 : ξ < 2 := by rw [hξ]; linarith
  obtain ⟨c, c₁, C, hc, hc₁, -, hC, hpair⟩ := softmaxPair_trunc hn hs hst htd hξ
  set Λ := max (max κ L) 1 with hΛdef
  set ci := cInf n ξ with hci_def
  set B' := max B 0 with hB'def
  have hci : 0 ≤ ci := (cM_nonneg (n := n) ξ 1).trans (cM_le_cInf hξ0 1)
  have hΛ0 : 0 ≤ Λ := le_trans zero_le_one (le_max_right _ _)
  have hB' : 0 ≤ B' := le_max_right _ _
  have hbc : 0 < bds * c := mul_pos hb hc
  have hct : 0 ≤ c₁ ^ (-t) := Real.rpow_nonneg hc₁.le _
  set K := (bds * c)⁻¹ * (2 * (n + 1) * ci + ci * Λ * (n + 1) + 2 * B' * bds * C) +
    B' * c₁ ^ (-t) with hKdef
  have hK : 0 ≤ K := by
    have : 0 ≤ (bds * c)⁻¹ := inv_nonneg.2 hbc.le
    positivity
  refine ⟨K, hK, fun N hN2 β hβ0 hβB b hbs hL hLip hint hHess f hf hfc => ?_⟩
  have hN : 0 < N := by omega
  have hκΛ : κ ≤ Λ := (le_max_left _ _).trans (le_max_left _ _)
  have hLΛ : L ≤ Λ := (le_max_right κ L).trans (le_max_left _ _)
  have hSW := smoothWell_neg hbs hL hLip (RieszPoincare.Providers.BPDrift.hess_neg_le hbs hHess) hκΛ hLΛ
  have hPprob : IsProbabilityMeasure (bpLaw (n + 1) N s bds β b) :=
    bpLaw_isProbability (by omega) hs0 (by positivity) hint
  rw [bpLaw_eq_macroLaw] at hPprob ⊢
  set P := macroLaw (n + 1) N s bds β (fun x => -b x) with hP
  obtain ⟨Bf, hBf⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have hfi : Integrable (fun X => f X ^ 2) P := by
    refine Integrable.of_bound ((hf.continuous.pow 2).aestronglyMeasurable) (Bf ^ 2)
      (Eventually.of_forall fun X => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := hBf X
    rw [Real.norm_eq_abs] at this
    nlinarith [abs_nonneg (f X), sq_abs (f X)]
  set I0 := ∫ X, f X ^ 2 ∂P with hI0def
  set En := PhysicalEnergy P f with hEndef
  have hI0 : 0 ≤ I0 := integral_nonneg fun X => sq_nonneg _
  have hEn : 0 ≤ En := integral_nonneg fun X => sq_nonneg _
  rcases hβ0.eq_or_lt with hβ | hβ
  · subst hβ
    simp
  -- the finite-cutoff bound at `a = 0`, then `M → ∞`
  set IA := ∫ X, f X ^ 2 * softmaxMean 0 (radii X) ∂P
  set Bnd := (n + 1) * ci * (2 * En + (0 : ℝ) ^ 2 / 2 * I0) +
    ci * Λ * ((n + 1) * I0 + (0 : ℝ) / 2 * IA) + 2 * β * bds * C * I0 with hBnd
  have key : ∀ k : ℕ, ∫⁻ X, ENNReal.ofReal (β * bds / N * c *
        (f X ^ 2 * WholeTail.closePairSum 0 t c₁ X)) ∂P
      ≤ ENNReal.ofReal (Bnd + β * bds / N * (s * (n + s + 2)) *
          ∫ X, errM n N ξ s ((k : ℝ) + 1) 0 f X ∂P) := fun k =>
    finiteCutoff_bound hn hN hs0 hξ hξ0 hξ2 htd hb hβ le_rfl zero_le_one hC hc.le hpair
      (M := (k : ℝ) + 1) (by have := k.cast_nonneg (α := ℝ); linarith) hSW hf hfc
  have hT : Tendsto (fun k : ℕ => ENNReal.ofReal (Bnd + β * bds / N * (s * (n + s + 2)) *
      ∫ X, errM n N ξ s ((k : ℝ) + 1) 0 f X ∂P)) atTop (𝓝 (ENNReal.ofReal Bnd)) := by
    have h := (tendsto_integral_errM hN hn hξ hξ0 hξ2 hs0 (by positivity : 0 ≤ β * bds * s) htd
      (hSW.1.of_le (by norm_cast)) hf.continuous hfc 0).const_mul
        (β * bds / N * (s * (n + s + 2)))
    have h2 := (tendsto_const_nhds (x := Bnd)).add h
    rw [mul_zero, add_zero] at h2
    exact (ENNReal.continuous_ofReal.tendsto _).comp h2
  have hlim := ge_of_tendsto' hT key
  have he : Bnd = (n + 1) * ci * (2 * En) + ci * Λ * ((n + 1) * I0) + 2 * β * bds * C * I0 := by
    simp only [hBnd]; ring
  have hBnd0 : 0 ≤ Bnd := by
    rw [he]
    have h1 : 0 ≤ (n + 1) * ci * (2 * En) :=
      mul_nonneg (mul_nonneg (by positivity) hci) (by linarith)
    have h2 : 0 ≤ ci * Λ * ((n + 1) * I0) :=
      mul_nonneg (mul_nonneg hci hΛ0) (mul_nonneg (by positivity) hI0)
    have h3 : 0 ≤ 2 * β * bds * C * I0 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hβ.le) hb.le) hC) hI0
    linarith
  have hfin : (bds * c)⁻¹ * Bnd + β * c₁ ^ (-t) * I0 ≤ K * (I0 + En) := by
    rw [he]
    exact moment_arith (inv_nonneg.2 hbc.le) hci hΛ0 hβ.le (hβB.trans (le_max_left _ _)) hb.le
      hC hct hEn hI0 (Nat.cast_nonneg n)
  -- pointwise comparison
  have hpt : ∀ X : ParticleConfig (n + 1) N,
      ENNReal.ofReal (β / (N : ℝ) ^ 2 * (f X ^ 2 * distinctPairSum t X)) ≤
        ENNReal.ofReal (bds * c)⁻¹ * ENNReal.ofReal (β * bds / N * c *
            (f X ^ 2 * WholeTail.closePairSum 0 t c₁ X)) +
          ENNReal.ofReal (β * c₁ ^ (-t) * f X ^ 2) := by
    intro X
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hbc.le)]
    exact le_trans (ENNReal.ofReal_le_ofReal (eumoment_pt hN hb hc hβ.le (sq_nonneg (f X))
      (distinctPairSum_le (le_trans hs0.le hst.le) hc₁ X))) ENNReal.ofReal_add_le
  have hm2 : Measurable fun X : ParticleConfig (n + 1) N =>
      ENNReal.ofReal (β * c₁ ^ (-t) * f X ^ 2) :=
    (measurable_const.mul (hf.continuous.measurable.pow_const 2)).ennreal_ofReal
  have hβN : 0 ≤ β / (N : ℝ) ^ 2 := by positivity
  calc ENNReal.ofReal (β / (N : ℝ) ^ 2) *
          ∫⁻ X, ENNReal.ofReal (f X ^ 2 * distinctPairSum t X) ∂P
      = ∫⁻ X, ENNReal.ofReal (β / (N : ℝ) ^ 2 * (f X ^ 2 * distinctPairSum t X)) ∂P :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm.trans
          (lintegral_congr fun X => (ENNReal.ofReal_mul hβN).symm)
    _ ≤ ∫⁻ X, (ENNReal.ofReal (bds * c)⁻¹ * ENNReal.ofReal (β * bds / N * c *
            (f X ^ 2 * WholeTail.closePairSum 0 t c₁ X)) +
          ENNReal.ofReal (β * c₁ ^ (-t) * f X ^ 2)) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal (bds * c)⁻¹ * ∫⁻ X, ENNReal.ofReal (β * bds / N * c *
            (f X ^ 2 * WholeTail.closePairSum 0 t c₁ X)) ∂P +
          ∫⁻ X, ENNReal.ofReal (β * c₁ ^ (-t) * f X ^ 2) ∂P := by
        rw [lintegral_add_right _ hm2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (bds * c)⁻¹ * ENNReal.ofReal Bnd +
          ENNReal.ofReal (β * c₁ ^ (-t) * I0) := by
        gcongr
        rw [← ofReal_integral_eq_lintegral_ofReal (hfi.const_mul _)
          (Eventually.of_forall fun X => mul_nonneg (mul_nonneg hβ.le hct) (sq_nonneg _)),
          integral_const_mul]
    _ ≤ ENNReal.ofReal (K * (I0 + En)) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hbc.le),
          ← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.2 hbc.le) hBnd0)
            (mul_nonneg (mul_nonneg hβ.le hct) hI0)]
        exact ENNReal.ofReal_le_ofReal hfin

/-- Integrability of `f² ∑_{i≠j} negT` under the Gibbs law (step (I) of
`EuclidFourier.shearFinite_aux`, for any coupling `≥ 0`). -/
lemma integrable_sq_pairNegT {n N : ℕ} (hN : 0 < N) {s coupling R : ℝ} (hs : 0 < s)
    (hsd : s < ((n + 1 : ℕ) : ℝ)) (hc : 0 ≤ coupling) (hR0 : 0 < R)
    {V : OneParticle (n + 1) → ℝ} (hV1 : ContDiff ℝ 1 V) {f : ParticleConfig (n + 1) N → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable (fun X => f X ^ 2 * pairNegT s R X)
      (GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0) := by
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
        ((RieszPoincare.EuclidFourier.continuous_particlePosition i).sub
          (RieszPoincare.EuclidFourier.continuous_particlePosition j)).measurable)).aestronglyMeasurable
    · refine Eventually.of_forall fun X => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have := abs_negT_le hs (d := n + 1) (by omega) hR0
        (ParticlePosition X i - ParticlePosition X j)
      calc f X ^ 2 * |negT s R (ParticlePosition X i - ParticlePosition X j)|
          ≤ f X ^ 2 * (cK (n + 1) s * (2 * R) ^ 2 *
            ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s)) :=
            mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ = _ := by simp only [Pi.pow_apply]; ring

lemma measurable_sq_ofReal {N : ℕ} {f : ParticleConfig d N → ℝ} (hf : Continuous f) :
    Measurable fun X => ENNReal.ofReal (f X ^ 2) :=
  (hf.measurable.pow_const 2).ennreal_ofReal

lemma ae_sq_ofReal_lt_top {N : ℕ} (P : Measure (ParticleConfig d N))
    (f : ParticleConfig d N → ℝ) : ∀ᵐ X ∂P, ENNReal.ofReal (f X ^ 2) < ⊤ :=
  Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

/-- `E_ν[F] = E_P[f² F]` (lower integrals). -/
lemma lintegral_testMeasure {N : ℕ} (P : Measure (ParticleConfig d N))
    {f : ParticleConfig d N → ℝ} (hf : Continuous f) {F : ParticleConfig d N → ℝ}
    (hF : Measurable F) :
    ∫⁻ X, ENNReal.ofReal (F X) ∂(testMeasure P f) = ∫⁻ X, ENNReal.ofReal (f X ^ 2 * F X) ∂P := by
  unfold testMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_sq_ofReal hf) hF.ennreal_ofReal]
  refine lintegral_congr fun X => ?_
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (sq_nonneg _)]

/-- Integrability and integral under `ν = f²P`. -/
lemma integrable_testMeasure_iff {N : ℕ} (P : Measure (ParticleConfig d N))
    {f : ParticleConfig d N → ℝ} (hf : Continuous f) (F : ParticleConfig d N → ℝ) :
    Integrable F (testMeasure P f) ↔ Integrable (fun X => f X ^ 2 * F X) P := by
  unfold testMeasure
  rw [integrable_withDensity_iff_integrable_smul' (measurable_sq_ofReal hf)
    (ae_sq_ofReal_lt_top P f)]
  have e : (fun X => (ENNReal.ofReal (f X ^ 2)).toReal • F X) = fun X => f X ^ 2 * F X :=
    funext fun X => by rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  rw [e]

lemma integral_testMeasure {N : ℕ} (P : Measure (ParticleConfig d N))
    {f : ParticleConfig d N → ℝ} (hf : Continuous f) (F : ParticleConfig d N → ℝ) :
    ∫ X, F X ∂(testMeasure P f) = ∫ X, f X ^ 2 * F X ∂P := by
  unfold testMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_sq_ofReal hf)
    (ae_sq_ofReal_lt_top P f)]
  have e : (fun X => (ENNReal.ofReal (f X ^ 2)).toReal • F X) = fun X => f X ^ 2 * F X :=
    funext fun X => by rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  rw [e]

/-- **LD-1H**. -/
theorem bpShearMomentHess : BPShearMomentHessStep := by
  intro d s bds hP B L C₁ κ α t hst htd
  obtain ⟨K, hK0, hK⟩ := bpMoment_hess (B := B) (L := L) (κ := κ) hP hst htd
  have hP' := hP
  obtain ⟨hd, hs, hsd, hb⟩ := hP'
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hs0 : 0 < s := by push_cast at hs; linarith
  set κ' := max κ 0 with hκ'
  set K' := max K (2 * (n : ℝ) * (1 + κ')) with hK'
  have hκ'0 : 0 ≤ κ' := le_max_right _ _
  refine ⟨K', hK0.trans (le_max_left _ _), ?_⟩
  intro N hN2 β hβ0 hβB b hbc hHess f hf hfc
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hbs, ⟨hL, hLip, hint, -⟩, -⟩ := hbc
  set P := bpLaw (n + 1) N s bds β b with hPdef
  have hI0 : 0 ≤ ∫ X, f X ^ 2 ∂P := integral_nonneg fun X => sq_nonneg _
  have hEn : 0 ≤ PhysicalEnergy P f := integral_nonneg fun X => sq_nonneg _
  have hS : 0 ≤ ∫ X, f X ^ 2 ∂P + PhysicalEnergy P f := add_nonneg hI0 hEn
  constructor
  · rw [lintegral_testMeasure P hf.continuous (measurable_distinctPairSum t)]
    exact (hK N hN2 β hβ0 hβB b hbs hL hLip hint hHess f hf hfc).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hS))
  intro R hR
  have hR0 : 0 < R := by linarith
  have hPm : P = GibbsLaw (N := N) (ReferenceLaw (fun x => -b x) (fun _ => 1)) s
      (β * bds * s) 0 := bpLaw_eq_macroLaw N s bds β b
  have hInt : Integrable (fun X => f X ^ 2 * pairNegT s R X) P := by
    rw [hPm]
    exact integrable_sq_pairNegT hN hs0 hsd (by positivity) hR0
      (hbs.neg.of_le (by norm_cast)) hf.continuous hfc
  refine ⟨(integrable_testMeasure_iff P hf.continuous _).2 hInt, ?_⟩
  rw [integral_testMeasure P hf.continuous]
  rcases hβ0.eq_or_lt with hβ | hβ
  · subst hβ
    simp only [zero_mul, zero_div]
    exact mul_nonneg (hK0.trans (le_max_left _ _)) hS
  have hH' : ∀ x u, fderiv ℝ (fderiv ℝ fun y => -b y) x u u ≤ κ' * ‖u‖ ^ 2 := fun x u =>
    (RieszPoincare.Providers.BPDrift.hess_neg_le hbs hHess x u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hsf := (shearFinite_aux (n := n) hN2 hs0 hsd hb hβ (hbs.neg.of_le (by norm_cast)) hH'
    (hf.of_le (by norm_cast)) hfc hR).2
  rw [← bpLaw_eq_macroLaw] at hsf
  -- `β b ∫ f² negT ≤ 2N²n(ℰ + κ' E f²)`
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e : β * bds / (N : ℝ) ^ 2 * ∫ X, f X ^ 2 * pairNegT s R X ∂P =
      (β * bds * ∫ X, f X ^ 2 * pairNegT s R X ∂P) / (N : ℝ) ^ 2 := by ring
  rw [e, div_le_iff₀ (by positivity)]
  refine hsf.trans ?_
  have h1 : 2 * (n : ℝ) * (PhysicalEnergy P f + κ' * ∫ X, f X ^ 2 ∂P) ≤
      K' * (∫ X, f X ^ 2 ∂P + PhysicalEnergy P f) := by
    have h2 : 2 * (n : ℝ) * (PhysicalEnergy P f + κ' * ∫ X, f X ^ 2 ∂P) ≤
        2 * (n : ℝ) * (1 + κ') * (∫ X, f X ^ 2 ∂P + PhysicalEnergy P f) := by
      have : 0 ≤ 2 * (n : ℝ) * (κ' * PhysicalEnergy P f + ∫ X, f X ^ 2 ∂P) := by positivity
      nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hS)
  calc 2 * (N : ℝ) ^ 2 * (n : ℝ) * (PhysicalEnergy P f + κ' * ∫ X, f X ^ 2 ∂P)
      = (N : ℝ) ^ 2 * (2 * (n : ℝ) * (PhysicalEnergy P f + κ' * ∫ X, f X ^ 2 ∂P)) := by ring
    _ ≤ (N : ℝ) ^ 2 * (K' * (∫ X, f X ^ 2 ∂P + PhysicalEnergy P f)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = K' * (∫ X, f X ^ 2 ∂P + PhysicalEnergy P f) * (N : ℝ) ^ 2 := by ring

end RieszPoincare.Providers.BPLimit
