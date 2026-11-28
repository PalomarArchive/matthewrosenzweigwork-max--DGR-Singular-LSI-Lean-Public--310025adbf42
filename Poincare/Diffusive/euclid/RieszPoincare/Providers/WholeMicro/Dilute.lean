import RieszPoincare.Providers.WholeMicro.Steps
import RieszPoincare.Providers.WholeMicro.Upstream.Micro.DiluteMult
import RieszPoincare.Providers.CubePoincare.Euclidean

set_option autoImplicit false

/-!
# Application of `lem:dilute` (`sec:Rlocal#micro-dilute-application`, L3276–L3281)

`applyDilute : ApplyDiluteStep`.

Route (source L3276–L3281): "Rescaling a Euclidean cube gives the setting of Lemma `lem:dilute`
with zero remainder in the Riesz kernel" and "bounded density comparison".  The affine map
`T x = (c − w/2) + w x` sends the unit cube `[0,1]^{n×d}` (flat coordinates) onto `Q^n`,
`Q` the closed cube of side `w` about `c`; under `T` the weight
`exp(−λ ∑_{a<b}|y_a − y_b|^{-s} − Φ)` becomes `e^{-H_0} m` with `H_0 = (γ/n)∑_{a<b} G`,
`G = |·|^{-s}` (`c = 1`, `C₀ = 0`), `γ = n λ w^{-s}` (so `γ n^{2s+3} ≤ 1 ⟺ λ n^{2s+4} ≤ w^s`),
and the multiplier `m = e^{-Φ∘T}` of log-oscillation `≤ Θ`.  `dilute_mult` (byte copy of the
audited torus provider, `Upstream/Micro/DiluteMult.lean`) gives the Poincaré coefficient
`e^Θ C` and the density bound `e^Θ C` on the unit cube; the change of variables multiplies all
integrals by `w^{nd}` and the squared gradient by `w²`.
-/

open MeasureTheory Real Set
open scoped ContDiff

namespace RieszPoincare.Providers.WholeMicro

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.Chamber
  RieszPoincare.Providers.SmoothCase.Micro

variable {d n : ℕ}

/-- The corner vector `(c_k − w/2)_{(a,k)}`. -/
noncomputable def cornerV (n : ℕ) (c : OneParticle d) (w : ℝ) : Fin n × Fin d → ℝ := fun p => c p.2 - w / 2

/-- The affine map `T x = (c − w/2) + w x` from flat coordinates to configurations. -/
noncomputable def affT (n : ℕ) (c : OneParticle d) (w : ℝ) (x : Fin n × Fin d → ℝ) :
    ParticleConfig d n :=
  WithLp.toLp 2 (cornerV n c w + w • x)

lemma affT_apply (c : OneParticle d) (w : ℝ) (x : Fin n × Fin d → ℝ) (p : Fin n × Fin d) :
    affT n c w x p = c p.2 - w / 2 + w * x p := by
  simp [affT, cornerV]

lemma particlePosition_apply {N : ℕ} (Y : ParticleConfig d N) (a : Fin N) (k : Fin d) :
    ParticlePosition Y a k = Y (a, k) := by simp [ParticlePosition]

lemma mem_boxSet_iff (c : OneParticle d) (ρ : ℝ) (Y : ParticleConfig d n) :
    Y ∈ boxSet n c ρ ↔ ∀ p : Fin n × Fin d, Y p ∈ Icc (c p.2 - ρ) (c p.2 + ρ) := by
  simp only [boxSet, closedCube, Set.mem_setOf_eq, particlePosition_apply, Set.mem_Icc, abs_le]
  constructor
  · intro h p; have := h p.1 p.2; constructor <;> linarith [this.1, this.2]
  · intro h a k; have := h (a, k); constructor <;> linarith [this.1, this.2]

lemma affT_mem_iff (c : OneParticle d) {w : ℝ} (hw : 0 < w) (x : Fin n × Fin d → ℝ) :
    affT n c w x ∈ boxSet n c (w / 2) ↔ x ∈ cubeSet n d := by
  rw [mem_boxSet_iff]
  simp only [cubeSet, Set.mem_pi, Set.mem_univ, true_imp_iff, affT_apply]
  have hI : ∀ t : ℝ, t ∈ RieszPoincare.Providers.CubePoincare.I01 ↔ 0 ≤ t ∧ t ≤ 1 :=
    fun t => Iff.rfl
  constructor
  · intro h p
    have h1 := h p
    rw [Set.mem_Icc] at h1
    rw [hI]
    constructor
    · by_contra hneg; push Not at hneg; nlinarith [h1.1]
    · by_contra hneg; push Not at hneg; nlinarith [h1.2]
  · intro h p
    have h1 := (hI _).1 (h p)
    rw [Set.mem_Icc]
    constructor <;> nlinarith [h1.1, h1.2]

lemma measurableSet_boxSet (c : OneParticle d) (ρ : ℝ) :
    MeasurableSet (boxSet n c ρ) := by
  have : boxSet n c ρ = (WithLp.ofLp) ⁻¹' (Set.univ.pi fun p : Fin n × Fin d =>
      Icc (c p.2 - ρ) (c p.2 + ρ)) := by
    ext Y; rw [mem_boxSet_iff]; simp only [Set.mem_preimage, Set.mem_univ_pi]
  rw [this]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Icc).preimage (by fun_prop)

lemma measurableSet_cubeSet : MeasurableSet (cubeSet n d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

/-- Change of variables `∫_{Q^n} g = w^{nd} ∫_{[0,1]^{nd}} g ∘ T`. -/
theorem integral_boxSet_eq (c : OneParticle d) {w : ℝ} (hw : 0 < w)
    (g : ParticleConfig d n → ℝ) :
    ∫ Y in boxSet n c (w / 2), g Y = (w ^ d) ^ n * ∫ x in cubeSet n d, g (affT n c w x) := by
  set φ : (Fin n × Fin d → ℝ) → ℝ := fun z => (boxSet n c (w / 2)).indicator g (WithLp.toLp 2 z)
  have h1 : ∫ Y in boxSet n c (w / 2), g Y = ∫ z, φ z := by
    rw [← integral_indicator (measurableSet_boxSet c _)]
    have := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin n × Fin d)).integral_comp' φ
    rw [← this]
    rfl
  have h2 : ∫ z, φ z = (w ^ d) ^ n * ∫ x, φ (cornerV n c w + w • x) := by
    have hs := MeasureTheory.Measure.integral_comp_smul (volume : Measure (Fin n × Fin d → ℝ))
      (fun y => φ (cornerV n c w + y)) w
    have ht : ∫ y, φ (cornerV n c w + y) = ∫ y, φ y :=
      integral_add_left_eq_self (μ := (volume : Measure (Fin n × Fin d → ℝ))) φ (cornerV n c w)
    rw [ht] at hs
    rw [hs, smul_eq_mul, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, abs_of_pos (by positivity), ← mul_assoc,
      show (w ^ d) ^ n = w ^ (n * d) by rw [← pow_mul, mul_comm],
      mul_inv_cancel₀ (by positivity), one_mul]
  have h3 : ∫ x, φ (cornerV n c w + w • x) = ∫ x in cubeSet n d, g (affT n c w x) := by
    rw [← integral_indicator measurableSet_cubeSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [φ]
    by_cases hx : x ∈ cubeSet n d
    · have hT : affT n c w x ∈ boxSet n c (w / 2) := (affT_mem_iff c hw x).2 hx
      rw [Set.indicator_of_mem hx, ← affT, Set.indicator_of_mem hT]
    · have hT : affT n c w x ∉ boxSet n c (w / 2) := fun h => hx ((affT_mem_iff c hw x).1 h)
      rw [Set.indicator_of_notMem hx, ← affT, Set.indicator_of_notMem hT]
  rw [h1, h2, h3]

/-- The derivative of `T`. -/
lemma hasFDerivAt_affT (c : OneParticle d) (w : ℝ) (x : Fin n × Fin d → ℝ) :
    HasFDerivAt (affT n c w)
      (w • (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n × Fin d => ℝ)).symm.toContinuousLinearMap)
      x := by
  set L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n × Fin d => ℝ)).symm
  have e : affT n c w = fun x => WithLp.toLp 2 (cornerV n c w) + w • L x := by
    funext y; simp [affT, L]
  rw [e]
  exact ((L.toContinuousLinearMap.hasFDerivAt (x := x)).const_smul w).const_add _

lemma contDiff_affT (c : OneParticle d) (w : ℝ) : ContDiff ℝ ∞ (affT n c w) := by
  have : affT n c w = fun x => WithLp.toLp 2 (cornerV n c w) +
      w • (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n × Fin d => ℝ)).symm x := by
    funext y; simp [affT]
  rw [this]
  exact contDiff_const.add
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n × Fin d => ℝ)).symm.contDiff.const_smul w)

lemma gradSq_comp_affT (c : OneParticle d) (w : ℝ) {h : ParticleConfig d n → ℝ}
    (hh : Differentiable ℝ h) (x : Fin n × Fin d → ℝ) :
    gradSq (fun x => h (affT n c w x)) x = w ^ 2 * ‖EuclideanGradient h (affT n c w x)‖ ^ 2 := by
  classical
  have hd := ((hh (affT n c w x)).hasFDerivAt.comp x (hasFDerivAt_affT c w x)).fderiv
  unfold gradSq EuclideanGradient
  rw [RieszPoincare.Providers.CubePoincare.norm_gradient_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : (fun x => h (affT n c w x)) = h ∘ affT n c w := rfl
  rw [e, hd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearEquiv.coe_coe, map_smul, smul_eq_mul]
  have : (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n × Fin d => ℝ)).symm (Pi.single p 1) =
      EuclideanSpace.single p 1 := by
    ext q; simp [EuclideanSpace.single_apply, Pi.single_apply]
  rw [this]; ring

lemma affT_permP (c : OneParticle d) (w : ℝ) (σ : Equiv.Perm (Fin n)) (x : Fin n × Fin d → ℝ) :
    affT n c w (permP σ x) = relabel σ (affT n c w x) := by
  ext p
  simp [affT, relabel, permP, cornerV]

lemma pairE_affT (c : OneParticle d) {w : ℝ} (hw : 0 < w) (s : ℝ) (x : Fin n × Fin d → ℝ) :
    pairE s (affT n c w x) =
      w ^ (-s) * ∑ i : Fin n, ∑ j : Fin n, if i < j then ‖pdiff x i j‖ ^ (-s) else 0 := by
  unfold pairE
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · have e : ParticlePosition (affT n c w x) i - ParticlePosition (affT n c w x) j =
        w • pdiff x i j := by
      ext k; simp [particlePosition_apply, affT_apply, pdiff]; ring
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hw, Real.mul_rpow hw.le (norm_nonneg _)]
  · simp

/-- **`sec:Rlocal#micro-dilute-application`** (L3276–L3281). -/
theorem applyDilute : ApplyDiluteStep := by
  intro d s Θ hd hs hsd hΘ
  have hd0 : 0 < d := by omega
  obtain ⟨C, hC0, hC⟩ := dilute_mult hd0 (s := s) (c := 1) (C₀ := 0) hs hsd one_pos
  refine ⟨Real.exp Θ * C, by positivity, ?_⟩
  intro n hn c w lam hw hlam hsmall Φ hΦm hΦosc
  set G : EuclideanSpace ℝ (Fin d) → ℝ := fun z => ‖z‖ ^ (-s)
  have hGm : Measurable G := measurable_norm.pow_const _
  have hGe : ∀ z, G (-z) = G z := fun z => by simp [G]
  have hG0 : ∀ z, 0 ≤ G z := fun z => Real.rpow_nonneg (norm_nonneg _) _
  have hGc : ∀ z, z ≠ 0 → |G z - 1 * ‖z‖ ^ (-s)| ≤ 0 := fun z _ => by simp [G]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set γ := n * lam * w ^ (-s)
  have hγ : 0 ≤ γ := by positivity
  have hγs : γ * (n : ℝ) ^ (2 * s + 3) ≤ 1 := by
    have e : γ * (n : ℝ) ^ (2 * s + 3) = lam * (n : ℝ) ^ (2 * s + 4) * w ^ (-s) := by
      simp only [γ]
      rw [show (2 * s + 4) = (2 * s + 3) + 1 by ring, Real.rpow_add_one hn0.ne']
      ring
    rw [e, Real.rpow_neg hw.le, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact hsmall
  set m : (Fin n × Fin d → ℝ) → ℝ := fun x => Real.exp (-Φ (affT n c w x))
  have hmm : Measurable m :=
    Real.measurable_exp.comp (hΦm.comp (contDiff_affT c w).continuous.measurable).neg
  have hm0 : ∀ x, 0 < m x := fun x => Real.exp_pos _
  have hmosc : ∀ x ∈ cubeSet n d, ∀ y ∈ cubeSet n d, m x ≤ Real.exp Θ * m y := by
    intro x hx y hy
    have := hΦosc _ ((affT_mem_iff c hw y).2 hy) _ ((affT_mem_iff c hw x).2 hx)
    simp only [m]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨hP, hD⟩ := hC n hn G hGm hGe hG0 hGc γ hγ hγs m Θ hmm hm0 hmosc
  -- the weight in flat coordinates
  set Wb : ParticleConfig d n → ℝ := fun Y => Real.exp (-(lam * pairE s Y) - Φ Y)
  have hWT : ∀ x, Wb (affT n c w x) = wt γ G x * m x := by
    intro x
    simp only [Wb, wt, diluteH, m]
    rw [← Real.exp_add, pairE_affT c hw s x]
    congr 1
    have e : γ / n = lam * w ^ (-s) := by simp only [γ]; field_simp
    rw [e]
    simp only [G]
    ring
  have hwn : (0 : ℝ) < (w ^ d) ^ n := by positivity
  constructor
  · intro h hh hsym
    have hhd : Differentiable ℝ h := hh.differentiable one_ne_zero
    set hT : (Fin n × Fin d → ℝ) → ℝ := fun x => h (affT n c w x)
    have hT1 : ContDiff ℝ 1 hT := hh.comp ((contDiff_affT c w).of_le (by simp))
    have hTsym : ∀ (σ : Equiv.Perm (Fin n)) x, hT (permP σ x) = hT x := by
      intro σ x; simp only [hT]; rw [affT_permP, hsym]
    have hPI := hP hT hT1 hTsym
    have hmean : (∫ Y in boxSet n c (w / 2), h Y * Wb Y) / ∫ Y in boxSet n c (w / 2), Wb Y =
        (∫ y in cubeSet n d, hT y * (wt γ G y * m y)) / ∫ y in cubeSet n d, wt γ G y * m y := by
      rw [integral_boxSet_eq c hw, integral_boxSet_eq c hw, mul_div_mul_left _ _ hwn.ne']
      simp only [hWT, hT]
    change ∫ Y in boxSet n c (w / 2), (h Y - (∫ Y' in boxSet n c (w / 2), h Y' * Wb Y') /
        ∫ Y' in boxSet n c (w / 2), Wb Y') ^ 2 * Wb Y ≤
      Real.exp Θ * C * w ^ 2 * ∫ Y in boxSet n c (w / 2), ‖EuclideanGradient h Y‖ ^ 2 * Wb Y
    rw [hmean, integral_boxSet_eq c hw, integral_boxSet_eq c hw]
    have e1 : ∫ x in cubeSet n d, (h (affT n c w x) -
        (∫ y in cubeSet n d, hT y * (wt γ G y * m y)) / ∫ y in cubeSet n d, wt γ G y * m y) ^ 2 *
          Wb (affT n c w x) =
        ∫ x in cubeSet n d, (hT x - (∫ y in cubeSet n d, hT y * (wt γ G y * m y)) /
          ∫ y in cubeSet n d, wt γ G y * m y) ^ 2 * (wt γ G x * m x) := by
      simp only [hWT, hT]
    have e2 : ∫ x in cubeSet n d, ‖EuclideanGradient h (affT n c w x)‖ ^ 2 * Wb (affT n c w x) =
        (w ^ 2)⁻¹ * ∫ x in cubeSet n d, gradSq hT x * (wt γ G x * m x) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hT]
      rw [gradSq_comp_affT c w hhd x, hWT]
      field_simp
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_left hPI hwn.le
    calc (w ^ d) ^ n * ∫ x in cubeSet n d, (hT x - (∫ y in cubeSet n d, hT y * (wt γ G y * m y)) /
          ∫ y in cubeSet n d, wt γ G y * m y) ^ 2 * (wt γ G x * m x)
        ≤ (w ^ d) ^ n * (Real.exp Θ * C * ∫ x in cubeSet n d, gradSq hT x * (wt γ G x * m x)) :=
          this
      _ = Real.exp Θ * C * w ^ 2 * ((w ^ d) ^ n *
            ((w ^ 2)⁻¹ * ∫ x in cubeSet n d, gradSq hT x * (wt γ G x * m x))) := by
          field_simp
  · intro Y hY
    set x : Fin n × Fin d → ℝ := fun p => (Y p - (c p.2 - w / 2)) / w
    have hTx : affT n c w x = Y := by
      ext p; rw [affT_apply]; simp only [x]; field_simp; ring
    have hx : x ∈ cubeSet n d := (affT_mem_iff c hw x).1 (hTx ▸ hY)
    have h1 := hD x hx
    change (w ^ d) ^ n * Wb Y ≤ Real.exp Θ * C * ∫ Y' in boxSet n c (w / 2), Wb Y'
    rw [integral_boxSet_eq c hw, ← hTx, hWT]
    simp only [hWT]
    have := mul_le_mul_of_nonneg_left h1 hwn.le
    calc (w ^ d) ^ n * (wt γ G x * m x)
        ≤ (w ^ d) ^ n * (Real.exp Θ * C * ∫ y in cubeSet n d, wt γ G y * m y) := this
      _ = Real.exp Θ * C * ((w ^ d) ^ n * ∫ y in cubeSet n d, wt γ G y * m y) := by ring

end RieszPoincare.Providers.WholeMicro
