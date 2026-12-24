module

public import RieszPoincare.Providers.TorusPI.ThPi
public import RieszPoincare.Providers.Convex.TorusPairing
public import RieszPoincare.Defs.TorusModulatedLaw

@[expose] public section

set_option autoImplicit false

/-!
# `cor:prescribed#torus`, conditional only on `eq:middle` (`MiddleStmt`)

Source main L1765–L1818 (case (1)).  With `μ = e^m`, `g = RieszKernel d s a 0`, `V = g * μ`:
* `midpoint_torus` (`cor:prescribed#midpoint-torus`): the midpoint inequality of the convex lift,
  AM–GM and `e^{-t} ≥ 1 - t` give `μ(Y+H) + μ(Y-H) - 2μ(Y) ≥ -κ|h|² μ(Y)`, `H = h mod ℤ^d`.
* `secondDiff_backgroundPotential` (`cor:prescribed#convolution-hessian`): with `g + c ≥ 0`,
  `0 ≤ μ ≤ M`, `∫ μ = 1`, the second differences of `V` are `≥ -k (M ‖g‖₁ + c)`.  The constant
  `c` is added inside the integral and removed by translation invariance (route of L1779–L1781).
  `K = M ‖g‖₁ + c` with `M = e^{dκ/4}` is the `cor:prescribed#K-bound-torus` bound
  (`eq:torus-background-bounds`).
* `torusModulatedLaw_eq_canonicalLaw` (`eq:effective`, `eq:modulated-canonical-law`): the frozen
  `TorusModulatedLaw` equals `CanonicalLaw g q β` with `log q = m + β V - log ∫ e^{m + β V}`; the
  constant factor `e^{-βN⟨μ, V⟩/2} Z^N` cancels in the normalized tilt (no integrability needed).
* `cor_prescribed_torus_of_middle` (`cor:prescribed#torus`, `#torus-apply`): `th_pi_of_middle`
  with semiconvexity constant `κ (1 + B K)` (`eq:effective-semiconvexity`), the convex-lift premise
  being proved directly from second differences (`Convex.convexOn_iff_secondDiff`, the
  pointwise form of `eq:semiconvex#lift-equivalence`).
-/

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincare.Providers.TorusPI

open RieszPoincareDraft
open RieszPoincare.Providers.SmoothCase (MiddleStmt)

section Lemmas

variable {d : ℕ}

theorem torusProj_add' (x y : EuclideanSpace ℝ (Fin d)) :
    torusProj d (x + y) = torusProj d x + torusProj d y := by
  funext j
  simp [torusProj]

theorem torusProj_sub' (x y : EuclideanSpace ℝ (Fin d)) :
    torusProj d (x - y) = torusProj d x - torusProj d y := by
  funext j
  simp [torusProj]

/-- AM–GM in exponential form: `e^A + e^B ≥ 2 e^{(A+B)/2}`. -/
theorem two_mul_exp_half_le (A B : ℝ) :
    2 * Real.exp ((A + B) / 2) ≤ Real.exp A + Real.exp B := by
  have hA : Real.exp A = Real.exp (A / 2) * Real.exp (A / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hB : Real.exp B = Real.exp (B / 2) * Real.exp (B / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hAB : Real.exp ((A + B) / 2) = Real.exp (A / 2) * Real.exp (B / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [hA, hB, hAB]
  nlinarith [sq_nonneg (Real.exp (A / 2) - Real.exp (B / 2))]

/-- **`cor:prescribed#midpoint-torus`** (source L1790–L1801). -/
theorem midpoint_torus {m : UnitAddTorus (Fin d) → ℝ} (hm : Continuous m) {κ : ℝ}
    (hconv : ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin d) => m (torusProj d x) + κ / 2 * ‖x‖ ^ 2))
    (Y : UnitAddTorus (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    -(κ * ‖w‖ ^ 2) * Real.exp (m Y) ≤
      Real.exp (m (Y + torusProj d w)) + Real.exp (m (Y - torusProj d w)) - 2 * Real.exp (m Y) := by
  have hz : torusProj d (torusRep d Y) = Y := Convex.torusProj_torusRep' Y
  have h := (Convex.convexOn_iff_secondDiff (hm.comp (Convex.continuous_torusProj d)) κ).1
    hconv (torusRep d Y) w
  simp only [Function.comp_apply, torusProj_sub', torusProj_add', hz] at h
  set A := m (Y + torusProj d w)
  set B := m (Y - torusProj d w)
  set c := m Y
  set t := κ * ‖w‖ ^ 2 / 2 with ht'
  have h1 := two_mul_exp_half_le A B
  have h2 : Real.exp (c - t) ≤ Real.exp ((A + B) / 2) := Real.exp_le_exp.2 (by rw [ht']; linarith)
  have h3 : Real.exp (c - t) = Real.exp c * Real.exp (-t) := by
    rw [← Real.exp_add]; ring_nf
  have h4 : -t + 1 ≤ Real.exp (-t) := Real.add_one_le_exp (-t)
  have hc : 0 < Real.exp c := Real.exp_pos c
  have h5 : Real.exp c * (-t + 1) ≤ Real.exp c * Real.exp (-t) :=
    mul_le_mul_of_nonneg_left h4 hc.le
  have ht : κ * ‖w‖ ^ 2 = 2 * t := by simp only [t]; ring
  rw [ht]
  nlinarith

theorem integrable_of_continuous {f : UnitAddTorus (Fin d) → ℝ} (hf : Continuous f) :
    Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- **`cor:prescribed#convolution-hessian`** (source L1802–L1815, torus case), with the
`K`-bound `‖V‖_∞ + c ≤ M ‖g‖₁ + c` (`cor:prescribed#K-bound-torus`). -/
theorem secondDiff_backgroundPotential {g μ : UnitAddTorus (Fin d) → ℝ} {c k M : ℝ}
    (hgi : Integrable g) (hgc : ∀ x, 0 ≤ g x + c) (hμc : Continuous μ)
    (hμ0 : ∀ x, 0 ≤ μ x) (hμM : ∀ x, μ x ≤ M) (hμ1 : ∫ x, μ x = 1) (hk : 0 ≤ k)
    (H : UnitAddTorus (Fin d)) (hmid : ∀ Y, -k * μ Y ≤ μ (Y + H) + μ (Y - H) - 2 * μ Y)
    (X : UnitAddTorus (Fin d)) :
    -k * (M * (∫ x, |g x|) + c) ≤
      BackgroundPotential g μ (X + H) + BackgroundPotential g μ (X - H)
        - 2 * BackgroundPotential g μ X := by
  have hV : ∀ Z, BackgroundPotential g μ Z = ∫ t, μ (Z - t) * g t := by
    intro Z
    rw [Convex.backgroundPotential_eq, ← integral_sub_left_eq_self (fun t => μ (Z - t) * g t)
      volume Z]
    simp only [sub_sub_cancel]
  have hμZc : ∀ Z, Continuous fun t => μ (Z - t) := fun Z =>
    hμc.comp (continuous_const.sub continuous_id)
  have hI : ∀ Z, Integrable fun t => μ (Z - t) * g t := fun Z =>
    Convex.integrable_density_mul (hμZc Z) hgi
  have hJ : ∀ Z, Integrable fun t => μ (Z - t) := fun Z => integrable_of_continuous (hμZc Z)
  have h1 : ∀ Z, ∫ t, μ (Z - t) = 1 := fun Z => by
    rw [integral_sub_left_eq_self (fun t => μ t) volume Z]; exact hμ1
  set D : UnitAddTorus (Fin d) → ℝ := fun t => μ (X + H - t) + μ (X - H - t) - 2 * μ (X - t)
    with hD
  have hJ2 : Integrable fun t => μ (X + H - t) + μ (X - H - t) := (hJ _).add (hJ _)
  have hJ3 : Integrable fun t => 2 * μ (X - t) := (hJ _).const_mul 2
  have hDi : Integrable D := hJ2.sub hJ3
  have hDc : Continuous D := ((hμZc _).add (hμZc _)).sub (continuous_const.mul (hμZc _))
  have hD0 : ∫ t, D t = 0 := by
    show ∫ t, (μ (X + H - t) + μ (X - H - t) - 2 * μ (X - t)) = 0
    rw [integral_sub hJ2 hJ3, integral_add (hJ _) (hJ _), integral_const_mul, h1, h1, h1]
    ring
  have hI2 : Integrable fun t => μ (X + H - t) * g t + μ (X - H - t) * g t := (hI _).add (hI _)
  have hI3 : Integrable fun t => 2 * (μ (X - t) * g t) := (hI _).const_mul 2
  have hDg : ∫ t, D t * g t = BackgroundPotential g μ (X + H) + BackgroundPotential g μ (X - H)
      - 2 * BackgroundPotential g μ X := by
    rw [hV, hV, hV, ← integral_const_mul, ← integral_add (hI _) (hI _), ← integral_sub hI2 hI3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [hD]
    ring
  have hVc : ∫ t, μ (X - t) * (g t + c) = BackgroundPotential g μ X + c := by
    simp_rw [mul_add]
    rw [integral_add (hI X) ((hJ X).mul_const c), integral_mul_const, h1, hV]
    ring
  have hVM : BackgroundPotential g μ X ≤ M * ∫ x, |g x| := by
    rw [hV, ← integral_const_mul]
    refine integral_mono (hI X) (hgi.abs.const_mul M) fun t => ?_
    have h0 := hμ0 (X - t)
    have hM := hμM (X - t)
    have := le_abs_self (g t)
    have := abs_nonneg (g t)
    simp only
    nlinarith
  have hIc : Integrable fun t => μ (X - t) * (g t + c) :=
    Convex.integrable_density_mul (hμZc X) (hgi.add (integrable_const c))
  calc -k * (M * (∫ x, |g x|) + c) ≤ -k * (BackgroundPotential g μ X + c) := by
        have : BackgroundPotential g μ X + c ≤ M * (∫ x, |g x|) + c := by linarith
        nlinarith
    _ = ∫ t, (-k * (μ (X - t) * (g t + c)) - c * D t) := by
        rw [integral_sub (hIc.const_mul (-k)) (hDi.const_mul c), integral_const_mul,
          integral_const_mul, hD0, hVc]
        ring
    _ ≤ ∫ t, D t * g t := by
        refine integral_mono ((hIc.const_mul (-k)).sub (hDi.const_mul c))
          (Convex.integrable_density_mul hDc hgi) fun t => ?_
        · have hm := hmid (X - t)
          have e1 : X - t + H = X + H - t := by abel
          have e2 : X - t - H = X - H - t := by abel
          rw [e1, e2] at hm
          have hg := hgc t
          have hDt : -k * μ (X - t) ≤ D t := by simp only [hD]; linarith
          have := mul_le_mul_of_nonneg_right hDt hg
          simp only
          nlinarith
    _ = _ := hDg

end Lemmas

/-- Normalized tilts by proportional weights agree. -/
theorem normalizedTilt_const_mul {Ω : Type*} [MeasurableSpace Ω] (V : Measure Ω) (w : Ω → ℝ)
    {k : ℝ} (hk : k ≠ 0) :
    NormalizedTilt V (fun X => k * w X) = NormalizedTilt V w := by
  unfold NormalizedTilt
  congr 1
  funext X
  rw [integral_const_mul, mul_div_mul_left _ _ hk]

/-- **`eq:modulated-canonical-law`** (torus): the frozen modulated law is the canonical law of the
effective reference `q = e^{m + βV} / ∫ e^{m + βV}` (`eq:effective`). -/
theorem torusModulatedLaw_eq_canonicalLaw {d N : ℕ} (m : UnitAddTorus (Fin d) → ℝ) (s a β : ℝ)
    {Z : ℝ} (hZ : 0 < Z) :
    TorusModulatedLaw (N := N) (fun x => Real.exp (m x)) s a β =
      CanonicalLaw (N := N) (RieszKernel d s a 0)
        (fun x => Real.exp (m x + β * BackgroundPotential (RieszKernel d s a 0)
          (fun y => Real.exp (m y)) x - Real.log Z)) β := by
  set g := RieszKernel d s a 0 with hg
  set μ : UnitAddTorus (Fin d) → ℝ := fun x => Real.exp (m x) with hμ
  set V := BackgroundPotential g μ with hVdef
  have hk : Real.exp (-β * (N * (BackgroundPairMean g μ / 2))) * Z ^ N ≠ 0 :=
    mul_ne_zero (Real.exp_pos _).ne' (pow_ne_zero _ hZ.ne')
  unfold TorusModulatedLaw CanonicalLaw
  simp only []
  conv_rhs => rw [← normalizedTilt_const_mul _ _ hk]
  congr 1
  funext X
  simp only [GibbsWeight, ProductDensity]
  have hprod : ∏ i, Real.exp (m (X i) + β * V (X i) - Real.log Z) =
      (∏ i, μ (X i)) * Real.exp (β * ∑ i, V (X i)) / Z ^ N := by
    simp only [Real.exp_sub, Real.exp_add, Real.exp_log hZ]
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.mul_sum, Real.exp_sum]
  rw [hprod]
  have hexp : Real.exp (-β * (PairEnergy g X - ∑ i, V (X i) + N * (BackgroundPairMean g μ / 2)))
      = Real.exp (-β * PairEnergy g X) * Real.exp (β * ∑ i, V (X i)) *
        Real.exp (-β * (N * (BackgroundPairMean g μ / 2))) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [hexp]
  have hZN : Z ^ N ≠ 0 := pow_ne_zero _ hZ.ne'
  field_simp

/-- Provider for the frozen `cor_prescribed_torus_DRAFT`, conditional on `eq:middle`. -/
theorem cor_prescribed_torus_of_middle (h : MiddleStmt)
 (d : ℕ) (hd : 2 ≤ d) (s a B κ : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ m : UnitAddTorus (Fin d) → ℝ, Continuous m →
        ∫ x, Real.exp (m x) = 1 →
        ConvexOn ℝ Set.univ
          (fun x : EuclideanSpace ℝ (Fin d) => m (torusProj d x) + κ / 2 * ‖x‖ ^ 2) →
        let Q := TorusModulatedLaw (N := N) (fun x => Real.exp (m x)) s a β
        ∀ f ∈ SmoothCore d N,
          variance f Q ≤ C * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂Q := by
  obtain ⟨hgm, hgi, -, c, hc0, hgc⟩ :=
    RieszPoincare.Providers.TorusKernel.rieszKernel_facts d hd s a hs hsd ha
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  set g := RieszKernel d s a 0 with hg
  set K : ℝ := Real.exp (d * κ / 4) * (∫ x, |g x|) + c with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ ∫ x, |g x| := integral_nonneg fun x => abs_nonneg _
    positivity
  obtain ⟨C, hC0, hC⟩ := th_pi_of_middle h d hd s a B (κ * (1 + B * K)) hs hsd ha
  refine ⟨C, hC0, ?_⟩
  intro N hN β hβ hβB m hm hnorm hconv
  obtain ⟨hκ, -, -, -, -, hbd⟩ :=
    RieszPoincare.Providers.Convex.torus_background_bounds d (by omega) m hm κ hnorm hconv
  set μ : UnitAddTorus (Fin d) → ℝ := fun x => Real.exp (m x) with hμ
  set V := BackgroundPotential g μ with hVdef
  have hμc : Continuous μ := Real.continuous_exp.comp hm
  have hVc : Continuous V := by
    obtain ⟨M, hM⟩ := RieszPoincare.Providers.Convex.exists_bound hμc
    exact BddAbove.continuous_convolution_left_of_integrable (ContinuousLinearMap.mul ℝ ℝ)
      ⟨M, by rintro _ ⟨x, rfl⟩; exact hM x⟩ hμc hgi
  set Z : ℝ := ∫ x, Real.exp (m x + β * V x) with hZdef
  have hZ : 0 < Z := by
    rw [hZdef]
    exact integral_exp_pos (integrable_of_continuous (Real.continuous_exp.comp (hm.add
      (continuous_const.mul hVc))))
  set b : UnitAddTorus (Fin d) → ℝ := fun x => m x + β * V x - Real.log Z with hb
  have hbc : Continuous b := (hm.add (continuous_const.mul hVc)).sub continuous_const
  have hnormb : ∫ x, Real.exp (b x) = 1 := by
    simp only [hb, Real.exp_sub, Real.exp_log hZ]
    rw [integral_div, ← hZdef, div_self hZ.ne']
  have hconvb : ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin d) => b (torusProj d x) + κ * (1 + B * K) / 2 * ‖x‖ ^ 2) := by
    refine (RieszPoincare.Providers.Convex.convexOn_iff_secondDiff
      (hbc.comp (RieszPoincare.Providers.Convex.continuous_torusProj d)) _).2 fun x w => ?_
    have hmx := (RieszPoincare.Providers.Convex.convexOn_iff_secondDiff
      (hm.comp (RieszPoincare.Providers.Convex.continuous_torusProj d)) κ).1 hconv x w
    have hk : 0 ≤ κ * ‖w‖ ^ 2 := mul_nonneg hκ (sq_nonneg _)
    have hVx := secondDiff_backgroundPotential (g := g) (μ := μ) (c := c) (M := Real.exp (d * κ / 4))
      hgi hgc hμc (fun x => (Real.exp_pos _).le) (fun x => (hbd x).2) hnorm hk (torusProj d w)
      (fun Y => by
        have := midpoint_torus hm hconv Y w
        simp only [μ]
        linarith) (torusProj d x)
    simp only [Function.comp_apply, torusProj_sub', torusProj_add', hb] at hmx ⊢
    rw [← hK] at hVx
    have hβK : β * (κ * ‖w‖ ^ 2 * K) ≤ B * (κ * ‖w‖ ^ 2 * K) :=
      mul_le_mul_of_nonneg_right hβB (mul_nonneg hk hK0)
    have hβV := mul_le_mul_of_nonneg_left hVx hβ
    nlinarith
  intro Q f hf
  have hQ : Q = CanonicalLaw (N := N) g (fun x => Real.exp (b x)) β :=
    torusModulatedLaw_eq_canonicalLaw m s a β hZ
  rw [hQ]
  exact hC N hN β hβ hβB b hbc hnormb hconvb f hf

end RieszPoincare.Providers.TorusPI
