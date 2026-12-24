module

/-
Multi-label disintegration of the periodic Riesz law (App. A, L4835–L4846):

> Given `X_{S^c}`, write `μ` for the original Gibbs conditional restricted to `Q^S` and
> normalized ...

INTERNAL PROVIDER STATEMENTS (no frozen counterpart). Generalises the single-label tower identity
`Assembly2.lintegral_canonicalLaw_slot` from one label `i` to a label set `S`.

Encoding: `blockMerge S X Y` replaces the labels of `X` in `S` by those of `Y`
(`Y : Configuration d N` is a full configuration, of which only `Y_S` is used; since Haar measure
on `𝕋^d` is a probability measure, integrating out `Y_{S^c}` is harmless).
`blockLaw S W X = NormalizedTilt volume (Y ↦ W(blockMerge S X Y))` is the Gibbs conditional
`μ_{X_{S^c}}` of the labels in `S` given the others.

* `measurePreserving_blockMerge`: `(X, Y) ↦ blockMerge S X Y` pushes `m^{⊗N} ⊗ m^{⊗N}` to
  `m^{⊗N}`;
* `lintegral_normalizedTilt_block`: for every measurable integrable weight `W ≥ 0`,
  `∫⁻ H dP_W = ∫⁻ (∫⁻ H(blockMerge S X Y) dμ_{S,X}(Y)) dP_W(X)` (the disintegration
  `P = P_{S^c} ⊗ μ_{X_{S^c}}` as a tower identity);
* `lintegral_canonicalLaw_block`: the same for `P = CanonicalLaw g q β`;
* `lintegral_canonicalLaw_blockSel`: the label set chosen as a (measurable, finitely-valued)
  function `σ` of the configuration:
  `∫⁻ H dP = ∑_S ∫⁻ (∫⁻ 1{σ(X^{S←Y}) = S} H(X^{S←Y}) dμ_{S,X}(Y)) dP(X)`.
-/
public import RieszPoincare.Providers.PeriodicBulk.Assembly2.OneTag

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly3

open MeasureTheory Finset
open scoped ENNReal

variable {d N : ℕ}

/-- Replace the labels in `S` of `X` by those of `Y`. -/
def blockMerge (S : Finset (Fin N)) (X Y : Configuration d N) : Configuration d N :=
  fun k => if k ∈ S then Y k else X k

lemma blockMerge_of_mem {S : Finset (Fin N)} (X Y : Configuration d N) {k : Fin N} (hk : k ∈ S) :
    blockMerge S X Y k = Y k := if_pos hk

lemma blockMerge_of_not_mem {S : Finset (Fin N)} (X Y : Configuration d N) {k : Fin N}
    (hk : k ∉ S) : blockMerge S X Y k = X k := if_neg hk

lemma blockMerge_blockMerge_left (S : Finset (Fin N)) (X Y Y' : Configuration d N) :
    blockMerge S (blockMerge S X Y') Y = blockMerge S X Y := by
  funext k
  unfold blockMerge
  split_ifs <;> rfl

lemma blockMerge_self (S : Finset (Fin N)) (X : Configuration d N) : blockMerge S X X = X := by
  funext k
  unfold blockMerge
  split_ifs <;> rfl

lemma measurable_blockMerge (S : Finset (Fin N)) :
    Measurable fun p : Configuration d N × Configuration d N => blockMerge S p.1 p.2 := by
  refine measurable_pi_lambda _ fun k => ?_
  unfold blockMerge
  by_cases hk : k ∈ S
  · simp only [hk, if_true]
    exact (measurable_pi_apply k).comp measurable_snd
  · simp only [hk, if_false]
    exact (measurable_pi_apply k).comp measurable_fst

lemma measurable_blockMerge_right (S : Finset (Fin N)) (X : Configuration d N) :
    Measurable fun Y : Configuration d N => blockMerge S X Y :=
  (measurable_blockMerge S).comp (measurable_const.prodMk measurable_id)

lemma preimage_blockMerge_pi (S : Finset (Fin N)) (s : Fin N → Set (UnitAddTorus (Fin d))) :
    (fun p : Configuration d N × Configuration d N => blockMerge S p.1 p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun k => if k ∈ S then Set.univ else s k) ×ˢ
        Set.univ.pi (fun k => if k ∈ S then s k else Set.univ) := by
  ext ⟨X, Y⟩
  simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, blockMerge]
  constructor
  · intro h
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have := h k
      split_ifs at this ⊢ with hk
      · exact Set.mem_univ _
      · exact this
    · have := h k
      split_ifs at this ⊢ with hk
      · exact this
      · exact Set.mem_univ _
  · rintro ⟨h1, h2⟩ k
    have a1 := h1 k
    have a2 := h2 k
    split_ifs at a1 a2 ⊢ with hk
    · exact a2
    · exact a1

/-- `(X, Y) ↦ X^{S←Y}` pushes `m^{⊗N} ⊗ m^{⊗N}` forward to `m^{⊗N}`. -/
theorem measurePreserving_blockMerge (S : Finset (Fin N)) :
    MeasurePreserving (fun p : Configuration d N × Configuration d N => blockMerge S p.1 p.2)
      ((volume : Measure (Configuration d N)).prod volume) volume := by
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  refine ⟨measurable_blockMerge S, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_blockMerge S) (MeasurableSet.univ_pi hs),
    preimage_blockMerge_pi, Measure.prod_prod,
    show (volume : Measure (Configuration d N)) =
      Measure.pi fun _ : Fin N => (volume : Measure (UnitAddTorus (Fin d))) from rfl,
    Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs <;> simp [measure_univ]

/-- **Block slot identity for Haar measure**: `∫⁻ F dm^{⊗N} = ∫⁻∫⁻ F(X^{S←Y}) dm^{⊗N}(Y) dm^{⊗N}(X)`. -/
theorem lintegral_blockMerge (S : Finset (Fin N)) (F : Configuration d N → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ X, F X = ∫⁻ X, ∫⁻ Y, F (blockMerge S X Y) := by
  rw [← (measurePreserving_blockMerge S).lintegral_comp hF,
    lintegral_prod (fun p : Configuration d N × Configuration d N => F (blockMerge S p.1 p.2))
      (hF.comp (measurable_blockMerge S)).aemeasurable]

/-- The Gibbs conditional of the labels in `S` given `X_{S^c}`, for the weight `W`. -/
noncomputable def blockLaw (S : Finset (Fin N)) (W : Configuration d N → ℝ)
    (X : Configuration d N) : Measure (Configuration d N) :=
  NormalizedTilt volume fun Y => W (blockMerge S X Y)

lemma blockLaw_blockMerge (S : Finset (Fin N)) (W : Configuration d N → ℝ)
    (X Y' : Configuration d N) : blockLaw S W (blockMerge S X Y') = blockLaw S W X := by
  unfold blockLaw
  simp only [blockMerge_blockMerge_left]

/-- **Disintegration over `X_{S^c}`** for a normalised tilt of Haar measure:
`∫⁻ H dP_W = ∫⁻ (∫⁻ H(X^{S←Y}) dμ_{S,X}(Y)) dP_W(X)`, `P_W = NormalizedTilt m^{⊗N} W`. -/
theorem lintegral_normalizedTilt_block (S : Finset (Fin N)) {W : Configuration d N → ℝ}
    (hWm : Measurable W) (hW0 : ∀ X, 0 ≤ W X)
    (hWi : Integrable W (volume : Measure (Configuration d N)))
    (H : Configuration d N → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ X, H X ∂(NormalizedTilt volume W) =
      ∫⁻ X, (∫⁻ Y, H (blockMerge S X Y) ∂(blockLaw S W X)) ∂(NormalizedTilt volume W) := by
  classical
  set Z := ∫ X, W X ∂(volume : Measure (Configuration d N)) with hZdef
  have hZ0 : 0 ≤ Z := integral_nonneg hW0
  set ZS : Configuration d N → ℝ := fun X => ∫ Y, W (blockMerge S X Y) with hZSdef
  have hWMm : Measurable fun p : Configuration d N × Configuration d N =>
      W (blockMerge S p.1 p.2) := hWm.comp (measurable_blockMerge S)
  have hZSm : Measurable ZS :=
    (StronglyMeasurable.integral_prod_right' (ν := volume) hWMm.stronglyMeasurable).measurable
  have hP : ∀ F : Configuration d N → ℝ≥0∞, ∫⁻ X, F X ∂(NormalizedTilt volume W) =
      ∫⁻ X, ENNReal.ofReal (W X / Z) * F X := by
    intro F
    unfold NormalizedTilt
    exact lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (ENNReal.measurable_ofReal.comp (hWm.div_const _))
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F
  set Φ : Configuration d N → ℝ≥0∞ := fun X =>
    ∫⁻ Y, H (blockMerge S X Y) ∂(blockLaw S W X) with hΦdef
  have hΦeq : ∀ X, Φ X =
      ∫⁻ Y, ENNReal.ofReal (W (blockMerge S X Y) / ZS X) * H (blockMerge S X Y) := by
    intro X
    simp only [hΦdef, blockLaw, NormalizedTilt]
    exact lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (ENNReal.measurable_ofReal.comp
        ((hWm.comp (measurable_blockMerge_right S X)).div_const _))
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _
  have hΦm : Measurable Φ := by
    have : Φ = fun X =>
        ∫⁻ Y, ENNReal.ofReal (W (blockMerge S X Y) / ZS X) * H (blockMerge S X Y) := funext hΦeq
    rw [this]
    refine Measurable.lintegral_prod_right'
      (f := fun p : Configuration d N × Configuration d N =>
        ENNReal.ofReal (W (blockMerge S p.1 p.2) / ZS p.1) * H (blockMerge S p.1 p.2)) ?_
    exact (ENNReal.measurable_ofReal.comp (hWMm.div (hZSm.comp measurable_fst))).mul
      (hH.comp (measurable_blockMerge S))
  have hΦupd : ∀ X Y, Φ (blockMerge S X Y) = Φ X := by
    intro X Y
    simp only [hΦdef, blockLaw_blockMerge, blockMerge_blockMerge_left]
  -- almost every section of `W ∘ blockMerge` is integrable
  have hsec : ∀ᵐ X ∂(volume : Measure (Configuration d N)),
      Integrable fun Y => W (blockMerge S X Y) := by
    have hI : Integrable (fun p : Configuration d N × Configuration d N =>
        W (blockMerge S p.1 p.2)) ((volume : Measure (Configuration d N)).prod volume) :=
      (measurePreserving_blockMerge S).integrable_comp_of_integrable hWi
    exact hI.prod_right_ae
  rw [hP, hP]
  rw [lintegral_blockMerge S (fun X => ENNReal.ofReal (W X / Z) * H X)
      ((ENNReal.measurable_ofReal.comp (hWm.div_const _)).mul hH),
    lintegral_blockMerge S (fun X => ENNReal.ofReal (W X / Z) * Φ X)
      ((ENNReal.measurable_ofReal.comp (hWm.div_const _)).mul hΦm)]
  refine lintegral_congr_ae (hsec.mono fun X hX => ?_)
  simp only [hΦupd]
  have hWX0 : ∀ Y, 0 ≤ W (blockMerge S X Y) := fun Y => hW0 _
  have hmX : Measurable fun Y => ENNReal.ofReal (W (blockMerge S X Y) / Z) :=
    ENNReal.measurable_ofReal.comp ((hWm.comp (measurable_blockMerge_right S X)).div_const _)
  have hint : ∫⁻ Y, ENNReal.ofReal (W (blockMerge S X Y) / Z) = ENNReal.ofReal (ZS X / Z) := by
    rw [hZSdef, ← integral_div, ofReal_integral_eq_lintegral_ofReal (hX.div_const Z)
      (Filter.Eventually.of_forall fun Y => div_nonneg (hWX0 Y) hZ0)]
  rw [lintegral_mul_const _ hmX, hint, hΦeq X]
  rcases (integral_nonneg hWX0 : 0 ≤ ZS X).eq_or_lt with h0 | hpos
  · -- `Z_S(X) = 0`: the section vanishes a.e.
    have h0' : ZS X = 0 := h0.symm
    have hz : (fun Y => W (blockMerge S X Y)) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg hWX0 hX).1 h0'
    rw [h0', zero_div, ENNReal.ofReal_zero, zero_mul,
      lintegral_congr_ae (g := fun _ => (0 : ℝ≥0∞)) ?_, lintegral_zero]
    filter_upwards [hz] with Y hY
    simp [show W (blockMerge S X Y) = 0 from hY]
  · have hpos' : 0 < ZS X := hpos
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun Y => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hpos'.le hZ0), mul_comm (ZS X / Z),
      div_mul_div_cancel₀ hpos'.ne']

/-- **Disintegration of the periodic Riesz law over `X_{S^c}`** (L4835–L4846):
`P(dX) = P_{S^c}(dX_{S^c}) μ_{X_{S^c}}(dX_S)` as the tower identity
`∫⁻ H dP = ∫⁻ (∫⁻ H(X^{S←Y}) dμ_{S,X}(Y)) dP(X)`, `μ_{S,X} = blockLaw S W X`, `W` the Gibbs
weight. Hypotheses: `g` measurable and bounded below, `q ≥ 0` with `∫ q > 0`, `β ≥ 0`. -/
theorem lintegral_canonicalLaw_block (g q : UnitAddTorus (Fin d) → ℝ) (hgm : Measurable g)
    (c : ℝ) (hc : 0 ≤ c) (hgl : ∀ x, -c ≤ g x) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x)
    (hq1 : 0 < ∫ x, q x) (β : ℝ) (hβ : 0 ≤ β) (S : Finset (Fin N))
    (H : Configuration d N → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ X, H X ∂(CanonicalLaw g q β) =
      ∫⁻ X, (∫⁻ Y, H (blockMerge S X Y) ∂(blockLaw S (GibbsWeight g q β) X))
        ∂(CanonicalLaw g q β) := by
  have hWi := (RieszPoincare.Providers.Misc.gibbsWeight_normalizer_of_pos (N := N) g q hgm c hc
    hgl hq0 hq1 β hβ).1
  exact lintegral_normalizedTilt_block S
    (RieszPoincare.Providers.TorusKernel.gibbsWeight_measurable g q hgm hqm β)
    (fun X => mul_nonneg (Real.exp_pos _).le (prod_nonneg fun _ _ => hq0 _)) hWi H hH

/-- **Label set chosen as a function of the configuration.** For a measurable selector
`σ : Configuration d N → Finset (Fin N)`,
`∫⁻ H dP = ∑_S ∫⁻ (∫⁻ 1{σ(X^{S←Y}) = S} H(X^{S←Y}) dμ_{S,X}(Y)) dP(X)`. -/
theorem lintegral_canonicalLaw_blockSel (g q : UnitAddTorus (Fin d) → ℝ) (hgm : Measurable g)
    (c : ℝ) (hc : 0 ≤ c) (hgl : ∀ x, -c ≤ g x) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x)
    (hq1 : 0 < ∫ x, q x) (β : ℝ) (hβ : 0 ≤ β) (σ : Configuration d N → Finset (Fin N))
    (hσ : Measurable σ) (H : Configuration d N → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ X, H X ∂(CanonicalLaw g q β) =
      ∑ S : Finset (Fin N), ∫⁻ X, (∫⁻ Y, ({Z | σ Z = S} : Set (Configuration d N)).indicator H
        (blockMerge S X Y) ∂(blockLaw S (GibbsWeight g q β) X)) ∂(CanonicalLaw g q β) := by
  classical
  have hmS : ∀ S : Finset (Fin N), MeasurableSet {Z : Configuration d N | σ Z = S} :=
    fun S => hσ (measurableSet_singleton S)
  have hsplit : ∀ X, H X = ∑ S : Finset (Fin N),
      ({Z | σ Z = S} : Set (Configuration d N)).indicator H X := by
    intro X
    rw [Finset.sum_eq_single (σ X)]
    · simp [Set.indicator]
    · intro S _ hS
      simp [Set.indicator, Ne.symm hS]
    · simp
  rw [show (∫⁻ X, H X ∂(CanonicalLaw g q β)) = ∫⁻ X, ∑ S : Finset (Fin N),
      ({Z | σ Z = S} : Set (Configuration d N)).indicator H X ∂(CanonicalLaw g q β) from
      lintegral_congr fun X => hsplit X,
    lintegral_finsetSum _ fun S _ => hH.indicator (hmS S)]
  refine Finset.sum_congr rfl fun S _ => ?_
  exact lintegral_canonicalLaw_block g q hgm c hc hgl hqm hq0 hq1 β hβ S _
    (hH.indicator (hmS S))

end RieszPoincare.Providers.PeriodicBulk.Assembly3
