module

/-
The one-tag law `ν_Y` of the unconstrained periodic Riesz law and its disintegration
(App. A, L4363–L4369 and L4835–L4836, L4867–L4871).

> For at most `N` exterior sites `Y`, put `U_Y(z) = a ∑_{y ∈ Y} G(z - y)` and
> `ν_Y = e^{-U_Y} σ / Z_Y`.

INTERNAL PROVIDER STATEMENTS (no frozen counterpart). Encoding, for the law
`P = CanonicalLaw g q β` on `Configuration d N` (`a = β/N`, `σ = q m`): the exterior is
`Y = X_{-i}`, never formed as an `(N-1)`-point configuration; every `Y`-quantity is a function of
`X` that does not depend on `x_i` (as in the audited `Disintegration.lean`, which treats the
constrained `P*`):

* `tagPot g β i X x = (β/N) ∑_{j ≠ i} g(x - x_j)` (`U_Y`, with the raw kernel `g`; adding the
  constant `c` of `G = g + c` changes neither `ν_Y` nor `P`);
* `tagWeight g q β i X x = q(x) e^{-U_Y(x)}`, `tagLaw g q β i X = NormalizedTilt m (tagWeight …)`
  (`ν_Y`);
* `restWeight g q β i X` = the Gibbs weight of the other labels.

Results:
* `gibbsWeight_update`: `W(X^{i→x}) = restWeight_i(X) · tagWeight_i(X, x)`;
* `lintegral_canonicalLaw_slot` (the disintegration `P(dX) = P_{-i}(dY) ν_Y(dx_i)`, stated as a
  tower identity): `∫⁻ H dP = ∫⁻ (∫⁻ H(X^{i→x}) dν_{X_{-i}}(x)) dP(X)` for measurable `H ≥ 0`.
-/
public import RieszPoincare.Providers.PeriodicBulk.Disintegration
public import RieszPoincare.Providers.Misc.CanonicalLawProb

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly2

open MeasureTheory Finset
open scoped ENNReal

variable {d N : ℕ}

/-- The Tablet pair energy is `N⁻¹` times the symmetric pair energy of `Exchange.lean`. -/
lemma PairEnergy_eq_pairEnergy (g : UnitAddTorus (Fin d) → ℝ) (hg : ∀ x, g (-x) = g x)
    (X : Configuration d N) :
    PairEnergy g X = (N : ℝ)⁻¹ * pairEnergy (fun x y => g (x - y)) X := by
  unfold PairEnergy pairEnergy
  congr 1
  have hsym : ∀ j k : Fin N, g (X k - X j) = g (X j - X k) := fun j k => by
    rw [← neg_sub, hg]
  have h1 : (∑ j : Fin N, ∑ k : Fin N, if j = k then (0 : ℝ) else g (X j - X k)) =
      (∑ j : Fin N, ∑ k : Fin N, if j < k then g (X j - X k) else 0) +
        ∑ j : Fin N, ∑ k : Fin N, if k < j then g (X j - X k) else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy j k with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have h2 : (∑ j : Fin N, ∑ k : Fin N, if k < j then g (X j - X k) else 0) =
      ∑ j : Fin N, ∑ k : Fin N, if j < k then g (X j - X k) else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [hsym]
  rw [h1, h2]
  ring

/-- `U_Y(x) = (β/N) ∑_{j ≠ i} g(x - x_j)` for the exterior `Y = X_{-i}`. -/
noncomputable def tagPot (g : UnitAddTorus (Fin d) → ℝ) (β : ℝ) (i : Fin N)
    (X : Configuration d N) (x : UnitAddTorus (Fin d)) : ℝ :=
  β / N * ∑ j ∈ univ.erase i, g (x - X j)

/-- The unnormalised one-tag density `q(x) e^{-U_Y(x)}`. -/
noncomputable def tagWeight (g q : UnitAddTorus (Fin d) → ℝ) (β : ℝ) (i : Fin N)
    (X : Configuration d N) (x : UnitAddTorus (Fin d)) : ℝ :=
  q x * Real.exp (-tagPot g β i X x)

/-- The one-tag law `ν_Y = e^{-U_Y} σ / Z_Y` (L4363–L4364), `Y = X_{-i}`. -/
noncomputable def tagLaw (g q : UnitAddTorus (Fin d) → ℝ) (β : ℝ) (i : Fin N)
    (X : Configuration d N) : Measure (UnitAddTorus (Fin d)) :=
  NormalizedTilt volume (tagWeight g q β i X)

/-- The Gibbs weight of the labels other than `i`. -/
noncomputable def restWeight (g q : UnitAddTorus (Fin d) → ℝ) (β : ℝ) (i : Fin N)
    (X : Configuration d N) : ℝ :=
  Real.exp (-(β / N) * Em (fun x y => g (x - y)) i X) * ∏ j ∈ univ.erase i, q (X j)

lemma tagWeight_update (g q : UnitAddTorus (Fin d) → ℝ) (β : ℝ) (i : Fin N)
    (X : Configuration d N) (y : UnitAddTorus (Fin d)) :
    tagWeight g q β i (Function.update X i y) = tagWeight g q β i X := by
  funext x
  unfold tagWeight tagPot
  have : ∑ j ∈ univ.erase i, g (x - Function.update X i y j) = ∑ j ∈ univ.erase i, g (x - X j) :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [this]

lemma tagLaw_update (g q : UnitAddTorus (Fin d) → ℝ) (β : ℝ) (i : Fin N)
    (X : Configuration d N) (y : UnitAddTorus (Fin d)) :
    tagLaw g q β i (Function.update X i y) = tagLaw g q β i X := by
  unfold tagLaw; rw [tagWeight_update]

lemma restWeight_update (g q : UnitAddTorus (Fin d) → ℝ) (hg : ∀ x, g (-x) = g x) (β : ℝ)
    (i : Fin N) (X : Configuration d N) (y : UnitAddTorus (Fin d)) :
    restWeight g q β i (Function.update X i y) = restWeight g q β i X := by
  have hG : ∀ x y : UnitAddTorus (Fin d), g (x - y) = g (y - x) := fun x y => by
    rw [← neg_sub, hg]
  unfold restWeight
  rw [Em_update _ hG]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- **Slot factorisation of the Gibbs weight**: `W(X^{i→x}) = W_{-i}(X) q(x) e^{-U_Y(x)}`. -/
lemma gibbsWeight_update (g q : UnitAddTorus (Fin d) → ℝ) (hg : ∀ x, g (-x) = g x) (β : ℝ)
    (i : Fin N) (X : Configuration d N) (x : UnitAddTorus (Fin d)) :
    GibbsWeight g q β (Function.update X i x) = restWeight g q β i X * tagWeight g q β i X x := by
  have hG : ∀ x y : UnitAddTorus (Fin d), g (x - y) = g (y - x) := fun x y => by
    rw [← neg_sub, hg]
  unfold GibbsWeight restWeight tagWeight tagPot ProductDensity
  rw [PairEnergy_eq_pairEnergy g hg, pairEnergy_update _ hG,
    ← mul_prod_erase univ _ (mem_univ i), Function.update_self]
  have hprod : ∏ j ∈ univ.erase i, q (Function.update X i x j) = ∏ j ∈ univ.erase i, q (X j) :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [hprod]
  have he : -β * ((N : ℝ)⁻¹ * (Em (fun x y => g (x - y)) i X +
      ∑ j ∈ univ.erase i, g (x - X j))) =
      -(β / N) * Em (fun x y => g (x - y)) i X + -(β / N * ∑ j ∈ univ.erase i, g (x - X j)) := by
    ring
  rw [he, Real.exp_add]
  ring


/-! ### Measurability and positivity of the one-tag weight -/

section Facts

variable (g q : UnitAddTorus (Fin d) → ℝ) (hgm : Measurable g) (c : ℝ) (hc : 0 ≤ c)
  (hgl : ∀ x, -c ≤ g x) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x) (β : ℝ) (hβ : 0 ≤ β)

include hgm hqm in
lemma measurable_tagWeight (i : Fin N) :
    Measurable fun p : Configuration d N × UnitAddTorus (Fin d) => tagWeight g q β i p.1 p.2 := by
  unfold tagWeight tagPot
  refine (hqm.comp measurable_snd).mul (Measurable.exp (Measurable.neg ?_))
  refine measurable_const.mul (Finset.measurable_sum _ fun j _ => ?_)
  exact hgm.comp (measurable_snd.sub ((measurable_pi_apply j).comp measurable_fst))

include hc hgl hβ in
lemma tagPot_ge (i : Fin N) (X : Configuration d N) (x : UnitAddTorus (Fin d)) :
    -(β * c) ≤ tagPot g β i X x := by
  unfold tagPot
  have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos i
  have hcard : ((univ.erase i).card : ℝ) ≤ N := by
    have := card_erase_le (s := (univ : Finset (Fin N))) (a := i)
    simp only [card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hsum : -((univ.erase i).card * c) ≤ ∑ j ∈ univ.erase i, g (x - X j) := by
    have := sum_le_sum fun j (_ : j ∈ univ.erase i) => hgl (x - X j)
    simpa [sum_const, nsmul_eq_mul] using this
  have h1 : β / N * (-((univ.erase i).card * c)) ≥ -(β * c) := by
    have : β / N * ((univ.erase i).card * c) ≤ β * c := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hN]
      have := mul_le_mul_of_nonneg_left hcard (mul_nonneg hβ hc)
      nlinarith
    linarith
  exact h1.le.trans (mul_le_mul_of_nonneg_left hsum (div_nonneg hβ hN.le))

include hc hgl hq0 hβ in
lemma tagWeight_le (i : Fin N) (X : Configuration d N) (x : UnitAddTorus (Fin d)) :
    tagWeight g q β i X x ≤ q x * Real.exp (β * c) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [tagPot_ge g c hc hgl β hβ i X x]))
    (hq0 x)

include hq0 in
lemma tagWeight_nonneg (i : Fin N) (X : Configuration d N) (x : UnitAddTorus (Fin d)) :
    0 ≤ tagWeight g q β i X x :=
  mul_nonneg (hq0 x) (Real.exp_pos _).le

variable (hqi : Integrable q (volume : Measure (UnitAddTorus (Fin d)))) (hq1 : 0 < ∫ x, q x)

include hgm hc hgl hqm hq0 hβ hqi in
lemma integrable_tagWeight (i : Fin N) (X : Configuration d N) :
    Integrable (tagWeight g q β i X) (volume : Measure (UnitAddTorus (Fin d))) := by
  refine (hqi.mul_const (Real.exp (β * c))).mono
    ((measurable_tagWeight g q hgm hqm β i).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (tagWeight_nonneg g q hq0 β i X x),
    Real.norm_of_nonneg (mul_nonneg (hq0 x) (Real.exp_pos _).le)]
  exact tagWeight_le g q c hc hgl hq0 β hβ i X x

include hgm hc hgl hqm hq0 hβ hqi hq1 in
/-- `Z_Y > 0`. -/
lemma tagZ_pos (i : Fin N) (X : Configuration d N) :
    0 < ∫ x, tagWeight g q β i X x := by
  have hT := integrable_tagWeight g q hgm c hc hgl hqm hq0 β hβ hqi i X
  rw [integral_pos_iff_support_of_nonneg (tagWeight_nonneg g q hq0 β i X) hT]
  rw [integral_pos_iff_support_of_nonneg hq0 hqi] at hq1
  have : Function.support (tagWeight g q β i X) = Function.support q := by
    ext x
    simp [Function.mem_support, tagWeight, (Real.exp_pos _).ne']
  rwa [this]

include hgm hqm in
lemma measurable_tagZ (i : Fin N) :
    Measurable fun X : Configuration d N => ∫ x, tagWeight g q β i X x := by
  have h := (measurable_tagWeight g q hgm hqm β i).stronglyMeasurable
  exact (StronglyMeasurable.integral_prod_right' (ν := volume) h).measurable

end Facts

/-- **Slot disintegration of Haar measure** (lintegral form):
`∫⁻ F dm^{⊗N} = ∫⁻ (∫⁻ F(X^{i→y}) dm(y)) dm^{⊗N}(X)`. -/
lemma lintegral_slot (i : Fin N) (F : Configuration d N → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ X, F X = ∫⁻ X, ∫⁻ y, F (Function.update X i y) := by
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  set π : Measure (Configuration d N) := Measure.pi fun _ => volume
  have hπ : (volume : Measure (Configuration d N)) = π := rfl
  have hmp := measurePreserving_exch (volume : Measure (UnitAddTorus (Fin d))) (N := N) i
  have e1 : ∫⁻ p, F p.1 ∂(π.prod (volume : Measure (UnitAddTorus (Fin d)))) = ∫⁻ X, F X ∂π := by
    rw [lintegral_prod (fun p : Configuration d N × UnitAddTorus (Fin d) => F p.1)
      (hF.comp measurable_fst).aemeasurable]
    simp
  have e2 : ∫⁻ p, F (exch i p).1 ∂(π.prod (volume : Measure (UnitAddTorus (Fin d)))) = ∫⁻ p, F p.1 ∂(π.prod (volume : Measure (UnitAddTorus (Fin d)))) :=
    hmp.lintegral_comp (hF.comp measurable_fst)
  rw [hπ, ← e1, ← e2, lintegral_prod (fun p : Configuration d N × UnitAddTorus (Fin d) =>
    F (exch i p).1) ((hF.comp measurable_fst).comp (measurable_exch i)).aemeasurable]
  rfl


lemma restWeight_nonneg (g q : UnitAddTorus (Fin d) → ℝ) (hq0 : ∀ x, 0 ≤ q x) (β : ℝ)
    (i : Fin N) (X : Configuration d N) : 0 ≤ restWeight g q β i X :=
  mul_nonneg (Real.exp_pos _).le (prod_nonneg fun _ _ => hq0 _)

/-- **Disintegration of the unconstrained law over `X_{-i}`** (L4835–L4836, L4867–L4871):
`P(dX) = P_{-i}(dY) ν_Y(dx_i)`, as the tower identity
`∫⁻ H dP = ∫⁻ (∫⁻ H(X^{i→x}) dν_{X_{-i}}(x)) dP(X)` for measurable `H ≥ 0`. Hypotheses: `g`
measurable, even and bounded below, `q ≥ 0` measurable and integrable with `∫ q > 0`,
`β ≥ 0`. -/
theorem lintegral_canonicalLaw_slot (g q : UnitAddTorus (Fin d) → ℝ) (hgm : Measurable g)
    (hg : ∀ x, g (-x) = g x) (c : ℝ) (hc : 0 ≤ c) (hgl : ∀ x, -c ≤ g x) (hqm : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hqi : Integrable q (volume : Measure (UnitAddTorus (Fin d))))
    (hq1 : 0 < ∫ x, q x) (β : ℝ) (hβ : 0 ≤ β) (i : Fin N) (H : Configuration d N → ℝ≥0∞)
    (hH : Measurable H) :
    ∫⁻ X, H X ∂(CanonicalLaw g q β) =
      ∫⁻ X, (∫⁻ x, H (Function.update X i x) ∂(tagLaw g q β i X)) ∂(CanonicalLaw g q β) := by
  classical
  set W := GibbsWeight (N := N) g q β with hWdef
  have hWm : Measurable W :=
    RieszPoincare.Providers.TorusKernel.gibbsWeight_measurable g q hgm hqm β
  set Z := ∫ X, W X ∂(volume : Measure (Configuration d N)) with hZdef
  set T := tagWeight g q β i with hTdef
  set Zt : Configuration d N → ℝ := fun X => ∫ x, T X x with hZtdef
  have hTm := measurable_tagWeight g q hgm hqm β i
  have hZtm : Measurable Zt := measurable_tagZ g q hgm hqm β i
  have hZt0 : ∀ X, 0 < Zt X := fun X => tagZ_pos g q hgm c hc hgl hqm hq0 β hβ hqi hq1 i X
  have hT0 : ∀ X x, 0 ≤ T X x := tagWeight_nonneg g q hq0 β i
  have hP : ∀ F : Configuration d N → ℝ≥0∞, ∫⁻ X, F X ∂(CanonicalLaw g q β) =
      ∫⁻ X, ENNReal.ofReal (W X / Z) * F X := by
    intro F
    unfold CanonicalLaw NormalizedTilt
    exact lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (ENNReal.measurable_ofReal.comp (hWm.div_const _))
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F
  -- the inner integral against `ν_Y`
  set Φ : Configuration d N → ℝ≥0∞ := fun X =>
    ∫⁻ x, H (Function.update X i x) ∂(tagLaw g q β i X) with hΦdef
  have hΦeq : ∀ X, Φ X = ∫⁻ x, ENNReal.ofReal (T X x / Zt X) * H (Function.update X i x) := by
    intro X
    simp only [hΦdef, tagLaw, NormalizedTilt]
    exact lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (ENNReal.measurable_ofReal.comp ((hTm.comp (measurable_const.prodMk measurable_id)).div_const _))
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _
  have hΦm : Measurable Φ := by
    have : Φ = fun X => ∫⁻ x, ENNReal.ofReal (T X x / Zt X) * H (Function.update X i x) :=
      funext hΦeq
    rw [this]
    refine Measurable.lintegral_prod_right' (f := fun p : Configuration d N × UnitAddTorus (Fin d) =>
      ENNReal.ofReal (T p.1 p.2 / Zt p.1) * H (Function.update p.1 i p.2)) ?_
    exact (ENNReal.measurable_ofReal.comp (hTm.div (hZtm.comp measurable_fst))).mul
      (hH.comp measurable_update')
  have hΦupd : ∀ X y, Φ (Function.update X i y) = Φ X := by
    intro X y
    simp only [hΦdef, tagLaw_update, Function.update_idem]
  -- factorisation of the weight
  have hfac : ∀ X y, ENNReal.ofReal (W (Function.update X i y) / Z) =
      ENNReal.ofReal (restWeight g q β i X / Z) * ENNReal.ofReal (T X y) := by
    intro X y
    rw [hWdef, gibbsWeight_update g q hg β i X y, ← ENNReal.ofReal_mul
      (div_nonneg (restWeight_nonneg g q hq0 β i X) (integral_nonneg fun _ => by
        exact mul_nonneg (Real.exp_pos _).le (prod_nonneg fun _ _ => hq0 _)))]
    congr 1
    ring
  have hTint : ∀ X, ∫⁻ y, ENNReal.ofReal (T X y) = ENNReal.ofReal (Zt X) := by
    intro X
    rw [hZtdef, ofReal_integral_eq_lintegral_ofReal
      (integrable_tagWeight g q hgm c hc hgl hqm hq0 β hβ hqi i X)
      (Filter.Eventually.of_forall (hT0 X))]
  rw [hP, hP]
  rw [lintegral_slot i (fun X => ENNReal.ofReal (W X / Z) * H X)
      ((ENNReal.measurable_ofReal.comp (hWm.div_const _)).mul hH),
    lintegral_slot i (fun X => ENNReal.ofReal (W X / Z) * Φ X)
      ((ENNReal.measurable_ofReal.comp (hWm.div_const _)).mul hΦm)]
  refine lintegral_congr fun X => ?_
  simp only [hfac, hΦupd, mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  have hTXm : Measurable fun x => ENNReal.ofReal (T X x) :=
    ENNReal.measurable_ofReal.comp (hTm.comp (measurable_const.prodMk measurable_id))
  rw [lintegral_mul_const _ hTXm, hTint X, hΦeq X, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (hZt0 X).le, mul_div_cancel₀ _ (hZt0 X).ne']

end RieszPoincare.Providers.PeriodicBulk.Assembly2
