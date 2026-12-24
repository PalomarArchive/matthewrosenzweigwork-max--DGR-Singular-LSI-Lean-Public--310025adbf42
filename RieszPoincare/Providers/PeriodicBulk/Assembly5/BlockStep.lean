module

/-
The block-integration step of `prop:periodic-bulk#local-block-gradient` (App. A, L4835–L4856):
integrate a fibrewise block variance bound over the exterior `X_{S^c}` with the original law.

> Given `X_{S^c}`, write `μ` for the original Gibbs conditional restricted to `Q^S` and
> normalized, retaining the restriction probability as a prefactor. ...
> `2 D₀ |Q| Var_μ f ≤ C_{K,M} l^{d+2} E_μ[∑_{k∈S} |∇_k f|²]`.

INTERNAL PROVIDER STATEMENTS (no frozen counterpart).

* `bmean S b L W f X`: the block mean `∫_E f(X^{S←Y}) W(X^{S←Y}) dY / ∫_E W(X^{S←Y}) dY`,
  `E = blockBoxEvent S b L` (a function of `X_{S^c}` only: `bmean_merge`, `bmean_update`);
* `lintegral_blockLaw_box`: `∫⁻_E φ(X^{S←Y}) dμ_{S,X}(Y) = ofReal (∫_E φ W / Z_S)`;
* `block_step` (item (i)): if `A` is a measurable set of configurations depending only on
  `X_{S^c}`, and for every `X ∈ A` the unnormalised block inequality
  `∫_E (f(X^{S←Y}) - m)² W ≤ K ∫_E G_S W` holds (supplied by `block_poincare_torus`), then
  `∫_{A ∩ E} (f - m)² dP ≤ K ∫_{A ∩ E} G_S dP` (lintegral form), by `lintegral_canonicalLaw_block`.
-/
public import RieszPoincare.Providers.PeriodicBulk.Assembly5.Slot

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly5

open MeasureTheory Finset
open scoped ENNReal
open RieszPoincare.Providers.PeriodicBulk RieszPoincare.Providers.PeriodicBulk.Assembly3

variable {d N : ℕ}

/-- The block mean given `X_{S^c}`. -/
noncomputable def bmean (S : Finset (Fin N)) (b L : Fin d → ℝ) (W f : Configuration d N → ℝ)
    (X : Configuration d N) : ℝ :=
  (∫ Y in blockBoxEvent S b L, f (blockMerge S X Y) * W (blockMerge S X Y)) /
    ∫ Y in blockBoxEvent S b L, W (blockMerge S X Y)

lemma bmean_merge (S : Finset (Fin N)) (b L : Fin d → ℝ) (W f : Configuration d N → ℝ)
    (X Y' : Configuration d N) : bmean S b L W f (blockMerge S X Y') = bmean S b L W f X := by
  simp only [bmean, blockMerge_blockMerge_left]

lemma blockMerge_update {S : Finset (Fin N)} {i : Fin N} (hi : i ∈ S) (X : Configuration d N)
    (y : UnitAddTorus (Fin d)) : blockMerge S (Function.update X i y) = blockMerge S X := by
  funext Y k
  unfold blockMerge
  split_ifs with hk
  · rfl
  · rw [Function.update_of_ne (by rintro rfl; exact hk hi)]

lemma bmean_update {S : Finset (Fin N)} {i : Fin N} (hi : i ∈ S) (b L : Fin d → ℝ)
    (W f : Configuration d N → ℝ) (X : Configuration d N) (y : UnitAddTorus (Fin d)) :
    bmean S b L W f (Function.update X i y) = bmean S b L W f X := by
  simp only [bmean, blockMerge_update hi]

lemma measurable_integral_merge (S : Finset (Fin N)) (E : Set (Configuration d N))
    {F : Configuration d N → ℝ} (hF : Measurable F) :
    Measurable fun X : Configuration d N => ∫ Y in E, F (blockMerge S X Y) := by
  have h : StronglyMeasurable (Function.uncurry fun (X Y : Configuration d N) =>
      F (blockMerge S X Y)) :=
    (hF.comp (measurable_blockMerge S)).stronglyMeasurable
  exact (h.integral_prod_right' (ν := (volume : Measure (Configuration d N)).restrict E)).measurable

lemma measurable_bmean (S : Finset (Fin N)) (b L : Fin d → ℝ) {W f : Configuration d N → ℝ}
    (hW : Measurable W) (hf : Measurable f) : Measurable (bmean S b L W f) :=
  (measurable_integral_merge S _ (hf.mul hW)).div (measurable_integral_merge S _ hW)

lemma blockRestrict_blockMerge (S : Finset (Fin N)) (X Y : Configuration d N) :
    blockRestrict S (blockMerge S X Y) = blockRestrict S Y := by
  funext j
  simp only [blockRestrict, blockMerge, ((blockEquiv S).symm j).2, if_true]

lemma blockMerge_mem_blockBoxEvent (S : Finset (Fin N)) (b L : Fin d → ℝ)
    (X Y : Configuration d N) :
    blockMerge S X Y ∈ blockBoxEvent S b L ↔ Y ∈ blockBoxEvent S b L := by
  simp only [blockBoxEvent, Set.mem_preimage, blockRestrict_blockMerge]

/-- **Block-law integrals over the box**: `∫⁻_E φ(X^{S←Y}) dμ_{S,X} = ofReal (∫_E φ W / Z_S)`. -/
lemma lintegral_blockLaw_box (S : Finset (Fin N)) (b L : Fin d → ℝ)
    {W : Configuration d N → ℝ} (hWm : Measurable W) (hW0 : ∀ X, 0 ≤ W X) {Wmax : ℝ}
    (hWb : ∀ X, W X ≤ Wmax) (X : Configuration d N) {φ : Configuration d N → ℝ}
    (hφm : Measurable φ) (hφ0 : ∀ X, 0 ≤ φ X) {Mφ : ℝ} (hφb : ∀ X, φ X ≤ Mφ) :
    ∫⁻ Y, (blockBoxEvent S b L).indicator (fun Y => ENNReal.ofReal (φ (blockMerge S X Y))) Y
        ∂(blockLaw S W X) =
      ENNReal.ofReal ((∫ Y in blockBoxEvent S b L, φ (blockMerge S X Y) * W (blockMerge S X Y)) /
        ∫ Y, W (blockMerge S X Y)) := by
  set E := blockBoxEvent (d := d) S b L
  have hE : MeasurableSet E := measurableSet_blockBoxEvent S b L
  set Z := ∫ Y, W (blockMerge S X Y)
  have hZ0 : 0 ≤ Z := integral_nonneg fun Y => hW0 _
  have hmW : Measurable fun Y => W (blockMerge S X Y) := hWm.comp (measurable_blockMerge_right S X)
  have hmφ : Measurable fun Y => φ (blockMerge S X Y) := hφm.comp (measurable_blockMerge_right S X)
  have hdens : Measurable fun Y => ENNReal.ofReal (W (blockMerge S X Y) / Z) :=
    ENNReal.measurable_ofReal.comp (hmW.div_const _)
  have key := lintegral_withDensity_eq_lintegral_mul (volume : Measure (Configuration d N)) hdens
    (hmφ.ennreal_ofReal.indicator hE)
  rw [blockLaw, NormalizedTilt]
  refine key.trans ?_
  have e : ∀ Y, ((fun Y => ENNReal.ofReal (W (blockMerge S X Y) / Z)) *
      E.indicator (fun Y => ENNReal.ofReal (φ (blockMerge S X Y)))) Y =
      E.indicator (fun Y => ENNReal.ofReal (φ (blockMerge S X Y) * W (blockMerge S X Y) / Z)) Y := by
    intro Y
    simp only [Pi.mul_apply, Set.indicator]
    split_ifs
    · rw [← ENNReal.ofReal_mul (div_nonneg (hW0 _) hZ0)]
      congr 1; ring
    · simp
  rw [lintegral_congr e, lintegral_indicator hE]
  have hWmax : 0 ≤ Wmax := (hW0 X).trans (hWb X)
  have hMφ : 0 ≤ Mφ := (hφ0 X).trans (hφb X)
  have hint : IntegrableOn (fun Y => φ (blockMerge S X Y) * W (blockMerge S X Y) / Z) E := by
    refine Integrable.of_bound ((hmφ.mul hmW).div_const _).aestronglyMeasurable
      (Mφ * Wmax / Z) (Filter.Eventually.of_forall fun Y => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (hφ0 _) (hW0 _)) hZ0)]
    exact div_le_div_of_nonneg_right (mul_le_mul (hφb _) (hWb _) (hW0 _) hMφ) hZ0
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun Y => div_nonneg (mul_nonneg (hφ0 _) (hW0 _)) hZ0),
    integral_div]

lemma sq_sub_le_sq_add (a m : ℝ) {M : ℝ} (ha : |a| ≤ M) : (a - m) ^ 2 ≤ (M + |m|) ^ 2 := by
  have h1 : |a - m| ≤ M + |m| := (abs_sub _ _).trans (by linarith)
  calc (a - m) ^ 2 = |a - m| ^ 2 := (sq_abs _).symm
    _ ≤ (M + |m|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2

/-- **Block integration step** (L4835–L4856). -/
theorem block_step (g q : UnitAddTorus (Fin d) → ℝ) (hgm : Measurable g) (c : ℝ) (hc : 0 ≤ c)
    (hgl : ∀ x, -c ≤ g x) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x) (hq1 : 0 < ∫ x, q x)
    (β : ℝ) (hβ : 0 ≤ β) (S : Finset (Fin N)) (b L : Fin d → ℝ) {Wmax : ℝ}
    (hWb : ∀ X : Configuration d N, GibbsWeight g q β X ≤ Wmax)
    {f : Configuration d N → ℝ} (hfm : Measurable f) {Mf : ℝ} (hfb : ∀ X, |f X| ≤ Mf)
    {G : Configuration d N → ℝ} (hGm : Measurable G) (hG0 : ∀ X, 0 ≤ G X) {MG : ℝ}
    (hGb : ∀ X, G X ≤ MG) {A : Set (Configuration d N)} (hA : MeasurableSet A)
    (hAinv : ∀ X Y, blockMerge S X Y ∈ A ↔ X ∈ A) {K : ℝ} (hK : 0 ≤ K)
    (hP : ∀ X ∈ A, ∫ Y in blockBoxEvent S b L,
        (f (blockMerge S X Y) - bmean S b L (GibbsWeight g q β) f X) ^ 2 *
          GibbsWeight g q β (blockMerge S X Y) ≤
        K * ∫ Y in blockBoxEvent S b L, G (blockMerge S X Y) * GibbsWeight g q β (blockMerge S X Y)) :
    ∫⁻ X, (A ∩ blockBoxEvent S b L).indicator
        (fun X => ENNReal.ofReal ((f X - bmean S b L (GibbsWeight g q β) f X) ^ 2)) X
        ∂(CanonicalLaw g q β) ≤
      ENNReal.ofReal K * ∫⁻ X, (A ∩ blockBoxEvent S b L).indicator
        (fun X => ENNReal.ofReal (G X)) X ∂(CanonicalLaw g q β) := by
  set W := GibbsWeight (N := N) g q β with hWdef
  have hWm : Measurable W := RieszPoincare.Providers.TorusKernel.gibbsWeight_measurable g q hgm hqm β
  have hW0 : ∀ X, 0 ≤ W X := fun X => mul_nonneg (Real.exp_pos _).le (prod_nonneg fun _ _ => hq0 _)
  set E := blockBoxEvent (d := d) S b L with hEdef
  have hE : MeasurableSet E := measurableSet_blockBoxEvent S b L
  have hmm := measurable_bmean S b L hWm hfm
  have hH1 : Measurable ((A ∩ E).indicator
      (fun X => ENNReal.ofReal ((f X - bmean S b L W f X) ^ 2))) :=
    ((hfm.sub hmm).pow_const 2).ennreal_ofReal.indicator (hA.inter hE)
  have hH2 : Measurable ((A ∩ E).indicator (fun X => ENNReal.ofReal (G X))) :=
    hGm.ennreal_ofReal.indicator (hA.inter hE)
  rw [lintegral_canonicalLaw_block g q hgm c hc hgl hqm hq0 hq1 β hβ S _ hH1,
    lintegral_canonicalLaw_block g q hgm c hc hgl hqm hq0 hq1 β hβ S _ hH2,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun X => ?_
  by_cases hX : X ∈ A
  · set m := bmean S b L W f X
    have hiff : ∀ Y, blockMerge S X Y ∈ A ∩ E ↔ Y ∈ E := by
      intro Y
      rw [Set.mem_inter_iff, hAinv, hEdef, blockMerge_mem_blockBoxEvent]
      exact and_iff_right hX
    have e1 : ∀ Y, (A ∩ E).indicator (fun X => ENNReal.ofReal ((f X - bmean S b L W f X) ^ 2))
        (blockMerge S X Y) =
        E.indicator (fun Y => ENNReal.ofReal ((fun Z => (f Z - m) ^ 2) (blockMerge S X Y))) Y := by
      intro Y
      by_cases hY : Y ∈ E
      · rw [Set.indicator_of_mem ((hiff Y).2 hY), Set.indicator_of_mem hY, bmean_merge]
      · rw [Set.indicator_of_notMem (mt (hiff Y).1 hY), Set.indicator_of_notMem hY]
    have e2 : ∀ Y, (A ∩ E).indicator (fun X => ENNReal.ofReal (G X)) (blockMerge S X Y) =
        E.indicator (fun Y => ENNReal.ofReal (G (blockMerge S X Y))) Y := by
      intro Y
      by_cases hY : Y ∈ E
      · rw [Set.indicator_of_mem ((hiff Y).2 hY), Set.indicator_of_mem hY]
      · rw [Set.indicator_of_notMem (mt (hiff Y).1 hY), Set.indicator_of_notMem hY]
    rw [lintegral_congr e1, lintegral_congr e2,
      lintegral_blockLaw_box S b L hWm hW0 hWb X (φ := fun Z => (f Z - m) ^ 2)
        ((hfm.sub measurable_const).pow_const 2) (fun Z => sq_nonneg _)
        (fun Z => sq_sub_le_sq_add (f Z) m (hfb Z)),
      lintegral_blockLaw_box S b L hWm hW0 hWb X hGm hG0 hGb, ← ENNReal.ofReal_mul hK]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hP X hX) (integral_nonneg fun Y => hW0 _)
  · have e : ∀ Y, (A ∩ E).indicator (fun X => ENNReal.ofReal ((f X - bmean S b L W f X) ^ 2))
        (blockMerge S X Y) = 0 := by
      intro Y
      simp [Set.indicator, hAinv, hX]
    rw [lintegral_congr e, lintegral_zero]
    exact zero_le

end RieszPoincare.Providers.PeriodicBulk.Assembly5
