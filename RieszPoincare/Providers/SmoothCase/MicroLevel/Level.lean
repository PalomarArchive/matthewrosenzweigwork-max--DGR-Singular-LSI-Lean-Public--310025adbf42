module

public import RieszPoincare.Providers.SmoothCase.MicroLevel.Tile

@[expose] public section

set_option autoImplicit false

/-!
# `eq:microsum#unconditioning`: summation over the tiles (L1515–L1527)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart; helpers with distinct names).

* `exists_tileViol`: on `F(r)` some tile `T` carries the violation (`F(r) ⊆ ⋃_T A_T`), the
  violating `r`-cube lying in a tile by nesting of the dyadic grid;
* `sum_grS_mobile_le`: bounded overlap of the balls `|X_k - c_T| ≤ 2ℓ` (`≤ 6^d` tiles);
* `level_bound`: `E_P[f² 1_{F(r)}] ≤ 64·6^d C ℓ² E_P(f) + 4 ℓ^{-d} p E_P[f²]`, given the
  half-widths property and the fibre inequality for every tile (L1521–L1527, before the scale
  arithmetic).
-/

open MeasureTheory Finset Set
open scoped ENNReal

namespace RieszPoincare.Providers.SmoothCase.MicroLevel

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.PeriodicBulk
  RieszPoincare.Providers.PeriodicBulk.Assembly3 RieszPoincare.Providers.PeriodicBulk.Assembly4
  RieszPoincare.Providers.PeriodicBulk.Assembly5

variable {d N : ℕ}

/-- `F(r) ⊆ ⋃_T A_T` (L1496): the violating level-`j` cube lies in a level-`i` tile. -/
lemma exists_tileViol {K : ℝ} {M : ℕ} {u : ℝ} {j i : ℕ} (hij : i ≤ j) {X : Configuration d N}
    (hX : X ∈ firstViol d K M N u j) : ∃ x : Fin d → Fin (2 ^ i), tileViol K M N u j i x X := by
  classical
  obtain ⟨κ, hκ⟩ := hX.1
  have hpos : cellCount (torusIdx d) j X κ ≠ 0 := by omega
  unfold cellCount at hpos
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
  have hlκ : torusIdx d j (X l) = κ := by by_contra h; simp [h] at hl
  refine ⟨fun a => ⟨cellN i (X l) a, cellN_lt i (X l) a⟩, κ, lt_of_lt_of_le hκ ?_⟩
  unfold cellCount
  rw [← Finset.card_filter]
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  refine ⟨hk, ?_⟩
  have hnest := torusIdx_nest d j i (X k) (X l) hij (hk.trans hlκ.symm)
  funext a
  simp only [cellN]
  rw [show circIdx i (X k a) = circIdx i (X l a) from congrFun hnest a]

/-- Bounded overlap (L1522–L1523): `∑_T ∑_{k : |X_k - c_T| ≤ 2ℓ} |∇_k f|² ≤ 6^d |∇f|²`. -/
lemma sum_grS_mobile_le (f : Configuration d N → ℝ) (i : ℕ) (X : Configuration d N) :
    ∑ x : Fin d → Fin (2 ^ i),
        grS f (mobileSet (cen i fun a => (x a : ℕ)) (2 * ((2 : ℝ) ^ i)⁻¹) X) X ≤
      6 ^ d * ‖CoordinateGradient f X‖ ^ 2 := by
  classical
  set gk : Fin N → ℝ := fun k => ∑ a : Fin d, (CoordinateGradient f X (k, a)) ^ 2 with hgk
  have hgk0 : ∀ k, 0 ≤ gk k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e1 : ∀ x : Fin d → Fin (2 ^ i),
      grS f (mobileSet (cen i fun a => (x a : ℕ)) (2 * ((2 : ℝ) ^ i)⁻¹) X) X =
        ∑ k : Fin N, if ‖X k - cen i (fun a => (x a : ℕ))‖ ≤ 2 * ((2 : ℝ) ^ i)⁻¹ then gk k
          else 0 := by
    intro x
    simp only [grS, mobileSet, hgk]
    rw [Finset.sum_filter]
  simp_rw [e1]
  rw [Finset.sum_comm]
  have e2 : ∀ k : Fin N, (∑ x : Fin d → Fin (2 ^ i),
      if ‖X k - cen i (fun a => (x a : ℕ))‖ ≤ 2 * ((2 : ℝ) ^ i)⁻¹ then gk k else 0) =
      ((univ.filter fun x : Fin d → Fin (2 ^ i) =>
        ‖X k - cen i (fun a => (x a : ℕ))‖ ≤ 2 * ((2 : ℝ) ^ i)⁻¹).card : ℝ) * gk k := by
    intro k
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simp_rw [e2]
  have hcard : ∀ k : Fin N, ((univ.filter fun x : Fin d → Fin (2 ^ i) =>
      ‖X k - cen i (fun a => (x a : ℕ))‖ ≤ 2 * ((2 : ℝ) ^ i)⁻¹).card : ℝ) ≤ 6 ^ d := by
    intro k
    have h := card_cells_near_le i (X k) (ρ := 2 * ((2 : ℝ) ^ i)⁻¹) (by positivity)
    have e : 2 * (2 * ((2 : ℝ) ^ i)⁻¹) * 2 ^ i + 2 = 6 := by field_simp; ring
    rw [e] at h
    convert h using 3
  calc ∑ k : Fin N, ((univ.filter fun x : Fin d → Fin (2 ^ i) =>
        ‖X k - cen i (fun a => (x a : ℕ))‖ ≤ 2 * ((2 : ℝ) ^ i)⁻¹).card : ℝ) * gk k
      ≤ ∑ k : Fin N, 6 ^ d * gk k :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hcard k) (hgk0 k)
    _ = 6 ^ d * grS f univ X := by rw [← Finset.mul_sum]; rfl
    _ ≤ 6 ^ d * ‖CoordinateGradient f X‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (blockGradient_le f univ X) (by positivity)

/-- **Per-level estimate with the tile scale** (L1521–L1527). -/
theorem level_bound (hd : 2 ≤ d) {s a : ℝ} (hs : 0 ≤ s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    {q : UnitAddTorus (Fin d) → ℝ} (hqm : Measurable q) {qh : ℝ}
    (hq : ∀ x, 0 ≤ q x ∧ q x ≤ qh) (hq1 : 0 < ∫ x, q x) {β : ℝ} (hβ : 0 ≤ β)
    {K : ℝ} {M : ℕ} {u : ℝ} {j i : ℕ} (hij : i ≤ j) {ρU δ nmax : ℝ}
    {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N) {Cad p : ℝ} (hCad : 0 ≤ Cad)
    (hp : 0 ≤ p)
    (hWid : ∀ x : Fin d → Fin (2 ^ i), ∀ X ∈ firstViol d K M N u j,
      ENNReal.ofReal (((2 : ℝ) ^ i)⁻¹ / 2) ≤
      volume {w : ℝ | w ∈ Icc (3 * ((2 : ℝ) ^ i)⁻¹) (4 * ((2 : ℝ) ^ i)⁻¹) ∧
        permitted K M N u j (cen i fun a => (x a : ℕ)) (w / 2) ρU δ nmax X})
    (hfib : ∀ x : Fin d → Fin (2 ^ i), ∀ w ∈ Icc (3 * ((2 : ℝ) ^ i)⁻¹) (4 * ((2 : ℝ) ^ i)⁻¹),
      ∀ (S : Finset (Fin N)),
      S.Nonempty → ∀ X : Configuration d N, mobileSet (cen i fun a => (x a : ℕ)) (w / 2) X = S →
      permitted K M N u j (cen i fun a => (x a : ℕ)) (w / 2) ρU δ nmax X →
      ∫ Y in mobileEvent S (cen i fun a => (x a : ℕ)) (w / 2) ∩
          {Y | blockMerge S X Y ∈ {Z | tileViol K M N u j i x Z}},
          f (blockMerge S X Y) ^ 2 * GibbsWeight (RieszKernel d s a 0) q β (blockMerge S X Y) ≤
        ∫ Y in mobileEvent S (cen i fun a => (x a : ℕ)) (w / 2),
          (2 * Cad * w ^ 2 * grS f S (blockMerge S X Y) + 2 * p * f (blockMerge S X Y) ^ 2) *
            GibbsWeight (RieszKernel d s a 0) q β (blockMerge S X Y)) :
    ∫ X in firstViol d K M N u j, f X ^ 2 ∂(CanonicalLaw (RieszKernel d s a 0) q β) ≤
      64 * 6 ^ d * Cad * ((2 : ℝ) ^ i)⁻¹ ^ 2 *
          ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂(CanonicalLaw (RieszKernel d s a 0) q β) +
        4 * ((2 : ℝ) ^ i) ^ d * p * ∫ X, f X ^ 2 ∂(CanonicalLaw (RieszKernel d s a 0) q β) := by
  classical
  set ℓ : ℝ := ((2 : ℝ) ^ i)⁻¹ with hℓ
  set P := CanonicalLaw (N := N) (RieszKernel d s a 0) q β with hPdef
  have hgm := Assembly.measurable_rieszKernel hd a hs hsd ha
  obtain ⟨c₀, hc₀, hgl⟩ := Assembly.rieszKernel_lower hd a hs hsd ha
  have : IsProbabilityMeasure P :=
    (RieszPoincare.Providers.Misc.gibbsWeight_normalizer_of_pos _ q hgm c₀ hc₀ hgl
      (fun x => (hq x).1) hq1 β hβ).2.2
  obtain ⟨-, hfm, ⟨Mf, hMf⟩, hem, ⟨Me, hMe⟩⟩ := Assembly.smoothCore_lift hf
  set F := firstViol d K M N u j with hF
  have hFm : MeasurableSet F := measurableSet_firstViol j
  set φ : Configuration d N → ℝ≥0∞ := fun X => ENNReal.ofReal (f X ^ 2) with hφ
  have hφm : Measurable φ := ENNReal.measurable_ofReal.comp (hfm.pow_const 2)
  have hQi : Integrable (fun X => f X ^ 2) P :=
    integrable_of_abs_le (hfm.pow_const 2) (M := Mf ^ 2) fun X => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hMf X) 2
  have hEi : Integrable (fun X => ‖CoordinateGradient f X‖ ^ 2) P :=
    integrable_of_abs_le hem fun X => by rw [abs_of_nonneg (sq_nonneg _)]; exact hMe X
  have hGi : ∀ x : Fin d → Fin (2 ^ i),
      Integrable (fun X => grS f (mobileSet (cen i fun a => (x a : ℕ)) (2 * ℓ) X) X) P :=
    fun x => integrable_of_abs_le (measurable_grS_mobile hf _ _) fun X => by
      rw [abs_of_nonneg (grS_nonneg _ _ _)]
      exact (blockGradient_le f _ X).trans (hMe X)
  set G : (Fin d → Fin (2 ^ i)) → ℝ :=
    fun x => ∫ X, grS f (mobileSet (cen i fun a => (x a : ℕ)) (2 * ℓ) X) X ∂P with hG
  set Q := ∫ X, f X ^ 2 ∂P with hQ
  set E := ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P with hE
  have hQ0 : 0 ≤ Q := integral_nonneg fun X => sq_nonneg _
  have hG0 : ∀ x, 0 ≤ G x := fun x => integral_nonneg fun X => grS_nonneg _ _ _
  have hsumG : ∑ x, G x ≤ 6 ^ d * E := by
    rw [hG, ← integral_finset_sum _ fun x _ => hGi x, hE, ← integral_const_mul]
    exact integral_mono (integrable_finset_sum _ fun x _ => hGi x) (hEi.const_mul _)
      fun X => sum_grS_mobile_le f i X
  -- the lintegral bound
  have hL : ∫⁻ X, F.indicator φ X ∂P ≤
      ENNReal.ofReal (∑ x : Fin d → Fin (2 ^ i), (64 * Cad * ℓ ^ 2 * G x + 4 * p * Q)) := by
    have hpt : ∀ X, F.indicator φ X ≤
        ∑ x : Fin d → Fin (2 ^ i), (F ∩ {X | tileViol K M N u j i x X}).indicator φ X := by
      intro X
      by_cases hX : X ∈ F
      · obtain ⟨x, hx⟩ := exists_tileViol hij hX
        rw [Set.indicator_of_mem hX]
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun x =>
          (F ∩ {X | tileViol K M N u j i x X}).indicator φ X) (fun _ _ => bot_le)
          (Finset.mem_univ x))
        rw [Set.indicator_of_mem (show X ∈ F ∩ {X | tileViol K M N u j i x X} from ⟨hX, hx⟩)]
      · rw [Set.indicator_of_notMem hX]; exact bot_le
    calc ∫⁻ X, F.indicator φ X ∂P
        ≤ ∫⁻ X, ∑ x : Fin d → Fin (2 ^ i),
            (F ∩ {X | tileViol K M N u j i x X}).indicator φ X ∂P := lintegral_mono hpt
      _ = ∑ x : Fin d → Fin (2 ^ i),
            ∫⁻ X, (F ∩ {X | tileViol K M N u j i x X}).indicator φ X ∂P :=
          lintegral_finsetSum _ fun x _ =>
            hφm.indicator (hFm.inter (measurableSet_tileViol K M N u j i x))
      _ ≤ ∑ x : Fin d → Fin (2 ^ i), ENNReal.ofReal (64 * Cad * ℓ ^ 2 * G x + 4 * p * Q) :=
          Finset.sum_le_sum fun x _ =>
            tile_bound hd hs hsd ha hqm hq hq1 hβ x hf hCad hp (hWid x) (hfib x)
      _ = _ := (ENNReal.ofReal_sum_of_nonneg fun x _ => by
            have := hG0 x; positivity).symm
  have hlhs : ENNReal.ofReal (∫ X in F, f X ^ 2 ∂P) = ∫⁻ X, F.indicator φ X ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal hQi.integrableOn
      (Filter.Eventually.of_forall fun X => sq_nonneg _), lintegral_indicator hFm]
  have hR0 : 0 ≤ ∑ x : Fin d → Fin (2 ^ i), (64 * Cad * ℓ ^ 2 * G x + 4 * p * Q) :=
    Finset.sum_nonneg fun x _ => by have := hG0 x; positivity
  have hreal : ∫ X in F, f X ^ 2 ∂P ≤
      ∑ x : Fin d → Fin (2 ^ i), (64 * Cad * ℓ ^ 2 * G x + 4 * p * Q) :=
    (ENNReal.ofReal_le_ofReal_iff hR0).1 (hlhs ▸ hL)
  refine hreal.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  have h1 : 64 * Cad * ℓ ^ 2 * ∑ x, G x ≤ 64 * Cad * ℓ ^ 2 * (6 ^ d * E) :=
    mul_le_mul_of_nonneg_left hsumG (by positivity)
  have h2 : (((2 ^ i) ^ d : ℕ) : ℝ) = ((2 : ℝ) ^ i) ^ d := by push_cast; ring
  rw [h2]
  nlinarith [h1]

end RieszPoincare.Providers.SmoothCase.MicroLevel
