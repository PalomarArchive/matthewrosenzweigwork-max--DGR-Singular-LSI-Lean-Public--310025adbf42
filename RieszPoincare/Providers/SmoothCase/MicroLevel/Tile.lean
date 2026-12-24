module

public import RieszPoincare.Providers.SmoothCase.MicroLevel.PerWidth

@[expose] public section

set_option autoImplicit false

/-!
# `eq:microsum#unconditioning` for one tile: averaging over the widths (L1515–L1521)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart; helpers with distinct names).

* `measurableSet_permitted_prod`: the permitted data are jointly measurable in `(X, w)`;
* `tile_bound`: for a tile `T` (centre `c`, side `ℓ = 2^{-i}`), if on `F(r)` at least half the
  widths `w ∈ [3ℓ, 4ℓ]` give permitted data (`WidthsStmt`) and the fibre inequality holds at
  every width, then, via the pointwise bound `1_{F(r) ∩ A_T} ≤ 2 E_w[1_{perm} 1_{A_T}]`
  (L1517–L1521) and Tonelli in `(X, w)`,
  `E_P[f² 1_{F(r) ∩ A_T}] ≤ 64 C ℓ² E_P[∑_{k : |X_k - c| ≤ 2ℓ} |∇_k f|²] + 4 p E_P[f²]`.
-/

open MeasureTheory Finset Set
open scoped ENNReal

namespace RieszPoincare.Providers.SmoothCase.MicroLevel

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.PeriodicBulk
  RieszPoincare.Providers.PeriodicBulk.Assembly3 RieszPoincare.Providers.PeriodicBulk.Assembly4
  RieszPoincare.Providers.PeriodicBulk.Assembly5

variable {d N : ℕ}

lemma measurable_norm_sub_prod (c : UnitAddTorus (Fin d)) (k : Fin N) :
    Measurable fun p : Configuration d N × ℝ => ‖p.1 k - c‖ :=
  (continuous_norm.comp (((continuous_apply k).comp continuous_fst).sub
    continuous_const)).measurable

lemma measurableSet_permitted_prod (K : ℝ) (M : ℕ) (u : ℝ) (j : ℕ) (c : UnitAddTorus (Fin d))
    (ρU δ nmax : ℝ) :
    MeasurableSet {p : Configuration d N × ℝ |
      permitted K M N u j c (p.2 / 2) ρU δ nmax p.1} := by
  classical
  have hn := measurable_norm_sub_prod (N := N) c
  have hw : Measurable fun p : Configuration d N × ℝ => p.2 / 2 := measurable_snd.div_const 2
  have h1 : Measurable fun p : Configuration d N × ℝ => (mobileSet c (p.2 / 2) p.1).card := by
    unfold mobileSet
    convert measurable_card_filter (fun k (p : Configuration d N × ℝ) => ‖p.1 k - c‖ ≤ p.2 / 2)
      (fun k => measurableSet_le (hn k) hw)
  have h3 : ∀ (i : ℕ) (κ : Fin d → ℤ), Measurable fun p : Configuration d N × ℝ =>
      (univ.filter fun k => p.2 / 2 < ‖p.1 k - c‖ ∧ torusIdx d i (p.1 k) = κ).card :=
    fun i κ => measurable_card_filter _ fun k => (measurableSet_lt hw (hn k)).inter
      ((measurable_torusIdx d i).comp ((measurable_pi_apply k).comp measurable_fst)
        (measurableSet_singleton κ))
  have e : {p : Configuration d N × ℝ | permitted K M N u j c (p.2 / 2) ρU δ nmax p.1} =
      {p | ((mobileSet c (p.2 / 2) p.1).card : ℝ) ≤ nmax} ∩
        ((⋂ k : Fin N, {p : Configuration d N × ℝ | p.2 / 2 < ‖p.1 k - c‖ →
          ‖p.1 k - c‖ ≤ ρU → p.2 / 2 + δ ≤ ‖p.1 k - c‖}) ∩
        ⋂ i : ℕ, ⋂ (_ : i < j), ⋂ κ : Fin d → ℤ, {p : Configuration d N × ℝ |
          (univ.filter fun k => p.2 / 2 < ‖p.1 k - c‖ ∧ torusIdx d i (p.1 k) = κ).card ≤
            torusCap K M N u i}) := by
    ext p
    simp only [permitted, mem_setOf_eq, mem_inter_iff, mem_iInter]
  rw [e]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact measurableSet_le ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp h1)
      measurable_const
  · refine MeasurableSet.iInter fun k => ?_
    have e2 : {p : Configuration d N × ℝ | p.2 / 2 < ‖p.1 k - c‖ →
        ‖p.1 k - c‖ ≤ ρU → p.2 / 2 + δ ≤ ‖p.1 k - c‖} =
        {p | p.2 / 2 < ‖p.1 k - c‖}ᶜ ∪ ({p | ‖p.1 k - c‖ ≤ ρU}ᶜ ∪
          {p | p.2 / 2 + δ ≤ ‖p.1 k - c‖}) := by
      ext p; simp only [mem_setOf_eq, mem_union, mem_compl_iff]; tauto
    rw [e2]
    exact (measurableSet_lt hw (hn k)).compl.union ((measurableSet_le (hn k)
      measurable_const).compl.union (measurableSet_le (hw.add_const δ) (hn k)))
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter
      fun κ => by
        have h := (h3 i κ) (Set.to_countable (Set.Iic (torusCap K M N u i))).measurableSet
        exact h

lemma measurableSet_permitted (K : ℝ) (M : ℕ) (u : ℝ) (j : ℕ) (c : UnitAddTorus (Fin d))
    (ρU δ nmax w : ℝ) :
    MeasurableSet {X : Configuration d N | permitted K M N u j c (w / 2) ρU δ nmax X} :=
  (measurableSet_permitted_prod (N := N) K M u j c ρU δ nmax).preimage
    (f := fun X : Configuration d N => (X, w)) (measurable_id.prodMk measurable_const)

lemma measurable_grS_mobile {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N)
    (c : UnitAddTorus (Fin d)) (ρ : ℝ) :
    Measurable fun X : Configuration d N => grS f (mobileSet c ρ X) X := by
  classical
  have e : (fun X => grS f (mobileSet c ρ X) X) = fun X => ∑ k : Fin N,
      if ‖X k - c‖ ≤ ρ then ∑ a : Fin d, (CoordinateGradient f X (k, a)) ^ 2 else 0 := by
    funext X
    simp only [grS, mobileSet]
    rw [Finset.sum_filter]
  rw [e]
  refine Finset.measurable_sum _ fun k _ => Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_le ((continuous_norm.comp ((continuous_apply k).sub
      continuous_const)).measurable) measurable_const
  · exact Finset.measurable_sum _ fun a _ =>
      (measurable_coordinateGradient_apply hf (k, a)).pow_const 2

lemma grS_mono {f : Configuration d N → ℝ} {S T : Finset (Fin N)} (h : S ⊆ T)
    (Z : Configuration d N) : grS f S Z ≤ grS f T Z :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma mobileSet_mono (c : UnitAddTorus (Fin d)) {ρ ρ' : ℝ} (h : ρ ≤ ρ') (X : Configuration d N) :
    mobileSet c ρ X ⊆ mobileSet c ρ' X := fun k hk =>
  mem_mobileSet.2 ((mem_mobileSet.1 hk).trans h)

/-- **One tile** (L1515–L1521): averaging over the widths. -/
theorem tile_bound (hd : 2 ≤ d) {s a : ℝ} (hs : 0 ≤ s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    {q : UnitAddTorus (Fin d) → ℝ} (hqm : Measurable q) {qh : ℝ}
    (hq : ∀ x, 0 ≤ q x ∧ q x ≤ qh) (hq1 : 0 < ∫ x, q x) {β : ℝ} (hβ : 0 ≤ β)
    {K : ℝ} {M : ℕ} {u : ℝ} {j i : ℕ} (x : Fin d → Fin (2 ^ i)) {ρU δ nmax : ℝ}
    {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N) {Cad p : ℝ} (hCad : 0 ≤ Cad)
    (hp : 0 ≤ p)
    (hWid : ∀ X ∈ firstViol d K M N u j, ENNReal.ofReal (((2 : ℝ) ^ i)⁻¹ / 2) ≤
      volume {w : ℝ | w ∈ Icc (3 * ((2 : ℝ) ^ i)⁻¹) (4 * ((2 : ℝ) ^ i)⁻¹) ∧
        permitted K M N u j (cen i fun a => (x a : ℕ)) (w / 2) ρU δ nmax X})
    (hfib : ∀ w ∈ Icc (3 * ((2 : ℝ) ^ i)⁻¹) (4 * ((2 : ℝ) ^ i)⁻¹), ∀ (S : Finset (Fin N)),
      S.Nonempty → ∀ X : Configuration d N, mobileSet (cen i fun a => (x a : ℕ)) (w / 2) X = S →
      permitted K M N u j (cen i fun a => (x a : ℕ)) (w / 2) ρU δ nmax X →
      ∫ Y in mobileEvent S (cen i fun a => (x a : ℕ)) (w / 2) ∩
          {Y | blockMerge S X Y ∈ {Z | tileViol K M N u j i x Z}},
          f (blockMerge S X Y) ^ 2 * GibbsWeight (RieszKernel d s a 0) q β (blockMerge S X Y) ≤
        ∫ Y in mobileEvent S (cen i fun a => (x a : ℕ)) (w / 2),
          (2 * Cad * w ^ 2 * grS f S (blockMerge S X Y) + 2 * p * f (blockMerge S X Y) ^ 2) *
            GibbsWeight (RieszKernel d s a 0) q β (blockMerge S X Y)) :
    ∫⁻ X, (firstViol d K M N u j ∩ {X | tileViol K M N u j i x X}).indicator
        (fun X => ENNReal.ofReal (f X ^ 2)) X ∂(CanonicalLaw (RieszKernel d s a 0) q β) ≤
      ENNReal.ofReal (64 * Cad * ((2 : ℝ) ^ i)⁻¹ ^ 2 *
          ∫ X, grS f (mobileSet (cen i fun a => (x a : ℕ)) (2 * ((2 : ℝ) ^ i)⁻¹) X) X
            ∂(CanonicalLaw (RieszKernel d s a 0) q β) +
        4 * p * ∫ X, f X ^ 2 ∂(CanonicalLaw (RieszKernel d s a 0) q β)) := by
  classical
  set ℓ : ℝ := ((2 : ℝ) ^ i)⁻¹ with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  set c := cen i fun a => (x a : ℕ) with hc
  set P := CanonicalLaw (N := N) (RieszKernel d s a 0) q β with hPdef
  have hgm := Assembly.measurable_rieszKernel hd a hs hsd ha
  obtain ⟨c₀, hc₀, hgl⟩ := Assembly.rieszKernel_lower hd a hs hsd ha
  have : IsProbabilityMeasure P :=
    (RieszPoincare.Providers.Misc.gibbsWeight_normalizer_of_pos _ q hgm c₀ hc₀ hgl
      (fun x => (hq x).1) hq1 β hβ).2.2
  obtain ⟨-, hfm, ⟨Mf, hMf⟩, -, ⟨Me, hMe⟩⟩ := Assembly.smoothCore_lift hf
  set A : Set (Configuration d N) := {X | tileViol K M N u j i x X} with hAdef
  have hAm : MeasurableSet A := measurableSet_tileViol K M N u j i x
  set Pp : Set (Configuration d N × ℝ) :=
    {p | permitted K M N u j c (p.2 / 2) ρU δ nmax p.1} with hPp
  have hPpm : MeasurableSet Pp := measurableSet_permitted_prod K M u j c ρU δ nmax
  set φ : Configuration d N → ℝ≥0∞ := fun X => ENNReal.ofReal (f X ^ 2) with hφ
  have hφm : Measurable φ := ENNReal.measurable_ofReal.comp (hfm.pow_const 2)
  set Φ : Configuration d N → ℝ → ℝ≥0∞ := fun X w =>
    {X | permitted K M N u j c (w / 2) ρU δ nmax X}.indicator (A.indicator φ) X with hΦ
  have hΦm : Measurable (Function.uncurry Φ) := by
    have e : Function.uncurry Φ = (Pp ∩ (A ×ˢ univ)).indicator (fun p => φ p.1) := by
      funext p
      show {X | permitted K M N u j c (p.2 / 2) ρU δ nmax X}.indicator (A.indicator φ) p.1 = _
      by_cases h1 : permitted K M N u j c (p.2 / 2) ρU δ nmax p.1
      · rw [Set.indicator_of_mem (show p.1 ∈ {X | permitted K M N u j c (p.2 / 2) ρU δ nmax X}
          from h1)]
        by_cases h2 : p.1 ∈ A
        · rw [Set.indicator_of_mem h2, Set.indicator_of_mem (show p ∈ Pp ∩ (A ×ˢ univ) from
            ⟨h1, h2, mem_univ _⟩)]
        · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem (show p ∉ Pp ∩ (A ×ˢ univ) from
            fun h => h2 h.2.1)]
      · rw [Set.indicator_of_notMem (show p.1 ∉ {X | permitted K M N u j c (p.2 / 2) ρU δ nmax X}
          from h1), Set.indicator_of_notMem (show p ∉ Pp ∩ (A ×ˢ univ) from fun h => h1 h.1)]
    rw [e]
    exact (hφm.comp measurable_fst).indicator (hPpm.inter (hAm.prod MeasurableSet.univ))
  set I := Icc (3 * ℓ) (4 * ℓ) with hI
  set G : ℝ := ∫ X, grS f (mobileSet c (2 * ℓ) X) X ∂P with hG
  set Q : ℝ := ∫ X, f X ^ 2 ∂P with hQ
  set B : ℝ := 32 * Cad * ℓ ^ 2 * G + 2 * p * Q with hB
  -- step 1: the pointwise average over widths
  have hpt : ∀ X, (firstViol d K M N u j ∩ A).indicator φ X ≤
      ENNReal.ofReal (2 / ℓ) * ∫⁻ w in I, Φ X w := by
    intro X
    by_cases hX : X ∈ firstViol d K M N u j ∩ A
    · rw [Set.indicator_of_mem hX]
      have hPX : MeasurableSet {w : ℝ | permitted K M N u j c (w / 2) ρU δ nmax X} :=
        hPpm.preimage (f := fun w : ℝ => (X, w)) (measurable_const.prodMk measurable_id)
      have e : ∀ w, Φ X w = {w : ℝ | permitted K M N u j c (w / 2) ρU δ nmax X}.indicator
          (fun _ => φ X) w := by
        intro w
        by_cases hw : permitted K M N u j c (w / 2) ρU δ nmax X
        · rw [Set.indicator_of_mem (show w ∈ {w : ℝ | permitted K M N u j c (w / 2) ρU δ nmax X}
            from hw)]
          show {X | permitted K M N u j c (w / 2) ρU δ nmax X}.indicator (A.indicator φ) X = φ X
          rw [Set.indicator_of_mem (show X ∈ {X | permitted K M N u j c (w / 2) ρU δ nmax X}
            from hw), Set.indicator_of_mem hX.2]
        · rw [Set.indicator_of_notMem (show w ∉ {w : ℝ | permitted K M N u j c (w / 2) ρU δ nmax X}
            from hw)]
          show {X | permitted K M N u j c (w / 2) ρU δ nmax X}.indicator (A.indicator φ) X = 0
          rw [Set.indicator_of_notMem (show X ∉ {X | permitted K M N u j c (w / 2) ρU δ nmax X}
            from hw)]
      simp_rw [e]
      rw [lintegral_indicator_const hPX, Measure.restrict_apply hPX]
      have hv := hWid X hX.1
      have hset : {w : ℝ | w ∈ I ∧ permitted K M N u j c (w / 2) ρU δ nmax X} =
          {w : ℝ | permitted K M N u j c (w / 2) ρU δ nmax X} ∩ I := by
        ext w; simp only [mem_setOf_eq, mem_inter_iff]; tauto
      rw [hset] at hv
      calc φ X = ENNReal.ofReal (2 / ℓ) * (φ X * ENNReal.ofReal (ℓ / 2)) := by
            rw [mul_comm (φ X), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            rw [show 2 / ℓ * (ℓ / 2) = 1 by field_simp, ENNReal.ofReal_one, one_mul]
        _ ≤ _ := by gcongr
    · rw [Set.indicator_of_notMem hX]; exact bot_le
  -- step 2: each width
  have hwid : ∀ w ∈ I, ∫⁻ X, Φ X w ∂P ≤ ENNReal.ofReal B := by
    intro w hw
    have hw3 : 3 * ℓ ≤ w := hw.1
    have hw4 : w ≤ 4 * ℓ := hw.2
    have hρ : ((2 : ℝ) ^ i)⁻¹ ≤ w / 2 := by rw [← hℓ]; linarith
    have hPw : MeasurableSet {X : Configuration d N | permitted K M N u j c (w / 2) ρU δ nmax X} :=
      measurableSet_permitted K M u j c ρU δ nmax w
    have h1 := perWidth_bound hd hs hsd ha hqm hq hq1 hβ c (w / 2)
      {X | permitted K M N u j c (w / 2) ρU δ nmax X} A hPw hAm
      (fun S X Y Y' hext hY hY' h => permitted_blockMerge hext hY hY' h)
      (fun Z hZ => exists_mobile_of_tileViol hρ hZ) hf
      (K := 2 * Cad * w ^ 2) (p := 2 * p) (by positivity) (by positivity)
      (fun S hS X hX hP => hfib w hw S hS X hX hP)
    refine h1.trans ?_
    have hgr : ∀ X, grS f (mobileSet c (w / 2) X) X ≤ grS f (mobileSet c (2 * ℓ) X) X :=
      fun X => grS_mono (mobileSet_mono c (by linarith) X) X
    have hw2 : w ^ 2 ≤ 16 * ℓ ^ 2 := by nlinarith
    have hpt2 : ∀ X, {X | permitted K M N u j c (w / 2) ρU δ nmax X}.indicator
        (fun X => ENNReal.ofReal (2 * Cad * w ^ 2 * grS f (mobileSet c (w / 2) X) X +
          2 * p * f X ^ 2)) X ≤
        ENNReal.ofReal (32 * Cad * ℓ ^ 2 * grS f (mobileSet c (2 * ℓ) X) X + 2 * p * f X ^ 2) := by
      intro X
      refine (Set.indicator_le_self _ _ X).trans (ENNReal.ofReal_le_ofReal ?_)
      have h0 := grS_nonneg f (mobileSet c (w / 2) X) X
      have h0' := hgr X
      have : 2 * Cad * w ^ 2 * grS f (mobileSet c (w / 2) X) X ≤
          32 * Cad * ℓ ^ 2 * grS f (mobileSet c (2 * ℓ) X) X := by
        calc 2 * Cad * w ^ 2 * grS f (mobileSet c (w / 2) X) X
            ≤ 2 * Cad * (16 * ℓ ^ 2) * grS f (mobileSet c (w / 2) X) X := by gcongr
          _ ≤ 2 * Cad * (16 * ℓ ^ 2) * grS f (mobileSet c (2 * ℓ) X) X := by gcongr
          _ = _ := by ring
      linarith
    refine (lintegral_mono hpt2).trans (le_of_eq ?_)
    have hGi : Integrable (fun X => grS f (mobileSet c (2 * ℓ) X) X) P :=
      integrable_of_abs_le (measurable_grS_mobile hf c (2 * ℓ)) fun X => by
        rw [abs_of_nonneg (grS_nonneg _ _ _)]
        exact (blockGradient_le f _ X).trans (hMe X)
    have hQi : Integrable (fun X => f X ^ 2) P :=
      integrable_of_abs_le (hfm.pow_const 2) (M := Mf ^ 2) fun X => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hMf X) 2
    have hsum : Integrable (fun X => 32 * Cad * ℓ ^ 2 * grS f (mobileSet c (2 * ℓ) X) X +
        2 * p * f X ^ 2) P := (hGi.const_mul _).add (hQi.const_mul _)
    rw [← ofReal_integral_eq_lintegral_ofReal hsum (Filter.Eventually.of_forall fun X =>
      add_nonneg (mul_nonneg (by positivity) (grS_nonneg _ _ _)) (by positivity)),
      integral_add (hGi.const_mul _) (hQi.const_mul _), integral_const_mul, integral_const_mul]
  -- step 3: Tonelli and the width average
  have hG0 : 0 ≤ G := integral_nonneg fun X => grS_nonneg _ _ _
  have hQ0 : 0 ≤ Q := integral_nonneg fun X => sq_nonneg _
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  calc ∫⁻ X, (firstViol d K M N u j ∩ A).indicator φ X ∂P
      ≤ ∫⁻ X, ENNReal.ofReal (2 / ℓ) * (∫⁻ w in I, Φ X w) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal (2 / ℓ) * ∫⁻ X, (∫⁻ w in I, Φ X w) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (2 / ℓ) * ∫⁻ w in I, ∫⁻ X, Φ X w ∂P := by
        rw [lintegral_lintegral_swap hΦm.aemeasurable]
    _ ≤ ENNReal.ofReal (2 / ℓ) * ∫⁻ w in I, ENNReal.ofReal B :=
        mul_le_mul' le_rfl (setLIntegral_mono measurable_const hwid)
    _ = ENNReal.ofReal (2 * B) := by
        rw [setLIntegral_const, hI, Real.volume_Icc, ← ENNReal.ofReal_mul hB0,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring
    _ = _ := by
        congr 1
        rw [hB]; ring

end RieszPoincare.Providers.SmoothCase.MicroLevel
