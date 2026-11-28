import RieszPoincare.Providers.BPExclusion.PerWidth
import RieszPoincare.Providers.WholeMicroLevel.Level

set_option autoImplicit false

/-!
# Width integration and tile summation without a spatial cutoff (`thm:boundedprofile`)

INTERNAL PROVIDER STATEMENT (no frozen counterpart; helper with a distinct name).

Source L4132–L4139 ("The microscopic sum"): "At any configuration and common width, at most
`C N/k(r) ≤ C r^{-u}` tiles have this many mobile labels, by bounded overlap. The integrated
conditional bounds over all tiles now give `ν_N(F(r)) ≤ Cℓ²ℰ + C r^{-u}(ℓ/r)^d[C'(r/ℓ)^{d-u}]^M`."

`level_sum_big`: as `WholeMicroLevel.level_sum`, but the per-width bound carries the retained
indicator `k < |mobileSet (cellCenter i τ) (w/2) X|` on its right-hand side, the covering is only
required where `f X ≠ 0`, and the second-moment coefficient is `4 p · 5^d N/(k+1)` (bounded
overlap, `sum_bigI_le`) instead of `4 p |T₀|`; the tile set `T₀` is then arbitrary (finite).


`RieszPoincare/Providers/WholeMicroLevel/Level.lean`
(sha256 `d73b99f7489708d6461706f99ef07475a1ac505f4e4f873e6decbdd8d213ba00`), theorem `level_sum`.
Substitutions:
* name `level_sum` ↦ `level_sum_big`; new explicit argument `k : ℕ`;
* `hcov` gains the premise `f X ≠ 0` (the pointwise bound `hpt` is trivial where `f X = 0`);
* `hpw` right-hand indicator set `{perm τ w}` ↦ `{perm τ w ∧ k < |mobileSet … (w/2) X|}`;
* the majorant `R τ X` multiplies its `2 p f²` term by `bigI k (cellCenter i τ) (2ℓ) X`
  (`w/2 ≤ 2ℓ`, `mobileCard_mono`), and the overlap step bounds `∑_τ bigI` by `5^d N/(k+1)`;
* conclusion `4 p |T₀|` ↦ `4 p (5^d N/(k+1))`; final `nlinarith` of `hov` ↦ `linarith`.
-/

open MeasureTheory
open scoped ENNReal ContDiff

namespace RieszPoincare.Providers.BPExclusion

open RieszPoincare.Providers.WholeMicroLevel
open RieszPoincare.Providers.WholeMicro RieszPoincare.Providers.WholeMain
  RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeRmeso
open RieszPoincare.Providers.EuclidBulkCore (labelGradSq)

variable {d N : ℕ}

/-- The retained indicator `1{k < |mobileSet c ρ X|}`. -/
noncomputable def bigI (k : ℕ) (c : OneParticle d) (ρ : ℝ) (X : ParticleConfig d N) : ℝ :=
  if k < (mobileSet c ρ X).card then 1 else 0

lemma bigI_nonneg (k : ℕ) (c : OneParticle d) (ρ : ℝ) (X : ParticleConfig d N) :
    0 ≤ bigI k c ρ X := by
  unfold bigI; split_ifs <;> norm_num

lemma bigI_eq_one {k : ℕ} {c : OneParticle d} {ρ : ℝ} {X : ParticleConfig d N}
    (h : k < (mobileSet c ρ X).card) : bigI k c ρ X = 1 := by
  unfold bigI; rw [if_pos h]

lemma measurable_bigI (k : ℕ) (c : OneParticle d) (ρ : ℝ) :
    Measurable fun X : ParticleConfig d N => bigI k c ρ X :=
  Measurable.ite (measurableSet_mobileCard_gt c ρ k) measurable_const measurable_const

lemma mobileCard_mono (c : OneParticle d) {ρ ρ' : ℝ} (h : ρ ≤ ρ') (X : ParticleConfig d N) :
    (mobileSet c ρ X).card ≤ (mobileSet c ρ' X).card := by
  refine Finset.card_le_card fun a ha => ?_
  rw [mem_mobileSet] at ha ⊢
  exact closedCube_mono c h ha

/-- **Bounded overlap count** (L4134–L4135): at most `5^d N/(k+1)` tiles have more than `k`
labels in their enlarged cubes. -/
lemma sum_bigI_le (i : ℕ) (T₀ : Finset (Fin d → ℤ)) (X : ParticleConfig d N) (k : ℕ) :
    ∑ τ ∈ T₀, bigI k (cellCenter i τ) (2 * side i) X ≤ 5 ^ d * N / (k + 1) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have h1 : ∀ τ, bigI k (cellCenter i τ) (2 * side i) X ≤
      (∑ a ∈ mobileSet (cellCenter i τ) (2 * side i) X, (1 : ℝ)) / (k + 1) := by
    intro τ
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, le_div_iff₀ hk]
    unfold bigI
    split_ifs with h
    · rw [one_mul]
      have : ((k : ℕ) : ℝ) + 1 ≤ ((mobileSet (cellCenter i τ) (2 * side i) X).card : ℝ) := by
        exact_mod_cast h
      exact this
    · rw [zero_mul]; positivity
  have h2 := sum_tiles_mobile_le i T₀ X (fun _ => (1 : ℝ)) fun _ => zero_le_one
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
  calc ∑ τ ∈ T₀, bigI k (cellCenter i τ) (2 * side i) X
      ≤ ∑ τ ∈ T₀, (∑ a ∈ mobileSet (cellCenter i τ) (2 * side i) X, (1 : ℝ)) / (k + 1) :=
        Finset.sum_le_sum fun τ _ => h1 τ
    _ = (∑ τ ∈ T₀, ∑ a ∈ mobileSet (cellCenter i τ) (2 * side i) X, (1 : ℝ)) / (k + 1) := by
        rw [Finset.sum_div]
    _ ≤ 5 ^ d * N / (k + 1) := div_le_div_of_nonneg_right h2 hk.le

theorem level_sum_big {P : Measure (ParticleConfig d N)} [IsFiniteMeasure P]
    {f : ParticleConfig d N → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {ev : Set (ParticleConfig d N)} {i : ℕ} (T₀ : Finset (Fin d → ℤ))
    (perm : (Fin d → ℤ) → ℝ → ParticleConfig d N → Prop)
    (viol : (Fin d → ℤ) → ParticleConfig d N → Prop)
    (hpm : ∀ τ, MeasurableSet {q : ℝ × ParticleConfig d N | perm τ q.1 q.2})
    (hvm : ∀ τ, MeasurableSet {X | viol τ X}) {Cad p : ℝ} (hCad : 0 ≤ Cad) (hp : 0 ≤ p)
    (k : ℕ)
    (hcov : ∀ X ∈ ev, f X ≠ 0 → ∃ τ ∈ T₀, viol τ X ∧ ENNReal.ofReal (side i / 2) ≤
      volume {w : ℝ | w ∈ Set.Icc (3 * side i) (4 * side i) ∧ perm τ w X})
    (hpw : ∀ τ ∈ T₀, ∀ w ∈ Set.Icc (3 * side i) (4 * side i),
      ∫⁻ X, {X | perm τ w X ∧ viol τ X}.indicator (fun X => ENNReal.ofReal (f X ^ 2)) X ∂P ≤
        ∫⁻ X, {X | perm τ w X ∧ k < (mobileSet (cellCenter i τ) (w / 2) X).card}.indicator
          (fun X => ENNReal.ofReal (2 * (Cad * w ^ 2) *
          ∑ k ∈ mobileSet (cellCenter i τ) (w / 2) X, labelGradSq f k X + 2 * p * f X ^ 2))
          X ∂P) :
    ∫ X in ev, f X ^ 2 ∂P ≤
      64 * Cad * 5 ^ d * side i ^ 2 * PhysicalEnergy P f +
        4 * p * (5 ^ d * N / (k + 1)) * ∫ X, f X ^ 2 ∂P := by
  classical
  set ℓ := side i with hℓ
  have hℓ0 : 0 < ℓ := side_pos i
  set I := Set.Icc (3 * ℓ) (4 * ℓ) with hI
  have hfm : Measurable f := hf.continuous.measurable
  obtain ⟨Mf, hMf⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨Mg, hMg⟩ := EuclidCondVar.exists_bound_gradient hf hfc
  have hf2b : ∀ X, f X ^ 2 ≤ Mf ^ 2 := fun X => by
    have := hMf X; rw [Real.norm_eq_abs] at this
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  -- the joint integrand
  set G : (Fin d → ℤ) → ParticleConfig d N → ℝ → ℝ≥0∞ := fun τ X w =>
    {q : ℝ × ParticleConfig d N | perm τ q.1 q.2 ∧ viol τ q.2}.indicator
      (fun q => ENNReal.ofReal (f q.2 ^ 2)) (w, X) with hG
  have hGm : ∀ τ, Measurable (Function.uncurry (G τ)) := by
    intro τ
    have hset : MeasurableSet {q : ℝ × ParticleConfig d N | perm τ q.1 q.2 ∧ viol τ q.2} :=
      (hpm τ).inter (measurable_snd (hvm τ))
    exact ((ENNReal.measurable_ofReal.comp ((hfm.comp measurable_snd).pow_const 2)).indicator
      hset).comp measurable_swap
  -- step 1: the pointwise bound on the event
  have hpt : ∀ X ∈ ev, ENNReal.ofReal (f X ^ 2) ≤
      ∑ τ ∈ T₀, ENNReal.ofReal (2 / ℓ) * ∫⁻ w in I, G τ X w := by
    intro X hX
    by_cases hf0 : f X = 0
    · rw [hf0]; simp
    obtain ⟨τ, hτ, hv, hvol⟩ := hcov X hX hf0
    refine le_trans ?_ (Finset.single_le_sum (f := fun τ => ENNReal.ofReal (2 / ℓ) *
      ∫⁻ w in I, G τ X w) (fun _ _ => bot_le) hτ)
    have hsec : MeasurableSet {w : ℝ | perm τ w X} :=
      measurable_prodMk_right (hpm τ) (y := X)
    have e : ∫⁻ w in I, G τ X w = ENNReal.ofReal (f X ^ 2) *
        volume {w : ℝ | w ∈ I ∧ perm τ w X} := by
      have e1 : ∀ w, G τ X w = {w : ℝ | perm τ w X}.indicator
          (fun _ => ENNReal.ofReal (f X ^ 2)) w := by
        intro w
        simp only [hG, Set.indicator, Set.mem_ofPred_eq]
        by_cases hw : perm τ w X
        · simp [hw, hv]
        · simp [hw]
      simp_rw [e1]
      rw [lintegral_indicator_const hsec, Measure.restrict_apply hsec, Set.inter_comm]
      rfl
    rw [e, ← mul_assoc, mul_comm (ENNReal.ofReal (2 / ℓ)), mul_assoc]
    calc ENNReal.ofReal (f X ^ 2) = ENNReal.ofReal (f X ^ 2) *
          (ENNReal.ofReal (2 / ℓ) * ENNReal.ofReal (ℓ / 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          field_simp
          simp
      _ ≤ _ := by gcongr
  -- step 3: each width
  set R : (Fin d → ℤ) → ParticleConfig d N → ℝ := fun τ X =>
    32 * Cad * ℓ ^ 2 * ∑ k ∈ mobileSet (cellCenter i τ) (2 * ℓ) X, labelGradSq f k X +
      2 * p * f X ^ 2 * bigI k (cellCenter i τ) (2 * ℓ) X with hR
  have hR0 : ∀ τ X, 0 ≤ R τ X := fun τ X => by
    have : 0 ≤ ∑ k ∈ mobileSet (cellCenter i τ) (2 * ℓ) X, labelGradSq f k X :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have := bigI_nonneg k (cellCenter i τ) (2 * ℓ) X
    positivity
  have hRm : ∀ τ, Measurable (R τ) := fun τ =>
    ((measurable_mobGrad hf _ _).const_mul _).add
      (((hfm.pow_const 2).const_mul _).mul (measurable_bigI k _ _))
  have hwidth : ∀ τ ∈ T₀, ∀ w ∈ I, ∫⁻ X, G τ X w ∂P ≤ ∫⁻ X, ENNReal.ofReal (R τ X) ∂P := by
    intro τ hτ w hw
    have e : ∀ X, G τ X w = {X | perm τ w X ∧ viol τ X}.indicator
        (fun X => ENNReal.ofReal (f X ^ 2)) X := fun X => rfl
    simp_rw [e]
    refine (hpw τ hτ w hw).trans (lintegral_mono fun X => ?_)
    by_cases hXs : X ∈ {X | perm τ w X ∧ k < (mobileSet (cellCenter i τ) (w / 2) X).card}
    swap
    · rw [Set.indicator_of_notMem hXs]; exact bot_le
    rw [Set.indicator_of_mem hXs]
    refine ENNReal.ofReal_le_ofReal ?_
    have hbig1 : bigI k (cellCenter i τ) (2 * ℓ) X = 1 := bigI_eq_one (lt_of_lt_of_le hXs.2
      (mobileCard_mono _ (show w / 2 ≤ 2 * ℓ by linarith [hw.2]) X))
    have hw2 : w ^ 2 ≤ 16 * ℓ ^ 2 := by
      have h4 : w ≤ 4 * ℓ := hw.2
      have h0 : 0 ≤ w := by linarith [hw.1]
      nlinarith
    have hmob := sum_mobileSet_mono (f := f) (cellCenter i τ) (show w / 2 ≤ 2 * ℓ by
      linarith [hw.2]) X
    have hs0 : 0 ≤ ∑ k ∈ mobileSet (cellCenter i τ) (w / 2) X, labelGradSq f k X :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp only [hR, hbig1, mul_one]
    have : 2 * (Cad * w ^ 2) * ∑ k ∈ mobileSet (cellCenter i τ) (w / 2) X, labelGradSq f k X ≤
        32 * Cad * ℓ ^ 2 * ∑ k ∈ mobileSet (cellCenter i τ) (2 * ℓ) X, labelGradSq f k X := by
      calc 2 * (Cad * w ^ 2) * ∑ k ∈ mobileSet (cellCenter i τ) (w / 2) X, labelGradSq f k X
          ≤ 2 * (Cad * (16 * ℓ ^ 2)) *
              ∑ k ∈ mobileSet (cellCenter i τ) (w / 2) X, labelGradSq f k X := by gcongr
        _ ≤ 2 * (Cad * (16 * ℓ ^ 2)) *
              ∑ k ∈ mobileSet (cellCenter i τ) (2 * ℓ) X, labelGradSq f k X := by gcongr
        _ = _ := by ring
    linarith
  -- assembling in lower integrals
  have hL : ∫⁻ X in ev, ENNReal.ofReal (f X ^ 2) ∂P ≤
      ∫⁻ X, ENNReal.ofReal (∑ τ ∈ T₀, 2 * R τ X) ∂P := by
    have hFm : Measurable fun X => ∑ τ ∈ T₀, ENNReal.ofReal (2 / ℓ) * ∫⁻ w in I, G τ X w :=
      Finset.measurable_sum _ fun τ _ => measurable_const.mul
        ((hGm τ).lintegral_prod_right' (ν := volume.restrict I))
    calc ∫⁻ X in ev, ENNReal.ofReal (f X ^ 2) ∂P
        ≤ ∫⁻ X in ev, (∑ τ ∈ T₀, ENNReal.ofReal (2 / ℓ) * ∫⁻ w in I, G τ X w) ∂P :=
          setLIntegral_mono hFm hpt
      _ ≤ ∫⁻ X, (∑ τ ∈ T₀, ENNReal.ofReal (2 / ℓ) * ∫⁻ w in I, G τ X w) ∂P :=
          setLIntegral_le_lintegral _ _
      _ = ∑ τ ∈ T₀, ENNReal.ofReal (2 / ℓ) * ∫⁻ w in I, ∫⁻ X, G τ X w ∂P := by
          have hIm : ∀ τ, Measurable fun X => ∫⁻ w in I, G τ X w := fun τ =>
            (hGm τ).lintegral_prod_right' (ν := volume.restrict I)
          rw [lintegral_finsetSum (s := T₀)
            (f := fun τ X => ENNReal.ofReal (2 / ℓ) * ∫⁻ w in I, G τ X w)
            fun τ _ => measurable_const.mul (hIm τ)]
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [lintegral_const_mul _ (hIm τ), lintegral_lintegral_swap (hGm τ).aemeasurable]
      _ ≤ ∑ τ ∈ T₀, ENNReal.ofReal (2 / ℓ) * ∫⁻ _w in I, ∫⁻ X, ENNReal.ofReal (R τ X) ∂P := by
          refine Finset.sum_le_sum fun τ hτ => mul_le_mul_of_nonneg_left ?_ bot_le
          exact setLIntegral_mono measurable_const fun w hw => hwidth τ hτ w hw
      _ = ∑ τ ∈ T₀, ∫⁻ X, ENNReal.ofReal (2 * R τ X) ∂P := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          have hmR : Measurable fun X => ENNReal.ofReal (R τ X) :=
            ENNReal.measurable_ofReal.comp (hRm τ)
          have e3 : 4 * ℓ - 3 * ℓ = ℓ := by ring
          have e4 : 2 / ℓ * ℓ = 2 := by field_simp
          rw [setLIntegral_const, hI, Real.volume_Icc, e3,
            mul_comm (∫⁻ X, ENNReal.ofReal (R τ X) ∂P), ← mul_assoc,
            ← ENNReal.ofReal_mul (div_nonneg (by norm_num) hℓ0.le), e4,
            ← lintegral_const_mul _ hmR]
          refine lintegral_congr fun X => ?_
          rw [← ENNReal.ofReal_mul (by norm_num)]
      _ = ∫⁻ X, ∑ τ ∈ T₀, ENNReal.ofReal (2 * R τ X) ∂P :=
          (lintegral_finsetSum _ fun τ _ =>
            ENNReal.measurable_ofReal.comp ((hRm τ).const_mul 2)).symm
      _ = ∫⁻ X, ENNReal.ofReal (∑ τ ∈ T₀, 2 * R τ X) ∂P := by
          refine lintegral_congr fun X => ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun τ _ => by have := hR0 τ X; positivity]
  -- the overlap
  have hov : ∀ X, ∑ τ ∈ T₀, 2 * R τ X ≤ 64 * Cad * 5 ^ d * ℓ ^ 2 * ‖EuclideanGradient f X‖ ^ 2 +
      4 * p * (5 ^ d * N / (k + 1)) * f X ^ 2 := by
    intro X
    have h1 := sum_tiles_mobile_le i T₀ X (fun k => labelGradSq f k X)
      (fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [EuclidCondVar.sum_labelGradSq] at h1
    have e : ∑ τ ∈ T₀, 2 * R τ X = 64 * Cad * ℓ ^ 2 *
        ∑ τ ∈ T₀, ∑ k ∈ mobileSet (cellCenter i τ) (2 * side i) X, labelGradSq f k X +
        4 * p * f X ^ 2 * ∑ τ ∈ T₀, bigI k (cellCenter i τ) (2 * side i) X := by
      simp only [hR, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hcnt := sum_bigI_le (d := d) i T₀ X k
    have hpf : 0 ≤ 4 * p * f X ^ 2 := by positivity
    have h2 := mul_le_mul_of_nonneg_left hcnt hpf
    rw [e]
    have : 64 * Cad * ℓ ^ 2 * ∑ τ ∈ T₀, ∑ k ∈ mobileSet (cellCenter i τ) (2 * side i) X,
        labelGradSq f k X ≤ 64 * Cad * ℓ ^ 2 * (5 ^ d * ‖EuclideanGradient f X‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  -- back to Bochner integrals
  have hEi : Integrable (fun X => ‖EuclideanGradient f X‖ ^ 2) P :=
    Integrable.of_bound ((EuclidCondVar.continuous_gradient' hf).measurable.norm.pow_const 2
      ).aestronglyMeasurable (Mg ^ 2) (Filter.Eventually.of_forall fun X => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hMg X) 2)
  have hQi : Integrable (fun X => f X ^ 2) P :=
    Integrable.of_bound (hfm.pow_const 2).aestronglyMeasurable (Mf ^ 2)
      (Filter.Eventually.of_forall fun X => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hf2b X)
  have hRHSi : Integrable (fun X => 64 * Cad * 5 ^ d * ℓ ^ 2 * ‖EuclideanGradient f X‖ ^ 2 +
      4 * p * (5 ^ d * N / (k + 1)) * f X ^ 2) P := (hEi.const_mul _).add (hQi.const_mul _)
  have hU : ∫⁻ X, ENNReal.ofReal (∑ τ ∈ T₀, 2 * R τ X) ∂P ≤
      ENNReal.ofReal (64 * Cad * 5 ^ d * ℓ ^ 2 * PhysicalEnergy P f +
        4 * p * (5 ^ d * N / (k + 1)) * ∫ X, f X ^ 2 ∂P) := by
    rw [PhysicalEnergy, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hEi.const_mul _) (hQi.const_mul _),
      ofReal_integral_eq_lintegral_ofReal hRHSi (Filter.Eventually.of_forall fun X => by
        have := sq_nonneg (f X); have := sq_nonneg ‖EuclideanGradient f X‖; positivity)]
    exact lintegral_mono fun X => ENNReal.ofReal_le_ofReal (hov X)
  have hLHS : ENNReal.ofReal (∫ X in ev, f X ^ 2 ∂P) = ∫⁻ X in ev, ENNReal.ofReal (f X ^ 2) ∂P :=
    ofReal_integral_eq_lintegral_ofReal hQi.integrableOn
      (Filter.Eventually.of_forall fun X => sq_nonneg _)
  have hR0' : 0 ≤ 64 * Cad * 5 ^ d * ℓ ^ 2 * PhysicalEnergy P f +
      4 * p * (5 ^ d * N / (k + 1)) * ∫ X, f X ^ 2 ∂P := by
    have : 0 ≤ PhysicalEnergy P f := integral_nonneg fun X => sq_nonneg _
    have : 0 ≤ ∫ X, f X ^ 2 ∂P := integral_nonneg fun X => sq_nonneg _
    positivity
  exact (ENNReal.ofReal_le_ofReal_iff hR0').1 (hLHS ▸ hL.trans hU)

end RieszPoincare.Providers.BPExclusion
