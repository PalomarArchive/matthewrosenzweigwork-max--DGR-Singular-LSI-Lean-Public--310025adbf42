import RieszPoincare.Providers.EuclidMobile.BlockMeasure
import RieszPoincare.Providers.EuclidMobile.Steps

/-!
# The block Poincaré inequality on `Q^S` (E-22): `BlockPoincareStmt`

Source L2494–L2497: "The exterior sum is uniformly bounded throughout `Q` … this bounds the
oscillation of the total exterior and one-body energy on `Q^S`. … Lemma `lem:periodic-bulk-cube`
and its rectangular extension apply with `n = |S| ≤ M₁ + 1`, nonnegative rescaled coupling …,
and the bounded multiplier ratio just proved. Consequently the mobile conditional coefficient is at
most `C l²`."

Proof: `P^Ω = κ gasW σ^{⊗N}` (`cubeLaw_eq_smul`); the block disintegration
(`lintegral_pi_blkIns`) and `σ_S = κ' 1_{Ω^S} ∏ q dy` (`lintegral_sigmaS`) write both sides as
`κκ' E_{σ^{⊗N}}[1_A ∫_{box} h(X^{S←y}) w_X(y) dy]` (`block_repr`) with the block weight
`w_X(y) = e^{-H_{θb}(y)} m_X(y)`, `m_X = e^{-θ(cross + outer)} ∏_a q(y_a)` (`theta_pairSum_blkIns`).
On `A` the multiplier has ratio `≤ e^{n₀} e^{n₀Γ}` on the clipped closed cube (sides in
`[ρ, 2ρ]`, `blkMult_ratio`), and `periodic_bulk_cube_rect` gives the fibrewise inequality with
`C (2ρ)²` (`fibre_lintegral`); the block gradient is `∑_{k∈S} |∇_k F|²` (`blk_gradient`).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Metric
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.EuclidMobile

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.EuclidBulkCore
  RieszPoincare.Providers.TagEuclid RieszPoincare.Providers.EuclidCondVar

variable {d N : ℕ}

lemma blkCross_congr (s b : ℝ) {S : Finset (Fin N)} {X Y : Fin N → OneParticle d}
    (hXY : ∀ k ∉ S, X k = Y k) (y : ParticleConfig d S.card) :
    blkCross s b S X y = blkCross s b S Y y :=
  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k hk => by
    rw [hXY k (Finset.mem_compl.1 hk)]

lemma blkOuter_congr (s b : ℝ) {S : Finset (Fin N)} {X Y : Fin N → OneParticle d}
    (hXY : ∀ k ∉ S, X k = Y k) : blkOuter s b S X = blkOuter s b S Y :=
  Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun k hk => by
    rw [hXY k (Finset.mem_compl.1 hk), hXY a (Finset.mem_compl.1 ha)]

lemma blkCross_nonneg {s b : ℝ} (hb : 0 ≤ b) (S : Finset (Fin N)) (X : Fin N → OneParticle d)
    (y : ParticleConfig d S.card) : 0 ≤ blkCross s b S X y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg hb (Real.rpow_nonneg (norm_nonneg _) _)

lemma blkOuter_nonneg {s b : ℝ} (hb : 0 ≤ b) (S : Finset (Fin N)) (X : Fin N → OneParticle d) :
    0 ≤ blkOuter s b S X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs
    · exact mul_nonneg hb (Real.rpow_nonneg (norm_nonneg _) _)
    · exact le_rfl

lemma measurable_blkCross (s b : ℝ) (S : Finset (Fin N)) :
    Measurable fun p : (Fin N → OneParticle d) × ParticleConfig d S.card =>
      blkCross s b S p.1 p.2 := by
  unfold blkCross
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun k _ => ?_
  exact (measurable_rieszG s b).comp
    (f := fun p : (Fin N → OneParticle d) × ParticleConfig d S.card =>
      (ParticlePosition p.2 a, p.1 k))
    (((measurable_particlePosition a).comp measurable_snd).prodMk
      ((measurable_pi_apply k).comp measurable_fst))

lemma measurable_blkOuter (s b : ℝ) (S : Finset (Fin N)) :
    Measurable fun X : Fin N → OneParticle d => blkOuter s b S X := by
  unfold blkOuter
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun k _ => ?_
  by_cases hak : a < k
  · simp only [hak, if_true]
    exact (measurable_rieszG s b).comp (f := fun X : Fin N → OneParticle d => (X a, X k))
      ((measurable_pi_apply a).prodMk (measurable_pi_apply k))
  · simp only [hak, if_false]
    exact measurable_const

lemma blkIns_mem_blkSet (S : Finset (Fin N)) (X : Fin N → OneParticle d)
    (y : ParticleConfig d S.card) (c : OneParticle d) (ρ : ℝ) :
    blkIns S X y ∈ blkSet S c ρ ↔ ∀ a, ParticlePosition y a ∈ supCube c ρ := by
  constructor
  · intro h a
    have := h _ (blkEquiv S a).2
    rwa [blkIns_equiv] at this
  · intro h k hk
    simp only [blkIns, hk, dite_true]
    exact h _

/-! ### The block weight -/

/-- The block multiplier `m_X(y) = e^{-θ(cross + outer)} ∏_a q(y_a)`. -/
noncomputable def blkMult (s b θ : ℝ) (q : OneParticle d → ℝ) (S : Finset (Fin N))
    (X : Fin N → OneParticle d) (y : ParticleConfig d S.card) : ℝ :=
  Real.exp (-(θ * (blkCross s b S X y + blkOuter s b S X))) * ∏ a, q (ParticlePosition y a)

/-- The block weight `w_X(y) = e^{-H_{θb}(y)} m_X(y)`. -/
noncomputable def blkW (s b θ : ℝ) (q : OneParticle d → ℝ) (S : Finset (Fin N))
    (X : Fin N → OneParticle d) (y : ParticleConfig d S.card) : ℝ :=
  Real.exp (-BulkCube.rieszInteraction (θ * b) s y) * blkMult s b θ q S X y

lemma measurable_blkMult (s b θ : ℝ) {q : OneParticle d → ℝ} (hqm : Measurable q)
    (S : Finset (Fin N)) :
    Measurable fun p : (Fin N → OneParticle d) × ParticleConfig d S.card =>
      blkMult s b θ q S p.1 p.2 := by
  unfold blkMult
  exact ((measurable_const.mul ((measurable_blkCross s b S).add
    ((measurable_blkOuter s b S).comp measurable_fst))).neg.exp).mul
    (Finset.measurable_prod _ fun a _ => hqm.comp ((measurable_particlePosition a).comp
      measurable_snd))

lemma measurable_blkW (s b θ : ℝ) {q : OneParticle d → ℝ} (hqm : Measurable q)
    (S : Finset (Fin N)) :
    Measurable fun p : (Fin N → OneParticle d) × ParticleConfig d S.card =>
      blkW s b θ q S p.1 p.2 := by
  unfold blkW
  exact ((BulkCube.measurable_rieszInteraction _ _).comp measurable_snd).neg.exp.mul
    (measurable_blkMult s b θ hqm S)

lemma blkMult_pos (s b θ : ℝ) {q : OneParticle d → ℝ} (hq0 : ∀ x, 0 < q x)
    (S : Finset (Fin N)) (X : Fin N → OneParticle d) (y : ParticleConfig d S.card) :
    0 < blkMult s b θ q S X y :=
  mul_pos (Real.exp_pos _) (Finset.prod_pos fun _ _ => hq0 _)

lemma blkW_pos (s b θ : ℝ) {q : OneParticle d → ℝ} (hq0 : ∀ x, 0 < q x)
    (S : Finset (Fin N)) (X : Fin N → OneParticle d) (y : ParticleConfig d S.card) :
    0 < blkW s b θ q S X y :=
  mul_pos (Real.exp_pos _) (blkMult_pos s b θ hq0 S X y)

lemma blkW_le {s b θ : ℝ} (hb : 0 ≤ b) (hθ : 0 ≤ θ) {q : OneParticle d → ℝ}
    (hq0 : ∀ x, 0 < q x) {qh : ℝ} (hqh : ∀ x, q x ≤ qh) (S : Finset (Fin N))
    (X : Fin N → OneParticle d) (y : ParticleConfig d S.card) :
    blkW s b θ q S X y ≤ qh ^ S.card := by
  have e1 : Real.exp (-BulkCube.rieszInteraction (θ * b) s y) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (BulkCube.rieszInteraction_nonneg
      (mul_nonneg hθ hb) s y))
  have e2 : Real.exp (-(θ * (blkCross s b S X y + blkOuter s b S X))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hθ (add_nonneg
      (blkCross_nonneg hb S X y) (blkOuter_nonneg hb S X))))
  have e3 : ∏ a, q (ParticlePosition y a) ≤ qh ^ S.card := by
    calc ∏ a, q (ParticlePosition y a) ≤ ∏ _a : Fin S.card, qh :=
          Finset.prod_le_prod (fun _ _ => (hq0 _).le) fun _ _ => hqh _
      _ = qh ^ S.card := by simp
  have hp : 0 ≤ ∏ a, q (ParticlePosition y a) := Finset.prod_nonneg fun _ _ => (hq0 _).le
  unfold blkW blkMult
  calc Real.exp (-BulkCube.rieszInteraction (θ * b) s y) *
        (Real.exp (-(θ * (blkCross s b S X y + blkOuter s b S X))) *
          ∏ a, q (ParticlePosition y a))
      ≤ 1 * (1 * ∏ a, q (ParticlePosition y a)) := by gcongr
    _ ≤ qh ^ S.card := by rw [one_mul, one_mul]; exact e3

lemma blkW_congr (s b θ : ℝ) (q : OneParticle d → ℝ) {S : Finset (Fin N)}
    {X Y : Fin N → OneParticle d} (hXY : ∀ k ∉ S, X k = Y k) (y : ParticleConfig d S.card) :
    blkW s b θ q S X y = blkW s b θ q S Y y := by
  unfold blkW blkMult
  rw [blkCross_congr s b hXY, blkOuter_congr s b hXY]

lemma ofReal_prod_gasW (s b θ : ℝ) {q : OneParticle d → ℝ} (hq0 : ∀ x, 0 < q x)
    (S : Finset (Fin N)) (X : Fin N → OneParticle d) (y : ParticleConfig d S.card) :
    ENNReal.ofReal (∏ a, q (ParticlePosition y a)) * gasW (rieszG s b) θ (blkIns S X y) =
      ENNReal.ofReal (blkW s b θ q S X y) := by
  rw [gasW, theta_pairSum_blkIns, ← ENNReal.ofReal_mul
    (Finset.prod_nonneg fun a _ => (hq0 _).le)]
  congr 1
  unfold blkW blkMult
  rw [neg_add, Real.exp_add]
  ring

lemma measurable_blkMult_left (s b θ : ℝ) {q : OneParticle d → ℝ} (hqm : Measurable q)
    (S : Finset (Fin N)) (X : Fin N → OneParticle d) :
    Measurable fun y : ParticleConfig d S.card => blkMult s b θ q S X y := by
  unfold blkMult blkCross
  refine ((measurable_const.mul ((Finset.measurable_sum _ fun a _ => Finset.measurable_sum _
    fun k _ => ?_).add measurable_const)).neg.exp).mul
    (Finset.measurable_prod _ fun a _ => hqm.comp (measurable_particlePosition a))
  exact (measurable_rieszG s b).comp (f := fun y : ParticleConfig d S.card =>
    (ParticlePosition y a, X k)) ((measurable_particlePosition a).prodMk measurable_const)

lemma measurable_blkW_left (s b θ : ℝ) {q : OneParticle d → ℝ} (hqm : Measurable q)
    (S : Finset (Fin N)) (X : Fin N → OneParticle d) :
    Measurable fun y : ParticleConfig d S.card => blkW s b θ q S X y := by
  unfold blkW
  exact (BulkCube.measurable_rieszInteraction _ _).neg.exp.mul
    (measurable_blkMult_left s b θ hqm S X)

lemma measurable_blkIns_left (S : Finset (Fin N)) (X : Fin N → OneParticle d) :
    Measurable fun y : ParticleConfig d S.card => blkIns S X y := by
  refine measurable_pi_lambda _ fun k => ?_
  by_cases hk : k ∈ S
  · simp only [blkIns, hk, dite_true]
    exact measurable_particlePosition _
  · simp only [blkIns, hk, dite_false]
    exact measurable_const

/-! ### The representation of `E_{P^Ω}[1_{A ∩ blk} h]` -/

/-- **Representation** of both sides through the block weight. -/
lemma block_repr {s b β : ℝ} {q : OneParticle d → ℝ} (hd : 1 ≤ d) (hs : 0 < s) (hb : 0 < b)
    (hβ : 0 ≤ β) (hq0 : ∀ x, 0 < q x) (hqc : Continuous q) (hq1 : ∫ x, q x = 1)
    (hΩ : refLaw q (openCube d (bulkRadius N)) ≠ 0) [IsProbabilityMeasure (bulkSigma d N q)]
    (S : Finset (Fin N)) (c : OneParticle d) (ρ : ℝ) {A : Set (Fin N → OneParticle d)}
    (hAm : MeasurableSet A)
    (hAc : ∀ X Y : Fin N → OneParticle d, (∀ k ∉ S, X k = Y k) → (X ∈ A ↔ Y ∈ A)) :
    ∃ K : ℝ≥0∞, ∀ h : (Fin N → OneParticle d) → ℝ≥0∞, Measurable h →
      ∫⁻ X, (A ∩ blkSet S c ρ).indicator h X ∂cubeLaw d N s b β q =
        K * ∫⁻ X, A.indicator (fun X => ∫⁻ y in BulkCube.boxConfig
          (boxLo c ρ (bulkRadius N)) (boxLen c ρ (bulkRadius N)), h (blkIns S X y) *
            ENNReal.ofReal (blkW s b (β / N) q S X y)) X
          ∂(Measure.pi fun _ : Fin N => bulkSigma d N q) := by
  obtain ⟨κ, hκ⟩ := cubeLaw_eq_smul (N := N) hd hs hb hβ (fun x => (hq0 x).le) hq1 hΩ
  obtain ⟨κ', hκ'⟩ := lintegral_sigmaS (N := N) hq0 hqc hq1 hΩ S.card
  have hqm : Measurable q := hqc.measurable
  set Bx := BulkCube.boxConfig (n := S.card) (boxLo c ρ (bulkRadius N))
    (boxLen c ρ (bulkRadius N)) with hBx
  have hBxm : MeasurableSet Bx := BulkCube.measurableSet_boxConfig' _ _
  have hwm := measurable_blkW (d := d) s b (β / N) hqm S
  refine ⟨κ * κ', fun h hh => ?_⟩
  have hind : Measurable ((A ∩ blkSet S c ρ).indicator h) :=
    hh.indicator (hAm.inter (measurableSet_blkSet S c ρ))
  have hgm := measurable_gasW' (d := d) (N := N) s b (β / N)
  rw [hκ, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hgm hind,
    lintegral_pi_blkIns _ S (hgm.mul hind), smul_eq_mul, mul_assoc]
  congr 1
  have hinner : ∀ X, ∫⁻ y, ((gasW (rieszG s b) (β / N) : (Fin N → OneParticle d) → ℝ≥0∞) * (A ∩ blkSet S c ρ).indicator h)
      (blkIns S X y) ∂((Measure.pi fun _ : Fin S.card => bulkSigma d N q).map cfgOf) =
      κ' * A.indicator (fun X => ∫⁻ y in Bx, h (blkIns S X y) *
        ENNReal.ofReal (blkW s b (β / N) q S X y)) X := by
    intro X
    have hm1 : Measurable fun y : ParticleConfig d S.card =>
        ((gasW (rieszG s b) (β / N) : (Fin N → OneParticle d) → ℝ≥0∞) * (A ∩ blkSet S c ρ).indicator h) (blkIns S X y) :=
      (hgm.mul hind).comp (measurable_blkIns_left S X)
    rw [hκ' _ hm1]
    congr 1
    have hAX : ∀ y, blkIns S X y ∈ A ↔ X ∈ A := fun y =>
      hAc _ _ fun k hk => blkIns_of_notMem X y hk
    by_cases hX : X ∈ A
    · rw [Set.indicator_of_mem hX, ← setLIntegral_box c ρ _]
      refine lintegral_congr fun y => ?_
      by_cases hy : ∀ a, ParticlePosition y a ∈ supCube c ρ
      · have hmem : blkIns S X y ∈ A ∩ blkSet S c ρ :=
          ⟨(hAX y).2 hX, (blkIns_mem_blkSet S X y c ρ).2 hy⟩
        rw [Pi.mul_apply, Set.indicator_of_mem hmem,
          Set.indicator_of_mem (show y ∈ {y : ParticleConfig d S.card |
            ∀ a, ParticlePosition y a ∈ supCube c ρ} from hy), ← mul_assoc,
          ofReal_prod_gasW s b (β / N) hq0 S X y, mul_comm]
      · have hmem : blkIns S X y ∉ A ∩ blkSet S c ρ :=
          fun h' => hy ((blkIns_mem_blkSet S X y c ρ).1 h'.2)
        rw [Pi.mul_apply, Set.indicator_of_notMem hmem,
          Set.indicator_of_notMem (show y ∉ {y : ParticleConfig d S.card |
            ∀ a, ParticlePosition y a ∈ supCube c ρ} from hy), mul_zero, mul_zero]
    · rw [Set.indicator_of_notMem hX]
      refine (lintegral_congr fun y => ?_).trans lintegral_zero
      have hmem : blkIns S X y ∉ A ∩ blkSet S c ρ := fun h' => hX ((hAX y).1 h'.1)
      rw [Pi.mul_apply, Set.indicator_of_notMem hmem, mul_zero, mul_zero]
  simp_rw [hinner]
  have hm2 : Measurable fun p : (Fin N → OneParticle d) × ParticleConfig d S.card =>
      (Prod.snd ⁻¹' Bx).indicator (fun p => h (blkIns S p.1 p.2) *
        ENNReal.ofReal (blkW s b (β / N) q S p.1 p.2)) p :=
    ((hh.comp (measurable_blkIns S)).mul (ENNReal.measurable_ofReal.comp hwm)).indicator
      (measurable_snd hBxm)
  have hm3 : Measurable fun X => ∫⁻ y in Bx, h (blkIns S X y) *
      ENNReal.ofReal (blkW s b (β / N) q S X y) := by
    have := hm2.lintegral_prod_right' (ν := volume)
    convert this using 1
    funext X
    rw [← lintegral_indicator hBxm]
    rfl
  rw [lintegral_const_mul _ (hm3.indicator hAm)]

/-! ### The fibre: from the cube lemma to lower integrals -/

/-- Lower-integral form of a weighted Poincaré inequality on a set of finite volume. -/
lemma fibre_lintegral {n : ℕ} {Bx : Set (ParticleConfig d n)} (hfin : volume Bx < ⊤)
    {f w g : ParticleConfig d n → ℝ} (hf : Measurable f) (hw : Measurable w) (hg : Measurable g)
    (hw0 : ∀ y, 0 ≤ w y) (hg0 : ∀ y, 0 ≤ g y) {Cf Cw Cg m K : ℝ} (hfb : ∀ y, |f y| ≤ Cf)
    (hwb : ∀ y, w y ≤ Cw) (hgb : ∀ y, g y ≤ Cg) (hK : 0 ≤ K)
    (hcube : ∫ y in Bx, (f y - m) ^ 2 * w y ≤ K * ∫ y in Bx, g y * w y) :
    ∫⁻ y in Bx, ENNReal.ofReal ((f y - m) ^ 2) * ENNReal.ofReal (w y) ≤
      ENNReal.ofReal K * ∫⁻ y in Bx, ENNReal.ofReal (g y) * ENNReal.ofReal (w y) := by
  haveI : IsFiniteMeasure (volume.restrict Bx) := isFiniteMeasure_restrict.2 hfin.ne
  have hint1 : Integrable (fun y => (f y - m) ^ 2 * w y) (volume.restrict Bx) := by
    refine Integrable.of_bound (((hf.sub measurable_const).pow_const 2).mul hw).aestronglyMeasurable
      ((Cf + |m|) ^ 2 * Cw) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hw0 y))]
    have hb1 : |f y - m| ≤ Cf + |m| := (abs_sub _ _).trans (by linarith [hfb y])
    have hb2 : (f y - m) ^ 2 ≤ (Cf + |m|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb1 2
    exact mul_le_mul hb2 (hwb y) (hw0 y) (sq_nonneg _)
  have hint2 : Integrable (fun y => g y * w y) (volume.restrict Bx) := by
    refine Integrable.of_bound (hg.mul hw).aestronglyMeasurable (Cg * Cw)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 y) (hw0 y))]
    exact mul_le_mul (hgb y) (hwb y) (hw0 y) ((hg0 y).trans (hgb y))
  calc ∫⁻ y in Bx, ENNReal.ofReal ((f y - m) ^ 2) * ENNReal.ofReal (w y)
      = ∫⁻ y in Bx, ENNReal.ofReal ((f y - m) ^ 2 * w y) :=
        lintegral_congr fun y => (ENNReal.ofReal_mul (sq_nonneg _)).symm
    _ = ENNReal.ofReal (∫ y in Bx, (f y - m) ^ 2 * w y) :=
        (ofReal_integral_eq_lintegral_ofReal hint1 (Filter.Eventually.of_forall fun y =>
          mul_nonneg (sq_nonneg _) (hw0 y))).symm
    _ ≤ ENNReal.ofReal (K * ∫ y in Bx, g y * w y) := ENNReal.ofReal_le_ofReal hcube
    _ = ENNReal.ofReal K * ENNReal.ofReal (∫ y in Bx, g y * w y) := ENNReal.ofReal_mul hK
    _ = ENNReal.ofReal K * ∫⁻ y in Bx, ENNReal.ofReal (g y * w y) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint2 (Filter.Eventually.of_forall fun y =>
          mul_nonneg (hg0 y) (hw0 y))]
    _ = _ := by
        congr 1
        exact lintegral_congr fun y => ENNReal.ofReal_mul (hg0 y)

/-! ### The multiplier ratio -/

/-- **Multiplier ratio** on the block box. -/
lemma blkMult_ratio {s b θ Γ : ℝ} {q : OneParticle d → ℝ} (hb : 0 < b) (hθ : 0 ≤ θ)
    (hq0 : ∀ x, 0 < q x) (n₀ : ℕ) {S : Finset (Fin N)} (hS : S.card ≤ n₀) (hΓ0 : 0 ≤ Γ)
    (X : Fin N → OneParticle d) {B : Set (ParticleConfig d S.card)}
    (hq : ∀ y ∈ B, ∀ y' ∈ B, ∀ a, q (ParticlePosition y a) ≤
      Real.exp 1 * q (ParticlePosition y' a))
    (hfield : ∀ y ∈ B, ∀ a, θ * ∑ k ∈ Sᶜ, rieszG s b (ParticlePosition y a) (X k) ≤ Γ) :
    ∀ y ∈ B, ∀ y' ∈ B, blkMult s b θ q S X y ≤
      (Real.exp 1 ^ n₀ * Real.exp (n₀ * Γ)) * blkMult s b θ q S X y' := by
  intro y hy y' hy'
  have hcr : θ * blkCross s b S X y' ≤ n₀ * Γ := by
    unfold blkCross
    rw [Finset.mul_sum]
    calc ∑ a : Fin S.card, θ * ∑ k ∈ Sᶜ, rieszG s b (ParticlePosition y' a) (X k)
        ≤ ∑ _a : Fin S.card, Γ := Finset.sum_le_sum fun a _ => hfield y' hy' a
      _ = S.card * Γ := by simp
      _ ≤ n₀ * Γ := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hΓ0
  have hcr0 := mul_nonneg hθ (blkCross_nonneg (s := s) hb.le S X y)
  have e1 : Real.exp (-(θ * (blkCross s b S X y + blkOuter s b S X))) ≤
      Real.exp (n₀ * Γ) * Real.exp (-(θ * (blkCross s b S X y' + blkOuter s b S X))) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have : θ * (blkCross s b S X y + blkOuter s b S X) =
        θ * blkCross s b S X y + θ * blkOuter s b S X := mul_add _ _ _
    have : θ * (blkCross s b S X y' + blkOuter s b S X) =
        θ * blkCross s b S X y' + θ * blkOuter s b S X := mul_add _ _ _
    linarith
  have e2 : ∏ a, q (ParticlePosition y a) ≤
      Real.exp 1 ^ n₀ * ∏ a, q (ParticlePosition y' a) := by
    calc ∏ a, q (ParticlePosition y a) ≤ ∏ a, (Real.exp 1 * q (ParticlePosition y' a)) :=
          Finset.prod_le_prod (fun _ _ => (hq0 _).le) fun a _ => hq y hy y' hy' a
      _ = Real.exp 1 ^ S.card * ∏ a, q (ParticlePosition y' a) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ Real.exp 1 ^ n₀ * ∏ a, q (ParticlePosition y' a) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Real.one_le_exp zero_le_one) hS)
            (Finset.prod_nonneg fun _ _ => (hq0 _).le)
  unfold blkMult
  calc Real.exp (-(θ * (blkCross s b S X y + blkOuter s b S X))) * ∏ a, q (ParticlePosition y a)
      ≤ (Real.exp (n₀ * Γ) * Real.exp (-(θ * (blkCross s b S X y' + blkOuter s b S X)))) *
          (Real.exp 1 ^ n₀ * ∏ a, q (ParticlePosition y' a)) :=
        mul_le_mul e1 e2 (Finset.prod_nonneg fun _ _ => (hq0 _).le) (by positivity)
    _ = _ := by ring

/-! ### Box facts -/

lemma box_facts {c : OneParticle d} {ρ R : ℝ} (hcR : ∀ k, |c k| ≤ R) (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hR1 : 1 ≤ R) (n : ℕ) :
    (∀ k, ρ ≤ boxLen c ρ R k ∧ boxLen c ρ R k ≤ 2 * ρ) ∧
    (∀ y ∈ BulkCube.boxConfig (n := n) (boxLo c ρ R) (boxLen c ρ R), ∀ a k,
      |y (a, k) - c k| ≤ ρ) ∧
    volume (BulkCube.boxConfig (n := n) (boxLo c ρ R) (boxLen c ρ R)) < ⊤ := by
  refine ⟨fun k => ?_, fun y hy a k => ?_, ?_⟩
  · have h1 := abs_le.1 (hcR k)
    simp only [boxLen]
    constructor
    · rcases min_cases (c k + ρ) R with ⟨e1, -⟩ | ⟨e1, -⟩ <;>
        rcases max_cases (c k - ρ) (-R) with ⟨e2, -⟩ | ⟨e2, -⟩ <;>
        rw [e1, e2] <;> linarith
    · linarith [min_le_left (c k + ρ) R, le_max_left (c k - ρ) (-R)]
  · have := hy (a, k)
    simp only [Set.mem_Icc, boxLo, boxLen, add_sub_cancel] at this
    rw [abs_le]
    constructor
    · linarith [le_max_left (c k - ρ) (-R)]
    · linarith [min_le_left (c k + ρ) R]
  · refine lt_of_le_of_lt (measure_mono fun y hy => ?_)
      (measure_closedBall_lt_top (x := (0 : ParticleConfig d n))
        (r := (Fintype.card (Fin n × Fin d) : ℝ) * R))
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (BulkCube.norm_le_sum_abs y).trans ?_
    calc ∑ p : Fin n × Fin d, |y p| ≤ ∑ _p : Fin n × Fin d, R :=
          Finset.sum_le_sum fun p _ => by
            have := hy p
            simp only [Set.mem_Icc, boxLo, boxLen, add_sub_cancel] at this
            rw [abs_le]
            constructor
            · linarith [le_max_right (c p.2 - ρ) (-R)]
            · linarith [min_le_right (c p.2 + ρ) R]
      _ = _ := by simp

/-- **Cube lemma** on the block box, in block-weight form. -/
lemma block_cube {s b θ Γ C D ρ R qh : ℝ} {q : OneParticle d → ℝ} {n₀ : ℕ} (hb : 0 < b)
    (hθ0 : 0 ≤ θ) (hq0 : ∀ x, 0 < q x) (hqh : ∀ x, q x ≤ qh) (hqm : Measurable q)
    (hΓ0 : 0 ≤ Γ) (hC0 : 0 ≤ C) {F : ParticleConfig d N → ℝ} (hFs : ContDiff ℝ ∞ F)
    {S : Finset (Fin N)} (hS : S.card ≤ n₀) (c : OneParticle d) (hρ0 : 0 < ρ)
    (hside : ∀ k, ρ ≤ boxLen c ρ R k ∧ boxLen c ρ R k ≤ 2 * ρ)
    (hboxc : ∀ y ∈ BulkCube.boxConfig (n := S.card) (boxLo c ρ R) (boxLen c ρ R), ∀ a k,
      |y (a, k) - c k| ≤ ρ)
    (hBxfin : volume (BulkCube.boxConfig (n := S.card) (boxLo c ρ R) (boxLen c ρ R)) < ⊤)
    (hratio : ∀ z ∈ closedBall c (d * ρ), ∀ w ∈ closedBall c (d * ρ), q z ≤ Real.exp 1 * q w)
    (X : Fin N → OneParticle d)
    (hfield : ∀ y : OneParticle d, (∀ k, |y k - c k| ≤ ρ) →
      θ * ∑ k ∈ Sᶜ, euG s b y (X k) ≤ Γ)
    (hD : Real.exp 1 ^ n₀ * Real.exp (n₀ * Γ) ≤ D) (hAD : θ * b * (2 * ρ) ^ (-s) ≤ D)
    (hC : ∀ n : ℕ, n ≤ n₀ → ∀ l : ℝ, 0 < l → ∀ b' L : Fin d → ℝ,
      (∀ a, l / 2 ≤ L a ∧ L a ≤ l) → ∀ A : ℝ, 0 ≤ A → A * l ^ (-s) ≤ D →
      ∀ m : EuclideanSpace ℝ (Fin n × Fin d) → ℝ, Measurable m →
      (∀ X ∈ BulkCube.boxConfig b' L, 0 < m X) →
      (∀ X ∈ BulkCube.boxConfig b' L, ∀ Y ∈ BulkCube.boxConfig b' L, m X ≤ D * m Y) →
      ∀ f : EuclideanSpace ℝ (Fin n × Fin d) → ℝ, ContDiff ℝ 1 f →
      ∫ X in BulkCube.boxConfig b' L, (f X - (∫ Y in BulkCube.boxConfig b' L,
          f Y * (Real.exp (-BulkCube.rieszInteraction A s Y) * m Y)) /
          ∫ Y in BulkCube.boxConfig b' L, Real.exp (-BulkCube.rieszInteraction A s Y) * m Y) ^ 2 *
          (Real.exp (-BulkCube.rieszInteraction A s X) * m X) ≤
        C * l ^ 2 * ∫ X in BulkCube.boxConfig b' L, ‖gradient f X‖ ^ 2 *
          (Real.exp (-BulkCube.rieszInteraction A s X) * m X))
    (hX : True) :
    ∫ y in BulkCube.boxConfig (boxLo c ρ R) (boxLen c ρ R),
        (F (cfgOf (blkIns S X y)) -
          (∫ y in BulkCube.boxConfig (boxLo c ρ R) (boxLen c ρ R),
            F (cfgOf (blkIns S X y)) * blkW s b θ q S X y) /
          ∫ y in BulkCube.boxConfig (boxLo c ρ R) (boxLen c ρ R), blkW s b θ q S X y) ^ 2 *
        blkW s b θ q S X y ≤
      C * (2 * ρ) ^ 2 * ∫ y in BulkCube.boxConfig (boxLo c ρ R) (boxLen c ρ R),
        ‖gradient (fun y => F (cfgOf (blkIns S X y))) y‖ ^ 2 * blkW s b θ q S X y := by
  obtain ⟨hcd, -⟩ := blk_gradient hFs S X
  have hratioB := blkMult_ratio (s := s) (θ := θ) hb hθ0 hq0 n₀ hS hΓ0 X
    (B := BulkCube.boxConfig (n := S.card) (boxLo c ρ R) (boxLen c ρ R))
    (fun y hy y' hy' a => hratio _ (mem_closedBall_of_coord fun k => hboxc y hy a k) _
      (mem_closedBall_of_coord fun k => hboxc y' hy' a k))
    (fun y hy a => hfield _ fun k => hboxc y hy a k)
  have h := hC S.card hS (2 * ρ) (by positivity) (boxLo c ρ R) (boxLen c ρ R)
    (fun k => ⟨by linarith [(hside k).1], (hside k).2⟩) (θ * b)
    (mul_nonneg hθ0 hb.le) hAD (fun y => blkMult s b θ q S X y)
    (measurable_blkMult_left s b θ hqm S X)
    (fun y _ => blkMult_pos s b θ hq0 S X y)
    (fun y hy y' hy' => (hratioB y hy y' hy').trans (mul_le_mul_of_nonneg_right
      hD (blkMult_pos s b θ hq0 S X y').le))
    (fun y => F (cfgOf (blkIns S X y))) hcd
  simp only [blkW]
  exact h

/-! ### The fibre inequality -/

/-- **Fibre inequality** at a fixed exterior `X ∈ A`: the cube lemma on the clipped cube. -/
lemma block_fibre {s b θ Γ C D ρ R qh : ℝ} {q : OneParticle d → ℝ} {n₀ : ℕ} (hb : 0 < b)
    (hθ0 : 0 ≤ θ) (hq0 : ∀ x, 0 < q x) (hqh : ∀ x, q x ≤ qh) (hqm : Measurable q)
    (hΓ0 : 0 ≤ Γ) (hC0 : 0 ≤ C) {F : ParticleConfig d N → ℝ} (hFs : ContDiff ℝ ∞ F)
    {S : Finset (Fin N)} (hS : S.card ≤ n₀) (c : OneParticle d) (hρ0 : 0 < ρ)
    (hside : ∀ k, ρ ≤ boxLen c ρ R k ∧ boxLen c ρ R k ≤ 2 * ρ)
    (hboxc : ∀ y ∈ BulkCube.boxConfig (n := S.card) (boxLo c ρ R) (boxLen c ρ R), ∀ a k,
      |y (a, k) - c k| ≤ ρ)
    (hBxfin : volume (BulkCube.boxConfig (n := S.card) (boxLo c ρ R) (boxLen c ρ R)) < ⊤)
    (hratio : ∀ z ∈ closedBall c (d * ρ), ∀ w ∈ closedBall c (d * ρ), q z ≤ Real.exp 1 * q w)
    (X : Fin N → OneParticle d)
    (hfield : ∀ y : OneParticle d, (∀ k, |y k - c k| ≤ ρ) →
      θ * ∑ k ∈ Sᶜ, euG s b y (X k) ≤ Γ)
    (hD : Real.exp 1 ^ n₀ * Real.exp (n₀ * Γ) ≤ D) (hAD : θ * b * (2 * ρ) ^ (-s) ≤ D)
    (hC : ∀ n : ℕ, n ≤ n₀ → ∀ l : ℝ, 0 < l → ∀ b' L : Fin d → ℝ,
      (∀ a, l / 2 ≤ L a ∧ L a ≤ l) → ∀ A : ℝ, 0 ≤ A → A * l ^ (-s) ≤ D →
      ∀ m : EuclideanSpace ℝ (Fin n × Fin d) → ℝ, Measurable m →
      (∀ X ∈ BulkCube.boxConfig b' L, 0 < m X) →
      (∀ X ∈ BulkCube.boxConfig b' L, ∀ Y ∈ BulkCube.boxConfig b' L, m X ≤ D * m Y) →
      ∀ f : EuclideanSpace ℝ (Fin n × Fin d) → ℝ, ContDiff ℝ 1 f →
      ∫ X in BulkCube.boxConfig b' L, (f X - (∫ Y in BulkCube.boxConfig b' L,
          f Y * (Real.exp (-BulkCube.rieszInteraction A s Y) * m Y)) /
          ∫ Y in BulkCube.boxConfig b' L, Real.exp (-BulkCube.rieszInteraction A s Y) * m Y) ^ 2 *
          (Real.exp (-BulkCube.rieszInteraction A s X) * m X) ≤
        C * l ^ 2 * ∫ X in BulkCube.boxConfig b' L, ‖gradient f X‖ ^ 2 *
          (Real.exp (-BulkCube.rieszInteraction A s X) * m X))
    {CF CF0 : ℝ} (hCF : ∀ Y, ‖EuclideanGradient F Y‖ ≤ CF) (hCF0 : ∀ Y, ‖F Y‖ ≤ CF0) :
    ∫⁻ y in BulkCube.boxConfig (boxLo c ρ R) (boxLen c ρ R),
        ENNReal.ofReal ((F (cfgOf (blkIns S X y)) -
          (∫ y in BulkCube.boxConfig (boxLo c ρ R) (boxLen c ρ R),
            F (cfgOf (blkIns S X y)) * blkW s b θ q S X y) /
          ∫ y in BulkCube.boxConfig (boxLo c ρ R) (boxLen c ρ R), blkW s b θ q S X y) ^ 2) *
        ENNReal.ofReal (blkW s b θ q S X y) ≤
      ENNReal.ofReal (4 * C * ρ ^ 2) * ∫⁻ y in BulkCube.boxConfig (boxLo c ρ R) (boxLen c ρ R),
        ENNReal.ofReal (∑ k ∈ S, labelGradSq F k (cfgOf (blkIns S X y))) *
        ENNReal.ofReal (blkW s b θ q S X y) := by
  set Bx := BulkCube.boxConfig (n := S.card) (boxLo c ρ R) (boxLen c ρ R) with hBx
  obtain ⟨hcd, hgrad⟩ := blk_gradient hFs S X
  have hfm : Measurable fun y : ParticleConfig d S.card => F (cfgOf (blkIns S X y)) :=
    hFs.continuous.measurable.comp (continuous_cfgOf.measurable.comp
      (measurable_blkIns_left S X))
  have hwm : Measurable fun y : ParticleConfig d S.card => blkW s b θ q S X y :=
    measurable_blkW_left s b θ hqm S X
  have hcube := block_cube hb hθ0 hq0 hqh hqm hΓ0 hC0 hFs hS c hρ0 hside hboxc hBxfin hratio X
    hfield hD hAD hC trivial
  have hgc : Continuous (gradient fun y => F (cfgOf (blkIns S X y))) := by
    have : (gradient fun y => F (cfgOf (blkIns S X y))) = fun y =>
        (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun y => F (cfgOf (blkIns S X y))) y) :=
      rfl
    rw [this]
    exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hcd.continuous_fderiv one_ne_zero)
  have hfl := fibre_lintegral hBxfin (f := fun y => F (cfgOf (blkIns S X y)))
    (w := fun y => blkW s b θ q S X y)
    (g := fun y => ‖gradient (fun y => F (cfgOf (blkIns S X y))) y‖ ^ 2)
    hfm hwm (hgc.norm.measurable.pow_const 2)
    (fun y => (blkW_pos s b θ hq0 S X y).le) (fun y => sq_nonneg _)
    (Cf := CF0) (Cw := qh ^ S.card) (Cg := CF ^ 2)
    (fun y => by have := hCF0 (cfgOf (blkIns S X y)); rwa [Real.norm_eq_abs] at this)
    (fun y => blkW_le hb.le hθ0 hq0 hqh S X y)
    (fun y => by
      rw [hgrad y]
      calc ∑ k ∈ S, labelGradSq F k (cfgOf (blkIns S X y))
          ≤ ∑ k, labelGradSq F k (cfgOf (blkIns S X y)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun k _ _ => labelGradSq_nonneg F k _
        _ = ‖EuclideanGradient F (cfgOf (blkIns S X y))‖ ^ 2 := sum_labelGradSq F _
        _ ≤ CF ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hCF _) 2)
    (K := C * (2 * ρ) ^ 2) (by positivity) hcube
  refine hfl.trans (le_of_eq ?_)
  congr 1
  · congr 1; ring
  · exact lintegral_congr fun y => by rw [hgrad y]

/-! ### The theorem -/

/-- **`pr:euclidean-bulk#mobile-block-poincare`, block Poincaré part** (L2494–L2497). -/
theorem blockPoincare : BlockPoincareStmt := by
  intro d s b B u 𝒬 qh Cg CP m hset n₀ Γ
  obtain ⟨hd2, hs, hsd, hb, hsu, -, hm, hF⟩ := hset
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C, hC0, hC⟩ := BulkCube.periodic_bulk_cube_rect hd2 hs n₀
    (max (Real.exp 1 ^ n₀ * Real.exp (n₀ * Γ)) Γ)
  refine ⟨4 * C, by positivity, ?_⟩
  intro N hN β hβ hβB q hq F hFs hFc S hS c ρ hρ0 hρ1 hcR hcoup hratio A hAm hAc hfield
  obtain ⟨hq0, hq1, hqL⟩ := hF.1 q hq
  have hqh := hF.2.1 q hq
  have hqc : Continuous q := by
    have h : Continuous fun x => Real.exp (Real.log (q x)) := hqL.continuous.rexp
    have : (fun x => Real.exp (Real.log (q x))) = q := funext fun x => Real.exp_log (hq0 x)
    rwa [this] at h
  have hqm : Measurable q := hqc.measurable
  have := isProbability_bulkSigma hm hF hq N
  have hΩ := refLaw_openCube_ne_zero hm hF hq N
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hθ0 : 0 ≤ β / N := div_nonneg hβ hNr.le
  have hΓ0 : 0 ≤ Γ := le_trans (by positivity) hcoup
  obtain ⟨hside, hboxc, hBxfin⟩ := box_facts hcR hρ0 hρ1 (bulkRadius_ge_one N) S.card
  set Bx := BulkCube.boxConfig (n := S.card) (boxLo c ρ (bulkRadius N))
    (boxLen c ρ (bulkRadius N)) with hBx
  have hFcont : Continuous F := hFs.continuous
  have hfm : Measurable fun p : (Fin N → OneParticle d) × ParticleConfig d S.card =>
      F (cfgOf (blkIns S p.1 p.2)) :=
    hFcont.measurable.comp (continuous_cfgOf.measurable.comp (measurable_blkIns S))
  have hwm := measurable_blkW (d := d) s b (β / N) hqm S
  set mean : (Fin N → OneParticle d) → ℝ := fun X =>
    (∫ y in Bx, F (cfgOf (blkIns S X y)) * blkW s b (β / N) q S X y) /
      ∫ y in Bx, blkW s b (β / N) q S X y with hmean
  have hmeanm : Measurable mean := by
    have h1 := (StronglyMeasurable.integral_prod_right' (ν := volume.restrict Bx)
      (f := fun p : (Fin N → OneParticle d) × ParticleConfig d S.card =>
        F (cfgOf (blkIns S p.1 p.2)) * blkW s b (β / N) q S p.1 p.2)
      (hfm.mul hwm).stronglyMeasurable).measurable
    have h2 := (StronglyMeasurable.integral_prod_right' (ν := volume.restrict Bx)
      (f := fun p : (Fin N → OneParticle d) × ParticleConfig d S.card =>
        blkW s b (β / N) q S p.1 p.2) hwm.stronglyMeasurable).measurable
    exact h1.div h2
  have hmeanc : ∀ X Y : Fin N → OneParticle d, (∀ k ∉ S, X k = Y k) → mean X = mean Y := by
    intro X Y hXY
    simp only [hmean, blkIns_congr hXY, blkW_congr s b (β / N) q hXY]
  refine ⟨mean, hmeanm, hmeanc, ?_⟩
  obtain ⟨K, hK⟩ := block_repr hd1 hs hb hβ hq0 hqc hq1 hΩ S c ρ hAm hAc
  have hh₁m : Measurable fun X : Fin N → OneParticle d =>
      ENNReal.ofReal ((F (cfgOf X) - mean X) ^ 2) := ENNReal.measurable_ofReal.comp
    (((hFcont.comp continuous_cfgOf).measurable.sub hmeanm).pow_const 2)
  have hlg : ∀ k, Continuous fun X : Fin N → OneParticle d => labelGradSq F k (cfgOf X) := by
    intro k
    unfold labelGradSq
    exact continuous_finsetSum _ fun c _ =>
      (((PiLp.continuous_apply 2 _ (k, c)).comp (continuous_gradient' hFs)).comp
        continuous_cfgOf).pow 2
  have hh₂m : Measurable fun X : Fin N → OneParticle d =>
      ENNReal.ofReal (∑ k ∈ S, labelGradSq F k (cfgOf X)) := ENNReal.measurable_ofReal.comp
    (Finset.measurable_sum _ fun k _ => (hlg k).measurable)
  rw [hK _ hh₁m, hK _ hh₂m]
  -- the fibre inequality
  obtain ⟨CF, hCF⟩ := exists_bound_gradient hFs hFc
  obtain ⟨CF0, hCF0⟩ := hFc.exists_bound_of_continuous hFcont
  have hfib : ∀ X ∈ A, ∫⁻ y in Bx, ENNReal.ofReal ((F (cfgOf (blkIns S X y)) -
        mean (blkIns S X y)) ^ 2) * ENNReal.ofReal (blkW s b (β / N) q S X y) ≤
      ENNReal.ofReal (4 * C * ρ ^ 2) * ∫⁻ y in Bx, ENNReal.ofReal
        (∑ k ∈ S, labelGradSq F k (cfgOf (blkIns S X y))) *
        ENNReal.ofReal (blkW s b (β / N) q S X y) := by
    intro X hX
    have hmeanX : ∀ y, mean (blkIns S X y) = mean X := fun y =>
      hmeanc _ _ fun k hk => blkIns_of_notMem X y hk
    simp_rw [hmeanX]
    exact block_fibre hb hθ0 hq0 hqh hqm hΓ0 hC0 hFs hS c hρ0 hside hboxc hBxfin hratio X
      (fun y hy => hfield X hX y hy) (le_max_left _ _)
      (le_trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hρ0 (by linarith) (by linarith)) (mul_nonneg hθ0 hb.le))
        (hcoup.trans (le_max_right _ _))) hC hCF hCF0
  have hm2 : Measurable fun X => A.indicator (fun X => ∫⁻ y in Bx, ENNReal.ofReal
      (∑ k ∈ S, labelGradSq F k (cfgOf (blkIns S X y))) *
      ENNReal.ofReal (blkW s b (β / N) q S X y)) X := by
    refine Measurable.indicator ?_ hAm
    have hm3 : Measurable fun p : (Fin N → OneParticle d) × ParticleConfig d S.card =>
        (Prod.snd ⁻¹' Bx).indicator (fun p => ENNReal.ofReal
          (∑ k ∈ S, labelGradSq F k (cfgOf (blkIns S p.1 p.2))) *
          ENNReal.ofReal (blkW s b (β / N) q S p.1 p.2)) p :=
      ((hh₂m.comp (measurable_blkIns S)).mul (ENNReal.measurable_ofReal.comp hwm)).indicator
        (measurable_snd (BulkCube.measurableSet_boxConfig' _ _))
    have := hm3.lintegral_prod_right' (ν := volume)
    convert this using 1
    funext X
    rw [← lintegral_indicator (BulkCube.measurableSet_boxConfig' _ _)]
    rfl
  calc K * ∫⁻ X, A.indicator (fun X => ∫⁻ y in Bx, ENNReal.ofReal ((F (cfgOf (blkIns S X y)) -
          mean (blkIns S X y)) ^ 2) * ENNReal.ofReal (blkW s b (β / N) q S X y)) X
          ∂(Measure.pi fun _ : Fin N => bulkSigma d N q)
      ≤ K * ∫⁻ X, ENNReal.ofReal (4 * C * ρ ^ 2) * A.indicator (fun X => ∫⁻ y in Bx,
          ENNReal.ofReal (∑ k ∈ S, labelGradSq F k (cfgOf (blkIns S X y))) *
          ENNReal.ofReal (blkW s b (β / N) q S X y)) X
          ∂(Measure.pi fun _ : Fin N => bulkSigma d N q) := by
        gcongr with X
        by_cases hX : X ∈ A
        · rw [Set.indicator_of_mem hX, Set.indicator_of_mem hX]; exact hfib X hX
        · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem hX, mul_zero]
    _ = _ := by
        rw [lintegral_const_mul _ hm2]
        ring

end RieszPoincare.Providers.EuclidMobile
