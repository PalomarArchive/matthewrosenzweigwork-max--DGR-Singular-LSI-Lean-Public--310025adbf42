module

public import RieszPoincare.Providers.BulkCube.Segment

@[expose] public section

/-!
# Collision-free chain (node `lem:periodic-bulk-cube#collision-free-chain`, App. A, L4712–L4728)
and the weight bounds of `#partition-bounds` (L4659–L4663) that this route uses

All boxes have the lower corner `0` and sides `L_a ∈ [1/2, 1]`; `δ = γ/2`.

* `Fpi L π`: configurations of `Q^n` whose coordinate `a₀` follows the order `π` with gaps `δ`.
  The displaced endpoints `X_{1/2}` lie in `⋃_π Fpi L π` (`Core.lean`).
* `Gset`: a fixed set inside `[0,1/2]^{nd}` whose coordinate `a₁ ≠ a₀` follows the label order
  with gaps `δ` (this is where `d ≥ 2` enters).
* `Spi π`: a fixed open box inside `Fpi L π ∩ Gset`, of positive volume.

`chain_bound` is the two-step chain `Fpi L π → Spi π → Gset` of convex sets: on each, pair
distances are `≥ δ`, so the weight is bounded below (`exp_neg_interaction_ge`), and the convex
Poincaré inequality (`CubePoincare.convex_poincare`) applies, with constants uniform in `L`.

**Proof-route deviation** (recorded in the handoff): the source covers the mapped compact
collision-free set by a chain of balls, using path-connectedness for `d ≥ 2`. Here the chain is
explicit (two convex sets per order pattern), so no connectedness argument is needed; `d ≥ 2`
is used to separate pairs in a second coordinate.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace RieszPoincare.Providers.BulkCube

variable {n d : ℕ}

/-! ### Weight bounds (`#partition-bounds`, unnormalised) -/

lemma continuous_particle (i : Fin n) :
    Continuous fun X : EuclideanSpace ℝ (Fin n × Fin d) => particle X i :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => continuous_coord (i, a))

lemma measurable_rieszInteraction (A s : ℝ) :
    Measurable (rieszInteraction A s : EuclideanSpace ℝ (Fin n × Fin d) → ℝ) := by
  unfold rieszInteraction
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _
    fun j _ => ?_)
  split_ifs
  · exact (((continuous_particle i).sub (continuous_particle j)).norm.measurable).pow_const _
  · exact measurable_const

lemma rieszInteraction_nonneg {A : ℝ} (hA : 0 ≤ A) (s : ℝ) (X : EuclideanSpace ℝ (Fin n × Fin d)) :
    0 ≤ rieszInteraction A s X := by
  unfold rieszInteraction
  refine mul_nonneg hA (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  split_ifs
  · exact Real.rpow_nonneg (norm_nonneg _) _
  · exact le_rfl

/-- `w = e^{-H} ≤ 1` (upper density bound, with the partition function cancelled). -/
lemma exp_neg_interaction_le_one {A : ℝ} (hA : 0 ≤ A) (s : ℝ)
    (X : EuclideanSpace ℝ (Fin n × Fin d)) : Real.exp (-rieszInteraction A s X) ≤ 1 := by
  rw [Real.exp_le_one_iff, neg_nonpos]; exact rieszInteraction_nonneg hA s X

/-- On pair distances `≥ δ`, `w = e^{-H} ≥ e^{-D n² δ^{-s}}` (L4663). -/
lemma exp_neg_interaction_ge {A D s δ : ℝ} (hA : 0 ≤ A) (hAD : A ≤ D) (hs : 0 < s)
    (hδ : 0 < δ) {Y : EuclideanSpace ℝ (Fin n × Fin d)}
    (hsep : ∀ i j : Fin n, i ≠ j → δ ≤ ‖particle Y i - particle Y j‖) :
    Real.exp (-(D * n ^ 2 * δ ^ (-s))) ≤ Real.exp (-rieszInteraction A s Y) := by
  rw [Real.exp_le_exp, neg_le_neg_iff]
  unfold rieszInteraction
  have hδs : 0 ≤ δ ^ (-s) := Real.rpow_nonneg hδ.le _
  have hS : (∑ i : Fin n, ∑ j : Fin n,
      if i < j then ‖particle Y i - particle Y j‖ ^ (-s) else 0) ≤ n ^ 2 * δ ^ (-s) := by
    calc _ ≤ ∑ i : Fin n, ∑ j : Fin n, δ ^ (-s) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          split_ifs with hij
          · exact Real.rpow_le_rpow_of_nonpos hδ (hsep i j hij.ne) (by linarith)
          · exact hδs
      _ = n ^ 2 * δ ^ (-s) := by simp; ring
  have hS0 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      (if i < j then ‖particle Y i - particle Y j‖ ^ (-s) else 0) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact Real.rpow_nonneg (norm_nonneg _) _
      · exact le_rfl
  calc A * _ ≤ D * _ := mul_le_mul_of_nonneg_right hAD hS0
    _ ≤ D * (n ^ 2 * δ ^ (-s)) := mul_le_mul_of_nonneg_left hS (hA.trans hAD)
    _ = _ := by ring

lemma le_norm_particle_sub (Y : EuclideanSpace ℝ (Fin n × Fin d)) (i j : Fin n) (a : Fin d) :
    |Y (i, a) - Y (j, a)| ≤ ‖particle Y i - particle Y j‖ := by
  have := PiLp.norm_apply_le (particle Y i - particle Y j) a
  simpa [Real.norm_eq_abs] using this

/-! ### Geometry -/

lemma norm_sub_le_card {Y Z : EuclideanSpace ℝ (Fin n × Fin d)}
    (hY : ∀ p, Y p ∈ Icc (0 : ℝ) 1) (hZ : ∀ p, Z p ∈ Icc (0 : ℝ) 1) :
    ‖Y - Z‖ ≤ Fintype.card (Fin n × Fin d) := by
  refine (norm_le_sum_abs _).trans ?_
  rw [Fintype.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  simp only [PiLp.sub_apply, Nat.cast_one]
  rw [abs_le]; constructor <;> linarith [(hY p).1, (hY p).2, (hZ p).1, (hZ p).2]

lemma isCompact_of_unit {S : Set (EuclideanSpace ℝ (Fin n × Fin d))} (hS : IsClosed S)
    (hS1 : ∀ Y ∈ S, ∀ p, Y p ∈ Icc (0 : ℝ) 1) : IsCompact S := by
  refine Metric.isCompact_of_isClosed_isBounded hS ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Fintype.card (Fin n × Fin d), fun Y hY => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have := norm_sub_le_card (hS1 Y hY) (Z := 0) (fun p => by simp)
  simpa using this

lemma isClosed_coordBox (lo hi : Fin n × Fin d → ℝ) :
    IsClosed {Y : EuclideanSpace ℝ (Fin n × Fin d) | ∀ p, Y p ∈ Icc (lo p) (hi p)} := by
  have : {Y : EuclideanSpace ℝ (Fin n × Fin d) | ∀ p, Y p ∈ Icc (lo p) (hi p)} =
      ⋂ p, (fun X : EuclideanSpace ℝ (Fin n × Fin d) => X p) ⁻¹' Icc (lo p) (hi p) := by
    ext; simp
  rw [this]
  exact isClosed_iInter fun p => isClosed_Icc.preimage (continuous_coord p)

lemma isClosed_orderSet (σ : Fin n → Fin n) (a : Fin d) (δ : ℝ) :
    IsClosed {Y : EuclideanSpace ℝ (Fin n × Fin d) |
      ∀ k k' : Fin n, k < k' → Y (σ k, a) + δ ≤ Y (σ k', a)} := by
  have : {Y : EuclideanSpace ℝ (Fin n × Fin d) |
      ∀ k k' : Fin n, k < k' → Y (σ k, a) + δ ≤ Y (σ k', a)} =
      ⋂ k, ⋂ k', ⋂ (_ : k < k'), {Y | Y (σ k, a) + δ ≤ Y (σ k', a)} := by
    ext; simp
  rw [this]
  exact isClosed_iInter fun k => isClosed_iInter fun k' => isClosed_iInter fun _ =>
    isClosed_le ((continuous_coord _).add continuous_const) (continuous_coord _)

lemma convex_orderSet (σ : Fin n → Fin n) (a : Fin d) (δ : ℝ) :
    Convex ℝ {Y : EuclideanSpace ℝ (Fin n × Fin d) |
      ∀ k k' : Fin n, k < k' → Y (σ k, a) + δ ≤ Y (σ k', a)} := by
  intro x hx y hy u v hu hv huv k k' hkk'
  have h1 := hx k k' hkk'
  have h2 := hy k k' hkk'
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have e : u * δ + v * δ = δ := by rw [← add_mul, huv, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 hu, mul_le_mul_of_nonneg_left h2 hv]

lemma convex_coordBox (lo hi : Fin n × Fin d → ℝ) :
    Convex ℝ {Y : EuclideanSpace ℝ (Fin n × Fin d) | ∀ p, Y p ∈ Icc (lo p) (hi p)} := by
  intro x hx y hy u v hu hv huv p
  have h1 := hx p
  have h2 := hy p
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Icc] at h1 h2 ⊢
  have e1 : u * lo p + v * lo p = lo p := by rw [← add_mul, huv, one_mul]
  have e2 : u * hi p + v * hi p = hi p := by rw [← add_mul, huv, one_mul]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1.1 hu, mul_le_mul_of_nonneg_left h2.1 hv]
  · nlinarith [mul_le_mul_of_nonneg_left h1.2 hu, mul_le_mul_of_nonneg_left h2.2 hv]

/-! ### The sets of the chain -/

/-- Coordinate `a₀ = 0`. -/
def a0 (hd : 2 ≤ d) : Fin d := ⟨0, by omega⟩

/-- Coordinate `a₁ = 1 ≠ a₀` (needs `d ≥ 2`). -/
def a1 (hd : 2 ≤ d) : Fin d := ⟨1, by omega⟩

lemma a1_ne_a0 (hd : 2 ≤ d) : a1 hd ≠ a0 hd := by simp [a0, a1, Fin.ext_iff]

/-- `δ = γ/2`. -/
noncomputable def sepδ (n : ℕ) : ℝ := gam n / 2

lemma sepδ_pos (n : ℕ) : 0 < sepδ n := by unfold sepδ; linarith [gam_pos n]

lemma sepδ_bound (n : ℕ) : 2 * sepδ n * n + sepδ n ≤ 1 / 8 := by
  have := gam_mul_le n; have := gam_pos n; unfold sepδ; nlinarith

/-- Configurations of the box whose coordinate `a₀` follows the order `π` with gaps `δ`. -/
def Fpi (hd : 2 ≤ d) (L : Fin d → ℝ) (π : Equiv.Perm (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n × Fin d)) :=
  boxConfig 0 L ∩
    {Y | ∀ k k' : Fin n, k < k' → Y (π k, a0 hd) + sepδ n ≤ Y (π k', a0 hd)}

/-- The anchor set: coordinates in `[0, 1/2]`, coordinate `a₁` in label order with gaps `δ`. -/
def Gset (hd : 2 ≤ d) : Set (EuclideanSpace ℝ (Fin n × Fin d)) :=
  {Y | ∀ p, Y p ∈ Icc (0 : ℝ) (1 / 2)} ∩
    {Y | ∀ k k' : Fin n, k < k' → Y (id k, a1 hd) + sepδ n ≤ Y (id k', a1 hd)}

/-- Lower corner of the connecting box `Spi π`. -/
noncomputable def basePt (hd : 2 ≤ d) (π : Equiv.Perm (Fin n)) (p : Fin n × Fin d) : ℝ :=
  if p.2 = a0 hd then 2 * sepδ n * ((π.symm p.1 : ℕ) : ℝ)
  else if p.2 = a1 hd then 2 * sepδ n * ((p.1 : ℕ) : ℝ) else 0

/-- The connecting open box, inside `Fpi L π ∩ Gset` for every admissible `L`. -/
def Spi (hd : 2 ≤ d) (π : Equiv.Perm (Fin n)) : Set (EuclideanSpace ℝ (Fin n × Fin d)) :=
  {Y | ∀ p, Y p ∈ Ioo ((WithLp.toLp 2 (basePt hd π) : EuclideanSpace ℝ (Fin n × Fin d)) p)
    ((WithLp.toLp 2 (fun p => basePt hd π p + sepδ n) : EuclideanSpace ℝ (Fin n × Fin d)) p)}

lemma basePt_nonneg (hd : 2 ≤ d) (π : Equiv.Perm (Fin n)) (p : Fin n × Fin d) :
    0 ≤ basePt hd π p := by
  have := sepδ_pos n
  unfold basePt; split_ifs <;> positivity

lemma basePt_le (hd : 2 ≤ d) (π : Equiv.Perm (Fin n)) (p : Fin n × Fin d) :
    basePt hd π p ≤ 2 * sepδ n * n := by
  have := sepδ_pos n
  have h1 : ((π.symm p.1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (π.symm p.1).2.le
  have h2 : ((p.1 : ℕ) : ℝ) ≤ n := by exact_mod_cast p.1.2.le
  unfold basePt; split_ifs
  · exact mul_le_mul_of_nonneg_left h1 (by linarith)
  · exact mul_le_mul_of_nonneg_left h2 (by linarith)
  · positivity

lemma Spi_coord {hd : 2 ≤ d} {π : Equiv.Perm (Fin n)} {Y : EuclideanSpace ℝ (Fin n × Fin d)}
    (hY : Y ∈ Spi hd π) (p : Fin n × Fin d) :
    basePt hd π p < Y p ∧ Y p < basePt hd π p + sepδ n := hY p

lemma Spi_unit {hd : 2 ≤ d} {π : Equiv.Perm (Fin n)} {Y : EuclideanSpace ℝ (Fin n × Fin d)}
    (hY : Y ∈ Spi hd π) (p : Fin n × Fin d) : Y p ∈ Icc (0 : ℝ) (1 / 2) := by
  obtain ⟨h1, h2⟩ := Spi_coord hY p
  have := basePt_nonneg hd π p
  have := basePt_le hd π p
  have := sepδ_bound n
  constructor <;> linarith

lemma Spi_subset_Fpi (hd : 2 ≤ d) {L : Fin d → ℝ} (hL : ∀ a, 1 / 2 ≤ L a ∧ L a ≤ 1)
    (π : Equiv.Perm (Fin n)) : Spi hd π ⊆ Fpi hd L π := by
  intro Y hY
  refine ⟨fun p => ?_, fun k k' hkk' => ?_⟩
  · obtain ⟨h1, h2⟩ := Spi_unit hY p
    obtain ⟨h3, h4⟩ := hL p.2
    simp only [Pi.zero_apply, zero_add, mem_Icc]
    constructor <;> linarith
  · have h1 := (Spi_coord hY (π k, a0 hd)).2
    have h2 := (Spi_coord hY (π k', a0 hd)).1
    simp only [basePt, if_true, Equiv.symm_apply_apply] at h1 h2
    have hk : ((k : ℕ) : ℝ) + 1 ≤ ((k' : ℕ) : ℝ) := by exact_mod_cast hkk'
    have := sepδ_pos n
    nlinarith

lemma Spi_subset_Gset (hd : 2 ≤ d) (π : Equiv.Perm (Fin n)) : Spi hd π ⊆ Gset hd := by
  intro Y hY
  refine ⟨fun p => Spi_unit hY p, fun k k' hkk' => ?_⟩
  have h1 := (Spi_coord hY (k, a1 hd)).2
  have h2 := (Spi_coord hY (k', a1 hd)).1
  simp only [basePt, a1_ne_a0 hd, if_false, if_true] at h1 h2
  have hk : ((k : ℕ) : ℝ) + 1 ≤ ((k' : ℕ) : ℝ) := by exact_mod_cast hkk'
  have := sepδ_pos n
  simp only [id]
  nlinarith

lemma volume_Spi_pos (hd : 2 ≤ d) (π : Equiv.Perm (Fin n)) : 0 < volume (Spi hd π) := by
  refine (isOpen_coordBoxIoo _ _).measure_pos volume ⟨WithLp.toLp 2
    (fun p => basePt hd π p + sepδ n / 2), fun p => ?_⟩
  have := sepδ_pos n
  show basePt hd π p < basePt hd π p + sepδ n / 2 ∧
    basePt hd π p + sepδ n / 2 < basePt hd π p + sepδ n
  constructor <;> linarith

lemma Gset_subset_box (hd : 2 ≤ d) {L : Fin d → ℝ} (hL : ∀ a, 1 / 2 ≤ L a ∧ L a ≤ 1) :
    Gset hd ⊆ boxConfig (n := n) 0 L := by
  intro Y hY p
  obtain ⟨h1, h2⟩ := hY.1 p
  obtain ⟨h3, h4⟩ := hL p.2
  simp only [Pi.zero_apply, zero_add, mem_Icc]
  constructor <;> linarith

lemma Fpi_subset_box (hd : 2 ≤ d) (L : Fin d → ℝ) (π : Equiv.Perm (Fin n)) :
    Fpi hd L π ⊆ boxConfig 0 L := inter_subset_left

lemma box_unit {L : Fin d → ℝ} (hL : ∀ a, 1 / 2 ≤ L a ∧ L a ≤ 1)
    {Y : EuclideanSpace ℝ (Fin n × Fin d)} (hY : Y ∈ boxConfig 0 L) (p : Fin n × Fin d) :
    Y p ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := hY p
  obtain ⟨h3, h4⟩ := hL p.2
  simp only [Pi.zero_apply, zero_add] at h1 h2
  exact ⟨h1, h2.trans h4⟩

lemma boxConfig_eq (L : Fin d → ℝ) :
    boxConfig (n := n) 0 L = {Y | ∀ p, Y p ∈ Icc ((fun _ => (0 : ℝ)) p) ((fun p => L p.2) p)} := by
  ext Y; simp [boxConfig]

lemma isClosed_boxConfig (L : Fin d → ℝ) : IsClosed (boxConfig (n := n) 0 L) := by
  rw [boxConfig_eq]; exact isClosed_coordBox _ _

lemma convex_boxConfig (L : Fin d → ℝ) : Convex ℝ (boxConfig (n := n) 0 L) := by
  rw [boxConfig_eq]; exact convex_coordBox _ _

lemma isCompact_Fpi (hd : 2 ≤ d) {L : Fin d → ℝ} (hL : ∀ a, 1 / 2 ≤ L a ∧ L a ≤ 1)
    (π : Equiv.Perm (Fin n)) : IsCompact (Fpi hd L π) :=
  isCompact_of_unit ((isClosed_boxConfig L).inter (isClosed_orderSet _ _ _))
    fun _ hY p => box_unit hL hY.1 p

lemma isCompact_Gset (hd : 2 ≤ d) : IsCompact (Gset (n := n) hd) := by
  refine isCompact_of_unit ((isClosed_coordBox (fun _ => 0) (fun _ => 1 / 2)).inter
    (isClosed_orderSet _ _ _)) fun Y hY p => ?_
  obtain ⟨h1, h2⟩ := hY.1 p
  exact ⟨h1, by linarith⟩

lemma convex_Fpi (hd : 2 ≤ d) (L : Fin d → ℝ) (π : Equiv.Perm (Fin n)) :
    Convex ℝ (Fpi hd L π) :=
  (convex_boxConfig L).inter (convex_orderSet _ _ _)

lemma convex_Gset (hd : 2 ≤ d) : Convex ℝ (Gset (n := n) hd) :=
  (convex_coordBox (fun _ => 0) (fun _ => 1 / 2)).inter (convex_orderSet _ _ _)

/-- Pairs are `δ`-separated on an order set. -/
lemma sep_of_orderSet {σ : Equiv.Perm (Fin n)} {a : Fin d} {Y : EuclideanSpace ℝ (Fin n × Fin d)}
    (hY : ∀ k k' : Fin n, k < k' → Y (σ k, a) + sepδ n ≤ Y (σ k', a)) :
    ∀ i j : Fin n, i ≠ j → sepδ n ≤ ‖particle Y i - particle Y j‖ := by
  intro i j hij
  have hδ := sepδ_pos n
  refine le_trans ?_ (le_norm_particle_sub Y i j a)
  have hne : σ.symm i ≠ σ.symm j := fun h => hij (σ.symm.injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · have := hY _ _ h
    simp only [Equiv.apply_symm_apply] at this
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · have := hY _ _ h
    simp only [Equiv.apply_symm_apply] at this
    rw [abs_of_nonneg (by linarith)]; linarith

/-! ### Mean comparison -/

lemma integrableOn_of_bdd {ι : Type*} [Fintype ι] {S : Set (EuclideanSpace ℝ ι)}
    (hS : MeasurableSet S) (hSf : volume S ≠ ⊤) {g : EuclideanSpace ℝ ι → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict S)) {M : ℝ} (hb : ∀ x ∈ S, |g x| ≤ M) :
    IntegrableOn g S := by
  haveI : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSf
  exact (integrable_const M).mono' hg ((ae_restrict_iff' hS).2
    (Filter.Eventually.of_forall fun x hx => by simpa using hb x hx))

/-- `|S| (⨍_S f - c)² ≤ ∫_S (f - c)²` (Cauchy–Schwarz), hence `≤ ∫_K (f - c)²` for `S ⊆ K`. -/
lemma volume_mul_sq_setAverage_le {ι : Type*} [Fintype ι] {S K : Set (EuclideanSpace ℝ ι)}
    (hS : MeasurableSet S) (hSK : S ⊆ K) (hK : IsCompact K) (hS0 : volume S ≠ 0)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : Continuous f) (c : ℝ) :
    volume.real S * ((⨍ x in S, f x) - c) ^ 2 ≤ ∫ x in K, (f x - c) ^ 2 := by
  have hSf : volume S ≠ ⊤ := ((hK.measure_lt_top).trans_le' (measure_mono hSK)).ne
  have hσ : 0 < volume.real S := ENNReal.toReal_pos hS0 hSf
  haveI : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSf
  set σ := volume.real S
  set g : EuclideanSpace ℝ ι → ℝ := fun x => f x - c
  have hgc : Continuous g := hf.sub continuous_const
  have hgK : IntegrableOn g K := hgc.continuousOn.integrableOn_compact hK
  have hg2K : IntegrableOn (fun x => g x ^ 2) K := (hgc.pow 2).continuousOn.integrableOn_compact hK
  have hgS : IntegrableOn g S := hgK.mono_set hSK
  have hg2S : IntegrableOn (fun x => g x ^ 2) S := hg2K.mono_set hSK
  have hfS : IntegrableOn f S := (hf.continuousOn.integrableOn_compact hK).mono_set hSK
  have havg : (⨍ x in S, f x) - c = σ⁻¹ * ∫ x in S, g x := by
    simp only [g]
    rw [integral_sub hfS (integrable_const c), setIntegral_const, smul_eq_mul, setAverage_eq,
      smul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]
  set m := σ⁻¹ * ∫ x in S, g x
  have hnn : 0 ≤ ∫ x in S, (g x - m) ^ 2 := setIntegral_nonneg hS fun x _ => sq_nonneg _
  have hexp : ∫ x in S, (g x - m) ^ 2 = (∫ x in S, g x ^ 2) - σ * m ^ 2 := by
    have e : ∀ x, (g x - m) ^ 2 = g x ^ 2 - 2 * m * g x + m ^ 2 := fun x => by ring
    simp_rw [e]
    have i1 : Integrable (fun x => g x ^ 2 - 2 * m * g x) (volume.restrict S) :=
      hg2S.sub (hgS.const_mul _)
    rw [integral_add i1 (integrable_const _),
      integral_sub hg2S (hgS.const_mul _), integral_const_mul, setIntegral_const, smul_eq_mul]
    have : ∫ x in S, g x = σ * m := by simp only [m]; field_simp
    rw [this]; ring
  rw [havg]
  have h1 : σ * m ^ 2 ≤ ∫ x in S, g x ^ 2 := by linarith
  refine h1.trans (setIntegral_mono_set hg2K ?_ (Filter.Eventually.of_forall hSK))
  exact Filter.Eventually.of_forall fun x => sq_nonneg _

/-! ### The chain inequality -/

/-- Gradient energy on a `δ`-separated subset of the box is controlled by the weighted energy. -/
lemma energy_le_weighted {S : Set (EuclideanSpace ℝ (Fin n × Fin d))} {L : Fin d → ℝ}
    (hL : ∀ a, 1 / 2 ≤ L a ∧ L a ≤ 1) (hSc : IsCompact S) (hSQ : S ⊆ boxConfig 0 L)
    (hsep : ∀ Y ∈ S, ∀ i j : Fin n, i ≠ j → sepδ n ≤ ‖particle Y i - particle Y j‖)
    {A D s : ℝ} (hA : 0 ≤ A) (hAD : A ≤ D) (hs : 0 < s)
    (f : EuclideanSpace ℝ (Fin n × Fin d) → ℝ) (hf : ContDiff ℝ 1 f) :
    ∫ Y in S, ‖gradient f Y‖ ^ 2 ≤
      (Real.exp (-(D * n ^ 2 * sepδ n ^ (-s))))⁻¹ *
        ∫ Y in boxConfig 0 L, ‖gradient f Y‖ ^ 2 * Real.exp (-rieszInteraction A s Y) := by
  set wlo := Real.exp (-(D * n ^ 2 * sepδ n ^ (-s)))
  have hwlo : 0 < wlo := Real.exp_pos _
  have hG : Continuous fun Y : EuclideanSpace ℝ (Fin n × Fin d) => ‖gradient f Y‖ ^ 2 := by
    simp_rw [CubePoincare.norm_gradient_eq]
    exact ((hf.continuous_fderiv (by norm_num)).norm).pow 2
  have hQc : IsCompact (boxConfig (n := n) 0 L) :=
    isCompact_of_unit (isClosed_boxConfig L) fun _ hY p => box_unit hL hY p
  have hwm : Measurable fun Y : EuclideanSpace ℝ (Fin n × Fin d) =>
      Real.exp (-rieszInteraction A s Y) :=
    (measurable_rieszInteraction A s).neg.exp
  have hGQ : IntegrableOn (fun Y => ‖gradient f Y‖ ^ 2) (boxConfig (n := n) 0 L) :=
    hG.continuousOn.integrableOn_compact hQc
  have hGwQ : IntegrableOn (fun Y => ‖gradient f Y‖ ^ 2 * Real.exp (-rieszInteraction A s Y))
      (boxConfig (n := n) 0 L) := by
    refine hGQ.mono' (hG.measurable.mul hwm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun Y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (sq_nonneg _) (exp_neg_interaction_le_one hA s Y)
  have h1 : ∫ Y in S, ‖gradient f Y‖ ^ 2 ≤
      ∫ Y in S, wlo⁻¹ * (‖gradient f Y‖ ^ 2 * Real.exp (-rieszInteraction A s Y)) := by
    refine setIntegral_mono_on (hG.continuousOn.integrableOn_compact hSc)
      ((hGwQ.mono_set hSQ).const_mul _) hSc.measurableSet fun Y hY => ?_
    have hw := exp_neg_interaction_ge hA hAD hs (sepδ_pos n) (hsep Y hY)
    have h1 : 1 ≤ wlo⁻¹ * Real.exp (-rieszInteraction A s Y) := by
      rw [inv_mul_eq_div, one_le_div hwlo]; exact hw
    calc ‖gradient f Y‖ ^ 2 = ‖gradient f Y‖ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖gradient f Y‖ ^ 2 * (wlo⁻¹ * Real.exp (-rieszInteraction A s Y)) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = _ := by ring
  refine h1.trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hwlo.le)
  exact setIntegral_mono_set hGwQ (Filter.Eventually.of_forall fun Y =>
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (Filter.Eventually.of_forall hSQ)

lemma volume_real_le_one {S : Set (EuclideanSpace ℝ (Fin n × Fin d))} {L : Fin d → ℝ}
    (hL : ∀ a, 1 / 2 ≤ L a ∧ L a ≤ 1) (hSQ : S ⊆ boxConfig 0 L) : volume.real S ≤ 1 := by
  have h : volume S ≤ 1 := by
    rw [← CubePoincare.volume_unitCube (ι := Fin n × Fin d)]
    exact measure_mono fun Y hY p => box_unit hL (hSQ hY) p
  have := ENNReal.toReal_mono ENNReal.one_ne_top h
  simpa [Measure.real] using this

/-- **Collision-free chain** (`lem:periodic-bulk-cube#collision-free-chain`, L4712–L4728):
on each order piece `Fpi L π` of the endpoint region, the unweighted deviation from the anchor
mean `⨍_{Gset} f` is bounded by the weighted energy on `Q^n`, uniformly in `L`, `A ≤ D`, `f`. -/
theorem chain_bound (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (D : ℝ) (π : Equiv.Perm (Fin n)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : Fin d → ℝ, (∀ a, 1 / 2 ≤ L a ∧ L a ≤ 1) → ∀ A : ℝ, 0 ≤ A →
      A ≤ D → ∀ f : EuclideanSpace ℝ (Fin n × Fin d) → ℝ, ContDiff ℝ 1 f →
      ∫ Y in Fpi hd L π, (f Y - ⨍ Z in Gset hd, f Z) ^ 2 ≤
        K * ∫ Y in boxConfig 0 L, ‖gradient f Y‖ ^ 2 * Real.exp (-rieszInteraction A s Y) := by
  set σ := volume.real (Spi hd π)
  have hSm : MeasurableSet (Spi hd π) := (isOpen_coordBoxIoo _ _).measurableSet
  have hSf : volume (Spi hd π) ≠ ⊤ := by
    refine (((isCompact_Gset (n := n) hd).measure_lt_top (μ := volume)).trans_le' ?_).ne
    exact measure_mono (Spi_subset_Gset hd π)
  have hσ : 0 < σ := ENNReal.toReal_pos (volume_Spi_pos hd π).ne' hSf
  set N := Fintype.card (Fin n × Fin d)
  set P : ℝ := 2 ^ N * (N : ℝ) ^ 2
  set wlo := Real.exp (-(D * n ^ 2 * sepδ n ^ (-s)))
  have hwlo : 0 < wlo := Real.exp_pos _
  have hP : 0 ≤ P := by positivity
  refine ⟨(2 + 4 / σ) * (2 * (P * wlo⁻¹)), by positivity, ?_⟩
  intro L hL A hA hAD f hf
  have hfc : Continuous f := hf.continuous
  set F := Fpi hd L π
  set G := Gset (n := n) hd
  set S := Spi hd π
  set E := ∫ Y in boxConfig 0 L, ‖gradient f Y‖ ^ 2 * Real.exp (-rieszInteraction A s Y)
  have hFc := isCompact_Fpi hd hL π
  have hGc := isCompact_Gset (n := n) hd
  have hSF : S ⊆ F := Spi_subset_Fpi hd hL π
  have hSG : S ⊆ G := Spi_subset_Gset hd π
  have hS0 : volume S ≠ 0 := (volume_Spi_pos hd π).ne'
  have hF0 : volume F ≠ 0 := fun h => hS0 (measure_mono_null hSF h)
  have hG0 : volume G ≠ 0 := fun h => hS0 (measure_mono_null hSG h)
  have hdiamF : ∀ x ∈ F, ∀ y ∈ F, ‖x - y‖ ≤ (N : ℝ) := fun x hx y hy =>
    norm_sub_le_card (fun p => box_unit hL hx.1 p) (fun p => box_unit hL hy.1 p)
  have hdiamG : ∀ x ∈ G, ∀ y ∈ G, ‖x - y‖ ≤ (N : ℝ) := fun x hx y hy =>
    norm_sub_le_card (fun p => box_unit hL (Gset_subset_box hd hL hx) p)
      (fun p => box_unit hL (Gset_subset_box hd hL hy) p)
  have hsepF : ∀ Y ∈ F, ∀ i j : Fin n, i ≠ j → sepδ n ≤ ‖particle Y i - particle Y j‖ :=
    fun Y hY => sep_of_orderSet hY.2
  have hsepG : ∀ Y ∈ G, ∀ i j : Fin n, i ≠ j → sepδ n ≤ ‖particle Y i - particle Y j‖ :=
    fun Y hY => sep_of_orderSet (σ := Equiv.refl _) hY.2
  set cF := ⨍ Z in F, f Z
  set cG := ⨍ Z in G, f Z
  set cS := ⨍ Z in S, f Z
  set PF := ∫ Y in F, (f Y - cF) ^ 2
  set PG := ∫ Y in G, (f Y - cG) ^ 2
  have hPF : PF ≤ P * wlo⁻¹ * E := by
    have h1 := CubePoincare.convex_poincare hFc (convex_Fpi hd L π) hF0 hdiamF f hf
    have h2 := energy_le_weighted hL hFc (Fpi_subset_box hd L π) hsepF hA hAD hs f hf
    calc PF ≤ P * ∫ Y in F, ‖gradient f Y‖ ^ 2 := h1
      _ ≤ P * (wlo⁻¹ * E) := mul_le_mul_of_nonneg_left h2 hP
      _ = _ := by ring
  have hPG : PG ≤ P * wlo⁻¹ * E := by
    have h1 := CubePoincare.convex_poincare hGc (convex_Gset hd) hG0 hdiamG f hf
    have h2 := energy_le_weighted hL hGc (Gset_subset_box hd hL) hsepG hA hAD hs f hf
    calc PG ≤ P * ∫ Y in G, ‖gradient f Y‖ ^ 2 := h1
      _ ≤ P * (wlo⁻¹ * E) := mul_le_mul_of_nonneg_left h2 hP
      _ = _ := by ring
  have hSFm : σ * (cS - cF) ^ 2 ≤ PF := volume_mul_sq_setAverage_le hSm hSF hFc hS0 hfc cF
  have hSGm : σ * (cS - cG) ^ 2 ≤ PG := volume_mul_sq_setAverage_le hSm hSG hGc hS0 hfc cG
  have hvF : volume.real F ≤ 1 := volume_real_le_one hL (Fpi_subset_box hd L π)
  have hvF0 : 0 ≤ volume.real F := measureReal_nonneg
  have hmeans : (cF - cG) ^ 2 ≤ 2 * (PF / σ) + 2 * (PG / σ) := by
    have e1 : (cS - cF) ^ 2 ≤ PF / σ := by rw [le_div_iff₀ hσ]; linarith
    have e2 : (cS - cG) ^ 2 ≤ PG / σ := by rw [le_div_iff₀ hσ]; linarith
    nlinarith [sq_nonneg ((cS - cF) + (cS - cG))]
  have hsplit : ∫ Y in F, (f Y - cG) ^ 2 ≤ 2 * PF + 2 * (volume.real F * (cF - cG) ^ 2) := by
    haveI : IsFiniteMeasure (volume.restrict F) :=
      isFiniteMeasure_restrict.2 (hFc.measure_lt_top (μ := volume)).ne
    have hint : IntegrableOn (fun Y => (f Y - cF) ^ 2) F :=
      ((hfc.sub continuous_const).pow 2).continuousOn.integrableOn_compact hFc
    calc ∫ Y in F, (f Y - cG) ^ 2 ≤ ∫ Y in F, (2 * (f Y - cF) ^ 2 + 2 * (cF - cG) ^ 2) := by
          refine setIntegral_mono_on
            (((hfc.sub continuous_const).pow 2).continuousOn.integrableOn_compact hFc)
            ((hint.const_mul 2).add (integrable_const _)) hFc.measurableSet fun Y _ => ?_
          nlinarith [sq_nonneg ((f Y - cF) - (cF - cG))]
      _ = 2 * PF + 2 * (volume.real F * (cF - cG) ^ 2) := by
          rw [integral_add (hint.const_mul 2) (integrable_const _), integral_const_mul,
            setIntegral_const, smul_eq_mul]
          ring
  have hPF0 : 0 ≤ PF := setIntegral_nonneg hFc.measurableSet fun _ _ => sq_nonneg _
  have hPG0 : 0 ≤ PG := setIntegral_nonneg hGc.measurableSet fun _ _ => sq_nonneg _
  have hmF : volume.real F * (cF - cG) ^ 2 ≤ 2 * (PF / σ) + 2 * (PG / σ) :=
    (mul_le_of_le_one_left (sq_nonneg _) hvF).trans hmeans
  calc ∫ Y in F, (f Y - cG) ^ 2 ≤ 2 * PF + 2 * (2 * (PF / σ) + 2 * (PG / σ)) := by linarith
    _ = (2 + 4 / σ) * PF + (4 / σ) * PG := by field_simp; ring
    _ ≤ (2 + 4 / σ) * (P * wlo⁻¹ * E) + (2 + 4 / σ) * (P * wlo⁻¹ * E) := by
        gcongr
        · linarith [show (0 : ℝ) ≤ 4 / σ from by positivity]
    _ = (2 + 4 / σ) * (2 * (P * wlo⁻¹)) * E := by ring

end RieszPoincare.Providers.BulkCube
