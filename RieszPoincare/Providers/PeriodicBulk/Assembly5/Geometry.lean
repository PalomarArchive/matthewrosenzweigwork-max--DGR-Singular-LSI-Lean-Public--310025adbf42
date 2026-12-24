module

/-
Grid and cube geometry for `prop:periodic-bulk#local-block-gradient` (App. A, L4823–L4866).

> For each oriented cell pair take cubes `Q_j` of side `4·3^j l` about the center of `C`. Both
> cells lie in `Q_0` ... A given derivative in label `k` occurs only if `x_k ∈ Q`. At each of the
> finitely many choices of `j`, it belongs to at most `(4·3^j+2)^d` such cubes.

INTERNAL PROVIDER STATEMENTS (no frozen counterpart).

* `cen j κ`: the centre of the level-`j` cell `κ ∈ [0, 2^j)^d` (`cellN_cen`);
* `norm_sub_cen_lt`: a point of the cell `κ` is at sup-distance `< 2^{-j}` from `cen j κ`;
* `norm_cen_succ_le`: neighbouring centres are at sup-distance `≤ 2^{-j}`;
* `card_cells_near_le` (overlap count, L4861–L4863): at most `(2ρ 2^j + 2)^d` cell centres lie in
  a closed sup-ball of radius `ρ`;
* `cubeAt c ρ` (the closed torus cube of half-side `ρ` about `c`, the image of a real box
  `∏_a [ĉ_a - ρ, ĉ_a + ρ]`), with `ball ⊆ cubeAt ⊆ closed ball` (`ρ ≤ 1/2`) and
  `mem_blockBoxEvent_cube`: `Y ∈ blockBoxEvent S (ĉ - ρ) (2ρ) ↔ ∀ k ∈ S, Y k ∈ cubeAt c ρ`
  (item (iv): the torus cube is the lifted box of `blockBoxEvent`).
-/
public import RieszPoincare.Providers.PeriodicBulk.Assembly4.GridTag
public import RieszPoincare.Providers.PeriodicBulk.Assembly3.BlockTransport

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly5

open MeasureTheory Finset
open scoped ENNReal
open RieszPoincare.Providers.PeriodicBulk RieszPoincare.Providers.PeriodicBulk.Assembly4
  RieszPoincare.Providers.PeriodicBulk.Assembly3 RieszPoincare.Providers.BulkCube

variable {d : ℕ}

/-- `‖(t : 𝕋)‖ ≤ |t|`. -/
lemma norm_coe_le_abs (t : ℝ) : ‖(t : UnitAddCircle)‖ ≤ |t| :=
  (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ)) (m := t)).trans
    (le_of_eq (Real.norm_eq_abs t))

/-! ### Cell centres -/

/-- The centre of the level-`j` cell `κ`. -/
noncomputable def cen (j : ℕ) (κ : Fin d → ℕ) : UnitAddTorus (Fin d) :=
  fun a => ((((κ a : ℝ) + 1 / 2) / 2 ^ j : ℝ) : UnitAddCircle)

lemma cellN_cen (j : ℕ) (κ : Fin d → ℕ) (hκ : ∀ a, κ a < 2 ^ j) : cellN j (cen j κ) = κ := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  funext a
  have hlt : ((κ a : ℝ) + 1 / 2) < 2 ^ j := by
    have : (κ a : ℝ) + 1 ≤ 2 ^ j := by exact_mod_cast hκ a
    linarith
  have hy0 : 0 < ((κ a : ℝ) + 1 / 2) / 2 ^ j := by positivity
  have hy1 : ((κ a : ℝ) + 1 / 2) / 2 ^ j ≤ 1 := (div_le_one h2).2 hlt.le
  have hyI : ((κ a : ℝ) + 1 / 2) / 2 ^ j ∈ Set.Ioc (0 : ℝ) (0 + 1) := ⟨hy0, by linarith⟩
  have hc : circIdx j (((((κ a : ℝ) + 1 / 2) / 2 ^ j : ℝ)) : UnitAddCircle) = κ a + 1 := by
    simp only [circIdx, circRep]
    rw [AddCircle.equivIoc_coe_eq hyI]
    simp only
    rw [mul_div_cancel₀ _ h2.ne', Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  simp only [cellN, cen, hc]
  omega

lemma norm_sub_cen_lt {j : ℕ} {κ : Fin d → ℕ} (hκ : ∀ a, κ a < 2 ^ j)
    {y : UnitAddTorus (Fin d)} (hy : cellN j y = κ) : ‖y - cen j κ‖ < ((2 : ℝ) ^ j)⁻¹ := by
  have h : y ∈ cellN j ⁻¹' {cellN j (cen j κ)} := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, cellN_cen j κ hκ, hy]
  rw [cellN_preimage] at h
  exact torusIdx_norm_lt d j y (cen j κ) h

lemma norm_cen_succ_le (j : ℕ) (κ : Fin d → ℕ) (a : Fin d) :
    ‖cen j (Function.update κ a (κ a + 1)) - cen j κ‖ ≤ ((2 : ℝ) ^ j)⁻¹ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_
  simp only [Pi.sub_apply, cen]
  rw [← AddCircle.coe_sub]
  refine (norm_coe_le_abs _).trans ?_
  by_cases hb : b = a
  · subst hb
    rw [Function.update_self]
    have : (((κ b + 1 : ℕ) : ℝ) + 1 / 2) / 2 ^ j - ((κ b : ℝ) + 1 / 2) / 2 ^ j =
        ((2 : ℝ) ^ j)⁻¹ := by
      push_cast; field_simp; ring
    rw [this, abs_of_pos (by positivity)]
  · rw [Function.update_of_ne hb, sub_self, abs_zero]
    positivity

/-- **Overlap count** (L4861–L4863): at most `(2ρ 2^j + 2)^d` level-`j` cell centres lie in the
closed sup-ball of radius `ρ` about `y`. -/
theorem card_cells_near_le (j : ℕ) (y : UnitAddTorus (Fin d)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((univ.filter fun x : Fin d → Fin (2 ^ j) =>
        ‖y - cen j (fun a => (x a : ℕ))‖ ≤ ρ).card : ℝ) ≤ (2 * ρ * 2 ^ j + 2) ^ d := by
  classical
  set l : ℝ := ((2 : ℝ) ^ j)⁻¹ with hl
  have hl0 : 0 < l := by positivity
  set F := univ.filter fun x : Fin d → Fin (2 ^ j) => ‖y - cen j (fun a => (x a : ℕ))‖ ≤ ρ
  set C : (Fin d → Fin (2 ^ j)) → Set (UnitAddTorus (Fin d)) :=
    fun x => cellN j ⁻¹' {fun a => (x a : ℕ)} with hC
  have hCm : ∀ x, MeasurableSet (C x) := fun x => measurable_cellN j (measurableSet_singleton _)
  have hdisj : Set.PairwiseDisjoint (↑F) C := by
    intro x _ x' _ hxx'
    refine Set.disjoint_left.2 fun z hz hz' => hxx' ?_
    simp only [C, Set.mem_preimage, Set.mem_singleton_iff] at hz hz'
    funext a
    exact Fin.ext (congrFun (hz.symm.trans hz') a)
  have hvol : ∀ x, ENNReal.ofReal (l ^ d) ≤ volume (C x) := by
    intro x
    have hκ : ∀ a, (x a : ℕ) < 2 ^ j := fun a => (x a).2
    have := volume_torusIdx_ge (d := d) j (cen j fun a => (x a : ℕ))
    rw [← cellN_preimage, cellN_cen j _ hκ] at this
    simpa [hl] using this
  have hsub : ∀ x ∈ F, C x ⊆ {z | ‖z - y‖ < ρ + l} := by
    intro x hx z hz
    have hκ : ∀ a, (x a : ℕ) < 2 ^ j := fun a => (x a).2
    have h1 := norm_sub_cen_lt hκ (y := z) (by simpa [C] using hz)
    have h2 := (mem_filter.1 hx).2
    simp only [Set.mem_ofPred_eq]
    calc ‖z - y‖ = ‖(z - cen j fun a => (x a : ℕ)) + (cen j (fun a => (x a : ℕ)) - y)‖ := by
          congr 1; abel
      _ ≤ ‖z - cen j fun a => (x a : ℕ)‖ + ‖cen j (fun a => (x a : ℕ)) - y‖ := norm_add_le _ _
      _ < l + ρ := by rw [norm_sub_rev (cen j _) y]; linarith
      _ = ρ + l := add_comm _ _
  have hmain : (F.card : ℝ≥0∞) * ENNReal.ofReal (l ^ d) ≤ ENNReal.ofReal ((2 * (ρ + l)) ^ d) := by
    calc (F.card : ℝ≥0∞) * ENNReal.ofReal (l ^ d) = ∑ _x ∈ F, ENNReal.ofReal (l ^ d) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ F, volume (C x) := sum_le_sum fun x _ => hvol x
      _ = volume (⋃ x ∈ F, C x) := (measure_biUnion_finset hdisj fun x _ => hCm x).symm
      _ ≤ volume {z : UnitAddTorus (Fin d) | ‖z - y‖ < ρ + l} :=
          measure_mono (Set.iUnion₂_subset hsub)
      _ ≤ _ := volume_normBall_le y (by positivity)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at hmain
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hmain
  have hld : 0 < l ^ d := by positivity
  have e : (2 * (ρ + l)) ^ d = (2 * ρ * 2 ^ j + 2) ^ d * l ^ d := by
    rw [← mul_pow]
    congr 1
    rw [hl]
    field_simp
  rw [e] at hreal
  exact le_of_mul_le_mul_right hreal hld

/-! ### Torus cubes as lifted boxes (item (iv)) -/

/-- A real representative of `c`. -/
noncomputable def cRep (c : UnitAddTorus (Fin d)) : Fin d → ℝ := fun a => circRep (c a)

lemma coe_cRep (c : UnitAddTorus (Fin d)) (a : Fin d) : ((cRep c a : ℝ) : UnitAddCircle) = c a := by
  simp [cRep, circRep]

/-- The closed torus cube of half-side `ρ` about `c`: the image of `∏_a [ĉ_a - ρ, ĉ_a + ρ]`. -/
def cubeAt (c : UnitAddTorus (Fin d)) (ρ : ℝ) : Set (UnitAddTorus (Fin d)) :=
  {x | ∀ a, ∃ t ∈ Set.Icc (cRep c a - ρ) (cRep c a - ρ + 2 * ρ), (t : UnitAddCircle) = x a}

lemma measurableSet_cubeAt (c : UnitAddTorus (Fin d)) (ρ : ℝ) :
    MeasurableSet (cubeAt c ρ) := by
  have : cubeAt c ρ = ⋂ a, (fun x : UnitAddTorus (Fin d) => x a) ⁻¹'
      (((↑) : ℝ → UnitAddCircle) '' Set.Icc (cRep c a - ρ) (cRep c a - ρ + 2 * ρ)) := by
    ext x; simp [cubeAt]
  rw [this]
  refine MeasurableSet.iInter fun a => ?_
  refine MeasurableSet.preimage ?_ (continuous_apply a).measurable
  exact (isCompact_Icc.image (AddCircle.continuous_mk' (1 : ℝ))).isClosed.measurableSet

/-- The cube lies in the closed sup-ball. -/
lemma norm_sub_le_of_mem_cubeAt {c x : UnitAddTorus (Fin d)} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hx : x ∈ cubeAt c ρ) : ‖x - c‖ ≤ ρ := by
  refine (pi_norm_le_iff_of_nonneg hρ).2 fun a => ?_
  obtain ⟨t, ht, hta⟩ := hx a
  simp only [Pi.sub_apply]
  rw [← hta, ← coe_cRep c a, ← AddCircle.coe_sub]
  refine (norm_coe_le_abs _).trans ?_
  rw [abs_le]
  constructor <;> linarith [ht.1, ht.2]

/-- The open sup-ball lies in the cube. -/
lemma mem_cubeAt_of_norm_lt {c x : UnitAddTorus (Fin d)} {ρ : ℝ} (hx : ‖x - c‖ < ρ) : x ∈ cubeAt c ρ := by
  intro a
  have hxa : ‖x a - c a‖ < ρ := (norm_le_pi_norm (x - c) a).trans_lt hx
  set v : UnitAddTorus (Fin d) := x - c
  have h1 : ‖v a‖ = |centeredRep v a| := by
    conv_lhs => rw [← torusLift_centeredRep v]
    simp only [TorusLift]
    rw [AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero]
    simpa using centeredRep_abs_le v a
  have hv : ‖v a‖ < ρ := hxa
  rw [h1, abs_lt] at hv
  refine ⟨cRep c a + centeredRep v a, ⟨by linarith, by linarith⟩, ?_⟩
  rw [AddCircle.coe_add, coe_cRep]
  have h2 : ((centeredRep v a : ℝ) : UnitAddCircle) = v a := by
    have := congrFun (torusLift_centeredRep v) a
    simpa [TorusLift] using this
  rw [h2]
  simp [v]

/-- **The torus block cube is the lifted box of `blockBoxEvent`** (item (iv)):
`Y ∈ blockBoxEvent S (ĉ - ρ) (2ρ) ↔ ∀ k ∈ S, Y k ∈ cubeAt c ρ`. -/
theorem mem_blockBoxEvent_cube {N : ℕ} (S : Finset (Fin N)) (c : UnitAddTorus (Fin d)) (ρ : ℝ)
    (Y : Configuration d N) :
    Y ∈ blockBoxEvent S (fun a => cRep c a - ρ) (fun _ => 2 * ρ) ↔
      ∀ k ∈ S, Y k ∈ cubeAt c ρ := by
  simp only [blockBoxEvent, Set.mem_preimage, Assembly.liftImage, Set.mem_image]
  constructor
  · rintro ⟨y, hy, hyY⟩ k hk a
    refine ⟨y ((blockEquiv S) ⟨k, hk⟩, a), hy ((blockEquiv S) ⟨k, hk⟩, a), ?_⟩
    have := congrFun (congrFun hyY ((blockEquiv S) ⟨k, hk⟩)) a
    simpa [ConfigurationLift, blockRestrict] using this
  · intro h
    have hc : ∀ p : Fin S.card × Fin d, ∃ t ∈ Set.Icc (cRep c p.2 - ρ) (cRep c p.2 - ρ + 2 * ρ),
        (t : UnitAddCircle) = Y ((blockEquiv S).symm p.1) p.2 :=
      fun p => h _ ((blockEquiv S).symm p.1).2 p.2
    choose t ht hteq using hc
    refine ⟨WithLp.toLp 2 t, fun p => ht p, ?_⟩
    funext k a
    simp only [ConfigurationLift, blockRestrict]
    exact hteq (k, a)

/-- Block-lifted particles lie in the cube. -/
lemma torusLift_particle_mem_cubeAt {n : ℕ} (c : UnitAddTorus (Fin d)) (ρ : ℝ)
    {y : EuclideanSpace ℝ (Fin n × Fin d)}
    (hy : y ∈ boxConfig (n := n) (fun a => cRep c a - ρ) (fun _ => 2 * ρ)) (a : Fin n) :
    TorusLift d (particle y a) ∈ cubeAt c ρ :=
  fun b => ⟨y (a, b), hy (a, b), rfl⟩

end RieszPoincare.Providers.PeriodicBulk.Assembly5
