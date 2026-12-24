module

public import RieszPoincare.Providers.SmoothCase.MicroLevel.Geometry

@[expose] public section

set_option autoImplicit false

/-!
# `eq:microsum#violation-probability`: volume estimates (L1496–L1506)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart; helpers with distinct names).

* `volume_normBall_closed_le`: `|J| ≤ (2ρ)^d` for the closed sup-ball `J` of radius `ρ`;
* `volume_pi_block_le`: `|{Y_T ∈ Q^T, Y_{S∖T} ∈ J^{S∖T}}| ≤ |Q|^{|T|} |J|^{|S∖T|}`;
* `volume_many_le`: the union over subsets of `m` labels,
  `|{Y_S ∈ J^S, #{k ∈ S : Y_k ∈ Q} ≥ m}| ≤ C(|S|, m) |Q|^m |J|^{|S|-m}` (L1505–L1506);
* `sum_subcell_pow_le`: `∑_{r-cubes Q ⊆ T} |Q|^m ≤ r^{d(m-1)} ℓ^d` ("each small cube has volume
  fraction at most `(r/ℓ)^d`", L1504).
-/

open MeasureTheory Finset Set
open scoped ENNReal

namespace RieszPoincare.Providers.SmoothCase.MicroLevel

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.PeriodicBulk
  RieszPoincare.Providers.PeriodicBulk.Assembly3 RieszPoincare.Providers.PeriodicBulk.Assembly4
  RieszPoincare.Providers.PeriodicBulk.Assembly5

variable {d N : ℕ}

lemma volume_normBall_closed_le (c : UnitAddTorus (Fin d)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume {z : UnitAddTorus (Fin d) | ‖z - c‖ ≤ ρ} ≤ ENNReal.ofReal ((2 * ρ) ^ d) := by
  have e : {z : UnitAddTorus (Fin d) | ‖z - c‖ ≤ ρ} = Metric.closedBall c ρ := by
    ext z; simp [Metric.mem_closedBall, dist_eq_norm]
  rw [e, closedBall_pi c hρ, volume_pi_pi]
  calc ∏ a, volume (Metric.closedBall (c a) ρ) = ∏ _a : Fin d, ENNReal.ofReal (min 1 (2 * ρ)) := by
        refine Finset.prod_congr rfl fun a _ => ?_
        haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
        exact AddCircle.volume_closedBall (T := (1 : ℝ)) (x := c a) ρ
    _ ≤ ∏ _a : Fin d, ENNReal.ofReal (2 * ρ) :=
        Finset.prod_le_prod' fun a _ => ENNReal.ofReal_le_ofReal (min_le_right _ _)
    _ = ENNReal.ofReal ((2 * ρ) ^ d) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ENNReal.ofReal_pow (by positivity)]

lemma volume_pi_block_le (S T : Finset (Fin N)) (_hTS : T ⊆ S) (Q J : Set (UnitAddTorus (Fin d))) :
    volume {Y : Configuration d N | (∀ k ∈ T, Y k ∈ Q) ∧ ∀ k ∈ S \ T, Y k ∈ J} ≤
      volume Q ^ T.card * volume J ^ (S \ T).card := by
  classical
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  set s : Fin N → Set (UnitAddTorus (Fin d)) := fun k =>
    if k ∈ T then Q else if k ∈ S \ T then J else univ with hs
  have hsub : {Y : Configuration d N | (∀ k ∈ T, Y k ∈ Q) ∧ ∀ k ∈ S \ T, Y k ∈ J} ⊆
      Set.pi univ s := by
    intro Y hY k _
    simp only [hs]
    split_ifs with h1 h2
    · exact hY.1 k h1
    · exact hY.2 k h2
    · exact mem_univ _
  refine (measure_mono hsub).trans ?_
  rw [volume_pi_pi]
  have e : ∀ k, volume (s k) = (if k ∈ T then volume Q else 1) *
      (if k ∈ S \ T then volume J else 1) := by
    intro k
    simp only [hs]
    by_cases h1 : k ∈ T
    · have h2 : k ∉ S \ T := fun h => (Finset.mem_sdiff.1 h).2 h1
      simp [h1, h2]
    · by_cases h2 : k ∈ S \ T
      · simp [h1, h2]
      · simp [h1, h2, measure_univ]
  simp_rw [e]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.univ_inter, Finset.prod_const, Finset.prod_const]

open Classical in
lemma volume_many_le (S : Finset (Fin N)) (m : ℕ) (Q J : Set (UnitAddTorus (Fin d))) :
    volume {Y : Configuration d N | (∀ k ∈ S, Y k ∈ J) ∧
        m ≤ (S.filter fun k => Y k ∈ Q).card} ≤
      (S.card.choose m : ℝ≥0∞) * (volume Q ^ m * volume J ^ (S.card - m)) := by
  classical
  have hsub : {Y : Configuration d N | (∀ k ∈ S, Y k ∈ J) ∧
      m ≤ (S.filter fun k => Y k ∈ Q).card} ⊆ ⋃ T ∈ S.powersetCard m,
        {Y : Configuration d N | (∀ k ∈ T, Y k ∈ Q) ∧ ∀ k ∈ S \ T, Y k ∈ J} := by
    rintro Y ⟨hJ, hm⟩
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hm
    simp only [Set.mem_iUnion, Finset.mem_powersetCard]
    refine ⟨T, ⟨hT.trans (Finset.filter_subset _ _), hTc⟩, fun k hk => ?_, fun k hk => ?_⟩
    · exact (Finset.mem_filter.1 (hT hk)).2
    · exact hJ k (Finset.mem_sdiff.1 hk).1
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc ∑ T ∈ S.powersetCard m, volume {Y : Configuration d N |
        (∀ k ∈ T, Y k ∈ Q) ∧ ∀ k ∈ S \ T, Y k ∈ J}
      ≤ ∑ T ∈ S.powersetCard m, volume Q ^ m * volume J ^ (S.card - m) := by
        refine Finset.sum_le_sum fun T hT => ?_
        obtain ⟨hTS, hTc⟩ := Finset.mem_powersetCard.1 hT
        refine (volume_pi_block_le S T hTS Q J).trans (le_of_eq ?_)
        rw [hTc, Finset.card_sdiff_of_subset hTS, hTc]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

lemma cellN_preimage_eq (j : ℕ) (y : Fin d → ℕ) :
    cellN j ⁻¹' {y} = torusIdx d j ⁻¹' {fun a => (y a : ℤ) + 1} := by
  ext z
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · exact torusIdx_eq_of_cellN
  · intro h
    funext a
    have := congrFun h a
    simp only [torusIdx] at this
    simp only [cellN, this]
    omega

lemma volume_cellN_le (j : ℕ) (y : Fin d → ℕ) :
    volume (cellN j ⁻¹' {y}) ≤ ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ ^ d) := by
  rw [cellN_preimage_eq]; exact volume_torusIdx_le d j _

/-- The `r`-subcubes of a tile (L1504): `∑_{Q} |Q|^m ≤ (r^d)^{m-1} ℓ^d`. -/
lemma sum_subcell_pow_le (j i : ℕ) (x : Fin d → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ y : Fin d → Fin (2 ^ j), volume {z : UnitAddTorus (Fin d) |
        cellN j z = (fun a => (y a : ℕ)) ∧ cellN i z = x} ^ m ≤
      ENNReal.ofReal ((((2 : ℝ) ^ j)⁻¹ ^ d) ^ (m - 1) * ((2 : ℝ) ^ i)⁻¹ ^ d) := by
  classical
  set Q : (Fin d → Fin (2 ^ j)) → Set (UnitAddTorus (Fin d)) := fun y =>
    {z | cellN j z = (fun a => (y a : ℕ)) ∧ cellN i z = x} with hQ
  have hQm : ∀ y, MeasurableSet (Q y) := fun y =>
    ((measurable_cellN j) (measurableSet_singleton _)).inter
      ((measurable_cellN i) (measurableSet_singleton _))
  have hQle : ∀ y, volume (Q y) ≤ ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ ^ d) := fun y =>
    (measure_mono fun z hz => hz.1).trans (volume_cellN_le j _)
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin d → Fin (2 ^ j)))) Q := by
    intro y _ y' _ hyy'
    refine Set.disjoint_left.2 fun z hz hz' => hyy' ?_
    funext a
    have := congrFun (hz.1.symm.trans hz'.1) a
    exact Fin.ext this
  have hsum : ∑ y : Fin d → Fin (2 ^ j), volume (Q y) ≤ ENNReal.ofReal (((2 : ℝ) ^ i)⁻¹ ^ d) := by
    rw [← measure_biUnion_finset hdisj fun y _ => hQm y]
    refine (measure_mono ?_).trans (volume_cellN_le i x)
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨y, -, hy⟩ := hz
    exact hy.2
  calc ∑ y, volume (Q y) ^ m = ∑ y, volume (Q y) ^ (m - 1) * volume (Q y) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← pow_succ]; congr 1; omega
    _ ≤ ∑ y, ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ ^ d) ^ (m - 1) * volume (Q y) :=
        Finset.sum_le_sum fun y _ => by gcongr; exact hQle y
    _ = ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ ^ d) ^ (m - 1) * ∑ y, volume (Q y) := by
        rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ ^ d) ^ (m - 1) * ENNReal.ofReal (((2 : ℝ) ^ i)⁻¹ ^ d) := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]

end RieszPoincare.Providers.SmoothCase.MicroLevel
