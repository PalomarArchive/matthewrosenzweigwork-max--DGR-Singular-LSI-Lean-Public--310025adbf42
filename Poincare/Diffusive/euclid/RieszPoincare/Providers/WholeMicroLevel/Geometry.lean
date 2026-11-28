import RieszPoincare.Providers.WholeMicroLevel.Fibre
import RieszPoincare.Providers.WholeMicro.Violation
import RieszPoincare.Providers.WholeMicro.Widths

set_option autoImplicit false

/-!
# Tile geometry of `sec:Rlocal#micro-exclusion` (L3238–L3243, L3308–L3313)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart; helpers with distinct names).

* Tiles: the level-`i` dyadic cells (`i = tileLevel α j`, side `ℓ`), centre `cellCenter i τ`;
  a tile lies in the closed sup-cube of half-side `ℓ/2` about its centre.
* `tileBox i R`: the tile indices `|τ_k| ≤ ⌈R 2^i⌉ + 1`; it contains every tile meeting the
  sup-ball of radius `R`, has at most `((2R+5)/ℓ)^d` elements and centres of norm `≤ √d (R+3)`
  (source: "at most `C_T J^d ℓ^{-d}` selected tiles", centres of norm `≤ C_T J`).
* `card_near_tiles_le`: a point lies in at most `5^d` of the enlarged cubes of half-side `2ℓ`
  ("the enlarged cubes have bounded overlap at each width").
* `tileViol`: some level-`j` cell inside the tile `τ` exceeds its cap (`A_S`).
* `exists_tileViol`: on `{A ≤ T} ∩ F(r)` a tile of `tileBox i (|W|+1)` violates (via
  `sec:Rlocal#center-window`).
* measurability of `permitted` jointly in `(w, X)` and of `tileViol`.
-/

open MeasureTheory
open scoped ENNReal

namespace RieszPoincare.Providers.WholeMicroLevel

open RieszPoincare.Providers.WholeMicro RieszPoincare.Providers.WholeMain
  RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeRmeso

variable {d N : ℕ}

/-! ### Tiles -/

lemma mem_closedCube_cellCenter {i : ℕ} {τ : Fin d → ℤ} {x : OneParticle d}
    (h : dyadicIndex i x = τ) : x ∈ closedCube (cellCenter i τ) (side i / 2) := by
  intro k
  obtain ⟨h1, h2⟩ := dyadicIndex_bounds h k
  have hs := side_mul_two_pow i
  have hsp := side_pos i
  simp only [cellCenter, PiLp.toLp_apply]
  have e1 : (τ k : ℝ) * side i ≤ x k := by
    have := mul_le_mul_of_nonneg_left h1 hsp.le
    rw [← mul_assoc, hs, one_mul] at this; linarith
  have e2 : x k < ((τ k : ℝ) + 1) * side i := by
    have := mul_lt_mul_of_pos_left h2 hsp
    rw [← mul_assoc, hs, one_mul] at this; linarith
  rw [abs_le]; constructor <;> nlinarith

/-- Nesting of the dyadic grid. -/
lemma dyadicIndex_nest {i j : ℕ} (hij : i ≤ j) {x x' : OneParticle d}
    (h : dyadicIndex j x = dyadicIndex j x') : dyadicIndex i x = dyadicIndex i x' := by
  have h1 := mem_subCells (d := d) hij (x := x)
  have h2 := mem_subCells (d := d) hij (x := x')
  rw [← h] at h2
  unfold subCells at h1 h2
  rw [Fintype.mem_piFinset] at h1 h2
  funext t
  have a1 := Finset.mem_Ico.1 (h1 t)
  have a2 := Finset.mem_Ico.1 (h2 t)
  set q : ℤ := 2 ^ (j - i)
  have hq : 0 < q := by positivity
  set τ := dyadicIndex i x t
  set τ' := dyadicIndex i x' t
  have l1 : τ ≤ τ' := by
    by_contra hc
    push Not at hc
    have : (τ' + 1) * q ≤ τ * q := Int.mul_le_mul_of_nonneg_right hc hq.le
    linarith [a1.1, a2.2]
  have l2 : τ' ≤ τ := by
    by_contra hc
    push Not at hc
    have : (τ + 1) * q ≤ τ' * q := Int.mul_le_mul_of_nonneg_right hc hq.le
    linarith [a1.2, a2.1]
  exact le_antisymm l1 l2

/-- The integer bound of the tile indices. -/
noncomputable def tileIdx (i : ℕ) (R : ℝ) : ℤ := ⌈R * (2 : ℝ) ^ i⌉ + 1

/-- The tiles with `|τ_k| ≤ ⌈R 2^i⌉ + 1`. -/
noncomputable def tileBox (d i : ℕ) (R : ℝ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-tileIdx i R) (tileIdx i R)

lemma dyadicIndex_mem_tileBox {i : ℕ} {R : ℝ} {x : OneParticle d} (hx : ∀ k, |x k| ≤ R) :
    dyadicIndex i x ∈ tileBox d i R := by
  rw [tileBox, Fintype.mem_piFinset]
  intro k
  rw [Finset.mem_Icc]
  have h2i : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  have hb := abs_le.1 (hx k)
  have hc := Int.le_ceil (R * (2 : ℝ) ^ i)
  have f1 := Int.floor_le ((2 : ℝ) ^ i * x k)
  have f2 := Int.lt_floor_add_one ((2 : ℝ) ^ i * x k)
  have m1 : (2 : ℝ) ^ i * x k ≤ R * (2 : ℝ) ^ i := by nlinarith
  have m2 : -(R * (2 : ℝ) ^ i) ≤ (2 : ℝ) ^ i * x k := by nlinarith
  simp only [dyadicIndex, tileIdx]
  constructor
  · have : (-(⌈R * (2 : ℝ) ^ i⌉ + 1 : ℤ) : ℝ) ≤ (⌊(2 : ℝ) ^ i * x k⌋ : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · have : ((⌊(2 : ℝ) ^ i * x k⌋ : ℤ) : ℝ) ≤ ((⌈R * (2 : ℝ) ^ i⌉ + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this

lemma tileIdx_le {i : ℕ} {R : ℝ} (hR : 0 ≤ R) : (tileIdx i R : ℝ) ≤ R * (2 : ℝ) ^ i + 2 := by
  unfold tileIdx
  have := Int.ceil_lt_add_one (R * (2 : ℝ) ^ i)
  push_cast; linarith

lemma tileIdx_nonneg {i : ℕ} {R : ℝ} (hR : 0 ≤ R) : 0 ≤ tileIdx i R := by
  unfold tileIdx
  have : 0 ≤ ⌈R * (2 : ℝ) ^ i⌉ := Int.ceil_nonneg (by positivity)
  omega

lemma card_tileBox_le {i : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    ((tileBox d i R).card : ℝ) ≤ ((2 * R + 5) / side i) ^ d := by
  rw [tileBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc, Nat.cast_pow]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d
  have h0 := tileIdx_nonneg (i := i) hR
  have hI := tileIdx_le (i := i) hR
  have e : ((tileIdx i R + 1 - -tileIdx i R).toNat : ℝ) = 2 * (tileIdx i R : ℝ) + 1 := by
    rw [show tileIdx i R + 1 - -tileIdx i R = 2 * tileIdx i R + 1 by ring]
    have : 0 ≤ 2 * tileIdx i R + 1 := by omega
    rw [show ((2 * tileIdx i R + 1).toNat : ℝ) = (((2 * tileIdx i R + 1).toNat : ℤ) : ℝ) by
      push_cast; rfl, Int.toNat_of_nonneg this]
    push_cast; ring
  rw [e, div_eq_mul_inv, side, inv_inv]
  have h2i : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
  nlinarith

lemma norm_cellCenter_le_of_mem {i : ℕ} {R : ℝ} (hR : 0 ≤ R) {τ : Fin d → ℤ}
    (hτ : τ ∈ tileBox d i R) : ‖cellCenter (d := d) i τ‖ ≤ Real.sqrt d * (R + 3) := by
  refine norm_le_sqrt_mul_of_abs_le (by linarith) fun k => ?_
  rw [tileBox, Fintype.mem_piFinset] at hτ
  have hk := Finset.mem_Icc.1 (hτ k)
  have hI := tileIdx_le (i := i) hR
  have hk1 : (-(tileIdx i R : ℝ)) ≤ τ k := by exact_mod_cast hk.1
  have hk2 : (τ k : ℝ) ≤ tileIdx i R := by exact_mod_cast hk.2
  simp only [cellCenter, PiLp.toLp_apply]
  have hs := side_mul_two_pow i
  have hsp := side_pos i
  have hs1 := side_le_one i
  rw [abs_mul, abs_of_pos hsp]
  have habs : |(τ k : ℝ) + 1 / 2| ≤ R * (2 : ℝ) ^ i + 5 / 2 := by
    rw [abs_le]; constructor <;> linarith
  calc side i * |(τ k : ℝ) + 1 / 2| ≤ side i * (R * (2 : ℝ) ^ i + 5 / 2) :=
        mul_le_mul_of_nonneg_left habs hsp.le
    _ = R * (side i * (2 : ℝ) ^ i) + 5 / 2 * side i := by ring
    _ ≤ R + 3 := by rw [hs]; linarith

/-! ### Bounded overlap -/

lemma card_near_tiles_le (i : ℕ) (T : Finset (Fin d → ℤ)) (x : OneParticle d)
    [DecidablePred fun τ : Fin d → ℤ => x ∈ closedCube (cellCenter i τ) (2 * side i)] :
    (T.filter fun τ => x ∈ closedCube (cellCenter i τ) (2 * side i)).card ≤ 5 ^ d := by
  classical
  set m : Fin d → ℤ := fun k => ⌈x k * (2 : ℝ) ^ i - 5 / 2⌉
  have hsub : (T.filter fun τ => x ∈ closedCube (cellCenter i τ) (2 * side i)) ⊆
      Fintype.piFinset fun k => Finset.Icc (m k) (m k + 4) := by
    intro τ hτ
    rw [Finset.mem_filter] at hτ
    rw [Fintype.mem_piFinset]
    intro k
    have hk := hτ.2 k
    simp only [cellCenter, PiLp.toLp_apply] at hk
    have hs := side_mul_two_pow i
    have hsp := side_pos i
    have h2i : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
    have hb := abs_le.1 hk
    -- `τ_k ∈ [x 2^i - 5/2, x 2^i + 3/2]`
    have e1 : x k * (2 : ℝ) ^ i - 5 / 2 ≤ τ k := by
      have := mul_le_mul_of_nonneg_right hb.2 h2i.le
      have e : (x k - side i * ((τ k : ℝ) + 1 / 2)) * (2 : ℝ) ^ i =
          x k * (2 : ℝ) ^ i - ((τ k : ℝ) + 1 / 2) * (side i * (2 : ℝ) ^ i) := by ring
      rw [e, hs, mul_assoc, hs] at this; linarith
    have e2 : (τ k : ℝ) ≤ x k * (2 : ℝ) ^ i + 3 / 2 := by
      have := mul_le_mul_of_nonneg_right hb.1 h2i.le
      have e : (x k - side i * ((τ k : ℝ) + 1 / 2)) * (2 : ℝ) ^ i =
          x k * (2 : ℝ) ^ i - ((τ k : ℝ) + 1 / 2) * (side i * (2 : ℝ) ^ i) := by ring
      rw [e, hs, neg_mul, mul_assoc, hs] at this; linarith
    rw [Finset.mem_Icc]
    constructor
    · exact Int.ceil_le.2 e1
    · have hc := Int.le_ceil (x k * (2 : ℝ) ^ i - 5 / 2)
      have : (τ k : ℝ) < (m k : ℝ) + 5 := by simp only [m]; linarith
      have : τ k < m k + 5 := by exact_mod_cast this
      omega
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, show ∀ k, m k + 4 + 1 - m k = 5 from fun k => by ring]
  simp

/-- **Bounded overlap** of the enlarged cubes: `∑_τ ∑_{k : x_k ∈ cube_τ} g_k ≤ 5^d ∑_k g_k`. -/
lemma sum_tiles_mobile_le (i : ℕ) (T : Finset (Fin d → ℤ)) (X : ParticleConfig d N)
    (g : Fin N → ℝ) (hg : ∀ k, 0 ≤ g k) :
    ∑ τ ∈ T, ∑ k ∈ mobileSet (cellCenter i τ) (2 * side i) X, g k ≤ 5 ^ d * ∑ k, g k := by
  classical
  have e1 : ∀ τ, ∑ k ∈ mobileSet (cellCenter i τ) (2 * side i) X, g k =
      ∑ k, if ParticlePosition X k ∈ closedCube (cellCenter i τ) (2 * side i) then g k else 0 := by
    intro τ
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k; simp [mem_mobileSet]
  simp_rw [e1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_near_tiles_le i T _) (hg k)

/-! ### The violation event of a tile -/

open Classical in
/-- `A_S`: some level-`j` cell inside the level-`i` tile `τ` holds more than `k(r)` labels. -/
def tileViol (K u : ℝ) (M N i j : ℕ) (τ : Fin d → ℤ) {n : ℕ} (X : ParticleConfig d n) : Prop :=
  ∃ κ' : Fin d → ℤ, bulkCap K u M N j <
    (Finset.univ.filter fun a => dyadicIndex j (ParticlePosition X a) = κ' ∧
      dyadicIndex i (ParticlePosition X a) = τ).card

lemma measurable_dyadicIndex' (j : ℕ) : Measurable fun x : OneParticle d => dyadicIndex j x := by
  refine measurable_pi_lambda _ fun k => ?_
  exact Int.measurable_floor.comp (measurable_const.mul
    ((by fun_prop : Continuous fun x : OneParticle d => x k).measurable))

lemma measurable_card_filter {α : Type*} [MeasurableSpace α] {p : Fin N → α → Prop}
    {_inst : ∀ a x, Decidable (p a x)} (hp : ∀ a, Measurable (p a)) :
    Measurable fun x => (Finset.univ.filter fun a => p a x).card := by
  have e : (fun x => (Finset.univ.filter fun a => p a x).card) =
      fun x => ∑ a : Fin N, if p a x then 1 else 0 := by
    funext x; rw [Finset.card_filter]
  rw [e]
  refine Finset.measurable_sum _ fun a _ => ?_
  exact Measurable.ite (hp a).setOf measurable_const measurable_const

lemma measurable_tileViol (K u : ℝ) (M N i j : ℕ) (τ : Fin d → ℤ) (n : ℕ) :
    Measurable (tileViol (d := d) K u M N i j τ (n := n)) := by
  classical
  unfold tileViol
  refine Measurable.exists fun κ' => ?_
  have hm := measurable_card_filter (α := ParticleConfig d n) (N := n)
    (p := fun a X => dyadicIndex j (ParticlePosition X a) = κ' ∧
      dyadicIndex i (ParticlePosition X a) = τ)
    (_inst := fun _ _ => Classical.propDecidable _) fun a =>
    (((measurable_dyadicIndex' j).comp (TagEuclid.measurable_particlePosition a)).eq_const κ').and
      (((measurable_dyadicIndex' i).comp (TagEuclid.measurable_particlePosition a)).eq_const τ)
  have h2 := measurableSet_setOfPred.1 (hm (t := Set.Ioi (bulkCap K u M N j))
    MeasurableSet.of_discrete)
  convert h2 using 4
  rw [Set.mem_Ioi]
  congr!

/-! ### Joint measurability of the permitted data -/

lemma measurable_mem_closedCube_joint {α : Type*} [MeasurableSpace α] {c : OneParticle d}
    {x : α → OneParticle d} {ρ : α → ℝ} (hx : Measurable x) (hρ : Measurable ρ) :
    Measurable fun p => x p ∈ closedCube c (ρ p) := by
  refine Measurable.forall fun k => ?_
  exact measurableSet_setOfPred.1 (measurableSet_le
    ((by fun_prop : Continuous fun z : OneParticle d => |z k - c k|).measurable.comp hx) hρ)

lemma measurable_mem_openSupCube_joint {α : Type*} [MeasurableSpace α] {c : OneParticle d}
    {x : α → OneParticle d} {ρ : α → ℝ} (hx : Measurable x) (hρ : Measurable ρ) :
    Measurable fun p => x p ∈ openSupCube c (ρ p) := by
  refine Measurable.forall fun k => ?_
  exact measurableSet_setOfPred.1 (measurableSet_lt
    ((by fun_prop : Continuous fun z : OneParticle d => |z k - c k|).measurable.comp hx) hρ)

lemma measurable_permitted_count (c : OneParticle d) (nmax : ℝ) :
    Measurable fun p : ℝ × ParticleConfig d N => ((mobileSet c (p.1 / 2) p.2).card : ℝ) ≤ nmax := by
  classical
  have hm0 : Measurable fun p : ℝ × ParticleConfig d N => (mobileSet c (p.1 / 2) p.2).card := by
    unfold mobileSet
    exact measurable_card_filter fun i => measurable_mem_closedCube_joint
      ((TagEuclid.measurable_particlePosition i).comp measurable_snd) (measurable_fst.div_const 2)
  exact measurableSet_setOfPred.1 (hm0 (t := {n : ℕ | (n : ℝ) ≤ nmax}) (MeasurableSet.of_discrete))

lemma measurable_permitted_near (c : OneParticle d) (ρU δ : ℝ) :
    Measurable fun p : ℝ × ParticleConfig d N => ∀ i, ParticlePosition p.2 i ∉ closedCube c (p.1 / 2) →
      ParticlePosition p.2 i ∈ closedCube c ρU →
        ParticlePosition p.2 i ∉ openSupCube c (p.1 / 2 + δ) := by
  have hX : ∀ i : Fin N, Measurable fun p : ℝ × ParticleConfig d N => ParticlePosition p.2 i :=
    fun i => (TagEuclid.measurable_particlePosition i).comp measurable_snd
  have hw : Measurable fun p : ℝ × ParticleConfig d N => p.1 / 2 := measurable_fst.div_const 2
  exact Measurable.forall fun i => (measurable_mem_closedCube_joint (hX i) hw).not.imp
    ((measurable_mem_closedCube_joint (hX i) measurable_const).imp
      (measurable_mem_openSupCube_joint (hX i) (hw.add measurable_const)).not)

lemma measurable_permitted_caps (K u : ℝ) (M N j : ℕ) (c : OneParticle d) :
    Measurable fun p : ℝ × ParticleConfig d N => ∀ j' < j, ∀ κ : Fin d → ℤ,
      (by classical exact (Finset.univ.filter fun i => ParticlePosition p.2 i ∉ closedCube c (p.1 / 2) ∧
        dyadicIndex j' (ParticlePosition p.2 i) = κ).card) ≤ bulkCap K u M N j' := by
  have hX : ∀ i : Fin N, Measurable fun p : ℝ × ParticleConfig d N => ParticlePosition p.2 i :=
    fun i => (TagEuclid.measurable_particlePosition i).comp measurable_snd
  have hw : Measurable fun p : ℝ × ParticleConfig d N => p.1 / 2 := measurable_fst.div_const 2
  refine Measurable.forall fun j' => Measurable.forall fun _ => Measurable.forall fun κ => ?_
  have hm := measurable_card_filter (α := ℝ × ParticleConfig d N) (N := N)
    (p := fun i p => ParticlePosition p.2 i ∉ closedCube c (p.1 / 2) ∧
      dyadicIndex j' (ParticlePosition p.2 i) = κ)
    (_inst := fun _ _ => Classical.propDecidable _) fun i =>
    (measurable_mem_closedCube_joint (hX i) hw).not.and
      (((measurable_dyadicIndex' j').comp (hX i)).eq_const κ)
  refine measurableSet_setOfPred.1 ?_
  convert hm (t := Set.Iic (bulkCap K u M N j')) MeasurableSet.of_discrete using 1
  ext p
  rw [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
  congr!

lemma measurableSet_permitted (K u : ℝ) (M N j : ℕ) (c : OneParticle d) (ρU δ nmax : ℝ) :
    MeasurableSet {p : ℝ × ParticleConfig d N |
      permitted K u M N j c (p.1 / 2) ρU δ nmax p.2} :=
  measurableSet_setOfPred.2 ((measurable_permitted_count c nmax).and
    ((measurable_permitted_near c ρU δ).and (measurable_permitted_caps K u M N j c)))

/-! ### The covering by violating tiles -/

/-- **`F(r) ∩ {A ≤ T}` is covered by the violations of the window tiles** (L3238–L3241,
L3308–L3309): a violating level-`j` cell lies in a level-`i` tile of `tileBox i (|W| + 1)`. -/
lemma exists_tileViol {u K a T : ℝ} {M N i j : ℕ} (hu : 0 ≤ u) (hK : 1 < K) (ha : 0 < a)
    (hN : 1 ≤ N) (hij : i ≤ j) {X : ParticleConfig d N}
    (hX : X ∈ microLevelEvent K u M N a T j) :
    ∃ τ ∈ tileBox d i (|winRad d u a T j| + 1), tileViol K u M N i j τ X := by
  classical
  obtain ⟨hA, ⟨κ', hκ'⟩, -⟩ := hX
  have hcand := centerWindow d u K a T M N j hu hK ha hN X κ' hA hκ'
  have hW : ‖cellCenter (d := d) j κ'‖ ≤ winRad d u a T j := by
    unfold cands at hcand
    exact (Finset.mem_filter.1 hcand).2
  have hpos : cellCount j κ' X ≠ 0 := by omega
  unfold cellCount at hpos
  obtain ⟨a₀, ha₀⟩ := Finset.card_ne_zero.1 hpos
  have ha₀' : dyadicIndex j (ParticlePosition X a₀) = κ' := (Finset.mem_filter.1 ha₀).2
  refine ⟨dyadicIndex i (ParticlePosition X a₀), dyadicIndex_mem_tileBox fun k => ?_, κ', ?_⟩
  · have h1 := mem_closedCube_cellCenter ha₀' k
    have h2 := abs_apply_le_norm (cellCenter (d := d) j κ') k
    have h3 := side_le_one j
    have h4 : |ParticlePosition X a₀ k| ≤ |ParticlePosition X a₀ k - cellCenter j κ' k| +
        |cellCenter (d := d) j κ' k| := by
      have := abs_add_le (ParticlePosition X a₀ k - cellCenter j κ' k) (cellCenter (d := d) j κ' k)
      simpa using this
    have h5 := le_abs_self (winRad d u a T j)
    linarith
  · refine lt_of_lt_of_le hκ' (le_of_eq ?_)
    unfold cellCount
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨h, dyadicIndex_nest hij (h.trans ha₀'.symm)⟩
    · exact fun h => h.1

end RieszPoincare.Providers.WholeMicroLevel
