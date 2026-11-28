import RieszPoincare.Providers.EuclidBulkCore.Basic
import RieszPoincare.Providers.TagEuclid.Marginal
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Algebra.Order.Chebyshev

/-!
# `eq:eu-weighted-grid` (E-19)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §4.3, L2443–L2466.

**Proof-route deviation.**  The source interpolates the array `(a_C)` multilinearly between cell
centers (`interp`), a Lipschitz but not `C^∞` function, and applies the one-body Poincaré
inequality of the family to it (E-10 point (b): the premise of the family covers only `C^∞`
tests).  Here we use instead a *smooth* partition-of-unity interpolant
`S a (x) = ∑_κ a_{clamp κ} ∏_k θ(2^L x_k - κ_k - 1/2)` with `θ(t) = S(t+1) - S(t)` (`S` the
smooth transition), supported in `[-1,1]`, so the premise applies directly.  Clamping the *indices*
to the cell box makes every local difference a single neighbour difference `a_{C'} - a_C`,
`C' ∼ C` (`cellNbr` is `ℓ^∞` adjacency), so no neighbour-mass comparison is needed and the
hypothesis `l R_N ≤ 1` is not used.  This avoids both `InterpolationBoundsStmt` and the
mollification limit.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.EuclidCondVar

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.EuclidBulkCore

/-! ### The smooth bump -/

/-- `θ(t) = S(t+1) - S(t)`: smooth, `[0,1]`-valued, supported in `[-1,1]`. -/
noncomputable def bump (t : ℝ) : ℝ := Real.smoothTransition (t + 1) - Real.smoothTransition t

lemma bump_nonneg (t : ℝ) : 0 ≤ bump t :=
  sub_nonneg.2 (Real.smoothTransition.monotone (by linarith))

lemma bump_le_one (t : ℝ) : bump t ≤ 1 := by
  unfold bump
  linarith [Real.smoothTransition.le_one (t + 1), Real.smoothTransition.nonneg t]

lemma bump_eq_zero_of_le {t : ℝ} (ht : t ≤ -1) : bump t = 0 := by
  unfold bump
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

lemma bump_eq_zero_of_ge {t : ℝ} (ht : 1 ≤ t) : bump t = 0 := by
  unfold bump
  rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le ht,
    sub_self]

lemma contDiff_bump : ContDiff ℝ ∞ bump :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff

lemma exists_lipschitz_bump : ∃ L : NNReal, LipschitzWith L bump := by
  have hcs : HasCompactSupport bump := by
    refine HasCompactSupport.intro (K := Set.Icc (-1 : ℝ) 1) isCompact_Icc fun t ht => ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · exact bump_eq_zero_of_le ht.le
    · exact bump_eq_zero_of_ge ht.le
  exact ContDiff.lipschitzWith_of_hasCompactSupport hcs contDiff_bump (by simp)

/-- Telescoping: `∑_{n<m} θ(τ - (A+n) - 1/2) = S(τ - A + 1/2) - S(τ - (A+m) + 1/2)`. -/
lemma sum_bump_range (τ : ℝ) (A : ℤ) (m : ℕ) :
    ∑ n ∈ Finset.range m, bump (τ - ((A + n : ℤ) : ℝ) - 1 / 2) =
      Real.smoothTransition (τ - A + 1 / 2) - Real.smoothTransition (τ - ((A + m : ℤ) : ℝ) + 1 / 2) := by
  set g : ℕ → ℝ := fun n => Real.smoothTransition (τ - ((A + n : ℤ) : ℝ) + 1 / 2) with hg
  have hterm : ∀ n : ℕ, bump (τ - ((A + n : ℤ) : ℝ) - 1 / 2) = g n - g (n + 1) := by
    intro n
    simp only [hg, bump]
    congr 2 <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun n _ => hterm n, Finset.sum_range_sub']
  simp only [hg]
  congr 2
  push_cast; ring

/-! ### Index sets -/

/-- Coordinate indices of the extended box: `-R 2^L - 1, …, R 2^L`. -/
noncomputable def coordIdx (R L : ℕ) : Finset ℤ :=
  (Finset.range (2 * R * 2 ^ L + 2)).image fun n : ℕ => (n : ℤ) + (-((R : ℤ) * 2 ^ L) - 1)

/-- The extended box (one layer of cells around `cellBox`). -/
noncomputable def extBox (d R L : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => coordIdx R L

/-- Clamping an index into `cellBox`. -/
noncomputable def clampIdx {d : ℕ} (R L : ℕ) (κ : Fin d → ℤ) : Fin d → ℤ :=
  fun k => max (-((R : ℤ) * 2 ^ L)) (min ((R : ℤ) * 2 ^ L - 1) (κ k))

/-- The `3^d` indices within `ℓ^∞` distance one of `c`. -/
noncomputable def nbhd {d : ℕ} (c : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun k => Finset.Icc (c k - 1) (c k + 1)

lemma card_nbhd {d : ℕ} (c : Fin d → ℤ) : ((nbhd c).card : ℝ) = 3 ^ d := by
  rw [nbhd, Fintype.card_piFinset]
  simp only [Int.card_Icc]
  have : ∀ k : Fin d, (c k + 1 + 1 - (c k - 1)).toNat = 3 := fun k => by omega
  simp [this]

/-- The one-coordinate weight `θ(2^L t - n - 1/2)`. -/
noncomputable def cw (L : ℕ) (n : ℤ) (t : ℝ) : ℝ := bump ((2 : ℝ) ^ L * t - n - 1 / 2)

/-- The weight `w_κ(y) = ∏_k θ(2^L y_k - κ_k - 1/2)`. -/
noncomputable def weight {d : ℕ} (L : ℕ) (κ : Fin d → ℤ) (y : OneParticle d) : ℝ :=
  ∏ k, cw L (κ k) (y k)

/-- The smooth interpolant `S a(y) = ∑_{κ ∈ ext} a_{clamp κ} w_κ(y)`. -/
noncomputable def smoothInterp {d : ℕ} (R L : ℕ) (a : (Fin d → ℤ) → ℝ) (y : OneParticle d) : ℝ :=
  ∑ κ ∈ extBox d R L, a (clampIdx R L κ) * weight L κ y

lemma weight_nonneg {d : ℕ} (L : ℕ) (κ : Fin d → ℤ) (y : OneParticle d) : 0 ≤ weight L κ y :=
  Finset.prod_nonneg fun _ _ => bump_nonneg _

lemma weight_le_one {d : ℕ} (L : ℕ) (κ : Fin d → ℤ) (y : OneParticle d) : weight L κ y ≤ 1 :=
  Finset.prod_le_one (fun _ _ => bump_nonneg _) fun _ _ => bump_le_one _

lemma contDiff_smoothInterp {d : ℕ} (R L : ℕ) (a : (Fin d → ℤ) → ℝ) :
    ContDiff ℝ ∞ (smoothInterp (d := d) R L a) := by
  unfold smoothInterp
  refine ContDiff.sum fun κ _ => contDiff_const.mul ?_
  unfold weight
  refine contDiff_prod fun k _ => ?_
  have hk : ContDiff ℝ ∞ (fun y : OneParticle d => y k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k : OneParticle d →L[ℝ] ℝ).contDiff
  unfold cw
  exact contDiff_bump.comp (((contDiff_const.mul hk).sub contDiff_const).sub contDiff_const)

/-- Partition of unity on `(-R,R)^d`. -/
lemma sum_weight_eq_one {d : ℕ} (R L : ℕ) {y : OneParticle d} (hy : y ∈ openCube d R) :
    ∑ κ ∈ extBox d R L, weight L κ y = 1 := by
  unfold extBox weight
  rw [show (∑ κ ∈ Fintype.piFinset (fun _ : Fin d => coordIdx R L), ∏ k, cw L (κ k) (y k)) =
      ∏ k, ∑ n ∈ coordIdx R L, cw L n (y k) from
    (Finset.prod_univ_sum (fun _ : Fin d => coordIdx R L) (fun k n => cw L n (y k))).symm]
  refine Finset.prod_eq_one fun k _ => ?_
  have hinj : Set.InjOn (fun n : ℕ => (n : ℤ) + (-((R : ℤ) * 2 ^ L) - 1))
      (Finset.range (2 * R * 2 ^ L + 2) : Set ℕ) := fun m _ n _ h => by
    simpa using h
  rw [coordIdx, Finset.sum_image hinj]
  have h := sum_bump_range ((2 : ℝ) ^ L * y k) (-((R : ℤ) * 2 ^ L) - 1) (2 * R * 2 ^ L + 2)
  have h' : ∑ n ∈ Finset.range (2 * R * 2 ^ L + 2),
      cw L ((n : ℤ) + (-((R : ℤ) * 2 ^ L) - 1)) (y k) =
      ∑ n ∈ Finset.range (2 * R * 2 ^ L + 2),
        bump ((2 : ℝ) ^ L * y k - ((-((R : ℤ) * 2 ^ L) - 1 + n : ℤ) : ℝ) - 1 / 2) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold cw; congr 1; push_cast; ring
  rw [h', h]
  have hyk := hy k
  rw [abs_lt] at hyk
  have h2 : (0 : ℝ) < 2 ^ L := by positivity
  have hlo : -((R : ℝ) * 2 ^ L) < (2 : ℝ) ^ L * y k := by nlinarith [hyk.1]
  have hhi : (2 : ℝ) ^ L * y k < (R : ℝ) * 2 ^ L := by nlinarith [hyk.2]
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.zero_of_nonpos]
  · norm_num
  · push_cast; linarith
  · push_cast; linarith

/-! ### Local structure near a point -/

lemma isOpen_openCube' {d : ℕ} (R : ℝ) : IsOpen (openCube d R) := by
  have : openCube d R = ⋂ k, (fun x : OneParticle d => x k) ⁻¹' Set.Ioo (-R) R := by
    ext x; simp [openCube, abs_lt]
  rw [this]
  exact isOpen_iInter_of_finite fun k =>
    isOpen_Ioo.preimage ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _))

/-- `y` is "near" the cell `c` in every coordinate. -/
def NearCell {d : ℕ} (L : ℕ) (c : Fin d → ℤ) (y : OneParticle d) : Prop :=
  ∀ k, (c k : ℝ) - 1 / 2 < (2 : ℝ) ^ L * y k ∧ (2 : ℝ) ^ L * y k < c k + 3 / 2

lemma weight_eq_zero_of_not_mem {d : ℕ} (L : ℕ) {c κ : Fin d → ℤ} {y : OneParticle d}
    (hy : NearCell L c y) (hκ : κ ∉ nbhd c) : weight L κ y = 0 := by
  unfold nbhd at hκ
  rw [Fintype.mem_piFinset, not_forall] at hκ
  obtain ⟨k, hk⟩ := hκ
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  unfold cw
  obtain ⟨h1, h2⟩ := hy k
  rcases hk with hk | hk
  · have : (κ k : ℝ) ≤ c k - 2 := by
      have : κ k ≤ c k - 2 := by omega
      exact_mod_cast this
    exact bump_eq_zero_of_ge (by linarith)
  · have : (c k : ℝ) + 2 ≤ κ k := by
      have : c k + 2 ≤ κ k := by omega
      exact_mod_cast this
    exact bump_eq_zero_of_le (by linarith)

lemma nearCell_self {d : ℕ} (L : ℕ) (x : OneParticle d) : NearCell L (dyadicIndex L x) x := by
  intro k
  have h1 := Int.floor_le ((2 : ℝ) ^ L * x k)
  have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ L * x k)
  simp only [dyadicIndex]
  constructor <;> linarith

lemma nearCell_of_dist {d : ℕ} (L : ℕ) (x y : OneParticle d)
    (hxy : ‖y - x‖ < ((2 : ℝ) ^ L)⁻¹ / 2) : NearCell L (dyadicIndex L x) y := by
  intro k
  have h2 : (0 : ℝ) < 2 ^ L := by positivity
  have hk : |y k - x k| < ((2 : ℝ) ^ L)⁻¹ / 2 := by
    have := PiLp.norm_apply_le (y - x) k
    rw [Real.norm_eq_abs] at this
    simp only [PiLp.sub_apply] at this
    linarith
  rw [abs_lt] at hk
  have e : (2 : ℝ) ^ L * ((2 : ℝ) ^ L)⁻¹ = 1 := mul_inv_cancel₀ h2.ne'
  have hk1 : (2 : ℝ) ^ L * x k - 1 / 2 < (2 : ℝ) ^ L * y k := by nlinarith [hk.1]
  have hk2 : (2 : ℝ) ^ L * y k < (2 : ℝ) ^ L * x k + 1 / 2 := by nlinarith [hk.2]
  have h1 := Int.floor_le ((2 : ℝ) ^ L * x k)
  have h3 := Int.lt_floor_add_one ((2 : ℝ) ^ L * x k)
  simp only [dyadicIndex]
  constructor <;> linarith

lemma clampIdx_mem {d : ℕ} {R L : ℕ} {c κ : Fin d → ℤ} (hc : c ∈ cellBox d R L)
    (hκ : κ ∈ nbhd c) :
    clampIdx R L κ ∈ cellBox d R L ∧ (clampIdx R L κ = c ∨ cellNbr c (clampIdx R L κ)) := by
  unfold cellBox at hc ⊢
  unfold nbhd at hκ
  rw [Fintype.mem_piFinset] at hc hκ
  have hc' : ∀ k, -((R : ℤ) * 2 ^ L) ≤ c k ∧ c k < (R : ℤ) * 2 ^ L := fun k => by
    simpa using hc k
  have hκ' : ∀ k, c k - 1 ≤ κ k ∧ κ k ≤ c k + 1 := fun k => by simpa using hκ k
  refine ⟨Fintype.mem_piFinset.2 fun k => ?_, ?_⟩
  · have := hc' k
    simp only [clampIdx, Finset.mem_Ico]
    omega
  · by_cases h : clampIdx R L κ = c
    · exact Or.inl h
    · refine Or.inr ⟨Ne.symm h, fun k => ?_⟩
      have := hc' k
      have := hκ' k
      rw [abs_le]
      simp only [clampIdx]
      omega

/-- The neighbour sum `T_c = ∑_{c' ∼ c} (a_c - a_{c'})²`. -/
noncomputable def nbrSum {d : ℕ} (R L : ℕ) (a : (Fin d → ℤ) → ℝ) (c : Fin d → ℤ) : ℝ :=
  ∑ κ' ∈ (cellBox d R L).filter (cellNbr c), (a c - a κ') ^ 2

lemma nbrSum_nonneg {d : ℕ} (R L : ℕ) (a : (Fin d → ℤ) → ℝ) (c : Fin d → ℤ) :
    0 ≤ nbrSum R L a c :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sq_clamp_le_nbrSum {d : ℕ} {R L : ℕ} (a : (Fin d → ℤ) → ℝ) {c κ : Fin d → ℤ}
    (hc : c ∈ cellBox d R L) (hκ : κ ∈ nbhd c) :
    (a (clampIdx R L κ) - a c) ^ 2 ≤ nbrSum R L a c := by
  obtain ⟨hm, h | h⟩ := clampIdx_mem hc hκ
  · rw [h, sub_self]; simpa using nbrSum_nonneg R L a c
  · have := Finset.single_le_sum (f := fun κ' => (a c - a κ') ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_filter.2 ⟨hm, h⟩)
    rw [nbrSum]
    calc (a (clampIdx R L κ) - a c) ^ 2 = (a c - a (clampIdx R L κ)) ^ 2 := by ring
      _ ≤ _ := this

lemma sum_nbhd_sq_le {d : ℕ} {R L : ℕ} (a : (Fin d → ℤ) → ℝ) {c : Fin d → ℤ}
    (hc : c ∈ cellBox d R L) :
    (∑ κ ∈ nbhd c, |a (clampIdx R L κ) - a c|) ^ 2 ≤ (9 : ℝ) ^ d * nbrSum R L a c := by
  refine (sq_sum_le_card_mul_sum_sq).trans ?_
  rw [card_nbhd]
  have : ∑ κ ∈ nbhd c, |a (clampIdx R L κ) - a c| ^ 2 ≤ ∑ _κ ∈ nbhd c, nbrSum R L a c :=
    Finset.sum_le_sum fun κ hκ => by rw [sq_abs]; exact sq_clamp_le_nbrSum a hc hκ
  rw [Finset.sum_const, nsmul_eq_mul, card_nbhd] at this
  calc (3 : ℝ) ^ d * ∑ κ ∈ nbhd c, |a (clampIdx R L κ) - a c| ^ 2
      ≤ 3 ^ d * (3 ^ d * nbrSum R L a c) := by gcongr
    _ = (9 : ℝ) ^ d * nbrSum R L a c := by rw [← mul_assoc, ← mul_pow]; norm_num

/-- Bounding a sum over `ext` of terms vanishing off `nbhd c`. -/
lemma sum_ext_le {d : ℕ} {R L : ℕ} {c : Fin d → ℤ} (F G : (Fin d → ℤ) → ℝ)
    (hG : ∀ κ, 0 ≤ G κ) (hF : ∀ κ, κ ∉ nbhd c → F κ = 0) (hFG : ∀ κ, |F κ| ≤ G κ) :
    |∑ κ ∈ extBox d R L, F κ| ≤ ∑ κ ∈ nbhd c, G κ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ κ ∈ extBox d R L, |F κ| ≤ if κ ∈ nbhd c then G κ else 0 := fun κ _ => by
    split_ifs with h
    · exact hFG κ
    · rw [hF κ h, abs_zero]
  refine (Finset.sum_le_sum this).trans ?_
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun κ hκ => (Finset.mem_filter.1 hκ).2)
    fun κ _ _ => hG κ

/-- Representation `S a(y) - a_c = ∑ (a_{clamp κ} - a_c) w_κ(y)` on the cube. -/
lemma smoothInterp_sub {d : ℕ} (R L : ℕ) (a : (Fin d → ℤ) → ℝ) (c : Fin d → ℤ)
    {y : OneParticle d} (hy : y ∈ openCube d R) :
    smoothInterp R L a y - a c =
      ∑ κ ∈ extBox d R L, (a (clampIdx R L κ) - a c) * weight L κ y := by
  have h1 := sum_weight_eq_one (d := d) R L hy
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, mul_one, smoothInterp]

/-- Pointwise value bound: for `x ∈ C_c`, `(S a(x) - a_c)² ≤ 9^d T_c`. -/
lemma sq_smoothInterp_sub_le {d : ℕ} (R L : ℕ) (a : (Fin d → ℤ) → ℝ) {x : OneParticle d}
    (hx : x ∈ openCube d R) :
    (smoothInterp R L a x - a (dyadicIndex L x)) ^ 2 ≤
      (9 : ℝ) ^ d * nbrSum R L a (dyadicIndex L x) := by
  set c := dyadicIndex L x
  have hc : c ∈ cellBox d R L := dyadicIndex_mem_cellBox L hx
  rw [smoothInterp_sub R L a c hx]
  have hb : |∑ κ ∈ extBox d R L, (a (clampIdx R L κ) - a c) * weight L κ x| ≤
      ∑ κ ∈ nbhd c, |a (clampIdx R L κ) - a c| := by
    refine sum_ext_le _ _ (fun _ => abs_nonneg _) (fun κ hκ => ?_) fun κ => ?_
    · rw [weight_eq_zero_of_not_mem L (nearCell_self L x) hκ, mul_zero]
    · rw [abs_mul, abs_of_nonneg (weight_nonneg L κ x)]
      exact mul_le_of_le_one_right (abs_nonneg _) (weight_le_one L κ x)
  calc _ = |∑ κ ∈ extBox d R L, (a (clampIdx R L κ) - a c) * weight L κ x| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ κ ∈ nbhd c, |a (clampIdx R L κ) - a c|) ^ 2 := by gcongr
    _ ≤ _ := sum_nbhd_sq_le a hc

lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (u v : ι → ℝ) (hu0 : ∀ i, 0 ≤ u i)
    (hu1 : ∀ i, u i ≤ 1) (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∀ i, v i ≤ 1) :
    |∏ i ∈ s, u i - ∏ i ∈ s, v i| ≤ ∑ i ∈ s, |u i - v i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hP0 : 0 ≤ ∏ i ∈ s, v i := Finset.prod_nonneg fun i _ => hv0 i
    have hP1 : ∏ i ∈ s, v i ≤ 1 := Finset.prod_le_one (fun i _ => hv0 i) fun i _ => hv1 i
    have e : u j * ∏ i ∈ s, u i - v j * ∏ i ∈ s, v i =
        u j * (∏ i ∈ s, u i - ∏ i ∈ s, v i) + (u j - v j) * ∏ i ∈ s, v i := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hu0 j), abs_of_nonneg hP0]
    have h1 : u j * |∏ i ∈ s, u i - ∏ i ∈ s, v i| ≤ ∑ i ∈ s, |u i - v i| :=
      (mul_le_of_le_one_left (abs_nonneg _) (hu1 j)).trans ih
    have h2 : |u j - v j| * ∏ i ∈ s, v i ≤ |u j - v j| :=
      mul_le_of_le_one_right (abs_nonneg _) hP1
    linarith

lemma abs_weight_sub_le {d : ℕ} (L : ℕ) {Lθ : NNReal} (hL : LipschitzWith Lθ bump)
    (κ : Fin d → ℤ) (x y : OneParticle d) :
    |weight L κ y - weight L κ x| ≤ (Lθ * 2 ^ L * d) * ‖y - x‖ := by
  unfold weight
  refine (abs_prod_sub_prod_le _ _ _ (fun _ => bump_nonneg _) (fun _ => bump_le_one _)
    (fun _ => bump_nonneg _) (fun _ => bump_le_one _)).trans ?_
  have hk : ∀ k, |cw L (κ k) (y k) - cw L (κ k) (x k)| ≤ Lθ * 2 ^ L * ‖y - x‖ := by
    intro k
    have h := hL.dist_le_mul ((2 : ℝ) ^ L * y k - κ k - 1 / 2) ((2 : ℝ) ^ L * x k - κ k - 1 / 2)
    rw [Real.dist_eq, Real.dist_eq] at h
    unfold cw
    refine h.trans ?_
    have e : (2 : ℝ) ^ L * y k - κ k - 1 / 2 - ((2 : ℝ) ^ L * x k - κ k - 1 / 2) =
        (2 : ℝ) ^ L * (y - x) k := by simp only [PiLp.sub_apply]; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ L), mul_assoc]
    gcongr
    have := PiLp.norm_apply_le (y - x) k
    rwa [Real.norm_eq_abs] at this
  calc ∑ k, |cw L (κ k) (y k) - cw L (κ k) (x k)| ≤ ∑ _k : Fin d, (Lθ * 2 ^ L * ‖y - x‖ : ℝ) :=
        Finset.sum_le_sum fun k _ => hk k
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma norm_gradient_eq' {d : ℕ} (f : OneParticle d → ℝ) (x : OneParticle d) :
    ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

/-- Pointwise gradient bound: for `x ∈ C_c`, `|∇S a(x)|² ≤ (Lθ d)² 9^d 4^L T_c`. -/
lemma sq_norm_gradient_le {d : ℕ} (R L : ℕ) (a : (Fin d → ℤ) → ℝ) {Lθ : NNReal}
    (hL : LipschitzWith Lθ bump) {x : OneParticle d} (hx : x ∈ openCube d R) :
    ‖gradient (smoothInterp R L a) x‖ ^ 2 ≤
      ((Lθ : ℝ) * d) ^ 2 * 9 ^ d * ((2 : ℝ) ^ L) ^ 2 * nbrSum R L a (dyadicIndex L x) := by
  set c := dyadicIndex L x
  have hc : c ∈ cellBox d R L := dyadicIndex_mem_cellBox L hx
  set B : ℝ := (Lθ * 2 ^ L * d) with hB
  have hB0 : 0 ≤ B := by positivity
  set Kx : ℝ := B * ∑ κ ∈ nbhd c, |a (clampIdx R L κ) - a c| with hKx
  have hKx0 : 0 ≤ Kx := mul_nonneg hB0 (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hlip : ∀ᶠ y in 𝓝 x,
      ‖smoothInterp R L a y - smoothInterp R L a x‖ ≤ Kx * ‖y - x‖ := by
    have hopen : IsOpen (openCube d (R : ℝ)) := isOpen_openCube' (d := d) (R : ℝ)
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ L)⁻¹ / 2 := by positivity
    filter_upwards [hopen.mem_nhds hx, Metric.ball_mem_nhds x hpos] with y hy hyb
    rw [Metric.mem_ball, dist_eq_norm] at hyb
    have hnear := nearCell_of_dist L x y hyb
    have e : smoothInterp R L a y - smoothInterp R L a x =
        ∑ κ ∈ extBox d R L, (a (clampIdx R L κ) - a c) * (weight L κ y - weight L κ x) := by
      have h1 := smoothInterp_sub R L a c hy
      have h2 := smoothInterp_sub R L a c hx
      rw [show smoothInterp R L a y - smoothInterp R L a x =
        (smoothInterp R L a y - a c) - (smoothInterp R L a x - a c) by ring, h1, h2,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun κ _ => by ring
    rw [Real.norm_eq_abs, e, hKx, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine sum_ext_le _ _ (fun _ => by positivity) (fun κ hκ => ?_) fun κ => ?_
    · rw [weight_eq_zero_of_not_mem L hnear hκ, weight_eq_zero_of_not_mem L (nearCell_self L x) hκ,
        sub_self, mul_zero]
    · rw [abs_mul]
      calc |a (clampIdx R L κ) - a c| * |weight L κ y - weight L κ x|
          ≤ |a (clampIdx R L κ) - a c| * (B * ‖y - x‖) :=
            mul_le_mul_of_nonneg_left (abs_weight_sub_le L hL κ x y) (abs_nonneg _)
        _ = B * (|a (clampIdx R L κ) - a c| * ‖y - x‖) := by ring
  have hder : ‖fderiv ℝ (smoothInterp R L a) x‖ ≤ Kx := norm_fderiv_le_of_lip' ℝ hKx0 hlip
  rw [norm_gradient_eq']
  calc ‖fderiv ℝ (smoothInterp R L a) x‖ ^ 2 ≤ Kx ^ 2 := by gcongr
    _ = B ^ 2 * (∑ κ ∈ nbhd c, |a (clampIdx R L κ) - a c|) ^ 2 := by rw [hKx, mul_pow]
    _ ≤ B ^ 2 * ((9 : ℝ) ^ d * nbrSum R L a c) := by gcongr; exact sum_nbhd_sq_le a hc
    _ = _ := by rw [hB]; ring

/-! ### Step functions on the grid -/

/-- `∑_κ 1_{C_κ}(x) F_κ`. -/
noncomputable def stepF {d : ℕ} (R L : ℕ) (F : (Fin d → ℤ) → ℝ) (x : OneParticle d) : ℝ :=
  ∑ κ ∈ cellBox d R L, (dyadicCell d L κ).indicator (fun _ => F κ) x

lemma stepF_eq {d : ℕ} (R L : ℕ) (F : (Fin d → ℤ) → ℝ) {x : OneParticle d}
    (hx : x ∈ openCube d R) : stepF R L F x = F (dyadicIndex L x) := by
  unfold stepF
  rw [Finset.sum_eq_single (dyadicIndex L x)]
  · exact Set.indicator_of_mem (show x ∈ dyadicCell d L (dyadicIndex L x) from rfl) _
  · intro κ _ hκ
    exact Set.indicator_of_notMem (fun h => hκ h.symm) _
  · intro h; exact absurd (dyadicIndex_mem_cellBox L hx) h

lemma integrable_stepF {d : ℕ} (R L : ℕ) (F : (Fin d → ℤ) → ℝ) (μ : Measure (OneParticle d))
    [IsFiniteMeasure μ] : Integrable (stepF R L F) μ := by
  unfold stepF
  exact integrable_finsetSum _ fun κ _ =>
    (integrable_const (F κ)).indicator (measurableSet_dyadicCell d L κ)

lemma integral_stepF {d : ℕ} (R L : ℕ) (F : (Fin d → ℤ) → ℝ) (μ : Measure (OneParticle d))
    [IsFiniteMeasure μ] :
    ∫ x, stepF R L F x ∂μ = ∑ κ ∈ cellBox d R L, μ.real (dyadicCell d L κ) * F κ := by
  unfold stepF
  rw [integral_finsetSum _ fun κ _ =>
    (integrable_const (F κ)).indicator (measurableSet_dyadicCell d L κ)]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [integral_indicator_const _ (measurableSet_dyadicCell d L κ), smul_eq_mul]

/-! ### The weighted grid inequality -/

lemma bulkRadius_ge_one (N : ℕ) : (1 : ℝ) ≤ bulkRadius N := by
  unfold bulkRadius; push_cast
  linarith [Nat.cast_nonneg (α := ℝ) ⌈Real.log ((N : ℝ) + 2) ^ 2⌉₊]

lemma refLaw_openCube_ne_zero {d : ℕ} {𝒬 : Set (OneParticle d → ℝ)} {qh Cg CP m : ℝ}
    (hm : 0 < m) (hF : BulkReferenceFamily d 𝒬 qh Cg CP m) {q : OneParticle d → ℝ} (hq : q ∈ 𝒬)
    (N : ℕ) : refLaw q (openCube d (bulkRadius N)) ≠ 0 := by
  have h1 : m ≤ (refLaw q).real (openCube d 1) := hF.2.2.2.2.2 q hq
  have hsub : openCube d 1 ⊆ openCube d (bulkRadius N) :=
    fun x hx k => (hx k).trans_le (bulkRadius_ge_one N)
  intro h0
  have : (refLaw q).real (openCube d 1) = 0 := by
    rw [measureReal_def, measure_mono_null hsub h0, ENNReal.toReal_zero]
  linarith

lemma isProbability_bulkSigma {d : ℕ} {𝒬 : Set (OneParticle d → ℝ)} {qh Cg CP m : ℝ}
    (hm : 0 < m) (hF : BulkReferenceFamily d 𝒬 qh Cg CP m) {q : OneParticle d → ℝ} (hq : q ∈ 𝒬)
    (N : ℕ) : IsProbabilityMeasure (bulkSigma d N q) := by
  obtain ⟨hq0, hq1, -⟩ := hF.1 q hq
  have := RieszPoincare.Providers.TagEuclid.referenceLaw_isProbability q (fun x => (hq0 x).le) hq1
  unfold bulkSigma
  exact cond_isProbabilityMeasure (refLaw_openCube_ne_zero hm hF hq N)

lemma ae_bulkSigma_mem {d : ℕ} (N : ℕ) (q : OneParticle d → ℝ) :
    ∀ᵐ x ∂bulkSigma d N q, x ∈ openCube d (bulkRadius N) :=
  ae_cond_mem (measurableSet_openCube _)

/-- The weighted grid inequality for every level `L` (the source's `l R_N ≤ 1` is not needed on
this route). -/
theorem weightedGrid_all (d : ℕ) (s b u : ℝ) (𝒬 : Set (OneParticle d → ℝ)) (qh Cg CP m : ℝ)
    (hset : BulkSetting d s b u 𝒬 qh Cg CP m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N L : ℕ, ∀ q ∈ 𝒬, ∀ a : (Fin d → ℤ) → ℝ,
      ∑ κ ∈ cellBox d (bulkRadius N) L, (bulkSigma d N q).real (dyadicCell d L κ) *
          (a κ - ∑ κ' ∈ cellBox d (bulkRadius N) L,
            (bulkSigma d N q).real (dyadicCell d L κ') * a κ') ^ 2 ≤
        C * (side L)⁻¹ ^ 2 * ∑ κ ∈ cellBox d (bulkRadius N) L,
          ∑ κ' ∈ (cellBox d (bulkRadius N) L).filter (cellNbr κ),
            (bulkSigma d N q).real (dyadicCell d L κ) * (a κ - a κ') ^ 2 := by
  obtain ⟨_hd, _hs, _hsd, _hb, _hsu, _hud, hm, hF⟩ := hset
  obtain ⟨Lθ, hL⟩ := exists_lipschitz_bump
  set KK : ℝ := ((Lθ : ℝ) * d) ^ 2 * 9 ^ d with hKK
  have hKK0 : 0 ≤ KK := by positivity
  refine ⟨2 * 9 ^ d + 2 * max CP 0 * KK, by positivity, ?_⟩
  intro N L q hq a
  have hσ := isProbability_bulkSigma hm hF hq N
  set σ := bulkSigma d N q with hσdef
  set R := bulkRadius N with hRdef
  set h := smoothInterp (d := d) R L a with hhdef
  set p : (Fin d → ℤ) → ℝ := fun κ => σ.real (dyadicCell d L κ) with hpdef
  set T := nbrSum (d := d) R L a with hTdef
  set S := ∑ κ ∈ cellBox d R L, p κ * T κ with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun κ _ =>
    mul_nonneg measureReal_nonneg (nbrSum_nonneg R L a κ)
  have hae := ae_bulkSigma_mem (d := d) N q
  -- `∑ p = 1`
  have hp1 : ∑ κ ∈ cellBox d R L, p κ = 1 := by
    have h1 := integral_stepF (d := d) R L (fun _ => (1 : ℝ)) σ
    have h2 : ∫ x, stepF R L (fun _ => (1 : ℝ)) x ∂σ = ∫ _x, (1 : ℝ) ∂σ :=
      integral_congr_ae (hae.mono fun x hx => stepF_eq R L _ hx)
    rw [h2, integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    simpa using h1.symm
  -- `h` is bounded and continuous
  have hcont : Continuous h := (contDiff_smoothInterp R L a).continuous
  set Bh : ℝ := ∑ κ ∈ extBox d R L, |a (clampIdx R L κ)| with hBh
  have hbound : ∀ y, |h y| ≤ Bh := fun y => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun κ _ => ?_)
    rw [abs_mul, abs_of_nonneg (weight_nonneg L κ y)]
    exact mul_le_of_le_one_right (abs_nonneg _) (weight_le_one L κ y)
  set mh := ∫ x, h x ∂σ with hmh
  have hint2 : Integrable (fun x => (h x - mh) ^ 2) σ := by
    refine Integrable.of_bound ((hcont.sub continuous_const).pow 2).aestronglyMeasurable
      ((Bh + |mh|) ^ 2) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    have : |h y - mh| ≤ Bh + |mh| := (abs_sub _ _).trans (by linarith [hbound y])
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  -- step 1: best constant
  set abar := ∑ κ ∈ cellBox d R L, p κ * a κ with habar
  have hstep1 : ∑ κ ∈ cellBox d R L, p κ * (a κ - abar) ^ 2 ≤
      ∑ κ ∈ cellBox d R L, p κ * (a κ - mh) ^ 2 := by
    have e1 : ∀ κ, p κ * (a κ - mh) ^ 2 = p κ * (a κ - abar) ^ 2 +
        (2 * (abar - mh)) * (p κ * a κ - abar * p κ) + (abar - mh) ^ 2 * p κ := fun κ => by ring
    rw [Finset.sum_congr rfl fun κ _ => e1 κ, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1, ← habar]
    nlinarith [sq_nonneg (abar - mh)]
  -- step 2: compare with the interpolant
  have hstep2 : ∑ κ ∈ cellBox d R L, p κ * (a κ - mh) ^ 2 ≤
      2 * 9 ^ d * S + 2 * Var[h; σ] := by
    rw [← integral_stepF (d := d) R L (fun κ => (a κ - mh) ^ 2) σ,
      variance_eq_integral hcont.measurable.aemeasurable, hSdef,
      ← integral_stepF (d := d) R L T σ, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_stepF R L T σ).const_mul _) (hint2.const_mul _)]
    refine integral_mono_ae (integrable_stepF R L _ σ)
      (((integrable_stepF R L T σ).const_mul _).add (hint2.const_mul _)) ?_
    filter_upwards [hae] with x hx
    rw [stepF_eq R L _ hx, stepF_eq R L _ hx]
    have h1 := sq_smoothInterp_sub_le R L a hx
    have h2 : (a (dyadicIndex L x) - mh) ^ 2 ≤
        2 * (h x - a (dyadicIndex L x)) ^ 2 + 2 * (h x - mh) ^ 2 := by
      nlinarith [sq_nonneg (a (dyadicIndex L x) - 2 * h x + mh)]
    show _ ≤ 2 * 9 ^ d * T (dyadicIndex L x) + 2 * (h x - ∫ y, h y ∂σ) ^ 2
    rw [← hmh]
    nlinarith
  -- step 3: the family Poincaré inequality
  have hP : Var[h; σ] ≤ CP * ∫ x, ‖gradient h x‖ ^ 2 ∂σ :=
    hF.2.2.2.2.1 q hq (R : ℝ) (bulkRadius_ge_one N) h (contDiff_smoothInterp R L a)
  have hG : ∫ x, ‖gradient h x‖ ^ 2 ∂σ ≤ KK * ((2 : ℝ) ^ L) ^ 2 * S := by
    rw [hSdef, ← integral_stepF (d := d) R L T σ, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
      ((integrable_stepF R L T σ).const_mul _) ?_
    filter_upwards [hae] with x hx
    rw [stepF_eq R L _ hx]
    have := sq_norm_gradient_le R L a hL hx
    rw [hKK]
    calc _ ≤ _ := this
      _ = _ := by ring
  have hE0 : 0 ≤ ∫ x, ‖gradient h x‖ ^ 2 ∂σ := integral_nonneg fun x => sq_nonneg _
  have hVar : Var[h; σ] ≤ max CP 0 * (KK * ((2 : ℝ) ^ L) ^ 2 * S) :=
    hP.trans ((mul_le_mul_of_nonneg_right (le_max_left CP 0) hE0).trans
      (mul_le_mul_of_nonneg_left hG (le_max_right CP 0)))
  -- assemble
  have hRHS : ∑ κ ∈ cellBox d R L, ∑ κ' ∈ (cellBox d R L).filter (cellNbr κ),
      σ.real (dyadicCell d L κ) * (a κ - a κ') ^ 2 = S := by
    rw [hSdef]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [hTdef, nbrSum, Finset.mul_sum]
  have hside : (side L)⁻¹ = (2 : ℝ) ^ L := by rw [side, inv_inv]
  rw [hRHS, hside]
  have h4 : (1 : ℝ) ≤ ((2 : ℝ) ^ L) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hmax : 0 ≤ max CP 0 := le_max_right CP 0
  calc ∑ κ ∈ cellBox d R L, p κ * (a κ - abar) ^ 2
      ≤ 2 * 9 ^ d * S + 2 * (max CP 0 * (KK * ((2 : ℝ) ^ L) ^ 2 * S)) := by
        linarith [hstep1, hstep2, hVar]
    _ ≤ (2 * 9 ^ d + 2 * max CP 0 * KK) * ((2 : ℝ) ^ L) ^ 2 * S := by
        have : 2 * 9 ^ d * S ≤ 2 * 9 ^ d * (((2 : ℝ) ^ L) ^ 2 * S) := by
          have : S ≤ ((2 : ℝ) ^ L) ^ 2 * S := le_mul_of_one_le_left hS0 h4
          gcongr
        nlinarith

/-- **`eq:eu-weighted-grid`** (L2461–L2466), via the smooth interpolant (route deviation). -/
theorem weightedGrid : WeightedGridStmt := by
  intro d s b _B u 𝒬 qh Cg CP m hset
  obtain ⟨C, hC, h⟩ := weightedGrid_all d s b u 𝒬 qh Cg CP m hset
  exact ⟨C, hC, fun N L _ q hq a => h N L q hq a⟩

end RieszPoincare.Providers.EuclidCondVar
