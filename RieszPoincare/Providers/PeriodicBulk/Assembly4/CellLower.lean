module

/-
The lower cell mass of `prop:periodic-bulk#cell-mass-bounds` (App. A, L4768–L4778):

> For admissible `Y`, take a periodic grid of mesh `l = h_N/D_1` ... Each cell `C` satisfies
> `c_{K,M} l^d ≤ ν_Y(C) ≤ D₀ l^d`. For the lower bound, the average of `U_Y` on `C` is bounded.
> The at most `m_*` sites within `h_N` of its center each contribute `O(a(1 + l^{-s})) = O(1)`
> ... The other sites contribute `O(1)` in total by `eq:periodic-bulk-field` ... Apply Jensen,
> `q ≥ q₋` and `Z_Y ≤ 1`.

INTERNAL PROVIDER STATEMENTS (no frozen counterpart). Encoding: `h_N = 2^{-J}`, `D_1 = 2^m`
(`m ≥ 1`), so the grid of mesh `l = 2^{-(J+m)}` is the dyadic grid of level `J + m` and a cell is
`torusIdx d (J+m) ⁻¹' {torusIdx d (J+m) x₀}`; `|z - y|` is the sup-norm of `𝕋^d`. The exterior of
tag `i` (`N = n + 1`) is `fun l => X (i.succAbove l)`, its admissibility is `torusAdm` of that
`n`-point family (denominator `N`, L4361).

PROOF-ROUTE DEVIATION (no cell average / Jensen): instead of bounding `⨍_C U_Y`, we remove from
`C` the sup-balls of radius `ρ = l/(2(2m_*+1))` about the `≤ m_*` sites within `h_N` of the cell
(`periodic_bulk_field_count`); they cover at most half of `C`. On the rest every site is at
distance `≥ ρ`, so `U_Y ≤ B(c + C_g) + B C_g (h_N/ρ)^s C_{K,M}` pointwise
(`periodic_bulk_field_sum` and `rieszKernel_abs_le`), and `ν_Y(C) ≥ ∫_C q e^{-U_Y}` (`tagLaw_ge`,
i.e. `Z_Y ≤ 1`) gives `ν_Y(C) ≥ (q₋/2) e^{-U_*} l^d`.

* `volume_normBall_le`, `volume_torusIdx_ge`: `m(‖z - y‖ < ρ) ≤ (2ρ)^d`, `m(cell) ≥ 2^{-jd}`;
* `pot_le_of_sep`: the pointwise potential bound away from all sites;
* `cell_weight_ge`: `∫_C q e^{-U_Y} ≥ (q₋/2) e^{-U_*} l^d` for an abstract kernel bound;
* `tagLaw_cell_ge`: the same for the one-tag law `ν_Y = tagLaw g q β i X`;
* `cell_mass_lower`: the Riesz instance, with the constant uniform in `N, n, J, β, q, X, x₀`.
-/
public import RieszPoincare.Providers.PeriodicBulk.Assembly3.CellMass
public import RieszPoincare.Providers.PeriodicBulk.Assembly3.KernelSup
public import RieszPoincare.Providers.PeriodicBulk.Assembly2.Field

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly4

open MeasureTheory Finset
open scoped ENNReal
open RieszPoincare.Providers.PeriodicBulk RieszPoincare.Providers.PeriodicBulk.Assembly2
  RieszPoincare.Providers.PeriodicBulk.Assembly3

variable {d : ℕ}

/-- Volume of a sup-ball of `𝕋^d`: `m(‖z - y‖ < ρ) ≤ (2ρ)^d`. -/
lemma volume_normBall_le (y : UnitAddTorus (Fin d)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume {z : UnitAddTorus (Fin d) | ‖z - y‖ < ρ} ≤ ENNReal.ofReal ((2 * ρ) ^ d) := by
  rcases hρ.eq_or_lt with h0 | hpos
  · have : {z : UnitAddTorus (Fin d) | ‖z - y‖ < ρ} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, ← h0]
      exact norm_nonneg _
    rw [this, measure_empty]
    exact bot_le
  have hset : {z : UnitAddTorus (Fin d) | ‖z - y‖ < ρ} =
      Set.pi Set.univ fun a => Metric.ball (y a) ρ := by
    rw [← ball_pi y hpos]
    ext z
    simp [Metric.mem_ball, dist_eq_norm]
  rw [hset, volume_pi_pi]
  calc ∏ a, volume (Metric.ball (y a) ρ) ≤ ∏ _a : Fin d, ENNReal.ofReal (2 * ρ) := by
        refine Finset.prod_le_prod' fun a _ => ?_
        refine (measure_mono Metric.ball_subset_closedBall).trans ?_
        rw [AddCircle.volume_closedBall]
        exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    _ = ENNReal.ofReal ((2 * ρ) ^ d) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ENNReal.ofReal_pow (by positivity)]

/-- A nonempty level-`j` arc has length `≥ 2^{-j}`. -/
lemma volume_circIdx_ge (j : ℕ) (θ₀ : UnitAddCircle) :
    ENNReal.ofReal ((2 : ℝ) ^ j)⁻¹ ≤ volume (circIdx j ⁻¹' {circIdx j θ₀}) := by
  set n := circIdx j θ₀ with hn_def
  have hm : MeasurableSet (circIdx j ⁻¹' {n}) := measurable_circIdx j (measurableSet_singleton n)
  rw [AddCircle.add_projection_respects_measure (1 : ℝ) 0 hm]
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have hr := circRep_mem θ₀
  have hn := Int.ceil_eq_iff.1 (rfl : ⌈(2 : ℝ) ^ j * circRep θ₀⌉ = n)
  have hn1 : (0 : ℝ) ≤ n - 1 := by
    have hpos : (0 : ℝ) < n := lt_of_lt_of_le (mul_pos h2 hr.1) hn.2
    have : (0 : ℤ) < n := by exact_mod_cast hpos
    have : (1 : ℤ) ≤ n := this
    have : (1 : ℝ) ≤ n := by exact_mod_cast this
    linarith
  have hn2 : (n : ℝ) ≤ 2 ^ j := by
    have h1 : (n : ℝ) - 1 < 2 ^ j := lt_of_lt_of_le hn.1 (by nlinarith [hr.2])
    have h1' : (n : ℝ) < ((2 ^ j : ℕ) : ℝ) + 1 := by push_cast; linarith
    have : n < ((2 ^ j : ℕ) : ℤ) + 1 := by exact_mod_cast h1'
    have : n ≤ ((2 ^ j : ℕ) : ℤ) := by omega
    have : (n : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast this
    simpa using this
  have hsub : Set.Ioc (((n : ℝ) - 1) / 2 ^ j) ((n : ℝ) / 2 ^ j) ⊆
      ((↑) : ℝ → UnitAddCircle) ⁻¹' (circIdx j ⁻¹' {n}) ∩ Set.Ioc 0 (0 + 1) := by
    intro y hy
    have hy0 : 0 < y := lt_of_le_of_lt (div_nonneg hn1 h2.le) hy.1
    have hy1 : y ≤ 1 := hy.2.trans ((div_le_one h2).2 hn2)
    have hyI : y ∈ Set.Ioc (0 : ℝ) (0 + 1) := ⟨hy0, by linarith⟩
    refine ⟨?_, hyI⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, circIdx, circRep]
    rw [AddCircle.equivIoc_coe_eq hyI]
    simp only
    rw [Int.ceil_eq_iff]
    have ha := hy.1
    have hb := hy.2
    rw [div_lt_iff₀ h2] at ha
    rw [le_div_iff₀ h2] at hb
    constructor <;> linarith
  refine le_trans (le_of_eq ?_) (measure_mono hsub)
  rw [Real.volume_Ioc]
  congr 1
  field_simp
  ring

/-- A nonempty level-`j` cell of `𝕋^d` has volume `≥ 2^{-jd}`. -/
lemma volume_torusIdx_ge (j : ℕ) (x₀ : UnitAddTorus (Fin d)) :
    ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ ^ d) ≤ volume (torusIdx d j ⁻¹' {torusIdx d j x₀}) := by
  have hset : torusIdx d j ⁻¹' {torusIdx d j x₀} =
      Set.pi Set.univ fun k => circIdx j ⁻¹' {circIdx j (x₀ k)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies,
      torusIdx, funext_iff]
  rw [hset, volume_pi_pi]
  calc ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ ^ d) = ∏ _k : Fin d, ENNReal.ofReal ((2 : ℝ) ^ j)⁻¹ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ENNReal.ofReal_pow (by positivity)]
    _ ≤ _ := Finset.prod_le_prod' fun k _ => volume_circIdx_ge j (x₀ k)

/-- The near-site count `m_* = 9^d max(M, ⌈K 2^u⌉)` of `periodic_bulk_field_count`. -/
noncomputable def mStar (d : ℕ) (u K : ℝ) (M : ℕ) : ℕ := 9 ^ d * max M ⌈K * 2 ^ u⌉₊

/-- The pointwise potential bound `U_* = B(c + C_g) + B C_g (2^{m+1}(2m_*+1))^s C_{K,M}`. -/
noncomputable def cellPotBound (d : ℕ) (s u K : ℝ) (M m : ℕ) (B c₀ Cg : ℝ) : ℝ :=
  B * (c₀ + Cg) + B * Cg * ((2 : ℝ) ^ (m + 1) * (2 * mStar d u K M + 1)) ^ s *
    fieldConst d s u K M

/-- `w^{-s} ≤ T^s (w ∨ h)^{-s}` when `w ≥ ρ > 0`, `h ≤ Tρ`, `T ≥ 1`. -/
lemma rpow_neg_le_max {s w h ρ T : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (hw : ρ ≤ w) (hT : 1 ≤ T)
    (hh : 0 < h) (hhT : h ≤ T * ρ) : w ^ (-s) ≤ T ^ s * (max w h) ^ (-s) := by
  have hw0 : 0 < w := hρ.trans_le hw
  rcases le_total h w with hwh | hwh
  · rw [max_eq_left hwh]
    have : 1 ≤ T ^ s := Real.one_le_rpow hT hs.le
    have h0 : 0 ≤ w ^ (-s) := (Real.rpow_pos_of_pos hw0 _).le
    nlinarith
  · rw [max_eq_right hwh]
    have hT0 : 0 < T := by linarith
    have h1 : w ^ (-s) ≤ ρ ^ (-s) := Real.rpow_le_rpow_of_nonpos hρ hw (by linarith)
    have h2 : (T * ρ) ^ (-s) ≤ h ^ (-s) := Real.rpow_le_rpow_of_nonpos hh hhT (by linarith)
    have h3 : (T * ρ) ^ (-s) = T ^ (-s) * ρ ^ (-s) := Real.mul_rpow hT0.le hρ.le
    have h4 : T ^ s * T ^ (-s) = 1 := by
      rw [← Real.rpow_add hT0, add_neg_cancel, Real.rpow_zero]
    have hTs : 0 ≤ T ^ s := (Real.rpow_pos_of_pos hT0 _).le
    calc w ^ (-s) ≤ ρ ^ (-s) := h1
      _ = T ^ s * (T * ρ) ^ (-s) := by rw [h3, ← mul_assoc, h4, one_mul]
      _ ≤ T ^ s * h ^ (-s) := mul_le_mul_of_nonneg_left h2 hTs

/-- **Pointwise potential bound away from all sites**: if every site of an admissible `Y` is at
sup-distance `≥ ρ` from `z`, `2^{-J} ≤ Tρ`, `T ≥ 1`, then
`(β/N) ∑_l (g(z - Y_l) + c) ≤ B(c + C_g) + B C_g T^s C_{K,M}`. -/
theorem pot_le_of_sep {s u K : ℝ} (hs : 0 < s) (hsu : s < u) (hK : 0 ≤ K) {M N : ℕ} (hN : 0 < N)
    {J : ℕ} (hJ : (N : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ J)⁻¹) {n : ℕ} (hn : n ≤ N)
    {Y : Fin n → UnitAddTorus (Fin d)} (hY : torusAdm d J K M N u n Y)
    (g : UnitAddTorus (Fin d) → ℝ) {c₀ Cg : ℝ} (hc₀ : 0 ≤ c₀) (hCg : 0 ≤ Cg)
    (hgb : ∀ z, |g z| ≤ Cg * (1 + ‖z‖ ^ (-s))) {B β : ℝ} (hβ : 0 ≤ β) (hβB : β ≤ B)
    (z : UnitAddTorus (Fin d)) {ρ T : ℝ} (hρ : 0 < ρ) (hT : 1 ≤ T)
    (hhT : ((2 : ℝ) ^ J)⁻¹ ≤ T * ρ) (hsep : ∀ l, ρ ≤ ‖z - Y l‖) :
    β / N * ∑ l, (g (z - Y l) + c₀) ≤ B * (c₀ + Cg) + B * Cg * T ^ s * fieldConst d s u K M := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : (0 : ℝ) < ((2 : ℝ) ^ J)⁻¹ := by positivity
  have hTs : 0 ≤ T ^ s := Real.rpow_nonneg (by linarith) _
  set h := ((2 : ℝ) ^ J)⁻¹
  have hterm : ∀ l, g (z - Y l) + c₀ ≤
      (c₀ + Cg) + Cg * T ^ s * (max ‖z - Y l‖ h) ^ (-s) := by
    intro l
    have h1 := (abs_le.1 (hgb (z - Y l))).2
    have h2 := rpow_neg_le_max hs hρ (hsep l) hT hh hhT
    have h3 : Cg * ‖z - Y l‖ ^ (-s) ≤ Cg * (T ^ s * (max ‖z - Y l‖ h) ^ (-s)) :=
      mul_le_mul_of_nonneg_left h2 hCg
    nlinarith
  set F := ∑ l, (max ‖z - Y l‖ h) ^ (-s) with hF
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun l _ =>
    Real.rpow_nonneg (le_max_of_le_right hh.le) _
  have hfield : (N : ℝ)⁻¹ * F ≤ fieldConst d s u K M :=
    periodic_bulk_field_sum hs hsu hK hN hJ hY z
  have hsum : ∑ l, (g (z - Y l) + c₀) ≤ n * (c₀ + Cg) + Cg * T ^ s * F := by
    calc ∑ l, (g (z - Y l) + c₀) ≤ ∑ l, ((c₀ + Cg) + Cg * T ^ s * (max ‖z - Y l‖ h) ^ (-s)) :=
          Finset.sum_le_sum fun l _ => hterm l
      _ = n * (c₀ + Cg) + Cg * T ^ s * F := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
  have hnN : (n : ℝ) / N ≤ 1 := (div_le_one hNr).2 (by exact_mod_cast hn)
  have hnN0 : 0 ≤ (n : ℝ) / N := by positivity
  have hfield' : 0 ≤ (N : ℝ)⁻¹ * F := by positivity
  have e : β / N * (n * (c₀ + Cg) + Cg * T ^ s * F) =
      β * ((n : ℝ) / N) * (c₀ + Cg) + β * Cg * T ^ s * ((N : ℝ)⁻¹ * F) := by
    field_simp
  have hA : β * ((n : ℝ) / N) * (c₀ + Cg) ≤ B * (c₀ + Cg) := by
    have : β * ((n : ℝ) / N) ≤ B := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have hB : β * Cg * T ^ s * ((N : ℝ)⁻¹ * F) ≤ B * Cg * T ^ s * fieldConst d s u K M := by
    have h1 : β * Cg * T ^ s ≤ B * Cg * T ^ s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβB hCg) hTs
    have h2 : 0 ≤ β * Cg * T ^ s := by positivity
    calc β * Cg * T ^ s * ((N : ℝ)⁻¹ * F) ≤ β * Cg * T ^ s * fieldConst d s u K M :=
          mul_le_mul_of_nonneg_left hfield h2
      _ ≤ B * Cg * T ^ s * fieldConst d s u K M :=
          mul_le_mul_of_nonneg_right h1 (hfield'.trans hfield)
  calc β / N * ∑ l, (g (z - Y l) + c₀) ≤ β / N * (n * (c₀ + Cg) + Cg * T ^ s * F) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := e
    _ ≤ _ := add_le_add hA hB

/-- **Lower cell weight** (abstract kernel): for an admissible `Y` (`n ≤ N` sites),
`N^{-1/s} ≤ h_N = 2^{-J} < 2N^{-1/s}`, `m ≥ 1`, a kernel with `-c ≤ g` and
`|g(z)| ≤ C_g(1 + ‖z‖^{-s})`, `q ≥ q₋ ≥ 0` integrable, `0 ≤ β ≤ B`, every level-`(J+m)` cell
`C` (side `l = 2^{-(J+m)}`) satisfies `∫_C q e^{-(β/N) ∑_l G(x - Y_l)} ≥ (q₋/2) e^{-U_*} l^d`. -/
theorem cell_weight_ge (hd1 : 1 ≤ d) {s u K : ℝ} (hs : 0 < s) (hsu : s < u) (hK : 0 ≤ K) {M N : ℕ}
    (hN : 0 < N) {J : ℕ} (hJ : (N : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ J)⁻¹)
    (hJ' : ((2 : ℝ) ^ J)⁻¹ < 2 * (N : ℝ) ^ (-(1 / s))) {n : ℕ} (hn : n ≤ N)
    {Y : Fin n → UnitAddTorus (Fin d)} (hY : torusAdm d J K M N u n Y) {m : ℕ} (hm : 1 ≤ m)
    (g q : UnitAddTorus (Fin d) → ℝ) (hgm : Measurable g) {c₀ Cg : ℝ} (hc₀ : 0 ≤ c₀)
    (hgl : ∀ x, -c₀ ≤ g x) (hCg : 0 ≤ Cg) (hgb : ∀ z, |g z| ≤ Cg * (1 + ‖z‖ ^ (-s)))
    (hqm : Measurable q) (hqi : Integrable q) {ql : ℝ} (hql : 0 ≤ ql) (hq : ∀ x, ql ≤ q x)
    {B β : ℝ} (hβ : 0 ≤ β) (hβB : β ≤ B) (x₀ : UnitAddTorus (Fin d)) :
    ql / 2 * Real.exp (-cellPotBound d s u K M m B c₀ Cg) * (((2 : ℝ) ^ (J + m))⁻¹) ^ d ≤
      ∫ x in torusIdx d (J + m) ⁻¹' {torusIdx d (J + m) x₀},
        q x * Real.exp (-(β / N * ∑ l, (g (x - Y l) + c₀))) := by
  classical
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  set h := ((2 : ℝ) ^ J)⁻¹ with hh_def
  set ls := ((2 : ℝ) ^ (J + m))⁻¹ with hls_def
  set ms := mStar d u K M with hms
  set R : ℝ := 2 * (ms : ℝ) + 1 with hR
  have hR1 : 1 ≤ R := by have : (0 : ℝ) ≤ ms := Nat.cast_nonneg _; linarith
  set ρ := ls / (2 * R) with hρ_def
  set T : ℝ := (2 : ℝ) ^ (m + 1) * R with hT_def
  have hh0 : 0 < h := by positivity
  have hls0 : 0 < ls := by positivity
  have hρ0 : 0 < ρ := by positivity
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ 2 ^ (m + 1) := one_le_pow₀ (by norm_num)
    nlinarith
  have hlsh : ls = h * ((2 : ℝ) ^ m)⁻¹ := by
    rw [hls_def, hh_def, pow_add, mul_inv]
  have h2m : (2 : ℝ) ≤ 2 ^ m := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hls_half : ls ≤ h / 2 := by
    rw [hlsh]
    have : ((2 : ℝ) ^ m)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  have hρls : ρ ≤ ls / 2 := by
    rw [hρ_def]
    exact div_le_div_of_nonneg_left hls0.le (by norm_num) (by linarith)
  have hhT : h ≤ T * ρ := by
    have : T * ρ = h := by
      rw [hT_def, hρ_def, hlsh, pow_succ]
      field_simp
    rw [this]
  -- the near sites and the blocked set
  set near := univ.filter fun l => ‖Y l - x₀‖ < h with hnear
  have hcard : near.card ≤ ms := periodic_bulk_field_count hs hsu hK hN hJ' hY x₀
  set C := torusIdx d (J + m) ⁻¹' {torusIdx d (J + m) x₀} with hC
  have hCm : MeasurableSet C := measurable_torusIdx d (J + m) (measurableSet_singleton _)
  set Bs := ⋃ l ∈ near, {z : UnitAddTorus (Fin d) | ‖z - Y l‖ < ρ} with hBs
  have hBm : MeasurableSet Bs := by
    refine Finset.measurableSet_biUnion _ fun l _ => ?_
    exact measurableSet_lt (measurable_norm.comp (measurable_id.sub measurable_const))
      measurable_const
  set A := C \ Bs with hA
  have hAm : MeasurableSet A := hCm.diff hBm
  -- every point of `A` is `ρ`-separated from all sites
  have hsep : ∀ z ∈ A, ∀ l, ρ ≤ ‖z - Y l‖ := by
    intro z hz l
    obtain ⟨hzC, hzB⟩ := hz
    by_cases hl : l ∈ near
    · by_contra hlt
      push Not at hlt
      exact hzB (Set.mem_biUnion hl hlt)
    · have hfar : h ≤ ‖Y l - x₀‖ := by
        simp only [hnear, mem_filter, mem_univ, true_and, not_lt] at hl
        exact hl
      have hzx : ‖z - x₀‖ < ls := torusIdx_norm_lt d (J + m) z x₀ hzC
      have htri : ‖Y l - x₀‖ ≤ ‖Y l - z‖ + ‖z - x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [norm_sub_rev]
      linarith
  -- the measure of `A`
  have hBvol : volume Bs ≤ ENNReal.ofReal (ms * (2 * ρ) ^ d) := by
    calc volume Bs ≤ ∑ l ∈ near, volume {z : UnitAddTorus (Fin d) | ‖z - Y l‖ < ρ} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _l ∈ near, ENNReal.ofReal ((2 * ρ) ^ d) :=
          Finset.sum_le_sum fun l _ => volume_normBall_le (Y l) hρ0.le
      _ = near.card * ENNReal.ofReal ((2 * ρ) ^ d) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (ms : ℝ≥0∞) * ENNReal.ofReal ((2 * ρ) ^ d) := by
          gcongr
      _ = ENNReal.ofReal (ms * (2 * ρ) ^ d) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hsmall : (ms : ℝ) * (2 * ρ) ^ d ≤ ls ^ d / 2 := by
    have e : 2 * ρ = ls / R := by rw [hρ_def]; field_simp
    rw [e, div_pow]
    have hRd : R ≤ R ^ d := by
      calc R = R ^ 1 := (pow_one R).symm
        _ ≤ R ^ d := pow_le_pow_right₀ hR1 hd1
    have hRd0 : 0 < R ^ d := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hRd0 (by norm_num)]
    have : (0 : ℝ) ≤ ls ^ d := by positivity
    nlinarith
  have hAvol : ENNReal.ofReal (ls ^ d / 2) ≤ volume A := by
    have h1 : ENNReal.ofReal (ls ^ d) - ENNReal.ofReal (ms * (2 * ρ) ^ d) ≤ volume A :=
      le_trans (tsub_le_tsub (volume_torusIdx_ge (J + m) x₀) hBvol) (le_measure_sdiff)
    refine le_trans ?_ h1
    rw [← ENNReal.ofReal_sub _ (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hAreal : ls ^ d / 2 ≤ volume.real A :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hAvol
  -- the integrand
  set f := fun x => q x * Real.exp (-(β / N * ∑ l, (g (x - Y l) + c₀))) with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x => mul_nonneg (hql.trans (hq x)) (Real.exp_pos _).le
  have hfle : ∀ x, f x ≤ q x := by
    intro x
    have : 0 ≤ β / N * ∑ l, (g (x - Y l) + c₀) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => by linarith [hgl (x - Y l)])
    exact mul_le_of_le_one_right (hql.trans (hq x)) (Real.exp_le_one_iff.2 (by linarith))
  have hfm : Measurable f :=
    hqm.mul (Measurable.exp (Measurable.neg (measurable_const.mul (Finset.measurable_sum _
      fun l _ => (hgm.comp (measurable_id.sub measurable_const)).add measurable_const))))
  have hfi : Integrable f := hqi.mono hfm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hf0 x), Real.norm_of_nonneg (hql.trans (hq x))]
      exact hfle x)
  set U := cellPotBound d s u K M m B c₀ Cg with hU
  have hfA : ∀ x ∈ A, ql * Real.exp (-U) ≤ f x := by
    intro x hx
    have hpot := pot_le_of_sep hs hsu hK hN hJ hn hY g hc₀ hCg hgb hβ hβB x hρ0 hT1 hhT
      (hsep x hx)
    have : β / N * ∑ l, (g (x - Y l) + c₀) ≤ U := by
      exact hpot
    exact mul_le_mul (hq x) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
      (hql.trans (hq x))
  calc ql / 2 * Real.exp (-U) * ls ^ d = ql * Real.exp (-U) * (ls ^ d / 2) := by ring
    _ ≤ ql * Real.exp (-U) * volume.real A :=
        mul_le_mul_of_nonneg_left hAreal (by positivity)
    _ = ∫ _x in A, ql * Real.exp (-U) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in A, f x :=
        setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hfi.integrableOn hAm hfA
    _ ≤ ∫ x in C, f x :=
        setIntegral_mono_set hfi.integrableOn (Filter.Eventually.of_forall fun x => hf0 x)
          (Filter.Eventually.of_forall Set.sdiff_subset)

/-- `∑_{j ≠ i} F(X_j) = ∑_l F(X_{i.succAbove l})`. -/
lemma sum_erase_eq_sum_succAbove {n : ℕ} (i : Fin (n + 1)) (F : Fin (n + 1) → ℝ) :
    ∑ j ∈ univ.erase i, F j = ∑ l : Fin n, F (i.succAbove l) := by
  have h1 := Finset.add_sum_erase univ F (mem_univ i)
  rw [Fin.sum_univ_succAbove F i] at h1
  linarith

/-- **Lower cell mass of the one-tag law** (abstract kernel; L4768–L4778): for `N = n + 1`,
tag `i`, an admissible exterior `Y = X_{-i}` and a level-`(J+m)` cell `C`,
`ν_Y(C) ≥ (q₋/2) e^{-U_*} l^d`. -/
theorem tagLaw_cell_ge (hd1 : 1 ≤ d) {s u K : ℝ} (hs : 0 < s) (hsu : s < u) (hK : 0 ≤ K)
    {M n : ℕ} {J : ℕ} (hJ : ((n + 1 : ℕ) : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ J)⁻¹)
    (hJ' : ((2 : ℝ) ^ J)⁻¹ < 2 * ((n + 1 : ℕ) : ℝ) ^ (-(1 / s))) {m : ℕ} (hm : 1 ≤ m)
    (g q : UnitAddTorus (Fin d) → ℝ) (hgm : Measurable g) {c₀ Cg : ℝ} (hc₀ : 0 ≤ c₀)
    (hgl : ∀ x, -c₀ ≤ g x) (hCg : 0 ≤ Cg) (hgb : ∀ z, |g z| ≤ Cg * (1 + ‖z‖ ^ (-s)))
    (hqm : Measurable q) (hq1 : ∫ x, q x = 1) {ql : ℝ} (hql : 0 ≤ ql) (hq : ∀ x, ql ≤ q x)
    {B β : ℝ} (hβ : 0 ≤ β) (hβB : β ≤ B) (i : Fin (n + 1)) (X : Configuration d (n + 1))
    (hY : torusAdm d J K M (n + 1) u n fun l => X (i.succAbove l)) (x₀ : UnitAddTorus (Fin d)) :
    ENNReal.ofReal (ql / 2 * Real.exp (-cellPotBound d s u K M m B c₀ Cg) *
        (((2 : ℝ) ^ (J + m))⁻¹) ^ d) ≤
      tagLaw g q β i X (torusIdx d (J + m) ⁻¹' {torusIdx d (J + m) x₀}) := by
  have hq0 : ∀ x, 0 ≤ q x := fun x => hql.trans (hq x)
  have hqi : Integrable q (volume : Measure (UnitAddTorus (Fin d))) := by
    by_contra h; rw [integral_undef h] at hq1; exact zero_ne_one hq1
  have hCm : MeasurableSet (torusIdx d (J + m) ⁻¹' {torusIdx d (J + m) x₀}) :=
    measurable_torusIdx d (J + m) (measurableSet_singleton _)
  have h1 := tagLaw_ge g q hgm c₀ hc₀ hgl hqm hq0 hq1 β hβ i X _ hCm
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
  have hw : ∀ x, tagWeightG g q β c₀ i X x =
      q x * Real.exp (-(β / ((n + 1 : ℕ) : ℝ) * ∑ l, (g (x - X (i.succAbove l)) + c₀))) := by
    intro x
    unfold tagWeightG
    rw [sum_erase_eq_sum_succAbove i fun j => g (x - X j) + c₀]
  simp_rw [hw]
  exact cell_weight_ge hd1 hs hsu hK (Nat.succ_pos n) hJ hJ' (Nat.le_succ n) hY hm g q hgm hc₀
    hgl hCg hgb hqm hqi hql hq hβ hβB x₀

/-- The Riesz kernel satisfies the mean bound `∫ (g(x - y) + c) q(x) dx ≤ q₊ c` of
`tagLaw_le_vol` / `occupation_tail_rate` (`∫ g = 0`, `g + c ≥ 0`). -/
theorem riesz_conv_le (hd : 2 ≤ d) {s κ : ℝ} (hs : 0 ≤ s) (hsd : s < (d : ℝ)) (hκ : 0 < κ) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧ (∀ x, -c₀ ≤ RieszKernel d s κ 0 x) ∧
      ∀ (q : UnitAddTorus (Fin d) → ℝ) (qh : ℝ), Measurable q → (∀ x, 0 ≤ q x ∧ q x ≤ qh) →
        ∀ y, ∫ x, (RieszKernel d s κ 0 (x - y) + c₀) * q x ≤ qh * c₀ := by
  obtain ⟨c₀, hc₀, hL⟩ := RieszL1Foundation d hd s κ hs hsd hκ
  obtain ⟨hgm, hgi, hg0, -, hgl, -⟩ := hL 0 le_rfl
  refine ⟨c₀, hc₀, hgl, fun q qh hqm hq y => ?_⟩
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  set g := RieszKernel d s κ 0
  have hGi : Integrable (fun x => g (x - y) + c₀) (volume : Measure (UnitAddTorus (Fin d))) :=
    (hgi.comp_sub_right y).add (integrable_const _)
  have hG0 : ∀ x, 0 ≤ g (x - y) + c₀ := fun x => by linarith [hgl (x - y)]
  have hGm : Measurable fun x => g (x - y) + c₀ :=
    (hgm.comp (measurable_id.sub measurable_const)).add measurable_const
  have hint : Integrable (fun x => (g (x - y) + c₀) * q x) (volume : Measure (UnitAddTorus (Fin d))) := by
    refine (hGi.mul_const qh).mono (hGm.mul hqm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hG0 x) (hq x).1),
      Real.norm_of_nonneg (mul_nonneg (hG0 x) ((hq x).1.trans (hq x).2))]
    exact mul_le_mul_of_nonneg_left (hq x).2 (hG0 x)
  calc ∫ x, (g (x - y) + c₀) * q x ≤ ∫ x, (g (x - y) + c₀) * qh :=
        integral_mono hint (hGi.mul_const qh) fun x => mul_le_mul_of_nonneg_left (hq x).2 (hG0 x)
    _ = qh * c₀ := by
        rw [integral_mul_const, integral_add (hgi.comp_sub_right y)
          (integrable_const _), integral_sub_right_eq_self (μ := volume) g y, hg0]
        simp [mul_comm]

/-- **`prop:periodic-bulk#cell-mass-bounds`** (L4768–L4778), Riesz instance: for `d ≥ 2`,
`0 < s < u`, `s < d`, `K ≥ 0`, `D_1 = 2^m` (`m ≥ 1`), `0 < q₋ ≤ q ≤ q₊`, there are `c > 0`
and `D₀` such that for all `N = n + 1`, `h_N = 2^{-J}` with `N^{-1/s} ≤ h_N < 2N^{-1/s}`,
`0 ≤ β ≤ B`, probability densities `q`, tags `i`, configurations `X` with admissible exterior
`X_{-i}`, and every cell `C` of the grid of mesh `l = h_N/D_1`:
`c l^d ≤ ν_Y(C) ≤ D₀ l^d`. -/
theorem cell_mass_bounds (hd : 2 ≤ d) {s κ u K : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ))
    (hκ : 0 < κ) (hsu : s < u) (hK : 0 ≤ K) (M m : ℕ) (hm : 1 ≤ m) (B ql qh : ℝ)
    (hql : 0 < ql) :
    ∃ c D₀ : ℝ, 0 < c ∧ 0 ≤ D₀ ∧ ∀ n J : ℕ,
      ((n + 1 : ℕ) : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ J)⁻¹ →
      ((2 : ℝ) ^ J)⁻¹ < 2 * ((n + 1 : ℕ) : ℝ) ^ (-(1 / s)) →
      ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ q : UnitAddTorus (Fin d) → ℝ, Measurable q → (∀ x, ql ≤ q x ∧ q x ≤ qh) →
      ∫ x, q x = 1 →
      ∀ (i : Fin (n + 1)) (X : Configuration d (n + 1)),
      torusAdm d J K M (n + 1) u n (fun l => X (i.succAbove l)) →
      ∀ x₀ : UnitAddTorus (Fin d),
        ENNReal.ofReal (c * (((2 : ℝ) ^ (J + m))⁻¹) ^ d) ≤
          tagLaw (RieszKernel d s κ 0) q β i X
            (torusIdx d (J + m) ⁻¹' {torusIdx d (J + m) x₀}) ∧
        tagLaw (RieszKernel d s κ 0) q β i X
            (torusIdx d (J + m) ⁻¹' {torusIdx d (J + m) x₀}) ≤
          ENNReal.ofReal (D₀ * (((2 : ℝ) ^ (J + m))⁻¹) ^ d) := by
  obtain ⟨c₀, hc₀, hgl, hconv⟩ := riesz_conv_le hd hs.le hsd hκ
  obtain ⟨Cg, hCg, hgb⟩ := rieszKernel_abs_le hd hs hsd hκ
  have hgm := RieszPoincare.Providers.PeriodicBulk.Assembly.measurable_rieszKernel hd κ hs.le hsd hκ
  obtain ⟨-, hgi, -⟩ := (RieszL1Foundation d hd s κ hs.le hsd hκ).choose_spec.2 0 le_rfl
  set D := max 0 (qh * Real.exp (B * c₀) * Real.exp (B * (qh * c₀)))
  refine ⟨ql / 2 * Real.exp (-cellPotBound d s u K M m B c₀ Cg), D, by positivity,
    le_max_left _ _, fun n J hJ hJ' β hβ hβB q hqm hq hq1 i X hY x₀ => ⟨?_, ?_⟩⟩
  · exact tagLaw_cell_ge (by omega) hs hsu hK hJ hJ' hm _ q hgm hc₀ hgl hCg hgb hqm hq1 hql.le
      (fun x => (hq x).1) hβ hβB i X hY x₀
  · have hq0 : ∀ x, 0 ≤ q x := fun x => hql.le.trans (hq x).1
    have hup := tagLaw_le_vol (RieszKernel d s κ 0) q hgm hgi c₀ hc₀ hgl hqm hq0 qh
      (fun x => (hq x).2) hq1 (qh * c₀)
      (hconv q qh hqm fun x => ⟨hq0 x, (hq x).2⟩) B β hβ hβB i X
      (torusIdx d (J + m) ⁻¹' {torusIdx d (J + m) x₀})
    refine hup.trans ?_
    rw [ENNReal.ofReal_mul (le_max_left _ _)]
    gcongr
    · exact le_max_right _ _
    · exact volume_torusIdx_le d (J + m) _

end RieszPoincare.Providers.PeriodicBulk.Assembly4
