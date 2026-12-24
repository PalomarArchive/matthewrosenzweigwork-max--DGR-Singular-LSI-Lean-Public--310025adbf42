module

public import RieszPoincare.Providers.PlanarMain.Count.ARank
public import Tablet.Configuration
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

/-!
# The corrected velocity of App. B.4 (L5342–L5351) on configurations

For an ordering coordinate `k`, `t_i ∈ [0,1)` the `k`-th coordinate of `x_i` (`coordT`), bins
`J` and soft-max parameter `λ`, and a periodic profile `Φ` with density `φ`
(`Φ(b) - Φ(a) = ∫_a^b φ`):

  `A_i = ∑_ℓ p^{-i}_ℓ F_ℓ(t_i) - t_i`,  `D_i = N⁻¹ ∑_{ℓ ≠ i} Φ(t_i - t_ℓ)`,  `W_i = A_i + D_i`
  (`modW`), with own-coordinate density
  `∂_{t_i} W_i = (J p^{-i}_{ℓ(i)} - 1) + N⁻¹ ∑_{j ≠ i} φ(t_i - t_j)` (`modDW`).

Proved here (abstract in `Φ, φ`):
* `modW_line_sub`: absolute continuity of `W_i` along the line `t ↦ X[i,k := t]`:
  `W_i(X[t]) - W_i(X[0]) = ∫₀ᵗ ∂W_i(X[u]) du` for `t ∈ [0,1]`;
* `abs_modW_le` (`|W_i| ≤ 2` when `|Φ| ≤ 1`; source: `≤ 3`), measurability, per-line `L¹` bound;
* `corrD_rank`, `modW_rank` (`D_j - D_i ≥ -δ`, `W_j - W_i ≥ -2δ`, `δ = {t_j - t_i}`, L5380–L5393).
-/

set_option autoImplicit false

open Finset MeasureTheory Set Filter
open scoped Topology
open RieszPoincare.Providers.Planar

namespace RieszPoincare.Providers.PlanarModulus

/-! ### Coordinates and lines -/

section Coord
variable {d N : ℕ}

/-- `t_i ∈ [0,1)`: representative of the `k`-th coordinate of `x_i`. -/
noncomputable def coordT (k : Fin d) (X : Configuration d N) (i : Fin N) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0 (X i k) : ℝ)

lemma coordT_mem (k : Fin d) (X : Configuration d N) (i : Fin N) :
    0 ≤ coordT k X i ∧ coordT k X i < 1 := by
  have h := (AddCircle.equivIco (1 : ℝ) 0 (X i k)).2
  refine ⟨h.1, ?_⟩
  show (AddCircle.equivIco (1 : ℝ) 0 (X i k) : ℝ) < 1
  exact lt_of_lt_of_eq h.2 (zero_add 1)

lemma coe_coordT (k : Fin d) (X : Configuration d N) (i : Fin N) :
    ((coordT k X i : ℝ) : UnitAddCircle) = X i k :=
  AddCircle.coe_equivIco

lemma equivIco_coe (t : ℝ) :
    (AddCircle.equivIco (1 : ℝ) 0 (t : UnitAddCircle) : ℝ) = Int.fract t := by
  have := AddCircle.coe_equivIco_mk_apply (p := (1 : ℝ)) t
  simpa using this

lemma measurable_coordT (k : Fin d) (i : Fin N) :
    Measurable fun X : Configuration d N => coordT k X i :=
  (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable).comp
    ((measurable_pi_apply k).comp (measurable_pi_apply i))

/-- The line `t ↦ X[i,k := t]` through `X` in the `k`-th coordinate of particle `i`. -/
noncomputable def lineCfg (X : Configuration d N) (i : Fin N) (k : Fin d) (t : ℝ) :
    Configuration d N :=
  Function.update X i (Function.update (X i) k (t : UnitAddCircle))

lemma coordT_lineCfg_self (X : Configuration d N) (i : Fin N) (k : Fin d) (t : ℝ) :
    coordT k (lineCfg X i k t) i = Int.fract t := by
  simp [coordT, lineCfg]

lemma coordT_lineCfg_ne (X : Configuration d N) {i j : Fin N} (k : Fin d) (t : ℝ) (h : j ≠ i) :
    coordT k (lineCfg X i k t) j = coordT k X j := by
  simp [coordT, lineCfg, Function.update_of_ne h]

lemma lineCfg_coordT (X : Configuration d N) (i : Fin N) (k : Fin d) :
    lineCfg X i k (coordT k X i) = X := by
  unfold lineCfg
  rw [coe_coordT, Function.update_eq_self, Function.update_eq_self]

end Coord

/-! ### Bin geometry of the `A`-part -/

section Bins
variable (J : ℕ) [NeZero J]

lemma measurable_binIndex : Measurable (binIndex J) := by
  refine measurable_to_countable' fun b => ?_
  have hg : Measurable fun x : ℝ => min (Nat.floor ((J : ℝ) * x)) (J - 1) :=
    ((measurable_const.mul measurable_id).nat_floor).min measurable_const
  have : binIndex J ⁻¹' {b} = (fun x : ℝ => min (Nat.floor ((J : ℝ) * x)) (J - 1)) ⁻¹' {(b : ℕ)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, binIndex, Fin.ext_iff]
  rw [this]
  exact hg (measurableSet_singleton _)

/-- Right derivative of the ramp `F_ℓ`: `J · 1_{ℓ = ℓ(x)}`. -/
lemma binRamp_hasDerivWithinAt (ℓ : Fin J) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasDerivWithinAt (binRamp J ℓ) (if ℓ = binIndex J x then (J : ℝ) else 0) (Ioi x) x := by
  obtain ⟨hb1, hb2⟩ := binIndex_spec J x hx0 hx1
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  rcases lt_trichotomy (ℓ : ℕ) (binIndex J x : ℕ) with hlt | heq | hgt
  · have hne : ℓ ≠ binIndex J x := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    rw [if_neg hne]
    have hℓ : ((ℓ : ℕ) : ℝ) + 1 ≤ (binIndex J x : ℕ) := by exact_mod_cast hlt
    have hev : binRamp J ℓ =ᶠ[𝓝[Ioi x] x] fun _ => (1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have : (J : ℝ) * x ≤ J * y := mul_le_mul_of_nonneg_left (le_of_lt hy) hJ0
      unfold binRamp
      rw [min_eq_right]
      exact le_max_of_le_left (by linarith)
    have h1 : binRamp J ℓ x = 1 := by
      unfold binRamp
      rw [min_eq_right]
      exact le_max_of_le_left (by linarith)
    exact (hasDerivWithinAt_const x _ (1 : ℝ)).congr_of_eventuallyEq hev h1
  · have heq' : ℓ = binIndex J x := Fin.ext heq
    rw [if_pos heq']
    have hℓ1 : ((ℓ : ℕ) : ℝ) ≤ J * x := by rw [heq]; exact hb1
    have hℓ2 : (J : ℝ) * x < (ℓ : ℕ) + 1 := by rw [heq]; exact hb2
    have hopen : {y : ℝ | (J : ℝ) * y < (ℓ : ℕ) + 1} ∈ 𝓝 x :=
      (isOpen_lt (continuous_const.mul continuous_id) continuous_const).mem_nhds hℓ2
    have hev : binRamp J ℓ =ᶠ[𝓝[Ioi x] x] fun y => (J : ℝ) * y - (ℓ : ℕ) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen] with y hy hy2
      have hy2' : (J : ℝ) * y < (ℓ : ℕ) + 1 := hy2
      have : (J : ℝ) * x ≤ J * y := mul_le_mul_of_nonneg_left (le_of_lt hy) hJ0
      unfold binRamp
      rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    have hx : binRamp J ℓ x = (J : ℝ) * x - (ℓ : ℕ) := by
      unfold binRamp
      rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    have hd : HasDerivWithinAt (fun y => (J : ℝ) * y - (ℓ : ℕ)) (J : ℝ) (Ioi x) x := by
      have := ((hasDerivAt_id x).const_mul (J : ℝ)).sub_const ((ℓ : ℕ) : ℝ)
      simpa using this.hasDerivWithinAt
    exact hd.congr_of_eventuallyEq hev hx
  · have hne : ℓ ≠ binIndex J x := fun h => by rw [h] at hgt; exact lt_irrefl _ hgt
    rw [if_neg hne]
    have hℓ : ((binIndex J x : ℕ) : ℝ) + 1 ≤ (ℓ : ℕ) := by exact_mod_cast hgt
    have hopen : {y : ℝ | (J : ℝ) * y < (ℓ : ℕ)} ∈ 𝓝 x :=
      (isOpen_lt (continuous_const.mul continuous_id) continuous_const).mem_nhds
        (show (J : ℝ) * x < (ℓ : ℕ) by linarith)
    have hev : binRamp J ℓ =ᶠ[𝓝[Ioi x] x] fun _ => (0 : ℝ) := by
      filter_upwards [nhdsWithin_le_nhds hopen] with y hy
      have hy' : (J : ℝ) * y < (ℓ : ℕ) := hy
      unfold binRamp
      rw [max_eq_right (by linarith)]
      simp
    have h0 : binRamp J ℓ x = 0 := by
      unfold binRamp
      rw [max_eq_right (by linarith)]
      simp
    exact (hasDerivWithinAt_const x _ (0 : ℝ)).congr_of_eventuallyEq hev h0

/-- Slope of the `A`-part: `J w_{ℓ(x)} - 1`. -/
noncomputable def binSlope (w : Fin J → ℝ) (x : ℝ) : ℝ := (J : ℝ) * w (binIndex J x) - 1

lemma binCorr_hasDerivWithinAt (w : Fin J → ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasDerivWithinAt (binCorr J w) (binSlope J w x) (Ioi x) x := by
  have hs : HasDerivWithinAt (fun t => ∑ ℓ, w ℓ * binRamp J ℓ t)
      (∑ ℓ, w ℓ * (if ℓ = binIndex J x then (J : ℝ) else 0)) (Ioi x) x :=
    HasDerivWithinAt.fun_sum (fun ℓ _ => (binRamp_hasDerivWithinAt J ℓ hx0 hx1).const_mul (w ℓ))
  have hsum : ∑ ℓ, w ℓ * (if ℓ = binIndex J x then (J : ℝ) else 0) = J * w (binIndex J x) := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  rw [hsum] at hs
  exact hs.sub (hasDerivWithinAt_id x _)

omit [NeZero J] in
lemma continuous_binRamp (ℓ : Fin J) : Continuous (binRamp J ℓ) := by
  unfold binRamp
  fun_prop

omit [NeZero J] in
lemma continuous_binCorr (w : Fin J → ℝ) : Continuous (binCorr J w) := by
  unfold binCorr
  have := fun ℓ => continuous_binRamp J ℓ
  fun_prop

omit [NeZero J] in
lemma binCorr_zero (w : Fin J → ℝ) : binCorr J w 0 = 0 := by
  unfold binCorr binRamp
  simp

omit [NeZero J] in
lemma binCorr_one (w : Fin J → ℝ) (hw : ∑ ℓ, w ℓ = 1) : binCorr J w 1 = 0 := by
  unfold binCorr
  have : ∀ ℓ : Fin J, binRamp J ℓ 1 = 1 := by
    intro ℓ
    unfold binRamp
    have : ((ℓ : ℕ) : ℝ) + 1 ≤ J := by exact_mod_cast ℓ.isLt
    rw [min_eq_right]
    exact le_max_of_le_left (by linarith)
  simp [this, hw]

lemma abs_binSlope_le (w : Fin J → ℝ) (hw0 : ∀ ℓ, 0 ≤ w ℓ) (hw1 : ∀ ℓ, w ℓ ≤ 1) (x : ℝ) :
    |binSlope J w x| ≤ J + 1 := by
  unfold binSlope
  have h0 := hw0 (binIndex J x)
  have h1 := hw1 (binIndex J x)
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> nlinarith

lemma measurable_binSlope (w : Fin J → ℝ) : Measurable (binSlope J w) := by
  unfold binSlope
  exact (measurable_const.mul ((measurable_of_countable w).comp (measurable_binIndex J))).sub
    measurable_const

/-- FTC for the `A`-part on `[0, t]`, `t ≤ 1`, with the slope read at `{u}`. -/
lemma integral_binSlope_fract (w : Fin J → ℝ) (hw0 : ∀ ℓ, 0 ≤ w ℓ) (hw1 : ∀ ℓ, w ℓ ≤ 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ u in (0 : ℝ)..t, binSlope J w (Int.fract u) = binCorr J w t - binCorr J w 0 := by
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht0 (continuous_binCorr J w).continuousOn
    (fun x hx => ?_) ?_
  · have hx1 : x < 1 := hx.2.trans_le ht1
    rw [Int.fract_eq_self.2 ⟨hx.1.le, hx1⟩]
    exact binCorr_hasDerivWithinAt J w hx.1.le hx1
  · refine (intervalIntegrable_const (c := (J : ℝ) + 1)).mono_fun'
      ((measurable_binSlope J w).comp measurable_fract).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    simpa [Real.norm_eq_abs] using abs_binSlope_le J w hw0 hw1 (Int.fract u)

end Bins

/-! ### The velocity -/

lemma intervalIntegrable_fun_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  have h' := IntervalIntegrable.sum s h
  have e : (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by
    funext x; rw [Finset.sum_apply]
  rw [e]; exact h'

section Velocity
variable {d N : ℕ}

/-- `D_i = N⁻¹ ∑_{ℓ ≠ i} Φ(t_i - t_ℓ)` (L5345). -/
noncomputable def corrD (Φ : ℝ → ℝ) (t : Fin N → ℝ) (i : Fin N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j ∈ univ.erase i, Φ (t i - t j)

variable (J : ℕ) [NeZero J] (lam : ℝ) (Φ φ : ℝ → ℝ) (k : Fin d)

/-- `W_i = A_i + D_i` (L5345–L5346). -/
noncomputable def modW (X : Configuration d N) (i : Fin N) : ℝ :=
  binCorr J (delWeights J lam (coordT k X) i) (coordT k X i) + corrD Φ (coordT k X) i

/-- `∂_{t_i} W_i = (J p^{-i}_{ℓ(i)} - 1) + N⁻¹ ∑_{j ≠ i} φ(t_i - t_j)` (L5364–L5368). -/
noncomputable def modDW (X : Configuration d N) (i : Fin N) : ℝ :=
  binSlope J (delWeights J lam (coordT k X) i) (coordT k X i) + corrD φ (coordT k X) i

lemma delWeights_lineCfg (X : Configuration d N) (i : Fin N) (t : ℝ) :
    delWeights J lam (coordT k (lineCfg X i k t)) i = delWeights J lam (coordT k X) i := by
  unfold delWeights binCountDel
  congr 2
  funext ℓ
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hj, h⟩; exact ⟨hj, by rwa [coordT_lineCfg_ne X k t hj] at h⟩
  · rintro ⟨hj, h⟩; exact ⟨hj, by rwa [coordT_lineCfg_ne X k t hj]⟩

lemma delWeights_nonneg (t : Fin N → ℝ) (i : Fin N) (ℓ : Fin J) : 0 ≤ delWeights J lam t i ℓ :=
  softmaxWeight_nonneg _ _ _

lemma delWeights_le_one (t : Fin N → ℝ) (i : Fin N) (ℓ : Fin J) : delWeights J lam t i ℓ ≤ 1 := by
  have : Nonempty (Fin J) := ⟨⟨0, NeZero.pos J⟩⟩
  have h := sum_softmaxWeight lam (binCountDel (fun k => binIndex J (t k)) i)
  calc delWeights J lam t i ℓ ≤ ∑ m, delWeights J lam t i m :=
        Finset.single_le_sum (fun m _ => delWeights_nonneg J lam t i m) (Finset.mem_univ ℓ)
    _ = 1 := h

lemma sum_delWeights (t : Fin N → ℝ) (i : Fin N) : ∑ ℓ, delWeights J lam t i ℓ = 1 := by
  have : Nonempty (Fin J) := ⟨⟨0, NeZero.pos J⟩⟩
  exact sum_softmaxWeight _ _

lemma corrD_lineCfg (X : Configuration d N) (i : Fin N) (t : ℝ) (Ψ : ℝ → ℝ)
    (hΨ : Function.Periodic Ψ 1) :
    corrD Ψ (coordT k (lineCfg X i k t)) i =
      (N : ℝ)⁻¹ * ∑ j ∈ univ.erase i, Ψ (t - coordT k X j) := by
  unfold corrD
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [coordT_lineCfg_self, coordT_lineCfg_ne X k t (Finset.ne_of_mem_erase hj), Int.fract,
    show t - ⌊t⌋ - coordT k X j = (t - coordT k X j) - (⌊t⌋ : ℤ) * 1 by ring,
    hΨ.sub_int_mul_eq]

variable {Φ φ}

omit [NeZero J] in
lemma intervalIntegrable_binSlope_fract [NeZero J] (w : Fin J → ℝ) (hw0 : ∀ ℓ, 0 ≤ w ℓ)
    (hw1 : ∀ ℓ, w ℓ ≤ 1) (a b : ℝ) :
    IntervalIntegrable (fun u => binSlope J w (Int.fract u)) volume a b :=
  (intervalIntegrable_const (c := (J : ℝ) + 1)).mono_fun'
    ((measurable_binSlope J w).comp measurable_fract).aestronglyMeasurable
    (ae_of_all _ fun u => by
      simpa [Real.norm_eq_abs] using abs_binSlope_le J w hw0 hw1 (Int.fract u))

omit [NeZero J] in
lemma binCorr_fract_sub [NeZero J] (w : Fin J → ℝ) (hw0 : ∀ ℓ, 0 ≤ w ℓ) (hw1 : ∀ ℓ, w ℓ ≤ 1)
    (hws : ∑ ℓ, w ℓ = 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    binCorr J w (Int.fract t) - binCorr J w (Int.fract 0) =
      ∫ u in (0 : ℝ)..t, binSlope J w (Int.fract u) := by
  rw [integral_binSlope_fract J w hw0 hw1 ht0 ht1, Int.fract_zero]
  rcases ht1.lt_or_eq with hlt | heq
  · rw [Int.fract_eq_self.2 ⟨ht0, hlt⟩]
  · rw [heq, Int.fract_one, binCorr_one J w hws, binCorr_zero]

lemma modW_lineCfg (hΦper : Function.Periodic Φ 1) (X : Configuration d N) (i : Fin N)
    (u : ℝ) : modW J lam Φ k (lineCfg X i k u) i =
      binCorr J (delWeights J lam (coordT k X) i) (Int.fract u) +
        (N : ℝ)⁻¹ * ∑ j ∈ univ.erase i, Φ (u - coordT k X j) := by
  unfold modW
  rw [delWeights_lineCfg, coordT_lineCfg_self, corrD_lineCfg k X i u Φ hΦper]

lemma modDW_lineCfg (hφper : Function.Periodic φ 1) (X : Configuration d N) (i : Fin N)
    (u : ℝ) : modDW J lam φ k (lineCfg X i k u) i =
      binSlope J (delWeights J lam (coordT k X) i) (Int.fract u) +
        (N : ℝ)⁻¹ * ∑ j ∈ univ.erase i, φ (u - coordT k X j) := by
  unfold modDW
  rw [delWeights_lineCfg, coordT_lineCfg_self, corrD_lineCfg k X i u φ hφper]

omit [NeZero J] in
lemma integral_split_aux (g : ℝ → ℝ) (c : Fin N → ℝ) (s : Finset (Fin N)) (a : ℝ) {t : ℝ}
    (hg : IntervalIntegrable g volume 0 t)
    (hj : ∀ j ∈ s, IntervalIntegrable (fun u => φ (u - c j)) volume 0 t) :
    ∫ u in (0 : ℝ)..t, (g u + a * ∑ j ∈ s, φ (u - c j)) =
      (∫ u in (0 : ℝ)..t, g u) + a * ∑ j ∈ s, ∫ u in (0 : ℝ)..t, φ (u - c j) := by
  rw [intervalIntegral.integral_add hg ((intervalIntegrable_fun_sum s hj).const_mul a),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hj]

/-- **Absolute continuity of `W_i` along lines** (L5351–L5352): for `t ∈ [0,1]`,
`W_i(X[t]) - W_i(X[0]) = ∫₀ᵗ ∂W_i(X[u]) du`. -/
theorem modW_line_sub (hΦper : Function.Periodic Φ 1) (hφper : Function.Periodic φ 1)
    (hΦsub : ∀ a b, Φ b - Φ a = ∫ u in a..b, φ u)
    (hφint : ∀ a b, IntervalIntegrable φ volume a b)
    (X : Configuration d N) (i : Fin N) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    modW J lam Φ k (lineCfg X i k t) i - modW J lam Φ k (lineCfg X i k 0) i =
      ∫ u in (0 : ℝ)..t, modDW J lam φ k (lineCfg X i k u) i := by
  have hp0 := fun ℓ => delWeights_nonneg J lam (coordT k X) i ℓ
  have hp1 := fun ℓ => delWeights_le_one J lam (coordT k X) i ℓ
  have hA := binCorr_fract_sub J _ hp0 hp1 (sum_delWeights J lam (coordT k X) i) ht0 ht1
  have hjint : ∀ j ∈ univ.erase i,
      IntervalIntegrable (fun u => φ (u - coordT k X j)) volume 0 t := fun j _ => by
    have := (hφint (0 - coordT k X j) (t - coordT k X j)).comp_sub_right (coordT k X j)
    simpa using this
  have hD : ∀ j ∈ univ.erase i, ∫ u in (0 : ℝ)..t, φ (u - coordT k X j) =
      Φ (t - coordT k X j) - Φ (0 - coordT k X j) := by
    intro j _
    rw [intervalIntegral.integral_comp_sub_right, hΦsub]
  have hI : ∫ u in (0 : ℝ)..t, modDW J lam φ k (lineCfg X i k u) i =
      ∫ u in (0 : ℝ)..t, (binSlope J (delWeights J lam (coordT k X) i) (Int.fract u) +
        (N : ℝ)⁻¹ * ∑ j ∈ univ.erase i, φ (u - coordT k X j)) :=
    intervalIntegral.integral_congr fun u _ => modDW_lineCfg J lam k hφper X i u
  rw [hI, integral_split_aux _ _ _ _
      (intervalIntegrable_binSlope_fract J _ hp0 hp1 0 t) hjint,
    ← hA, Finset.sum_congr rfl hD, Finset.sum_sub_distrib,
    modW_lineCfg J lam k hΦper X i t, modW_lineCfg J lam k hΦper X i 0]
  ring

/-- `|D_i| ≤ 1` and `|W_i| ≤ 2` when `|Φ| ≤ 1`. -/
lemma abs_corrD_le (hΦ : ∀ x, |Φ x| ≤ 1) (t : Fin N → ℝ) (i : Fin N) : |corrD Φ t i| ≤ 1 := by
  unfold corrD
  have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos i
  rw [abs_mul, abs_inv, abs_of_pos hN, inv_mul_le_iff₀ hN]
  calc |∑ j ∈ univ.erase i, Φ (t i - t j)| ≤ ∑ j ∈ univ.erase i, |Φ (t i - t j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ univ.erase i, (1 : ℝ) := Finset.sum_le_sum fun j _ => hΦ _
    _ ≤ N := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (mem_univ _),
          card_univ, Fintype.card_fin]
        exact_mod_cast Nat.sub_le N 1
    _ = N * 1 := (mul_one _).symm

lemma abs_modW_le (hΦ : ∀ x, |Φ x| ≤ 1) (X : Configuration d N) (i : Fin N) :
    |modW J lam Φ k X i| ≤ 2 := by
  unfold modW
  have hA := (rough_velocity_bounds J lam (coordT k X) (fun j => coordT_mem k X j) i).1
  have hD := abs_corrD_le hΦ (coordT k X) i
  calc |binCorr J (delWeights J lam (coordT k X) i) (coordT k X i) + corrD Φ (coordT k X) i|
      ≤ |binCorr J (delWeights J lam (coordT k X) i) (coordT k X i)| +
          |corrD Φ (coordT k X) i| := abs_add_le _ _
    _ ≤ 2 := by linarith

/-! ### Measurability -/

lemma measurable_binVec :
    Measurable fun X : Configuration d N => fun j => binIndex J (coordT k X j) :=
  measurable_pi_lambda _ fun j => (measurable_binIndex J).comp (measurable_coordT k j)

lemma measurable_delWeights (i : Fin N) (ℓ : Fin J) :
    Measurable fun X : Configuration d N => delWeights J lam (coordT k X) i ℓ := by
  have h : (fun X : Configuration d N => delWeights J lam (coordT k X) i ℓ) =
      (fun b : Fin N → Fin J => softmaxWeight lam (binCountDel b i) ℓ) ∘
        (fun X : Configuration d N => fun j => binIndex J (coordT k X j)) := rfl
  rw [h]
  exact (measurable_of_countable _).comp (measurable_binVec J k)

lemma measurable_corrD (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ) (i : Fin N) :
    Measurable fun X : Configuration d N => corrD Ψ (coordT k X) i := by
  unfold corrD
  exact measurable_const.mul (Finset.measurable_sum _ fun j _ =>
    hΨ.comp ((measurable_coordT k i).sub (measurable_coordT k j)))

lemma measurable_modW (hΦm : Measurable Φ) (i : Fin N) :
    Measurable fun X : Configuration d N => modW J lam Φ k X i := by
  unfold modW binCorr
  refine (Finset.measurable_sum _ fun ℓ _ => ?_).sub (measurable_coordT k i) |>.add
    (measurable_corrD k Φ hΦm i)
  exact (measurable_delWeights J lam k i ℓ).mul
    ((continuous_binRamp J ℓ).measurable.comp (measurable_coordT k i))

lemma measurable_modDW (hφm : Measurable φ) (i : Fin N) :
    Measurable fun X : Configuration d N => modDW J lam φ k X i := by
  unfold modDW binSlope
  have h : (fun X : Configuration d N =>
      delWeights J lam (coordT k X) i (binIndex J (coordT k X i))) =
      (fun b : Fin N → Fin J => softmaxWeight lam (binCountDel b i) (b i)) ∘
        (fun X : Configuration d N => fun j => binIndex J (coordT k X j)) := rfl
  refine ((measurable_const.mul ?_).sub measurable_const).add (measurable_corrD k φ hφm i)
  rw [h]
  exact (measurable_of_countable _).comp (measurable_binVec J k)

/-- Per-line integrability and `L¹` bound of `∂W_i` over one period. -/
lemma modDW_line_integrable (hφper : Function.Periodic φ 1)
    (hφint : ∀ a b, IntervalIntegrable φ volume a b) {Cφ : ℝ}
    (hCφ : ∀ c : ℝ, ∫ u in (0 : ℝ)..1, |φ (u - c)| ≤ Cφ)
    (X : Configuration d N) (i : Fin N) :
    IntervalIntegrable (fun u => modDW J lam φ k (lineCfg X i k u) i) volume 0 1 ∧
      ∫ u in (0 : ℝ)..1, |modDW J lam φ k (lineCfg X i k u) i| ≤ (J + 1) + Cφ := by
  set p := delWeights J lam (coordT k X) i
  have hp0 : ∀ ℓ, 0 ≤ p ℓ := fun ℓ => delWeights_nonneg J lam _ i ℓ
  have hp1 : ∀ ℓ, p ℓ ≤ 1 := fun ℓ => delWeights_le_one J lam _ i ℓ
  have hDW : (fun u => modDW J lam φ k (lineCfg X i k u) i) = fun u =>
      binSlope J p (Int.fract u) + (N : ℝ)⁻¹ * ∑ j ∈ univ.erase i, φ (u - coordT k X j) := by
    funext u
    unfold modDW
    rw [delWeights_lineCfg, coordT_lineCfg_self, corrD_lineCfg k X i u φ hφper]
  have hAint : IntervalIntegrable (fun u => binSlope J p (Int.fract u)) volume 0 1 :=
    (intervalIntegrable_const (c := (J : ℝ) + 1)).mono_fun'
      ((measurable_binSlope J p).comp measurable_fract).aestronglyMeasurable
      (ae_of_all _ fun u => by
        simpa [Real.norm_eq_abs] using abs_binSlope_le J p hp0 hp1 (Int.fract u))
  have hjint : ∀ j ∈ univ.erase i,
      IntervalIntegrable (fun u => φ (u - coordT k X j)) volume 0 1 := fun j _ => by
    have := (hφint (0 - coordT k X j) (1 - coordT k X j)).comp_sub_right (coordT k X j)
    simpa using this
  have hSint : IntervalIntegrable
      (fun u => (N : ℝ)⁻¹ * ∑ j ∈ univ.erase i, φ (u - coordT k X j)) volume 0 1 :=
    (intervalIntegrable_fun_sum _ hjint).const_mul _
  refine ⟨hDW ▸ hAint.add hSint, ?_⟩
  simp only [modDW_lineCfg J lam k hφper X i]
  have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos i
  have hcard : ((univ.erase i).card : ℝ) ≤ N := by
    rw [Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    exact_mod_cast Nat.sub_le N 1
  have hCφ0 : 0 ≤ Cφ := (intervalIntegral.integral_nonneg zero_le_one
    (fun u _ => abs_nonneg (φ (u - 0)))).trans (hCφ 0)
  have hjabs : ∀ j ∈ univ.erase i,
      IntervalIntegrable (fun u => |φ (u - coordT k X j)|) volume 0 1 := fun j hj =>
    (hjint j hj).abs
  calc ∫ u in (0 : ℝ)..1, |binSlope J p (Int.fract u) +
        (N : ℝ)⁻¹ * ∑ j ∈ univ.erase i, φ (u - coordT k X j)|
      ≤ ∫ u in (0 : ℝ)..1, ((J + 1 : ℝ) +
          (N : ℝ)⁻¹ * ∑ j ∈ univ.erase i, |φ (u - coordT k X j)|) := by
        refine intervalIntegral.integral_mono_on zero_le_one (hAint.add hSint).abs
          (intervalIntegrable_const.add ((intervalIntegrable_fun_sum _ hjabs).const_mul _))
          (fun u _ => ?_)
        refine (abs_add_le _ _).trans (add_le_add (abs_binSlope_le J p hp0 hp1 _) ?_)
        rw [abs_mul, abs_inv, abs_of_pos hN]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = (J + 1 : ℝ) + (N : ℝ)⁻¹ * ∑ j ∈ univ.erase i, ∫ u in (0 : ℝ)..1, |φ (u - coordT k X j)| := by
        rw [intervalIntegral.integral_add intervalIntegrable_const
          ((intervalIntegrable_fun_sum _ hjabs).const_mul _), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum hjabs]
        simp
    _ ≤ (J + 1 : ℝ) + (N : ℝ)⁻¹ * ∑ j ∈ univ.erase i, Cφ := by
        gcongr with j hj
        exact hCφ _
    _ ≤ (J + 1 : ℝ) + Cφ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have : (N : ℝ)⁻¹ * (((univ.erase i).card : ℝ) * Cφ) ≤ Cφ := by
          rw [inv_mul_le_iff₀ hN]
          exact mul_le_mul_of_nonneg_right hcard hCφ0
        linarith

/-! ### The rank inequality for `W` (L5380–L5393) -/

/-- `D_j - D_i ≥ -δ`, `δ = {t_j - t_i}`: the common function `t ↦ N⁻¹ ∑_ℓ Φ(t - t_ℓ)` has
slope `≥ -1` and takes the values `D_i, D_j` at `t_i, t_j` since `Φ(0) = 0`. -/
lemma corrD_rank (hΦper : Function.Periodic Φ 1) (hΦ0 : Φ 0 = 0)
    (hΦinc : ∀ a b, a ≤ b → -(b - a) ≤ Φ b - Φ a) (t : Fin N → ℝ) (i j : Fin N) :
    -Int.fract (t j - t i) ≤ corrD Φ t j - corrD Φ t i := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos i
  set G : ℝ → ℝ := fun x => (N : ℝ)⁻¹ * ∑ ℓ, Φ (x - t ℓ) with hG
  have hGm : ∀ m, corrD Φ t m = G (t m) := by
    intro m
    simp only [corrD, hG]
    rw [← Finset.add_sum_erase _ _ (mem_univ m), sub_self, hΦ0, zero_add]
  set δ := Int.fract (t j - t i)
  have hδ0 : 0 ≤ δ := Int.fract_nonneg _
  have htj : G (t j) = G (t i + δ) := by
    simp only [hG]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have : t j - t ℓ = (t i + δ - t ℓ) - ((-⌊t j - t i⌋ : ℤ) : ℝ) * 1 := by
      simp only [δ, Int.fract]; push_cast; ring
    rw [this, hΦper.sub_int_mul_eq]
  rw [hGm, hGm, htj]
  simp only [hG]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hsum : ∑ ℓ, (-δ) ≤ ∑ ℓ, (Φ (t i + δ - t ℓ) - Φ (t i - t ℓ)) :=
    Finset.sum_le_sum fun ℓ _ => by
      have := hΦinc (t i - t ℓ) (t i + δ - t ℓ) (by linarith)
      simpa [show t i + δ - t ℓ - (t i - t ℓ) = δ by ring] using this
  rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have : (N : ℝ)⁻¹ * (N * (-δ)) = -δ := by field_simp
  calc -δ = (N : ℝ)⁻¹ * (N * (-δ)) := this.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- `W_j - W_i ≥ -2δ`, `δ = {t_j - t_i}` (L5393, using `eq:rough-A-rank`). -/
theorem modW_rank (hlam : 0 ≤ lam) (hΦper : Function.Periodic Φ 1) (hΦ0 : Φ 0 = 0)
    (hΦinc : ∀ a b, a ≤ b → -(b - a) ≤ Φ b - Φ a) (X : Configuration d N) (i j : Fin N) :
    -2 * Int.fract (coordT k X j - coordT k X i) ≤ modW J lam Φ k X j - modW J lam Φ k X i := by
  have hA := rough_A_rank J lam hlam (coordT k X) (fun m => coordT_mem k X m) i j
  have hD := corrD_rank hΦper hΦ0 hΦinc (coordT k X) i j
  unfold modW
  linarith

end Velocity

end RieszPoincare.Providers.PlanarModulus
