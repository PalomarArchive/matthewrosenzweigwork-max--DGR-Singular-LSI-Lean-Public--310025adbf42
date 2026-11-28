import RieszPoincare.Providers.FixedNTens.Basic
import RieszPoincare.Providers.TagEuclid.Model
import Mathlib.Algebra.Order.Chebyshev

/-!
# Geometric steps of the kernel-free fixed-`n` tensorization (lane E-38)

* `goodSet r X = G(X)`: configurations `Z` with pairwise separation `≥ r` (i.e. `Z ∈ E_r`,
  source L3716) and at distance `≥ r` from every site of `X`;
* `measure_goodSet_inter_ge` — the **measure lower bound** `σ^{⊗n}(G(X) ∩ G(X')) ≥ 1/2`
  (union bound over `≤ 3n²` balls; the source's sequential bound gives `2^{-n}`, L3731–L3733);
* `gasW_le_path` — the **weight comparison** along the path: for `Z ∈ G(X)` the weight of `X` is
  at most `e^{K}` times the weight of the `k`-th path point times the tag weight of the new site
  (L3729–L3730, "each heat-bath density … is bounded below by `e^{-B b_{d,s} r^{-s}}`").
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace RieszPoincare.Providers.FixedNTens

open RieszPoincare.Providers.TagEuclid RieszPoincare.Providers.EuclidBulk

variable {d : ℕ}

/-- `G(X)`: pairwise `r`-separated configurations at distance `≥ r` from all sites of `X`. -/
def goodSet {n : ℕ} (r : ℝ) (X : Fin n → OneParticle d) : Set (Fin n → OneParticle d) :=
  {Z | (∀ a b, a ≠ b → r ≤ ‖Z a - Z b‖) ∧ ∀ a l, r ≤ ‖Z a - X l‖}

/-- The pairs `(X, Z)` with `Z ∈ G(X)`. -/
def goodPairs {n : ℕ} (r : ℝ) : Set ((Fin n → OneParticle d) × (Fin n → OneParticle d)) :=
  {p | p.2 ∈ goodSet r p.1}

lemma isClosed_goodPairs {n : ℕ} (r : ℝ) : IsClosed (goodPairs (d := d) (n := n) r) := by
  have h : goodPairs (d := d) (n := n) r =
      (⋂ a : Fin n, ⋂ b : Fin n, {p : (Fin n → OneParticle d) × (Fin n → OneParticle d) |
        a ≠ b → r ≤ ‖p.2 a - p.2 b‖}) ∩
      ⋂ a : Fin n, ⋂ l : Fin n, {p : (Fin n → OneParticle d) × (Fin n → OneParticle d) |
        r ≤ ‖p.2 a - p.1 l‖} := by
    ext p
    simp only [goodPairs, goodSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [h]
  refine IsClosed.inter (isClosed_iInter fun a => isClosed_iInter fun b => ?_)
    (isClosed_iInter fun a => isClosed_iInter fun l => isClosed_le continuous_const (by fun_prop))
  by_cases hab : a = b
  · have : {p : (Fin n → OneParticle d) × (Fin n → OneParticle d) |
        a ≠ b → r ≤ ‖p.2 a - p.2 b‖} = Set.univ := by
      ext p; simp [hab]
    rw [this]; exact isClosed_univ
  · have : {p : (Fin n → OneParticle d) × (Fin n → OneParticle d) |
        a ≠ b → r ≤ ‖p.2 a - p.2 b‖} = {p | r ≤ ‖p.2 a - p.2 b‖} := by
      ext p; simp [hab]
    rw [this]; exact isClosed_le continuous_const (by fun_prop)

lemma measurableSet_goodPairs {n : ℕ} (r : ℝ) :
    MeasurableSet (goodPairs (d := d) (n := n) r) :=
  (isClosed_goodPairs r).measurableSet

lemma measurableSet_goodSet {n : ℕ} (r : ℝ) (X : Fin n → OneParticle d) :
    MeasurableSet (goodSet r X) :=
  measurable_prodMk_left (measurableSet_goodPairs (d := d) (n := n) r)

lemma indicator_goodSet {n : ℕ} (r : ℝ) (X Z : Fin n → OneParticle d) :
    (goodSet r X).indicator (1 : (Fin n → OneParticle d) → ℝ≥0∞) Z =
      (goodPairs r).indicator 1 (X, Z) := by
  by_cases h : Z ∈ goodSet r X
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show (X, Z) ∈ goodPairs r from h)]
    rfl
  · rw [Set.indicator_of_notMem h,
      Set.indicator_of_notMem (show (X, Z) ∉ goodPairs r from h)]

/-! ### The measure lower bound -/

section Measure

variable (σ : Measure (OneParticle d)) [IsProbabilityMeasure σ]

lemma measure_pi_near_point {m : ℕ} {r : ℝ} {ε : ℝ≥0∞}
    (hball : ∀ p, σ (Metric.ball p r) ≤ ε) (a : Fin (m + 1)) (p : OneParticle d) :
    (Measure.pi fun _ : Fin (m + 1) => σ) {Z | ‖Z a - p‖ < r} ≤ ε := by
  have h : {Z : Fin (m + 1) → OneParticle d | ‖Z a - p‖ < r} =
      Function.eval a ⁻¹' Metric.ball p r := by
    ext Z; simp [dist_eq_norm]
  rw [h, (measurePreserving_eval (fun _ : Fin (m + 1) => σ) a).measure_preimage
    measurableSet_ball.nullMeasurableSet]
  exact hball p

lemma measure_pi_near_pair {m : ℕ} {r : ℝ} {ε : ℝ≥0∞}
    (hball : ∀ p, σ (Metric.ball p r) ≤ ε) (a b : Fin (m + 1)) :
    (Measure.pi fun _ : Fin (m + 1) => σ) {Z | a ≠ b ∧ ‖Z a - Z b‖ < r} ≤ ε := by
  by_cases hab : a = b
  · have : {Z : Fin (m + 1) → OneParticle d | a ≠ b ∧ ‖Z a - Z b‖ < r} = ∅ := by
      ext Z; simp [hab]
    rw [this, measure_empty]; exact zero_le
  obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hab)
  set S := {Z : Fin (m + 1) → OneParticle d | ‖Z a - Z (a.succAbove b')‖ < r} with hSdef
  have hS0 : {Z : Fin (m + 1) → OneParticle d | a ≠ a.succAbove b' ∧
      ‖Z a - Z (a.succAbove b')‖ < r} = S := by
    ext Z; simp [hSdef, hab]
  have hS : MeasurableSet S :=
    measurableSet_lt (by fun_prop : Continuous fun Z : Fin (m + 1) → OneParticle d =>
      ‖Z a - Z (a.succAbove b')‖).measurable measurable_const
  have hind : Measurable (S.indicator (1 : (Fin (m + 1) → OneParticle d) → ℝ≥0∞)) :=
    measurable_one.indicator hS
  rw [hS0, ← lintegral_indicator_one hS, lintegral_ins σ a hind,
    lintegral_lintegral_swap (f := fun x Y' => S.indicator (1 : (Fin (m + 1) → OneParticle d) → ℝ≥0∞) (ins a x Y'))
      (hind.comp (measurable_ins a)).aemeasurable]
  calc ∫⁻ Y', ∫⁻ x, S.indicator 1 (ins a x Y') ∂σ ∂(Measure.pi fun _ : Fin m => σ)
      ≤ ∫⁻ _Y', ε ∂(Measure.pi fun _ : Fin m => σ) := by
        refine lintegral_mono fun Y' => ?_
        have hpt : ∀ x, S.indicator (1 : (Fin (m + 1) → OneParticle d) → ℝ≥0∞) (ins a x Y') =
            (Metric.ball (Y' b') r).indicator 1 x := by
          intro x
          simp only [Set.indicator_apply, hSdef, Set.mem_ofPred_eq, ins_apply_self,
            ins_apply_succAbove, Pi.one_apply]
          by_cases hx : ‖x - Y' b'‖ < r
          · rw [if_pos hx, Set.indicator_of_mem (by rwa [Metric.mem_ball, dist_eq_norm]),
              Pi.one_apply]
          · rw [if_neg hx, Set.indicator_of_notMem (by rwa [Metric.mem_ball, dist_eq_norm])]
        simp_rw [hpt]
        rw [lintegral_indicator_one measurableSet_ball]
        exact hball _
    _ = ε := by simp

/-- **Measure lower bound** (cf. L3731–L3733): if every `r`-ball has `σ`-mass `≤ ε` and
`3 n² ε ≤ 1/2`, then `σ^{⊗n}(G(X) ∩ G(X')) ≥ 1/2` for all `X, X'`. -/
theorem measure_goodSet_inter_ge {m : ℕ} {r ε : ℝ} (hε0 : 0 ≤ ε)
    (hball : ∀ p, σ (Metric.ball p r) ≤ ENNReal.ofReal ε)
    (hε : 3 * ((m : ℝ) + 1) ^ 2 * ε ≤ 1 / 2) (X X' : Fin (m + 1) → OneParticle d) :
    2⁻¹ ≤ (Measure.pi fun _ : Fin (m + 1) => σ) (goodSet r X ∩ goodSet r X') := by
  set π := Measure.pi fun _ : Fin (m + 1) => σ with hπ
  set S := goodSet r X ∩ goodSet r X' with hSdef
  let B1 : Fin (m + 1) → Fin (m + 1) → Set (Fin (m + 1) → OneParticle d) :=
    fun a b => {Z | a ≠ b ∧ ‖Z a - Z b‖ < r}
  let B2 : Fin (m + 1) → OneParticle d → Set (Fin (m + 1) → OneParticle d) :=
    fun a p => {Z | ‖Z a - p‖ < r}
  have hsub : Sᶜ ⊆ (⋃ a, ⋃ b, B1 a b) ∪ (⋃ a, ⋃ l, B2 a (X l)) ∪ ⋃ a, ⋃ l, B2 a (X' l) := by
    intro Z hZ
    by_contra hcon
    apply hZ
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    refine ⟨⟨fun a b hab => ?_, fun a l => ?_⟩, ⟨fun a b hab => ?_, fun a l => ?_⟩⟩
    · by_contra h; exact h1 a b ⟨hab, lt_of_not_ge h⟩
    · by_contra h; exact h2 a l (lt_of_not_ge h)
    · by_contra h; exact h1 a b ⟨hab, lt_of_not_ge h⟩
    · by_contra h; exact h3 a l (lt_of_not_ge h)
  have hc : π Sᶜ ≤ 2⁻¹ := by
    calc π Sᶜ ≤ π ((⋃ a, ⋃ b, B1 a b) ∪ (⋃ a, ⋃ l, B2 a (X l)) ∪ ⋃ a, ⋃ l, B2 a (X' l)) :=
          measure_mono hsub
      _ ≤ π (⋃ a, ⋃ b, B1 a b) + π (⋃ a, ⋃ l, B2 a (X l)) + π (⋃ a, ⋃ l, B2 a (X' l)) :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ (∑ a : Fin (m + 1), ∑ _b : Fin (m + 1), ENNReal.ofReal ε) +
            (∑ a : Fin (m + 1), ∑ _l : Fin (m + 1), ENNReal.ofReal ε) +
            (∑ a : Fin (m + 1), ∑ _l : Fin (m + 1), ENNReal.ofReal ε) := by
          gcongr
          · exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun a _ =>
              (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun b _ =>
                measure_pi_near_pair σ hball a b))
          · exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun a _ =>
              (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun l _ =>
                measure_pi_near_point σ hball a (X l)))
          · exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun a _ =>
              (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun l _ =>
                measure_pi_near_point σ hball a (X' l)))
      _ = ENNReal.ofReal (3 * ((m : ℝ) + 1) ^ 2 * ε) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hn : ((m + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((m : ℝ) + 1) := by
            rw [← ENNReal.ofReal_natCast]; push_cast; rfl
          rw [hn, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hε
      _ = 2⁻¹ := by
          rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have h1 : (1 : ℝ≥0∞) ≤ π S + 2⁻¹ := by
    calc (1 : ℝ≥0∞) = π (S ∪ Sᶜ) := by rw [Set.union_compl_self, measure_univ]
      _ ≤ π S + π Sᶜ := measure_union_le _ _
      _ ≤ π S + 2⁻¹ := add_le_add le_rfl hc
  have h2 : 1 - 2⁻¹ ≤ π S := tsub_le_iff_right.mpr h1
  rwa [ENNReal.one_sub_inv_two] at h2

end Measure

/-! ### The weight comparison along the path -/

section Weight

lemma rieszG_le_of_le {s bds r : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ bds) (hr : 0 < r)
    {x y : OneParticle d} (h : r ≤ ‖x - y‖) : rieszG s bds x y ≤ bds * r ^ (-s) := by
  unfold rieszG
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr h (by linarith)) hb

lemma pathPt_dist {n : ℕ} {r : ℝ} {X Z : Fin n → OneParticle d} (hZ : Z ∈ goodSet r X)
    (j : ℕ) (a b : Fin n) (hab : a ≠ b) : r ≤ ‖Z a - pathPt j X Z b‖ := by
  unfold pathPt
  split_ifs
  · exact hZ.1 a b hab
  · exact hZ.2 a b

lemma pairSum_pathPt_le {n : ℕ} {s bds r : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ bds) (hr : 0 < r)
    {X Z : Fin n → OneParticle d} (hZ : Z ∈ goodSet r X) (j : ℕ) :
    pairSum (rieszG s bds) (pathPt j X Z) ≤
      pairSum (rieszG s bds) X + (n : ℝ) ^ 2 * (bds * r ^ (-s)) := by
  have hc : 0 ≤ bds * r ^ (-s) := mul_nonneg hb (Real.rpow_nonneg hr.le _)
  unfold pairSum
  have hterm : ∀ a b : Fin n,
      (if a < b then rieszG s bds (pathPt j X Z a) (pathPt j X Z b) else 0) ≤
        (if a < b then rieszG s bds (X a) (X b) else 0) + bds * r ^ (-s) := by
    intro a b
    by_cases hab : a < b
    · simp only [if_pos hab]
      by_cases haj : (a : ℕ) < j
      · have h1 : pathPt j X Z a = Z a := by simp [pathPt, haj]
        rw [h1]
        exact (rieszG_le_of_le hs hb hr (pathPt_dist hZ j a b hab.ne)).trans
          (le_add_of_nonneg_left (rieszG_nonneg hb _ _))
      · have hbj : ¬ (b : ℕ) < j := by
          have : (a : ℕ) < b := hab
          omega
        have h1 : pathPt j X Z a = X a := by simp [pathPt, haj]
        have h2 : pathPt j X Z b = X b := by simp [pathPt, hbj]
        rw [h1, h2]
        exact le_add_of_nonneg_right hc
    · simp only [if_neg hab, zero_add]; exact hc
  calc (∑ a : Fin n, ∑ b : Fin n,
        if a < b then rieszG s bds (pathPt j X Z a) (pathPt j X Z b) else 0)
      ≤ ∑ a : Fin n, ∑ b : Fin n,
        ((if a < b then rieszG s bds (X a) (X b) else 0) + bds * r ^ (-s)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
    _ = (∑ a : Fin n, ∑ b : Fin n, if a < b then rieszG s bds (X a) (X b) else 0) +
          (n : ℝ) ^ 2 * (bds * r ^ (-s)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring

lemma tagSum_pathPt_le {m : ℕ} {s bds r : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ bds) (hr : 0 < r)
    {X Z : Fin (m + 1) → OneParticle d} (hZ : Z ∈ goodSet r X) (j : ℕ) (k : Fin (m + 1)) :
    ∑ i : Fin m, rieszG s bds (Z k) (pathPt j X Z (k.succAbove i)) ≤
      (m : ℝ) * (bds * r ^ (-s)) := by
  calc ∑ i : Fin m, rieszG s bds (Z k) (pathPt j X Z (k.succAbove i))
      ≤ ∑ _i : Fin m, bds * r ^ (-s) := Finset.sum_le_sum fun i _ =>
        rieszG_le_of_le hs hb hr (pathPt_dist hZ j k _ (Fin.succAbove_ne k i).symm)
    _ = (m : ℝ) * (bds * r ^ (-s)) := by simp

/-- **Weight comparison** (L3729–L3730): for `Z ∈ G(X)`, the gas weight of `X` is at most
`e^{θ((m+1)²+m) b r^{-s}}` times the weight of the path point `Y = pathPt j X Z` times the
tag weight `e^{-U_{Y,k}(Z_k)}` of the new site of label `k`. -/
theorem gasW_le_path {m : ℕ} {s bds θ r : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ bds) (hθ : 0 ≤ θ)
    (hr : 0 < r) (j : ℕ) (k : Fin (m + 1)) (X Z : Fin (m + 1) → OneParticle d) :
    gasW (rieszG s bds) θ X * (goodSet r X).indicator 1 Z ≤
      ENNReal.ofReal (Real.exp (θ * ((((m : ℝ) + 1) ^ 2 + m) * (bds * r ^ (-s))))) *
        (gasW (rieszG s bds) θ (pathPt j X Z) *
          tagW (rieszG s bds) θ (Z k) (fun i => pathPt j X Z (k.succAbove i))) := by
  by_cases hZ : Z ∈ goodSet r X
  · rw [Set.indicator_of_mem hZ, Pi.one_apply, mul_one]
    have h1 := pairSum_pathPt_le hs hb hr hZ j
    have h2 := tagSum_pathPt_le hs hb hr hZ j k
    push_cast at h1
    unfold gasW tagW
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h3 := mul_le_mul_of_nonneg_left h1 hθ
    have h4 := mul_le_mul_of_nonneg_left h2 hθ
    nlinarith
  · rw [Set.indicator_of_notMem hZ, mul_zero]; exact zero_le

end Weight

/-! ### Telescoping -/

/-- **Telescoping** along the single sweep: `|f(X) − f(Z)|² ≤ n ∑_k |f(Y_{k+1}) − f(Y_k)|²`. -/
theorem sq_sub_le_path {E : Type*} {n : ℕ} (h : (Fin n → E) → ℝ) (X Z : Fin n → E) :
    (h X - h Z) ^ 2 ≤
      (n : ℝ) * ∑ k : Fin n, (h (pathPt ((k : ℕ) + 1) X Z) - h (pathPt k X Z)) ^ 2 := by
  have htel : ∑ k : Fin n, (h (pathPt ((k : ℕ) + 1) X Z) - h (pathPt k X Z)) = h Z - h X := by
    rw [Fin.sum_univ_eq_sum_range (fun i => h (pathPt (i + 1) X Z) - h (pathPt i X Z)) n,
      Finset.sum_range_sub (fun i => h (pathPt i X Z)) n, pathPt_last, pathPt_zero]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun k : Fin n => h (pathPt ((k : ℕ) + 1) X Z) - h (pathPt k X Z))
  rw [htel, Finset.card_univ, Fintype.card_fin] at hcs
  calc (h X - h Z) ^ 2 = (h Z - h X) ^ 2 := by ring
    _ ≤ _ := hcs

end RieszPoincare.Providers.FixedNTens
