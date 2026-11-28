import RieszPoincare.Providers.WholeTail.Kraichnan.FieldDerivatives
import RieszPoincare.Providers.WholeTail.Kraichnan.IncrementTensorForm
import RieszPoincare.Providers.WholeTail.Kraichnan.AnnulusGibbs

/-!
# Exact split of the finite-frequency increment tensor (`prop:whole-tail#increment-comparison`)

For the fields of `eq:whole-tail-fields` with `1 ≤ |k| ≤ M` and `z = x − y`:

  `∑_w ((w(x)−w(y))·u)((w(x)−w(y))·v)
     = c_M (h(x)−h(y))² u·v + 2 h(x)h(y) ∫_{1≤|k|≤M} |k|^{-d-ξ}(1−cos k·z)(u·v − (k·u)(k·v)/|k|²) dk`.

The second integral is the homogeneous increment tensor of `incrementTensorForm` restricted to
the annulus.  Proof-route deviation (recorded): the source compares the field increments with the
homogeneous ones by an `L²`-norm error estimate (L2083–L2089); here the comparison is an exact
identity (from `cos a cos b + sin a sin b = cos(a−b)`), leaving only the envelope-variation term
`c_M (h(x)−h(y))²` and the frequency truncation `|k| < 1`, `|k| > M` of the homogeneous tensor.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RieszPoincare.WholeTail.Kraichnan

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

lemma sum_trig_incr (p q a b : ℝ) :
    ∑ c : Bool, (p * trig c a - q * trig c b) ^ 2 = (p - q) ^ 2 + 2 * p * q * (1 - Real.cos (a - b)) := by
  simp only [Fintype.sum_bool, trig, Real.cos_sub]
  have h1 := Real.cos_sq_add_sin_sq a
  have h2 := Real.cos_sq_add_sin_sq b
  linear_combination p ^ 2 * h1 + q ^ 2 * h2

lemma incr_pointwise {ξ M : ℝ} (h : (E n) → ℝ) (x y u v k : E n) :
    annInd M ‖k‖ * ∑ m, ∑ c, ⟪envField n ξ h k m c x - envField n ξ h k m c y, u⟫ *
        ⟪envField n ξ h k m c x - envField n ξ h k m c y, v⟫
      = (h x - h y) ^ 2 * (annInd M ‖k‖ * ∑ m, ∑ c, ⟪envField n ξ (fun _ => 1) k m c x, u⟫ *
          ⟪envField n ξ (fun _ => 1) k m c x, v⟫)
        + 2 * h x * h y * (annInd M ‖k‖ * incrIntegrand n ξ (x - y) u v k) := by
  by_cases hk : ‖k‖ ∈ Icc 1 M
  · have hk0 : k ≠ 0 := fun h0 => by simp [h0] at hk; linarith [hk.1]
    have hkp : 0 < ‖k‖ := norm_pos_iff.mpr hk0
    simp only [annInd, indicator_of_mem hk, one_mul]
    set A := ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ) / 2)
    have hA : A ^ 2 = ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hkp.le]; congr 1; push_cast; ring
    have hdiff : ∀ m c, envField n ξ h k m c x - envField n ξ h k m c y =
        (A * (h x * trig c ⟪k, x⟫ - h y * trig c ⟪k, y⟫)) • transv k m := by
      intro m c; unfold envField; rw [← sub_smul]; congr 1; ring
    have hone : ∀ m c, envField n ξ (fun _ => 1) k m c x = (A * trig c ⟪k, x⟫) • transv k m := by
      intro m c; unfold envField; congr 1; ring
    simp_rw [hdiff, hone, inner_smul_left, conj_trivial]
    have e1 : ∀ m, ∑ c : Bool, A * (h x * trig c ⟪k, x⟫ - h y * trig c ⟪k, y⟫) * ⟪transv k m, u⟫ *
        (A * (h x * trig c ⟪k, x⟫ - h y * trig c ⟪k, y⟫) * ⟪transv k m, v⟫)
        = A ^ 2 * ((h x - h y) ^ 2 + 2 * h x * h y * (1 - Real.cos ⟪k, x - y⟫)) *
          (⟪transv k m, u⟫ * ⟪transv k m, v⟫) := by
      intro m
      rw [inner_sub_right, ← sum_trig_incr, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by ring
    have e2 : ∀ m, ∑ c : Bool, A * trig c ⟪k, x⟫ * ⟪transv k m, u⟫ *
        (A * trig c ⟪k, x⟫ * ⟪transv k m, v⟫) = A ^ 2 * (⟪transv k m, u⟫ * ⟪transv k m, v⟫) := by
      intro m
      have := sum_trig_sq ⟪k, x⟫
      rw [Fintype.sum_bool] at this ⊢
      linear_combination (A ^ 2 * (⟪transv k m, u⟫ * ⟪transv k m, v⟫)) * this
    simp_rw [e1, e2, ← Finset.mul_sum, sum_transv k u v hk0]
    unfold incrIntegrand
    rw [hA]; ring
  · simp [annInd, indicator_of_notMem hk]

lemma integrable_annInd_incr (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (M : ℝ)
    (z u v : E n) : Integrable fun k : E n => annInd M ‖k‖ * incrIntegrand n ξ z u v k := by
  rcases eq_or_ne z 0 with hz | hz
  · subst hz; simp [incrIntegrand]
  · simp_rw [annInd_mul_eq_indicator M (incrIntegrand n ξ z u v)]
    exact (incrementTensorForm hn hξ0 hξ2 hz u v).1.indicator (measurableSet_annulus M)

/-- **Exact increment split.** -/
theorem wSum_increment (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (M : ℝ)
    (h : (E n) → ℝ) (x y u v : E n) :
    wSum n M (fun k m c => ⟪envField n ξ h k m c x - envField n ξ h k m c y, u⟫ *
        ⟪envField n ξ h k m c x - envField n ξ h k m c y, v⟫)
      = cM n ξ M * (h x - h y) ^ 2 * ⟪u, v⟫ +
        2 * h x * h y * ∫ k, annInd M ‖k‖ * incrIntegrand n ξ (x - y) u v k := by
  unfold wSum
  simp_rw [incr_pointwise h x y u v]
  have i1 := integrable_covTerm (n := n) hξ0.le M (fun _ => 1) x u v
  rw [integral_add (i1.const_mul _) ((integrable_annInd_incr hn hξ0 hξ2 M _ u v).const_mul _),
    integral_const_mul, integral_const_mul]
  have := fieldCovarianceA (n := n) hξ0.le M (fun _ => 1) x u v
  unfold wSum at this
  rw [this]; ring

end RieszPoincare.WholeTail.Kraichnan
