module

public import RieszPoincare.Providers.Chamber.Poincare

@[expose] public section

set_option autoImplicit false

/-!
# `lem:dilute`: objects and the energy bounds along the contraction flow

INTERNAL PROVIDER STATEMENTS (no frozen counterpart), source
`Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, `lem:dilute` L1325–L1403.

Encoding (as for `Chamber`): `n` labels in the unit cube of `ℝ^d` are `x : Fin n × Fin d → ℝ`,
`x (i, a)` the `a`-th coordinate of label `i`; `j0` is the distinguished first coordinate.

* `pdiff x i j = x_i - x_j ∈ ℝ^d` (Euclidean norm); `diluteH γ G x = (γ/n) ∑_{i<j} G(x_i - x_j)`
  (`H_0`, L1327–L1328); `gradSq f x = |∇f(x)|²`; `permP σ` relabels whole particles.
* `flowT j0 v` is `T_v` (L1362–L1363): `t_j ↦ (1-v) t_j + v (j - 1/2)/n` (here `j` is
  `0`-indexed, so the target is `(j + 1/2)/n`), transverse coordinates fixed.
* `diluteH_flowT_le` (`lem:dilute#contraction-flow`, first display L1367–L1370):
  `H_0(T_v X) - H_0(X) ≤ γ n (c n^s + 2 C_0)` on the chamber.
* `diluteH_flowT_end_le` (second display): `H_0(T_v X) ≤ γ n (c (n/v)^s + C_0)` for `v > 0`.
-/

open MeasureTheory Set
open RieszPoincare.Providers.Chamber

namespace RieszPoincare.Providers.SmoothCase.Micro

variable {n d : ℕ}

/-- `x_i - x_j ∈ ℝ^d`. -/
def pdiff (x : Fin n × Fin d → ℝ) (i j : Fin n) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun a => x (i, a) - x (j, a))

/-- `H_0 = (γ/n) ∑_{i<j} G(x_i - x_j)` (L1327–L1328). -/
noncomputable def diluteH (γ : ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin n × Fin d → ℝ) :
    ℝ :=
  γ / n * ∑ i : Fin n, ∑ j : Fin n, if i < j then G (pdiff x i j) else 0

/-- `|∇f(x)|² = ∑_p (∂_p f(x))²`. -/
noncomputable def gradSq (f : (Fin n × Fin d → ℝ) → ℝ) (x : Fin n × Fin d → ℝ) : ℝ :=
  ∑ p, (fderiv ℝ f x (Pi.single p 1)) ^ 2

/-- Relabel whole particles: `(permP σ x)_i = x_{σ i}`. -/
def permP (σ : Equiv.Perm (Fin n)) (x : Fin n × Fin d → ℝ) : Fin n × Fin d → ℝ :=
  fun p => x (σ p.1, p.2)

/-- The deformation `T_v` (L1362–L1363). -/
noncomputable def flowT (j0 : Fin d) (v : ℝ) (x : Fin n × Fin d → ℝ) : Fin n × Fin d → ℝ :=
  fun p => if p.2 = j0 then (1 - v) * x p + v * ((((p.1 : ℕ) : ℝ) + 1 / 2) / n) else x p

lemma pdiff_apply (x : Fin n × Fin d → ℝ) (i j : Fin n) (a : Fin d) :
    pdiff x i j a = x (i, a) - x (j, a) := rfl

lemma norm_pdiff_ge (x : Fin n × Fin d → ℝ) (i j : Fin n) (a : Fin d) :
    |x (i, a) - x (j, a)| ≤ ‖pdiff x i j‖ := by
  have := PiLp.norm_apply_le (pdiff x i j) a
  rwa [pdiff_apply, Real.norm_eq_abs] at this

/-- If one coordinate grows in absolute value and the others agree, the norm grows. -/
lemma norm_le_norm_of_coord {z z' : EuclideanSpace ℝ (Fin d)} (a0 : Fin d)
    (h0 : |z a0| ≤ |z' a0|) (h : ∀ a, a ≠ a0 → z a = z' a) : ‖z‖ ≤ ‖z'‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
  by_cases ha : a = a0
  · subst ha
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [Real.norm_eq_abs] using h0) 2
  · rw [h a ha]

variable (j0 : Fin d)

lemma flowT_first (v : ℝ) (x : Fin n × Fin d → ℝ) (i : Fin n) :
    flowT j0 v x (i, j0) = (1 - v) * x (i, j0) + v * ((((i : ℕ) : ℝ) + 1 / 2) / n) := by
  simp [flowT]

lemma flowT_other (v : ℝ) (x : Fin n × Fin d → ℝ) (i : Fin n) {a : Fin d} (ha : a ≠ j0) :
    flowT j0 v x (i, a) = x (i, a) := by
  simp [flowT, ha]

/-- The first-coordinate gap of a pair `i < j` after the flow. -/
lemma flowT_gap (v : ℝ) (x : Fin n × Fin d → ℝ) (i j : Fin n) :
    flowT j0 v x (j, j0) - flowT j0 v x (i, j0) =
      (1 - v) * (x (j, j0) - x (i, j0)) + v * ((((j : ℕ) : ℝ) - (i : ℕ)) / n) := by
  rw [flowT_first, flowT_first]; ring

lemma rank_gap_ge (hn : 1 ≤ n) {i j : Fin n} (hij : i < j) :
    1 / (n : ℝ) ≤ (((j : ℕ) : ℝ) - (i : ℕ)) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : (1 : ℝ) ≤ ((j : ℕ) : ℝ) - (i : ℕ) := by
    have : (i : ℕ) + 1 ≤ (j : ℕ) := hij
    have : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  exact div_le_div_of_nonneg_right this hn0.le

section Kernel

variable {G : EuclideanSpace ℝ (Fin d) → ℝ} {s c C₀ : ℝ}

/-- `G(z') ≤ c δ^{-s} + C_0` once `|z'| ≥ δ > 0`. -/
lemma G_le_of_norm_ge (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hG : ∀ z, z ≠ 0 → |G z - c * ‖z‖ ^ (-s)| ≤ C₀) {z : EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    (hδ : 0 < δ) (hz : δ ≤ ‖z‖) : G z ≤ c * δ ^ (-s) + C₀ := by
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; linarith
  have h1 := (abs_le.1 (hG z hz0)).2
  have h2 : ‖z‖ ^ (-s) ≤ δ ^ (-s) := Real.rpow_le_rpow_of_nonpos hδ hz (by linarith)
  nlinarith

end Kernel

variable {G : EuclideanSpace ℝ (Fin d) → ℝ} {s c C₀ : ℝ}

/-- Pair comparison along the flow (L1365–L1367): a first-coordinate gap of rank difference `k`
shrinks only while it is at least `k/n`; an increasing gap increases the full distance. -/
lemma G_flowT_le (hn : 1 ≤ n) (hs : 0 ≤ s) (hc : 0 ≤ c) (hG0 : ∀ z, 0 ≤ G z)
    (hG : ∀ z, z ≠ 0 → |G z - c * ‖z‖ ^ (-s)| ≤ C₀) {x : Fin n × Fin d → ℝ}
    (hx : x ∈ chamberJ j0) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {i j : Fin n} (hij : i < j) :
    G (pdiff (flowT j0 v x) i j) ≤ G (pdiff x i j) + (c * (n : ℝ) ^ s + 2 * C₀) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hC₀ : 0 ≤ C₀ := le_trans (abs_nonneg _) (hG (WithLp.toLp 2 (Pi.single j0 1)) (by
    intro h
    have := congrArg (fun w : EuclideanSpace ℝ (Fin d) => w j0) h
    simp at this))
  set z := pdiff x i j
  set z' := pdiff (flowT j0 v x) i j
  set Δ := x (j, j0) - x (i, j0) with hΔ
  set k := (((j : ℕ) : ℝ) - (i : ℕ)) / n with hk
  have hΔ0 : 0 < Δ := by
    have := hx.2 hij
    simp only [firstCoords] at this
    linarith
  have hk1 := rank_gap_ge hn hij
  have hz0 : z j0 = -Δ := by simp [z, pdiff_apply, hΔ]
  have hz'0 : z' j0 = -((1 - v) * Δ + v * k) := by
    simp only [z', pdiff_apply]
    have := flowT_gap j0 v x i j
    rw [← hΔ, ← hk] at this
    linarith
  have hothers : ∀ a, a ≠ j0 → z a = z' a := fun a ha => by
    simp only [z, z', pdiff_apply, flowT_other j0 v x _ ha]
  have hns : 0 ≤ c * (n : ℝ) ^ s := mul_nonneg hc (by positivity)
  rcases le_total Δ k with hle | hle
  · -- the gap grows: `|z| ≤ |z'|`
    have hgrow : Δ ≤ (1 - v) * Δ + v * k := by nlinarith [mul_nonneg hv0 (sub_nonneg.2 hle)]
    have hnorm : ‖z‖ ≤ ‖z'‖ := norm_le_norm_of_coord j0 (by
      rw [hz0, hz'0, abs_neg, abs_neg, abs_of_pos hΔ0, abs_of_pos (by linarith)]; exact hgrow)
      hothers
    have hzpos : 0 < ‖z‖ := by
      have := norm_pdiff_ge x i j j0
      rw [abs_sub_comm] at this
      have : Δ ≤ ‖z‖ := by rw [abs_of_pos hΔ0] at this; exact this
      linarith
    have hz'ne : z' ≠ 0 := fun h => by rw [h, norm_zero] at hnorm; linarith
    have hzne : z ≠ 0 := fun h => by rw [h, norm_zero] at hzpos; linarith
    have h1 := (abs_le.1 (hG z' hz'ne)).2
    have h2 := (abs_le.1 (hG z hzne)).1
    have h3 : ‖z'‖ ^ (-s) ≤ ‖z‖ ^ (-s) := Real.rpow_le_rpow_of_nonpos hzpos hnorm (by linarith)
    nlinarith
  · -- the gap stays at least `k ≥ 1/n`
    have hk' : k ≤ (1 - v) * Δ + v * k := by
      nlinarith [mul_nonneg (sub_nonneg.2 hv1) (sub_nonneg.2 hle)]
    have hnorm : 1 / (n : ℝ) ≤ ‖z'‖ := by
      have := PiLp.norm_apply_le z' j0
      have hpos : 0 < 1 / (n : ℝ) := by positivity
      rw [hz'0, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)] at this
      linarith
    have := G_le_of_norm_ge hs hc hG (by positivity) hnorm
    rw [one_div, Real.inv_rpow hn0.le, ← Real.rpow_neg hn0.le, neg_neg] at this
    linarith [hG0 z]

/-- Endpoint pair bound (L1371–L1373): for `v > 0` every first-coordinate gap is at least
`v k / n ≥ v / n`. -/
lemma G_flowT_end_le (hn : 1 ≤ n) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hG : ∀ z, z ≠ 0 → |G z - c * ‖z‖ ^ (-s)| ≤ C₀) {x : Fin n × Fin d → ℝ}
    (hx : x ∈ chamberJ j0) {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) {i j : Fin n} (hij : i < j) :
    G (pdiff (flowT j0 v x) i j) ≤ c * ((n : ℝ) / v) ^ s + C₀ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set z' := pdiff (flowT j0 v x) i j
  set Δ := x (j, j0) - x (i, j0) with hΔ
  set k := (((j : ℕ) : ℝ) - (i : ℕ)) / n with hk
  have hΔ0 : 0 < Δ := by
    have := hx.2 hij
    simp only [firstCoords] at this
    linarith
  have hk1 := rank_gap_ge hn hij
  have hz'0 : z' j0 = -((1 - v) * Δ + v * k) := by
    simp only [z', pdiff_apply]
    have := flowT_gap j0 v x i j
    rw [← hΔ, ← hk] at this
    linarith
  have hlow : v / n ≤ (1 - v) * Δ + v * k := by
    have : v * (1 / (n : ℝ)) ≤ v * k := mul_le_mul_of_nonneg_left hk1 hv0.le
    have : 0 ≤ (1 - v) * Δ := mul_nonneg (by linarith) hΔ0.le
    rw [div_eq_mul_one_div v]; linarith
  have hnorm : v / n ≤ ‖z'‖ := by
    have := PiLp.norm_apply_le z' j0
    rw [hz'0, Real.norm_eq_abs, abs_neg, abs_of_pos (lt_of_lt_of_le (by positivity) hlow)] at this
    linarith
  have := G_le_of_norm_ge hs hc hG (by positivity) hnorm
  rwa [show (v / n) ^ (-s) = ((n : ℝ) / v) ^ s by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]] at this

/-- Sum of a pair bound over ordered pairs. -/
lemma pairSum_le {F F' : Fin n → Fin n → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i j, i < j → F' i j ≤ F i j + K) :
    (∑ i : Fin n, ∑ j : Fin n, if i < j then F' i j else 0) ≤
      (∑ i : Fin n, ∑ j : Fin n, if i < j then F i j else 0) + (n : ℝ) ^ 2 * K := by
  have : (n : ℝ) ^ 2 * K = ∑ i : Fin n, ∑ j : Fin n, K := by
    simp [Finset.sum_const, Finset.card_univ]; ring
  rw [this, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with hij
  · exact h i j hij
  · linarith

lemma pairSum_le_const {F' : Fin n → Fin n → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i j, i < j → F' i j ≤ K) :
    (∑ i : Fin n, ∑ j : Fin n, if i < j then F' i j else 0) ≤ (n : ℝ) ^ 2 * K := by
  have := pairSum_le (F := fun _ _ => (0 : ℝ)) hK (fun i j hij => by simpa using h i j hij)
  simpa using this

/-- **`lem:dilute#contraction-flow`, energy increment** (L1367–L1370):
`H_0(T_v X) - H_0(X) ≤ γ n (c n^s + 2 C_0)` on the chamber, `0 ≤ v ≤ 1`. -/
theorem diluteH_flowT_le (hn : 1 ≤ n) (hs : 0 ≤ s) (hc : 0 ≤ c) (hG0 : ∀ z, 0 ≤ G z)
    (hG : ∀ z, z ≠ 0 → |G z - c * ‖z‖ ^ (-s)| ≤ C₀) {γ : ℝ} (hγ : 0 ≤ γ)
    {x : Fin n × Fin d → ℝ} (hx : x ∈ chamberJ j0) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    diluteH γ G (flowT j0 v x) ≤ diluteH γ G x + γ * n * (c * (n : ℝ) ^ s + 2 * C₀) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hC₀ : 0 ≤ C₀ := le_trans (abs_nonneg _) (hG (WithLp.toLp 2 (Pi.single j0 1)) (by
    intro h
    have := congrArg (fun w : EuclideanSpace ℝ (Fin d) => w j0) h
    simp at this))
  have hK : 0 ≤ c * (n : ℝ) ^ s + 2 * C₀ :=
    add_nonneg (mul_nonneg hc (by positivity)) (by linarith)
  have := pairSum_le hK fun i j hij => G_flowT_le j0 hn hs hc hG0 hG hx hv0 hv1 hij
  unfold diluteH
  have hγn : 0 ≤ γ / n := by positivity
  calc γ / n * ∑ i : Fin n, ∑ j : Fin n, (if i < j then G (pdiff (flowT j0 v x) i j) else 0)
      ≤ γ / n * ((∑ i : Fin n, ∑ j : Fin n, if i < j then G (pdiff x i j) else 0) +
          (n : ℝ) ^ 2 * (c * (n : ℝ) ^ s + 2 * C₀)) := mul_le_mul_of_nonneg_left this hγn
    _ = _ := by field_simp

/-- **`lem:dilute#contraction-flow`, endpoint energy** (L1370–L1373):
`0 ≤ H_0(T_v X) ≤ γ n (c (n/v)^s + C_0)` on the chamber, `0 < v ≤ 1`. -/
theorem diluteH_flowT_end_le (hn : 1 ≤ n) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hG : ∀ z, z ≠ 0 → |G z - c * ‖z‖ ^ (-s)| ≤ C₀) {γ : ℝ} (hγ : 0 ≤ γ)
    {x : Fin n × Fin d → ℝ} (hx : x ∈ chamberJ j0) {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    diluteH γ G (flowT j0 v x) ≤ γ * n * (c * ((n : ℝ) / v) ^ s + C₀) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hC₀ : 0 ≤ C₀ := le_trans (abs_nonneg _) (hG (WithLp.toLp 2 (Pi.single j0 1)) (by
    intro h
    have := congrArg (fun w : EuclideanSpace ℝ (Fin d) => w j0) h
    simp at this))
  have hK : 0 ≤ c * ((n : ℝ) / v) ^ s + C₀ :=
    add_nonneg (mul_nonneg hc (by positivity)) hC₀
  have := pairSum_le_const hK fun i j hij => G_flowT_end_le j0 hn hs hc hG hx hv0 hv1 hij
  unfold diluteH
  have hγn : 0 ≤ γ / n := by positivity
  calc γ / n * ∑ i : Fin n, ∑ j : Fin n, (if i < j then G (pdiff (flowT j0 v x) i j) else 0)
      ≤ γ / n * ((n : ℝ) ^ 2 * (c * ((n : ℝ) / v) ^ s + C₀)) :=
        mul_le_mul_of_nonneg_left this hγn
    _ = _ := by field_simp

lemma diluteH_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (hG0 : ∀ z, 0 ≤ G z) (x : Fin n × Fin d → ℝ) :
    0 ≤ diluteH γ G x := by
  unfold diluteH
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  split_ifs
  · exact hG0 _
  · exact le_rfl

end RieszPoincare.Providers.SmoothCase.Micro
