module

public import RieszPoincare.Providers.PlanarModulus.Velocity
public import RieszPoincare.Providers.PlanarMain.Defs

@[expose] public section

/-!
# `eq:extra`: divergence of the corrected velocity (App. B.4, L5353–L5378)

With `λ = η log J` (`J ≥ 2`, `0 < η`), `φ = K₀ g - m₀` (`0 ≤ m₀ ≤ 1`) and `q₋ ≤ q ≤ q₊`:

  `∑_i q(x_i)⁻¹ ∂_{t_i} W_i ≥ q₊⁻¹ J^{1-η} (n_* - η⁻¹)_+ - 2N/q₋
        + (K₀/N) ∑_i ∑_{j ≠ i} g(t_i - t_j)/q(x_i)`     (`rough_extra`).

The last (ordered-pair) sum equals `(K₀/N) ∑_{i<j} (g(t_i - t_j)/q(x_i) + g(t_j - t_i)/q(x_j))`
(`sum_erase_eq_sum_lt`), which is the source's `(K₀/N) ∑_{i<j}(1/q(x_i) + 1/q(x_j)) h(δ_ij)`
once `g = h(dist(·,0))` is even. The `A`-part uses `eq:rough-delete` and the log-sum-exp
bound (`rough_delete_occupation`, copied leaves). Source constant `C = 2/q₋` here.
-/

set_option autoImplicit false

open Finset MeasureTheory Set Filter
open RieszPoincare.Providers.Planar

namespace RieszPoincare.Providers.PlanarModulus

variable {d N : ℕ}

/-- The frozen bin index `binIdx` (`⌊J t⌋ ∈ ℤ`) agrees with `binIndex` (`Fin J`). -/
lemma binIdx_eq_binIndex (J : ℕ) [NeZero J] (θ : UnitAddCircle) :
    PlanarMain.binIdx J θ =
      ((binIndex J (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) : ℕ) : ℤ) := by
  set x : ℝ := (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) with hx
  have hx0 : 0 ≤ x := (AddCircle.equivIco (1 : ℝ) 0 θ).2.1
  have hx1 : x < 1 := lt_of_lt_of_eq (AddCircle.equivIco (1 : ℝ) 0 θ).2.2 (zero_add 1)
  have hJ : (0 : ℝ) < J := by exact_mod_cast NeZero.pos J
  have hJx : 0 ≤ (J : ℝ) * x := by positivity
  have hfl : Nat.floor ((J : ℝ) * x) ≤ J - 1 := by
    have : (J : ℝ) * x < J := by nlinarith
    have h2 := Nat.floor_lt hJx |>.2 this
    omega
  have heq : (binIndex J x : ℕ) = Nat.floor ((J : ℝ) * x) := by
    simp [binIndex, min_eq_left hfl]
  rw [heq, Int.natCast_floor_eq_floor hJx]
  rfl

/-- `n_*` is attained: `n_* = n_{ℓ₀}` for some bin `ℓ₀`. -/
lemma binMax_eq_binCount (J : ℕ) [NeZero J] (k : Fin d) (X : Configuration d N) :
    ∃ ℓ₀ : Fin J, (PlanarMain.binMax J k X : ℝ) =
      Planar.binCount (fun j => binIndex J (coordT k X j)) ℓ₀ := by
  have hne : (Finset.range J).Nonempty := ⟨0, Finset.mem_range.2 (NeZero.pos J)⟩
  obtain ⟨ℓ, hℓ, hsup⟩ := Finset.exists_mem_eq_sup (Finset.range J) hne
    (fun ℓ => PlanarMain.binCount J k X ℓ)
  refine ⟨⟨ℓ, Finset.mem_range.1 hℓ⟩, ?_⟩
  unfold PlanarMain.binMax
  rw [hsup]
  unfold PlanarMain.binCount Planar.binCount
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [binIdx_eq_binIndex, Fin.ext_iff]
  simp only [coordT]
  exact_mod_cast Iff.rfl

/-- `eq:rough-delete` + log-sum-exp with `λ = η log J`:
`∑_i p^{-i}_{ℓ(i)} ≥ J^{-η} (n_* - η⁻¹)_+`. -/
lemma sum_delWeights_occupation (J : ℕ) [NeZero J] (hJ : 2 ≤ J) {η : ℝ} (hη : 0 < η)
    (k : Fin d) (X : Configuration d N) :
    (J : ℝ) ^ (-η) * max ((PlanarMain.binMax J k X : ℝ) - 1 / η) 0 ≤
      ∑ i, delWeights J (η * Real.log J) (coordT k X) i (binIndex J (coordT k X i)) := by
  have : Nonempty (Fin J) := ⟨⟨0, NeZero.pos J⟩⟩
  obtain ⟨ℓ₀, hℓ₀⟩ := binMax_eq_binCount J k X
  have hJ1 : (1 : ℝ) < J := by exact_mod_cast hJ
  have hlog : 0 < Real.log J := Real.log_pos hJ1
  have hlam : 0 < η * Real.log J := mul_pos hη hlog
  have h := rough_delete_occupation (fun j => binIndex J (coordT k X j)) (η * Real.log J) hlam ℓ₀
  rw [Fintype.card_fin, ← hℓ₀] at h
  have e1 : Real.log J / (η * Real.log J) = 1 / η := by field_simp
  have e2 : Real.exp (-(η * Real.log J)) = (J : ℝ) ^ (-η) := by
    rw [Real.rpow_def_of_pos (by linarith)]; ring_nf
  rw [e1, e2] at h
  exact h

/-- Ordered pairs versus unordered pairs. -/
lemma sum_erase_eq_sum_lt (F : Fin N → Fin N → ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, F i j = ∑ i, ∑ j, if i < j then F i j + F j i else 0 := by
  have h1 : ∀ i, ∑ j ∈ univ.erase i, F i j =
      ∑ j, ((if i < j then F i j else 0) + (if j < i then F i j else 0)) := by
    intro i
    rw [Finset.sum_erase_eq_sub (mem_univ i)]
    have : ∀ j, (if i < j then F i j else 0) + (if j < i then F i j else 0) =
        F i j - if j = i then F i j else 0 := by
      intro j
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.ne', not_lt_of_gt h]
      · subst h; simp
      · simp [h, h.ne, not_lt_of_gt h]
    simp_rw [this]
    rw [Finset.sum_sub_distrib]
    simp
  have hB : ∑ i, ∑ j, (if j < i then F i j else 0) = ∑ i, ∑ j, (if i < j then F j i else 0) :=
    Finset.sum_comm
  simp_rw [h1]
  simp_rw [Finset.sum_add_distrib]
  rw [hB, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

variable (J : ℕ) [NeZero J] (k : Fin d)

/-- **`eq:extra`** (L5372–L5378). -/
theorem rough_extra (hJ : 2 ≤ J) {η : ℝ} (hη : 0 < η)
    (q : UnitAddTorus (Fin d) → ℝ) {qlo qhi : ℝ} (hqlo : 0 < qlo)
    (hq : ∀ x, qlo ≤ q x ∧ q x ≤ qhi) (g φ : ℝ → ℝ) {K₀ m₀ : ℝ} (hm0 : 0 ≤ m₀) (hm1 : m₀ ≤ 1)
    (hφ : ∀ u, φ u = K₀ * g u - m₀) (X : Configuration d N) :
    (J : ℝ) ^ (1 - η) / qhi * max ((PlanarMain.binMax J k X : ℝ) - 1 / η) 0 - 2 * N / qlo +
        K₀ / N * ∑ i, ∑ j ∈ univ.erase i, g (coordT k X i - coordT k X j) / q (X i) ≤
      ∑ i, modDW J (η * Real.log J) φ k X i / q (X i) := by
  set lam := η * Real.log J
  set P : Fin N → ℝ := fun i => delWeights J lam (coordT k X) i (binIndex J (coordT k X i))
    with hP
  have hP0 : ∀ i, 0 ≤ P i := fun i => delWeights_nonneg J lam _ i _
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast NeZero.pos J
  have hqhi : 0 < qhi := hqlo.trans_le ((hq (0 : UnitAddTorus (Fin d))).1.trans
    (hq 0).2)
  -- per-particle bound
  have hpt : ∀ i, (J : ℝ) * P i / qhi - 2 / qlo +
      K₀ / N * ∑ j ∈ univ.erase i, g (coordT k X i - coordT k X j) / q (X i) ≤
      modDW J lam φ k X i / q (X i) := by
    intro i
    have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos i
    have hQ := hq (X i)
    have hQ0 : 0 < q (X i) := hqlo.trans_le hQ.1
    have hinv : 1 / q (X i) ≤ 1 / qlo := one_div_le_one_div_of_le hqlo hQ.1
    have hA : (J : ℝ) * P i / qhi ≤ (J : ℝ) * P i / q (X i) :=
      div_le_div_of_nonneg_left (mul_nonneg hJ0.le (hP0 i)) hQ0 hQ.2
    have hcard : ((univ.erase i).card : ℝ) = N - 1 := by
      rw [Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      have : 1 ≤ N := Fin.pos i
      push_cast [this]; ring
    have hD : corrD φ (coordT k X) i =
        K₀ / N * ∑ j ∈ univ.erase i, g (coordT k X i - coordT k X j) - (N - 1) / N * m₀ := by
      unfold corrD
      simp_rw [hφ]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard]
      field_simp
    have hm : (N - 1) / N * m₀ ≤ 1 := by
      have : ((N : ℝ) - 1) / N ≤ 1 := by rw [div_le_one hN]; linarith
      nlinarith [div_nonneg (by linarith : (0:ℝ) ≤ 1) hN.le]
    have hm' : 0 ≤ (N - 1) / N * m₀ := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast Fin.pos i
      exact mul_nonneg (div_nonneg (by linarith) hN.le) hm0
    have hDW : modDW J lam φ k X i = ((J : ℝ) * P i - 1) +
        (K₀ / N * ∑ j ∈ univ.erase i, g (coordT k X i - coordT k X j) - (N - 1) / N * m₀) := by
      unfold modDW binSlope
      rw [hD]
    have key : modDW J lam φ k X i / q (X i) = (J : ℝ) * P i / q (X i) - 1 / q (X i) +
        K₀ / N * ∑ j ∈ univ.erase i, g (coordT k X i - coordT k X j) / q (X i) -
        (N - 1) / N * m₀ / q (X i) := by
      rw [hDW, ← Finset.sum_div]; ring
    have h3 : (N - 1) / N * m₀ / q (X i) ≤ 1 / qlo :=
      (div_le_div_of_nonneg_right hm hQ0.le).trans hinv
    rw [key]
    have h5 : (J : ℝ) * P i / qhi - 2 / qlo ≤
        (J : ℝ) * P i / q (X i) - 1 / q (X i) - (N - 1) / N * m₀ / q (X i) := by
      have e : (2 : ℝ) / qlo = 1 / qlo + 1 / qlo := by ring
      linarith
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum] at hsum
  have hocc := sum_delWeights_occupation J hJ hη k X
  have hJη : (J : ℝ) ^ (1 - η) = J * (J : ℝ) ^ (-η) := by
    rw [show (1 - η) = 1 + (-η) by ring, Real.rpow_add hJ0, Real.rpow_one]
  have hmain : (J : ℝ) ^ (1 - η) / qhi * max ((PlanarMain.binMax J k X : ℝ) - 1 / η) 0 ≤
      ((J : ℝ) * ∑ i, P i) / qhi := by
    calc (J : ℝ) ^ (1 - η) / qhi * max ((PlanarMain.binMax J k X : ℝ) - 1 / η) 0
        = ((J : ℝ) * ((J : ℝ) ^ (-η) * max ((PlanarMain.binMax J k X : ℝ) - 1 / η) 0)) / qhi := by
          rw [hJη]; ring
      _ ≤ ((J : ℝ) * ∑ i, P i) / qhi :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hocc hJ0.le) hqhi.le
  have e2 : (N : ℝ) * (2 / qlo) = 2 * N / qlo := by ring
  rw [e2] at hsum
  linarith

end RieszPoincare.Providers.PlanarModulus
