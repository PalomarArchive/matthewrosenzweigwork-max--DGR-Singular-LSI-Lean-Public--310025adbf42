module

public import RieszPoincare.Providers.TorusPair.Continuum.Moments

@[expose] public section

/-!
# The increment tensor at `z = e₀`

`∫ W(k)(⟨u,v⟩ − ⟨k,u⟩⟨k,v⟩/|k|²) dk = c_ξ (⟨u,v⟩ − ξ/(d+ξ−1) u₀v₀)` with
`W(k) = (|k|²)^{-p}(1−cos k₀)`, `d = n+1`, `p = (d+ξ)/2`, `c_ξ = (d+ξ−1)/(d+ξ) · cq n p · D_ξ`.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RieszPoincare.WholeTail.Kraichnan

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- `c_ξ = (d+ξ−1)/(d+ξ) · cq n p · D_ξ`, `d = n+1`, `p = (d+ξ)/2`. -/
noncomputable def cxi (n : ℕ) (ξ : ℝ) : ℝ :=
  (((n + 1 : ℕ) : ℝ) + ξ - 1) / (((n + 1 : ℕ) : ℝ) + ξ) * (cq n ((((n + 1 : ℕ) : ℝ) + ξ) / 2) * Dxi ξ)

/-- **`prop:whole-tail#increment-tensor-positivity`**: `c_ξ > 0`. -/
theorem cxi_pos {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) : 0 < cxi n ξ := by
  unfold cxi
  have hq : (n : ℝ) < 2 * ((((n + 1 : ℕ) : ℝ) + ξ) / 2) := by push_cast; linarith
  have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + ξ - 1 := by push_cast; linarith
  have := cq_pos hn hq
  have := Dxi_pos hξ0 hξ2
  positivity

lemma inner_mul_inner_eq (k u v : E n) :
    ⟪k, u⟫ * ⟪k, v⟫ = ∑ i, ∑ j, (u i * v j) * (k i * k j) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem tensor_e0 (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (u v : E n) :
    let p := (((n + 1 : ℕ) : ℝ) + ξ) / 2
    Integrable (fun k : E n => Wt n p k * (⟪u, v⟫ - ⟪k, u⟫ * ⟪k, v⟫ / ‖k‖ ^ 2)) ∧
    ∫ k : E n, Wt n p k * (⟪u, v⟫ - ⟪k, u⟫ * ⟪k, v⟫ / ‖k‖ ^ 2)
      = cxi n ξ * (⟪u, v⟫ - ξ / (((n + 1 : ℕ) : ℝ) + ξ - 1) * (u 0 * v 0)) := by
  intro p
  obtain ⟨hAi, hA⟩ := scalarA hn hξ0 hξ2
  obtain ⟨_, hC⟩ := scalarC hn hξ0 hξ2
  have e : -(((n + 1 : ℕ) : ℝ) + ξ) / 2 = -p := by simp only [p]; ring
  have hWi : Integrable (Wt n p) := by
    have : Wt n p = fun k : E n => (‖k‖ ^ 2) ^ (-(((n + 1 : ℕ) : ℝ) + ξ) / 2) *
        (1 - Real.cos (k 0)) := by funext k; rw [e]; rfl
    rw [this]; exact hAi
  set A := ∫ k, Wt n p k with hAdef
  have hAv : A = cq n p * Dxi ξ := by
    rw [hAdef, ← hA]; congr 1; funext k; rw [e]; rfl
  set Mz := ∫ k, momI n p 0 0 k with hMz
  have hMzv : Mz = (ξ + 1) / (((n + 1 : ℕ) : ℝ) + ξ) * A := by
    rw [hMz, hAv, ← hC]; congr 1; funext k; rw [momI_zero_zero]
  set i₁ : Fin (n + 1) := Fin.last n
  have hi₁ : i₁ ≠ 0 := by simp [i₁, Fin.ext_iff]; omega
  set Ms := ∫ k, momI n p i₁ i₁ k with hMs
  have hsucc : ∀ i : Fin n, ∫ k, momI n p i.succ i.succ k = Ms :=
    fun i => momI_diag_eq (Fin.succ_ne_zero i) hi₁
  have htr : Mz + n * Ms = A := by
    have h := integral_finsetSum (μ := volume) (Finset.univ : Finset (Fin (n + 1)))
      fun i _ => integrable_momI hWi i i
    simp_rw [sum_momI_diag] at h
    rw [hAdef, h, Fin.sum_univ_succ]
    simp only [hsucc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  have hpt : ∀ k : E n, Wt n p k * (⟪u, v⟫ - ⟪k, u⟫ * ⟪k, v⟫ / ‖k‖ ^ 2)
      = ⟪u, v⟫ * Wt n p k - ∑ i, ∑ j, (u i * v j) * momI n p i j k := by
    intro k
    rw [inner_mul_inner_eq, Finset.sum_div]
    simp only [momI, Finset.sum_div]
    rw [mul_sub, mul_comm (Wt n p k)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsumI : Integrable (fun k : E n => ∑ i, ∑ j, (u i * v j) * momI n p i j k) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_momI hWi i j).const_mul _
  simp_rw [hpt]
  refine ⟨(hWi.const_mul _).sub hsumI, ?_⟩
  rw [integral_sub (hWi.const_mul _) hsumI, integral_const_mul,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_momI hWi i j).const_mul _]
  have hdiag : ∀ i, ∫ k, ∑ j, (u i * v j) * momI n p i j k = (u i * v i) * ∫ k, momI n p i i k := by
    intro i
    rw [integral_finsetSum _ fun j _ => (integrable_momI hWi i j).const_mul _]
    rw [Finset.sum_eq_single i]
    · rw [integral_const_mul]
    · intro j _ hj; rw [integral_const_mul, momI_offdiag (Ne.symm hj), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  simp_rw [hdiag]
  rw [Fin.sum_univ_succ]
  simp only [hsucc]
  have huv : ⟪u, v⟫ = u 0 * v 0 + ∑ i : Fin n, u i.succ * v i.succ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ]
    simp only [mul_comm (v _) (u _)]
  rw [← Finset.sum_mul, ← hMz]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hMs' : Ms = A / (((n + 1 : ℕ) : ℝ) + ξ) := by
    have hd : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + ξ := by positivity
    rw [hMzv] at htr
    have h1 : (ξ + 1) / (((n + 1 : ℕ) : ℝ) + ξ) * A
        = A - n * (A / (((n + 1 : ℕ) : ℝ) + ξ)) := by
      field_simp; push_cast; ring
    have h2 : (n : ℝ) * Ms = n * (A / (((n + 1 : ℕ) : ℝ) + ξ)) := by linarith
    exact mul_left_cancel₀ hnr.ne' h2
  rw [huv, hMs', hMzv]
  unfold cxi
  rw [← hAv]
  have hd : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + ξ := by positivity
  have hd1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + ξ - 1 := by push_cast; linarith
  field_simp
  ring

end RieszPoincare.WholeTail.Kraichnan
