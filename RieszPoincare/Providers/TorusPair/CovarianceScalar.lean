module

public import RieszPoincare.Providers.TorusPair.ShearEnergy

@[expose] public section

/-!
# Scalar one-point covariance of symmetric shear families
(`sec:pair#shear-covariance-scalar`, manuscript L500–L503, also L565–L567)

If the frequency set `K` and the weights are invariant under coordinate sign flips and
coordinate transpositions (signed-permutation symmetry: radial cutoffs of `|k|^{-d-ξ}`,
uniform annuli), the one-point covariance of the sine–cosine family is scalar:
`∑_v ⟨v(x), u⟩² = a |u|²` with `a = (1 - 1/d) ∑_{k∈K} w_k`, so `0 ≤ a ≤ C` when
`∑_{k∈K} w_k ≤ C`.
-/

open Real Finset

namespace RieszPoincare.Providers.TorusPair

variable {d : ℕ}

/-- Coordinate sign flip `k ↦ k` with `k_i` replaced by `-k_i`. -/
def flipAt (i : Fin d) (k : Fin d → ℤ) : Fin d → ℤ := Function.update k i (-k i)

lemma flipAt_flipAt (i : Fin d) (k : Fin d → ℤ) : flipAt i (flipAt i k) = k := by
  funext j; by_cases h : j = i
  · subst h; simp [flipAt]
  · simp [flipAt, h]

lemma swap_swap (i j : Fin d) (k : Fin d → ℤ) : (k ∘ Equiv.swap i j) ∘ Equiv.swap i j = k := by
  funext l; simp

lemma norm_sq_freqVec (k : Fin d → ℤ) : ‖freqVec k‖ ^ 2 = ∑ j, ((k j : ℤ) : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [freqVec]

lemma norm_sq_freqVec_flipAt (i : Fin d) (k : Fin d → ℤ) :
    ‖freqVec (flipAt i k)‖ ^ 2 = ‖freqVec k‖ ^ 2 := by
  rw [norm_sq_freqVec, norm_sq_freqVec]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst h; simp [flipAt]
  · simp [flipAt, h]

lemma norm_sq_freqVec_swap (i j : Fin d) (k : Fin d → ℤ) :
    ‖freqVec (k ∘ Equiv.swap i j)‖ ^ 2 = ‖freqVec k‖ ^ 2 := by
  rw [norm_sq_freqVec, norm_sq_freqVec]
  exact Equiv.sum_comp (Equiv.swap i j) (fun l => ((k l : ℤ) : ℝ) ^ 2)

/-- The second-moment matrix `∑_{k∈K} w_k k_i k_j / |k|²` of a signed-permutation-symmetric
weight is `(W/d) δ_{ij}`, `W = ∑_{k∈K} w_k`. -/
theorem moment_matrix (hd : 1 ≤ d) (K : Finset (Fin d → ℤ)) (hK : (0 : Fin d → ℤ) ∉ K)
    (w : (Fin d → ℤ) → ℝ)
    (hflip : ∀ k ∈ K, ∀ i, flipAt i k ∈ K ∧ w (flipAt i k) = w k)
    (hswap : ∀ k ∈ K, ∀ i j, k ∘ Equiv.swap i j ∈ K ∧ w (k ∘ Equiv.swap i j) = w k)
    (i j : Fin d) :
    ∑ k ∈ K, w k * ((k i : ℝ) * (k j : ℝ)) / ‖freqVec k‖ ^ 2 =
      if i = j then (∑ k ∈ K, w k) / d else 0 := by
  split_ifs with hij
  · subst hij
    -- all diagonal entries agree
    have hdiag : ∀ l, ∑ k ∈ K, w k * ((k i : ℝ) * (k i : ℝ)) / ‖freqVec k‖ ^ 2 =
        ∑ k ∈ K, w k * ((k l : ℝ) * (k l : ℝ)) / ‖freqVec k‖ ^ 2 := fun l => by
      refine sum_nbij' (fun k => k ∘ Equiv.swap i l) (fun k => k ∘ Equiv.swap i l)
        (fun k hk => (hswap k hk i l).1) (fun k hk => (hswap k hk i l).1)
        (fun k _ => swap_swap i l k) (fun k _ => swap_swap i l k) (fun k hk => ?_)
      rw [(hswap k hk i l).2, norm_sq_freqVec_swap]
      simp
    have htr : ∑ l : Fin d, ∑ k ∈ K, w k * ((k l : ℝ) * (k l : ℝ)) / ‖freqVec k‖ ^ 2 =
        ∑ k ∈ K, w k := by
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      have hk0 : ‖freqVec k‖ ^ 2 ≠ 0 := by
        intro h
        apply hK
        have h' : freqVec k = 0 := by rw [← norm_eq_zero]; exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h
        have : k = 0 := funext fun j => by
          have := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v j) h'
          simpa [freqVec] using this
        exact this ▸ hk
      rw [← sum_div, ← mul_sum, norm_sq_freqVec] at *
      rw [mul_div_assoc]
      simp only [← sq]
      rw [div_self hk0, mul_one]
    simp only [← hdiag] at htr
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at htr
    have hd' : (d : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hd', mul_comm]
    exact htr
  · have hneg : ∑ k ∈ K, w k * ((k i : ℝ) * (k j : ℝ)) / ‖freqVec k‖ ^ 2 =
        ∑ k ∈ K, -(w k * ((k i : ℝ) * (k j : ℝ)) / ‖freqVec k‖ ^ 2) := by
      refine sum_nbij' (flipAt i) (flipAt i) (fun k hk => (hflip k hk i).1)
        (fun k hk => (hflip k hk i).1) (fun k _ => flipAt_flipAt i k)
        (fun k _ => flipAt_flipAt i k) (fun k hk => ?_)
      rw [(hflip k hk i).2, norm_sq_freqVec_flipAt]
      have hji : j ≠ i := Ne.symm hij
      simp [flipAt, hji]
      ring
    rw [sum_neg_distrib] at hneg
    linarith

/-- **sec:pair#shear-covariance-scalar.**  For a signed-permutation-symmetric finite frequency
set `K ∌ 0` with symmetric weights `w ≥ 0`, and orthonormal bases `E k` of `k^⊥`, the one-point
covariance of the sine–cosine family is scalar:
`∑_v ⟨v(x), u⟩² = a |u|²` with `a = (1 - 1/d) ∑_{k∈K} w_k`; if `∑_{k∈K} w_k ≤ C` then
`0 ≤ a ≤ C` (uniformly in the cutoff). -/
theorem shear_covariance_scalar {ι : Type*} [Fintype ι] (K : Finset (Fin d → ℤ))
    (hK : (0 : Fin d → ℤ) ∉ K) (Ev : (Fin d → ℤ) → ι → EuclideanSpace ℝ (Fin d))
    (hE : ∀ k, Orthonormal ℝ (Ev k)) (hcard : Fintype.card ι + 1 = d)
    (hEk : ∀ k i, inner ℝ (Ev k i) (freqVec k) = 0)
    (w : (Fin d → ℤ) → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hflip : ∀ k ∈ K, ∀ i, flipAt i k ∈ K ∧ w (flipAt i k) = w k)
    (hswap : ∀ k ∈ K, ∀ i j, k ∘ Equiv.swap i j ∈ K ∧ w (k ∘ Equiv.swap i j) = w k) :
    (∀ x u, ∑ v, inner ℝ (shearFamily K Ev w v x) u ^ 2 =
      ((1 - 1 / (d : ℝ)) * ∑ k ∈ K, w k) * ‖u‖ ^ 2) ∧
    ∀ C, ∑ k ∈ K, w k ≤ C →
      0 ≤ (1 - 1 / (d : ℝ)) * ∑ k ∈ K, w k ∧ (1 - 1 / (d : ℝ)) * ∑ k ∈ K, w k ≤ C := by
  have hd : 1 ≤ d := by omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hW0 : 0 ≤ ∑ k ∈ K, w k := sum_nonneg fun k _ => hw k
  have hc0 : 0 ≤ 1 - 1 / (d : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hdR
  have hc1 : 1 - 1 / (d : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (d : ℝ) := by positivity
    linarith
  refine ⟨fun x u => ?_, fun C hC => ⟨mul_nonneg hc0 hW0,
    (mul_le_of_le_one_left hW0 hc1).trans hC⟩⟩
  have hk0 : ∀ k ∈ K, freqVec k ≠ 0 := fun k hk h => by
    apply hK
    have : k = 0 := funext fun j => by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v j) h
      simpa [freqVec] using this
    exact this ▸ hk
  -- second moments
  have hquad : ∑ k ∈ K, w k * inner ℝ (freqVec k) u ^ 2 / ‖freqVec k‖ ^ 2 =
      (∑ k ∈ K, w k) / d * ‖u‖ ^ 2 := by
    have hinner : ∀ k, inner ℝ (freqVec k) u = ∑ j, (k j : ℝ) * u j := fun k => by
      simp [freqVec, PiLp.inner_apply, mul_comm]
    calc ∑ k ∈ K, w k * inner ℝ (freqVec k) u ^ 2 / ‖freqVec k‖ ^ 2
        = ∑ k ∈ K, ∑ i, ∑ j, u i * u j * (w k * ((k i : ℝ) * (k j : ℝ)) / ‖freqVec k‖ ^ 2) := by
          refine sum_congr rfl fun k _ => ?_
          rw [hinner, sq, sum_mul_sum, mul_sum, sum_div]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum, sum_div]
          refine sum_congr rfl fun j _ => ?_
          ring
      _ = ∑ i, ∑ j, u i * u j * ∑ k ∈ K, w k * ((k i : ℝ) * (k j : ℝ)) / ‖freqVec k‖ ^ 2 := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [mul_sum]
      _ = ∑ i, ∑ j, u i * u j * (if i = j then (∑ k ∈ K, w k) / d else 0) := by
          simp only [moment_matrix hd K hK w hflip hswap]
      _ = (∑ k ∈ K, w k) / d * ‖u‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          simp [Real.norm_eq_abs, sq, mul_comm]
  -- per-frequency covariance
  have hper : ∀ k : K, ∑ p : ι × Bool, inner ℝ (shearFamily K Ev w (k, p) x) u ^ 2 =
      w k.1 * (‖u‖ ^ 2 - inner ℝ (freqVec k.1) u ^ 2 / ‖freqVec k.1‖ ^ 2) := fun k => by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, shearFamily]
    have hcov : ∀ i, inner ℝ (shearSin k.1 (Ev k.1 i) (w k.1) x) u ^ 2 +
        inner ℝ (shearCos k.1 (Ev k.1 i) (w k.1) x) u ^ 2 = w k.1 * inner ℝ (Ev k.1 i) u ^ 2 :=
      fun i => ((shearFamily_fields k.1 (by rw [real_inner_comm]; exact hEk k.1 i)
        (hw k.1)).2.2.2.2.2.2) x u
    simp only [hcov, ← mul_sum]
    rw [sum_sq_inner_orthonormal_perp (hE k.1) hcard (hk0 k.1 k.2) (hEk k.1) u,
      inner_smul_left, conj_trivial, mul_pow, inv_pow]
    congr 1; field_simp
  rw [Fintype.sum_prod_type]
  simp only [hper]
  rw [Finset.sum_coe_sort K (fun k => w k * (‖u‖ ^ 2 - inner ℝ (freqVec k) u ^ 2 /
    ‖freqVec k‖ ^ 2))]
  have hsplit : ∑ k ∈ K, w k * (‖u‖ ^ 2 - inner ℝ (freqVec k) u ^ 2 / ‖freqVec k‖ ^ 2) =
      (∑ k ∈ K, w k) * ‖u‖ ^ 2 - ∑ k ∈ K, w k * inner ℝ (freqVec k) u ^ 2 / ‖freqVec k‖ ^ 2 := by
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    ring
  rw [hsplit, hquad]
  ring

end RieszPoincare.Providers.TorusPair
