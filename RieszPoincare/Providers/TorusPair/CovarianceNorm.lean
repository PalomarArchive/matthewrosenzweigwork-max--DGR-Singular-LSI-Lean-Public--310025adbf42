module

public import RieszPoincare.Providers.TorusPair.ShearFamily
public import RieszPoincare.Providers.TorusPair.PowerSums

@[expose] public section

/-!
# The covariance increment `S_w` and its norm bound (`lem:pair#covariance-norm`, L437–L448)

`S_w(z) = 2 ∑_{k≠0} w_k (1 - cos(2π k·z)) P_k`, `P_k = I - k̂⊗k̂`, with `w_k = |k|^{-d-ξ}`,
`0 < ξ < 2`.  We prove `‖S_w(z)‖ ≤ C |z|^ξ` for every lift `z ∈ ℝ^d` (hence for the torus
distance, taking the shortest lift), and the same bound for every finite partial sum.
-/

open Real Finset

namespace RieszPoincare.Providers.TorusPair

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- `P_k = I - k̂ ⊗ k̂` (orthogonal projection onto `k^⊥`; `P_0 = I`). -/
noncomputable def projPerp (k : E d) : (E d) →L[ℝ] (E d) :=
  ContinuousLinearMap.id ℝ (E d) - (‖k‖ ^ 2)⁻¹ • (innerSL ℝ k).smulRight k

/-- Riesz-type lattice weights `w_k = |k|^{-d-ξ}`. -/
noncomputable def rieszWeight (d : ℕ) (ξ : ℝ) (k : Fin d → ℤ) : ℝ :=
  ‖freqVec k‖ ^ (-((d : ℝ) + ξ))

/-- One summand `2 w_k (1 - cos(2π k·z)) P_k` of `S_w(z)` (vanishes at `k = 0`). -/
noncomputable def covTerm (w : (Fin d → ℤ) → ℝ) (z : E d) (k : Fin d → ℤ) : (E d) →L[ℝ] (E d) :=
  (2 * w k * (1 - Real.cos (2 * π * inner ℝ (freqVec k) z))) • projPerp (freqVec k)

/-- The covariance increment `S_w(z) = 2 ∑_{k≠0} w_k (1 - cos(2π k·z)) P_k`. -/
noncomputable def covS (w : (Fin d → ℤ) → ℝ) (z : E d) : (E d) →L[ℝ] (E d) :=
  ∑' k, covTerm w z k

lemma projPerp_apply (k u : E d) :
    projPerp k u = u - ((‖k‖ ^ 2)⁻¹ * inner ℝ k u) • k := by
  simp [projPerp, smul_smul]

lemma norm_projPerp_apply_sq (k u : E d) :
    ‖projPerp k u‖ ^ 2 = ‖u‖ ^ 2 - (‖k‖ ^ 2)⁻¹ * inner ℝ k u ^ 2 := by
  rw [projPerp_apply, @norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, real_inner_comm u k]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have : ‖k‖ ^ 2 ≠ 0 := by positivity
    field_simp
    ring

lemma norm_projPerp_le (k : E d) : ‖projPerp k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul]
  have h := norm_projPerp_apply_sq k u
  have : 0 ≤ (‖k‖ ^ 2)⁻¹ * inner ℝ k u ^ 2 := by positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)

lemma one_sub_cos_nonneg (x : ℝ) : 0 ≤ 1 - Real.cos x := by linarith [Real.cos_le_one x]

lemma norm_covTerm_le {w : (Fin d → ℤ) → ℝ} (hw : ∀ k, 0 ≤ w k) (z : E d) (k : Fin d → ℤ) :
    ‖covTerm w z k‖ ≤ 2 * (w k * (1 - Real.cos (2 * π * inner ℝ (freqVec k) z))) := by
  unfold covTerm
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by
    have := one_sub_cos_nonneg (2 * π * inner ℝ (freqVec k) z); have := hw k; positivity)]
  calc _ ≤ 2 * w k * (1 - Real.cos (2 * π * inner ℝ (freqVec k) z)) * 1 := by
        gcongr
        · have := one_sub_cos_nonneg (2 * π * inner ℝ (freqVec k) z); have := hw k; positivity
        · exact norm_projPerp_le _
    _ = _ := by ring

lemma rieszWeight_nonneg (ξ : ℝ) (k : Fin d → ℤ) : 0 ≤ rieszWeight d ξ k :=
  Real.rpow_nonneg (norm_nonneg _) _

/-- The integer box `[-n, n]^d`. -/
noncomputable def intBox (d n : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Icc (-(n : ℤ)) n

lemma intBox_mono : Monotone (intBox d) := by
  intro a b hab k hk
  simp only [intBox, Fintype.mem_piFinset, Finset.mem_Icc] at hk ⊢
  intro j; have := hk j; constructor <;> omega

lemma card_intBox_sdiff (m : ℕ) :
    ((intBox d (m + 1) \ intBox d m).card : ℝ) ≤ 2 * d * (3 * ((m : ℝ) + 1)) ^ (d - 1) := by
  rw [card_sdiff_of_subset (intBox_mono (Nat.le_succ m))]
  simp only [intBox, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
  have h1 : ((m + 1 : ℕ) : ℤ) + 1 - -((m + 1 : ℕ) : ℤ) = 2 * m + 3 := by push_cast; ring
  have h2 : ((m : ℕ) : ℤ) + 1 - -((m : ℕ) : ℤ) = 2 * m + 1 := by ring
  rw [h1, h2]
  have h3 : (2 * (m : ℤ) + 3).toNat = 2 * m + 3 := by omega
  have h4 : (2 * (m : ℤ) + 1).toNat = 2 * m + 1 := by omega
  rw [h3, h4]
  have hle : (2 * m + 1) ^ d ≤ (2 * m + 3) ^ d := Nat.pow_le_pow_left (by omega) d
  rw [Nat.cast_sub hle]
  push_cast
  have key := abs_pow_sub_pow_le (2 * (m : ℝ) + 3) (2 * (m : ℝ) + 1) d
  rw [abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (by positivity) (by linarith) d)),
    show 2 * (m : ℝ) + 3 - (2 * m + 1) = 2 by ring,
    abs_two, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * m + 3),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * m + 1), max_eq_left (by linarith)] at key
  calc _ ≤ 2 * d * (2 * (m : ℝ) + 3) ^ (d - 1) := by linarith
    _ ≤ 2 * d * (3 * ((m : ℝ) + 1)) ^ (d - 1) := by gcongr; linarith

lemma norm_freqVec_le_of_mem {n : ℕ} {k : Fin d → ℤ} (hk : k ∈ intBox d n) :
    ‖freqVec k‖ ≤ √d * n := by
  have hsq : ‖freqVec k‖ ^ 2 ≤ d * (n : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [intBox, Fintype.mem_piFinset, Finset.mem_Icc] at hk
    calc ∑ j, ‖(freqVec k) j‖ ^ 2 ≤ ∑ _j : Fin d, (n : ℝ) ^ 2 := by
          refine sum_le_sum fun j _ => ?_
          simp only [freqVec, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
          have h1 : (-(n : ℝ)) ≤ k j := by exact_mod_cast (hk j).1
          have h2 : (k j : ℝ) ≤ n := by exact_mod_cast (hk j).2
          nlinarith
      _ = d * (n : ℝ) ^ 2 := by simp
  have : √(d * (n : ℝ) ^ 2) = √d * n := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [← this]
  exact Real.le_sqrt_of_sq_le hsq

lemma le_norm_freqVec_of_not_mem {n : ℕ} {k : Fin d → ℤ} (hk : k ∉ intBox d n) :
    (n : ℝ) + 1 ≤ ‖freqVec k‖ := by
  simp only [intBox, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hk
  obtain ⟨j, hj⟩ := hk
  have hj' : (n : ℤ) + 1 ≤ |k j| := by
    rcases le_or_gt 0 (k j) with h | h
    · rw [abs_of_nonneg h]; by_contra hc; exact hj ⟨by omega, by omega⟩
    · rw [abs_of_neg h]; by_contra hc; exact hj ⟨by omega, by omega⟩
  calc (n : ℝ) + 1 ≤ |(k j : ℝ)| := by exact_mod_cast hj'
    _ = ‖(freqVec k) j‖ := by simp [freqVec]
    _ ≤ ‖freqVec k‖ := PiLp.norm_apply_le _ _

lemma one_sub_cos_le_min {k : Fin d → ℤ} (z : E d) {n : ℝ} (hn : 0 ≤ n)
    (hk : ‖freqVec k‖ ≤ √d * n) :
    1 - Real.cos (2 * π * inner ℝ (freqVec k) z) ≤
      (2 + 2 * π ^ 2 * d) * min 1 (n ^ 2 * ‖z‖ ^ 2) := by
  set θ := 2 * π * inner ℝ (freqVec k) z
  have hA : 0 ≤ 2 * π ^ 2 * (d : ℝ) := by positivity
  rcases le_total 1 (n ^ 2 * ‖z‖ ^ 2) with h | h
  · rw [min_eq_left h]; linarith [Real.neg_one_le_cos θ]
  · rw [min_eq_right h]
    have h1 : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
    have h2 : |inner ℝ (freqVec k) z| ≤ √d * n * ‖z‖ :=
      (abs_real_inner_le_norm _ _).trans (by gcongr)
    have h3 : inner ℝ (freqVec k) z ^ 2 ≤ d * (n ^ 2 * ‖z‖ ^ 2) := by
      have := pow_le_pow_left₀ (abs_nonneg _) h2 2
      rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at this
      linarith
    have : θ ^ 2 / 2 = 2 * π ^ 2 * inner ℝ (freqVec k) z ^ 2 := by simp only [θ]; ring
    have hpos : 0 ≤ n ^ 2 * ‖z‖ ^ 2 := by positivity
    nlinarith [Real.pi_pos]

/-- Scalar core of `lem:pair#covariance-norm`:
`∑_{k ∈ F} |k|^{-d-ξ}(1 - cos(2π k·z)) ≤ C |z|^ξ` for every finite set `F`. -/
theorem lattice_sum_le (hd : 1 ≤ d) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : E d) (F : Finset (Fin d → ℤ)),
      ∑ k ∈ F, rieszWeight d ξ k * (1 - Real.cos (2 * π * inner ℝ (freqVec k) z)) ≤
        C * ‖z‖ ^ ξ := by
  classical
  obtain ⟨C₁, hC₁, h1D⟩ := powerSum_min_le hξ0 hξ2
  set A : ℝ := 2 * d * 3 ^ (d - 1) * (2 + 2 * π ^ 2 * d) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A * C₁, mul_nonneg hA0 hC₁, fun z F => ?_⟩
  set f : (Fin d → ℤ) → ℝ :=
    fun k => rieszWeight d ξ k * (1 - Real.cos (2 * π * inner ℝ (freqVec k) z)) with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k =>
    mul_nonneg (rieszWeight_nonneg _ _) (one_sub_cos_nonneg _)
  -- `F` lies in a box
  obtain ⟨M, hM⟩ : ∃ M : ℕ, F ⊆ intBox d M := by
    refine ⟨F.sup fun k => univ.sup fun j => (k j).natAbs, fun k hk => ?_⟩
    simp only [intBox, Fintype.mem_piFinset, Finset.mem_Icc]
    intro j
    have h1 : (k j).natAbs ≤ univ.sup fun j => (k j).natAbs :=
      Finset.le_sup (f := fun j => (k j).natAbs) (mem_univ j)
    have h2 : (univ.sup fun j => (k j).natAbs) ≤ F.sup fun k => univ.sup fun j => (k j).natAbs :=
      Finset.le_sup (f := fun k => univ.sup fun j => (k j).natAbs) hk
    have := h1.trans h2
    constructor <;> omega
  have hsum : ∑ k ∈ F, f k ≤ ∑ k ∈ intBox d M, f k :=
    sum_le_sum_of_subset_of_nonneg hM fun k _ _ => hf0 k
  rw [sum_eq_sum_range_sdiff (intBox d) intBox_mono f M] at hsum
  have hbox0 : ∑ k ∈ intBox d 0, f k = 0 := by
    have : intBox d 0 = {0} := by
      ext k; simp [intBox, funext_iff]
    have h0 : freqVec (0 : Fin d → ℤ) = 0 := by ext; simp [freqVec]
    simp [this, f, h0]
  rw [hbox0, zero_add] at hsum
  -- per-shell bound
  have hshell : ∀ m ∈ range M, ∑ k ∈ intBox d (m + 1) \ intBox d m, f k ≤
      A * (((m : ℝ) + 1) ^ (-1 - ξ) * min 1 (((m : ℝ) + 1) ^ 2 * ‖z‖ ^ 2)) := by
    intro m _
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hterm : ∀ k ∈ intBox d (m + 1) \ intBox d m, f k ≤
        ((m : ℝ) + 1) ^ (-((d : ℝ) + ξ)) *
          ((2 + 2 * π ^ 2 * d) * min 1 (((m : ℝ) + 1) ^ 2 * ‖z‖ ^ 2)) := by
      intro k hk
      rw [Finset.mem_sdiff] at hk
      have hlow := le_norm_freqVec_of_not_mem hk.2
      have hup := norm_freqVec_le_of_mem hk.1
      push_cast at hup
      refine mul_le_mul ?_ (one_sub_cos_le_min z hm1.le hup) (one_sub_cos_nonneg _)
        (Real.rpow_nonneg hm1.le _)
      exact Real.rpow_le_rpow_of_nonpos hm1 hlow (by linarith)
    calc _ ≤ ∑ _k ∈ intBox d (m + 1) \ intBox d m, ((m : ℝ) + 1) ^ (-((d : ℝ) + ξ)) *
          ((2 + 2 * π ^ 2 * d) * min 1 (((m : ℝ) + 1) ^ 2 * ‖z‖ ^ 2)) := sum_le_sum hterm
      _ = ((intBox d (m + 1) \ intBox d m).card : ℝ) * (((m : ℝ) + 1) ^ (-((d : ℝ) + ξ)) *
          ((2 + 2 * π ^ 2 * d) * min 1 (((m : ℝ) + 1) ^ 2 * ‖z‖ ^ 2))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * d * (3 * ((m : ℝ) + 1)) ^ (d - 1)) * (((m : ℝ) + 1) ^ (-((d : ℝ) + ξ)) *
          ((2 + 2 * π ^ 2 * d) * min 1 (((m : ℝ) + 1) ^ 2 * ‖z‖ ^ 2))) := by
          refine mul_le_mul_of_nonneg_right (card_intBox_sdiff m) ?_
          exact mul_nonneg (Real.rpow_nonneg hm1.le _) (mul_nonneg (by positivity)
              (le_min zero_le_one (by positivity)))
      _ = A * (((m : ℝ) + 1) ^ (-1 - ξ) * min 1 (((m : ℝ) + 1) ^ 2 * ‖z‖ ^ 2)) := by
          have hpow : ((m : ℝ) + 1) ^ (d - 1) * ((m : ℝ) + 1) ^ (-((d : ℝ) + ξ)) =
              ((m : ℝ) + 1) ^ (-1 - ξ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hm1, Nat.cast_sub hd]
            congr 1; push_cast; ring
          rw [hA, mul_pow, ← hpow]
          ring
  calc ∑ k ∈ F, f k ≤ _ := hsum
    _ ≤ ∑ m ∈ range M, A * (((m : ℝ) + 1) ^ (-1 - ξ) * min 1 (((m : ℝ) + 1) ^ 2 * ‖z‖ ^ 2)) :=
        sum_le_sum hshell
    _ = A * ∑ m ∈ range M, ((m : ℝ) + 1) ^ (-1 - ξ) * min 1 (((m : ℝ) + 1) ^ 2 * ‖z‖ ^ 2) := by
        rw [mul_sum]
    _ ≤ A * (C₁ * ‖z‖ ^ ξ) := by gcongr; exact h1D _ (norm_nonneg _) M
    _ = A * C₁ * ‖z‖ ^ ξ := by ring

/-- **lem:pair#covariance-norm.**  For `d ≥ 2`, `0 < ξ < 2`, `w_k = |k|^{-d-ξ}`: there is
`C = C(d, ξ)` with `‖∑_{k∈F} 2 w_k(1-cos(2πk·z))P_k‖ ≤ C|z|^ξ` for every finite set `F` of
frequencies (every partial sum) and every lift `z ∈ ℝ^d`; the full series `S_w(z)` converges
absolutely and `‖S_w(z)‖ ≤ C|z|^ξ`. -/
theorem covariance_norm (hd : 2 ≤ d) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : E d,
      (∀ F : Finset (Fin d → ℤ), ‖∑ k ∈ F, covTerm (rieszWeight d ξ) z k‖ ≤ C * ‖z‖ ^ ξ) ∧
      Summable (fun k => ‖covTerm (rieszWeight d ξ) z k‖) ∧
      ‖covS (rieszWeight d ξ) z‖ ≤ C * ‖z‖ ^ ξ := by
  obtain ⟨C, hC, hsum⟩ := lattice_sum_le (d := d) (by omega) hξ0 hξ2
  refine ⟨2 * C, by positivity, fun z => ?_⟩
  have hfin : ∀ F : Finset (Fin d → ℤ),
      ∑ k ∈ F, ‖covTerm (rieszWeight d ξ) z k‖ ≤ 2 * C * ‖z‖ ^ ξ := fun F =>
    calc _ ≤ ∑ k ∈ F, 2 * (rieszWeight d ξ k *
          (1 - Real.cos (2 * π * inner ℝ (freqVec k) z))) :=
          sum_le_sum fun k _ => norm_covTerm_le (rieszWeight_nonneg ξ) z k
      _ = 2 * ∑ k ∈ F, rieszWeight d ξ k * (1 - Real.cos (2 * π * inner ℝ (freqVec k) z)) := by
          rw [mul_sum]
      _ ≤ 2 * (C * ‖z‖ ^ ξ) := by gcongr; exact hsum z F
      _ = _ := by ring
  have hs : Summable (fun k => ‖covTerm (rieszWeight d ξ) z k‖) :=
    summable_of_sum_le (fun k => norm_nonneg _) hfin
  refine ⟨fun F => (norm_sum_le _ _).trans (hfin F), hs, ?_⟩
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_le hfin)

end RieszPoincare.Providers.TorusPair
