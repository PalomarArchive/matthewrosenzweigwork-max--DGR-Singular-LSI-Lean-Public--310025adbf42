module

public import RieszPoincare.Providers.Ann.Reduction

@[expose] public section

/-!
# `lem:ann#low-frequency` (manuscript L616–L619)

For `|ℓ| ≤ R/4` (the source's `|ℓ| ≤ δR`, here with `δ = 1/4`) both shifted coefficients are at
most `3^{-p} |ℓ|^{-p}`, and the shell average of `|P_k ℓ|²` is `(1 - 1/d)|ℓ|²` by
signed-permutation symmetry (`moment_matrix`), so
`annLatSum ≥ 2(1 - 3^{-p})(1 - 1/d) |ℓ|² |ℓ|^{-p}`.
-/

open Real Finset

namespace RieszPoincare.Providers.Ann

open RieszPoincare.Providers.TorusPair

variable {d : ℕ}

lemma annulus_nonempty (hd : 1 ≤ d) {R : ℕ} : (annulus d R).Nonempty := by
  classical
  set i0 : Fin d := ⟨0, hd⟩
  refine ⟨fun j => if j = i0 then (R : ℤ) else 0, ?_⟩
  have hn : ‖freqVec (fun j : Fin d => if j = i0 then (R : ℤ) else 0)‖ = R := by
    have h2 := norm_sq_freqVec (fun j : Fin d => if j = i0 then (R : ℤ) else 0)
    have : ∑ j : Fin d, (((if j = i0 then (R : ℤ) else 0 : ℤ)) : ℝ) ^ 2 = (R : ℝ) ^ 2 := by
      rw [Finset.sum_eq_single i0]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    rw [this] at h2
    exact (pow_left_inj₀ (norm_nonneg _) (Nat.cast_nonneg R) two_ne_zero).1 h2
  rw [mem_annulus, hn]
  constructor <;> linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]

lemma annWeight_sum_eq_one (hd : 1 ≤ d) (R : ℕ) : ∑ k ∈ annulus d R, annWeight d R k = 1 := by
  unfold annWeight
  rw [sum_const, nsmul_eq_mul]
  have : (0 : ℝ) < (annulus d R).card := by exact_mod_cast (annulus_nonempty hd).card_pos
  field_simp

/-- Shell average of `|P_k ℓ|²`: `∑_k w_k |P_k u|² = (1 - 1/d)|u|²`. -/
lemma sum_annWeight_projPerp_sq (hd : 1 ≤ d) {R : ℕ} (hR : 1 ≤ R) (u : EuclideanSpace ℝ (Fin d)) :
    ∑ k ∈ annulus d R, annWeight d R k * ‖projPerp (freqVec k) u‖ ^ 2 =
      (1 - 1 / (d : ℝ)) * ‖u‖ ^ 2 := by
  have hmm := moment_matrix hd (annulus d R) (zero_not_mem_annulus hR) (annWeight d R)
    (annulus_flip R) (annulus_swap R)
  have hW := annWeight_sum_eq_one hd R
  simp only [norm_projPerp_apply_sq, mul_sub, sum_sub_distrib]
  have h1 : ∑ k ∈ annulus d R, annWeight d R k * ‖u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← sum_mul, hW, one_mul]
  have hin : ∀ k : Fin d → ℤ, inner ℝ (freqVec k) u ^ 2 =
      ∑ i, ∑ j, ((k i : ℝ) * (k j : ℝ)) * (u i * u j) := by
    intro k
    have : inner ℝ (freqVec k) u = ∑ i, (k i : ℝ) * u i := by
      simp [freqVec, PiLp.inner_apply, mul_comm]
    rw [this, sq, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  have h2 : ∑ k ∈ annulus d R, annWeight d R k * ((‖freqVec k‖ ^ 2)⁻¹ * inner ℝ (freqVec k) u ^ 2) =
      ‖u‖ ^ 2 / d := by
    simp only [hin, mul_sum]
    rw [sum_comm]
    have : ∀ i, ∑ k ∈ annulus d R, ∑ j, annWeight d R k * ((‖freqVec k‖ ^ 2)⁻¹ *
        (((k i : ℝ) * (k j : ℝ)) * (u i * u j))) =
        ∑ j, (u i * u j) * (if i = j then (∑ k ∈ annulus d R, annWeight d R k) / d else 0) := by
      intro i
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← hmm i j, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      ring
    simp only [this, hW, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    ring
  rw [h1, h2]
  ring

/-- **lem:ann#low-frequency** (with `δ = 1/4`). -/
theorem annLat_low (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p) {R : ℕ} (hR : 1 ≤ R) {ℓ : Fin d → ℤ}
    (hℓ : ℓ ≠ 0) (hL : 4 * ‖freqVec ℓ‖ ≤ R) :
    2 * (1 - (3 : ℝ) ^ (-p)) * (1 - 1 / (d : ℝ)) * ‖freqVec ℓ‖ ^ 2 * ‖freqVec ℓ‖ ^ (-p) ≤
      annLatSum d p R ℓ := by
  have hd1 : 1 ≤ d := by omega
  set L := ‖freqVec ℓ‖ with hLdef
  have hL0 : 0 < L := by
    rw [hLdef, norm_pos_iff]
    intro h; apply hℓ; ext j
    have := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v j) h
    simpa [freqVec] using this
  have hfℓ : latPow d p ℓ = L ^ (-p) := by simp [latPow, hℓ, hLdef]
  have h3 : (3 : ℝ) ^ (-p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  -- bound on the shifted coefficients
  have hshift : ∀ k ∈ annulus d R, ∀ m : Fin d → ℤ, (m = ℓ + k ∨ m = ℓ - k) →
      latPow d p m ≤ (3 : ℝ) ^ (-p) * L ^ (-p) := by
    intro k hk m hm
    have hkR : (R : ℝ) ≤ ‖freqVec k‖ := (mem_annulus.1 hk).1
    have hm3 : 3 * L ≤ ‖freqVec m‖ := by
      rcases hm with rfl | rfl
      · rw [freqVec_add]
        have := norm_sub_norm_le (freqVec k) (-freqVec ℓ)
        rw [sub_neg_eq_add, norm_neg, add_comm] at this
        linarith
      · rw [freqVec_sub]
        have := norm_sub_norm_le (freqVec k) (freqVec ℓ)
        rw [norm_sub_rev (freqVec k) (freqVec ℓ)] at this
        linarith
    have hm0 : m ≠ 0 := by
      intro h; rw [h] at hm3
      have : freqVec (0 : Fin d → ℤ) = 0 := by ext; simp [freqVec]
      rw [this, norm_zero] at hm3; linarith
    simp only [latPow, hm0, if_false]
    rw [← Real.mul_rpow (by norm_num) hL0.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hm3 (by linarith)
  have hbr : ∀ k ∈ annulus d R, 2 * (1 - (3 : ℝ) ^ (-p)) * L ^ (-p) ≤
      2 * latPow d p ℓ - latPow d p (ℓ + k) - latPow d p (ℓ - k) := by
    intro k hk
    have := hshift k hk _ (Or.inl rfl)
    have := hshift k hk _ (Or.inr rfl)
    rw [hfℓ]; nlinarith
  have hcov := sum_annWeight_projPerp_sq hd1 hR (freqVec ℓ)
  unfold annLatSum
  calc 2 * (1 - (3 : ℝ) ^ (-p)) * (1 - 1 / (d : ℝ)) * L ^ 2 * L ^ (-p)
      = ∑ k ∈ annulus d R, annWeight d R k * ‖projPerp (freqVec k) (freqVec ℓ)‖ ^ 2 *
          (2 * (1 - (3 : ℝ) ^ (-p)) * L ^ (-p)) := by
        rw [← sum_mul, hcov, ← hLdef]; ring
    _ ≤ _ := by
        refine sum_le_sum fun k hk => ?_
        have := annWeight_nonneg R k
        gcongr
        exact hbr k hk

/-- The residual (source ranges `#middle-frequency` and `#high-frequency`, `|ℓ| > R/4`). -/
def AnnLatticeFarStmt : Prop :=
  ∀ (d : ℕ) (p : ℝ), 2 ≤ d → 0 < p → p < 2 →
    ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∀ ℓ : Fin d → ℤ, (R : ℝ) < 4 * ‖freqVec ℓ‖ →
      c * min (‖freqVec ℓ‖ ^ 2) ((R : ℝ) ^ 2) * ‖freqVec ℓ‖ ^ (-p) ≤ annLatSum d p R ℓ

theorem annLattice_of_far (h : AnnLatticeFarStmt) : AnnLatticeStmt := by
  intro d p hd hp0 hp2
  obtain ⟨c, hc, R₀, hR⟩ := h d p hd hp0 hp2
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set c₁ := 2 * (1 - (3 : ℝ) ^ (-p)) * (1 - 1 / (d : ℝ))
  have h3 : (3 : ℝ) ^ (-p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hc₁ : 0 < c₁ := by
    have : 1 / (d : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have h1 : 0 < 1 - (3 : ℝ) ^ (-p) := by linarith
    have h2 : 0 < 1 - 1 / (d : ℝ) := by linarith
    positivity
  refine ⟨min c c₁, lt_min hc hc₁, max R₀ 1, fun R hR' ℓ hℓ => ?_⟩
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hR'
  have hpow : 0 ≤ ‖freqVec ℓ‖ ^ (-p) := by positivity
  have hmin0 : 0 ≤ min (‖freqVec ℓ‖ ^ 2) ((R : ℝ) ^ 2) := le_min (by positivity) (by positivity)
  by_cases hL : 4 * ‖freqVec ℓ‖ ≤ R
  · have hlow := annLat_low hd hp0 hR1 hℓ hL
    calc min c c₁ * min (‖freqVec ℓ‖ ^ 2) ((R : ℝ) ^ 2) * ‖freqVec ℓ‖ ^ (-p)
        ≤ c₁ * ‖freqVec ℓ‖ ^ 2 * ‖freqVec ℓ‖ ^ (-p) := by
          gcongr
          · exact min_le_right _ _
          · exact min_le_left _ _
      _ ≤ _ := hlow
  · push Not at hL
    have := hR R (le_trans (le_max_left _ _) hR') ℓ hL
    calc min c c₁ * min (‖freqVec ℓ‖ ^ 2) ((R : ℝ) ^ 2) * ‖freqVec ℓ‖ ^ (-p)
        ≤ c * min (‖freqVec ℓ‖ ^ 2) ((R : ℝ) ^ 2) * ‖freqVec ℓ‖ ^ (-p) := by
          gcongr; exact min_le_left _ _
      _ ≤ _ := this

/-- `lem:ann` from the residual far-range lattice inequality. -/
theorem ann_of_far (h : AnnLatticeFarStmt) : AnnStmt :=
  ann_of_lattice (annLattice_of_far h)

end RieszPoincare.Providers.Ann
