import RieszPoincare.Providers.WholeMicro.Elementary

set_option autoImplicit false

/-!
# Tile populations on `F(r)` (`sec:Rlocal#micro-exterior-pair-oscillation`, L3244–L3246)

`tilePopulation : TilePopulationStep`: on `F(r)`, `r = 2^{-j}`, `j ≥ 1`, a closed sup-cube of
half-side `v ∈ [r, V₀]` holds at most `(2V₀+3)^d 4^u (M + 1 + K N v^u)` labels ("balls of radius
`v ∈ [ℓ, 1]` have population at most `C(M + KNv^u)` by the coarser levels").  Route: cover the
cube by the `≤ (⌊2^{i+1} v⌋ + 2)^d` level-`i` cells it meets, with `i` the coarsest level whose
side `2^{-i} ∈ [2v, 4v)` (or `i = 0` if `v > 1/2`); `i < j` since `2^{-i} ≥ 2v ≥ 2r`.

`pop_le` is the same bound for any sub-family of labels complying on the coarser levels (used
for the exterior labels of permitted data).
-/

open MeasureTheory Real

namespace RieszPoincare.Providers.WholeMicro

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
  RieszPoincare.Providers.WholeRmeso

variable {d : ℕ}

/-- The level-`i` indices met by the closed sup-cube of half-side `v` about `c`. -/
noncomputable def cubeIdx (i : ℕ) (c : OneParticle d) (v : ℝ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun k => Finset.Ico ⌊(2 : ℝ) ^ i * (c k - v)⌋
    (⌊(2 : ℝ) ^ i * (c k - v)⌋ + ((⌊(2 : ℝ) ^ i * (2 * v)⌋₊ + 2 : ℕ) : ℤ))

lemma card_cubeIdx (i : ℕ) (c : OneParticle d) (v : ℝ) :
    (cubeIdx i c v).card = (⌊(2 : ℝ) ^ i * (2 * v)⌋₊ + 2) ^ d := by
  unfold cubeIdx
  rw [Fintype.card_piFinset]
  simp only [Int.card_Ico, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1

lemma dyadicIndex_mem_cubeIdx {i : ℕ} {c x : OneParticle d} {v : ℝ} (hv : 0 ≤ v)
    (hx : x ∈ closedCube c v) : dyadicIndex i x ∈ cubeIdx i c v := by
  unfold cubeIdx
  rw [Fintype.mem_piFinset]
  intro k
  have hk := hx k
  rw [abs_le] at hk
  have h2 : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  set a := (2 : ℝ) ^ i * (c k - v)
  set y := (2 : ℝ) ^ i * x k
  have hay : a ≤ y := by simp only [a, y]; exact mul_le_mul_of_nonneg_left (by linarith) h2.le
  have hy : y ≤ a + (2 : ℝ) ^ i * (2 * v) := by
    simp only [a, y]; rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) h2.le
  have f1 : ⌊a⌋ ≤ ⌊y⌋ := Int.floor_mono hay
  have f2 : (⌊y⌋ : ℝ) < ⌊a⌋ + ((⌊(2 : ℝ) ^ i * (2 * v)⌋₊ + 2 : ℕ) : ℝ) := by
    have e1 := Int.floor_le y
    have e2 := Int.lt_floor_add_one a
    have e3 := Nat.lt_floor_add_one ((2 : ℝ) ^ i * (2 * v))
    push_cast
    linarith
  have f2' : ⌊y⌋ < ⌊a⌋ + ((⌊(2 : ℝ) ^ i * (2 * v)⌋₊ + 2 : ℕ) : ℤ) := by exact_mod_cast f2
  exact Finset.mem_Ico.2 ⟨f1, f2'⟩

open Classical in
/-- Covering a cube by level-`i` cells: a family of labels complying with the level-`i` cap has
at most `(⌊2^{i+1} v⌋ + 2)^d k(2^{-i})` members in the cube. -/
lemma card_cube_le {N : ℕ} (p : Fin N → Prop) [DecidablePred p] {K u : ℝ} {M : ℕ}
    {X : ParticleConfig d N} {i : ℕ}
    (hcomp : ∀ κ : Fin d → ℤ, (Finset.univ.filter fun m =>
      p m ∧ dyadicIndex i (ParticlePosition X m) = κ).card ≤ bulkCap K u M N i)
    (c : OneParticle d) {v : ℝ} (hv : 0 ≤ v) :
    (Finset.univ.filter fun m => p m ∧ ParticlePosition X m ∈ closedCube c v).card ≤
      (⌊(2 : ℝ) ^ i * (2 * v)⌋₊ + 2) ^ d * bulkCap K u M N i := by
  classical
  set F := Finset.univ.filter fun m => p m ∧ ParticlePosition X m ∈ closedCube c v
  have hmaps : (F : Set (Fin N)).MapsTo (fun m => dyadicIndex i (ParticlePosition X m))
      (cubeIdx i c v) := by
    intro m hm
    simp only [F, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hm
    exact dyadicIndex_mem_cubeIdx hv hm.2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc ∑ κ ∈ cubeIdx i c v, (F.filter fun m => dyadicIndex i (ParticlePosition X m) = κ).card
      ≤ ∑ κ ∈ cubeIdx i c v, bulkCap K u M N i := by
        refine Finset.sum_le_sum fun κ _ => le_trans ?_ (hcomp κ)
        refine Finset.card_le_card fun m hm => ?_
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        exact ⟨hm.1.1, hm.2⟩
    _ = (cubeIdx i c v).card * bulkCap K u M N i := by rw [Finset.sum_const, smul_eq_mul]
    _ = _ := by rw [card_cubeIdx]

/-- The level choice: for `0 < v ≤ 1/2` there is `i` with `2v ≤ 2^{-i} < 4v`. -/
lemma exists_level {v : ℝ} (hv0 : 0 < v) (hv : v ≤ 1 / 2) :
    ∃ i : ℕ, 2 * v ≤ side i ∧ side i < 4 * v := by
  classical
  have hex : ∃ i : ℕ, side (i + 1) < 2 * v := by
    have h : Filter.Tendsto (fun i : ℕ => side (i + 1)) Filter.atTop (nhds 0) := by
      have := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
        (show (1 : ℝ) < 2 by norm_num))
      exact this.comp (Filter.tendsto_add_atTop_nat 1)
    exact (h.eventually (gt_mem_nhds (by linarith))).exists
  refine ⟨Nat.find hex, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]; simp only [side, pow_zero, inv_one]; linarith
    · have := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      push Not at this
      have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rwa [e] at this
  · have := Nat.find_spec hex
    rw [side_succ]; linarith

open Classical in
/-- The population bound for a complying sub-family. -/
lemma pop_le {N : ℕ} (p : Fin N → Prop) [DecidablePred p] {u K V₀ : ℝ} {M j : ℕ}
    (hu : 0 ≤ u) (hK : 0 ≤ K) (hV₀ : 1 ≤ V₀) (hj : 1 ≤ j) {X : ParticleConfig d N}
    (hcomp : ∀ j' < j, ∀ κ : Fin d → ℤ, (Finset.univ.filter fun m =>
      p m ∧ dyadicIndex j' (ParticlePosition X m) = κ).card ≤ bulkCap K u M N j')
    (c : OneParticle d) {v : ℝ} (hv1 : side j ≤ v) (hv2 : v ≤ V₀) :
    ((Finset.univ.filter fun m => p m ∧ ParticlePosition X m ∈ closedCube c v).card : ℝ) ≤
      (2 * V₀ + 3) ^ d * 4 ^ u * ((M : ℝ) + 1 + K * N * v ^ u) := by
  have hv0 : 0 < v := (side_pos j).trans_le hv1
  have h4u : (1 : ℝ) ≤ 4 ^ u := Real.one_le_rpow (by norm_num) hu
  have hB0 : (0 : ℝ) ≤ (2 * V₀ + 3) ^ d := by positivity
  have hKN : 0 ≤ K * N := mul_nonneg hK (Nat.cast_nonneg _)
  rcases le_or_gt v (1 / 2) with hv | hv
  · obtain ⟨i, hi1, hi2⟩ := exists_level hv0 hv
    have hij : i < j := by
      by_contra h
      push Not at h
      have := side_anti h
      have := side_pos j
      linarith
    have hc := card_cube_le p (hcomp i hij) c hv0.le
    have hfl : ⌊(2 : ℝ) ^ i * (2 * v)⌋₊ ≤ 1 := by
      refine Nat.floor_le_one_of_le_one ?_
      have := side_mul_two_pow i
      calc (2 : ℝ) ^ i * (2 * v) ≤ (2 : ℝ) ^ i * side i :=
            mul_le_mul_of_nonneg_left hi1 (by positivity)
        _ = 1 := by rw [mul_comm]; exact this
    have hcap := bulkCap_le hK M N i (u := u)
    have hsu : side i ^ u ≤ 4 ^ u * v ^ u := by
      rw [← Real.mul_rpow (by norm_num) hv0.le]
      exact Real.rpow_le_rpow (side_pos i).le hi2.le hu
    have hcR : ((Finset.univ.filter fun m => p m ∧ ParticlePosition X m ∈ closedCube c v).card
        : ℝ) ≤ ((⌊(2 : ℝ) ^ i * (2 * v)⌋₊ + 2 : ℕ) : ℝ) ^ d * (bulkCap K u M N i : ℝ) := by
      exact_mod_cast hc
    have hL : ((⌊(2 : ℝ) ^ i * (2 * v)⌋₊ + 2 : ℕ) : ℝ) ≤ 2 * V₀ + 3 := by
      have : ((⌊(2 : ℝ) ^ i * (2 * v)⌋₊ : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hfl
      push_cast; linarith
    calc _ ≤ ((⌊(2 : ℝ) ^ i * (2 * v)⌋₊ + 2 : ℕ) : ℝ) ^ d * (bulkCap K u M N i : ℝ) := hcR
      _ ≤ (2 * V₀ + 3) ^ d * ((M : ℝ) + 1 + K * N * side i ^ u) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hL d) hcap (Nat.cast_nonneg _) hB0
      _ ≤ (2 * V₀ + 3) ^ d * (4 ^ u * ((M : ℝ) + 1 + K * N * v ^ u)) := by
          refine mul_le_mul_of_nonneg_left ?_ hB0
          have h1 : K * N * side i ^ u ≤ K * N * (4 ^ u * v ^ u) :=
            mul_le_mul_of_nonneg_left hsu hKN
          have h2 : (M : ℝ) + 1 ≤ 4 ^ u * ((M : ℝ) + 1) := by
            nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
          nlinarith
      _ = _ := by ring
  · have hc := card_cube_le p (hcomp 0 hj) c hv0.le
    have hcap := bulkCap_le hK M N 0 (u := u)
    have hs0 : side 0 = 1 := by simp [side]
    rw [hs0, Real.one_rpow, mul_one] at hcap
    have hcR : ((Finset.univ.filter fun m => p m ∧ ParticlePosition X m ∈ closedCube c v).card
        : ℝ) ≤ ((⌊(2 : ℝ) ^ 0 * (2 * v)⌋₊ + 2 : ℕ) : ℝ) ^ d * (bulkCap K u M N 0 : ℝ) := by
      exact_mod_cast hc
    have hL : ((⌊(2 : ℝ) ^ 0 * (2 * v)⌋₊ + 2 : ℕ) : ℝ) ≤ 2 * V₀ + 3 := by
      have : ((⌊(2 : ℝ) ^ 0 * (2 * v)⌋₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ 0 * (2 * v) :=
        Nat.floor_le (by positivity)
      push_cast at this ⊢; linarith
    have hvu : (1 : ℝ) ≤ 4 ^ u * v ^ u := by
      rw [← Real.mul_rpow (by norm_num) hv0.le]
      exact Real.one_le_rpow (by linarith) hu
    calc _ ≤ ((⌊(2 : ℝ) ^ 0 * (2 * v)⌋₊ + 2 : ℕ) : ℝ) ^ d * (bulkCap K u M N 0 : ℝ) := hcR
      _ ≤ (2 * V₀ + 3) ^ d * ((M : ℝ) + 1 + K * N) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hL d) hcap (Nat.cast_nonneg _) hB0
      _ ≤ (2 * V₀ + 3) ^ d * (4 ^ u * ((M : ℝ) + 1 + K * N * v ^ u)) := by
          refine mul_le_mul_of_nonneg_left ?_ hB0
          have h1 : K * N ≤ 4 ^ u * (K * N * v ^ u) := by nlinarith
          have h2 : (M : ℝ) + 1 ≤ 4 ^ u * ((M : ℝ) + 1) := by
            nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
          nlinarith
      _ = _ := by ring

/-- **`sec:Rlocal#micro-exterior-pair-oscillation`**, population clause (L3244–L3246). -/
theorem tilePopulation : TilePopulationStep := by
  classical
  intro d u K V₀ M hu hK hV₀
  refine ⟨(2 * V₀ + 3) ^ d * 4 ^ u, by positivity, ?_⟩
  intro N j hj X hcomp c v hv1 hv2
  have h := pop_le (fun _ => True) hu hK hV₀ hj (X := X) (M := M)
    (fun j' hj' κ => by simpa [cellCount] using hcomp j' hj' κ) c hv1 hv2
  have e : mobileSet c v X = Finset.univ.filter fun m => True ∧ ParticlePosition X m ∈ closedCube c v := by
    unfold mobileSet; congr 1; ext m; simp
  rw [e]
  convert h using 3

end RieszPoincare.Providers.WholeMicro
