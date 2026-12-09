module

public import Mathlib
public import UniformLSI.Lib.Cluster.Ball
public import UniformLSI.Frozen.ConfigHaar

/-!
# Packing and shell sums on the torus

`pk_count`: a `t`-separated family within distance `R` of a point has at most
`C (1 + R/t)^d` members.  `ds_sum` and `ps_sum` are the resulting dyadic shell sums.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace UniformLSI.Lib.MobCurv
open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.Cluster
noncomputable section

theorem haar_closedBall_eq (y : UnitAddCircle) (ρ : ℝ) :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) (Metric.closedBall y ρ) =
      ENNReal.ofReal (min 1 (2 * ρ)) := by
  have h := AddCircle.volume_closedBall (T := (1:ℝ)) (x := y) ρ
  have h2 : (MeasureTheory.volume : Measure UnitAddCircle) = (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
  rw [h2] at h
  exact h

theorem torusHaar_near_set_le {d : ℕ} (y : Torus d) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    torusHaar d {z : Torus d | torusDist (y - z) ≤ ρ} ≤ ENNReal.ofReal ((2 * ρ) ^ d) := by
  have hmeas : MeasurableSet {z : Torus d | torusDist (y - z) ≤ ρ} :=
    measurableSet_le (continuous_torusDist.measurable.comp (measurable_const.sub measurable_id))
      measurable_const
  have h := torusHaar_near_le y hρ
  have e : (fun z : Torus d => if torusDist (y - z) ≤ ρ then (1 : ℝ≥0∞) else 0) =
      {z : Torus d | torusDist (y - z) ≤ ρ}.indicator (fun _ => 1) := by
    funext z; simp [Set.indicator_apply]
  rw [e, lintegral_indicator hmeas, setLIntegral_const, one_mul] at h
  exact h

theorem torusDist_le_of_coord {d : ℕ} (x : Torus d) {σ : ℝ} (h : ∀ j, ‖x j‖ ≤ σ) (hσ : 0 ≤ σ) :
    torusDist x ≤ Real.sqrt d * σ := by
  rw [torusDist, ← Real.sqrt_sq hσ, ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ j, ‖x j‖ ^ 2 ≤ ∑ _j : Fin d, σ ^ 2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2
    _ = d * σ ^ 2 := by simp

theorem coord_le_torusDist {d : ℕ} (x : Torus d) (j : Fin d) : ‖x j‖ ≤ torusDist x := by
  have h1 : ‖x j‖ ^ 2 ≤ torusDist x ^ 2 := by
    rw [torusDist_sq]
    exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
  exact le_of_sq_le_sq h1 (torusDist_nonneg _) |> fun h => by simpa using h


theorem pk_count (d : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ) (X : Config d m) (S : Finset (Fin m)) (c : Torus d)
    (t R : ℝ), 0 < t → 0 ≤ R → (∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → t ≤ torusDist (X s - X s')) →
    (∀ s ∈ S, torusDist (c - X s) ≤ R) → (S.card : ℝ) ≤ C * (1 + R / t) ^ d := by
  classical
  refine ⟨(4 * Real.sqrt d + 1) ^ d, one_le_pow₀ (by nlinarith [Real.sqrt_nonneg (d : ℝ)]),
    fun m X S c t R ht hR hsep hnear => ?_⟩
  have hC1 : (1 : ℝ) ≤ (4 * Real.sqrt d + 1) ^ d :=
    one_le_pow₀ (by nlinarith [Real.sqrt_nonneg (d : ℝ)])
  have hq1 : (1 : ℝ) ≤ (1 + R / t) ^ d :=
    one_le_pow₀ (by have := div_nonneg hR ht.le; linarith)
  by_cases hcard : S.card ≤ 1
  · calc (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard
      _ ≤ 1 * 1 := by norm_num
      _ ≤ _ := mul_le_mul hC1 hq1 zero_le_one (by linarith)
  push Not at hcard
  obtain ⟨s0, hs0, s1, hs1, hne⟩ := Finset.one_lt_card.1 hcard
  have hd : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      have := hsep s0 hs0 s1 hs1 hne
      simp [torusDist] at this
      linarith
    · exact h
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hts : t ≤ 2 * Real.sqrt d := by
    have h1 := hsep s0 hs0 s1 hs1 hne
    have h2 := torusDist_sq_le (X s0 - X s1)
    have h3 : t ^ 2 ≤ d / 4 := le_trans (pow_le_pow_left₀ ht.le h1 2) h2
    have h4 : (t) ^ 2 ≤ (2 * Real.sqrt d) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; nlinarith [Nat.cast_nonneg (α := ℝ) d]
    exact le_of_sq_le_sq h4 (by positivity) |> fun h => by simpa using h
  set σ : ℝ := t / (4 * Real.sqrt d) with hσ
  have hσ0 : 0 < σ := by positivity
  have hσ1 : 2 * σ ≤ 1 := by
    rw [hσ, ← mul_div_assoc, div_le_one (by positivity)]; nlinarith
  set B : Fin m → Set (Torus d) := fun s => Set.pi Set.univ fun j => Metric.closedBall (X s j) σ with hB
  have hBmeas : ∀ s ∈ S, MeasurableSet (B s) := fun s _ =>
    MeasurableSet.univ_pi fun j => measurableSet_closedBall
  have hBcoord : ∀ s z, z ∈ B s → ∀ j, ‖(X s - z) j‖ ≤ σ := by
    intro s z hz j
    have := hz j (Set.mem_univ j)
    rw [Metric.mem_closedBall, dist_eq_norm] at this
    simpa [norm_sub_rev] using this
  have hdisj : (S : Set (Fin m)).PairwiseDisjoint B := by
    intro s hs s' hs' hss'
    rw [Function.onFun, Set.disjoint_left]
    intro z hz hz'
    have hc : ∀ j, ‖(X s - X s') j‖ ≤ 2 * σ := by
      intro j
      have e1 := hBcoord s z hz j
      have e2 := hBcoord s' z hz' j
      have : (X s - X s') j = (X s - z) j - (X s' - z) j := by simp
      rw [this]
      calc ‖(X s - z) j - (X s' - z) j‖ ≤ ‖(X s - z) j‖ + ‖(X s' - z) j‖ := norm_sub_le _ _
        _ ≤ 2 * σ := by linarith
    have h1 := torusDist_le_of_coord _ hc (by positivity)
    have h2 := hsep s hs s' hs' hss'
    have : Real.sqrt d * (2 * σ) = t / 2 := by
      rw [hσ]; field_simp; ring
    linarith
  have hmeasB : ∀ s ∈ S, torusHaar d (B s) = ENNReal.ofReal ((2 * σ) ^ d) := by
    intro s _
    simp only [hB]
    unfold torusHaar
    rw [Measure.pi_pi]
    simp_rw [haar_closedBall_eq, min_eq_right hσ1]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (ENNReal.ofReal_pow (by positivity) d).symm
  have hsub : (⋃ s ∈ S, B s) ⊆ {z : Torus d | torusDist (c - z) ≤ R + Real.sqrt d * σ} := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨s, hs, hzs⟩ := hz
    have h1 := torusDist_le_of_coord _ (hBcoord s z hzs) hσ0.le
    have h2 := torusDist_add_le (c - X s) (X s - z)
    rw [sub_add_sub_cancel] at h2
    show torusDist (c - z) ≤ _
    linarith [hnear s hs]
  have hmain : (S.card : ENNReal) * ENNReal.ofReal ((2 * σ) ^ d) ≤
      ENNReal.ofReal ((2 * (R + Real.sqrt d * σ)) ^ d) := by
    calc (S.card : ENNReal) * ENNReal.ofReal ((2 * σ) ^ d)
        = ∑ s ∈ S, torusHaar d (B s) := by
          rw [Finset.sum_congr rfl hmeasB]; simp
      _ = torusHaar d (⋃ s ∈ S, B s) := (measure_biUnion_finset hdisj hBmeas).symm
      _ ≤ torusHaar d {z : Torus d | torusDist (c - z) ≤ R + Real.sqrt d * σ} := measure_mono hsub
      _ ≤ _ := torusHaar_near_set_le c (by positivity)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmain
  have hpos : 0 < (2 * σ) ^ d := by positivity
  have h1 : (S.card : ℝ) ≤ (2 * (R + Real.sqrt d * σ)) ^ d / (2 * σ) ^ d :=
    (le_div_iff₀ hpos).2 hmain
  have h2 : (2 * (R + Real.sqrt d * σ)) ^ d / (2 * σ) ^ d = ((R + Real.sqrt d * σ) / σ) ^ d := by
    rw [← div_pow]; congr 1; field_simp
  have h3 : (R + Real.sqrt d * σ) / σ = 4 * Real.sqrt d * (R / t) + Real.sqrt d := by
    rw [hσ]; field_simp
  have h4 : 4 * Real.sqrt d * (R / t) + Real.sqrt d ≤ (4 * Real.sqrt d + 1) * (1 + R / t) := by
    have := div_nonneg hR ht.le
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  calc (S.card : ℝ) ≤ ((R + Real.sqrt d * σ) / σ) ^ d := h2 ▸ h1
    _ = (4 * Real.sqrt d * (R / t) + Real.sqrt d) ^ d := by rw [h3]
    _ ≤ ((4 * Real.sqrt d + 1) * (1 + R / t)) ^ d :=
        pow_le_pow_left₀ (by have := div_nonneg hR ht.le; positivity) h4 d
    _ = _ := mul_pow _ _ _

theorem sum_buckets {ι : Type*} (T : Finset ι) (u : ι → ℕ) (F : ι → ℝ) (B : ℕ → ℝ) (K : ℝ)
    (hB : ∀ n, ∑ i ∈ T.filter (fun i => u i = n), F i ≤ B n) (hK : ∀ N, ∑ n ∈ Finset.range N, B n ≤ K) : ∑ i ∈ T, F i ≤ K := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := Finset.range (T.sup u + 1)) (g := u)
    (fun i hi => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := u) hi)))]
  exact (Finset.sum_le_sum fun n _ => hB n).trans (hK _)

theorem geom_half_le (c : ℝ) (hc : 0 ≤ c) (N : ℕ) : ∑ n ∈ Finset.range N, c * (1 / 2 : ℝ) ^ n ≤ 2 * c := by
  rw [← Finset.mul_sum]
  have := sum_geometric_two_le N
  nlinarith

/-- the dyadic bucket of a nonnegative ratio -/
def bkt (x : ℝ) : ℕ := Nat.log 2 ⌊x⌋₊ + 1

theorem lt_pow_bkt {x : ℝ} (_hx : 0 ≤ x) : x < 2 ^ bkt x := by
  unfold bkt
  have h1 : ⌊x⌋₊ < 2 ^ (Nat.log 2 ⌊x⌋₊ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : ((⌊x⌋₊ : ℕ) : ℝ) + 1 ≤ 2 ^ (Nat.log 2 ⌊x⌋₊ + 1) := by exact_mod_cast h1
  have h3 := Nat.lt_floor_add_one x
  linarith

theorem pow_bkt_le {x : ℝ} (hx : 0 ≤ x) (h : 2 ≤ bkt x) : 2 ^ (bkt x - 1) ≤ x := by
  unfold bkt at h ⊢
  simp only [Nat.add_sub_cancel]
  have hf : ⌊x⌋₊ ≠ 0 := by
    intro h0
    rw [h0] at h
    simp at h
  have h1 : 2 ^ Nat.log 2 ⌊x⌋₊ ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 hf
  have h2 : ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
  have h3 := Nat.floor_le hx
  push_cast at h2
  linarith


theorem bucket_card (d : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ) (X : Config d m) (S : Finset (Fin m))
    (c : Torus d) (t : ℝ), 0 < t → (∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → t ≤ torusDist (X s - X s')) →
    ∀ n : ℕ, ((S.filter (fun s => bkt (torusDist (c - X s) / t) = n)).card : ℝ) ≤ C * ((2 : ℝ) ^ d) ^ n := by
  classical
  obtain ⟨Cp, hCp1, hCp⟩ := pk_count d
  refine ⟨Cp * 2 ^ d, ?_, fun m X S c t ht hsep n => ?_⟩
  · have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    nlinarith
  have hcnt := hCp m X (S.filter (fun s => bkt (torusDist (c - X s) / t) = n)) c t (2 ^ n * t) ht
    (by positivity)
    (fun s hs s' hs' h => hsep s (Finset.mem_filter.1 hs).1 s' (Finset.mem_filter.1 hs').1 h)
    (fun s hs => by
      have := lt_pow_bkt (div_nonneg (torusDist_nonneg (c - X s)) ht.le)
      rw [(Finset.mem_filter.1 hs).2] at this
      have := (div_lt_iff₀ ht).1 this
      linarith)
  have h5 : (1 + 2 ^ n * t / t) ^ d ≤ (2 * 2 ^ n) ^ d := by
    rw [mul_div_assoc, div_self ht.ne', mul_one]
    exact pow_le_pow_left₀ (by positivity)
      (by nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (n := n) (by norm_num)]) d
  have h6 : (2 * 2 ^ n : ℝ) ^ d = 2 ^ d * (2 ^ d) ^ n := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n d]
  have h7 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ Cp)
  calc _ ≤ _ := hcnt
    _ ≤ Cp * (2 * 2 ^ n) ^ d := h7
    _ = Cp * 2 ^ d * (2 ^ d) ^ n := by rw [h6]; ring

theorem ds_sum (d : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ) (X : Config d m) (S : Finset (Fin m)) (c : Torus d)
    (t Λ : ℝ), 0 < t → 1 ≤ Λ → (∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → t ≤ torusDist (X s - X s')) →
    ∑ s ∈ S, ((1 + torusDist (c - X s) / (Λ * t)) ^ (d + 1))⁻¹ ≤ C * Λ ^ (d + 1) := by
  classical
  obtain ⟨Cp, hCp1, hCp⟩ := pk_count d
  refine ⟨Cp * 2 ^ d * 2 ^ (d + 1) * 2, ?_, fun m X S c t Λ ht hΛ hsep => ?_⟩
  · have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) ≤ 2 ^ (d + 1) := one_le_pow₀ (by norm_num)
    have h1 : 1 ≤ Cp * 2 ^ d := by nlinarith
    have h2 : 1 ≤ Cp * 2 ^ d * 2 ^ (d + 1) := by nlinarith
    linarith
  set x : Fin m → ℝ := fun s => torusDist (c - X s) / t with hx
  have hx0 : ∀ s, 0 ≤ x s := fun s => div_nonneg (torusDist_nonneg _) ht.le
  have hΛ0 : 0 < Λ := by linarith
  have hker : ∀ s, ((1 + torusDist (c - X s) / (Λ * t)) ^ (d + 1))⁻¹ ≤
      (2 * Λ) ^ (d + 1) * ((1 / 2 : ℝ) ^ (bkt (x s))) ^ (d + 1) := by
    intro s
    have hxs := hx0 s
    have hr : torusDist (c - X s) / (Λ * t) = x s / Λ := by
      rw [hx]; field_simp
    rw [hr]
    have hk1 : ((1 + x s / Λ) ^ (d + 1))⁻¹ ≤ (Λ / 2 ^ (bkt (x s) - 1)) ^ (d + 1) := by
      by_cases hb : 2 ≤ bkt (x s)
      · have h2 := pow_bkt_le hxs hb
        have hp : (0 : ℝ) < 2 ^ (bkt (x s) - 1) := by positivity
        have : Λ / x s ≤ Λ / 2 ^ (bkt (x s) - 1) := div_le_div_of_nonneg_left hΛ0.le hp h2
        have hxpos : 0 < x s := lt_of_lt_of_le hp h2
        have h3 : ((1 + x s / Λ))⁻¹ ≤ Λ / x s := by
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hxpos]
          nlinarith [div_mul_cancel₀ (x s) hΛ0.ne']
        rw [← inv_pow]
        exact pow_le_pow_left₀ (by positivity) (h3.trans this) _
      · have hb1 : bkt (x s) = 1 := by unfold bkt at hb ⊢; omega
        rw [hb1]
        simp only [Nat.sub_self, pow_zero, div_one]
        have : (1 : ℝ) ≤ Λ ^ (d + 1) := one_le_pow₀ hΛ
        have h4 : ((1 + x s / Λ) ^ (d + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀
          (one_le_pow₀ (by have := div_nonneg hxs hΛ0.le; linarith))
        linarith
    refine hk1.trans (le_of_eq ?_)
    have : Λ / 2 ^ (bkt (x s) - 1) = 2 * Λ * (1 / 2 : ℝ) ^ (bkt (x s)) := by
      have hb1 : 1 ≤ bkt (x s) := by unfold bkt; omega
      obtain ⟨k, hk⟩ : ∃ k, bkt (x s) = k + 1 := ⟨bkt (x s) - 1, by omega⟩
      rw [hk]; simp only [Nat.add_sub_cancel, pow_succ]
      have h2n : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      field_simp
      linarith
    rw [this, mul_pow]
  have hbucket : ∀ n, ∑ s ∈ S.filter (fun s => bkt (x s) = n),
      (2 * Λ) ^ (d + 1) * ((1 / 2 : ℝ) ^ (bkt (x s))) ^ (d + 1) ≤
      Cp * 2 ^ d * (2 * Λ) ^ (d + 1) * (1 / 2 : ℝ) ^ n := by
    intro n
    rw [Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_filter.1 hs).2] :
      ∀ s ∈ S.filter (fun s => bkt (x s) = n), (2 * Λ) ^ (d + 1) * ((1 / 2 : ℝ) ^ (bkt (x s))) ^ (d + 1) =
        (2 * Λ) ^ (d + 1) * ((1 / 2 : ℝ) ^ n) ^ (d + 1)), Finset.sum_const, nsmul_eq_mul]
    have hcnt := hCp m X (S.filter (fun s => bkt (x s) = n)) c t (2 ^ n * t) ht (by positivity)
      (fun s hs s' hs' h => hsep s (Finset.mem_filter.1 hs).1 s' (Finset.mem_filter.1 hs').1 h)
      (fun s hs => by
        have := lt_pow_bkt (hx0 s)
        rw [(Finset.mem_filter.1 hs).2] at this
        have h2 : torusDist (c - X s) ≤ 2 ^ n * t := by
          have := (div_lt_iff₀ ht).1 (show torusDist (c - X s) / t < 2 ^ n from this)
          linarith
        exact h2)
    have h5 : (1 + 2 ^ n * t / t) ^ d ≤ (2 * 2 ^ n) ^ d := by
      rw [mul_div_assoc, div_self ht.ne', mul_one]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (n := n) (by norm_num)]) d
    have h6 : (2 * 2 ^ n : ℝ) ^ d = 2 ^ d * (2 ^ d) ^ n := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n d]
    have h7 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ Cp)
    have h8 : ((S.filter (fun s => bkt (x s) = n)).card : ℝ) ≤ Cp * (2 ^ d * (2 ^ d) ^ n) :=
      hcnt.trans (by rw [← h6]; exact h7)
    calc ((S.filter (fun s => bkt (x s) = n)).card : ℝ) * ((2 * Λ) ^ (d + 1) * ((1 / 2 : ℝ) ^ n) ^ (d + 1))
        ≤ (Cp * (2 ^ d * (2 ^ d) ^ n)) * ((2 * Λ) ^ (d + 1) * ((1 / 2 : ℝ) ^ n) ^ (d + 1)) :=
          mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = Cp * 2 ^ d * (2 * Λ) ^ (d + 1) * (1 / 2 : ℝ) ^ n := by
          have : ((2 : ℝ) ^ d) ^ n * ((1 / 2 : ℝ) ^ n) ^ (d + 1) = (1 / 2 : ℝ) ^ n := by
            have h2n : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
            rw [pow_right_comm, pow_succ, ← mul_assoc, ← mul_pow, h2n, one_pow, one_mul]
          calc (Cp * (2 ^ d * (2 ^ d) ^ n)) * ((2 * Λ) ^ (d + 1) * ((1 / 2 : ℝ) ^ n) ^ (d + 1))
              = Cp * 2 ^ d * (2 * Λ) ^ (d + 1) * (((2 : ℝ) ^ d) ^ n * ((1 / 2 : ℝ) ^ n) ^ (d + 1)) := by ring
            _ = _ := by rw [this]
  have key := sum_buckets S (fun s => bkt (x s))
    (fun s => ((1 + torusDist (c - X s) / (Λ * t)) ^ (d + 1))⁻¹)
    (fun n => Cp * 2 ^ d * (2 * Λ) ^ (d + 1) * (1 / 2 : ℝ) ^ n)
    (2 * (Cp * 2 ^ d * (2 * Λ) ^ (d + 1)))
    (fun n => (Finset.sum_le_sum fun s _ => hker s).trans (hbucket n))
    (fun N => geom_half_le _ (by positivity) N)
  calc _ ≤ 2 * (Cp * 2 ^ d * (2 * Λ) ^ (d + 1)) := key
    _ = Cp * 2 ^ d * 2 ^ (d + 1) * 2 * Λ ^ (d + 1) := by rw [mul_pow]; ring
theorem ms_sum {Y : ℕ} {q a b K N : ℝ} (hY : 2 ≤ Y) (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (hqy : ∀ k : ℕ, q ^ k = ((Y : ℝ) ^ k) ^ (-b)) (hr : 1 < (Y : ℝ) * q) (hK : 1 ≤ K)
    (hN : 0 ≤ N) (U : ℕ) :
    ∑ u ∈ range U, min N (K * (Y : ℝ) ^ u) * q ^ u ≤
      ((Y : ℝ) * q / ((Y : ℝ) * q - 1) + 1 / (1 - q)) * (K ^ b * N ^ a) := by
  set y : ℝ := (Y : ℝ) with hydef
  have hy : 1 < y := by rw [hydef]; exact_mod_cast hY
  have hK0 : 0 < K := by linarith
  have hy0 : 0 < y := by linarith
  have hr0 : 0 < y * q - 1 := by linarith
  have hq' : 0 < 1 - q := by linarith
  rcases lt_or_ge N K with hNK | hNK
  · -- all terms use `N`
    have h1 : ∑ u ∈ range U, min N (K * y ^ u) * q ^ u ≤ ∑ u ∈ range U, N * q ^ u :=
      Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    have h2 : ∑ u ∈ range U, N * q ^ u ≤ N * (1 / (1 - q)) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hN
      have := geom_sum_Ico_le_of_lt_one (m := 0) (n := U) hq0.le hq1
      rw [Finset.range_eq_Ico]; simpa only [pow_zero] using this
    have h3 : N ≤ K ^ b * N ^ a := by
      rcases hN.eq_or_lt with h0 | h0
      · rw [← h0]; positivity
      · have : N = N ^ a * N ^ b := by rw [← Real.rpow_add h0, hab, Real.rpow_one]
        have hb' : N ^ b ≤ K ^ b := Real.rpow_le_rpow hN hNK.le hb.le
        calc N = N ^ a * N ^ b := this
          _ ≤ N ^ a * K ^ b := mul_le_mul_of_nonneg_left hb' (by positivity)
          _ = K ^ b * N ^ a := mul_comm _ _
    have hc : 0 ≤ 1 / (1 - q) := by positivity
    calc _ ≤ N * (1 / (1 - q)) := h1.trans h2
      _ ≤ (K ^ b * N ^ a) * (1 / (1 - q)) := mul_le_mul_of_nonneg_right h3 hc
      _ ≤ _ := by
          have : 0 ≤ y * q / (y * q - 1) * (K ^ b * N ^ a) := by positivity
          nlinarith
  · -- threshold index
    have hN0 : 0 < N := by linarith
    have hNK1 : 1 ≤ N / K := by rw [le_div_iff₀ hK0]; linarith
    set u₀ : ℕ := Nat.log Y ⌊N / K⌋₊ with hu₀
    have hfl : 1 ≤ ⌊N / K⌋₊ := Nat.le_floor (by simpa using hNK1)
    have hY0 : (Y : ℝ) ^ u₀ ≤ N / K := by
      have h1 : Y ^ u₀ ≤ ⌊N / K⌋₊ := Nat.pow_log_le_self Y (by omega)
      have h2 : ((Y ^ u₀ : ℕ) : ℝ) ≤ (⌊N / K⌋₊ : ℝ) := by exact_mod_cast h1
      have h3 := Nat.floor_le (show 0 ≤ N / K by positivity)
      push_cast at h2
      linarith
    have hY1 : N / K < (Y : ℝ) ^ (u₀ + 1) := by
      have h1 : ⌊N / K⌋₊ < Y ^ (u₀ + 1) := Nat.lt_pow_succ_log_self (by omega) _
      have h2 : ((⌊N / K⌋₊ : ℕ) : ℝ) + 1 ≤ ((Y ^ (u₀ + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 := Nat.lt_floor_add_one (N / K)
      push_cast at h2
      linarith
    -- the pointwise split
    have hterm : ∀ u ∈ range U, min N (K * (Y : ℝ) ^ u) * q ^ u ≤
        (if u ≤ u₀ then K * ((y * q) ^ u) else 0) + (if u₀ < u then N * q ^ u else 0) := by
      intro u _
      by_cases hu : u ≤ u₀
      · have : min N (K * (Y : ℝ) ^ u) * q ^ u ≤ K * (y * q) ^ u := by
          rw [mul_pow, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        simp only [hu, ite_true, not_lt.2 hu, ite_false, add_zero]
        exact this
      · have hu' : u₀ < u := not_le.1 hu
        simp only [hu, ite_false, hu', ite_true, zero_add]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    have hsplit := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at hsplit
    refine hsplit.trans ?_
    have hA : ∑ u ∈ (range U).filter (fun u => u ≤ u₀), K * (y * q) ^ u ≤
        K * ((y * q) ^ (u₀ + 1) / (y * q - 1)) := by
      calc _ ≤ ∑ u ∈ range (u₀ + 1), K * (y * q) ^ u := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro u hu
            simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
            omega
        _ = K * ∑ u ∈ range (u₀ + 1), (y * q) ^ u := by rw [Finset.mul_sum]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ hK0.le
            rw [geom_sum_eq hr.ne']
            rw [div_le_div_iff_of_pos_right hr0]
            linarith [pow_pos (show 0 < y * q by linarith) (u₀ + 1)]
    have hB : ∑ u ∈ (range U).filter (fun u => u₀ < u), N * q ^ u ≤ N * (q ^ (u₀ + 1) / (1 - q)) := by
      have : (range U).filter (fun u => u₀ < u) = Finset.Ico (u₀ + 1) U := by
        ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [this, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hq0.le hq1) hN
    have hpowA : (y * q) ^ (u₀ + 1) = (y * q) * ((Y : ℝ) ^ u₀) ^ a := by
      have hq0' := hqy u₀
      have hp : 0 < y ^ u₀ := by positivity
      have e1 : y ^ u₀ * (y ^ u₀) ^ (-b) = (y ^ u₀) ^ a := by
        rw [show y ^ u₀ * (y ^ u₀) ^ (-b) = (y ^ u₀) ^ (1 : ℝ) * (y ^ u₀) ^ (-b) by
          rw [Real.rpow_one], ← Real.rpow_add hp]
        congr 1; linarith
      have : (y * q) ^ u₀ = ((Y : ℝ) ^ u₀) ^ a := by
        rw [mul_pow, hq0']; exact e1
      rw [pow_succ, this, mul_comm]
    have hKa : K * (N / K) ^ a = K ^ b * N ^ a := by
      rw [Real.div_rpow hN0.le hK0.le]
      have e : K * (K ^ a)⁻¹ = K ^ b := by
        rw [← Real.rpow_neg hK0.le]
        nth_rewrite 1 [← Real.rpow_one K]
        rw [← Real.rpow_add hK0]
        congr 1; linarith
      rw [div_eq_mul_inv]
      calc K * (N ^ a * (K ^ a)⁻¹) = (K * (K ^ a)⁻¹) * N ^ a := by ring
        _ = _ := by rw [e]
    have hA' : K * ((y * q) ^ (u₀ + 1) / (y * q - 1)) ≤ y * q / (y * q - 1) * (K ^ b * N ^ a) := by
      rw [hpowA, ← hKa]
      have h1 : ((Y : ℝ) ^ u₀) ^ a ≤ (N / K) ^ a := Real.rpow_le_rpow (by positivity) hY0 ha.le
      calc K * (y * q * ((Y : ℝ) ^ u₀) ^ a / (y * q - 1))
          = (y * q / (y * q - 1)) * (K * ((Y : ℝ) ^ u₀) ^ a) := by ring
        _ ≤ (y * q / (y * q - 1)) * (K * (N / K) ^ a) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hK0.le) (by positivity)
    have hB' : N * (q ^ (u₀ + 1) / (1 - q)) ≤ 1 / (1 - q) * (K ^ b * N ^ a) := by
      have h1 : q ^ (u₀ + 1) ≤ (N / K) ^ (-b) := by
        rw [hqy]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hY1.le (by linarith)
      have h2 : N * (N / K) ^ (-b) = K ^ b * N ^ a := by
        rw [Real.div_rpow hN0.le hK0.le, Real.rpow_neg hN0.le, Real.rpow_neg hK0.le]
        have e : N * (N ^ b)⁻¹ = N ^ a := by
          rw [← Real.rpow_neg hN0.le]
          nth_rewrite 1 [← Real.rpow_one N]
          rw [← Real.rpow_add hN0]
          congr 1; linarith
        rw [div_eq_mul_inv, inv_inv]
        calc N * ((N ^ b)⁻¹ * K ^ b) = (N * (N ^ b)⁻¹) * K ^ b := by ring
          _ = _ := by rw [e, mul_comm]
      calc N * (q ^ (u₀ + 1) / (1 - q)) = (1 / (1 - q)) * (N * q ^ (u₀ + 1)) := by ring
        _ ≤ (1 / (1 - q)) * (N * (N / K) ^ (-b)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hN) (by positivity)
        _ = _ := by rw [h2]
    calc _ ≤ y * q / (y * q - 1) * (K ^ b * N ^ a) + 1 / (1 - q) * (K ^ b * N ^ a) :=
          add_le_add (hA.trans hA') (hB.trans hB')
      _ = _ := by ring


theorem ps_sum (d : ℕ) {τ : ℝ} (hτ0 : 0 < τ) (hτd : τ < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (X : Config d m) (S : Finset (Fin m)) (c : Torus d) (t N : ℝ),
      0 < t → 0 ≤ N → (S.card : ℝ) ≤ N → (∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → t ≤ torusDist (X s - X s')) →
      (∀ s ∈ S, t ≤ torusDist (c - X s)) →
      ∑ s ∈ S, torusDist (c - X s) ^ (-τ) ≤ C * t ^ (-τ) * N ^ (((d : ℝ) - τ) / d) := by
  classical
  obtain ⟨Cb, hCb1, hCb⟩ := bucket_card d
  have hd0 : (0 : ℝ) < d := by linarith
  set a : ℝ := ((d : ℝ) - τ) / d with hadef
  set b : ℝ := τ / d with hbdef
  have ha : 0 < a := div_pos (by linarith) hd0
  have hb : 0 < b := div_pos hτ0 hd0
  have hab : a + b = 1 := by rw [hadef, hbdef]; field_simp; ring
  set qq : ℝ := (2 : ℝ) ^ (-τ) with hqq
  have hqq0 : 0 < qq := Real.rpow_pos_of_pos (by norm_num) _
  have hqq1 : qq < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hqqk : ∀ k : ℕ, qq ^ k = (((2 ^ d : ℕ) : ℝ) ^ k) ^ (-b) := by
    intro k
    rw [hqq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    push_cast
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    rw [hbdef]; push_cast; field_simp
  have hr : 1 < ((2 ^ d : ℕ) : ℝ) * qq := by
    rw [hqq]
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    exact Real.one_lt_rpow (by norm_num) (by linarith)
  set K₁ : ℝ := Cb with hK₁
  have hK₁1 : 1 ≤ K₁ := hCb1
  refine ⟨2 ^ τ * (((2 ^ d : ℕ) : ℝ) * qq / (((2 ^ d : ℕ) : ℝ) * qq - 1) + 1 / (1 - qq)) * K₁ ^ b,
    by have : 0 < ((2 ^ d : ℕ) : ℝ) * qq - 1 := by linarith
       have : 0 < 1 - qq := by linarith
       positivity, fun m X S c t N ht hN hcard hsep hfar => ?_⟩
  set x : Fin m → ℝ := fun s => torusDist (c - X s) / t with hx
  have hx1 : ∀ s ∈ S, 1 ≤ x s := fun s hs => by rw [hx, le_div_iff₀ ht, one_mul]; exact hfar s hs
  have hrs : ∀ s ∈ S, 2 ^ (bkt (x s) - 1) * t ≤ torusDist (c - X s) := by
    intro s hs
    have h1 : (2 : ℝ) ^ (bkt (x s) - 1) ≤ x s := by
      by_cases hb2 : 2 ≤ bkt (x s)
      · exact pow_bkt_le (by linarith [hx1 s hs]) hb2
      · have : bkt (x s) = 1 := by unfold bkt at hb2 ⊢; omega
        rw [this]; simpa using hx1 s hs
    have h2 := h1
    simp only [hx] at h2
    exact (le_div_iff₀ ht).1 h2
  have hker : ∀ s ∈ S, torusDist (c - X s) ^ (-τ) ≤ t ^ (-τ) * 2 ^ τ * qq ^ (bkt (x s)) := by
    intro s hs
    have hu1 : 1 ≤ bkt (x s) := by unfold bkt; omega
    have hpos : 0 < (2 : ℝ) ^ (bkt (x s) - 1) * t := by positivity
    have h1 : torusDist (c - X s) ^ (-τ) ≤ ((2 : ℝ) ^ (bkt (x s) - 1) * t) ^ (-τ) :=
      Real.rpow_le_rpow_of_nonpos hpos (hrs s hs) (by linarith)
    refine h1.trans (le_of_eq ?_)
    rw [Real.mul_rpow (by positivity) ht.le]
    obtain ⟨k, hk⟩ : ∃ k, bkt (x s) = k + 1 := ⟨bkt (x s) - 1, by omega⟩
    have e : ((2 : ℝ) ^ k) ^ (-τ) = 2 ^ τ * qq ^ (k + 1) := by
      rw [hqq, ← Real.rpow_natCast ((2 : ℝ) ^ (-τ)) (k + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    rw [hk, Nat.add_sub_cancel, e]
    ring
  have hbucket : ∀ n, ∑ s ∈ S.filter (fun s => bkt (x s) = n), torusDist (c - X s) ^ (-τ) ≤
      t ^ (-τ) * 2 ^ τ * (min N (K₁ * ((2 ^ d : ℕ) : ℝ) ^ n) * qq ^ n) := by
    intro n
    have hnn : 0 ≤ min N (K₁ * ((2 ^ d : ℕ) : ℝ) ^ n) * qq ^ n :=
      mul_nonneg (le_min hN (by positivity)) (by positivity)
    have hc : ((S.filter (fun s => bkt (x s) = n)).card : ℝ) ≤ min N (K₁ * ((2 ^ d : ℕ) : ℝ) ^ n) := by
      refine le_min (le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hcard) ?_
      have := hCb m X S c t ht hsep n
      push_cast
      exact this
    calc _ ≤ ∑ s ∈ S.filter (fun s => bkt (x s) = n), t ^ (-τ) * 2 ^ τ * qq ^ n := by
          refine Finset.sum_le_sum fun s hs => ?_
          have := hker s (Finset.mem_filter.1 hs).1
          rw [(Finset.mem_filter.1 hs).2] at this
          exact this
      _ = ((S.filter (fun s => bkt (x s) = n)).card : ℝ) * (t ^ (-τ) * 2 ^ τ * qq ^ n) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ min N (K₁ * ((2 ^ d : ℕ) : ℝ) ^ n) * (t ^ (-τ) * 2 ^ τ * qq ^ n) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  have key := sum_buckets S (fun s => bkt (x s)) (fun s => torusDist (c - X s) ^ (-τ))
    (fun n => t ^ (-τ) * 2 ^ τ * (min N (K₁ * ((2 ^ d : ℕ) : ℝ) ^ n) * qq ^ n))
    (t ^ (-τ) * 2 ^ τ * (((2 ^ d : ℕ) : ℝ) * qq / (((2 ^ d : ℕ) : ℝ) * qq - 1) + 1 / (1 - qq)) *
      (K₁ ^ b * N ^ a)) hbucket
    (fun U => by
      rw [← Finset.mul_sum]
      calc _ ≤ t ^ (-τ) * 2 ^ τ * ((((2 ^ d : ℕ) : ℝ) * qq / (((2 ^ d : ℕ) : ℝ) * qq - 1) + 1 / (1 - qq)) *
          (K₁ ^ b * N ^ a)) :=
            mul_le_mul_of_nonneg_left (ms_sum (Nat.le_self_pow (Nat.cast_pos.1 hd0).ne' 2) hqq0 hqq1 ha hb hab hqqk hr hK₁1 hN U)
              (by positivity)
        _ = _ := by ring)
  calc _ ≤ _ := key
    _ = _ := by ring
end
end UniformLSI.Lib.MobCurv
