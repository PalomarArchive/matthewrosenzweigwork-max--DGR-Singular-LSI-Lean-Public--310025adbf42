import RieszPoincare.Providers.WholeRmeso.CoreAssembly

set_option autoImplicit false

/-!
# Ball populations and the profile sum (inputs of `TestCostStep`, source L3153–L3183)

* `cnt_le` — every closed ball of radius `2^a r_i / 8` (`r_i = 2^{-i}`, `i ≤ j`) holds at most
  `2^{au} L♯ N r_i^u` particles (`L♯ = Locc`): a nonempty such ball of radius `≤ r_{i-a}/4` lies in
  the closed ball of radius `r_{i-a}/2` about one of its particles, where `φ(2^{i-a}·) = 1`, so its
  population is at most `occ_{i-a,l} · N r_{i-a}^u`; for `a > i` use `N ≤ N (2^a r_i)^u`.
  (Re-derived; the source's "every ball of radius `r ≤ v ≤ 1` holds `≤ C L N v^u` particles".)
* `sum_chiP_le` — `∑ᵢ χ(xᵢ) ≤ Cχ L♯ m_r` (source L3150–L3152, shell sum with `σ = 0`).
-/

open MeasureTheory Real

namespace RieszPoincare.Providers.WholeRmesoTest

open RieszPoincare.Providers.WholeRmeso RieszPoincare.Providers.WholeMain
  RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail

variable {d N : ℕ}

/-- Number of particles within distance `t` of `y`. -/
noncomputable def cnt (X : ParticleConfig d N) (y : OneParticle d) (t : ℝ) : ℝ :=
  ((Finset.univ.filter fun m : Fin N => ‖ParticlePosition X m - y‖ ≤ t).card : ℝ)

lemma cnt_eq_sum (X : ParticleConfig d N) (y : OneParticle d) (t : ℝ) :
    cnt X y t = ∑ m, (if ‖ParticlePosition X m - y‖ ≤ t then (1 : ℝ) else 0) := by
  unfold cnt
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> simp

lemma cnt_le_N (X : ParticleConfig d N) (y : OneParticle d) (t : ℝ) : cnt X y t ≤ N := by
  unfold cnt
  have := Finset.card_filter_le (Finset.univ : Finset (Fin N))
    (fun m => ‖ParticlePosition X m - y‖ ≤ t)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

lemma cnt_mono (X : ParticleConfig d N) (y : OneParticle d) {t t' : ℝ} (h : t ≤ t') :
    cnt X y t ≤ cnt X y t' := by
  unfold cnt
  norm_cast
  refine Finset.card_le_card fun m hm => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
  exact hm.trans h

lemma ballBump_eq_one_of {y : OneParticle d} (hy : ‖y‖ ≤ 1 / 2) : ballBump d y = 1 := by
  unfold ballBump
  refine (ballBumpData d).one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hy

/-- A ball of radius `r_i/4` holds at most `L♯ N r_i^u` particles (`i ≤ j`). -/
lemma cnt_le_occ (u : ℝ) {i j : ℕ} (hij : i ≤ j) (X : ParticleConfig d N) (y : OneParticle d) :
    cnt X y (side i / 4) ≤ Locc u j X * mr N u i := by
  classical
  set S := Finset.univ.filter fun m : Fin N => ‖ParticlePosition X m - y‖ ≤ side i / 4 with hS
  rcases S.eq_empty_or_nonempty with h | ⟨l, hl⟩
  · unfold cnt; rw [← hS, h]
    simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (zero_le_one.trans (one_le_Locc u j X)) (mr_nonneg _ _ _)
  · have hN : 0 < N := Nat.zero_lt_of_lt l.isLt
    have hmr := mr_pos hN u i
    have hl' : ‖ParticlePosition X l - y‖ ≤ side i / 4 := (Finset.mem_filter.1 hl).2
    have key : (S.card : ℝ) ≤ ∑ m, ballBump d ((2 : ℝ) ^ i •
        (ParticlePosition X m - ParticlePosition X l)) := by
      calc (S.card : ℝ) = ∑ m ∈ S, ballBump d ((2 : ℝ) ^ i •
            (ParticlePosition X m - ParticlePosition X l)) := by
            rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
            refine Finset.sum_congr rfl fun m hm => ?_
            have hm' : ‖ParticlePosition X m - y‖ ≤ side i / 4 := (Finset.mem_filter.1 hm).2
            symm; apply ballBump_eq_one_of
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
            have h1 : ‖ParticlePosition X m - ParticlePosition X l‖ ≤ side i / 2 := by
              calc ‖ParticlePosition X m - ParticlePosition X l‖
                  = ‖(ParticlePosition X m - y) - (ParticlePosition X l - y)‖ := by
                    congr 1; abel
                _ ≤ ‖ParticlePosition X m - y‖ + ‖ParticlePosition X l - y‖ := norm_sub_le _ _
                _ ≤ side i / 4 + side i / 4 := add_le_add hm' hl'
                _ = side i / 2 := by ring
            have h2 := side_mul_two_pow i
            calc (2 : ℝ) ^ i * ‖ParticlePosition X m - ParticlePosition X l‖
                ≤ (2 : ℝ) ^ i * (side i / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = (side i * (2 : ℝ) ^ i) / 2 := by ring
              _ = 1 / 2 := by rw [h2]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun m _ _ => ballBump_nonneg _
    have hocc : occ u i l X * mr N u i = ∑ m, ballBump d ((2 : ℝ) ^ i •
        (ParticlePosition X m - ParticlePosition X l)) := by
      unfold occ; field_simp
    have hO : occ u i l X ≤ Locc u j X :=
      occ_le_Locc u (j := j) ((⟨i, by omega⟩ : Fin (j + 1)), l) X
    unfold cnt; rw [← hS]
    calc (S.card : ℝ) ≤ _ := key
      _ = occ u i l X * mr N u i := hocc.symm
      _ ≤ Locc u j X * mr N u i := mul_le_mul_of_nonneg_right hO hmr.le

lemma side_sub (a : ℕ) {i : ℕ} (hai : a ≤ i) : side (i - a) = (2 : ℝ) ^ a * side i := by
  unfold side
  have : (2 : ℝ) ^ i = 2 ^ (i - a) * 2 ^ a := by rw [← pow_add, Nat.sub_add_cancel hai]
  rw [this]; field_simp

/-- **Ball populations.** A closed ball of radius `2^a r_i/8`, `i ≤ j`, holds at most
`(2^a)^u L♯ N r_i^u` particles. -/
lemma cnt_le (u : ℝ) (hu : 0 ≤ u) (a : ℕ) {i j : ℕ} (hij : i ≤ j) (X : ParticleConfig d N)
    (y : OneParticle d) :
    cnt X y ((2 : ℝ) ^ a * side i / 8) ≤ ((2 : ℝ) ^ a) ^ u * (Locc u j X * mr N u i) := by
  have hsi := side_pos i
  have hpa : (0 : ℝ) < 2 ^ a := by positivity
  by_cases hai : a ≤ i
  · have h1 : (2 : ℝ) ^ a * side i / 8 ≤ side (i - a) / 4 := by
      rw [side_sub a hai]
      have : 0 < (2 : ℝ) ^ a * side i := mul_pos hpa hsi
      linarith
    refine (cnt_mono X y h1).trans ((cnt_le_occ u (le_trans (Nat.sub_le i a) hij) X y).trans
      (le_of_eq ?_))
    unfold mr; rw [side_sub a hai, Real.mul_rpow hpa.le hsi.le]; ring
  · push Not at hai
    refine (cnt_le_N X y _).trans ?_
    have h2 : 1 ≤ (2 : ℝ) ^ a * side i := by
      unfold side; rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ (by norm_num) hai.le
    have h3 : 1 ≤ ((2 : ℝ) ^ a * side i) ^ u := Real.one_le_rpow h2 hu
    rw [Real.mul_rpow hpa.le hsi.le] at h3
    have hL := one_le_Locc u j X
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hA : 0 ≤ ((2 : ℝ) ^ a) ^ u * side i ^ u :=
      mul_nonneg (Real.rpow_nonneg hpa.le _) (Real.rpow_nonneg hsi.le _)
    unfold mr
    calc (N : ℝ) ≤ N * (((2 : ℝ) ^ a) ^ u * side i ^ u) := le_mul_of_one_le_right hN h3
      _ ≤ Locc u j X * (N * (((2 : ℝ) ^ a) ^ u * side i ^ u)) :=
          le_mul_of_one_le_left (mul_nonneg hN hA) hL
      _ = _ := by ring

/-! ### The profile `χ` -/

lemma profH_nonneg (j : ℕ) (c x : OneParticle d) : 0 ≤ profH j c x := by
  unfold profH; exact Real.rpow_nonneg (by positivity) _

lemma profH_le_one (j : ℕ) (c x : OneParticle d) : profH j c x ≤ 1 := by
  unfold profH
  refine Real.rpow_le_one_of_one_le_of_nonpos ?_ ?_
  · have : 0 ≤ ‖x - c‖ ^ 2 / side j ^ 2 := by positivity
    linarith
  · have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith

lemma chiP_nonneg (j : ℕ) (c x : OneParticle d) : 0 ≤ chiP j c x := by
  unfold chiP; positivity

lemma chiP_le_one (j : ℕ) (c x : OneParticle d) : chiP j c x ≤ 1 := by
  unfold chiP
  exact pow_le_one₀ (profH_nonneg j c x) (profH_le_one j c x)

lemma chiP_eq (j : ℕ) (c x : OneParticle d) :
    chiP j c x = (1 + ‖x - c‖ ^ 2 / side j ^ 2) ^ (-(d : ℝ) / 2) := by
  unfold chiP profH
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; push_cast; ring

lemma chiP_le_of {j : ℕ} {c x : OneParticle d} {t : ℝ} (ht : 0 < t) (hx : t ≤ ‖x - c‖) :
    chiP j c x ≤ (side j / t) ^ d := by
  rw [chiP_eq]
  have hr := side_pos j
  have h1 : (t / side j) ^ 2 ≤ 1 + ‖x - c‖ ^ 2 / side j ^ 2 := by
    rw [div_pow]
    have : t ^ 2 / side j ^ 2 ≤ ‖x - c‖ ^ 2 / side j ^ 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ ht.le hx 2) (by positivity)
    linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h2 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (t / side j) ^ 2) h1
    (by linarith : -(d : ℝ) / 2 ≤ 0)
  refine h2.trans (le_of_eq ?_)
  rw [← Real.rpow_natCast (t / side j) 2, ← Real.rpow_mul (by positivity),
    show ((2 : ℕ) : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by push_cast; ring,
    Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow, inv_div]

/-- Pointwise shell decomposition of `χ`. -/
lemma chiP_le_shell (j : ℕ) (c x : OneParticle d) :
    chiP j c x ≤ ∑ i ∈ Finset.range (j + 1),
        8 ^ d * (side j / side i) ^ d * (if ‖x - c‖ ≤ side i / 4 then (1 : ℝ) else 0) +
      (4 * side j) ^ d := by
  classical
  have hterm : ∀ i ∈ Finset.range (j + 1),
      0 ≤ 8 ^ d * (side j / side i) ^ d * (if ‖x - c‖ ≤ side i / 4 then (1 : ℝ) else 0) := by
    intro i _
    have := side_pos i; have := side_pos j
    split_ifs <;> positivity
  have hsum0 := Finset.sum_nonneg hterm
  have hj := side_pos j
  have h4 : 0 ≤ (4 * side j) ^ d := by positivity
  by_cases hfar : 1 / 4 < ‖x - c‖
  · have := chiP_le_of (j := j) (c := c) (x := x) (by norm_num : (0 : ℝ) < 1 / 4) hfar.le
    rw [show side j / (1 / 4) = 4 * side j by ring] at this
    linarith
  · push Not at hfar
    set S := (Finset.range (j + 1)).filter fun i => ‖x - c‖ ≤ side i / 4 with hS
    have h0 : 0 ∈ S := by
      simp only [hS, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      simp only [side, pow_zero, inv_one]; linarith
    set i₀ := S.max' ⟨0, h0⟩ with hi₀def
    have hi₀ : i₀ ∈ S := Finset.max'_mem _ _
    have hi₀r : i₀ < j + 1 := Finset.mem_range.1 (Finset.mem_filter.1 hi₀).1
    have hi₀x : ‖x - c‖ ≤ side i₀ / 4 := (Finset.mem_filter.1 hi₀).2
    have hle : chiP j c x ≤ 8 ^ d * (side j / side i₀) ^ d := by
      rcases Nat.lt_or_ge i₀ j with hlt | hge
      · have hn : i₀ + 1 ∉ S := fun h => by
          have := Finset.le_max' S _ h
          rw [← hi₀def] at this; omega
        have hfar' : side (i₀ + 1) / 4 < ‖x - c‖ := by
          by_contra h; push Not at h
          exact hn (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h⟩)
        have hs := side_succ i₀
        have hsi := side_pos i₀
        have := chiP_le_of (j := j) (c := c) (x := x) (t := side i₀ / 8) (by positivity)
          (by linarith)
        refine this.trans (le_of_eq ?_)
        rw [← mul_pow]; congr 1; field_simp
      · have : i₀ = j := by omega
        rw [this, div_self hj.ne', one_pow, mul_one]
        exact (chiP_le_one j c x).trans (one_le_pow₀ (by norm_num))
    have hsingle := Finset.single_le_sum (f := fun i =>
      8 ^ d * (side j / side i) ^ d * (if ‖x - c‖ ≤ side i / 4 then (1 : ℝ) else 0))
      hterm (Finset.mem_range.2 hi₀r)
    simp only [if_pos hi₀x, mul_one] at hsingle
    linarith

/-- The constant of `∑ᵢ χ(xᵢ) ≤ Cχ L♯ m_r`. -/
noncomputable def Cchi (d : ℕ) (u : ℝ) : ℝ :=
  8 ^ d * 2 ^ u / (1 - ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹) + 4 ^ d

lemma geom_q_lt_one {d : ℕ} {u : ℝ} (hud : u < d) : ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by linarith))

lemma Cchi_nonneg {d : ℕ} {u : ℝ} (hud : u < d) : 0 ≤ Cchi d u := by
  unfold Cchi
  have := geom_q_lt_one (d := d) hud
  have : 0 < 1 - ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹ := by linarith
  have : (0 : ℝ) ≤ 2 ^ u := Real.rpow_nonneg (by norm_num) _
  positivity

/-- `(r/r_i)^d r_i^u = r^u q^{j-i}`, `q = 2^{-(d-u)}`. -/
lemma shell_weight (u : ℝ) {i j : ℕ} (hij : i ≤ j) :
    (side j / side i) ^ d * side i ^ u =
      side j ^ u * (((2 : ℝ) ^ ((d : ℝ) - u))⁻¹) ^ (j - i) := by
  have hsj : side j = side i * side (j - i) := by
    unfold side
    have : (2 : ℝ) ^ j = 2 ^ i * 2 ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij]
    rw [this, mul_inv]
  have hsi := side_pos i
  have ht := side_pos (j - i)
  rw [hsj, mul_div_cancel_left₀ _ hsi.ne', Real.mul_rpow hsi.le ht.le, ← side_rpow,
    ← Real.rpow_natCast, mul_comm (side i ^ u)]
  rw [show ((d : ℕ) : ℝ) = u + ((d : ℝ) - u) by ring, Real.rpow_add ht]
  ring_nf

/-- **Shell sum.** `∑ᵢ χ(xᵢ) ≤ Cχ L♯ m_r` (for `0 ≤ u < d`). -/
theorem sum_chiP_le {u : ℝ} (hu0 : 0 ≤ u) (hud : u < d) (j : ℕ) (X : ParticleConfig d N)
    (c : OneParticle d) :
    ∑ m, chiP j c (ParticlePosition X m) ≤ Cchi d u * (Locc u j X * mr N u j) := by
  set L := Locc u j X
  set q := ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹ with hq
  have hq1 : q < 1 := geom_q_lt_one hud
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hL := one_le_Locc u j X
  have hj := side_pos j
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h2u : (0 : ℝ) ≤ 2 ^ u := Real.rpow_nonneg (by norm_num) _
  -- pointwise shells, summed
  have step1 : ∑ m, chiP j c (ParticlePosition X m) ≤
      ∑ i ∈ Finset.range (j + 1), 8 ^ d * (side j / side i) ^ d * cnt X c (side i / 4) +
        N * (4 * side j) ^ d := by
    calc ∑ m, chiP j c (ParticlePosition X m)
        ≤ ∑ m : Fin N, (∑ i ∈ Finset.range (j + 1), 8 ^ d * (side j / side i) ^ d *
            (if ‖ParticlePosition X m - c‖ ≤ side i / 4 then (1 : ℝ) else 0) +
          (4 * side j) ^ d) := Finset.sum_le_sum fun m _ => chiP_le_shell j c _
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, cnt_eq_sum]
  -- each shell
  have step2 : ∀ i ∈ Finset.range (j + 1), 8 ^ d * (side j / side i) ^ d * cnt X c (side i / 4) ≤
      8 ^ d * 2 ^ u * (L * mr N u j) * q ^ (j - i) := by
    intro i hi
    have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hc := cnt_le u hu0 1 hij X c
    rw [show (2 : ℝ) ^ 1 * side i / 8 = side i / 4 by ring, pow_one] at hc
    have hw : 0 ≤ 8 ^ d * (side j / side i) ^ d := by have := side_pos i; positivity
    calc 8 ^ d * (side j / side i) ^ d * cnt X c (side i / 4)
        ≤ 8 ^ d * (side j / side i) ^ d * (2 ^ u * (L * mr N u i)) :=
          mul_le_mul_of_nonneg_left hc hw
      _ = 8 ^ d * 2 ^ u * L * N * ((side j / side i) ^ d * side i ^ u) := by unfold mr; ring
      _ = 8 ^ d * 2 ^ u * (L * mr N u j) * q ^ (j - i) := by
          rw [shell_weight u hij]; unfold mr; ring
  have hgeom : ∑ i ∈ Finset.range (j + 1), q ^ (j - i) ≤ 1 / (1 - q) := by
    have := Finset.sum_range_reflect (fun i => q ^ i) (j + 1)
    simp only [Nat.add_sub_cancel] at this
    rw [this, Finset.range_eq_Ico]
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := j + 1) hq0 hq1
    simpa using this
  have hLm : 0 ≤ L * mr N u j := mul_nonneg (by linarith) (mr_nonneg _ _ _)
  have step3 : ∑ i ∈ Finset.range (j + 1), 8 ^ d * (side j / side i) ^ d * cnt X c (side i / 4) ≤
      8 ^ d * 2 ^ u / (1 - q) * (L * mr N u j) := by
    refine (Finset.sum_le_sum step2).trans ?_
    rw [← Finset.mul_sum]
    have : 0 ≤ 8 ^ d * 2 ^ u * (L * mr N u j) := by positivity
    calc 8 ^ d * 2 ^ u * (L * mr N u j) * ∑ i ∈ Finset.range (j + 1), q ^ (j - i)
        ≤ 8 ^ d * 2 ^ u * (L * mr N u j) * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hgeom this
      _ = _ := by ring
  have step4 : (N : ℝ) * (4 * side j) ^ d ≤ 4 ^ d * (L * mr N u j) := by
    have h1 : side j ^ d ≤ side j ^ u := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hj (side_le_one j) hud.le
    unfold mr
    rw [mul_pow]
    have h4 : (0 : ℝ) ≤ 4 ^ d := by positivity
    calc (N : ℝ) * (4 ^ d * side j ^ d) ≤ N * (4 ^ d * side j ^ u) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h4) hN
      _ ≤ L * (N * (4 ^ d * side j ^ u)) :=
          le_mul_of_one_le_left (mul_nonneg hN (mul_nonneg h4 (Real.rpow_nonneg hj.le _))) hL
      _ = _ := by ring
  unfold Cchi
  rw [← hq]
  linarith

end RieszPoincare.Providers.WholeRmesoTest
