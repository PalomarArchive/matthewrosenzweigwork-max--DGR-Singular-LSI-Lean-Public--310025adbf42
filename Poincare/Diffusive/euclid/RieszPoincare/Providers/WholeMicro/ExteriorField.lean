import RieszPoincare.Providers.WholeMicro.Widths
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

set_option autoImplicit false

/-!
# Exterior field on `J_w` (`sec:Rlocal#micro-exterior-pair-oscillation`, L3252–L3259)

`exteriorField : ExteriorFieldStep`.

Route (source L3252–L3259):
* near sites (exterior, in `U_0`): sup-distance `≥ δ = c₀ℓ/m_ℓ` from `J_w` (permitted (ii)),
  so each contributes `≤ δ^{-s}`; there are `≤ C m_ℓ` of them (`pop_le`, permitted (iii)), total
  `≤ C m_ℓ^{s+1} ℓ^{-s}`;
* far sites (outside `U_0`) in the dyadic shell `2^m ρ_U < |x − c|_∞ ≤ 2^{m+1} ρ_U`
  (`ρ_U = C_U ℓ/2`): distance `≥ 2^m ρ_U/5` from `J_w`, so by the mean value inequality
  (`rpow_neg_sub_le`) each contributes `≤ C ℓ^{-s} 2^{-(s+1)m}`; the shell population is
  `≤ C(M+1) + C N (2^{m+1}ρ_U)^u` (coarser caps when `2^{m+1}ρ_U ≤ 1`, else `≤ N`), and the
  geometric sums give `C(M+1)ℓ^{-s} + C N ℓ^{u-s}` (`u − s < 1`).
Dividing by `N` gives `C (m_ℓ^{s+1} + M)/(N ℓ^s) + C ℓ^{u−s}`.  (Route deviation: the far
sites at distance `≥ 1` are not separated; the `N (2^{m+1}ρ_U)^u ≥ N` majorant covers them.)
-/

open MeasureTheory Real Set

namespace RieszPoincare.Providers.WholeMicro

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
  RieszPoincare.Providers.WholeRmeso

variable {d : ℕ}

/-- Mean value inequality for `t ↦ t^{-s}` on `[D, ∞)`. -/
lemma rpow_neg_sub_le {s a b D : ℝ} (hs : 0 < s) (hD : 0 < D) (ha : D ≤ a) (hb : D ≤ b) :
    a ^ (-s) - b ^ (-s) ≤ (1 + s) * D ^ (-s - 1) * |b - a| := by
  have ha0 : 0 < a := hD.trans_le ha
  have hb0 : 0 < b := hD.trans_le hb
  have hR : 0 ≤ (1 + s) * D ^ (-s - 1) * |b - a| := by positivity
  rcases le_total b a with hba | hab
  · have : a ^ (-s) ≤ b ^ (-s) := Real.rpow_le_rpow_of_nonpos hb0 hba (by linarith)
    linarith
  set t := a / b with ht
  have ht0 : 0 < t := div_pos ha0 hb0
  have ht1 : t ≤ 1 := (div_le_one hb0).2 hab
  -- `1 - t^s ≤ (1 + s)(1 - t)`
  have hbern : 1 - t ^ s ≤ (1 + s) * (1 - t) := by
    rcases le_total s 1 with hs1 | hs1
    · have : t ≤ t ^ s := by
        have := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hs1
        rwa [Real.rpow_one] at this
      nlinarith
    · have h := one_add_mul_self_le_rpow_one_add (show (-1 : ℝ) ≤ t - 1 by linarith) hs1
      rw [show 1 + (t - 1) = t by ring] at h
      nlinarith
  have e1 : a ^ (-s) - b ^ (-s) = a ^ (-s) * (1 - t ^ s) := by
    rw [ht, Real.div_rpow ha0.le hb0.le, Real.rpow_neg ha0.le, Real.rpow_neg hb0.le]
    have : 0 < a ^ s := Real.rpow_pos_of_pos ha0 s
    have : 0 < b ^ s := Real.rpow_pos_of_pos hb0 s
    field_simp
  have e2 : a ^ (-s) * (1 - t) = a ^ (-s - 1) * (a * (b - a) / b) := by
    rw [ht, Real.rpow_sub ha0, Real.rpow_one]
    field_simp
  have h3 : a * (b - a) / b ≤ b - a := by
    rw [div_le_iff₀ hb0]; nlinarith
  have h4 : a ^ (-s - 1) ≤ D ^ (-s - 1) := Real.rpow_le_rpow_of_nonpos hD ha (by linarith)
  have hpos : 0 ≤ a ^ (-s) := (Real.rpow_pos_of_pos ha0 _).le
  calc a ^ (-s) - b ^ (-s) = a ^ (-s) * (1 - t ^ s) := e1
    _ ≤ a ^ (-s) * ((1 + s) * (1 - t)) := mul_le_mul_of_nonneg_left hbern hpos
    _ = (1 + s) * (a ^ (-s - 1) * (a * (b - a) / b)) := by rw [← e2]; ring
    _ ≤ (1 + s) * (D ^ (-s - 1) * (b - a)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        exact mul_le_mul h4 h3 (div_nonneg (mul_nonneg ha0.le (by linarith)) hb0.le)
          (Real.rpow_pos_of_pos hD _).le
    _ = (1 + s) * D ^ (-s - 1) * |b - a| := by rw [abs_of_nonneg (by linarith)]; ring

/-- Distance from a cube to a site outside a larger cube. -/
lemma le_norm_sub_of_not_mem {c x z : OneParticle d} {ρ v : ℝ} (hz : z ∈ closedCube c ρ)
    (hx : x ∉ closedCube c v) : v - ρ ≤ ‖z - x‖ := by
  simp only [closedCube, Set.mem_setOf_eq, not_forall, not_le] at hx
  obtain ⟨k, hk⟩ := hx
  have h1 := hz k
  have h2 : |(z - x) k| ≤ ‖z - x‖ := abs_apply_le_norm _ k
  simp only [PiLp.sub_apply] at h2
  have h3 : |x k - c k| ≤ |z k - x k| + |z k - c k| := by
    calc |x k - c k| = |(z k - c k) - (z k - x k)| := by ring_nf
      _ ≤ |z k - c k| + |z k - x k| := abs_sub _ _
      _ = _ := add_comm _ _
  linarith

lemma norm_sub_le_of_mem {c y y' : OneParticle d} {ρ : ℝ} (hρ : 0 ≤ ρ) (hy : y ∈ closedCube c ρ)
    (hy' : y' ∈ closedCube c ρ) : ‖y - y'‖ ≤ 2 * Real.sqrt d * ρ := by
  calc ‖y - y'‖ = ‖(y - c) - (y' - c)‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ ‖y - c‖ + ‖y' - c‖ := norm_sub_le _ _
    _ ≤ Real.sqrt d * ρ + Real.sqrt d * ρ := add_le_add
        (norm_sub_le_of_mem_closedCube hρ hy) (norm_sub_le_of_mem_closedCube hρ hy')
    _ = 2 * Real.sqrt d * ρ := by ring

/-- Some dyadic enlargement of a cube contains any given point. -/
lemma exists_shell (c x : OneParticle d) {ρU : ℝ} (hρU : 0 < ρU) :
    ∃ m : ℕ, x ∈ closedCube c ((2 : ℝ) ^ (m + 1) * ρU) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((∑ k, |x k - c k|) / ρU) (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, fun k => ?_⟩
  have h1 : |x k - c k| ≤ ∑ k, |x k - c k| :=
    Finset.single_le_sum (f := fun k => |x k - c k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  rw [div_lt_iff₀ hρU] at hn
  have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
  nlinarith

lemma two_pow_rpow_neg (m : ℕ) (p : ℝ) : ((2 : ℝ) ^ m) ^ (-p) = ((2 : ℝ) ^ (-p)) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), mul_comm]

lemma sum_range_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (L : ℕ) :
    ∑ m ∈ Finset.range L, q ^ m ≤ 1 / (1 - q) := by
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := L) hq0 hq1
  rwa [← Finset.range_eq_Ico, pow_zero] at this

/-- Near sites: a site outside the open cube of half-side `ρ + δ` contributes `≤ δ^{-s}`. -/
lemma near_term_le {c x y y' : OneParticle d} {ρ δ s : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hy : y ∈ closedCube c ρ) (hx : x ∉ openSupCube c (ρ + δ)) :
    ‖y - x‖ ^ (-s) - ‖y' - x‖ ^ (-s) ≤ δ ^ (-s) := by
  have hd' : δ ≤ ‖y - x‖ := by
    simp only [openSupCube, Set.mem_setOf_eq, not_forall, not_lt] at hx
    obtain ⟨k, hk⟩ := hx
    have h1 := hy k
    have h2 : |(y - x) k| ≤ ‖y - x‖ := abs_apply_le_norm _ k
    simp only [PiLp.sub_apply] at h2
    have h3 : |x k - c k| ≤ |y k - x k| + |y k - c k| := by
      calc |x k - c k| = |(y k - c k) - (y k - x k)| := by ring_nf
        _ ≤ |y k - c k| + |y k - x k| := abs_sub _ _
        _ = _ := add_comm _ _
    linarith
  have h1 : ‖y - x‖ ^ (-s) ≤ δ ^ (-s) := Real.rpow_le_rpow_of_nonpos hδ hd' (by linarith)
  have h2 : 0 ≤ ‖y' - x‖ ^ (-s) := Real.rpow_nonneg (norm_nonneg _) _
  linarith

/-- Far sites in the shell of index `m`: contribution `≤ B₀ ℓ^{-s} 2^{-(s+1)m}`. -/
lemma far_term_le {c x y y' : OneParticle d} {ρ s ℓ C_U : ℝ} (m : ℕ) (hs : 0 < s)
    (hℓ : 0 < ℓ) (hCU : 5 ≤ C_U) (hρ2 : ρ ≤ 2 * ℓ)
    (hy : y ∈ closedCube c ρ) (hy' : y' ∈ closedCube c ρ)
    (hyy : ‖y - y'‖ ≤ 4 * Real.sqrt d * ℓ)
    (hx : x ∉ closedCube c ((2 : ℝ) ^ m * (C_U / 2 * ℓ))) :
    ‖y - x‖ ^ (-s) - ‖y' - x‖ ^ (-s) ≤
      (1 + s) * (C_U / 10) ^ (-s - 1) * (4 * Real.sqrt d) * ℓ ^ (-s) *
        ((2 : ℝ) ^ (-(s + 1))) ^ m := by
  set v := (2 : ℝ) ^ m * (C_U / 2 * ℓ)
  have hv : C_U / 2 * ℓ ≤ v := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hρv : ρ ≤ 4 / 5 * v := by
    have : 2 * ℓ ≤ 4 / 5 * (C_U / 2 * ℓ) := by nlinarith
    linarith
  set D := v / 5
  have hD0 : 0 < D := by positivity
  have hDy : D ≤ ‖y - x‖ := by
    have := le_norm_sub_of_not_mem hy hx; simp only [D]; linarith
  have hDy' : D ≤ ‖y' - x‖ := by
    have := le_norm_sub_of_not_mem hy' hx; simp only [D]; linarith
  have h1 := rpow_neg_sub_le hs hD0 hDy hDy'
  have h2 : |‖y' - x‖ - ‖y - x‖| ≤ ‖y - y'‖ := by
    have := abs_norm_sub_norm_le (y' - x) (y - x)
    rw [sub_sub_sub_cancel_right] at this
    rwa [norm_sub_rev y' y] at this
  have hDe : D ^ (-s - 1) = ((2 : ℝ) ^ (-(s + 1))) ^ m * (C_U / 10) ^ (-s - 1) *
      ℓ ^ (-s - 1) := by
    have : D = (2 : ℝ) ^ m * ((C_U / 10) * ℓ) := by simp only [D, v]; ring
    rw [this, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hℓ.le, show -s - 1 = -(s + 1) by ring, two_pow_rpow_neg]
    ring
  have hl : ℓ ^ (-s - 1) * ℓ = ℓ ^ (-s) := by
    rw [Real.rpow_sub hℓ, Real.rpow_one]; field_simp
  calc ‖y - x‖ ^ (-s) - ‖y' - x‖ ^ (-s) ≤ (1 + s) * D ^ (-s - 1) * |‖y' - x‖ - ‖y - x‖| := h1
    _ ≤ (1 + s) * D ^ (-s - 1) * (4 * Real.sqrt d * ℓ) := by
        refine mul_le_mul_of_nonneg_left (h2.trans hyy) ?_
        positivity
    _ = _ := by rw [hDe, ← hl]; ring

open Classical in
/-- Population of a cube of half-side `v ∈ [r, C_U ℓ/2]` in the form `C m_ℓ`. -/
lemma pop_le_mEll {N : ℕ} (p : Fin N → Prop) [DecidablePred p] {u K C_U ℓ : ℝ} {M j : ℕ}
    (hu : 0 ≤ u) (hK : 0 ≤ K) (hCU : 5 ≤ C_U) (hj : 1 ≤ j) (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    {X : ParticleConfig d N}
    (hcomp : ∀ j' < j, ∀ κ : Fin d → ℤ, (Finset.univ.filter fun m =>
      p m ∧ dyadicIndex j' (ParticlePosition X m) = κ).card ≤ bulkCap K u M N j')
    (c : OneParticle d) {v : ℝ} (hv1 : side j ≤ v) (hv2 : v ≤ C_U / 2 * ℓ) :
    ((Finset.univ.filter fun m => p m ∧ ParticlePosition X m ∈ closedCube c v).card : ℝ) ≤
      (2 * C_U + 3) ^ d * 4 ^ u * ((M : ℝ) + 1 + K) * (C_U / 2) ^ u * mEll N u ℓ := by
  have hv0 : 0 < v := (side_pos j).trans_le hv1
  have hv3 : v ≤ C_U := by nlinarith
  have h := pop_le p hu hK (by linarith : (1 : ℝ) ≤ C_U) hj hcomp c hv1 hv3
  refine h.trans ?_
  set CP := (2 * C_U + 3) ^ d * (4 : ℝ) ^ u
  have hCP : 0 ≤ CP := by positivity
  have hvu : v ^ u ≤ (C_U / 2) ^ u * ℓ ^ u := by
    rw [← Real.mul_rpow (by positivity) hℓ0.le]
    exact Real.rpow_le_rpow hv0.le hv2 hu
  have hu2 : (1 : ℝ) ≤ (C_U / 2) ^ u := Real.one_le_rpow (by linarith) hu
  have hKN : 0 ≤ K * N := mul_nonneg hK (Nat.cast_nonneg _)
  have hNl : 0 ≤ (N : ℝ) * ℓ ^ u := by positivity
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have a1 : K * N * v ^ u ≤ K * (C_U / 2) ^ u * (N * ℓ ^ u) := by
    calc K * N * v ^ u ≤ K * N * ((C_U / 2) ^ u * ℓ ^ u) := mul_le_mul_of_nonneg_left hvu hKN
      _ = K * (C_U / 2) ^ u * (N * ℓ ^ u) := by ring
  have a2 : (M : ℝ) + 1 ≤ ((M : ℝ) + 1) * (C_U / 2) ^ u := le_mul_of_one_le_right (by positivity) hu2
  have a3 : K * (C_U / 2) ^ u * (N * ℓ ^ u) ≤ ((M : ℝ) + 1 + K) * (C_U / 2) ^ u * (N * ℓ ^ u) := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hNl
  have a4 : (M : ℝ) + 1 + K * N * v ^ u ≤ ((M : ℝ) + 1 + K) * (C_U / 2) ^ u * mEll N u ℓ := by
    have e : ((M : ℝ) + 1 + K) * (C_U / 2) ^ u * mEll N u ℓ = ((M : ℝ) + 1) * (C_U / 2) ^ u +
        K * (C_U / 2) ^ u + ((M : ℝ) + 1 + K) * (C_U / 2) ^ u * (N * ℓ ^ u) := by
      unfold mEll; ring
    have : 0 ≤ K * (C_U / 2) ^ u := by positivity
    rw [e]; linarith
  calc CP * ((M : ℝ) + 1 + K * N * v ^ u) ≤ CP * (((M : ℝ) + 1 + K) * (C_U / 2) ^ u * mEll N u ℓ) :=
        mul_le_mul_of_nonneg_left a4 hCP
    _ = _ := by ring

open Classical in
/-- Shell populations: `≤ C(M+1) + (C K + 1) N (2^{m+1} ρ_U)^u`. -/
lemma shell_pop_le {N : ℕ} (p : Fin N → Prop) [DecidablePred p] {u K C_U ℓ : ℝ} {M j : ℕ}
    (hu : 0 ≤ u) (hK : 0 ≤ K) (hCU : 5 ≤ C_U) (hj : 1 ≤ j) (hℓ0 : 0 < ℓ) (hjℓ : side j ≤ ℓ)
    {X : ParticleConfig d N}
    (hcomp : ∀ j' < j, ∀ κ : Fin d → ℤ, (Finset.univ.filter fun m =>
      p m ∧ dyadicIndex j' (ParticlePosition X m) = κ).card ≤ bulkCap K u M N j')
    (c : OneParticle d) (m : ℕ) :
    ((Finset.univ.filter fun i => p i ∧
        ParticlePosition X i ∈ closedCube c ((2 : ℝ) ^ (m + 1) * (C_U / 2 * ℓ))).card : ℝ) ≤
      (2 * C_U + 3) ^ d * 4 ^ u * ((M : ℝ) + 1) +
        ((2 * C_U + 3) ^ d * 4 ^ u * K + 1) * N * ((2 : ℝ) ^ u * (C_U / 2) ^ u * ℓ ^ u) *
          ((2 : ℝ) ^ u) ^ m := by
  set CP := (2 * C_U + 3) ^ d * (4 : ℝ) ^ u
  have hCP : 0 ≤ CP := by positivity
  set v := (2 : ℝ) ^ (m + 1) * (C_U / 2 * ℓ)
  have hv0 : 0 < v := by positivity
  have hvu : v ^ u = (2 : ℝ) ^ u * (C_U / 2) ^ u * ℓ ^ u * ((2 : ℝ) ^ u) ^ m := by
    have : v = (2 : ℝ) * (C_U / 2) * ℓ * (2 : ℝ) ^ m := by
      simp only [v]; rw [pow_succ]; ring
    rw [this, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hℓ0.le, Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm (m : ℝ) u]
  have hR : (CP * K + 1) * N * ((2 : ℝ) ^ u * (C_U / 2) ^ u * ℓ ^ u) * ((2 : ℝ) ^ u) ^ m =
      (CP * K + 1) * (N * v ^ u) := by rw [hvu]; ring
  rw [hR]
  have hNv : 0 ≤ (N : ℝ) * v ^ u := by positivity
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rcases le_or_gt v 1 with hv1 | hv1
  · have hjv : side j ≤ v := by
      have h1 : C_U / 2 * ℓ ≤ v := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      have h2 : ℓ ≤ C_U / 2 * ℓ := le_mul_of_one_le_left hℓ0.le (by linarith)
      linarith
    have h := pop_le p hu hK (le_refl (1 : ℝ)) hj hcomp c hjv hv1
    have e : (2 * (1 : ℝ) + 3) ^ d * 4 ^ u ≤ CP := by
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) d)
        (by positivity)
    refine h.trans ?_
    have h5 : 0 ≤ (M : ℝ) + 1 + K * N * v ^ u := by positivity
    calc (2 * (1 : ℝ) + 3) ^ d * 4 ^ u * ((M : ℝ) + 1 + K * N * v ^ u)
        ≤ CP * ((M : ℝ) + 1 + K * N * v ^ u) := mul_le_mul_of_nonneg_right e h5
      _ = CP * ((M : ℝ) + 1) + CP * K * (N * v ^ u) := by ring
      _ ≤ CP * ((M : ℝ) + 1) + (CP * K + 1) * (N * v ^ u) := by nlinarith
  · have h1 : ((Finset.univ.filter fun i => p i ∧ ParticlePosition X i ∈ closedCube c v).card : ℝ)
        ≤ N := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin N))
        (fun i => p i ∧ ParticlePosition X i ∈ closedCube c v)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have h2 : (1 : ℝ) ≤ v ^ u := Real.one_le_rpow hv1.le hu
    have h3 : (N : ℝ) ≤ N * v ^ u := le_mul_of_one_le_right (Nat.cast_nonneg _) h2
    have h4 : 0 ≤ CP * K * (N * v ^ u) := by positivity
    have h6 : 0 ≤ CP * ((M : ℝ) + 1) := by positivity
    nlinarith

/-- Abstract shell summation. -/
lemma shell_sum_le {ι : Type*} (F : Finset ι) (mf : ι → ℕ) (t : ι → ℝ) (P : ℕ → ℕ)
    {B q q' A₁ A₂ b : ℝ} (hB : 0 ≤ B) (hq0 : 0 ≤ q) (hq1 : q < 1) (hq'0 : 0 ≤ q') (hq'1 : q' < 1)
    (hb : 0 ≤ b) (hqq : q * b = q') (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (ht : ∀ i ∈ F, t i ≤ B * q ^ (mf i))
    (hfib : ∀ m, (F.filter fun i => mf i = m).card ≤ P m)
    (hP : ∀ m, (P m : ℝ) ≤ A₁ + A₂ * b ^ m) :
    ∑ i ∈ F, t i ≤ B * (A₁ / (1 - q) + A₂ / (1 - q')) := by
  classical
  set L := F.sup mf + 1
  have hFL : ∀ i ∈ F, mf i ∈ Finset.range L := fun i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := mf) hi))
  calc ∑ i ∈ F, t i ≤ ∑ i ∈ F, B * q ^ (mf i) := Finset.sum_le_sum ht
    _ = B * ∑ i ∈ F, q ^ (mf i) := by rw [Finset.mul_sum]
    _ ≤ B * ∑ m ∈ Finset.range L, (A₁ * q ^ m + A₂ * q' ^ m) := by
        refine mul_le_mul_of_nonneg_left ?_ hB
        rw [Finset.sum_comp (fun m => q ^ m) mf]
        calc ∑ m ∈ F.image mf, (F.filter fun i => mf i = m).card • q ^ m
            ≤ ∑ m ∈ F.image mf, (A₁ * q ^ m + A₂ * q' ^ m) := by
              refine Finset.sum_le_sum fun m _ => ?_
              rw [nsmul_eq_mul]
              have h1 : ((F.filter fun i => mf i = m).card : ℝ) ≤ A₁ + A₂ * b ^ m :=
                (by exact_mod_cast hfib m : ((F.filter fun i => mf i = m).card : ℝ) ≤ P m).trans
                  (hP m)
              calc ((F.filter fun i => mf i = m).card : ℝ) * q ^ m
                  ≤ (A₁ + A₂ * b ^ m) * q ^ m := mul_le_mul_of_nonneg_right h1 (pow_nonneg hq0 m)
                _ = A₁ * q ^ m + A₂ * q' ^ m := by rw [← hqq, mul_pow]; ring
          _ ≤ ∑ m ∈ Finset.range L, (A₁ * q ^ m + A₂ * q' ^ m) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ => by positivity
              intro m hm
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hm
              exact hFL i hi
    _ = B * (A₁ * ∑ m ∈ Finset.range L, q ^ m + A₂ * ∑ m ∈ Finset.range L, q' ^ m) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ B * (A₁ * (1 / (1 - q)) + A₂ * (1 / (1 - q'))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (sum_range_geom_le hq0 hq1 L) hA₁)
          (mul_le_mul_of_nonneg_left (sum_range_geom_le hq'0 hq'1 L) hA₂)) hB
    _ = B * (A₁ / (1 - q) + A₂ / (1 - q')) := by ring

/-- Shell index of a site: the least `m` with `x ∈ cube(2^{m+1} ρ_U)`. -/
noncomputable def shellIdx (c x : OneParticle d) {ρU : ℝ} (hρU : 0 < ρU) : ℕ :=
  by classical exact Nat.find (exists_shell c x hρU)

lemma shellIdx_mem (c x : OneParticle d) {ρU : ℝ} (hρU : 0 < ρU) :
    x ∈ closedCube c ((2 : ℝ) ^ (shellIdx c x hρU + 1) * ρU) := by
  classical
  unfold shellIdx
  convert Nat.find_spec (exists_shell c x hρU)

lemma shellIdx_not_mem (c x : OneParticle d) {ρU : ℝ} (hρU : 0 < ρU)
    (hx : x ∉ closedCube c ρU) : x ∉ closedCube c ((2 : ℝ) ^ (shellIdx c x hρU) * ρU) := by
  classical
  rcases Nat.eq_zero_or_pos (shellIdx c x hρU) with h0 | hpos
  · rw [h0, pow_zero, one_mul]; exact hx
  · have hmin : ∀ m < shellIdx c x hρU, x ∉ closedCube c ((2 : ℝ) ^ (m + 1) * ρU) := by
      intro m hm
      unfold shellIdx at hm
      have := Nat.find_min (exists_shell c x hρU) (by convert hm)
      exact this
    have := hmin (shellIdx c x hρU - 1) (by omega)
    rwa [show shellIdx c x hρU - 1 + 1 = shellIdx c x hρU by omega] at this

/-- **`sec:Rlocal#micro-exterior-pair-oscillation`**, field clauses (L3252–L3259). -/
theorem exteriorField : ExteriorFieldStep := by
  classical
  intro d s K M hd hs1 hs2 hK αm C_U c₀ C₁ hα0 hα1 hCU hc₀ hC₁
  set u := wholeU d s with hu_def
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hus : s < u := by simp only [u, wholeU]; linarith
  have hus1 : u - s < 1 := by simp only [u, wholeU]; linarith
  have hu0 : 0 ≤ u := by linarith
  set CP := (2 * C_U + 3) ^ d * (4 : ℝ) ^ u
  have hCP : 0 ≤ CP := by positivity
  set q := (2 : ℝ) ^ (-(s + 1)) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set q' := (2 : ℝ) ^ (u - s - 1) with hq'
  have hq'0 : 0 ≤ q' := by positivity
  have hq'1 : q' < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hqq : q * (2 : ℝ) ^ u = q' := by
    rw [hq, hq', ← Real.rpow_add (by norm_num)]; ring_nf
  set Cn := CP * ((M : ℝ) + 1 + K) * (C_U / 2) ^ u * c₀ ^ (-s)
  set B₀ := (1 + s) * (C_U / 10) ^ (-s - 1) * (4 * Real.sqrt d)
  have hB₀ : 0 ≤ B₀ := by positivity
  set C2 := B₀ * CP / (1 - q)
  set C3 := B₀ * (CP * K + 1) * (2 : ℝ) ^ u * (C_U / 2) ^ u / (1 - q')
  have hC2 : 0 ≤ C2 := div_nonneg (mul_nonneg hB₀ hCP) (by linarith)
  have hC3 : 0 ≤ C3 := div_nonneg (by positivity) (by linarith)
  have hCn : 0 ≤ Cn := by positivity
  refine ⟨Cn + C2 + C3, by positivity, ?_⟩
  intro N j hN hj h2r c w hw X hperm y y' hy hy'
  obtain ⟨-, hnear, hcomp⟩ := hperm
  have hℓ0 : 0 < ell αm j := ell_pos αm j
  have hℓ1 : ell αm j ≤ 1 := ell_le_one αm j
  have hjℓ : side j ≤ ell αm j := side_le_ell hα0.le hα1.le j
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set ℓ := ell αm j
  set mℓ := mEll N u ℓ
  have hmℓ : 1 ≤ mℓ := by
    simp only [mℓ, mEll]; have : 0 ≤ (N : ℝ) * ℓ ^ u := by positivity
    linarith
  have hρ0 : 0 ≤ w / 2 := by linarith [hw.1]
  have hρ2 : w / 2 ≤ 2 * ℓ := by linarith [hw.2]
  have hρUe : C_U * ℓ / 2 = C_U / 2 * ℓ := by ring
  have hρU0 : 0 < C_U / 2 * ℓ := by positivity
  set δ := c₀ * ℓ / mℓ
  have hδ0 : 0 < δ := by positivity
  set ext : Fin N → Prop := fun i => ParticlePosition X i ∉ closedCube c (w / 2)
  set term : Fin N → ℝ := fun i =>
    ‖y - ParticlePosition X i‖ ^ (-s) - ‖y' - ParticlePosition X i‖ ^ (-s)
  have hyy : ‖y - y'‖ ≤ 4 * Real.sqrt d * ℓ := by
    have := norm_sub_le_of_mem hρ0 hy hy'
    have h2 : 2 * Real.sqrt d * (w / 2) ≤ 2 * Real.sqrt d * (2 * ℓ) :=
      mul_le_mul_of_nonneg_left hρ2 (by positivity)
    linarith
  set Ext := Finset.univ.filter ext
  set Near := Ext.filter fun i => ParticlePosition X i ∈ closedCube c (C_U / 2 * ℓ)
  set Far := Ext.filter fun i => ParticlePosition X i ∉ closedCube c (C_U / 2 * ℓ)
  -- near sites
  have hNearCard : (Near.card : ℝ) ≤ CP * ((M : ℝ) + 1 + K) * (C_U / 2) ^ u * mℓ := by
    have e : Near = Finset.univ.filter fun m => ext m ∧
        ParticlePosition X m ∈ closedCube c (C_U / 2 * ℓ) := by
      simp only [Near, Ext, Finset.filter_filter]
    rw [e]
    have hv1 : side j ≤ C_U / 2 * ℓ := hjℓ.trans (le_mul_of_one_le_left hℓ0.le (by linarith))
    exact pop_le_mEll ext hu0 hK hCU hj hℓ0 hℓ1 hcomp c hv1 le_rfl
  have hδs : δ ^ (-s) = c₀ ^ (-s) * ℓ ^ (-s) * mℓ ^ s := by
    simp only [δ]
    rw [Real.div_rpow (by positivity) (by linarith), Real.mul_rpow hc₀.le hℓ0.le,
      Real.rpow_neg (by linarith : (0 : ℝ) ≤ mℓ), div_inv_eq_mul]
  have hNearSum : ∑ i ∈ Near, term i ≤ Cn * mℓ ^ (s + 1) * ℓ ^ (-s) := by
    have ht : ∀ i ∈ Near, term i ≤ δ ^ (-s) := by
      intro i hi
      simp only [Near, Ext, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact near_term_le hs0 hδ0 hy (hnear i hi.1 (by rw [hρUe]; exact hi.2))
    calc ∑ i ∈ Near, term i ≤ ∑ _i ∈ Near, δ ^ (-s) := Finset.sum_le_sum ht
      _ = Near.card * δ ^ (-s) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (CP * ((M : ℝ) + 1 + K) * (C_U / 2) ^ u * mℓ) * δ ^ (-s) :=
          mul_le_mul_of_nonneg_right hNearCard (Real.rpow_nonneg hδ0.le _)
      _ = Cn * mℓ ^ (s + 1) * ℓ ^ (-s) := by
          rw [hδs, Real.rpow_add_one (by linarith : mℓ ≠ 0)]
          simp only [Cn]; ring
  -- far sites
  set mf : Fin N → ℕ := fun i => shellIdx c (ParticlePosition X i) hρU0
  have hFarSum : ∑ i ∈ Far, term i ≤ B₀ * ℓ ^ (-s) * (CP * ((M : ℝ) + 1) / (1 - q) +
      (CP * K + 1) * N * ((2 : ℝ) ^ u * (C_U / 2) ^ u * ℓ ^ u) / (1 - q')) := by
    refine shell_sum_le Far mf term (fun m => (Finset.univ.filter fun i => ext i ∧
        ParticlePosition X i ∈ closedCube c ((2 : ℝ) ^ (m + 1) * (C_U / 2 * ℓ))).card)
      (by positivity) hq0 hq1 hq'0 hq'1 (by positivity) hqq (by positivity) (by positivity)
      ?_ ?_ ?_
    · intro i hi
      simp only [Far, Ext, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact far_term_le (mf i) hs0 hℓ0 hCU hρ2 hy hy' hyy
        (shellIdx_not_mem c _ hρU0 hi.2)
    · intro m
      refine Finset.card_le_card fun i hi => ?_
      simp only [Far, Ext, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      refine ⟨hi.1.1, ?_⟩
      rw [← hi.2]; exact shellIdx_mem c _ hρU0
    · intro m
      exact shell_pop_le ext hu0 hK hCU hj hℓ0 hjℓ hcomp c m
  -- assembly
  have hsplit : ∑ i ∈ Ext, term i = ∑ i ∈ Near, term i + ∑ i ∈ Far, term i :=
    (Finset.sum_filter_add_sum_filter_not Ext _ term).symm
  have hls : ℓ ^ (-s) = (ℓ ^ s)⁻¹ := Real.rpow_neg hℓ0.le s
  have hlus : ℓ ^ (-s) * ℓ ^ u = ℓ ^ (u - s) := by
    rw [← Real.rpow_add hℓ0]; ring_nf
  have hm1 : 1 ≤ mℓ ^ (s + 1) := Real.one_le_rpow hmℓ (by linarith)
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hls0 : 0 < ℓ ^ s := Real.rpow_pos_of_pos hℓ0 s
  have hlus0 : 0 ≤ ℓ ^ (u - s) := (Real.rpow_pos_of_pos hℓ0 _).le
  have hNl : 0 < (N : ℝ) * ℓ ^ s := by positivity
  have p1 : (N : ℝ)⁻¹ * (Cn * mℓ ^ (s + 1) * ℓ ^ (-s)) = Cn * mℓ ^ (s + 1) / (N * ℓ ^ s) := by
    rw [hls]; field_simp
  have p2 : (N : ℝ)⁻¹ * (B₀ * ℓ ^ (-s) * (CP * ((M : ℝ) + 1) / (1 - q))) =
      C2 * ((M : ℝ) + 1) / (N * ℓ ^ s) := by
    rw [hls]; simp only [C2]; field_simp
  have p3 : (N : ℝ)⁻¹ * (B₀ * ℓ ^ (-s) *
      ((CP * K + 1) * N * ((2 : ℝ) ^ u * (C_U / 2) ^ u * ℓ ^ u) / (1 - q'))) =
      C3 * ℓ ^ (u - s) := by
    rw [← hlus]; simp only [C3]; field_simp
  have hNi : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.2 hN0.le
  have hmain : (N : ℝ)⁻¹ * ∑ i ∈ Ext, term i ≤
      Cn * mℓ ^ (s + 1) / (N * ℓ ^ s) + C2 * ((M : ℝ) + 1) / (N * ℓ ^ s) + C3 * ℓ ^ (u - s) := by
    have hsum := add_le_add hNearSum hFarSum
    rw [← hsplit] at hsum
    calc (N : ℝ)⁻¹ * ∑ i ∈ Ext, term i ≤ (N : ℝ)⁻¹ * (Cn * mℓ ^ (s + 1) * ℓ ^ (-s) +
          B₀ * ℓ ^ (-s) * (CP * ((M : ℝ) + 1) / (1 - q) +
            (CP * K + 1) * N * ((2 : ℝ) ^ u * (C_U / 2) ^ u * ℓ ^ u) / (1 - q'))) :=
          mul_le_mul_of_nonneg_left hsum hNi
      _ = (N : ℝ)⁻¹ * (Cn * mℓ ^ (s + 1) * ℓ ^ (-s)) +
          (N : ℝ)⁻¹ * (B₀ * ℓ ^ (-s) * (CP * ((M : ℝ) + 1) / (1 - q))) +
          (N : ℝ)⁻¹ * (B₀ * ℓ ^ (-s) *
            ((CP * K + 1) * N * ((2 : ℝ) ^ u * (C_U / 2) ^ u * ℓ ^ u) / (1 - q'))) := by ring
      _ = _ := by rw [p1, p2, p3]
  have hfin : Cn * mℓ ^ (s + 1) / (N * ℓ ^ s) + C2 * ((M : ℝ) + 1) / (N * ℓ ^ s) +
      C3 * ℓ ^ (u - s) ≤
      (Cn + C2 + C3) * (mℓ ^ (s + 1) + M) / (N * ℓ ^ s) + (Cn + C2 + C3) * ℓ ^ (u - s) := by
    have h1 : Cn * mℓ ^ (s + 1) + C2 * ((M : ℝ) + 1) ≤ (Cn + C2 + C3) * (mℓ ^ (s + 1) + M) := by
      have a : C2 ≤ C2 * mℓ ^ (s + 1) := le_mul_of_one_le_right hC2 hm1
      have b : 0 ≤ Cn * M := mul_nonneg hCn hM0
      have c' : 0 ≤ C3 * (mℓ ^ (s + 1) + M) := mul_nonneg hC3 (by linarith)
      have e : (Cn + C2 + C3) * (mℓ ^ (s + 1) + M) = Cn * mℓ ^ (s + 1) + Cn * M +
          C2 * mℓ ^ (s + 1) + C2 * M + C3 * (mℓ ^ (s + 1) + M) := by ring
      rw [e]; linarith
    have h2 : Cn * mℓ ^ (s + 1) / (N * ℓ ^ s) + C2 * ((M : ℝ) + 1) / (N * ℓ ^ s) ≤
        (Cn + C2 + C3) * (mℓ ^ (s + 1) + M) / (N * ℓ ^ s) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right h1 hNl.le
    have h3 : C3 * ℓ ^ (u - s) ≤ (Cn + C2 + C3) * ℓ ^ (u - s) :=
      mul_le_mul_of_nonneg_right (by linarith) hlus0
    linarith
  exact hmain.trans hfin

end RieszPoincare.Providers.WholeMicro
