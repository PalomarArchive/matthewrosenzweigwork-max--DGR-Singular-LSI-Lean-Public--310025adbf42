module

public import RieszPoincare.Providers.SmoothCase.MicroDilute.Kernel
public import RieszPoincare.Providers.SmoothCase.MicroLevel.Geometry

@[expose] public section

set_option autoImplicit false

/-!
# `eq:microsum#exterior-field`: the near and far terms (source L1458–L1472)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart; helpers for `exteriorField`).

* `card_ext_ball_le`: exterior labels in a closed sup-ball of radius `v ≤ R 2^{-n}` number at most
  `(2(1+R)+2)^d m` when every level-`n` cell holds `≤ m` exterior labels (permitted (iii)).
* `near_term_le`: for `y ∈ J_w` and an exterior site at distance `≥ δ` from `J_w`,
  `|g(y - x)| ≤ C_g (1 + δ^{-s})` (`rieszKernel_abs_le`).
* `far_term_le`: for `y, y' ∈ J_w` (radius `ρ`) and a site `x` with `5ρ ≤ 4‖x - c‖`,
  `|g(y - x) - g(y' - x)| ≤ C (2dρ) 5^{s+1} ‖x - c‖^{-(s+1)}` (mean value along a segment in `J_w`).
* `shell_sum_le`: the dyadic shell decomposition of `∑ φ_k^{-p}`.
-/

open MeasureTheory Finset
open RieszPoincare.Providers.TorusCrs RieszPoincare.Providers.PeriodicBulk
  RieszPoincare.Providers.PeriodicBulk.Assembly RieszPoincare.Providers.PeriodicBulk.Assembly3
  RieszPoincare.Providers.PeriodicBulk.Assembly4 RieszPoincare.Providers.PeriodicBulk.Assembly5
  RieszPoincare.Providers.SmoothCase.MicroLevel

namespace RieszPoincare.Providers.SmoothCase.MicroDilute

variable {d N : ℕ}

lemma norm_torus_le_half (z : UnitAddTorus (Fin d)) : ‖z‖ ≤ 1 / 2 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun a => ?_
  have := AddCircle.norm_le_half_period (p := (1 : ℝ)) (x := z a) one_ne_zero
  simpa using this

lemma norm_le_of_abs_le (v : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t)
    (hv : ∀ a, |v a| ≤ t) : ‖v‖ ≤ d * t := by
  have h2 : ‖v‖ ^ 2 ≤ ((d : ℝ) * t) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ a, (v a) ^ 2 ≤ ∑ _a : Fin d, t ^ 2 := Finset.sum_le_sum fun a _ => by
          have := hv a
          have h0 := abs_nonneg (v a)
          rw [← sq_abs]; nlinarith
      _ = d * t ^ 2 := by simp
      _ ≤ ((d : ℝ) * t) ^ 2 := by
          rcases Nat.eq_zero_or_pos d with h | h
          · simp [h]
          · have : (1 : ℝ) ≤ d := by exact_mod_cast h
            have : 0 ≤ t ^ 2 := sq_nonneg t
            nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-- The coordinates of the centred representative of `y - c` are bounded by `‖y - c‖`. -/
lemma abs_centeredRep_le (z : UnitAddTorus (Fin d)) (a : Fin d) : |centeredRep z a| ≤ ‖z‖ := by
  have h1 := norm_torusLift_apply_of_abs_le (centeredRep z) a (centeredRep_abs_le z a)
  rw [torusLift_centeredRep] at h1
  rw [← h1]
  exact norm_le_pi_norm z a

/-- Exterior labels in a ball, counted by cells (permitted (iii)). -/
lemma card_ext_ball_le (n : ℕ) (X : Configuration d N) (c y : UnitAddTorus (Fin d)) (ρ : ℝ)
    {v R : ℝ} (hv0 : 0 ≤ v) (hR : 0 ≤ R) (hv : v ≤ R * ((2 : ℝ) ^ n)⁻¹) {m : ℕ}
    (hcap : ∀ κ : Fin d → ℤ,
      (by classical exact (univ.filter fun k => ρ < ‖X k - c‖ ∧ torusIdx d n (X k) = κ).card)
        ≤ m) :
    (((univ.filter fun k => ρ < ‖X k - c‖ ∧ ‖X k - y‖ ≤ v).card : ℕ) : ℝ) ≤
      (2 * (1 + R) + 2) ^ d * m := by
  classical
  set h : ℝ := ((2 : ℝ) ^ n)⁻¹ with hh
  have hh0 : 0 < h := by positivity
  set T := univ.filter fun x : Fin d → Fin (2 ^ n) =>
    ‖y - cen n (fun a => (x a : ℕ))‖ ≤ h + v with hT
  set cellOf : (Fin d → Fin (2 ^ n)) → Finset (Fin N) := fun x =>
    univ.filter fun k => ρ < ‖X k - c‖ ∧ cellN n (X k) = fun a => (x a : ℕ) with hcellOf
  have hsub : (univ.filter fun k => ρ < ‖X k - c‖ ∧ ‖X k - y‖ ≤ v) ⊆ T.biUnion cellOf := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    set x : Fin d → Fin (2 ^ n) := fun a => ⟨cellN n (X k) a, cellN_lt n (X k) a⟩
    refine Finset.mem_biUnion.2 ⟨x, ?_, ?_⟩
    · simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : ‖X k - cen n (fun a => (x a : ℕ))‖ < h :=
        norm_sub_cen_lt (fun a => (x a).2) rfl
      calc ‖y - cen n (fun a => (x a : ℕ))‖
          ≤ ‖y - X k‖ + ‖X k - cen n (fun a => (x a : ℕ))‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ v + h := by rw [norm_sub_rev]; linarith [hk.2]
        _ = h + v := add_comm _ _
    · simp only [hcellOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hk.1, rfl⟩
  have hcell : ∀ x, (cellOf x).card ≤ m := by
    intro x
    refine le_trans ?_ (hcap fun a => (x a : ℤ) + 1)
    apply Finset.card_le_card
    intro k hk
    simp only [hcellOf, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨hk.1, torusIdx_eq_of_cellN hk.2⟩
  have hTc : (T.card : ℝ) ≤ (2 * (1 + R) + 2) ^ d := by
    have hc := card_cells_near_le n y (ρ := h + v) (by positivity)
    have e : 2 * (h + v) * 2 ^ n + 2 ≤ 2 * (1 + R) + 2 := by
      have h1 : h * 2 ^ n = 1 := by rw [hh]; field_simp
      have h2 : v * 2 ^ n ≤ R := by
        have := mul_le_mul_of_nonneg_right hv (by positivity : (0 : ℝ) ≤ 2 ^ n)
        rwa [mul_assoc, h1, mul_one] at this
      nlinarith
    exact hc.trans (pow_le_pow_left₀ (by positivity) e d)
  calc (((univ.filter fun k => ρ < ‖X k - c‖ ∧ ‖X k - y‖ ≤ v).card : ℕ) : ℝ)
      ≤ ((T.biUnion cellOf).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((∑ x ∈ T, (cellOf x).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ((∑ x ∈ T, m : ℕ) : ℝ) := by exact_mod_cast Finset.sum_le_sum fun x _ => hcell x
    _ = (T.card : ℝ) * m := by rw [Finset.sum_const, smul_eq_mul]; push_cast; ring
    _ ≤ (2 * (1 + R) + 2) ^ d * m := mul_le_mul_of_nonneg_right hTc (by positivity)

/-- The near term: `|g(y - x)| ≤ C_g (1 + δ^{-s})` when `‖y - c‖ ≤ ρ`, `ρ + δ ≤ ‖x - c‖`. -/
lemma near_term_le {s a Cg : ℝ} (hs : 0 < s)
    (hCg : ∀ z : UnitAddTorus (Fin d), |RieszKernel d s a 0 z| ≤ Cg * (1 + ‖z‖ ^ (-s)))
    (hCg0 : 0 ≤ Cg) {c y x : UnitAddTorus (Fin d)} {ρ δ : ℝ} (hδ : 0 < δ)
    (hy : ‖y - c‖ ≤ ρ) (hx : ρ + δ ≤ ‖x - c‖) :
    |RieszKernel d s a 0 (y - x)| ≤ Cg * (1 + δ ^ (-s)) := by
  have hdist : δ ≤ ‖y - x‖ := by
    have h1 : ‖x - c‖ ≤ ‖x - y‖ + ‖y - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev x y] at h1
    linarith
  refine (hCg _).trans (mul_le_mul_of_nonneg_left ?_ hCg0)
  have := Real.rpow_le_rpow_of_nonpos hδ hdist (by linarith : -s ≤ 0)
  linarith

/-- The far term (mean value along a segment inside `J_w`). -/
lemma far_term_le (hd : 2 ≤ d) {s a Cm : ℝ} (hs : 0 < s)
    (hCm : ∀ (q₀ q₁ : EuclideanSpace ℝ (Fin d)) (ρ : ℝ), 0 < ρ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ρ ≤ ‖TorusLift d (q₀ + t • (q₁ - q₀))‖) →
      |gLift d s a q₁ - gLift d s a q₀| ≤ Cm * ‖q₁ - q₀‖ * ρ ^ (-s - 1))
    (hCm0 : 0 ≤ Cm) {c y y' x : UnitAddTorus (Fin d)} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hy : ‖y - c‖ ≤ ρ) (hy' : ‖y' - c‖ ≤ ρ) (hx0 : 0 < ‖x - c‖) (hx : 5 * ρ ≤ 4 * ‖x - c‖) :
    |RieszKernel d s a 0 (y - x) - RieszKernel d s a 0 (y' - x)| ≤
      Cm * (2 * d * ρ) * 5 ^ (s + 1) * ‖x - c‖ ^ (-(s + 1)) := by
  set p := centeredRep (y - c)
  set p' := centeredRep (y' - c)
  set r := centeredRep (c - x)
  have hp : ∀ b, |p b| ≤ ρ := fun b => (abs_centeredRep_le _ b).trans hy
  have hp' : ∀ b, |p' b| ≤ ρ := fun b => (abs_centeredRep_le _ b).trans hy'
  have hq0 : TorusLift d (r + p) = y - x := by
    rw [torusLift_add, torusLift_centeredRep, torusLift_centeredRep]; abel
  have hq1 : TorusLift d (r + p') = y' - x := by
    rw [torusLift_add, torusLift_centeredRep, torusLift_centeredRep]; abel
  set ρ' := ‖x - c‖ / 5 with hρ'
  have hρ'0 : 0 < ρ' := by positivity
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ρ' ≤ ‖TorusLift d ((r + p) + t • ((r + p') - (r + p)))‖ := by
    intro t ht
    have e : (r + p) + t • ((r + p') - (r + p)) = r + (p + t • (p' - p)) := by
      rw [add_sub_add_left_eq_sub]; abel
    rw [e, torusLift_add, torusLift_centeredRep]
    have hE : ‖TorusLift d (p + t • (p' - p))‖ ≤ ρ := by
      refine (pi_norm_le_iff_of_nonneg hρ).2 fun b => ?_
      simp only [TorusLift]
      refine (norm_coe_le_abs _).trans ?_
      have h1 := hp b
      have h2 := hp' b
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [abs_le] at h1 h2 ⊢
      obtain ⟨ht0, ht1⟩ := ht
      constructor <;> nlinarith
    have h3 : ‖x - c‖ ≤ ‖(c - x) + TorusLift d (p + t • (p' - p))‖ +
        ‖TorusLift d (p + t • (p' - p))‖ := by
      have := norm_sub_le ((c - x) + TorusLift d (p + t • (p' - p)))
        (TorusLift d (p + t • (p' - p)))
      rw [add_sub_cancel_right, norm_sub_rev] at this
      exact this
    rw [hρ']
    linarith
  have hmv := hCm (r + p) (r + p') ρ' hρ'0 hseg
  simp only [gLift, hq0, hq1] at hmv
  have hdiff : ‖(r + p') - (r + p)‖ ≤ 2 * d * ρ := by
    rw [add_sub_add_left_eq_sub]
    calc ‖p' - p‖ ≤ ‖p'‖ + ‖p‖ := norm_sub_le _ _
      _ ≤ d * ρ + d * ρ := add_le_add (norm_le_of_abs_le p' hρ hp') (norm_le_of_abs_le p hρ hp)
      _ = 2 * d * ρ := by ring
  have hpow : ρ' ^ (-s - 1) = 5 ^ (s + 1) * ‖x - c‖ ^ (-(s + 1)) := by
    rw [hρ', show -s - 1 = -(s + 1) by ring, Real.div_rpow hx0.le (by norm_num),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5)]
    field_simp
  rw [abs_sub_comm]
  calc _ ≤ Cm * ‖(r + p') - (r + p)‖ * ρ' ^ (-s - 1) := hmv
    _ ≤ Cm * (2 * d * ρ) * ρ' ^ (-s - 1) := by gcongr
    _ = _ := by rw [hpow]; ring

/-- Dyadic shells: `∑_{k∈S} φ_k^{-p} ≤ ∑_{m ≤ L} #{φ ≤ 2^{m+1} r₀} (2^m r₀)^{-p}` when
`r₀ < φ_k ≤ 2^{L+1} r₀`. -/
lemma shell_sum_le {ι : Type*} (S : Finset ι) (φ : ι → ℝ) {r₀ p : ℝ} (hr₀ : 0 < r₀)
    (hp : 0 ≤ p) (L : ℕ) (hφ : ∀ k ∈ S, r₀ < φ k ∧ φ k ≤ 2 ^ (L + 1) * r₀) :
    ∑ k ∈ S, φ k ^ (-p) ≤
      ∑ m ∈ range (L + 1), ((S.filter fun k => φ k ≤ 2 ^ (m + 1) * r₀).card : ℝ) *
        (2 ^ m * r₀) ^ (-p) := by
  classical
  have hpt : ∀ k ∈ S, φ k ^ (-p) ≤ ∑ m ∈ range (L + 1),
      (if φ k ≤ 2 ^ (m + 1) * r₀ then (2 ^ m * r₀) ^ (-p) else 0) := by
    intro k hk
    obtain ⟨h1, h2⟩ := hφ k hk
    have hex : ∃ m, φ k ≤ 2 ^ (m + 1) * r₀ := ⟨L, h2⟩
    set m₀ := Nat.find hex with hm₀
    have hm₀L : m₀ ≤ L := Nat.find_min' hex h2
    have hm₀P : φ k ≤ 2 ^ (m₀ + 1) * r₀ := Nat.find_spec hex
    have hlow : 2 ^ m₀ * r₀ < φ k := by
      rcases Nat.eq_zero_or_pos m₀ with h0 | hpos
      · rw [h0]; simpa using h1
      · obtain ⟨m', hm'⟩ : ∃ m', m₀ = m' + 1 := ⟨m₀ - 1, by omega⟩
        have := Nat.find_min hex (show m' < m₀ by omega)
        push_neg at this
        rw [hm']; exact this
    have hterm : φ k ^ (-p) ≤ (2 ^ m₀ * r₀) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlow.le (by linarith)
    refine hterm.trans ?_
    have hmem : m₀ ∈ range (L + 1) := Finset.mem_range.2 (by omega)
    rw [← Finset.add_sum_erase _ _ hmem, if_pos hm₀P]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun m _ => ?_)
    split_ifs
    · positivity
    · exact le_rfl
  calc ∑ k ∈ S, φ k ^ (-p) ≤ ∑ k ∈ S, ∑ m ∈ range (L + 1),
        (if φ k ≤ 2 ^ (m + 1) * r₀ then (2 ^ m * r₀) ^ (-p) else 0) := Finset.sum_le_sum hpt
    _ = ∑ m ∈ range (L + 1), ∑ k ∈ S,
        (if φ k ≤ 2 ^ (m + 1) * r₀ then (2 ^ m * r₀) ^ (-p) else 0) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

lemma two_pow_rpow (m : ℕ) (q : ℝ) : ((2 : ℝ) ^ m) ^ q = ((2 : ℝ) ^ q) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_natCast]

end RieszPoincare.Providers.SmoothCase.MicroDilute
