module

public import RieszPoincare.Providers.SmoothCase.MPCloseCut.Quad
public import RieszPoincare.Providers.SmoothCase.MiddleCore.Interfaces

@[expose] public section

set_option autoImplicit false

/-!
# `eq:close` (source §2.5, L1080–L1104): `CloseStmt`

For `0 < |z| ≤ c₁ r/K_j` (so `|z| R ≤ c₁`, `R = K_j/r`) and `y = x - z`:

* the quadratic term is `h(x)² (S_w(z) : D²G - omitted frequencies) + M(η ∑α² + (1+η⁻¹)∑ε²)`
  (`quad_le`, `high_eq_sub_low`), with `M = C|z|^{-s-2}`;
* `S_w(z) : D²G ≤ -c₀|z|^{-t} + C₀` (`TorusPair.t_contraction`);
* omitted frequencies: `≤ C h(x)² |z|^{-t} (|z|R)^{2-ξ}` (`abs_low_le`, `lowWeight_sum`);
* `∑α² ≤ C h(x)² |z|^ξ` (`lattice_sum_le`): relative cost `η`;
* `∑ε² ≤ C (h(x)|z|/r)² R^{-ξ}` (`HL_sub_le`, `highWeight_tsum_le`): relative cost
  `(1+η⁻¹)(|z|R)^{2-ξ}`;
* acceleration: `|∇G(z)| |W(x)-W(y)| ≤ C|z|^{-s-1} R^{-ξ} h(x)² |z|/r²` (`norm_accel_sub_le`,
  `norm_FH_sub_le`): relative cost `(|z|R)^{2-ξ}`.

Choosing `η` and then `c₁` small gives `≤ -(c₀/2) χ(x) |z|^{-t}`.

**Route note.** The source compares with the complete homogeneous family via Cauchy–Schwarz in
the field index; we use the equivalent weighted inequality `2|αε| ≤ ηα² + η⁻¹ε²` termwise, and
bound the acceleration increment through `W = ∑_k w_k ∑_a F(P_k e_a)P_k e_a`, `F = h∇h`
(without the closed form `W = a_j h∇h`).
-/

open Real Finset
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.SmoothCase.MPCloseCut

open RieszPoincareDraft RieszPoincare.Providers.TorusPair
open RieszPoincare.Providers.SmoothCase.MiddleCore RieszPoincare.Providers.SmoothCase.MidFreq

/-- The scalar bookkeeping of `eq:close`. -/
lemma close_arith {D G₁ G₂ CL CT Clat c₀ C₀ η Kη Kδ A1 A2 H hp low Sc SW dH dF Φ δ m1 m2 pξ ρ ir
    R Rq Rp ρt : ℝ}
    (hD : 0 ≤ D) (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂) (hCL : 0 ≤ CL) (hCT : 0 ≤ CT) (hClat : 0 ≤ Clat)
    (hc₀ : 0 < c₀) (hη : 0 < η) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2)
    (hKη : Kη = 4 * D ^ 3 * G₂ * Clat)
    (hKδ : Kδ = 4 * π ^ 2 * D ^ 3 * G₂ * CL + D ^ 2 * G₂ * (1 + η⁻¹) * (2 * D) * A1 ^ 2 * CT +
      G₁ * D * A2 * CT)
    (hm2 : 0 ≤ m2) (hm1 : 0 ≤ m1) (hρ : 0 < ρ) (hΦ : 0 ≤ Φ) (hRq : 0 ≤ Rq) (hir0 : 0 ≤ ir)
    (hirR : ir ≤ R) (hδ0 : 0 ≤ δ)
    (ha : m2 * pξ = Φ) (hb : m2 * ρ ^ 2 * Rp = Φ * δ) (hc : Rp = R ^ 2 * Rq)
    (hd' : m1 * ρ = m2 * ρ ^ 2) (he : ρt * Φ = 1)
    (hp_le : hp ≤ -c₀ * Φ + C₀)
    (hlow : |low| ≤ 4 * π ^ 2 * D * (D ^ 2 * (G₂ * m2)) * ρ ^ 2 * (CL * Rp))
    (hSc : Sc ≤ Clat * pξ) (hSW0 : 0 ≤ SW) (hSW : SW ≤ CT * Rq)
    (hdH : |dH| ≤ A1 * H * ir * ρ) (hdF0 : 0 ≤ dF) (hdF : dF ≤ A2 * H ^ 2 * ir ^ 2 * ρ)
    (hsm1 : |C₀| * ρt ≤ c₀ / 8) (hsm2 : Kδ * δ ≤ c₀ / 8) (hsm3 : Kη * η ≤ c₀ / 8) :
    H ^ 2 * (hp - low) + D ^ 2 * (G₂ * m2) * (η * (4 * D * H ^ 2 * Sc) +
        (1 + η⁻¹) * (2 * D * dH ^ 2 * SW)) + G₁ * m1 * (D * dF * SW) ≤
      -(c₀ / 2) * H ^ 2 * Φ := by
  have hH2 : 0 ≤ H ^ 2 := sq_nonneg H
  have hX : 0 ≤ H ^ 2 * Φ := mul_nonneg hH2 hΦ
  have hηi : 0 ≤ 1 + η⁻¹ := by have := inv_pos.2 hη; linarith
  have hMb : 0 ≤ D ^ 2 * (G₂ * m2) := by positivity
  -- the contraction
  have t1 : H ^ 2 * hp ≤ -c₀ * (H ^ 2 * Φ) + c₀ / 8 * (H ^ 2 * Φ) := by
    have h1 : H ^ 2 * hp ≤ H ^ 2 * (-c₀ * Φ + C₀) := mul_le_mul_of_nonneg_left hp_le hH2
    have h2 : H ^ 2 * C₀ ≤ (|C₀| * ρt) * (H ^ 2 * Φ) := by
      have : (|C₀| * ρt) * (H ^ 2 * Φ) = H ^ 2 * |C₀| * (ρt * Φ) := by ring
      rw [this, he, mul_one]
      exact mul_le_mul_of_nonneg_left (le_abs_self C₀) hH2
    have h3 := mul_le_mul_of_nonneg_right hsm1 hX
    nlinarith
  -- omitted frequencies
  have t2 : -(H ^ 2 * low) ≤ (4 * π ^ 2 * D ^ 3 * G₂ * CL) * (H ^ 2 * Φ * δ) := by
    have h1 : -(H ^ 2 * low) ≤ H ^ 2 * |low| := by
      rw [← neg_mul]
      exact (le_abs_self _).trans (by rw [abs_mul, abs_neg, abs_of_nonneg hH2])
    have h2 := mul_le_mul_of_nonneg_left hlow hH2
    have e : H ^ 2 * (4 * π ^ 2 * D * (D ^ 2 * (G₂ * m2)) * ρ ^ 2 * (CL * Rp)) =
        (4 * π ^ 2 * D ^ 3 * G₂ * CL) * (H ^ 2 * (m2 * ρ ^ 2 * Rp)) := by ring
    rw [e, hb] at h2
    calc _ ≤ _ := h1.trans h2
      _ = _ := by ring
  -- the `α` part
  have t3 : D ^ 2 * (G₂ * m2) * (η * (4 * D * H ^ 2 * Sc)) ≤ (Kη * η) * (H ^ 2 * Φ) := by
    have h1 : D ^ 2 * (G₂ * m2) * (η * (4 * D * H ^ 2 * Sc)) ≤
        D ^ 2 * (G₂ * m2) * (η * (4 * D * H ^ 2 * (Clat * pξ))) := by gcongr
    calc _ ≤ _ := h1
      _ = 4 * D ^ 3 * G₂ * Clat * η * (H ^ 2 * (m2 * pξ)) := by ring
      _ = _ := by rw [ha, hKη]
  -- the `ε` part
  have hm2ρ : m2 * ρ ^ 2 * ir ^ 2 * Rq ≤ Φ * δ := by
    rw [← hb, hc]
    have : ir ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hir0 hirR 2
    have h0 : 0 ≤ m2 * ρ ^ 2 := by positivity
    calc m2 * ρ ^ 2 * ir ^ 2 * Rq ≤ m2 * ρ ^ 2 * R ^ 2 * Rq := by gcongr
      _ = _ := by ring
  have t4 : D ^ 2 * (G₂ * m2) * ((1 + η⁻¹) * (2 * D * dH ^ 2 * SW)) ≤
      (D ^ 2 * G₂ * (1 + η⁻¹) * (2 * D) * A1 ^ 2 * CT) * (H ^ 2 * Φ * δ) := by
    have hdH2 : dH ^ 2 ≤ (A1 * H * ir * ρ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdH 2
    have h1 : D ^ 2 * (G₂ * m2) * ((1 + η⁻¹) * (2 * D * dH ^ 2 * SW)) ≤
        D ^ 2 * (G₂ * m2) * ((1 + η⁻¹) * (2 * D * (A1 * H * ir * ρ) ^ 2 * (CT * Rq))) := by
      gcongr
    have hK : 0 ≤ D ^ 2 * G₂ * (1 + η⁻¹) * (2 * D) * A1 ^ 2 * CT * H ^ 2 := by positivity
    calc _ ≤ _ := h1
      _ = (D ^ 2 * G₂ * (1 + η⁻¹) * (2 * D) * A1 ^ 2 * CT * H ^ 2) *
          (m2 * ρ ^ 2 * ir ^ 2 * Rq) := by ring
      _ ≤ (D ^ 2 * G₂ * (1 + η⁻¹) * (2 * D) * A1 ^ 2 * CT * H ^ 2) * (Φ * δ) :=
          mul_le_mul_of_nonneg_left hm2ρ hK
      _ = _ := by ring
  -- acceleration
  have t5 : G₁ * m1 * (D * dF * SW) ≤ (G₁ * D * A2 * CT) * (H ^ 2 * Φ * δ) := by
    have h1 : G₁ * m1 * (D * dF * SW) ≤ G₁ * m1 * (D * (A2 * H ^ 2 * ir ^ 2 * ρ) * (CT * Rq)) := by
      gcongr
    have hK : 0 ≤ G₁ * D * A2 * CT * H ^ 2 := by positivity
    calc _ ≤ _ := h1
      _ = (G₁ * D * A2 * CT * H ^ 2) * ((m1 * ρ) * ir ^ 2 * Rq) := by ring
      _ = (G₁ * D * A2 * CT * H ^ 2) * (m2 * ρ ^ 2 * ir ^ 2 * Rq) := by rw [hd']
      _ ≤ (G₁ * D * A2 * CT * H ^ 2) * (Φ * δ) := mul_le_mul_of_nonneg_left hm2ρ hK
      _ = _ := by ring
  have hδsum : (4 * π ^ 2 * D ^ 3 * G₂ * CL) * (H ^ 2 * Φ * δ) +
      (D ^ 2 * G₂ * (1 + η⁻¹) * (2 * D) * A1 ^ 2 * CT) * (H ^ 2 * Φ * δ) +
      (G₁ * D * A2 * CT) * (H ^ 2 * Φ * δ) ≤ c₀ / 8 * (H ^ 2 * Φ) := by
    have e : (4 * π ^ 2 * D ^ 3 * G₂ * CL) * (H ^ 2 * Φ * δ) +
        (D ^ 2 * G₂ * (1 + η⁻¹) * (2 * D) * A1 ^ 2 * CT) * (H ^ 2 * Φ * δ) +
        (G₁ * D * A2 * CT) * (H ^ 2 * Φ * δ) = (Kδ * δ) * (H ^ 2 * Φ) := by rw [hKδ]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hsm2 hX
  have h3 := mul_le_mul_of_nonneg_right hsm3 hX
  have e : H ^ 2 * (hp - low) + D ^ 2 * (G₂ * m2) * (η * (4 * D * H ^ 2 * Sc) +
        (1 + η⁻¹) * (2 * D * dH ^ 2 * SW)) + G₁ * m1 * (D * dF * SW) =
      H ^ 2 * hp + -(H ^ 2 * low) + D ^ 2 * (G₂ * m2) * (η * (4 * D * H ^ 2 * Sc)) +
        D ^ 2 * (G₂ * m2) * ((1 + η⁻¹) * (2 * D * dH ^ 2 * SW)) + G₁ * m1 * (D * dF * SW) := by
    ring
  rw [e]
  have hfin : -(c₀ / 2) * H ^ 2 * Φ = -c₀ * (H ^ 2 * Φ) + 3 * (c₀ / 8 * (H ^ 2 * Φ)) +
      c₀ / 8 * (H ^ 2 * Φ) := by ring
  rw [hfin]
  have hc8 : 0 ≤ c₀ / 8 * (H ^ 2 * Φ) := mul_nonneg (by linarith) hX
  linarith [t1, t2, t3, t4, t5, hδsum, h3]

lemma small_of_rpow {c₀ K x ε p : ℝ} (hc₀ : 0 < c₀) (hK : 0 ≤ K) (hx : 0 ≤ x) (hp : 0 < p)
    (hε : ε = c₀ / (8 * (K + 1))) (hxε : x ≤ ε ^ p⁻¹) : K * x ^ p ≤ c₀ / 8 := by
  have hε0 : 0 < ε := by rw [hε]; positivity
  have h1 : x ^ p ≤ ε := by
    calc x ^ p ≤ (ε ^ p⁻¹) ^ p := Real.rpow_le_rpow hx hxε hp.le
      _ = ε := Real.rpow_inv_rpow hε0.le hp.ne'
  calc K * x ^ p ≤ K * ε := mul_le_mul_of_nonneg_left h1 hK
    _ ≤ c₀ / 8 := by
      rw [hε, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith

/-- **`eq:close`** (L1080–L1104). -/
theorem closeStmt : CloseStmt := by
  intro d hd s a hs hsd ha t hst htd mexp
  have hd1 : 1 ≤ d := by omega
  have hs0 : 0 < s := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                         linarith
  have ht0 : 0 < t := by linarith
  have hξ0 : 0 < 2 + s - t := by linarith
  have hξ2 : 2 + s - t < 2 := by linarith
  have hq : 0 < 2 - (2 + s - t) := by linarith
  obtain ⟨c₀, hc₀, C₀, hcontr⟩ := t_contraction hd hs hsd hst htd ha
  obtain ⟨G₂, hG₂, hD2⟩ := kernel_D2_cell_bound hd hs0 hsd ha
  obtain ⟨G₁, hG₁, hD1⟩ := kernel_D1_cell_bound hd hs0 hsd ha
  obtain ⟨CL, hCL0, hlow⟩ := lowWeight_sum hd1 hξ0 hξ2
  obtain ⟨CT, hCT0, htail⟩ := highWeight_tsum_le hd1 hξ0 hξ2
  obtain ⟨Clat, hClat0, hlat⟩ := lattice_sum_le hd1 hξ0 hξ2
  have hD : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hA1 : 0 ≤ cOne d * cCmp d := mul_nonneg (cOne_nonneg d) (cCmp_pos d).le
  have hA2 : 0 ≤ (cTwo d + cOne d ^ 2) * cCmp d ^ 2 :=
    mul_nonneg (add_nonneg (cTwo_nonneg d) (sq_nonneg _)) (sq_nonneg _)
  set Kη : ℝ := 4 * (d : ℝ) ^ 3 * G₂ * Clat with hKη
  have hKη0 : 0 ≤ Kη := by positivity
  set η : ℝ := c₀ / (8 * (Kη + 1)) with hηdef
  have hη : 0 < η := by positivity
  set Kδ : ℝ := 4 * π ^ 2 * (d : ℝ) ^ 3 * G₂ * CL +
    (d : ℝ) ^ 2 * G₂ * (1 + η⁻¹) * (2 * (d : ℝ)) * (cOne d * cCmp d) ^ 2 * CT +
    G₁ * (d : ℝ) * ((cTwo d + cOne d ^ 2) * cCmp d ^ 2) * CT with hKδ
  have hKδ0 : 0 ≤ Kδ := by
    have : 0 ≤ 1 + η⁻¹ := by have := inv_pos.2 hη; linarith
    positivity
  set ε₁ : ℝ := c₀ / (8 * (|C₀| + 1)) with hε₁
  set ε₂ : ℝ := c₀ / (8 * (Kδ + 1)) with hε₂
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₂0 : 0 < ε₂ := by positivity
  set c₁ : ℝ := min (1 / 2) (min (ε₁ ^ t⁻¹) (ε₂ ^ (2 - (2 + s - t))⁻¹)) with hc₁
  have hc₁0 : 0 < c₁ := lt_min (by norm_num) (lt_min (Real.rpow_pos_of_pos hε₁0 _)
    (Real.rpow_pos_of_pos hε₂0 _))
  have hc₁h : c₁ ≤ 1 / 2 := min_le_left _ _
  have hc₁1 : c₁ ≤ ε₁ ^ t⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have hc₁2 : c₁ ≤ ε₂ ^ (2 - (2 + s - t))⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hKη8 : Kη * η ≤ c₀ / 8 := by
    rw [hηdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨c₁, hc₁0, c₀ / 2, by positivity, ?_⟩
  intro j cc x z hz0 hzc v G W
  -- scales
  set R : ℝ := locRad mexp j with hRdef
  set ρ : ℝ := ‖z‖ with hρdef
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hK1 : 1 ≤ (1 + (j : ℝ)) ^ mexp := one_le_pow₀ (by linarith)
  have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h2j0 : (0 : ℝ) < 2 ^ j := by positivity
  have hR1 : 1 ≤ R := one_le_mul_of_one_le_of_one_le hK1 h2j
  have hR0 : 0 < R := by linarith
  have h2jR : (2 : ℝ) ^ j ≤ R := le_mul_of_one_le_left h2j0.le hK1
  have hρR : ρ * R ≤ c₁ := by
    have h1 : ρ * (1 + (j : ℝ)) ^ mexp ≤ c₁ * ((2 : ℝ) ^ j)⁻¹ := by
      rw [← le_div_iff₀ (by positivity)]; exact hzc
    calc ρ * R = ρ * (1 + (j : ℝ)) ^ mexp * 2 ^ j := by rw [hRdef, locRad]; ring
      _ ≤ c₁ * ((2 : ℝ) ^ j)⁻¹ * 2 ^ j := mul_le_mul_of_nonneg_right h1 h2j0.le
      _ = c₁ := by field_simp
  have hρ : 0 < ρ := hz0
  have hρc : ρ ≤ c₁ := le_trans (le_mul_of_one_le_right hρ.le hR1) hρR
  have hρr : ρ ≤ ((2 : ℝ) ^ j)⁻¹ := by
    have : ρ * 2 ^ j ≤ 1 := by
      calc ρ * 2 ^ j ≤ ρ * R := mul_le_mul_of_nonneg_left h2jR hρ.le
        _ ≤ 1 := by linarith
    rw [← one_div, le_div_iff₀ h2j0]
    exact this
  have hz : z ≠ 0 := norm_pos_iff.mp hz0
  have hcell : ∀ i, |z i| ≤ 1 / 2 := fun i => by
    have := PiLp.norm_apply_le z i
    rw [Real.norm_eq_abs] at this
    linarith
  -- kernel bounds
  set B := fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) =>
    RieszKernel d s a 0 (torusProj d y))) z with hBdef
  set m2 : ℝ := ρ ^ (-s - 2) with hm2def
  set m1 : ℝ := ρ ^ (-(s + 1)) with hm1def
  have hm2 : 0 ≤ m2 := Real.rpow_nonneg hρ.le _
  have hm1 : 0 ≤ m1 := Real.rpow_nonneg hρ.le _
  have hB : ∀ u, |B u u| ≤ (d : ℝ) ^ 2 * (G₂ * m2) * ‖u‖ ^ 2 := fun u =>
    abs_bilin_le_of_entries B (fun i k => hD2 z hz hcell i k) u
  have hMb : 0 ≤ (d : ℝ) ^ 2 * (G₂ * m2) := by positivity
  have hg1 : ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => RieszKernel d s a 0 (torusProj d y)) z‖
      ≤ G₁ * m1 := hD1 z hz hcell
  -- profile increments
  have hxy : ‖x - (x - z)‖ = ρ := by rw [sub_sub_cancel]
  have hxyr : ‖x - (x - z)‖ ≤ ((2 : ℝ) ^ j)⁻¹ := by rw [hxy]; exact hρr
  set H : ℝ := HL d j cc x with hHdef
  have hdH : |H - HL d j cc (x - z)| ≤ (cOne d * cCmp d) * H * 2 ^ j * ρ := by
    have := HL_sub_le j cc hxyr
    rw [hxy, div_inv_eq_mul] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  have hdF : ‖FH j cc x - FH j cc (x - z)‖ ≤
      ((cTwo d + cOne d ^ 2) * cCmp d ^ 2) * H ^ 2 * (2 ^ j) ^ 2 * ρ := by
    have := norm_FH_sub_le j cc hxyr
    rw [hxy, inv_pow, div_inv_eq_mul] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  -- the three estimates
  have hQ := quad_le (R := R) hd1 hξ0 hR1 j cc x z B hMb hB hη
  rw [high_eq_sub_low hd hξ0 hξ2 R z B] at hQ
  have hlowb := abs_low_le hd hξ0 hξ2 (hlow R hR1) z B hMb hB {k | R ≤ ‖freqVec k‖}
    (fun k hk => not_le.1 hk)
  have hSc := highCos_tsum_le (hlat) R z
  have hSW := htail R hR1
  have hSW0 : 0 ≤ ∑' k : HighFreq d R, rieszWeight d (2 + s - t) k.1 :=
    tsum_nonneg fun k => rieszWeight_nonneg _ _
  have hW := norm_accel_sub_le (R := R) hd1 hξ0 hR1 j cc x (x - z)
  have hAc : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => RieszKernel d s a 0 (torusProj d y)) z
      ((∑' i : LocIdx d R, fderiv ℝ (fun y' => locField d j cc (2 + s - t) R i (torusProj d y')) x
          (locField d j cc (2 + s - t) R i (torusProj d x))) -
        ∑' i : LocIdx d R, fderiv ℝ (fun y' => locField d j cc (2 + s - t) R i (torusProj d y'))
          (x - z) (locField d j cc (2 + s - t) R i (torusProj d (x - z)))) ≤
      G₁ * m1 * (d * ‖FH j cc x - FH j cc (x - z)‖ *
        ∑' k : HighFreq d R, rieszWeight d (2 + s - t) k.1) := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine ((ContinuousLinearMap.le_opNorm _ _)).trans ?_
    exact mul_le_mul hg1 hW (norm_nonneg _) (by positivity)
  -- rpow bookkeeping
  have ha' : m2 * ρ ^ (2 + s - t) = ρ ^ (-t) := by
    rw [hm2def, ← Real.rpow_add hρ]; congr 1; ring
  have h22 : m2 * ρ ^ 2 = ρ ^ (-t) * ρ ^ (2 - (2 + s - t)) := by
    rw [hm2def, ← Real.rpow_two, ← Real.rpow_add hρ, ← Real.rpow_add hρ]; congr 1; ring
  have hb' : m2 * ρ ^ 2 * R ^ (2 - (2 + s - t)) =
      ρ ^ (-t) * (ρ * R) ^ (2 - (2 + s - t)) := by
    rw [h22, Real.mul_rpow hρ.le hR0.le]; ring
  have hc' : R ^ (2 - (2 + s - t)) = R ^ 2 * R ^ (-(2 + s - t)) := by
    rw [sub_eq_add_neg, Real.rpow_add hR0, Real.rpow_two]
  have hd'' : m1 * ρ = m2 * ρ ^ 2 := by
    have e1 : m1 * ρ = ρ ^ (-(s + 1) + 1) := by rw [hm1def, Real.rpow_add hρ, Real.rpow_one]
    have e2 : m2 * ρ ^ 2 = ρ ^ (-s - 2 + 2) := by rw [hm2def, Real.rpow_add hρ, Real.rpow_two]
    rw [e1, e2]; congr 1; ring
  have he' : ρ ^ t * ρ ^ (-t) = 1 := by
    rw [← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero]
  have hsm1 : |C₀| * ρ ^ t ≤ c₀ / 8 := by
    have h1 : ρ ^ t ≤ c₁ ^ t := Real.rpow_le_rpow hρ.le hρc ht0.le
    have h2 := small_of_rpow hc₀ (abs_nonneg C₀) hc₁0.le ht0 hε₁ hc₁1
    calc |C₀| * ρ ^ t ≤ |C₀| * c₁ ^ t := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ _ := h2
  have hsm2 : Kδ * (ρ * R) ^ (2 - (2 + s - t)) ≤ c₀ / 8 := by
    have h1 : (ρ * R) ^ (2 - (2 + s - t)) ≤ c₁ ^ (2 - (2 + s - t)) :=
      Real.rpow_le_rpow (by positivity) hρR hq.le
    have h2 := small_of_rpow hc₀ hKδ0 hc₁0.le hq hε₂ hc₁2
    calc Kδ * (ρ * R) ^ (2 - (2 + s - t)) ≤ Kδ * c₁ ^ (2 - (2 + s - t)) :=
          mul_le_mul_of_nonneg_left h1 hKδ0
      _ ≤ _ := h2
  have key := close_arith (hD := hD) (hG₁ := hG₁) (hG₂ := hG₂) (hCL := hCL0) (hCT := hCT0)
    (hClat := hClat0) (hc₀ := hc₀) (hη := hη) (hA1 := hA1) (hA2 := hA2) (hKη := hKη)
    (hKδ := hKδ) (hm2 := hm2) (hm1 := hm1) (hρ := hρ)
    (hΦ := Real.rpow_nonneg hρ.le _) (hRq := Real.rpow_nonneg hR0.le _) (hir0 := h2j0.le)
    (hirR := h2jR) (hδ0 := Real.rpow_nonneg (by positivity) _) (ha := ha') (hb := hb')
    (hc := hc') (hd' := hd'') (he := he') (hp_le := hcontr z hz hcell) (hlow := hlowb)
    (hSc := hSc) (hSW0 := hSW0) (hSW := hSW) (hdH := hdH) (hdF0 := norm_nonneg _)
    (hdF := hdF) (hsm1 := hsm1) (hsm2 := hsm2) (hsm3 := hKη8)
  show _ ≤ -(c₀ / 2) * (HL d j cc x ^ 2) * ‖z‖ ^ (-t)
  exact (add_le_add hQ hAc).trans key

end RieszPoincare.Providers.SmoothCase.MPCloseCut
