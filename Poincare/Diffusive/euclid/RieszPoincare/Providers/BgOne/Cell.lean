import RieszPoincare.Providers.BgZone.Zone

set_option autoImplicit false

/-!
# Lane (d), per cell: the one-body background terms of `cor:Rperturb#local-background-terms`

Source L3635–L3647.  Fix a cell `(j, c)`, `r = side j`, `K = K_j`, `λ = K/r`,
`q = b₀ r^{2−ξ}`, `γ = q a_λ χ` (`BgZone.bgGamma`) and `Z = γ∇b` (`BgIbp.gField γ b`).
For a configuration `X` with ball populations `PopBound A r u X` (`A ≥ 1`), a field `W` with
`|W| ≤ C_W R_x χ`, a background with `|∇b| ≤ L`, and a well with `|∇V₀(x)| ≤ Λ(cc + R_x)`
(`cc ≥ 1`), the per-cell pointwise lemma `bgOne_cell_pointwise` bounds

`|∑ᵢ ∇b·W| + |∑ᵢ Z·∇V₀| + |∑ᵢ Z·∇b| + ½|∑ᵢ ∇γ·∇b| ≤ C A m_r (cc r^δ + K^{−ξ})`

for any `0 < δ < 1`, `δ ≤ d − u`.  It is generic (no weight family, no Gibbs law, any `V₀`
with the bracket bound), so the bounded-profile lane I-C can use it with `V₀ = 0`, `cc = 1`.

Ingredients: `0 ≤ q a_λ ≤ b₀ C_a r² K^{−ξ}` (`RshearStep`, `BgZone.qa_le` from `BgZone.Zone`),
`∇γ = 2 q a_λ h∇h` (`BgZone.fderiv_bgGamma_apply`) with `|∇h| ≤ C_a h/r` (`RshearStep`),
`ShellSumStep` (`σ = 1`) and `ChiSumStep`.
-/

open MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.BgOne

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP RieszPoincare.Providers.WholeRmeso
open RieszPoincare.Providers.WholeRmesoDrift RieszPoincare.Providers.Rperturb
open RieszPoincare.Providers.BgIbp RieszPoincare.Providers.BgZone

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

lemma norm_gradient_eq_norm_fderiv' (w : (E n) → ℝ) (x : E n) :
    ‖gradient w x‖ = ‖fderiv ℝ w x‖ := by
  simp [gradient]

/-- `|Z(x)| ≤ q a_λ χ(x) L` for `Z = γ∇b`, `γ = q a_λ χ`, `q a_λ ≥ 0`. -/
lemma norm_gField_bgGamma_le {ξ lam q L : ℝ} {j : ℕ} {c : E n} {w : (E n) → ℝ}
    (hG : 0 ≤ q * aLoc n ξ lam) (hw : ∀ x, ‖fderiv ℝ w x‖ ≤ L) (x : E n) :
    ‖gField (bgGamma n ξ lam q j c) w x‖ ≤ q * aLoc n ξ lam * chiP j c x * L := by
  have hχ : 0 ≤ chiP j c x := chiP_nonneg j c x
  have hγ : 0 ≤ bgGamma n ξ lam q j c x := mul_nonneg hG hχ
  unfold gField
  rw [norm_smul, norm_gradient_eq_norm_fderiv', Real.norm_eq_abs, abs_of_nonneg hγ]
  exact mul_le_mul_of_nonneg_left (hw x) hγ

/-- `|∇γ(x)·∇b(x)| ≤ 2 q a_λ C_a L χ(x)/r` (`∇γ = 2 q a_λ h∇h`, `|∇h| ≤ C_a h/r`). -/
lemma abs_gAccel_bgGamma_le {ξ lam q L Ca : ℝ} {j : ℕ} {c : E n} {w : (E n) → ℝ}
    (hG : 0 ≤ q * aLoc n ξ lam) (hw : ∀ x, ‖fderiv ℝ w x‖ ≤ L)
    (hh : ∀ x, ‖fderiv ℝ (profH j c) x‖ ≤ Ca * profH j c x / side j) (x : E n) :
    |gAccel (bgGamma n ξ lam q j c) w x| ≤
      2 * (q * aLoc n ξ lam) * Ca * L * chiP j c x / side j := by
  unfold gAccel
  rw [fderiv_bgGamma_apply]
  have hp := profH_pos j c x
  have hL : 0 ≤ L := (norm_nonneg _).trans (hw x)
  have h1 : |fderiv ℝ (profH j c) x (gradient w x)| ≤ Ca * profH j c x / side j * L := by
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ (profH j c) x (gradient w x)‖
        ≤ ‖fderiv ℝ (profH j c) x‖ * ‖gradient w x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Ca * profH j c x / side j * L :=
        mul_le_mul (hh x) (by rw [norm_gradient_eq_norm_fderiv']; exact hw x) (norm_nonneg _)
          ((norm_nonneg _).trans (hh x))
  rw [abs_mul, abs_of_nonneg hG, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * profH j c x)]
  calc q * aLoc n ξ lam * (2 * profH j c x * |fderiv ℝ (profH j c) x (gradient w x)|)
      ≤ q * aLoc n ξ lam * (2 * profH j c x * (Ca * profH j c x / side j * L)) := by gcongr
    _ = 2 * (q * aLoc n ξ lam) * Ca * L * chiP j c x / side j := by unfold chiP; ring

/-- Real-number bookkeeping of `bgOne_cell_pointwise`. -/
lemma bgOne_arith {T1 T2 T3 T4 Sχ SR G r ρ κ cc A m L CW Lam Ca b₀ Csh Cχ : ℝ}
    (hr : 0 < r) (hL : 0 ≤ L) (hCW : 0 ≤ CW) (hLam : 0 ≤ Lam) (hCa : 0 ≤ Ca) (hb₀ : 0 ≤ b₀)
    (hCsh : 0 ≤ Csh) (hCχ : 0 ≤ Cχ) (hA : 0 ≤ A) (hm : 0 ≤ m) (hcc : 1 ≤ cc) (hρ0 : 0 ≤ ρ)
    (hκ0 : 0 ≤ κ) (hG0 : 0 ≤ G) (hSχ0 : 0 ≤ Sχ) (hSR0 : 0 ≤ SR)
    (hGρ : G ≤ b₀ * Ca * ρ) (hG1 : G ≤ b₀ * Ca) (hGκ : G ≤ b₀ * Ca * κ)
    (hGr : G / r ≤ b₀ * Ca * κ) (hSχ : Sχ ≤ Cχ * A * m) (hSR : SR ≤ Csh * A * m * ρ)
    (h1 : T1 ≤ L * CW * SR) (h2 : T2 ≤ G * L * Lam * (cc * Sχ + SR))
    (h3 : T3 ≤ G * L * L * Sχ) (h4 : T4 ≤ 2 * G * Ca * L * Sχ / r) :
    T1 + T2 + T3 + 1 / 2 * T4 ≤
      (L * CW * Csh + b₀ * Ca * L * Lam * (Cχ + Csh) + b₀ * Ca * L * L * Cχ +
        b₀ * Ca * Ca * L * Cχ) * A * m * (cc * ρ + κ) := by
  set U := cc * ρ + κ with hU
  have hP : 0 ≤ A * m := mul_nonneg hA hm
  have hρU : ρ ≤ U := by nlinarith
  have hcρU : cc * ρ ≤ U := by linarith
  have hκU : κ ≤ U := by nlinarith
  have hSχ' : Sχ ≤ Cχ * (A * m) := by linarith [show Cχ * A * m = Cχ * (A * m) by ring]
  have hSR' : SR ≤ Csh * (A * m) * ρ := by linarith [show Csh * A * m * ρ = Csh * (A * m) * ρ by ring]
  have s1 : T1 ≤ L * CW * Csh * (A * m) * U := by
    calc T1 ≤ L * CW * SR := h1
      _ ≤ L * CW * (Csh * (A * m) * ρ) := by gcongr
      _ ≤ L * CW * (Csh * (A * m) * U) := by gcongr
      _ = _ := by ring
  have s2a : G * (cc * Sχ) ≤ b₀ * Ca * Cχ * (A * m) * U := by
    calc G * (cc * Sχ) ≤ (b₀ * Ca * ρ) * (cc * (Cχ * (A * m))) := by gcongr
      _ = b₀ * Ca * Cχ * (A * m) * (cc * ρ) := by ring
      _ ≤ b₀ * Ca * Cχ * (A * m) * U := by gcongr
  have s2b : G * SR ≤ b₀ * Ca * Csh * (A * m) * U := by
    calc G * SR ≤ (b₀ * Ca) * (Csh * (A * m) * ρ) := by gcongr
      _ ≤ (b₀ * Ca) * (Csh * (A * m) * U) := by gcongr
      _ = _ := by ring
  have s2 : T2 ≤ b₀ * Ca * L * Lam * (Cχ + Csh) * (A * m) * U := by
    calc T2 ≤ G * L * Lam * (cc * Sχ + SR) := h2
      _ = L * Lam * (G * (cc * Sχ) + G * SR) := by ring
      _ ≤ L * Lam * (b₀ * Ca * Cχ * (A * m) * U + b₀ * Ca * Csh * (A * m) * U) := by gcongr
      _ = _ := by ring
  have s3 : T3 ≤ b₀ * Ca * L * L * Cχ * (A * m) * U := by
    calc T3 ≤ G * L * L * Sχ := h3
      _ ≤ (b₀ * Ca * κ) * L * L * (Cχ * (A * m)) := by gcongr
      _ = b₀ * Ca * L * L * Cχ * (A * m) * κ := by ring
      _ ≤ b₀ * Ca * L * L * Cχ * (A * m) * U := by gcongr
  have s4 : 1 / 2 * T4 ≤ b₀ * Ca * Ca * L * Cχ * (A * m) * U := by
    have e : 2 * G * Ca * L * Sχ / r = 2 * (Ca * L * Sχ * (G / r)) := by ring
    have hGr0 : 0 ≤ G / r := div_nonneg hG0 hr.le
    calc 1 / 2 * T4 ≤ 1 / 2 * (2 * (Ca * L * Sχ * (G / r))) := by rw [← e]; linarith
      _ = Ca * L * Sχ * (G / r) := by ring
      _ ≤ Ca * L * (Cχ * (A * m)) * (b₀ * Ca * κ) := by gcongr
      _ = b₀ * Ca * Ca * L * Cχ * (A * m) * κ := by ring
      _ ≤ b₀ * Ca * Ca * L * Cχ * (A * m) * U := by gcongr
  have e : (L * CW * Csh + b₀ * Ca * L * Lam * (Cχ + Csh) + b₀ * Ca * L * L * Cχ +
        b₀ * Ca * Ca * L * Cχ) * A * m * U =
      L * CW * Csh * (A * m) * U + b₀ * Ca * L * Lam * (Cχ + Csh) * (A * m) * U +
        b₀ * Ca * L * L * Cχ * (A * m) * U + b₀ * Ca * Ca * L * Cχ * (A * m) * U := by ring
  rw [e]
  linarith

/-- **Per-cell pointwise one-body bound** (lane (d) of `cor:Rperturb#local-background-terms`,
source L3635–L3647; generic, reusable by BP I-C with `V₀ = 0`, `cc = 1`).  For every cell
`(j, c)`, every configuration with `PopBound A r u X` (`A ≥ 1`), every field `W` with
`|W| ≤ C_W R_x χ`, every `w` with `|∇w| ≤ L` and every `V₀` with `|∇V₀(x)| ≤ Λ (cc + R_x)`:

`|∑ᵢ ∇w·W| + |∑ᵢ Z·∇V₀| + |∑ᵢ Z·∇w| + ½|∑ᵢ ∇γ·∇w| ≤ C A m_r (cc r^δ + K^{−ξ})`,

`γ = b₀ r^{2−ξ} a_λ χ`, `Z = γ∇w`, `C` depending only on `(n, u, δ, ξ, b₀, L, Λ, C_W)`. -/
theorem bgOne_cell_pointwise (n : ℕ) (hn : 1 ≤ n) {u δ ξ b₀ L Lam CW : ℝ} (hu0 : 0 < u)
    (hud : u < ((n + 1 : ℕ) : ℝ)) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδu : δ ≤ ((n + 1 : ℕ) : ℝ) - u) (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (hb₀ : 0 ≤ b₀) (hL : 0 ≤ L)
    (hLam : 0 ≤ Lam) (hCW : 0 ≤ CW) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (mexp N j : ℕ) (A cc : ℝ) (c : E n) (X : ParticleConfig (n + 1) N)
      (V₀ w : (E n) → ℝ) (W : (E n) → E n),
      1 ≤ A → PopBound A (side j) u X → 1 ≤ cc →
      (∀ x, ‖fderiv ℝ w x‖ ≤ L) →
      (∀ x, ‖gradient V₀ x‖ ≤ Lam * (cc + RX j c x)) →
      (∀ x, ‖W x‖ ≤ CW * RX j c x * chiP j c x) →
      |∑ i, fderiv ℝ w (ParticlePosition X i) (W (ParticlePosition X i))| +
          |∑ i, ⟪gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) w
            (ParticlePosition X i), gradient V₀ (ParticlePosition X i)⟫| +
          |∑ i, ⟪gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) w
            (ParticlePosition X i), gradient w (ParticlePosition X i)⟫| +
          1 / 2 * |∑ i, gAccel (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) w
            (ParticlePosition X i)| ≤
        C * A * mr N u j * (cc * side j ^ δ + Kj mexp j ^ (-ξ)) := by
  obtain ⟨Ca, hCa0, haL, hprof⟩ := rshearStep n hn ξ hξ0 hξ2
  have hd : 2 ≤ n + 1 := by omega
  obtain ⟨Csh, hCsh0, hsh⟩ := shellSumStep (n + 1) hd u hu0 hud 1 δ hδ0 hδ1 (by norm_num) hδu
  obtain ⟨Cχ, hCχ0, hχs⟩ := chiSumStep (n + 1) hd u hu0 hud
  refine ⟨L * CW * Csh + b₀ * Ca * L * Lam * (Cχ + Csh) + b₀ * Ca * L * L * Cχ +
    b₀ * Ca * Ca * L * Cχ, by positivity, ?_⟩
  intro mexp N j A cc c X V₀ w W hA hP hcc hw hV hW
  have hr : 0 < side j := WholeRmeso.side_pos j
  have hr1 : side j ≤ 1 := WholeRmeso.side_le_one j
  have hK1 : 1 ≤ Kj mexp j := one_le_pow₀ (one_le_JJ j)
  have hK0 : 0 < Kj mexp j := by linarith
  have hlam : 0 < lamJ mexp j := div_pos hK0 hr
  have hG0 : 0 ≤ b₀ * side j ^ (2 - ξ) * aLoc n ξ (lamJ mexp j) :=
    mul_nonneg (mul_nonneg hb₀ (Real.rpow_nonneg hr.le _)) (haL _ hlam).1
  have hGM : b₀ * side j ^ (2 - ξ) * aLoc n ξ (lamJ mexp j) ≤
      b₀ * Ca * side j ^ 2 * Kj mexp j ^ (-ξ) := qa_le hb₀ hK0 j (haL _ hlam).2
  have hκ1 : Kj mexp j ^ (-ξ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hK1 (by linarith)
  have hκ0 : 0 ≤ Kj mexp j ^ (-ξ) := Real.rpow_nonneg hK0.le _
  have hρ0 : 0 ≤ side j ^ δ := Real.rpow_nonneg hr.le _
  have hr2ρ : side j ^ 2 ≤ side j ^ δ := by
    have h := Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith : δ ≤ (2 : ℝ))
    rwa [Real.rpow_two] at h
  have hr2 : side j ^ 2 ≤ side j := by nlinarith
  have hbCa : 0 ≤ b₀ * Ca := mul_nonneg hb₀ hCa0
  have hGρ : b₀ * side j ^ (2 - ξ) * aLoc n ξ (lamJ mexp j) ≤ b₀ * Ca * side j ^ δ := by
    refine hGM.trans ?_
    calc b₀ * Ca * side j ^ 2 * Kj mexp j ^ (-ξ) ≤ b₀ * Ca * side j ^ 2 * 1 := by gcongr
      _ ≤ b₀ * Ca * side j ^ δ := by rw [mul_one]; gcongr
  have hGκ : b₀ * side j ^ (2 - ξ) * aLoc n ξ (lamJ mexp j) ≤ b₀ * Ca * Kj mexp j ^ (-ξ) := by
    refine hGM.trans ?_
    have : side j ^ 2 ≤ 1 := by nlinarith
    calc b₀ * Ca * side j ^ 2 * Kj mexp j ^ (-ξ) ≤ b₀ * Ca * 1 * Kj mexp j ^ (-ξ) := by gcongr
      _ = _ := by ring
  have hG1 : b₀ * side j ^ (2 - ξ) * aLoc n ξ (lamJ mexp j) ≤ b₀ * Ca := by
    calc _ ≤ b₀ * Ca * Kj mexp j ^ (-ξ) := hGκ
      _ ≤ b₀ * Ca * 1 := by gcongr
      _ = _ := by ring
  have hGr : b₀ * side j ^ (2 - ξ) * aLoc n ξ (lamJ mexp j) / side j ≤
      b₀ * Ca * Kj mexp j ^ (-ξ) := by
    rw [div_le_iff₀ hr]
    refine hGM.trans ?_
    calc b₀ * Ca * side j ^ 2 * Kj mexp j ^ (-ξ) ≤ b₀ * Ca * side j * Kj mexp j ^ (-ξ) := by
          gcongr
      _ = _ := by ring
  -- the sums
  have hSχ := hχs N j A c X hA hP
  have hSR := hsh N j A c X hA hP
  simp only [Real.rpow_one] at hSR
  have hm : mr N u j = (N : ℝ) * side j ^ u := rfl
  have hSχ0 : 0 ≤ ∑ i, chiP j c (ParticlePosition X i) :=
    Finset.sum_nonneg fun i _ => chiP_nonneg j c _
  have hSR0 : 0 ≤ ∑ i, chiP j c (ParticlePosition X i) * RX j c (ParticlePosition X i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (chiP_nonneg j c _) (RX_pos j c _).le
  have hZ := norm_gField_bgGamma_le (j := j) (c := c) hG0 hw
  have hAcc := abs_gAccel_bgGamma_le (j := j) (c := c) hG0 hw (fun x => (hprof j c x).1)
  -- term 1
  have t1 : |∑ i, fderiv ℝ w (ParticlePosition X i) (W (ParticlePosition X i))| ≤
      L * CW * ∑ i, chiP j c (ParticlePosition X i) * RX j c (ParticlePosition X i) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ w (ParticlePosition X i) (W (ParticlePosition X i))‖
        ≤ ‖fderiv ℝ w (ParticlePosition X i)‖ * ‖W (ParticlePosition X i)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ L * (CW * RX j c (ParticlePosition X i) * chiP j c (ParticlePosition X i)) :=
          mul_le_mul (hw _) (hW _) (norm_nonneg _) hL
      _ = _ := by ring
  -- term 2
  have t2 : |∑ i, ⟪gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) w
        (ParticlePosition X i), gradient V₀ (ParticlePosition X i)⟫| ≤
      b₀ * side j ^ (2 - ξ) * aLoc n ξ (lamJ mexp j) * L * Lam *
        (cc * ∑ i, chiP j c (ParticlePosition X i) +
          ∑ i, chiP j c (ParticlePosition X i) * RX j c (ParticlePosition X i)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hχ := chiP_nonneg j c (ParticlePosition X i)
    calc |⟪gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) w
          (ParticlePosition X i), gradient V₀ (ParticlePosition X i)⟫|
        ≤ ‖gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) w
            (ParticlePosition X i)‖ * ‖gradient V₀ (ParticlePosition X i)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (b₀ * side j ^ (2 - ξ) * aLoc n ξ (lamJ mexp j) * chiP j c (ParticlePosition X i) * L) *
            (Lam * (cc + RX j c (ParticlePosition X i))) :=
          mul_le_mul (hZ _) (hV _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  -- term 3
  have t3 : |∑ i, ⟪gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) w
        (ParticlePosition X i), gradient w (ParticlePosition X i)⟫| ≤
      b₀ * side j ^ (2 - ξ) * aLoc n ξ (lamJ mexp j) * L * L *
        ∑ i, chiP j c (ParticlePosition X i) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hχ := chiP_nonneg j c (ParticlePosition X i)
    calc |⟪gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) w
          (ParticlePosition X i), gradient w (ParticlePosition X i)⟫|
        ≤ ‖gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) w
            (ParticlePosition X i)‖ * ‖gradient w (ParticlePosition X i)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (b₀ * side j ^ (2 - ξ) * aLoc n ξ (lamJ mexp j) * chiP j c (ParticlePosition X i) * L) *
            L :=
          mul_le_mul (hZ _) (by rw [norm_gradient_eq_norm_fderiv']; exact hw _) (norm_nonneg _)
            (by positivity)
      _ = _ := by ring
  -- term 4
  have t4 : |∑ i, gAccel (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) w
        (ParticlePosition X i)| ≤
      2 * (b₀ * side j ^ (2 - ξ) * aLoc n ξ (lamJ mexp j)) * Ca * L *
        (∑ i, chiP j c (ParticlePosition X i)) / side j := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => hAcc _
  have hm' : mr N u j = (N : ℝ) * side j ^ u := hm
  refine (bgOne_arith hr hL hCW hLam hCa0 hb₀ hCsh0 hCχ0 (by linarith) (mr_nonneg N u j) hcc
    hρ0 hκ0 hG0 hSχ0 hSR0 hGρ hG1 hGκ hGr ?_ ?_ t1 t2 t3 t4)
  · rw [hm']; linarith [show Cχ * A * N * side j ^ u = Cχ * A * (N * side j ^ u) by ring]
  · rw [hm']; linarith [show Csh * A * N * side j ^ u * side j ^ δ =
      Csh * A * (N * side j ^ u) * side j ^ δ by ring]

end RieszPoincare.Providers.BgOne
