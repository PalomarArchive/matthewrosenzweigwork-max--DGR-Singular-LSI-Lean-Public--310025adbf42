import RieszPoincare.Providers.BgOne.Cell
import RieszPoincare.Providers.BgZone.Parts

set_option autoImplicit false

/-!
# Lane (d): `pBgOneBodyStep : BgZone.PBgOneBodyStep`


For every window cell `Q = (j, κ)` with `F = h_Q = f√w_Q` and `c = c_κ`:

1. the four one-body integrals (with the signs of `BgIbp.gbg_identity_split`, the well product
   `Z·∇V₀` as its own integral) are combined into one integral, since each integrand is
   `h_Q² ×` (continuous) (`integrable_sq_mul_cont`);
2. pointwise, `bgOne_cell_pointwise` with `A = C_pop L♯` (`ballPopulationStep`),
   `cc = 1 + |c|` (`RlocalWell`: `|∇V₀(x)| ≤ Λ⟨x⟩ ≤ Λ(1 + |c| + R_x)`, `bracket_le`) bounds the
   integrand by `C A m_r (cc r^δ + K^{−ξ}) h_Q² ≤ C C_pop m_r (cc r^δ + K^{−ξ}) h_Q² L♯²`;
3. the window gives `cc ≤ (1 + C_T) J` (`abs_winRad_le`), and `∑_Q E[h_Q² L♯²] ≤ 4 E f²`
   (`BgZone.sum_hQ_Locc_le`).

`δ = min(1/2, (d − s)/4)` (so `δ < 1`, `δ ≤ d − u`), `C = 4 C₀ C_pop (1 + C_T)`, fixed after
`C_W` and `b₀`, before `N, P, V₀, w, f, j, W`.
-/

open MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.BgOne

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP RieszPoincare.Providers.WholeRmeso
open RieszPoincare.Providers.WholeRmesoDrift RieszPoincare.Providers.Rperturb
open RieszPoincare.Providers.BgIbp RieszPoincare.Providers.BgZone

/-- `−h S₁ − h S₂ + h S₃ + ½ h S₄ ≤ h R` from `−S₁ − S₂ + S₃ + ½S₄ ≤ R`, `h ≥ 0`. -/
lemma combine_le {h S1 S2 S3 S4 R : ℝ} (hh : 0 ≤ h) (hS : -S1 - S2 + S3 + 1 / 2 * S4 ≤ R) :
    -(h * S1) - h * S2 + h * S3 + 1 / 2 * (h * S4) ≤ h * R := by
  have := mul_le_mul_of_nonneg_left hS hh
  linarith [show h * (-S1 - S2 + S3 + 1 / 2 * S4) =
    -(h * S1) - h * S2 + h * S3 + 1 / 2 * (h * S4) by ring]

/-- **Lane (d)**: the one-body background terms of `cor:Rperturb#local-background-terms`. -/
theorem pBgOneBodyStep : PBgOneBodyStep := by
  intro n s Lam L α hn hs1 hs2 hLam hL a T ha ξ mexp hξ1 hξ2 CW hCW b₀ hb₀
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast; linarith
  have hs0 : 0 < s := by linarith
  have hξ0 : 0 < ξ := by linarith
  have hu0 : 0 < wholeU (n + 1) s := by unfold wholeU; linarith
  have hud : wholeU (n + 1) s < ((n + 1 : ℕ) : ℝ) := by unfold wholeU; linarith
  set δ : ℝ := min (1 / 2) ((((n + 1 : ℕ) : ℝ) - s) / 4) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδu : δ ≤ ((n + 1 : ℕ) : ℝ) - wholeU (n + 1) s := by
    have := min_le_right (1 / 2 : ℝ) ((((n + 1 : ℕ) : ℝ) - s) / 4)
    unfold wholeU; linarith
  obtain ⟨C0, hC0, hcell⟩ := bgOne_cell_pointwise n hn hu0 hud hδ0 hδ1 hδu hξ0 hξ2 hb₀.le hL
    hLam.le hCW
  obtain ⟨Cpop, hCpop, hpop⟩ := ballPopulationStep (n + 1) (wholeU (n + 1) s) hu0.le
  set CT : ℝ := |T| + Real.sqrt ((n + 1 : ℕ) : ℝ) + 1 + wholeU (n + 1) s / a with hCT
  have hCT0 : 0 ≤ CT := by
    have : 0 ≤ wholeU (n + 1) s / a := div_nonneg hu0.le ha.le
    positivity
  refine ⟨δ, hδ0, 4 * (C0 * Cpop * (1 + CT)), by positivity, ?_⟩
  intro N hN2 P hP V₀ w hV₀ hw f hf hfc j W hW
  have hN1 : 1 ≤ N := by omega
  set u := wholeU (n + 1) s with hu
  have hm0 : 0 ≤ mr N u j := mr_nonneg N u j
  have hr : 0 < side j := WholeRmeso.side_pos j
  have hρ0 : 0 ≤ side j ^ δ := Real.rpow_nonneg hr.le _
  have hK0 : 0 ≤ Kj mexp j ^ (-ξ) := Real.rpow_nonneg (pow_nonneg (JJ_pos j).le _) _
  have hJ1 : 1 ≤ JJ j := one_le_JJ j
  have hw1c : Continuous (fderiv ℝ w) := hw.1.continuous_fderiv (by simp)
  have hw2 : ContDiff ℝ 2 w := hw.1.of_le (by norm_cast)
  have hgV : Continuous (gradient V₀) :=
    PConfining.continuous_gradient_one (hV₀.1.of_le (by norm_cast))
  have hgw : Continuous (gradient w) :=
    PConfining.continuous_gradient_one (hw.1.of_le (by norm_cast))
  have hK' : 0 ≤ C0 * Cpop * (1 + CT) := by positivity
  -- one cell
  have hcellκ : ∀ κ ∈ cands (n + 1) u a T j,
      (-∫ X, hQ u a T j κ f X ^ 2 *
            ∑ i, fderiv ℝ w (ParticlePosition X i) (W κ (ParticlePosition X i)) ∂P -
          ∫ X, hQ u a T j κ f X ^ 2 *
            ∑ i, ⟪gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j (cellCenter j κ)) w
              (ParticlePosition X i), gradient V₀ (ParticlePosition X i)⟫ ∂P +
          ∫ X, hQ u a T j κ f X ^ 2 *
            ∑ i, ⟪gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j (cellCenter j κ)) w
              (ParticlePosition X i), gradient w (ParticlePosition X i)⟫ ∂P +
          1 / 2 * ∫ X, hQ u a T j κ f X ^ 2 *
            ∑ i, gAccel (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j (cellCenter j κ)) w
              (ParticlePosition X i) ∂P) ≤
        C0 * Cpop * (1 + CT) * (mr N u j * (JJ j * side j ^ δ + Kj mexp j ^ (-ξ))) *
          ∫ X, hQ u a T j κ f X ^ 2 * Locc u j X ^ 2 ∂P := by
    intro κ hκ
    have hκw : ‖cellCenter (d := n + 1) j κ‖ ≤ winRad (n + 1) u a T j := by
      have h := hκ
      unfold cands at h
      exact (Finset.mem_filter.1 h).2
    set c : OneParticle (n + 1) := cellCenter j κ with hc
    set cc : ℝ := 1 + ‖c‖ with hcc
    have hcc1 : 1 ≤ cc := by have := norm_nonneg c; linarith
    have hccJ : cc ≤ (1 + CT) * JJ j := by
      have h1 := abs_winRad_le (d := n + 1) u a T hu0.le ha j
      have h2 := le_abs_self (winRad (n + 1) u a T j)
      have h3 : 0 ≤ CT * JJ j := mul_nonneg hCT0 (JJ_pos j).le
      nlinarith
    set γ := bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c with hγdef
    have hγ1 : ContDiff ℝ 1 γ := (contDiff_bgGamma _ _ _ j _).of_le (by norm_cast)
    have hZc : Continuous (gField γ w) := (contDiff_gField hγ1 hw2).continuous
    have hh : Continuous (hQ u a T j κ f) := (contDiff_hQ hκ hf).continuous
    have hhc : HasCompactSupport (hQ u a T j κ f) := hasCompactSupport_hQ u a T j κ hfc
    have c1 : Continuous fun X : ParticleConfig (n + 1) N =>
        ∑ i, fderiv ℝ w (ParticlePosition X i) (W κ (ParticlePosition X i)) :=
      continuous_finsetSum _ fun i _ => (hw1c.comp (WholeRmeso.continuous_pos i)).clm_apply
        ((hW κ).1.continuous.comp (WholeRmeso.continuous_pos i))
    have c2 : Continuous fun X : ParticleConfig (n + 1) N =>
        ∑ i, ⟪gField γ w (ParticlePosition X i), gradient V₀ (ParticlePosition X i)⟫ :=
      continuous_finsetSum _ fun i _ => (hZc.comp (WholeRmeso.continuous_pos i)).inner
        (hgV.comp (WholeRmeso.continuous_pos i))
    have c3 : Continuous fun X : ParticleConfig (n + 1) N =>
        ∑ i, ⟪gField γ w (ParticlePosition X i), gradient w (ParticlePosition X i)⟫ :=
      continuous_finsetSum _ fun i _ => (hZc.comp (WholeRmeso.continuous_pos i)).inner
        (hgw.comp (WholeRmeso.continuous_pos i))
    have c4 : Continuous fun X : ParticleConfig (n + 1) N =>
        ∑ i, gAccel γ w (ParticlePosition X i) :=
      continuous_finsetSum _ fun i _ =>
        (continuous_gAccel hγ1 hw2).comp (WholeRmeso.continuous_pos i)
    have i1 := integrable_sq_mul_cont hP hh hhc c1
    have i2 := integrable_sq_mul_cont hP hh hhc c2
    have i3 := integrable_sq_mul_cont hP hh hhc c3
    have i4 := integrable_sq_mul_cont hP hh hhc c4
    have iL := integrable_sq_mul_Locc_sq hN1 hP hh hhc u j
    set B : ℝ := C0 * Cpop * mr N u j * (cc * side j ^ δ + Kj mexp j ^ (-ξ)) with hBdef
    have hB0 : 0 ≤ B := by positivity
    -- combine the four integrals
    have e : ∫ X, (-(hQ u a T j κ f X ^ 2 *
            ∑ i, fderiv ℝ w (ParticlePosition X i) (W κ (ParticlePosition X i))) -
          hQ u a T j κ f X ^ 2 *
            ∑ i, ⟪gField γ w (ParticlePosition X i), gradient V₀ (ParticlePosition X i)⟫ +
          hQ u a T j κ f X ^ 2 *
            ∑ i, ⟪gField γ w (ParticlePosition X i), gradient w (ParticlePosition X i)⟫ +
          1 / 2 * (hQ u a T j κ f X ^ 2 * ∑ i, gAccel γ w (ParticlePosition X i))) ∂P =
        -∫ X, hQ u a T j κ f X ^ 2 *
            ∑ i, fderiv ℝ w (ParticlePosition X i) (W κ (ParticlePosition X i)) ∂P -
          ∫ X, hQ u a T j κ f X ^ 2 *
            ∑ i, ⟪gField γ w (ParticlePosition X i), gradient V₀ (ParticlePosition X i)⟫ ∂P +
          ∫ X, hQ u a T j κ f X ^ 2 *
            ∑ i, ⟪gField γ w (ParticlePosition X i), gradient w (ParticlePosition X i)⟫ ∂P +
          1 / 2 * ∫ X, hQ u a T j κ f X ^ 2 * ∑ i, gAccel γ w (ParticlePosition X i) ∂P := by
      have j1 : Integrable (fun X => -(hQ u a T j κ f X ^ 2 *
          ∑ i, fderiv ℝ w (ParticlePosition X i) (W κ (ParticlePosition X i)))) P := i1.neg
      have j2 : Integrable (fun X => -(hQ u a T j κ f X ^ 2 *
            ∑ i, fderiv ℝ w (ParticlePosition X i) (W κ (ParticlePosition X i))) -
          hQ u a T j κ f X ^ 2 *
            ∑ i, ⟪gField γ w (ParticlePosition X i), gradient V₀ (ParticlePosition X i)⟫) P :=
        j1.sub i2
      have j3 : Integrable (fun X => -(hQ u a T j κ f X ^ 2 *
            ∑ i, fderiv ℝ w (ParticlePosition X i) (W κ (ParticlePosition X i))) -
          hQ u a T j κ f X ^ 2 *
            ∑ i, ⟪gField γ w (ParticlePosition X i), gradient V₀ (ParticlePosition X i)⟫ +
          hQ u a T j κ f X ^ 2 *
            ∑ i, ⟪gField γ w (ParticlePosition X i), gradient w (ParticlePosition X i)⟫) P :=
        j2.add i3
      have j4 : Integrable (fun X => 1 / 2 *
          (hQ u a T j κ f X ^ 2 * ∑ i, gAccel γ w (ParticlePosition X i))) P := i4.const_mul _
      rw [integral_add j3 j4, integral_add j2 i3, integral_sub j1 i2, integral_neg,
        integral_const_mul]
    rw [← e]
    -- pointwise bound
    have hpt : ∀ X : ParticleConfig (n + 1) N,
        -(hQ u a T j κ f X ^ 2 *
            ∑ i, fderiv ℝ w (ParticlePosition X i) (W κ (ParticlePosition X i))) -
          hQ u a T j κ f X ^ 2 *
            ∑ i, ⟪gField γ w (ParticlePosition X i), gradient V₀ (ParticlePosition X i)⟫ +
          hQ u a T j κ f X ^ 2 *
            ∑ i, ⟪gField γ w (ParticlePosition X i), gradient w (ParticlePosition X i)⟫ +
          1 / 2 * (hQ u a T j κ f X ^ 2 * ∑ i, gAccel γ w (ParticlePosition X i)) ≤
        B * (hQ u a T j κ f X ^ 2 * Locc u j X ^ 2) := by
      intro X
      have hL1 : 1 ≤ Locc u j X := WholeRmeso.one_le_Locc u j X
      have hA : 1 ≤ Cpop * Locc u j X := one_le_mul_of_one_le_of_one_le hCpop hL1
      have hVb : ∀ x, ‖gradient V₀ x‖ ≤ Lam * (cc + RX j c x) := fun x =>
        (hV₀.2.2 x).trans (mul_le_mul_of_nonneg_left
          (by have := bracket_le c x j; linarith) hLam.le)
      have hX := hcell mexp N j (Cpop * Locc u j X) cc c X V₀ w (W κ) hA (hpop N j X) hcc1
        hw.2.1 hVb (hW κ).2.1
      set S1 := ∑ i, fderiv ℝ w (ParticlePosition X i) (W κ (ParticlePosition X i))
      set S2 := ∑ i, ⟪gField γ w (ParticlePosition X i), gradient V₀ (ParticlePosition X i)⟫
      set S3 := ∑ i, ⟪gField γ w (ParticlePosition X i), gradient w (ParticlePosition X i)⟫
      set S4 := ∑ i, gAccel γ w (ParticlePosition X i)
      have hsum : -S1 - S2 + S3 + 1 / 2 * S4 ≤
          C0 * (Cpop * Locc u j X) * mr N u j * (cc * side j ^ δ + Kj mexp j ^ (-ξ)) := by
        linarith [neg_le_abs S1, neg_le_abs S2, le_abs_self S3, le_abs_self S4]
      have hLL : Locc u j X ≤ Locc u j X ^ 2 := by nlinarith
      have hBL : C0 * (Cpop * Locc u j X) * mr N u j * (cc * side j ^ δ + Kj mexp j ^ (-ξ)) ≤
          B * Locc u j X ^ 2 := by
        have : C0 * (Cpop * Locc u j X) * mr N u j * (cc * side j ^ δ + Kj mexp j ^ (-ξ)) =
            B * Locc u j X := by rw [hBdef]; ring
        rw [this]; exact mul_le_mul_of_nonneg_left hLL hB0
      have hh2 : 0 ≤ hQ u a T j κ f X ^ 2 := sq_nonneg _
      exact (combine_le hh2 (hsum.trans hBL)).trans_eq (by ring)
    calc ∫ X, (-(hQ u a T j κ f X ^ 2 *
            ∑ i, fderiv ℝ w (ParticlePosition X i) (W κ (ParticlePosition X i))) -
          hQ u a T j κ f X ^ 2 *
            ∑ i, ⟪gField γ w (ParticlePosition X i), gradient V₀ (ParticlePosition X i)⟫ +
          hQ u a T j κ f X ^ 2 *
            ∑ i, ⟪gField γ w (ParticlePosition X i), gradient w (ParticlePosition X i)⟫ +
          1 / 2 * (hQ u a T j κ f X ^ 2 * ∑ i, gAccel γ w (ParticlePosition X i))) ∂P
        ≤ ∫ X, B * (hQ u a T j κ f X ^ 2 * Locc u j X ^ 2) ∂P :=
          integral_mono (((i1.neg.sub i2).add i3).add (i4.const_mul _)) (iL.const_mul _) hpt
      _ = B * ∫ X, hQ u a T j κ f X ^ 2 * Locc u j X ^ 2 ∂P := integral_const_mul _ _
      _ ≤ C0 * Cpop * (1 + CT) * (mr N u j * (JJ j * side j ^ δ + Kj mexp j ^ (-ξ))) *
          ∫ X, hQ u a T j κ f X ^ 2 * Locc u j X ^ 2 ∂P := by
        refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun X => by positivity)
        have h1 : cc * side j ^ δ + Kj mexp j ^ (-ξ) ≤
            (1 + CT) * (JJ j * side j ^ δ + Kj mexp j ^ (-ξ)) := by
          have e1 := mul_le_mul_of_nonneg_right hccJ hρ0
          have e2 : Kj mexp j ^ (-ξ) ≤ (1 + CT) * Kj mexp j ^ (-ξ) :=
            le_mul_of_one_le_left hK0 (by linarith)
          have e3 : (1 + CT) * (JJ j * side j ^ δ + Kj mexp j ^ (-ξ)) =
              (1 + CT) * JJ j * side j ^ δ + (1 + CT) * Kj mexp j ^ (-ξ) := by ring
          rw [e3]
          exact add_le_add e1 e2
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C0 * Cpop * mr N u j)
        rw [hBdef]
        linarith [show C0 * Cpop * mr N u j * ((1 + CT) * (JJ j * side j ^ δ + Kj mexp j ^ (-ξ))) =
          C0 * Cpop * (1 + CT) * (mr N u j * (JJ j * side j ^ δ + Kj mexp j ^ (-ξ))) by ring]
  -- sum over the window
  have hL4 := sum_hQ_Locc_le hN1 (u := u) (a := a) (T := T) j hP hf hfc
  have hM : 0 ≤ C0 * Cpop * (1 + CT) * (mr N u j * (JJ j * side j ^ δ + Kj mexp j ^ (-ξ))) := by
    positivity
  calc _ ≤ ∑ κ ∈ cands (n + 1) u a T j,
        C0 * Cpop * (1 + CT) * (mr N u j * (JJ j * side j ^ δ + Kj mexp j ^ (-ξ))) *
          ∫ X, hQ u a T j κ f X ^ 2 * Locc u j X ^ 2 ∂P := Finset.sum_le_sum hcellκ
    _ = C0 * Cpop * (1 + CT) * (mr N u j * (JJ j * side j ^ δ + Kj mexp j ^ (-ξ))) *
          ∑ κ ∈ cands (n + 1) u a T j, ∫ X, hQ u a T j κ f X ^ 2 * Locc u j X ^ 2 ∂P := by
        rw [Finset.mul_sum]
    _ ≤ C0 * Cpop * (1 + CT) * (mr N u j * (JJ j * side j ^ δ + Kj mexp j ^ (-ξ))) *
          (4 * ∫ X, f X ^ 2 ∂P) := mul_le_mul_of_nonneg_left hL4 hM
    _ = _ := by ring

end RieszPoincare.Providers.BgOne
