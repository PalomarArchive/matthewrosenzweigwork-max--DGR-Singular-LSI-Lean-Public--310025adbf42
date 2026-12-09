module

public import Mathlib
public import UniformLSI.Lib.SmallStrength.Tsite

/-!
# The conditional covariance bound
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace UniformLSI.Lib.SmallStrength

open UniformLSI

noncomputable section

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_const_abs_le {g s : Torus d → ℝ} (hgs : ∀ u u', g u - g u' ≤ s u + s u') :
    ∃ c, ∀ u, |g u - c| ≤ s u := by
  have hbdd : BddAbove (Set.range fun u => g u - s u) := by
    refine ⟨g 0 + s 0, ?_⟩
    rintro _ ⟨u, rfl⟩
    have := hgs u 0; simp only; linarith
  refine ⟨⨆ u, (g u - s u), fun u => abs_le.mpr ⟨?_, ?_⟩⟩
  · have h1 : (⨆ u, (g u - s u)) ≤ g u + s u := ciSup_le fun u' => by have := hgs u' u; linarith
    linarith
  · have := le_ciSup hbdd u
    linarith

/-- constant in the conditional covariance bound -/
def CB (M : ℝ) (a c : ℝ) : ℝ := 2 * M * (c + (1 + 2 * (2 * M)) * a ^ 2)

omit [Fintype ι] in
theorem cond_cov {G : Data d ι} {M b D : ℝ} (hC : Cx G M b D) (z₀ x : Torus d)
    {H : (ι → Torus d) → ℝ} (hHm : Measurable H) {B : ℝ} (hB : ∀ Z, |H Z| ≤ B) {t : ℝ}
    (ht : 0 ≤ t) (hosc : Osc G (ww G.v D z₀) t H) {i : ι} (hi : i ∈ G.S) (Z : ι → Torus d) :
    |∫ u, Fs G x (Function.update Z i u) *
        (H (Function.update Z i u) - Esite G i H Z) * pd G i Z u ∂torusHaar d| ≤
      t * CB M (aH G.v) (convH G.v (x - z₀)) := by
  have hG := hC.good
  have hv := hG.toOk.vok
  have hD := hC.hD
  have hM0 : 0 ≤ M := (hG.q0 i 0).trans (hG.qM i 0)
  have ha0 := aH_nonneg hv
  set W := ww G.v D z₀ with hW
  have hWm : Measurable W := measurable_ww hv D z₀
  have hW0 : ∀ u, 0 ≤ W u := ww_nonneg hv D z₀
  have hW2 : ∀ u, W u ≤ 2 := ww_le_two hv hD z₀
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set A : Torus d → ℝ := fun u => Fs G x (Function.update Z i u) with hAdef
  set g : Torus d → ℝ := fun u => H (Function.update Z i u) with hgdef
  set E := Esite G i H Z with hE
  have hAm : Measurable A := measurable_update_slice (measurable_Fs hG.toOk x) i Z
  have hgm : Measurable g := measurable_update_slice hHm i Z
  have hA0 : ∀ u, 0 ≤ A u := fun u => Fs_nonneg G x _
  have hA1 : ∀ u, A u ≤ 1 := fun u => Fs_le_one hG.toOk x _
  have hAb : ∀ u, |A u| ≤ 1 := fun u => by rw [abs_of_nonneg (hA0 u)]; exact hA1 u
  have hgb : ∀ u, |g u| ≤ B := fun u => hB _
  have hEb : |E| ≤ B := abs_Esite_le hG hi hHm hB Z
  have hpdm := measurable_pd hG.toOk i Z
  have hpd0 := pd_nonneg hG hi Z
  have hpdL := pd_le hG hi Z
  have hpdi : ∫ u, pd G i Z u ∂torusHaar d = 1 := integral_pd hG hi Z
  have hgs : ∀ u u', g u - g u' ≤ t * W u + t * W u' := by
    intro u u'
    have := hosc (Function.update Z i u') i hi u
    rw [Function.update_idem, Function.update_self] at this
    have := (abs_le.mp this).2
    simp only [hgdef]
    linarith
  obtain ⟨c₀, hc₀⟩ := exists_const_abs_le hgs
  set EF := ∫ u, A u * pd G i Z u ∂torusHaar d with hEF
  set Eh := ∫ u, hFun G.v (x - u) * pd G i Z u ∂torusHaar d with hEh
  have hhm : Measurable fun u => hFun G.v (x - u) :=
    (measurable_hFun hv).comp (measurable_const.sub measurable_id)
  have hhb : ∀ u, |hFun G.v (x - u)| ≤ 1 := fun u => abs_hFun_le hv _
  have hh0 : ∀ u, 0 ≤ hFun G.v (x - u) := fun u => hFun_nonneg hv _
  have hAi : Integrable (fun u => A u * pd G i Z u) (torusHaar d) :=
    integrable_mul_pd hG hi hAm hAb Z
  have hEF0 : 0 ≤ EF := integral_nonneg fun u => mul_nonneg (hA0 u) (hpd0 u)
  have hEF1 : EF ≤ 1 := by
    rw [← hpdi]
    refine integral_mono hAi (integrable_pd hG hi Z) fun u => ?_
    calc A u * pd G i Z u ≤ 1 * pd G i Z u := mul_le_mul_of_nonneg_right (hA1 u) (hpd0 u)
      _ = pd G i Z u := one_mul _
  have hEh0 : 0 ≤ Eh := integral_nonneg fun u => mul_nonneg (hh0 u) (hpd0 u)
  have hAc : ∀ u, |A u - EF| ≤ hFun G.v (x - u) + Eh := by
    intro u
    have hint1 : Integrable (fun u' => (A u - A u') * pd G i Z u') (torusHaar d) :=
      integrable_mul_pd hG hi (A := fun u' => A u - A u') (measurable_const.sub hAm) (B := 2)
        (fun u' => by
          rw [abs_le]; constructor <;> linarith [hA0 u, hA1 u, hA0 u', hA1 u']) Z
    have hint2 : Integrable (fun u' => (hFun G.v (x - u) + hFun G.v (x - u')) * pd G i Z u')
        (torusHaar d) :=
      integrable_mul_pd hG hi (A := fun u' => hFun G.v (x - u) + hFun G.v (x - u'))
        (measurable_const.add hhm) (B := 2) (fun u' => by
          rw [abs_of_nonneg (add_nonneg (hh0 u) (hh0 u'))]
          linarith [hFun_le_one G.v (x - u), hFun_le_one G.v (x - u')]) Z
    have e1 : A u - EF = ∫ u', (A u - A u') * pd G i Z u' ∂torusHaar d := by
      have : (fun u' => (A u - A u') * pd G i Z u') =
          fun u' => A u * pd G i Z u' - A u' * pd G i Z u' := by funext u'; ring
      rw [this, integral_sub ((integrable_pd hG hi Z).const_mul _) hAi, integral_const_mul, hpdi,
        mul_one]
    rw [e1]
    calc |∫ u', (A u - A u') * pd G i Z u' ∂torusHaar d|
        ≤ ∫ u', |(A u - A u') * pd G i Z u'| ∂torusHaar d := abs_integral_le_integral_abs
      _ ≤ ∫ u', (hFun G.v (x - u) + hFun G.v (x - u')) * pd G i Z u' ∂torusHaar d := by
          refine integral_mono hint1.abs hint2 fun u' => ?_
          rw [abs_mul, abs_of_nonneg (hpd0 u')]
          refine mul_le_mul_of_nonneg_right ?_ (hpd0 u')
          have := Fs_update_diff hG.toOk x hi (Function.update Z i u') u
          rw [Function.update_idem, Function.update_self] at this
          have e : A u - A u' = Fs G x (Function.update Z i u) - Fs G x (Function.update Z i u') := rfl
          rw [e]
          linarith
      _ = hFun G.v (x - u) + Eh := by
          have : (fun u' => (hFun G.v (x - u) + hFun G.v (x - u')) * pd G i Z u') =
              fun u' => hFun G.v (x - u) * pd G i Z u' + hFun G.v (x - u') * pd G i Z u' := by
            funext u'; ring
          rw [this, integral_add ((integrable_pd hG hi Z).const_mul _)
            (integrable_mul_pd hG hi hhm hhb Z), integral_const_mul, hpdi, mul_one]
  -- identity
  have hid : ∫ u, A u * (g u - E) * pd G i Z u ∂torusHaar d =
      ∫ u, (A u - EF) * (g u - c₀) * pd G i Z u ∂torusHaar d := by
    have hgi : ∫ u, g u * pd G i Z u ∂torusHaar d = E := rfl
    have i1 : Integrable (fun u => A u * pd G i Z u) (torusHaar d) := hAi
    have i2 : Integrable (fun u => g u * pd G i Z u) (torusHaar d) :=
      integrable_mul_pd hG hi hgm hgb Z
    have i3 := integrable_pd hG hi Z
    have i4 : Integrable (fun u => A u * (g u - E) * pd G i Z u) (torusHaar d) :=
      integrable_mul_pd hG hi (A := fun u => A u * (g u - E)) (B := B + |E|)
        (hAm.mul (hgm.sub measurable_const)) (fun u => by
          rw [abs_mul]
          calc |A u| * |g u - E| ≤ 1 * (B + |E|) :=
                mul_le_mul (hAb u) ((abs_sub _ _).trans (add_le_add (hgb u) le_rfl)) (abs_nonneg _)
                  zero_le_one
            _ = B + |E| := one_mul _) Z
    have j1 : Integrable (fun u => E * (A u * pd G i Z u)) (torusHaar d) := i1.const_mul E
    have j2 : Integrable (fun u => c₀ * (A u * pd G i Z u)) (torusHaar d) := i1.const_mul c₀
    have j3 : Integrable (fun u => EF * (g u * pd G i Z u)) (torusHaar d) := i2.const_mul EF
    have j4 : Integrable (fun u => EF * c₀ * pd G i Z u) (torusHaar d) := i3.const_mul _
    have j12 : Integrable (fun u => E * (A u * pd G i Z u) - c₀ * (A u * pd G i Z u))
        (torusHaar d) := j1.sub j2
    have j123 : Integrable (fun u => E * (A u * pd G i Z u) - c₀ * (A u * pd G i Z u) -
        EF * (g u * pd G i Z u)) (torusHaar d) := j12.sub j3
    have i5 : Integrable (fun u => E * (A u * pd G i Z u) - c₀ * (A u * pd G i Z u) -
        EF * (g u * pd G i Z u) + EF * c₀ * pd G i Z u) (torusHaar d) := j123.add j4
    have hpt : ∀ u, (A u - EF) * (g u - c₀) * pd G i Z u =
        A u * (g u - E) * pd G i Z u +
          (E * (A u * pd G i Z u) - c₀ * (A u * pd G i Z u) - EF * (g u * pd G i Z u) +
            EF * c₀ * pd G i Z u) := fun u => by ring
    simp only [hpt]
    rw [integral_add i4 i5, integral_add j123 j4, integral_sub j12 j3, integral_sub j1 j2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, hpdi, hgi]
    rw [← hEF]; ring
  rw [show (fun u => Fs G x (Function.update Z i u) * (H (Function.update Z i u) - Esite G i H Z) *
      pd G i Z u) = fun u => A u * (g u - E) * pd G i Z u from rfl, hid]
  -- bound
  have hW' : ∀ c, ∫ u, W u * hFun G.v (u - c) ∂torusHaar d = convH G.v (c - z₀) + aH G.v ^ 2 :=
    fun c => integral_ww_mul_hFun hv hD hC.conv z₀ c
  have hhx : ∀ u, hFun G.v (x - u) = hFun G.v (u - x) := fun u => by
    rw [← hFun_even hv, neg_sub]
  have hhm' : Measurable fun u => hFun G.v (u - x) :=
    (measurable_hFun hv).comp (measurable_id.sub measurable_const)
  have hWh' : Integrable (fun u => W u * hFun G.v (u - x)) (torusHaar d) := by
    refine integrable_of_bdd (hWm.mul hhm') 2 fun u => ?_
    rw [abs_mul, abs_of_nonneg (hW0 u), abs_of_nonneg (hFun_nonneg hv _)]
    calc W u * hFun G.v (u - x) ≤ 2 * 1 :=
          mul_le_mul (hW2 u) (hFun_le_one _ _) (hFun_nonneg hv _) (by norm_num)
      _ = 2 := by norm_num
  have hhW : Integrable (fun u => hFun G.v (x - u) * W u * pd G i Z u) (torusHaar d) :=
    integrable_mul_pd hG hi (A := fun u => hFun G.v (x - u) * W u) (B := 2) (hhm.mul hWm)
      (fun u => by
        rw [abs_mul, abs_of_nonneg (hh0 u), abs_of_nonneg (hW0 u)]
        calc hFun G.v (x - u) * W u ≤ 1 * 2 :=
              mul_le_mul (hFun_le_one _ _) (hW2 u) (hW0 u) zero_le_one
          _ = 2 := by norm_num) Z
  have hWp : Integrable (fun u => W u * pd G i Z u) (torusHaar d) :=
    integrable_mul_pd hG hi (A := W) (B := 2) hWm (fun u => by
      rw [abs_of_nonneg (hW0 u)]; exact hW2 u) Z
  have J1 : ∫ u, hFun G.v (x - u) * W u * pd G i Z u ∂torusHaar d ≤
      2 * M * (convH G.v (x - z₀) + aH G.v ^ 2) := by
    calc ∫ u, hFun G.v (x - u) * W u * pd G i Z u ∂torusHaar d
        ≤ ∫ u, 2 * M * (W u * hFun G.v (u - x)) ∂torusHaar d := by
          refine integral_mono hhW (hWh'.const_mul _) fun u => ?_
          have := mul_le_mul_of_nonneg_left (hpdL u) (mul_nonneg (hh0 u) (hW0 u))
          rw [hhx u] at this ⊢
          calc hFun G.v (u - x) * W u * pd G i Z u ≤ hFun G.v (u - x) * W u * (2 * M) := this
            _ = 2 * M * (W u * hFun G.v (u - x)) := by ring
      _ = 2 * M * (convH G.v (x - z₀) + aH G.v ^ 2) := by
          rw [integral_const_mul, hW' x]
  have J2 : Eh ≤ 2 * M * aH G.v := by
    calc Eh ≤ ∫ u, 2 * M * hFun G.v (u - x) ∂torusHaar d := by
          refine integral_mono (integrable_mul_pd hG hi hhm hhb Z)
            ((integrable_hFun_sub hv x).const_mul _) fun u => ?_
          rw [hhx u]
          calc hFun G.v (u - x) * pd G i Z u ≤ hFun G.v (u - x) * (2 * M) :=
                mul_le_mul_of_nonneg_left (hpdL u) (hFun_nonneg hv _)
            _ = 2 * M * hFun G.v (u - x) := by ring
      _ = 2 * M * aH G.v := by rw [integral_const_mul, integral_hFun_sub]
  have J3 : ∫ u, W u * pd G i Z u ∂torusHaar d ≤ 4 * M * aH G.v := by
    calc ∫ u, W u * pd G i Z u ∂torusHaar d ≤ ∫ u, W u * (2 * M) ∂torusHaar d :=
          integral_mono hWp ((integrable_ww hv hD z₀).mul_const _) fun u =>
            mul_le_mul_of_nonneg_left (hpdL u) (hW0 u)
      _ = 4 * M * aH G.v := by
          rw [integral_mul_const, hW, integral_ww hv hD hC.conv z₀]; ring
  have J1' : 0 ≤ ∫ u, hFun G.v (x - u) * W u * pd G i Z u ∂torusHaar d :=
    integral_nonneg fun u => mul_nonneg (mul_nonneg (hh0 u) (hW0 u)) (hpd0 u)
  have J3' : 0 ≤ ∫ u, W u * pd G i Z u ∂torusHaar d :=
    integral_nonneg fun u => mul_nonneg (hW0 u) (hpd0 u)
  have hLHS : Integrable (fun u => (A u - EF) * (g u - c₀) * pd G i Z u) (torusHaar d) :=
    integrable_mul_pd hG hi (A := fun u => (A u - EF) * (g u - c₀)) (B := 1 * (t * 2))
      ((hAm.sub measurable_const).mul (hgm.sub measurable_const)) (fun u => by
        rw [abs_mul]
        have h1 : |A u - EF| ≤ 1 := abs_le.mpr ⟨by linarith [hA0 u], by linarith [hA1 u]⟩
        have h2 : |g u - c₀| ≤ t * 2 := (hc₀ u).trans (mul_le_mul_of_nonneg_left (hW2 u) ht)
        exact mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) Z
  have hR1 : Integrable (fun u => t * (hFun G.v (x - u) * W u * pd G i Z u)) (torusHaar d) :=
    hhW.const_mul t
  have hR2 : Integrable (fun u => t * (Eh * (W u * pd G i Z u))) (torusHaar d) :=
    (hWp.const_mul Eh).const_mul t
  calc |∫ u, (A u - EF) * (g u - c₀) * pd G i Z u ∂torusHaar d|
      ≤ ∫ u, |(A u - EF) * (g u - c₀) * pd G i Z u| ∂torusHaar d := abs_integral_le_integral_abs
    _ ≤ ∫ u, (t * (hFun G.v (x - u) * W u * pd G i Z u) + t * (Eh * (W u * pd G i Z u)))
          ∂torusHaar d := by
        refine integral_mono hLHS.abs (hR1.add hR2) fun u => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hpd0 u)]
        have h1 := hAc u
        have h3 : |g u - c₀| ≤ t * W u := hc₀ u
        have : |A u - EF| * |g u - c₀| ≤ (hFun G.v (x - u) + Eh) * (t * W u) :=
          mul_le_mul h1 h3 (abs_nonneg _) (add_nonneg (hh0 u) hEh0)
        nlinarith [hpd0 u]
    _ = t * ∫ u, hFun G.v (x - u) * W u * pd G i Z u ∂torusHaar d +
          t * (Eh * ∫ u, W u * pd G i Z u ∂torusHaar d) := by
        rw [integral_add hR1 hR2, integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ t * CB M (aH G.v) (convH G.v (x - z₀)) := by
        unfold CB
        have k1 : Eh * ∫ u, W u * pd G i Z u ∂torusHaar d ≤ (2 * M * aH G.v) * (4 * M * aH G.v) :=
          mul_le_mul J2 J3 J3' (by positivity)
        have : t * ∫ u, hFun G.v (x - u) * W u * pd G i Z u ∂torusHaar d +
            t * (Eh * ∫ u, W u * pd G i Z u ∂torusHaar d) ≤
            t * (2 * M * (convH G.v (x - z₀) + aH G.v ^ 2) + (2 * M * aH G.v) * (4 * M * aH G.v)) := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (add_le_add J1 k1) ht
        refine this.trans (le_of_eq ?_)
        ring

end

end UniformLSI.Lib.SmallStrength
