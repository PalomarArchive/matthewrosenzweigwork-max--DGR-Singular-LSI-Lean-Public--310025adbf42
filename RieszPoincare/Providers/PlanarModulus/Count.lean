module

public import RieszPoincare.Providers.PlanarModulus.Pointwise
public import RieszPoincare.Providers.PlanarModulus.Regularity
public import RieszPoincare.Providers.PlanarMain.Interfaces
public import RieszPoincare.Providers.PlanarMain.Bins
public import RieszPoincare.Providers.Mollify.Torus
public import RieszPoincare.Providers.TorusIBP.Corollaries

@[expose] public section

/-!
# `th:planar#modulus-count`: `CountModulusStmt` from the shared IBP infrastructure

**Shared-infrastructure interface** `LineIBPStmt` (NOT proved here; to be supplied by the
counting-infrastructure provider): the Fubini split of `Configuration d N` along the coordinate
`(i, k)` together with the one-dimensional absolutely continuous integration by parts against the
`f²`-weighted Gibbs density (`lm:count#ibp-justification`, `th:planar#modulus-ibp`). Precisely,
for the canonical law `P = P^q_{N,β}` of the periodic Riesz kernel (`2 ≤ d`, `0 < s < 1`, `a > 0`,
`β ≥ 0`, measurable `q` with `q₋ ≤ q ≤ q₊` everywhere and `∫ q = 1`), a coordinate `(i,k)`, a
bounded measurable `W` that is absolutely continuous along every line `t ↦ X[i,k := t]` with
measurable density `DW` (`W(X[t]) - W(X[0]) = ∫₀ᵗ DW(X[u]) du` on `[0,1]`, with a uniform per-line
`L¹` bound), and `f` in the smooth core:

  `∫ f² (DW - W β ∂_{t_i} H_N)/q(x_i) dP = -2 ∫ f (W/q(x_i)) ∂_{(i,k)} f dP`,

the left integrand being `P`-integrable. Here `∂_{t_i} H_N = partialEnergy` is the derivative of
`t ↦ H_N(X[i,k := t])` at `t_i`. (Mathematically: on each line the density is
`q(x_i) · E(t) · (rest)` with `E = e^{-β H_N}` of class `C¹` across collisions; the factor
`q(x_i)` cancels against `1/q(x_i)`, `(W E)' = DW E - W β H_N' E` a.e., and the boundary terms
vanish by periodicity.)

**Main result** `countModulus_of_common : LineIBPStmt → CountModulusStmt` (App. B.4, L5423–L5433):
`q₊⁻¹ J^{1-η} E[f² (n_* - η⁻¹)_+] ≤ C N + (4/q₋) √(N 𝓔(f))`, i.e. `eq:rough-count` with
`C_count = q₊ max(C, 4/q₋)`.
-/

set_option autoImplicit false

open Finset MeasureTheory Set Filter
open RieszPoincare.Providers.Planar
open RieszPoincareDraft (torusProj)
open scoped ContDiff

namespace RieszPoincare.Providers.PlanarModulus

/-- **Shared-infrastructure interface** (Fubini along `(i,k)` + 1-D AC integration by parts
against `f²·` Gibbs density); see the module docstring. -/
def LineIBPStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a : ℝ) (_hs : 0 < s) (_hs1 : s < 1) (_ha : 0 < a)
    (N : ℕ) (β : ℝ) (_hβ : 0 ≤ β)
    (q : UnitAddTorus (Fin d) → ℝ) (_hqm : Measurable q) (qlo qhi : ℝ) (_hqlo : 0 < qlo)
    (_hq : ∀ x, qlo ≤ q x ∧ q x ≤ qhi) (_hq1 : ∫ x, q x = 1)
    (k : Fin d) (i : Fin N) (W DW : Configuration d N → ℝ)
    (_hWm : Measurable W) (_hDWm : Measurable DW) (M K : ℝ) (_hWb : ∀ X, |W X| ≤ M)
    (_hDWline : ∀ X, IntervalIntegrable (fun u => DW (lineCfg X i k u)) volume 0 1 ∧
      ∫ u in (0 : ℝ)..1, |DW (lineCfg X i k u)| ≤ K)
    (_hAC : ∀ X, ∀ t ∈ Icc (0 : ℝ) 1,
      W (lineCfg X i k t) - W (lineCfg X i k 0) = ∫ u in (0 : ℝ)..t, DW (lineCfg X i k u))
    (f : Configuration d N → ℝ) (_hf : f ∈ SmoothCore d N),
    Integrable (fun X => f X ^ 2 *
        ((DW X - W X * β * partialEnergy (RieszKernel d s a 0) X i k) / q (X i)))
      (CanonicalLaw (N := N) (RieszKernel d s a 0) q β) ∧
    ∫ X, f X ^ 2 * ((DW X - W X * β * partialEnergy (RieszKernel d s a 0) X i k) / q (X i))
        ∂(CanonicalLaw (N := N) (RieszKernel d s a 0) q β) =
      -2 * ∫ X, f X * (W X / q (X i)) * CoordinateGradient f X (i, k)
        ∂(CanonicalLaw (N := N) (RieszKernel d s a 0) q β)

section Aux
variable {d N : ℕ}

lemma gradComp_measurable_bounded {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N)
    (p : Fin N × Fin d) :
    Measurable (fun X => CoordinateGradient f X p) ∧
      ∃ C, ∀ X, |CoordinateGradient f X p| ≤ C := by
  set F := fun y => f (ConfigurationLift d N y)
  have hF : ContDiff ℝ ∞ F := hf
  have hc : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  set G : EuclideanSpace ℝ (Fin N × Fin d) → ℝ := fun y =>
    fderiv ℝ F y (EuclideanSpace.single p 1)
  have hG : Continuous G :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single p (1 : ℝ))).continuous.comp hc
  exact Mollify.configRep_comp_bounded hG

lemma abs_gradComp_le (f : Configuration d N → ℝ) (X : Configuration d N) (p : Fin N × Fin d) :
    |CoordinateGradient f X p| ≤ ‖CoordinateGradient f X‖ := by
  have := PiLp.norm_apply_le (CoordinateGradient f X) p
  simpa [Real.norm_eq_abs] using this

lemma sum_sq_gradComp_le (f : Configuration d N → ℝ) (X : Configuration d N) (k : Fin d) :
    ∑ i, (CoordinateGradient f X (i, k)) ^ 2 ≤ ‖CoordinateGradient f X‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  have := Finset.single_le_sum (f := fun m => ‖CoordinateGradient f X (i, m)‖ ^ 2)
    (fun m _ => sq_nonneg _) (Finset.mem_univ k)
  simpa [Real.norm_eq_abs, sq_abs] using this

/-- Pointwise Cauchy–Schwarz: `|∑_i V_i ∂_{(i,k)} f| ≤ Vmax √N ‖∇f‖`. -/
lemma abs_sum_vel_grad_le (f : Configuration d N → ℝ) (X : Configuration d N) (k : Fin d)
    (V : Fin N → ℝ) {Vmax : ℝ} (hVmax : 0 ≤ Vmax) (hV : ∀ i, |V i| ≤ Vmax) :
    |∑ i, V i * CoordinateGradient f X (i, k)| ≤
      Vmax * (Real.sqrt N * ‖CoordinateGradient f X‖) := by
  set G : Fin N → ℝ := fun i => CoordinateGradient f X (i, k)
  have hS : ∑ i, |G i| ≤ Real.sqrt N * ‖CoordinateGradient f X‖ := by
    have h1 : (∑ i, |G i|) ^ 2 ≤ N * ∑ i, |G i| ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := fun i => |G i|)
      simpa using this
    have h2 : ∑ i, |G i| ^ 2 ≤ ‖CoordinateGradient f X‖ ^ 2 := by
      simpa [G, sq_abs] using sum_sq_gradComp_le f X k
    have h3 : (∑ i, |G i|) ^ 2 ≤ (Real.sqrt N * ‖CoordinateGradient f X‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun i _ => abs_nonneg _)
      (by positivity) (by norm_num)).1 h3
  calc |∑ i, V i * G i| ≤ ∑ i, |V i * G i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, Vmax * |G i| := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hV i) (abs_nonneg _)
    _ = Vmax * ∑ i, |G i| := (Finset.mul_sum _ _ _).symm
    _ ≤ Vmax * (Real.sqrt N * ‖CoordinateGradient f X‖) := mul_le_mul_of_nonneg_left hS hVmax

/-- `∫ |f| ‖∇f‖ ≤ √(∫ ‖∇f‖²)` when `∫ f² = 1` (AM–GM with an optimized weight). -/
lemma integral_abs_mul_grad_le {P : Measure (Configuration d N)} {f g : Configuration d N → ℝ}
    (hg0 : ∀ X, 0 ≤ g X)
    (hi1 : Integrable (fun X => |f X| * g X) P) (hi2 : Integrable (fun X => f X ^ 2) P)
    (hi3 : Integrable (fun X => g X ^ 2) P) (hf1 : ∫ X, f X ^ 2 ∂P = 1) :
    ∫ X, |f X| * g X ∂P ≤ Real.sqrt (∫ X, g X ^ 2 ∂P) := by
  set E := ∫ X, g X ^ 2 ∂P
  have hE0 : 0 ≤ E := integral_nonneg fun X => sq_nonneg _
  have hamgm : ∀ lam : ℝ, 0 < lam → ∫ X, |f X| * g X ∂P ≤ (lam + E / lam) / 2 := by
    intro lam hlam
    have hpt : ∀ X, |f X| * g X ≤ (lam * f X ^ 2 + g X ^ 2 / lam) / 2 := by
      intro X
      have : 0 ≤ (lam * |f X| - g X) ^ 2 / lam := div_nonneg (sq_nonneg _) hlam.le
      have e : (lam * f X ^ 2 + g X ^ 2 / lam) / 2 - |f X| * g X =
          (lam * |f X| - g X) ^ 2 / lam / 2 := by
        field_simp; rw [← sq_abs (f X)]; ring
      linarith
    calc ∫ X, |f X| * g X ∂P ≤ ∫ X, (lam * f X ^ 2 + g X ^ 2 / lam) / 2 ∂P :=
          integral_mono hi1 (((hi2.const_mul lam).add (hi3.div_const lam)).div_const 2) hpt
      _ = (lam + E / lam) / 2 := by
          rw [integral_div, integral_add (hi2.const_mul lam) (hi3.div_const lam),
            integral_const_mul, integral_div, hf1, mul_one]
  rcases hE0.lt_or_eq with hE | hE
  · have hs := Real.sqrt_pos.2 hE
    have h := hamgm _ hs
    have e : E / Real.sqrt E = Real.sqrt E := by
      rw [div_eq_iff hs.ne']; exact (Real.mul_self_sqrt hE0).symm
    rw [e, add_self_div_two] at h
    exact h
  · rw [← hE, Real.sqrt_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := hamgm (2 * ε) (by positivity)
    rw [← hE, zero_div, add_zero] at this
    linarith

end Aux

/-- **`th:planar#modulus-count`**: `CountModulusStmt` from the shared IBP interface. -/
theorem countModulus_of_common (hIBP : LineIBPStmt) : PlanarMain.CountModulusStmt := by
  intro d hd s a B qlo qhi hs hs1 ha hqlo w hw0 hwm hwi η hη hη1
  set k : Fin d := ⟨0, by omega⟩ with hk
  have hsd : s < (d : ℝ) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  haveI := TorusKernel.torus_volume_isProbability d
  by_cases hqq : qlo ≤ qhi
  swap
  · refine ⟨0, le_rfl, ?_⟩
    intro N _ β _ _ q _ _ hae _
    exfalso
    haveI : (ae (volume : Measure (UnitAddTorus (Fin d)))).NeBot :=
      ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
    obtain ⟨x, hx⟩ := hae.exists
    exact hqq (hx.1.trans hx.2)
  obtain ⟨r₀, K₀, C₀, hr₀, hK₀, hint, hm, hC₀, hpt⟩ :=
    modulus_interaction hd hs hs1 ha k hw0 hwm hwi hqlo hqq (le_max_right B 0)
  have hqhi : 0 < qhi := hqlo.trans_le hqq
  set Cc : ℝ := qhi * max C₀ (4 / qlo) with hCc
  refine ⟨Cc, by positivity, ?_⟩
  intro N hN β hβ hβB q hqm hq1 hae hmod
  have hq := bounds_everywhere hs hw0 hwm hwi hqlo hae hmod
  set P := CanonicalLaw (N := N) (RieszKernel d s a 0) q β with hPdef
  haveI hPprob : IsProbabilityMeasure P :=
    Misc.canonicalLaw_isProbability hd hs.le hsd ha hβ q (fun x => (hqlo.trans_le (hq x).1).le)
      (by rw [hq1]; norm_num)
  intro J hJ f hf hf1
  haveI : NeZero J := ⟨by omega⟩
  set lam : ℝ := η * Real.log J with hlam
  set Φ := PhiFun s w r₀ K₀
  set φ := phiDer s w r₀ K₀
  have hm0 : 0 ≤ mZero s w r₀ K₀ := mZero_nonneg hs hw0 hwm (r₀ := r₀) hK₀
  have hΦper : Function.Periodic Φ 1 := Phi_periodic hs hw0 hwm hint
  have hφper : Function.Periodic φ 1 := phiDer_periodic
  have hΦb : ∀ x, |Φ x| ≤ 1 := abs_Phi_le_one hs hw0 hwm hint hK₀ hm
  have hCφ : ∀ c : ℝ, ∫ u in (0 : ℝ)..1, |φ (u - c)| ≤ 2 * mZero s w r₀ K₀ := by
    intro c
    rw [intervalIntegral.integral_comp_sub_right (fun x => |φ x|),
      show (1 : ℝ) - c = 0 - c + 1 by ring]
    exact integral_abs_phiDer_le hs hw0 hwm hint hK₀ (0 - c)
  set g := RieszKernel d s a 0
  -- the per-coordinate IBP from the shared interface
  have hibp : ∀ i : Fin N,
      Integrable (fun X => f X ^ 2 * ((modDW J lam φ k X i -
        modW J lam Φ k X i * β * partialEnergy g X i k) / q (X i))) P ∧
      ∫ X, f X ^ 2 * ((modDW J lam φ k X i - modW J lam Φ k X i * β *
          partialEnergy g X i k) / q (X i)) ∂P =
        -2 * ∫ X, f X * (modW J lam Φ k X i / q (X i)) * CoordinateGradient f X (i, k) ∂P :=
    fun i => hIBP d hd s a hs hs1 ha N β hβ q hqm qlo qhi hqlo hq hq1 k i
      (fun X => modW J lam Φ k X i) (fun X => modDW J lam φ k X i)
      (measurable_modW J lam k (continuous_Phi hs hw0 hwm hint).measurable i)
      (measurable_modDW J lam k (measurable_phiDer hs hw0 hwm) i) 2
      ((J + 1) + 2 * mZero s w r₀ K₀) (fun X => abs_modW_le J lam k hΦb X i)
      (fun X => modDW_line_integrable J lam k hφper (intervalIntegrable_phiDer hs hw0 hwm hint)
        hCφ X i)
      (fun X t ht => modW_line_sub J lam k hΦper hφper (Phi_sub hs hw0 hwm hint)
        (intervalIntegrable_phiDer hs hw0 hwm hint) X i ht.1 ht.2)
      f hf
  -- boundedness of `f` and `∇f`
  obtain ⟨hfm, Cf, hCf⟩ := Mollify.smoothCore_bounded hf
  obtain ⟨hgm, Cg, hCg⟩ := Mollify.coordinateGradient_sq_bounded hf
  have hgradm : Measurable fun X => ‖CoordinateGradient f X‖ := by
    have h := gradComp_measurable_bounded hf
    have : (fun X => ‖CoordinateGradient f X‖) =
        fun X => Real.sqrt (‖CoordinateGradient f X‖ ^ 2) := by
      funext X; rw [Real.sqrt_sq (norm_nonneg _)]
    rw [this]; exact hgm.sqrt
  have hgradb : ∀ X, ‖CoordinateGradient f X‖ ≤ Real.sqrt (max Cg 0) := by
    intro X
    rw [← Real.sqrt_sq (norm_nonneg (CoordinateGradient f X))]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans ((hCg X).trans (le_max_left _ _)))
  have hbdd : ∀ {F : Configuration d N → ℝ} (C : ℝ), Measurable F → (∀ X, |F X| ≤ C) →
      Integrable F P := fun C hFm hFb =>
    Integrable.mono' (integrable_const C) hFm.aestronglyMeasurable
      (ae_of_all _ fun X => by rw [Real.norm_eq_abs]; exact hFb X)
  have hf2 : Integrable (fun X => f X ^ 2) P :=
    hbdd (Cf ^ 2) (hfm.pow_const 2) fun X => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hCf X) 2
  have hg2 : Integrable (fun X => ‖CoordinateGradient f X‖ ^ 2) P :=
    hbdd Cg hgm hCg
  -- velocities
  set V : Fin N → Configuration d N → ℝ := fun i X => modW J lam Φ k X i / q (X i)
  have hVb : ∀ i X, |V i X| ≤ 2 / qlo := by
    intro i X
    have hQ := hq (X i)
    have hQ0 : 0 < q (X i) := hqlo.trans_le hQ.1
    simp only [V, abs_div, abs_of_pos hQ0]
    calc |modW J lam Φ k X i| / q (X i) ≤ 2 / q (X i) :=
          div_le_div_of_nonneg_right (abs_modW_le J lam k hΦb X i) hQ0.le
      _ ≤ 2 / qlo := div_le_div_of_nonneg_left (by norm_num) hqlo hQ.1
  have hVm : ∀ i, Measurable (V i) := fun i =>
    (measurable_modW J lam k (continuous_Phi hs hw0 hwm hint).measurable i).div
      (hqm.comp (measurable_pi_apply i))
  have hterm : ∀ i, Integrable (fun X => f X * V i X * CoordinateGradient f X (i, k)) P := by
    intro i
    obtain ⟨hGm, CG, hCG⟩ := gradComp_measurable_bounded hf (i, k)
    refine hbdd (Cf * (2 / qlo) * CG) ((hfm.mul (hVm i)).mul hGm) fun X => ?_
    rw [abs_mul, abs_mul]
    have hCf0 : 0 ≤ Cf := (abs_nonneg _).trans (hCf X)
    exact mul_le_mul (mul_le_mul (hCf X) (hVb i X) (abs_nonneg _) hCf0) (hCG X)
      (abs_nonneg _) (mul_nonneg hCf0 (by positivity))
  -- the identity `∫ f² S = -2 ∫ f ∑ V_i ∂_i f`
  set S : Configuration d N → ℝ := fun X => ∑ i, (modDW J lam φ k X i -
    modW J lam Φ k X i * β * partialEnergy g X i k) / q (X i)
  have hS : ∫ X, f X ^ 2 * S X ∂P =
      -2 * ∫ X, f X * ∑ i, V i X * CoordinateGradient f X (i, k) ∂P := by
    have e1 : (fun X => f X ^ 2 * S X) = fun X => ∑ i, f X ^ 2 *
        ((modDW J lam φ k X i - modW J lam Φ k X i * β * partialEnergy g X i k) / q (X i)) := by
      funext X; simp only [S, Finset.mul_sum]
    have e2 : (fun X => f X * ∑ i, V i X * CoordinateGradient f X (i, k)) =
        fun X => ∑ i, f X * V i X * CoordinateGradient f X (i, k) := by
      funext X; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [e1, e2, integral_finsetSum _ fun i _ => (hibp i).1,
      integral_finsetSum _ fun i _ => hterm i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (hibp i).2
  -- Cauchy–Schwarz
  set E := ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P
  have hfg : Integrable (fun X => |f X| * ‖CoordinateGradient f X‖) P :=
    hbdd (Cf * Real.sqrt (max Cg 0)) ((_root_.continuous_abs.measurable.comp hfm).mul hgradm) fun X => by
      rw [abs_mul, abs_abs, abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul (hCf X) (hgradb X) (norm_nonneg _) ((abs_nonneg _).trans (hCf X))
  have hCS : |∫ X, f X * ∑ i, V i X * CoordinateGradient f X (i, k) ∂P| ≤
      (2 / qlo) * Real.sqrt N * Real.sqrt E := by
    calc |∫ X, f X * ∑ i, V i X * CoordinateGradient f X (i, k) ∂P|
        ≤ ∫ X, |f X * ∑ i, V i X * CoordinateGradient f X (i, k)| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ X, (2 / qlo) * Real.sqrt N * (|f X| * ‖CoordinateGradient f X‖) ∂P := by
          refine integral_mono_of_nonneg (ae_of_all _ fun X => abs_nonneg _)
            (hfg.const_mul _) (ae_of_all _ fun X => ?_)
          dsimp only
          rw [abs_mul]
          have := abs_sum_vel_grad_le f X k (fun i => V i X) (by positivity) (fun i => hVb i X)
          calc |f X| * |∑ i, V i X * CoordinateGradient f X (i, k)|
              ≤ |f X| * (2 / qlo * (Real.sqrt N * ‖CoordinateGradient f X‖)) :=
                mul_le_mul_of_nonneg_left this (abs_nonneg _)
            _ = _ := by ring
      _ = (2 / qlo) * Real.sqrt N * ∫ X, |f X| * ‖CoordinateGradient f X‖ ∂P :=
          integral_const_mul _ _
      _ ≤ (2 / qlo) * Real.sqrt N * Real.sqrt E :=
          mul_le_mul_of_nonneg_left (integral_abs_mul_grad_le (fun X => norm_nonneg _) hfg hf2
            hg2 hf1) (by positivity)
  -- the pointwise lower bound, a.e.
  set A : ℝ := (J : ℝ) ^ (1 - η) / qhi
  set ex : Configuration d N → ℝ := fun X => max ((PlanarMain.binMax J k X : ℝ) - 1 / η) 0
  have hcoll : ∀ᵐ X ∂P, ∀ x y : Fin N, x ≠ y → X x ≠ X y := by
    have h0 := TorusIBP.canonicalLaw_collisionSet (N := N) (by omega : 1 ≤ d)
      (RieszKernel d s a 0) q β
    have : ∀ᵐ X ∂P, X ∉ CollisionSet d N := measure_eq_zero_iff_ae_notMem.1 h0
    filter_upwards [this] with X hX x y hxy hXe
    rcases lt_or_gt_of_ne hxy with h | h
    · exact hX ⟨x, y, h, hXe⟩
    · exact hX ⟨y, x, h, hXe.symm⟩
  have hlow : ∀ᵐ X ∂P, f X ^ 2 * (A * ex X - C₀ * N) ≤ f X ^ 2 * S X := by
    filter_upwards [hcoll] with X hX
    exact mul_le_mul_of_nonneg_left
      (hpt q hq hmod N J hJ η hη β hβ (hβB.trans (le_max_left _ _)) X hX) (sq_nonneg _)
  have hexm : Measurable ex :=
    ((PlanarMain.measurable_binMax J k).sub_const _).max measurable_const
  have hexb : ∀ X, |ex X| ≤ N := by
    intro X
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (Nat.cast_nonneg N)
    have := (Nat.cast_le (α := ℝ)).2 (PlanarMain.binMax_le J k X)
    have : 0 < 1 / η := by positivity
    linarith
  have hfex : Integrable (fun X => f X ^ 2 * ex X) P :=
    hbdd (Cf ^ 2 * N) ((hfm.pow_const 2).mul hexm) fun X => by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hCf X) 2) (hexb X) (abs_nonneg _)
        (by positivity)
  have hint_low : ∫ X, f X ^ 2 * (A * ex X - C₀ * N) ∂P =
      A * ∫ X, f X ^ 2 * ex X ∂P - C₀ * N := by
    have e : (fun X => f X ^ 2 * (A * ex X - C₀ * N)) =
        fun X => A * (f X ^ 2 * ex X) - C₀ * N * f X ^ 2 := by
      funext X; ring
    rw [e, integral_sub (hfex.const_mul A) (hf2.const_mul _), integral_const_mul,
      integral_const_mul, hf1, mul_one]
  have hmain : A * ∫ X, f X ^ 2 * ex X ∂P - C₀ * N ≤
      (4 / qlo) * Real.sqrt N * Real.sqrt E := by
    rw [← hint_low]
    calc ∫ X, f X ^ 2 * (A * ex X - C₀ * N) ∂P ≤ ∫ X, f X ^ 2 * S X ∂P :=
          integral_mono_ae ((hfex.const_mul A).sub (hf2.const_mul (C₀ * N)) |>.congr
            (ae_of_all _ fun X => by simp only [Pi.sub_apply]; ring)) (by
              have e : (fun X => f X ^ 2 * S X) = fun X => ∑ i, f X ^ 2 *
                  ((modDW J lam φ k X i - modW J lam Φ k X i * β * partialEnergy g X i k) /
                    q (X i)) := by
                funext X; simp only [S, Finset.mul_sum]
              rw [e]; exact integrable_finsetSum _ fun i _ => (hibp i).1) hlow
      _ = -2 * ∫ X, f X * ∑ i, V i X * CoordinateGradient f X (i, k) ∂P := hS
      _ ≤ 2 * |∫ X, f X * ∑ i, V i X * CoordinateGradient f X (i, k) ∂P| := by
          have := neg_abs_le (∫ X, f X * ∑ i, V i X * CoordinateGradient f X (i, k) ∂P)
          linarith
      _ ≤ 2 * ((2 / qlo) * Real.sqrt N * Real.sqrt E) := by gcongr
      _ = (4 / qlo) * Real.sqrt N * Real.sqrt E := by ring
  -- conclusion
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJpow : 0 < (J : ℝ) ^ (1 - η) := Real.rpow_pos_of_pos hJ0 _
  have hA : 0 < A := div_pos hJpow hqhi
  have hinv : ((J : ℝ)⁻¹) ^ (1 - η) = ((J : ℝ) ^ (1 - η))⁻¹ := Real.inv_rpow hJ0.le _
  have hsq : Real.sqrt ((N : ℝ) * E) = Real.sqrt N * Real.sqrt E :=
    Real.sqrt_mul (Nat.cast_nonneg _) _
  show ∫ X, f X ^ 2 * ex X ∂P ≤ Cc * ((J : ℝ)⁻¹) ^ (1 - η) * ((N : ℝ) + Real.sqrt ((N : ℝ) * E))
  rw [hinv, hsq]
  have hI : ∫ X, f X ^ 2 * ex X ∂P ≤ (C₀ * N + (4 / qlo) * Real.sqrt N * Real.sqrt E) / A := by
    rw [le_div_iff₀ hA]; linarith
  refine hI.trans ?_
  have hM1 : C₀ ≤ max C₀ (4 / qlo) := le_max_left _ _
  have hM2 : 4 / qlo ≤ max C₀ (4 / qlo) := le_max_right _ _
  have hsN : 0 ≤ Real.sqrt N * Real.sqrt E := by positivity
  have hnum : C₀ * N + (4 / qlo) * Real.sqrt N * Real.sqrt E ≤
      max C₀ (4 / qlo) * (N + Real.sqrt N * Real.sqrt E) := by
    have h1 := mul_le_mul_of_nonneg_right hM1 (Nat.cast_nonneg (α := ℝ) N)
    have h2 := mul_le_mul_of_nonneg_right hM2 hsN
    nlinarith
  calc (C₀ * N + (4 / qlo) * Real.sqrt N * Real.sqrt E) / A
      ≤ (max C₀ (4 / qlo) * (N + Real.sqrt N * Real.sqrt E)) / A :=
        div_le_div_of_nonneg_right hnum hA.le
    _ = Cc * ((J : ℝ) ^ (1 - η))⁻¹ * (N + Real.sqrt N * Real.sqrt E) := by
        simp only [A, hCc]; field_simp

end RieszPoincare.Providers.PlanarModulus
