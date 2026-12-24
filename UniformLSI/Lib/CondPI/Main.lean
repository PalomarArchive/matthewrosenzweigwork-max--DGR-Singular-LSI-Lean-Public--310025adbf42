module

public import Mathlib
public import UniformLSI.Lib.CondPI.Potential
public import UniformLSI.Lib.CondPI.Weighted

/-!
# Uniform conditional Poincaré inequality on the one-particle torus

`torus_conditional_pi`: for a nonnegative integrable charge profile `G` with `ΔG ≤ MG`
(distributionally), the conditional reference measures `condRef q U`, `U = chargePotential G ε η`,
satisfy a Poincaré inequality with a constant uniform in the charge measure `η` (of mass at most
`B`), the smoothing time `ε` and the bounded multiplier `q ∈ [qm, qp]`.

Proof: Fejér mollification `moll n U` turns `U` into nonnegative trigonometric polynomials with
the same mass and `Δ (moll n U) ≤ B MG`; the upper-Laplacian Poincaré inequality applies to them
uniformly; the multiplier `q` costs `qp / qm`; and the weights converge in `L¹`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace UniformLSI.Lib.CondPI

open UniformLSI UniformLSI.Lib.GroundState UniformLSI.Lib.UpperLap

variable {d : ℕ}

/-- `|e^{-a} - e^{-b}| ≤ |a - b|` for `0 ≤ a ≤ b`. -/
theorem exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have h1 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by linarith [Real.add_one_le_exp (-(b - a))]
  have h3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 : 0 < Real.exp (-a) := Real.exp_pos _
  have h5 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
  rw [abs_of_nonneg (sub_nonneg.2 h5), abs_of_nonpos (by linarith : a - b ≤ 0)]
  have h6 := mul_le_mul_of_nonneg_left h2 h4.le
  have h7 := mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 hab)
  rw [h1]
  linarith

/-- `x ↦ e^{-x}` is `1`-Lipschitz on `[0, ∞)`. -/
theorem abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  rcases le_total a b with h | h
  · exact exp_neg_sub_exp_neg_le ha h
  · rw [abs_sub_comm, abs_sub_comm a]
    exact exp_neg_sub_exp_neg_le hb h

/-- The weights `q(x₀) e^{-V(x₀)}` are bounded, measurable, positive, with positive mass. -/
theorem weight_facts {V : Torus d → ℝ} (hVm : Measurable fun X : Config d 1 => V (X 0))
    (hV0 : ∀ z, 0 ≤ V z) {q : Torus d → ℝ} (hq : Measurable q) {qm qp : ℝ} (hqm : 0 < qm)
    (hqb : ∀ z, qm ≤ q z ∧ q z ≤ qp) :
    BddMeas (fun X : Config d 1 => q (X 0) * Real.exp (-V (X 0))) ∧
      (∀ X : Config d 1, 0 < q (X 0) * Real.exp (-V (X 0))) ∧
      0 < ∫ X, q (X 0) * Real.exp (-V (X 0)) ∂configHaar d 1 := by
  have hpos : ∀ X : Config d 1, 0 < q (X 0) * Real.exp (-V (X 0)) := fun X =>
    mul_pos (hqm.trans_le (hqb _).1) (Real.exp_pos _)
  have hb : BddMeas (fun X : Config d 1 => q (X 0) * Real.exp (-V (X 0))) :=
    ⟨(hq.comp (measurable_pi_apply 0)).mul hVm.neg.exp, qp, fun X => by
      rw [abs_of_pos (hpos X)]
      have h1 : Real.exp (-V (X 0)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (hV0 _))
      calc q (X 0) * Real.exp (-V (X 0)) ≤ qp * 1 :=
            mul_le_mul (hqb _).2 h1 (Real.exp_pos _).le
              (hqm.le.trans ((hqb (X 0)).1.trans (hqb (X 0)).2))
        _ = qp := mul_one _⟩
  refine ⟨hb, hpos, ?_⟩
  rw [integral_pos_iff_support_of_nonneg (fun X => (hpos X).le) hb.integrable]
  have : Function.support (fun X : Config d 1 => q (X 0) * Real.exp (-V (X 0))) = Set.univ :=
    Set.eq_univ_of_forall fun X => (hpos X).ne'
  rw [this, measure_univ]
  exact zero_lt_one

theorem torus_conditional_pi (d : ℕ) (G : Torus d → ℝ) (hGm : Measurable G)
    (hG0 : ∀ x, 0 ≤ G x) (hGi : Integrable G (torusHaar d)) (MG : ℝ)
    (hΔG : ∀ φ : Config d 1 → ℝ, IsSmoothTest φ → (∀ X, 0 ≤ φ X) →
      ∫ X, G (X 0) * covLap φ X ∂configHaar d 1 ≤ MG * ∫ X, φ X ∂configHaar d 1)
    (B qm qp : ℝ) (hqm : 0 < qm) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : Measure (Torus d)), η Set.univ ≤ ENNReal.ofReal B →
      ∀ (ε : ℝ≥0) (q : Torus d → ℝ), Measurable q → (∀ z, qm ≤ q z ∧ q z ≤ qp) →
      ∀ (f : Config d 1 → ℝ) (hf : IsSmoothTest f),
        ∫ X, (f X - ∫ Y, f Y ∂condRef q (chargePotential G ε η)) ^ 2
            ∂condRef q (chargePotential G ε η) ≤
          C * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂condRef q (chargePotential G ε η) := by
  set K := max B 0 * max (∫ z, G z ∂torusHaar d) 0 with hK
  set L := max B 0 * max MG 0 with hL
  obtain ⟨C0, hC00, hC0⟩ := torus_upper_laplacian_pi d 1 K L
  set qp' := max qp qm with hqp'
  have hqp'0 : 0 < qp' := hqm.trans_le (le_max_right _ _)
  have hC : 0 ≤ qp' / qm * C0 := mul_nonneg (div_nonneg hqp'0.le hqm.le) hC00
  refine ⟨qp' / qm * C0, hC, ?_⟩
  intro η hη ε q hq hqb f hf
  have : IsFiniteMeasure η := ⟨hη.trans_lt ENNReal.ofReal_lt_top⟩
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  have hηr : η.real Set.univ ≤ max B 0 :=
    ENNReal.toReal_le_of_le_ofReal hB0 (hη.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hηr0 : 0 ≤ η.real Set.univ := measureReal_nonneg
  have hqb' : ∀ z, qm ≤ q z ∧ q z ≤ qp' := fun z => ⟨(hqb z).1, (hqb z).2.trans (le_max_left _ _)⟩
  set U := chargePotential G ε η with hU
  have hUm : Measurable U := measurable_chargePotential hGm ε
  have hU0 : ∀ z, 0 ≤ U z := chargePotential_nonneg hG0 ε
  have hUi : Integrable U (torusHaar d) := integrable_chargePotential hGm hG0 hGi ε
  have hUint : ∫ z, U z ∂torusHaar d ≤ K := by
    rw [hU, integral_chargePotential hGm hG0 hGi ε, hK]
    have hGint : 0 ≤ ∫ z, G z ∂torusHaar d := integral_nonneg hG0
    calc η.real Set.univ * ∫ z, G z ∂torusHaar d ≤ max B 0 * ∫ z, G z ∂torusHaar d :=
          mul_le_mul_of_nonneg_right hηr hGint
      _ ≤ max B 0 * max (∫ z, G z ∂torusHaar d) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hB0
  have hG : LapLeTrig G MG := lapLeTrig_of_covLap hΔG
  have hD : DistLapTrig U L := by
    intro ι _ κ c φ hφ hφ0
    have h := chargePotential_lap hGm hG0 hGi hG ε (η := η) κ c hφ hφ0
    have hI : 0 ≤ ∫ z, φ z ∂torusHaar d := integral_nonneg hφ0
    have h1 : MG * ∫ z, φ z ∂torusHaar d ≤ max MG 0 * ∫ z, φ z ∂torusHaar d :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hI
    have h2 : 0 ≤ max MG 0 * ∫ z, φ z ∂torusHaar d := mul_nonneg (le_max_right _ _) hI
    calc ∫ z, U z * trigLap κ c z ∂torusHaar d ≤ η.real Set.univ * (MG * ∫ z, φ z ∂torusHaar d) :=
          h
      _ ≤ η.real Set.univ * (max MG 0 * ∫ z, φ z ∂torusHaar d) :=
          mul_le_mul_of_nonneg_left h1 hηr0
      _ ≤ max B 0 * (max MG 0 * ∫ z, φ z ∂torusHaar d) := mul_le_mul_of_nonneg_right hηr h2
      _ = L * ∫ z, φ z ∂torusHaar d := by rw [hL, mul_assoc]
  -- the mollified potentials and their weights
  have hVs : ∀ n, IsSmoothTest (fun X : Config d 1 => moll n U (X 0)) := fun n =>
    isSmoothTest_moll hUi n
  have hPIn : ∀ n, WeightedPI (fun X : Config d 1 => q (X 0) * Real.exp (-moll n U (X 0)))
      (qp' / qm * C0) := fun n =>
    weightedPI_of_smooth hC00 hC0 (hVs n) (fun X => moll_nonneg hU0 n (X 0))
      (by rw [integral_config_moll hUm hUi n]; exact hUint) (covLap_moll_le hUi hD n) hq hqm hqb'
  have hWn := fun n => weight_facts (V := moll n U) (measurable_of_isSmoothTest (hVs n))
    (moll_nonneg hU0 n) hq hqm hqb'
  have hW := weight_facts (V := U) (hUm.comp (measurable_pi_apply 0)) hU0 hq hqm hqb'
  have hLim : Tendsto (fun n => ∫ X, |q (X 0) * Real.exp (-moll n U (X 0)) -
      q (X 0) * Real.exp (-U (X 0))| ∂configHaar d 1) atTop (𝓝 0) := by
    have hup := (tendsto_integral_abs_moll_sub hUm hUi).const_mul qp'
    rw [mul_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => integral_nonneg fun X => abs_nonneg _) (fun n => ?_)
    show ∫ X, |q (X 0) * Real.exp (-moll n U (X 0)) - q (X 0) * Real.exp (-U (X 0))|
        ∂configHaar d 1 ≤ qp' * ∫ x, |moll n U x - U x| ∂torusHaar d
    rw [integral_config_one (fun z => |q z * Real.exp (-moll n U z) - q z * Real.exp (-U z)|),
      ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _)
      (((integrable_moll hUm hUi n).sub hUi).abs.const_mul qp') (Eventually.of_forall fun z => ?_)
    show |q z * Real.exp (-moll n U z) - q z * Real.exp (-U z)| ≤ qp' * |moll n U z - U z|
    rw [← mul_sub, abs_mul, abs_of_pos (hqm.trans_le (hqb' z).1)]
    exact mul_le_mul (hqb' z).2 (abs_exp_neg_sub_le (moll_nonneg hU0 n z) (hU0 z))
      (abs_nonneg _) hqp'0.le
  have hPI := weightedPI_of_tendsto hC hW.1 hW.2.2 (fun n => (hWn n).1)
    (fun n X => ((hWn n).2.1 X).le) (fun n => (hWn n).2.2) hLim hPIn
  have hZ : 0 < condZ q U := hW.2.2
  exact condRef_pi_of_weightedPI hW.1 (fun X => (hW.2.1 X).le) hZ hPI f hf

end UniformLSI.Lib.CondPI
