import RieszPoincare.Providers.EuclidMacro.QBounds

/-!
# `pr:macroeu#uniqueness` (source L2879–L2898), conditional on kernel positivity

Two bounded probability solutions `ρ, σ` of `ρ = q e^{-β g*ρ}/∫ q e^{-β g*ρ}` (with `q > 0`)
coincide, provided the Riesz kernel is positive semidefinite on bounded integrable functions
(`RieszKernelPSD`; graph node `pr:euclidean-bulk#riesz-kernel-positive-definite`, owned by the
`pr:euclidean-bulk` lane and NOT proved here: it is an explicit premise).

Proof (source): `∫(ρ−σ)(log ρ − log σ) = −β∬ g (ρ−σ)(ρ−σ) ≤ 0` while the integrand is
pointwise `≥ 0`.  Route note: written as `ρ = σ e^{u}`, `u = −β g*(ρ−σ) + log(Z_σ/Z_ρ)`, so
`(ρ−σ)u = σ(e^u − 1)u ≥ 0`; the bounds on `g*ρ, g*σ` are the near/far splitting
(`rieszConv_le_of_bdd`, `pr:euclidean-bulk#row-bound` in the source).  The a.e. equality is
upgraded to equality everywhere through the fixed-point formula.
-/

open MeasureTheory Filter Topology

namespace RieszPoincare.EuclidMacro

variable {d : ℕ}

/-- Positive semidefiniteness of the Riesz kernel on bounded integrable functions,
`∬ g(x−y) h(x) h(y) dx dy ≥ 0` (source L2893–L2896).  Explicit premise only. -/
def RieszKernelPSD (d : ℕ) (s b : ℝ) : Prop :=
  ∀ h : OneParticle d → ℝ, Measurable h → Integrable h → (∃ C, ∀ x, |h x| ≤ C) →
    0 ≤ ∫ x, h x * rieszConv s b h x

lemma mul_exp_sub_one_nonneg (u : ℝ) : 0 ≤ (Real.exp u - 1) * u := by
  rcases le_total 0 u with hu | hu
  · exact mul_nonneg (by linarith [Real.add_one_le_exp u]) hu
  · exact mul_nonneg_of_nonpos_of_nonpos
      (by linarith [Real.exp_le_one_iff.2 hu]) hu

lemma eq_zero_of_mul_exp_sub_one_eq_zero {u : ℝ} (h : (Real.exp u - 1) * u = 0) : u = 0 := by
  rcases mul_eq_zero.1 h with h | h
  · have : Real.exp u = 1 := by linarith
    simpa using this
  · exact h

/-- The fixed-point normaliser is positive for a probability solution. -/
lemma fixedPoint_Z_pos {s b β : ℝ} {q ρ : OneParticle d → ℝ} (hq0 : ∀ x, 0 ≤ q x)
    (hρ1 : ∫ x, ρ x = 1)
    (hfix : ∀ x, ρ x = q x * Real.exp (-β * rieszConv s b ρ x) /
        ∫ y, q y * Real.exp (-β * rieszConv s b ρ y)) :
    0 < ∫ y, q y * Real.exp (-β * rieszConv s b ρ y) := by
  have h0 : 0 ≤ ∫ y, q y * Real.exp (-β * rieszConv s b ρ y) :=
    integral_nonneg fun y => mul_nonneg (hq0 y) (Real.exp_pos _).le
  refine lt_of_le_of_ne h0 fun hZ => ?_
  have : ∀ x, ρ x = 0 := fun x => by rw [hfix x, ← hZ, div_zero]
  simp [this] at hρ1

/-- **`pr:macroeu#uniqueness`** (L2879–L2898), conditional on `RieszKernelPSD`. -/
theorem fixedPoint_unique {s b β M : ℝ} (hpsd : RieszKernelPSD d s b) (hd : 1 ≤ d)
    (hs : 0 ≤ s) (hsd : s < d) (hb : 0 ≤ b) (hβ : 0 ≤ β)
    {q ρ σ : OneParticle d → ℝ} (hqpos : ∀ x, 0 < q x)
    (hρm : Measurable ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (hρM : ∀ x, ρ x ≤ M) (hρi : Integrable ρ)
    (hρ1 : ∫ x, ρ x = 1)
    (hσm : Measurable σ) (hσ0 : ∀ x, 0 ≤ σ x) (hσM : ∀ x, σ x ≤ M) (hσi : Integrable σ)
    (hσ1 : ∫ x, σ x = 1)
    (hfρ : ∀ x, ρ x = q x * Real.exp (-β * rieszConv s b ρ x) /
        ∫ y, q y * Real.exp (-β * rieszConv s b ρ y))
    (hfσ : ∀ x, σ x = q x * Real.exp (-β * rieszConv s b σ x) /
        ∫ y, q y * Real.exp (-β * rieszConv s b σ y)) :
    ρ = σ := by
  have hq0 : ∀ x, 0 ≤ q x := fun x => (hqpos x).le
  have hcρ := fun x => rieszConv_le_of_bdd hd hs hsd hb hρm hρ0 hρM hρi hρ1 x
  have hcσ := fun x => rieszConv_le_of_bdd hd hs hsd hb hσm hσ0 hσM hσi hσ1 x
  have hZr := fixedPoint_Z_pos hq0 hρ1 hfρ
  have hZs := fixedPoint_Z_pos hq0 hσ1 hfσ
  set hr := rieszConv s b ρ with hhr
  set hs' := rieszConv s b σ with hhs
  set Zr := ∫ y, q y * Real.exp (-β * hr y)
  set Zs := ∫ y, q y * Real.exp (-β * hs' y)
  set S := rieszBound d s b M
  have hr0 : ∀ x, 0 ≤ hr x := rieszConv_nonneg hb hρ0
  have hs0 : ∀ x, 0 ≤ hs' x := rieszConv_nonneg hb hσ0
  have hrm : StronglyMeasurable hr := measurable_rieszConv hρm
  have hsm : StronglyMeasurable hs' := measurable_rieszConv hσm
  set c := Real.log (Zs / Zr)
  set u : OneParticle d → ℝ := fun x => -β * (hr x - hs' x) + c with hu
  have hσpos : ∀ x, 0 < σ x := fun x => by
    rw [hfσ x]; exact div_pos (mul_pos (hqpos x) (Real.exp_pos _)) hZs
  have hrel : ∀ x, ρ x = σ x * Real.exp (u x) := by
    intro x
    rw [hfρ x, hfσ x]
    simp only [hu, c]
    rw [Real.exp_add, Real.exp_log (div_pos hZs hZr),
      show -β * (hr x - hs' x) = -β * hr x - -β * hs' x by ring, Real.exp_sub]
    field_simp
  set D : OneParticle d → ℝ := fun x => ρ x - σ x with hD
  have hDi : Integrable D := hρi.sub hσi
  have hDm : Measurable D := hρm.sub hσm
  have hDb : ∀ x, |D x| ≤ M := fun x => by
    rw [abs_le]; constructor <;> linarith [hρ0 x, hσ0 x, hρM x, hσM x]
  have hdiff_b : ∀ x, ‖hr x - hs' x‖ ≤ S := fun x => by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hr0 x, hs0 x, (hcρ x).2, (hcσ x).2]
  have hdiff_m : AEStronglyMeasurable (fun x => hr x - hs' x) volume :=
    (hrm.sub hsm).aestronglyMeasurable
  have hPi : Integrable (fun x => (hr x - hs' x) * D x) :=
    hDi.bdd_mul hdiff_m (Eventually.of_forall hdiff_b)
  have hconvD : ∀ x, rieszConv s b D x = hr x - hs' x := by
    intro x
    simp only [hhr, hhs, rieszConv, hD]
    rw [← integral_sub (hcρ x).1 (hcσ x).1]
    congr 1; funext y; ring
  have hD0 : ∫ x, D x = 0 := by
    simp only [hD]; rw [integral_sub hρi hσi, hρ1, hσ1, sub_self]
  have hP : 0 ≤ ∫ x, (hr x - hs' x) * D x := by
    have := hpsd D hDm hDi ⟨M, hDb⟩
    simp_rw [hconvD] at this
    simpa only [mul_comm] using this
  have hcalc : ∫ x, u x * D x = -β * ∫ x, (hr x - hs' x) * D x := by
    have e : (fun x => u x * D x) = fun x => -β * ((hr x - hs' x) * D x) + c * D x := by
      funext x; simp only [hu]; ring
    rw [e, integral_add (hPi.const_mul _) (hDi.const_mul _), integral_const_mul,
      integral_const_mul, hD0, mul_zero, add_zero]
  have hpt : ∀ x, u x * D x = σ x * ((Real.exp (u x) - 1) * u x) := by
    intro x; simp only [hD]; rw [hrel x]; ring
  have hnn : 0 ≤ fun x => u x * D x := fun x => by
    show 0 ≤ u x * D x
    rw [hpt x]; exact mul_nonneg (hσ0 x) (mul_exp_sub_one_nonneg _)
  have hum : AEStronglyMeasurable u volume :=
    ((hrm.sub hsm).const_mul (-β) |>.add stronglyMeasurable_const).aestronglyMeasurable
  have hub : ∀ x, ‖u x‖ ≤ β * S + |c| := fun x => by
    simp only [hu]
    calc ‖-β * (hr x - hs' x) + c‖ ≤ ‖-β * (hr x - hs' x)‖ + ‖c‖ := norm_add_le _ _
      _ = β * ‖hr x - hs' x‖ + |c| := by
          rw [norm_mul, norm_neg, Real.norm_of_nonneg hβ, Real.norm_eq_abs c]
      _ ≤ β * S + |c| := by gcongr; exact hdiff_b x
  have hUi : Integrable (fun x => u x * D x) := hDi.bdd_mul hum (Eventually.of_forall hub)
  have hzero : ∫ x, u x * D x = 0 := by
    refine le_antisymm ?_ (integral_nonneg hnn)
    rw [hcalc]; nlinarith
  have hae := (integral_eq_zero_iff_of_nonneg hnn hUi).1 hzero
  have hρσ : ρ =ᵐ[volume] σ := by
    filter_upwards [hae] with x hx
    simp only [Pi.zero_apply] at hx
    rw [hpt x] at hx
    have hux : u x = 0 := eq_zero_of_mul_exp_sub_one_eq_zero
      ((mul_eq_zero.1 hx).resolve_left (hσpos x).ne')
    rw [hrel x, hux, Real.exp_zero, mul_one]
  have hEq : ∀ x, hr x = hs' x := by
    intro x
    simp only [hhr, hhs, rieszConv]
    refine integral_congr_ae ?_
    filter_upwards [hρσ] with y hy
    rw [hy]
  have hZ : Zr = Zs := by simp only [Zr, Zs, hEq]
  funext x
  rw [hfρ x, hfσ x]
  rw [hEq x, hZ]

end RieszPoincare.EuclidMacro
