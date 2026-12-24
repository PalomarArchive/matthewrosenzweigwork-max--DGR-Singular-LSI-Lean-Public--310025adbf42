module

/-
Operator form of the replacement process (`prop:periodic-bulk#replacement-process`,
App. A, L4403–L4419), abstract `(Ω, σ)` form.

Data: `σ` a probability measure on `Ω`, `π = σ^{⊗N}`, a density `ρ ≥ 0` with
`P* = ρ·π` (`Pstar`), rates `0 ≤ b ≤ 1` on `(X, z)`, detailed balance
`ρ(X^{i→z}) b(X^{i→z}, x_i) = ρ(X) b(X, z)`.

With `W = ρ(X) b(X,z) · π ⊗ σ` (`Wmeas`), `A : L²(P*) → L²(W)`, `A f = f ∘ fst`, and the
isometric involution `U_i u = u ∘ exch i` of `L²(W)`, the generator is
`L_i = A† (U_i - 1) A` (`Lop`). We prove: `L_i` is a bounded symmetric operator,
`⟪L_i f, h⟫ = ∫ ρ b (f(X^{i→z}) - f(X)) h(X)` (so `L_i f(X) = ∫ b(X,z)[f(X^{i→z}) - f(X)] dσ(z)`
weakly), and `⟪f, -L_i f⟫ = ½ ∫ ρ b (f(X^{i→z}) - f(X))²`, the source's `J`.
-/
public import RieszPoincare.Providers.PeriodicBulk.Pullback
public import RieszPoincare.Providers.PeriodicBulk.Exchange
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- `P* = ρ · σ^{⊗N}` (unnormalized). -/
noncomputable def Pstar (σ : Measure Ω) (ρ : (Fin N → Ω) → ℝ) : Measure (Fin N → Ω) :=
  (Measure.pi fun _ : Fin N => σ).withDensity fun X => ENNReal.ofReal (ρ X)

/-- `W(dX, dz) = ρ(X) b(X,z) σ^{⊗N}(dX) σ(dz)`. -/
noncomputable def Wmeas (σ : Measure Ω) (ρ : (Fin N → Ω) → ℝ) (b : (Fin N → Ω) × Ω → ℝ) :
    Measure ((Fin N → Ω) × Ω) :=
  ((Measure.pi fun _ : Fin N => σ).prod σ).withDensity fun p => ENNReal.ofReal (ρ p.1 * b p)

section Model

variable (σ : Measure Ω) [IsProbabilityMeasure σ] (ρ : (Fin N → Ω) → ℝ)
  (b : (Fin N → Ω) × Ω → ℝ)

lemma measurable_Wdens (hρm : Measurable ρ) (hbm : Measurable b) :
    Measurable fun p : (Fin N → Ω) × Ω => ENNReal.ofReal (ρ p.1 * b p) :=
  ENNReal.measurable_ofReal.comp ((hρm.comp measurable_fst).mul hbm)

/-- The first marginal of `W` is at most `P*` (since `b ≤ 1`, `σ(Ω) = 1`). -/
lemma map_fst_Wmeas_le (hρm : Measurable ρ) (hbm : Measurable b) (hρ0 : ∀ X, 0 ≤ ρ X)
    (hb1 : ∀ p, b p ≤ 1) : (Wmeas σ ρ b).map Prod.fst ≤ Pstar σ ρ := by
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.map_apply measurable_fst hs, Wmeas, Pstar,
    withDensity_apply _ (measurable_fst hs), withDensity_apply _ hs,
    show Prod.fst ⁻¹' s = s ×ˢ (univ : Set Ω) by ext; simp,
    setLIntegral_prod _ (measurable_Wdens ρ b hρm hbm).aemeasurable]
  refine lintegral_mono fun X => ?_
  calc ∫⁻ z in univ, ENNReal.ofReal (ρ X * b (X, z)) ∂σ ≤ ∫⁻ _ in univ, ENNReal.ofReal (ρ X) ∂σ :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal
          (mul_le_of_le_one_right (hρ0 X) (hb1 _))
    _ = ENNReal.ofReal (ρ X) := by simp

/-- Detailed balance makes `W` invariant under `x_i ↔ z`. -/
lemma measurePreserving_exch_Wmeas
    (hbal : ∀ i : Fin N, ∀ p, ρ (exch i p).1 * b (exch i p) = ρ p.1 * b p) (i : Fin N) :
    MeasurePreserving (exch i) (Wmeas σ ρ b) (Wmeas σ ρ b) := by
  refine ⟨measurable_exch i, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_exch i) hs, Wmeas, withDensity_apply _ hs,
    withDensity_apply _ (measurable_exch i hs)]
  have := (measurePreserving_exch σ i).setLIntegral_comp_preimage_emb
    (exchEquiv i).measurableEmbedding (fun p => ENNReal.ofReal (ρ p.1 * b p)) s
  simp only [hbal] at this
  exact this

variable (hρm : Measurable ρ) (hbm : Measurable b) (hρ0 : ∀ X, 0 ≤ ρ X) (hb1 : ∀ p, b p ≤ 1)
  (hbal : ∀ i : Fin N, ∀ p, ρ (exch i p).1 * b (exch i p) = ρ p.1 * b p)

/-- `A f = f ∘ fst : L²(P*) → L²(W)`. -/
noncomputable def liftA : Lp ℝ 2 (Pstar σ ρ) →L[ℝ] Lp ℝ 2 (Wmeas σ ρ b) :=
  pullback measurable_fst (map_fst_Wmeas_le σ ρ b hρm hbm hρ0 hb1)

/-- `U_i u = u ∘ exch i` on `L²(W)`. -/
noncomputable def exchU (i : Fin N) : Lp ℝ 2 (Wmeas σ ρ b) →L[ℝ] Lp ℝ 2 (Wmeas σ ρ b) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (exch i)
    (measurePreserving_exch_Wmeas σ ρ b hbal i)).toContinuousLinearMap

lemma coeFn_exchU (i : Fin N) (u : Lp ℝ 2 (Wmeas σ ρ b)) :
    (exchU σ ρ b hbal i u : _ → ℝ) =ᵐ[Wmeas σ ρ b] (u : _ → ℝ) ∘ exch i :=
  Lp.coeFn_compMeasurePreserving u _

lemma exchU_exchU (i : Fin N) (u : Lp ℝ 2 (Wmeas σ ρ b)) :
    exchU σ ρ b hbal i (exchU σ ρ b hbal i u) = u := by
  have hmp := measurePreserving_exch_Wmeas σ ρ b hbal i
  apply Lp.ext
  filter_upwards [coeFn_exchU σ ρ b hbal i (exchU σ ρ b hbal i u),
    hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_exchU σ ρ b hbal i u)] with p h1 h2
  rw [h1, h2]
  simp

lemma norm_exchU (i : Fin N) (u : Lp ℝ 2 (Wmeas σ ρ b)) :
    ‖exchU σ ρ b hbal i u‖ = ‖u‖ :=
  Lp.norm_compMeasurePreserving u _

lemma inner_exchU_exchU (i : Fin N) (u v : Lp ℝ 2 (Wmeas σ ρ b)) :
    ⟪exchU σ ρ b hbal i u, exchU σ ρ b hbal i v⟫_ℝ = ⟪u, v⟫_ℝ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (exch i)
    (measurePreserving_exch_Wmeas σ ρ b hbal i)).inner_map_map u v

lemma inner_exchU_symm (i : Fin N) (u v : Lp ℝ 2 (Wmeas σ ρ b)) :
    ⟪exchU σ ρ b hbal i u, v⟫_ℝ = ⟪u, exchU σ ρ b hbal i v⟫_ℝ := by
  conv_lhs => rw [← inner_exchU_exchU σ ρ b hbal i]
  rw [exchU_exchU]

/-- **The replacement generator** `L_i = A† (U_i - 1) A` on `L²(P*)`. -/
noncomputable def Lop (i : Fin N) : Lp ℝ 2 (Pstar σ ρ) →L[ℝ] Lp ℝ 2 (Pstar σ ρ) :=
  (ContinuousLinearMap.adjoint (liftA σ ρ b hρm hbm hρ0 hb1)).comp
    ((exchU σ ρ b hbal i - ContinuousLinearMap.id ℝ _).comp
      (liftA σ ρ b hρm hbm hρ0 hb1))

lemma inner_Lop (i : Fin N) (f h : Lp ℝ 2 (Pstar σ ρ)) :
    ⟪Lop σ ρ b hρm hbm hρ0 hb1 hbal i f, h⟫_ℝ =
      ⟪exchU σ ρ b hbal i (liftA σ ρ b hρm hbm hρ0 hb1 f) -
        liftA σ ρ b hρm hbm hρ0 hb1 f, liftA σ ρ b hρm hbm hρ0 hb1 h⟫_ℝ := by
  simp only [Lop, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    sub_apply, ContinuousLinearMap.id_apply]

/-- `L_i` is symmetric (self-adjoint). -/
theorem Lop_isSymmetric (i : Fin N) :
    ((Lop σ ρ b hρm hbm hρ0 hb1 hbal i : _ →L[ℝ] _) :
      Lp ℝ 2 (Pstar σ ρ) →ₗ[ℝ] Lp ℝ 2 (Pstar σ ρ)).IsSymmetric := by
  intro f h
  simp only [ContinuousLinearMap.coe_coe]
  rw [inner_Lop, real_inner_comm (Lop σ ρ b hρm hbm hρ0 hb1 hbal i h) f, inner_Lop,
    inner_sub_left, inner_sub_left]
  set A := liftA σ ρ b hρm hbm hρ0 hb1
  set U := exchU σ ρ b hbal i
  have e1 := inner_exchU_symm σ ρ b hbal i (A f) (A h)
  have e2 := real_inner_comm (A f) (A h)
  have e3 := real_inner_comm (A f) (U (A h))
  linarith

/-- `⟪f, L_i f⟫ = -½ ‖U_i A f - A f‖²`. -/
theorem inner_self_Lop (i : Fin N) (f : Lp ℝ 2 (Pstar σ ρ)) :
    ⟪f, Lop σ ρ b hρm hbm hρ0 hb1 hbal i f⟫_ℝ =
      -(1 / 2) * ‖exchU σ ρ b hbal i (liftA σ ρ b hρm hbm hρ0 hb1 f) -
        liftA σ ρ b hρm hbm hρ0 hb1 f‖ ^ 2 := by
  rw [real_inner_comm, inner_Lop]
  set u := liftA σ ρ b hρm hbm hρ0 hb1 f
  set U := exchU σ ρ b hbal i
  have e1 := inner_exchU_exchU σ ρ b hbal i u u
  have e2 := real_inner_comm u (U u)
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right]
  linarith

end Model

end RieszPoincare.Providers.PeriodicBulk
