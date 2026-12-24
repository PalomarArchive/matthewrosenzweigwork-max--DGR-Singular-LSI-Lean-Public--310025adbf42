module

/-
Self-contained ingredients of `prop:periodic-bulk#local-block-gradient` (App. A, L4823–L4866).

INTERNAL PROVIDER STATEMENTS (no frozen counterpart); none is presented as the node.

* `torusAdm_comp` (L4831–L4833, "their configuration is admissible"): a subfamily `Y ∘ e`
  (`e` injective, e.g. an enumeration of `S^c`) of an admissible family is admissible, so
  `eq:periodic-bulk-field` applies to `X_{S^c}` through `Fin m → 𝕋^d` families;
* `tagLaw_cube_le` (L4843–L4846, "`ν_Y(Q) ≤ D₀|Q|`"): for the Riesz kernel and the sup-cube
  `Q = {‖x - c‖ < r}`, `ν_Y(Q) ≤ D₀ (2r)^d`, `D₀ = q₊ e^{Bc} e^{B q₊ c}`, for every tag and
  configuration (admissibility of `Y` not needed, as in the source); this also discharges the

* `weighted_sq_le` (L4847, the step `E_μ[Var_{μ_i} f] ≤ Var_μ f`, fibrewise): for a weight
  `w ≥ 0` with `∫ w > 0` and the weighted mean `m = ∫ f w / ∫ w`,
  `∫ (f - m)² w ≤ ∫ (f - a)² w` for every constant `a` (integrating over the other labels of the
  block with `a` the block mean gives the source's inequality);
* `double_cube_eq` and `double_cell_le_cube` (L4843–L4846): for cells `C, C' ⊆ Q`,
  `∫_C∫_{C'} |Δφ|² dν dν ≤ ∫_Q∫_Q |Δφ|² dν dν = 2 ν(Q) ∫_Q (φ - m_Q)² dν`.
-/
public import RieszPoincare.Providers.PeriodicBulk.Assembly4.CellLower
public import RieszPoincare.Providers.PeriodicBulk.Assembly4.GridVariance

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly4

open MeasureTheory Finset
open scoped ENNReal
open RieszPoincare.Providers.PeriodicBulk RieszPoincare.Providers.PeriodicBulk.Assembly2
  RieszPoincare.Providers.PeriodicBulk.Assembly3

/-- Counts of a subfamily are at most the counts of the family. -/
lemma cellCount_comp_le {Ω ι : Type*} [DecidableEq ι] (idx : ℕ → Ω → ι) {m n : ℕ}
    (e : Fin m → Fin n) (he : Function.Injective e) (j : ℕ) (Y : Fin n → Ω) (κ : ι) :
    cellCount idx j (Y ∘ e) κ ≤ cellCount idx j Y κ := by
  classical
  unfold cellCount
  calc ∑ l : Fin m, (if idx j ((Y ∘ e) l) = κ then 1 else 0)
      = ∑ l' ∈ univ.image e, (if idx j (Y l') = κ then 1 else 0) := by
        rw [Finset.sum_image fun a _ b _ h => he h]
        rfl
    _ ≤ ∑ l', (if idx j (Y l') = κ then 1 else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _

/-- **Admissibility of subconfigurations** (L4831–L4833). -/
theorem torusAdm_comp {d J : ℕ} {K : ℝ} {M N : ℕ} {u : ℝ} {m n : ℕ} (e : Fin m → Fin n)
    (he : Function.Injective e) {Y : Fin n → UnitAddTorus (Fin d)}
    (hY : torusAdm d J K M N u n Y) : torusAdm d J K M N u m (Y ∘ e) :=
  fun j hj κ => (cellCount_comp_le (torusIdx d) e he j Y κ).trans (hY j hj κ)

variable {d : ℕ}

/-- **`ν_Y(Q) ≤ D₀|Q|`** for sup-cubes (L4843–L4846), Riesz instance. -/
theorem tagLaw_cube_le (hd : 2 ≤ d) {s κ : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ)) (hκ : 0 < κ)
    (B qh : ℝ) :
    ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∀ N : ℕ, ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ q : UnitAddTorus (Fin d) → ℝ, Measurable q → (∀ x, 0 ≤ q x ∧ q x ≤ qh) →
      ∫ x, q x = 1 → ∀ (i : Fin N) (X : Configuration d N) (c : UnitAddTorus (Fin d)) (r : ℝ),
      0 ≤ r →
        tagLaw (RieszKernel d s κ 0) q β i X {x | ‖x - c‖ < r} ≤
          ENNReal.ofReal (D₀ * (2 * r) ^ d) := by
  obtain ⟨c₀, hc₀, hgl, hconv⟩ := riesz_conv_le hd hs.le hsd hκ
  have hgm := RieszPoincare.Providers.PeriodicBulk.Assembly.measurable_rieszKernel hd κ hs.le hsd hκ
  obtain ⟨-, hgi, -⟩ := (RieszL1Foundation d hd s κ hs.le hsd hκ).choose_spec.2 0 le_rfl
  set D := max 0 (qh * Real.exp (B * c₀) * Real.exp (B * (qh * c₀)))
  refine ⟨D, le_max_left _ _, fun N β hβ hβB q hqm hq hq1 i X c r hr => ?_⟩
  have hup := tagLaw_le_vol (RieszKernel d s κ 0) q hgm hgi c₀ hc₀ hgl hqm (fun x => (hq x).1) qh
    (fun x => (hq x).2) hq1 (qh * c₀) (hconv q qh hqm hq) B β hβ hβB i X {x | ‖x - c‖ < r}
  refine hup.trans ?_
  rw [ENNReal.ofReal_mul (le_max_left _ _)]
  gcongr
  · exact le_max_right _ _
  · exact volume_normBall_le c hr

/-- **Fibrewise variance comparison** (L4847): with `Z = ∫ w > 0` and `m = ∫ f w / Z`,
`∫ (f - m)² w ≤ ∫ (f - a)² w` for every `a`. -/
theorem weighted_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {f w : α → ℝ}
    (hw : Integrable w μ) (hfw : Integrable (fun x => f x * w x) μ)
    (hf2w : Integrable (fun x => f x ^ 2 * w x) μ) (hZ : 0 < ∫ x, w x ∂μ) (a : ℝ) :
    ∫ x, (f x - (∫ y, f y * w y ∂μ) / ∫ y, w y ∂μ) ^ 2 * w x ∂μ ≤
      ∫ x, (f x - a) ^ 2 * w x ∂μ := by
  set Z := ∫ y, w y ∂μ
  set I := ∫ y, f y * w y ∂μ
  set S := ∫ y, f y ^ 2 * w y ∂μ
  have hexp : ∀ b : ℝ, ∫ x, (f x - b) ^ 2 * w x ∂μ = S - 2 * b * I + b ^ 2 * Z := by
    intro b
    have e : (fun x => (f x - b) ^ 2 * w x) =
        fun x => (f x ^ 2 * w x - 2 * b * (f x * w x)) + b ^ 2 * w x := by
      funext x; ring
    have i1 : Integrable (fun x => f x ^ 2 * w x - 2 * b * (f x * w x)) μ :=
      hf2w.sub (hfw.const_mul _)
    have i2 : Integrable (fun x => 2 * b * (f x * w x)) μ := hfw.const_mul _
    rw [e, integral_add i1 (hw.const_mul _), integral_sub hf2w i2, integral_const_mul,
      integral_const_mul]
  rw [hexp, hexp]
  have : S - 2 * (I / Z) * I + (I / Z) ^ 2 * Z + (I / Z - a) ^ 2 * Z =
      S - 2 * a * I + a ^ 2 * Z := by
    field_simp; ring
  nlinarith [mul_nonneg (sq_nonneg (I / Z - a)) hZ.le]

/-- **The cube double integral** (L4843–L4846):
`∫_Q∫_Q |φ(x) - φ(z)|² dν dν = 2 ν(Q) ∫_Q (φ - m_Q)² dν`, `m_Q = ∫_Q φ / ν(Q)`. -/
theorem double_cube_eq {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    {Q : Set Ω} {φ : Ω → ℝ} (hφ : Integrable φ ν) (hφ2 : Integrable (fun x => φ x ^ 2) ν) :
    ∫ x in Q, ∫ z in Q, (φ x - φ z) ^ 2 ∂ν ∂ν =
      2 * ν.real Q * ∫ x in Q, (φ x - (∫ y in Q, φ y ∂ν) / ν.real Q) ^ 2 ∂ν := by
  rw [cellPair_eq_double ν hφ hφ2]
  set p := ν.real Q
  set I := ∫ y in Q, φ y ∂ν
  set S := ∫ y in Q, φ y ^ 2 ∂ν
  rcases (measureReal_nonneg (μ := ν) (s := Q)).eq_or_lt with h0 | hpos
  · have hQ : ν Q = 0 := by
      rw [measureReal_def] at h0
      exact (ENNReal.toReal_eq_zero_iff _).1 h0.symm |>.resolve_right (measure_ne_top _ _)
    have hI : I = 0 := by simp only [I]; rw [Measure.restrict_eq_zero.2 hQ, integral_zero_measure]
    have hp0 : p = 0 := h0.symm
    rw [hI, hp0]
    ring
  · have i1 : IntegrableOn (fun x => φ x ^ 2 - 2 * (I / p) * φ x) Q ν :=
      hφ2.integrableOn.sub (hφ.integrableOn.const_mul _)
    have i2 : IntegrableOn (fun x => 2 * (I / p) * φ x) Q ν := hφ.integrableOn.const_mul _
    have e : (fun x => (φ x - I / p) ^ 2) = fun x => (φ x ^ 2 - 2 * (I / p) * φ x) + (I / p) ^ 2 := by
      funext x; ring
    rw [e, integral_add i1 (integrableOn_const (measure_ne_top _ _)),
      integral_sub hφ2.integrableOn i2, integral_const_mul, setIntegral_const, smul_eq_mul]
    rw [show (∫ a in Q, φ a ∂ν) = I from rfl, show (∫ a in Q, φ a ^ 2 ∂ν) = S from rfl,
      show ν.real Q = p from rfl]
    have hp : p ≠ 0 := hpos.ne'
    field_simp
    ring

/-- **Cells inside the cube** (L4843): for measurable `C, C' ⊆ Q`,
`∫_C∫_{C'} |Δφ|² dν dν ≤ ∫_Q∫_Q |Δφ|² dν dν`. -/
theorem double_cell_le_cube {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    {C C' Q : Set Ω} (hCQ : C ⊆ Q) (hC'Q : C' ⊆ Q) {φ : Ω → ℝ} (hφ : Measurable φ) {Mf : ℝ}
    (hφb : ∀ x, |φ x| ≤ Mf) :
    ∫ x in C, ∫ z in C', (φ x - φ z) ^ 2 ∂ν ∂ν ≤ ∫ x in Q, ∫ z in Q, (φ x - φ z) ^ 2 ∂ν ∂ν := by
  have hb : ∀ x z, (φ x - φ z) ^ 2 ≤ (2 * Mf) ^ 2 := by
    intro x z
    have h1 := abs_le.1 (hφb x)
    have h2 := abs_le.1 (hφb z)
    have : |φ x - φ z| ≤ 2 * Mf := by rw [abs_le]; constructor <;> linarith
    calc (φ x - φ z) ^ 2 = |φ x - φ z| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * Mf) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
  have hin : ∀ (A : Set Ω) x, Integrable (fun z => (φ x - φ z) ^ 2) (ν.restrict A) := by
    intro A x
    refine Integrable.of_bound ((measurable_const.sub hφ).pow_const 2).aestronglyMeasurable
      ((2 * Mf) ^ 2) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hb x z
  have hinm : ∀ (A : Set Ω), Measurable fun x => ∫ z in A, (φ x - φ z) ^ 2 ∂ν := by
    intro A
    have : Measurable (Function.uncurry fun x z => (φ x - φ z) ^ 2) :=
      ((hφ.comp measurable_fst).sub (hφ.comp measurable_snd)).pow_const 2
    exact this.stronglyMeasurable.integral_prod_right'.measurable
  have hbound : ∀ (A : Set Ω) x, ‖∫ z in A, (φ x - φ z) ^ 2 ∂ν‖ ≤ (2 * Mf) ^ 2 * ν.real A := by
    intro A x
    rw [Real.norm_of_nonneg (integral_nonneg fun z => sq_nonneg _)]
    calc ∫ z in A, (φ x - φ z) ^ 2 ∂ν ≤ ∫ _z in A, (2 * Mf) ^ 2 ∂ν :=
          integral_mono (hin A x) (integrableOn_const (measure_ne_top _ _)) fun z => hb x z
      _ = (2 * Mf) ^ 2 * ν.real A := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hout : ∀ (A A' : Set Ω), Integrable (fun x => ∫ z in A', (φ x - φ z) ^ 2 ∂ν)
      (ν.restrict A) := fun A A' =>
    Integrable.of_bound (hinm A').aestronglyMeasurable _
      (Filter.Eventually.of_forall fun x => hbound A' x)
  calc ∫ x in C, ∫ z in C', (φ x - φ z) ^ 2 ∂ν ∂ν ≤ ∫ x in C, ∫ z in Q, (φ x - φ z) ^ 2 ∂ν ∂ν :=
        integral_mono (hout C C') (hout C Q) fun x =>
          setIntegral_mono_set (hin Q x) (Filter.Eventually.of_forall fun z => sq_nonneg _)
            (Filter.Eventually.of_forall hC'Q)
    _ ≤ ∫ x in Q, ∫ z in Q, (φ x - φ z) ^ 2 ∂ν ∂ν :=
        setIntegral_mono_set (hout Q Q)
          (Filter.Eventually.of_forall fun x => integral_nonneg fun z => sq_nonneg _)
          (Filter.Eventually.of_forall hCQ)

end RieszPoincare.Providers.PeriodicBulk.Assembly4
