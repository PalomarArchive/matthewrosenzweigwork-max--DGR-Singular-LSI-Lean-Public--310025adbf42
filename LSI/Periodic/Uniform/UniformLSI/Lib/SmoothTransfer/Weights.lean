module

public import Mathlib
public import UniformLSI.Lib.SmoothTransfer.Defs
public import UniformLSI.Lib.SmoothTransfer.Calc
public import UniformLSI.Lib.ReplGap.Basic
public import UniformLSI.Lib.Poincare.Config

/-!
# Feature sums and the completed square

For a kernel with a finite feature representation `K(x - x') = c₀ + Σ_j λ_j φ_j(x) φ_j(x')`,
the Gibbs weight with kernel `S + K` factors as a constant times the weight of the tilted gas
`Q_r` times `e^{-F_r}`, where `F_r = (β/2N) Σ_j λ_j (s_j - N r(φ_j))²` and `s_j = Σ_i φ_j(x_i)`.
Consequently `P = e^{-F_r} Q_r / Q_r(e^{-F_r})`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.SmoothTransfer

open UniformLSI UniformLSI.Lib.ReplGap UniformLSI.Lib.GroundState

variable {d N : ℕ}

/-- `s_j(X) = Σ_i φ_j(x_i)`. -/
noncomputable def featSum {ι : Type*} (φ : ι → Torus d → ℝ) (j : ι) (X : Config d N) : ℝ :=
  ∑ i, φ j (X i)

/-- `F_ρ(X) = (β/2N) Σ_j λ_j (s_j(X) - N ρ_j)²`. -/
noncomputable def tiltPot {ι : Type*} [Fintype ι] (β : ℝ) (lam : ι → ℝ)
    (φ : ι → Torus d → ℝ) (ρ : ι → ℝ) (X : Config d N) : ℝ :=
  β / (2 * N) * ∑ j, lam j * (featSum φ j X - N * ρ j) ^ 2

/-! ### Bounded measurable helpers -/

theorem bm_of_isSmoothTest {f : Config d N → ℝ} (hf : IsSmoothTest f) : BM f :=
  ⟨measurable_of_isSmoothTest hf, exists_bound_of_isSmoothTest hf⟩

theorem continuous_gradient_lift {f : Config d N → ℝ} (hf : IsSmoothTest f) :
    Continuous (gradient (f ∘ coverProj)) :=
  (LinearIsometryEquiv.continuous _).comp (hf.continuous_fderiv (by simp))

theorem measurable_labeledGradient {f : Config d N → ℝ} (hf : IsSmoothTest f) :
    Measurable (labeledGradient f hf) := by
  have : labeledGradient f hf = gradient (f ∘ coverProj) ∘ coverRep := rfl
  rw [this]
  exact (continuous_gradient_lift hf).measurable.comp Calculus.measurable_coverRep

theorem exists_bound_labeledGradient {f : Config d N → ℝ} (hf : IsSmoothTest f) :
    ∃ C, ∀ X, ‖labeledGradient f hf X‖ ≤ C :=
  Poincare.exists_bound_comp_coverRep _ (continuous_gradient_lift hf)

theorem bm_normSq_labeledGradient {f : Config d N → ℝ} (hf : IsSmoothTest f) :
    BM (fun X => ‖labeledGradient f hf X‖ ^ 2) := by
  obtain ⟨C, hC⟩ := exists_bound_labeledGradient hf
  refine ⟨(measurable_labeledGradient hf).norm.pow_const 2, C ^ 2, fun X => ?_⟩
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC X) 2

theorem bm_featSum {ι : Type*} {φ : ι → Torus d → ℝ} (hφc : ∀ j, Continuous (φ j)) (j : ι) :
    BM (featSum (N := N) φ j) := by
  obtain ⟨M, -, hM⟩ := exists_abs_le_of_continuous (hφc j)
  unfold featSum
  exact BM.sum Finset.univ fun i _ => ⟨(hφc j).measurable.comp (measurable_pi_apply i), M,
    fun X => hM _⟩

theorem integrable_of_continuous_prob {φ : Torus d → ℝ} (hφ : Continuous φ)
    (r : Measure (Torus d)) [IsProbabilityMeasure r] : Integrable φ r := by
  obtain ⟨M, -, hM⟩ := exists_abs_le_of_continuous hφ
  exact Integrable.of_bound hφ.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)

/-! ### Integrals against `repLaw` -/

theorem integral_repLaw {g : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ}
    (hWm : Measurable (gibbsWeight g β q)) (hW0 : ∀ X, 0 ≤ gibbsWeight g β q X)
    (G : Config d N → ℝ) :
    ∫ X, G X ∂repLaw g β q = ∫ X, gibbsWeight g β q X /
      (∫ Y, gibbsWeight g β q Y ∂configHaar d N) * G X ∂configHaar d N := by
  unfold repLaw
  have hm : Measurable fun X => ENNReal.ofReal
      (gibbsWeight g β q X / ∫ Y, gibbsWeight g β q Y ∂configHaar d N) :=
    ENNReal.measurable_ofReal.comp (hWm.div_const _)
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (div_nonneg (hW0 X) (integral_nonneg hW0))]

theorem repLaw_Z_ne_zero {g : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ}
    [IsProbabilityMeasure (repLaw g β q)]
    (hWm : Measurable (gibbsWeight g β q)) (hW0 : ∀ X, 0 ≤ gibbsWeight g β q X) :
    (∫ Y, gibbsWeight g β q Y ∂configHaar d N) ≠ 0 := by
  intro h0
  have h1 := integral_repLaw hWm hW0 (fun _ => (1 : ℝ))
  rw [h0] at h1
  simp at h1

/-- Reweighting: if `W₁ = C W₂ e^{-F}` then `P₁ = e^{-F} P₂ / P₂(e^{-F})`. -/
theorem integral_repLaw_reweight {g₁ g₂ : Torus d → ℝ} {β : ℝ} {q₁ q₂ : Fin N → Torus d → ℝ}
    [IsProbabilityMeasure (repLaw g₁ β q₁)] [IsProbabilityMeasure (repLaw g₂ β q₂)]
    (hW₁m : Measurable (gibbsWeight g₁ β q₁)) (hW₁0 : ∀ X, 0 ≤ gibbsWeight g₁ β q₁ X)
    (hW₂m : Measurable (gibbsWeight g₂ β q₂)) (hW₂0 : ∀ X, 0 ≤ gibbsWeight g₂ β q₂ X)
    {F : Config d N → ℝ} {C : ℝ}
    (hW : ∀ X, gibbsWeight g₁ β q₁ X = C * gibbsWeight g₂ β q₂ X * Real.exp (-F X))
    (G : Config d N → ℝ) :
    ∫ X, G X ∂repLaw g₁ β q₁ =
      (∫ X, G X * Real.exp (-F X) ∂repLaw g₂ β q₂) / ∫ X, Real.exp (-F X) ∂repLaw g₂ β q₂ := by
  have hZ₁ := repLaw_Z_ne_zero hW₁m hW₁0
  have hZ₂ := repLaw_Z_ne_zero hW₂m hW₂0
  obtain ⟨Z₁, hZ₁d⟩ : ∃ Z, (∫ Y, gibbsWeight g₁ β q₁ Y ∂configHaar d N) = Z := ⟨_, rfl⟩
  obtain ⟨Z₂, hZ₂d⟩ : ∃ Z, (∫ Y, gibbsWeight g₂ β q₂ Y ∂configHaar d N) = Z := ⟨_, rfl⟩
  rw [hZ₁d] at hZ₁
  rw [hZ₂d] at hZ₂
  have key : ∀ G : Config d N → ℝ, ∫ X, G X ∂repLaw g₁ β q₁ =
      C * Z₂ / Z₁ * ∫ X, G X * Real.exp (-F X) ∂repLaw g₂ β q₂ := by
    intro G
    rw [integral_repLaw hW₁m hW₁0, integral_repLaw hW₂m hW₂0, hZ₁d, hZ₂d,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only
    rw [hW X]
    field_simp
  have h1 := key (fun _ => 1)
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul] at h1
  have hE : (∫ X, Real.exp (-F X) ∂repLaw g₂ β q₂) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h1; exact one_ne_zero h1
  rw [key G, eq_div_iff hE]
  calc C * Z₂ / Z₁ * (∫ X, G X * Real.exp (-F X) ∂repLaw g₂ β q₂) *
        (∫ X, Real.exp (-F X) ∂repLaw g₂ β q₂) =
      (C * Z₂ / Z₁ * ∫ X, Real.exp (-F X) ∂repLaw g₂ β q₂) *
        ∫ X, G X * Real.exp (-F X) ∂repLaw g₂ β q₂ := by ring
    _ = _ := by rw [← h1, one_mul]

/-! ### The completed square -/

section Square

variable {ι : Type*} [Fintype ι] {lam : ι → ℝ} {φ : ι → Torus d → ℝ} {c₀ : ℝ}

theorem kernel_even_of_rep {K : Torus d → ℝ}
    (hK : ∀ x x', K (x - x') = c₀ + ∑ j, lam j * φ j x * φ j x') (z : Torus d) :
    K (-z) = K z := by
  have h1 := hK 0 z
  have h2 := hK z 0
  rw [zero_sub] at h1
  rw [sub_zero] at h2
  rw [h1, h2]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem two_mul_pairEnergy {g : Torus d → ℝ} (hg : ∀ z, g (-z) = g z) (X : Config d N) :
    2 * pairEnergy g X = ∑ i, ∑ j, g (X i - X j) - N * g 0 := by
  have hsplit : ∀ i j : Fin N, g (X i - X j) =
      (if i < j then g (X i - X j) else 0) + (if j < i then g (X j - X i) else 0) +
        (if i = j then g 0 else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp only [h, ↓reduceIte, not_lt.2 h.le, h.ne, add_zero]
    · subst h; simp only [lt_irrefl, ↓reduceIte, sub_self, zero_add]
    · have h' : X i - X j = -(X j - X i) := by abel
      simp only [h, ↓reduceIte, not_lt.2 h.le, h.ne', zero_add, add_zero]
      rw [h', hg]
  have hsum : ∑ i, ∑ j, g (X i - X j) =
      pairEnergy g X + (∑ i : Fin N, ∑ j : Fin N, if j < i then g (X j - X i) else 0) +
        ∑ i : Fin N, ∑ j : Fin N, (if i = j then g 0 else 0) := by
    unfold pairEnergy
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hsplit i j
  have hswap : (∑ i : Fin N, ∑ j : Fin N, if j < i then g (X j - X i) else 0) =
      pairEnergy g X := by
    unfold pairEnergy
    rw [Finset.sum_comm]
  have hdiag : (∑ i : Fin N, ∑ j : Fin N, (if i = j then g 0 else 0)) = N * g 0 := by
    simp [Finset.sum_ite_eq]
  rw [hsum, hswap, hdiag]
  ring

theorem convMeas_rep {K : Torus d → ℝ}
    (hK : ∀ x x', K (x - x') = c₀ + ∑ j, lam j * φ j x * φ j x') (hφc : ∀ j, Continuous (φ j))
    (r : Measure (Torus d)) [IsProbabilityMeasure r] (x : Torus d) :
    convMeas K r x = c₀ + ∑ j, lam j * φ j x * ∫ y, φ j y ∂r := by
  unfold convMeas
  simp_rw [hK x]
  have hi : ∀ j, Integrable (fun y => lam j * φ j x * φ j y) r := fun j =>
    (integrable_of_continuous_prob (hφc j) r).const_mul _
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => hi j),
    integral_finsetSum _ fun j _ => hi j]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]

theorem sum_sum_rep {K : Torus d → ℝ}
    (hK : ∀ x x', K (x - x') = c₀ + ∑ j, lam j * φ j x * φ j x') (X : Config d N) :
    ∑ i, ∑ i', K (X i - X i') = N ^ 2 * c₀ + ∑ j, lam j * featSum φ j X ^ 2 := by
  calc ∑ i, ∑ i', K (X i - X i')
      = ∑ i, ∑ i', (c₀ + ∑ j, lam j * φ j (X i) * φ j (X i')) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => hK _ _
    _ = (∑ _i : Fin N, ∑ _i' : Fin N, c₀) +
        ∑ i, ∑ i', ∑ j, lam j * φ j (X i) * φ j (X i') := by
        simp only [Finset.sum_add_distrib]
    _ = N ^ 2 * c₀ + ∑ j, lam j * featSum φ j X ^ 2 := by
        congr 1
        · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        · calc ∑ i, ∑ i', ∑ j, lam j * φ j (X i) * φ j (X i')
              = ∑ i, ∑ j, ∑ i', lam j * φ j (X i) * φ j (X i') :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ j, ∑ i, ∑ i', lam j * φ j (X i) * φ j (X i') := Finset.sum_comm
            _ = ∑ j, lam j * featSum φ j X ^ 2 := Finset.sum_congr rfl fun j _ => by
                unfold featSum
                rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i' _ => by ring

theorem pairEnergy_add (g h : Torus d → ℝ) (X : Config d N) :
    pairEnergy (fun z => g z + h z) X = pairEnergy g X + pairEnergy h X := by
  unfold pairEnergy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- The Gibbs weight with kernel `S + K` is `C · W_{Q_r} · e^{-F_r}`. -/
theorem gibbsWeight_factor (hN : 0 < N) {S K : Torus d → ℝ} (hKc : Continuous K) (β : ℝ)
    {q : Fin N → Torus d → ℝ} (hq0 : ∀ i x, 0 ≤ q i x) (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1)
    (hK : ∀ x x', K (x - x') = c₀ + ∑ j, lam j * φ j x * φ j x') (hφc : ∀ j, Continuous (φ j))
    (r : Measure (Torus d)) [IsProbabilityMeasure r] :
    ∃ C, ∀ X : Config d N, gibbsWeight (fun z => S z + K z) β q X =
      C * gibbsWeight S β (tiltRef K β q r) X *
        Real.exp (-tiltPot β lam φ (fun j => ∫ y, φ j y ∂r) X) := by
  set ρ : ι → ℝ := fun j => ∫ y, φ j y ∂r with hρ
  set Z : Fin N → ℝ := fun i => ∫ z, q i z * Real.exp (-β * convMeas K r z) ∂torusHaar d
    with hZ
  have hZpos : ∀ i, 0 < Z i := fun i =>
    tiltZ_pos hKc β (fun i => ae_of_all _ (hq0 i)) hq1 r i
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  set E₀ : ℝ := β * N / 2 * c₀ + β / 2 * K 0 + β * N / 2 * ∑ j, lam j * ρ j ^ 2 with hE₀
  refine ⟨(∏ i, Z i) * Real.exp E₀, fun X => ?_⟩
  have hpK : 2 * pairEnergy K X = N ^ 2 * c₀ + ∑ j, lam j * featSum φ j X ^ 2 - N * K 0 := by
    rw [two_mul_pairEnergy (kernel_even_of_rep hK), sum_sum_rep hK]
  have hconv : ∑ i, -β * convMeas K r (X i) =
      -β * (N * c₀ + ∑ j, lam j * ρ j * featSum φ j X) := by
    simp_rw [convMeas_rep hK hφc r]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold featSum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hF : tiltPot β lam φ ρ X = β / (2 * N) * ∑ j, lam j * featSum φ j X ^ 2 -
      β * ∑ j, lam j * ρ j * featSum φ j X + β * N / 2 * ∑ j, lam j * ρ j ^ 2 := by
    unfold tiltPot
    have : ∀ j, lam j * (featSum φ j X - N * ρ j) ^ 2 = lam j * featSum φ j X ^ 2 -
        2 * N * (lam j * ρ j * featSum φ j X) + N ^ 2 * (lam j * ρ j ^ 2) := fun j => by ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    field_simp
  have hprod : ∏ i, tiltRef K β q r i (X i) =
      (∏ i, q i (X i)) * Real.exp (∑ i, -β * convMeas K r (X i)) / ∏ i, Z i := by
    unfold tiltRef
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Real.exp_sum]
  have hexp : -(β / N) * pairEnergy (fun z => S z + K z) X =
      -(β / N) * pairEnergy S X + (∑ i, -β * convMeas K r (X i)) +
        -tiltPot β lam φ ρ X + E₀ := by
    rw [pairEnergy_add, hconv, hF, hE₀]
    have : pairEnergy K X = (N ^ 2 * c₀ + ∑ j, lam j * featSum φ j X ^ 2 - N * K 0) / 2 := by
      linarith
    rw [this]
    field_simp
    ring
  unfold gibbsWeight
  rw [hprod, hexp]
  have hZne : (∏ i, Z i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (hZpos i).ne'
  rw [Real.exp_add, Real.exp_add, Real.exp_add]
  field_simp

end Square

end UniformLSI.Lib.SmoothTransfer
