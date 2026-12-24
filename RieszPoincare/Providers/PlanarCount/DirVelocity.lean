module

public import RieszPoincare.Providers.PlanarCount.LineCalc
public import RieszPoincare.Providers.PlanarMain.Count.ABounds
public import RieszPoincare.Providers.PlanarMain.Count.RankEnum

@[expose] public section

/-!
# The weighted velocity of App. B.3 (`V_i = a₀(t_i) W_i`) and its divergence

Oriented coordinates `t_i = {o · x_{i,k₀}} ∈ [0,1)`; `W_i = A_i + B_i + 3/2` (`roughVelocity`),
`V_i = a(t_i) W_i` and the a.e. divergence
`D_i = a'(t_i) W_i + a(t_i) (A_i' - #\{j ≠ i\}/N)`.

* `sum_div_lower` (`eq:rough-a-occupation`): with `m ≤ a ≤ M` and `a' - σ a ≥ -K₀`,
  `∑_i (D_i - σ(t_i) V_i) ≥ m J e^{-λ} (n_ℓ - log J/λ)_+ - N (3 K₀ + 2 M)`;
* `velA_rank` (`eq:rank` with the integrating factor):
  `V_j - V_i ≥ m k/N - (2M + 3K) δ` along the positive arc;
* `integratingFactor_arc`: `a₀(y) - a₀(x) ≥ -L e^L {y - x}`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Finset
open scoped ENNReal ContDiff Topology
open RieszPoincare.Providers.Planar (binRamp binCorr rankCorr binIndex delWeights roughVelocity
  softmaxWeight binCountDel integratingFactor arcCount)

namespace RieszPoincare.Providers.PlanarCount

variable {d N : ℕ}

/-- Oriented coordinate `t_j = {o · x_{j,k}} ∈ [0,1)`. -/
noncomputable def oCoord (o : ℝ) (k : Fin d) (X : Configuration d N) (j : Fin N) : ℝ :=
  Int.fract (o * (AddCircle.equivIco (1 : ℝ) 0 (X j k) : ℝ))

lemma oCoord_mem (o : ℝ) (k : Fin d) (X : Configuration d N) (j : Fin N) :
    0 ≤ oCoord o k X j ∧ oCoord o k X j < 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

lemma measurable_oCoord (o : ℝ) (k : Fin d) :
    Measurable (fun X : Configuration d N => oCoord o k X) := by
  refine measurable_pi_lambda _ fun j => ?_
  unfold oCoord
  exact (measurable_fract (R := ℝ)).comp (measurable_const.mul
    (measurable_subtype_coe.comp ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp
      ((measurable_pi_apply k).comp (measurable_pi_apply j)))))

lemma oCoord_lineCfg_self {o : ℝ} (ho : o = 1 ∨ o = -1) (k : Fin d) (X : Configuration d N)
    (i : Fin N) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    oCoord o k (lineCfg X i k ((o * u : ℝ) : UnitAddCircle)) i = u := by
  unfold oCoord
  rw [lineCfg_apply_self, Function.update_self, rep_coe]
  rw [Int.fract_eq_iff]
  refine ⟨hu0, hu1, ?_⟩
  rcases ho with rfl | rfl
  · exact ⟨-⌊1 * u⌋, by unfold Int.fract; push_cast; ring⟩
  · exact ⟨⌊-1 * u⌋, by unfold Int.fract; push_cast; ring⟩

lemma oCoord_lineCfg_ne (o : ℝ) (k : Fin d) (X : Configuration d N) {i j : Fin N} (h : j ≠ i)
    (θ : UnitAddCircle) : oCoord o k (lineCfg X i k θ) j = oCoord o k X j := by
  unfold oCoord; rw [lineCfg_apply_ne X k θ h]

lemma oCoord_lineCfg {o : ℝ} (ho : o = 1 ∨ o = -1) (k : Fin d) (X : Configuration d N)
    (i : Fin N) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    oCoord o k (lineCfg X i k ((o * u : ℝ) : UnitAddCircle)) =
      Function.update (oCoord o k X) i u := by
  funext j
  by_cases hj : j = i
  · subst hj; rw [Function.update_self, oCoord_lineCfg_self ho k X j hu0 hu1]
  · rw [Function.update_of_ne hj, oCoord_lineCfg_ne o k X hj]

/-! ### The velocity and its divergence as functions of the oriented coordinates -/

/-- `V_i = a(t_i) W_i`. -/
noncomputable def velA (a : ℝ → ℝ) (J : ℕ) [NeZero J] (lam : ℝ) (t : Fin N → ℝ) (i : Fin N) :
    ℝ :=
  a (t i) * roughVelocity J lam t i

/-- The a.e. divergence `D_i = a'(t_i) W_i + a(t_i) (A_i' - #{j ≠ i}/N)`. -/
noncomputable def divA (a a' : ℝ → ℝ) (J : ℕ) [NeZero J] (lam : ℝ) (t : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  a' (t i) * roughVelocity J lam t i +
    a (t i) * (binCorrDeriv J (delWeights J lam t i) (t i) -
      (N : ℝ)⁻¹ * ((univ.erase i).card : ℝ))

lemma measurable_binIndex (J : ℕ) [NeZero J] : Measurable (binIndex J) := by
  have : binIndex J = (fun n : ℕ => (⟨min n (J - 1), by have := NeZero.pos J; omega⟩ : Fin J)) ∘
      (fun x : ℝ => Nat.floor ((J : ℝ) * x)) := rfl
  rw [this]
  exact measurable_from_nat.comp (Nat.measurable_floor.comp (measurable_const.mul measurable_id))

lemma measurable_delWeights (J : ℕ) [NeZero J] (lam : ℝ) (i : Fin N) (ℓ : Fin J) :
    Measurable (fun t : Fin N → ℝ => delWeights J lam t i ℓ) := by
  have : (fun t : Fin N → ℝ => delWeights J lam t i ℓ) =
      (fun b : Fin N → Fin J => softmaxWeight lam (binCountDel b i) ℓ) ∘
        (fun t : Fin N → ℝ => fun k => binIndex J (t k)) := rfl
  rw [this]
  exact (measurable_of_countable _).comp
    (measurable_pi_lambda _ fun k => (measurable_binIndex J).comp (measurable_pi_apply k))

lemma measurable_roughVelocity (J : ℕ) [NeZero J] (lam : ℝ) (i : Fin N) :
    Measurable (fun t : Fin N → ℝ => roughVelocity J lam t i) := by
  unfold roughVelocity binCorr rankCorr
  refine ((Finset.measurable_sum _ fun ℓ _ => (measurable_delWeights J lam i ℓ).mul
    ((continuous_binRamp J ℓ).measurable.comp (measurable_pi_apply i))).sub
      (measurable_pi_apply i)).add ?_ |>.add measurable_const
  exact measurable_const.mul (Finset.measurable_sum _ fun j _ => measurable_const.sub
    ((measurable_fract (R := ℝ)).comp ((measurable_pi_apply i).sub (measurable_pi_apply j))))

lemma measurable_velA {a : ℝ → ℝ} (ha : Measurable a) (J : ℕ) [NeZero J] (lam : ℝ)
    (i : Fin N) : Measurable (fun t : Fin N → ℝ => velA a J lam t i) :=
  (ha.comp (measurable_pi_apply i)).mul (measurable_roughVelocity J lam i)

lemma measurable_divA {a a' : ℝ → ℝ} (ha : Measurable a) (ha' : Measurable a') (J : ℕ)
    [NeZero J] (lam : ℝ) (i : Fin N) : Measurable (fun t : Fin N → ℝ => divA a a' J lam t i) := by
  unfold divA
  refine ((ha'.comp (measurable_pi_apply i)).mul (measurable_roughVelocity J lam i)).add
    ((ha.comp (measurable_pi_apply i)).mul ?_)
  refine Measurable.sub ?_ measurable_const
  unfold binCorrDeriv
  refine (Finset.measurable_sum _ fun ℓ _ => (measurable_delWeights J lam i ℓ).mul
    ((measurable_rampDeriv J ℓ).comp (measurable_pi_apply i))).sub measurable_const

lemma delWeights_update (J : ℕ) [NeZero J] (lam : ℝ) (t : Fin N → ℝ) (i : Fin N) (u : ℝ) :
    delWeights J lam (Function.update t i u) i = delWeights J lam t i := by
  unfold delWeights binCountDel
  congr 1; funext ℓ
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hj, h⟩; exact ⟨hj, by rwa [Function.update_of_ne hj] at h⟩
  · rintro ⟨hj, h⟩; exact ⟨hj, by rwa [Function.update_of_ne hj]⟩

/-- Along the line of particle `i`, `W_i` is `G(u) + N⁻¹ ∑_{j ≠ i} (1/2 - {u - t_j})`. -/
lemma roughVelocity_update (J : ℕ) [NeZero J] (lam : ℝ) (t : Fin N → ℝ) (i : Fin N) (u : ℝ) :
    roughVelocity J lam (Function.update t i u) i =
      (binCorr J (delWeights J lam t i) u + 3 / 2) +
        (N : ℝ)⁻¹ * ∑ j ∈ univ.erase i, (1 / 2 - Int.fract (u - t j)) := by
  unfold roughVelocity rankCorr
  rw [delWeights_update, Function.update_self]
  have : ∀ j ∈ univ.erase i, Int.fract (u - Function.update t i u j) = Int.fract (u - t j) :=
    fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Finset.sum_congr rfl fun j hj => by rw [this j hj]]
  ring

/-! ### `eq:rough-a-occupation` -/

theorem sum_div_lower (a a' σ : ℝ → ℝ) {m M K₀ : ℝ} (hm : 0 < m) (haM : ∀ x, m ≤ a x ∧ a x ≤ M)
    (hK₀ : 0 ≤ K₀) (ha' : ∀ x, -K₀ ≤ a' x - σ x * a x)
    (J : ℕ) [NeZero J] (lam : ℝ) (hlam : 0 < lam) (t : Fin N → ℝ) (ht : ∀ k, 0 ≤ t k ∧ t k < 1)
    (hg : ∀ k, t k ∉ binGrid J) (ℓ₀ : Fin J) :
    m * J * Real.exp (-lam) *
        max (RieszPoincare.Providers.Planar.binCount (fun k => binIndex J (t k)) ℓ₀ -
          Real.log J / lam) 0 - N * (3 * K₀ + 2 * M) ≤
      ∑ i, (divA a a' J lam t i - σ (t i) * velA a J lam t i) := by
  have hne : Nonempty (Fin J) := ⟨⟨0, NeZero.pos J⟩⟩
  have hocc := RieszPoincare.Providers.Planar.rough_delete_occupation
    (fun k => binIndex J (t k)) lam hlam ℓ₀
  simp only [Fintype.card_fin] at hocc
  have hper : ∀ i, m * J * softmaxWeight lam (binCountDel (fun k => binIndex J (t k)) i)
      (binIndex J (t i)) - (3 * K₀ + 2 * M) ≤ divA a a' J lam t i - σ (t i) * velA a J lam t i := by
    intro i
    obtain ⟨-, -, hW0, hW3⟩ := RieszPoincare.Providers.Planar.rough_velocity_bounds J lam t ht i
    obtain ⟨ham, haM'⟩ := haM (t i)
    have hderiv := binCorrDeriv_eq J (delWeights J lam t i) (ht i).1 (ht i).2 (hg i)
    have hp0 : 0 ≤ delWeights J lam t i (binIndex J (t i)) :=
      RieszPoincare.Providers.Planar.softmaxWeight_nonneg _ _ _
    have hcard : (N : ℝ)⁻¹ * ((univ.erase i).card : ℝ) ≤ 1 := by
      have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos i
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [inv_mul_le_iff₀ hN]
      have : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
      linarith
    have hcard0 : 0 ≤ (N : ℝ)⁻¹ * ((univ.erase i).card : ℝ) := by positivity
    unfold divA velA
    rw [hderiv]
    change m * J * delWeights J lam t i (binIndex J (t i)) - _ ≤ _
    have h1 : -(3 * K₀) ≤ (a' (t i) - σ (t i) * a (t i)) * roughVelocity J lam t i := by
      rcases le_or_gt 0 (a' (t i) - σ (t i) * a (t i)) with h | h
      · nlinarith [ha' (t i)]
      · nlinarith [ha' (t i)]
    have h2 : m * J * delWeights J lam t i (binIndex J (t i)) ≤
        a (t i) * (J * delWeights J lam t i (binIndex J (t i))) := by
      have : 0 ≤ (J : ℝ) * delWeights J lam t i (binIndex J (t i)) := by positivity
      nlinarith
    have h3 : -(2 * M) ≤ a (t i) * (-1 - (N : ℝ)⁻¹ * ((univ.erase i).card : ℝ)) := by
      nlinarith
    nlinarith
  calc m * J * Real.exp (-lam) * max (RieszPoincare.Providers.Planar.binCount
          (fun k => binIndex J (t k)) ℓ₀ - Real.log J / lam) 0 - N * (3 * K₀ + 2 * M)
        ≤ m * J * ∑ i, softmaxWeight lam (binCountDel (fun k => binIndex J (t k)) i)
            (binIndex J (t i)) - N * (3 * K₀ + 2 * M) := by
          have hmJ : 0 ≤ m * J := by positivity
          have := mul_le_mul_of_nonneg_left hocc hmJ
          linarith
      _ = ∑ i, (m * J * softmaxWeight lam (binCountDel (fun k => binIndex J (t k)) i)
            (binIndex J (t i)) - (3 * K₀ + 2 * M)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hper i

/-! ### `eq:rank` with the integrating factor -/

theorem velA_rank (a : ℝ → ℝ) {m M Ka : ℝ} (hm : 0 < m) (haM : ∀ x, m ≤ a x ∧ a x ≤ M)
    (hKa : 0 ≤ Ka) (harc : ∀ x y, -Ka * Int.fract (y - x) ≤ a y - a x)
    (J : ℕ) [NeZero J] (lam : ℝ) (hlam : 0 ≤ lam) (t : Fin N → ℝ) (ht : ∀ k, 0 ≤ t k ∧ t k < 1)
    (i j : Fin N) :
    m * (arcCount t i j : ℝ) / N - (2 * M + 3 * Ka) * Int.fract (t j - t i) ≤
      velA a J lam t j - velA a J lam t i := by
  have hW := RieszPoincare.Providers.Planar.rough_rank J lam hlam t ht i j
  change (arcCount t i j : ℝ) / N - 2 * Int.fract (t j - t i) ≤ _ at hW
  obtain ⟨-, -, hWi0, hWi3⟩ := RieszPoincare.Providers.Planar.rough_velocity_bounds J lam t ht i
  set δ := Int.fract (t j - t i)
  have hδ : 0 ≤ δ := Int.fract_nonneg _
  have hk : 0 ≤ (arcCount t i j : ℝ) / N := by positivity
  have hmM : m ≤ M := (haM 0).1.trans (haM 0).2
  set Wi := roughVelocity J lam t i
  set Wj := roughVelocity J lam t j
  have h1 : m * (arcCount t i j : ℝ) / N - 2 * M * δ ≤ a (t j) * (Wj - Wi) := by
    obtain ⟨hl, hu⟩ := haM (t j)
    rw [mul_div_assoc]
    rcases le_or_gt 0 (Wj - Wi) with h | h
    · nlinarith
    · nlinarith
  have h2 : -(3 * Ka * δ) ≤ (a (t j) - a (t i)) * Wi := by
    have := harc (t i) (t j)
    rcases le_or_gt 0 (a (t j) - a (t i)) with h | h
    · nlinarith
    · nlinarith
  unfold velA
  nlinarith

/-- The integrating factor along a positive arc: `a₀(y) - a₀(x) ≥ -L e^L {y - x}`. -/
theorem integratingFactor_arc (σ : ℝ → ℝ) (hσc : Continuous σ) (hσ0 : ∀ t, 0 ≤ σ t)
    (hσp : Function.Periodic σ 1) (x y : ℝ) :
    -((∫ u in (0 : ℝ)..1, σ u) * Real.exp (∫ u in (0 : ℝ)..1, σ u)) * Int.fract (y - x) ≤
      integratingFactor σ (∫ u in (0 : ℝ)..1, σ u) y -
        integratingFactor σ (∫ u in (0 : ℝ)..1, σ u) x := by
  have hper := RieszPoincare.Providers.Planar.integratingFactor_periodic σ hσc hσp
  have hmono : Monotone fun z => integratingFactor σ (∫ u in (0 : ℝ)..1, σ u) z +
      ((∫ u in (0 : ℝ)..1, σ u) * Real.exp (∫ u in (0 : ℝ)..1, σ u)) * z := by
    refine monotone_of_hasDerivAt_nonneg
      (f' := fun z => integratingFactor σ (∫ u in (0 : ℝ)..1, σ u) z *
        (σ z - ∫ u in (0 : ℝ)..1, σ u) +
        (∫ u in (0 : ℝ)..1, σ u) * Real.exp (∫ u in (0 : ℝ)..1, σ u)) (fun z => ?_) (fun z => ?_)
    · exact (RieszPoincare.Providers.Planar.integratingFactor_hasDerivAt σ hσc _ z).add
        (((hasDerivAt_id z).const_mul _).congr_deriv (by simp))
    · have := RieszPoincare.Providers.Planar.integratingFactor_deriv_lower σ hσc hσ0 hσp z
      simp only [Pi.zero_apply]
      linarith
  have hδ : Int.fract (y - x) = y - x - ⌊y - x⌋ := rfl
  have hy : integratingFactor σ (∫ u in (0 : ℝ)..1, σ u) y =
      integratingFactor σ (∫ u in (0 : ℝ)..1, σ u) (x + Int.fract (y - x)) := by
    rw [hδ, show x + (y - x - ⌊y - x⌋) = y - (⌊y - x⌋ : ℤ) * (1 : ℝ) by ring]
    exact (hper.sub_int_mul_eq ⌊y - x⌋).symm
  have := hmono (le_add_of_nonneg_right (Int.fract_nonneg (y - x)) : x ≤ x + Int.fract (y - x))
  simp only at this
  rw [hy]
  nlinarith

end RieszPoincare.Providers.PlanarCount
