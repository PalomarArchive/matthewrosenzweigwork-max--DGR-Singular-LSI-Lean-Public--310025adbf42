module

public import Mathlib
public import UniformLSI.Lib.CondPI.Trig
public import UniformLSI.Lib.Kernel.ThetaBounds
public import UniformLSI.Lib.GroundState.Defs

/-!
# The Fejér kernel on `𝕋^d`

`fejer1 n = |D_n|²/(n+1)` with `D_n = Σ_{m=0}^{n} e_m` on the circle, and
`fejer n z = Π_j fejer1 n (z_j)` on `𝕋^d`. It is a nonnegative trigonometric polynomial of mass
one whose mass outside `{‖z‖ < δ}` is at most `d/(4(n+1)δ²)`.
-/

@[expose] public section

open MeasureTheory Complex

namespace UniformLSI.Lib.CondPI

open UniformLSI UniformLSI.Lib.GroundState

variable {d : ℕ}

/-! ### One dimension -/

/-- Dirichlet sum `D_n(t) = Σ_{m=0}^{n} e^{2πimt}`. -/
noncomputable def dirichlet (n : ℕ) (t : UnitAddCircle) : ℂ :=
  ∑ m ∈ Finset.range (n + 1), fourier (m : ℤ) t

/-- One-dimensional Fejér kernel `|D_n|²/(n+1)`. -/
noncomputable def fejer1 (n : ℕ) (t : UnitAddCircle) : ℝ := ‖dirichlet n t‖ ^ 2 / (n + 1)

theorem fejer1_nonneg (n : ℕ) (t : UnitAddCircle) : 0 ≤ fejer1 n t := by
  unfold fejer1; positivity

theorem continuous_dirichlet (n : ℕ) : Continuous (dirichlet n) := by
  unfold dirichlet
  exact continuous_finsetSum _ fun m _ => (fourier (m : ℤ)).continuous

theorem continuous_fejer1 (n : ℕ) : Continuous (fejer1 n) := by
  unfold fejer1
  exact ((continuous_dirichlet n).norm.pow 2).div_const _

theorem fejer1_eq_sum (n : ℕ) (t : UnitAddCircle) :
    (fejer1 n t : ℂ) = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
      (1 / (n + 1 : ℂ)) * fourier ((a : ℤ) - b) t := by
  have h1 : ((‖dirichlet n t‖ ^ 2 : ℝ) : ℂ) = dirichlet n t * (starRingEnd ℂ) (dirichlet n t) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : dirichlet n t * (starRingEnd ℂ) (dirichlet n t) =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), fourier ((a : ℤ) - b) t := by
    unfold dirichlet
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← fourier_neg, ← fourier_add, sub_eq_add_neg]
  unfold fejer1
  rw [Complex.ofReal_div, h1, h2, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  push_cast
  ring

theorem integrable_fourier_haar (m : ℤ) :
    Integrable (fun t => fourier m t) (AddCircle.haarAddCircle : Measure UnitAddCircle) :=
  Integrable.of_bound (fourier m).continuous.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun t => by simp)

theorem integral_fejer1 (n : ℕ) :
    ∫ t, fejer1 n t ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) = 1 := by
  have h : ∫ t, (fejer1 n t : ℂ) ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) = 1 := by
    simp_rw [fejer1_eq_sum]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (integrable_fourier_haar _).const_mul _]
    simp_rw [integral_finsetSum _ fun b _ => (integrable_fourier_haar _).const_mul _,
      integral_const_mul, Port.integral_fourier_haar]
    have inner : ∀ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        1 / (n + 1 : ℂ) * (if ((a : ℤ) - b) = 0 then 1 else 0) = 1 / (n + 1 : ℂ) := by
      intro a ha
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        have : (a : ℤ) - b ≠ 0 := by omega
        simp [this]
      · intro h; exact absurd ha h
    rw [Finset.sum_congr rfl inner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
  have h' : ((∫ t, fejer1 n t ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) : ℝ) : ℂ) = 1 := by
    rw [← integral_complex_ofReal]; exact h
  exact_mod_cast h'

theorem abs_sin_pi_ge {r : ℝ} (hr : |r| ≤ 1 / 2) : 2 * |r| ≤ |Real.sin (Real.pi * r)| := by
  have hpi := Real.pi_pos
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → 2 * x ≤ Real.sin (Real.pi * x) := by
    intro x hx0 hx1
    have h := Real.mul_le_sin (x := Real.pi * x) (by positivity) (by nlinarith)
    have e : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
    linarith
  rcases le_total 0 r with h0 | h0
  · rw [abs_of_nonneg h0] at hr ⊢
    exact (key r h0 hr).trans (le_abs_self _)
  · rw [abs_of_nonpos h0] at hr ⊢
    have h := key (-r) (by linarith) hr
    simp only [mul_neg, Real.sin_neg] at h
    linarith [neg_le_abs (Real.sin (Real.pi * r))]

theorem fejer1_le_of_le_norm (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {t : UnitAddCircle} (ht : δ ≤ ‖t‖) :
    fejer1 n t ≤ 1 / (4 * (n + 1) * δ ^ 2) := by
  obtain ⟨r, rfl, hr⟩ := Kernel.exists_lift t
  have hnorm : ‖((r : ℝ) : UnitAddCircle)‖ = |r| :=
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by rw [abs_one]; exact hr)
  rw [hnorm] at ht
  set z : ℂ := Complex.exp (I * ((2 * Real.pi * r : ℝ) : ℂ)) with hz
  have hfz : ∀ m : ℕ, fourier (m : ℤ) ((r : ℝ) : UnitAddCircle) = z ^ m := by
    intro m
    rw [fourier_coe_apply, hz, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hz1 : ‖z - 1‖ = |2 * Real.sin (Real.pi * r)| := by
    rw [hz, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
    congr 3
    ring
  have hzge : 4 * δ ≤ ‖z - 1‖ := by
    rw [hz1, abs_mul, abs_two]
    have := abs_sin_pi_ge hr
    linarith
  have hzpos : 0 < ‖z - 1‖ := by linarith
  have hzne : z ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hzpos; exact lt_irrefl _ hzpos
  have hznorm : ‖z‖ = 1 := by rw [hz, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hD : dirichlet n ((r : ℝ) : UnitAddCircle) = (z ^ (n + 1) - 1) / (z - 1) := by
    unfold dirichlet
    simp_rw [hfz]
    exact geom_sum_eq hzne _
  have hDn : ‖dirichlet n ((r : ℝ) : UnitAddCircle)‖ ≤ 1 / (2 * δ) := by
    rw [hD, norm_div]
    have hnum : ‖z ^ (n + 1) - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, hznorm, one_pow, norm_one]; norm_num
    rw [div_le_div_iff₀ hzpos (by positivity)]
    nlinarith
  unfold fejer1
  have hsq : ‖dirichlet n ((r : ℝ) : UnitAddCircle)‖ ^ 2 ≤ (1 / (2 * δ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hDn 2
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [div_le_div_iff₀ hn (by positivity)]
  have e : (1 / (2 * δ)) ^ 2 * (4 * (n + 1) * δ ^ 2) = 1 * (n + 1) := by
    field_simp; ring
  have h4 := mul_le_mul_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 4 * (n + 1) * δ ^ 2)
  linarith

/-! ### `d` dimensions -/

/-- Fejér kernel on `𝕋^d`: `fejer n z = Π_j fejer1 n (z_j)`. -/
noncomputable def fejer (n : ℕ) (z : Torus d) : ℝ := ∏ j, fejer1 n (z j)

theorem fejer_nonneg (n : ℕ) (z : Torus d) : 0 ≤ fejer n z :=
  Finset.prod_nonneg fun j _ => fejer1_nonneg n (z j)

theorem continuous_fejer (n : ℕ) : Continuous (fejer (d := d) n) := by
  unfold fejer
  exact continuous_finsetProd _ fun j _ => (continuous_fejer1 n).comp (continuous_apply j)

theorem integral_fejer (n : ℕ) : ∫ z, fejer n z ∂torusHaar d = 1 := by
  unfold fejer torusHaar
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun _ t => fejer1 n t)]
  simp [integral_fejer1]

theorem mFourier_single_apply (j : Fin d) (m : ℤ) (z : Torus d) :
    UnitAddTorus.mFourier (Pi.single j m) z = fourier m (z j) := by
  have h : UnitAddTorus.mFourier (Pi.single j m) z =
      ∏ i, fourier ((Pi.single j m : Fin d → ℤ) i) (z i) := rfl
  rw [h, Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij]
    exact fourier_zero
  · intro h; exact absurd (Finset.mem_univ j) h

theorem isTrig_fejer1_coord (n : ℕ) (j : Fin d) : IsTrig (fun z : Torus d => fejer1 n (z j)) := by
  refine ⟨Fin (n + 1) × Fin (n + 1), inferInstance,
    fun p => Pi.single j (((p.1 : ℕ) : ℤ) - ((p.2 : ℕ) : ℤ)), fun _ => 1 / (n + 1 : ℂ),
    fun z => ?_⟩
  rw [fejer1_eq_sum, ← Finset.univ_product_univ, Finset.sum_product]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun b => 1 / (n + 1 : ℂ) * fourier ((a : ℕ) - (b : ℤ)) (z j))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mFourier_single_apply]

theorem isTrig_fejer (n : ℕ) : IsTrig (fejer (d := d) n) := by
  have h := isTrig_finset_prod (d := d) Finset.univ (f := fun j z => fejer1 n (z j))
    fun j _ => isTrig_fejer1_coord n j
  exact h

theorem exists_bound_fejer1 (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ t, |fejer1 n t| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_fejer1 n).continuousOn
  refine ⟨C, (abs_nonneg _).trans (hC 0 (Set.mem_univ _)), fun t => ?_⟩
  simpa [Real.norm_eq_abs] using hC t (Set.mem_univ _)

theorem exists_bound_fejer (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ z : Torus d, |fejer n z| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_fejer1 n
  refine ⟨C ^ d, by positivity, fun z => ?_⟩
  unfold fejer
  rw [Finset.abs_prod]
  calc ∏ j, |fejer1 n (z j)| ≤ ∏ _j : Fin d, C :=
        Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => hC _
    _ = C ^ d := by simp

/-- Mass of `fejer n` outside `{‖z‖ < δ}`. -/
theorem integral_indicator_fejer_le (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ z, Set.indicator {z : Torus d | δ ≤ ‖z‖} (fejer n) z ∂torusHaar d ≤
      d * (1 / (4 * (n + 1) * δ ^ 2)) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_fejer1 n
  set far1 : Set UnitAddCircle := {t | δ ≤ ‖t‖} with hfar1
  have hm1 : MeasurableSet far1 := measurableSet_le measurable_const continuous_norm.measurable
  set h1 : UnitAddCircle → ℝ := Set.indicator far1 (fejer1 n) with hh1
  have hh1m : Measurable h1 := (continuous_fejer1 n).measurable.indicator hm1
  have hh1b : ∀ t, |h1 t| ≤ C := fun t => by
    by_cases ht : t ∈ far1
    · rw [hh1, Set.indicator_of_mem ht]; exact hC t
    · rw [hh1, Set.indicator_of_notMem ht, abs_zero]; exact hC0
  have hh10 : ∀ t, 0 ≤ h1 t := fun t => Set.indicator_nonneg (fun t _ => fejer1_nonneg n t) t
  set g : Fin d → Torus d → ℝ := fun j z =>
    ∏ i, (if i = j then h1 else fejer1 n) (z i) with hg
  have hg0 : ∀ j z, 0 ≤ g j z := fun j z => Finset.prod_nonneg fun i _ => by
    split_ifs
    · exact hh10 _
    · exact fejer1_nonneg n _
  have hgi : ∀ j, Integrable (g j) (torusHaar d) := by
    intro j
    refine integrable_of_bound (C := C ^ d) ?_ fun z => ?_
    · refine Finset.measurable_prod _ fun i _ => ?_
      split_ifs
      · exact hh1m.comp (measurable_pi_apply i)
      · exact (continuous_fejer1 n).measurable.comp (measurable_pi_apply i)
    · simp only [hg]
      rw [Finset.abs_prod]
      calc ∏ i, |(if i = j then h1 else fejer1 n) (z i)| ≤ ∏ _i : Fin d, C :=
            Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => by
              split_ifs
              · exact hh1b _
              · exact hC _
        _ = C ^ d := by simp
  have hpt : ∀ z : Torus d, Set.indicator {z : Torus d | δ ≤ ‖z‖} (fejer n) z ≤ ∑ j, g j z := by
    intro z
    by_cases hz : δ ≤ ‖z‖
    · rw [Set.indicator_of_mem (show z ∈ {z : Torus d | δ ≤ ‖z‖} from hz)]
      have : ∃ j, δ ≤ ‖z j‖ := by
        by_contra hcon
        push Not at hcon
        exact absurd ((pi_norm_lt_iff hδ).2 hcon) (not_lt.2 hz)
      obtain ⟨j, hj⟩ := this
      have hgj : g j z = fejer n z := by
        simp only [hg, fejer]
        refine Finset.prod_congr rfl fun i _ => ?_
        split_ifs with hij
        · subst hij; exact Set.indicator_of_mem (show z i ∈ far1 from hj) _
        · rfl
      rw [← hgj]
      exact Finset.single_le_sum (fun j _ => hg0 j z) (Finset.mem_univ j)
    · rw [Set.indicator_of_notMem (show z ∉ {z : Torus d | δ ≤ ‖z‖} from hz)]
      exact Finset.sum_nonneg fun j _ => hg0 j z
  have hgint : ∀ j, ∫ z, g j z ∂torusHaar d =
      ∫ t, h1 t ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) := by
    intro j
    simp only [hg]
    unfold torusHaar
    rw [integral_fintype_prod_eq_prod (𝕜 := ℝ)
      (fun i t => (if i = j then h1 else fejer1 n) t)]
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hij
      simp [hij, integral_fejer1]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hbound : ∫ t, h1 t ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
      1 / (4 * (n + 1) * δ ^ 2) := by
    calc ∫ t, h1 t ∂(AddCircle.haarAddCircle : Measure UnitAddCircle)
        ≤ ∫ _t, 1 / (4 * (n + 1) * δ ^ 2) ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) :=
          integral_mono (integrable_of_bound hh1m hh1b) (integrable_const _) fun t => by
            by_cases ht : t ∈ far1
            · rw [hh1, Set.indicator_of_mem ht]; exact fejer1_le_of_le_norm n hδ ht
            · rw [hh1, Set.indicator_of_notMem ht]; positivity
      _ = 1 / (4 * (n + 1) * δ ^ 2) := by simp
  obtain ⟨CF, hCF0, hCF⟩ := exists_bound_fejer (d := d) n
  have hmeas : MeasurableSet {z : Torus d | δ ≤ ‖z‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  have hIi : Integrable (Set.indicator {z : Torus d | δ ≤ ‖z‖} (fejer n)) (torusHaar d) :=
    (integrable_of_bound (continuous_fejer n).measurable hCF).indicator hmeas
  calc ∫ z, Set.indicator {z : Torus d | δ ≤ ‖z‖} (fejer n) z ∂torusHaar d
      ≤ ∫ z, ∑ j, g j z ∂torusHaar d :=
        integral_mono hIi (integrable_finsetSum _ fun j _ => hgi j) hpt
    _ = ∑ j, ∫ t, h1 t ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) := by
        rw [integral_finsetSum _ fun j _ => hgi j]
        exact Finset.sum_congr rfl fun j _ => hgint j
    _ ≤ ∑ _j : Fin d, 1 / (4 * (n + 1) * δ ^ 2) := Finset.sum_le_sum fun j _ => hbound
    _ = d * (1 / (4 * (n + 1) * δ ^ 2)) := by simp

end UniformLSI.Lib.CondPI
