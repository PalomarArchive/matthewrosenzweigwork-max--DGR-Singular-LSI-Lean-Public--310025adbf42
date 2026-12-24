module

public import RieszPoincare.Providers.TorusPair.RegBounds

@[expose] public section

set_option autoImplicit false

/-!
# Collision damping (source §2.5, L1071–L1075: "collision damping removes the collision cutoff")

For `β > 0` the Gibbs factor `e^{-(β/N) g(x_i - x_j)}` (with `g ~ c|z|^{-s}` at `0`) beats every
power of the torus distance: `ρ_{ij}^{-p}` is integrable for the canonical law of the periodic

terms of `eq:general-second` for the full localized family are dominated by
`C(1 + ρ^{-s-2})`, which is not Lebesgue integrable when `s + 2 ≥ d`.
-/

open MeasureTheory Real Set Filter Finset
open scoped ENNReal

namespace RieszPoincare.Providers.SmoothCase.MidFreq

open RieszPoincareDraft RieszPoincare.Providers.TorusIBP RieszPoincare.Providers.TorusKernel
open RieszPoincare.Providers.TorusPair

variable {d N : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- `sup_{u > 0} u^m e^{-κu} < ∞` (`m ≥ 0`, `κ > 0`). -/
lemma rpow_mul_exp_neg_le {m κ : ℝ} (hm : 0 ≤ m) (hκ : 0 < κ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, 0 < u → u ^ m * Real.exp (-(κ * u)) ≤ K := by
  set n : ℕ := ⌈m⌉₊
  refine ⟨1 + (n.factorial : ℝ) / κ ^ n, by positivity, fun u hu => ?_⟩
  have he1 : Real.exp (-(κ * u)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have he0 : 0 < Real.exp (-(κ * u)) := Real.exp_pos _
  have hK0 : 0 ≤ (n.factorial : ℝ) / κ ^ n := by positivity
  rcases le_or_gt u 1 with h1 | h1
  · have : u ^ m ≤ 1 := Real.rpow_le_one hu.le h1 hm
    nlinarith [Real.rpow_nonneg hu.le m]
  · have hum : u ^ m ≤ u ^ n := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1.le (Nat.le_ceil m)
    have hf := Real.pow_div_factorial_le_exp (x := κ * u) (mul_pos hκ hu).le n
    have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have key : u ^ n * Real.exp (-(κ * u)) ≤ (n.factorial : ℝ) / κ ^ n := by
      rw [mul_pow, div_le_iff₀ hfac] at hf
      have hκn : 0 < κ ^ n := by positivity
      rw [le_div_iff₀ hκn]
      have : Real.exp (-(κ * u)) * Real.exp (κ * u) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [mul_le_mul_of_nonneg_left hf he0.le]
    nlinarith [mul_le_mul_of_nonneg_right hum he0.le]

/-- **Pair damping**: for `θ > 0` and `p ≥ 0`, `e^{-θ g(z)} |z̃|^{-p}` is bounded on `𝕋^d`
(`z̃` the shortest lift). -/
theorem kernel_damping (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) {θ : ℝ} (hθ : 0 < θ) {p : ℝ} (hp : 0 ≤ p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : UnitAddTorus (Fin d),
      Real.exp (-θ * RieszKernel d s a 0 z) * ‖shortLift d z‖ ^ (-p) ≤ K := by
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨-, -, -, cg, hcg, hgc⟩ := rieszKernel_facts d hd s a hs hsd ha
  obtain ⟨c₀, hc₀, C₀, hC₀, hloc⟩ :=
    RieszPoincare.Providers.TorusCrs.periodicRiesz_localBounds d hd s a hs0 hsd ha
  obtain ⟨K₁, hK₁, hK₁b⟩ := rpow_mul_exp_neg_le (m := p / s) (κ := θ * c₀) (by positivity)
    (by positivity)
  refine ⟨1 + Real.exp (θ * C₀) * K₁ + Real.exp (θ * cg) * (1 / 2 : ℝ) ^ (-p), by positivity,
    fun z => ?_⟩
  have hA : 0 ≤ Real.exp (θ * C₀) * K₁ := by positivity
  have hB : 0 ≤ Real.exp (θ * cg) * (1 / 2 : ℝ) ^ (-p) := by positivity
  set y := shortLift d z with hy
  have hyz : torusProj d y = z := torusProj_shortLift z
  rcases (norm_nonneg y).eq_or_lt with hy00 | hy0
  · have hy0 : y = 0 := norm_eq_zero.mp hy00.symm
    have hz0 : z = 0 := by rw [← hyz, hy0]; funext j; simp [torusProj]
    have hg0 : RieszKernel d s a 0 z = 0 := by simp [RieszKernel, hz0]
    rw [hg0, ← hy00]
    simp only [mul_zero, Real.exp_zero, one_mul]
    linarith [Real.zero_rpow_le_one (-p)]
  have hyp : 0 < ‖y‖ ^ (-p) := Real.rpow_pos_of_pos hy0 _
  rcases lt_or_ge ‖y‖ (1 / 2) with hlt | hge
  · have hb := (hloc y hy0 hlt).1
    rw [hyz] at hb
    set u := ‖y‖ ^ (-s) with hu
    have hu0 : 0 < u := Real.rpow_pos_of_pos hy0 _
    have hgl : c₀ * u - C₀ ≤ RieszKernel d s a 0 z := by
      have := (abs_le.1 hb).1; linarith
    have hpow : ‖y‖ ^ (-p) = u ^ (p / s) := by
      rw [hu, ← Real.rpow_mul hy0.le]; congr 1; field_simp
    have hexp : Real.exp (-θ * RieszKernel d s a 0 z) ≤
        Real.exp (θ * C₀) * Real.exp (-(θ * c₀ * u)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hK := hK₁b u hu0
    calc Real.exp (-θ * RieszKernel d s a 0 z) * ‖y‖ ^ (-p)
        ≤ Real.exp (θ * C₀) * Real.exp (-(θ * c₀ * u)) * u ^ (p / s) :=
          by rw [hpow]; exact mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = Real.exp (θ * C₀) * (u ^ (p / s) * Real.exp (-(θ * c₀ * u))) := by ring
      _ ≤ Real.exp (θ * C₀) * K₁ := mul_le_mul_of_nonneg_left hK (by positivity)
      _ ≤ _ := by linarith
  · have hexp : Real.exp (-θ * RieszKernel d s a 0 z) ≤ Real.exp (θ * cg) := by
      apply Real.exp_le_exp.mpr
      have := hgc z
      nlinarith
    have hpw : ‖y‖ ^ (-p) ≤ (1 / 2 : ℝ) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hge (by linarith)
    calc Real.exp (-θ * RieszKernel d s a 0 z) * ‖y‖ ^ (-p)
        ≤ Real.exp (θ * cg) * (1 / 2 : ℝ) ^ (-p) :=
          mul_le_mul hexp hpw hyp.le (Real.exp_pos _).le
      _ ≤ _ := by linarith

/-- One pair of the pair energy dominates: `PairEnergy g X ≥ N⁻¹ g(x_i - x_j) - c N` (`i < j`,
`g ≥ -c`). -/
lemma pairEnergy_ge_pair (g : UnitAddTorus (Fin d) → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ x, 0 ≤ g x + c) (X : Configuration d N) {i j : Fin N} (hij : i < j) :
    (N : ℝ)⁻¹ * g (X i - X j) - c * N ≤ PairEnergy g X := by
  have hN : 0 < (N : ℝ) := by
    have : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
    exact_mod_cast this
  set S := ∑ i : Fin N, ∑ j : Fin N, if i < j then g (X i - X j) else 0
  set T := ∑ i : Fin N, ∑ j : Fin N, if i < j then g (X i - X j) + c else 0
  have hT : g (X i - X j) + c ≤ T := by
    have h1 : ∀ i' j' : Fin N, 0 ≤ (if i' < j' then g (X i' - X j') + c else 0) := fun i' j' => by
      split_ifs; exacts [hg _, le_rfl]
    have hrow : (if i < j then g (X i - X j) + c else 0) ≤
        ∑ j' : Fin N, (if i < j' then g (X i - X j') + c else 0) :=
      Finset.single_le_sum (f := fun j' => if i < j' then g (X i - X j') + c else 0)
        (fun j' _ => h1 i j') (Finset.mem_univ j)
    have hcol : ∑ j' : Fin N, (if i < j' then g (X i - X j') + c else 0) ≤ T :=
      Finset.single_le_sum (f := fun i' => ∑ j' : Fin N, (if i' < j' then g (X i' - X j') + c
        else 0)) (fun i' _ => Finset.sum_nonneg fun j' _ => h1 i' j') (Finset.mem_univ i)
    simp only [hij, if_true] at hrow
    linarith
  have hTS : T ≤ S + c * (N : ℝ) ^ 2 := by
    have e : T = S + ∑ i : Fin N, ∑ j : Fin N, (if i < j then c else 0) := by
      simp only [S, T, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
      split_ifs <;> ring
    have hcnt : ∑ i : Fin N, ∑ j : Fin N, (if i < j then c else 0) ≤ c * (N : ℝ) ^ 2 := by
      calc ∑ i : Fin N, ∑ j : Fin N, (if i < j then c else 0)
          ≤ ∑ _i : Fin N, ∑ _j : Fin N, c :=
            Finset.sum_le_sum fun i' _ => Finset.sum_le_sum fun j' _ => by split_ifs <;> linarith
        _ = c * (N : ℝ) ^ 2 := by simp; ring
    linarith
  have hPE : PairEnergy g X = (N : ℝ)⁻¹ * S := rfl
  rw [hPE]
  have hS : g (X i - X j) - c * (N : ℝ) ^ 2 ≤ S := by linarith
  have := mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr hN.le)
  have e2 : (N : ℝ)⁻¹ * (g (X i - X j) - c * (N : ℝ) ^ 2) =
      (N : ℝ)⁻¹ * g (X i - X j) - c * N := by field_simp
  linarith

lemma measurable_torusDist_rpow (p : ℝ) (i j : Fin N) :
    Measurable (fun X : Configuration d N => torusDist (X i) (X j) ^ (-p)) := by
  simp only [torusDist_eq]
  exact (continuous_norm.measurable.pow_const _).comp
    (measurable_shortLift.comp ((measurable_pi_apply i).sub (measurable_pi_apply j)))

/--
measurable reference `0 ≤ q ≤ Q` and `i ≠ j`, `ρ_{ij}^{-p}` is integrable for the canonical law
of the periodic Riesz kernel. -/
theorem integrable_torusDist_rpow_damped (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s)
    (hsd : s < (d : ℝ)) (ha : 0 < a) {β : ℝ} (hβ : 0 < β)
    {q : UnitAddTorus (Fin d) → ℝ} (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x) {Q : ℝ}
    (hqQ : ∀ x, q x ≤ Q) {p : ℝ} (hp : 0 ≤ p) {i j : Fin N} (hij : i ≠ j) :
    Integrable (fun X : Configuration d N => torusDist (X i) (X j) ^ (-p))
      (CanonicalLaw (N := N) (RieszKernel d s a 0) q β) := by
  -- reduce to `i < j`
  wlog hlt : i < j generalizing i j
  · have hji : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
    have := this (Ne.symm hij) hji
    refine this.congr (ae_of_all _ fun X => ?_)
    simp only [torusDist_comm]
  have hN : 0 < (N : ℝ) := by
    have : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
    exact_mod_cast this
  obtain ⟨hgm, -, -, c, hc, hgc⟩ := rieszKernel_facts d hd s a hs hsd ha
  set g := RieszKernel d s a 0
  obtain ⟨K, hK0, hK⟩ := kernel_damping hd hs hsd ha (θ := β / N) (by positivity) hp
  set W : Configuration d N → ℝ := GibbsWeight g q β
  have hWm : Measurable W := gibbsWeight_measurable g q hgm hqm β
  have hW0 : ∀ X, 0 ≤ W X := fun X =>
    mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun i _ => hq0 _)
  have hQ0 : 0 ≤ Q := (hq0 0).trans (hqQ 0)
  set F : Configuration d N → ℝ := fun X => torusDist (X i) (X j) ^ (-p)
  have hFm : Measurable F := measurable_torusDist_rpow p i j
  have hF0 : ∀ X, 0 ≤ F X := fun X => Real.rpow_nonneg (torusDist_nonneg _ _) _
  set M : ℝ := Real.exp (β * c * N) * Q ^ N * K
  have hWF : ∀ X, W X * F X ≤ M := fun X => by
    have hPE := pairEnergy_ge_pair g hc hgc X hlt
    have hex : Real.exp (-β * PairEnergy g X) ≤
        Real.exp (β * c * N) * Real.exp (-(β / N) * g (X i - X j)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hPE hβ.le
      have e : -(β / N) * g (X i - X j) = -(β * ((N : ℝ)⁻¹ * g (X i - X j))) := by
        field_simp
      rw [e]; nlinarith
    have hP : ProductDensity q X ≤ Q ^ N := by
      unfold ProductDensity
      calc ∏ i, q (X i) ≤ ∏ _i : Fin N, Q :=
            Finset.prod_le_prod₀ (fun i _ => hq0 _) fun i _ => hqQ _
        _ = Q ^ N := by simp
    have hPD0 : 0 ≤ ProductDensity q X := Finset.prod_nonneg fun i _ => hq0 _
    have hKX : Real.exp (-(β / N) * g (X i - X j)) * F X ≤ K := by
      simp only [F, torusDist_eq]; exact hK _
    calc W X * F X = Real.exp (-β * PairEnergy g X) * ProductDensity q X * F X := rfl
      _ ≤ Real.exp (β * c * N) * Real.exp (-(β / N) * g (X i - X j)) * Q ^ N * F X := by
          have := hF0 X
          gcongr
      _ = Real.exp (β * c * N) * Q ^ N * (Real.exp (-(β / N) * g (X i - X j)) * F X) := by ring
      _ ≤ M := mul_le_mul_of_nonneg_left hKX (by positivity)
  set Z := ∫ Y, W Y ∂(volume : Measure (Configuration d N))
  have hZ0 : 0 ≤ Z⁻¹ := inv_nonneg.mpr (integral_nonneg hW0)
  have hdens : CanonicalLaw (N := N) g q β = (volume : Measure (Configuration d N)).withDensity
      (fun X => ENNReal.ofReal (W X / Z)) := rfl
  have : IsProbabilityMeasure (volume : Measure (Configuration d N)) := by
    have := torus_volume_isProbability d
    rw [volume_pi]; infer_instance
  rw [hdens, integrable_withDensity_ofReal (hWm.div_const Z) (fun X => div_nonneg (hW0 X)
    (integral_nonneg hW0))]
  refine Integrable.of_bound ((hWm.div_const Z).mul hFm).aestronglyMeasurable (M * Z⁻¹)
    (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (hW0 X) (integral_nonneg hW0)) (hF0 X)),
    div_eq_mul_inv]
  calc W X * Z⁻¹ * F X = W X * F X * Z⁻¹ := by ring
    _ ≤ M * Z⁻¹ := mul_le_mul_of_nonneg_right (hWF X) hZ0

end RieszPoincare.Providers.SmoothCase.MidFreq
