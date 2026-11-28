import RieszPoincare.Providers.WholeMicro.Assembly

set_option autoImplicit false

/-!
# Elementary steps of `sec:Rlocal#micro-exclusion`

* `microParam : MicroParamStep` — **`eq:Rmicroparam`** (L3211–L3236).
* `conditionalSplit : ConditionalSplitStep` — **`sec:Rlocal#micro-conditional-split`**
  (L3297–L3307), via `squared_mass_le`.
* `oneBodyOsc : OneBodyOscStep` — **`sec:Rlocal#micro-exterior-oscillation`**, one-body clause
  (L3260–L3261): mean value theorem with `|∇V(x)| ≤ Λ⟨x⟩ ≤ Λ(1 + |x|)`.
-/

open MeasureTheory Real
open scoped ContDiff

namespace RieszPoincare.Providers.WholeMicro

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
  RieszPoincare.Providers.WholeRmeso

variable {d : ℕ}

/-! ### `eq:Rmicroparam` -/

/-- `(1 + x)^p ≤ 2^p (1 + x^p)` for `x ≥ 0`, `p ≥ 0` (L3224–L3226). -/
lemma one_add_rpow_le {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    (1 + x) ^ p ≤ 2 ^ p * (1 + x ^ p) := by
  rcases le_total x 1 with h | h
  · calc (1 + x) ^ p ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow (by linarith) (by linarith) hp
      _ ≤ 2 ^ p * (1 + x ^ p) := by
          have : 0 ≤ x ^ p := Real.rpow_nonneg hx p
          nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) p]
  · calc (1 + x) ^ p ≤ (2 * x) ^ p := Real.rpow_le_rpow (by linarith) (by linarith) hp
      _ = 2 ^ p * x ^ p := Real.mul_rpow (by norm_num) hx
      _ ≤ 2 ^ p * (1 + x ^ p) := by
          have : 0 ≤ (2 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
          nlinarith

/-- The parameter bound of `eq:Rmicroparam` for a general power `A + 1` (L3224–L3234):
for `N ≥ 1`, `N^{-1/s} ≤ r ≤ N^{-η}`, `r^α ≤ ℓ ≤ 2 r^α`,
`(1 + N ℓ^u)^{A+1}/(N ℓ^s) ≤ 2^{A+1}(N^{α-1} + 2^{(A+1)u-s} N^{A - αη((A+1)u-s)})`. -/
theorem scale_choice_le {N : ℕ} (hN : 1 ≤ N) {s u A α η r ℓ : ℝ} (hs : 0 < s) (hsu : s < u)
    (hA : 0 ≤ A) (hα : 0 < α) (hη : 0 < η) (hrlo : (N : ℝ) ^ (-(1 / s)) ≤ r)
    (hrhi : r ≤ (N : ℝ) ^ (-η)) (hℓlo : r ^ α ≤ ℓ) (hℓhi : ℓ ≤ 2 * r ^ α) :
    (1 + N * ℓ ^ u) ^ (A + 1) / (N * ℓ ^ s) ≤
      2 ^ (A + 1) * ((N : ℝ) ^ (α - 1) +
        2 ^ ((A + 1) * u - s) * (N : ℝ) ^ (A - α * η * ((A + 1) * u - s))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hrlo
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓlo
  have hp : 0 < (A + 1) * u - s := by nlinarith
  have hℓs : (N : ℝ) ^ (-α) ≤ ℓ ^ s := by
    have h1 : ((N : ℝ) ^ (-(1 / s))) ^ α ≤ r ^ α := Real.rpow_le_rpow (by positivity) hrlo hα.le
    have h2 : ((N : ℝ) ^ (-(1 / s))) ^ α ≤ ℓ := h1.trans hℓlo
    have h3 := Real.rpow_le_rpow (by positivity) h2 hs.le
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul hN0.le] at h3
    convert h3 using 2
    field_simp
  have hℓhi' : ℓ ≤ 2 * (N : ℝ) ^ (-(α * η)) := by
    have h1 : r ^ α ≤ ((N : ℝ) ^ (-η)) ^ α := Real.rpow_le_rpow hr0.le hrhi hα.le
    rw [← Real.rpow_mul hN0.le] at h1
    rw [show -(α * η) = -η * α by ring]
    linarith
  have hD := one_add_rpow_le (show 0 ≤ (N : ℝ) * ℓ ^ u by positivity)
    (show 0 ≤ A + 1 by linarith)
  have hden : 0 < (N : ℝ) * ℓ ^ s := by positivity
  rw [div_le_iff₀ hden]
  have t1 : 1 ≤ (N : ℝ) ^ (α - 1) * ((N : ℝ) * ℓ ^ s) := by
    have e : (N : ℝ) * (N : ℝ) ^ (-α) = (N : ℝ) ^ (1 - α) := by
      rw [sub_eq_add_neg, Real.rpow_add hN0, Real.rpow_one]
    have e' : (N : ℝ) ^ (α - 1) * (N : ℝ) ^ (1 - α) = 1 := by
      rw [← Real.rpow_add hN0]; simp
    calc (1 : ℝ) = (N : ℝ) ^ (α - 1) * ((N : ℝ) * (N : ℝ) ^ (-α)) := by rw [e, e']
      _ ≤ _ := by gcongr
  have t2 : ((N : ℝ) * ℓ ^ u) ^ (A + 1) ≤
      2 ^ ((A + 1) * u - s) * (N : ℝ) ^ (A - α * η * ((A + 1) * u - s)) *
        ((N : ℝ) * ℓ ^ s) := by
    have e1 : ((N : ℝ) * ℓ ^ u) ^ (A + 1) = (N : ℝ) ^ (A + 1) * ℓ ^ ((A + 1) * u) := by
      rw [Real.mul_rpow hN0.le (by positivity), ← Real.rpow_mul hℓ0.le, mul_comm u]
    have e2 : ℓ ^ ((A + 1) * u) = ℓ ^ ((A + 1) * u - s) * ℓ ^ s := by
      rw [← Real.rpow_add hℓ0]; ring_nf
    have h3 : ℓ ^ ((A + 1) * u - s) ≤ (2 * (N : ℝ) ^ (-(α * η))) ^ ((A + 1) * u - s) :=
      Real.rpow_le_rpow hℓ0.le hℓhi' hp.le
    have e3 : (2 * (N : ℝ) ^ (-(α * η))) ^ ((A + 1) * u - s) =
        2 ^ ((A + 1) * u - s) * (N : ℝ) ^ (-(α * η) * ((A + 1) * u - s)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hN0.le]
    have e4 : (N : ℝ) ^ (A + 1) =
        (N : ℝ) ^ (A - α * η * ((A + 1) * u - s)) * (N : ℝ) ^ (α * η * ((A + 1) * u - s)) *
          (N : ℝ) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add_one hN0.ne']; ring_nf
    have e5 : (N : ℝ) ^ (α * η * ((A + 1) * u - s)) * (N : ℝ) ^ (-(α * η) * ((A + 1) * u - s)) =
        1 := by
      rw [← Real.rpow_add hN0]; ring_nf; simp
    rw [e1, e2]
    calc (N : ℝ) ^ (A + 1) * (ℓ ^ ((A + 1) * u - s) * ℓ ^ s)
        ≤ (N : ℝ) ^ (A + 1) * ((2 * (N : ℝ) ^ (-(α * η))) ^ ((A + 1) * u - s) * ℓ ^ s) := by
          gcongr
      _ = 2 ^ ((A + 1) * u - s) * (N : ℝ) ^ (A - α * η * ((A + 1) * u - s)) *
            ((N : ℝ) * ℓ ^ s) * ((N : ℝ) ^ (α * η * ((A + 1) * u - s)) *
              (N : ℝ) ^ (-(α * η) * ((A + 1) * u - s))) := by
          rw [e3, e4]; ring
      _ = _ := by rw [e5, mul_one]
  have h2A : 0 ≤ (2 : ℝ) ^ (A + 1) := by positivity
  calc (1 + N * ℓ ^ u) ^ (A + 1) ≤ 2 ^ (A + 1) * (1 + ((N : ℝ) * ℓ ^ u) ^ (A + 1)) := hD
    _ ≤ 2 ^ (A + 1) * ((N : ℝ) ^ (α - 1) * ((N : ℝ) * ℓ ^ s) +
          2 ^ ((A + 1) * u - s) * (N : ℝ) ^ (A - α * η * ((A + 1) * u - s)) *
            ((N : ℝ) * ℓ ^ s)) := by gcongr
    _ = _ := by ring

/-- **`eq:Rmicroparam`** (L3211–L3236). -/
theorem microParam : MicroParamStep := by
  intro d s hd hs1 hs2 z η hz hzη hηu
  set u := wholeU d s with hu_def
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hu0 : 0 < u := by simp only [u, wholeU]; linarith
  have hus : s < u := by simp only [u, wholeU]; linarith
  have hden : 0 < (2 * s + 4) * u - s := by nlinarith
  have hz0 : 0 < z := lt_trans (div_pos (by linarith) hden) hz
  have hη0 : 0 < η := hz0.trans hzη
  have hα0 : 0 < z / η := div_pos hz0 hη0
  have hαη : z / η * η = z := div_mul_cancel₀ z hη0.ne'
  refine ⟨⟨by rw [sub_neg, div_lt_one hη0]; exact hzη, ?_⟩, ?_⟩
  · rw [div_lt_iff₀ hden] at hz; linarith
  refine ⟨2 ^ (2 * s + 3 + 1) * (1 + 2 ^ ((2 * s + 3 + 1) * u - s)), by positivity, ?_⟩
  intro N j hN hret hr
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hb := ell_bounds hα0.le j
  have hr0 := side_pos j
  constructor
  · -- `r/ℓ ≤ r^{1-α} ≤ N^{-η(1-α)} = N^{-(η - z)}`
    have hrα : 0 < side j ^ (z / η) := Real.rpow_pos_of_pos hr0 _
    have hq : side j / ell (z / η) j ≤ side j ^ (1 - z / η) := by
      rw [Real.rpow_sub hr0, Real.rpow_one]
      exact div_le_div_of_nonneg_left hr0.le hrα hb.1
    have h1 : side j ^ (1 - z / η) ≤ ((N : ℝ) ^ (-η)) ^ (1 - z / η) :=
      Real.rpow_le_rpow hr0.le hr (by
        have : z / η < 1 := (div_lt_one hη0).2 hzη
        linarith)
    rw [← Real.rpow_mul hN0.le] at h1
    have e : -η * (1 - z / η) = -(η - z) := by field_simp
    rw [e] at h1
    exact hq.trans h1
  · have h := scale_choice_le (A := 2 * s + 3) hN hs0 hus (by linarith) hα0 hη0 hret hr hb.1 hb.2
    have e1 : (2 * s + 3 + 1 : ℝ) = 2 * s + 4 := by ring
    rw [hαη, e1] at h
    rw [e1]
    refine h.trans ?_
    have hX : 0 ≤ (N : ℝ) ^ (z / η - 1) := Real.rpow_nonneg hN0.le _
    have hY : 0 ≤ (N : ℝ) ^ (2 * s + 3 - z * ((2 * s + 4) * u - s)) := Real.rpow_nonneg hN0.le _
    have hP : 0 ≤ (2 : ℝ) ^ ((2 * s + 4) * u - s) := by positivity
    have h2 : (0 : ℝ) ≤ 2 ^ (2 * s + 4) := by positivity
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (b := (N : ℝ) ^ (z / η - 1) +
      2 ^ ((2 * s + 4) * u - s) * (N : ℝ) ^ (2 * s + 3 - z * ((2 * s + 4) * u - s)))
      (c := (1 + 2 ^ ((2 * s + 4) * u - s)) * ((N : ℝ) ^ (z / η - 1) +
        (N : ℝ) ^ (2 * s + 3 - z * ((2 * s + 4) * u - s)))) (by nlinarith) h2) (by ring)

/-! ### `sec:Rlocal#micro-conditional-split` -/

/-- `E_ν[f² 1_E] ≤ 2 Var_ν f + 2 ν(E) E_ν[f²]` for a probability `ν` (L3298–L3302). -/
theorem squared_mass_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {E : Set Ω} (hE : MeasurableSet E) {f : Ω → ℝ} (hf : Integrable f ν)
    (hf2 : Integrable (fun x => f x ^ 2) ν) :
    ∫ x in E, f x ^ 2 ∂ν ≤
      2 * ∫ x, (f x - ∫ y, f y ∂ν) ^ 2 ∂ν + 2 * ν.real E * ∫ x, f x ^ 2 ∂ν := by
  set m := ∫ y, f y ∂ν
  have hdev : Integrable (fun x => (f x - m) ^ 2) ν := by
    have : (fun x => (f x - m) ^ 2) = fun x => f x ^ 2 - 2 * m * f x + m ^ 2 := by
      funext x; ring
    rw [this]; exact (hf2.sub (hf.const_mul _)).add (integrable_const _)
  have hvar : ∫ x, (f x - m) ^ 2 ∂ν = ∫ x, f x ^ 2 ∂ν - m ^ 2 := by
    have : (fun x => (f x - m) ^ 2) = fun x => (f x ^ 2 - 2 * m * f x) + m ^ 2 := by
      funext x; ring
    rw [this, integral_add (f := fun x => f x ^ 2 - 2 * m * f x) (g := fun _ => m ^ 2)
      (hf2.sub (hf.const_mul _)) (integrable_const _),
      integral_sub (f := fun x => f x ^ 2) (g := fun x => 2 * m * f x) hf2 (hf.const_mul _),
      integral_const_mul, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    ring
  have hm2 : m ^ 2 ≤ ∫ x, f x ^ 2 ∂ν := by
    have : 0 ≤ ∫ x, (f x - m) ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
    linarith
  have hpt : ∀ x, f x ^ 2 ≤ 2 * (f x - m) ^ 2 + 2 * m ^ 2 := fun x => by
    nlinarith [sq_nonneg (f x - 2 * m)]
  calc ∫ x in E, f x ^ 2 ∂ν ≤ ∫ x in E, (2 * (f x - m) ^ 2 + 2 * m ^ 2) ∂ν :=
        setIntegral_mono_on hf2.integrableOn
          ((hdev.const_mul 2).add (integrable_const _)).integrableOn hE fun x _ => hpt x
    _ = 2 * ∫ x in E, (f x - m) ^ 2 ∂ν + 2 * m ^ 2 * ν.real E := by
        rw [integral_add (hdev.const_mul 2).integrableOn (integrable_const _).integrableOn,
          integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def]
        ring
    _ ≤ 2 * ∫ x, (f x - m) ^ 2 ∂ν + 2 * ν.real E * ∫ x, f x ^ 2 ∂ν := by
        have h1 : ∫ x in E, (f x - m) ^ 2 ∂ν ≤ ∫ x, (f x - m) ^ 2 ∂ν :=
          setIntegral_le_integral hdev (Filter.Eventually.of_forall fun x => sq_nonneg _)
        have h2 : m ^ 2 * ν.real E ≤ ν.real E * ∫ x, f x ^ 2 ∂ν := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hm2 measureReal_nonneg
        linarith

/-- **`sec:Rlocal#micro-conditional-split`** (L3297–L3307). -/
theorem conditionalSplit : ConditionalSplitStep := by
  intro Ω _ ν _ E hE f G A p hf hf2 hPI hp
  have h := squared_mass_le hE hf hf2
  have hF : 0 ≤ ∫ x, f x ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
  have := mul_le_mul_of_nonneg_right hp hF
  linarith

/-! ### `sec:Rlocal#micro-exterior-oscillation`, one-body clause -/

lemma convex_closedCube (c : OneParticle d) (ρ : ℝ) : Convex ℝ (closedCube c ρ) := by
  intro x hx y hy a b ha hb hab k
  have e : (a • x + b • y) k - c k = a * (x k - c k) + b * (y k - c k) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (c k) * hab
  rw [e]
  calc |a * (x k - c k) + b * (y k - c k)| ≤ |a * (x k - c k)| + |b * (y k - c k)| :=
        abs_add_le _ _
    _ = a * |x k - c k| + b * |y k - c k| := by rw [abs_mul, abs_mul, abs_of_nonneg ha,
          abs_of_nonneg hb]
    _ ≤ a * ρ + b * ρ := add_le_add (mul_le_mul_of_nonneg_left (hx k) ha)
          (mul_le_mul_of_nonneg_left (hy k) hb)
    _ = ρ := by rw [← add_mul, hab, one_mul]

lemma norm_sub_le_of_mem_closedCube {c x : OneParticle d} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hx : x ∈ closedCube c ρ) : ‖x - c‖ ≤ Real.sqrt d * ρ :=
  norm_le_sqrt_mul_of_abs_le hρ fun k => by simpa using hx k

/-- **`sec:Rlocal#micro-exterior-oscillation`**, one-body clause (L3260–L3261). -/
theorem oneBodyOsc : OneBodyOscStep := by
  intro d Lam V hV c ρ hρ y y' hy hy'
  obtain ⟨hVs, -, hg⟩ := hV
  have hdiff : Differentiable ℝ V := hVs.differentiable (by simp)
  have hLam : 0 ≤ Lam := by
    have h := hg 0
    have := bracket_pos (0 : OneParticle d)
    by_contra hneg
    push Not at hneg
    have : Lam * bracket 0 < 0 := mul_neg_of_neg_of_pos hneg this
    linarith [norm_nonneg (gradient V 0)]
  set L := Lam * (1 + ‖c‖ + Real.sqrt d * ρ)
  have hbound : ∀ x ∈ closedCube c ρ, ‖fderiv ℝ V x‖ ≤ L := by
    intro x hx
    rw [show ‖fderiv ℝ V x‖ = ‖gradient V x‖ by simp [gradient]]
    refine (hg x).trans (mul_le_mul_of_nonneg_left ?_ hLam)
    have h1 : bracket x ≤ 1 + ‖x‖ := by
      unfold bracket
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [norm_nonneg x]
    have h2 : ‖x‖ ≤ ‖c‖ + Real.sqrt d * ρ := by
      calc ‖x‖ = ‖c + (x - c)‖ := by rw [add_sub_cancel]
        _ ≤ ‖c‖ + ‖x - c‖ := norm_add_le _ _
        _ ≤ ‖c‖ + Real.sqrt d * ρ := by
            linarith [norm_sub_le_of_mem_closedCube hρ hx]
    linarith
  have hmv := (convex_closedCube c ρ).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hdiff x) hbound hy' hy
  have hyy : ‖y - y'‖ ≤ 2 * Real.sqrt d * ρ := by
    calc ‖y - y'‖ = ‖(y - c) - (y' - c)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖y - c‖ + ‖y' - c‖ := norm_sub_le _ _
      _ ≤ Real.sqrt d * ρ + Real.sqrt d * ρ := add_le_add
          (norm_sub_le_of_mem_closedCube hρ hy) (norm_sub_le_of_mem_closedCube hρ hy')
      _ = 2 * Real.sqrt d * ρ := by ring
  have hL0 : 0 ≤ L := mul_nonneg hLam (by positivity)
  calc V y - V y' ≤ ‖V y - V y'‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ L * ‖y - y'‖ := hmv
    _ ≤ L * (2 * Real.sqrt d * ρ) := mul_le_mul_of_nonneg_left hyy hL0
    _ = Lam * (1 + ‖c‖ + Real.sqrt d * ρ) * (2 * Real.sqrt d * ρ) := rfl

end RieszPoincare.Providers.WholeMicro
