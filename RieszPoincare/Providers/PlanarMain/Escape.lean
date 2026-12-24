module

public import RieszPoincare.Providers.PlanarMain.Bins
public import RieszPoincare.Providers.PeriodicBulkFull.Main
public import RieszPoincare.Providers.Planar.Absorption
public import RieszPoincare.Providers.Mollify.Torus

@[expose] public section

/-!
# From the counting estimate to the Poincaré inequality (App. B, L4893–L4916 and L5151–L5181)

Graph nodes `eq:rough-bulk`, `th:planar#count-to-escape` and `th:planar#escape-absorption`,
shared by both alternatives of `th:planar`.

`pi_of_countingEstimate`: fix `τ = (1+s)/2 ∈ (s,1)` and `η = (1-s)/4 ∈ (0, 1-τ)`. For a
counting constant `Cc` there is `C` such that every canonical law `P = P^q_{N,β}` (`N ≥ 2`,
`0 ≤ β ≤ B`, `q₋ ≤ q ≤ q₊`) satisfying `eq:rough-count` (`CountingEstimate`) with ordering
coordinate `k₀`, exponent `η` and constant `Cc` satisfies `Var_P f ≤ C 𝓔_P(f)` on the smooth
core.

Proof: `prop:periodic-bulk` (`periodic_bulk_full`, `u = τ`) gives the thresholds `K₀, M₀` and
the centered bound `eq:rough-bulk` on `𝒢_N` (dyadic grid down to `h_N`); a violated level-`j`
cell forces `2 n_* > max{M, K N r^τ}` (`cellCount_le_two_binMax`; the factor `2` comes from the
two half-open conventions); level `0` is never violated for `K ≥ 1`; the dyadic summation
(`Planar.count_to_escape_abstract`) applied to `f - c`, `c = E_P[f | 𝒢_N]`, gives `eq:escape`
with `θ = 1/2`; absorption (`Planar.escape_absorption_abstract`) concludes.
Proof-route remark: the source also invokes the fixed-`N` assertion for small `N`; here the
centered bound holds for every `N`, so it is not needed.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped ContDiff

namespace RieszPoincare.Providers.PlanarMain

open RieszPoincare.Providers.PeriodicBulk

/-! ### Smooth tests -/

lemma smoothCore_sub_const {d N : ℕ} {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N)
    (c : ℝ) : (fun X => f X - c) ∈ SmoothCore d N := by
  have hF : ContDiff ℝ ∞ (fun y => f (ConfigurationLift d N y)) := hf
  show ContDiff ℝ ∞ (fun y => f (ConfigurationLift d N y) - c)
  exact hF.sub contDiff_const

lemma smoothCore_const_mul {d N : ℕ} {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N)
    (c : ℝ) : (fun X => c * f X) ∈ SmoothCore d N := by
  have hF : ContDiff ℝ ∞ (fun y => f (ConfigurationLift d N y)) := hf
  show ContDiff ℝ ∞ (fun y => c * f (ConfigurationLift d N y))
  exact contDiff_const.mul hF

lemma coordinateGradient_sub_const {d N : ℕ} (f : Configuration d N → ℝ) (c : ℝ)
    (X : Configuration d N) :
    CoordinateGradient (fun X => f X - c) X = CoordinateGradient f X := by
  simp only [CoordinateGradient, fderiv_sub_const]

lemma coordinateGradient_const_mul' {d N : ℕ} {f : Configuration d N → ℝ}
    (hf : f ∈ SmoothCore d N) (c : ℝ) (X : Configuration d N) :
    ‖CoordinateGradient (fun X => c * f X) X‖ ^ 2 = c ^ 2 * ‖CoordinateGradient f X‖ ^ 2 := by
  have hF : ContDiff ℝ ∞ (fun y => f (ConfigurationLift d N y)) := hf
  have hd : ∀ y, fderiv ℝ (fun y => c * f (ConfigurationLift d N y)) y =
      c • fderiv ℝ (fun y => f (ConfigurationLift d N y)) y := fun y =>
    ((hF.differentiable (by simp) y).hasFDerivAt.const_mul c).fderiv
  have : CoordinateGradient (fun X => c * f X) X = c • CoordinateGradient f X := by
    simp only [CoordinateGradient, hd]
    rfl
  rw [this, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

lemma memLp_two_of_smoothCore {d N : ℕ} {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N)
    (P : Measure (Configuration d N)) [IsFiniteMeasure P] : MemLp f 2 P := by
  obtain ⟨hfm, C, hC⟩ := Mollify.smoothCore_bounded hf
  exact MemLp.of_bound hfm.aestronglyMeasurable C (ae_of_all _ fun X => by
    rw [Real.norm_eq_abs]; exact hC X)

lemma integrable_sq_mul_binExcess {d N : ℕ} {g : Configuration d N → ℝ}
    (hg : g ∈ SmoothCore d N) (P : Measure (Configuration d N)) [IsFiniteMeasure P]
    (J : ℕ) (k₀ : Fin d) (η : ℝ) (hη : 0 < η) :
    Integrable (fun X => g X ^ 2 * max ((binMax J k₀ X : ℝ) - 1 / η) 0) P := by
  obtain ⟨hgm, C, hC⟩ := Mollify.smoothCore_bounded hg
  refine Integrable.mono' (integrable_const (C ^ 2 * N))
    ((hgm.pow_const 2).mul (((measurable_binMax J k₀).sub_const _).max
      measurable_const)).aestronglyMeasurable (ae_of_all _ fun X => ?_)
  have h1 : |g X| ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hC X) 2
  have h2 : max ((binMax J k₀ X : ℝ) - 1 / η) 0 ≤ N := by
    refine max_le ?_ (Nat.cast_nonneg N)
    have := (Nat.cast_le (α := ℝ)).2 (binMax_le J k₀ X)
    have : 0 < 1 / η := by positivity
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_nonneg (le_max_right ((binMax J k₀ X : ℝ) - 1 / η) 0)]
  exact mul_le_mul h1 h2 (le_max_right _ _) ((sq_nonneg _).trans h1)

/-- **Homogeneous counting estimate**: the normalization `E_P[f²] = 1` of `eq:rough-count` is
removed by homogeneity (L5179–L5180). -/
lemma countingEstimate_homog {d N : ℕ} {P : Measure (Configuration d N)} [IsProbabilityMeasure P]
    {k₀ : Fin d} {η C : ℝ} (hη : 0 < η) (hC : 0 ≤ C) (hcount : CountingEstimate P k₀ η C)
    (J : ℕ) (hJ : 2 ≤ J) {g : Configuration d N → ℝ} (hg : g ∈ SmoothCore d N) :
    ∫ X, g X ^ 2 * max ((binMax J k₀ X : ℝ) - 1 / η) 0 ∂P ≤
      C * ((J : ℝ)⁻¹) ^ (1 - η) *
        ((N : ℝ) * (∫ X, g X ^ 2 ∂P) +
          Real.sqrt ((N : ℝ) * (∫ X, g X ^ 2 ∂P) * ∫ X, ‖CoordinateGradient g X‖ ^ 2 ∂P)) := by
  set m := ∫ X, g X ^ 2 ∂P with hm
  set E := ∫ X, ‖CoordinateGradient g X‖ ^ 2 ∂P with hE
  set r := ((J : ℝ)⁻¹) ^ (1 - η) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by positivity) _
  have hgi := integrable_sq_mul_binExcess hg P J k₀ η hη
  have hg2 : Integrable (fun X => g X ^ 2) P := (memLp_two_of_smoothCore hg P).integrable_sq
  have hm0 : 0 ≤ m := integral_nonneg fun X => sq_nonneg _
  have hE0 : 0 ≤ E := integral_nonneg fun X => sq_nonneg _
  rcases hm0.lt_or_eq with hmpos | hm0'
  · set c := (Real.sqrt m)⁻¹ with hc
    have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 hmpos
    have hc2 : c ^ 2 = m⁻¹ := by rw [hc, inv_pow, Real.sq_sqrt hm0]
    have hh := smoothCore_const_mul hg c
    have hnorm : ∫ X, (c * g X) ^ 2 ∂P = 1 := by
      simp_rw [mul_pow, hc2]
      rw [integral_const_mul, ← hm, inv_mul_cancel₀ hmpos.ne']
    have key := hcount J hJ _ hh hnorm
    simp_rw [coordinateGradient_const_mul' hg c, hc2] at key
    rw [integral_const_mul, ← hE] at key
    have hlhs : ∫ X, (c * g X) ^ 2 * max ((binMax J k₀ X : ℝ) - 1 / η) 0 ∂P =
        m⁻¹ * ∫ X, g X ^ 2 * max ((binMax J k₀ X : ℝ) - 1 / η) 0 ∂P := by
      rw [← integral_const_mul]
      congr 1; funext X; rw [mul_pow, hc2]; ring
    rw [hlhs, ← hr] at key
    have hsq : m * Real.sqrt ((N : ℝ) * (m⁻¹ * E)) = Real.sqrt ((N : ℝ) * m * E) := by
      rw [show Real.sqrt ((N : ℝ) * m * E) = Real.sqrt (m ^ 2 * ((N : ℝ) * (m⁻¹ * E))) by
          congr 1; field_simp, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm0]
    calc ∫ X, g X ^ 2 * max ((binMax J k₀ X : ℝ) - 1 / η) 0 ∂P
        = m * (m⁻¹ * ∫ X, g X ^ 2 * max ((binMax J k₀ X : ℝ) - 1 / η) 0 ∂P) := by
          rw [← mul_assoc, mul_inv_cancel₀ hmpos.ne', one_mul]
      _ ≤ m * (C * r * ((N : ℝ) + Real.sqrt ((N : ℝ) * (m⁻¹ * E)))) :=
          mul_le_mul_of_nonneg_left key hm0
      _ = C * r * ((N : ℝ) * m + m * Real.sqrt ((N : ℝ) * (m⁻¹ * E))) := by ring
      _ = _ := by rw [hsq]
  · -- `m = 0`: `g = 0` a.e.
    have hae : (fun X => g X ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun X => sq_nonneg (g X)) hg2).1 hm0'.symm
    have hz : ∫ X, g X ^ 2 * max ((binMax J k₀ X : ℝ) - 1 / η) 0 ∂P = 0 := by
      rw [integral_eq_zero_of_ae]
      filter_upwards [hae] with X hX
      simp only [Pi.zero_apply] at hX ⊢
      rw [hX, zero_mul]
    rw [hz]
    exact mul_nonneg (mul_nonneg hC hr0) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hm0)
      (Real.sqrt_nonneg _))

/-! ### The dyadic grid down to `h_N` -/

lemma exists_dyadic_level {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s) :
    ∃ J : ℕ, (N : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ J)⁻¹ ∧
      ((2 : ℝ) ^ J)⁻¹ < 2 * (N : ℝ) ^ (-(1 / s)) := by
  set x : ℝ := (N : ℝ) ^ (1 / s) with hx
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx1 : 1 ≤ x := Real.one_le_rpow hN1 (by positivity)
  set m := ⌊x⌋₊ with hm
  have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hx1)
  set J := Nat.log 2 m
  have h1 : 2 ^ J ≤ m := Nat.pow_log_le_self 2 (by omega)
  have h2 : m < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have h1' : (2 : ℝ) ^ J ≤ x :=
    (by exact_mod_cast h1 : ((2 ^ J : ℕ) : ℝ) ≤ m).trans' (by push_cast; rfl) |>.trans
      (Nat.floor_le (by linarith))
  have h2' : x < 2 * (2 : ℝ) ^ J := by
    have := Nat.lt_floor_add_one x
    have h2r : ((m : ℕ) : ℝ) + 1 ≤ ((2 ^ (J + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h2r
    rw [pow_succ] at h2r
    linarith
  have hxinv : (N : ℝ) ^ (-(1 / s)) = x⁻¹ := Real.rpow_neg (Nat.cast_nonneg N) _
  have hx0 : 0 < x := by linarith
  have h2J : (0 : ℝ) < 2 ^ J := by positivity
  refine ⟨J, ?_, ?_⟩
  · rw [hxinv]; exact inv_anti₀ h2J h1'
  · rw [hxinv, ← div_eq_mul_inv, lt_div_iff₀ hx0, inv_mul_eq_div, div_lt_iff₀ h2J]
    linarith

lemma two_rpow_neg_nat (j : ℕ) : (2 : ℝ) ^ (-(j : ℝ)) = ((2 : ℝ) ^ j)⁻¹ := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]

/-! ### Escape and absorption -/

/-- **`th:planar#count-to-escape` + `th:planar#escape-absorption`**: a uniform counting
estimate gives the Poincaré inequality with a constant uniform in `N ≥ 2`, `β ∈ [0,B]`, `q` and
the ordering coordinate. -/
theorem pi_of_countingEstimate {d : ℕ} (hd : 2 ≤ d) {s a B ql qh : ℝ} (hs : 0 < s)
    (hs1 : s < 1) (ha : 0 < a) (hql : 0 < ql) (Cc : ℝ) (hCc : 0 ≤ Cc) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ q : UnitAddTorus (Fin d) → ℝ, Measurable q → ∫ x, q x = 1 →
        (∀ᵐ x, ql ≤ q x ∧ q x ≤ qh) → ∀ k₀ : Fin d,
        CountingEstimate (CanonicalLaw (N := N) (RieszKernel d s a 0) q β) k₀ ((1 - s) / 4)
          Cc →
        ∀ f ∈ SmoothCore d N,
          variance f (CanonicalLaw (N := N) (RieszKernel d s a 0) q β) ≤
            C * ∫ X, ‖CoordinateGradient f X‖ ^ 2
              ∂(CanonicalLaw (N := N) (RieszKernel d s a 0) q β) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set τ := (1 + s) / 2 with hτ
  set η := (1 - s) / 4 with hηdef
  have hη : 0 < η := by rw [hηdef]; linarith
  have hητ : η + τ < 1 := by rw [hηdef, hτ]; linarith
  obtain ⟨⟨K₀, M₀, hKM⟩, -⟩ := Assembly6.periodic_bulk_full d hd s τ a B ql qh hs
    (by linarith) (by rw [hτ]; linarith) (by rw [hτ]; linarith) ha hql
  set α := 1 - η - τ with hα
  have hαpos : 0 < α := by rw [hα]; linarith
  set S := 1 / ((2 : ℝ) ^ α - 1) with hS
  have h2α : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hαpos
  have hS0 : 0 ≤ S := by rw [hS]; exact (one_div_pos.2 (by linarith)).le
  set K := max (max K₀ 1) (12 * Cc * S) with hK
  have hK1 : 1 ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hKpos : 0 < K := by linarith
  set M := max M₀ ⌈4 / η⌉₊ with hM
  obtain ⟨-, Cb, hCb, hbulk⟩ := hKM K ((le_max_left _ _).trans (le_max_left _ _)) M
    (le_max_left _ _)
  set D := Cc * S / (K / 2) with hD
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  refine ⟨(Cb + D) / (1 - 1 / 2), by positivity, ?_⟩
  intro N hN β hβ0 hβB q hqm hq1 hqb k₀ hcount f hf
  set P := CanonicalLaw (N := N) (RieszKernel d s a 0) q β with hP
  -- `P` is a probability measure (clamp `q` on a null set)
  have : IsProbabilityMeasure P := by
    have he : P = CanonicalLaw (N := N) (RieszKernel d s a 0) (Assembly.clampQ ql qh q) β :=
      Assembly.canonicalLaw_congr_ae _ (Assembly.clampQ_ae_eq hqb).symm β
    rw [he]
    refine Misc.canonicalLaw_isProbability hd hs.le (by linarith) ha hβ0 _
      (fun x => hql.le.trans (Assembly.clampQ_ge ql qh q x)) ?_
    rw [integral_congr_ae (Assembly.clampQ_ae_eq hqb), hq1]; exact one_pos
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨J, hJ1, hJ2⟩ := exists_dyadic_level hN1 hs
  set G := {X : Configuration d N | torusAdm d J K M N τ N X} with hGdef
  have hG : MeasurableSet G :=
    measurableSet_occAdm (torusIdx d) (measurable_torusIdx d) J (torusCap K M N τ) N
  set c := (∫ Y in G, f Y ∂P) / P.real G with hc
  have hb := hbulk N J hJ1 hJ2 β hβ0 hβB q hqm hqb hq1 f hf
  set E := ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P with hE
  have hE0 : 0 ≤ E := integral_nonneg fun X => sq_nonneg _
  -- the escape bound for `g = f - c`
  set g : Configuration d N → ℝ := fun X => f X - c with hgdef
  have hg : g ∈ SmoothCore d N := smoothCore_sub_const hf c
  have hEg : ∫ X, ‖CoordinateGradient g X‖ ^ 2 ∂P = E := by
    simp only [hgdef, coordinateGradient_sub_const, hE]
  set F : Configuration d N → ℝ := fun X => g X ^ 2 with hFdef
  have hF0 : ∀ X, 0 ≤ F X := fun X => sq_nonneg _
  have hFi : Integrable F P := (memLp_two_of_smoothCore hg P).integrable_sq
  set V : ℕ → Set (Configuration d N) := fun j =>
    {X | ∃ κ : Fin d → ℤ, torusCap K M N τ j < cellCount (torusIdx d) j X κ} with hVdef
  have hV : ∀ j, MeasurableSet (V j) := by
    intro j
    have : V j = ⋃ κ : Fin d → ℤ,
        {X | torusCap K M N τ j < cellCount (torusIdx d) j X κ} := by
      ext X; simp [hVdef]
    rw [this]
    exact MeasurableSet.iUnion fun κ =>
      (measurable_cellCount (torusIdx d) (measurable_torusIdx d) N j κ)
        (Set.to_countable {m : ℕ | torusCap K M N τ j < m}).measurableSet
  set T := Finset.Icc 1 J with hT
  have hcapN : ∀ κ (X : Configuration d N), cellCount (torusIdx d) 0 X κ ≤ torusCap K M N τ 0 := by
    intro κ X
    have h1 : cellCount (torusIdx d) 0 X κ ≤ N := by
      unfold cellCount
      calc (∑ l : Fin N, if torusIdx d 0 (X l) = κ then 1 else 0) ≤ ∑ _l : Fin N, 1 :=
            Finset.sum_le_sum fun l _ => by split_ifs <;> simp
        _ = N := by simp
    refine h1.trans ((?_ : N ≤ ⌈K * N * (((2 : ℝ) ^ 0)⁻¹) ^ τ⌉₊).trans (le_max_right _ _))
    rw [pow_zero, inv_one, Real.one_rpow, mul_one]
    refine Nat.cast_le.1 ((?_ : (N : ℝ) ≤ K * N).trans (Nat.le_ceil _))
    nlinarith
  have hsub : Gᶜ ⊆ ⋃ j ∈ T, V j := by
    intro X hX
    simp only [Set.mem_compl_iff, hGdef, Set.mem_setOf_eq, torusAdm, occAdm, not_forall,
      not_le] at hX
    obtain ⟨j, hjJ, κ, hκ⟩ := hX
    have hj0 : j ≠ 0 := by
      rintro rfl; exact absurd (hcapN κ X) (not_le.2 hκ)
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, hjJ⟩)) ⟨κ, hκ⟩
  have hviol : ∀ j ∈ T, ∀ X ∈ V j, max ((M : ℝ) / 2) (K / 2 * N * ((2 : ℝ) ^ (-(j : ℝ))) ^ τ) <
      (binMax (2 ^ j) k₀ X : ℝ) := by
    intro j _ X hX
    obtain ⟨κ, hκ⟩ := hX
    have h1 := cellCount_le_two_binMax j k₀ X κ
    have h2 : (torusCap K M N τ j : ℝ) < 2 * (binMax (2 ^ j) k₀ X : ℝ) := by
      exact_mod_cast hκ.trans_le h1
    have h3 : (M : ℝ) ≤ torusCap K M N τ j := by
      unfold torusCap; exact_mod_cast le_max_left _ _
    have h4 : K * N * (((2 : ℝ) ^ j)⁻¹) ^ τ ≤ torusCap K M N τ j := by
      unfold torusCap
      exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    rw [two_rpow_neg_nat]
    refine max_lt (by linarith) (by linarith)
  have hcount' : ∀ j ∈ T, ∫ X, F X * max ((binMax (2 ^ j) k₀ X : ℝ) - 1 / η) 0 ∂P ≤
      Cc * ((2 : ℝ) ^ (-(j : ℝ))) ^ (1 - η) *
        (N * ∫ X, F X ∂P + Real.sqrt (N * (∫ X, F X ∂P) * E)) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
    have h2j : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
    have := countingEstimate_homog hη hCc hcount (2 ^ j) h2j hg
    rw [hEg] at this
    rw [two_rpow_neg_nat]
    push_cast at this
    exact this
  have hFn : ∀ j ∈ T, Integrable (fun X => F X * max ((binMax (2 ^ j) k₀ X : ℝ) - 1 / η) 0) P :=
    fun j _ => integrable_sq_mul_binExcess hg P (2 ^ j) k₀ η hη
  have hM2 : 2 / η ≤ (M : ℝ) / 2 := by
    have : 4 / η ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    have h4 : 2 / η = (4 / η) / 2 := by ring
    rw [h4]; linarith
  have hKbig : 3 * Cc * (1 / ((2 : ℝ) ^ (1 - η - τ) - 1)) / (K / 2) ≤ 1 / 2 := by
    rw [← hα, ← hS, div_le_iff₀ (by positivity)]
    have : 12 * Cc * S ≤ K := le_max_right _ _
    linarith
  have hesc0 := Planar.count_to_escape_abstract P F hF0 hFi T
    (fun j hj => (Finset.mem_Icc.1 hj).1) (fun j X => (binMax (2 ^ j) k₀ X : ℝ)) V hV η τ
    ((M : ℝ) / 2) (K / 2) Cc E hFn N hN1 hη hητ hM2 (by positivity) hCc hE0 hviol hcount'
    hKbig
  rw [← hα, ← hS] at hesc0
  have hEN : E / N ≤ E := div_le_self hE0 (by exact_mod_cast hN1)
  have hesc : ∫ X in Gᶜ, (f X - c) ^ 2 ∂P ≤ D * E + 1 / 2 * ∫ X, (f X - c) ^ 2 ∂P := by
    calc ∫ X in Gᶜ, (f X - c) ^ 2 ∂P = ∫ X in Gᶜ, F X ∂P := rfl
      _ ≤ ∫ X in ⋃ j ∈ T, V j, F X ∂P :=
          setIntegral_mono_set hFi.integrableOn (ae_of_all _ fun X => hF0 X)
            (Eventually.of_forall hsub)
      _ ≤ Cc * S / (K / 2) * (E / N) + (∫ X, F X ∂P) / 2 := hesc0
      _ ≤ D * E + 1 / 2 * ∫ X, (f X - c) ^ 2 ∂P := by
          rw [← hD]
          have := mul_le_mul_of_nonneg_left hEN hD0
          have hFe : ∫ X, F X ∂P = ∫ X, (f X - c) ^ 2 ∂P := rfl
          rw [hFe]; linarith
  exact Planar.escape_absorption_abstract P f (memLp_two_of_smoothCore hf P) G hG c E Cb D
    (1 / 2) (by norm_num) hb hesc

end RieszPoincare.Providers.PlanarMain
