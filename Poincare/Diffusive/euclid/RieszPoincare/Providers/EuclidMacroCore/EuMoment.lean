import RieszPoincare.Providers.EuclidMacroCore.Interfaces
import RieszPoincare.Providers.EuclidMacro.FirstMoment
import RieszPoincare.Providers.EuclidMacro.QBounds
import RieszPoincare.Providers.Norm.Normalization

/-!
# `eq:eumoment` (source L2571–L2590)

`euMoment : EuMomentStmt`.

Route (as the source: "as in eq:weighted-force, now at normalization `N^{-1}`", with constant
envelope `h = 1`, i.e. `a = 0`): the finite-cutoff second-order bound `finiteCutoff_bound` of
the audited `prop:whole-tail` machinery, applied at `a = 0` with the finite-cutoff pair bound
`softmaxPair_trunc` (whose `∀ a ∈ [0,1]` covers `a = 0`), followed by the cutoff limit

is stated or assumed.  At `a = 0` the softmax weights are `1/N`, so the weighted close-pair sum
is `N^{-1}∑_{i≠j, |xᵢ−xⱼ|≤c₁}|xᵢ−xⱼ|^{-t₀}`; far pairs contribute at most `c₁^{-t₀}` each.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.EuclidMacroCore

open RieszPoincare.EuclidMacro RieszPoincare.WholeTail RieszPoincare.WholeTail.Kraichnan

/-- `∑_{i≠j} F(i,j) = 2 ∑_{i<j} F(i,j)` for symmetric `F`. -/
lemma sum_ne_eq_two_mul_sum_lt {N : ℕ} (F : Fin N → Fin N → ℝ) (hF : ∀ i j, F i j = F j i) :
    ∑ i, ∑ j, (if i ≠ j then F i j else 0) = 2 * ∑ i, ∑ j, (if i < j then F i j else 0) := by
  have h1 : ∀ i j : Fin N, (if i ≠ j then F i j else 0) =
      (if i < j then F i j else 0) + (if j < i then F j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h.ne, h, not_lt.2 h.le]
    · simp [h]
    · simp [h.ne', h, not_lt.2 h.le, hF i j]
  simp_rw [h1, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin N => if j < i then F j i else 0)]
  ring

/-- At `a = 0` the weighted close-pair sum of `prop:whole-tail` is `(2/N)∑_{i<j, close}`. -/
lemma closePairSum_zero {d N : ℕ} (t c₁ : ℝ) (X : ParticleConfig d N) :
    WholeTail.closePairSum 0 t c₁ X = (2 / N) * ∑ i : Fin N, ∑ j : Fin N,
      (if i < j then (if ‖ParticlePosition X i - ParticlePosition X j‖ ≤ c₁ then
        ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-t) else 0) else 0) := by
  have hw : ∀ i, softmaxWeight 0 (radii X) i = (N : ℝ)⁻¹ := fun i => by
    simp [softmaxWeight, softmaxNorm]
  unfold WholeTail.closePairSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hw]
  by_cases hij : i < j
  · by_cases hc : ‖ParticlePosition X i - ParticlePosition X j‖ ≤ c₁
    · rw [if_pos ⟨hij, hc⟩, if_pos hij, if_pos hc]; ring
    · rw [if_neg (fun h => hc h.2), if_pos hij, if_neg hc, mul_zero]
  · rw [if_neg (fun h => hij h.1), if_neg hij, mul_zero]

/-- `∑_{i≠j}|xᵢ−xⱼ|^{-t} ≤ N · closePairSum₀ + N² c₁^{-t}`. -/
lemma distinctPairSum_le {d N : ℕ} {t c₁ : ℝ} (ht : 0 ≤ t) (hc₁ : 0 < c₁)
    (X : ParticleConfig d N) :
    distinctPairSum t X ≤ N * WholeTail.closePairSum 0 t c₁ X + (N : ℝ) ^ 2 * c₁ ^ (-t) := by
  set G : Fin N → Fin N → ℝ := fun i j =>
    if ‖ParticlePosition X i - ParticlePosition X j‖ ≤ c₁ then
      ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-t) else 0 with hG
  have hGs : ∀ i j, G i j = G j i := fun i j => by simp only [hG, norm_sub_rev]
  have hterm : ∀ i j : Fin N,
      (if i ≠ j then ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-t) else 0) ≤
        (if i ≠ j then G i j else 0) + c₁ ^ (-t) := by
    intro i j
    have hc0 : 0 ≤ c₁ ^ (-t) := Real.rpow_nonneg hc₁.le _
    by_cases hij : i ≠ j
    · simp only [hij, if_true, hG, ne_eq, not_false_eq_true]
      split_ifs with hc
      · linarith
      · push Not at hc
        have := Real.rpow_le_rpow_of_nonpos hc₁ hc.le (by linarith : -t ≤ 0)
        linarith
    · simp only [hij, if_false]; linarith
  have hsum : distinctPairSum t X ≤
      ∑ i : Fin N, ∑ j : Fin N, ((if i ≠ j then G i j else 0) + c₁ ^ (-t)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
  have hcl : (N : ℝ) * WholeTail.closePairSum 0 t c₁ X =
      ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then G i j else 0) := by
    rw [sum_ne_eq_two_mul_sum_lt G hGs, closePairSum_zero]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; simp
    · have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      have h2 : (N : ℝ) * (2 / N) = 2 := by field_simp
      rw [← mul_assoc, h2]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  rw [hcl]
  nlinarith [hsum]

lemma closePairSum_zero_nonneg {d N : ℕ} (t c₁ : ℝ) (X : ParticleConfig d N) :
    0 ≤ WholeTail.closePairSum 0 t c₁ X := by
  rw [closePairSum_zero]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (norm_nonneg _) _

/-- Pointwise comparison used in `euMoment`. -/
lemma eumoment_pt {N : ℕ} (hN : 0 < N) {β b c t₀ c₁ F D Q : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hβ : 0 ≤ β) (hF : 0 ≤ F) (hD : D ≤ N * Q + (N : ℝ) ^ 2 * c₁ ^ (-t₀)) :
    β / (N : ℝ) ^ 2 * (F * D) ≤ (b * c)⁻¹ * (β * b / N * c * (F * Q)) + β * c₁ ^ (-t₀) * F := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have e : (b * c)⁻¹ * (β * b / N * c * (F * Q)) + β * c₁ ^ (-t₀) * F =
      β / (N : ℝ) ^ 2 * (F * (N * Q + (N : ℝ) ^ 2 * c₁ ^ (-t₀))) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hF) (by positivity)

/-- Final arithmetic of `euMoment`. -/
lemma eumoment_arith {A ci κ Lam β b C c' En I0 n : ℝ} (hA : 0 ≤ A) (hci : 0 ≤ ci)
    (hκ : 0 ≤ κ) (hLam : 0 ≤ Lam) (hβ : 0 ≤ β) (hb : 0 ≤ b) (hC : 0 ≤ C) (hc' : 0 ≤ c')
    (hEn : 0 ≤ En) (hI0 : 0 ≤ I0) (hn : 0 ≤ n) :
    A * ((n + 1) * ci * (2 * En) + ci * (κ * Lam) * ((n + 1) * I0) + 2 * β * b * C * I0) +
        β * c' * I0 ≤
      (A * (2 * (n + 1) * ci + ci * κ * (n + 1) + 2 * b * C) + c') * (En + (Lam + β) * I0) := by
  have e : (A * (2 * (n + 1) * ci + ci * κ * (n + 1) + 2 * b * C) + c') * (En + (Lam + β) * I0) -
      (A * ((n + 1) * ci * (2 * En) + ci * (κ * Lam) * ((n + 1) * I0) + 2 * β * b * C * I0) +
        β * c' * I0) =
      A * (2 * (n + 1) * ci) * ((Lam + β) * I0) + A * (ci * κ * (n + 1)) * (En + β * I0) +
        A * (2 * b * C) * (En + Lam * I0) + c' * (En + Lam * I0) := by ring
  have h1 : 0 ≤ A * (2 * (n + 1) * ci) * ((Lam + β) * I0) := by positivity
  have h2 : 0 ≤ A * (ci * κ * (n + 1)) * (En + β * I0) := by positivity
  have h3 : 0 ≤ A * (2 * b * C) * (En + Lam * I0) := by positivity
  have h4 : 0 ≤ c' * (En + Lam * I0) := by positivity
  linarith

/-- **`eq:eumoment`** (L2571–L2590). -/
theorem euMoment : EuMomentStmt := by
  intro d s b B lam Lam C₀ t₀ hK hB hlam hLam hC₀ hst htd
  obtain ⟨hd, hs, hsd, hb⟩ := hK
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 0 < s := by push_cast at hs; linarith
  set ξ : ℝ := 2 + s - t₀ with hξ
  have hcast : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
  have hξ0 : 0 < ξ := by rw [hξ]; rw [hcast] at hs htd; linarith
  have hξ2 : ξ < 2 := by rw [hξ]; linarith
  obtain ⟨c, c₁, C, hc, hc₁, -, hC, hpair⟩ := softmaxPair_trunc hn hs hst htd hξ
  set Λ' := max Lam (wellGradConst lam Lam C₀) with hΛ'
  set κ := Λ' / Lam with hκ
  set ci := cInf n ξ with hci_def
  have hci : 0 ≤ ci := (cM_nonneg (n := n) ξ 1).trans (cM_le_cInf hξ0 1)
  have hΛ'0 : 0 ≤ Λ' := le_trans hLam.le (le_max_left _ _)
  have hκ0 : 0 ≤ κ := div_nonneg hΛ'0 hLam.le
  have hΛκ : Λ' = κ * Lam := by rw [hκ]; field_simp
  have hbc : 0 < b * c := mul_pos hb hc
  have hct : 0 ≤ c₁ ^ (-t₀) := Real.rpow_nonneg hc₁.le _
  set K := (b * c)⁻¹ * (2 * (n + 1) * ci + ci * κ * (n + 1) + 2 * b * C) + c₁ ^ (-t₀) with hKdef
  refine ⟨K, fun N hN2 β hβ0 hβB V hV hH hrad h0 f hf hfc => ?_⟩
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hSW := smoothWell_of_wellAssumptions hV hlam hLam hC₀ hH hrad h0
  set P := macroLaw (n + 1) N s b β V with hP
  have hPdef : P = GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (β * b * s) 0 := rfl
  -- `P` is a probability measure, so `f²` is integrable
  have hlow : ∀ y, lam / 2 * ‖y‖ ^ 2 - (C₀ + Lam) * ‖y‖ ≤ V y := fun y => by
    have := ray_lower_bound hV hlam.le hLam.le hC₀ hH hrad y
    rw [h0] at this; linarith
  have hint := integrable_exp_neg hV.continuous hlam hlow
  have hPprob : IsProbabilityMeasure P :=
    (RieszPoincare.Providers.Norm.gibbsLaw_isProbability (N := N) (by omega) hs0
      (by positivity) V hint).1
  obtain ⟨Bf, hBf⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have hfi : Integrable (fun X => f X ^ 2) P := by
    refine Integrable.of_bound ((hf.continuous.pow 2).aestronglyMeasurable) (Bf ^ 2)
      (Eventually.of_forall fun X => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := hBf X
    rw [Real.norm_eq_abs] at this
    nlinarith [abs_nonneg (f X), sq_abs (f X)]
  set I0 := ∫ X, f X ^ 2 ∂P with hI0def
  set En := PhysicalEnergy P f with hEndef
  have hI0 : 0 ≤ I0 := integral_nonneg fun X => sq_nonneg _
  have hEn : 0 ≤ En := integral_nonneg fun X => sq_nonneg _
  rcases hβ0.eq_or_lt with hβ | hβ
  · subst hβ
    simp
  -- the finite-cutoff bound at `a = 0`, then `M → ∞`
  set IA := ∫ X, f X ^ 2 * softmaxMean 0 (radii X) ∂P
  set Bnd := (n + 1) * ci * (2 * En + (0 : ℝ) ^ 2 / 2 * I0) +
    ci * Λ' * ((n + 1) * I0 + (0 : ℝ) / 2 * IA) + 2 * β * b * C * I0 with hBnd
  have key : ∀ k : ℕ, ∫⁻ X, ENNReal.ofReal (β * b / N * c *
        (f X ^ 2 * WholeTail.closePairSum 0 t₀ c₁ X)) ∂P
      ≤ ENNReal.ofReal (Bnd + β * b / N * (s * (n + s + 2)) *
          ∫ X, errM n N ξ s ((k : ℝ) + 1) 0 f X ∂P) := fun k =>
    finiteCutoff_bound hn hN hs0 hξ hξ0 hξ2 htd hb hβ le_rfl zero_le_one hC hc.le hpair
      (M := (k : ℝ) + 1) (by have := k.cast_nonneg (α := ℝ); linarith) hSW hf hfc
  have hT : Tendsto (fun k : ℕ => ENNReal.ofReal (Bnd + β * b / N * (s * (n + s + 2)) *
      ∫ X, errM n N ξ s ((k : ℝ) + 1) 0 f X ∂P)) atTop (𝓝 (ENNReal.ofReal Bnd)) := by
    have h := (tendsto_integral_errM hN hn hξ hξ0 hξ2 hs0 (by positivity : 0 ≤ β * b * s) htd
      (hV.of_le (by norm_cast)) hf.continuous hfc 0).const_mul (β * b / N * (s * (n + s + 2)))
    have h2 := (tendsto_const_nhds (x := Bnd)).add h
    rw [mul_zero, add_zero] at h2
    exact (ENNReal.continuous_ofReal.tendsto _).comp h2
  have hlim := ge_of_tendsto' hT key
  have hBnd0 : 0 ≤ Bnd := by
    have e : Bnd = (n + 1) * ci * (2 * En) + ci * Λ' * ((n + 1) * I0) + 2 * β * b * C * I0 := by
      simp only [hBnd]; ring
    rw [e]
    have h1 : 0 ≤ (n + 1) * ci * (2 * En) :=
      mul_nonneg (mul_nonneg (by positivity) hci) (by linarith)
    have h2 : 0 ≤ ci * Λ' * ((n + 1) * I0) :=
      mul_nonneg (mul_nonneg hci hΛ'0) (mul_nonneg (by positivity) hI0)
    have h3 : 0 ≤ 2 * β * b * C * I0 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hβ.le) hb.le) hC) hI0
    linarith
  have hfin : (b * c)⁻¹ * Bnd + β * c₁ ^ (-t₀) * I0 ≤ K * (En + (Lam + β) * I0) := by
    have e : Bnd = (n + 1) * ci * (2 * En) + ci * (κ * Lam) * ((n + 1) * I0) +
        2 * β * b * C * I0 := by
      simp only [hBnd, hΛκ]; ring
    rw [e]
    exact eumoment_arith (inv_nonneg.2 hbc.le) hci hκ0 hLam.le hβ.le hb.le hC hct hEn hI0
      (Nat.cast_nonneg n)
  -- pointwise comparison
  have hpt : ∀ X : ParticleConfig (n + 1) N,
      ENNReal.ofReal (β / (N : ℝ) ^ 2 * (f X ^ 2 * distinctPairSum t₀ X)) ≤
        ENNReal.ofReal (b * c)⁻¹ * ENNReal.ofReal (β * b / N * c *
            (f X ^ 2 * WholeTail.closePairSum 0 t₀ c₁ X)) +
          ENNReal.ofReal (β * c₁ ^ (-t₀) * f X ^ 2) := by
    intro X
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hbc.le)]
    exact le_trans (ENNReal.ofReal_le_ofReal (eumoment_pt hN hb hc hβ.le (sq_nonneg (f X))
      (distinctPairSum_le (le_trans hs0.le hst.le) hc₁ X))) ENNReal.ofReal_add_le
  have hm2 : Measurable fun X : ParticleConfig (n + 1) N =>
      ENNReal.ofReal (β * c₁ ^ (-t₀) * f X ^ 2) :=
    (measurable_const.mul (hf.continuous.measurable.pow_const 2)).ennreal_ofReal
  have hβN : 0 ≤ β / (N : ℝ) ^ 2 := by positivity
  calc ENNReal.ofReal (β / (N : ℝ) ^ 2) *
          ∫⁻ X, ENNReal.ofReal (f X ^ 2 * distinctPairSum t₀ X) ∂P
      = ∫⁻ X, ENNReal.ofReal (β / (N : ℝ) ^ 2 * (f X ^ 2 * distinctPairSum t₀ X)) ∂P :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm.trans
          (lintegral_congr fun X => (ENNReal.ofReal_mul hβN).symm)
    _ ≤ ∫⁻ X, (ENNReal.ofReal (b * c)⁻¹ * ENNReal.ofReal (β * b / N * c *
            (f X ^ 2 * WholeTail.closePairSum 0 t₀ c₁ X)) +
          ENNReal.ofReal (β * c₁ ^ (-t₀) * f X ^ 2)) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal (b * c)⁻¹ * ∫⁻ X, ENNReal.ofReal (β * b / N * c *
            (f X ^ 2 * WholeTail.closePairSum 0 t₀ c₁ X)) ∂P +
          ∫⁻ X, ENNReal.ofReal (β * c₁ ^ (-t₀) * f X ^ 2) ∂P := by
        rw [lintegral_add_right _ hm2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (b * c)⁻¹ * ENNReal.ofReal Bnd +
          ENNReal.ofReal (β * c₁ ^ (-t₀) * I0) := by
        gcongr
        rw [← ofReal_integral_eq_lintegral_ofReal (hfi.const_mul _)
          (Eventually.of_forall fun X => mul_nonneg (mul_nonneg hβ.le hct) (sq_nonneg _)),
          integral_const_mul]
    _ ≤ ENNReal.ofReal (K * (En + (Lam + β) * I0)) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hbc.le),
          ← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.2 hbc.le) hBnd0)
            (mul_nonneg (mul_nonneg hβ.le hct) hI0)]
        exact ENNReal.ofReal_le_ofReal hfin

end RieszPoincare.EuclidMacroCore
