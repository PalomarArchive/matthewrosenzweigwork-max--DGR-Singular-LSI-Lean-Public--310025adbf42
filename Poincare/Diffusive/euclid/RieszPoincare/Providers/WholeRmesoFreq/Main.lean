import RieszPoincare.Providers.WholeRmesoFreq.Bounds
import RieszPoincare.Providers.WholeRmesoFreq.Cutoff
import RieszPoincare.Providers.WholeRmeso.CoreSteps
import RieszPoincare.Providers.WholeTail.Kraichnan.CMBounds

set_option autoImplicit false

/-!
# `FrequencyLimitStep` (`sec:Rlocal#frequency-collision-limit`, source L3135–L3139)


apply `eq:general-second` field by field in its `σ`-form (`ρ = σ²`, `σ = gibbsHalf ∈ C²`, base
measure `configHaar`), where the integrands are jointly continuous in `(k, X)` (for the cut-off
family `cfgL`, equal to `D_v` on `|k| ≥ λ`) and bounded by `|k|^{-(d+ξ)} q(X)` with `q`
continuous and compactly supported (explicit bounds of `Bounds.lean`; the phase derivatives drop
out since `k ⊥ P_k e_m`).  Fubini then exchanges `∫_X` and `∫_{|k|≥λ}`.  The Gibbs damping is
absorbed in `σ ∈ C²` (`σ² D_v²U = 2(D_vσ)² − 2σ D_v D_v σ` at every configuration), so no pair
bounds — and in particular no use of `ξ > s + 2 − d` — are needed.
-/

open MeasureTheory Set Filter Topology Function
open RieszPoincare.EuclidIBP
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.Providers.WholeRmesoFreq

open RieszPoincare.WholeTail.Kraichnan RieszPoincare.Providers.WholeRmeso

/-! ### Joint continuity of the parameter integrands -/

section Joint

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

lemma continuous_dD_param {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 1 f)
    {F : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hF : ContDiff ℝ 2 F) :
    Continuous fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι =>
      dD f (fun X => F (p.1, X)) p.2 :=
  ((hf.continuous_fderiv one_ne_zero).comp continuous_snd).clm_apply hF.continuous

lemma continuous_dD_dD_param {σ : EuclideanSpace ℝ ι → ℝ} (hσ : ContDiff ℝ 2 σ)
    {F : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hF : ContDiff ℝ 2 F) :
    Continuous fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι =>
      dD (dD σ (fun X => F (p.1, X))) (fun X => F (p.1, X)) p.2 :=
  (continuous_partialX (contDiff_dDσ hσ hF)).clm_apply hF.continuous

lemma continuous_dD_cdiv_param
    {F : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hF : ContDiff ℝ 2 F) :
    Continuous fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι =>
      dD (cdiv (fun X => F (p.1, X))) (fun X => F (p.1, X)) p.2 :=
  (continuous_partialX (contDiff_cdivP hF)).clm_apply hF.continuous

end Joint

/-! ### Elementary inequalities -/

lemma second_bound {a S0 S1 D1 D2 sg y nn Dn z : ℝ} (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    (hy0 : 0 ≤ y) (hy : y ≤ 2 * a * S0) (hn : |nn| ≤ D1 * y) (hz : z ≤ 4 * a ^ 2 * S1)
    (hDn : |Dn| ≤ D2 * y ^ 2 + D1 * z) :
    |2 * nn ^ 2 - 2 * sg * Dn| ≤
      a ^ 2 * (8 * D1 ^ 2 * S0 ^ 2 + 8 * |sg| * (D2 * S0 ^ 2 + D1 * S1)) := by
  have hy2 : y ^ 2 ≤ 4 * a ^ 2 * S0 ^ 2 :=
    calc y ^ 2 ≤ (2 * a * S0) ^ 2 := pow_le_pow_left₀ hy0 hy 2
      _ = 4 * a ^ 2 * S0 ^ 2 := by ring
  have hn2 : nn ^ 2 ≤ D1 ^ 2 * (4 * a ^ 2 * S0 ^ 2) := by
    have h1 : nn ^ 2 ≤ (D1 * y) ^ 2 := by
      rw [← sq_abs nn]; exact pow_le_pow_left₀ (abs_nonneg _) hn 2
    calc nn ^ 2 ≤ (D1 * y) ^ 2 := h1
      _ = D1 ^ 2 * y ^ 2 := by ring
      _ ≤ D1 ^ 2 * (4 * a ^ 2 * S0 ^ 2) := mul_le_mul_of_nonneg_left hy2 (sq_nonneg _)
  have hDn' : |Dn| ≤ D2 * (4 * a ^ 2 * S0 ^ 2) + D1 * (4 * a ^ 2 * S1) :=
    hDn.trans (add_le_add (mul_le_mul_of_nonneg_left hy2 hD2) (mul_le_mul_of_nonneg_left hz hD1))
  have h3 : |sg| * |Dn| ≤ |sg| * (D2 * (4 * a ^ 2 * S0 ^ 2) + D1 * (4 * a ^ 2 * S1)) :=
    mul_le_mul_of_nonneg_left hDn' (abs_nonneg _)
  have h4 : |2 * nn ^ 2 - 2 * sg * Dn| ≤ 2 * nn ^ 2 + 2 * (|sg| * |Dn|) := by
    rw [← abs_mul]
    have e1 := neg_abs_le (sg * Dn)
    have e2 := le_abs_self (sg * Dn)
    have e3 := sq_nonneg nn
    refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith
  calc |2 * nn ^ 2 - 2 * sg * Dn| ≤ 2 * nn ^ 2 + 2 * (|sg| * |Dn|) := h4
    _ ≤ 2 * (D1 ^ 2 * (4 * a ^ 2 * S0 ^ 2)) +
        2 * (|sg| * (D2 * (4 * a ^ 2 * S0 ^ 2) + D1 * (4 * a ^ 2 * S1))) := by linarith
    _ = _ := by ring

lemma diff_bound {c1 c2 A T a q1 q2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hA : |A| ≤ a * q1)
    (hT : |T| ≤ a * q2) : |c1 * A - c2 * T| ≤ a * (c1 * q1 + c2 * q2) := by
  have e1 := mul_le_mul_of_nonneg_left (le_abs_self A) hc1
  have e2 := mul_le_mul_of_nonneg_left (neg_abs_le A) hc1
  have e3 := mul_le_mul_of_nonneg_left (le_abs_self T) hc2
  have e4 := mul_le_mul_of_nonneg_left (neg_abs_le T) hc2
  have f1 := mul_le_mul_of_nonneg_left hA hc1
  have f2 := mul_le_mul_of_nonneg_left hT hc2
  refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith

lemma abs_sum_sum_le {n : ℕ} {f : Fin (n + 1) → Bool → ℝ} {c : ℝ} (hf : ∀ m b, |f m b| ≤ c) :
    |∑ m, ∑ b, f m b| ≤ 2 * ((n : ℝ) + 1) * c := by
  calc |∑ m, ∑ b, f m b| ≤ ∑ m, |∑ b, f m b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m : Fin (n + 1), ∑ _b : Bool, c := Finset.sum_le_sum fun m _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => hf m b)
    _ = 2 * ((n : ℝ) + 1) * c := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
          nsmul_eq_mul]
        push_cast; ring

/-- The frequency weight `1_{|k| ≥ λ} |k|^{-(d+ξ)}` is integrable. -/
lemma integrable_freqWeight {n : ℕ} {ξ : ℝ} (hξ : 0 < ξ) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun k : OneParticle (n + 1) =>
      (Set.Ici lam).indicator (fun _ => (1 : ℝ)) ‖k‖ * amp n ξ k ^ 2) := by
  set r : ℝ := ((n + 1 : ℕ) : ℝ) + ξ with hr
  have hamp : ∀ k : OneParticle (n + 1), amp n ξ k ^ 2 = ‖k‖ ^ (-r) := by
    intro k
    unfold amp
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg k)]
    congr 1; simp only [hr]; push_cast; ring
  have hl1 : 0 < 1 + lam⁻¹ := by have := inv_pos.mpr hlam; linarith
  have hmeas : Measurable fun k : OneParticle (n + 1) =>
      (Set.Ici lam).indicator (fun _ => (1 : ℝ)) ‖k‖ * amp n ξ k ^ 2 := by
    refine ((measurable_const.indicator measurableSet_Ici).comp measurable_norm).mul ?_
    simp only [hamp]
    exact measurable_norm.pow_const _
  refine ((integrable_bracket (n := n) hξ).const_mul ((1 + lam⁻¹) ^ r)).mono'
    hmeas.aestronglyMeasurable (Eventually.of_forall fun k => ?_)
  rw [hamp, Real.norm_eq_abs]
  by_cases hk : lam ≤ ‖k‖
  · rw [indicator_of_mem (show ‖k‖ ∈ Set.Ici lam from hk), one_mul,
      abs_of_nonneg (by positivity)]
    have hkpos : 0 < ‖k‖ := hlam.trans_le hk
    have hle : 1 + ‖k‖ ≤ (1 + lam⁻¹) * ‖k‖ := by
      have : 1 ≤ lam⁻¹ * ‖k‖ := by rw [inv_mul_eq_div, le_div_iff₀ hlam]; linarith
      nlinarith
    have h1 : ((1 + lam⁻¹) * ‖k‖) ^ (-r) ≤ (1 + ‖k‖) ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
    rw [Real.mul_rpow hl1.le hkpos.le] at h1
    have h2 : (1 + lam⁻¹) ^ r * (1 + lam⁻¹) ^ (-r) = 1 := by
      rw [← Real.rpow_add hl1]; simp
    have h3 : 0 < (1 + lam⁻¹) ^ r := Real.rpow_pos_of_pos hl1 r
    calc ‖k‖ ^ (-r) = (1 + lam⁻¹) ^ r * ((1 + lam⁻¹) ^ (-r) * ‖k‖ ^ (-r)) := by
          rw [← mul_assoc, h2, one_mul]
      _ ≤ (1 + lam⁻¹) ^ r * (1 + ‖k‖) ^ (-r) := mul_le_mul_of_nonneg_left h1 h3.le
  · rw [indicator_of_notMem (show ‖k‖ ∉ Set.Ici lam from hk), zero_mul, abs_zero]
    exact mul_nonneg (Real.rpow_nonneg hl1.le _) (by positivity)

/-! ### The main estimate in dimension `n + 1` -/

/-- **`eq:general-second` for the full frequency family `|k| ≥ λ`** (any `C²` envelope `h`),
with both integrands `P`-integrable. -/
theorem frequencyLimit_aux {n N : ℕ} (hN : 0 < N) {s coupling : ℝ} (hs : 0 < s)
    (hc : 0 ≤ coupling) (V : OneParticle (n + 1) → ℝ) (hV : ContDiff ℝ 2 V) {ξ : ℝ} (hξ : 0 < ξ)
    {lam : ℝ} (hlam : 0 < lam) {h : OneParticle (n + 1) → ℝ} (hh : ContDiff ℝ 2 h)
    {H : ParticleConfig (n + 1) N → ℝ} (hH : ContDiff ℝ 1 H) (hHc : HasCompactSupport H) :
    let P := GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0
    let U := gibbsEnergy (n + 1) N V s coupling
    Integrable (fun X => H X ^ 2 *
      (famSum lam (fun k m b => dD (cdiv (commonField (N := N) (envField n ξ h k m b)))
          (commonField (envField n ξ h k m b)) X) -
        famSum lam (fun k m b => dD (dD U (commonField (N := N) (envField n ξ h k m b)))
          (commonField (envField n ξ h k m b)) X))) P ∧
    Integrable (fun X => famSum lam (fun k m b =>
      dD H (commonField (N := N) (envField n ξ h k m b)) X ^ 2)) P ∧
    ∫ X, H X ^ 2 *
      (famSum lam (fun k m b => dD (cdiv (commonField (N := N) (envField n ξ h k m b)))
          (commonField (envField n ξ h k m b)) X) -
        famSum lam (fun k m b => dD (dD U (commonField (N := N) (envField n ξ h k m b)))
          (commonField (envField n ξ h k m b)) X)) ∂P ≤
    ∫ X, famSum lam (fun k m b =>
      dD H (commonField (N := N) (envField n ξ h k m b)) X ^ 2) ∂P := by
  intro P U
  -- the Gibbs density `ρ = σ²`
  set σ := gibbsHalf (n + 1) N V s coupling with hσdef
  set ρ := gibbsDensity (n + 1) N V s coupling with hρdef
  have hP : P = (configHaar (n + 1) N).withDensity fun X => ENNReal.ofReal (ρ X) :=
    gibbsLaw_eq_withDensity V hV.continuous hs hc hN
  have hσ : ContDiff ℝ 2 σ := contDiff_gibbsHalf hV hs hc hN
  have hρ : ContDiff ℝ 1 ρ := contDiff_gibbsDensity (hV.of_le one_le_two) hs hc hN
  have hρ0 : ∀ X, 0 ≤ ρ X := gibbsDensity_nonneg V s coupling
  have hρm : Measurable ρ := hρ.continuous.measurable
  have hρσ : ∀ X, ρ X = σ X ^ 2 := fun X => (gibbsHalf_sq V s coupling X).symm
  have hrel : ∀ X, fderiv ℝ σ X = -(σ X / 2) • fderiv ℝ U X := fderiv_gibbsHalf hV hs hc hN
  -- the cut-off family
  obtain ⟨Y, hYdef⟩ : ∃ Y : OneParticle (n + 1) → Fin (n + 1) → Bool →
      ParticleConfig (n + 1) N → ParticleConfig (n + 1) N,
      ∀ k m b, Y k m b = fun X => cfgL lam ξ h m b (k, X) := ⟨_, fun _ _ _ => rfl⟩
  have hF : ∀ m b, ContDiff ℝ 2 (cfgL (N := N) lam ξ h m b) := fun m b =>
    contDiff_cfgL hlam hh m b
  have hYS : ∀ k, lam ≤ ‖k‖ → ∀ m b, Y k m b = commonField (envField n ξ h k m b) := by
    intro k hk m b; rw [hYdef]; exact cfgL_slice hlam ξ h m b hk
  have hY2 : ∀ k m b, ContDiff ℝ 2 (Y k m b) := by
    intro k m b; rw [hYdef]; exact (hF m b).comp (contDiff_const.prodMk contDiff_id)
  have hY1 : ∀ k m b, ContDiff ℝ 1 (Y k m b) := fun k m b => (hY2 k m b).of_le one_le_two
  have cA1 : ∀ m b, Continuous fun p : OneParticle (n + 1) × ParticleConfig (n + 1) N =>
      dD (cdiv (Y p.1 m b)) (Y p.1 m b) p.2 := by
    intro m b; simp only [hYdef]; exact continuous_dD_cdiv_param (hF m b)
  have cN : ∀ m b, Continuous fun p : OneParticle (n + 1) × ParticleConfig (n + 1) N =>
      dD σ (Y p.1 m b) p.2 := by
    intro m b; simp only [hYdef]; exact continuous_dD_param (hσ.of_le one_le_two) (hF m b)
  have cDN : ∀ m b, Continuous fun p : OneParticle (n + 1) × ParticleConfig (n + 1) N =>
      dD (dD σ (Y p.1 m b)) (Y p.1 m b) p.2 := by
    intro m b; simp only [hYdef]; exact continuous_dD_dD_param hσ (hF m b)
  have cA3 : ∀ m b, Continuous fun p : OneParticle (n + 1) × ParticleConfig (n + 1) N =>
      dD H (Y p.1 m b) p.2 := by
    intro m b; simp only [hYdef]; exact continuous_dD_param hH (hF m b)
  -- the frequency indicator
  obtain ⟨Ind, hIndDef⟩ : ∃ Ind : OneParticle (n + 1) → ℝ,
      ∀ k, Ind k = (Set.Ici lam).indicator (fun _ => (1 : ℝ)) ‖k‖ := ⟨_, fun _ => rfl⟩
  have hInd1 : ∀ k, lam ≤ ‖k‖ → Ind k = 1 := fun k hk => by
    rw [hIndDef, indicator_of_mem (show ‖k‖ ∈ Set.Ici lam from hk)]
  have hInd0 : ∀ k, ¬ lam ≤ ‖k‖ → Ind k = 0 := fun k hk => by
    rw [hIndDef, indicator_of_notMem (show ‖k‖ ∉ Set.Ici lam from hk)]
  have hIndnn : ∀ k, 0 ≤ Ind k := fun k => by
    by_cases hk : lam ≤ ‖k‖
    · rw [hInd1 k hk]; exact zero_le_one
    · rw [hInd0 k hk]
  have hIndm : Measurable Ind := by
    have : Ind = fun k => (Set.Ici lam).indicator (fun _ => (1 : ℝ)) ‖k‖ := funext hIndDef
    rw [this]; exact (measurable_const.indicator measurableSet_Ici).comp measurable_norm
  have iW : Integrable (fun k => Ind k * amp n ξ k ^ 2) := by
    have : (fun k => Ind k * amp n ξ k ^ 2) = fun k : OneParticle (n + 1) =>
        (Set.Ici lam).indicator (fun _ => (1 : ℝ)) ‖k‖ * amp n ξ k ^ 2 := by
      funext k; rw [hIndDef]
    rw [this]; exact integrable_freqWeight hξ hlam
  -- `famSum` through the cut-off family
  have hfam : ∀ G : (ParticleConfig (n + 1) N → ParticleConfig (n + 1) N) → ℝ,
      famSum lam (fun k m b => G (commonField (envField n ξ h k m b))) =
        ∫ k, Ind k * ∑ m, ∑ b, G (Y k m b) := by
    intro G
    unfold famSum
    congr 1; funext k
    rw [← hIndDef]
    by_cases hk : lam ≤ ‖k‖
    · simp only [hYS k hk]
    · rw [hInd0 k hk, zero_mul, zero_mul]
  -- continuous coefficient functions
  have cpos : ∀ i, Continuous fun X : ParticleConfig (n + 1) N => ParticlePosition X i :=
    fun i => (posCLM (n + 1) N i).continuous
  have cDh : Continuous (fderiv ℝ h) := hh.continuous_fderiv two_ne_zero
  have cDDh : Continuous (fderiv ℝ (fderiv ℝ h)) :=
    (hh.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  have cDσ : Continuous (fderiv ℝ σ) := hσ.continuous_fderiv two_ne_zero
  have cDDσ : Continuous (fderiv ℝ (fderiv ℝ σ)) :=
    (hσ.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  have cDH : Continuous (fderiv ℝ H) := hH.continuous_fderiv one_ne_zero
  have cnDDh : Continuous fun x => ‖fderiv ℝ (fderiv ℝ h) x‖ :=
    (continuous_norm (E := OneParticle (n + 1) →L[ℝ] OneParticle (n + 1) →L[ℝ] ℝ)).comp cDDh
  have cnDDσ : Continuous fun X => ‖fderiv ℝ (fderiv ℝ σ) X‖ :=
    (continuous_norm (E := ParticleConfig (n + 1) N →L[ℝ] ParticleConfig (n + 1) N →L[ℝ] ℝ)).comp
      cDDσ
  obtain ⟨S0, hS0, cS0⟩ : ∃ S0 : ParticleConfig (n + 1) N → ℝ,
      (∀ X, S0 X = ∑ i, |h (ParticlePosition X i)|) ∧ Continuous S0 :=
    ⟨_, fun _ => rfl, continuous_finsetSum _ fun i _ => (hh.continuous.comp (cpos i)).abs⟩
  obtain ⟨S1, hS1, cS1⟩ : ∃ S1 : ParticleConfig (n + 1) N → ℝ,
      (∀ X, S1 X = ∑ i, |h (ParticlePosition X i)| * ‖fderiv ℝ h (ParticlePosition X i)‖) ∧
        Continuous S1 :=
    ⟨_, fun _ => rfl, continuous_finsetSum _ fun i _ =>
      ((hh.continuous.comp (cpos i)).abs).mul ((cDh.comp (cpos i)).norm)⟩
  obtain ⟨S2, hS2, cS2⟩ : ∃ S2 : ParticleConfig (n + 1) N → ℝ,
      (∀ X, S2 X = ∑ i, |h (ParticlePosition X i)| *
        ‖fderiv ℝ (fderiv ℝ h) (ParticlePosition X i)‖) ∧ Continuous S2 :=
    ⟨_, fun _ => rfl, continuous_finsetSum _ fun i _ =>
      ((hh.continuous.comp (cpos i)).abs).mul (cnDDh.comp (cpos i))⟩
  obtain ⟨qA, hqA, cqA⟩ : ∃ qA : ParticleConfig (n + 1) N → ℝ,
      (∀ X, qA X = 8 * ‖fderiv ℝ σ X‖ ^ 2 * S0 X ^ 2 + 8 * |σ X| *
        (‖fderiv ℝ (fderiv ℝ σ) X‖ * S0 X ^ 2 + ‖fderiv ℝ σ X‖ * S1 X)) ∧ Continuous qA :=
    ⟨_, fun _ => rfl, ((continuous_const.mul (cDσ.norm.pow 2)).mul (cS0.pow 2)).add
      ((continuous_const.mul hσ.continuous.abs).mul
        ((cnDDσ.mul (cS0.pow 2)).add (cDσ.norm.mul cS1)))⟩
  obtain ⟨qL, hqL, iqL⟩ : ∃ qL : ParticleConfig (n + 1) N → ℝ,
      (∀ X, qL X = H X ^ 2 * (σ X ^ 2 * (4 * S2 X) + qA X)) ∧
        Integrable qL (configHaar (n + 1) N) := by
    refine ⟨fun X => H X ^ 2 * (σ X ^ 2 * (4 * S2 X) + qA X), fun _ => rfl, ?_⟩
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (hH.continuous.pow 2).mul (((hσ.continuous.pow 2).mul
        (continuous_const.mul cS2)).add cqA)
    · exact (hHc.comp_left (g := fun x : ℝ => x ^ 2) (by simp)).mul_right
  obtain ⟨qR, hqR, iqR⟩ : ∃ qR : ParticleConfig (n + 1) N → ℝ,
      (∀ X, qR X = ‖fderiv ℝ H X‖ ^ 2 * (4 * σ X ^ 2 * S0 X ^ 2)) ∧
        Integrable qR (configHaar (n + 1) N) := by
    refine ⟨fun X => ‖fderiv ℝ H X‖ ^ 2 * (4 * σ X ^ 2 * S0 X ^ 2), fun _ => rfl, ?_⟩
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (cDH.norm.pow 2).mul ((continuous_const.mul (hσ.continuous.pow 2)).mul (cS0.pow 2))
    · exact ((hHc.fderiv (𝕜 := ℝ)).norm.comp_left (g := fun x : ℝ => x ^ 2) (by simp)).mul_right
  -- per-field bounds above `λ`
  have hbd : ∀ k, lam ≤ ‖k‖ → ∀ m b X,
      |dD (cdiv (Y k m b)) (Y k m b) X| ≤ amp n ξ k ^ 2 * (4 * S2 X) ∧
      |2 * dD σ (Y k m b) X ^ 2 - 2 * σ X * dD (dD σ (Y k m b)) (Y k m b) X| ≤
        amp n ξ k ^ 2 * qA X ∧
      dD H (Y k m b) X ^ 2 ≤ amp n ξ k ^ 2 * (4 * ‖fderiv ℝ H X‖ ^ 2 * S0 X ^ 2) := by
    intro k hk m b X
    rw [hYS k hk m b]
    have hvd : Differentiable ℝ (commonField (N := N) (envField n ξ h k m b)) :=
      (contDiff_commonField ((contDiff_envField hh k m b).of_le one_le_two)).differentiable
        one_ne_zero
    have hy := norm_commonField_envField_le (N := N) ξ h k m b X
    have hz := norm_fderiv_commonField_self_le (N := N) (ξ := ξ) hh k m b X
    have hA1 := abs_dD_cdiv_commonField_le (N := N) (ξ := ξ) hh k m b X
    have hn := abs_dD_le (f := σ) (Y := commonField (N := N) (envField n ξ h k m b)) X
    have hDn := abs_dD_dD_le hσ (hvd X) (Y := commonField (N := N) (envField n ξ h k m b))
    have h3 := abs_dD_le (f := H) (Y := commonField (N := N) (envField n ξ h k m b)) X
    rw [← hS0 X] at hy
    rw [← hS1 X] at hz
    rw [← hS2 X] at hA1
    refine ⟨by linarith, ?_, ?_⟩
    · rw [hqA X]
      exact second_bound (norm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _) (norm_nonneg _) hy hn
        hz hDn
    · have h4 : |dD H (commonField (N := N) (envField n ξ h k m b)) X| ≤
          ‖fderiv ℝ H X‖ * (2 * amp n ξ k * S0 X) :=
        h3.trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
      calc dD H (commonField (N := N) (envField n ξ h k m b)) X ^ 2
          = |dD H (commonField (N := N) (envField n ξ h k m b)) X| ^ 2 := (sq_abs _).symm
        _ ≤ (‖fderiv ℝ H X‖ * (2 * amp n ξ k * S0 X)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h4 2
        _ = _ := by ring
  -- the σ-form integrands
  obtain ⟨Lf, hLf⟩ : ∃ Lf : OneParticle (n + 1) → Fin (n + 1) → Bool →
      ParticleConfig (n + 1) N → ℝ, ∀ k m b X, Lf k m b X =
        σ X ^ 2 * H X ^ 2 * dD (cdiv (Y k m b)) (Y k m b) X -
          H X ^ 2 * (2 * dD σ (Y k m b) X ^ 2 - 2 * σ X * dD (dD σ (Y k m b)) (Y k m b) X) :=
    ⟨_, fun _ _ _ _ => rfl⟩
  obtain ⟨R1, hR1⟩ : ∃ R1 : OneParticle (n + 1) → Fin (n + 1) → Bool →
      ParticleConfig (n + 1) N → ℝ, ∀ k m b X, R1 k m b X = σ X ^ 2 * dD H (Y k m b) X ^ 2 :=
    ⟨_, fun _ _ _ _ => rfl⟩
  have cLf : ∀ m b, Continuous fun p : OneParticle (n + 1) × ParticleConfig (n + 1) N =>
      Lf p.1 m b p.2 := by
    intro m b
    simp only [hLf]
    have cs : Continuous fun p : OneParticle (n + 1) × ParticleConfig (n + 1) N => σ p.2 :=
      hσ.continuous.comp continuous_snd
    have cH : Continuous fun p : OneParticle (n + 1) × ParticleConfig (n + 1) N => H p.2 :=
      hH.continuous.comp continuous_snd
    exact (((cs.pow 2).mul (cH.pow 2)).mul (cA1 m b)).sub ((cH.pow 2).mul
      ((continuous_const.mul ((cN m b).pow 2)).sub ((continuous_const.mul cs).mul (cDN m b))))
  have cR1 : ∀ m b, Continuous fun p : OneParticle (n + 1) × ParticleConfig (n + 1) N =>
      R1 p.1 m b p.2 := by
    intro m b
    simp only [hR1]
    exact ((hσ.continuous.comp continuous_snd).pow 2).mul ((cA3 m b).pow 2)
  have hbL : ∀ k, lam ≤ ‖k‖ → ∀ m b X, |Lf k m b X| ≤ amp n ξ k ^ 2 * qL X := by
    intro k hk m b X
    obtain ⟨b1, b2, -⟩ := hbd k hk m b X
    rw [hLf, hqL]
    have := diff_bound (c1 := σ X ^ 2 * H X ^ 2) (c2 := H X ^ 2) (by positivity) (by positivity)
      b1 b2
    calc _ ≤ _ := this
      _ = _ := by ring
  have hbR : ∀ k, lam ≤ ‖k‖ → ∀ m b X, |R1 k m b X| ≤ amp n ξ k ^ 2 * qR X := by
    intro k hk m b X
    obtain ⟨-, -, b3⟩ := hbd k hk m b X
    rw [hR1, hqR, abs_of_nonneg (by positivity)]
    calc σ X ^ 2 * dD H (Y k m b) X ^ 2
        ≤ σ X ^ 2 * (amp n ξ k ^ 2 * (4 * ‖fderiv ℝ H X‖ ^ 2 * S0 X ^ 2)) :=
          mul_le_mul_of_nonneg_left b3 (sq_nonneg _)
      _ = _ := by ring
  -- (K1) joint integrability
  have hprod : ∀ {q : ParticleConfig (n + 1) N → ℝ}, Integrable q (configHaar (n + 1) N) →
      ∀ {G : OneParticle (n + 1) → Fin (n + 1) → Bool → ParticleConfig (n + 1) N → ℝ},
      (∀ m b, Continuous fun p : OneParticle (n + 1) × ParticleConfig (n + 1) N =>
        G p.1 m b p.2) →
      (∀ k, lam ≤ ‖k‖ → ∀ m b X, |G k m b X| ≤ amp n ξ k ^ 2 * q X) →
      Integrable (fun p : OneParticle (n + 1) × ParticleConfig (n + 1) N =>
        Ind p.1 * ∑ m, ∑ b, G p.1 m b p.2)
        ((volume : Measure (OneParticle (n + 1))).prod (configHaar (n + 1) N)) := by
    intro q iq G cG hG
    have hdom := iW.mul_prod (iq.const_mul (2 * ((n : ℝ) + 1)))
    refine hdom.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact (hIndm.comp measurable_fst).aestronglyMeasurable.mul
        (continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun b _ =>
          cG m b).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      by_cases hk : lam ≤ ‖p.1‖
      · rw [hInd1 _ hk, abs_one, one_mul]
        calc |∑ m, ∑ b, G p.1 m b p.2| ≤ 2 * ((n : ℝ) + 1) * (amp n ξ p.1 ^ 2 * q p.2) :=
              abs_sum_sum_le fun m b => hG p.1 hk m b p.2
          _ = _ := by ring
      · rw [hInd0 _ hk]; simp
  have iΦ1 := hprod iqL cLf hbL
  have iΦR := hprod iqR cR1 hbR
  -- (K2) the left integrand, pointwise in `X`
  have hK2 : ∀ X, ρ X * (H X ^ 2 *
      ((∫ k, Ind k * ∑ m, ∑ b, dD (cdiv (Y k m b)) (Y k m b) X) -
        ∫ k, Ind k * ∑ m, ∑ b, dD (dD U (Y k m b)) (Y k m b) X)) =
      ∫ k, Ind k * ∑ m, ∑ b, Lf k m b X := by
    intro X
    have hpt : ∀ k, Ind k * ∑ m, ∑ b, Lf k m b X = σ X ^ 2 * H X ^ 2 *
        (Ind k * ∑ m, ∑ b, dD (cdiv (Y k m b)) (Y k m b) X -
          Ind k * ∑ m, ∑ b, dD (dD U (Y k m b)) (Y k m b) X) := by
      intro k
      have e : ∀ m b, Lf k m b X = σ X ^ 2 * H X ^ 2 *
          (dD (cdiv (Y k m b)) (Y k m b) X - dD (dD U (Y k m b)) (Y k m b) X) := by
        intro m b
        have := sigma_sq_dD_dD_U hσ (hY1 k m b) hrel X
        rw [hLf]
        linear_combination (H X ^ 2) * this
      simp only [e, ← Finset.mul_sum, Finset.sum_sub_distrib]
      ring
    simp only [hpt]
    rw [integral_const_mul, hρσ]
    by_cases hc0 : σ X ^ 2 * H X ^ 2 = 0
    · have e : ∀ A B : ℝ, σ X ^ 2 * (H X ^ 2 * (A - B)) = σ X ^ 2 * H X ^ 2 * (A - B) :=
        fun A B => by ring
      rw [e, hc0, zero_mul, zero_mul]
    · have hσX : σ X ≠ 0 := fun h0 => hc0 (by rw [h0]; ring)
      have ia1 : Integrable (fun k => Ind k * ∑ m, ∑ b, dD (cdiv (Y k m b)) (Y k m b) X) := by
        refine (iW.mul_const (2 * ((n : ℝ) + 1) * (4 * S2 X))).mono' ?_
          (Eventually.of_forall fun k => ?_)
        · exact hIndm.aestronglyMeasurable.mul (continuous_finsetSum _ fun m _ =>
            continuous_finsetSum _ fun b _ => (cA1 m b).comp
              (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul]
          by_cases hk : lam ≤ ‖k‖
          · rw [hInd1 _ hk, abs_one, one_mul]
            calc _ ≤ 2 * ((n : ℝ) + 1) * (amp n ξ k ^ 2 * (4 * S2 X)) :=
                  abs_sum_sum_le fun m b => (hbd k hk m b X).1
              _ = _ := by ring
          · rw [hInd0 _ hk]; simp
      have hA2 : ∀ k m b, dD (dD U (Y k m b)) (Y k m b) X =
          (2 * dD σ (Y k m b) X ^ 2 - 2 * σ X * dD (dD σ (Y k m b)) (Y k m b) X) / σ X ^ 2 := by
        intro k m b
        rw [eq_div_iff (pow_ne_zero 2 hσX), mul_comm]
        exact sigma_sq_dD_dD_U hσ (hY1 k m b) hrel X
      have ia2 : Integrable (fun k => Ind k * ∑ m, ∑ b, dD (dD U (Y k m b)) (Y k m b) X) := by
        simp only [hA2]
        refine (iW.mul_const (2 * ((n : ℝ) + 1) * (qA X / σ X ^ 2))).mono' ?_
          (Eventually.of_forall fun k => ?_)
        · refine hIndm.aestronglyMeasurable.mul (continuous_finsetSum _ fun m _ =>
            continuous_finsetSum _ fun b _ => ?_).aestronglyMeasurable
          have c1 := (cN m b).comp (continuous_id.prodMk (continuous_const (y := X)))
          have c2 := (cDN m b).comp (continuous_id.prodMk (continuous_const (y := X)))
          exact ((continuous_const.mul (c1.pow 2)).sub (continuous_const.mul c2)).div_const _
        · rw [Real.norm_eq_abs, abs_mul]
          by_cases hk : lam ≤ ‖k‖
          · rw [hInd1 _ hk, abs_one, one_mul]
            have hpos : 0 < σ X ^ 2 := by positivity
            calc _ ≤ 2 * ((n : ℝ) + 1) * (amp n ξ k ^ 2 * (qA X / σ X ^ 2)) := by
                  refine abs_sum_sum_le fun m b => ?_
                  rw [abs_div, abs_of_pos hpos, mul_div_assoc']
                  exact div_le_div_of_nonneg_right (hbd k hk m b X).2.1 hpos.le
              _ = _ := by ring
          · rw [hInd0 _ hk]; simp
      rw [integral_sub ia1 ia2]
      ring
  -- (K3) the right integrand, pointwise in `X`
  have hK3 : ∀ X, ρ X * ∫ k, Ind k * ∑ m, ∑ b, dD H (Y k m b) X ^ 2 =
      ∫ k, Ind k * ∑ m, ∑ b, R1 k m b X := by
    intro X
    rw [← integral_const_mul]
    congr 1; funext k
    simp only [hR1, hρσ, ← Finset.mul_sum]
    ring
  -- (K4) per frequency: `eq:general-second` in σ-form
  have hK4 : ∀ k, ∫ X, Ind k * ∑ m, ∑ b, Lf k m b X ∂(configHaar (n + 1) N) ≤
      ∫ X, Ind k * ∑ m, ∑ b, R1 k m b X ∂(configHaar (n + 1) N) := by
    intro k
    have hw := fun m b => weighted_second_order (μ := configHaar (n + 1) N) hσ hH hHc (hY2 k m b)
    have iL : ∀ m b, Integrable (fun X => Lf k m b X) (configHaar (n + 1) N) := fun m b => by
      simp only [hLf]; exact (hw m b).1
    have iR : ∀ m b, Integrable (fun X => R1 k m b X) (configHaar (n + 1) N) := fun m b => by
      simp only [hR1]; exact (hw m b).2.1
    have hle : ∀ m b, ∫ X, Lf k m b X ∂(configHaar (n + 1) N) ≤
        ∫ X, R1 k m b X ∂(configHaar (n + 1) N) := by
      intro m b
      obtain ⟨-, -, -, heq⟩ := hw m b
      simp only [hLf, hR1]
      rw [heq]
      have : 0 ≤ ∫ X, (σ X * dD H (Y k m b) X + H X * (σ X * cdiv (Y k m b) X +
          2 * dD σ (Y k m b) X)) ^ 2 ∂(configHaar (n + 1) N) :=
        integral_nonneg fun X => sq_nonneg _
      linarith
    rw [integral_const_mul, integral_const_mul,
      integral_finsetSum _ (fun m _ => integrable_finsetSum _ fun b _ => iL m b),
      integral_finsetSum _ (fun m _ => integrable_finsetSum _ fun b _ => iR m b)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (hIndnn k)
    rw [integral_finsetSum _ fun b _ => iL m b, integral_finsetSum _ fun b _ => iR m b]
    exact Finset.sum_le_sum fun b _ => hle m b
  -- assembly
  have e1 : ∀ X, famSum lam (fun k m b => dD (cdiv (commonField (N := N) (envField n ξ h k m b)))
      (commonField (envField n ξ h k m b)) X) =
      ∫ k, Ind k * ∑ m, ∑ b, dD (cdiv (Y k m b)) (Y k m b) X :=
    fun X => hfam (fun Y => dD (cdiv Y) Y X)
  have e2 : ∀ X, famSum lam (fun k m b => dD (dD U (commonField (N := N) (envField n ξ h k m b)))
      (commonField (envField n ξ h k m b)) X) =
      ∫ k, Ind k * ∑ m, ∑ b, dD (dD U (Y k m b)) (Y k m b) X :=
    fun X => hfam (fun Y => dD (dD U Y) Y X)
  have e3 : ∀ X, famSum lam (fun k m b =>
      dD H (commonField (N := N) (envField n ξ h k m b)) X ^ 2) =
      ∫ k, Ind k * ∑ m, ∑ b, dD H (Y k m b) X ^ 2 :=
    fun X => hfam (fun Y => dD H Y X ^ 2)
  simp only [e1, e2, e3]
  rw [hP, integrable_withDensity_ofReal hρm hρ0, integrable_withDensity_ofReal hρm hρ0,
    integral_withDensity_ofReal hρm hρ0, integral_withDensity_ofReal hρm hρ0]
  simp only [hK2, hK3]
  refine ⟨iΦ1.integral_prod_right, iΦR.integral_prod_right, ?_⟩
  have s1 := integral_integral_swap (f := fun k X => Ind k * ∑ m, ∑ b, Lf k m b X) iΦ1
  have s2 := integral_integral_swap (f := fun k X => Ind k * ∑ m, ∑ b, R1 k m b X) iΦR
  rw [← s1, ← s2]
  exact integral_mono iΦ1.integral_prod_left iΦR.integral_prod_left hK4

/-! ### `FrequencyLimitStep` -/

lemma contDiff_profH {n : ℕ} (j : ℕ) (c : OneParticle (n + 1)) :
    ContDiff ℝ 2 (profH j c) := by
  unfold profH
  refine ContDiff.rpow_const_of_ne ?_ fun x => by positivity
  exact contDiff_const.add ((ContDiff.norm_sq ℝ (contDiff_id.sub contDiff_const)).div_const _)

/-- **`sec:Rlocal#frequency-collision-limit`** (L3135–L3139). -/
theorem frequencyLimitStep : FrequencyLimitStep := by
  intro d N s b β hd hN hds hsd hb hβ V hV ξ hξ1 hξ2 lam hlam j c H hH hHc
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hd' : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hs : 0 < s := by linarith
  have hξ : 0 < ξ := by linarith
  have hc : 0 ≤ s * b * β := by positivity
  exact frequencyLimit_aux (by omega) hs hc V (hV.of_le (by norm_cast)) hξ hlam
    (contDiff_profH j c) hH hHc

end RieszPoincare.Providers.WholeRmesoFreq
