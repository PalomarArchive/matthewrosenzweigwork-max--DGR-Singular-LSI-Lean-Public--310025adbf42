module

public import Mathlib
public import UniformLSI.Lib.SmallStrength.Contraction

/-!
# The averaged heat-bath operator `T = n⁻¹ Σ_{i∈S} E_i`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace UniformLSI.Lib.SmallStrength

open UniformLSI

noncomputable section

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem integrable_mul_pd {G : Data d ι} {M b : ℝ} (hG : G.Good M b) {i : ι} (hi : i ∈ G.S)
    {A : Torus d → ℝ} (hAm : Measurable A) {B : ℝ} (hAB : ∀ u, |A u| ≤ B) (Y : ι → Torus d) :
    Integrable (fun u => A u * pd G i Y u) (torusHaar d) :=
  integrable_of_bdd (hAm.mul (measurable_pd hG.toOk i Y)) (B * (2 * M)) fun u => by
    rw [abs_mul, abs_of_nonneg (pd_nonneg hG hi Y u)]
    exact mul_le_mul (hAB u) (pd_le hG hi Y u) (pd_nonneg hG hi Y u) ((abs_nonneg _).trans (hAB u))

omit [Fintype ι] in
theorem measurable_update_slice {H : (ι → Torus d) → ℝ} (hH : Measurable H) (i : ι)
    (Y : ι → Torus d) : Measurable fun u => H (Function.update Y i u) :=
  hH.comp ((measurable_update_uncurry i).comp (measurable_const.prodMk measurable_id))

omit [Fintype ι] in
theorem Esite_diff {G : Data d ι} {M b D : ℝ} (hC : Cx G M b D) (z₀ : Torus d)
    {H : (ι → Torus d) → ℝ} (hHm : Measurable H) {B : ℝ} (hB : ∀ Z, |H Z| ≤ B) {t : ℝ}
    (ht : 0 ≤ t) (hosc : Osc G (ww G.v D z₀) t H) {i j : ι} (hij : i ≠ j) (hi : i ∈ G.S)
    (hj : j ∈ G.S) (Z : ι → Torus d) (z' : Torus d) :
    |Esite G i H (Function.update Z j z') - Esite G i H Z| ≤
      t * (1 + C0 M D * aH G.v) * (ww G.v D z₀ (Z j) + ww G.v D z₀ z') := by
  have hG := hC.good
  have hv := hG.toOk.vok
  have hD := hC.hD
  have hM0 : 0 ≤ M := (hG.q0 i 0).trans (hG.qM i 0)
  set W := ww G.v D z₀ with hW
  set Z' := Function.update Z j z' with hZ'
  have hWm : Measurable W := measurable_ww hv D z₀
  have hW0 : ∀ u, 0 ≤ W u := ww_nonneg hv D z₀
  have hW2 : ∀ u, W u ≤ 2 := ww_le_two hv hD z₀
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hAm : ∀ Y : ι → Torus d, Measurable fun u => H (Function.update Y i u) := fun Y =>
    measurable_update_slice hHm i Y
  have hAB : ∀ (Y : ι → Torus d) u, |H (Function.update Y i u)| ≤ B := fun Y u => hB _
  have hpdm : ∀ Y, Measurable (pd G i Y) := fun Y => measurable_pd hG.toOk i Y
  have int1 := integrable_mul_pd hG hi (hAm Z') (hAB Z') Z'
  have int2 := integrable_mul_pd hG hi (hAm Z) (hAB Z) Z
  have hpdb : ∀ u, |pd G i Z' u - pd G i Z u| ≤ 2 * M := fun u => by
    have h1 := pd_nonneg hG hi Z u
    have h2 := pd_nonneg hG hi Z' u
    have h3 := pd_le hG hi Z u
    have h4 := pd_le hG hi Z' u
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have i3 : Integrable (fun u => (H (Function.update Z' i u) - H (Function.update Z i u)) *
      pd G i Z' u) (torusHaar d) :=
    integrable_mul_pd hG hi ((hAm Z').sub (hAm Z)) (B := 2 * B)
      (fun u => (abs_sub _ _).trans (by linarith [hB (Function.update Z' i u), hB (Function.update Z i u)])) Z'
  have hf : Integrable (fun u => pd G i Z' u - pd G i Z u) (torusHaar d) :=
    (integrable_pd hG hi Z').sub (integrable_pd hG hi Z)
  have i4 : Integrable (fun u => H (Function.update Z i u) * (pd G i Z' u - pd G i Z u))
      (torusHaar d) :=
    integrable_of_bdd ((hAm Z).mul ((hpdm Z').sub (hpdm Z))) (B * (2 * M)) fun u => by
      rw [abs_mul]
      exact mul_le_mul (hB _) (hpdb u) (abs_nonneg _) hB0
  have hsplit : Esite G i H Z' - Esite G i H Z =
      ∫ u, (H (Function.update Z' i u) - H (Function.update Z i u)) * pd G i Z' u ∂torusHaar d +
        ∫ u, H (Function.update Z i u) * (pd G i Z' u - pd G i Z u) ∂torusHaar d := by
    unfold Esite
    rw [← integral_sub int1 int2, ← integral_add i3 i4]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => by simp only; ring)
  -- piece 1
  have P1 : |∫ u, (H (Function.update Z' i u) - H (Function.update Z i u)) * pd G i Z' u
      ∂torusHaar d| ≤ t * (W (Z j) + W z') := by
    calc _ ≤ ∫ u, |(H (Function.update Z' i u) - H (Function.update Z i u)) * pd G i Z' u|
            ∂torusHaar d := abs_integral_le_integral_abs
      _ ≤ ∫ u, t * (W (Z j) + W z') * pd G i Z' u ∂torusHaar d := by
          refine integral_mono i3.abs ((integrable_pd hG hi Z').const_mul _) fun u => ?_
          rw [abs_mul, abs_of_nonneg (pd_nonneg hG hi Z' u)]
          refine mul_le_mul_of_nonneg_right ?_ (pd_nonneg hG hi Z' u)
          have := hosc (Function.update Z i u) j hj z'
          rw [Function.update_of_ne hij.symm] at this
          have e : Function.update Z' i u = Function.update (Function.update Z i u) j z' := by
            rw [hZ']; exact Function.update_comm hij.symm z' u Z
          rw [e]; exact this
      _ = t * (W (Z j) + W z') := by rw [integral_const_mul, integral_pd hG hi Z', mul_one]
  -- piece 2
  have hgs : ∀ u u', H (Function.update Z i u) - H (Function.update Z i u') ≤ t * W u + t * W u' := by
    intro u u'
    have := hosc (Function.update Z i u') i hi u
    rw [Function.update_idem, Function.update_self] at this
    have := (abs_le.mp this).2
    linarith
  have hf0 : ∫ u, (pd G i Z' u - pd G i Z u) ∂torusHaar d = 0 := by
    rw [integral_sub (integrable_pd hG hi Z') (integrable_pd hG hi Z), integral_pd hG hi,
      integral_pd hG hi]; ring
  have h2 : Integrable (fun u => (t * W u) * |pd G i Z' u - pd G i Z u|) (torusHaar d) :=
    integrable_of_bdd ((measurable_const.mul hWm).mul ((hpdm Z').sub (hpdm Z)).abs)
      (t * 2 * (2 * M)) fun u => by
      rw [abs_mul, abs_abs, abs_of_nonneg (mul_nonneg ht (hW0 u))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hW2 u) ht) (hpdb u) (abs_nonneg _) (by positivity)
  have P2 := abs_integral_mul_le (g := fun u => H (Function.update Z i u)) (s := fun u => t * W u)
    (f := fun u => pd G i Z' u - pd G i Z u) B (fun u => hB _) hgs hf hf0 i4 h2
  have P2' : ∫ u, (t * W u) * |pd G i Z' u - pd G i Z u| ∂torusHaar d ≤
      t * (C0 M D * aH G.v * (W (Z j) + W z')) := by
    have := ww_pd_diff hC z₀ hij hi hj Z z'
    calc ∫ u, (t * W u) * |pd G i Z' u - pd G i Z u| ∂torusHaar d
        = t * ∫ u, W u * |pd G i Z u - pd G i Z' u| ∂torusHaar d := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
          simp only
          rw [abs_sub_comm]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this ht
  rw [hsplit]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ t * (W (Z j) + W z') + t * (C0 M D * aH G.v * (W (Z j) + W z')) :=
        add_le_add P1 (P2.trans P2')
    _ = _ := by ring

/-- the averaged heat-bath operator -/
def Tsite (G : Data d ι) (H : (ι → Torus d) → ℝ) (Z : ι → Torus d) : ℝ :=
  (1 / (G.S.card : ℝ)) * ∑ i ∈ G.S, Esite G i H Z

def DepOn (G : Data d ι) (H : (ι → Torus d) → ℝ) : Prop :=
  ∀ Z Z' : ι → Torus d, (∀ a ∈ G.S, Z a = Z' a) → H Z = H Z'

omit [Fintype ι] in
theorem measurable_Tsite {G : Data d ι} {M : ℝ} (hG : G.Ok M) {H : (ι → Torus d) → ℝ}
    (hH : Measurable H) : Measurable (Tsite G H) :=
  Measurable.const_mul (Finset.measurable_sum _ fun i _ => measurable_Esite hG i hH) _

omit [Fintype ι] in
theorem abs_Tsite_le {G : Data d ι} {M b : ℝ} (hG : G.Good M b) {H : (ι → Torus d) → ℝ}
    (hH : Measurable H) {B : ℝ} (hB : ∀ Z, |H Z| ≤ B) (Z : ι → Torus d) : |Tsite G H Z| ≤ B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  unfold Tsite
  by_cases hS : G.S.card = 0
  · simp [hS, hB0]
  · have hpos : (0 : ℝ) < G.S.card := by exact_mod_cast Nat.pos_of_ne_zero hS
    rw [abs_mul, abs_of_pos (by positivity)]
    have : |∑ i ∈ G.S, Esite G i H Z| ≤ G.S.card * B :=
      (Finset.abs_sum_le_sum_abs _ _).trans (by
        simpa using Finset.sum_le_card_nsmul G.S (fun i => |Esite G i H Z|) B
          fun i hi => abs_Esite_le hG hi hH hB Z)
    calc 1 / (G.S.card : ℝ) * |∑ i ∈ G.S, Esite G i H Z| ≤ 1 / (G.S.card : ℝ) * (G.S.card * B) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = B := by field_simp

theorem integral_Tsite {G : Data d ι} {M b : ℝ} (hG : G.Good M b) (hS : G.S.Nonempty)
    {H : (ι → Torus d) → ℝ} (hH : Measurable H) {B : ℝ} (hB : ∀ Z, |H Z| ≤ B) :
    ∫ Z, Tsite G H Z ∂(Qm G) = ∫ Z, H Z ∂(Qm G) := by
  have := Qm_isProb hG.toOk
  have hpos : (0 : ℝ) < G.S.card := by exact_mod_cast Finset.card_pos.mpr hS
  unfold Tsite
  rw [integral_const_mul, integral_finsetSum _ fun i hi =>
    integrable_of_bdd (measurable_Esite hG.toOk i hH) B (abs_Esite_le hG hi hH hB)]
  rw [Finset.sum_congr rfl fun i hi => integral_Esite hG hi hH hB]
  simp only [Finset.sum_const, nsmul_eq_mul]
  field_simp

omit [Fintype ι] in
theorem Esite_depOn {G : Data d ι} {H : (ι → Torus d) → ℝ} (hDep : DepOn G H) {i : ι}
    {Z Z' : ι → Torus d} (h : ∀ a ∈ G.S, Z a = Z' a) : Esite G i H Z = Esite G i H Z' := by
  have hU : ∀ u, Usite G i Z u = Usite G i Z' u := fun u => by
    unfold Usite psi
    rw [Finset.sum_congr rfl fun b hb => by rw [h b (Finset.mem_of_mem_erase hb)]]
  have hN : Nsite G i Z = Nsite G i Z' := by unfold Nsite; simp only [hU]
  unfold Esite pd
  simp only [hU, hN]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only
  have : H (Function.update Z i u) = H (Function.update Z' i u) := by
    refine hDep _ _ fun a ha => ?_
    by_cases hai : a = i
    · subst hai; simp
    · rw [Function.update_of_ne hai, Function.update_of_ne hai]; exact h a ha
  rw [this]

omit [Fintype ι] in
theorem Tsite_depOn {G : Data d ι} {H : (ι → Torus d) → ℝ} (hDep : DepOn G H) :
    DepOn G (Tsite G H) := fun Z Z' h => by
  unfold Tsite
  rw [Finset.sum_congr rfl fun i _ => Esite_depOn hDep h]

omit [Fintype ι] in
theorem Tsite_osc {G : Data d ι} {M b D : ℝ} (hC : Cx G M b D) (z₀ : Torus d)
    {H : (ι → Torus d) → ℝ} (hHm : Measurable H) {B : ℝ} (hB : ∀ Z, |H Z| ≤ B) {t : ℝ}
    (ht : 0 ≤ t) (hosc : Osc G (ww G.v D z₀) t H) :
    Osc G (ww G.v D z₀) (t * ((1 - 1 / (G.S.card : ℝ)) * (1 + C0 M D * aH G.v))) (Tsite G H) := by
  intro Z j hj z'
  set K := t * (1 + C0 M D * aH G.v) * (ww G.v D z₀ (Z j) + ww G.v D z₀ z') with hK
  have hcard : (0 : ℝ) < G.S.card := by exact_mod_cast Finset.card_pos.mpr ⟨j, hj⟩
  have hdiff : ∀ i ∈ G.S.erase j, |Esite G i H (Function.update Z j z') - Esite G i H Z| ≤ K :=
    fun i hi => Esite_diff hC z₀ hHm hB ht hosc (Finset.ne_of_mem_erase hi)
      (Finset.mem_of_mem_erase hi) hj Z z'
  have hj0 : Esite G j H (Function.update Z j z') - Esite G j H Z = 0 := by
    rw [Esite_update_self]; ring
  have hsum : Tsite G H (Function.update Z j z') - Tsite G H Z =
      (1 / (G.S.card : ℝ)) * ∑ i ∈ G.S.erase j,
        (Esite G i H (Function.update Z j z') - Esite G i H Z) := by
    unfold Tsite
    rw [← mul_sub, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase G.S _ hj, hj0, zero_add]
  rw [hsum, abs_mul, abs_of_pos (by positivity)]
  have hcr : ((G.S.erase j).card : ℝ) = G.S.card - 1 := by
    rw [Finset.card_erase_of_mem hj, Nat.cast_sub (Finset.card_pos.mpr ⟨j, hj⟩)]; simp
  have : |∑ i ∈ G.S.erase j, (Esite G i H (Function.update Z j z') - Esite G i H Z)| ≤
      (G.S.card - 1) * K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have := Finset.sum_le_card_nsmul (G.S.erase j)
      (fun i => |Esite G i H (Function.update Z j z') - Esite G i H Z|) K hdiff
    simpa [hcr] using this
  calc 1 / (G.S.card : ℝ) * |∑ i ∈ G.S.erase j,
        (Esite G i H (Function.update Z j z') - Esite G i H Z)|
      ≤ 1 / (G.S.card : ℝ) * ((G.S.card - 1) * K) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by rw [hK]; field_simp

end

end UniformLSI.Lib.SmallStrength
