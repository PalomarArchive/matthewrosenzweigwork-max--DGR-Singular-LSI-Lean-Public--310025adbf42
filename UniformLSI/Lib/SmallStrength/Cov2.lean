module

public import Mathlib
public import UniformLSI.Lib.SmallStrength.Cov

/-!
# The covariance bound: iteration of the contraction
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace UniformLSI.Lib.SmallStrength

open UniformLSI

noncomputable section

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem C0_nonneg {M D : ℝ} (hM : 0 ≤ M) (hD : 1 ≤ D) : 0 ≤ C0 M D := by
  unfold C0; nlinarith [sq_nonneg (2 * M)]

omit [Fintype ι] [DecidableEq ι] in
theorem card_mul_aH_le {G : Data d ι} {M b D : ℝ} (hC : Cx G M b D) :
    (G.S.card : ℝ) * aH G.v ≤ b := by
  have hv := hC.good.toOk.vok
  have hb := hC.good.bud
  unfold Bud at hb
  have h1 : 0 ≤ ∫ x, G.φ x ∂torusHaar d := integral_nonneg hC.good.toOk.φ0
  have h2 := mul_le_mul_of_nonneg_left (aH_le_a₁ hv) (Nat.cast_nonneg G.S.card)
  linarith

omit [Fintype ι] [DecidableEq ι] in
theorem theta_nonneg {G : Data d ι} {M b D : ℝ} (hC : Cx G M b D) (hS : G.S.Nonempty) :
    0 ≤ theta G M D := by
  have hM0 : 0 ≤ M := by
    obtain ⟨i, _⟩ := hS
    exact ((hC.good.q0 i 0).trans (hC.good.qM i 0))
  have hn : (1 : ℝ) ≤ G.S.card := by exact_mod_cast Finset.card_pos.mpr hS
  unfold theta
  refine mul_nonneg ?_ ?_
  · have : 1 / (G.S.card : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]; exact hn
    linarith
  · have := C0_nonneg hM0 hC.hD
    have := aH_nonneg hC.good.toOk.vok
    nlinarith

omit [Fintype ι] [DecidableEq ι] in
theorem theta_le {G : Data d ι} {M b D : ℝ} (hC : Cx G M b D) (hS : G.S.Nonempty)
    (hb : 2 * C0 M D * b ≤ 1) : theta G M D ≤ 1 - 1 / (2 * (G.S.card : ℝ)) := by
  have hM0 : 0 ≤ M := by
    obtain ⟨i, _⟩ := hS
    exact ((hC.good.q0 i 0).trans (hC.good.qM i 0))
  have hn : (1 : ℝ) ≤ G.S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hnpos : (0 : ℝ) < G.S.card := by linarith
  have hC0 := C0_nonneg hM0 hC.hD
  have ha0 := aH_nonneg hC.good.toOk.vok
  have h1 := card_mul_aH_le hC
  have hε : C0 M D * aH G.v ≤ 1 / (2 * (G.S.card : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have : C0 M D * ((G.S.card : ℝ) * aH G.v) ≤ C0 M D * b := mul_le_mul_of_nonneg_left h1 hC0
    nlinarith
  have hinv : 0 ≤ 1 / (G.S.card : ℝ) := by positivity
  have hle : 1 / (G.S.card : ℝ) ≤ 1 := by rw [div_le_one hnpos]; exact hn
  unfold theta
  have e : 1 / (2 * (G.S.card : ℝ)) = (1 / (G.S.card : ℝ)) / 2 := by field_simp
  have hε0 : 0 ≤ C0 M D * aH G.v := mul_nonneg hC0 ha0
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) hε0]

omit [Fintype ι] in
theorem Tit_inv {G : Data d ι} {M b D : ℝ} (hC : Cx G M b D) (hS : G.S.Nonempty) (z₀ : Torus d)
    {H0 : (ι → Torus d) → ℝ} (hm : Measurable H0) {B : ℝ} (hB : ∀ Z, |H0 Z| ≤ B)
    (hdep : DepOn G H0) (hosc : Osc G (ww G.v D z₀) 1 H0) (J : ℕ) :
    Measurable ((Tsite G)^[J] H0) ∧ (∀ Z, |(Tsite G)^[J] H0 Z| ≤ B) ∧
      DepOn G ((Tsite G)^[J] H0) ∧ Osc G (ww G.v D z₀) ((theta G M D) ^ J) ((Tsite G)^[J] H0) := by
  induction J with
  | zero => exact ⟨hm, hB, hdep, by simpa using hosc⟩
  | succ J ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨measurable_Tsite hC.good.toOk h1, abs_Tsite_le hC.good h1 h2, Tsite_depOn h3, ?_⟩
    have := Tsite_osc hC z₀ h1 h2 (pow_nonneg (theta_nonneg hC hS) J) h4
    rw [pow_succ]; exact this

theorem integral_Tit {G : Data d ι} {M b D : ℝ} (hC : Cx G M b D) (hS : G.S.Nonempty)
    (z₀ : Torus d) {H0 : (ι → Torus d) → ℝ} (hm : Measurable H0) {B : ℝ} (hB : ∀ Z, |H0 Z| ≤ B)
    (hdep : DepOn G H0) (hosc : Osc G (ww G.v D z₀) 1 H0) (J : ℕ) :
    ∫ Z, (Tsite G)^[J] H0 Z ∂(Qm G) = ∫ Z, H0 Z ∂(Qm G) := by
  induction J with
  | zero => simp
  | succ J ih =>
    obtain ⟨h1, h2, _, _⟩ := Tit_inv hC hS z₀ hm hB hdep hosc J
    rw [Function.iterate_succ_apply', integral_Tsite hC.good hS h1 h2, ih]

theorem abs_sub_integral_le {G : Data d ι} {M b D : ℝ} (hC : Cx G M b D) (z₀ : Torus d)
    {H : (ι → Torus d) → ℝ} (hm : Measurable H) {B : ℝ} (hB : ∀ Z, |H Z| ≤ B) {t : ℝ}
    (hdep : DepOn G H) (hosc : Osc G (ww G.v D z₀) t H) (ht : 0 ≤ t) (Z : ι → Torus d) :
    |H Z - ∫ Z', H Z' ∂(Qm G)| ≤ t * (4 * G.S.card) := by
  have := Qm_isProb hC.good.toOk
  have hv := hC.good.toOk.vok
  have hbound : ∀ Z', |H Z - H Z'| ≤ t * (4 * G.S.card) := fun Z' => by
    refine (abs_sub_le_of_osc hdep hosc Z Z').trans (mul_le_mul_of_nonneg_left ?_ ht)
    have := Finset.sum_le_card_nsmul G.S (fun a => ww G.v D z₀ (Z a) + ww G.v D z₀ (Z' a)) 4
      fun a _ => by
        have := ww_le_two hv hC.hD z₀ (Z a)
        have := ww_le_two hv hC.hD z₀ (Z' a)
        linarith
    simpa [mul_comm] using this
  have e : H Z - ∫ Z', H Z' ∂(Qm G) = ∫ Z', (H Z - H Z') ∂(Qm G) := by
    rw [integral_sub (integrable_const _) (integrable_of_bdd hm B hB)]
    simp
  rw [e]
  have := norm_integral_le_of_norm_le_const (μ := Qm G) (f := fun Z' => H Z - H Z')
    (C := t * (4 * G.S.card)) (Filter.Eventually.of_forall fun Z' => by
      rw [Real.norm_eq_abs]; exact hbound Z')
  simpa [Real.norm_eq_abs] using this

theorem cov_core {G : Data d ι} {M b D : ℝ} (hC : Cx G M b D) (hb : 2 * C0 M D * b ≤ 1)
    (x z : Torus d) :
    |∫ Z, Fs G x Z * Fs G z Z ∂(Qm G) - (∫ Z, Fs G x Z ∂(Qm G)) * ∫ Z, Fs G z Z ∂(Qm G)| ≤
      2 * G.S.card * CB M (aH G.v) (convH G.v (x - z)) := by
  have hG := hC.good
  have := Qm_isProb hG.toOk
  by_cases hS : G.S = ∅
  · have : ∀ y Z, Fs G y Z = 1 := fun y Z => by simp [Fs, hS]
    simp [this, hS]
  have hSne : G.S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
  set n : ℝ := (G.S.card : ℝ) with hn
  have hn1 : (1 : ℝ) ≤ n := by rw [hn]; exact_mod_cast Finset.card_pos.mpr hSne
  set θ := theta G M D with hθ
  have hθ0 : 0 ≤ θ := theta_nonneg hC hSne
  have hθ1 : θ ≤ 1 - 1 / (2 * n) := theta_le hC hSne hb
  have hθlt : θ < 1 := by
    have : 0 < 1 / (2 * n) := by positivity
    linarith
  set CB' := CB M (aH G.v) (convH G.v (x - z)) with hCB'
  have hCB0 : 0 ≤ CB' := by
    have hM0 : 0 ≤ M := by
      obtain ⟨i, _⟩ := hSne
      exact (hG.q0 i 0).trans (hG.qM i 0)
    have := aH_nonneg hG.toOk.vok
    have := convH_nonneg hG.toOk.vok (x - z)
    unfold CB'; unfold CB; positivity
  -- data for the iteration
  have hFm := measurable_Fs hG.toOk z
  have hFb : ∀ Z, |Fs G z Z| ≤ 1 := fun Z => by
    rw [abs_of_nonneg (Fs_nonneg G z Z)]; exact Fs_le_one hG.toOk z Z
  have hFdep : DepOn G (Fs G z) := fun Z Z' h => Fs_depOn z h
  have hFosc : Osc G (ww G.v D z) 1 (Fs G z) := Fs_osc hG.toOk z
  have inv := Tit_inv hC hSne z hFm hFb hFdep hFosc
  set H : ℕ → (ι → Torus d) → ℝ := fun J => (Tsite G)^[J] (Fs G z) with hH
  have hFx := measurable_Fs hG.toOk x
  have hFxb : ∀ Z, |Fs G x Z| ≤ 1 := fun Z => by
    rw [abs_of_nonneg (Fs_nonneg G x Z)]; exact Fs_le_one hG.toOk x Z
  have hint : ∀ {K : (ι → Torus d) → ℝ}, Measurable K → ∀ {B : ℝ}, (∀ Z, |K Z| ≤ B) →
      Integrable K (Qm G) := fun hK _ hB => integrable_of_bdd hK _ hB
  -- Step A
  have stepA : ∀ J : ℕ, |∫ Z, Fs G x Z * (Fs G z Z - H J Z) ∂(Qm G)| ≤
      CB' * ∑ j ∈ Finset.range J, θ ^ j := by
    intro J
    induction J with
    | zero => simp [hH]
    | succ J ih =>
      obtain ⟨m1, b1, d1, o1⟩ := inv J
      have e : ∀ Z, Fs G x Z * (Fs G z Z - H (J + 1) Z) =
          Fs G x Z * (Fs G z Z - H J Z) + Fs G x Z * (H J Z - Tsite G (H J) Z) := fun Z => by
        simp only [hH, Function.iterate_succ_apply']; ring
      have i1 : Integrable (fun Z => Fs G x Z * (Fs G z Z - H J Z)) (Qm G) :=
        integrable_of_bdd (hFx.mul (hFm.sub m1)) (1 * (1 + 1)) fun Z => by
          rw [abs_mul]
          exact mul_le_mul (hFxb Z) ((abs_sub _ _).trans (add_le_add (hFb Z) (b1 Z)))
            (abs_nonneg _) zero_le_one
      have i2 : Integrable (fun Z => Fs G x Z * (H J Z - Tsite G (H J) Z)) (Qm G) :=
        integrable_of_bdd (hFx.mul (m1.sub (measurable_Tsite hG.toOk m1))) (1 * (1 + 1)) fun Z => by
          rw [abs_mul]
          exact mul_le_mul (hFxb Z) ((abs_sub _ _).trans (add_le_add (b1 Z)
            (abs_Tsite_le hG m1 b1 Z))) (abs_nonneg _) zero_le_one
      simp only [e]
      rw [integral_add i1 i2]
      have hT := Q_F_T_bound hC z x hSne m1 b1 (pow_nonneg hθ0 J) o1
      rw [Finset.sum_range_succ, mul_add]
      calc _ ≤ |∫ Z, Fs G x Z * (Fs G z Z - H J Z) ∂(Qm G)| +
            |∫ Z, Fs G x Z * (H J Z - Tsite G (H J) Z) ∂(Qm G)| := abs_add_le _ _
        _ ≤ _ := by
          have := add_le_add ih hT
          calc _ ≤ _ := this
            _ = _ := by ring
  -- geometric sum
  have hgeom : ∀ J : ℕ, ∑ j ∈ Finset.range J, θ ^ j ≤ 2 * n := by
    intro J
    have h1 : (∑ j ∈ Finset.range J, θ ^ j) * (1 - θ) = 1 - θ ^ J := geom_sum_mul_neg θ J
    have h2 : 1 / (2 * n) ≤ 1 - θ := by linarith
    have h3 : θ ^ J ≥ 0 := pow_nonneg hθ0 J
    have hs0 : 0 ≤ ∑ j ∈ Finset.range J, θ ^ j := Finset.sum_nonneg fun j _ => pow_nonneg hθ0 j
    have h4 : (∑ j ∈ Finset.range J, θ ^ j) * (1 / (2 * n)) ≤ 1 := by
      calc _ ≤ (∑ j ∈ Finset.range J, θ ^ j) * (1 - θ) := mul_le_mul_of_nonneg_left h2 hs0
        _ = 1 - θ ^ J := h1
        _ ≤ 1 := by linarith
    have : (∑ j ∈ Finset.range J, θ ^ j) ≤ 2 * n := by
      have h5 : (∑ j ∈ Finset.range J, θ ^ j) * (1 / (2 * n)) * (2 * n) ≤ 1 * (2 * n) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
      have h6 : (∑ j ∈ Finset.range J, θ ^ j) * (1 / (2 * n)) * (2 * n) =
          ∑ j ∈ Finset.range J, θ ^ j := by field_simp
      linarith
    exact this
  -- Step B
  have stepB : ∀ J : ℕ, |∫ Z, Fs G x Z * H J Z ∂(Qm G) -
      (∫ Z, Fs G x Z ∂(Qm G)) * ∫ Z, Fs G z Z ∂(Qm G)| ≤ θ ^ J * (4 * n) := by
    intro J
    obtain ⟨m1, b1, d1, o1⟩ := inv J
    have hm : ∫ Z, H J Z ∂(Qm G) = ∫ Z, Fs G z Z ∂(Qm G) :=
      integral_Tit hC hSne z hFm hFb hFdep hFosc J
    have hdev : ∀ Z, |H J Z - ∫ Z', Fs G z Z' ∂(Qm G)| ≤ θ ^ J * (4 * n) := fun Z => by
      rw [← hm]; exact abs_sub_integral_le hC z m1 b1 d1 o1 (pow_nonneg hθ0 J) Z
    have e : ∫ Z, Fs G x Z * H J Z ∂(Qm G) -
        (∫ Z, Fs G x Z ∂(Qm G)) * ∫ Z, Fs G z Z ∂(Qm G) =
        ∫ Z, Fs G x Z * (H J Z - ∫ Z', Fs G z Z' ∂(Qm G)) ∂(Qm G) := by
      have : (fun Z => Fs G x Z * (H J Z - ∫ Z', Fs G z Z' ∂(Qm G))) =
          fun Z => Fs G x Z * H J Z - (∫ Z', Fs G z Z' ∂(Qm G)) * Fs G x Z := by
        funext Z; ring
      rw [this, integral_sub (integrable_of_bdd (f := fun Z => Fs G x Z * H J Z) (hFx.mul m1) (1 * 1) fun Z => by
          rw [abs_mul]; exact mul_le_mul (hFxb Z) (b1 Z) (abs_nonneg _) zero_le_one)
        ((hint hFx hFxb).const_mul _), integral_const_mul]
      ring
    rw [e]
    have := norm_integral_le_of_norm_le_const (μ := Qm G)
      (f := fun Z => Fs G x Z * (H J Z - ∫ Z', Fs G z Z' ∂(Qm G))) (C := θ ^ J * (4 * n))
      (Filter.Eventually.of_forall fun Z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Fs_nonneg G x Z)]
        calc Fs G x Z * |H J Z - ∫ Z', Fs G z Z' ∂(Qm G)| ≤ 1 * (θ ^ J * (4 * n)) :=
              mul_le_mul (Fs_le_one hG.toOk x Z) (hdev Z) (abs_nonneg _) zero_le_one
          _ = θ ^ J * (4 * n) := one_mul _)
    simpa [Real.norm_eq_abs] using this
  -- conclusion
  have hfin : ∀ J : ℕ, |∫ Z, Fs G x Z * Fs G z Z ∂(Qm G) -
      (∫ Z, Fs G x Z ∂(Qm G)) * ∫ Z, Fs G z Z ∂(Qm G)| ≤ 2 * n * CB' + θ ^ J * (4 * n) := by
    intro J
    obtain ⟨m1, b1, d1, o1⟩ := inv J
    have e : ∫ Z, Fs G x Z * Fs G z Z ∂(Qm G) - (∫ Z, Fs G x Z ∂(Qm G)) * ∫ Z, Fs G z Z ∂(Qm G) =
        ∫ Z, Fs G x Z * (Fs G z Z - H J Z) ∂(Qm G) +
          (∫ Z, Fs G x Z * H J Z ∂(Qm G) -
            (∫ Z, Fs G x Z ∂(Qm G)) * ∫ Z, Fs G z Z ∂(Qm G)) := by
      have : (fun Z => Fs G x Z * (Fs G z Z - H J Z)) =
          fun Z => Fs G x Z * Fs G z Z - Fs G x Z * H J Z := by funext Z; ring
      rw [this, integral_sub
        (integrable_of_bdd (f := fun Z => Fs G x Z * Fs G z Z) (hFx.mul hFm) (1 * 1) fun Z => by
          rw [abs_mul]; exact mul_le_mul (hFxb Z) (hFb Z) (abs_nonneg _) zero_le_one)
        (integrable_of_bdd (f := fun Z => Fs G x Z * H J Z) (hFx.mul m1) (1 * 1) fun Z => by
          rw [abs_mul]; exact mul_le_mul (hFxb Z) (b1 Z) (abs_nonneg _) zero_le_one)]
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ (stepB J))
    refine (stepA J).trans ?_
    calc CB' * ∑ j ∈ Finset.range J, θ ^ j ≤ CB' * (2 * n) :=
          mul_le_mul_of_nonneg_left (hgeom J) hCB0
      _ = 2 * n * CB' := by ring
  have hlim : Filter.Tendsto (fun J : ℕ => 2 * n * CB' + θ ^ J * (4 * n)) Filter.atTop
      (nhds (2 * n * CB' + 0 * (4 * n))) :=
    (tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθlt).mul_const _))
  have := ge_of_tendsto' hlim hfin
  simpa using this

end

end UniformLSI.Lib.SmallStrength
