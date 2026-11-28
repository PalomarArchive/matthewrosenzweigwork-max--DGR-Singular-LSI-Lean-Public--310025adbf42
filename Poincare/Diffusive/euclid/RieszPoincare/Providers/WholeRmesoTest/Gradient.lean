import RieszPoincare.Providers.WholeRmesoTest.Population

set_option autoImplicit false

/-!
# The gradient of `log w_Q` (input of `TestCostStep`, source L3170–L3183)

`log w_Q = −L̃ + (J³/m_r) n_Q − log ∑_{Q'} e^{(J³/m_r) n_{Q'}}` (`logW`). For a configuration vector
`Y` with `|Y_i| ≤ M` for all `i`,
`|D log w_Q(Y)| ≤ C_G J³ L♯ 2^j M`  (`exists_logW_bound`),
i.e. the source's `∑ᵢ |∇ᵢ log w_Q| ≤ C J³ L/r`:
* `|D n_Q(Y)| ≤ 2^j ‖Dψ‖_∞ #(B(c_Q,(d+2)r)) M ≤ C 2^j L♯ m_r M` (support of `ψ_Q`, radius `(d+2)r`,
  possibly `> 1`: `cnt_le` covers it);
* `|D occ_{i,l}(Y)| ≤ 2·2^i ‖Dφ‖_∞ #(B̄(x_l, 2^{-i})) M/(N 2^{-iu}) ≤ C L♯ 2^j M`;
* `D L̃` and the softmax term are convex combinations of these (route deviation: the gradient of the
  log-sum-exp `L̃` replaces the source's weak derivative of the Lipschitz maximum).
-/

open MeasureTheory Real

namespace RieszPoincare.Providers.WholeRmesoTest

open RieszPoincare.Providers.WholeRmeso RieszPoincare.Providers.WholeMain
  RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail RieszPoincare.EuclidIBP

variable {d N : ℕ}

/-! ### Functionals bounded by the maximal particle component -/

/-- `|D Y| ≤ B · M` whenever every particle component of `Y` has norm `≤ M`. -/
def GradBd (D : ParticleConfig d N →L[ℝ] ℝ) (B : ℝ) : Prop :=
  ∀ (Y : ParticleConfig d N) (M : ℝ), 0 ≤ M → (∀ i, ‖ParticlePosition Y i‖ ≤ M) → |D Y| ≤ B * M

lemma GradBd.mono {D : ParticleConfig d N →L[ℝ] ℝ} {B B' : ℝ} (h : GradBd D B) (hB : B ≤ B') :
    GradBd D B' := fun Y M hM hY => (h Y M hM hY).trans (mul_le_mul_of_nonneg_right hB hM)

lemma GradBd.add {D₁ D₂ : ParticleConfig d N →L[ℝ] ℝ} {B₁ B₂ : ℝ} (h₁ : GradBd D₁ B₁)
    (h₂ : GradBd D₂ B₂) : GradBd (D₁ + D₂) (B₁ + B₂) := fun Y M hM hY => by
  rw [ContinuousLinearMap.add_apply]
  calc |D₁ Y + D₂ Y| ≤ |D₁ Y| + |D₂ Y| := abs_add_le _ _
    _ ≤ B₁ * M + B₂ * M := add_le_add (h₁ Y M hM hY) (h₂ Y M hM hY)
    _ = (B₁ + B₂) * M := by ring

lemma GradBd.neg {D : ParticleConfig d N →L[ℝ] ℝ} {B : ℝ} (h : GradBd D B) : GradBd (-D) B :=
  fun Y M hM hY => by rw [ContinuousLinearMap.neg_apply, abs_neg]; exact h Y M hM hY

lemma GradBd.sub {D₁ D₂ : ParticleConfig d N →L[ℝ] ℝ} {B₁ B₂ : ℝ} (h₁ : GradBd D₁ B₁)
    (h₂ : GradBd D₂ B₂) : GradBd (D₁ - D₂) (B₁ + B₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

lemma GradBd.smul {D : ParticleConfig d N →L[ℝ] ℝ} {B : ℝ} (h : GradBd D B) (c : ℝ) :
    GradBd (c • D) (|c| * B) := fun Y M hM hY => by
  rw [ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h Y M hM hY) (abs_nonneg c)

lemma GradBd.sum {ι : Type*} (s : Finset ι) {D : ι → ParticleConfig d N →L[ℝ] ℝ} {B : ι → ℝ}
    (h : ∀ i ∈ s, GradBd (D i) (B i)) : GradBd (∑ i ∈ s, D i) (∑ i ∈ s, B i) :=
  fun Y M hM hY => by
  rw [ContinuousLinearMap.sum_apply, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => h i hi Y M hM hY)

/-- A sub-convex combination keeps a uniform bound. -/
lemma GradBd.wsum {ι : Type*} (s : Finset ι) {D : ι → ParticleConfig d N →L[ℝ] ℝ} {B : ℝ}
    (hB : 0 ≤ B) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i ≤ 1)
    (h : ∀ i ∈ s, GradBd (D i) B) : GradBd (∑ i ∈ s, w i • D i) B := by
  refine (GradBd.sum s fun i hi => (h i hi).smul (w i)).mono ?_
  calc ∑ i ∈ s, |w i| * B = (∑ i ∈ s, w i) * B := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi => by rw [abs_of_nonneg (hw i hi)]
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right hw1 hB
    _ = B := one_mul B

/-! ### The two bumps -/

lemma cubeBump_eq_zero_of {y : OneParticle d} (hy : (d : ℝ) + 2 < ‖y - halfPt d‖) :
    cubeBump d y = 0 := by
  unfold cubeBump
  exact bumpProfile_eq_zero (pow_le_pow_left₀ (by positivity) hy.le 2)

lemma tsupport_cubeBump_subset :
    tsupport (cubeBump d) ⊆ Metric.closedBall (halfPt d) ((d : ℝ) + 2) := by
  refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra h; push Not at h
  exact hy (cubeBump_eq_zero_of h)

lemma hasCompactSupport_cubeBump : HasCompactSupport (cubeBump d) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) tsupport_cubeBump_subset

lemma fderiv_cubeBump_eq_zero {y : OneParticle d} (hy : (d : ℝ) + 2 < ‖y - halfPt d‖) :
    fderiv ℝ (cubeBump d) y = 0 := by
  by_contra h
  have := tsupport_cubeBump_subset (support_fderiv_subset (𝕜 := ℝ) h)
  rw [Metric.mem_closedBall, dist_eq_norm] at this
  linarith

lemma exists_bound_fderiv_cubeBump (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ‖fderiv ℝ (cubeBump d) y‖ ≤ B := by
  have hc : Continuous (fderiv ℝ (cubeBump d)) :=
    (contDiff_cubeBump d (n := 1)).continuous_fderiv one_ne_zero
  have hs : HasCompactSupport (fderiv ℝ (cubeBump d)) :=
    hasCompactSupport_cubeBump.fderiv (𝕜 := ℝ)
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨max C 0, le_max_right _ _, fun y => (hC y).trans (le_max_left _ _)⟩

lemma ballBump_eq_coe : ballBump d = ⇑(ballBumpData d) := rfl

lemma fderiv_ballBump_eq_zero {y : OneParticle d} (hy : 1 < ‖y‖) :
    fderiv ℝ (ballBump d) y = 0 := by
  by_contra h
  have := support_fderiv_subset (𝕜 := ℝ) h
  rw [ballBump_eq_coe, (ballBumpData d).tsupport_eq, Metric.mem_closedBall, dist_zero_right]
    at this
  have : ‖y‖ ≤ 1 := this
  linarith

lemma exists_bound_fderiv_ballBump (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ‖fderiv ℝ (ballBump d) y‖ ≤ B := by
  rw [ballBump_eq_coe]
  have hc : Continuous (fderiv ℝ ⇑(ballBumpData d)) :=
    ((ballBumpData d).contDiff (n := 1)).continuous_fderiv one_ne_zero
  have hs : HasCompactSupport (fderiv ℝ ⇑(ballBumpData d)) :=
    (ballBumpData d).hasCompactSupport.fderiv (𝕜 := ℝ)
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨max C 0, le_max_right _ _, fun y => (hC y).trans (le_max_left _ _)⟩

/-! ### `n_Q` -/

lemma cellCoord_sub_half (j : ℕ) (κ : Fin d → ℤ) (x : OneParticle d) :
    cellCoord j κ x - halfPt d = (2 : ℝ) ^ j • (x - cellCenter j κ) := by
  ext k
  simp [cellCoord, halfPt, cellCenter]
  have := side_mul_two_pow j
  linear_combination ((κ k : ℝ) + 1 / 2) * this

/-- The derivative of `ψ_Q` at `x`. -/
noncomputable def Dpsi (j : ℕ) (κ : Fin d → ℤ) (x : OneParticle d) : OneParticle d →L[ℝ] ℝ :=
  (fderiv ℝ (cubeBump d) (cellCoord j κ x)).comp
    ((2 : ℝ) ^ j • ContinuousLinearMap.id ℝ (OneParticle d))

lemma hasFDerivAt_psiQ (j : ℕ) (κ : Fin d → ℤ) (x : OneParticle d) :
    HasFDerivAt (psiQ j κ) (Dpsi j κ x) x := by
  have hc : HasFDerivAt (cellCoord j κ)
      ((2 : ℝ) ^ j • ContinuousLinearMap.id ℝ (OneParticle d)) x := by
    have h1 := ((2 : ℝ) ^ j • ContinuousLinearMap.id ℝ (OneParticle d)).hasFDerivAt (x := x)
      |>.sub_const (WithLp.toLp 2 (fun k => (κ k : ℝ)))
    have e : cellCoord j κ = fun y => ((2 : ℝ) ^ j • ContinuousLinearMap.id ℝ (OneParticle d)) y -
        WithLp.toLp 2 (fun k => (κ k : ℝ)) := by
      funext y; rw [cellCoord_eq]; simp
    rw [e]; exact h1
  have hb : HasFDerivAt (cubeBump d) (fderiv ℝ (cubeBump d) (cellCoord j κ x))
      (cellCoord j κ x) :=
    ((contDiff_cubeBump d (n := 1)).differentiable one_ne_zero _).hasFDerivAt
  exact hb.comp x hc

lemma norm_Dpsi_le {Bψ : ℝ} (hB0 : 0 ≤ Bψ) (hB : ∀ y, ‖fderiv ℝ (cubeBump d) y‖ ≤ Bψ)
    (j : ℕ) (κ : Fin d → ℤ) (x : OneParticle d) :
    ‖Dpsi j κ x‖ ≤ (2 : ℝ) ^ j * Bψ *
      (if ‖x - cellCenter j κ‖ ≤ ((d : ℝ) + 2) * side j then 1 else 0) := by
  split_ifs with h
  · rw [mul_one]
    unfold Dpsi
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h2 : ‖(2 : ℝ) ^ j • ContinuousLinearMap.id ℝ (OneParticle d)‖ ≤ (2 : ℝ) ^ j := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_id_le)
    calc ‖fderiv ℝ (cubeBump d) (cellCoord j κ x)‖ *
          ‖(2 : ℝ) ^ j • ContinuousLinearMap.id ℝ (OneParticle d)‖
        ≤ Bψ * (2 : ℝ) ^ j := mul_le_mul (hB _) h2 (norm_nonneg _) hB0
      _ = _ := by ring
  · push Not at h
    have hfar : (d : ℝ) + 2 < ‖cellCoord j κ x - halfPt d‖ := by
      rw [cellCoord_sub_half, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hs := side_mul_two_pow j
      have : (2 : ℝ) ^ j * (((d : ℝ) + 2) * side j) = (d : ℝ) + 2 := by
        rw [show (2 : ℝ) ^ j * (((d : ℝ) + 2) * side j) = ((d : ℝ) + 2) * (side j * 2 ^ j) by
          ring, hs, mul_one]
      calc (d : ℝ) + 2 = (2 : ℝ) ^ j * (((d : ℝ) + 2) * side j) := this.symm
        _ < (2 : ℝ) ^ j * ‖x - cellCenter j κ‖ := mul_lt_mul_of_pos_left h (by positivity)
    unfold Dpsi
    rw [fderiv_cubeBump_eq_zero hfar, ContinuousLinearMap.zero_comp, norm_zero, mul_zero]

/-- The derivative of `n_Q` at `X`. -/
noncomputable def DnQ (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) :
    ParticleConfig d N →L[ℝ] ℝ :=
  ∑ i, (Dpsi j κ (ParticlePosition X i)).comp (posCLM d N i)

lemma hasFDerivAt_pos (i : Fin N) (X : ParticleConfig d N) :
    HasFDerivAt (fun X : ParticleConfig d N => ParticlePosition X i) (posCLM d N i) X := by
  have e : (fun X : ParticleConfig d N => ParticlePosition X i) = ⇑(posCLM d N i) :=
    funext fun X => (posCLM_apply i X).symm
  rw [e]; exact (posCLM d N i).hasFDerivAt

lemma hasFDerivAt_nQ (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) :
    HasFDerivAt (fun X => nQ j κ X) (DnQ j κ X) X := by
  unfold nQ DnQ
  exact HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_psiQ j κ _).comp X (hasFDerivAt_pos i X)

lemma gradBd_DnQ {Bψ : ℝ} (hB0 : 0 ≤ Bψ) (hB : ∀ y, ‖fderiv ℝ (cubeBump d) y‖ ≤ Bψ)
    (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) :
    GradBd (DnQ j κ X) ((2 : ℝ) ^ j * Bψ * cnt X (cellCenter j κ) (((d : ℝ) + 2) * side j)) := by
  intro Y M hM hY
  unfold DnQ
  rw [ContinuousLinearMap.sum_apply, cnt_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [ContinuousLinearMap.comp_apply, posCLM_apply]
  have hi : 0 ≤ (if ‖ParticlePosition X i - cellCenter j κ‖ ≤ ((d : ℝ) + 2) * side j
      then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  calc |Dpsi j κ (ParticlePosition X i) (ParticlePosition Y i)|
      ≤ ‖Dpsi j κ (ParticlePosition X i)‖ * ‖ParticlePosition Y i‖ := by
        rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ((2 : ℝ) ^ j * Bψ * (if ‖ParticlePosition X i - cellCenter j κ‖ ≤
          ((d : ℝ) + 2) * side j then 1 else 0)) * M :=
        mul_le_mul (norm_Dpsi_le hB0 hB j κ _) (hY i) (norm_nonneg _) (by positivity)

lemma d_add_two_le (d : ℕ) (j : ℕ) :
    ((d : ℝ) + 2) * side j ≤ (2 : ℝ) ^ (d + 5) * side j / 8 := by
  have h1 : ((d + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (d + 2) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := d + 2)).le
  have h2 : (2 : ℝ) ^ (d + 5) = 2 ^ (d + 2) * 8 := by
    rw [show d + 5 = (d + 2) + 3 by ring, pow_add]; norm_num
  have hs := side_pos j
  push_cast at h1
  rw [h2]
  have : ((d : ℝ) + 2) * side j ≤ 2 ^ (d + 2) * side j := mul_le_mul_of_nonneg_right h1 hs.le
  linarith

/-- `|D n_Q(Y)| ≤ 2^j ‖Dψ‖_∞ 2^{(d+5)u} L♯ m_r M`. -/
lemma gradBd_DnQ' {u : ℝ} (hu : 0 ≤ u) {Bψ : ℝ} (hB0 : 0 ≤ Bψ)
    (hB : ∀ y, ‖fderiv ℝ (cubeBump d) y‖ ≤ Bψ) (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) :
    GradBd (DnQ j κ X) ((2 : ℝ) ^ j * Bψ * (((2 : ℝ) ^ (d + 5)) ^ u *
      (Locc u j X * mr N u j))) := by
  refine (gradBd_DnQ hB0 hB j κ X).mono ?_
  have hc := (cnt_mono X (cellCenter j κ) (d_add_two_le d j)).trans
    (cnt_le u hu (d + 5) le_rfl X (cellCenter j κ))
  exact mul_le_mul_of_nonneg_left hc (by positivity)

/-! ### `occ` and `L̃` -/

/-- `X ↦ 2^i (x_m − x_l)`. -/
noncomputable def occMap (i : ℕ) (l m : Fin N) : ParticleConfig d N →L[ℝ] OneParticle d :=
  (2 : ℝ) ^ i • (posCLM d N m - posCLM d N l)

lemma occMap_apply (i : ℕ) (l m : Fin N) (X : ParticleConfig d N) :
    occMap i l m X = (2 : ℝ) ^ i • (ParticlePosition X m - ParticlePosition X l) := by
  simp [occMap]

/-- The derivative of `occ_{i,l}`. -/
noncomputable def Docc (u : ℝ) (i : ℕ) (l : Fin N) (X : ParticleConfig d N) :
    ParticleConfig d N →L[ℝ] ℝ :=
  (mr N u i)⁻¹ • ∑ m, (fderiv ℝ (ballBump d) (occMap i l m X)).comp (occMap i l m)

lemma hasFDerivAt_occ (u : ℝ) (i : ℕ) (l : Fin N) (X : ParticleConfig d N) :
    HasFDerivAt (fun X => occ u i l X) (Docc u i l X) X := by
  have h : (fun X : ParticleConfig d N => occ u i l X) =
      fun X => (mr N u i)⁻¹ * ∑ m, ballBump d (occMap i l m X) := by
    funext X; unfold occ; simp only [occMap_apply]; rw [div_eq_inv_mul]
  rw [h]
  unfold Docc
  refine (HasFDerivAt.fun_sum fun m _ => ?_).const_mul _
  have hb : ContDiff ℝ 1 (ballBump d) := (ballBumpData d).contDiff
  exact (hb.differentiable one_ne_zero _).hasFDerivAt.comp X (occMap i l m).hasFDerivAt

lemma gradBd_Docc {u : ℝ} (hu : 0 ≤ u) {Bφ : ℝ} (hB0 : 0 ≤ Bφ)
    (hB : ∀ y, ‖fderiv ℝ (ballBump d) y‖ ≤ Bφ) (hN : 1 ≤ N) {i j : ℕ} (hij : i ≤ j) (l : Fin N)
    (X : ParticleConfig d N) :
    GradBd (Docc u i l X) (2 * Bφ * ((2 : ℝ) ^ 3) ^ u * Locc u j X * (2 : ℝ) ^ i) := by
  intro Y M hM hY
  have hmr := mr_pos (by omega : 0 < N) u i
  have hpi : (0 : ℝ) < 2 ^ i := by positivity
  -- each term
  have hterm : ∀ m, |(fderiv ℝ (ballBump d) (occMap i l m X)) (occMap i l m Y)| ≤
      Bφ * (2 * (2 : ℝ) ^ i * M) *
        (if ‖ParticlePosition X m - ParticlePosition X l‖ ≤ (2 : ℝ) ^ 3 * side i / 8
          then 1 else 0) := by
    intro m
    split_ifs with h
    · rw [mul_one, ← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hB _) ?_ (norm_nonneg _) hB0)
      rw [occMap_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hpi]
      have := norm_sub_le (ParticlePosition Y m) (ParticlePosition Y l)
      have := hY m; have := hY l
      nlinarith
    · push Not at h
      have hfar : 1 < ‖occMap i l m X‖ := by
        rw [occMap_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hpi]
        have hs := side_mul_two_pow i
        rw [show (2 : ℝ) ^ 3 * side i / 8 = side i by ring] at h
        calc (1 : ℝ) = 2 ^ i * side i := by rw [mul_comm, hs]
          _ < 2 ^ i * ‖ParticlePosition X m - ParticlePosition X l‖ :=
            mul_lt_mul_of_pos_left h hpi
      rw [fderiv_ballBump_eq_zero hfar, ContinuousLinearMap.zero_apply, abs_zero, mul_zero]
  have hsum : |Docc u i l X Y| ≤ (mr N u i)⁻¹ * (Bφ * (2 * (2 : ℝ) ^ i * M) *
      cnt X (ParticlePosition X l) ((2 : ℝ) ^ 3 * side i / 8)) := by
    unfold Docc
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hmr),
      ContinuousLinearMap.sum_apply]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hmr).le
    rw [cnt_eq_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [ContinuousLinearMap.comp_apply]
    exact hterm m
  have hc := cnt_le u hu 3 hij X (ParticlePosition X l)
  refine hsum.trans ?_
  have hK : 0 ≤ Bφ * (2 * (2 : ℝ) ^ i * M) := by positivity
  calc (mr N u i)⁻¹ * (Bφ * (2 * (2 : ℝ) ^ i * M) *
        cnt X (ParticlePosition X l) ((2 : ℝ) ^ 3 * side i / 8))
      ≤ (mr N u i)⁻¹ * (Bφ * (2 * (2 : ℝ) ^ i * M) *
        (((2 : ℝ) ^ 3) ^ u * (Locc u j X * mr N u i))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hK) (inv_pos.2 hmr).le
    _ = 2 * Bφ * ((2 : ℝ) ^ 3) ^ u * Locc u j X * (2 : ℝ) ^ i * M := by
        field_simp

lemma exists_hasFDerivAt_Lsm {u : ℝ} (hu : 0 ≤ u) {Bφ : ℝ} (hB0 : 0 ≤ Bφ)
    (hB : ∀ y, ‖fderiv ℝ (ballBump d) y‖ ≤ Bφ) (hN : 1 ≤ N) (j : ℕ) (X : ParticleConfig d N) :
    ∃ D, HasFDerivAt (fun X => Lsm u j X) D X ∧
      GradBd D (2 * Bφ * ((2 : ℝ) ^ 3) ^ u * Locc u j X * (2 : ℝ) ^ j) := by
  set τ := lseTemp N j
  have hτ := lseTemp_pos hN j
  set B := 2 * Bφ * ((2 : ℝ) ^ 3) ^ u * Locc u j X * (2 : ℝ) ^ j with hBdef
  have hL := one_le_Locc u j X
  have hBn : 0 ≤ B := by
    have : (0 : ℝ) ≤ ((2 : ℝ) ^ 3) ^ u := Real.rpow_nonneg (by norm_num) _
    have : (0 : ℝ) ≤ Locc u j X := by linarith
    positivity
  have hocc : ∀ p : Fin (j + 1) × Fin N, HasFDerivAt (fun X => occ u p.1 p.2 X / τ)
      (τ⁻¹ • Docc u p.1 p.2 X) X := fun p => by
    simpa only [div_eq_mul_inv] using (hasFDerivAt_occ u p.1 p.2 X).mul_const τ⁻¹
  set S := Real.exp (1 / τ) + ∑ p : Fin (j + 1) × Fin N, Real.exp (occ u p.1 p.2 X / τ)
  have hS : 0 < S := add_pos_of_pos_of_nonneg (Real.exp_pos _)
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun p _ => (hocc p).exp).const_add
    (Real.exp (1 / τ))
  have hlog := (hsum.log hS.ne').const_mul τ
  have eL : (fun X : ParticleConfig d N => Lsm u j X) = fun X => τ * Real.log (Real.exp (1 / τ) +
      ∑ p : Fin (j + 1) × Fin N, Real.exp (occ u p.1 p.2 X / τ)) := by
    funext X; rfl
  refine ⟨_, eL ▸ hlog, ?_⟩
  -- the bound
  have hb : ∀ p ∈ (Finset.univ : Finset (Fin (j + 1) × Fin N)),
      GradBd (τ⁻¹ • Docc u p.1 p.2 X) (τ⁻¹ * B) := by
    intro p _
    have hp : (p.1 : ℕ) ≤ j := Nat.lt_succ_iff.1 p.1.isLt
    have h1 := (gradBd_Docc hu hB0 hB hN hp p.2 X).smul τ⁻¹
    refine h1.mono ?_
    rw [abs_of_pos (inv_pos.2 hτ)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hτ).le
    rw [hBdef]
    have : (2 : ℝ) ^ (p.1 : ℕ) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hp
    have : 0 ≤ 2 * Bφ * ((2 : ℝ) ^ 3) ^ u * Locc u j X := by
      have : (0 : ℝ) ≤ ((2 : ℝ) ^ 3) ^ u := Real.rpow_nonneg (by norm_num) _
      have : (0 : ℝ) ≤ Locc u j X := by linarith
      positivity
    exact mul_le_mul_of_nonneg_left (by assumption) this
  have hw := GradBd.wsum (Finset.univ : Finset (Fin (j + 1) × Fin N))
    (mul_nonneg (inv_pos.2 hτ).le hBn) (fun p => S⁻¹ * Real.exp (occ u p.1 p.2 X / τ))
    (fun p _ => by positivity)
    (by
      rw [← Finset.mul_sum, inv_mul_le_iff₀ hS, mul_one]
      have := (Real.exp_pos (1 / τ)).le
      linarith)
    hb
  have hw' : GradBd (τ • (S⁻¹ • ∑ p : Fin (j + 1) × Fin N,
      Real.exp (occ u p.1 p.2 X / τ) • (τ⁻¹ • Docc u p.1 p.2 X))) B := by
    have e : S⁻¹ • ∑ p : Fin (j + 1) × Fin N,
        Real.exp (occ u p.1 p.2 X / τ) • (τ⁻¹ • Docc u p.1 p.2 X) =
        ∑ p : Fin (j + 1) × Fin N,
          (S⁻¹ * Real.exp (occ u p.1 p.2 X / τ)) • (τ⁻¹ • Docc u p.1 p.2 X) := by
      rw [Finset.smul_sum]; simp_rw [smul_smul, mul_assoc]
    rw [e]
    refine (hw.smul τ).mono (le_of_eq ?_)
    rw [abs_of_pos hτ]; field_simp
  exact hw'

/-! ### `log w_Q` -/

/-- `log w_Q = −L̃ + (J³/m_r) n_Q − log ∑_{Q'} e^{(J³/m_r) n_{Q'}}`. -/
noncomputable def logW (u a T : ℝ) (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) : ℝ :=
  -Lsm u j X + selTemp N u j * nQ j κ X -
    Real.log (∑ κ' ∈ cands d u a T j, Real.exp (selTemp N u j * nQ j κ' X))

lemma wQ_eq_exp {u a T : ℝ} {j : ℕ} {κ : Fin d → ℤ} (hκ : κ ∈ cands d u a T j)
    (X : ParticleConfig d N) : wQ u a T j κ X = Real.exp (logW u a T j κ X) := by
  unfold wQ pQ logW
  rw [Real.exp_sub, Real.exp_add, Real.exp_log (sum_exp_sel_pos hκ X)]
  ring

/-- **Gradient of `log w_Q`.** `|D log w_Q(Y)| ≤ C_G J³ L♯ 2^j max_i |Y_i|`. -/
theorem exists_logW_bound (d : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ∃ CG : ℝ, 0 ≤ CG ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ (a T : ℝ) (j : ℕ) (κ : Fin d → ℤ)
      (X : ParticleConfig d N), ∃ D, HasFDerivAt (logW u a T j κ) D X ∧
        GradBd D (CG * JJ j ^ 3 * Locc u j X * (2 : ℝ) ^ j) := by
  obtain ⟨Bψ, hBψ0, hBψ⟩ := exists_bound_fderiv_cubeBump d
  obtain ⟨Bφ, hBφ0, hBφ⟩ := exists_bound_fderiv_ballBump d
  have h8 : (0 : ℝ) ≤ ((2 : ℝ) ^ 3) ^ u := Real.rpow_nonneg (by norm_num) _
  have hd5 : (0 : ℝ) ≤ ((2 : ℝ) ^ (d + 5)) ^ u := Real.rpow_nonneg (by positivity) _
  refine ⟨2 * Bφ * ((2 : ℝ) ^ 3) ^ u + 2 * Bψ * ((2 : ℝ) ^ (d + 5)) ^ u, by positivity, ?_⟩
  intro N hN a T j κ X
  obtain ⟨DL, hDL, hDLb⟩ := exists_hasFDerivAt_Lsm hu hBφ0 hBφ hN j X
  set sT := selTemp N u j
  have hmr := mr_pos (by omega : 0 < N) u j
  have hsT : 0 < sT := div_pos (pow_pos (JJ_pos j) 3) hmr
  set Z := ∑ κ' ∈ cands d u a T j, Real.exp (sT * nQ j κ' X)
  have hZ : HasFDerivAt (fun X => ∑ κ' ∈ cands d u a T j, Real.exp (sT * nQ j κ' X))
      (∑ κ' ∈ cands d u a T j, Real.exp (sT * nQ j κ' X) • (sT • DnQ j κ' X)) X :=
    HasFDerivAt.fun_sum fun κ' _ => ((hasFDerivAt_nQ j κ' X).const_mul sT).exp
  set L := Locc u j X
  have hL := one_le_Locc u j X
  set Bn := (2 : ℝ) ^ j * Bψ * (((2 : ℝ) ^ (d + 5)) ^ u * (L * mr N u j)) with hBn
  have hBn0 : 0 ≤ Bn := by
    have : 0 ≤ L * mr N u j := mul_nonneg (by linarith) hmr.le
    positivity
  have hJ := one_le_JJ j
  have hJ3 : 1 ≤ JJ j ^ 3 := one_le_pow₀ hJ
  have hfin : 2 * Bφ * ((2 : ℝ) ^ 3) ^ u * L * (2 : ℝ) ^ j + (|sT| * Bn + |sT| * Bn) ≤
      (2 * Bφ * ((2 : ℝ) ^ 3) ^ u + 2 * Bψ * ((2 : ℝ) ^ (d + 5)) ^ u) * JJ j ^ 3 * L *
        (2 : ℝ) ^ j := by
    rw [abs_of_pos hsT, hBn]
    have e : sT * ((2 : ℝ) ^ j * Bψ * (((2 : ℝ) ^ (d + 5)) ^ u * (L * mr N u j))) =
        JJ j ^ 3 * ((2 : ℝ) ^ j * Bψ * (((2 : ℝ) ^ (d + 5)) ^ u * L)) := by
      simp only [sT, selTemp]; field_simp
    rw [e]
    have : 0 ≤ 2 * Bφ * ((2 : ℝ) ^ 3) ^ u * L * (2 : ℝ) ^ j := by
      have : 0 ≤ L := by linarith
      positivity
    nlinarith
  by_cases hc : (cands d u a T j).Nonempty
  swap
  · -- no candidates: `Z = 0`, `log Z = 0` near `X`
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    have e : logW (N := N) u a T j κ = fun X => -Lsm u j X + sT * nQ j κ X := by
      funext X; unfold logW; rw [hc]; simp [sT]
    refine ⟨_, e ▸ hDL.fun_neg.fun_add ((hasFDerivAt_nQ j κ X).const_mul sT), ?_⟩
    refine (hDLb.neg.add ((gradBd_DnQ' hu hBψ0 hBψ j κ X).smul sT)).mono ?_
    have : 0 ≤ |sT| * Bn := mul_nonneg (abs_nonneg _) hBn0
    linarith
  obtain ⟨κ₀, hκ₀⟩ := hc
  have hZpos : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨κ₀, hκ₀⟩
  have hD := (hDL.fun_neg.fun_add ((hasFDerivAt_nQ j κ X).const_mul sT)).fun_sub (hZ.log hZpos.ne')
  refine ⟨_, by unfold logW; exact hD, ?_⟩
  have hsoft : GradBd (Z⁻¹ • ∑ κ' ∈ cands d u a T j,
      Real.exp (sT * nQ j κ' X) • (sT • DnQ j κ' X)) (|sT| * Bn) := by
    have e : Z⁻¹ • ∑ κ' ∈ cands d u a T j, Real.exp (sT * nQ j κ' X) • (sT • DnQ j κ' X) =
        ∑ κ' ∈ cands d u a T j, (Z⁻¹ * Real.exp (sT * nQ j κ' X)) • (sT • DnQ j κ' X) := by
      rw [Finset.smul_sum]; simp_rw [smul_smul, mul_assoc]
    rw [e]
    refine GradBd.wsum _ (mul_nonneg (abs_nonneg _) hBn0) _ (fun _ _ => by positivity)
      (by rw [← Finset.mul_sum, inv_mul_cancel₀ hZpos.ne']) fun κ' _ => ?_
    exact (gradBd_DnQ' hu hBψ0 hBψ j κ' X).smul sT
  exact ((hDLb.neg.add ((gradBd_DnQ' hu hBψ0 hBψ j κ X).smul sT)).sub hsoft).mono
    (by linarith)

/-! ### The derivative of `h_Q = f √w_Q` -/

lemma sqrt_exp_eq (t : ℝ) : √(Real.exp t) = Real.exp (t * 2⁻¹) := by
  rw [show Real.exp t = Real.exp (t * 2⁻¹) ^ 2 by rw [sq, ← Real.exp_add]; ring_nf,
    Real.sqrt_sq (Real.exp_pos _).le]

lemma hQ_eq_exp {u a T : ℝ} {j : ℕ} {κ : Fin d → ℤ} (hκ : κ ∈ cands d u a T j)
    (f : ParticleConfig d N → ℝ) :
    hQ u a T j κ f = fun X => f X * Real.exp (logW u a T j κ X * 2⁻¹) := by
  funext X; unfold hQ; rw [wQ_eq_exp hκ, sqrt_exp_eq]

/-- `D h_Q(Y) = √w_Q (D f(Y) + (f/2) D log w_Q(Y))`. -/
lemma fderiv_hQ_apply {u a T : ℝ} {j : ℕ} {κ : Fin d → ℤ} (hκ : κ ∈ cands d u a T j)
    {f : ParticleConfig d N → ℝ} {X : ParticleConfig d N} (hf : DifferentiableAt ℝ f X)
    {D : ParticleConfig d N →L[ℝ] ℝ} (hD : HasFDerivAt (logW u a T j κ) D X)
    (Y : ParticleConfig d N) :
    fderiv ℝ (hQ u a T j κ f) X Y =
      Real.exp (logW u a T j κ X * 2⁻¹) * (fderiv ℝ f X Y + f X / 2 * D Y) := by
  have h : HasFDerivAt (fun X => f X * Real.exp (logW u a T j κ X * 2⁻¹))
      (f X • (Real.exp (logW u a T j κ X * 2⁻¹) • ((2 : ℝ)⁻¹ • D)) +
        Real.exp (logW u a T j κ X * 2⁻¹) • fderiv ℝ f X) X :=
    hf.hasFDerivAt.fun_mul (hD.mul_const (2 : ℝ)⁻¹).exp
  rw [hQ_eq_exp hκ, h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma exp_half_sq (t : ℝ) : Real.exp (t * 2⁻¹) ^ 2 = Real.exp t := by
  rw [sq, ← Real.exp_add]; ring_nf

end RieszPoincare.Providers.WholeRmesoTest
