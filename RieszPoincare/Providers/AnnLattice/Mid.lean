module

public import RieszPoincare.Providers.AnnLattice.Common

@[expose] public section

/-!
# `lem:ann#middle-frequency` (manuscript L619–L625), from the continuum angular sign

Divide by `R^{2-p}` and rescale frequencies by `R`: the summand becomes `fMid p (ℓ/R) (k/R)`,
a jointly continuous function (the projected factor has a quadratic zero at `k = ±ℓ` and
`p < 2`).  Uniform Riemann convergence (`riemann_uniform`) over the compact range
`1/4 ≤ |ℓ/R| ≤ A`, together with strict positivity of the continuum integral
(`ContinuumAngularSignStmt`, the source's `lem:ann#continuum-angular-sign` in integrated form)
and compactness, gives a common positive lower bound.
-/

open Real Finset MeasureTheory Filter Topology

namespace RieszPoincare.Providers.AnnLattice

open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.Ann

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- `Ψ(m, κ) = (|m|² - (m·κ)² / max(|κ|², 1/4)) |m|^{-p}` (equal to `|P_κ m|² |m|^{-p}` for
`|κ| ≥ 1/2`; `Ψ(0, κ) = 0`). -/
noncomputable def psiM (p : ℝ) (m κ : E d) : ℝ :=
  (‖m‖ ^ 2 - inner ℝ m κ ^ 2 * cutInv κ) * ‖m‖ ^ (-p)

/-- The rescaled middle-range integrand `2Ψ(a,κ) - Ψ(a+κ,κ) - Ψ(a-κ,κ)`. -/
noncomputable def fMid (p : ℝ) (a κ : E d) : ℝ :=
  2 * psiM p a κ - psiM p (a + κ) κ - psiM p (a - κ) κ

lemma inner_sq_cutInv_le (m κ : E d) : inner ℝ m κ ^ 2 * cutInv κ ≤ ‖m‖ ^ 2 := by
  have h1 : inner ℝ m κ ^ 2 ≤ ‖m‖ ^ 2 * ‖κ‖ ^ 2 := by
    have := abs_real_inner_le_norm m κ
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hmax : 0 < max (‖κ‖ ^ 2) (1 / 4) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have h2 : ‖κ‖ ^ 2 * cutInv κ ≤ 1 := by
    rw [cutInv, ← div_eq_mul_inv, div_le_one hmax]; exact le_max_left _ _
  calc inner ℝ m κ ^ 2 * cutInv κ ≤ ‖m‖ ^ 2 * ‖κ‖ ^ 2 * cutInv κ :=
        mul_le_mul_of_nonneg_right h1 (cutInv_nonneg κ)
    _ = ‖m‖ ^ 2 * (‖κ‖ ^ 2 * cutInv κ) := by ring
    _ ≤ ‖m‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = ‖m‖ ^ 2 := mul_one _

lemma psiM_nonneg (p : ℝ) (m κ : E d) : 0 ≤ psiM p m κ := by
  unfold psiM
  have := inner_sq_cutInv_le m κ
  have : 0 ≤ ‖m‖ ^ (-p) := Real.rpow_nonneg (norm_nonneg _) _
  have : 0 ≤ ‖m‖ ^ 2 - inner ℝ m κ ^ 2 * cutInv κ := by linarith
  positivity

lemma psiM_le {p : ℝ} (hp2 : p < 2) (m κ : E d) : psiM p m κ ≤ ‖m‖ ^ (2 - p) := by
  unfold psiM
  rcases eq_or_ne m 0 with rfl | hm
  · simp [Real.zero_rpow (by linarith : (2 : ℝ) - p ≠ 0)]
  have hm0 : 0 < ‖m‖ := norm_pos_iff.2 hm
  have h1 := inner_sq_cutInv_le m κ
  have h2 : 0 ≤ inner ℝ m κ ^ 2 * cutInv κ := mul_nonneg (sq_nonneg _) (cutInv_nonneg κ)
  have hr : 0 ≤ ‖m‖ ^ (-p) := Real.rpow_nonneg (norm_nonneg _) _
  calc (‖m‖ ^ 2 - inner ℝ m κ ^ 2 * cutInv κ) * ‖m‖ ^ (-p) ≤ ‖m‖ ^ 2 * ‖m‖ ^ (-p) :=
        mul_le_mul_of_nonneg_right (by linarith) hr
    _ = ‖m‖ ^ (2 - p) := by
        rw [sub_eq_add_neg, Real.rpow_add hm0, Real.rpow_two]

lemma psiM_zero (p : ℝ) (κ : E d) : psiM p 0 κ = 0 := by simp [psiM]

lemma continuous_psiM {p : ℝ} (hp2 : p < 2) :
    Continuous (fun z : (E d) × (E d) => psiM p z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨m₀, κ₀⟩
  by_cases hm : m₀ = 0
  · subst hm
    have hup : Tendsto (fun z : (E d) × (E d) => ‖z.1‖ ^ (2 - p)) (𝓝 ((0 : E d), κ₀))
        (𝓝 0) := by
      have hc : ContinuousAt (fun z : (E d) × (E d) => ‖z.1‖ ^ (2 - p)) ((0 : E d), κ₀) :=
        ContinuousAt.rpow_const
          (by fun_prop : Continuous fun z : (E d) × (E d) => ‖z.1‖).continuousAt
          (Or.inr (by linarith))
      have h0 : ‖((0 : E d), κ₀).1‖ ^ (2 - p) = 0 := by
        simp [Real.zero_rpow (by linarith : (2 : ℝ) - p ≠ 0)]
      rw [← h0]; exact hc
    show Tendsto (fun z : (E d) × (E d) => psiM p z.1 z.2) (𝓝 ((0 : E d), κ₀))
      (𝓝 (psiM p (0 : E d) κ₀))
    rw [psiM_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun z => psiM_nonneg p z.1 z.2) (fun z => psiM_le hp2 z.1 z.2)
  · have hn : ‖m₀‖ ≠ 0 := norm_ne_zero_iff.2 hm
    have h1 : Continuous fun z : (E d) × (E d) =>
        ‖z.1‖ ^ 2 - inner ℝ z.1 z.2 ^ 2 * cutInv z.2 := by fun_prop
    have h2 : ContinuousAt (fun z : (E d) × (E d) => ‖z.1‖ ^ (-p)) (m₀, κ₀) :=
      ContinuousAt.rpow_const
        (by fun_prop : Continuous fun z : (E d) × (E d) => ‖z.1‖).continuousAt (Or.inl hn)
    exact h1.continuousAt.mul h2

lemma continuous_fMid {p : ℝ} (hp2 : p < 2) :
    Continuous (fun z : (E d) × (E d) => fMid p z.1 z.2) := by
  have h := continuous_psiM (d := d) hp2
  unfold fMid
  have hg1 : Continuous fun z : (E d) × (E d) => ((z.1 + z.2, z.2) : (E d) × (E d)) := by
    fun_prop
  have hg2 : Continuous fun z : (E d) × (E d) => ((z.1 - z.2, z.2) : (E d) × (E d)) := by
    fun_prop
  have h1 : Continuous (fun z : (E d) × (E d) => psiM p (z.1 + z.2) z.2) :=
    Continuous.comp (g := fun z : (E d) × (E d) => psiM p z.1 z.2)
      (f := fun z : (E d) × (E d) => ((z.1 + z.2, z.2) : (E d) × (E d))) h hg1
  have h2 : Continuous (fun z : (E d) × (E d) => psiM p (z.1 - z.2) z.2) :=
    Continuous.comp (g := fun z : (E d) × (E d) => psiM p z.1 z.2)
      (f := fun z : (E d) × (E d) => ((z.1 - z.2, z.2) : (E d) × (E d))) h hg2
  exact ((continuous_const.mul h).sub h1).sub h2

/-- Homogeneity / identification of `fMid` with the true summand on `|c K| ≥ 1/2`. -/
lemma fMid_smul {p c : ℝ} (hc : 0 < c) {v K : E d} (hK : 1 / 2 ≤ ‖c • K‖) :
    fMid p (c • v) (c • K) = c ^ 2 * c ^ (-p) *
      (‖projPerp K v‖ ^ 2 * (2 * ‖v‖ ^ (-p) - ‖v + K‖ ^ (-p) - ‖v - K‖ ^ (-p))) := by
  have hcut : cutInv (c • K) = (‖c • K‖ ^ 2)⁻¹ := cutInv_of_le hK
  have hK0 : 0 < ‖c • K‖ := by linarith
  have hKn : ‖K‖ ≠ 0 := by
    intro h; rw [norm_smul, h, mul_zero] at hK0; exact lt_irrefl _ hK0
  have hcK : ‖c • K‖ = c * ‖K‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have hq : ∀ σ : ℝ, (σ = 1 ∨ σ = -1 ∨ σ = 0) →
      ‖c • v + σ • (c • K)‖ ^ 2 - inner ℝ (c • v + σ • (c • K)) (c • K) ^ 2 * cutInv (c • K) =
        c ^ 2 * ‖projPerp K v‖ ^ 2 := by
    intro σ _
    rw [hcut, norm_projPerp_apply_sq, hcK, norm_add_sq_real]
    simp only [inner_add_left, inner_smul_left, inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc, RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm K v]
    field_simp
    simp only [sq_abs]
    ring
  have hplus : psiM p (c • v + c • K) (c • K) =
      c ^ 2 * ‖projPerp K v‖ ^ 2 * (c ^ (-p) * ‖v + K‖ ^ (-p)) := by
    unfold psiM
    have := hq 1 (Or.inl rfl)
    rw [one_smul] at this
    rw [this, ← smul_add, norm_smul_rpow_neg hc]
  have hminus : psiM p (c • v - c • K) (c • K) =
      c ^ 2 * ‖projPerp K v‖ ^ 2 * (c ^ (-p) * ‖v - K‖ ^ (-p)) := by
    unfold psiM
    have := hq (-1) (Or.inr (Or.inl rfl))
    rw [neg_one_smul, ← sub_eq_add_neg] at this
    rw [this, ← smul_sub, norm_smul_rpow_neg hc]
  have hzero : psiM p (c • v) (c • K) = c ^ 2 * ‖projPerp K v‖ ^ 2 * (c ^ (-p) * ‖v‖ ^ (-p)) := by
    unfold psiM
    have := hq 0 (Or.inr (Or.inr rfl))
    rw [zero_smul, add_zero] at this
    rw [this, norm_smul_rpow_neg hc]
  unfold fMid
  rw [hzero, hplus, hminus]
  ring

/-- **`lem:ann#continuum-angular-sign`** in the integrated form used by `#middle-frequency`:
the continuum annular average of `|P_y a|² (2|a|^{-p} - |a+y|^{-p} - |a-y|^{-p})` is positive.
(Residual input: not proved here.) -/
def ContinuumAngularSignStmt : Prop :=
  ∀ (d : ℕ) (p : ℝ), 2 ≤ d → 0 < p → p < 2 → ∀ a : EuclideanSpace ℝ (Fin d), a ≠ 0 →
    0 < ∫ y in annE d, ‖projPerp y a‖ ^ 2 * (2 * ‖a‖ ^ (-p) - ‖a + y‖ ^ (-p) - ‖a - y‖ ^ (-p))

lemma integral_fMid_eq (p : ℝ) (a : E d) :
    ∫ y in annE d, fMid p a y = ∫ y in annE d,
      ‖projPerp y a‖ ^ 2 * (2 * ‖a‖ ^ (-p) - ‖a + y‖ ^ (-p) - ‖a - y‖ ^ (-p)) := by
  refine setIntegral_congr_fun measurableSet_annE fun y hy => ?_
  have h := fMid_smul (p := p) (c := 1) one_pos (v := a) (K := y)
    (by rw [one_smul]; linarith [hy.1])
  simpa using h

/-- **`lem:ann#middle-frequency`**, assuming the continuum angular sign. -/
theorem annLat_mid (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (hsign : ContinuumAngularSignStmt) {A : ℝ} (hA : 1 / 4 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∀ ℓ : Fin d → ℤ,
      (R : ℝ) < 4 * ‖freqVec ℓ‖ → ‖freqVec ℓ‖ ≤ A * R →
        c * (R : ℝ) ^ 2 * ‖freqVec ℓ‖ ^ (-p) ≤ annLatSum d p R ℓ := by
  have hd1 : 1 ≤ d := by omega
  set K : Set (E d) := {a | 1 / 4 ≤ ‖a‖ ∧ ‖a‖ ≤ A} with hKdef
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      ((Metric.isBounded_closedBall (x := (0 : E d)) (r := A)).subset ?_)
    intro y hy; simpa [Metric.mem_closedBall, dist_zero_right] using hy.2
  set e0 : E d := (1 / 4 : ℝ) • eV (⟨0, hd1⟩ : Fin d)
  have he0 : e0 ∈ K := by
    have : ‖e0‖ = 1 / 4 := by simp [e0, norm_smul]
    exact ⟨this.ge, this ▸ hA⟩
  have hJc : Continuous (fun a : E d => ∫ y in annE d, fMid p a y) :=
    continuous_parametric_integral_of_continuous (f := fMid p) (continuous_fMid (d := d) hp2)
      isCompact_annE
  obtain ⟨a₀, ha₀K, ha₀min⟩ := hKc.exists_isMinOn ⟨e0, he0⟩ hJc.continuousOn
  set c₀ := ∫ y in annE d, fMid p a₀ y with hc₀
  have hc₀pos : 0 < c₀ := by
    rw [hc₀, integral_fMid_eq]
    refine hsign d p hd hp hp2 a₀ ?_
    intro h; have := ha₀K.1; rw [h, norm_zero] at this; norm_num at this
  have hFc : Continuous (Function.uncurry fun (a : E d) (x : Fin d → ℝ) =>
      fMid p a (WithLp.toLp 2 x)) := by
    have hg : Continuous fun z : (E d) × (Fin d → ℝ) =>
        ((z.1, WithLp.toLp 2 z.2) : (E d) × (E d)) := by fun_prop
    exact Continuous.comp (g := fun z : (E d) × (E d) => fMid p z.1 z.2)
      (f := fun z : (E d) × (Fin d → ℝ) => ((z.1, WithLp.toLp 2 z.2) : (E d) × (E d)))
      (continuous_fMid (d := d) hp2) hg
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (riemann_uniform hd1 hKc hFc (half_pos hc₀pos))
  have h5 : (0 : ℝ) < 5 ^ d := by positivity
  have h4p : (0 : ℝ) < 4 ^ p := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨c₀ / (2 * 5 ^ d * 4 ^ p), by positivity, max R₁ 1, fun R hR ℓ hℓ1 hℓ2 => ?_⟩
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hR
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR1
  set v := freqVec ℓ with hv
  have hL0 : 0 < ‖v‖ := by linarith
  set c : ℝ := (R : ℝ)⁻¹ with hcdef
  have hc : 0 < c := inv_pos.2 hR0
  have haK : c • v ∈ K := by
    have : ‖c • v‖ = ‖v‖ / R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, hcdef, inv_mul_eq_div]
    rw [hKdef, Set.mem_setOf_eq, this, le_div_iff₀ hR0, div_le_iff₀ hR0]
    constructor <;> linarith
  have hRie := hR₁ R (le_trans (le_max_left _ _) hR) _ haK
  have hJ : c₀ ≤ ∫ y in annE d, fMid p (c • v) y := ha₀min haK
  rw [integral_annP (fun y => fMid p (c • v) y)] at hRie
  have hRd : (0 : ℝ) < (R : ℝ) ^ d := by positivity
  have hsum : (R : ℝ) ^ d * (c₀ / 2) ≤
      ∑ k ∈ annulus d R, fMid p (c • v) (WithLp.toLp 2 (latPt R k)) := by
    have h1 := (abs_le.1 hRie).1
    have h2 : c₀ / 2 ≤ (∑ k ∈ annulus d R, fMid p (c • v) (WithLp.toLp 2 (latPt R k))) /
        (R : ℝ) ^ d := by linarith
    rw [le_div_iff₀ hRd] at h2; linarith
  -- identify the summands
  have hterm : ∀ k ∈ annulus d R, fMid p (c • v) (WithLp.toLp 2 (latPt R k)) =
      c ^ 2 * c ^ (-p) * (‖projPerp (freqVec k) v‖ ^ 2 * (2 * ‖v‖ ^ (-p) -
        ‖v + freqVec k‖ ^ (-p) - ‖v - freqVec k‖ ^ (-p))) := by
    intro k hk
    rw [toLp_latPt]
    refine fMid_smul hc ?_
    rw [← toLp_latPt, norm_toLp_latPt hR1, le_div_iff₀ hR0]
    have := (mem_annulus.1 hk).1
    linarith
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hsum
  set S := ∑ k ∈ annulus d R, ‖projPerp (freqVec k) v‖ ^ 2 * (2 * ‖v‖ ^ (-p) -
        ‖v + freqVec k‖ ^ (-p) - ‖v - freqVec k‖ ^ (-p)) with hS
  rw [annLatSum_eq hp R ℓ, ← hS]
  set N : ℝ := ((annulus d R).card : ℝ) with hN
  have hN0 : 0 < N := card_annulus_pos hd1 R
  have hN5 : N ≤ (5 * (R : ℝ)) ^ d := card_annulus_le hR1
  have hcp : c ^ (-p) = (R : ℝ) ^ p := by
    rw [hcdef, Real.inv_rpow hR0.le, Real.rpow_neg hR0.le, inv_inv]
  have hc2 : c ^ 2 * (R : ℝ) ^ 2 = 1 := by rw [hcdef]; field_simp
  have hRp : (R : ℝ) ^ p * (R : ℝ) ^ (-p) = 1 := by
    rw [← Real.rpow_add hR0, add_neg_cancel, Real.rpow_zero]
  -- S ≥ R^{d+2-p} c₀/2
  have hS1 : (R : ℝ) ^ d * (c₀ / 2) * ((R : ℝ) ^ 2 * (R : ℝ) ^ (-p)) ≤ S := by
    have := mul_le_mul_of_nonneg_right hsum
      (by positivity : (0 : ℝ) ≤ (R : ℝ) ^ 2 * (R : ℝ) ^ (-p))
    calc _ ≤ _ := this
      _ = (c ^ 2 * (R : ℝ) ^ 2) * ((R : ℝ) ^ p * (R : ℝ) ^ (-p)) * S := by rw [hcp]; ring
      _ = S := by rw [hc2, hRp]; ring
  have hLp : ‖v‖ ^ (-p) ≤ 4 ^ p * (R : ℝ) ^ (-p) := by
    have h1 : (R : ℝ) / 4 ≤ ‖v‖ := by linarith
    have h2 : ‖v‖ ^ (-p) ≤ ((R : ℝ) / 4) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    have h3 : ((R : ℝ) / 4) ^ (-p) = 4 ^ p * (R : ℝ) ^ (-p) := by
      rw [Real.div_rpow hR0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
      field_simp
    linarith
  have hRpos : 0 < (R : ℝ) ^ (-p) := Real.rpow_pos_of_pos hR0 _
  calc c₀ / (2 * 5 ^ d * 4 ^ p) * (R : ℝ) ^ 2 * ‖v‖ ^ (-p)
      ≤ c₀ / (2 * 5 ^ d * 4 ^ p) * (R : ℝ) ^ 2 * (4 ^ p * (R : ℝ) ^ (-p)) :=
        mul_le_mul_of_nonneg_left hLp (by positivity)
    _ = ((5 * (R : ℝ)) ^ d)⁻¹ * ((R : ℝ) ^ d * (c₀ / 2) * ((R : ℝ) ^ 2 * (R : ℝ) ^ (-p))) := by
        rw [mul_pow]; field_simp
    _ ≤ N⁻¹ * S := by
        gcongr

end RieszPoincare.Providers.AnnLattice
