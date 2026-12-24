module

public import RieszPoincare.Providers.SmoothCase.MidEqV.OneDim
public import RieszPoincare.Providers.SmoothCase.MiddleCore.Interfaces

@[expose] public section

set_option autoImplicit false

/-!
# The multiscale field of `eq:V`: construction, smoothness and divergence

INTERNAL PROVIDER CONSTRUCTION (no frozen counterpart) for `eq:V` (source §2.5, L989–L1016).

**Route deviation** (see `MidEqV/OneDim.lean`): instead of `V = ∇G_Δ * (ψ_Q - ∫ψ_Q)` we use the
telescoping multiscale field.  With `t_l = z_l - ĉ_l` (`ĉ` the real centre of the cube of level
`j`), `M = m_j^d = ∫ψ_Q` and the 1-D profiles `a_i`, `A_i` of `OneDim.lean`,
`V(z) = M ∑_{i<j} ∑_k (∏_{l<k} a_i(t_l)) A_i(t_k) (∏_{l>k} a_{i+1}(t_l)) e_k`.
Since `A_i' = a_{i+1} - a_i`, `div V = M ∑_{i<j} (∏_l a_{i+1}(t_l) - ∏_l a_i(t_l))
= M (∏_l a_j(t_l) - 1) = ψ_Q - ∫ψ_Q` (`a_0 = 1`).
-/

open Real MeasureTheory Set Filter Finset
open scoped ContDiff Topology

namespace RieszPoincare.Providers.SmoothCase.MidEqV

open RieszPoincare.Providers.SmoothCase.Middle RieszPoincare.Providers.SmoothCase.MiddleCore
open RieszPoincare.Providers.TorusPair RieszPoincareDraft

variable {d : ℕ}

/-! ### Factors -/

/-- The `l`-th factor of the `(i, k)` term: `a_i` for `l < k`, `A_i` for `l = k`, `a_{i+1}` for
`l > k`. -/
noncomputable def fac (i : ℕ) (k l : Fin d) : ℝ → ℝ :=
  if l < k then aP i else if l = k then AP i else aP (i + 1)

lemma fac_periodic (i : ℕ) (k l : Fin d) : Function.Periodic (fac i k l) 1 := by
  unfold fac
  split_ifs
  · exact aP_periodic i
  · exact AP_periodic i
  · exact aP_periodic (i + 1)

lemma contDiff_fac (i : ℕ) (k l : Fin d) : ContDiff ℝ ∞ (fac i k l) := by
  unfold fac
  split_ifs
  · exact contDiff_aP i
  · exact contDiff_AP i
  · exact contDiff_aP (i + 1)

lemma differentiable_fac (i : ℕ) (k l : Fin d) : Differentiable ℝ (fac i k l) :=
  (contDiff_fac i k l).differentiable (by simp)

lemma fac_self (i : ℕ) (k : Fin d) : fac i k k = AP i := by simp [fac]

lemma deriv_fac_self (i : ℕ) (k : Fin d) : deriv (fac i k k) = gP i := by
  rw [fac_self, deriv_AP]

lemma fac_eq_zero (i : ℕ) (k l : Fin d) {t : ℝ}
    (ht : 3 / 2 ^ (i + 1) ≤ ‖(t : UnitAddCircle)‖) : fac i k l t = 0 := by
  unfold fac
  split_ifs
  · exact aP_eq_zero i ht
  · exact AP_eq_zero i ht
  · apply aP_eq_zero (i + 1)
    refine le_trans ?_ ht
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))

lemma deriv_fac_eq_zero (i : ℕ) (k l : Fin d) {t : ℝ}
    (ht : 3 / 2 ^ (i + 1) < ‖(t : UnitAddCircle)‖) : deriv (fac i k l) t = 0 :=
  deriv_eq_zero_of_vanish (fun _ hs => fac_eq_zero i k l hs) ht

/-- The weight `β_l`: `K` for `l = k`, `K 2^i` otherwise. -/
noncomputable def bw (K : ℝ) (i : ℕ) (k l : Fin d) : ℝ := if l = k then K else K * 2 ^ i

lemma bw_nonneg {K : ℝ} (hK : 0 ≤ K) (i : ℕ) (k l : Fin d) : 0 ≤ bw K i k l := by
  unfold bw; split_ifs <;> positivity

lemma abs_fac_le {K : ℝ} (hK : 2 ≤ K) (i : ℕ) (k l : Fin d) (t : ℝ) :
    |fac i k l t| ≤ bw K i k l := by
  have h2 : (0 : ℝ) < 2 ^ i := by positivity
  unfold fac bw
  split_ifs with h1 h3 h3
  · exact absurd h3 (ne_of_lt h1)
  · rw [abs_of_nonneg (aP_nonneg i t)]
    nlinarith [aP_le i t]
  · linarith [abs_AP_le i t]
  · rw [abs_of_nonneg (aP_nonneg (i + 1) t)]
    have := aP_le (i + 1) t
    rw [pow_succ] at this
    nlinarith

lemma abs_deriv_fac_le {B K : ℝ} (hB0 : 0 ≤ B) (hB : ∀ u, |deriv bumpProfile u| ≤ B)
    (hK : 2 ≤ K) (hKB : 16 * π * B ≤ K) (i : ℕ) (k l : Fin d) (t : ℝ) :
    |deriv (fac i k l) t| ≤ 2 ^ i * bw K i k l := by
  have h2 : (0 : ℝ) < 2 ^ i := by positivity
  have h4 : (4 : ℝ) ^ i = 2 ^ i * 2 ^ i := by rw [← mul_pow]; norm_num
  have hp := pi_pos
  unfold fac bw
  split_ifs with h1 h3 h3
  · exact absurd h3 (ne_of_lt h1)
  · have := abs_deriv_aP_le hB0 hB i t
    rw [h4] at this
    have : 4 * π * B ≤ K := by nlinarith
    calc _ ≤ 4 * π * B * (2 ^ i * 2 ^ i) := by assumption
      _ ≤ K * (2 ^ i * 2 ^ i) := by gcongr
      _ = 2 ^ i * (K * 2 ^ i) := by ring
  · rw [deriv_AP]
    have := abs_gP_le i t
    rw [pow_succ] at this
    nlinarith
  · have := abs_deriv_aP_le hB0 hB (i + 1) t
    have h5 : (4 : ℝ) ^ (i + 1) = 4 * (2 ^ i * 2 ^ i) := by rw [pow_succ, h4]; ring
    rw [h5] at this
    calc _ ≤ 4 * π * B * (4 * (2 ^ i * 2 ^ i)) := by assumption
      _ = 16 * π * B * (2 ^ i * 2 ^ i) := by ring
      _ ≤ K * (2 ^ i * 2 ^ i) := by gcongr
      _ = 2 ^ i * (K * 2 ^ i) := by ring

/-! ### Products of factors -/

lemma hasFDerivAt_prodFac (g : Fin d → ℝ → ℝ) (c : Fin d → ℝ)
    (hg : ∀ l, Differentiable ℝ (g l)) (z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) => ∏ l, g l (z l - c l))
      (∑ l, (∏ m ∈ univ.erase l, g m (z m - c m)) •
        (deriv (g l) (z l - c l) • EuclideanSpace.proj (𝕜 := ℝ) l)) z := by
  have h : ∀ l ∈ (univ : Finset (Fin d)), HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) =>
      g l (z l - c l)) (deriv (g l) (z l - c l) • EuclideanSpace.proj (𝕜 := ℝ) l) z := by
    intro l _
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) => z l - c l)
        (EuclideanSpace.proj (𝕜 := ℝ) l) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.sub_const (c l)
    exact ((hg l) (z l - c l)).hasDerivAt.comp_hasFDerivAt z h1
  exact HasFDerivAt.finsetProd h

lemma norm_proj_le (l : Fin d) : ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) l‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa using PiLp.norm_apply_le v l

lemma norm_fderiv_prodFac_le (g : Fin d → ℝ → ℝ) (c : Fin d → ℝ)
    (hg : ∀ l, Differentiable ℝ (g l)) (z : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) => ∏ l, g l (z l - c l)) z‖ ≤
      ∑ l, |∏ m ∈ univ.erase l, g m (z m - c m)| * |deriv (g l) (z l - c l)| := by
  rw [(hasFDerivAt_prodFac g c hg z).fderiv]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have := norm_proj_le (d := d) l
  have h0 := abs_nonneg (∏ m ∈ univ.erase l, g m (z m - c m))
  have h1 := abs_nonneg (deriv (g l) (z l - c l))
  calc _ ≤ |∏ m ∈ univ.erase l, g m (z m - c m)| * (|deriv (g l) (z l - c l)| * 1) := by
        gcongr
    _ = _ := by ring

lemma fderiv_prodFac_single (g : Fin d → ℝ → ℝ) (c : Fin d → ℝ)
    (hg : ∀ l, Differentiable ℝ (g l)) (z : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) => ∏ l, g l (z l - c l)) z
        (EuclideanSpace.single k 1) =
      (∏ m ∈ univ.erase k, g m (z m - c m)) * deriv (g k) (z k - c k) := by
  rw [(hasFDerivAt_prodFac g c hg z).fderiv]
  simp

/-! ### The field -/

/-- The `k`-th component of the lifted field. -/
noncomputable def Vc (d j : ℕ) (κ : Fin d → ℤ) (k : Fin d) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i ∈ range j, mP j ^ d * ∏ l, fac i k l (z l - cellCenterReal j κ l)

/-- The lifted field `V(z) = ∑_k V_k(z) e_k`. -/
noncomputable def Vlift (d j : ℕ) (κ : Fin d → ℤ) (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ k, Vc d j κ k z • EuclideanSpace.single k (1 : ℝ)

/-- The field of `eq:V` on the torus. -/
noncomputable def Vfield (d j : ℕ) (κ : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Vlift d j κ (torusRep d x)

lemma Vlift_apply (j : ℕ) (κ : Fin d → ℤ) (z : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    Vlift d j κ z k = Vc d j κ k z := by
  simp [Vlift, Pi.single_apply]

lemma torusRep_torusProj_apply (z : EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    torusRep d (torusProj d z) l = z l - ⌊z l⌋ := by
  simp [torusRep, torusProj]

lemma Vc_periodic (j : ℕ) (κ : Fin d → ℤ) (k : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    Vc d j κ k (torusRep d (torusProj d z)) = Vc d j κ k z := by
  unfold Vc
  refine sum_congr rfl fun i _ => ?_
  congr 1
  refine prod_congr rfl fun l _ => ?_
  rw [torusRep_torusProj_apply]
  have h := (fac_periodic i k l).sub_int_mul_eq (x := z l - cellCenterReal j κ l) (⌊z l⌋)
  rw [mul_one] at h
  rw [← h]
  ring_nf

lemma Vfield_torusProj (j : ℕ) (κ : Fin d → ℤ) (z : EuclideanSpace ℝ (Fin d)) :
    Vfield d j κ (torusProj d z) = Vlift d j κ z := by
  unfold Vfield Vlift
  simp only [Vc_periodic]

lemma Vfield_lift (j : ℕ) (κ : Fin d → ℤ) :
    (fun z => Vfield d j κ (torusProj d z)) = Vlift d j κ :=
  funext (Vfield_torusProj j κ)

lemma contDiff_Vc (j : ℕ) (κ : Fin d → ℤ) (k : Fin d) : ContDiff ℝ ∞ (Vc d j κ k) := by
  unfold Vc
  refine ContDiff.sum fun i _ => contDiff_const.mul (contDiff_prod fun l _ => ?_)
  exact (contDiff_fac i k l).comp
    ((EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.sub contDiff_const)

lemma contDiff_Vlift (j : ℕ) (κ : Fin d → ℤ) : ContDiff ℝ ∞ (Vlift d j κ) := by
  unfold Vlift
  exact ContDiff.sum fun k _ => (contDiff_Vc j κ k).smul contDiff_const

lemma hasFDerivAt_Vc (j : ℕ) (κ : Fin d → ℤ) (k : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (Vc d j κ k)
      (∑ i ∈ range j, mP j ^ d • fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) =>
        ∏ l, fac i k l (z l - cellCenterReal j κ l)) z) z := by
  have h : ∀ i ∈ range j, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) =>
      mP j ^ d * ∏ l, fac i k l (z l - cellCenterReal j κ l))
      (mP j ^ d • fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) =>
        ∏ l, fac i k l (z l - cellCenterReal j κ l)) z) z := fun i _ =>
    (hasFDerivAt_prodFac (fac i k) (cellCenterReal j κ) (differentiable_fac i k) z
      ).differentiableAt.hasFDerivAt.const_mul _
  have e : Vc d j κ k = ∑ i ∈ range j, fun z : EuclideanSpace ℝ (Fin d) =>
      mP j ^ d * ∏ l, fac i k l (z l - cellCenterReal j κ l) := by
    funext z; simp [Vc, Finset.sum_apply]
  rw [e]
  exact HasFDerivAt.sum h

/-! ### Divergence -/

/-- `∑_k (∏_{m ≠ k} fac_m) g_i(t_k) = ∏ a_{i+1}(t) - ∏ a_i(t)`. -/
lemma telescope_level (i : ℕ) (t : Fin d → ℝ) :
    ∑ k, (∏ m ∈ univ.erase k, fac i k m (t m)) * gP i (t k) =
      ∏ l, aP (i + 1) (t l) - ∏ l, aP i (t l) := by
  have h := prod_sub_ordered (univ : Finset (Fin d)) (fun l => aP (i + 1) (t l))
    (fun l => gP i (t l))
  have hfg : ∀ l, aP (i + 1) (t l) - gP i (t l) = aP i (t l) := fun l => by
    simp only [gP]; ring
  simp only [hfg] at h
  rw [h]
  have hk : ∀ k : Fin d, (∏ m ∈ univ.erase k, fac i k m (t m)) =
      (∏ m ∈ univ with m < k, aP i (t m)) * ∏ m ∈ univ with k < m, aP (i + 1) (t m) := by
    intro k
    rw [prod_filter, prod_filter, ← prod_erase (s := univ) (a := k) (by simp),
      ← prod_erase (s := univ) (a := k) (f := fun m => if k < m then aP (i + 1) (t m) else 1)
        (by simp), ← prod_mul_distrib]
    refine prod_congr rfl fun m hm => ?_
    have hmk : m ≠ k := ne_of_mem_erase hm
    unfold fac
    rcases lt_trichotomy m k with h1 | h1 | h1
    · simp [h1, not_lt.2 h1.le]
    · exact absurd h1 hmk
    · simp [h1, not_lt.2 h1.le, hmk]
  simp only [hk]
  rw [sub_sub_cancel]
  refine sum_congr rfl fun k _ => ?_
  ring

lemma telescope_all (j : ℕ) (t : Fin d → ℝ) :
    ∑ i ∈ range j, ∑ k, (∏ m ∈ univ.erase k, fac i k m (t m)) * gP i (t k) =
      ∏ l, aP j (t l) - 1 := by
  simp only [telescope_level]
  rw [sum_range_sub (fun i => ∏ l, aP i (t l)) j]
  simp [aP_zero_level]

lemma fderiv_Vc_single (j : ℕ) (κ : Fin d → ℤ) (k : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (Vc d j κ k) z (EuclideanSpace.single k 1) =
      mP j ^ d * ∑ i ∈ range j,
        (∏ m ∈ univ.erase k, fac i k m (z m - cellCenterReal j κ m)) *
          gP i (z k - cellCenterReal j κ k) := by
  rw [(hasFDerivAt_Vc j κ k z).fderiv, mul_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [fderiv_prodFac_single (fac i k) (cellCenterReal j κ) (differentiable_fac i k) z k,
    deriv_fac_self]

lemma psiQ_eq_prod (j : ℕ) (κ : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    psiQ d j κ x = ∏ l, fP j (torusRep d x l - cellCenterReal j κ l) := by
  have hx : (fun k => ((torusRep d x k : ℝ) : UnitAddCircle)) = x :=
    RieszPoincare.Providers.TorusKernel.torusProj_torusRep d x
  conv_lhs => rw [← hx]
  rw [psiQ_coe]
  rfl

lemma integral_psiQ (j : ℕ) (κ : Fin d → ℤ) : ∫ y, psiQ d j κ y = mP j ^ d := by
  set F : Fin d → UnitAddCircle → ℝ := fun k w => bumpProfile
    (Real.sin (π * ‖w - cellCenter d j κ k‖) ^ 2 / Real.sin (π / 2 ^ (j + 1)) ^ 2) with hF
  have h1 : (∫ y, psiQ d j κ y) = ∫ y : Fin d → UnitAddCircle, ∏ k, F k (y k) := rfl
  rw [h1, integral_fintype_prod_volume_eq_prod F]
  rw [show mP j ^ d = ∏ _k : Fin d, mP j by simp]
  refine prod_congr rfl fun k _ => ?_
  set G : UnitAddCircle → ℝ := fun w => bumpProfile
    (Real.sin (π * ‖w‖) ^ 2 / Real.sin (π / 2 ^ (j + 1)) ^ 2) with hG
  show ∫ w, G (w - cellCenter d j κ k) = _
  rw [integral_sub_right_eq_self (fun w : UnitAddCircle => bumpProfile
    (Real.sin (π * ‖w‖) ^ 2 / Real.sin (π / 2 ^ (j + 1)) ^ 2)) (cellCenter d j κ k)]
  rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
  unfold mP
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [fP, sw, sin_sq_pi_norm_coe]

lemma torusDiv_Vfield (j : ℕ) (κ : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    torusDiv (Vfield d j κ) x = psiQ d j κ x - ∫ y, psiQ d j κ y := by
  unfold torusDiv
  have hc : ∀ k : Fin d, (fun z => Vfield d j κ (torusProj d z) k) = Vc d j κ k := fun k =>
    funext fun z => by rw [Vfield_torusProj, Vlift_apply]
  simp only [hc, fderiv_Vc_single]
  rw [← mul_sum, sum_comm, telescope_all, integral_psiQ, psiQ_eq_prod, mul_sub, mul_one]
  congr 1
  have hm : mP j ≠ 0 := (mP_pos j).ne'
  simp only [aP]
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  field_simp

end RieszPoincare.Providers.SmoothCase.MidEqV
