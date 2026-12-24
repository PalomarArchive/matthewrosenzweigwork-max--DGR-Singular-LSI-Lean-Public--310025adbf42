module

public import RieszPoincare.Providers.SmoothCase.MidEqV.Field

@[expose] public section

set_option autoImplicit false

/-!
# The bounds of `eq:V` and the proof of `EqVStmt`

PROVIDER PROOF of `RieszPoincare.Providers.SmoothCase.MiddleCore.EqVStmt` (graph node `eq:V`,
source §2.5, L989–L1016).

**Route deviation** (see `MidEqV/OneDim.lean`, `MidEqV/Field.lean`): the field is the explicit
multiscale field `Vfield`, not `∇G_Δ * (ψ_Q - ∫ψ_Q)`; the node `eq:middle#torus-green-bounds` is
not used.  The `(i, k)` term of the field lives at scale `2^{-i}`: it vanishes unless every
coordinate of `x - c` is `≤ 3/2^{i+1}`, which forces `2^i ≤ X := (1+2d) 2^j/(1 + 2^j |x-c|)`, and
it is bounded by `K^d 2^{i(d-1)}` (its gradient by `d K^d 2^{id}`).  Summing the geometric series
over `2^i ≤ X` and using `M = ∫ψ_Q ≤ (3r)^d`, `χ ≥ (π (1 + |x-c|/r))^{-d}` gives
`|V| ≤ C R_x χ` and `|∇V| ≤ C χ` with `C` depending only on `d`.
-/

open Real MeasureTheory Set Filter Finset
open scoped ContDiff Topology

namespace RieszPoincare.Providers.SmoothCase.MidEqV

open RieszPoincare.Providers.SmoothCase.Middle RieszPoincare.Providers.SmoothCase.MiddleCore
open RieszPoincare.Providers.TorusPair RieszPoincareDraft

variable {d : ℕ}

/-! ### Geometric sums -/

lemma geom_aux (X : ℝ) (hX : 0 < X) (n : ℕ) :
    ∑ i ∈ range n, (if (2 : ℝ) ^ i ≤ X then (2 : ℝ) ^ i else 0) ≤ 2 ^ n - 1 ∧
    ∑ i ∈ range n, (if (2 : ℝ) ^ i ≤ X then (2 : ℝ) ^ i else 0) ≤ 2 * X := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    rw [sum_range_succ]
    have h2 : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
    have h0 : (0 : ℝ) ≤ 2 ^ n := by positivity
    split_ifs with h
    · constructor <;> linarith [ih.1, ih.2]
    · constructor <;> linarith [ih.1, ih.2]

lemma geom_sum_le (X : ℝ) (hX : 0 < X) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∑ i ∈ range n, (if (2 : ℝ) ^ i ≤ X then ((2 : ℝ) ^ i) ^ m else 0) ≤ 2 * X ^ m := by
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  calc _ ≤ ∑ i ∈ range n, X ^ p * (if (2 : ℝ) ^ i ≤ X then (2 : ℝ) ^ i else 0) := by
        refine sum_le_sum fun i _ => ?_
        split_ifs with h
        · rw [pow_succ]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h p)
            (by positivity)
        · simp
    _ = X ^ p * ∑ i ∈ range n, (if (2 : ℝ) ^ i ≤ X then (2 : ℝ) ^ i else 0) := by
        rw [mul_sum]
    _ ≤ X ^ p * (2 * X) := by
        gcongr
        exact (geom_aux X hX n).2
    _ = 2 * X ^ (p + 1) := by ring

/-! ### Geometry of the cube -/

lemma proj_sub_center (j : ℕ) (κ : Fin d → ℤ) (z : EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    (torusProj d z - cellCenter d j κ) l = ((z l - cellCenterReal j κ l : ℝ) : UnitAddCircle) := by
  simp only [Pi.sub_apply, torusProj, cellCenter, cellCenterReal]
  rw [← AddCircle.coe_sub]

lemma tnorm_proj (j : ℕ) (κ : Fin d → ℤ) (z : EuclideanSpace ℝ (Fin d)) :
    tnorm (torusProj d z - cellCenter d j κ) =
      √(∑ l, ‖((z l - cellCenterReal j κ l : ℝ) : UnitAddCircle)‖ ^ 2) := by
  unfold tnorm
  simp only [proj_sub_center]

/-- `X = (1 + 2d) 2^j / (1 + 2^j |x - c|)`. -/
noncomputable def Xb (d j : ℕ) (κ : Fin d → ℤ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + 2 * d) * 2 ^ j / (1 + 2 ^ j * tnorm (torusProj d z - cellCenter d j κ))

lemma tnorm_nonneg' (w : UnitAddTorus (Fin d)) : 0 ≤ tnorm w := Real.sqrt_nonneg _

lemma Xb_pos (j : ℕ) (κ : Fin d → ℤ) (z : EuclideanSpace ℝ (Fin d)) : 0 < Xb d j κ z := by
  unfold Xb
  have := tnorm_nonneg' (torusProj d z - cellCenter d j κ)
  positivity

lemma level_le {i j : ℕ} (hij : i < j) (κ : Fin d → ℤ) (z : EuclideanSpace ℝ (Fin d))
    (h : ∀ l, ‖((z l - cellCenterReal j κ l : ℝ) : UnitAddCircle)‖ ≤ 3 / 2 ^ (i + 1)) :
    (2 : ℝ) ^ i ≤ Xb d j κ z := by
  unfold Xb
  have hT0 := tnorm_nonneg' (torusProj d z - cellCenter d j κ)
  have hTq : tnorm (torusProj d z - cellCenter d j κ) ≤ d * (3 / 2 ^ (i + 1)) := by
    rw [tnorm_proj]
    have hq : (0 : ℝ) ≤ 3 / 2 ^ (i + 1) := by positivity
    have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
      have : d ≤ d ^ 2 := Nat.le_self_pow two_ne_zero d
      exact_mod_cast this
    have hS : ∑ l, ‖((z l - cellCenterReal j κ l : ℝ) : UnitAddCircle)‖ ^ 2 ≤
        (d * (3 / 2 ^ (i + 1))) ^ 2 := by
      calc _ ≤ ∑ _l : Fin d, (3 / 2 ^ (i + 1) : ℝ) ^ 2 :=
            sum_le_sum fun l _ => pow_le_pow_left₀ (norm_nonneg _) (h l) 2
        _ = d * (3 / 2 ^ (i + 1)) ^ 2 := by simp
        _ ≤ (d : ℝ) ^ 2 * (3 / 2 ^ (i + 1)) ^ 2 :=
            mul_le_mul_of_nonneg_right hdd (sq_nonneg _)
        _ = (d * (3 / 2 ^ (i + 1))) ^ 2 := by ring
    calc _ ≤ √((d * (3 / 2 ^ (i + 1))) ^ 2) := Real.sqrt_le_sqrt hS
      _ = d * (3 / 2 ^ (i + 1)) := Real.sqrt_sq (by positivity)
  have hi : (2 : ℝ) ^ i ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hij.le
  have hu : 0 < 1 + 2 ^ j * tnorm (torusProj d z - cellCenter d j κ) := by positivity
  rw [le_div_iff₀ hu]
  have e : (2 : ℝ) ^ i * (d * (3 / 2 ^ (i + 1))) = 3 * d / 2 := by
    rw [pow_succ]; field_simp
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc (2 : ℝ) ^ i * (1 + 2 ^ j * tnorm (torusProj d z - cellCenter d j κ)) =
        2 ^ i + 2 ^ j * (2 ^ i * tnorm (torusProj d z - cellCenter d j κ)) := by ring
    _ ≤ 2 ^ j + 2 ^ j * (2 ^ i * (d * (3 / 2 ^ (i + 1)))) := by gcongr
    _ = 2 ^ j + 2 ^ j * (3 * d / 2) := by rw [e]
    _ ≤ (1 + 2 * d) * 2 ^ j := by nlinarith

/-! ### Term bounds -/

lemma prod_bw (K : ℝ) (i : ℕ) (k : Fin d) : ∏ l, bw K i k l = K * (K * 2 ^ i) ^ (d - 1) := by
  rw [← mul_prod_erase univ (bw K i k) (mem_univ k)]
  congr 1
  · simp [bw]
  · rw [prod_congr rfl fun m hm => (by simp [bw, ne_of_mem_erase hm] :
      bw K i k m = K * 2 ^ i), prod_const, card_erase_of_mem (mem_univ k), card_univ,
      Fintype.card_fin]

lemma term_bound {K : ℝ} (hK : 2 ≤ K) {i j : ℕ} (hij : i < j) (κ : Fin d → ℤ) (k : Fin d)
    (z : EuclideanSpace ℝ (Fin d)) :
    |∏ l, fac i k l (z l - cellCenterReal j κ l)| ≤
      K * K ^ (d - 1) * (if (2 : ℝ) ^ i ≤ Xb d j κ z then ((2 : ℝ) ^ i) ^ (d - 1) else 0) := by
  have hK0 : 0 ≤ K := by linarith
  by_cases h : ∀ l, ‖((z l - cellCenterReal j κ l : ℝ) : UnitAddCircle)‖ ≤ 3 / 2 ^ (i + 1)
  · rw [if_pos (level_le hij κ z h), abs_prod]
    calc ∏ l, |fac i k l (z l - cellCenterReal j κ l)| ≤ ∏ l, bw K i k l :=
          prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l _ => abs_fac_le hK i k l _
      _ = K * (K * 2 ^ i) ^ (d - 1) := prod_bw K i k
      _ = K * K ^ (d - 1) * ((2 : ℝ) ^ i) ^ (d - 1) := by rw [mul_pow]; ring
  · push Not at h
    obtain ⟨l₀, hl₀⟩ := h
    rw [prod_eq_zero (mem_univ l₀) (fac_eq_zero i k l₀ hl₀.le), abs_zero]
    split_ifs <;> positivity

lemma dterm_bound {B K : ℝ} (hB0 : 0 ≤ B) (hB : ∀ u, |deriv bumpProfile u| ≤ B)
    (hK : 2 ≤ K) (hKB : 16 * π * B ≤ K) {i j : ℕ} (hij : i < j) (κ : Fin d → ℤ) (k : Fin d)
    (z : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) =>
        ∏ l, fac i k l (z l - cellCenterReal j κ l)) z‖ ≤
      d * (K * K ^ (d - 1)) * (if (2 : ℝ) ^ i ≤ Xb d j κ z then ((2 : ℝ) ^ i) ^ d else 0) := by
  have hK0 : 0 ≤ K := by linarith
  refine (norm_fderiv_prodFac_le (fac i k) (cellCenterReal j κ) (differentiable_fac i k) z).trans
    ?_
  by_cases h : ∀ l, ‖((z l - cellCenterReal j κ l : ℝ) : UnitAddCircle)‖ ≤ 3 / 2 ^ (i + 1)
  · rw [if_pos (level_le hij κ z h)]
    have hd1 : 1 ≤ d := Fin.pos k
    have e : ((2 : ℝ) ^ i) ^ d = 2 ^ i * (2 ^ i) ^ (d - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hl : ∀ l : Fin d, |∏ m ∈ univ.erase l, fac i k m (z m - cellCenterReal j κ m)| *
        |deriv (fac i k l) (z l - cellCenterReal j κ l)| ≤
        K * K ^ (d - 1) * ((2 : ℝ) ^ i) ^ d := by
      intro l
      rw [abs_prod]
      calc _ ≤ (∏ m ∈ univ.erase l, bw K i k m) * (2 ^ i * bw K i k l) :=
            mul_le_mul (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun m _ => abs_fac_le hK i k m _)
              (abs_deriv_fac_le hB0 hB hK hKB i k l _) (abs_nonneg _)
              (prod_nonneg fun m _ => bw_nonneg hK0 i k m)
        _ = 2 ^ i * ∏ m, bw K i k m := by
            rw [← mul_prod_erase univ (bw K i k) (mem_univ l)]; ring
        _ = K * K ^ (d - 1) * ((2 : ℝ) ^ i) ^ d := by
            rw [prod_bw, e, mul_pow]; ring
    calc _ ≤ ∑ _l : Fin d, K * K ^ (d - 1) * ((2 : ℝ) ^ i) ^ d := sum_le_sum fun l _ => hl l
      _ = d * (K * K ^ (d - 1)) * ((2 : ℝ) ^ i) ^ d := by simp; ring
  · push Not at h
    obtain ⟨l₀, hl₀⟩ := h
    have hz : ∀ l : Fin d, |∏ m ∈ univ.erase l, fac i k m (z m - cellCenterReal j κ m)| *
        |deriv (fac i k l) (z l - cellCenterReal j κ l)| = 0 := by
      intro l
      by_cases hll : l = l₀
      · subst hll
        rw [deriv_fac_eq_zero i k l hl₀, abs_zero, mul_zero]
      · rw [prod_eq_zero (mem_erase.2 ⟨Ne.symm hll, mem_univ l₀⟩)
          (fac_eq_zero i k l₀ hl₀.le), abs_zero, zero_mul]
    rw [sum_congr rfl fun l _ => hz l, sum_const_zero]
    split_ifs <;> positivity

/-! ### Field bounds on the lift -/

lemma mass_nonneg (j : ℕ) : 0 ≤ mP j ^ d := pow_nonneg (mP_pos j).le d

lemma mass_le (j : ℕ) : mP j ^ d ≤ (3 / 2 ^ j) ^ d :=
  pow_le_pow_left₀ (mP_pos j).le (mP_le j) d

lemma abs_Vc_le {K : ℝ} (hK : 2 ≤ K) (hd : 2 ≤ d) (j : ℕ) (κ : Fin d → ℤ) (k : Fin d)
    (z : EuclideanSpace ℝ (Fin d)) :
    |Vc d j κ k z| ≤ mP j ^ d * (K * K ^ (d - 1)) * (2 * Xb d j κ z ^ (d - 1)) := by
  have hK0 : 0 ≤ K := by linarith
  unfold Vc
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ range j, |mP j ^ d * ∏ l, fac i k l (z l - cellCenterReal j κ l)| ≤
        ∑ i ∈ range j, mP j ^ d * (K * K ^ (d - 1) *
          (if (2 : ℝ) ^ i ≤ Xb d j κ z then ((2 : ℝ) ^ i) ^ (d - 1) else 0)) := by
        refine sum_le_sum fun i hi => ?_
        rw [abs_mul, abs_of_nonneg (mass_nonneg j)]
        exact mul_le_mul_of_nonneg_left (term_bound hK (mem_range.1 hi) κ k z) (mass_nonneg j)
    _ = mP j ^ d * (K * K ^ (d - 1)) * ∑ i ∈ range j,
          (if (2 : ℝ) ^ i ≤ Xb d j κ z then ((2 : ℝ) ^ i) ^ (d - 1) else 0) := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
        gcongr
        · exact mul_nonneg (mass_nonneg j) (by positivity)
        · exact geom_sum_le _ (Xb_pos j κ z) (by omega) j

lemma norm_Vlift_le {K : ℝ} (hK : 2 ≤ K) (hd : 2 ≤ d) (j : ℕ) (κ : Fin d → ℤ)
    (z : EuclideanSpace ℝ (Fin d)) :
    ‖Vlift d j κ z‖ ≤ d * (mP j ^ d * (K * K ^ (d - 1)) * (2 * Xb d j κ z ^ (d - 1))) := by
  unfold Vlift
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖Vc d j κ k z • EuclideanSpace.single k (1 : ℝ)‖ ≤
        ∑ _k : Fin d, mP j ^ d * (K * K ^ (d - 1)) * (2 * Xb d j κ z ^ (d - 1)) := by
        refine sum_le_sum fun k _ => ?_
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
        exact abs_Vc_le hK hd j κ k z
    _ = _ := by simp

lemma norm_fderiv_Vc_le {B K : ℝ} (hB0 : 0 ≤ B) (hB : ∀ u, |deriv bumpProfile u| ≤ B)
    (hK : 2 ≤ K) (hKB : 16 * π * B ≤ K) (hd : 2 ≤ d) (j : ℕ) (κ : Fin d → ℤ) (k : Fin d)
    (z : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (Vc d j κ k) z‖ ≤ mP j ^ d * (d * (K * K ^ (d - 1))) * (2 * Xb d j κ z ^ d) := by
  have hK0 : 0 ≤ K := by linarith
  rw [(hasFDerivAt_Vc j κ k z).fderiv]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ range j, ‖mP j ^ d • fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) =>
        ∏ l, fac i k l (z l - cellCenterReal j κ l)) z‖ ≤
        ∑ i ∈ range j, mP j ^ d * (d * (K * K ^ (d - 1)) *
          (if (2 : ℝ) ^ i ≤ Xb d j κ z then ((2 : ℝ) ^ i) ^ d else 0)) := by
        refine sum_le_sum fun i hi => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mass_nonneg j)]
        exact mul_le_mul_of_nonneg_left (dterm_bound hB0 hB hK hKB (mem_range.1 hi) κ k z)
          (mass_nonneg j)
    _ = mP j ^ d * (d * (K * K ^ (d - 1))) * ∑ i ∈ range j,
          (if (2 : ℝ) ^ i ≤ Xb d j κ z then ((2 : ℝ) ^ i) ^ d else 0) := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
        gcongr
        · exact mul_nonneg (mass_nonneg j) (by positivity)
        · exact geom_sum_le _ (Xb_pos j κ z) (by omega) j

lemma norm_fderiv_Vlift_le {B K : ℝ} (hB0 : 0 ≤ B) (hB : ∀ u, |deriv bumpProfile u| ≤ B)
    (hK : 2 ≤ K) (hKB : 16 * π * B ≤ K) (hd : 2 ≤ d) (j : ℕ) (κ : Fin d → ℤ)
    (z : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (Vlift d j κ) z‖ ≤
      d * (mP j ^ d * (d * (K * K ^ (d - 1))) * (2 * Xb d j κ z ^ d)) := by
  have e : Vlift d j κ = ∑ k, fun z : EuclideanSpace ℝ (Fin d) =>
      Vc d j κ k z • EuclideanSpace.single k (1 : ℝ) := by
    funext z; simp [Vlift, Finset.sum_apply]
  have hF : HasFDerivAt (Vlift d j κ)
      (∑ k, (fderiv ℝ (Vc d j κ k) z).smulRight (EuclideanSpace.single k (1 : ℝ))) z := by
    rw [e]
    exact HasFDerivAt.sum fun k _ =>
      (hasFDerivAt_Vc j κ k z).differentiableAt.hasFDerivAt.smul_const _
  rw [hF.fderiv]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖(fderiv ℝ (Vc d j κ k) z).smulRight (EuclideanSpace.single k (1 : ℝ))‖ ≤
        ∑ _k : Fin d, mP j ^ d * (d * (K * K ^ (d - 1))) * (2 * Xb d j κ z ^ d) := by
        refine sum_le_sum fun k _ => ?_
        rw [ContinuousLinearMap.norm_smulRight_apply, PiLp.norm_single, norm_one, mul_one]
        exact norm_fderiv_Vc_le hB0 hB hK hKB hd j κ k z
    _ = _ := by simp

/-! ### Lower bound for `χ` -/

lemma chiP_ge (j : ℕ) (c x : UnitAddTorus (Fin d)) :
    ((π * (1 + 2 ^ j * tnorm (x - c))) ^ d)⁻¹ ≤ chiP d j c x := by
  obtain ⟨T, hT⟩ : ∃ T, T = tnorm (x - c) := ⟨_, rfl⟩
  rw [← hT]
  have hT0 : 0 ≤ T := by rw [hT]; exact Real.sqrt_nonneg _
  have hT2 : T ^ 2 = ∑ a, ‖x a - c a‖ ^ 2 := by
    rw [hT]; exact Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hS : ∑ a, Real.sin (π * ‖x a - c a‖) ^ 2 ≤ π ^ 2 * T ^ 2 := by
    rw [hT2, mul_sum]
    refine sum_le_sum fun a _ => ?_
    have h0 := norm_nonneg (x a - c a)
    have hhalf : ‖x a - c a‖ ≤ 1 / 2 := by
      have := AddCircle.norm_le_half_period (p := (1 : ℝ)) (x := x a - c a) one_ne_zero
      simpa using this
    have h1 : Real.sin (π * ‖x a - c a‖) ≤ π * ‖x a - c a‖ := Real.sin_le (by positivity)
    have h2 : 0 ≤ Real.sin (π * ‖x a - c a‖) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
    calc Real.sin (π * ‖x a - c a‖) ^ 2 ≤ (π * ‖x a - c a‖) ^ 2 := pow_le_pow_left₀ h2 h1 2
      _ = π ^ 2 * ‖x a - c a‖ ^ 2 := by ring
  have hS0 : 0 ≤ ∑ a, Real.sin (π * ‖x a - c a‖) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hpi : 1 ≤ π ^ 2 := by nlinarith [pi_gt_three]
  have h2j : (0 : ℝ) ≤ 2 ^ j := by positivity
  set Y := 1 + ((2 : ℝ) ^ j) ^ 2 * ∑ a, Real.sin (π * ‖x a - c a‖) ^ 2 with hY
  have hYpos : 0 < Y := by positivity
  set u := 1 + 2 ^ j * T with hu
  have hu0 : 0 < π * u := by positivity
  have hYu : Y ≤ (π * u) ^ 2 := by
    have e1 : (π * u) ^ 2 = π ^ 2 + π ^ 2 * (2 * (2 ^ j * T)) + ((2 : ℝ) ^ j) ^ 2 * (π ^ 2 * T ^ 2) := by
      rw [hu]; ring
    have e2 : 0 ≤ π ^ 2 * (2 * (2 ^ j * T)) := by positivity
    have e3 : ((2 : ℝ) ^ j) ^ 2 * ∑ a, Real.sin (π * ‖x a - c a‖) ^ 2 ≤
        ((2 : ℝ) ^ j) ^ 2 * (π ^ 2 * T ^ 2) := mul_le_mul_of_nonneg_left hS (by positivity)
    rw [e1, hY]; linarith
  have hd4 : -((d : ℝ) / 4) ≤ 0 := by
    have : (0 : ℝ) ≤ d / 4 := by positivity
    linarith
  have h1 : ((π * u) ^ 2) ^ (-((d : ℝ) / 4)) ≤ Y ^ (-((d : ℝ) / 4)) :=
    Real.rpow_le_rpow_of_nonpos hYpos hYu hd4
  have h2 : ((π * u) ^ 2) ^ (-((d : ℝ) / 4)) = (π * u) ^ (-((d : ℝ) / 2)) := by
    rw [← Real.rpow_natCast (π * u) 2, ← Real.rpow_mul hu0.le]
    congr 1; push_cast; ring
  have h3 : ((π * u) ^ (-((d : ℝ) / 2))) ^ 2 = ((π * u) ^ d)⁻¹ := by
    rw [← Real.rpow_natCast ((π * u) ^ (-((d : ℝ) / 2))) 2, ← Real.rpow_mul hu0.le,
      ← Real.rpow_natCast (π * u) d, ← Real.rpow_neg hu0.le]
    congr 1; push_cast; ring
  unfold chiP profH
  rw [← hY, ← h3, ← h2]
  exact pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) h1 2

/-! ### The theorem -/

/-- **`eq:V`** (L989–L993), exact interface `MiddleCore.EqVStmt`. -/
theorem eqV : EqVStmt := by
  intro d hd
  obtain ⟨B, hB0, hB⟩ := exists_bump_deriv_bound
  set K : ℝ := 2 + 16 * π * B with hKdef
  have hK : 2 ≤ K := by have := pi_pos; nlinarith
  have hKB : 16 * π * B ≤ K := by linarith
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨p, rfl⟩ : ∃ p, d = p + 1 := ⟨d - 1, by omega⟩
  have hp : p + 1 - 1 = p := by omega
  set D : ℝ := 1 + 2 * ((p + 1 : ℕ) : ℝ) with hD
  have hD0 : 0 < D := by positivity
  set A : ℝ := K * K ^ p with hA
  have hA0 : 0 ≤ A := by positivity
  set CV : ℝ := 2 * (p + 1) * A * 3 ^ (p + 1) * D ^ p * π ^ (p + 1) with hCV
  set CG : ℝ := 2 * (p + 1) ^ 2 * A * 3 ^ (p + 1) * D ^ (p + 1) * π ^ (p + 1) with hCG
  have hCV0 : 0 ≤ CV := by positivity
  have hCG0 : 0 ≤ CG := by positivity
  refine ⟨CV + CG, by positivity, fun j κ => ⟨Vfield (p + 1) j κ, ?_, ?_, ?_, ?_⟩⟩
  · rw [Vfield_lift]; exact contDiff_Vlift j κ
  · exact torusDiv_Vfield j κ
  · intro x
    -- value bound at the lift `z = torusRep x`
    set z := torusRep (p + 1) x with hz
    have hxz : torusProj (p + 1) z = x := RieszPoincare.Providers.TorusKernel.torusProj_torusRep _ x
    have hV : Vfield (p + 1) j κ x = Vlift (p + 1) j κ z := rfl
    rw [hV]
    have h1 := norm_Vlift_le hK hd j κ z
    rw [hp] at h1
    have hchi := chiP_ge (d := p + 1) j (cellCenter (p + 1) j κ) x
    set T := tnorm (x - cellCenter (p + 1) j κ) with hT
    have hT0 : 0 ≤ T := Real.sqrt_nonneg _
    have hX : Xb (p + 1) j κ z = D * 2 ^ j / (1 + 2 ^ j * T) := by
      rw [Xb, hxz]
    rw [hX] at h1
    have hRX : RX j (cellCenter (p + 1) j κ) x = (1 + 2 ^ j * T) / 2 ^ j := by
      unfold RX; rw [← hT]; field_simp
    rw [hRX]
    set u := 1 + 2 ^ j * T with hu
    have hu0 : 0 < u := by positivity
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have hM := mass_le (d := p + 1) j
    have hM0 := mass_nonneg (d := p + 1) j
    calc ‖Vlift (p + 1) j κ z‖ ≤ ((p + 1 : ℕ) : ℝ) * (mP j ^ (p + 1) * A *
          (2 * (D * 2 ^ j / u) ^ p)) := h1
      _ ≤ ((p + 1 : ℕ) : ℝ) * ((3 / 2 ^ j) ^ (p + 1) * A * (2 * (D * 2 ^ j / u) ^ p)) := by
          gcongr
      _ = CV * (u / 2 ^ j) * ((π * u) ^ (p + 1))⁻¹ := by
          have hpi0 : π ≠ 0 := pi_pos.ne'
          have hu0' : u ≠ 0 := hu0.ne'
          generalize hw : (2 : ℝ) ^ j = w at h2j ⊢
          have hw0 : w ≠ 0 := h2j.ne'
          rw [hCV]; push_cast
          rw [div_pow, div_pow, mul_pow, mul_pow]
          field_simp
          ring
      _ ≤ CV * (u / 2 ^ j) * chiP (p + 1) j (cellCenter (p + 1) j κ) x := by gcongr
      _ ≤ (CV + CG) * (u / 2 ^ j) * chiP (p + 1) j (cellCenter (p + 1) j κ) x := by
          have : 0 ≤ chiP (p + 1) j (cellCenter (p + 1) j κ) x := sq_nonneg _
          gcongr; linarith
  · intro z
    rw [Vfield_lift]
    have h1 := norm_fderiv_Vlift_le hB0 hB hK hKB hd j κ z
    rw [hp] at h1
    have hchi := chiP_ge (d := p + 1) j (cellCenter (p + 1) j κ) (torusProj (p + 1) z)
    set T := tnorm (torusProj (p + 1) z - cellCenter (p + 1) j κ) with hT
    have hT0 : 0 ≤ T := Real.sqrt_nonneg _
    have hX : Xb (p + 1) j κ z = D * 2 ^ j / (1 + 2 ^ j * T) := rfl
    rw [hX] at h1
    set u := 1 + 2 ^ j * T with hu
    have hu0 : 0 < u := by positivity
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have hM := mass_le (d := p + 1) j
    have hM0 := mass_nonneg (d := p + 1) j
    calc ‖fderiv ℝ (Vlift (p + 1) j κ) z‖ ≤ ((p + 1 : ℕ) : ℝ) * (mP j ^ (p + 1) *
          (((p + 1 : ℕ) : ℝ) * A) * (2 * (D * 2 ^ j / u) ^ (p + 1))) := h1
      _ ≤ ((p + 1 : ℕ) : ℝ) * ((3 / 2 ^ j) ^ (p + 1) * (((p + 1 : ℕ) : ℝ) * A) *
          (2 * (D * 2 ^ j / u) ^ (p + 1))) := by gcongr
      _ = CG * ((π * u) ^ (p + 1))⁻¹ := by
          have hpi0 : π ≠ 0 := pi_pos.ne'
          have hu0' : u ≠ 0 := hu0.ne'
          generalize hw : (2 : ℝ) ^ j = w at h2j ⊢
          have hw0 : w ≠ 0 := h2j.ne'
          rw [hCG]; push_cast
          rw [div_pow, div_pow, mul_pow, mul_pow]
          field_simp
      _ ≤ CG * chiP (p + 1) j (cellCenter (p + 1) j κ) (torusProj (p + 1) z) := by gcongr
      _ ≤ (CV + CG) * chiP (p + 1) j (cellCenter (p + 1) j κ) (torusProj (p + 1) z) := by
          have : 0 ≤ chiP (p + 1) j (cellCenter (p + 1) j κ) (torusProj (p + 1) z) :=
            sq_nonneg _
          gcongr; linarith

end RieszPoincare.Providers.SmoothCase.MidEqV
