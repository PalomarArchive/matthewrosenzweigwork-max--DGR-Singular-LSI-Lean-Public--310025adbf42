module

public import RieszPoincare.Providers.SmoothCase.Middle.Cells
public import RieszPoincare.Providers.SmoothCase.Middle.Softmax
public import RieszPoincare.Providers.SmoothCase.ShrinkInterfaces
public import RieszPoincare.Providers.PeriodicBulk.Assembly2.OccTailGlobal

@[expose] public section

set_option autoImplicit false

/-!
# Selecting a cube: `eq:select` (source L926–L967)

INTERNAL PROVIDER DEFINITIONS (no frozen counterpart), source §2.5 "Selecting a cube":

* `cellBox d i` — the level-`i` cell indices `[1, 2^i]^d` (`r^{-d} = 2^{d i}` cubes);
* `levelCells d j` — all cubes of side `R = 2^{-i} ≥ r = 2^{-j}`;
* `mr N u i = N 2^{-iu}` (`m_r = N r^u`);
* `Lx d u j X = max{1, max_{R ≥ r, ℓ(Q) = R} n_Q/(N R^u)}` (`L_{X_N}`, L934–L937);
* `selTemp N u j = J³/m_r`, `J = 1 + j`; `pQ` the softmax weights at side `r` and
  `wQ = e^{-L_{X_N}} p_Q` (L945–L948).

Proved:
* `Lx_le_of_firstViol` (`eq:middle#cube-population-bounds`, "on `F(r)`, `L_{X_N} ≤ C_{K,M}`,
  including at the bottom level", L939–L942): `L_{X_N} ≤ 9^d (M + 1 + K 2^u)` whenever every
  level coarser than `j` obeys its allowance and `m_r ≥ 1`;
* `softmax_pn_ge` (`eq:middle#softmax-selection`, L950–L960):
  `∑_Q p_Q n_Q ≥ max_Q n_Q - d m_r / J²`;
* `select_pointwise` and `select_integral` (**`eq:select`**, L961–L967): on `F(r)`,
  `1 ≤ C_{K,M} [J^{-2} + m_r^{-1} ∑_Q w_Q n_Q]`, hence
  `E[f² 1_{F(r)}] ≤ C_{K,M} [J^{-2} E[f²] + m_r^{-1} ∑_Q E[f² w_Q n_Q]]`.
-/

open MeasureTheory Finset Real
open RieszPoincare.Providers.PeriodicBulk RieszPoincare.Providers.PeriodicBulk.Assembly2

namespace RieszPoincare.Providers.SmoothCase.Middle

variable {d : ℕ}

/-- Level-`i` cell indices `[1, 2^i]^d`. -/
noncomputable def cellBox (d i : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (1 : ℤ) (2 ^ i)

/-- All grid cubes of side `2^{-i}`, `0 ≤ i ≤ j`. -/
noncomputable def levelCells (d j : ℕ) : Finset (Σ _ : ℕ, Fin d → ℤ) :=
  (Finset.range (j + 1)).sigma fun i => cellBox d i

lemma one_mem_cellBox (i : ℕ) : (fun _ => (1 : ℤ)) ∈ cellBox d i := by
  refine Fintype.mem_piFinset.2 fun _ => Finset.mem_Icc.2 ⟨le_rfl, ?_⟩
  exact_mod_cast Nat.one_le_two_pow

lemma levelCells_nonempty (j : ℕ) : (levelCells d j).Nonempty :=
  ⟨⟨0, fun _ => 1⟩, Finset.mem_sigma.2 ⟨Finset.mem_range.2 (Nat.succ_pos j), one_mem_cellBox 0⟩⟩

lemma torusIdx_mem_cellBox (i : ℕ) (x : UnitAddTorus (Fin d)) : torusIdx d i x ∈ cellBox d i :=
  Fintype.mem_piFinset.2 fun _ => circIdx_mem_Icc i _

/-- `m_r = N r^u`, `r = 2^{-i}`. -/
noncomputable def mr (N : ℕ) (u : ℝ) (i : ℕ) : ℝ := N * (((2 : ℝ) ^ i)⁻¹) ^ u

/-- `L_{X_N} = max{1, max_{R ≥ r} n_Q/(N R^u)}`. -/
noncomputable def Lx (d : ℕ) (u : ℝ) {N : ℕ} (j : ℕ) (X : Fin N → UnitAddTorus (Fin d)) : ℝ :=
  max 1 ((levelCells d j).sup' (levelCells_nonempty j) fun p => nQ d p.1 p.2 X / mr N u p.1)

/-- The selection temperature `J³/m_r`, `J = 1 + j`. -/
noncomputable def selTemp (N : ℕ) (u : ℝ) (j : ℕ) : ℝ := (1 + (j : ℝ)) ^ 3 / mr N u j

/-- Softmax weight `p_Q = e^{J³ n_Q/m_r} / ∑_{Q'} e^{J³ n_{Q'}/m_r}` at side `r = 2^{-j}`. -/
noncomputable def pQ (d : ℕ) (u : ℝ) {N : ℕ} (j : ℕ) (X : Fin N → UnitAddTorus (Fin d))
    (κ : Fin d → ℤ) : ℝ :=
  Real.exp (selTemp N u j * nQ d j κ X) /
    ∑ κ' ∈ cellBox d j, Real.exp (selTemp N u j * nQ d j κ' X)

/-- Selection weight `w_Q = e^{-L_{X_N}} p_Q`. -/
noncomputable def wQ (d : ℕ) (u : ℝ) {N : ℕ} (j : ℕ) (X : Fin N → UnitAddTorus (Fin d))
    (κ : Fin d → ℤ) : ℝ :=
  Real.exp (-Lx d u j X) * pQ d u j X κ

/-- The constant `Λ_{K,M} = 9^d (M + 1 + K 2^u)` bounding `L_{X_N}` on `F(r)`. -/
noncomputable def popConst (d : ℕ) (K : ℝ) (M : ℕ) (u : ℝ) : ℝ :=
  9 ^ d * ((M : ℝ) + 1 + K * 2 ^ u)

/-- The constant `C_{K,M} = d + e^{Λ_{K,M}}` of `eq:select`. -/
noncomputable def selConst (d : ℕ) (K : ℝ) (M : ℕ) (u : ℝ) : ℝ :=
  d + Real.exp (popConst d K M u)

/-! ### Elementary facts -/

lemma mr_nonneg (N : ℕ) (u : ℝ) (i : ℕ) : 0 ≤ mr N u i := by unfold mr; positivity

lemma mr_anti {N : ℕ} {u : ℝ} (hu : 0 ≤ u) {i j : ℕ} (hij : i ≤ j) : mr N u j ≤ mr N u i := by
  unfold mr
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
  refine Real.rpow_le_rpow (by positivity) ?_ hu
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hij)

lemma mr_zero (N : ℕ) (u : ℝ) : mr N u 0 = N := by simp [mr]

lemma mr_succ (N : ℕ) {u : ℝ} (i : ℕ) : N * (((2 : ℝ) ^ i)⁻¹) ^ u = 2 ^ u * mr N u (i + 1) := by
  unfold mr
  have : ((2 : ℝ) ^ i)⁻¹ = 2 * ((2 : ℝ) ^ (i + 1))⁻¹ := by rw [pow_succ]; field_simp
  rw [this, Real.mul_rpow (by norm_num) (by positivity)]
  ring

lemma torusCap_le (K : ℝ) (hK : 0 ≤ K) (M N : ℕ) (u : ℝ) (i : ℕ) :
    (torusCap K M N u i : ℝ) ≤ M + 1 + K * N * (((2 : ℝ) ^ i)⁻¹) ^ u := by
  unfold torusCap
  have hy : 0 ≤ K * N * (((2 : ℝ) ^ i)⁻¹) ^ u := by positivity
  have hc := Nat.ceil_lt_add_one hy
  rw [Nat.cast_max]
  refine max_le (by linarith) ?_
  linarith

lemma not_levelViol_iff {K : ℝ} {M N : ℕ} {u : ℝ} {i : ℕ} {X : Fin N → UnitAddTorus (Fin d)} :
    ¬ levelViol d K M N u i X ↔ ∀ κ, cellCount (torusIdx d) i X κ ≤ torusCap K M N u i := by
  simp [levelViol]

/-- **`eq:middle#cube-population-bounds`** on `F(r)`: if every level `i < j` obeys its allowance
and `m_r ≥ 1`, then `L_{X_N} ≤ Λ_{K,M} = 9^d (M + 1 + K 2^u)`. -/
theorem Lx_le_of_firstViol {K : ℝ} (hK : 0 ≤ K) {M N : ℕ} {u : ℝ} (hu : 0 ≤ u) {j : ℕ}
    {X : Fin N → UnitAddTorus (Fin d)} (hX : ∀ i < j, ¬ levelViol d K M N u i X)
    (hm : 1 ≤ mr N u j) : Lx d u j X ≤ popConst d K M u := by
  have h9 : (1 : ℝ) ≤ 9 ^ d := one_le_pow₀ (by norm_num)
  have hΛ1 : 1 ≤ popConst d K M u := by
    unfold popConst
    have : (1 : ℝ) ≤ (M : ℝ) + 1 + K * 2 ^ u := by
      have : 0 ≤ K * (2 : ℝ) ^ u := by positivity
      have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      linarith
    nlinarith
  unfold Lx
  refine max_le hΛ1 ((Finset.sup'_le_iff _ _).2 ?_)
  rintro ⟨i, κ⟩ hp
  obtain ⟨hi, -⟩ := Finset.mem_sigma.1 hp
  have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hmi : 1 ≤ mr N u i := hm.trans (mr_anti hu hij)
  have hmi0 : 0 < mr N u i := lt_of_lt_of_le one_pos hmi
  simp only
  rw [div_le_iff₀ hmi0]
  rcases i with _ | i
  · rw [mr_zero] at hmi ⊢
    calc nQ d 0 κ X ≤ N := nQ_le_card 0 κ X
      _ = 1 * N := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hΛ1 (Nat.cast_nonneg N)
  · have hadm : torusAdm d i K M N u N X := by
      intro i' hi' κ'
      exact not_levelViol_iff.1 (hX i' (by omega)) κ'
    have h1 := nQ_le_of_adm hadm le_rfl κ
    have h2 := torusCap_le K hK M N u i
    rw [mul_assoc K, mr_succ N i] at h2
    calc nQ d (i + 1) κ X ≤ 9 ^ d * (torusCap K M N u i : ℝ) := h1
      _ ≤ 9 ^ d * ((M : ℝ) + 1 + K * (2 ^ u * mr N u (i + 1))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 9 ^ d * (((M : ℝ) + 1) * mr N u (i + 1) + K * (2 ^ u * mr N u (i + 1))) := by
          gcongr
          have : (0 : ℝ) ≤ M + 1 := by positivity
          nlinarith
      _ = popConst d K M u * mr N u (i + 1) := by unfold popConst; ring

/-- **Softmax selection at side `r`** (`eq:middle#softmax-selection`, L950–L960):
`∑_Q p_Q n_Q ≥ n_{Q₀} - d m_r / J²` for every level-`j` cube `Q₀`. -/
theorem softmax_pn_ge {N : ℕ} {u : ℝ} {j : ℕ} (hm : 0 < mr N u j)
    (X : Fin N → UnitAddTorus (Fin d)) {κ₀ : Fin d → ℤ} (hκ₀ : κ₀ ∈ cellBox d j) :
    nQ d j κ₀ X - d * mr N u j / (1 + (j : ℝ)) ^ 2 ≤
      ∑ κ ∈ cellBox d j, pQ d u j X κ * nQ d j κ X := by
  have hJ : (0 : ℝ) < 1 + j := by positivity
  have hT : 0 < selTemp N u j := by unfold selTemp; positivity
  have hs := softmax_ge (cellBox d j) (fun κ => nQ d j κ X) hT hκ₀
  have hcard : ((cellBox d j).card : ℝ) = ((2 : ℝ) ^ j) ^ d := by
    unfold cellBox
    rw [card_cellBox]; push_cast; ring
  have hlog : Real.log ((cellBox d j).card : ℝ) ≤ d * (1 + j) := by
    rw [hcard, Real.log_pow, Real.log_pow]
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num); linarith
    have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have : (j : ℝ) * Real.log 2 ≤ 1 + j := by nlinarith
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  have hlogT : Real.log ((cellBox d j).card : ℝ) / selTemp N u j ≤ d * mr N u j / (1 + j) ^ 2 := by
    unfold selTemp
    rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hm0 := hm.le
    calc Real.log ((cellBox d j).card : ℝ) * mr N u j * (1 + j) ^ 2
        ≤ d * (1 + j) * mr N u j * (1 + j) ^ 2 := by gcongr
      _ = d * mr N u j * (1 + j) ^ 3 := by ring
  simp only [pQ]
  linarith

/-- `∑_Q p_Q n_Q ≥ 0`, `0 ≤ p_Q ≤ 1`. -/
lemma pQ_nonneg (u : ℝ) {N : ℕ} (j : ℕ) (X : Fin N → UnitAddTorus (Fin d)) (κ : Fin d → ℤ) :
    0 ≤ pQ d u j X κ := by
  unfold pQ
  exact div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

lemma pQ_le_one (u : ℝ) {N : ℕ} (j : ℕ) (X : Fin N → UnitAddTorus (Fin d)) {κ : Fin d → ℤ}
    (hκ : κ ∈ cellBox d j) : pQ d u j X κ ≤ 1 := by
  unfold pQ
  rw [div_le_one (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨κ, hκ⟩)]
  exact Finset.single_le_sum (f := fun κ' => Real.exp (selTemp N u j * nQ d j κ' X))
    (fun _ _ => (Real.exp_pos _).le) hκ

lemma one_le_Lx (u : ℝ) {N : ℕ} (j : ℕ) (X : Fin N → UnitAddTorus (Fin d)) : 1 ≤ Lx d u j X :=
  le_max_left _ _

lemma wQ_nonneg (u : ℝ) {N : ℕ} (j : ℕ) (X : Fin N → UnitAddTorus (Fin d)) (κ : Fin d → ℤ) :
    0 ≤ wQ d u j X κ :=
  mul_nonneg (Real.exp_pos _).le (pQ_nonneg u j X κ)

lemma wQ_le_one (u : ℝ) {N : ℕ} (j : ℕ) (X : Fin N → UnitAddTorus (Fin d)) {κ : Fin d → ℤ}
    (hκ : κ ∈ cellBox d j) : wQ d u j X κ ≤ 1 := by
  unfold wQ
  have h1 : Real.exp (-Lx d u j X) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith [one_le_Lx u j X]
  calc Real.exp (-Lx d u j X) * pQ d u j X κ ≤ 1 * 1 :=
        mul_le_mul h1 (pQ_le_one u j X hκ) (pQ_nonneg u j X κ) zero_le_one
    _ = 1 := one_mul 1

/-- **`eq:select`, pointwise form** (L961–L966).  On `F(r)`, `r = 2^{-j}`, with `K ≥ 1`,
`u ≥ 0` and `m_r ≥ 1`: `1 ≤ C_{K,M} J^{-2} + C_{K,M} m_r^{-1} ∑_Q w_Q n_Q`. -/
theorem select_pointwise {K : ℝ} (hK : 1 ≤ K) {M N : ℕ} {u : ℝ} (hu : 0 ≤ u) {j : ℕ}
    (hm : 1 ≤ mr N u j) {X : Fin N → UnitAddTorus (Fin d)} (hX : X ∈ firstViol d K M N u j) :
    1 ≤ selConst d K M u * ((1 + (j : ℝ)) ^ 2)⁻¹ +
      selConst d K M u * (mr N u j)⁻¹ *
        ∑ κ ∈ cellBox d j, wQ d u j X κ * nQ d j κ X := by
  obtain ⟨⟨κ, hκ⟩, hprev⟩ := hX
  set m := mr N u j with hmdef
  have hm0 : 0 < m := lt_of_lt_of_le one_pos hm
  -- the violating cube
  have hκbox : κ ∈ cellBox d j := by
    have hne : cellCount (torusIdx d) j X κ ≠ 0 := by omega
    unfold cellCount at hne
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have : torusIdx d j (X l) = κ := by
      by_contra h; exact hl (if_neg h)
    rw [← this]; exact torusIdx_mem_cellBox j (X l)
  have hnκ : K * m ≤ nQ d j κ X := by
    have h1 := torusCap_ge K M N u j
    have h2 : (torusCap K M N u j : ℝ) ≤ cellCount (torusIdx d) j X κ := by
      exact_mod_cast hκ.le
    have h3 := cellCount_le_nQ j κ X
    calc K * m = K * N * (((2 : ℝ) ^ j)⁻¹) ^ u := by rw [hmdef, mr]; ring
      _ ≤ _ := h1.trans (h2.trans h3)
  -- softmax and the population bound
  have hsm := softmax_pn_ge hm0 X hκbox
  have hL := Lx_le_of_firstViol (by linarith) hu hprev hm
  set S := ∑ κ ∈ cellBox d j, pQ d u j X κ * nQ d j κ X with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun κ _ => mul_nonneg (pQ_nonneg u j X κ) (nQ_nonneg j κ X)
  have hW : ∑ κ ∈ cellBox d j, wQ d u j X κ * nQ d j κ X = Real.exp (-Lx d u j X) * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    unfold wQ; ring
  rw [hW]
  set Λ := popConst d K M u
  set B := ((1 + (j : ℝ)) ^ 2)⁻¹ with hB
  have hB0 : 0 ≤ B := by positivity
  have hdiv : d * m / (1 + (j : ℝ)) ^ 2 = d * m * B := by rw [hB, div_eq_mul_inv]
  rw [hdiv] at hsm
  -- `K m - d m B ≤ e^{Λ} e^{-L} S`
  have hE : Real.exp (-Λ) ≤ Real.exp (-Lx d u j X) := Real.exp_le_exp.2 (by linarith)
  have h1 : Real.exp (-Λ) * (K * m - d * m * B) ≤ Real.exp (-Lx d u j X) * S :=
    (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right hE hS0)
  set W := Real.exp (-Lx d u j X) * S
  have hW0 : 0 ≤ W := mul_nonneg (Real.exp_pos _).le hS0
  have h2 : K * m - d * m * B ≤ Real.exp Λ * W := by
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos Λ).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
  have h3 : 1 ≤ Real.exp Λ * (m⁻¹ * W) + d * B := by
    have h4 : m ≤ Real.exp Λ * W + d * m * B := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hm0.le)
    rw [inv_mul_cancel₀ hm0.ne'] at h5
    calc (1 : ℝ) ≤ m⁻¹ * (Real.exp Λ * W + d * m * B) := h5
      _ = Real.exp Λ * (m⁻¹ * W) + d * B * (m⁻¹ * m) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hm0.ne', mul_one]
  have hA0 : 0 ≤ m⁻¹ * W := mul_nonneg (inv_nonneg.2 hm0.le) hW0
  have hC1 : Real.exp Λ ≤ selConst d K M u := by
    unfold selConst; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hC2 : (d : ℝ) ≤ selConst d K M u := by
    unfold selConst; linarith [Real.exp_pos (popConst d K M u)]
  calc (1 : ℝ) ≤ Real.exp Λ * (m⁻¹ * W) + d * B := h3
    _ ≤ selConst d K M u * (m⁻¹ * W) + selConst d K M u * B := by
        gcongr
    _ = _ := by ring

/-! ### Regularity of the weights -/

lemma continuous_Lx (u : ℝ) {N : ℕ} (j : ℕ) :
    Continuous (fun X : Fin N → UnitAddTorus (Fin d) => Lx d u j X) := by
  unfold Lx
  refine continuous_const.max ?_
  exact Continuous.finset_sup'_apply (levelCells_nonempty j) fun p _ =>
    (continuous_nQ p.1 p.2).div_const _

lemma continuous_pQ (u : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) :
    Continuous (fun X : Fin N → UnitAddTorus (Fin d) => pQ d u j X κ) := by
  unfold pQ
  refine Continuous.div ?_ ?_ fun X => ?_
  · exact Real.continuous_exp.comp (continuous_const.mul (continuous_nQ j κ))
  · exact continuous_finsetSum _ fun κ' _ =>
      Real.continuous_exp.comp (continuous_const.mul (continuous_nQ j κ'))
  · exact (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨_, one_mem_cellBox j⟩).ne'

lemma continuous_wQ (u : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) :
    Continuous (fun X : Fin N → UnitAddTorus (Fin d) => wQ d u j X κ) := by
  unfold wQ
  exact (Real.continuous_exp.comp (continuous_Lx u j).neg).mul (continuous_pQ u j κ)

lemma norm_wQ_nQ_le (u : ℝ) {N : ℕ} (j : ℕ) (X : Fin N → UnitAddTorus (Fin d)) {κ : Fin d → ℤ}
    (hκ : κ ∈ cellBox d j) : ‖wQ d u j X κ * nQ d j κ X‖ ≤ N := by
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wQ_nonneg u j X κ) (nQ_nonneg j κ X))]
  calc wQ d u j X κ * nQ d j κ X ≤ 1 * N :=
        mul_le_mul (wQ_le_one u j X hκ) (nQ_le_card j κ X) (nQ_nonneg j κ X) zero_le_one
    _ = N := one_mul _

/-- **`eq:select`** (L961–L965), integrated against `f²`:
`E[f² 1_{F(r)}] ≤ C_{K,M} J^{-2} E[f²] + C_{K,M} m_r^{-1} ∑_Q E[f² w_Q n_Q]`. -/
theorem select_integral {N : ℕ} {μ : Measure (Configuration d N)} [IsFiniteMeasure μ]
    {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N) {K : ℝ} (hK : 1 ≤ K) {M : ℕ} {u : ℝ}
    (hu : 0 ≤ u) {j : ℕ} (hm : 1 ≤ mr N u j) :
    ∫ X in firstViol d K M N u j, f X ^ 2 ∂μ ≤
      selConst d K M u * ((1 + (j : ℝ)) ^ 2)⁻¹ * ∫ X, f X ^ 2 ∂μ +
        selConst d K M u * (mr N u j)⁻¹ *
          ∑ κ ∈ cellBox d j, ∫ X, f X ^ 2 * (wQ d u j X κ * nQ d j κ X) ∂μ := by
  set C := selConst d K M u
  set B := ((1 + (j : ℝ)) ^ 2)⁻¹
  set m := mr N u j
  have hm0 : 0 < m := lt_of_lt_of_le one_pos hm
  have hC0 : 0 ≤ C := by
    unfold C selConst; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith [Real.exp_pos (popConst d K M u)]
  have hf2 : Integrable (fun X => f X ^ 2) μ := integrable_sq_of_smoothCore hf μ
  have hint : ∀ κ ∈ cellBox d j,
      Integrable (fun X => f X ^ 2 * (wQ d u j X κ * nQ d j κ X)) μ := fun κ hκ =>
    hf2.mul_bdd (((continuous_wQ u j κ).mul (continuous_nQ j κ)).aestronglyMeasurable)
      (ae_of_all _ fun X => norm_wQ_nQ_le u j X hκ)
  set G : Configuration d N → ℝ := fun X =>
    C * B * f X ^ 2 + C * m⁻¹ * ∑ κ ∈ cellBox d j, f X ^ 2 * (wQ d u j X κ * nQ d j κ X)
  have hGint : Integrable G μ :=
    (hf2.const_mul _).add ((integrable_finsetSum _ hint).const_mul _)
  have hG0 : ∀ X, 0 ≤ G X := fun X => by
    have : 0 ≤ ∑ κ ∈ cellBox d j, f X ^ 2 * (wQ d u j X κ * nQ d j κ X) :=
      Finset.sum_nonneg fun κ _ => mul_nonneg (sq_nonneg _)
        (mul_nonneg (wQ_nonneg u j X κ) (nQ_nonneg j κ X))
    have : 0 ≤ B := by positivity
    positivity
  have hle : ∀ X ∈ firstViol d K M N u j, f X ^ 2 ≤ G X := by
    intro X hX
    have hp := select_pointwise hK hu hm hX
    have hsum : ∑ κ ∈ cellBox d j, f X ^ 2 * (wQ d u j X κ * nQ d j κ X) =
        f X ^ 2 * ∑ κ ∈ cellBox d j, wQ d u j X κ * nQ d j κ X := by
      rw [Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left hp (sq_nonneg (f X))
    simp only [G, hsum]
    nlinarith
  calc ∫ X in firstViol d K M N u j, f X ^ 2 ∂μ
      ≤ ∫ X in firstViol d K M N u j, G X ∂μ :=
        setIntegral_mono_on hf2.integrableOn hGint.integrableOn (measurableSet_firstViol j) hle
    _ ≤ ∫ X, G X ∂μ := setIntegral_le_integral hGint (ae_of_all _ hG0)
    _ = _ := by
        simp only [G]
        rw [integral_add (hf2.const_mul _) ((integrable_finsetSum _ hint).const_mul _),
          integral_const_mul, integral_const_mul, integral_finsetSum _ hint]

end RieszPoincare.Providers.SmoothCase.Middle
