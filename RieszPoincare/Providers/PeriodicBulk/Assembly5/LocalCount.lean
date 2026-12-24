module

/-
Undoing the block normalisation: the overlap count of
`prop:periodic-bulk#local-block-gradient` (App. A, L4857–L4866, item (vi)).

> Undo the block normalization. At fixed `X, Q`, the labels inside `Q` determine `S`, and at most
> `m_*+1` of them can be the tag. A given derivative in label `k` occurs only if `x_k ∈ Q`. At each
> of the finitely many choices of `j`, it belongs to at most `(4·3^j+2)^d` such cubes, with at most
> `2d+1` cell neighbors for each center.

INTERNAL PROVIDER STATEMENTS (no frozen counterpart).

* `sum_block_le`: at fixed `X, c, ρ`, at most one `S` has `X ∈ extEvent S c ρ ∩ blockBoxEvent`,
  namely `S₀ = {k : x_k ∈ cubeAt c ρ}`;
* `sum_tag_le`: summing over the tag gives the factor `|S₀| ≤ m_* + 1`;
* `sum_cells_le`: a point lies in at most `(2ρ 2^j + 2)^d` of the cubes `cubeAt (cen j w) ρ`;
* `count_bound`: the full count, `∑_i ∑_C ∑_{C'∼C} ∑_j ∑_S 1_{A} ∑_{k∈S} |∇_k f|²
  ≤ (d+1)(m_*+1)² (4·3^{m_*}+2)^d |∇f|²` (our pairs `C ∼ C'` are `C' = C` and the `d` forward
  neighbours, so the factor is `d + 1 ≤ 2d + 1`).
-/
public import RieszPoincare.Providers.PeriodicBulk.Assembly5.LocalTerm

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly5

open MeasureTheory Finset
open scoped ENNReal
open RieszPoincare.Providers.PeriodicBulk RieszPoincare.Providers.PeriodicBulk.Assembly3

variable {d N : ℕ}

open scoped Classical in
/-- **Uniqueness of the block** at fixed `X, Q`. -/
lemma sum_block_le (J : ℕ) (K : ℝ) (M : ℕ) (u : ℝ) (c : UnitAddTorus (Fin d)) {ρ : ℝ}
    (hρ : 0 < ρ) (𝒮 : Finset (Finset (Fin N))) (G : Finset (Fin N) → Configuration d N → ℝ≥0∞)
    (X : Configuration d N) :
    ∑ S ∈ 𝒮, (extEvent J K M u S c ρ ∩
        blockBoxEvent S (fun a => cRep c a - ρ) (fun _ => 2 * ρ)).indicator (G S) X ≤
      if univ.filter (fun k => X k ∈ cubeAt c ρ) ∈ 𝒮 then
        G (univ.filter fun k => X k ∈ cubeAt c ρ) X else 0 := by
  set S₀ := univ.filter fun k => X k ∈ cubeAt c ρ
  have huniq : ∀ S, X ∈ extEvent J K M u S c ρ ∩
      blockBoxEvent S (fun a => cRep c a - ρ) (fun _ => 2 * ρ) → S = S₀ := by
    rintro S ⟨hext, hbox⟩
    rw [mem_blockBoxEvent_cube] at hbox
    ext k
    simp only [S₀, mem_filter, mem_univ, true_and]
    refine ⟨hbox k, fun hk => ?_⟩
    by_contra hkS
    have h1 := hext.1 k hkS
    have h2 := norm_sub_le_of_mem_cubeAt hρ.le hk
    linarith
  calc ∑ S ∈ 𝒮, (extEvent J K M u S c ρ ∩
        blockBoxEvent S (fun a => cRep c a - ρ) (fun _ => 2 * ρ)).indicator (G S) X
      ≤ ∑ S ∈ 𝒮, if S₀ = S then G S₀ X else 0 := by
        refine sum_le_sum fun S _ => ?_
        by_cases hX : X ∈ extEvent J K M u S c ρ ∩
            blockBoxEvent S (fun a => cRep c a - ρ) (fun _ => 2 * ρ)
        · have := huniq S hX
          subst this
          rw [Set.indicator_of_mem hX, if_pos rfl]
        · rw [Set.indicator_of_notMem hX]; exact zero_le
    _ = _ := sum_ite_eq 𝒮 S₀ (fun _ => G S₀ X)

/-- **Tag count**: at most `n₀` tags. -/
lemma sum_tag_le (S₀ : Finset (Fin N)) (n₀ : ℕ) (a : ℝ≥0∞) (F : Fin N → ℝ≥0∞)
    (hF : ∀ i, F i ≤ if i ∈ S₀ ∧ S₀.card ≤ n₀ then a else 0) : ∑ i, F i ≤ n₀ * a := by
  classical
  refine (sum_le_sum fun i _ => hF i).trans ?_
  by_cases hc : S₀.card ≤ n₀
  · simp only [hc, and_true]
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    gcongr
  · simp only [hc, and_false, if_false, sum_const_zero]
    exact zero_le

open scoped Classical in
/-- **Cube count** (L4861–L4863): a point lies in at most `(2ρ 2^j + 2)^d` cubes. -/
lemma sum_cells_le (j : ℕ) (y : UnitAddTorus (Fin d)) {ρ : ℝ} (hρ : 0 ≤ ρ) (a : ℝ≥0∞) :
    ∑ w : Fin d → Fin (2 ^ j), (if y ∈ cubeAt (cen j fun b => (w b : ℕ)) ρ then a else 0) ≤
      ENNReal.ofReal ((2 * ρ * 2 ^ j + 2) ^ d) * a := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  gcongr
  have hsub : (univ.filter fun w : Fin d → Fin (2 ^ j) =>
      y ∈ cubeAt (cen j fun b => (w b : ℕ)) ρ) ⊆
      univ.filter fun w : Fin d → Fin (2 ^ j) => ‖y - cen j (fun b => (w b : ℕ))‖ ≤ ρ := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact norm_sub_le_of_mem_cubeAt hρ hw
  have h1 := card_le_card hsub
  have h2 := card_cells_near_le j y hρ
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal ((Nat.cast_le.2 h1).trans h2)

lemma ofReal_blockGrad (f : Configuration d N → ℝ) (S : Finset (Fin N)) (X : Configuration d N) :
    ENNReal.ofReal (∑ k ∈ S, ∑ a : Fin d, (CoordinateGradient f X (k, a)) ^ 2) =
      ∑ k ∈ S, ENNReal.ofReal (∑ a : Fin d, (CoordinateGradient f X (k, a)) ^ 2) :=
  ENNReal.ofReal_sum_of_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

open scoped Classical in
/-- At fixed `X` and cube `cubeAt c ρ`: summing over tags and blocks. -/
lemma inner_bound (J : ℕ) (K : ℝ) (M : ℕ) (u : ℝ) (mS : ℕ) {n : ℕ} (c : UnitAddTorus (Fin d))
    {ρ : ℝ} (hρ : 0 < ρ) (f : Configuration d (n + 1) → ℝ) (X : Configuration d (n + 1)) :
    ∑ i : Fin (n + 1), ∑ S ∈ univ.filter (fun S : Finset (Fin (n + 1)) => i ∈ S ∧ S.card ≤ mS + 1),
        (extEvent J K M u S c ρ ∩
          blockBoxEvent S (fun a => cRep c a - ρ) (fun _ => 2 * ρ)).indicator
          (fun X => ENNReal.ofReal (∑ k ∈ S, ∑ a : Fin d, (CoordinateGradient f X (k, a)) ^ 2)) X ≤
      ((mS + 1 : ℕ) : ℝ≥0∞) * ∑ k, if X k ∈ cubeAt c ρ then
        ENNReal.ofReal (∑ a : Fin d, (CoordinateGradient f X (k, a)) ^ 2) else 0 := by
  set S₀ := univ.filter fun k => X k ∈ cubeAt c ρ
  calc _ ≤ ∑ i : Fin (n + 1), (if S₀ ∈ univ.filter
          (fun S : Finset (Fin (n + 1)) => i ∈ S ∧ S.card ≤ mS + 1) then
          ENNReal.ofReal (∑ k ∈ S₀, ∑ a : Fin d, (CoordinateGradient f X (k, a)) ^ 2) else 0) :=
        sum_le_sum fun i _ => sum_block_le J K M u c hρ _
          (fun S X => ENNReal.ofReal (∑ k ∈ S, ∑ a : Fin d, (CoordinateGradient f X (k, a)) ^ 2)) X
    _ ≤ ((mS + 1 : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (∑ k ∈ S₀, ∑ a : Fin d, (CoordinateGradient f X (k, a)) ^ 2) :=
        sum_tag_le S₀ (mS + 1) _ _ fun i => by
          by_cases h1 : i ∈ S₀ <;> by_cases h2 : S₀.card ≤ mS + 1 <;> simp [h1, h2]
    _ = _ := by rw [ofReal_blockGrad, sum_filter]

open scoped Classical in
/-- **The overlap count** (L4857–L4866). -/
theorem count_bound (J m mS : ℕ) (K : ℝ) (M : ℕ) (u : ℝ) {n : ℕ}
    (f : Configuration d (n + 1) → ℝ) (X : Configuration d (n + 1)) :
    ∑ i : Fin (n + 1), ∑ w : Fin d → Fin (2 ^ (J + m)), ∑ _o : Option (Fin d),
      ∑ j ∈ range (mS + 1),
        ∑ S ∈ univ.filter (fun S : Finset (Fin (n + 1)) => i ∈ S ∧ S.card ≤ mS + 1),
          (extEvent J K M u S (cen (J + m) fun a => (w a : ℕ))
              (3 ^ j * (2 * ((2 : ℝ) ^ (J + m))⁻¹)) ∩
            blockBoxEvent S (fun a => cRep (cen (J + m) fun a => (w a : ℕ)) a -
                3 ^ j * (2 * ((2 : ℝ) ^ (J + m))⁻¹))
              (fun _ => 2 * (3 ^ j * (2 * ((2 : ℝ) ^ (J + m))⁻¹)))).indicator
            (fun X => ENNReal.ofReal (∑ k ∈ S, ∑ a : Fin d, (CoordinateGradient f X (k, a)) ^ 2)) X
      ≤ ENNReal.ofReal (((d : ℝ) + 1) * ((mS : ℝ) + 1) * ((mS : ℝ) + 1) *
          (4 * 3 ^ mS + 2) ^ d) * ENNReal.ofReal (‖CoordinateGradient f X‖ ^ 2) := by
  set ρ : ℕ → ℝ := fun j => 3 ^ j * (2 * ((2 : ℝ) ^ (J + m))⁻¹) with hρ
  have hρ0 : ∀ j, 0 < ρ j := fun j => by positivity
  set gk : Fin (n + 1) → ℝ≥0∞ := fun k =>
    ENNReal.ofReal (∑ a : Fin d, (CoordinateGradient f X (k, a)) ^ 2) with hgk
  set cc : (Fin d → Fin (2 ^ (J + m))) → UnitAddTorus (Fin d) :=
    fun w => cen (J + m) fun a => (w a : ℕ) with hcc
  -- the inner bound for fixed `(w, j)`
  have hinner : ∀ (w : Fin d → Fin (2 ^ (J + m))) (j : ℕ),
      ∑ i : Fin (n + 1), ∑ S ∈ univ.filter (fun S : Finset (Fin (n + 1)) => i ∈ S ∧ S.card ≤ mS + 1),
        (extEvent J K M u S (cc w) (ρ j) ∩
          blockBoxEvent S (fun a => cRep (cc w) a - ρ j) (fun _ => 2 * ρ j)).indicator
          (fun X => ENNReal.ofReal (∑ k ∈ S, ∑ a : Fin d, (CoordinateGradient f X (k, a)) ^ 2)) X ≤
        ((mS + 1 : ℕ) : ℝ≥0∞) * ∑ k, if X k ∈ cubeAt (cc w) (ρ j) then gk k else 0 := by
    intro w j
    exact inner_bound J K M u mS (cc w) (hρ0 j) f X
  -- reorder the sums: `∑_i ∑_w ∑_o ∑_j = ∑_w ∑_o ∑_j ∑_i`
  have hreorder : ∀ (F : Fin (n + 1) → (Fin d → Fin (2 ^ (J + m))) → Option (Fin d) → ℕ → ℝ≥0∞),
      ∑ i, ∑ w, ∑ o, ∑ j ∈ range (mS + 1), F i w o j =
        ∑ w, ∑ o, ∑ j ∈ range (mS + 1), ∑ i, F i w o j := by
    intro F
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun o _ => ?_
    rw [sum_comm]
  rw [hreorder]
  have hgsum : ∑ k, gk k = ENNReal.ofReal (‖CoordinateGradient f X‖ ^ 2) := by
    rw [norm_sq_coordinateGradient, ENNReal.ofReal_sum_of_nonneg fun k _ =>
      sum_nonneg fun a _ => sq_nonneg _]
  have hcell : ∀ j ∈ range (mS + 1), ∀ k,
      ∑ w : Fin d → Fin (2 ^ (J + m)), (if X k ∈ cubeAt (cc w) (ρ j) then gk k else 0) ≤
        ENNReal.ofReal ((4 * 3 ^ mS + 2) ^ d) * gk k := by
    intro j hj k
    refine (sum_cells_le (J + m) (X k) (hρ0 j).le (gk k)).trans ?_
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (by positivity) ?_ d)) zero_le
    have hjm : j ≤ mS := by have := mem_range.1 hj; omega
    have e : 2 * ρ j * 2 ^ (J + m) = 4 * 3 ^ j := by
      simp only [hρ]; field_simp; ring
    rw [e]
    have : (3 : ℝ) ^ j ≤ 3 ^ mS := pow_le_pow_right₀ (by norm_num) hjm
    linarith
  calc ∑ w, ∑ o : Option (Fin d), ∑ j ∈ range (mS + 1), ∑ i, _
      ≤ ∑ w : Fin d → Fin (2 ^ (J + m)), ∑ _o : Option (Fin d), ∑ j ∈ range (mS + 1),
          ((mS + 1 : ℕ) : ℝ≥0∞) * ∑ k, (if X k ∈ cubeAt (cc w) (ρ j) then gk k else 0) :=
        sum_le_sum fun w _ => sum_le_sum fun o _ => sum_le_sum fun j _ => hinner w j
    _ = ∑ _o : Option (Fin d), ∑ j ∈ range (mS + 1), ∑ w : Fin d → Fin (2 ^ (J + m)),
          ((mS + 1 : ℕ) : ℝ≥0∞) * ∑ k, (if X k ∈ cubeAt (cc w) (ρ j) then gk k else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun o _ => ?_
        rw [sum_comm]
    _ ≤ ∑ _o : Option (Fin d), ∑ _j ∈ range (mS + 1),
          ((mS + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal ((4 * 3 ^ mS + 2) ^ d) * ∑ k, gk k) := by
        refine sum_le_sum fun _ _ => sum_le_sum fun j hj => ?_
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        rw [sum_comm, mul_sum]
        exact sum_le_sum fun k _ => hcell j hj k
    _ = ENNReal.ofReal (((d : ℝ) + 1) * ((mS : ℝ) + 1) * ((mS : ℝ) + 1) *
          (4 * 3 ^ mS + 2) ^ d) * ENNReal.ofReal (‖CoordinateGradient f X‖ ^ 2) := by
        simp only [sum_const, card_univ, Fintype.card_option, Fintype.card_fin, card_range,
          nsmul_eq_mul]
        rw [hgsum, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity)]
        have e1 : ENNReal.ofReal ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_natCast]; push_cast; rfl
        have e2 : ENNReal.ofReal ((mS : ℝ) + 1) = ((mS + 1 : ℕ) : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_natCast]; push_cast; rfl
        rw [e1, e2]
        ring

end RieszPoincare.Providers.PeriodicBulk.Assembly5
