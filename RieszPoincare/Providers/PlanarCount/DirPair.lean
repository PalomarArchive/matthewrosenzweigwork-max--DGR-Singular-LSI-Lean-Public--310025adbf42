module

public import RieszPoincare.Providers.PlanarCount.DirVelocity

@[expose] public section

/-!
# The negative part of the interaction (App. B.3, `eq:rough-pair-drift`, `eq:rough-drift-lower`)

* `sing_term_lower`: if `Δ ≥ m k/N - C_L δ` (`eq:rank`), `0 < δ ≤ |z|`, then the singular pair
  term `Δ · c s |z|^{-s-2} δ ≥ -c s C_L (C_L/m)^s (N/k)^s`;
* `pair_term_lower`: each pair contributes at least `-K₁ - K₂ ((N/k_{ba})^s + (N/k_{ab})^s)`;
* `drift_lower`: `-β o ∑_i V_i ∂_i H ≥ -β N (K₁ + K₂ (1-s)⁻¹)` (the rank sum `lm:count#rank-sum`).
-/

set_option autoImplicit false

open MeasureTheory Set Filter Finset
open scoped ENNReal ContDiff Topology
open RieszPoincare.Providers.Planar (arcCount)
open RieszPoincare.Providers.TorusPair (shortLift torusProj_shortLift)

namespace RieszPoincare.Providers.PlanarCount

variable {d N : ℕ}

theorem sing_term_lower {Δ δ ny m CL c s Nr k : ℝ} (hm : 0 < m) (hCL : 0 < CL) (hc : 0 ≤ c)
    (hs : 0 < s) (hN : 0 < Nr) (hk : 1 ≤ k) (hδ : 0 < δ) (hny : δ ≤ ny)
    (hrank : m * k / Nr - CL * δ ≤ Δ) :
    -(c * s * CL * (CL / m) ^ s) * (Nr / k) ^ s ≤ Δ * (c * s * ny ^ (-s - 2) * δ) := by
  have hny0 : 0 < ny := hδ.trans_le hny
  have hk0 : 0 < k := by linarith
  have hcs : 0 ≤ c * s := mul_nonneg hc hs.le
  have hrhs0 : 0 ≤ c * s * CL * (CL / m) ^ s * (Nr / k) ^ s := by positivity
  rcases le_or_gt 0 Δ with hΔ | hΔ
  · have : 0 ≤ Δ * (c * s * ny ^ (-s - 2) * δ) := by positivity
    linarith
  · have hmk : 0 < m * k / Nr := by positivity
    have hδlow : m * k / (CL * Nr) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      have : m * k / Nr < CL * δ := by linarith
      rw [div_lt_iff₀ hN] at this
      nlinarith
    have hΔlow : -(CL * δ) ≤ Δ := by linarith
    -- `δ² |z|^{-s-2} ≤ |z|^{-s} ≤ δ^{-s} ≤ (mk/(C_L N))^{-s}`
    have hpow : ny ^ (-s - 2) * δ ^ 2 ≤ ny ^ (-s) := by
      have : ny ^ (-s - 2) = ny ^ (-s) / ny ^ 2 := by
        rw [show -s - 2 = -s + (-2 : ℝ) by ring, Real.rpow_add hny0, Real.rpow_neg hny0.le,
          Real.rpow_neg hny0.le, div_eq_mul_inv]
        congr 1; norm_cast
      rw [this, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : δ ^ 2 ≤ ny ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h2 : ny ^ (-s) ≤ δ ^ (-s) := Real.rpow_le_rpow_of_nonpos hδ hny (by linarith)
    have h3 : δ ^ (-s) ≤ (m * k / (CL * Nr)) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hδlow (by linarith)
    have h4 : (m * k / (CL * Nr)) ^ (-s) = (CL / m) ^ s * (Nr / k) ^ s := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
        ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; field_simp
    have key : c * s * ny ^ (-s - 2) * δ * (CL * δ) ≤ c * s * CL * (CL / m) ^ s * (Nr / k) ^ s := by
      calc c * s * ny ^ (-s - 2) * δ * (CL * δ) = c * s * CL * (ny ^ (-s - 2) * δ ^ 2) := by ring
        _ ≤ c * s * CL * ((CL / m) ^ s * (Nr / k) ^ s) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
        _ = _ := by ring
    have hpos : 0 ≤ c * s * ny ^ (-s - 2) * δ := by positivity
    nlinarith

/-- `t_a - t_b ≡ o (x̃_a - x̃_b)_k (mod 1)`. -/
lemma oCoord_sub_shortLift {o : ℝ} (ho : o = 1 ∨ o = -1) (k : Fin d) (X : Configuration d N)
    (a b : Fin N) :
    ∃ z : ℤ, oCoord o k X a - oCoord o k X b - o * shortLift d (X a - X b) k = z := by
  set ra := (AddCircle.equivIco (1 : ℝ) 0 (X a k) : ℝ)
  set rb := (AddCircle.equivIco (1 : ℝ) 0 (X b k) : ℝ)
  have h1 : ((shortLift d (X a - X b) k : ℝ) : UnitAddCircle) = ((ra - rb : ℝ) : UnitAddCircle) := by
    have := congrFun (torusProj_shortLift (X a - X b)) k
    simp only [RieszPoincareDraft.torusProj] at this
    rw [this, AddCircle.coe_sub, AddCircle.coe_equivIco, AddCircle.coe_equivIco]; rfl
  have h2 : ((shortLift d (X a - X b) k - (ra - rb) : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, h1, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 h2
  simp only [zsmul_eq_mul, mul_one] at hn
  unfold oCoord
  rw [Int.fract, Int.fract]
  rcases ho with rfl | rfl
  · exact ⟨-⌊1 * ra⌋ + ⌊1 * rb⌋ - n, by push_cast; linarith⟩
  · exact ⟨-⌊-1 * ra⌋ + ⌊-1 * rb⌋ + n, by push_cast; linarith⟩

lemma arcCount_pos {t : Fin N → ℝ} (ht : ∀ k, 0 ≤ t k ∧ t k < 1) {i j : Fin N}
    (hij : t j ≠ t i) : 1 ≤ arcCount t i j := by
  unfold arcCount
  apply Finset.one_le_card.2
  exact ⟨j, by simp [RieszPoincare.Providers.Planar.fract_sub_pos_of_ne (ht j) (ht i) hij]⟩

/-- **Lower bound for one pair** (`eq:rough-pair-drift` with `eq:rank`). -/
theorem pair_term_lower (d : ℕ) (hd : 2 ≤ d) (s A : ℝ) (hs : 0 < s) (hsd : s < (d : ℝ))
    (hA : 0 < A) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hb : ∀ (k : Fin d) (x : UnitAddTorus (Fin d)), x ≠ 0 →
      (‖shortLift d x‖ < 1 / 2 →
        |kdir (RieszKernel d s A 0) k x + c * s * ‖shortLift d x‖ ^ (-s - 2) * shortLift d x k| ≤ C) ∧
      |kdir (RieszKernel d s A 0) k x| ≤ C + c * s * ‖shortLift d x‖ ^ (-s - 1))
    {o : ℝ} (ho : o = 1 ∨ o = -1) (k : Fin d) (X : Configuration d N) (V : Fin N → ℝ)
    {m CL M3 : ℝ} (hm : 0 < m) (hCL : 0 < CL) (hV : ∀ j, 0 ≤ V j ∧ V j ≤ M3)
    (hrank : ∀ i j, m * (arcCount (oCoord o k X) i j : ℝ) / N -
      CL * Int.fract (oCoord o k X j - oCoord o k X i) ≤ V j - V i)
    {a b : Fin N} (hab : oCoord o k X a ≠ oCoord o k X b) :
    -(M3 * (C + c * s * 2 ^ (s + 1))) - c * s * CL * (CL / m) ^ s *
        (((N : ℝ) / arcCount (oCoord o k X) b a) ^ s +
          ((N : ℝ) / arcCount (oCoord o k X) a b) ^ s) ≤
      -o * (V a - V b) * kdir (RieszKernel d s A 0) k (X a - X b) := by
  set t := oCoord o k X with htdef
  have ht := oCoord_mem o k X
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Fin.pos a
  set g := RieszKernel d s A 0
  have hx : X a - X b ≠ 0 := by
    intro h; apply hab; simp only [htdef, oCoord]; rw [sub_eq_zero.1 h]
  set y := shortLift d (X a - X b) with hy
  set yk := y k with hykdef
  have hyk : |yk| ≤ 1 / 2 := RieszPoincare.Providers.TorusPair.abs_shortLift_le _ k
  have hykn : |yk| ≤ ‖y‖ := by
    have := PiLp.norm_apply_le y k; rwa [Real.norm_eq_abs] at this
  have ho2 : o * o = 1 := by rcases ho with rfl | rfl <;> norm_num
  have hoabs : |o| = 1 := by rcases ho with rfl | rfl <;> norm_num
  have hVd : |V a - V b| ≤ M3 := by
    rw [abs_le]; constructor <;> linarith [hV a, hV b]
  have hM3 : 0 ≤ M3 := (hV a).1.trans (hV a).2
  have hK2 : 0 ≤ c * s * CL * (CL / m) ^ s *
      (((N : ℝ) / arcCount t b a) ^ s + ((N : ℝ) / arcCount t a b) ^ s) := by positivity
  have hcs2 : 0 ≤ c * s * 2 ^ (s + 1) := by positivity
  obtain ⟨hnear, hglob⟩ := hb k (X a - X b) hx
  by_cases hfar : 1 / 2 ≤ ‖y‖
  · -- far pair: bounded gradient
    have hpow : ‖y‖ ^ (-s - 1) ≤ 2 ^ (s + 1) := by
      have := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) hfar
        (by linarith : -s - 1 ≤ 0)
      calc ‖y‖ ^ (-s - 1) ≤ (1 / 2 : ℝ) ^ (-s - 1) := this
        _ = 2 ^ (s + 1) := by
          rw [show (-s - 1) = -(s + 1) by ring, Real.rpow_neg (by norm_num), ← Real.inv_rpow
            (by norm_num)]; norm_num
    have hk : |kdir g k (X a - X b)| ≤ C + c * s * 2 ^ (s + 1) :=
      hglob.trans (by
        have := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ c * s); linarith)
    have : |o * (V a - V b) * kdir g k (X a - X b)| ≤ M3 * (C + c * s * 2 ^ (s + 1)) := by
      rw [abs_mul, abs_mul, hoabs, one_mul]
      exact mul_le_mul hVd hk (abs_nonneg _) hM3
    rw [abs_le] at this
    linarith [this.1]
  · push_neg at hfar
    set R := kdir g k (X a - X b) + c * s * ‖y‖ ^ (-s - 2) * yk with hR
    have hRb : |R| ≤ C := hnear hfar
    have hsplit : -o * (V a - V b) * kdir g k (X a - X b) =
        (V a - V b) * (c * s * ‖y‖ ^ (-s - 2) * (o * yk)) - o * (V a - V b) * R := by
      rw [hR]; ring
    have hRterm : -(M3 * C) ≤ -(o * (V a - V b) * R) := by
      have : |o * (V a - V b) * R| ≤ M3 * C := by
        rw [abs_mul, abs_mul, hoabs, one_mul]
        exact mul_le_mul hVd hRb (abs_nonneg _) hM3
      rw [abs_le] at this; linarith [this.2]
    have hMC : M3 * C ≤ M3 * (C + c * s * 2 ^ (s + 1)) := by nlinarith
    obtain ⟨z, hz⟩ := oCoord_sub_shortLift ho k X a b
    rw [← htdef, ← hy, ← hykdef] at hz
    have hsing : -(c * s * CL * (CL / m) ^ s *
        (((N : ℝ) / arcCount t b a) ^ s + ((N : ℝ) / arcCount t a b) ^ s)) ≤
        (V a - V b) * (c * s * ‖y‖ ^ (-s - 2) * (o * yk)) := by
      have hoyk : |o * yk| ≤ 1 / 2 := by rw [abs_mul, hoabs, one_mul]; exact hyk
      have hoykn : |o * yk| ≤ ‖y‖ := by rw [abs_mul, hoabs, one_mul]; exact hykn
      have hp1 : 0 ≤ ((N : ℝ) / arcCount t b a) ^ s := by positivity
      have hp2 : 0 ≤ ((N : ℝ) / arcCount t a b) ^ s := by positivity
      have hK0 : 0 ≤ c * s * CL * (CL / m) ^ s := by positivity
      rcases lt_trichotomy (o * yk) 0 with hneg | hzero | hpos
      · -- arc from `a` to `b`, length `δ = -o yk`
        have hδ : 0 < -(o * yk) := by linarith
        have hfr : Int.fract (t b - t a) = -(o * yk) := by
          rw [Int.fract_eq_iff]
          refine ⟨hδ.le, by linarith [(abs_le.1 hoyk).1], -z, ?_⟩
          push_cast; linarith
        have hr := hrank a b
        rw [hfr] at hr
        have hk1 : (1 : ℝ) ≤ arcCount t a b := by exact_mod_cast arcCount_pos ht (Ne.symm hab)
        have := sing_term_lower (ny := ‖y‖) hm hCL hc.le hs hNpos hk1 hδ
          (by linarith [(abs_le.1 hoykn).1]) hr
        have e : (V a - V b) * (c * s * ‖y‖ ^ (-s - 2) * (o * yk)) =
            (V b - V a) * (c * s * ‖y‖ ^ (-s - 2) * -(o * yk)) := by ring
        rw [e]
        have := mul_nonneg hK0 hp1
        linarith
      · rw [hzero, mul_zero, mul_zero]
        have := mul_nonneg hK0 (add_nonneg hp1 hp2); linarith
      · -- arc from `b` to `a`, length `δ = o yk`
        have hfr : Int.fract (t a - t b) = o * yk := by
          rw [Int.fract_eq_iff]
          exact ⟨hpos.le, by linarith [(abs_le.1 hoyk).2], z, by linarith⟩
        have hr := hrank b a
        rw [hfr] at hr
        have hk1 : (1 : ℝ) ≤ arcCount t b a := by exact_mod_cast arcCount_pos ht hab
        have := sing_term_lower (ny := ‖y‖) hm hCL hc.le hs hNpos hk1 hpos
          (by linarith [(abs_le.1 hoykn).2]) hr
        have := mul_nonneg hK0 hp2
        linarith
    rw [hsplit]
    linarith

/-- **`eq:rough-drift-lower`** (B.3 form): `-β o ∑_i V_i ∂_i H ≥ -β N (K₁ + K₂ (1-s)⁻¹)`. -/
theorem drift_lower (d : ℕ) (hd : 2 ≤ d) (s A : ℝ) (hs : 0 < s) (hs1 : s < 1) (hsd : s < (d : ℝ))
    (hA : 0 < A) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hb : ∀ (k : Fin d) (x : UnitAddTorus (Fin d)), x ≠ 0 →
      (‖shortLift d x‖ < 1 / 2 →
        |kdir (RieszKernel d s A 0) k x + c * s * ‖shortLift d x‖ ^ (-s - 2) * shortLift d x k| ≤ C) ∧
      |kdir (RieszKernel d s A 0) k x| ≤ C + c * s * ‖shortLift d x‖ ^ (-s - 1))
    {o : ℝ} (ho : o = 1 ∨ o = -1) (k : Fin d) (X : Configuration d N) (V : Fin N → ℝ)
    {m CL M3 β : ℝ} (hm : 0 < m) (hCL : 0 < CL) (hβ : 0 ≤ β) (hV : ∀ j, 0 ≤ V j ∧ V j ≤ M3)
    (hrank : ∀ i j, m * (arcCount (oCoord o k X) i j : ℝ) / N -
      CL * Int.fract (oCoord o k X j - oCoord o k X i) ≤ V j - V i)
    (hinj : Function.Injective (oCoord o k X)) :
    -(β * N * (M3 * (C + c * s * 2 ^ (s + 1)) + c * s * CL * (CL / m) ^ s * (1 - s)⁻¹)) ≤
      -(β * o * ∑ i, V i * pairDrift (RieszKernel d s A 0) k X i) := by
  set t := oCoord o k X
  set K₁ := M3 * (C + c * s * 2 ^ (s + 1))
  set K₂ := c * s * CL * (CL / m) ^ s
  set F : Fin N → Fin N → ℝ := fun a b => ((N : ℝ) / arcCount t a b) ^ s
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos'
  · subst hN0; simp
  have hK₁ : 0 ≤ K₁ := by
    have := hV ⟨0, hNpos'⟩
    have hM3 : 0 ≤ M3 := this.1.trans this.2
    positivity
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hNpos'
  have hK₂ : 0 ≤ K₂ := by positivity
  rw [sum_mul_pairDrift]
  have hterm : ∀ a b : Fin N, (if a < b then -K₁ - K₂ * (F b a + F a b) else 0) ≤
      (if a < b then -o * (V a - V b) * kdir (RieszKernel d s A 0) k (X a - X b) else 0) := by
    intro a b
    by_cases hab : a < b
    · simp only [hab, if_true]
      exact pair_term_lower d hd s A hs hsd hA hc hC hb ho k X V hm hCL hV hrank
        (fun h => (ne_of_lt hab) (hinj h))
    · simp [hab]
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hterm a b
  -- count the pairs and the ranks
  have hpairs : ∑ a : Fin N, ∑ b : Fin N, (if a < b then -K₁ - K₂ * (F b a + F a b) else 0) ≥
      -(K₁ * N * N) - K₂ * ∑ a : Fin N, ∑ b ∈ univ.erase a, F a b := by
    have hsplit : ∀ a b : Fin N, (if a < b then -K₁ - K₂ * (F b a + F a b) else 0) =
        (if a < b then -K₁ else 0) - K₂ * ((if a < b then F b a else 0) + (if a < b then F a b else 0)) := by
      intro a b; split_ifs <;> ring
    simp only [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h1 : ∑ a : Fin N, ∑ b : Fin N, (if a < b then -K₁ else 0) ≥ -(K₁ * N * N) := by
      have : ∀ a b : Fin N, -K₁ ≤ (if a < b then -K₁ else 0) := fun a b => by
        split_ifs <;> linarith
      calc ∑ a : Fin N, ∑ b : Fin N, (if a < b then -K₁ else 0) ≥ ∑ _a : Fin N, ∑ _b : Fin N, -K₁ :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => this a b
        _ = -(K₁ * N * N) := by simp; ring
    have h2 : ∑ a : Fin N, ∑ b : Fin N, (if a < b then F b a else 0) =
        ∑ a : Fin N, ∑ b : Fin N, (if b < a then F a b else 0) := by
      rw [Finset.sum_comm]
    have h3 : ∑ a : Fin N, ∑ b : Fin N, ((if b < a then F a b else 0) + (if a < b then F a b else 0)) =
        ∑ a : Fin N, ∑ b ∈ univ.erase a, F a b := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
      simp only [lt_irrefl, if_false, add_zero]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hba : b ≠ a := Finset.ne_of_mem_erase hb
      rcases lt_or_gt_of_ne hba with h | h
      · simp [h, not_lt_of_gt h]
      · simp [h, not_lt_of_gt h]
    rw [h2, ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib] at h3 ⊢
    rw [h3]
    linarith
  have hrankSum := RieszPoincare.Providers.Planar.lm_count_rank_sum_total s hs hs1 t
    (oCoord_mem o k X) hinj
  have hFsum : ∑ a : Fin N, ∑ b ∈ univ.erase a, F a b ≤ N * ((1 - s)⁻¹ * N) := hrankSum
  -- assemble
  have hmain : -(K₁ * N * N) - K₂ * (N * ((1 - s)⁻¹ * N)) ≤
      ∑ a : Fin N, ∑ b : Fin N,
        (if a < b then -o * (V a - V b) * kdir (RieszKernel d s A 0) k (X a - X b) else 0) := by
    nlinarith
  have hrw : -(β * o * ((N : ℝ)⁻¹ * ∑ a : Fin N, ∑ b : Fin N,
      if a < b then (V a - V b) * kdir (RieszKernel d s A 0) k (X a - X b) else 0)) =
      β * (N : ℝ)⁻¹ * ∑ a : Fin N, ∑ b : Fin N,
        (if a < b then -o * (V a - V b) * kdir (RieszKernel d s A 0) k (X a - X b) else 0) := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  rw [hrw]
  have hβN : 0 ≤ β * (N : ℝ)⁻¹ := by positivity
  have := mul_le_mul_of_nonneg_left hmain hβN
  have e : β * (N : ℝ)⁻¹ * (-(K₁ * N * N) - K₂ * (N * ((1 - s)⁻¹ * N))) =
      -(β * N * (K₁ + K₂ * (1 - s)⁻¹)) := by
    field_simp; ring
  linarith

end RieszPoincare.Providers.PlanarCount
