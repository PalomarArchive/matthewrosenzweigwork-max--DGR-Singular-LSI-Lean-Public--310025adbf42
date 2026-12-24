module

public import RieszPoincare.Providers.TorusPair.QStructure
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

@[expose] public section

/-!
# Tools for the lattice-to-continuum limit (`lem:pair#lattice-limit`)

* integrability of the radial majorant `|p|^{-d-ξ} min(1,|p|²)` on `ℝ^d`;
* a generic sup-norm shell bound for lattice sums;
* head/tail bounds for the rescaled lattice sums of the majorant;
* the step-function identity `∫ G(r⌊p/r⌋) dp = r^d ∑_k G(rk)` (Riemann sums).
-/

open MeasureTheory Real Finset
open scoped RealInnerProductSpace

namespace RieszPoincare.Providers.TorusPair

variable {d : ℕ}

/-- Radial majorant `|p|^{-d-ξ} min(1, |p|²)`. -/
noncomputable def majorant (d : ℕ) (ξ : ℝ) (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖p‖ ^ (-((d : ℝ) + ξ)) * min 1 (‖p‖ ^ 2)

lemma majorant_nonneg (ξ : ℝ) (p : EuclideanSpace ℝ (Fin d)) : 0 ≤ majorant d ξ p :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (le_min zero_le_one (by positivity))

theorem integrable_majorant (hd : 1 ≤ d) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) :
    Integrable (majorant d ξ) := by
  haveI : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by simp; omega
    exact Module.nontrivial_of_finrank_pos this
  have h := (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (f := fun y : ℝ => y ^ (-((d : ℝ) + ξ)) * min 1 (y ^ 2))).2
  refine h ?_
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hi : IntegrableOn (fun y : ℝ => y ^ (1 - ξ)) (Set.Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine hi.congr_fun (fun y hy => ?_) measurableSet_Ioc
    have hy0 : 0 < y := hy.1
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.2]
    simp only [min_eq_right hy2]
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hy0, ← Real.rpow_add hy0,
      Nat.cast_sub hd]
    congr 1; push_cast; ring
  · have hi : IntegrableOn (fun y : ℝ => y ^ (-1 - ξ)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hi.congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy0 : 0 < y := lt_trans zero_lt_one hy
    have hy2 : 1 ≤ y ^ 2 := by nlinarith [show (1 : ℝ) < y from hy]
    simp only [min_eq_left hy2, mul_one]
    rw [← Real.rpow_natCast, ← Real.rpow_add hy0, Nat.cast_sub hd]
    congr 1; push_cast; ring

/-- Generic sup-norm shell bound: if `g ≥ 0`, `g 0 = 0`, and `g ≤ G m` on the shell
`box(m+1) ∖ box m`, then every finite sum of `g` is bounded by a shell sum. -/
theorem shell_bound (hd : 1 ≤ d) (g : (Fin d → ℤ) → ℝ) (hg0 : ∀ k, 0 ≤ g k) (hgz : g 0 = 0)
    (G : ℕ → ℝ) (hG0 : ∀ m, 0 ≤ G m)
    (hG : ∀ m k, k ∈ intBox d (m + 1) → k ∉ intBox d m → g k ≤ G m)
    (F : Finset (Fin d → ℤ)) :
    ∃ M : ℕ, ∑ k ∈ F, g k ≤
      ∑ m ∈ range M, 2 * d * 3 ^ (d - 1) * ((m : ℝ) + 1) ^ (d - 1) * G m := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℕ, F ⊆ intBox d M := by
    refine ⟨F.sup fun k => univ.sup fun j => (k j).natAbs, fun k hk => ?_⟩
    simp only [intBox, Fintype.mem_piFinset, Finset.mem_Icc]
    intro j
    have h1 : (k j).natAbs ≤ univ.sup fun j => (k j).natAbs :=
      Finset.le_sup (f := fun j => (k j).natAbs) (mem_univ j)
    have h2 : (univ.sup fun j => (k j).natAbs) ≤ F.sup fun k => univ.sup fun j => (k j).natAbs :=
      Finset.le_sup (f := fun k => univ.sup fun j => (k j).natAbs) hk
    have := h1.trans h2
    constructor <;> omega
  refine ⟨M, ?_⟩
  have hsum : ∑ k ∈ F, g k ≤ ∑ k ∈ intBox d M, g k :=
    sum_le_sum_of_subset_of_nonneg hM fun k _ _ => hg0 k
  rw [sum_eq_sum_range_sdiff (intBox d) intBox_mono g M] at hsum
  have hbox0 : ∑ k ∈ intBox d 0, g k = 0 := by
    have : intBox d 0 = {0} := by ext k; simp [intBox, funext_iff]
    simp [this, hgz]
  rw [hbox0, zero_add] at hsum
  refine hsum.trans (sum_le_sum fun m _ => ?_)
  calc ∑ k ∈ intBox d (m + 1) \ intBox d m, g k
      ≤ ∑ _k ∈ intBox d (m + 1) \ intBox d m, G m := sum_le_sum fun k hk => by
        rw [Finset.mem_sdiff] at hk; exact hG m k hk.1 hk.2
    _ = ((intBox d (m + 1) \ intBox d m).card : ℝ) * G m := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * d * (3 * ((m : ℝ) + 1)) ^ (d - 1) * G m :=
        mul_le_mul_of_nonneg_right (card_intBox_sdiff m) (hG0 m)
    _ = _ := by rw [mul_pow]; ring

lemma norm_smul_freqVec {r : ℝ} (hr : 0 < r) (k : Fin d → ℤ) :
    ‖r • freqVec k‖ = r * ‖freqVec k‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]

lemma rescaled_majorant {r : ℝ} (hr : 0 < r) {ξ : ℝ} (k : Fin d → ℤ) :
    r ^ d * majorant d ξ (r • freqVec k) =
      r ^ (-ξ) * (‖freqVec k‖ ^ (-((d : ℝ) + ξ)) * min 1 (r ^ 2 * ‖freqVec k‖ ^ 2)) := by
  unfold majorant
  rw [norm_smul_freqVec hr, Real.mul_rpow hr.le (norm_nonneg _), mul_pow]
  have : r ^ d * r ^ (-((d : ℝ) + ξ)) = r ^ (-ξ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]; congr 1; ring
  rw [← this]; ring

/-- **Tail bound** for the rescaled lattice sums of the majorant over the regions
`|rk| < a` and `|rk| > A`: `≤ K((a + r)^{2-ξ} + A^{-ξ})` when `2√d r ≤ A`. -/
theorem lattice_tail_bound (hd : 1 ≤ d) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a A r : ℝ, 0 < a → 0 < r → 2 * √d * r ≤ A →
      ∀ F : Finset (Fin d → ℤ),
        ∑ k ∈ F, r ^ d * majorant d ξ (r • freqVec k) *
          (if ‖r • freqVec k‖ < a ∨ A < ‖r • freqVec k‖ then 1 else 0) ≤
        K * ((a + r) ^ (2 - ξ) + A ^ (-ξ)) := by
  set B : ℝ := 2 * d * 3 ^ (d - 1)
  have hB : 0 ≤ B := by positivity
  set q := 2 - ξ
  have hq0 : 0 < q := by simp only [q]; linarith
  have hq2 : q < 2 := by simp only [q]; linarith
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  refine ⟨B * (d * (2 / q)) + B * ξ⁻¹ * (2 * √d) ^ ξ, by positivity, ?_⟩
  intro a A r ha hr hA F
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  set g : (Fin d → ℤ) → ℝ := fun k => r ^ d * majorant d ξ (r • freqVec k) *
    (if ‖r • freqVec k‖ < a ∨ A < ‖r • freqVec k‖ then 1 else 0)
  set G : ℕ → ℝ := fun m => r ^ (-ξ) * ((m : ℝ) + 1) ^ (-((d : ℝ) + ξ)) *
    (d * r ^ 2 * ((m : ℝ) + 1) ^ 2 * (if r * ((m : ℝ) + 1) < a then 1 else 0) +
      (if A < √d * r * ((m : ℝ) + 1) then 1 else 0))
  have hg0 : ∀ k, 0 ≤ g k := fun k => mul_nonneg (mul_nonneg (by positivity)
    (majorant_nonneg _ _)) (by split_ifs <;> norm_num)
  have hdξ : -((d : ℝ) + ξ) ≠ 0 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    intro h; linarith
  have hgz : g 0 = 0 := by
    have h0 : freqVec (0 : Fin d → ℤ) = 0 := by ext; simp [freqVec]
    simp [g, h0, majorant, smul_zero, norm_zero, Real.zero_rpow hdξ]
  have hrx : 0 < r ^ (-ξ) := Real.rpow_pos_of_pos hr _
  have hG0 : ∀ m, 0 ≤ G m := fun m => by
    have h1 : (0 : ℝ) ≤ if r * ((m : ℝ) + 1) < a then 1 else 0 := by split_ifs <;> norm_num
    have h2 : (0 : ℝ) ≤ if A < √d * r * ((m : ℝ) + 1) then 1 else 0 := by split_ifs <;> norm_num
    have h3 : 0 ≤ ((m : ℝ) + 1) ^ (-((d : ℝ) + ξ)) := Real.rpow_nonneg (by positivity) _
    simp only [G]
    have : (0 : ℝ) ≤ d * r ^ 2 * ((m : ℝ) + 1) ^ 2 := by positivity
    exact mul_nonneg (mul_nonneg hrx.le h3) (add_nonneg (mul_nonneg this h1) h2)
  have hG : ∀ m k, k ∈ intBox d (m + 1) → k ∉ intBox d m → g k ≤ G m := by
    intro m k hk1 hk2
    have hlow := le_norm_freqVec_of_not_mem hk2
    have hup := norm_freqVec_le_of_mem hk1
    push_cast at hup
    have hj : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    simp only [g, G]
    rw [rescaled_majorant hr, norm_smul_freqVec hr]
    set W := ‖freqVec k‖ ^ (-((d : ℝ) + ξ))
    set Wm := ((m : ℝ) + 1) ^ (-((d : ℝ) + ξ))
    set mn := min 1 (r ^ 2 * ‖freqVec k‖ ^ 2)
    set I1 : ℝ := if r * ((m : ℝ) + 1) < a then 1 else 0
    set I2 : ℝ := if A < √d * r * ((m : ℝ) + 1) then 1 else 0
    set Ib : ℝ := if r * ‖freqVec k‖ < a ∨ A < r * ‖freqVec k‖ then 1 else 0
    have hw : W ≤ Wm := Real.rpow_le_rpow_of_nonpos hj hlow (by linarith)
    have hw0 : 0 ≤ W := Real.rpow_nonneg (norm_nonneg _) _
    have hmn0 : 0 ≤ mn := le_min zero_le_one (by positivity)
    have hmn1 : mn ≤ 1 := min_le_left _ _
    have hmn2 : mn ≤ d * r ^ 2 * ((m : ℝ) + 1) ^ 2 := by
      refine (min_le_right _ _).trans ?_
      have : ‖freqVec k‖ ^ 2 ≤ d * ((m : ℝ) + 1) ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hup 2
        rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at this
      nlinarith [sq_nonneg r]
    have hI1n : 0 ≤ I1 := by simp only [I1]; split_ifs <;> norm_num
    have hI2n : 0 ≤ I2 := by simp only [I2]; split_ifs <;> norm_num
    have hIb : Ib ≤ I1 + I2 := by
      by_cases hb : r * ‖freqVec k‖ < a ∨ A < r * ‖freqVec k‖
      · have e' : Ib = 1 := if_pos hb
        rcases hb with h | h
        · have h' : r * ((m : ℝ) + 1) < a := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlow hr.le) h
          have e : I1 = 1 := if_pos h'
          linarith
        · have h3 : r * ‖freqVec k‖ ≤ √d * r * ((m : ℝ) + 1) := by
            have := mul_le_mul_of_nonneg_left hup hr.le
            linarith
          have e : I2 = 1 := if_pos (lt_of_lt_of_le h h3)
          linarith
      · have e' : Ib = 0 := if_neg hb
        linarith
    have hI1 : W * mn * I1 ≤ Wm * (d * r ^ 2 * ((m : ℝ) + 1) ^ 2 * I1) := by
      simp only [I1]; split_ifs
      · simp only [mul_one]; exact mul_le_mul hw hmn2 hmn0 (le_trans hw0 hw)
      · simp
    have hI2 : W * mn * I2 ≤ Wm * I2 := by
      simp only [I2]; split_ifs
      · simp only [mul_one]; nlinarith
      · simp
    have hIb0 : 0 ≤ Ib := by simp only [Ib]; split_ifs <;> norm_num
    calc r ^ (-ξ) * (W * mn) * Ib ≤ r ^ (-ξ) * (W * mn) * (I1 + I2) :=
          mul_le_mul_of_nonneg_left hIb (by positivity)
      _ = r ^ (-ξ) * (W * mn * I1 + W * mn * I2) := by ring
      _ ≤ r ^ (-ξ) * (Wm * (d * r ^ 2 * ((m : ℝ) + 1) ^ 2 * I1) + Wm * I2) := by gcongr
      _ = _ := by ring
  obtain ⟨M, hM⟩ := shell_bound hd g hg0 hgz G hG0 hG F
  refine hM.trans ?_
  -- split the shell sum
  have hsplitG : ∀ m : ℕ, B * ((m : ℝ) + 1) ^ (d - 1) * G m =
      B * d * (r ^ (2 - ξ) * (((m : ℝ) + 1) ^ (q - 1) * (if r * ((m : ℝ) + 1) < a then 1 else 0))) +
      B * (r ^ (-ξ) * (((m : ℝ) + 1) ^ (-1 - ξ) *
        (if A < √d * r * ((m : ℝ) + 1) then 1 else 0))) := fun m => by
    have hj : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have e1 : ((m : ℝ) + 1) ^ (d - 1) * ((m : ℝ) + 1) ^ (-((d : ℝ) + ξ)) =
        ((m : ℝ) + 1) ^ (-1 - ξ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hj, Nat.cast_sub hd]; congr 1; push_cast; ring
    have e2 : ((m : ℝ) + 1) ^ (-1 - ξ) * ((m : ℝ) + 1) ^ 2 = ((m : ℝ) + 1) ^ (q - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hj]; congr 1; push_cast; simp only [q]; ring
    have e3 : r ^ (-ξ) * r ^ 2 = r ^ (2 - ξ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr]; congr 1; push_cast; ring
    simp only [G]
    rw [← e2, ← e3, ← e1]
    ring
  simp only [show (2 * (d : ℝ) * 3 ^ (d - 1)) = B from rfl]
  simp_rw [mul_assoc B, ← mul_assoc B, hsplitG, sum_add_distrib, ← mul_sum]
  -- near part
  have hnear : ∑ m ∈ range M, ((m : ℝ) + 1) ^ (q - 1) * (if r * ((m : ℝ) + 1) < a then 1 else 0)
      ≤ 2 / q * (a / r + 1) ^ q := by
    set L := ⌈a / r⌉₊
    calc _ ≤ ∑ m ∈ range L, ((m : ℝ) + 1) ^ (q - 1) := by
          simp only [mul_ite, mul_one, mul_zero]
          rw [← sum_filter]
          refine sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun m _ _ => by positivity
          simp only [mem_filter, Finset.mem_range] at hm ⊢
          have : (m : ℝ) + 1 < a / r := by rw [lt_div_iff₀ hr]; linarith [hm.2]
          have := Nat.lt_ceil.2 (by linarith : (m : ℝ) < a / r)
          exact this
      _ ≤ 2 / q * (L : ℝ) ^ q := head_sum hq0 hq2 L
      _ ≤ 2 / q * (a / r + 1) ^ q := by
          gcongr
          exact (Nat.ceil_lt_add_one (by positivity)).le
  have hfar : ∑ m ∈ range M, ((m : ℝ) + 1) ^ (-1 - ξ) *
      (if A < √d * r * ((m : ℝ) + 1) then 1 else 0) ≤ ξ⁻¹ * (A / (2 * √d * r)) ^ (-ξ) := by
    set n := ⌊A / (√d * r)⌋₊
    have hAr : 2 ≤ A / (√d * r) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hn1 : 1 ≤ n := Nat.le_floor (by norm_num; linarith)
    calc _ ≤ ∑ m ∈ Ico n M, ((m : ℝ) + 1) ^ (-1 - ξ) := by
          simp only [mul_ite, mul_one, mul_zero]
          rw [← sum_filter]
          refine sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun m _ _ =>
            Real.rpow_nonneg (by positivity) _
          simp only [mem_filter, Finset.mem_range] at hm
          refine Finset.mem_Ico.2 ⟨?_, hm.1⟩
          have h1 : A / (√d * r) < (m : ℝ) + 1 := by rw [div_lt_iff₀ (by positivity)]; linarith [hm.2]
          have h2 : (n : ℝ) ≤ A / (√d * r) := Nat.floor_le (by positivity)
          have : (n : ℝ) < (m : ℝ) + 1 := by linarith
          exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
      _ ≤ ξ⁻¹ * (n : ℝ) ^ (-ξ) := tail_sum hξ0 hn1 M
      _ ≤ ξ⁻¹ * (A / (2 * √d * r)) ^ (-ξ) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hξ0.le)
          refine Real.rpow_le_rpow_of_nonpos (div_pos hA0 (by positivity)) ?_ (by linarith)
          have h2 : A / (√d * r) - 1 < n := Nat.sub_one_lt_floor _
          have : A / (2 * √d * r) = (A / (√d * r)) / 2 := by field_simp
          rw [this]; linarith
  have e4 : r ^ (2 - ξ) * (a / r + 1) ^ q = (a + r) ^ q := by
    rw [show a / r + 1 = (a + r) / r by field_simp, Real.div_rpow (by positivity) hr.le]
    simp only [q]; field_simp
  have e5 : r ^ (-ξ) * (A / (2 * √d * r)) ^ (-ξ) = (2 * √d) ^ ξ * A ^ (-ξ) := by
    rw [← Real.mul_rpow hr.le (div_pos hA0 (by positivity)).le,
      show r * (A / (2 * √d * r)) = A / (2 * √d) by field_simp,
      Real.div_rpow hA0.le (by positivity), Real.rpow_neg (by positivity : (0:ℝ) ≤ 2 * √d)]
    rw [div_inv_eq_mul, mul_comm]
  have hfinal : B * d * (r ^ (2 - ξ) * (2 / q * (a / r + 1) ^ q)) +
        B * (r ^ (-ξ) * (ξ⁻¹ * (A / (2 * √d * r)) ^ (-ξ))) =
      B * (d * (2 / q)) * (a + r) ^ q + B * ξ⁻¹ * (2 * √d) ^ ξ * A ^ (-ξ) := by
    have : B * d * (r ^ (2 - ξ) * (2 / q * (a / r + 1) ^ q)) +
        B * (r ^ (-ξ) * (ξ⁻¹ * (A / (2 * √d * r)) ^ (-ξ))) =
        B * (d * (2 / q)) * (r ^ (2 - ξ) * (a / r + 1) ^ q) +
        B * ξ⁻¹ * (r ^ (-ξ) * (A / (2 * √d * r)) ^ (-ξ)) := by ring
    rw [this, e4, e5]; ring
  calc B * d * (r ^ (2 - ξ) * ∑ m ∈ range M, ((m : ℝ) + 1) ^ (q - 1) *
          (if r * ((m : ℝ) + 1) < a then 1 else 0)) +
        B * (r ^ (-ξ) * ∑ m ∈ range M, ((m : ℝ) + 1) ^ (-1 - ξ) *
          (if A < √d * r * ((m : ℝ) + 1) then 1 else 0))
      ≤ B * d * (r ^ (2 - ξ) * (2 / q * (a / r + 1) ^ q)) +
        B * (r ^ (-ξ) * (ξ⁻¹ * (A / (2 * √d * r)) ^ (-ξ))) := by gcongr
    _ = B * (d * (2 / q)) * (a + r) ^ q + B * ξ⁻¹ * (2 * √d) ^ ξ * A ^ (-ξ) := hfinal
    _ = (B * (d * (2 / q))) * (a + r) ^ q + (B * ξ⁻¹ * (2 * √d) ^ ξ) * A ^ (-ξ) := by ring
    _ ≤ (B * (d * (2 / q)) + B * ξ⁻¹ * (2 * √d) ^ ξ) * ((a + r) ^ (2 - ξ) + A ^ (-ξ)) := by
        have h1 : 0 ≤ (a + r) ^ q := by positivity
        have h2 : 0 ≤ A ^ (-ξ) := Real.rpow_nonneg hA0.le _
        have c1 : 0 ≤ B * (d * (2 / q)) := by positivity
        have c2 : 0 ≤ B * ξ⁻¹ * (2 * √d) ^ ξ := by positivity
        simp only [q] at h1 ⊢
        nlinarith [mul_nonneg c1 h2, mul_nonneg c2 h1]
    _ = _ := by simp only [q]; ring

end RieszPoincare.Providers.TorusPair
