module

public import Mathlib
public import UniformLSI.Lib.Mobile.Chart

/-!
# Cutoff profile, chart quadratic and chart weights
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.PosSplit

noncomputable section

def fprof (t : ℝ) : ℝ := (max (1 - t) 0) ^ 5

def fprof2 (t : ℝ) : ℝ := if t < 1 then 20 * (1 - t) ^ 3 else 0

theorem hasDerivAt_maxpow (n : ℕ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => (max s 0) ^ (n + 2)) (((n : ℝ) + 2) * (max s 0) ^ (n + 1)) s := by
  rcases lt_trichotomy s 0 with h | h | h
  · have hev : (fun s : ℝ => (max s 0) ^ (n + 2)) =ᶠ[𝓝 s] fun _ => 0 :=
      (eventually_lt_nhds h).mono fun x hx => by simp [max_eq_right hx.le]
    have := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    simpa [max_eq_right h.le] using this
  · subst h
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hb : (fun x : ℝ => (max x 0) ^ (n + 2)) =O[𝓝 0] fun x : ℝ => x ^ (n + 2) := by
      refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
      have h0 : 0 ≤ max x 0 := le_max_right _ _
      have : max x 0 ≤ |x| := max_le (le_abs_self x) (abs_nonneg x)
      rw [abs_pow, abs_pow, abs_of_nonneg h0]
      exact pow_le_pow_left₀ h0 this _
    have := hb.trans_isLittleO (Asymptotics.isLittleO_pow_id (by omega : 1 < n + 2))
    simpa using this
  · have hev : (fun s : ℝ => (max s 0) ^ (n + 2)) =ᶠ[𝓝 s] fun x => x ^ (n + 2) :=
      (eventually_gt_nhds h).mono fun x hx => by simp [max_eq_left hx.le]
    have := (hasDerivAt_pow (n + 2) s).congr_of_eventuallyEq hev
    simpa [max_eq_left h.le] using this

theorem contDiff_maxpow (k : ℕ) : ContDiff ℝ k (fun s : ℝ => (max s 0) ^ (k + 1)) := by
  induction k with
  | zero =>
    simp only [zero_add, pow_one, Nat.cast_zero]
    exact contDiff_zero.mpr (by fun_prop)
  | succ k ih =>
    have hd : ∀ s, HasDerivAt (fun s : ℝ => (max s 0) ^ (k + 1 + 1))
        (((k : ℝ) + 2) * (max s 0) ^ (k + 1)) s := fun s => hasDerivAt_maxpow k s
    have e : ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 := by push_cast; rfl
    rw [e, contDiff_succ_iff_deriv]
    refine ⟨fun s => (hd s).differentiableAt, fun h => absurd h (by simp), ?_⟩
    have : deriv (fun s : ℝ => (max s 0) ^ (k + 1 + 1)) =
        fun s => ((k : ℝ) + 2) * (max s 0) ^ (k + 1) := funext fun s => (hd s).deriv
    rw [this]
    exact contDiff_const.mul ih

theorem fprof_contDiff : ContDiff ℝ 4 fprof := by
  have := (contDiff_maxpow 4).comp (contDiff_const.sub contDiff_id : ContDiff ℝ 4
    fun t : ℝ => 1 - t)
  exact this

theorem hasDerivAt_fprof (t : ℝ) : HasDerivAt fprof (-(5 * (max (1 - t) 0) ^ 4)) t := by
  have h := (hasDerivAt_maxpow 3 (1 - t)).comp t ((hasDerivAt_id t).const_sub 1)
  simp only [Function.comp_def] at h
  have e : fprof = fun t => (max (1 - t) 0) ^ (3 + 2) := rfl
  rw [e]
  convert h using 1
  push_cast; ring

theorem deriv_fprof (t : ℝ) : deriv fprof t = -(5 * (max (1 - t) 0) ^ 4) := (hasDerivAt_fprof t).deriv

theorem deriv_deriv_fprof (t : ℝ) : deriv (deriv fprof) t = fprof2 t := by
  have h := (hasDerivAt_maxpow 2 (1 - t)).comp t ((hasDerivAt_id t).const_sub 1)
  simp only [Function.comp_def] at h
  have e : deriv fprof = fun t => -(5 * (max (1 - t) 0) ^ (2 + 2)) := funext deriv_fprof
  rw [e]
  refine Eq.trans (HasDerivAt.deriv ((h.const_mul 5).neg)) ?_
  unfold fprof2
  split_ifs with ht
  · rw [max_eq_left (by linarith)]; push_cast; ring
  · rw [max_eq_right (by linarith)]; simp

def cutF (d : ℕ) (ℓ : ℝ) (x : Torus d) : ℝ := ℓ ^ 2 * fprof (torusDist x ^ 2 / ℓ ^ 2)

structure ChartQuad (d : ℕ) (b : Torus d → ℝ) (Cb : ℝ) : Prop where
  smooth : IsSmoothTorus b
  comparable : ∀ x, torusDist x ^ 2 / Cb ≤ b x ∧ b x ≤ Cb * torusDist x ^ 2
  chart : ∀ y : Eucl d, ‖y‖ ≤ 1 / 4 → b (liftE d y) = ‖y‖ ^ 2
  grad : ∀ y : Eucl d, ‖fderiv ℝ (fun z => b (liftE d z)) y‖ ≤ Cb * Real.sqrt (b (liftE d y))
  hess : ∀ y : Eucl d, ‖fderiv ℝ (fderiv ℝ (fun z => b (liftE d z))) y‖ ≤ Cb

def chiW (d : ℕ) (b : Torus d → ℝ) (ℓ L : ℝ) (z : Torus d) : ℝ :=
  (1 + b z / (L * ℓ) ^ 2) ^ (-(((d : ℝ) + 1) / 2))

def nW {d m : ℕ} (b : Torus d → ℝ) (ℓ L : ℝ) (X : Config d m) (i j : Fin m) (z : Torus d) : ℝ :=
  1 + ∑ k ∈ ((Finset.univ.erase i).erase j), chiW d b ℓ L (z - X k)

def aW {d m : ℕ} (b : Torus d → ℝ) (ℓ L : ℝ) (X : Config d m) (i j : Fin m) (z : Torus d) : ℝ :=
  (nW b ℓ L X i j z)⁻¹

theorem torusDist_nonneg' {d : ℕ} (x : Torus d) : 0 ≤ torusDist x := Real.sqrt_nonneg _

theorem torusDist_eq_zero_of_zero {x : Torus 0} : torusDist x = 0 := by
  simp [torusDist]

theorem ChartQuad.b_nonneg {d : ℕ} {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb)
    (x : Torus d) : 0 ≤ b x := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h
    have h0 := (hb.comparable x).1
    rw [torusDist_eq_zero_of_zero] at h0
    simpa using h0
  · have hCb : 1 ≤ Cb := by
      let y : Eucl d := EuclideanSpace.single ⟨0, h⟩ (1 / 4)
      have hy : ‖y‖ = 1 / 4 := by simp [y]
      have h1 := hb.chart y (by rw [hy])
      have h2 := (hb.comparable (liftE d y)).2
      rw [torusDist_liftE (by rw [hy]; norm_num), h1, hy] at h2
      nlinarith
    have h0 := (hb.comparable x).1
    exact le_trans (div_nonneg (sq_nonneg _) (by linarith)) h0

theorem chiW_le_one {d : ℕ} {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) {ℓ L : ℝ}
    (z : Torus d) : chiW d b ℓ L z ≤ 1 := by
  have hb0 := hb.b_nonneg z
  unfold chiW
  refine Real.rpow_le_one_of_one_le_of_nonpos ?_ ?_
  · have : 0 ≤ b z / (L * ℓ) ^ 2 := div_nonneg hb0 (sq_nonneg _)
    linarith
  · have : (0 : ℝ) ≤ ((d : ℝ) + 1) / 2 := by positivity
    linarith

theorem chiW_nonneg {d : ℕ} {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) (ℓ L : ℝ)
    (z : Torus d) : 0 ≤ chiW d b ℓ L z := by
  have hb0 := hb.b_nonneg z
  unfold chiW
  have : 0 ≤ b z / (L * ℓ) ^ 2 := div_nonneg hb0 (sq_nonneg _)
  exact Real.rpow_nonneg (by linarith) _

theorem nW_ge_one {d m : ℕ} {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) (ℓ L : ℝ)
    (X : Config d m) (i j : Fin m) (z : Torus d) : 1 ≤ nW b ℓ L X i j z := by
  unfold nW
  have : 0 ≤ ∑ k ∈ ((Finset.univ.erase i).erase j), chiW d b ℓ L (z - X k) :=
    Finset.sum_nonneg fun k _ => chiW_nonneg hb ℓ L _
  linarith

theorem nW_lower_count (d : ℕ) {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) :
    ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (X : Config d m) (i j : Fin m) (ℓ L : ℝ), 0 < ℓ → ℓ ≤ 1 / 4 →
      1 ≤ L → c * (1 + ((Finset.univ.erase i).filter fun k => torusDist (X i - X k) ≤ ℓ).card)
        ≤ nW b ℓ L X i j (X i) := by
  classical
  set M : ℝ := max Cb 0 with hM
  set c0 : ℝ := (1 + M) ^ (-(((d : ℝ) + 1) / 2)) with hc0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hc0pos : 0 < c0 := Real.rpow_pos_of_pos (by linarith) _
  have hc0le : c0 ≤ 1 := by
    rw [hc0]
    refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith) ?_
    have : (0 : ℝ) ≤ ((d : ℝ) + 1) / 2 := by positivity
    linarith
  refine ⟨c0 / 2, by positivity, fun m X i j ℓ L hℓ hℓ1 hL => ?_⟩
  set S := (Finset.univ.erase i).filter fun k => torusDist (X i - X k) ≤ ℓ with hS
  set S' := ((Finset.univ.erase i).erase j).filter fun k => torusDist (X i - X k) ≤ ℓ with hS'
  have hchi : ∀ k ∈ S', c0 ≤ chiW d b ℓ L (X i - X k) := by
    intro k hk
    have hkd : torusDist (X i - X k) ≤ ℓ := (Finset.mem_filter.mp hk).2
    have hb0 := hb.b_nonneg (X i - X k)
    have hbu : b (X i - X k) ≤ M * ℓ ^ 2 := by
      have h1 := (hb.comparable (X i - X k)).2
      have h2 : torusDist (X i - X k) ^ 2 ≤ ℓ ^ 2 :=
        pow_le_pow_left₀ (torusDist_nonneg' _) hkd 2
      calc b (X i - X k) ≤ Cb * torusDist (X i - X k) ^ 2 := h1
        _ ≤ M * torusDist (X i - X k) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        _ ≤ M * ℓ ^ 2 := mul_le_mul_of_nonneg_left h2 hM0
    have hq : b (X i - X k) / (L * ℓ) ^ 2 ≤ M := by
      have hLl : ℓ ^ 2 ≤ (L * ℓ) ^ 2 := by
        have : ℓ ≤ L * ℓ := by nlinarith
        exact pow_le_pow_left₀ hℓ.le this 2
      have hpos : 0 < (L * ℓ) ^ 2 := by positivity
      rw [div_le_iff₀ hpos]
      calc b (X i - X k) ≤ M * ℓ ^ 2 := hbu
        _ ≤ M * (L * ℓ) ^ 2 := mul_le_mul_of_nonneg_left hLl hM0
    have hq0 : 0 ≤ b (X i - X k) / (L * ℓ) ^ 2 := div_nonneg hb0 (sq_nonneg _)
    unfold chiW
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
      (by have : (0 : ℝ) ≤ ((d : ℝ) + 1) / 2 := by positivity
          linarith)
  have hsum : (S'.card : ℝ) * c0 ≤ ∑ k ∈ ((Finset.univ.erase i).erase j),
      chiW d b ℓ L (X i - X k) := by
    calc (S'.card : ℝ) * c0 = ∑ k ∈ S', c0 := by simp
      _ ≤ ∑ k ∈ S', chiW d b ℓ L (X i - X k) := Finset.sum_le_sum hchi
      _ ≤ ∑ k ∈ ((Finset.univ.erase i).erase j), chiW d b ℓ L (X i - X k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun k _ _ => chiW_nonneg hb ℓ L _
  have hcard : S.card ≤ S'.card + 1 := by
    have : S ⊆ insert j S' := by
      intro k hk
      rw [hS, Finset.mem_filter, Finset.mem_erase] at hk
      by_cases hkj : k = j
      · exact Finset.mem_insert.mpr (Or.inl hkj)
      · refine Finset.mem_insert_of_mem ?_
        rw [hS', Finset.mem_filter, Finset.mem_erase, Finset.mem_erase]
        exact ⟨⟨hkj, hk.1.1, hk.1.2⟩, hk.2⟩
    exact (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
  have hn1 := nW_ge_one hb ℓ L X i j (X i)
  have hnW : nW b ℓ L X i j (X i) = 1 + ∑ k ∈ ((Finset.univ.erase i).erase j),
      chiW d b ℓ L (X i - X k) := rfl
  have hcardR : (S.card : ℝ) ≤ S'.card + 1 := by exact_mod_cast hcard
  rw [hnW] at hn1 ⊢
  by_cases h0 : S.card = 0
  · rw [h0]; simp only [Nat.cast_zero, add_zero, mul_one]; linarith
  · have h1 : (1 : ℝ) ≤ S.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    nlinarith

def WeightBound (d : ℕ) (A : Torus d → ℝ) (A0 ℓ L : ℝ) : Prop :=
  IsSmoothTorus A ∧ (∀ x, 0 < A x) ∧
    (∀ y : Eucl d, ‖fderiv ℝ (fun z => A (liftE d z)) y‖ ≤ A0 * A (liftE d y) / (L * ℓ)) ∧
    (∀ y : Eucl d, ‖fderiv ℝ (fderiv ℝ (fun z => A (liftE d z))) y‖ ≤
      A0 * A (liftE d y) / (L * ℓ) ^ 2)

end

end UniformLSI.Lib.Mobile
