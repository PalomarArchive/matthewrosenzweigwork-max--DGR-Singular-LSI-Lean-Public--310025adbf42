module

public import Mathlib
public import UniformLSI.Lib.MobCurv.TermSum

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Matrix

namespace UniformLSI.Lib.MobCurv

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.Mobile UniformLSI.Lib.CondPI
  UniformLSI.Lib.Kernel

noncomputable section

theorem torusDist_le_dim {d : ℕ} (x : Torus d) : torusDist x ≤ Real.sqrt d * (1 / 2) := by
  refine torusDist_le_of_coord x (fun j => ?_) (by norm_num)
  have := AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := x j)
  simpa using this

theorem net_sum_bound (d : ℕ) (hd : 3 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ Cn : ℝ, 0 ≤ Cn ∧ ∀ (m : ℕ) (X : Config d m) (J' : Finset (Fin m)) (h : ℝ), 0 < h → h ≤ 1 →
      (∀ c ∈ J', ∀ c' ∈ J', c ≠ c' → h ≤ torusDist (X c - X c')) → ∀ c ∈ J',
      ∑ c' ∈ J'.erase c, torusDist (X c - X c') ^ (-((d : ℝ) - α)) ≤ Cn * h ^ (-(d : ℝ)) := by
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hτ0 : 0 < (d : ℝ) - α := by linarith
  have hτd : (d : ℝ) - α < d := by linarith
  obtain ⟨Cps, hCps, hps⟩ := ps_sum d hτ0 hτd
  obtain ⟨Cpk, hCpk1, hpk⟩ := pk_count d
  set R : ℝ := Real.sqrt d * (1 / 2) with hR
  have hR0 : 0 ≤ R := by positivity
  refine ⟨Cps * (Cpk ^ (α / (d : ℝ)) * (1 + R) ^ α), by positivity, ?_⟩
  intro m X J' h hh hh1 hsep c hc
  have hcardJ : (J'.card : ℝ) ≤ Cpk * (1 + R / h) ^ d :=
    hpk m X J' (X c) h R hh hR0 hsep (fun s _ => torusDist_le_dim _)
  have hcard : ((J'.erase c).card : ℝ) ≤ Cpk * (1 + R / h) ^ d :=
    le_trans (by exact_mod_cast Finset.card_erase_le) hcardJ
  have hN0 : 0 ≤ Cpk * (1 + R / h) ^ d := by positivity
  have h1 := hps m X (J'.erase c) (X c) h (Cpk * (1 + R / h) ^ d) hh hN0 hcard
    (fun s hs s' hs' hss => hsep s (Finset.mem_of_mem_erase hs) s' (Finset.mem_of_mem_erase hs') hss)
    (fun s hs => hsep c hc s (Finset.mem_of_mem_erase hs) (Finset.ne_of_mem_erase hs).symm)
  have e : ((d : ℝ) - ((d : ℝ) - α)) / d = α / d := by ring
  rw [e] at h1
  refine h1.trans ?_
  -- `N^{α/d} ≤ Cpk^{α/d} (1+R)^α h^{-α}`
  have hd0 : (0 : ℝ) < d := by linarith
  have h2 : (Cpk * (1 + R / h) ^ d) ^ (α / (d : ℝ)) = Cpk ^ (α / (d : ℝ)) * (1 + R / h) ^ α := by
    rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 2
    field_simp
  have h3 : (1 + R / h) ^ α ≤ ((1 + R) * h ^ (-(1 : ℝ))) ^ α := by
    apply Real.rpow_le_rpow (by positivity) _ hα0.le
    rw [Real.rpow_neg_one]
    have h1' : 1 ≤ h⁻¹ := by rw [one_le_inv₀ hh]; exact hh1
    calc 1 + R / h = 1 + R * h⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ h⁻¹ + R * h⁻¹ := by linarith
      _ = (1 + R) * h⁻¹ := by ring
  have h4 : ((1 + R) * h ^ (-(1 : ℝ))) ^ α = (1 + R) ^ α * h ^ (-α) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hh.le _), ← Real.rpow_mul hh.le]
    congr 2; ring
  have h5 : h ^ (-((d : ℝ) - α)) * h ^ (-α) = h ^ (-(d : ℝ)) := by
    rw [← Real.rpow_add hh]; congr 1; ring
  have hp1 : 0 ≤ Cpk ^ (α / (d : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hp2 : 0 ≤ h ^ (-((d : ℝ) - α)) := Real.rpow_nonneg hh.le _
  calc Cps * h ^ (-((d : ℝ) - α)) * (Cpk * (1 + R / h) ^ d) ^ (α / (d : ℝ))
      = Cps * h ^ (-((d : ℝ) - α)) * (Cpk ^ (α / (d : ℝ)) * (1 + R / h) ^ α) := by rw [h2]
    _ ≤ Cps * h ^ (-((d : ℝ) - α)) * (Cpk ^ (α / (d : ℝ)) * ((1 + R) ^ α * h ^ (-α))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hp1
        rw [← h4]; exact h3
    _ = Cps * (Cpk ^ (α / (d : ℝ)) * (1 + R) ^ α) * (h ^ (-((d : ℝ) - α)) * h ^ (-α)) := by ring
    _ = _ := by rw [h5]


theorem td_tri2 {d m : ℕ} (X : Config d m) (a b e : Fin m) :
    torusDist (X a - X e) ≤ torusDist (X a - X b) + torusDist (X b - X e) := by
  have h1 : X a - X e = (X a - X b) + (X b - X e) := by abel
  rw [h1]; exact torusDist_add_le _ _

theorem td_tri3 {d m : ℕ} (X : Config d m) (a b c e : Fin m) :
    torusDist (X a - X e) ≤ torusDist (X a - X b) + torusDist (X b - X c) + torusDist (X c - X e) := by
  have h1 : X a - X e = (X a - X b) + (X b - X c) + (X c - X e) := by abel
  rw [h1]
  have h2 := torusDist_add_le (X a - X b + (X b - X c)) (X c - X e)
  have h3 := torusDist_add_le (X a - X b) (X b - X c)
  linarith

theorem JJ_far (d : ℕ) (hd : 3 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ CJ : ℝ, 0 ≤ CJ ∧ ∀ (m : ℕ) (X : Config d m) (h : ℝ), 0 < h → h ≤ 1 →
      ∑ i ∈ Finset.univ.filter (fun i => mcNear X i < h),
        ∑ j ∈ (Finset.univ.filter (fun j => mcNear X j < h)).filter
            (fun j => 2 * h ≤ torusDist (X i - X j)), tt d α h X i j ≤
      CJ * h ^ (-(d : ℝ)) * ∑ i ∈ Finset.univ.filter (fun i => mcNear X i < h),
        ((Finset.univ.filter (fun i' => torusDist (X i - X i') < 2 * h)).card : ℝ) := by
  classical
  obtain ⟨Cn, hCn, hnet⟩ := net_sum_bound d hd hα0 hα1
  refine ⟨2 ^ ((d : ℝ) - α) * Cn, by positivity, ?_⟩
  intro m X h hh hh1
  set τ : ℝ := (d : ℝ) - α with hτ
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hτ0 : 0 ≤ τ := by rw [hτ]; linarith
  set J : Finset (Fin m) := Finset.univ.filter (fun i => mcNear X i < h) with hJ
  obtain ⟨J', hJ'J, hsep, hnear⟩ := exists_net X J hh
  choose! cl hclJ' hcl using hnear
  set n : Fin m → ℝ := fun c => ((J.filter (fun i => cl i = c)).card : ℝ) with hn
  set F : Fin m → Fin m → ℝ := fun c c' =>
    if c = c' then 0 else 2 ^ τ * torusDist (X c - X c') ^ (-τ) with hF
  have hF0 : ∀ c c', 0 ≤ F c c' := by
    intro c c'; simp only [hF]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (Real.rpow_nonneg (torusDist_nonneg _) _)
  have hFsym : ∀ c c', F c c' = F c' c := by
    intro c c'; simp only [hF]
    by_cases hcc : c = c'
    · subst hcc; rfl
    · simp only [hcc, Ne.symm hcc, ite_false, td_swap X c c']
  have hn0 : ∀ c, 0 ≤ n c := fun c => Nat.cast_nonneg _
  -- pointwise bound
  have hpt : ∀ i ∈ J, ∀ j ∈ J, 2 * h ≤ torusDist (X i - X j) → tt d α h X i j ≤ F (cl i) (cl j) := by
    intro i hi j hj hD
    have hci := hcl i hi
    have hcj := hcl j hj
    have hne : cl i ≠ cl j := by
      intro heq
      have h1 := td_tri2 X i (cl i) j
      have h2 : torusDist (X (cl i) - X j) = torusDist (X j - X (cl j)) := by
        rw [← heq, td_swap X (cl i) j]
      linarith
    have hDcc : h ≤ torusDist (X (cl i) - X (cl j)) := hsep _ (hclJ' i hi) _ (hclJ' j hj) hne
    have h4 := td_tri3 X (cl i) i j (cl j)
    have h6 : torusDist (X (cl i) - X i) < h := by rw [td_swap X (cl i) i]; exact hci
    have h7 : torusDist (X j - X (cl j)) < h := hcj
    have hhalf : torusDist (X (cl i) - X (cl j)) / 2 ≤ torusDist (X i - X j) := by linarith
    have hpos : 0 < torusDist (X (cl i) - X (cl j)) / 2 := by linarith
    simp only [tt, hF, hne, ite_false]
    rw [max_eq_left (by linarith : h ≤ torusDist (X i - X j))]
    calc torusDist (X i - X j) ^ (-τ) ≤ (torusDist (X (cl i) - X (cl j)) / 2) ^ (-τ) :=
          Real.rpow_le_rpow_of_nonpos hpos hhalf (by linarith)
      _ = 2 ^ τ * torusDist (X (cl i) - X (cl j)) ^ (-τ) := by
          rw [Real.div_rpow (torusDist_nonneg _) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            div_inv_eq_mul]; ring
  have hstep1 : ∑ i ∈ J, ∑ j ∈ J.filter (fun j => 2 * h ≤ torusDist (X i - X j)), tt d α h X i j ≤
      ∑ i ∈ J, ∑ j ∈ J, F (cl i) (cl j) := by
    refine Finset.sum_le_sum fun i hi => ?_
    calc _ ≤ ∑ j ∈ J.filter (fun j => 2 * h ≤ torusDist (X i - X j)), F (cl i) (cl j) :=
          Finset.sum_le_sum fun j hj => by
            simp only [Finset.mem_filter] at hj
            exact hpt i hi j hj.1 hj.2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun j _ _ => hF0 _ _
  have fib : ∀ φ : Fin m → ℝ, ∑ i ∈ J, φ (cl i) = ∑ c ∈ J', n c * φ c := by
    intro φ
    rw [← Finset.sum_fiberwise_of_maps_to (s := J) (t := J') (g := cl) hclJ']
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.sum_congr rfl (g := fun _ => φ c) (fun i hi => by
      simp only [Finset.mem_filter] at hi; rw [hi.2])]
    simp [hn]
  have hψ : ∀ c, ∑ j ∈ J, F c (cl j) = ∑ c' ∈ J', n c' * F c c' := fun c => fib (F c)
  have hstep2 : ∑ i ∈ J, ∑ j ∈ J, F (cl i) (cl j) = ∑ c ∈ J', ∑ c' ∈ J', n c * (n c' * F c c') := by
    have := fib (fun c => ∑ j ∈ J, F c (cl j))
    rw [this]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hψ c, Finset.mul_sum]
  have hstep3 : ∑ c ∈ J', ∑ c' ∈ J', n c * (n c' * F c c') ≤
      ∑ c ∈ J', n c ^ 2 * ∑ c' ∈ J', F c c' := by
    have h1 : ∑ c ∈ J', ∑ c' ∈ J', n c * (n c' * F c c') ≤
        ∑ c ∈ J', ∑ c' ∈ J', (n c ^ 2 / 2 * F c c' + n c' ^ 2 / 2 * F c c') := by
      refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun c' _ => ?_
      have := hF0 c c'
      nlinarith [sq_nonneg (n c - n c'), mul_nonneg this (sq_nonneg (n c - n c'))]
    refine h1.trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib]
    have h2 : ∑ c ∈ J', ∑ c' ∈ J', n c' ^ 2 / 2 * F c c' = ∑ c ∈ J', ∑ c' ∈ J', n c ^ 2 / 2 * F c c' := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
      rw [hFsym c' c]
    rw [h2, ← two_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    ring
  have hstep4 : ∀ c ∈ J', ∑ c' ∈ J', F c c' ≤ 2 ^ τ * (Cn * h ^ (-(d : ℝ))) := by
    intro c hc
    have h1 : ∑ c' ∈ J', F c c' = ∑ c' ∈ J'.erase c, F c c' := by
      rw [← Finset.add_sum_erase J' _ hc]
      simp [hF]
    rw [h1]
    have h2 : ∑ c' ∈ J'.erase c, F c c' = 2 ^ τ * ∑ c' ∈ J'.erase c, torusDist (X c - X c') ^ (-τ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c' hc' => ?_
      have hne := Finset.ne_of_mem_erase hc'
      simp only [hF, hne.symm, ite_false]
    rw [h2]
    exact mul_le_mul_of_nonneg_left (hnet m X J' h hh hh1 hsep c hc) (by positivity)
  set W : Fin m → ℝ := fun i =>
    ((Finset.univ.filter (fun i' => torusDist (X i - X i') < 2 * h)).card : ℝ) with hW
  have hstep5 : ∑ c ∈ J', n c ^ 2 ≤ ∑ i ∈ J, W i := by
    have h1 : ∑ c ∈ J', n c ^ 2 = ∑ i ∈ J, n (cl i) := by
      rw [fib n]; refine Finset.sum_congr rfl fun c _ => ?_; ring
    rw [h1]
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [hn, hW]
    have : (J.filter (fun i' => cl i' = cl i)) ⊆ Finset.univ.filter (fun i' => torusDist (X i - X i') < 2 * h) := by
      intro i' hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
      have h1 := td_tri2 X i (cl i) i'
      have h2 := hcl i hi
      have h3 := hcl i' hi'.1
      have h4 : torusDist (X (cl i) - X i') = torusDist (X i' - X (cl i')) := by
        rw [← hi'.2]; exact td_swap X (cl i') i'
      linarith
    exact_mod_cast Finset.card_le_card this
  calc _ ≤ ∑ i ∈ J, ∑ j ∈ J, F (cl i) (cl j) := hstep1
    _ = _ := hstep2
    _ ≤ ∑ c ∈ J', n c ^ 2 * ∑ c' ∈ J', F c c' := hstep3
    _ ≤ ∑ c ∈ J', n c ^ 2 * (2 ^ τ * (Cn * h ^ (-(d : ℝ)))) :=
        Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hstep4 c hc) (sq_nonneg _)
    _ = (∑ c ∈ J', n c ^ 2) * (2 ^ τ * (Cn * h ^ (-(d : ℝ)))) := by rw [Finset.sum_mul]
    _ ≤ (∑ i ∈ J, W i) * (2 ^ τ * (Cn * h ^ (-(d : ℝ)))) := by
        apply mul_le_mul_of_nonneg_right hstep5
        have : 0 ≤ h ^ (-(d : ℝ)) := Real.rpow_nonneg hh.le _
        positivity
    _ = _ := by ring

end
end UniformLSI.Lib.MobCurv
