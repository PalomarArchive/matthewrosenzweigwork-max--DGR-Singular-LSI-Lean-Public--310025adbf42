module

public import Mathlib
public import UniformLSI.Lib.Mobile.BlockCurv

/-!
# Existence of the chart quadratic `b`
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
open Matrix

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.PosSplit

noncomputable section

/-- A smooth cutoff equal to `1` for `|s| ≤ 1/4` and to `0` for `|s| ≥ 1/3`. -/
def chiCut (s : ℝ) : ℝ := 1 - Real.smoothTransition ((s ^ 2 - 1 / 16) / (1 / 9 - 1 / 16))

/-- The even profile equal to `s²` for `|s| ≤ 1/4` and to `1/4` for `|s| ≥ 1/3`. -/
def hprof (s : ℝ) : ℝ := s ^ 2 + (1 - chiCut s) * (1 / 4 - s ^ 2)

theorem contDiff_hprof : ContDiff ℝ ∞ hprof := by
  unfold hprof chiCut
  have h1 : ContDiff ℝ ∞ (fun s : ℝ => (s ^ 2 - 1 / 16) / (1 / 9 - 1 / 16)) :=
    ((contDiff_id.pow 2).sub contDiff_const).div_const _
  have h2 : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition ((s ^ 2 - 1 / 16) / (1 / 9 - 1 / 16))) :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp h1
  simp only [sub_sub_cancel]
  exact (contDiff_id.pow 2).add (h2.mul (contDiff_const.sub (contDiff_id.pow 2)))

theorem chiCut_one {s : ℝ} (h : |s| ≤ 1 / 4) : chiCut s = 1 := by
  unfold chiCut
  rw [Real.smoothTransition.zero_of_nonpos, sub_zero]
  have : s ^ 2 ≤ 1 / 16 := by
    have := sq_le_sq' (by linarith [abs_le.mp h]) (abs_le.mp h).2
    nlinarith [abs_le.mp h]
  rw [div_nonpos_iff]; exact Or.inr ⟨by linarith, by norm_num⟩

theorem chiCut_zero {s : ℝ} (h : 1 / 3 ≤ |s|) : chiCut s = 0 := by
  unfold chiCut
  rw [Real.smoothTransition.one_of_one_le, sub_self]
  have : 1 / 9 ≤ s ^ 2 := by
    have : (1 / 3 : ℝ) ^ 2 ≤ |s| ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
    rw [sq_abs] at this; linarith
  rw [le_div_iff₀ (by norm_num)]; linarith

theorem chiCut_bounds (s : ℝ) : 0 ≤ chiCut s ∧ chiCut s ≤ 1 := by
  unfold chiCut
  constructor
  · linarith [Real.smoothTransition.le_one ((s ^ 2 - 1 / 16) / (1 / 9 - 1 / 16))]
  · linarith [Real.smoothTransition.nonneg ((s ^ 2 - 1 / 16) / (1 / 9 - 1 / 16))]

theorem hprof_small {s : ℝ} (h : |s| ≤ 1 / 4) : hprof s = s ^ 2 := by
  unfold hprof; rw [chiCut_one h]; ring

theorem hprof_big {s : ℝ} (h : 1 / 3 ≤ |s|) : hprof s = 1 / 4 := by
  unfold hprof; rw [chiCut_zero h]; ring

theorem hprof_even (s : ℝ) : hprof (-s) = hprof s := by
  simp [hprof, chiCut]

theorem hprof_abs (s : ℝ) : hprof |s| = hprof s := by
  rcases abs_cases s with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, hprof_even]

theorem hprof_le_one_quarter {s : ℝ} (hs : |s| ≤ 1 / 2) : hprof s ≤ 1 / 4 := by
  have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hs]
  obtain ⟨h0, h1⟩ := chiCut_bounds s
  unfold hprof
  nlinarith

theorem sq_le_hprof {s : ℝ} (hs : |s| ≤ 1 / 2) : s ^ 2 ≤ hprof s := by
  have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hs]
  obtain ⟨h0, h1⟩ := chiCut_bounds s
  unfold hprof
  nlinarith

theorem hprof_le_four_sq {s : ℝ} (hs : |s| ≤ 1 / 2) : hprof s ≤ 4 * s ^ 2 := by
  by_cases h : |s| ≤ 1 / 4
  · rw [hprof_small h]; nlinarith [sq_nonneg s]
  · have h' : 1 / 4 < |s| := not_le.mp h
    have : (1 / 4 : ℝ) ^ 2 ≤ |s| ^ 2 := pow_le_pow_left₀ (by norm_num) h'.le 2
    rw [sq_abs] at this
    have := hprof_le_one_quarter hs
    nlinarith

theorem coe_int_circle (n : ℤ) : (((n : ℝ)) : UnitAddCircle) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨n, by simp⟩

/-- The 1-periodic profile on `ℝ`. -/
def kprof (t : ℝ) : ℝ := hprof ‖(t : UnitAddCircle)‖

theorem kprof_eq {t : ℝ} {n : ℤ} (h : |t - n| ≤ 2 / 3) : kprof t = hprof (t - n) := by
  have hc : ((t : ℝ) : UnitAddCircle) = ((t - n : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_sub, coe_int_circle, sub_zero]
  unfold kprof
  by_cases h1 : |t - n| ≤ 1 / 2
  · rw [hc, norm_coe_circle h1, hprof_abs]
  · have h1 := not_le.mp h1
    have hbig : 1 / 3 ≤ |t - n| := by linarith
    rw [hprof_big hbig]
    -- other lift
    rcases le_or_gt 0 (t - n) with hp | hp
    · have hc' : ((t : ℝ) : UnitAddCircle) = ((t - n - 1 : ℝ) : UnitAddCircle) := by
        rw [AddCircle.coe_sub, AddCircle.coe_sub, coe_int_circle, AddCircle.coe_period, sub_zero, sub_zero]
      have hb : |t - n - 1| ≤ 1 / 2 := by
        rw [abs_of_nonneg hp] at h1 h; rw [abs_le]; constructor <;> linarith
      rw [hc', norm_coe_circle hb]
      have : 1 / 3 ≤ |t - n - 1| := by
        rw [abs_of_nonneg hp] at h; rw [abs_of_nonpos (by linarith)]; linarith
      rw [hprof_big (by rw [abs_abs]; exact this)]
    · have hc' : ((t : ℝ) : UnitAddCircle) = ((t - n + 1 : ℝ) : UnitAddCircle) := by
        rw [AddCircle.coe_add, AddCircle.coe_sub, coe_int_circle, AddCircle.coe_period, sub_zero, add_zero]
      have hb : |t - n + 1| ≤ 1 / 2 := by
        rw [abs_of_neg hp] at h1 h; rw [abs_le]; constructor <;> linarith
      rw [hc', norm_coe_circle hb]
      have : 1 / 3 ≤ |t - n + 1| := by
        rw [abs_of_neg hp] at h; rw [abs_of_nonneg (by linarith)]; linarith
      rw [hprof_big (by rw [abs_abs]; exact this)]

theorem kprof_eventually (t0 : ℝ) : ∀ᶠ t in 𝓝 t0, kprof t = hprof (t - round t0) := by
  have h0 := abs_sub_round t0
  have hopen : IsOpen {t : ℝ | |t - round t0| < 2 / 3} :=
    isOpen_lt (by fun_prop) continuous_const
  have hmem : t0 ∈ {t : ℝ | |t - round t0| < 2 / 3} := by
    show |t0 - round t0| < 2 / 3
    linarith
  filter_upwards [hopen.mem_nhds hmem] with t ht
  exact kprof_eq (le_of_lt ht)

theorem contDiff_kprof : ContDiff ℝ ∞ kprof := by
  rw [contDiff_iff_contDiffAt]
  intro t0
  have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => hprof (t - round t0)) t0 :=
    (contDiff_hprof.comp (contDiff_id.sub contDiff_const)).contDiffAt
  exact h1.congr_of_eventuallyEq (kprof_eventually t0)

theorem kprof_eventuallyEq (t0 : ℝ) :
    kprof =ᶠ[𝓝 t0] fun t => hprof (t - round t0) := kprof_eventually t0

theorem deriv_kprof (t : ℝ) : deriv kprof t = deriv hprof (t - round t) := by
  rw [(kprof_eventuallyEq t).deriv_eq, deriv_comp_sub_const]

theorem deriv_deriv_kprof (t : ℝ) :
    deriv (deriv kprof) t = deriv (deriv hprof) (t - round t) := by
  have h1 : deriv kprof =ᶠ[𝓝 t] fun t' => deriv hprof (t' - round t) := by
    have := (kprof_eventuallyEq t).deriv
    refine this.trans (Filter.Eventually.of_forall fun t' => ?_)
    exact deriv_comp_sub_const _ _ _
  rw [h1.deriv_eq, deriv_comp_sub_const]

theorem hprof_deriv_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, |s| ≤ 1 / 2 →
    |deriv hprof s| ≤ M ∧ |deriv (deriv hprof) s| ≤ M := by
  have hd : ContDiff ℝ ∞ (deriv hprof) := (contDiff_infty_iff_deriv.mp contDiff_hprof).2
  have hdd : ContDiff ℝ ∞ (deriv (deriv hprof)) := (contDiff_infty_iff_deriv.mp hd).2
  have hK : IsCompact (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) := isCompact_Icc
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn (hd.continuous.continuousOn)
  obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn (hdd.continuous.continuousOn)
  refine ⟨max |M1| |M2|, by positivity, fun s hs => ?_⟩
  have hsI : s ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := abs_le.mp hs |> fun h => ⟨h.1, h.2⟩
  exact ⟨(hM1 s hsI).trans ((le_abs_self _).trans (le_max_left _ _)),
    (hM2 s hsI).trans ((le_abs_self _).trans (le_max_right _ _))⟩


theorem hprof_deriv_sq : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |s| ≤ 1 / 2 →
    (deriv hprof s) ^ 2 ≤ C * hprof s := by
  obtain ⟨M, hM0, hM⟩ := hprof_deriv_bound
  refine ⟨max 4 (64 * M ^ 2), by positivity, fun s hs => ?_⟩
  have hh := sq_le_hprof hs
  by_cases h : |s| < 1 / 8
  · have hev : hprof =ᶠ[𝓝 s] fun x => x ^ 2 := by
      have hopen : IsOpen {x : ℝ | |x| < 1 / 4} := isOpen_lt (by fun_prop) continuous_const
      filter_upwards [hopen.mem_nhds (show s ∈ {x : ℝ | |x| < 1 / 4} by
        show |s| < 1 / 4; linarith)] with x hx
      exact hprof_small (le_of_lt hx)
    rw [hev.deriv_eq]
    have : deriv (fun x : ℝ => x ^ 2) s = 2 * s := by simp
    rw [this]
    have h0 : 0 ≤ hprof s := le_trans (sq_nonneg s) hh
    calc (2 * s) ^ 2 = 4 * s ^ 2 := by ring
      _ ≤ 4 * hprof s := by linarith
      _ ≤ max 4 (64 * M ^ 2) * hprof s := mul_le_mul_of_nonneg_right (le_max_left _ _) h0
  · have h' : 1 / 8 ≤ |s| := not_lt.mp h
    have hs2 : 1 / 64 ≤ s ^ 2 := by
      have : (1 / 8 : ℝ) ^ 2 ≤ |s| ^ 2 := pow_le_pow_left₀ (by norm_num) h' 2
      rw [sq_abs] at this; linarith
    have hb := (hM s hs).1
    have h1 : (deriv hprof s) ^ 2 ≤ M ^ 2 := by
      have := abs_nonneg (deriv hprof s)
      nlinarith [sq_abs (deriv hprof s)]
    have h0 : 0 ≤ hprof s := le_trans (sq_nonneg s) hh
    calc (deriv hprof s) ^ 2 ≤ M ^ 2 := h1
      _ ≤ 64 * M ^ 2 * hprof s := by nlinarith [sq_nonneg M]
      _ ≤ max 4 (64 * M ^ 2) * hprof s := mul_le_mul_of_nonneg_right (le_max_right _ _) h0

theorem kprof_bounds : ∃ M C : ℝ, 0 ≤ M ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ kprof t ∧
    |deriv kprof t| ≤ M ∧ |deriv (deriv kprof) t| ≤ M ∧ (deriv kprof t) ^ 2 ≤ C * kprof t := by
  obtain ⟨M, hM0, hM⟩ := hprof_deriv_bound
  obtain ⟨C, hC0, hC⟩ := hprof_deriv_sq
  refine ⟨M, C, hM0, hC0, fun t => ?_⟩
  have hs := abs_sub_round t
  have hk : kprof t = hprof (t - round t) := (kprof_eventuallyEq t).self_of_nhds
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hk]; exact le_trans (sq_nonneg _) (sq_le_hprof hs)
  · rw [deriv_kprof]; exact (hM _ hs).1
  · rw [deriv_deriv_kprof]; exact (hM _ hs).2
  · rw [deriv_kprof, hk]; exact hC _ hs

/-- The chart quadratic on the torus. -/
def bQ (d : ℕ) (x : Torus d) : ℝ := ∑ j, hprof ‖x j‖

/-- Its lift to `ℝ^d`. -/
def BQ (d : ℕ) (z : Eucl d) : ℝ := ∑ j, kprof (z j)

theorem bQ_liftE (d : ℕ) (z : Eucl d) : bQ d (liftE d z) = BQ d z := rfl

theorem contDiff_BQ (d : ℕ) : ContDiff ℝ ∞ (BQ d) :=
  ContDiff.sum fun j _ => contDiff_kprof.comp (EuclideanSpace.proj j : Eucl d →L[ℝ] ℝ).contDiff

theorem hasFDerivAt_BQ (d : ℕ) (z : Eucl d) :
    HasFDerivAt (BQ d) (∑ j, (deriv kprof (z j)) • (EuclideanSpace.proj j : Eucl d →L[ℝ] ℝ)) z := by
  have : ∀ j ∈ Finset.univ, HasFDerivAt (fun z : Eucl d => kprof (z j))
      ((deriv kprof (z j)) • (EuclideanSpace.proj j : Eucl d →L[ℝ] ℝ)) z := by
    intro j _
    have h1 : HasDerivAt kprof (deriv kprof (z j)) (z j) :=
      ((contDiff_kprof.differentiable (by simp)) _).hasDerivAt
    have hf : HasFDerivAt (fun z : Eucl d => z j) (EuclideanSpace.proj j : Eucl d →L[ℝ] ℝ) z :=
      (EuclideanSpace.proj j : Eucl d →L[ℝ] ℝ).hasFDerivAt
    exact HasDerivAt.comp_hasFDerivAt (f := fun z : Eucl d => z j) (h₂ := kprof) z h1 hf
  exact HasFDerivAt.fun_sum this

theorem fderiv_BQ_apply (d : ℕ) (z u : Eucl d) :
    fderiv ℝ (BQ d) z u = ∑ j, deriv kprof (z j) * u j := by
  rw [(hasFDerivAt_BQ d z).fderiv]
  simp [_root_.sum_apply]

theorem fderiv_fderiv_BQ_apply (d : ℕ) (z h u : Eucl d) :
    fderiv ℝ (fderiv ℝ (BQ d)) z h u = ∑ j, deriv (deriv kprof) (z j) * h j * u j := by
  have hc2 : ContDiff ℝ 2 (BQ d) := (contDiff_BQ d).of_le (by simp)
  rw [← fderiv_apply_vec hc2]
  have e : (fun x => fderiv ℝ (BQ d) x u) = fun x => ∑ j, deriv kprof (x j) * u j :=
    funext fun x => fderiv_BQ_apply d x u
  rw [e]
  have : ∀ j ∈ Finset.univ, HasFDerivAt (fun x : Eucl d => deriv kprof (x j) * u j)
      ((deriv (deriv kprof) (z j) * u j) • (EuclideanSpace.proj j : Eucl d →L[ℝ] ℝ)) z := by
    intro j _
    have hd : ContDiff ℝ ∞ (deriv kprof) := (contDiff_infty_iff_deriv.mp contDiff_kprof).2
    have h1 : HasDerivAt (deriv kprof) (deriv (deriv kprof) (z j)) (z j) :=
      ((hd.differentiable (by simp)) _).hasDerivAt
    have hf : HasFDerivAt (fun z : Eucl d => z j) (EuclideanSpace.proj j : Eucl d →L[ℝ] ℝ) z :=
      (EuclideanSpace.proj j : Eucl d →L[ℝ] ℝ).hasFDerivAt
    have h2 := (HasDerivAt.comp_hasFDerivAt (f := fun z : Eucl d => z j) (h₂ := deriv kprof) z h1 hf).mul_const (u j)
    refine h2.congr_fderiv ?_
    rw [smul_smul, mul_comm]
  rw [(HasFDerivAt.fun_sum this).fderiv]
  simp [_root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem norm_proj_le {d : ℕ} (j : Fin d) : ‖(EuclideanSpace.proj j : Eucl d →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  have := PiLp.norm_apply_le w j
  simpa using this

theorem exists_chartQuad (d : ℕ) : ∃ Cb : ℝ, 1 ≤ Cb ∧ ∃ b : Torus d → ℝ, ChartQuad d b Cb := by
  obtain ⟨M, C, hM0, hC0, hk⟩ := kprof_bounds
  set Cb : ℝ := 5 + Real.sqrt ((d : ℝ) * C) + d * M with hCb
  have hCb1 : 4 ≤ Cb := by
    have : 0 ≤ Real.sqrt ((d : ℝ) * C) := Real.sqrt_nonneg _
    have : 0 ≤ (d : ℝ) * M := by positivity
    linarith
  have hnorm_half : ∀ (x : Torus d) (j : Fin d), ‖x j‖ ≤ 1 / 2 := by
    intro x j
    have := AddCircle.norm_le_half_period (x := x j) (p := (1 : ℝ)) (by norm_num)
    rw [abs_one] at this
    linarith
  refine ⟨Cb, by linarith, bQ d, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- smooth
    have : (bQ d ∘ liftTorus) = fun y : Fin d → ℝ => ∑ j, kprof (y j) := rfl
    unfold IsSmoothTorus
    rw [this]
    exact ContDiff.sum fun j _ => contDiff_kprof.comp (contDiff_apply ℝ (fun _ : Fin d => ℝ) j)
  · -- comparable
    intro x
    have hsq : torusDist x ^ 2 = ∑ j, ‖x j‖ ^ 2 := by
      unfold torusDist
      rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ => by positivity)]
    have hlo : ∑ j, ‖x j‖ ^ 2 ≤ bQ d x :=
      Finset.sum_le_sum fun j _ => sq_le_hprof (by
        rw [abs_of_nonneg (norm_nonneg _)]; exact hnorm_half x j)
    have hhi : bQ d x ≤ 4 * ∑ j, ‖x j‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hprof_le_four_sq (by
        rw [abs_of_nonneg (norm_nonneg _)]; exact hnorm_half x j)
    have h0 : 0 ≤ torusDist x ^ 2 := sq_nonneg _
    constructor
    · rw [div_le_iff₀ (by linarith)]
      rw [hsq] at h0 ⊢
      nlinarith
    · rw [hsq]; nlinarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖x j‖)]
  · -- chart
    intro y hy
    have hyj : ∀ j, |y j| ≤ 1 / 4 := fun j => by
      have := PiLp.norm_apply_le y j
      rw [Real.norm_eq_abs] at this; linarith
    rw [bQ_liftE]
    unfold BQ
    have : ∀ j, kprof (y j) = (y j) ^ 2 := fun j => by
      have h1 : ‖(((y j : ℝ)) : UnitAddCircle)‖ = |y j| := norm_coe_circle (by linarith [hyj j])
      unfold kprof
      rw [h1, hprof_small (by rw [abs_abs]; exact hyj j)]
      exact sq_abs _
    simp only [this]
    exact sum_sq_eq_norm_sq y
  · -- grad
    intro y
    have e : (fun z : Eucl d => bQ d (liftE d z)) = BQ d := rfl
    rw [e, (hasFDerivAt_BQ d y).fderiv]
    have h1 : ‖∑ j, (deriv kprof (y j)) • (EuclideanSpace.proj j : Eucl d →L[ℝ] ℝ)‖ ≤
        ∑ j, |deriv kprof (y j)| := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      calc |deriv kprof (y j)| * ‖(EuclideanSpace.proj j : Eucl d →L[ℝ] ℝ)‖
          ≤ |deriv kprof (y j)| * 1 := mul_le_mul_of_nonneg_left (norm_proj_le j) (abs_nonneg _)
        _ = _ := mul_one _
    have hB : 0 ≤ BQ d y := Finset.sum_nonneg fun j _ => (hk (y j)).1
    have h2 : (∑ j, |deriv kprof (y j)|) ^ 2 ≤ (d : ℝ) * C * BQ d y := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
        (f := fun j => |deriv kprof (y j)|)
      calc (∑ j, |deriv kprof (y j)|) ^ 2 ≤ (Finset.univ : Finset (Fin d)).card *
            ∑ j, |deriv kprof (y j)| ^ 2 := this
        _ ≤ (d : ℝ) * ∑ j, C * kprof (y j) := by
          simp only [Finset.card_univ, Fintype.card_fin]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
          rw [sq_abs]; exact (hk (y j)).2.2.2
        _ = (d : ℝ) * C * BQ d y := by
          rw [← Finset.mul_sum]; unfold BQ; ring
    have h3 : ∑ j, |deriv kprof (y j)| ≤ Real.sqrt ((d : ℝ) * C) * Real.sqrt (BQ d y) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le h2
    calc _ ≤ _ := h1
      _ ≤ _ := h3
      _ ≤ Cb * Real.sqrt (BQ d y) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        have : 0 ≤ (d : ℝ) * M := by positivity
        linarith
  · -- hess
    intro y
    have e : (fun z : Eucl d => bQ d (liftE d z)) = BQ d := rfl
    rw [e]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    have hb : ‖fderiv ℝ (fderiv ℝ (BQ d)) y h‖ ≤ (d : ℝ) * M * ‖h‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      rw [fderiv_fderiv_BQ_apply, Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j, |deriv (deriv kprof) (y j) * h j * u j|
          ≤ ∑ _j : Fin d, M * ‖h‖ * ‖u‖ := Finset.sum_le_sum fun j _ => by
            rw [abs_mul, abs_mul]
            have h1 : |h j| ≤ ‖h‖ := by
              have := PiLp.norm_apply_le h j; rwa [Real.norm_eq_abs] at this
            have h2 : |u j| ≤ ‖u‖ := by
              have := PiLp.norm_apply_le u j; rwa [Real.norm_eq_abs] at this
            have := (hk (y j)).2.2.1
            exact mul_le_mul (mul_le_mul this h1 (abs_nonneg _) hM0) h2 (abs_nonneg _)
              (by positivity)
        _ = (d : ℝ) * M * ‖h‖ * ‖u‖ := by simp; ring
    calc ‖fderiv ℝ (fderiv ℝ (BQ d)) y h‖ ≤ (d : ℝ) * M * ‖h‖ := hb
      _ ≤ Cb * ‖h‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have : 0 ≤ Real.sqrt ((d : ℝ) * C) := Real.sqrt_nonneg _
        linarith

end

end UniformLSI.Lib.Mobile
