import RieszPoincare.Providers.EuclidPosCore.LogChain

/-!
# `LogDensityStep`

Source: `pr:macroeu#anchored-ball-poincare` and `#log-density-fixed-point` (L2838–L2857).

Route (deviation, recorded): balls are replaced by the centred cubes `[−m,m]^d` (the audited cube
Poincaré inequality), the anchored inequality is used in the double-integral form
`|E| ∫_Q f² ≤ 2 ∬_{Q×E} (f(x)−f(y))² + 2 |Q| |E| sup_E f²`, and weak `H¹` compactness is replaced
by Fatou (positivity of `ρ` and `log ρ ∈ L²_loc`) plus dominated convergence (weak gradient of
`log ρ`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.EuclidPosCore

open RieszPoincare.EuclidStationary RieszPoincare.Providers.CubePoincare

variable {d : ℕ}

/-- The centred cube `[−m, m]^d`. -/
noncomputable def ccube (d : ℕ) (m : ℝ) : Set (OneParticle d) :=
  cube (WithLp.toLp 2 (fun _ : Fin d => -m)) (2 * m)

lemma mem_ccube {m : ℝ} {x : OneParticle d} : x ∈ ccube d m ↔ ∀ i, |x i| ≤ m := by
  simp only [ccube, cube, mem_ofPred_eq, mem_Icc, abs_le]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma measurableSet_ccube (m : ℝ) : MeasurableSet (ccube d m) := measurableSet_cube _ _

lemma norm_le_of_mem_ccube (hd : 1 ≤ d) {m : ℝ} (hm : 0 ≤ m) {x : OneParticle d}
    (hx : x ∈ ccube d m) : ‖x‖ ≤ d * m := by
  rw [mem_ccube] at hx
  rw [EuclideanSpace.norm_eq]
  have hs : ∑ i, ‖x i‖ ^ 2 ≤ (d * m) ^ 2 := by
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, m ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
      _ = d * m ^ 2 := by simp
      _ ≤ (d * m) ^ 2 := by
          have : (1 : ℝ) ≤ d := by exact_mod_cast hd
          nlinarith [sq_nonneg m]
  calc √(∑ i, ‖x i‖ ^ 2) ≤ √((d * m) ^ 2) := Real.sqrt_le_sqrt hs
    _ = d * m := Real.sqrt_sq (by positivity)

lemma ball_subset_ccube {m : ℝ} : ball (0 : OneParticle d) m ⊆ ccube d m := by
  intro x hx
  rw [mem_ccube]
  intro i
  rw [mem_ball_zero_iff] at hx
  have := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs] at this
  linarith

lemma ccube_mono {m m' : ℝ} (h : m ≤ m') : ccube d m ⊆ ccube d m' := by
  intro x hx
  rw [mem_ccube] at hx ⊢
  exact fun i => (hx i).trans h

lemma volume_ccube_lt_top (m : ℝ) : volume (ccube d m) < ⊤ :=
  (isCompact_cube _ _).measure_lt_top

lemma ccube_nbhd (hd : 1 ≤ d) {m : ℝ} (hm : 0 ≤ m) :
    ∀ x ∈ ccube d m, ∀ t, dist x t < 1 → t ∈ ball (0 : OneParticle d) (d * m + 1) := by
  intro x hx t ht
  rw [mem_ball_zero_iff]
  have h1 := norm_le_of_mem_ccube hd hm hx
  have h2 := norm_le_norm_add_norm_sub' t x
  rw [dist_eq_norm, norm_sub_rev] at ht
  linarith

/-- Local integrability from integrability on all centred balls. -/
lemma locallyIntegrable_of_ball {E : Type*} [NormedAddCommGroup E] {f : OneParticle d → E}
    (h : ∀ R : ℝ, IntegrableOn f (ball 0 R)) : LocallyIntegrable f volume := by
  intro x
  exact ⟨ball 0 (‖x‖ + 1), isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith),
    h _⟩

/-- `IntegrableOn` from a finite lower integral of the square on a finite-measure set. -/
lemma integrableOn_of_sq {f : OneParticle d → ℝ} {S : Set (OneParticle d)}
    (hf : AEStronglyMeasurable f volume) (hS : volume S < ⊤)
    (h2 : ∫⁻ x in S, ENNReal.ofReal (f x ^ 2) < ⊤) : IntegrableOn f S := by
  refine ⟨hf.restrict, ?_⟩
  unfold HasFiniteIntegral
  calc ∫⁻ x in S, ‖f x‖ₑ ≤ ∫⁻ x in S, (1 + ENNReal.ofReal (f x ^ 2)) := by
        refine lintegral_mono fun x => ?_
        rw [Real.enorm_eq_ofReal_abs]
        refine (ENNReal.ofReal_le_ofReal (show |f x| ≤ 1 + f x ^ 2 by
          nlinarith [sq_abs (f x), abs_nonneg (f x)])).trans ?_
        rw [ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one]
    _ = volume S + ∫⁻ x in S, ENNReal.ofReal (f x ^ 2) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨hS, h2⟩

lemma abs_log_add_le' {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    |Real.log (a + ε)| ≤ |Real.log a| + a := by
  have hA : 0 < a + ε := by linarith
  rcases le_or_gt 0 (Real.log (a + ε)) with h | h
  · rw [abs_of_nonneg h]
    have := Real.log_le_sub_one_of_pos hA
    have := abs_nonneg (Real.log a)
    linarith
  · rw [abs_of_neg h]
    have hle : Real.log a ≤ Real.log (a + ε) := Real.log_le_log ha (by linarith)
    have := neg_abs_le (Real.log a)
    linarith

theorem logDensityStep : LogDensityStep := by
  intro d hd ρ G hρm hρ0 hρi hL2 hpos hGm hGL2 hweak
  -- integrability facts
  have hG2i : ∀ R : ℝ, IntegrableOn (fun x => ‖G x‖ ^ 2) (ball (0 : OneParticle d) R) := by
    intro R
    refine ⟨(hGm.norm.pow 2).restrict, ?_⟩
    unfold HasFiniteIntegral
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) (hGL2 R)
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
  have hG2 : LocallyIntegrable (fun x => ‖G x‖ ^ 2) volume := locallyIntegrable_of_ball hG2i
  have hρ2 : Integrable fun x => ρ x ^ 2 :=
    integrable_of_abs_le (hρm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => le_of_eq (abs_of_nonneg (sq_nonneg _))) hL2
  have hG1 : LocallyIntegrable (fun x => ‖G x‖) volume :=
    (hG2.add (locallyIntegrable_const (1 : ℝ))).mono hGm.norm (ae_of_all _ fun x => by
      simp only [Real.norm_eq_abs, abs_norm, Pi.add_apply]
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖G x‖ ^ 2 + 1)]
      nlinarith [norm_nonneg (G x)])
  have hk : ∀ w : OneParticle d, LocallyIntegrable (fun x => ρ x * ⟪G x, w⟫) volume := by
    intro w
    have hb : LocallyIntegrable (fun x => ‖w‖ * (ρ x ^ 2 + ‖G x‖ ^ 2)) volume :=
      (hρ2.locallyIntegrable.add hG2).smul ‖w‖
    refine hb.mono (hρm.aestronglyMeasurable.mul (hGm.inner aestronglyMeasurable_const))
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖w‖ * (ρ x ^ 2 + ‖G x‖ ^ 2)), abs_mul,
      abs_of_nonneg (hρ0 x)]
    have h1 := abs_real_inner_le_norm (G x) w
    calc ρ x * |⟪G x, w⟫| ≤ ρ x * (‖G x‖ * ‖w‖) := mul_le_mul_of_nonneg_left h1 (hρ0 x)
      _ ≤ ‖w‖ * (ρ x ^ 2 + ‖G x‖ ^ 2) := by
          have := norm_nonneg w
          nlinarith [sq_nonneg (ρ x - ‖G x‖), hρ0 x, norm_nonneg (G x)]
  have hkm : ∀ w : OneParticle d, AEStronglyMeasurable (fun x => ρ x * ⟪G x, w⟫) volume :=
    fun w => hρm.aestronglyMeasurable.mul (hGm.inner aestronglyMeasurable_const)
  -- the regularised logarithms
  set εk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hεk
  have hεpos : ∀ k, 0 < εk k := fun k => by positivity
  have hε1 : ∀ k, εk k ≤ 1 := fun k => by
    simp only [εk]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  set f : ℕ → OneParticle d → ℝ := fun k x => Real.log (ρ x + εk k) with hf
  have hfweak : ∀ k, ∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ w : OneParticle d,
      ∫ x, fderiv ℝ ψ x w * f k x = -∫ x, ψ x * (ρ x * ⟪G x, w⟫ / (ρ x + εk k)) :=
    fun k ψ hψ hψs w => weak_log_add hρm hρ0 hρi (hkm w) (hk w) w
      (fun ψ hψ hψs => hweak ψ hψ hψs w) (hεpos k) (hε1 k) ψ hψ hψs
  set H : ℕ → OneParticle d → OneParticle d :=
    fun k x => (ρ x / (ρ x + εk k)) • G x with hH
  have hcoef : ∀ k x, 0 ≤ ρ x / (ρ x + εk k) ∧ ρ x / (ρ x + εk k) ≤ 1 := by
    intro k x
    have h1 : 0 < ρ x + εk k := by linarith [hρ0 x, hεpos k]
    refine ⟨div_nonneg (hρ0 x) h1.le, ?_⟩
    rw [div_le_one h1]; linarith [hεpos k]
  have hHle : ∀ k x, ‖H k x‖ ≤ ‖G x‖ := by
    intro k x
    simp only [H, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hcoef k x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hcoef k x).2
  have hHm : ∀ k, AEStronglyMeasurable (H k) volume := fun k =>
    ((hρm.div (hρm.add_const _)).aestronglyMeasurable).smul hGm
  have hH2 : ∀ k, LocallyIntegrable (fun x => ‖H k x‖ ^ 2) volume := fun k =>
    hG2.mono ((hHm k).norm.pow 2) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hHle k x) 2)
  have hfweakH : ∀ k, ∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ w : OneParticle d, ∫ x, fderiv ℝ ψ x w * f k x = -∫ x, ψ x * ⟪H k x, w⟫ := by
    intro k ψ hψ hψs w
    rw [hfweak k ψ hψ hψs w]
    congr 2; ext x
    simp only [H, real_inner_smul_left]
    ring
  have hfl : ∀ k, LocallyIntegrable (f k) volume := fun k =>
    locallyIntegrable_log_add hρm hρ0 hρi (hεpos k) (hε1 k)
  have hfm : ∀ k, Measurable (f k) := fun k => (hρm.add_const _).log
  -- a set of positive measure where `ρ` is bounded above and below
  set E : ℕ → Set (OneParticle d) := fun j =>
    {x | 1 / ((j : ℝ) + 1) ≤ ρ x ∧ ρ x ≤ (j : ℝ) + 1} ∩ ccube d ((j : ℝ) + 1) with hE
  have hEm : ∀ j, MeasurableSet (E j) := fun j =>
    ((measurableSet_le measurable_const hρm).inter (measurableSet_le hρm measurable_const)).inter
      (measurableSet_ccube _)
  obtain ⟨j, hj⟩ : ∃ j, volume (E j) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hsub : {x | 0 < ρ x} ⊆ ⋃ j, E j := by
      intro x hx
      rw [mem_ofPred_eq] at hx
      set j := ⌈1 / ρ x + ρ x + ‖x‖⌉₊
      have hj : 1 / ρ x + ρ x + ‖x‖ ≤ (j : ℝ) := Nat.le_ceil _
      have h1 : 0 < 1 / ρ x := by positivity
      refine mem_iUnion.2 ⟨j, ⟨?_, ?_⟩, ?_⟩
      · rw [div_le_iff₀ (by positivity)]
        have : 1 / ρ x ≤ (j : ℝ) + 1 := by linarith [norm_nonneg x]
        rw [div_le_iff₀ hx] at this
        linarith
      · linarith [norm_nonneg x]
      · exact ball_subset_ccube (by rw [mem_ball_zero_iff]; linarith)
    have hnull : volume {x | 0 < ρ x} = 0 :=
      measure_mono_null hsub (measure_iUnion_null hcon)
    have hae : ρ =ᵐ[volume] 0 := by
      rw [EventuallyEq, ae_iff]
      refine measure_mono_null (fun x hx => ?_) hnull
      rw [mem_ofPred_eq] at hx ⊢
      exact lt_of_le_of_ne (hρ0 x) (Ne.symm hx)
    rw [integral_congr_ae hae] at hpos
    simp at hpos
  set m₀ : ℝ := (j : ℝ) + 1 with hm₀
  have hm₀1 : 1 ≤ m₀ := by simp only [m₀]; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  set M : ℝ := Real.log (m₀ + 1) + Real.log m₀ with hM
  have hEbd : ∀ k, ∀ x ∈ E j, f k x ^ 2 ≤ M ^ 2 := by
    intro k x hx
    obtain ⟨⟨hlo, hhi⟩, -⟩ := hx
    have hlo' : 1 / m₀ ≤ ρ x + εk k := by linarith [hεpos k]
    have hhi' : ρ x + εk k ≤ m₀ + 1 := by linarith [hε1 k]
    have hp : 0 < 1 / m₀ := by positivity
    have h1 : Real.log (1 / m₀) ≤ f k x := Real.log_le_log hp hlo'
    have h2 : f k x ≤ Real.log (m₀ + 1) := Real.log_le_log (by linarith) hhi'
    rw [one_div, Real.log_inv] at h1
    have h3 : 0 ≤ Real.log m₀ := Real.log_nonneg hm₀1
    have h4 : 0 ≤ Real.log (m₀ + 1) := Real.log_nonneg (by linarith)
    have : |f k x| ≤ M := abs_le.2 ⟨by linarith, by linarith⟩
    calc f k x ^ 2 = |f k x| ^ 2 := (sq_abs _).symm
      _ ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
  -- uniform bound on cubes containing `E`
  have hbound : ∀ m : ℝ, m₀ ≤ m → ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ k,
      ∫⁻ x in ccube d m, ENNReal.ofReal (f k x ^ 2) ≤ A := by
    intro m hm
    have hm0 : 0 < m := by linarith
    set Q := ccube d m
    have hQm : MeasurableSet Q := measurableSet_ccube m
    have hEQ : E j ⊆ Q := fun x hx => ccube_mono hm hx.2
    have hEf : volume (E j) ≠ ⊤ := (measure_mono hEQ).trans_lt (volume_ccube_lt_top m) |>.ne
    set C := ENNReal.ofReal (2 * (2 * m) ^ d * (2 * m) ^ 2) *
      ∫⁻ t in ball (0 : OneParticle d) (d * m + 1), ENNReal.ofReal (‖G t‖ ^ 2)
    have hC : C < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hGL2 _)
    set A := (2 * C + ENNReal.ofReal (2 * M ^ 2) * (volume Q * volume (E j))) / volume (E j)
    refine ⟨A, ENNReal.div_lt_top (by
      refine (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) hC, ?_⟩).ne
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (volume_ccube_lt_top m) hEf.lt_top)) hj, fun k => ?_⟩
    -- the cube Poincaré inequality for `f k`
    have hP := cube_double_le (hfl k) (hHm k) (hH2 k) (hfweakH k)
      (WithLp.toLp 2 (fun _ : Fin d => -m)) (by positivity : (0 : ℝ) < 2 * m)
      (ball 0 (d * m + 1)) measurableSet_ball (ccube_nbhd hd hm0.le)
    have hP' : ∫⁻ p in Q ×ˢ Q, ENNReal.ofReal ((f k p.1 - f k p.2) ^ 2) ≤ C := by
      refine hP.trans (mul_le_mul' le_rfl (lintegral_mono fun t => ?_))
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hHle k t) 2)
    rw [ENNReal.le_div_iff_mul_le (Or.inl hj) (Or.inl hEf)]
    have hmeas1 : Measurable fun p : OneParticle d × OneParticle d =>
        ENNReal.ofReal (f k p.1 ^ 2) :=
      ENNReal.measurable_ofReal.comp (((hfm k).comp measurable_fst).pow_const 2)
    have hprod : ∫⁻ p in Q ×ˢ E j, ENNReal.ofReal (f k p.1 ^ 2) ∂(volume.prod volume) =
        (∫⁻ x in Q, ENNReal.ofReal (f k x ^ 2)) * volume (E j) := by
      rw [setLIntegral_prod _ hmeas1.aemeasurable]
      simp only [setLIntegral_const]
      rw [lintegral_mul_const' _ _ hEf]
    rw [← hprod]
    have hpt : ∀ p ∈ Q ×ˢ E j, ENNReal.ofReal (f k p.1 ^ 2) ≤
        2 * ENNReal.ofReal ((f k p.1 - f k p.2) ^ 2) + ENNReal.ofReal (2 * M ^ 2) := by
      intro p hp
      have hb := hEbd k p.2 hp.2
      have : f k p.1 ^ 2 ≤ 2 * (f k p.1 - f k p.2) ^ 2 + 2 * M ^ 2 := by
        nlinarith [sq_nonneg (f k p.1 - 2 * f k p.2)]
      refine (ENNReal.ofReal_le_ofReal this).trans ?_
      refine (ENNReal.ofReal_add_le).trans ?_
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    have hmeas2 : Measurable fun p : OneParticle d × OneParticle d =>
        ENNReal.ofReal ((f k p.1 - f k p.2) ^ 2) :=
      ENNReal.measurable_ofReal.comp
        ((((hfm k).comp measurable_fst).sub ((hfm k).comp measurable_snd)).pow_const 2)
    calc ∫⁻ p in Q ×ˢ E j, ENNReal.ofReal (f k p.1 ^ 2) ∂(volume.prod volume)
        ≤ ∫⁻ p in Q ×ˢ E j, (2 * ENNReal.ofReal ((f k p.1 - f k p.2) ^ 2) +
            ENNReal.ofReal (2 * M ^ 2)) ∂(volume.prod volume) :=
          lintegral_mono_ae ((ae_restrict_iff' (hQm.prod (hEm j))).2 (ae_of_all _ hpt))
      _ = 2 * ∫⁻ p in Q ×ˢ E j, ENNReal.ofReal ((f k p.1 - f k p.2) ^ 2)
            ∂(volume.prod volume) +
            ENNReal.ofReal (2 * M ^ 2) * (volume Q * volume (E j)) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hmeas2,
            setLIntegral_const, Measure.prod_prod, mul_comm (ENNReal.ofReal _)]
      _ ≤ 2 * C + ENNReal.ofReal (2 * M ^ 2) * (volume Q * volume (E j)) := by
          refine add_le_add (mul_le_mul' le_rfl ?_) le_rfl
          refine le_trans (lintegral_mono_set (prod_mono le_rfl hEQ)) ?_
          rw [← Measure.volume_eq_prod]
          exact hP'
  -- Fatou in `k`
  have hεt : Tendsto εk atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_pos : ∀ x, 0 < ρ x → Tendsto (fun k => ENNReal.ofReal (f k x ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (Real.log (ρ x) ^ 2))) := by
    intro x hx
    have h1 : Tendsto (fun k => ρ x + εk k) atTop (𝓝 (ρ x)) := by
      simpa using tendsto_const_nhds.add hεt
    have h2 : Tendsto (fun k => f k x) atTop (𝓝 (Real.log (ρ x))) :=
      (Real.continuousAt_log hx.ne').tendsto.comp h1
    exact (ENNReal.continuous_ofReal.tendsto _).comp (h2.pow 2)
  have hlim_zero : ∀ x, ρ x = 0 → Tendsto (fun k => ENNReal.ofReal (f k x ^ 2)) atTop (𝓝 ⊤) := by
    intro x hx
    have h1 : Tendsto (fun k => f k x) atTop atBot := by
      simp only [f, hx, zero_add]
      exact Real.tendsto_log_nhdsGT_zero.comp
        (tendsto_nhdsWithin_iff.2 ⟨hεt, Eventually.of_forall hεpos⟩)
    have h2 : Tendsto (fun k => f k x ^ 2) atTop atTop := by
      have := (tendsto_pow_atTop (two_ne_zero : (2 : ℕ) ≠ 0)).comp
        (tendsto_neg_atBot_atTop.comp h1)
      refine this.congr fun k => ?_
      simp [neg_sq]
    exact ENNReal.tendsto_ofReal_atTop.comp h2
  set Z : Set (OneParticle d) := {x | ρ x = 0} with hZ
  have hZm : MeasurableSet Z := hρm (measurableSet_singleton 0)
  have hfatou : ∀ m : ℝ, m₀ ≤ m → volume (ccube d m ∩ Z) = 0 ∧
      ∫⁻ x in ccube d m, ENNReal.ofReal (Real.log (ρ x) ^ 2) < ⊤ := by
    intro m hm
    obtain ⟨A, hA, hAk⟩ := hbound m hm
    set F : OneParticle d → ℝ≥0∞ := fun x => liminf (fun k => ENNReal.ofReal (f k x ^ 2)) atTop
    have hF : ∫⁻ x in ccube d m, F x ≤ A :=
      (lintegral_liminf_le' fun k =>
        (ENNReal.measurable_ofReal.comp ((hfm k).pow_const 2)).aemeasurable).trans
        (liminf_le_of_frequently_le' (Frequently.of_forall hAk))
    have hFpos : ∀ x, 0 < ρ x → F x = ENNReal.ofReal (Real.log (ρ x) ^ 2) := fun x hx =>
      (hlim_pos x hx).liminf_eq
    have hFzero : ∀ x, ρ x = 0 → F x = ⊤ := fun x hx => (hlim_zero x hx).liminf_eq
    constructor
    · by_contra hne
      have htop : (⊤ : ℝ≥0∞) ≤ A := by
        calc (⊤ : ℝ≥0∞) = ∫⁻ x in ccube d m, Z.indicator (fun _ => (⊤ : ℝ≥0∞)) x := by
              rw [lintegral_indicator_const hZm, Measure.restrict_apply hZm, inter_comm,
                ENNReal.top_mul hne]
          _ ≤ ∫⁻ x in ccube d m, F x := lintegral_mono fun x => by
              by_cases hx : x ∈ Z
              · rw [indicator_of_mem hx, hFzero x hx]
              · rw [indicator_of_notMem hx]; exact zero_le
          _ ≤ A := hF
      exact hA.ne (top_le_iff.1 htop)
    · refine lt_of_le_of_lt (lintegral_mono fun x => ?_) (hF.trans_lt hA)
      rcases (hρ0 x).lt_or_eq with hx | hx
      · rw [hFpos x hx]
      · rw [hFzero x hx.symm]; exact le_top
  have hposae : ∀ᵐ x ∂volume, 0 < ρ x := by
    rw [ae_iff]
    have hsub : {x | ¬ 0 < ρ x} ⊆ ⋃ n : ℕ, (ccube d (m₀ + n) ∩ Z) := by
      intro x hx
      rw [mem_ofPred_eq, not_lt] at hx
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      refine mem_iUnion.2 ⟨n, ball_subset_ccube ?_, le_antisymm hx (hρ0 x)⟩
      rw [mem_ball_zero_iff]; linarith
    exact measure_mono_null hsub (measure_iUnion_null fun n =>
      (hfatou _ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])).1)
  have hlogQ : ∀ m : ℝ, m₀ ≤ m → IntegrableOn (fun x => Real.log (ρ x)) (ccube d m) :=
    fun m hm => integrableOn_of_sq hρm.log.aestronglyMeasurable (volume_ccube_lt_top m)
      (hfatou m hm).2
  have hlogLI : LocallyIntegrable (fun x => Real.log (ρ x)) volume := by
    refine locallyIntegrable_of_ball fun R => ?_
    exact (hlogQ (max R m₀) (le_max_right _ _)).mono_set
      (ball_subset_ccube.trans (ccube_mono (le_max_left _ _)))
  refine ⟨hposae, hlogLI, fun ψ hψ hψs w => ?_⟩
  have hdψc : Continuous fun x => fderiv ℝ ψ x w :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdψs : HasCompactSupport fun x => fderiv ℝ ψ x w :=
    (hψs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : OneParticle d →L[ℝ] ℝ => L w) (by simp)
  -- left side
  have habs : LocallyIntegrable (fun x => |Real.log (ρ x)|) volume :=
    hlogLI.mono (continuous_abs.comp_aestronglyMeasurable hρm.log.aestronglyMeasurable)
      (ae_of_all _ fun x => by simp)
  have hbl : LocallyIntegrable (fun x => |Real.log (ρ x)| + ρ x) volume :=
    habs.add hρi.locallyIntegrable
  have hbi : Integrable fun x => ‖fderiv ℝ ψ x w‖ * (|Real.log (ρ x)| + ρ x) :=
    hbl.integrable_smul_left_of_hasCompactSupport hdψc.norm hdψs.norm
  have hL : Tendsto (fun k => ∫ x, fderiv ℝ ψ x w * f k x) atTop
      (𝓝 (∫ x, fderiv ℝ ψ x w * Real.log (ρ x))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖fderiv ℝ ψ x w‖ * (|Real.log (ρ x)| + ρ x))
      (fun k => hdψc.aestronglyMeasurable.mul (hfm k).aestronglyMeasurable) hbi
      (fun k => ?_) ?_
    · filter_upwards [hposae] with x hx
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs]
      exact abs_log_add_le' hx (hεpos k) (hε1 k)
    · filter_upwards [hposae] with x hx
      have h1 : Tendsto (fun k => ρ x + εk k) atTop (𝓝 (ρ x)) := by
        simpa using tendsto_const_nhds.add hεt
      exact tendsto_const_nhds.mul ((Real.continuousAt_log hx.ne').tendsto.comp h1)
  -- right side
  have hGw : LocallyIntegrable (fun x => ⟪G x, w⟫) volume :=
    (hG1.smul ‖w‖).mono (hGm.inner aestronglyMeasurable_const) (ae_of_all _ fun x => by
      simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖w‖ * ‖G x‖), mul_comm]
      exact abs_real_inner_le_norm _ _)
  have hψG : Integrable fun x => ψ x * ⟪G x, w⟫ :=
    hGw.integrable_smul_left_of_hasCompactSupport hψ.continuous hψs
  have hR : Tendsto (fun k => ∫ x, ψ x * (ρ x * ⟪G x, w⟫ / (ρ x + εk k))) atTop
      (𝓝 (∫ x, ψ x * ⟪G x, w⟫)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖ψ x * ⟪G x, w⟫‖)
      (fun k => hψ.continuous.aestronglyMeasurable.mul
        ((hkm w).div₀ (hρm.add_const _).aestronglyMeasurable)) hψG.norm
      (fun k => ae_of_all _ fun x => ?_) ?_
    · have h1 : 0 < ρ x + εk k := by linarith [hρ0 x, hεpos k]
      have e : ψ x * (ρ x * ⟪G x, w⟫ / (ρ x + εk k)) =
          (ρ x / (ρ x + εk k)) * (ψ x * ⟪G x, w⟫) := by ring
      rw [e, norm_mul, Real.norm_eq_abs (ρ x / (ρ x + εk k)), abs_of_nonneg (hcoef k x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hcoef k x).2
    · filter_upwards [hposae] with x hx
      have h1 : Tendsto (fun k => ρ x + εk k) atTop (𝓝 (ρ x)) := by
        simpa using tendsto_const_nhds.add hεt
      have h2 := (tendsto_const_nhds (x := ρ x * ⟪G x, w⟫)).div h1 hx.ne'
      have h3 : ρ x * ⟪G x, w⟫ / ρ x = ⟪G x, w⟫ := by field_simp
      rw [h3] at h2
      exact tendsto_const_nhds.mul h2
  have hR' : Tendsto (fun k => ∫ x, fderiv ℝ ψ x w * f k x) atTop
      (𝓝 (-∫ x, ψ x * ⟪G x, w⟫)) := by
    simp only [hfweak _ ψ hψ hψs w]
    exact hR.neg
  exact tendsto_nhds_unique hL hR'

end RieszPoincare.EuclidPosCore
