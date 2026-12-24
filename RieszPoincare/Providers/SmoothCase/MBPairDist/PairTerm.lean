module

public import RieszPoincare.Providers.SmoothCase.MBPairDist.Approx
public import RieszPoincare.Providers.SmoothCase.MBPairDist.DistEq

@[expose] public section

set_option autoImplicit false

/-!
# `eq:macrobnd#pair-term-identification` (source L789–L799)

Route (the source's): replace `∇g` by `K_ε = ∇(η_ε * g)`; for fixed `ε` oddness of `K_ε` and
Fubini give `∬ (v(x) - v(y))·K_ε(x - y) dμ dμ = 2 ∫ v·(K_ε * ρ) ρ dm = 2 ∫ v·(η_ε * G) ρ dm`
(`pairEps_eq`).  As `ε → 0`: the pair side converges by dominated convergence, with the
uniform bound `|(v(x) - v(y))·K_ε(x - y)| ≤ C(1 + |x - y|^{-u})`, `u = (d+s)/2` (`pairK_dom`),
integrable by finite `u`-energy; the one-body side converges by the `L²` approximate identity.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff RealInnerProductSpace ENNReal

namespace RieszPoincare.Providers.SmoothCase.MBPairDist

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.MacroBnd
open RieszPoincare.Providers.SmoothCase.Macro
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusKernel

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

section K

variable {s a : ℝ}

/-- **Fixed `ε`**: the mollified pair integral equals twice the mollified one-body term. -/
theorem pairEps_eq (hd : 2 ≤ d) (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    {μ : EmpSpace d} {ρ : UnitAddTorus (Fin d) → ℝ} {G : UnitAddTorus (Fin d) → E d}
    (hρ : IsDensity μ ρ) (hρi : Integrable ρ) (hGi : Integrable G)
    (hW : HasWeakGrad (BackgroundPotential (RieszKernel d s a 0) ρ) G)
    {v : UnitAddTorus (Fin d) → E d} (hv : SmoothField v) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ p, ⟪v p.1 - v p.2, Kv d s a ε (p.1 - p.2)⟫ ∂(μ.toMeasure.prod μ.toMeasure) =
      2 * ∫ x, ρ x * ⟪convG d ε G x, v x⟫ := by
  set m := μ.toMeasure
  obtain ⟨CK, hCK⟩ := norm_Kv_le_const hd hs hsd ha
  obtain ⟨Mv, hMv0, hMv⟩ := sf_exists_bound hv
  have hKm : Measurable fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      Kv d s a ε (p.1 - p.2) :=
    (stronglyMeasurable_Kv hd hs hsd ha ε).measurable.comp (measurable_fst.sub measurable_snd)
  have hvm := sf_measurable hv
  have hbd : ∀ (w : E d) (p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d)), ‖w‖ ≤ Mv →
      ‖⟪w, Kv d s a ε (p.1 - p.2)⟫‖ ≤ Mv * (CK / ε ^ (d + 1)) := fun w p hw => by
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hw (hCK ε hε _) (norm_nonneg _) hMv0)
  have hF1 : Integrable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      ⟪v p.1, Kv d s a ε (p.1 - p.2)⟫) (m.prod m) :=
    Integrable.of_bound ((hvm.comp measurable_fst).inner hKm).aestronglyMeasurable _
      (Eventually.of_forall fun p => hbd _ p (hMv _))
  have hF2 : Integrable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      ⟪v p.2, Kv d s a ε (p.1 - p.2)⟫) (m.prod m) :=
    Integrable.of_bound ((hvm.comp measurable_snd).inner hKm).aestronglyMeasurable _
      (Eventually.of_forall fun p => hbd _ p (hMv _))
  have hsplit : ∫ p, ⟪v p.1 - v p.2, Kv d s a ε (p.1 - p.2)⟫ ∂(m.prod m) =
      (∫ p, ⟪v p.1, Kv d s a ε (p.1 - p.2)⟫ ∂(m.prod m)) -
        ∫ p, ⟪v p.2, Kv d s a ε (p.1 - p.2)⟫ ∂(m.prod m) := by
    rw [← integral_sub hF1 hF2]
    simp only [inner_sub_left]
  have hswap : ∫ p, ⟪v p.2, Kv d s a ε (p.1 - p.2)⟫ ∂(m.prod m) =
      -∫ p, ⟪v p.1, Kv d s a ε (p.1 - p.2)⟫ ∂(m.prod m) := by
    rw [← integral_prod_swap (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      ⟪v p.2, Kv d s a ε (p.1 - p.2)⟫), ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [show p.2 - p.1 = -(p.1 - p.2) by abel, Kv_neg hd hs hsd ha hε hε1, inner_neg_right]
  have hone : ∫ p, ⟪v p.1, Kv d s a ε (p.1 - p.2)⟫ ∂(m.prod m) =
      ∫ x, ρ x * ⟪convG d ε G x, v x⟫ := by
    rw [integral_prod _ hF1, integral_density hρ]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [integral_density hρ, smul_eq_mul]
    congr 1
    rw [← inner_convG hd hs hsd ha hρi hGi hW hε hε1 x (v x)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul]
    rw [real_inner_comm]
  rw [hsplit, hswap, hone]
  ring

/-! ### Uniform domination -/

theorem rpow_neg_le_one_add {D p q : ℝ} (hD : 0 < D) (hpq : p ≤ q) (hp : 0 ≤ p) :
    D ^ (-p) ≤ 1 + D ^ (-q) := by
  rcases le_total D 1 with h | h
  · have := Real.rpow_le_rpow_of_exponent_ge hD h (neg_le_neg hpq)
    linarith [Real.rpow_nonneg hD.le 1]
  · have := Real.rpow_le_one_of_one_le_of_nonpos h (neg_nonpos.2 hp)
    linarith [Real.rpow_nonneg hD.le (-q)]

theorem aux_large {D : ℝ} (hD : 0 < D) (s : ℝ) :
    D * (D / 2) ^ (-(s + 1)) = 2 ^ (s + 1) * D ^ (-s) := by
  rw [Real.div_rpow hD.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    show -(s + 1) = -s - 1 by ring, Real.rpow_sub_one hD.ne']
  have h2 : (0 : ℝ) < 2 ^ (s + 1) := by positivity
  field_simp

theorem aux_small {ε u s : ℝ} (hε : 0 < ε) (hu : 2 * u = (d : ℝ) + s) :
    ε * (ε ^ (u - s) / ε ^ (d + 1)) = ε ^ (-u) := by
  rw [pow_succ, ← Real.rpow_natCast]
  have h1 : ε ^ (u - s) / (ε ^ ((d : ℕ) : ℝ) * ε) * ε = ε ^ (u - s) / ε ^ ((d : ℕ) : ℝ) := by
    field_simp
  rw [mul_comm, h1, ← Real.rpow_sub hε]
  congr 1
  push_cast
  linarith

theorem pairK_dom (hd : 2 ≤ d) (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    {v : UnitAddTorus (Fin d) → E d} (hv : SmoothField v) :
    ∃ C, 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ 1 → ∀ x y : UnitAddTorus (Fin d),
      |⟪v x - v y, Kv d s a ε (x - y)⟫| ≤
        C * (1 + ‖shortLift d (x - y)‖ ^ (-(((d : ℝ) + s) / 2))) := by
  set u : ℝ := ((d : ℝ) + s) / 2
  have hs0 := s_pos hd hs
  have hsu : s < u := by simp only [u]; linarith
  have hud : u < (d : ℝ) := by simp only [u]; linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨L, hL0, hL⟩ := sf_lipschitz hv
  obtain ⟨CL, hCL0, hCL⟩ := Kv_large_bound hd hs hsd ha
  obtain ⟨CS, hCS0, hCS⟩ := Kv_small hd hs hsd ha (t := u) hsu hud
  refine ⟨L * CL * 2 ^ (s + 1) + 2 * L * CS * 2 ^ u, by positivity, fun ε hε hε1 x y => ?_⟩
  set D := ‖shortLift d (x - y)‖
  have hDu : 0 ≤ D ^ (-u) := Real.rpow_nonneg (norm_nonneg _) _
  have hLip : ‖v x - v y‖ ≤ L * D := by have := hL x y; rwa [torusDist_eq] at this
  by_cases hD0 : D = 0
  · have hxy : x = y := sub_eq_zero.1 (shortLift_eq_zero_iff.1 (norm_eq_zero.1 hD0))
    subst hxy
    simp only [sub_self, inner_zero_left, abs_zero]
    positivity
  have hD : 0 < D := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hD0)
  rw [real_inner_comm]
  by_cases hlarge : 2 * ε ≤ D
  · have h1 := hCL ε hε hε1 (x - y) hlarge (v x - v y)
    calc |⟪Kv d s a ε (x - y), v x - v y⟫|
        ≤ ‖v x - v y‖ * (CL * (D / 2) ^ (-(s + 1))) := h1
      _ ≤ (L * D) * (CL * (D / 2) ^ (-(s + 1))) :=
          mul_le_mul_of_nonneg_right hLip (by positivity)
      _ = L * CL * 2 ^ (s + 1) * D ^ (-s) := by
          rw [show L * D * (CL * (D / 2) ^ (-(s + 1))) = L * CL * (D * (D / 2) ^ (-(s + 1))) by
            ring, aux_large hD]; ring
      _ ≤ L * CL * 2 ^ (s + 1) * (1 + D ^ (-u)) :=
          mul_le_mul_of_nonneg_left (rpow_neg_le_one_add hD hsu.le hs0.le) (by positivity)
      _ ≤ (L * CL * 2 ^ (s + 1) + 2 * L * CS * 2 ^ u) * (1 + D ^ (-u)) := by
          have : 0 ≤ 2 * L * CS * 2 ^ u * (1 + D ^ (-u)) := by positivity
          nlinarith
  · push Not at hlarge
    have h1 := hCS ε hε (x - y) hlarge
    have hε' : D / 2 ≤ ε := by linarith
    have h2 : ε ^ (-u) ≤ (D / 2) ^ (-u) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hε' (by linarith)
    have h3 : (D / 2) ^ (-u) = 2 ^ u * D ^ (-u) := by
      rw [Real.div_rpow hD.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
    have hεq : 0 ≤ ε ^ (u - s) / ε ^ (d + 1) := by positivity
    calc |⟪Kv d s a ε (x - y), v x - v y⟫|
        ≤ ‖Kv d s a ε (x - y)‖ * ‖v x - v y‖ := abs_real_inner_le_norm _ _
      _ ≤ (CS * ε ^ (u - s) / ε ^ (d + 1)) * (L * D) :=
          mul_le_mul h1 hLip (norm_nonneg _) (by positivity)
      _ ≤ (CS * ε ^ (u - s) / ε ^ (d + 1)) * (L * (2 * ε)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlarge.le hL0) (by positivity)
      _ = 2 * L * CS * (ε * (ε ^ (u - s) / ε ^ (d + 1))) := by ring
      _ = 2 * L * CS * ε ^ (-u) := by rw [aux_small hε (by simp only [u]; ring)]
      _ ≤ 2 * L * CS * (2 ^ u * D ^ (-u)) :=
          mul_le_mul_of_nonneg_left (h2.trans_eq h3) (by positivity)
      _ ≤ (L * CL * 2 ^ (s + 1) + 2 * L * CS * 2 ^ u) * (1 + D ^ (-u)) := by
          have : 0 ≤ L * CL * 2 ^ (s + 1) * (1 + D ^ (-u)) := by positivity
          have : 2 * L * CS * 2 ^ u * D ^ (-u) ≤ 2 * L * CS * 2 ^ u * (1 + D ^ (-u)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          nlinarith

/-! ### Pointwise limit and integrability -/

theorem measurable_gradG (s a : ℝ) : Measurable (gradG d s a) := by
  unfold gradG gradient
  exact ((InnerProductSpace.toDual ℝ (E d)).symm.continuous.measurable.comp
    (measurable_fderiv ℝ _)).comp (torusRep_measurable d)

theorem tendsto_pairKε (hd : 2 ≤ d) (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε1 : ∀ n, ε n ≤ 1) (hε0 : Tendsto ε atTop (𝓝 0))
    (v : UnitAddTorus (Fin d) → E d) (x y : UnitAddTorus (Fin d)) :
    Tendsto (fun n => ⟪v x - v y, Kv d s a (ε n) (x - y)⟫) atTop (𝓝 (pairK s a v x y)) := by
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, inner_zero_left, pairK]
    exact tendsto_const_nhds
  have hz : x - y ≠ 0 := sub_ne_zero.2 hxy
  have hlim : pairK s a v x y = fderiv ℝ (Gk d s a) (shortLift d (x - y)) (v x - v y) := by
    simp only [pairK, gradG_eq_shortLift, gradient]
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rw [hlim]
  exact (tendsto_inner_Kv hd hs hsd ha hε hε1 hε0 hz (v x - v y)).congr
    fun n => real_inner_comm _ _

theorem integrable_dom {μ : EmpSpace d} {u : ℝ} (hu : 0 < u) (hU : uEnergy u μ ≠ ⊤) (C : ℝ) :
    Integrable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      C * (1 + ‖shortLift d (p.1 - p.2)‖ ^ (-u))) (μ.toMeasure.prod μ.toMeasure) := by
  set m := μ.toMeasure
  have hmeas : Measurable fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      ‖shortLift d (p.1 - p.2)‖ ^ (-u) :=
    ((continuous_norm.measurable.pow_const _).comp measurable_shortLift).comp
      (measurable_fst.sub measurable_snd)
  have hpow : Integrable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      ‖shortLift d (p.1 - p.2)‖ ^ (-u)) (m.prod m) := by
    refine (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
      (Eventually.of_forall fun p => Real.rpow_nonneg (norm_nonneg _) _)).1 (ne_top_of_le_ne_top hU ?_)
    rw [lintegral_prod _ hmeas.ennreal_ofReal.aemeasurable]
    unfold uEnergy
    refine lintegral_mono fun x => lintegral_mono fun y => ?_
    simp only
    rw [torusDist_eq]
    by_cases h0 : ‖shortLift d (x - y)‖ = 0
    · rw [h0, Real.zero_rpow (by linarith), ENNReal.ofReal_zero]; simp
    · rw [ENNReal.ofReal_rpow_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))]
  exact ((integrable_const 1).add hpow).const_mul C

/-! ### The node -/

theorem pairInt_eq_twice (hd : 2 ≤ d) (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    {μ : EmpSpace d} {ρ : UnitAddTorus (Fin d) → ℝ} {G : UnitAddTorus (Fin d) → E d}
    (hρ : IsDensity μ ρ) (hρ2 : MemLp ρ 2) (hU : uEnergy (((d : ℝ) + s) / 2) μ ≠ ⊤)
    (hGm : StronglyMeasurable G) (hG2 : MemLp G 2)
    (hW : HasWeakGrad (BackgroundPotential (RieszKernel d s a 0) ρ) G)
    {v : UnitAddTorus (Fin d) → E d} (hv : SmoothField v) :
    pairInt s a v μ = 2 * ∫ x, ρ x * ⟪G x, v x⟫ := by
  set m := μ.toMeasure
  set u : ℝ := ((d : ℝ) + s) / 2
  have hu0 : 0 < u := by have := s_pos hd hs; simp only [u]; positivity
  have hρi : Integrable ρ := hρ2.integrable one_le_two
  have hGi : Integrable G := hG2.integrable one_le_two
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by simp only [ε]; positivity
  have hε1 : ∀ n, ε n ≤ 1 := fun n => by
    simp only [ε]; rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨C, hC0, hdom⟩ := pairK_dom hd hs hsd ha hv
  have hbint := integrable_dom (μ := μ) hu0 hU C
  -- pair side
  have hFm : ∀ n, AEStronglyMeasurable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      ⟪v p.1 - v p.2, Kv d s a (ε n) (p.1 - p.2)⟫) (m.prod m) := fun n =>
    ((((sf_measurable hv).comp measurable_fst).sub ((sf_measurable hv).comp measurable_snd)).inner
      ((stronglyMeasurable_Kv hd hs hsd ha (ε n)).measurable.comp
        (measurable_fst.sub measurable_snd))).aestronglyMeasurable
  have hpair := tendsto_integral_of_dominated_convergence _ hFm hbint
    (fun n => Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact hdom (ε n) (hε n) (hε1 n) p.1 p.2)
    (Eventually.of_forall fun p => tendsto_pairKε hd hs hsd ha hε hε1 hε0 v p.1 p.2)
  -- the limit integral is `pairInt`
  have hKm : Measurable fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      pairK s a v p.1 p.2 :=
    (((sf_measurable hv).comp measurable_fst).sub ((sf_measurable hv).comp measurable_snd)).inner
      ((measurable_gradG s a).comp (measurable_fst.sub measurable_snd))
  have hKi : Integrable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      pairK s a v p.1 p.2) (m.prod m) := by
    refine hbint.mono' hKm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    exact le_of_tendsto' ((tendsto_pairKε hd hs hsd ha hε hε1 hε0 v p.1 p.2).abs)
      fun n => hdom (ε n) (hε n) (hε1 n) p.1 p.2
  have hPI : pairInt s a v μ = ∫ p, pairK s a v p.1 p.2 ∂(m.prod m) := by
    rw [integral_prod _ hKi]; rfl
  -- one-body side
  obtain ⟨Mv, -, hMv⟩ := sf_exists_bound hv
  have hhm : StronglyMeasurable fun x => ρ x • v x :=
    (hρ.1.smul (sf_measurable hv)).stronglyMeasurable
  have hh2 : MemLp (fun x => ρ x • v x) 2 := by
    refine (hρ2.const_mul Mv).of_le hhm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hMv x).trans (le_abs_self _)) (abs_nonneg _)
  have hone := tendsto_convG hGm hG2 hhm hh2 hε hε1 hε0
  simp only [inner_smul_right] at hone
  have hseq : ∀ n, ∫ p, ⟪v p.1 - v p.2, Kv d s a (ε n) (p.1 - p.2)⟫ ∂(m.prod m) =
      2 * ∫ x, ρ x * ⟪convG d (ε n) G x, v x⟫ := fun n =>
    pairEps_eq hd hs hsd ha hρ hρi hGi hW hv (hε n) (hε1 n)
  simp only [hseq] at hpair
  rw [hPI]
  exact tendsto_nhds_unique hpair (hone.const_mul 2)

/-- **`eq:macrobnd#pair-term-identification`** (L789–L799). -/
theorem pairTermId : PairTermIdStmt := by
  intro d hd s a hs hsd ha μ ρ G hρ hρ2 hU hG2 hW v hv
  set G' := hG2.aestronglyMeasurable.mk G
  have hGe : G =ᵐ[volume] G' := hG2.aestronglyMeasurable.ae_eq_mk
  have hG'm : StronglyMeasurable G' := hG2.aestronglyMeasurable.stronglyMeasurable_mk
  have hG'2 : MemLp G' 2 := hG2.ae_eq hGe
  have hW' : HasWeakGrad (BackgroundPotential (RieszKernel d s a 0) ρ) G' := by
    refine ⟨hW.1, hW.2.1.congr hGe, fun w hw => ?_⟩
    rw [hW.2.2 w hw]
    congr 1
    exact integral_congr_ae (hGe.mono fun x hx => by simp only; rw [hx])
  rw [pairInt_eq_twice hd hs hsd ha hρ hρ2 hU hG'm hG'2 hW' hv]
  have : ∫ x, ⟪v x, G x⟫ * ρ x = ∫ x, ρ x * ⟪G' x, v x⟫ :=
    integral_congr_ae (hGe.mono fun x hx => by simp only; rw [hx, real_inner_comm]; ring)
  rw [this]
  ring

end K

end RieszPoincare.Providers.SmoothCase.MBPairDist
