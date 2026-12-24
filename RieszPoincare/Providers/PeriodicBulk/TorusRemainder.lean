module

/-
`prop:periodic-bulk#remainder-kernel` on the torus (App. A, L4500–L4561), for the remainder



the joint-weight kernel `gibbsT = 1 - e^{-aG} 1{X+z+v adm}` equals `1` off the individually
allowed proposals, so it does not satisfy `‖T_X‖ ≤ D_a` with `D_a` small (for `X` not
admissible `gibbsT X ≡ 1`). Since `b(X,z) = 0` when `X + z` is not admissible, we use the
masked kernel `maskT X z v = 1{X+z adm} 1{X+v adm} gibbsT X z v`, which has the same joint
weight `ρ b b (1 - T)` (`jointW_maskT`), so the N+2-point invariance transfers verbatim. On
individually allowed pairs, `maskT = K_a + H_X - K_a H_X` (L4507–L4510) with `H_X = failK`
the maximal near-saturated cell kernel (`PairFailCells.lean`).

Proved (`torus_kernel_lower`, `torus_kernel_upper`), for every `X`, measurable `F ∈ L²(σ)`:
* `⟨F, maskT_X F⟩ ≥ -q₊ (R(a) + a ω(L₀)) ‖F‖²`, `R(a) = ∫ (aG - (1 - e^{-aG})) dm`,
  `ω(L) = ∫_{‖w‖ < L} G dm`, `L₀ = (2/K)^{1/u}` (L4528–L4561), via
  `T = aG - (aG - K_a) + H_X - K_a H_X`, `aG ⪰ 0` (`rieszKernel_kform_nonneg`), `H_X ⪰ 0`,
  and Schur bounds `‖aG - K_a‖ ≤ q₊ R(a)`, `‖K_a H_X‖ ≤ q₊ a ω(L₀)`;
* `⟨F, maskT_X F⟩ ≤ (aΓ + ∑_{j ≤ J, k_j ≤ N+1} q₊ 2^{-jd}) ‖F‖²` (`0 ≤ T ≤ K_a + H_X`).
-/
public import RieszPoincare.Providers.PeriodicBulk.PairFailCells
public import RieszPoincare.Providers.PeriodicBulk.TorusCellGeom
public import RieszPoincare.Providers.PeriodicBulk.TorusDiagonalUniform
public import RieszPoincare.Providers.PeriodicBulk.RieszKernelPSD

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Set Finset
open scoped ENNReal

section Generic

variable {Ω : Type*} {N : ℕ} (G : Ω → Ω → ℝ) (a : ℝ) (adm : ∀ n, (Fin n → Ω) → Prop)
  [∀ n Y, Decidable (adm n Y)]

/-- Indicator that the single insertion `X + z` is admissible. -/
noncomputable def insA (X : Fin N → Ω) (z : Ω) : ℝ := if adm (N + 1) (addPt X z) then 1 else 0

/-- Masked remainder kernel `1{X+z adm} 1{X+v adm} (1 - e^{-aG(z,v)} 1{X+z+v adm})`. -/
noncomputable def maskT (X : Fin N → Ω) (z v : Ω) : ℝ :=
  insA adm X z * insA adm X v * gibbsT G a adm X z v

lemma insA_mem (X : Fin N → Ω) (z : Ω) : insA adm X z = 0 ∨ insA adm X z = 1 := by
  unfold insA; split_ifs <;> simp

/-- The masked kernel has the same joint weight as `gibbsT`. -/
lemma jointW_maskT (ρ : (Fin N → Ω) → ℝ) (p : (Fin N → Ω) × (Fin 2 → Ω)) :
    jointW ρ (gibbsB G a adm) (maskT G a adm) p = jointW ρ (gibbsB G a adm) (gibbsT G a adm) p := by
  obtain ⟨X, Z⟩ := p
  simp only [jointW, maskT, insA, gibbsB]
  by_cases h0 : adm (N + 1) (addPt X (Z 0)) <;> by_cases h1 : adm (N + 1) (addPt X (Z 1)) <;>
    simp [h0, h1]

lemma maskT_mem (ha : 0 ≤ a) (hG0 : ∀ x y, 0 ≤ G x y) (X : Fin N → Ω) (z v : Ω) :
    0 ≤ maskT G a adm X z v ∧ maskT G a adm X z v ≤ 1 := by
  have h := gibbsT_mem G a adm ha hG0 X z v
  unfold maskT
  rcases insA_mem adm X z with hz | hz <;> rcases insA_mem adm X v with hv | hv <;>
    simp [hz, hv, h.1, h.2]

lemma maskT_symm (hG : ∀ x y, G x y = G y x)
    (hperm : ∀ n (Y : Fin n → Ω) (e : Equiv.Perm (Fin n)), adm n (Y ∘ e) ↔ adm n Y)
    (X : Fin N → Ω) (z v : Ω) : maskT G a adm X z v = maskT G a adm X v z := by
  unfold maskT gibbsT
  have : adm (N + 2) (addPt (addPt X z) v) ↔ adm (N + 2) (addPt (addPt X v) z) := by
    rw [← addPt_swap_last X z v, hperm]
  rw [hG z v]
  by_cases h : adm (N + 2) (addPt (addPt X z) v)
  · rw [if_pos h, if_pos (this.1 h)]; ring
  · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]; ring

variable [MeasurableSpace Ω] (hGm : Measurable fun q : Ω × Ω => G q.1 q.2)
  (hadm : ∀ n, MeasurableSet {Y : Fin n → Ω | adm n Y})

include hadm in
lemma measurable_insA (X : Fin N → Ω) : Measurable (insA adm X) := by
  unfold insA
  exact Measurable.ite ((measurable_addPt.comp (measurable_const.prodMk measurable_id))
    (hadm (N + 1))) measurable_const measurable_const

include hGm hadm in
lemma measurable_maskT : Measurable fun q : (Fin N → Ω) × (Ω × Ω) => maskT G a adm q.1 q.2.1 q.2.2 := by
  have hA : ∀ (f : (Fin N → Ω) × (Ω × Ω) → Ω), Measurable f →
      Measurable fun q : (Fin N → Ω) × (Ω × Ω) => insA adm q.1 (f q) := by
    intro f hf
    unfold insA
    exact Measurable.ite ((measurable_addPt.comp (measurable_fst.prodMk hf)) (hadm (N + 1)))
      measurable_const measurable_const
  have hT : Measurable fun q : (Fin N → Ω) × (Ω × Ω) => gibbsT G a adm q.1 q.2.1 q.2.2 := by
    unfold gibbsT
    have h2 : Measurable fun q : (Fin N → Ω) × (Ω × Ω) => addPt (addPt q.1 q.2.1) q.2.2 :=
      measurable_addPt.comp ((measurable_addPt.comp (measurable_fst.prodMk
        (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))
    exact measurable_const.sub ((measurable_const.mul (hGm.comp measurable_snd)).exp.mul
      (Measurable.ite (h2 (hadm (N + 2))) measurable_const measurable_const))
  unfold maskT
  exact ((hA _ (measurable_fst.comp measurable_snd)).mul
    (hA _ (measurable_snd.comp measurable_snd))).mul hT

end Generic

section Torus

attribute [local instance] torusAdmDec

variable (d : ℕ) (hd : 2 ≤ d) (s κ : ℝ) (hs : (d : ℝ) - 2 < s) (hsd : s < d) (hκ : 0 < κ)
  (c₀ : ℝ) (hc₀ : ∀ x, 0 ≤ RieszKernel d s κ 0 x + c₀)
  (q : UnitAddTorus (Fin d) → ℝ) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x) (Q : ℝ)
  (hqQ : ∀ x, q x ≤ Q)
  [IsProbabilityMeasure ((volume : Measure (UnitAddTorus (Fin d))).withDensity
    fun x => ENNReal.ofReal (q x))]

/-- `R(a) = ∫ (aG - (1 - e^{-aG})) dm` (L4516). -/
noncomputable def torusR (a : ℝ) : ℝ :=
  ∫ w, (a * (RieszKernel d s κ 0 w + c₀) - (1 - Real.exp (-(a * (RieszKernel d s κ 0 w + c₀)))))
    ∂(volume : Measure (UnitAddTorus (Fin d)))

/-- `ω(L) = ∫_{‖w‖ < L} G dm` (L4517), sup-norm ball. -/
noncomputable def torusω (L : ℝ) : ℝ :=
  ∫ w in Metric.ball (0 : UnitAddTorus (Fin d)) L, (RieszKernel d s κ 0 w + c₀)
    ∂(volume : Measure (UnitAddTorus (Fin d)))

omit [IsProbabilityMeasure ((volume : Measure (UnitAddTorus (Fin d))).withDensity
    fun x => ENNReal.ofReal (q x))] in
include hqm hq0 hqQ in
/-- Row mass for `σ = q·m` of a kernel dominated by a translate: if `|k v| ≤ h(v - z)` with
`h ≥ 0` integrable, then `∫ |k| dσ ≤ Q ∫ h dm`. -/
lemma row_lintegral_le (h : UnitAddTorus (Fin d) → ℝ) (hhm : Measurable h) (hh0 : ∀ w, 0 ≤ h w)
    (hhi : Integrable h (volume : Measure (UnitAddTorus (Fin d)))) (z : UnitAddTorus (Fin d))
    (k : UnitAddTorus (Fin d) → ℝ) (hk : ∀ v, |k v| ≤ h (v - z)) :
    ∫⁻ v, ENNReal.ofReal |k v| ∂((volume : Measure (UnitAddTorus (Fin d))).withDensity
      fun x => ENNReal.ofReal (q x)) ≤
      ENNReal.ofReal (Q * ∫ w, h w ∂(volume : Measure (UnitAddTorus (Fin d)))) := by
  have hQ : 0 ≤ Q := (hq0 0).trans (hqQ 0)
  calc ∫⁻ v, ENNReal.ofReal |k v| ∂((volume : Measure (UnitAddTorus (Fin d))).withDensity
        fun x => ENNReal.ofReal (q x))
      ≤ ∫⁻ v, ENNReal.ofReal (h (v - z)) ∂((volume : Measure (UnitAddTorus (Fin d))).withDensity
        fun x => ENNReal.ofReal (q x)) := lintegral_mono fun v => ENNReal.ofReal_le_ofReal (hk v)
    _ ≤ ∫⁻ v, ENNReal.ofReal (q v) * ENNReal.ofReal (h (v - z))
          ∂(volume : Measure (UnitAddTorus (Fin d))) :=
        lintegral_withDensity_le_lintegral_mul _ (ENNReal.measurable_ofReal.comp hqm) _
    _ ≤ ∫⁻ v, ENNReal.ofReal Q * ENNReal.ofReal (h (v - z))
          ∂(volume : Measure (UnitAddTorus (Fin d))) :=
        lintegral_mono fun v => mul_le_mul_left (ENNReal.ofReal_le_ofReal (hqQ v)) _
    _ = ENNReal.ofReal Q * ∫⁻ w, ENNReal.ofReal (h w) ∂(volume : Measure (UnitAddTorus (Fin d))) := by
        have hmz : Measurable fun v : UnitAddTorus (Fin d) => ENNReal.ofReal (h (v - z)) :=
          ENNReal.measurable_ofReal.comp (hhm.comp (measurable_id.sub_const z))
        rw [lintegral_const_mul _ hmz]
        congr 1
        exact lintegral_sub_right_eq_self (fun w => ENNReal.ofReal (h w)) z
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hhi (Filter.Eventually.of_forall hh0),
          ← ENNReal.ofReal_mul hQ]

include hd hs hsd hκ in
lemma torusG_eq_sub (z v : UnitAddTorus (Fin d)) :
    torusG d s κ c₀ z v = RieszKernel d s κ 0 (v - z) + c₀ := by
  rw [torusG_symm d hd s κ hs hsd hκ c₀]; rfl

include hd hs hsd hκ in
lemma integrable_Gt :
    Integrable (fun w => RieszKernel d s κ 0 w + c₀) (volume : Measure (UnitAddTorus (Fin d))) := by
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  exact (RieszPoincare.Providers.TorusKernel.rieszKernel_facts d hd s κ hs hsd hκ).2.1.add
    (integrable_const c₀)

include hd hs hsd hκ in
lemma measurable_Gt : Measurable fun w : UnitAddTorus (Fin d) => RieszKernel d s κ 0 w + c₀ :=
  (RieszPoincare.Providers.TorusKernel.rieszKernel_facts d hd s κ hs hsd hκ).1.add_const c₀

omit [IsProbabilityMeasure ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x))] in
include hd hs hsd hκ hc₀ hqm hq0 hqQ in
/-- Row mass of `aG`: `≤ aΓ`. -/
lemma row_aG (a : ℝ) (ha : 0 ≤ a) (z : UnitAddTorus (Fin d)) :
    ∫⁻ v, ENNReal.ofReal |a * torusG d s κ c₀ z v| ∂((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) ≤ ENNReal.ofReal (a * torusΓ d s κ c₀ Q) := by
  have h := row_lintegral_le d q hqm hq0 Q hqQ (fun w => a * (RieszKernel d s κ 0 w + c₀))
    ((measurable_Gt d hd s κ hs hsd hκ c₀).const_mul a) (fun w => mul_nonneg ha (hc₀ w))
    ((integrable_Gt d hd s κ hs hsd hκ c₀).const_mul a) z (fun v => a * torusG d s κ c₀ z v)
    (fun v => by
      rw [torusG_eq_sub d hd s κ hs hsd hκ c₀, abs_of_nonneg (mul_nonneg ha (hc₀ _))])
  refine h.trans (le_of_eq ?_)
  rw [integral_const_mul, torusΓ]; congr 1; ring

/-- The remainder integrand `aG - (1 - e^{-aG})` on the difference variable. -/
noncomputable def remInt (a : ℝ) (w : UnitAddTorus (Fin d)) : ℝ :=
  a * (RieszKernel d s κ 0 w + c₀) - (1 - Real.exp (-(a * (RieszKernel d s κ 0 w + c₀))))

include hc₀ in
lemma remInt_mem (a : ℝ) (ha : 0 ≤ a) (w : UnitAddTorus (Fin d)) :
    0 ≤ remInt d s κ c₀ a w ∧ remInt d s κ c₀ a w ≤ a * (RieszKernel d s κ 0 w + c₀) := by
  unfold remInt
  have h1 := Real.one_sub_le_exp_neg (a * (RieszKernel d s κ 0 w + c₀))
  have h2 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ha (hc₀ w)))
  constructor <;> linarith

include hd hs hsd hκ in
lemma measurable_remInt (a : ℝ) : Measurable (remInt d s κ c₀ a) := by
  have hm := measurable_Gt d hd s κ hs hsd hκ c₀
  exact (hm.const_mul a).sub (measurable_const.sub (hm.const_mul a).neg.exp)

include hd hs hsd hκ hc₀ in
lemma integrable_remInt (a : ℝ) (ha : 0 ≤ a) :
    Integrable (remInt d s κ c₀ a) (volume : Measure (UnitAddTorus (Fin d))) := by
  refine ((integrable_Gt d hd s κ hs hsd hκ c₀).const_mul a).mono
    (measurable_remInt d hd s κ hs hsd hκ c₀ a).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  have h := remInt_mem d s κ c₀ hc₀ a ha w
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h.1,
    abs_of_nonneg (mul_nonneg ha (hc₀ w))]
  exact h.2

lemma torusR_eq (a : ℝ) : torusR d s κ c₀ a = ∫ w, remInt d s κ c₀ a w := rfl

omit [IsProbabilityMeasure ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x))] in
include hd hs hsd hκ hc₀ hqm hq0 hqQ in
/-- Row mass of `aG - K_a`: `≤ q₊ R(a)` (L4528–L4532). -/
lemma row_rem (a : ℝ) (ha : 0 ≤ a) (z : UnitAddTorus (Fin d)) :
    ∫⁻ v, ENNReal.ofReal |a * torusG d s κ c₀ z v -
        (1 - Real.exp (-(a * torusG d s κ c₀ z v)))| ∂((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) ≤
      ENNReal.ofReal (Q * torusR d s κ c₀ a) := by
  refine row_lintegral_le d q hqm hq0 Q hqQ (remInt d s κ c₀ a)
    (measurable_remInt d hd s κ hs hsd hκ c₀ a) (fun w => (remInt_mem d s κ c₀ hc₀ a ha w).1)
    (integrable_remInt d hd s κ hs hsd hκ c₀ hc₀ a ha) z _ (fun v => ?_)
  rw [torusG_eq_sub d hd s κ hs hsd hκ c₀]
  exact (abs_of_nonneg (remInt_mem d s κ c₀ hc₀ a ha (v - z)).1).le

/-- `K_a H_X`, the product kernel. -/
noncomputable def kaFail (J : ℕ) (K : ℝ) (M N : ℕ) (u a : ℝ) (X : Fin N → UnitAddTorus (Fin d))
    (z v : UnitAddTorus (Fin d)) : ℝ :=
  (1 - Real.exp (-(a * torusG d s κ c₀ z v))) * failK (torusIdx d) J (torusCap K M N u) X z v

omit [IsProbabilityMeasure ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x))] in
include hd hs hsd hκ hc₀ hqm hq0 hqQ in
/-- Row mass of `K_a H_X`: `≤ q₊ a ω(L₀)` (L4533–L4538). -/
lemma row_kaFail (J : ℕ) (K : ℝ) (hK : 0 < K) (M N : ℕ) (hN : 0 < N) (u : ℝ) (hu : 0 < u)
    (a : ℝ) (ha : 0 ≤ a) (X : Fin N → UnitAddTorus (Fin d)) (z : UnitAddTorus (Fin d)) :
    ∫⁻ v, ENNReal.ofReal |kaFail d s κ c₀ J K M N u a X z v| ∂((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) ≤
      ENNReal.ofReal (Q * (a * torusω d s κ c₀ ((2 / K) ^ (1 / u)))) := by
  set L := (2 / K) ^ (1 / u)
  set B := Metric.ball (0 : UnitAddTorus (Fin d)) L
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hgi := integrable_Gt d hd s κ hs hsd hκ c₀
  refine (row_lintegral_le d q hqm hq0 Q hqQ
    (fun w => a * B.indicator (fun w => RieszKernel d s κ 0 w + c₀) w)
    (((measurable_Gt d hd s κ hs hsd hκ c₀).indicator hB).const_mul a)
    (fun w => mul_nonneg ha (Set.indicator_nonneg (fun w _ => hc₀ w) w))
    ((hgi.indicator hB).const_mul a) z _ (fun v => ?_)).trans (le_of_eq ?_)
  · unfold kaFail
    have hF := failK_mem (torusIdx d) J (torusCap K M N u) X z v
    have hK1 := Real.one_sub_le_exp_neg (a * torusG d s κ c₀ z v)
    have hK0 : 0 ≤ 1 - Real.exp (-(a * torusG d s κ c₀ z v)) := by
      have hG0 : 0 ≤ torusG d s κ c₀ z v := hc₀ (z - v)
      have := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ha hG0))
      linarith
    rw [abs_of_nonneg (mul_nonneg hK0 hF.1)]
    by_cases h0 : failK (torusIdx d) J (torusCap K M N u) X z v = 0
    · rw [h0, mul_zero]; exact mul_nonneg ha (Set.indicator_nonneg (fun w _ => hc₀ w) _)
    obtain ⟨j, hj, hjv⟩ := failK_cell (torusIdx d) J (torusCap K M N u) X h0
    have hjk := (Finset.mem_filter.1 hj).2
    have hnorm := torusIdx_norm_lt d j v z hjv
    have hlev := torusCap_level_le K hK M N hN u hu j hjk
    have hmem : v - z ∈ B := by
      rw [Metric.mem_ball, dist_zero_right]; exact hnorm.trans_le hlev
    rw [Set.indicator_of_mem hmem, ← torusG_eq_sub d hd s κ hs hsd hκ c₀]
    calc (1 - Real.exp (-(a * torusG d s κ c₀ z v))) * failK (torusIdx d) J (torusCap K M N u) X z v
        ≤ (1 - Real.exp (-(a * torusG d s κ c₀ z v))) * 1 :=
          mul_le_mul_of_nonneg_left hF.2 hK0
      _ ≤ a * torusG d s κ c₀ z v := by linarith
  · rw [integral_const_mul, integral_indicator hB, torusω]

include hc₀ in
/-- Pointwise `0 ≤ maskT ≤ aG + 1_{U_z}`, `U_z` the union of the cells of `z` at levels with
`k_j ≤ N + 1` (`0 ≤ T ≤ K_a + H_X`, L4553–L4556). -/
lemma maskT_le (J : ℕ) (K : ℝ) (M N : ℕ) (hM : 2 ≤ M) (u a : ℝ) (ha : 0 ≤ a)
    (X : Fin N → UnitAddTorus (Fin d)) (z v : UnitAddTorus (Fin d)) :
    maskT (torusG d s κ c₀) a (torusAdm d J K M N u) X z v ≤
      a * torusG d s κ c₀ z v + (⋃ j ∈ (Finset.range (J + 1)).filter
        (fun j => torusCap K M N u j ≤ N + 1), torusIdx d j ⁻¹' {torusIdx d j z}).indicator 1 v := by
  have hG0 : 0 ≤ torusG d s κ c₀ z v := hc₀ (z - v)
  have haG : 0 ≤ a * torusG d s κ c₀ z v := mul_nonneg ha hG0
  have hI : 0 ≤ (⋃ j ∈ (Finset.range (J + 1)).filter
      (fun j => torusCap K M N u j ≤ N + 1), torusIdx d j ⁻¹' {torusIdx d j z}).indicator
      (1 : UnitAddTorus (Fin d) → ℝ) v := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hK1 := Real.one_sub_le_exp_neg (a * torusG d s κ c₀ z v)
  have hnest : ∀ j j' (z v : UnitAddTorus (Fin d)), j' ≤ j → torusIdx d j z = torusIdx d j v →
      torusIdx d j' z = torusIdx d j' v := fun j j' z v hj h => torusIdx_nest d j j' z v hj h
  have hk2 : ∀ j, 2 ≤ torusCap K M N u j := fun j => hM.trans (le_max_left _ _)
  unfold maskT insA gibbsT
  by_cases hz : torusAdm d J K M N u (N + 1) (addPt X z)
  · by_cases hv : torusAdm d J K M N u (N + 1) (addPt X v)
    · rw [if_pos hz, if_pos hv]
      by_cases hzv : torusAdm d J K M N u (N + 2) (addPt (addPt X z) v)
      · rw [if_pos hzv, neg_mul]; linarith
      · rw [if_neg hzv]
        have h1 := failK_eq_one_of_not_adm (torusIdx d) J (torusCap K M N u) hnest hk2 X hz hv hzv
        obtain ⟨j, hj, hjv⟩ := failK_cell (torusIdx d) J (torusCap K M N u) X (z := z) (v := v)
          (by rw [h1]; norm_num)
        have hmem : v ∈ ⋃ j ∈ (Finset.range (J + 1)).filter
            (fun j => torusCap K M N u j ≤ N + 1), torusIdx d j ⁻¹' {torusIdx d j z} := by
          simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
          exact ⟨j, hj, hjv⟩
        rw [Set.indicator_of_mem hmem, Pi.one_apply]; linarith
    · rw [if_neg hv, mul_zero, zero_mul]; linarith
  · rw [if_neg hz, zero_mul, zero_mul]; linarith

include hd hs hsd hκ hc₀ hqm hq0 hqQ in
/-- Row mass of the masked kernel: `≤ aΓ + ∑_{j ≤ J, k_j ≤ N+1} Q 2^{-jd}`. -/
lemma row_maskT (J : ℕ) (K : ℝ) (M N : ℕ) (hM : 2 ≤ M) (u a : ℝ) (ha : 0 ≤ a)
    (X : Fin N → UnitAddTorus (Fin d)) (z : UnitAddTorus (Fin d)) :
    ∫⁻ v, ENNReal.ofReal |maskT (torusG d s κ c₀) a (torusAdm d J K M N u) X z v| ∂((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) ≤
      ENNReal.ofReal (a * torusΓ d s κ c₀ Q + ∑ j ∈ (Finset.range (J + 1)).filter
        (fun j => torusCap K M N u j ≤ N + 1), Q * ((2 : ℝ) ^ j)⁻¹ ^ d) := by
  have hQ : 0 ≤ Q := (hq0 0).trans (hqQ 0)
  set S := (Finset.range (J + 1)).filter (fun j => torusCap K M N u j ≤ N + 1)
  set U := ⋃ j ∈ S, torusIdx d j ⁻¹' {torusIdx d j z}
  have hU : MeasurableSet U := Finset.measurableSet_biUnion _ fun j _ =>
    (measurable_torusIdx d j) (measurableSet_singleton _)
  have hG0 : ∀ v, 0 ≤ a * torusG d s κ c₀ z v := fun v => mul_nonneg ha (hc₀ (z - v))
  have hpt : ∀ v, ENNReal.ofReal |maskT (torusG d s κ c₀) a (torusAdm d J K M N u) X z v| ≤
      ENNReal.ofReal |a * torusG d s κ c₀ z v| + U.indicator 1 v := by
    intro v
    have hm := maskT_mem (torusG d s κ c₀) a (torusAdm d J K M N u) ha (fun x y => hc₀ (x - y))
      X z v
    have hle := maskT_le d s κ c₀ hc₀ J K M N hM u a ha X z v
    rw [abs_of_nonneg hm.1, abs_of_nonneg (hG0 v)]
    by_cases hv : v ∈ U
    · rw [Set.indicator_of_mem hv, Pi.one_apply]
      exact (ENNReal.ofReal_le_one.2 hm.2).trans le_add_self
    · rw [Set.indicator_of_notMem hv, add_zero]
      rw [Set.indicator_of_notMem hv, add_zero] at hle
      exact ENNReal.ofReal_le_ofReal hle
  have hcell : ∀ j ∈ S, ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) (torusIdx d j ⁻¹' {torusIdx d j z}) ≤
      ENNReal.ofReal (Q * ((2 : ℝ) ^ j)⁻¹ ^ d) := by
    intro j _
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (sigma_torusIdx_le d q Q hQ hqQ j _)
  calc ∫⁻ v, ENNReal.ofReal |maskT (torusG d s κ c₀) a (torusAdm d J K M N u) X z v| ∂((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x))
      ≤ ∫⁻ v, (ENNReal.ofReal |a * torusG d s κ c₀ z v| + U.indicator 1 v) ∂((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) :=
        lintegral_mono hpt
    _ = ∫⁻ v, ENNReal.ofReal |a * torusG d s κ c₀ z v| ∂((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) + ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) U := by
        rw [lintegral_add_right _ (measurable_one.indicator hU), lintegral_indicator_one hU]
    _ ≤ ENNReal.ofReal (a * torusΓ d s κ c₀ Q) + ∑ j ∈ S, ENNReal.ofReal (Q * ((2 : ℝ) ^ j)⁻¹ ^ d) :=
        add_le_add (row_aG d hd s κ hs hsd hκ c₀ hc₀ q hqm hq0 Q hqQ a ha z)
          ((measure_biUnion_finset_le S _).trans (Finset.sum_le_sum hcell))
    _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity), ← ENNReal.ofReal_add
          (mul_nonneg ha (torusΓ_nonneg d s κ c₀ hc₀ Q hQ))
          (Finset.sum_nonneg fun j _ => by positivity)]

include hd hs hsd hκ hc₀ hqm hq0 hqQ in
/-- **Upper kernel bound** `⟨F, T_X F⟩ ≤ D ‖F‖²`, `D = aΓ + ∑_{j ≤ J, k_j ≤ N+1} q₊ 2^{-jd}`
(L4553–L4561; the `hup` premise of `abstract_replacement_gap`). -/
theorem torus_kernel_upper (J : ℕ) (K : ℝ) (M N : ℕ) (hM : 2 ≤ M) (u a : ℝ) (ha : 0 ≤ a)
    (X : Fin N → UnitAddTorus (Fin d)) (F : UnitAddTorus (Fin d) → ℝ) (hFm : Measurable F)
    (hF2 : Integrable (fun z => F z ^ 2) ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x))) :
    kform ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) (maskT (torusG d s κ c₀) a (torusAdm d J K M N u) X) F F ≤
      (a * torusΓ d s κ c₀ Q + ∑ j ∈ (Finset.range (J + 1)).filter
        (fun j => torusCap K M N u j ≤ N + 1), Q * ((2 : ℝ) ^ j)⁻¹ ^ d) * ∫ z, F z ^ 2 ∂((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) := by
  have hQ : 0 ≤ Q := (hq0 0).trans (hqQ 0)
  have hadm := measurableSet_occAdm (torusIdx d) (measurable_torusIdx d) J (torusCap K M N u)
  set k := maskT (torusG d s κ c₀) a (torusAdm d J K M N u) X with hk
  set Mx := a * torusΓ d s κ c₀ Q + ∑ j ∈ (Finset.range (J + 1)).filter
    (fun j => torusCap K M N u j ≤ N + 1), Q * ((2 : ℝ) ^ j)⁻¹ ^ d
  have hM0 : 0 ≤ Mx := add_nonneg (mul_nonneg ha (torusΓ_nonneg d s κ c₀ hc₀ Q hQ))
    (Finset.sum_nonneg fun j _ => by positivity)
  have hmT := measurable_maskT (torusG d s κ c₀) a (torusAdm d J K M N u)
    (measurable_torusG d hd s κ hs hsd hκ c₀) hadm (N := N)
  have hmeas : Measurable fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) => k p.1 p.2 :=
    hmT.comp (f := fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) => (X, p))
      (measurable_const.prodMk measurable_id)
  have hrow : ∀ z, ∫⁻ v, ENNReal.ofReal |k z v| ∂((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) ≤ ENNReal.ofReal Mx :=
    row_maskT d hd s κ hs hsd hκ c₀ hc₀ q hqm hq0 Q hqQ J K M N hM u a ha X
  have hsymm : ∀ z v, k z v = k v z := maskT_symm (torusG d s κ c₀) a (torusAdm d J K M N u)
    (torusG_symm d hd s κ hs hsd hκ c₀) (occAdm_perm (torusIdx d) J (torusCap K M N u)) X
  have hcol : ∀ v, ∫⁻ z, ENNReal.ofReal |k z v| ∂((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) ≤ ENNReal.ofReal Mx := fun v =>
    (le_of_eq (lintegral_congr fun z => by rw [hsymm z v])).trans (hrow v)
  have h := schur_kform ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) k hmeas Mx hM0 hrow hcol F hFm hF2
  exact (le_abs_self _).trans h.2

include hd hs hsd hκ hc₀ hqm hq0 hqQ in
/-- **Lower kernel bound** `⟨F, T_X F⟩ ≥ -ε_a ‖F‖²`, `ε_a = q₊ (R(a) + a ω(L₀))`,
`L₀ = (2/K)^{1/u}` (L4539–L4561; the `hlow` premise of `abstract_replacement_gap`), from
`T = aG - (aG - K_a) + H_X - K_a H_X` on individually allowed pairs. -/
theorem torus_kernel_lower (J : ℕ) (K : ℝ) (hK : 0 < K) (M N : ℕ) (hM : 2 ≤ M) (hN : 0 < N)
    (u : ℝ) (hu : 0 < u) (a : ℝ) (ha : 0 ≤ a) (hc₀0 : 0 ≤ c₀)
    (X : Fin N → UnitAddTorus (Fin d)) (F : UnitAddTorus (Fin d) → ℝ) (hFm : Measurable F)
    (hF2 : Integrable (fun z => F z ^ 2) ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x))) :
    -(Q * (torusR d s κ c₀ a + a * torusω d s κ c₀ ((2 / K) ^ (1 / u)))) * ∫ z, F z ^ 2 ∂((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) ≤
      kform ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) (maskT (torusG d s κ c₀) a (torusAdm d J K M N u) X) F F := by
  have hQ : 0 ≤ Q := (hq0 0).trans (hqQ 0)
  have hadm := measurableSet_occAdm (torusIdx d) (measurable_torusIdx d) J (torusCap K M N u)
  have hGm := measurable_torusG d hd s κ hs hsd hκ c₀
  have hGs := torusG_symm d hd s κ hs hsd hκ c₀
  have hnest : ∀ j j' (z v : UnitAddTorus (Fin d)), j' ≤ j → torusIdx d j z = torusIdx d j v →
      torusIdx d j' z = torusIdx d j' v := fun j j' z v hj h => torusIdx_nest d j j' z v hj h
  have hk2 : ∀ j, 2 ≤ torusCap K M N u j := fun j => hM.trans (le_max_left _ _)
  set A := insA (torusAdm d J K M N u) X
  have hAm : Measurable A := measurable_insA (torusAdm d J K M N u) hadm X
  set Ft : UnitAddTorus (Fin d) → ℝ := fun z => A z * F z
  have hFtm : Measurable Ft := hAm.mul hFm
  have hsq : ∀ z, Ft z ^ 2 ≤ F z ^ 2 := by
    intro z
    rcases insA_mem (torusAdm d J K M N u) X z with h | h <;> simp [Ft, A, h, sq_nonneg]
  have hFt2 : Integrable (fun z => Ft z ^ 2) ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) :=
    hF2.mono' (hFtm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsq z)
  have hFtF : ∫ z, Ft z ^ 2 ∂((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) ≤ ∫ z, F z ^ 2 ∂((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) := integral_mono hFt2 hF2 hsq
  have hFt1 : Integrable Ft ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) :=
    ((memLp_two_iff_integrable_sq hFtm.aestronglyMeasurable).2 hFt2).integrable one_le_two
  -- the four kernels
  set kG : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ := fun z v => a * torusG d s κ c₀ z v
  set kR : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ := fun z v =>
    a * torusG d s κ c₀ z v - (1 - Real.exp (-(a * torusG d s κ c₀ z v)))
  set kF := failK (torusIdx d) J (torusCap K M N u) X
  set kW := kaFail d s κ c₀ J K M N u a X
  have hkGm : Measurable fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) => kG p.1 p.2 :=
    hGm.const_mul a
  have hkRm : Measurable fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) => kR p.1 p.2 :=
    (hGm.const_mul a).sub (measurable_const.sub (hGm.const_mul a).neg.exp)
  have hkFm : Measurable fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) => kF p.1 p.2 :=
    measurable_failK (torusIdx d) J (torusCap K M N u) (measurable_torusIdx d) X
  have hkWm : Measurable fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) => kW p.1 p.2 :=
    (measurable_const.sub (hGm.const_mul a).neg.exp).mul hkFm
  have hΓ0 := torusΓ_nonneg d s κ c₀ hc₀ Q hQ
  have hR0 : 0 ≤ torusR d s κ c₀ a :=
    integral_nonneg fun w => (remInt_mem d s κ c₀ hc₀ a ha w).1
  have hω0 : 0 ≤ torusω d s κ c₀ ((2 / K) ^ (1 / u)) :=
    setIntegral_nonneg Metric.isOpen_ball.measurableSet fun w _ => hc₀ w
  have sG := schur_kform ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) kG hkGm _ (mul_nonneg ha hΓ0)
    (row_aG d hd s κ hs hsd hκ c₀ hc₀ q hqm hq0 Q hqQ a ha)
    (fun y => (le_of_eq (lintegral_congr fun x => by simp only [kG, hGs x y])).trans
      (row_aG d hd s κ hs hsd hκ c₀ hc₀ q hqm hq0 Q hqQ a ha y)) Ft hFtm hFt2
  have sR := schur_kform ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) kR hkRm _ (mul_nonneg hQ hR0)
    (row_rem d hd s κ hs hsd hκ c₀ hc₀ q hqm hq0 Q hqQ a ha)
    (fun y => (le_of_eq (lintegral_congr fun x => by simp only [kR, hGs x y])).trans
      (row_rem d hd s κ hs hsd hκ c₀ hc₀ q hqm hq0 Q hqQ a ha y)) Ft hFtm hFt2
  have sW := schur_kform ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) kW hkWm _ (mul_nonneg hQ (mul_nonneg ha hω0))
    (row_kaFail d hd s κ hs hsd hκ c₀ hc₀ q hqm hq0 Q hqQ J K hK M N hN u hu a ha X)
    (fun y => (le_of_eq (lintegral_congr fun x => by
      simp only [kW, kaFail, hGs x y, failK_symm (torusIdx d) J (torusCap K M N u) X x y])).trans
      (row_kaFail d hd s κ hs hsd hκ c₀ hc₀ q hqm hq0 Q hqQ J K hK M N hN u hu a ha X y))
    Ft hFtm hFt2
  have iF := kform_integrable ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) kF hkFm (fun z v => by
      have := failK_mem (torusIdx d) J (torusCap K M N u) X z v
      rw [abs_le]; constructor <;> linarith) Ft Ft hFtm hFtm hFt2 hFt2
  -- pointwise decomposition
  have hpt : ∀ p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d),
      F p.1 * maskT (torusG d s κ c₀) a (torusAdm d J K M N u) X p.1 p.2 * F p.2 =
        (Ft p.1 * kG p.1 p.2 * Ft p.2 - Ft p.1 * kR p.1 p.2 * Ft p.2) +
          (Ft p.1 * kF p.1 p.2 * Ft p.2 - Ft p.1 * kW p.1 p.2 * Ft p.2) := by
    rintro ⟨z, v⟩
    simp only [Ft, A, kG, kR, kF, kW, kaFail, maskT, insA, gibbsT]
    by_cases hz : torusAdm d J K M N u (N + 1) (addPt X z)
    · by_cases hv : torusAdm d J K M N u (N + 1) (addPt X v)
      · rw [if_pos hz, if_pos hv]
        by_cases hzv : torusAdm d J K M N u (N + 2) (addPt (addPt X z) v)
        · rw [if_pos hzv, failK_eq_zero_of_adm (torusIdx d) J (torusCap K M N u) X hzv, neg_mul]
          ring
        · rw [if_neg hzv, failK_eq_one_of_not_adm (torusIdx d) J (torusCap K M N u) hnest hk2 X
            hz hv hzv]
          ring
      · rw [if_neg hv]; ring
    · rw [if_neg hz]; ring
  have hsplit : kform ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) (maskT (torusG d s κ c₀) a (torusAdm d J K M N u) X) F F =
      (kform ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) kG Ft Ft - kform ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) kR Ft Ft) + (kform ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) kF Ft Ft - kform ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) kW Ft Ft) := by
    unfold kform
    simp_rw [hpt]
    rw [← integral_sub sG.1 sR.1, ← integral_sub iF sW.1]
    exact integral_add (sG.1.sub sR.1) (iF.sub sW.1)
  have hG : 0 ≤ kform ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) kG Ft Ft :=
    rieszKernel_kform_nonneg hd s κ hs hsd hκ a c₀ ha hc₀0 q hqm hq0 Q hqQ Ft hFtm hFt2
  have hF := kform_failK_nonneg (torusIdx d) J (torusCap K M N u) (measurable_torusIdx d) ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) X
    Ft hFt1
  have hR := (le_abs_self _).trans sR.2
  have hW := (le_abs_self _).trans sW.2
  have hε : 0 ≤ Q * (torusR d s κ c₀ a + a * torusω d s κ c₀ ((2 / K) ^ (1 / u))) :=
    mul_nonneg hQ (add_nonneg hR0 (mul_nonneg ha hω0))
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_left hFtF hε]

end Torus

end RieszPoincare.Providers.PeriodicBulk
