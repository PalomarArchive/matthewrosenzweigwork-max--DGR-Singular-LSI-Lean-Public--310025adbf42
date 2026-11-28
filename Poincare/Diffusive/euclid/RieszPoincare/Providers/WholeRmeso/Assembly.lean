import RieszPoincare.Providers.WholeRmeso.Selection
import RieszPoincare.Providers.WholeRmeso.Summation
import RieszPoincare.Providers.WholeMain.ConfinementTail
import RieszPoincare.Providers.Norm.Normalization
import RieszPoincare.Providers.EuclidIBP.Density

set_option autoImplicit false

/-!
# Final summation of `eq:Rmeso` (source L3194–L3205)

`rmeso_of_steps : RsoftStep → SummedSelectionStep → RmesoStmt`, and with the proved
`rsoft : RsoftStep`, `rmeso_of_summedSelection : SummedSelectionStep → RmesoStmt`.

Route: for `N^{-η} ≤ r = 2^{-j} ≤ r₀`, the pointwise `eq:Rsoft` gives
`1_{meso} ≤ G = ∑_j C(J^{-2} + m_r^{-1} ∑_Q w_Q n_Q)` everywhere (no measurability of the event
is needed: Markov for `ν = f² P` on the measurable `{1 ≤ G}`); integrating against `f² dP`,
inserting `eq:eu-summed-selection`, `2r√(E/m_r) ≤ r²E + 1/m_r`, the dyadic tails
(`summable_tailTerm`), `∑ r² ≤ 2` and `∑ (J⁶+1)/m_r ≤ 2(1 + log₂ N)^7 N^{-(1-ηu)} → 0`.
Normalization `E[f²] = 1` forces `e^{-V}` integrable, hence `P` is a probability measure.
-/

open MeasureTheory Real Filter Topology
open scoped ContDiff

namespace RieszPoincare.Providers.WholeRmeso

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail

variable {d : ℕ}

/-! ### Measurability of the selection weights -/

lemma continuous_pos {N : ℕ} (i : Fin N) :
    Continuous fun X : ParticleConfig d N => ParticlePosition X i :=
  (RieszPoincare.EuclidIBP.posCLM d N i).continuous.congr fun X =>
    RieszPoincare.EuclidIBP.posCLM_apply i X

lemma continuous_cellCoord (j : ℕ) (κ : Fin d → ℤ) : Continuous (cellCoord (d := d) j κ) := by
  unfold cellCoord
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  exact (continuous_const.mul ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _))).sub
    continuous_const

lemma continuous_nQ {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) :
    Continuous fun X : ParticleConfig d N => nQ j κ X := by
  unfold nQ psiQ
  exact continuous_finsetSum _ fun i _ =>
    (contDiff_cubeBump d (n := 0)).continuous.comp
      ((continuous_cellCoord j κ).comp (continuous_pos i))

lemma continuous_occ (u : ℝ) {N : ℕ} (i : ℕ) (l : Fin N) :
    Continuous fun X : ParticleConfig d N => occ u i l X := by
  unfold occ ballBump
  refine Continuous.div_const (continuous_finsetSum _ fun m _ => ?_) _
  have hsub : Continuous fun X : ParticleConfig d N =>
      ParticlePosition X m - ParticlePosition X l := (continuous_pos m).sub (continuous_pos l)
  exact (ballBumpData d).continuous.comp (hsub.const_smul ((2 : ℝ) ^ i))

lemma continuous_Lsm (u : ℝ) {N : ℕ} (j : ℕ) :
    Continuous fun X : ParticleConfig d N => Lsm u j X := by
  unfold Lsm
  refine continuous_const.mul (Continuous.log ?_ fun X => ?_)
  · exact continuous_const.add (continuous_finsetSum _ fun p _ =>
      Real.continuous_exp.comp ((continuous_occ u p.1 p.2).div_const _))
  · exact (add_pos_of_pos_of_nonneg (Real.exp_pos _)
      (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)).ne'

lemma measurable_wQ (u a T : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) :
    Measurable fun X : ParticleConfig d N => wQ u a T j κ X := by
  unfold wQ pQ
  refine (Real.continuous_exp.comp (continuous_Lsm u j).neg).measurable.mul ?_
  refine Measurable.div ?_ ?_
  · exact (Real.continuous_exp.comp (continuous_const.mul (continuous_nQ j κ))).measurable
  · exact (continuous_finsetSum _ fun κ' _ =>
      Real.continuous_exp.comp (continuous_const.mul (continuous_nQ j κ'))).measurable

lemma pQ_le_one (u a T : ℝ) {N : ℕ} {j : ℕ} {κ : Fin d → ℤ} (hκ : κ ∈ cands d u a T j)
    (X : ParticleConfig d N) : pQ u a T j κ X ≤ 1 := by
  unfold pQ
  refine div_le_one_of_le₀ ?_ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  exact Finset.single_le_sum (f := fun κ' => Real.exp (selTemp N u j * nQ j κ' X))
    (fun _ _ => (Real.exp_pos _).le) hκ

lemma nQ_le (j : ℕ) (κ : Fin d → ℤ) {N : ℕ} (X : ParticleConfig d N) : nQ j κ X ≤ N := by
  unfold nQ
  calc ∑ i, psiQ j κ (ParticlePosition X i) ≤ ∑ _i : Fin N, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => psiQ_le_one _ _ _
    _ = N := by simp

lemma wQ_nQ_bound (u a T : ℝ) {N : ℕ} (hN : 1 ≤ N) {j : ℕ} {κ : Fin d → ℤ}
    (hκ : κ ∈ cands d u a T j) (X : ParticleConfig d N) :
    ‖wQ u a T j κ X * nQ j κ X‖ ≤ N := by
  have hL : 0 ≤ Lsm u j X := le_trans (by linarith [one_le_Locc u j X]) (Locc_le_Lsm u hN j X)
  have he : Real.exp (-Lsm u j X) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hp := pQ_le_one u a T hκ X
  have hp0 := pQ_nonneg u a T j κ X
  have hn := nQ_le j κ X
  have hn0 := nQ_nonneg j κ X
  have hw0 : 0 ≤ wQ u a T j κ X := mul_nonneg (Real.exp_pos _).le hp0
  have hw1 : wQ u a T j κ X ≤ 1 := by
    unfold wQ; nlinarith [Real.exp_pos (-Lsm u j X)]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw0 hn0)]
  nlinarith

/-! ### Normalization -/

lemma wholeLaw_eq_zero_of_not_integrable {N : ℕ} (hN : 1 ≤ N) {s b β : ℝ}
    {V : OneParticle d → ℝ} (hV : ¬ Integrable fun x => Real.exp (-V x)) :
    wholeLaw d N s b β V = 0 := by
  have hZ : ReferencePartition V (fun _ : OneParticle d => (1 : ℝ)) = 0 := by
    unfold ReferencePartition
    refine integral_undef ?_
    simpa only [one_mul] using hV
  have hR : ReferenceLaw V (fun _ : OneParticle d => (1 : ℝ)) = 0 := by
    unfold ReferenceLaw
    rw [hZ]
    simp only [inv_zero, zero_mul, ENNReal.ofReal_zero]
    exact withDensity_zero
  have hC : ConfigurationReference d N (ReferenceLaw V (fun _ : OneParticle d => (1 : ℝ))) =
      0 := by
    unfold ConfigurationReference
    rw [hR]
    have hpi : Measure.pi (fun _ : Fin N => (0 : Measure (OneParticle d))) = 0 := by
      rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
      exact Finset.prod_eq_zero (i := ⟨0, by omega⟩) (Finset.mem_univ _) (by simp)
    rw [hpi, Measure.map_zero]
  unfold wholeLaw GibbsLaw
  rw [hC, withDensity_zero_left]

lemma isProbability_of_norm {N : ℕ} (hd : 0 < d) (hN : 1 ≤ N) {s b β : ℝ} (hs : 0 < s)
    (hb : 0 ≤ b) (hβ : 0 ≤ β) {V : OneParticle d → ℝ} {g : ParticleConfig d N → ℝ}
    (hg : ∫ X, g X ^ 2 ∂wholeLaw d N s b β V = 1) :
    IsProbabilityMeasure (wholeLaw d N s b β V) := by
  by_cases hV : Integrable fun x => Real.exp (-V x)
  · exact (RieszPoincare.Providers.Norm.gibbsLaw_isProbability hd hs
      (mul_nonneg (mul_nonneg hs.le hb) hβ) V hV).1
  · rw [wholeLaw_eq_zero_of_not_integrable hN hV, integral_zero_measure] at hg
    exact absurd hg zero_ne_one

/-! ### The measure-theoretic step -/

/-- The pointwise selection function `G = ∑_{j ∈ S} C(J^{-2} + m_r^{-1} ∑_Q w_Q n_Q)`. -/
noncomputable def selFun (u a T C₀ : ℝ) {N : ℕ} (S : Finset ℕ) (X : ParticleConfig d N) : ℝ :=
  ∑ j ∈ S, C₀ * ((JJ j ^ 2)⁻¹ +
    (mr N u j)⁻¹ * ∑ κ ∈ cands d u a T j, wQ u a T j κ X * nQ j κ X)

lemma measurable_selFun (u a T C₀ : ℝ) {N : ℕ} (S : Finset ℕ) :
    Measurable (selFun (d := d) (N := N) u a T C₀ S) := by
  unfold selFun
  refine Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_const.add
    (measurable_const.mul (Finset.measurable_sum _ fun κ _ =>
      (measurable_wQ u a T j κ).mul (continuous_nQ j κ).measurable)))

/-- **Meso event under `ν = f² P`**: if `eq:Rsoft` holds at every level of `S` and the levels of
the event lie in `S`, then `ν(meso) ≤ ∑_{j∈S} C(J^{-2} E[f²] + m_r^{-1} ∑_Q E[f² w_Q n_Q])`. -/
theorem testMeasure_meso_le {N : ℕ} (hN : 1 ≤ N) {s K u : ℝ} {M : ℕ} {a T η r₀ : ℝ}
    (P : Measure (ParticleConfig d N)) [IsProbabilityMeasure P] (g : ParticleConfig d N → ℝ)
    (hgc : Continuous g) (hgs : HasCompactSupport g) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (S : Finset ℕ)
    (hR : ∀ j ∈ S, ∀ X : ParticleConfig d N, logMax a X ≤ T → FirstViolation K u M j X →
      1 ≤ C₀ * ((JJ j ^ 2)⁻¹ +
        (mr N u j)⁻¹ * ∑ κ ∈ cands d u a T j, wQ u a T j κ X * nQ j κ X))
    (hS : ∀ j, Retained s N j → (N : ℝ) ^ (-η) ≤ ((2 : ℝ) ^ j)⁻¹ → ((2 : ℝ) ^ j)⁻¹ ≤ r₀ →
      j ∈ S)
    (hpos : ∀ j ∈ S, 0 < mr N u j) :
    testMeasure P g (mesoEvent s K u M N a T η r₀) ≤
      ENNReal.ofReal (∑ j ∈ S, C₀ * ((JJ j ^ 2)⁻¹ * ∫ X, g X ^ 2 ∂P +
        (mr N u j)⁻¹ * ∑ κ ∈ cands d u a T j,
          ∫ X, g X ^ 2 * (wQ u a T j κ X * nQ j κ X) ∂P)) := by
  classical
  set G := selFun (d := d) (N := N) u a T C₀ S
  have hGm : Measurable G := measurable_selFun u a T C₀ S
  have hgm : Measurable g := hgc.measurable
  -- pointwise: `1 ≤ G` on the event
  have hsub : mesoEvent s K u M N a T η r₀ ⊆
      {X | ENNReal.ofReal 1 ≤ ENNReal.ofReal (G X)} := by
    intro X hX
    obtain ⟨hA, j, hret, hlo, hhi, hF⟩ := hX
    have hj := hS j hret hlo hhi
    have h1 := hR j hj X hA hF
    have hnn : ∀ j' ∈ S, 0 ≤ C₀ * ((JJ j' ^ 2)⁻¹ +
        (mr N u j')⁻¹ * ∑ κ ∈ cands d u a T j', wQ u a T j' κ X * nQ j' κ X) := by
      intro j' hj'
      refine mul_nonneg hC₀ (add_nonneg (inv_nonneg.2 (pow_nonneg (JJ_pos j').le 2))
        (mul_nonneg (inv_nonneg.2 (hpos j' hj').le) (Finset.sum_nonneg fun κ _ =>
          mul_nonneg (mul_nonneg (Real.exp_pos _).le (pQ_nonneg _ _ _ _ _ _))
            (nQ_nonneg _ _ _))))
    have : C₀ * ((JJ j ^ 2)⁻¹ +
        (mr N u j)⁻¹ * ∑ κ ∈ cands d u a T j, wQ u a T j κ X * nQ j κ X) ≤ G X :=
      Finset.single_le_sum (f := fun j' => C₀ * ((JJ j' ^ 2)⁻¹ +
        (mr N u j')⁻¹ * ∑ κ ∈ cands d u a T j', wQ u a T j' κ X * nQ j' κ X)) hnn hj
    exact ENNReal.ofReal_le_ofReal (h1.trans this)
  have hmk := testMeasure_markov (P := P) hgm hGm 1
  rw [ENNReal.ofReal_one, one_mul] at hmk
  refine (measure_mono hsub).trans ?_
  rw [ENNReal.ofReal_one] at *
  refine hmk.trans (le_of_eq ?_)
  -- integrability
  obtain ⟨Cg, hCg⟩ := hgs.exists_bound_of_continuous hgc
  have hg2 : Integrable (fun X => g X ^ 2) P := by
    refine (integrable_const (Cg ^ 2)).mono' (hgm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun X => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hCg X) 2
  have hint : ∀ j ∈ S, ∀ κ ∈ cands d u a T j,
      Integrable (fun X => g X ^ 2 * (wQ u a T j κ X * nQ j κ X)) P := by
    intro j _ κ hκ
    exact hg2.mul_bdd ((measurable_wQ u a T j κ).mul
      (continuous_nQ j κ).measurable).aestronglyMeasurable
      (Eventually.of_forall fun X => wQ_nQ_bound u a T hN hκ X)
  have hexpand : ∀ X, g X ^ 2 * G X = ∑ j ∈ S, (C₀ * (JJ j ^ 2)⁻¹ * g X ^ 2 +
      ∑ κ ∈ cands d u a T j, C₀ * (mr N u j)⁻¹ * (g X ^ 2 * (wQ u a T j κ X * nQ j κ X))) := by
    intro X
    simp only [G, selFun, Finset.mul_sum, mul_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun κ _ => by ring
  have hintj : ∀ j ∈ S, Integrable (fun X => C₀ * (JJ j ^ 2)⁻¹ * g X ^ 2 +
      ∑ κ ∈ cands d u a T j, C₀ * (mr N u j)⁻¹ * (g X ^ 2 * (wQ u a T j κ X * nQ j κ X))) P :=
    fun j hj => (hg2.const_mul _).add (integrable_finsetSum _ fun κ hκ =>
      (hint j hj κ hκ).const_mul _)
  have hintG : Integrable (fun X => g X ^ 2 * G X) P := by
    simp_rw [hexpand]; exact integrable_finsetSum _ hintj
  have hnnG : 0 ≤ᵐ[P] fun X => g X ^ 2 * G X := by
    refine Eventually.of_forall fun X => mul_nonneg (sq_nonneg _) ?_
    refine Finset.sum_nonneg fun j hj => mul_nonneg hC₀ (add_nonneg
      (inv_nonneg.2 (pow_nonneg (JJ_pos j).le 2)) (mul_nonneg (inv_nonneg.2 (hpos j hj).le)
        (Finset.sum_nonneg fun κ _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le
          (pQ_nonneg _ _ _ _ _ _)) (nQ_nonneg _ _ _))))
  rw [← ofReal_integral_eq_lintegral_ofReal hintG hnnG]
  congr 1
  simp_rw [hexpand]
  rw [integral_finsetSum _ hintj]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_add (hg2.const_mul _) (integrable_finsetSum _ fun κ hκ =>
    (hint j hj κ hκ).const_mul _), integral_const_mul, integral_finsetSum _ fun κ hκ =>
    (hint j hj κ hκ).const_mul _, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun κ _ => ?_
    rw [integral_const_mul]; ring

/-! ### Arithmetic of one level -/

lemma level_arith {C₀ C₁ m J r e E Sg : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hm : 1 ≤ m)
    (hE : 0 ≤ E) (hr : 0 ≤ r)
    (hSg : Sg ≤ C₁ * (m * e * 1 + J ^ 6 * 1 + r * √(m * 1 * E) + m * r ^ 2 * E)) :
    C₀ * ((J ^ 2)⁻¹ * 1 + m⁻¹ * Sg) ≤
      C₀ * ((J ^ 2)⁻¹ + C₁ * e) + C₀ * C₁ * ((J ^ 6 + 1) / m) + 2 * C₀ * C₁ * (r ^ 2 * E) := by
  have hm0 : 0 < m := by linarith
  set x := r * √(m * 1 * E)
  have hx0 : 0 ≤ x := mul_nonneg hr (Real.sqrt_nonneg _)
  have hx2 : x ^ 2 = m * (r ^ 2 * E) := by
    simp only [x]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hxx : x ≤ (m * (r ^ 2 * E) + 1) / 2 := by nlinarith [sq_nonneg (x - 1)]
  have h1 : m⁻¹ * Sg ≤ C₁ * (e + J ^ 6 / m + x / m + r ^ 2 * E) := by
    have := mul_le_mul_of_nonneg_left hSg (inv_nonneg.2 hm0.le)
    refine this.trans (le_of_eq ?_)
    field_simp
  have h2 : x / m ≤ r ^ 2 * E + 1 / m := by
    rw [div_le_iff₀ hm0, add_mul, div_mul_cancel₀ _ hm0.ne']
    have : 0 ≤ r ^ 2 * E := by positivity
    nlinarith
  have h3 : m⁻¹ * Sg ≤ C₁ * e + C₁ * ((J ^ 6 + 1) / m) + 2 * C₁ * (r ^ 2 * E) := by
    have : C₁ * (e + J ^ 6 / m + x / m + r ^ 2 * E) ≤
        C₁ * (e + J ^ 6 / m + (r ^ 2 * E + 1 / m) + r ^ 2 * E) := by
      gcongr
    refine (h1.trans this).trans (le_of_eq ?_)
    field_simp; ring
  have := mul_le_mul_of_nonneg_left h3 hC₀
  nlinarith

/-! ### `N`-dependent sums -/

lemma rpow_le_mr {N : ℕ} {u η : ℝ} (hN : 1 ≤ N) (hu : 0 ≤ u) {j : ℕ}
    (hr : (N : ℝ) ^ (-η) ≤ side j) : (N : ℝ) ^ (1 - η * u) ≤ mr N u j := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ((N : ℝ) ^ (-η)) ^ u ≤ side j ^ u :=
    Real.rpow_le_rpow (Real.rpow_nonneg hN0.le _) hr hu
  rw [← Real.rpow_mul hN0.le] at h1
  unfold mr
  calc (N : ℝ) ^ (1 - η * u) = (N : ℝ) * (N : ℝ) ^ (-η * u) := by
        rw [show 1 - η * u = 1 + -η * u by ring, Real.rpow_add hN0, Real.rpow_one]
    _ ≤ (N : ℝ) * side j ^ u := mul_le_mul_of_nonneg_left h1 hN0.le

lemma level_le_log {N : ℕ} (hN : 1 ≤ N) {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) {j : ℕ}
    (hr : (N : ℝ) ^ (-η) ≤ side j) : (j : ℝ) ≤ Real.log N / Real.log 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hr
  rw [Real.log_rpow hN0, log_side] at h
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  rw [le_div_iff₀ (Real.log_pos (by norm_num))]
  nlinarith

theorem sum_J6_div_mr_le {N : ℕ} (hN : 1 ≤ N) {η u : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hu : 0 ≤ u) (S : Finset ℕ) (hS : ∀ j ∈ S, (N : ℝ) ^ (-η) ≤ side j) :
    ∑ j ∈ S, (JJ j ^ 6 + 1) / mr N u j ≤
      2 * (1 + Real.log N / Real.log 2) ^ 7 * (N : ℝ) ^ (-(1 - η * u)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set lam := Real.log N / Real.log 2
  have hlam : 0 ≤ lam := div_nonneg (Real.log_nonneg (by exact_mod_cast hN))
    (Real.log_nonneg (by norm_num))
  have hpow : 0 < (N : ℝ) ^ (1 - η * u) := Real.rpow_pos_of_pos hN0 _
  have hterm : ∀ j ∈ S, (JJ j ^ 6 + 1) / mr N u j ≤
      2 * (1 + lam) ^ 6 * (N : ℝ) ^ (-(1 - η * u)) := by
    intro j hj
    have hjl := level_le_log hN hη hη1 (hS j hj)
    have hJ : JJ j ≤ 1 + lam := by unfold JJ; linarith
    have hJ6 : JJ j ^ 6 + 1 ≤ 2 * (1 + lam) ^ 6 := by
      have := pow_le_pow_left₀ (JJ_pos j).le hJ 6
      have : 1 ≤ (1 + lam) ^ 6 := one_le_pow₀ (by linarith)
      linarith
    have hm := rpow_le_mr hN hu (hS j hj)
    rw [Real.rpow_neg hN0.le, div_eq_mul_inv]
    exact mul_le_mul hJ6 (inv_anti₀ hpow hm) (inv_nonneg.2 (mr_nonneg _ _ _)) (by positivity)
  have hcard : (S.card : ℝ) ≤ 1 + lam := by
    have hsub : S ⊆ Finset.range (⌊lam⌋₊ + 1) := by
      intro j hj
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.le_floor (level_le_log hN hη hη1 (hS j hj))
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    have h2 : ((⌊lam⌋₊ + 1 : ℕ) : ℝ) ≤ lam + 1 := by
      push_cast; linarith [Nat.floor_le hlam]
    have h3 : (S.card : ℝ) ≤ ((⌊lam⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  calc ∑ j ∈ S, (JJ j ^ 6 + 1) / mr N u j
      ≤ ∑ _j ∈ S, 2 * (1 + lam) ^ 6 * (N : ℝ) ^ (-(1 - η * u)) := Finset.sum_le_sum hterm
    _ = S.card * (2 * (1 + lam) ^ 6 * (N : ℝ) ^ (-(1 - η * u))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 + lam) * (2 * (1 + lam) ^ 6 * (N : ℝ) ^ (-(1 - η * u))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * (1 + lam) ^ 7 * (N : ℝ) ^ (-(1 - η * u)) := by ring

/-! ### `eq:Rmeso` -/

theorem rmeso_of_steps (hR : RsoftStep) (hSS : SummedSelectionStep) : RmesoStmt := by
  intro d s b B Lam hd hs1 hs2 hb hLam K hK M a ha T η hη hηu N βs Vs g hseq hwell ε hε
  set u := wholeU d s with hu_def
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hu0 : 0 < u := by simp only [u, wholeU]; linarith
  have hus : s < u := by simp only [u, wholeU]; linarith
  have hu1 : 1 ≤ u := by simp only [u, wholeU]; linarith
  have hηu' : η * u < 1 := by rwa [lt_div_iff₀ hu0] at hηu
  have hη1 : η ≤ 1 := by nlinarith
  obtain ⟨C₀, hC₀, hR'⟩ := hR d u K a T η M hu0 hK ha hη hηu'
  obtain ⟨δ, ξ, mexp, hδ, hξ, hmξ, r₁, hr₁, C₁, hC₁, hS'⟩ :=
    hSS d s b B Lam hd hs1 hs2 hb hLam a T η ha hη hηu
  obtain ⟨hNmono, hN2, hβ, hgsm, hnorm, hE⟩ := hseq
  have hB : 0 ≤ B := (hβ 0).1.trans (hβ 0).2
  set t := tailTerm C₁ B δ ξ s u mexp
  have ht0 : ∀ j, 0 ≤ t j := fun j => tailTerm_nonneg hC₁ hB mexp j
  have hts : Summable t := summable_tailTerm hC₁ hB hδ (by linarith) hus hs0.le
  -- choice of `r₀ = 2^{-j₀}`
  have hev : ∀ᶠ j₀ in atTop, C₀ * ∑' i, t (i + j₀) < ε / 2 ∧ side j₀ ≤ r₁ := by
    have h1 : Tendsto (fun j₀ => C₀ * ∑' i, t (i + j₀)) atTop (𝓝 0) := by
      simpa using (tendsto_sum_nat_add t).const_mul C₀
    have h2 : Tendsto side atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    exact (h1.eventually (gt_mem_nhds (by linarith))).and
      (h2.eventually (ge_mem_nhds hr₁))
  obtain ⟨j₀, hj₀, hj₀r⟩ := hev.exists
  refine ⟨side j₀, side_pos j₀, ?_⟩
  -- the `N`-dependent part
  have hNt : Tendsto (fun k => ((N k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hNmono.tendsto_atTop
  have hlog := (tendsto_logPow_mul_rpow (ε := 1 - η * u) (by linarith)).comp hNt
  have hlim : Tendsto (fun k => C₀ * C₁ * (2 * ((1 + Real.log (N k) / Real.log 2) ^ 7 *
      ((N k : ℕ) : ℝ) ^ (-(1 - η * u)))) +
      2 * C₀ * C₁ * (2 * PhysicalEnergy (wholeLaw d (N k) s b (βs k) (Vs k)) (g k)))
      atTop (𝓝 0) := by
    have := ((hlog.const_mul 2).const_mul (C₀ * C₁)).add
      ((hE.const_mul 2).const_mul (2 * C₀ * C₁))
    simpa using this
  filter_upwards [hlim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))] with k hk
  -- fixed `k`
  set n := N k
  have hn2 : 2 ≤ n := hN2 k
  have hn1 : 1 ≤ n := by omega
  set P := wholeLaw d n s b (βs k) (Vs k)
  have : IsProbabilityMeasure P :=
    isProbability_of_norm (by omega) hn1 hs0 hb.le (hβ k).1 (hnorm k)
  have hgc : Continuous (g k) := (hgsm k).1.continuous
  set S := (Finset.range (n + 1)).filter fun j => (n : ℝ) ^ (-η) ≤ side j ∧ side j ≤ side j₀
  have hSmem : ∀ j ∈ S, (n : ℝ) ^ (-η) ≤ side j ∧ side j ≤ side j₀ := fun j hj =>
    (Finset.mem_filter.1 hj).2
  have hpos : ∀ j ∈ S, 0 < mr n u j := fun j hj => by
    have := one_le_mr hn1 hu0.le hηu' (hSmem j hj).1; linarith
  have hmeso := testMeasure_meso_le (s := s) (K := K) (M := M) (r₀ := side j₀) hn1 P (g k) hgc
    (hgsm k).2 hC₀ S
    (fun j hj X hA hF => hR' n j hn1 (hSmem j hj).1 X hA hF)
    (fun j _ hlo hhi => by
      refine Finset.mem_filter.2 ⟨?_, hlo, hhi⟩
      rw [Finset.mem_range]
      -- `2^j ≤ n^η ≤ n`
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have h1 : (2 : ℝ) ^ j ≤ (n : ℝ) ^ η := by
        have := inv_anti₀ (Real.rpow_pos_of_pos hn0 _) hlo
        rwa [inv_inv, Real.rpow_neg hn0.le, inv_inv] at this
      have h2 : (n : ℝ) ^ η ≤ n := by
        calc (n : ℝ) ^ η ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hη1
          _ = n := Real.rpow_one _
      have h3 : (j : ℝ) < (2 : ℝ) ^ j := by exact_mod_cast Nat.lt_two_pow_self
      have : (j : ℝ) < n := by linarith
      have : j < n := by exact_mod_cast this
      omega)
    hpos
  refine hmeso.trans (ENNReal.ofReal_le_ofReal ?_)
  set E := PhysicalEnergy P (g k)
  have hE0 : 0 ≤ E := integral_nonneg fun X => sq_nonneg _
  -- per-level bound
  have hlev : ∀ j ∈ S, C₀ * ((JJ j ^ 2)⁻¹ * ∫ X, g k X ^ 2 ∂P +
      (mr n u j)⁻¹ * ∑ κ ∈ cands d u a T j, ∫ X, g k X ^ 2 * (wQ u a T j κ X * nQ j κ X) ∂P) ≤
      C₀ * t j + C₀ * C₁ * ((JJ j ^ 6 + 1) / mr n u j) + 2 * C₀ * C₁ * (side j ^ 2 * E) := by
    intro j hj
    have hcore := hS' n hn2 (βs k) (hβ k).1 (hβ k).2 (Vs k) (hwell k) (g k) (hgsm k).1
      (hgsm k).2 j (hSmem j hj).1 ((hSmem j hj).2.trans hj₀r)
    rw [hnorm k] at hcore ⊢
    exact level_arith hC₀ hC₁ (one_le_mr hn1 hu0.le hηu' (hSmem j hj).1) hE0
      (side_pos j).le hcore
  refine (Finset.sum_le_sum hlev).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  -- the three sums
  have hS1 : ∑ j ∈ S, t j ≤ ∑' i, t (i + j₀) := by
    refine sum_le_tail ht0 hts S j₀ fun j hj => ?_
    refine le_of_not_gt fun hlt => ?_
    have : side j₀ < side j := by
      unfold side
      exact inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by norm_num) hlt)
    linarith [(hSmem j hj).2]
  have hS2 := sum_J6_div_mr_le hn1 hη.le hη1 hu0.le S fun j hj => (hSmem j hj).1
  have hS3 : ∑ j ∈ S, side j ^ 2 * E ≤ 2 * E := by
    rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (sum_side_sq_le S) hE0
  have hk' : C₀ * C₁ * (2 * ((1 + Real.log n / Real.log 2) ^ 7 * (n : ℝ) ^ (-(1 - η * u)))) +
      2 * C₀ * C₁ * (2 * E) < ε / 2 := hk
  have hCC : 0 ≤ C₀ * C₁ := mul_nonneg hC₀ hC₁
  have e1 := mul_le_mul_of_nonneg_left hS1 hC₀
  have e2 := mul_le_mul_of_nonneg_left hS2 hCC
  have e3 := mul_le_mul_of_nonneg_left hS3 (by positivity : 0 ≤ 2 * C₀ * C₁)
  nlinarith

/-- **`eq:Rmeso`** from the analytic core `eq:eu-summed-selection`. -/
theorem rmeso_of_summedSelection (hSS : SummedSelectionStep) : RmesoStmt :=
  rmeso_of_steps rsoft hSS

end RieszPoincare.Providers.WholeRmeso
