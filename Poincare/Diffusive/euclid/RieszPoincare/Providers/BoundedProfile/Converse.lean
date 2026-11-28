import RieszPoincare.Providers.BoundedProfile.Interfaces
import RieszPoincare.Providers.TagEuclid.Main

set_option autoImplicit false

/-!
# `thm:boundedprofile#converse` (source L214–L221, L4170–L4171)

* `exp_le_densityBound` (`thm:boundedprofile#density-sup-bound`, L219–L221): a globally
  `L`-Lipschitz `b` with `∫ e^b = 1` has `e^{b(x)} ≤ e^L / |B(0,1)|`, by integration on the unit
  ball about `x`.
* `kernel_potential_bound` (`thm:boundedprofile#kernel-potential-bound`, L219–L221): hence
  `∫ b_{d,s}|x−y|^{-s} e^{b(y)} dy ≤ b_{d,s}(1 + e^L/|B_1| ∫_{B_1}|z|^{-s})` for every `x`
  (split `|z| < 1` with the sup bound and `|z| ≥ 1` with `∫ q = 1`).
* `bpRef_eq_referenceLaw`: carrier bridge `ReferenceLaw (−b) 1 = ReferenceLaw 0 e^b` (graph note
  of `#converse`: identification of the frozen carriers, not a source step).
* `converse : ConverseStmt`: the tagged-marginal comparison `pr:tag#euclid` (sealed provider
  `TagEuclid.pr_tag_euclid`) with `B := β` transfers any labeled Poincaré constant to a one-body
  constant for `q dx`, contradicting `C_P(q dx) = ∞`.
-/

open MeasureTheory Metric
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.BoundedProfile

variable {d : ℕ}

/-- The density bound `e^L / |B(0,1)|`. -/
noncomputable def densityBound (d : ℕ) (L : ℝ) : ℝ :=
  Real.exp L / (volume (ball (0 : OneParticle d) 1)).toReal

theorem integrable_exp_of_integral_eq_one {b : OneParticle d → ℝ}
    (hint : ∫ x, Real.exp (b x) = 1) : Integrable fun x => Real.exp (b x) :=
  Integrable.of_integral_ne_zero (by rw [hint]; norm_num)

/-- **`thm:boundedprofile#density-sup-bound`** (L219–L221). -/
theorem exp_le_densityBound (hd : 1 ≤ d) {L : ℝ} (hL : 0 ≤ L) {b : OneParticle d → ℝ}
    (hLip : LipschitzWith L.toNNReal b) (hint : ∫ x, Real.exp (b x) = 1) (x : OneParticle d) :
    Real.exp (b x) ≤ densityBound d L := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hi := integrable_exp_of_integral_eq_one hint
  have hvol_pos : 0 < (volume (ball x 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume x one_pos).ne' measure_ball_lt_top.ne
  have hvol_eq : (volume (ball x 1)).toReal = (volume (ball (0 : OneParticle d) 1)).toReal := by
    rw [Measure.addHaar_ball_center volume x 1]
  -- pointwise lower bound `e^{b(x) − L} ≤ e^{b(y)}` on the unit ball about `x`
  have hlow : ∀ y ∈ ball x 1, Real.exp (b x - L) ≤ Real.exp (b y) := by
    intro y hy
    rw [Real.exp_le_exp]
    have h1 := hLip.dist_le_mul y x
    rw [Real.dist_eq, mem_ball] at *
    have hL0 : (0 : ℝ) ≤ (L.toNNReal : ℝ) := NNReal.coe_nonneg _
    have hd1 : (L.toNNReal : ℝ) * dist y x ≤ (L.toNNReal : ℝ) := by
      have := mul_le_mul_of_nonneg_left hy.le hL0
      linarith
    have hLL : (L.toNNReal : ℝ) = L := Real.coe_toNNReal L hL
    rw [hLL] at hd1 h1
    have habs := abs_le.1 (h1.trans hd1)
    linarith [habs.1]
  have hset : (volume (ball x 1)).toReal * Real.exp (b x - L) ≤
      ∫ y in ball x 1, Real.exp (b y) := by
    have := setIntegral_mono_on (μ := volume) (s := ball x 1)
      (integrableOn_const measure_ball_lt_top.ne) hi.integrableOn measurableSet_ball hlow
    rwa [setIntegral_const, smul_eq_mul, Measure.real] at this
  have hle1 : ∫ y in ball x 1, Real.exp (b y) ≤ 1 := by
    rw [← hint]
    exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun y => (Real.exp_pos _).le)
  have hmain : (volume (ball x 1)).toReal * Real.exp (b x - L) ≤ 1 := hset.trans hle1
  rw [Real.exp_sub] at hmain
  rw [densityBound, ← hvol_eq, le_div_iff₀ hvol_pos]
  have hpos := Real.exp_pos L
  have h2 : (volume (ball x 1)).toReal * Real.exp (b x) / Real.exp L ≤ 1 := by
    rw [mul_div_assoc]; exact hmain
  have h3 := (div_le_one hpos).1 h2
  linarith

/-- The kernel-potential constant `b_{d,s}(1 + e^L/|B_1| ∫_{B_1}|z|^{-s})`. -/
noncomputable def potentialBound (d : ℕ) (s bds L : ℝ) : ℝ :=
  bds * (1 + densityBound d L *
    ∫ z, (ball (0 : OneParticle d) 1).indicator (fun z => ‖z‖ ^ (-s)) z)

/-- **`thm:boundedprofile#kernel-potential-bound`** (L219–L221): `‖g * q‖_∞ ≤ C(d,s,b_{d,s},L)`. -/
theorem kernel_potential_bound (hd : 1 ≤ d) {s bds L : ℝ} (hL : 0 ≤ L) (hs : 0 ≤ s) (hsd : s < d)
    (hb : 0 ≤ bds) {b : OneParticle d → ℝ} (hLip : LipschitzWith L.toNNReal b)
    (hint : ∫ x, Real.exp (b x) = 1) (x : OneParticle d) :
    ∫ y, bds * ‖x - y‖ ^ (-s) * Real.exp (b y) ≤ potentialBound d s bds L := by
  set k1 : OneParticle d → ℝ := (ball (0 : OneParticle d) 1).indicator (fun z => ‖z‖ ^ (-s))
    with hk1
  have hk1i : Integrable k1 :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (RieszPoincare.Providers.TagEuclid.integrableOn_ball_rpow_neg hd hsd)
  have hk10 : ∀ z, 0 ≤ k1 z := fun z => Set.indicator_nonneg
    (fun z _ => Real.rpow_nonneg (norm_nonneg _) _) z
  have hI0 : 0 ≤ ∫ z, k1 z := integral_nonneg hk10
  have hQ0 : 0 ≤ densityBound d L := (Real.exp_pos _).le.trans (exp_le_densityBound hd hL hLip hint 0)
  have hK0 : 0 ≤ potentialBound d s bds L := by
    unfold potentialBound
    exact mul_nonneg hb (by positivity)
  have hi := integrable_exp_of_integral_eq_one hint
  by_cases hint2 : Integrable fun y => bds * ‖x - y‖ ^ (-s) * Real.exp (b y)
  swap
  · rw [integral_undef hint2]; exact hK0
  -- the majorant `bds (e^{b(y)} + Q k₁(x − y))`
  have hmaj : ∀ y, bds * ‖x - y‖ ^ (-s) * Real.exp (b y) ≤
      bds * (Real.exp (b y) + densityBound d L * k1 (x - y)) := by
    intro y
    have h1 := RieszPoincare.Providers.TagEuclid.rpow_neg_le_one_add_indicator hs (x - y)
    have hq := exp_le_densityBound hd hL hLip hint y
    have hk := hk10 (x - y)
    have he := (Real.exp_pos (b y)).le
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hb
    calc ‖x - y‖ ^ (-s) * Real.exp (b y) ≤ (1 + k1 (x - y)) * Real.exp (b y) :=
          mul_le_mul_of_nonneg_right h1 he
      _ = Real.exp (b y) + k1 (x - y) * Real.exp (b y) := by ring
      _ ≤ Real.exp (b y) + k1 (x - y) * densityBound d L := by
          gcongr
      _ = Real.exp (b y) + densityBound d L * k1 (x - y) := by ring
  have hk1x : Integrable fun y => k1 (x - y) := hk1i.comp_sub_left x
  have hmaji : Integrable fun y => bds * (Real.exp (b y) + densityBound d L * k1 (x - y)) :=
    (hi.add (hk1x.const_mul _)).const_mul _
  refine (integral_mono hint2 hmaji hmaj).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add hi (hk1x.const_mul _), integral_const_mul, hint,
    integral_sub_left_eq_self (fun z => k1 z) volume x]
  rfl

/-- Carrier bridge: `ReferenceLaw (−b) 1 = ReferenceLaw 0 e^b`. -/
theorem bpRef_eq_referenceLaw (b : OneParticle d → ℝ) :
    bpRef b = ReferenceLaw (fun _ => 0) (fun x => Real.exp (b x)) := by
  unfold bpRef ReferenceLaw ReferencePartition
  simp

theorem physicalEnergy_nonneg {N : ℕ} (P : Measure (ParticleConfig d N))
    (f : ParticleConfig d N → ℝ) : 0 ≤ PhysicalEnergy P f :=
  integral_nonneg fun _ => sq_nonneg _

/-- **`thm:boundedprofile#converse`** (L214–L218, L4170–L4171). -/
theorem converse : ConverseStmt := by
  intro d s bds hP L κ α b hcl hnot N hN β hβ0 hC
  obtain ⟨hd, hs1, hs2, hb⟩ := hP
  obtain ⟨hL, hLip, hint, -⟩ := hcl
  obtain ⟨C, hC⟩ := hC
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 ≤ s := by linarith
  set q : OneParticle d → ℝ := fun x => Real.exp (b x) with hq
  have hqm : Measurable q := (Real.continuous_exp.comp hLip.continuous).measurable
  have hq0 : ∀ x, 0 ≤ q x := fun x => (Real.exp_pos _).le
  have hK : ∀ᵐ x, ∫ y, bds * ‖x - y‖ ^ (-s) * q y ≤ potentialBound d s bds L :=
    Filter.Eventually.of_forall fun x => kernel_potential_bound hd1 hL hs0 hs2 hb.le hLip hint x
  have htag := RieszPoincare.Providers.TagEuclid.pr_tag_euclid d hd s bds β
    (potentialBound d s bds L) hs1 hs2 hb N hN β hβ0 le_rfl q hqm hq0 hint hK
  have hbr : bpRef b = ReferenceLaw (fun _ => 0) q := bpRef_eq_referenceLaw b
  have hC' : ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      LawVariance (GibbsLaw (N := N) (ReferenceLaw (fun _ => 0) q) s (s * bds * β) 0) f ≤
        max C 0 * PhysicalEnergy
          (GibbsLaw (N := N) (ReferenceLaw (fun _ => 0) q) s (s * bds * β) 0) f := by
    intro f hf hfc
    have h := hC f hf hfc
    simp only [bpLaw, hbr] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (physicalEnergy_nonneg _ _))
  have h1 := htag.2 (max C 0) (le_max_right _ _) hC'
  apply hnot
  refine ⟨Real.exp (β * potentialBound d s bds L * (1 + Real.exp (β * potentialBound d s bds L)))
    * max C 0, ?_⟩
  intro h hh hhc
  rw [hbr]
  exact h1 h hh hhc

end RieszPoincare.Providers.BoundedProfile
