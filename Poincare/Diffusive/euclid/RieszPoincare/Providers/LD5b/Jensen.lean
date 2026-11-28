import RieszPoincare.Providers.BPLimit.Interfaces
import RieszPoincare.Providers.EuclidMacro.UpperBound
import RieszPoincare.Providers.TagEuclid.Kernel

set_option autoImplicit false

/-!
# LD-5b `BPLimit.BPJensenBoundStep` (E-61)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, L3978–L4003.

`bpJensenBound : BPLimit.BPJensenBoundStep`.


* `C_g := b_{d,s}(|B₁| + ∫_{B₁}|z|^{-s})` (`ballPotBound`).  Splitting `|z| < 1` / `|z| ≥ 1`
  (`TagEuclid.rpow_neg_le_one_add_indicator`) gives `sup_y ∫_{B(x,1)} g(z−y) dz ≤ C_g`
  (`lintegral_ball_rieszG_le`); Tonelli with `∫ρ ≤ 1` gives `∫_{B(x,1)} g*ρ ≤ C_g`
  (`lintegral_ball_rieszConv_le`).  The Bochner junk value `0` of `rieszConv` is `≤` the
  lower integral, so the bound survives it.
* Jensen on the normalised ball, in tangent-line form `e^u ≥ e^m(1 + u − m)` (as in
  `EuclidMacro.fixedPoint_le_exp_mul`): `∫_{B(x,1)} e^{−βG} ≥ |B₁| e^{−βC_g/|B₁|}`
  (`ofReal_ballVol_mul_exp_le`).
* With `Ψ(y) ≥ Ψ(x) − L⁺` on `B(x,1)` and `∫_{B(x,1)} ρ ≤ μ(ℝ^d) ≤ 1`, every `x` has
  `c e^{Ψ(x)} ≤ C_* := |B₁|^{-1} e^{L⁺ + B⁺C_g/|B₁|}`; since `g*ρ ≥ 0` (junk value included),
  `ρ ≤ C_*` a.e., and `μ = ρ·dx ≤ C_*·dx`.
`C_*` depends only on `d, s, b_{d,s}, B, L`.  The case `c ≤ 0` (in particular `μ = 0`) is trivial.

Proof-route note: `PFixedScale.pUniformDensityBound` and `BoundedProfile.kernel_potential_bound`
are not applicable verbatim (they assume a normalised reference density / a fixed-point equation);
their patterns (ball split of `|z|^{-s}`, tangent-line Jensen, Tonelli) are re-authored here, with
the audited helpers `EuclidMacro.{rieszG_nonneg, measurable_rieszG, rieszConv_nonneg,
measurable_rieszConv, ofReal_rieszConv}` and `TagEuclid.{integrableOn_ball_rpow_neg,
rpow_neg_le_one_add_indicator}` reused.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace RieszPoincare.Providers.LD5b

open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.BPLimit
open RieszPoincare.EuclidMacro
open RieszPoincare.Providers.PFixedScale (pertWell)

variable {d : ℕ}

/-- `|B₁|`, the volume of the unit ball. -/
noncomputable def ballVol (d : ℕ) : ℝ := (volume (ball (0 : OneParticle d) 1)).toReal

/-- `C_g = b_{d,s}(|B₁| + ∫_{B₁}|z|^{-s} dz)`. -/
noncomputable def ballPotBound (d : ℕ) (s bds : ℝ) : ℝ :=
  bds * (ballVol d + ∫ z, (ball (0 : OneParticle d) 1).indicator (fun z => ‖z‖ ^ (-s)) z)

lemma ballVol_pos : 0 < ballVol d :=
  ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

lemma volume_ball_eq_ofReal (x : OneParticle d) :
    volume (ball x 1) = ENNReal.ofReal (ballVol d) := by
  rw [Measure.addHaar_ball_center, ballVol, ENNReal.ofReal_toReal measure_ball_lt_top.ne]

lemma ballPotBound_nonneg {s bds : ℝ} (hb : 0 ≤ bds) : 0 ≤ ballPotBound d s bds :=
  mul_nonneg hb (add_nonneg ballVol_pos.le (integral_nonneg fun z =>
    Set.indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg z) _) z))

/-- `∫_{B(x,1)} g(z − y) dz ≤ C_g` for every `x, y`. -/
lemma lintegral_ball_rieszG_le (hd : 1 ≤ d) {s bds : ℝ} (hs : 0 ≤ s) (hsd : s < d)
    (hb : 0 ≤ bds) (x y : OneParticle d) :
    ∫⁻ z in ball x 1, ENNReal.ofReal (rieszG s bds (z - y)) ≤
      ENNReal.ofReal (ballPotBound d s bds) := by
  set k1 : OneParticle d → ℝ := (ball (0 : OneParticle d) 1).indicator (fun z => ‖z‖ ^ (-s))
    with hk1
  have hk1i : Integrable k1 :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (RieszPoincare.Providers.TagEuclid.integrableOn_ball_rpow_neg hd hsd)
  have hk10 : ∀ z, 0 ≤ k1 z := fun z => Set.indicator_nonneg
    (fun z _ => Real.rpow_nonneg (norm_nonneg _) _) z
  have hk1m : Measurable k1 := (measurable_norm.pow_const _).indicator measurableSet_ball
  have hpt : ∀ z, ENNReal.ofReal (rieszG s bds (z - y)) ≤
      ENNReal.ofReal bds + ENNReal.ofReal bds * ENNReal.ofReal (k1 (z - y)) := by
    intro z
    rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add hb (mul_nonneg hb (hk10 _))]
    apply ENNReal.ofReal_le_ofReal
    have h1 := RieszPoincare.Providers.TagEuclid.rpow_neg_le_one_add_indicator hs (z - y)
    have h2 := mul_le_mul_of_nonneg_left h1 hb
    unfold rieszG
    linarith
  have hI0 : 0 ≤ ∫ z, k1 z := integral_nonneg hk10
  calc ∫⁻ z in ball x 1, ENNReal.ofReal (rieszG s bds (z - y))
      ≤ ∫⁻ z in ball x 1, (ENNReal.ofReal bds + ENNReal.ofReal bds * ENNReal.ofReal (k1 (z - y))) :=
        lintegral_mono hpt
    _ = (∫⁻ z in ball x 1, ENNReal.ofReal bds) +
          ∫⁻ z in ball x 1, ENNReal.ofReal bds * ENNReal.ofReal (k1 (z - y)) :=
        lintegral_add_left measurable_const _
    _ ≤ (∫⁻ z in ball x 1, ENNReal.ofReal bds) +
          ∫⁻ z, ENNReal.ofReal bds * ENNReal.ofReal (k1 (z - y)) :=
        add_le_add le_rfl (setLIntegral_le_lintegral _ _)
    _ = ENNReal.ofReal bds * ENNReal.ofReal (ballVol d) +
          ENNReal.ofReal bds * ENNReal.ofReal (∫ z, k1 z) := by
        have hm : Measurable fun z => ENNReal.ofReal (k1 (z - y)) :=
          (hk1m.comp (measurable_id.sub_const y)).ennreal_ofReal
        rw [setLIntegral_const, volume_ball_eq_ofReal, lintegral_const_mul _ hm,
          lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (k1 z)) y,
          ofReal_integral_eq_lintegral_ofReal hk1i (ae_of_all _ hk10)]
    _ = ENNReal.ofReal (ballPotBound d s bds) := by
        rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul hb,
          ← ENNReal.ofReal_add (mul_nonneg hb ballVol_pos.le) (mul_nonneg hb hI0), ← mul_add]
        rfl

/-- `∫_{B(x,1)} g*ρ ≤ C_g` for a nonnegative measurable `ρ` with `∫ρ ≤ 1` (Tonelli).  The
Bochner junk value `0` of `rieszConv` is bounded by the lower integral. -/
lemma lintegral_ball_rieszConv_le (hd : 1 ≤ d) {s bds : ℝ} (hs : 0 ≤ s) (hsd : s < d)
    (hb : 0 ≤ bds) {ρ : OneParticle d → ℝ} (hρ : Measurable ρ) (hρ0 : ∀ x, 0 ≤ ρ x)
    (hρ1 : ∫⁻ y, ENNReal.ofReal (ρ y) ≤ 1) (x : OneParticle d) :
    ∫⁻ z in ball x 1, ENNReal.ofReal (rieszConv s bds ρ z) ≤
      ENNReal.ofReal (ballPotBound d s bds) := by
  have hpt : ∀ z, ENNReal.ofReal (rieszConv s bds ρ z) ≤
      ∫⁻ y, ENNReal.ofReal (rieszG s bds (z - y)) * ENNReal.ofReal (ρ y) := by
    intro z
    by_cases hi : Integrable (fun y => rieszG s bds (z - y) * ρ y)
    · exact (ofReal_rieszConv hb hρ0 z hi).le
    · have h0 : rieszConv s bds ρ z = 0 := integral_undef hi
      rw [h0, ENNReal.ofReal_zero]
      exact bot_le
  have hG : Measurable fun p : OneParticle d × OneParticle d =>
      ENNReal.ofReal (rieszG s bds (p.1 - p.2)) :=
    ((measurable_rieszG s bds).comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  calc ∫⁻ z in ball x 1, ENNReal.ofReal (rieszConv s bds ρ z)
      ≤ ∫⁻ z in ball x 1, ∫⁻ y, ENNReal.ofReal (rieszG s bds (z - y)) * ENNReal.ofReal (ρ y) :=
        lintegral_mono hpt
    _ = ∫⁻ y, ∫⁻ z in ball x 1,
          ENNReal.ofReal (rieszG s bds (z - y)) * ENNReal.ofReal (ρ y) :=
        lintegral_lintegral_swap (hG.mul (hρ.ennreal_ofReal.comp measurable_snd)).aemeasurable
    _ = ∫⁻ y, ENNReal.ofReal (ρ y) *
          ∫⁻ z in ball x 1, ENNReal.ofReal (rieszG s bds (z - y)) := by
        refine lintegral_congr fun y => ?_
        have hm : Measurable fun z => ENNReal.ofReal (rieszG s bds (z - y)) :=
          ((measurable_rieszG s bds).comp (measurable_id.sub_const y)).ennreal_ofReal
        rw [lintegral_mul_const _ hm, mul_comm]
    _ ≤ ∫⁻ y, ENNReal.ofReal (ρ y) * ENNReal.ofReal (ballPotBound d s bds) := by
        refine lintegral_mono fun y => ?_
        gcongr
        exact lintegral_ball_rieszG_le hd hs hsd hb x y
    _ = (∫⁻ y, ENNReal.ofReal (ρ y)) * ENNReal.ofReal (ballPotBound d s bds) :=
        lintegral_mul_const _ hρ.ennreal_ofReal
    _ ≤ 1 * ENNReal.ofReal (ballPotBound d s bds) := by gcongr
    _ = ENNReal.ofReal (ballPotBound d s bds) := one_mul _

/-- Jensen on `B(x,1)` (tangent-line form): if `G ≥ 0` is measurable with
`∫_{B(x,1)} G ≤ K`, then `|B₁| e^{−βK/|B₁|} ≤ ∫_{B(x,1)} e^{−βG}`. -/
lemma ofReal_ballVol_mul_exp_le {G : OneParticle d → ℝ} (hGm : Measurable G)
    (hG0 : ∀ y, 0 ≤ G y) {K β : ℝ} (hK : 0 ≤ K) (hβ : 0 ≤ β) (x : OneParticle d)
    (hGK : ∫⁻ y in ball x 1, ENNReal.ofReal (G y) ≤ ENNReal.ofReal K) :
    ENNReal.ofReal (ballVol d * Real.exp (-β * K / ballVol d)) ≤
      ∫⁻ y in ball x 1, ENNReal.ofReal (Real.exp (-β * G y)) := by
  set V := ballVol d with hVdef
  have hV : 0 < V := ballVol_pos
  have hBV : volume.real (ball x 1) = V := by
    rw [Measure.real, volume_ball_eq_ofReal, ENNReal.toReal_ofReal hV.le]
  have hGi : IntegrableOn G (ball x 1) := by
    refine ⟨hGm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hG0)]
    exact hGK.trans_lt ENNReal.ofReal_lt_top
  set I := ∫ y in ball x 1, G y with hIdef
  have hI : I ≤ K := by
    have h := ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ hG0)
    rw [← hIdef] at h
    rw [← h] at hGK
    exact (ENNReal.ofReal_le_ofReal_iff hK).1 hGK
  set m := I / V with hmdef
  have hmV : m * V = I := by rw [hmdef]; field_simp
  have hEm : Measurable fun y => Real.exp (-β * G y) :=
    Real.measurable_exp.comp (hGm.const_mul (-β))
  have hexpi : IntegrableOn (fun y => Real.exp (-β * G y)) (ball x 1) := by
    refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono'
      hEm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith [hG0 y]
  have htan : ∀ y, Real.exp (-β * m) * (1 + β * m) - Real.exp (-β * m) * β * G y ≤
      Real.exp (-β * G y) := by
    intro y
    have h1 := Real.add_one_le_exp (-β * G y - -β * m)
    have e : Real.exp (-β * G y) = Real.exp (-β * m) * Real.exp (-β * G y - -β * m) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    have hpos := Real.exp_pos (-β * m)
    nlinarith
  have hc : IntegrableOn (fun _ : OneParticle d => Real.exp (-β * m) * (1 + β * m)) (ball x 1) :=
    integrableOn_const measure_ball_lt_top.ne
  have hli : IntegrableOn (fun y => Real.exp (-β * m) * (1 + β * m) -
      Real.exp (-β * m) * β * G y) (ball x 1) :=
    hc.sub (hGi.const_mul _)
  have hlin : ∫ y in ball x 1, (Real.exp (-β * m) * (1 + β * m) - Real.exp (-β * m) * β * G y)
      = V * Real.exp (-β * m) := by
    rw [integral_sub hc (hGi.const_mul _),
      setIntegral_const, integral_const_mul, ← hIdef, smul_eq_mul, hBV, ← hmV]
    ring
  have hJ : V * Real.exp (-β * m) ≤ ∫ y in ball x 1, Real.exp (-β * G y) := by
    rw [← hlin]
    exact setIntegral_mono hli hexpi htan
  have hmK : m ≤ K / V := div_le_div_of_nonneg_right hI hV.le
  have hexp : Real.exp (-β * K / V) ≤ Real.exp (-β * m) := by
    rw [Real.exp_le_exp, neg_mul, neg_mul, neg_div, neg_le_neg_iff, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hmK hβ
  rw [← ofReal_integral_eq_lintegral_ofReal hexpi (ae_of_all _ fun y => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hexp hV.le).trans hJ)

/-- **LD-5b** `BPLimit.BPJensenBoundStep` (L3978–L4003), with
`C = |B₁|^{-1} exp(L⁺ + B⁺ C_g / |B₁|)`. -/
theorem bpJensenBound : BPJensenBoundStep := by
  intro d s bds hP B L
  obtain ⟨hd, hs1, hsd, hb⟩ := hP
  have hd1 : 1 ≤ d := by omega
  have hs0 : 0 ≤ s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hV : 0 < ballVol d := ballVol_pos
  have hCg : 0 ≤ ballPotBound d s bds := ballPotBound_nonneg hb.le
  refine ⟨Real.exp (max L 0 + max B 0 * ballPotBound d s bds / ballVol d) / ballVol d,
    by positivity, ?_⟩
  intro β hβ0 hβB μ hμ1 hac c Ψ hΨ hΨ0 hρ
  set V := ballVol d with hVdef
  set Cg := ballPotBound d s bds with hCgdef
  set Cs := Real.exp (max L 0 + max B 0 * Cg / V) / V with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  have : IsFiniteMeasure μ := ⟨lt_of_le_of_lt hμ1 ENNReal.one_lt_top⟩
  set ρ : OneParticle d → ℝ := fun x => (μ.rnDeriv volume x).toReal with hρdef
  have hρm : Measurable ρ := (Measure.measurable_rnDeriv μ volume).ennreal_toReal
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => ENNReal.toReal_nonneg
  have hρ1 : ∫⁻ y, ENNReal.ofReal (ρ y) ≤ 1 :=
    (lintegral_mono fun y => ENNReal.ofReal_toReal_le).trans
      (Measure.lintegral_rnDeriv_le.trans hμ1)
  set G := rieszConv s bds ρ with hGdef
  have hGm : Measurable G := (measurable_rieszConv hρm).measurable
  have hG0 : ∀ x, 0 ≤ G x := rieszConv_nonneg hb.le hρ0
  have hfin : ∀ᵐ x ∂volume, ENNReal.ofReal (ρ x) = μ.rnDeriv volume x :=
    (Measure.rnDeriv_lt_top μ volume).mono fun x hx => ENNReal.ofReal_toReal hx.ne
  have hρeq : ∀ᵐ x ∂volume, ρ x = c * Real.exp (Ψ x - β * G x) := by
    filter_upwards [hρ] with x hx
    rw [hx]
    simp only [pertWell, zero_sub, neg_neg]
  -- the Jensen bound `c e^{Ψ(x)} ≤ C_*` at every `x`
  have hkey : ∀ x, c * Real.exp (Ψ x) ≤ Cs := by
    intro x
    rcases le_or_gt c 0 with hc | hc
    · exact (mul_nonpos_of_nonpos_of_nonneg hc (Real.exp_pos _).le).trans hCs0
    set L' := max L 0 with hL'
    have hΨx : ∀ y ∈ ball x 1, Ψ x - L' ≤ Ψ y := by
      intro y hy
      have h1 := hΨ.dist_le_mul y x
      rw [Real.dist_eq, Real.coe_toNNReal'] at h1
      have hy' : dist y x < 1 := hy
      have h2 : L' * dist y x ≤ L' :=
        mul_le_of_le_one_right (le_max_right L 0) hy'.le
      have h3 := (abs_le.1 (h1.trans h2)).1
      linarith
    have hlow : ∀ᵐ y ∂volume, y ∈ ball x 1 →
        ENNReal.ofReal (c * Real.exp (Ψ x - L')) * ENNReal.ofReal (Real.exp (-β * G y)) ≤
          μ.rnDeriv volume y := by
      filter_upwards [hρeq, hfin] with y hy hy2 hyB
      rw [← hy2, hy, ← ENNReal.ofReal_mul (mul_nonneg hc.le (Real.exp_pos _).le)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      rw [Real.exp_le_exp]
      linarith [hΨx y hyB]
    have hint : ENNReal.ofReal (c * Real.exp (Ψ x - L')) *
        ∫⁻ y in ball x 1, ENNReal.ofReal (Real.exp (-β * G y)) ≤ 1 := by
      have hm : Measurable fun y => ENNReal.ofReal (Real.exp (-β * G y)) :=
        (Real.measurable_exp.comp (hGm.const_mul (-β))).ennreal_ofReal
      rw [← lintegral_const_mul _ hm]
      calc ∫⁻ y in ball x 1,
            ENNReal.ofReal (c * Real.exp (Ψ x - L')) * ENNReal.ofReal (Real.exp (-β * G y))
          ≤ ∫⁻ y in ball x 1, μ.rnDeriv volume y :=
            setLIntegral_mono_ae (Measure.measurable_rnDeriv μ volume).aemeasurable hlow
        _ ≤ μ (ball x 1) := Measure.setLIntegral_rnDeriv_le _
        _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
        _ ≤ 1 := hμ1
    have hJ := ofReal_ballVol_mul_exp_le hGm hG0 hCg hβ0 x
      (lintegral_ball_rieszConv_le hd1 hs0 hsd hb.le hρm hρ0 hρ1 x)
    have h2 : ENNReal.ofReal (c * Real.exp (Ψ x - L') * (V * Real.exp (-β * Cg / V))) ≤ 1 := by
      rw [ENNReal.ofReal_mul (mul_nonneg hc.le (Real.exp_pos _).le)]
      exact (mul_le_mul' le_rfl hJ).trans hint
    rw [ENNReal.ofReal_le_one] at h2
    have e1 : c * Real.exp (Ψ x) * V =
        c * Real.exp (Ψ x - L') * (V * Real.exp (-β * Cg / V)) *
          Real.exp (L' + β * Cg / V) := by
      have : Real.exp (Ψ x) =
          Real.exp (Ψ x - L') * Real.exp (-β * Cg / V) * Real.exp (L' + β * Cg / V) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [this]
      ring
    have h3 : Real.exp (L' + β * Cg / V) ≤ Real.exp (max L 0 + max B 0 * Cg / V) := by
      rw [Real.exp_le_exp]
      have : β * Cg / V ≤ max B 0 * Cg / V := by
        gcongr
        exact hβB.trans (le_max_left _ _)
      linarith
    rw [hCs, le_div_iff₀ hV, e1]
    calc c * Real.exp (Ψ x - L') * (V * Real.exp (-β * Cg / V)) * Real.exp (L' + β * Cg / V)
        ≤ 1 * Real.exp (L' + β * Cg / V) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ ≤ Real.exp (max L 0 + max B 0 * Cg / V) := by rw [one_mul]; exact h3
  -- `ρ ≤ C_*` a.e., using `g*ρ ≥ 0` (junk value included)
  have hbound : ∀ᵐ x ∂volume, μ.rnDeriv volume x ≤ ENNReal.ofReal Cs := by
    filter_upwards [hρeq, hfin] with x hx hx2
    rw [← hx2, hx]
    apply ENNReal.ofReal_le_ofReal
    rcases le_or_gt c 0 with hc | hc
    · exact (mul_nonpos_of_nonpos_of_nonneg hc (Real.exp_pos _).le).trans hCs0
    · calc c * Real.exp (Ψ x - β * G x) ≤ c * Real.exp (Ψ x) := by
            refine mul_le_mul_of_nonneg_left ?_ hc.le
            rw [Real.exp_le_exp]
            nlinarith [hG0 x]
        _ ≤ Cs := hkey x
  calc μ = volume.withDensity (μ.rnDeriv volume) :=
        (Measure.withDensity_rnDeriv_eq μ volume hac).symm
    _ ≤ volume.withDensity (fun _ => ENNReal.ofReal Cs) := withDensity_mono hbound
    _ = ENNReal.ofReal Cs • (volume : Measure (OneParticle d)) := withDensity_const _

end RieszPoincare.Providers.LD5b
