import RieszPoincare.Providers.WholeMicroLevel.Level
import RieszPoincare.Providers.WholeMicroLevel.Apply
import RieszPoincare.Providers.WholeMicroLevel.Asymptotics
import RieszPoincare.Providers.WholeMicroLevel.Arith
import RieszPoincare.Providers.WholeMicro.ExteriorField
import RieszPoincare.Providers.WholeMicro.Assembly
import RieszPoincare.Providers.WholeMain.ConfinementTail

set_option autoImplicit false

/-!
# `MicroLevelStep` and `sec:Rlocal#micro-exclusion` (L3205–L3329)

PROVIDER THEOREMS for the internal step `WholeMicro.MicroLevelStep` (per-level display
L3308–L3317) and, through the audited `WholeMicro.micro_of_steps`, for
`WholeMain.MicroExclusionStmt` (`sec:Rlocal#micro-exclusion`).

`microLevel` assembles:
* `eq:Rmicroparam` scale asymptotics (`micro_small`, from `microParam`): `r/ℓ`,
  `m_ℓ^{2s+4}/(Nℓ^s)` and `J m_ℓ ℓ` tend to zero uniformly over retained `r ≤ N^{-η}`;
* permitted widths (`widths`), exterior field (`exteriorField`), one-body oscillation
  (`oneBodyOsc`), `lem:dilute` (`applyDilute`, `Θ = 1`), violation probability
  (`violationProb`), center window (`centerWindow`, via `exists_tileViol`);
* the disintegration and per-width split (`perWidth_le`) and the width/tile summation
  (`level_sum`).
`M = 0` is trivial (`E_P[f² 1] ≤ E_P[f²] ≤ J^d r^{-d} E_P[f²]`).
-/

open MeasureTheory Real
open scoped ENNReal ContDiff

namespace RieszPoincare.Providers.WholeMicroLevel

open RieszPoincare.Providers.WholeMicro RieszPoincare.Providers.WholeMain
  RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeRmeso

variable {d N : ℕ}

lemma wholeLaw_isFinite (hd : 1 ≤ d) (hN : 1 ≤ N) {s b β : ℝ} (hs : 0 < s) (hb : 0 ≤ b)
    (hβ : 0 ≤ β) (V : OneParticle d → ℝ) : IsFiniteMeasure (wholeLaw d N s b β V) := by
  by_cases hint : Integrable fun x => Real.exp (-V x)
  · have := (Norm.gibbsLaw_isProbability (N := N) (by omega : 0 < d) hs
      (by positivity : 0 ≤ s * b * β) V hint).1
    infer_instance
  · rw [WholeRmeso.wholeLaw_eq_zero_of_not_integrable hN hint]; infer_instance

lemma measurableSet_microLevelEvent (K u : ℝ) (M N : ℕ) (a T : ℝ) (j : ℕ) :
    MeasurableSet (microLevelEvent (d := d) K u M N a T j) := by
  have hc : ∀ j' κ, Measurable fun X : ParticleConfig d N => cellCount j' κ X := by
    intro j' κ
    show Measurable fun X : ParticleConfig d N =>
      (Finset.univ.filter fun i => dyadicIndex j' (ParticlePosition X i) = κ).card
    exact measurable_card_filter fun i =>
      ((measurable_dyadicIndex' j').comp (TagEuclid.measurable_particlePosition i)).eq_const κ
  refine measurableSet_setOfPred.2 (Measurable.and ?_ (Measurable.and ?_ ?_))
  · exact measurableSet_setOfPred.1 (measurableSet_le (measurable_logMax a) measurable_const)
  · exact Measurable.exists fun κ => measurableSet_setOfPred.1
      ((hc j κ) (MeasurableSet.of_discrete (s := Set.Ioi (bulkCap K u M N j))))
  · exact Measurable.forall fun j' => Measurable.forall fun _ => Measurable.forall fun κ =>
      measurableSet_setOfPred.1
        ((hc j' κ) (MeasurableSet.of_discrete (s := Set.Iic (bulkCap K u M N j'))))

/-- **`MicroLevelStep`** (`sec:Rlocal#micro-exclusion`, per-level display L3308–L3317). -/
theorem microLevel : MicroLevelStep := by
  intro d s b B Lam hd hs1 hsd hb hLam z η hz hzη hη M K hK a ha T
  set u := wholeU d s with hu
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < s := by linarith
  have hsu : s < u := by rw [hu, wholeU]; linarith
  have hud : u < d := by rw [hu, wholeU]; linarith
  have hu0 : 0 < u := by linarith
  have hden : 0 < (2 * s + 4) * u - s := by nlinarith
  have hz0 : 0 < z := lt_trans (div_pos (by linarith) hden) hz
  have hη0 : 0 < η := hz0.trans hzη
  set α := z / η with hα
  have hα0 : 0 < α := div_pos hz0 hη0
  have hα1 : α < 1 := (div_lt_one hη0).2 hzη
  have hK0 : 0 ≤ K := by linarith
  rcases Nat.eq_zero_or_pos M with hM0 | hM1
  · -- `M = 0`
    subst hM0
    refine ⟨1, zero_le_one, 0, fun N _ hN2 β hβ _ V _ f hf hfc _ j _ _ => ?_⟩
    have hN1 : 1 ≤ N := by omega
    have := wholeLaw_isFinite (d := d) (N := N) (by omega) hN1 hs hb.le hβ V
    obtain ⟨Mf, hMf⟩ := hfc.exists_bound_of_continuous hf.continuous
    have hQi : Integrable (fun X => f X ^ 2) (wholeLaw d N s b β V) :=
      Integrable.of_bound (hf.continuous.measurable.pow_const 2).aestronglyMeasurable (Mf ^ 2)
        (Filter.Eventually.of_forall fun X => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have := hMf X; rw [Real.norm_eq_abs] at this
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2)
    have h1 := setIntegral_le_integral (s := microLevelEvent K u 0 N a T j) hQi
      (Filter.Eventually.of_forall fun X => sq_nonneg (f X))
    have hE : 0 ≤ PhysicalEnergy (wholeLaw d N s b β V) f := integral_nonneg fun X => sq_nonneg _
    have hQ0 : 0 ≤ ∫ X, f X ^ 2 ∂wholeLaw d N s b β V := integral_nonneg fun X => sq_nonneg _
    have hJ : 1 ≤ JJ j ^ d := one_le_pow₀ (one_le_JJ j)
    have hr : 1 ≤ (side j)⁻¹ ^ d := one_le_pow₀ ((one_le_inv₀ (side_pos j)).2 (side_le_one j))
    have hJr : 1 ≤ JJ j ^ d * (side j)⁻¹ ^ d := one_le_mul_of_one_le_of_one_le hJ hr
    simp only [pow_zero, mul_one, one_mul]
    have : 0 ≤ ell α j ^ 2 * PhysicalEnergy (wholeLaw d N s b β V) f := by positivity
    nlinarith
  -- `M ≥ 1`: the constants
  obtain ⟨c₀, C₁, hc₀, hC₁, hW⟩ := widths d u K α 5 M hu0.le hK0 hα0 hα1 (le_refl _)
  obtain ⟨Cef, hCef, hEF⟩ := exteriorField d s K M hd hs1 hsd hK0 α 5 c₀ C₁ hα0 hα1 le_rfl hc₀ hC₁
  obtain ⟨Cad, hCad, hAD⟩ := applyDilute d s 1 hd hs hsd zero_le_one
  obtain ⟨Cv, hCv, hVP⟩ := violationProb d u K M hu0 (by linarith) hM1 C₁ Cad hC₁ hCad
  set B' := max B 0 with hB'
  have hB'0 : 0 ≤ B' := le_max_right _ _
  set Cw := |T| + Real.sqrt d + u / a + 2 with hCw
  have hCw0 : 0 ≤ Cw := by positivity
  set Ct := 2 * Cw + 5 with hCt
  set Kv := Lam * (1 + Real.sqrt d * (Cw + 5)) * (4 * Real.sqrt d) with hKv
  have hKv0 : 0 ≤ Kv := by positivity
  set K₀ := b * B' * C₁ ^ (2 * s + 4) + C₁ * b * B' * Cef * (2 + M) + C₁ * Kv with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hdu : 0 < (d : ℝ) - u := by linarith
  set ε := min (1 / 2) (min ((1 / Cv) ^ (1 / ((d : ℝ) - u))) (1 / (2 * (K₀ + 1)))) with hε
  have hCv0 : 0 < Cv := by linarith
  have hε0 : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hε2 : ε ≤ (1 / Cv) ^ (1 / ((d : ℝ) - u)) := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ 1 / (2 * (K₀ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hK₀ε : K₀ * ε ≤ 1 / 2 := by
    calc K₀ * ε ≤ K₀ * (1 / (2 * (K₀ + 1))) := mul_le_mul_of_nonneg_left hε3 hK₀0
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨N₁, hsmall⟩ := micro_small hd hs1 hsd hz hzη hη ε hε0
  set C := max (max (64 * Cad * 5 ^ d) (4 * Cv * Ct ^ d)) Cv with hC
  refine ⟨C, le_trans (by positivity) (le_max_right _ _), max N₁ 2, ?_⟩
  intro N hN hN2 β hβ hβB V hV f hf hfc hfs j hret hrj
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hβB' : β ≤ B' := hβB.trans (le_max_left _ _)
  have hVc : Continuous V := hV.1.continuous
  have := wholeLaw_isFinite (d := d) (N := N) (by omega) hN1 hs hb.le hβ V
  obtain ⟨hr, hQ, hJm⟩ := hsmall N (le_trans (le_max_left _ _) hN) hN1 j hret hrj
  set i := tileLevel α j with hi
  have hij : i ≤ j := tileLevel_le hα0.le hα1.le j
  set ℓ := ell α j with hℓ
  have hℓi : ℓ = side i := rfl
  have hℓ0 : 0 < ℓ := ell_pos α j
  have hℓ1 : ℓ ≤ 1 := ell_le_one α j
  set m := mEll N u ℓ with hm
  have hm1 : 1 ≤ m := by
    have : 0 ≤ (N : ℝ) * ℓ ^ u := mul_nonneg hN0.le (Real.rpow_nonneg hℓ0.le _)
    rw [hm, mEll]; linarith
  have hj1 : 1 ≤ j := by
    by_contra hj0
    have hj : j = 0 := by omega
    have h1 : side j = 1 := by rw [hj]; simp [side]
    have h2 : (N : ℝ) ^ (-η) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < N)) (by linarith)
    linarith
  have h2r : 2 * side j ≤ ℓ := by
    have := (div_le_iff₀ hℓ0).1 (hr.trans hε1); linarith
  have hbase : Cv * (side j / side i) ^ ((d : ℝ) - u) ≤ 1 := by
    have h1 : (side j / ℓ) ^ ((d : ℝ) - u) ≤ ((1 / Cv) ^ (1 / ((d : ℝ) - u))) ^ ((d : ℝ) - u) :=
      Real.rpow_le_rpow (div_nonneg (side_pos j).le hℓ0.le) (hr.trans hε2) hdu.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdu.ne', Real.rpow_one] at h1
    rw [← hℓi]
    calc Cv * (side j / ℓ) ^ ((d : ℝ) - u) ≤ Cv * (1 / Cv) := mul_le_mul_of_nonneg_left h1 hCv0.le
      _ = 1 := by field_simp
  -- the scale quantities
  have hNℓ : 0 < (N : ℝ) * ℓ ^ s := mul_pos hN0 (Real.rpow_pos_of_pos hℓ0 s)
  have hQ0' : 0 ≤ m ^ (2 * s + 4) / (N * ℓ ^ s) :=
    div_nonneg (Real.rpow_nonneg (by linarith) _) hNℓ.le
  have hmu : (N : ℝ) * ℓ ^ u ≤ m := by rw [hm, mEll]; linarith
  -- the tile radius
  set R := |winRad d u a T j| + 1 with hR
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hRJ : R ≤ Cw * JJ j := winRad_le d T hu0.le ha j
  -- the per-width data
  set p := Cv * (side i / side j) ^ d * (Cv * (side j / side i) ^ ((d : ℝ) - u)) ^ M with hp
  have hp0 : 0 ≤ p := by
    rw [hp]
    have := (side_pos i).le; have := (side_pos j).le
    have : 0 ≤ (side j / side i) ^ ((d : ℝ) - u) := Real.rpow_nonneg (by positivity) _
    positivity
  have hQε' : b * B' * C₁ ^ (2 * s + 4) * (m ^ (2 * s + 4) / (N * ℓ ^ s)) ≤ 1 := by
    have h1 : b * B' * C₁ ^ (2 * s + 4) ≤ K₀ := by
      have : 0 ≤ C₁ * b * B' * Cef * (2 + M) := by positivity
      have : 0 ≤ C₁ * Kv := mul_nonneg hC₁ hKv0
      rw [hK₀]; linarith
    have h2 := mul_le_mul h1 hQ hQ0' hK₀0
    linarith
  have hlam : ∀ w : ℝ, ℓ ≤ w → ∀ n : ℕ, (n : ℝ) ≤ C₁ * m →
      b * β / N * (n : ℝ) ^ (2 * s + 4) ≤ w ^ s := fun w hw n hn =>
    lam_le hb hβ hβB' hN0 hC₁ hm1 hℓ0 hw hs (Nat.cast_nonneg n) hn hQε'
  set Bef := Cef * (m ^ (s + 1) + M) / (N * ℓ ^ s) + Cef * ℓ ^ (u - s) with hBef
  have hBef0 : 0 ≤ Bef := by
    rw [hBef]
    have h1 : 0 ≤ m ^ (s + 1) := Real.rpow_nonneg (by linarith) _
    have h2 : 0 ≤ ℓ ^ (u - s) := Real.rpow_nonneg hℓ0.le _
    have h3 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have h4 : 0 ≤ Cef * (m ^ (s + 1) + M) := mul_nonneg hCef (add_nonneg h1 h3)
    exact add_nonneg (div_nonneg h4 hNℓ.le) (mul_nonneg hCef h2)
  have hmBef : m * Bef ≤ Cef * (2 + M) * (m ^ (2 * s + 4) / (N * ℓ ^ s)) :=
    mBef_le M hN0 hm1 hℓ0 hs hCef hmu
  -- applying `level_sum`
  have hlevel := level_sum (P := wholeLaw d N s b β V) hf hfc
    (ev := microLevelEvent K u M N a T j) (i := i) (tileBox d i R)
    (fun τ w X => permitted K u M N j (cellCenter i τ) (w / 2) (5 * ell α j / 2)
      (c₀ * ell α j / mEll N u (ell α j)) (C₁ * mEll N u (ell α j)) X)
    (fun τ X => tileViol K u M N i j τ X)
    (fun τ => measurableSet_permitted K u M N j (cellCenter i τ) _ _ _)
    (fun τ => (measurable_tileViol K u M N i j τ N).setOf) hCad hp0 ?cov ?pw
  case cov =>
    intro X hX
    obtain ⟨τ, hτ, hv⟩ := exists_tileViol hu0.le hK ha hN1 hij hX
    exact ⟨τ, hτ, hv, hW N j hj1 X hX.2.2 (cellCenter i τ)⟩
  case pw =>
    exact micro_pw hd hN1 hs hb hβ hβB' hLam hV hf hfc hfs hℓi hℓ1 hC₁ hCef hCad hCv0.le hCw0
      hKv hK₀ hε0 hK₀ε hm1 hQ hJm hR0 hRJ hbase hlam hmBef hBef0 hAD
      (fun n κ c w h3 hn hb' ψ hψm hψ0 hd' => hVP N n i j hij κ c w h3 hn hb' ψ hψm hψ0 hd')
      (fun c w hw X hX y y' hy hy' => hEF N j hN1 hj1 h2r c w hw X hX y y' hy hy')
  -- the final constants
  refine hlevel.trans ?_
  rw [hℓi]
  have hsi : 0 < side i := side_pos i
  have hE : 0 ≤ PhysicalEnergy (wholeLaw d N s b β V) f := integral_nonneg fun X => sq_nonneg _
  have hQ0 : 0 ≤ ∫ X, f X ^ 2 ∂wholeLaw d N s b β V := integral_nonneg fun X => sq_nonneg _
  have hT : ((tileBox d i R).card : ℝ) ≤ (Ct * JJ j / side i) ^ d := by
    refine (card_tileBox_le hR0).trans (pow_le_pow_left₀ (by positivity) ?_ d)
    apply div_le_div_of_nonneg_right _ hsi.le
    have := one_le_JJ j
    have e : Ct * JJ j = 2 * (Cw * JJ j) + 5 * JJ j := by rw [hCt]; ring
    rw [e]; linarith
  set x := (side j / side i) ^ ((d : ℝ) - u) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg (div_nonneg (side_pos j).le hsi.le) _
  have h1 : 64 * Cad * 5 ^ d * side i ^ 2 * PhysicalEnergy (wholeLaw d N s b β V) f ≤
      C * side i ^ 2 * PhysicalEnergy (wholeLaw d N s b β V) f := by
    have h64 : 64 * Cad * 5 ^ d ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    have hnn : 0 ≤ side i ^ 2 * PhysicalEnergy (wholeLaw d N s b β V) f :=
      mul_nonneg (sq_nonneg _) hE
    calc 64 * Cad * 5 ^ d * side i ^ 2 * PhysicalEnergy (wholeLaw d N s b β V) f
        = (64 * Cad * 5 ^ d) * (side i ^ 2 * PhysicalEnergy (wholeLaw d N s b β V) f) := by ring
      _ ≤ C * (side i ^ 2 * PhysicalEnergy (wholeLaw d N s b β V) f) :=
          mul_le_mul_of_nonneg_right h64 hnn
      _ = _ := by ring
  have h2 : 4 * p * ((tileBox d i R).card : ℝ) ≤
      C * JJ j ^ d * (side j)⁻¹ ^ d * (C * x) ^ M := by
    have hCv' : Cv ≤ C := le_max_right _ _
    have hCt' : 4 * Cv * Ct ^ d ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    have hpow : (Cv * x) ^ M ≤ (C * x) ^ M :=
      pow_le_pow_left₀ (mul_nonneg hCv0.le hx0) (mul_le_mul_of_nonneg_right hCv' hx0) M
    have e : (side i / side j) ^ d * (Ct * JJ j / side i) ^ d =
        Ct ^ d * JJ j ^ d * (side j)⁻¹ ^ d := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]
      congr 1
      have := side_pos j
      field_simp
    have hJ0 : 0 ≤ JJ j ^ d * (side j)⁻¹ ^ d :=
      mul_nonneg (pow_nonneg (JJ_pos j).le d) (pow_nonneg (inv_nonneg.2 (side_pos j).le) d)
    calc 4 * p * ((tileBox d i R).card : ℝ)
        ≤ 4 * p * (Ct * JJ j / side i) ^ d :=
          mul_le_mul_of_nonneg_left hT (mul_nonneg (by norm_num) hp0)
      _ = 4 * Cv * ((side i / side j) ^ d * (Ct * JJ j / side i) ^ d) * (Cv * x) ^ M := by
          rw [hp]; ring
      _ = (4 * Cv * Ct ^ d) * (JJ j ^ d * (side j)⁻¹ ^ d) * (Cv * x) ^ M := by rw [e]; ring
      _ ≤ C * (JJ j ^ d * (side j)⁻¹ ^ d) * (C * x) ^ M := by gcongr
      _ = C * JJ j ^ d * (side j)⁻¹ ^ d * (C * x) ^ M := by ring
  have h3 := mul_le_mul_of_nonneg_right h2 hQ0
  linarith

/-- **`sec:Rlocal#micro-exclusion`** (`MicroExclusionStmt`), from `microLevel` and the audited
final summation `micro_of_steps`. -/
theorem microExclusion : MicroExclusionStmt := micro_of_steps microLevel

end RieszPoincare.Providers.WholeMicroLevel
