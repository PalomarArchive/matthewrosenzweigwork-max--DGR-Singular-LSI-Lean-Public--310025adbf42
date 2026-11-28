import RieszPoincare.Providers.LD1M.Moment
import RieszPoincare.Providers.LD1M.Annulus
import RieszPoincare.Providers.BPLimit.Hess
import RieszPoincare.Providers.PShear.Main

set_option autoImplicit false

/-!
# LD-1M: `BPLimit.BPShearMomentModStep`, proved

`bpShearMomentMod : BPShearMomentModStep` (source L3780–L3802, gradient-modulus alternative,


The BP law is the Gibbs law of the well `0 − b` with coupling `β b_{d,s} s` (`bpLaw_eq_zero_sub`).
Under `ModulusAlt` and the smooth class, `b` is a `SmoothBackground d L α` (`smoothBackground_of_mod`:
`‖Db‖ ≤ L` from the Lipschitz bound, the global Hölder bound restricted to `dist < 1`).
* **`t`-moment** (`tMoment_neg`): `(β/N²) E[f² ∑_{i≠j}|z|^{-t}] ≤ (β/N) E[f² closePairSum₀]
  + β c₁^{-t} E f²` (`EuclidMacroCore.distinctPairSum_le`, `PShear.shear_pt`), with the close
  pairs bounded by `closePairMoment` (`Moment.lean`, the lam-free `a = 0` copy of
  `PShear.pWeightedForce_at`, no `softmaxMean` term).  The final integral manipulation is
  copy-adapted from the same-root integrated `RieszPoincare/Providers/PShear/Main.lean`
  (`pGlobalShearMoment`, file sha256
  8d210acc62d1f15d3ac5d0e43d10ea9a916d60c9769f57789e01ef1dd301a491), lines `hfi`, `hpt`, `hm2`,
  `hβN` and the `calc`.  Substitutions: `pWeightedForce_at`/`perturbedTailWell_of_norm` ↦
  `closePairMoment` (`hW`); `macroLaw d N s b β V` ↦ the Gibbs law of `0 − w`; the `IA`-term and
  `pFirstMoment_bound` deleted (`hIA`, `h2`, `shear_arith` ↦ the inline `hfinal`); `hfi` from
  `integrable_gibbs_of_vanish` with the well `0 − w`.
* **Annulus** (`annulus_neg`): `Annulus.shearPert_aux` at `V₀ = 0`, `Λ = 0`, `G = 0`,
  `t₀ = t` (the background IBP with constant covariance `|A_R| n/(n+1)`), whose global-shear
  moment `(β/N) E[f² ∑_{i≠j}|z|^{-t}]` is absorbed by `tMoment_neg`; integrability for every
  `β ≥ 0` from `BPLimit.integrable_sq_pairNegT`.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.LD1M

open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.BPLimit
open RieszPoincare.Providers.WholeMain (testMeasure)
open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore RieszPoincare.EuclidFourier
open RieszPoincare.WholeTail RieszPoincare.Providers.Rperturb
open RieszPoincare.Providers.PShear (shear_pt)
open RieszPoincare.EuclidLimReg (distinctPairSum_nonneg)

/-- Under the modulus alternative a smooth-class profile is a smooth background. -/
lemma smoothBackground_of_mod {d : ℕ} {s L κ α C₁ : ℝ} {b : OneParticle d → ℝ}
    (hbc : SmoothBPClass s L κ α C₁ b) (hM : ModulusAlt s L α b) :
    SmoothBackground d L α b := by
  obtain ⟨hbs, ⟨hL, hLip, -, -⟩, -⟩ := hbc
  refine ⟨hbs, fun x => ?_, fun hα x y _ => (hM.2.2.2 hα).2 x y⟩
  have := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hLip
  rwa [Real.coe_toNNReal _ hL] at this

/-- `bpLaw` is the Gibbs law of the well `0 − b` with coupling `β b_{d,s} s`. -/
lemma bpLaw_eq_zero_sub {d : ℕ} (N : ℕ) (s bds β : ℝ) (b : OneParticle d → ℝ) :
    bpLaw d N s bds β b =
      GibbsLaw (N := N) (ReferenceLaw (fun x => 0 - b x) (fun _ => 1)) s (β * bds * s) 0 := by
  have e : (fun x => (0 : ℝ) - b x) = fun x => -b x := funext fun x => zero_sub _
  rw [e, show β * bds * s = s * bds * β by ring]

/-- **The `t`-moment for the well `0 − w`** (`eq:eumoment` under the modulus alternative). -/
theorem tMoment_neg {d : ℕ} {s b B L α t : ℝ} (hd2 : 2 ≤ d) (hs : (d : ℝ) - 2 < s)
    (hsd : s < d) (hb : 0 < b) (hB : 0 ≤ B) (hL : 0 ≤ L) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hsαt : s + 1 - α < t) (htd : t < d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ), 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ w : OneParticle d → ℝ, SmoothBackground d L α w →
    ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ENNReal.ofReal (β / (N : ℝ) ^ 2) * ∫⁻ X, ENNReal.ofReal (f X ^ 2 * distinctPairSum t X)
          ∂(GibbsLaw (N := N) (ReferenceLaw (fun x => 0 - w x) (fun _ => 1)) s (β * b * s) 0)
        ≤ ENNReal.ofReal (K * (∫ X, f X ^ 2
            ∂(GibbsLaw (N := N) (ReferenceLaw (fun x => 0 - w x) (fun _ => 1)) s (β * b * s) 0) +
          PhysicalEnergy
            (GibbsLaw (N := N) (ReferenceLaw (fun x => 0 - w x) (fun _ => 1)) s (β * b * s) 0) f)) := by
  obtain ⟨c₁, C, hc₁, hC, hW⟩ := closePairMoment hd2 hs hsd hb hB hL hα0 hα1 hsαt htd
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  have ht0 : 0 ≤ t := by linarith
  have hct : 0 ≤ c₁ ^ (-t) := Real.rpow_nonneg hc₁.le _
  refine ⟨C + B * c₁ ^ (-t), by positivity, fun N hN2 β hβ0 hβB w hw f hf hfc => ?_⟩
  have hN : 0 < N := by omega
  set P := GibbsLaw (N := N) (ReferenceLaw (fun x => 0 - w x) (fun _ => 1)) s (β * b * s) 0
    with hPdef
  rcases hβ0.eq_or_lt with hβ | hβ
  · subst hβ; simp
  have h1 := hW N hN2 β hβ0 hβB w hw f hf hfc
  have hV1 : ContDiff ℝ 1 (fun x => (0 : ℝ) - w x) :=
    (contDiff_const.sub hw.1).of_le (by norm_cast)
  have hfz : ∀ X, X ∉ tsupport f → f X = 0 := fun X hX => image_eq_zero_of_notMem_tsupport hX
  have hfi : Integrable (fun X => f X ^ 2) P :=
    integrable_gibbs_of_vanish hN hs0 (by positivity) hV1 hfc (hf.continuous.pow 2)
      fun X hX => by simp [hfz X hX]
  set I0 := ∫ X, f X ^ 2 ∂P with hI0def
  set En := PhysicalEnergy P f with hEndef
  have hI0 : 0 ≤ I0 := integral_nonneg fun X => sq_nonneg _
  have hEn : 0 ≤ En := integral_nonneg fun X => sq_nonneg _
  -- pointwise comparison
  have hpt : ∀ X : ParticleConfig d N,
      ENNReal.ofReal (β / (N : ℝ) ^ 2 * (f X ^ 2 * distinctPairSum t X)) ≤
        ENNReal.ofReal (β / N * (f X ^ 2 * closePairSum 0 t c₁ X)) +
          ENNReal.ofReal (β * c₁ ^ (-t) * f X ^ 2) := fun X =>
    le_trans (ENNReal.ofReal_le_ofReal (shear_pt hN hβ.le (sq_nonneg (f X))
      (distinctPairSum_le ht0 hc₁ X))) ENNReal.ofReal_add_le
  have hm2 : Measurable fun X : ParticleConfig d N => ENNReal.ofReal (β * c₁ ^ (-t) * f X ^ 2) :=
    (measurable_const.mul (hf.continuous.measurable.pow_const 2)).ennreal_ofReal
  have hβN : 0 ≤ β / (N : ℝ) ^ 2 := by positivity
  have hRHS : 0 ≤ C * (En + I0) := by positivity
  have hfinal : C * (En + I0) + β * c₁ ^ (-t) * I0 ≤ (C + B * c₁ ^ (-t)) * (I0 + En) := by
    have h2 : 0 ≤ (B - β) * c₁ ^ (-t) * I0 := mul_nonneg (mul_nonneg (by linarith) hct) hI0
    have h3 : 0 ≤ B * c₁ ^ (-t) * En := mul_nonneg (mul_nonneg hB hct) hEn
    have e : (C + B * c₁ ^ (-t)) * (I0 + En) - (C * (En + I0) + β * c₁ ^ (-t) * I0) =
        (B - β) * c₁ ^ (-t) * I0 + B * c₁ ^ (-t) * En := by ring
    linarith
  calc ENNReal.ofReal (β / (N : ℝ) ^ 2) * ∫⁻ X, ENNReal.ofReal (f X ^ 2 * distinctPairSum t X) ∂P
      = ∫⁻ X, ENNReal.ofReal (β / (N : ℝ) ^ 2 * (f X ^ 2 * distinctPairSum t X)) ∂P :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm.trans
          (lintegral_congr fun X => (ENNReal.ofReal_mul hβN).symm)
    _ ≤ ∫⁻ X, (ENNReal.ofReal (β / N * (f X ^ 2 * closePairSum 0 t c₁ X)) +
          ENNReal.ofReal (β * c₁ ^ (-t) * f X ^ 2)) ∂P := lintegral_mono hpt
    _ = ∫⁻ X, ENNReal.ofReal (β / N * (f X ^ 2 * closePairSum 0 t c₁ X)) ∂P +
          ∫⁻ X, ENNReal.ofReal (β * c₁ ^ (-t) * f X ^ 2) ∂P := lintegral_add_right _ hm2
    _ ≤ ENNReal.ofReal (C * (En + I0)) + ENNReal.ofReal (β * c₁ ^ (-t) * I0) := by
        gcongr
        · rw [← ofReal_integral_eq_lintegral_ofReal (hfi.const_mul _)
            (Eventually.of_forall fun X => mul_nonneg (mul_nonneg hβ.le hct) (sq_nonneg _)),
            integral_const_mul]
    _ ≤ ENNReal.ofReal ((C + B * c₁ ^ (-t)) * (I0 + En)) := by
        rw [← ENNReal.ofReal_add hRHS (mul_nonneg (mul_nonneg hβ.le hct) hI0)]
        exact ENNReal.ofReal_le_ofReal hfinal

/-- Arithmetic of the annulus bound: `β b I ≤ 2N(…)` and `β E_t ≤ N² K(E f² + ℰ)` give
`(β b/N²) I ≤ C₂(E f² + ℰ)`. -/
lemma annulus_arith {Nr n L b s K B β I En I0 EP Ed : ℝ} (hNr : 0 < Nr) (hn : 0 ≤ n)
    (hL : 0 ≤ L) (hb : 0 < b) (hs : 0 < s) (hβ : 0 ≤ β) (hβB : β ≤ B)
    (hEn : 0 ≤ En) (hI0 : 0 ≤ I0)
    (h1 : β * b * I ≤ 2 * Nr * (Nr * n * (En + 0 * I0) +
        (L * (0 * Nr * EP + Nr * L * I0) + L * Nr * (I0 + En) +
          2 * L * b * s * (β / Nr) * (Ed + Nr ^ 2 * I0))))
    (h2 : β * Ed ≤ Nr ^ 2 * (K * (I0 + En))) :
    β * b / Nr ^ 2 * I ≤
      (2 * n + 2 * L ^ 2 + 2 * L + 4 * L * b * s * K + 4 * L * b * s * B) * (I0 + En) := by
  have hLbs : 0 ≤ 4 * L * b * s := by positivity
  have e : 2 * Nr * (Nr * n * (En + 0 * I0) +
        (L * (0 * Nr * EP + Nr * L * I0) + L * Nr * (I0 + En) +
          2 * L * b * s * (β / Nr) * (Ed + Nr ^ 2 * I0))) =
      Nr ^ 2 * (2 * n * En + 2 * L ^ 2 * I0 + 2 * L * (I0 + En)) +
        4 * L * b * s * (β * Ed) + 4 * L * b * s * (β * (Nr ^ 2 * I0)) := by
    field_simp; ring
  rw [e] at h1
  have f1 : 4 * L * b * s * (β * Ed) ≤ 4 * L * b * s * (Nr ^ 2 * (K * (I0 + En))) :=
    mul_le_mul_of_nonneg_left h2 hLbs
  have f2 : 4 * L * b * s * (β * (Nr ^ 2 * I0)) ≤ 4 * L * b * s * (B * (Nr ^ 2 * I0)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hβB (by positivity)) hLbs
  have hA : 2 * n * En + 2 * L ^ 2 * I0 + 2 * L * (I0 + En) + 4 * L * b * s * (K * (I0 + En)) +
      4 * L * b * s * (B * I0) ≤
      (2 * n + 2 * L ^ 2 + 2 * L + 4 * L * b * s * K + 4 * L * b * s * B) * (I0 + En) := by
    have g1 : 0 ≤ 2 * n * I0 := by positivity
    have g2 : 0 ≤ 2 * L ^ 2 * En := by positivity
    have hB : 0 ≤ B := hβ.trans hβB
    have g3 : 0 ≤ 4 * L * b * s * B * En := by positivity
    nlinarith
  have hfin : β * b * I ≤ Nr ^ 2 *
      ((2 * n + 2 * L ^ 2 + 2 * L + 4 * L * b * s * K + 4 * L * b * s * B) * (I0 + En)) := by
    have := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ Nr ^ 2)
    nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- **The annulus bound for the well `0 − w`** (`R ≥ 1`, every `β ∈ [0, B]`). -/
theorem annulus_neg {n : ℕ} {s b B L α t : ℝ} (hd2 : 2 ≤ n + 1)
    (hs : ((n + 1 : ℕ) : ℝ) - 2 < s) (hsd : s < ((n + 1 : ℕ) : ℝ)) (hb : 0 < b) (hB : 0 ≤ B)
    (hL : 0 ≤ L) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hsαt : s + 1 - α < t)
    (htd : t < ((n + 1 : ℕ) : ℝ)) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (N : ℕ), 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ w : OneParticle (n + 1) → ℝ, SmoothBackground (n + 1) L α w →
    ∀ f : ParticleConfig (n + 1) N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    ∀ R : ℝ, 1 ≤ R →
      β * b / (N : ℝ) ^ 2 * ∫ X, f X ^ 2 * pairNegT s R X
          ∂(GibbsLaw (N := N) (ReferenceLaw (fun x => 0 - w x) (fun _ => 1)) s (β * b * s) 0)
        ≤ C₂ * (∫ X, f X ^ 2
            ∂(GibbsLaw (N := N) (ReferenceLaw (fun x => 0 - w x) (fun _ => 1)) s (β * b * s) 0) +
          PhysicalEnergy
            (GibbsLaw (N := N) (ReferenceLaw (fun x => 0 - w x) (fun _ => 1)) s (β * b * s) 0) f) := by
  obtain ⟨K, hK0, hK⟩ := tMoment_neg hd2 hs hsd hb hB hL hα0 hα1 hsαt htd
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hs0 : 0 < s := by push_cast at hs; linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨2 * n + 2 * L ^ 2 + 2 * L + 4 * L * b * s * K + 4 * L * b * s * B, by positivity, ?_⟩
  intro N hN2 β hβ0 hβB w hw f hf hfc R hR
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set P := GibbsLaw (N := N) (ReferenceLaw (fun x => 0 - w x) (fun _ => 1)) s (β * b * s) 0
    with hPdef
  have hI0 : 0 ≤ ∫ X, f X ^ 2 ∂P := integral_nonneg fun X => sq_nonneg _
  have hEn : 0 ≤ PhysicalEnergy P f := integral_nonneg fun X => sq_nonneg _
  rcases hβ0.eq_or_lt with hβ | hβ
  · subst hβ
    simp only [zero_mul, zero_div]
    positivity
  have hV1 : ContDiff ℝ 1 (fun x => (0 : ℝ) - w x) :=
    (contDiff_const.sub hw.1).of_le (by norm_cast)
  -- the shear bound at `V₀ = 0`, `Λ = 0`, `G = 0`, `t₀ = t`
  have h1 := shearPert_aux (n := n) (V₀ := fun _ => (0 : ℝ)) (Lam := 0) (G := 0) hN2 hs0 hsd hb
    hβ hα0 hsαt.le htd le_rfl contDiff_const (fun x u => by simp) (fun x => by simp [gradient])
    hw (hf.of_le (by norm_cast)) hfc hR
  -- the `t`-moment in real form
  have hEdI : Integrable (fun X => f X ^ 2 * distinctPairSum t X) P :=
    integrable_f2_dps hN hs0 (by positivity) hV1 hf.continuous hfc htd
  have hEd0 : 0 ≤ ∫ X, f X ^ 2 * distinctPairSum t X ∂P :=
    integral_nonneg fun X => mul_nonneg (sq_nonneg _) (distinctPairSum_nonneg t X)
  have h2 : β * ∫ X, f X ^ 2 * distinctPairSum t X ∂P ≤
      (N : ℝ) ^ 2 * (K * (∫ X, f X ^ 2 ∂P + PhysicalEnergy P f)) := by
    have hm := hK N hN2 β hβ0 hβB w hw f hf hfc
    rw [← ofReal_integral_eq_lintegral_ofReal hEdI
      (Eventually.of_forall fun X => mul_nonneg (sq_nonneg _) (distinctPairSum_nonneg t X)),
      ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK0 (add_nonneg hI0 hEn))] at hm
    have e : β * ∫ X, f X ^ 2 * distinctPairSum t X ∂P =
        (N : ℝ) ^ 2 * (β / (N : ℝ) ^ 2 * ∫ X, f X ^ 2 * distinctPairSum t X ∂P) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  exact annulus_arith hNr hn0 hL hb hs0 hβ0 hβB hEn hI0 h1 h2

/-- **LD-1M** `BPShearMomentModStep` (L3780–L3802, gradient-modulus alternative). -/
theorem bpShearMomentMod : BPShearMomentModStep := by
  intro d s bds hP B L C₁ κ α t hst htd hsαt
  obtain ⟨hd, hs, hsd, hb⟩ := hP
  by_cases hB : 0 ≤ B
  swap
  · exact ⟨0, le_rfl, fun N _ β hβ0 hβB => absurd (hβ0.trans hβB) hB⟩
  by_cases hL : 0 ≤ L
  swap
  · exact ⟨0, le_rfl, fun N _ β _ _ b hbc => absurd hbc.2.1.1 hL⟩
  by_cases hα : 0 ≤ α ∧ α ≤ 1
  swap
  · exact ⟨0, le_rfl, fun N _ β _ _ b _ hM => absurd ⟨hM.1, hM.2.1⟩ hα⟩
  obtain ⟨hα0, hα1⟩ := hα
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨K, hK0, hK⟩ := tMoment_neg hd hs hsd hb hB hL hα0 hα1 hsαt htd
  obtain ⟨C₂, hC₂0, hC₂⟩ := annulus_neg hd hs hsd hb hB hL hα0 hα1 hsαt htd
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hs0 : 0 < s := by push_cast at hs; linarith
  refine ⟨max K C₂, hK0.trans (le_max_left _ _), ?_⟩
  intro N hN2 β hβ0 hβB b hbc hM f hf hfc
  have hN : 0 < N := by omega
  have hw := smoothBackground_of_mod hbc hM
  have hbs := hbc.1
  have hPeq := bpLaw_eq_zero_sub (d := n + 1) N s bds β b
  set P := bpLaw (n + 1) N s bds β b with hPdef
  have hI0 : 0 ≤ ∫ X, f X ^ 2 ∂P := integral_nonneg fun X => sq_nonneg _
  have hEn : 0 ≤ PhysicalEnergy P f := integral_nonneg fun X => sq_nonneg _
  have hS : 0 ≤ ∫ X, f X ^ 2 ∂P + PhysicalEnergy P f := add_nonneg hI0 hEn
  constructor
  · rw [lintegral_testMeasure P hf.continuous (measurable_distinctPairSum t)]
    have hm := hK N hN2 β hβ0 hβB b hw f hf hfc
    rw [← hPeq] at hm
    exact hm.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hS))
  intro R hR
  have hR0 : 0 < R := by linarith
  have hInt : Integrable (fun X => f X ^ 2 * pairNegT s R X) P := by
    have hPm : P = GibbsLaw (N := N) (ReferenceLaw (fun x => -b x) (fun _ => 1)) s
        (β * bds * s) 0 := bpLaw_eq_macroLaw N s bds β b
    rw [hPm]
    exact integrable_sq_pairNegT hN hs0 hsd (by positivity) hR0
      (hbs.neg.of_le (by norm_cast)) hf.continuous hfc
  refine ⟨(integrable_testMeasure_iff P hf.continuous _).2 hInt, ?_⟩
  rw [integral_testMeasure P hf.continuous]
  have ha := hC₂ N hN2 β hβ0 hβB b hw f hf hfc R hR
  rw [← hPeq] at ha
  exact ha.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hS)

end RieszPoincare.Providers.LD1M
