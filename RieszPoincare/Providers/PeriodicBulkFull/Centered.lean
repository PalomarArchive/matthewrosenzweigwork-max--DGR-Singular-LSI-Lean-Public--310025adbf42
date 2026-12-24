module

public import RieszPoincare.Providers.PeriodicBulk.Assembly6.Centered
public import RieszPoincare.Providers.PeriodicBulkFull.TorusNormalization

@[expose] public section

/- T-G3 (PeriodicBulkFull): script copy of `RieszPoincare/Providers/PeriodicBulk/Assembly6/Centered.lean`
(sha256 b6173744b9090b2fd1a60aa7b1de6399e73943dd24fa5ef73fba67f08bb8d0d5) with `(d : ℝ) - 2 < s` replaced by `0 < s` (1 binders),
every declaration not depending on that hypothesis removed (it is imported unchanged from the
original module), and the retained declarations renamed with suffix `Full`.
Removed (imported from the original): smul_restrict_const. -/
/-
The centered estimate of `prop:periodic-bulk` at large `N` (App. A, L4867–L4873):

> Combining this with `eq:periodic-bulk-replacement` proves the centered estimate at large `N`.

INTERNAL PROVIDER STATEMENTS (no frozen counterpart).

* `replacement_form_le`: `#replacement-to-gradient` on `L²(P*)`, `J(f) ≤ κ₀ ∑_i ∫ 1_{Y adm}
  Var_{ν_Y} f dP` (with `κ₀ P(𝒢_N) = 1`), in the form `J(f) ≤ κ₀ C E_P(f)` given the local block
  bound;
* `centered_of_gapFull`: for `K`, then `N`, above the thresholds of
  `torus_replacement_gap_normalizedFull`, pointwise bounds `0 ≤ q ≤ Q` and the local block constant
  `C_loc` (`#local-block-gradient`, a premise discharged by `local_block_gradient_lintegral` in
  `Main.lean`): `∫_{𝒢_N} |f - E_P[f | 𝒢_N]|² dP ≤ (8/z_*) C_loc ∫ ∑_i |∇_i f|² dP`.
-/
set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly6

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal InnerProductSpace
open RieszPoincare.Providers.PeriodicBulk RieszPoincare.Providers.PeriodicBulk.Assembly2
  RieszPoincare.Providers.PeriodicBulk.Assembly3 RieszPoincare.Providers.PeriodicBulk.Assembly4
  RieszPoincare.Providers.PeriodicBulk.Assembly5

attribute [local instance] torusAdmDec

variable {d : ℕ}

/-- **The centered estimate at large `N`** (L4867–L4873), given the local block bound. -/
theorem centered_of_gapFull (hd : 2 ≤ d) {s κ : ℝ} (hs : 0 < s) (hsd : s < d)
    (hκ : 0 < κ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hgl : ∀ x, -c₀ ≤ RieszKernel d s κ 0 x)
    {q : UnitAddTorus (Fin d) → ℝ} (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x) {Q : ℝ}
    (hqQ : ∀ x, q x ≤ Q) (hq1 : ∫ x, q x = 1) {B β : ℝ} (hβ : 0 ≤ β) (hβB : β ≤ B)
    {n J : ℕ} {K : ℝ} {M : ℕ} {u : ℝ} (hM2 : 2 ≤ M) (hK : 0 < K) (hu : 0 < u) (hud : u < d)
    (hK1 : 4 * (Q / K / (1 - ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹)) ≤
      Real.exp (-(B * torusΓ d s κ c₀ Q)))
    (hK2 : 128 * Q * (2 / K) ^ ((d : ℝ) / u) ≤ Real.exp (-(B * torusΓ d s κ c₀ Q)))
    (hK3 : 64 * Q * B * torusω d s κ c₀ ((2 / K) ^ (1 / u)) ≤
      Real.exp (-(B * torusΓ d s κ c₀ Q)))
    (hN1 : 64 * B * torusΓ d s κ c₀ Q ≤
      ((n + 1 : ℕ) : ℝ) * Real.exp (-(B * torusΓ d s κ c₀ Q)))
    (hNR : ∀ a : ℝ, 0 < a → a ≤ B / ((n + 1 : ℕ) : ℝ) →
      64 * Q * B * torusR d s κ c₀ a ≤ a * Real.exp (-(B * torusΓ d s κ c₀ Q)))
    {f : Configuration d (n + 1) → ℝ} (hf : f ∈ SmoothCore d (n + 1)) {Cloc : ℝ}
    (hCloc : 0 ≤ Cloc)
    (hloc : ∑ i : Fin (n + 1), ∫⁻ X, ENNReal.ofReal ({X : Configuration d (n + 1) |
            torusAdm d J K M (n + 1) u n (fun l => X (i.succAbove l))}.indicator
            (fun X => Var[fun x => f (Function.update X i x); tagLaw (RieszKernel d s κ 0) q β i X])
            X) ∂(CanonicalLaw (RieszKernel d s κ 0) q β) ≤
          ENNReal.ofReal (Cloc * ∫ X, ‖CoordinateGradient f X‖ ^ 2
            ∂(CanonicalLaw (RieszKernel d s κ 0) q β))) :
    ∫ X in {X : Configuration d (n + 1) | torusAdm d J K M (n + 1) u (n + 1) X},
        (f X - (∫ Y in {X : Configuration d (n + 1) | torusAdm d J K M (n + 1) u (n + 1) X},
            f Y ∂(CanonicalLaw (RieszKernel d s κ 0) q β)) /
          (CanonicalLaw (RieszKernel d s κ 0) q β).real
            {X : Configuration d (n + 1) | torusAdm d J K M (n + 1) u (n + 1) X}) ^ 2
        ∂(CanonicalLaw (RieszKernel d s κ 0) q β) ≤
      8 / Real.exp (-(B * torusΓ d s κ c₀ Q)) * Cloc *
        ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂(CanonicalLaw (RieszKernel d s κ 0) q β) := by
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set g := RieszKernel d s κ 0 with hgdef
  obtain ⟨cL, -, hL⟩ := RieszL1Foundation d hd s κ hs0.le hsd hκ
  obtain ⟨hgm, -, -, hg, -, -⟩ := hL 0 le_rfl
  have hc₀' : ∀ x, 0 ≤ g x + c₀ := fun x => by linarith [hgl x]
  set e := Real.exp (-(B * torusΓ d s κ c₀ Q)) with hedef
  have he : 0 < e := Real.exp_pos _
  have hQ : 0 ≤ Q := (hq0 0).trans (hqQ 0)
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (by
    nlinarith [torusΓ_nonneg d s κ c₀ hc₀' Q hQ, hβ.trans hβB])
  have hforb : 4 * (Q / K / (1 - ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹)) ≤ 1 := hK1.trans he1
  -- the probability measures
  set σ := (volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)
    with hσdef
  have hqi : Integrable q (volume : Measure (UnitAddTorus (Fin d))) := by
    by_contra h; rw [integral_undef h] at hq1; exact zero_ne_one hq1
  haveI hσ : IsProbabilityMeasure σ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hqi (ae_of_all _ hq0), hq1, ENNReal.ofReal_one]⟩
  set P := CanonicalLaw (N := n + 1) g q β with hPdef
  have hq1' : 0 < ∫ x, q x := by rw [hq1]; exact one_pos
  have hPW := Misc.gibbsWeight_normalizer_of_pos (N := n + 1) g q hgm c₀ hc₀ hgl hq0 hq1' β hβ
  haveI hPprob : IsProbabilityMeasure P := hPW.2.2
  set a : ℝ := β / ((n + 1 : ℕ) : ℝ) with hadef
  have ha : 0 ≤ a := div_nonneg hβ (by positivity)
  have hZ := torusZ_posFull d hd s κ hs hsd hκ c₀ hc₀' q hq0 Q hqQ J K M (n + 1) (by omega) u hK
    (Nat.succ_pos n) hud a ha hforb
  set Zc := (torusZ d s κ c₀ q J K M (n + 1) u a)⁻¹ with hZcdef
  have hZc : 0 ≤ Zc := inv_nonneg.2 hZ.le
  obtain ⟨hρm, hbm, hρ0, hb1, hbal⟩ :=
    torus_wfFull d hd s κ hs hsd hκ c₀ hc₀' J K M (n + 1) u Zc a ha hZc
  have hb0 : ∀ p, 0 ≤ gibbsB (N := n + 1) (torusG d s κ c₀) a (torusAdm d J K M (n + 1) u) p := by
    intro p; unfold gibbsB; split_ifs <;> positivity
  haveI hPs := torus_Pstar_isProbFull d hd s κ hs hsd hκ c₀ hc₀' q hq0 Q hqQ J K M (n + 1)
    (by omega) u hK (Nat.succ_pos n) hud a ha hforb
  -- the test function in `L²(P*)`
  obtain ⟨-, hfm, ⟨Cf, hCf⟩, -, -⟩ := Assembly.smoothCore_lift hf
  have hmem : MemLp f 2 (Pstar σ fun X => Zc * gibbsRho (torusG d s κ c₀) a
      (torusAdm d J K M (n + 1) u) X) :=
    MemLp.of_bound hfm.aestronglyMeasurable Cf (ae_of_all _ fun X => by
      rw [Real.norm_eq_abs]; exact hCf X)
  have hgap := torus_replacement_gap_normalizedFull d hd s κ hs hsd hκ c₀ hc₀' q hqm hq0 Q hqQ J K M
    (n + 1) u hc₀ hM2 B β hβ hβB (Nat.succ_pos n) hK hu hud hK1 hK2 hK3 hN1 hNR hρm hbm hρ0 hb1
    hbal (hmem.toLp f)
  rw [variance_congr (MemLp.coeFn_toLp hmem), inner_Tgen_formula σ _ _ hρm hbm hρ0 hb1 hbal hb0
    (hmem.toLp f) f (MemLp.coeFn_toLp hmem)] at hgap
  -- `P* = κ₀ • P|_{𝒢_N}`
  set W := ∫ Y, GibbsWeight g q β Y ∂(volume : Measure (Configuration d (n + 1))) with hWdef
  have hW : 0 < W := hPW.2.1
  set G := {X : Configuration d (n + 1) | torusAdm d J K M (n + 1) u (n + 1) X} with hGdef
  have hGm : MeasurableSet G :=
    measurableSet_occAdm (torusIdx d) (measurable_torusIdx d) J (torusCap K M (n + 1) u) (n + 1)
  have hPeq := pstar_eq_smul_restrict hgm hg c₀ hqm hq0 hqQ β J K M u (Nat.succ_pos n) Zc hZc
    hρm hW hGm
  set κ₀ := Zc * torusCst (n + 1) β c₀ * W with hκ₀def
  have hκ₀ : 0 ≤ κ₀ := mul_nonneg (mul_nonneg hZc (torusCst_pos _ _ _).le) hW.le
  have hprob : IsProbabilityMeasure (ENNReal.ofReal κ₀ • P.restrict G) := hPeq ▸ hPs
  have hκP : κ₀ * P.real G = 1 := smul_restrict_const P hκ₀ hprob
  have hvar := mul_variance_smul_restrict P hκ₀ hprob hfm
  rw [hPeq] at hgap
  -- `#replacement-to-gradient`: `J(f) ≤ κ₀ C_loc E_P(f)`
  set E := ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P with hEdef
  have hE : 0 ≤ E := integral_nonneg fun X => sq_nonneg _
  have hJ : ∑ i : Fin (n + 1), 1 / 2 * ∫ p, (fun X => Zc * gibbsRho (torusG d s κ c₀) a
        (torusAdm d J K M (n + 1) u) X) p.1 *
        gibbsB (torusG d s κ c₀) a (torusAdm d J K M (n + 1) u) p * incr f i p ^ 2
        ∂((Measure.pi fun _ : Fin (n + 1) => σ).prod σ) ≤ κ₀ * (Cloc * E) := by
    have hI0 : ∀ i : Fin (n + 1), 0 ≤ ∫ p, (fun X => Zc * gibbsRho (torusG d s κ c₀) a
        (torusAdm d J K M (n + 1) u) X) p.1 *
        gibbsB (torusG d s κ c₀) a (torusAdm d J K M (n + 1) u) p * incr f i p ^ 2
        ∂((Measure.pi fun _ : Fin (n + 1) => σ).prod σ) := fun i =>
      integral_nonneg fun p => mul_nonneg (mul_nonneg (hρ0 _) (hb0 _)) (sq_nonneg _)
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hκ₀ (mul_nonneg hCloc hE)),
      ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (by norm_num) (hI0 i)]
    calc ∑ i : Fin (n + 1), ENNReal.ofReal (1 / 2 * ∫ p, (fun X => Zc * gibbsRho
          (torusG d s κ c₀) a (torusAdm d J K M (n + 1) u) X) p.1 *
          gibbsB (torusG d s κ c₀) a (torusAdm d J K M (n + 1) u) p * incr f i p ^ 2
          ∂((Measure.pi fun _ : Fin (n + 1) => σ).prod σ))
        ≤ ∑ i : Fin (n + 1), ENNReal.ofReal κ₀ * ∫⁻ X, ENNReal.ofReal ({X : Configuration d (n + 1) |
            torusAdm d J K M (n + 1) u n (fun l => X (i.succAbove l))}.indicator
            (fun X => Var[fun x => f (Function.update X i x); tagLaw g q β i X]) X) ∂P := by
          refine sum_le_sum fun i _ => ?_
          rw [ENNReal.ofReal_mul (by norm_num), ofReal_integral_eq_lintegral_ofReal
            (integrable_rho_b_incr_sq σ _ _ hρm hbm hρ0 hb1 hbal hb0 i (hmem.toLp f) f
              (MemLp.coeFn_toLp hmem))
            (ae_of_all _ fun p => mul_nonneg (mul_nonneg (hρ0 _) (hb0 _)) (sq_nonneg _))]
          have hslot := slot_J_le hgm hg hc₀ hgl hqm hq0 hqQ hq1 hβ J K M u hZc hfm hCf i
          calc ENNReal.ofReal (1 / 2) * ∫⁻ p, ENNReal.ofReal ((fun X => Zc * gibbsRho
                (torusG d s κ c₀) a (torusAdm d J K M (n + 1) u) X) p.1 *
                gibbsB (torusG d s κ c₀) a (torusAdm d J K M (n + 1) u) p * incr f i p ^ 2)
                ∂((Measure.pi fun _ : Fin (n + 1) => σ).prod σ)
              ≤ ENNReal.ofReal (1 / 2) * (ENNReal.ofReal κ₀ * (2 * ∫⁻ X, ENNReal.ofReal
                  ({X : Configuration d (n + 1) |
                  torusAdm d J K M (n + 1) u n (fun l => X (i.succAbove l))}.indicator
                  (fun X => Var[fun x => f (Function.update X i x); tagLaw g q β i X]) X) ∂P)) := by
                gcongr
            _ = _ := by
                have h2 : ENNReal.ofReal (1 / 2) * 2 = 1 := by
                  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
                calc _ = ENNReal.ofReal κ₀ * ((ENNReal.ofReal (1 / 2) * 2) * ∫⁻ X, ENNReal.ofReal
                      ({X : Configuration d (n + 1) |
                      torusAdm d J K M (n + 1) u n (fun l => X (i.succAbove l))}.indicator
                      (fun X => Var[fun x => f (Function.update X i x); tagLaw g q β i X]) X) ∂P) := by
                      ring
                  _ = _ := by rw [h2, one_mul]
      _ = ENNReal.ofReal κ₀ * ∑ i : Fin (n + 1), ∫⁻ X, ENNReal.ofReal ({X : Configuration d (n + 1) |
            torusAdm d J K M (n + 1) u n (fun l => X (i.succAbove l))}.indicator
            (fun X => Var[fun x => f (Function.update X i x); tagLaw g q β i X]) X) ∂P :=
          (mul_sum _ _ _).symm
      _ ≤ ENNReal.ofReal κ₀ * ENNReal.ofReal (Cloc * E) := by gcongr
      _ = ENNReal.ofReal (κ₀ * (Cloc * E)) := (ENNReal.ofReal_mul hκ₀).symm
  -- combine with the replacement gap
  rw [← hvar]
  have hV0 : 0 ≤ Var[f; ENNReal.ofReal κ₀ • P.restrict G] := variance_nonneg _ _
  have hPG : 0 ≤ P.real G := measureReal_nonneg
  have h8 : Var[f; ENNReal.ofReal κ₀ • P.restrict G] ≤ 8 / e * (κ₀ * (Cloc * E)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ he]
    nlinarith
  calc P.real G * Var[f; ENNReal.ofReal κ₀ • P.restrict G]
      ≤ P.real G * (8 / e * (κ₀ * (Cloc * E))) := mul_le_mul_of_nonneg_left h8 hPG
    _ = 8 / e * Cloc * E * (κ₀ * P.real G) := by ring
    _ = 8 / e * Cloc * E := by rw [hκP, mul_one]

end RieszPoincare.Providers.PeriodicBulk.Assembly6
