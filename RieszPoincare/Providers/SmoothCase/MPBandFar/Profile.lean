module

public import RieszPoincare.Providers.SmoothCase.MidPoint.Close
public import RieszPoincare.Providers.SmoothCase.MidFreq.Main
public import RieszPoincare.Providers.SmoothCase.MidTestCost.Trace

@[expose] public section

set_option autoImplicit false

/-!
# Profile gradient, family weight sum and the `eq:cov` bounds used by the band/far pair costs

Source `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §2.5, L983–L988
(`eq:middle#cutoff-profile`, gradient half in the crude form `|∇h| ≤ C h / r`) and L1059–L1068
(`eq:cov`: `tr A ≤ C r^ξ K^{-ξ} χ` and `|W| ≤ C r^{ξ-1} K^{-ξ} χ`, in the form needed by
`#band-pair-cost` and `#far-pair-cost`).

* `norm_fderiv_HL_le` — `|∇h̃(z)| ≤ (dπ/4) 2^j h̃(z)`.
* `tsum_locWeight_le` — `∑_{v} |k_v|^{-(d+ξ)} ≤ C R^{-ξ}` over the localized family.
* `norm_accW_le` — `|W(y)| ≤ (∑_v w_v) h̃(y) |∇h̃(y)|`.
-/

open MeasureTheory Finset Real
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.SmoothCase.MPBandFar

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
open RieszPoincare.Providers.SmoothCase.MiddleCore
open RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint
open RieszPoincare.Providers.TorusPair RieszPoincareDraft

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- Coordinates of the lift of the profile. -/
lemma HL_eq (j : ℕ) (c : UnitAddTorus (Fin d)) :
    ∃ cr : Fin d → ℝ, MidFreq.HL d j c = fun z : E d =>
      (1 + ((2 : ℝ) ^ j) ^ 2 * ∑ a, Real.sin (π * (z a - cr a)) ^ 2) ^ (-((d : ℝ) / 4)) := by
  set cr : Fin d → ℝ := fun a => (AddCircle.equivIco (1 : ℝ) 0 (c a) : ℝ)
  have hc : ∀ a, c a = ((cr a : ℝ) : UnitAddCircle) := fun a => AddCircle.coe_equivIco.symm
  refine ⟨cr, ?_⟩
  funext z
  unfold MidFreq.HL profH
  have hs : ∑ a, Real.sin (π * ‖torusProj d z a - c a‖) ^ 2 =
      ∑ a, Real.sin (π * (z a - cr a)) ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hc a]
    show Real.sin (π * ‖((z a : ℝ) : UnitAddCircle) - ((cr a : ℝ) : UnitAddCircle)‖) ^ 2 = _
    rw [← AddCircle.coe_sub, sin_sq_pi_norm_coe]
  rw [hs]

lemma hasFDerivAt_sinSq (cr : ℝ) (a : Fin d) (z : E d) :
    HasFDerivAt (fun z : E d => Real.sin (π * (z a - cr)) ^ 2)
      ((2 * Real.sin (π * (z a - cr)) * Real.cos (π * (z a - cr)) * π) •
        (EuclideanSpace.proj (𝕜 := ℝ) a : (E d) →L[ℝ] ℝ)) z := by
  have h1 : HasFDerivAt (fun z : E d => π * (z a - cr))
      (π • (EuclideanSpace.proj (𝕜 := ℝ) a : (E d) →L[ℝ] ℝ)) z :=
    (((EuclideanSpace.proj (𝕜 := ℝ) a : (E d) →L[ℝ] ℝ).hasFDerivAt).sub_const cr).const_mul π
  have h2 := (Real.hasDerivAt_sin (π * (z a - cr))).comp_hasFDerivAt z h1
  have h3 := h2.pow 2
  refine h3.congr_fderiv ?_
  ext u
  simp
  ring

/-- **Profile gradient** (crude half of `eq:middle#cutoff-profile`): `|∇h̃| ≤ (dπ/4) 2^j h̃`. -/
theorem norm_fderiv_HL_le (j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) :
    ‖fderiv ℝ (MidFreq.HL d j c) z‖ ≤ (d * π / 4) * (2 : ℝ) ^ j * MidFreq.HL d j c z := by
  obtain ⟨cr, hHL⟩ := HL_eq j c
  set A : ℝ := ((2 : ℝ) ^ j) ^ 2 with hA
  set S : ℝ := ∑ a, Real.sin (π * (z a - cr a)) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => sq_nonneg _
  set g : ℝ := 1 + A * S with hg
  have hg1 : 1 ≤ g := by have : 0 ≤ A * S := by positivity
                         linarith
  have hg0 : 0 < g := by linarith
  set L : (E d) →L[ℝ] ℝ := A • ∑ a, ((2 * Real.sin (π * (z a - cr a)) *
      Real.cos (π * (z a - cr a)) * π) • (EuclideanSpace.proj (𝕜 := ℝ) a : (E d) →L[ℝ] ℝ))
    with hL
  have hG : HasFDerivAt (fun z : E d => 1 + A * ∑ a, Real.sin (π * (z a - cr a)) ^ 2) L z := by
    have hsum : HasFDerivAt (fun z : E d => ∑ a, Real.sin (π * (z a - cr a)) ^ 2)
        (∑ a, ((2 * Real.sin (π * (z a - cr a)) * Real.cos (π * (z a - cr a)) * π) •
          (EuclideanSpace.proj (𝕜 := ℝ) a : (E d) →L[ℝ] ℝ))) z := by
      have := HasFDerivAt.sum (u := Finset.univ) (x := z)
        (A := fun a (z : E d) => Real.sin (π * (z a - cr a)) ^ 2)
        (fun a _ => hasFDerivAt_sinSq (cr a) a z)
      have e : (fun z : E d => ∑ a, Real.sin (π * (z a - cr a)) ^ 2) =
          ∑ a, fun z : E d => Real.sin (π * (z a - cr a)) ^ 2 := by
        funext z; simp [Finset.sum_apply]
      rw [e]; exact this
    exact (hsum.const_mul A).const_add 1
  have hH := hG.rpow_const (p := -((d : ℝ) / 4)) (Or.inl (by simp only; linarith))
  rw [hHL, hH.fderiv]
  simp only
  rw [← hS, ← hg]
  -- the norm of `L`
  have hLn : ‖L‖ ≤ A * (2 * π) * √S := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    rw [hL]
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_eq_mul, Real.norm_eq_abs]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ A)]
    have hcs : |∑ a, 2 * Real.sin (π * (z a - cr a)) * Real.cos (π * (z a - cr a)) * π * u a| ≤
        2 * π * ∑ a, |Real.sin (π * (z a - cr a))| * |u a| := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      have hcos := Real.abs_cos_le_one (π * (z a - cr a))
      rw [show 2 * Real.sin (π * (z a - cr a)) * Real.cos (π * (z a - cr a)) * π * u a =
        (2 * π) * ((Real.sin (π * (z a - cr a)) * u a) * Real.cos (π * (z a - cr a))) by ring,
        abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π), abs_mul, abs_mul]
      have h0 : 0 ≤ |Real.sin (π * (z a - cr a))| * |u a| := by positivity
      have h2 : 0 ≤ 2 * π := by positivity
      have := mul_le_mul_of_nonneg_left hcos h0
      nlinarith
    have hCS := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun a => |Real.sin (π * (z a - cr a))|) (fun a => |u a|)
    simp only [sq_abs] at hCS
    have hu : √(∑ a, u a ^ 2) = ‖u‖ := by
      rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [hu, ← hS] at hCS
    have : A * |∑ a, 2 * Real.sin (π * (z a - cr a)) * Real.cos (π * (z a - cr a)) * π * u a| ≤
        A * (2 * π * (√S * ‖u‖)) :=
      mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hCS (by positivity)))
        (by positivity)
    calc _ ≤ A * (2 * π * (√S * ‖u‖)) := this
      _ = A * (2 * π) * √S * ‖u‖ := by ring
  -- `A √S ≤ 2^j g / 2`
  have hAS : A * √S ≤ (2 : ℝ) ^ j * g / 2 := by
    set y := (2 : ℝ) ^ j * √S with hy
    have hy2 : A * S = y ^ 2 := by
      rw [hy, mul_pow, Real.sq_sqrt hS0, hA]
    have e : A * √S = (2 : ℝ) ^ j * y := by rw [hy, hA]; ring
    rw [e, hg, hy2]
    have h2 : (0 : ℝ) < 2 ^ j := by positivity
    nlinarith [sq_nonneg (y - 1)]
  have hgp : g ^ (-((d : ℝ) / 4) - 1) = g ^ (-((d : ℝ) / 4)) / g := by
    rw [Real.rpow_sub hg0, Real.rpow_one]
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hg0.le _), hgp]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [abs_of_nonpos (by linarith : -((d : ℝ) / 4) ≤ 0)]
  have hP : 0 ≤ g ^ (-((d : ℝ) / 4)) := Real.rpow_nonneg hg0.le _
  calc -(-((d : ℝ) / 4)) * (g ^ (-((d : ℝ) / 4)) / g) * ‖L‖
      ≤ (d / 4) * (g ^ (-((d : ℝ) / 4)) / g) * (A * (2 * π) * √S) := by
        rw [neg_neg]; gcongr
    _ = (d / 4) * (2 * π) * g ^ (-((d : ℝ) / 4)) * ((A * √S) / g) := by ring
    _ ≤ (d / 4) * (2 * π) * g ^ (-((d : ℝ) / 4)) * (((2 : ℝ) ^ j * g / 2) / g) := by
        gcongr
    _ = (d * π / 4) * (2 : ℝ) ^ j * g ^ (-((d : ℝ) / 4)) := by
        field_simp

/-- `∑_v |k_v|^{-(d+ξ)} ≤ C R^{-ξ}` over the localized family with radius `R`. -/
theorem tsum_locWeight_le (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ R : ℝ, 0 < R →
      ∑' v : LocIdx d R, rieszWeight d ξ v.1.1 ≤ Cw * R ^ (-ξ) := by
  classical
  obtain ⟨Ct, hCt, htail⟩ := MidTestCost.lattice_tail_le hd hξ
  refine ⟨(2 * d) * Ct, by positivity, fun R hR => ?_⟩
  refine Real.tsum_le_of_sum_le (fun v => rieszWeight_nonneg _ _) fun S => ?_
  set T : Finset (LocIdx d R) := (S.image Prod.fst) ×ˢ (univ : Finset (Fin d × Bool))
  have hST : S ⊆ T := fun v hv => mem_product.2 ⟨mem_image_of_mem _ hv, mem_univ _⟩
  set F : Finset (Fin d → ℤ) := (S.image Prod.fst).map ⟨Subtype.val, Subtype.val_injective⟩
  have hF : ∀ k ∈ F, R ≤ ‖freqVec k‖ := by
    intro k hk
    obtain ⟨a, -, rfl⟩ := mem_map.1 hk
    exact a.2
  calc ∑ v ∈ S, rieszWeight d ξ v.1.1
      ≤ ∑ v ∈ T, rieszWeight d ξ v.1.1 :=
        sum_le_sum_of_subset_of_nonneg hST fun v _ _ => rieszWeight_nonneg _ _
    _ = ∑ a ∈ S.image Prod.fst, ∑ _b : Fin d × Bool, rieszWeight d ξ a.1 := by
        rw [sum_product]
    _ = (2 * d) * ∑ k ∈ F, rieszWeight d ξ k := by
        rw [sum_map]
        simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
          nsmul_eq_mul, Function.Embedding.coeFn_mk]
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        push_cast; ring
    _ ≤ (2 * d) * (Ct * R ^ (-ξ)) := by
        gcongr; exact htail R hR F hF
    _ = _ := by ring

/-- `|(v·∇)v| ≤ w_k h̃ |∇h̃|` for one member. -/
lemma norm_selfTransport_le (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ : ℝ) {R : ℝ} (hR : 1 ≤ R)
    (v : LocIdx d R) (y : E d) :
    ‖fderiv ℝ (fun y' => locField d j c ξ R v (torusProj d y')) y
        (locField d j c ξ R v (torusProj d y))‖ ≤
      rieszWeight d ξ v.1.1 * (MidFreq.HL d j c y * ‖fderiv ℝ (MidFreq.HL d j c) y‖) := by
  rw [MidFreq.fderiv_vL_self j c ξ hR v y, norm_smul, Real.norm_eq_abs, abs_mul]
  have hφ : |MidFreq.phiL d j c ξ v y| ≤ MidFreq.HL d j c y * MidFreq.lamK d ξ v.1.1 := by
    unfold MidFreq.phiL
    rw [abs_mul, abs_mul, abs_of_nonneg (MidFreq.HL_nonneg j c y),
      abs_of_nonneg (MidFreq.lamK_nonneg ξ _)]
    have h2 := MidFreq.abs_trigF_le v.2.2 (2 * π * ⟪freqVec v.1.1, y⟫)
    have h0 : 0 ≤ MidFreq.HL d j c y * MidFreq.lamK d ξ v.1.1 :=
      mul_nonneg (MidFreq.HL_nonneg j c y) (MidFreq.lamK_nonneg ξ _)
    calc _ ≤ MidFreq.HL d j c y * MidFreq.lamK d ξ v.1.1 * 1 :=
          mul_le_mul_of_nonneg_left h2 h0
      _ = _ := mul_one _
  have hψ := MidFreq.abs_psiL_le j c ξ v y (le_refl ‖fderiv ℝ (MidFreq.HL d j c) y‖)
  have hw := MidFreq.norm_wv_le v
  have hsq := MidFreq.lamK_sq (d := d) ξ v.1.1
  calc |MidFreq.phiL d j c ξ v y| * |MidFreq.psiL d j c ξ v y| * ‖MidFreq.wv v‖
      ≤ (MidFreq.HL d j c y * MidFreq.lamK d ξ v.1.1) *
          (MidFreq.lamK d ξ v.1.1 * ‖fderiv ℝ (MidFreq.HL d j c) y‖) * 1 := by
        have h0 : 0 ≤ MidFreq.HL d j c y * MidFreq.lamK d ξ v.1.1 :=
          mul_nonneg (MidFreq.HL_nonneg j c y) (MidFreq.lamK_nonneg ξ _)
        have h1 : 0 ≤ MidFreq.HL d j c y * MidFreq.lamK d ξ v.1.1 *
            (MidFreq.lamK d ξ v.1.1 * ‖fderiv ℝ (MidFreq.HL d j c) y‖) :=
          mul_nonneg h0 (mul_nonneg (MidFreq.lamK_nonneg ξ _) (norm_nonneg _))
        gcongr
    _ = MidFreq.lamK d ξ v.1.1 ^ 2 *
          (MidFreq.HL d j c y * ‖fderiv ℝ (MidFreq.HL d j c) y‖) := by ring
    _ = _ := by rw [hsq]

/-- **`|W| ≤ (∑_v w_v) h̃ |∇h̃|`** (second line of `eq:cov`, before the profile bound). -/
theorem norm_accW_le (hd : 1 ≤ d) (j : ℕ) (c : UnitAddTorus (Fin d)) {ξ : ℝ} (hξ : 0 < ξ)
    {R : ℝ} (hR : 1 ≤ R) (y : E d) :
    ‖accW d j c ξ R y‖ ≤ (∑' v : LocIdx d R, rieszWeight d ξ v.1.1) *
      (MidFreq.HL d j c y * ‖fderiv ℝ (MidFreq.HL d j c) y‖) := by
  unfold accW
  exact tsum_of_norm_bounded ((MidFreq.summable_locWeight hd hξ R).hasSum.mul_right _)
    fun v => norm_selfTransport_le j c ξ hR v y

end RieszPoincare.Providers.SmoothCase.MPBandFar
