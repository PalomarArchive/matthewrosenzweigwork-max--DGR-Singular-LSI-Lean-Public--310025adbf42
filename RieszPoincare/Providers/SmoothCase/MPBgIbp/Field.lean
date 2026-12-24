module

public import RieszPoincare.Providers.SmoothCase.MidPoint.Close
public import RieszPoincare.Providers.TorusPair.RegBackground

@[expose] public section

set_option autoImplicit false

/-!
# The background field `a ∇b_ℓ` of `eq:full-background-ibp` (source L1156–L1176)

With `a = A h²` (`A = λ a_J`) and a smooth periodic `b_ℓ`:
* `norm_fderiv_profL_le` — `|∇h| ≤ π (d+1)² r^{-1} h` (first-derivative half of
  `eq:middle#cutoff-profile`, in the weaker form `R_x ≥ r` that this step needs);
* `chiL_sub_le` — `|χ(w+z) - χ(w)| ≤ C r^{-1} χ(w+z) |z|` for `|z| ≤ r`;
* `bgField` — the torus field `x ↦ a(x) ∇b_ℓ(x)`, its lift, smoothness;
* `secVar_eq_torusDiv` — the source identity
  `a Δb_ℓ + ½∇a·∇b_ℓ = div(a∇b_ℓ) - ½∇a·∇b_ℓ` in the form
  `secVar = torusDiv (a∇b_ℓ) - A h ∇h·∇b_ℓ`.
-/

open MeasureTheory Finset Real
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint.BgIbp

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
open RieszPoincare.Providers.SmoothCase.MiddleCore RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusIBP RieszPoincareDraft

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-! ### The profile on the lift -/

lemma profL_formula (j : ℕ) (c : UnitAddTorus (Fin d)) :
    ∃ cr : Fin d → ℝ, ∀ z : E d, profL d j c z =
      (1 + ((2 : ℝ) ^ j) ^ 2 * ∑ a, Real.sin (π * (z a - cr a)) ^ 2) ^ (-((d : ℝ) / 4)) := by
  set cr : Fin d → ℝ := fun a => (AddCircle.equivIco (1 : ℝ) 0 (c a) : ℝ)
  have hc : ∀ a, c a = ((cr a : ℝ) : UnitAddCircle) := fun a => AddCircle.coe_equivIco.symm
  refine ⟨cr, fun z => ?_⟩
  unfold profL profH
  have hs : ∑ a, Real.sin (π * ‖torusProj d z a - c a‖) ^ 2 =
      ∑ a, Real.sin (π * (z a - cr a)) ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hc a]
    show Real.sin (π * ‖((z a : ℝ) : UnitAddCircle) - ((cr a : ℝ) : UnitAddCircle)‖) ^ 2 = _
    rw [← AddCircle.coe_sub, sin_sq_pi_norm_coe]
  rw [hs]

lemma profL_pos (j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) : 0 < profL d j c z := by
  unfold profL profH; positivity

lemma contDiff_profL (j : ℕ) (c : UnitAddTorus (Fin d)) : ContDiff ℝ ∞ (profL d j c) :=
  contDiff_profH_lift j c

lemma chiP_proj (j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) :
    chiP d j c (torusProj d z) = profL d j c z ^ 2 := rfl

lemma two_mul_abs_le (q x : ℝ) : 2 * q * |x| ≤ 1 + q ^ 2 * x ^ 2 := by
  nlinarith [sq_nonneg (q * |x| - 1), sq_abs x]

/-- `|∇h| ≤ π (d+1)² 2^j h` on the lift. -/
theorem norm_fderiv_profL_le (j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) :
    ‖fderiv ℝ (profL d j c) z‖ ≤ π * ((d : ℝ) + 1) ^ 2 * (2 : ℝ) ^ j * profL d j c z := by
  obtain ⟨cr, hcr⟩ := profL_formula (d := d) j c
  set q : ℝ := (2 : ℝ) ^ j with hq
  have hq0 : 0 < q := by positivity
  set θ : Fin d → ℝ := fun a => π * (z a - cr a)
  set S : ℝ := ∑ a, Real.sin (θ a) ^ 2 with hSdef
  set base : (E d) → ℝ := fun z => 1 + q ^ 2 * ∑ a, Real.sin (π * (z a - cr a)) ^ 2
  have hS0 : 0 ≤ S := sum_nonneg fun a _ => sq_nonneg _
  have hb1 : 1 ≤ base z := by
    have : 0 ≤ q ^ 2 * S := by positivity
    show 1 ≤ 1 + q ^ 2 * S; linarith
  have hb0 : 0 < base z := lt_of_lt_of_le one_pos hb1
  have hfun : profL d j c = fun z => base z ^ (-((d : ℝ) / 4)) := funext hcr
  set D : Fin d → ((E d) →L[ℝ] ℝ) := fun a =>
    (2 * Real.sin (θ a) * Real.cos (θ a) * π) • (EuclideanSpace.proj a : (E d) →L[ℝ] ℝ)
  have hs : ∀ a, HasFDerivAt (fun z : E d => Real.sin (π * (z a - cr a)) ^ 2) (D a) z := by
    intro a
    have h1 : HasFDerivAt (fun z : E d => π * (z a - cr a))
        (π • (EuclideanSpace.proj a : (E d) →L[ℝ] ℝ)) z :=
      ((EuclideanSpace.proj a : (E d) →L[ℝ] ℝ).hasFDerivAt.sub_const (cr a)).const_mul π
    have h2 := h1.sin.pow 2
    refine h2.congr_fderiv ?_
    ext v
    simp only [D, θ]
    simp
    ring
  have hbase : HasFDerivAt base ((q ^ 2) • ∑ a, D a) z :=
    ((HasFDerivAt.fun_sum fun a _ => hs a).const_mul (q ^ 2)).const_add 1
  have hpow := hbase.rpow_const (p := -((d : ℝ) / 4)) (Or.inl hb0.ne')
  rw [hfun, hpow.fderiv]
  have hD : ∀ a, ‖D a‖ ≤ 2 * π * |Real.sin (θ a)| := fun a => by
    simp only [D]
    rw [norm_smul]
    have hp : ‖(EuclideanSpace.proj a : (E d) →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        rw [one_mul]; exact PiLp.norm_apply_le x a
    have hc : |Real.cos (θ a)| ≤ 1 := Real.abs_cos_le_one _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_two]
    have h0 : 0 ≤ 2 * |Real.sin (θ a)| := by positivity
    calc 2 * |Real.sin (θ a)| * |Real.cos (θ a)| * π * ‖(EuclideanSpace.proj a : (E d) →L[ℝ] ℝ)‖
        ≤ 2 * |Real.sin (θ a)| * 1 * π * 1 := by gcongr
      _ = 2 * π * |Real.sin (θ a)| := by ring
  have hsum : ‖(q ^ 2) • ∑ a, D a‖ ≤ π * q * ((d : ℝ) + 1) * base z := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖∑ a, D a‖ ≤ ∑ a, 2 * π * |Real.sin (θ a)| :=
      (norm_sum_le _ _).trans (sum_le_sum fun a _ => hD a)
    have h2 : q ^ 2 * ∑ a, 2 * π * |Real.sin (θ a)| ≤ π * q * ((d : ℝ) + S * q ^ 2) := by
      have : ∀ a, q ^ 2 * (2 * π * |Real.sin (θ a)|) ≤ π * q * (1 + q ^ 2 * Real.sin (θ a) ^ 2) :=
        fun a => by
          have := two_mul_abs_le q (Real.sin (θ a))
          have hπq : 0 ≤ π * q := by positivity
          nlinarith
      calc q ^ 2 * ∑ a, 2 * π * |Real.sin (θ a)| = ∑ a, q ^ 2 * (2 * π * |Real.sin (θ a)|) := by
            rw [mul_sum]
        _ ≤ ∑ a, π * q * (1 + q ^ 2 * Real.sin (θ a) ^ 2) := sum_le_sum fun a _ => this a
        _ = π * q * ((d : ℝ) + S * q ^ 2) := by
            rw [← mul_sum, sum_add_distrib, ← mul_sum, hSdef]
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            ring
    have h3 : (d : ℝ) + S * q ^ 2 ≤ ((d : ℝ) + 1) * base z := by
      show (d : ℝ) + S * q ^ 2 ≤ ((d : ℝ) + 1) * (1 + q ^ 2 * S)
      have : 0 ≤ (d : ℝ) * (q ^ 2 * S) := by positivity
      nlinarith
    calc q ^ 2 * ‖∑ a, D a‖ ≤ q ^ 2 * ∑ a, 2 * π * |Real.sin (θ a)| := by gcongr
      _ ≤ π * q * ((d : ℝ) + S * q ^ 2) := h2
      _ ≤ π * q * (((d : ℝ) + 1) * base z) := by gcongr
      _ = _ := by ring
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  have hp1 : base z ^ (-((d : ℝ) / 4) - 1) = base z ^ (-((d : ℝ) / 4)) / base z :=
    Real.rpow_sub_one hb0.ne' _
  rw [hp1, abs_of_pos (by positivity : 0 < base z ^ (-((d : ℝ) / 4)) / base z)]
  have hd4 : |-((d : ℝ) / 4)| ≤ (d : ℝ) + 1 := by
    rw [abs_neg, abs_of_nonneg (by positivity)]; linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)]
  have hh0 : 0 < base z ^ (-((d : ℝ) / 4)) := by positivity
  calc |-((d : ℝ) / 4)| * (base z ^ (-((d : ℝ) / 4)) / base z) * ‖(q ^ 2) • ∑ a, D a‖
      ≤ ((d : ℝ) + 1) * (base z ^ (-((d : ℝ) / 4)) / base z) *
          (π * q * ((d : ℝ) + 1) * base z) := by gcongr
    _ = π * ((d : ℝ) + 1) ^ 2 * q * base z ^ (-((d : ℝ) / 4)) := by field_simp
    _ = _ := rfl

/-- `C_χ = 2π(d+1)² 4^d π^d`. -/
noncomputable def Cchi (d : ℕ) : ℝ := 2 * (π * ((d : ℝ) + 1) ^ 2) * (4 ^ d * π ^ d)

lemma Cchi_nonneg (d : ℕ) : 0 ≤ Cchi d := by unfold Cchi; positivity

/-- `|χ(w+z) - χ(w)| ≤ C_χ 2^j χ(w+z) |z|` for `|z| ≤ r` (mean value + `chiP_comp`). -/
theorem chiL_sub_le (j : ℕ) (c : UnitAddTorus (Fin d)) (w z : E d)
    (hz : ‖z‖ ≤ ((2 : ℝ) ^ j)⁻¹) :
    |profL d j c (w + z) ^ 2 - profL d j c w ^ 2| ≤
      Cchi d * (2 : ℝ) ^ j * profL d j c (w + z) ^ 2 * ‖z‖ := by
  set h := profL d j c
  have hh : ContDiff ℝ ∞ h := contDiff_profL j c
  have hdiff : Differentiable ℝ (fun p => h p ^ 2) := (hh.pow 2).differentiable (by simp)
  set M := Cchi d * (2 : ℝ) ^ j * h (w + z) ^ 2
  have hbd : ∀ p ∈ Metric.closedBall (w + z) ‖z‖, ‖fderiv ℝ (fun p => h p ^ 2) p‖ ≤ M := by
    intro p hp
    have hpd : HasFDerivAt (fun p => h p ^ 2) ((2 * h p) • fderiv ℝ h p) p := by
      have := ((hh.differentiable (by simp)) p).hasFDerivAt.pow 2
      simpa using this
    rw [hpd.fderiv, norm_smul, Real.norm_of_nonneg (by linarith [profL_pos j c p])]
    have h1 := norm_fderiv_profL_le j c p
    have hcomp : h p ^ 2 ≤ 4 ^ d * π ^ d * h (w + z) ^ 2 := by
      have := chiP_comp (d := d) j c (x := w + z) (y := p) (by
        rw [Metric.mem_closedBall, dist_eq_norm] at hp
        rw [norm_sub_rev]; exact hp.trans hz)
      simpa [chiP_proj] using this
    have hp0 := profL_pos j c p
    calc 2 * h p * ‖fderiv ℝ h p‖ ≤ 2 * h p * (π * ((d : ℝ) + 1) ^ 2 * (2 : ℝ) ^ j * h p) := by
          gcongr
      _ = 2 * (π * ((d : ℝ) + 1) ^ 2) * (2 : ℝ) ^ j * h p ^ 2 := by ring
      _ ≤ 2 * (π * ((d : ℝ) + 1) ^ 2) * (2 : ℝ) ^ j * (4 ^ d * π ^ d * h (w + z) ^ 2) := by
          gcongr
      _ = M := by simp only [M, Cchi]; ring
  have hx : w + z ∈ Metric.closedBall (w + z) ‖z‖ := Metric.mem_closedBall_self (norm_nonneg _)
  have hw : w ∈ Metric.closedBall (w + z) ‖z‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm]; simp
  have := (convex_closedBall (w + z) ‖z‖).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => hdiff p) hbd hw hx
  rw [← Real.norm_eq_abs]
  simpa using this

/-! ### The field `a ∇b_ℓ` -/

/-- The torus field `x ↦ A h(x)² ∇b_ℓ(x)` (gradient of the lift, read at the representative). -/
noncomputable def bgField (d j : ℕ) (c : UnitAddTorus (Fin d)) (A : ℝ)
    (bl : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) : E d :=
  (A * profH d j c x ^ 2) • gradient (fun z => bl (torusProj d z)) (torusRep d x)

lemma bgField_lift (j : ℕ) (c : UnitAddTorus (Fin d)) (A : ℝ) (bl : UnitAddTorus (Fin d) → ℝ)
    (z : E d) :
    bgField d j c A bl (torusProj d z) =
      (A * profL d j c z ^ 2) • gradient (fun z => bl (torusProj d z)) z := by
  unfold bgField gradient
  rw [fderiv_lift_torusRep]
  rfl

lemma contDiff_bgField_lift (j : ℕ) (c : UnitAddTorus (Fin d)) (A : ℝ)
    {bl : UnitAddTorus (Fin d) → ℝ} (hbl : ContDiff ℝ ∞ (fun z => bl (torusProj d z))) :
    ContDiff ℝ 1 (fun z => bgField d j c A bl (torusProj d z)) := by
  have e : (fun z => bgField d j c A bl (torusProj d z)) = fun z =>
      (A * profL d j c z ^ 2) • (InnerProductSpace.toDual ℝ (E d)).symm
        (fderiv ℝ (fun z => bl (torusProj d z)) z) :=
    funext fun z => bgField_lift j c A bl z
  rw [e]
  have h1 : ContDiff ℝ 1 (fun z => A * profL d j c z ^ 2) :=
    contDiff_const.mul (((contDiff_profL j c).of_le (by exact_mod_cast le_top)).pow 2)
  exact h1.smul ((InnerProductSpace.toDual ℝ (E d)).symm.contDiff.comp
    (hbl.fderiv_right (m := 1) (by norm_cast)))

lemma fderiv_apply_gradient (F H : (E d) → ℝ) (y : E d) :
    fderiv ℝ F y (gradient H y) =
      ∑ a, fderiv ℝ F y (EuclideanSpace.single a 1) * fderiv ℝ H y (EuclideanSpace.single a 1) := by
  rw [← inner_gradient_eq, PiLp.inner_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [TorusKernel.gradient_apply_eq, TorusKernel.gradient_apply_eq]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- `div(A h² ∇B) = A(h² ΔB + 2h ∇h·∇B)` at the representative. -/
theorem torusDiv_bgField (j : ℕ) (c : UnitAddTorus (Fin d)) (A : ℝ)
    {bl : UnitAddTorus (Fin d) → ℝ} (hbl : ContDiff ℝ ∞ (fun z => bl (torusProj d z)))
    (x : UnitAddTorus (Fin d)) :
    torusDiv (bgField d j c A bl) x =
      A * (profL d j c (torusRep d x) ^ 2 * laplL (fun z => bl (torusProj d z)) (torusRep d x) +
        2 * profL d j c (torusRep d x) * fderiv ℝ (fun z => bl (torusProj d z)) (torusRep d x)
          (gradient (profL d j c) (torusRep d x))) := by
  unfold torusDiv laplL
  set B : (E d) → ℝ := fun z => bl (torusProj d z)
  set h := profL d j c
  set y := torusRep d x
  have hh : ContDiff ℝ ∞ h := contDiff_profL j c
  have hD : Differentiable ℝ (fderiv ℝ B) :=
    (hbl.fderiv_right (m := 1) (by norm_cast)).differentiable (by simp)
  have hφ : HasFDerivAt (fun z => A * h z ^ 2) (A • ((2 * h y) • fderiv ℝ h y)) y := by
    have := (((hh.differentiable (by simp)) y).hasFDerivAt.pow 2).const_mul A
    simpa using this
  have hcomp : ∀ a : Fin d, fderiv ℝ (fun z => bgField d j c A bl (torusProj d z) a) y
      (EuclideanSpace.single a 1) =
      A * h y ^ 2 * fderiv ℝ (fderiv ℝ B) y (EuclideanSpace.single a 1)
          (EuclideanSpace.single a 1) +
        fderiv ℝ B y (EuclideanSpace.single a 1) *
          (A * (2 * h y) * fderiv ℝ h y (EuclideanSpace.single a 1)) := by
    intro a
    have e : (fun z => bgField d j c A bl (torusProj d z) a) =
        fun z => (A * h z ^ 2) * fderiv ℝ B z (EuclideanSpace.single a 1) := funext fun z => by
      rw [bgField_lift, PiLp.smul_apply, smul_eq_mul, TorusKernel.gradient_apply_eq]
    rw [e]
    have hm := hφ.fun_mul ((hD y).hasFDerivAt.clm_apply
      (hasFDerivAt_const (EuclideanSpace.single a (1 : ℝ)) y))
    rw [hm.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.zero_apply, map_zero, zero_add]
    ring
  simp only [hcomp, sum_add_distrib]
  rw [fderiv_apply_gradient B h y]
  simp only [mul_add, Finset.mul_sum]
  congr 1
  · refine sum_congr rfl fun a _ => ?_; ring
  · refine sum_congr rfl fun a _ => ?_; ring

/-- **The source identity** `a Δb_ℓ + ½∇a·∇b_ℓ = div(a∇b_ℓ) - ½∇a·∇b_ℓ`, `a = λ a_J h²`. -/
theorem secVar_eq_torusDiv (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ R lam : ℝ)
    {bl : UnitAddTorus (Fin d) → ℝ} (hbl : ContDiff ℝ ∞ (fun z => bl (torusProj d z)))
    (x : UnitAddTorus (Fin d)) :
    secVar d j c ξ R lam (bl ∘ torusProj d) (torusRep d x) =
      torusDiv (bgField d j c (lam * aJ d ξ R) bl) x -
        lam * aJ d ξ R * profL d j c (torusRep d x) *
          fderiv ℝ (fun z => bl (torusProj d z)) (torusRep d x)
            (gradient (profL d j c) (torusRep d x)) := by
  rw [torusDiv_bgField j c _ hbl x]
  unfold secVar
  show lam * aJ d ξ R * (profL d j c (torusRep d x) ^ 2 *
      laplL (fun z => bl (torusProj d z)) (torusRep d x) +
    profL d j c (torusRep d x) * fderiv ℝ (fun z => bl (torusProj d z)) (torusRep d x)
      (gradient (profL d j c) (torusRep d x))) = _
  ring

end RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint.BgIbp
