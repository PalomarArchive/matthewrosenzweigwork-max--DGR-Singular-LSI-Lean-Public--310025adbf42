module

public import RieszPoincare.Providers.SmoothCase.MPRewrite.Family
public import RieszPoincare.Providers.SmoothCase.MidPoint.Steps

@[expose] public section

set_option autoImplicit false

/-!
# `RewriteStep`: the middlepoint bracket as one-body plus pair terms (source §2.5,
L1033–L1058, L1080–L1110, with `eq:plain-covariance`)

At a collision-free configuration `X`, for the full localized family `{v}` (all `|k| ≥ R`,
`R ≥ 1`) and any smooth first-order field `V`,
`-D_V U - λ∑_v D_v²U + λ∑_v D_v div D_v
  = ∑_i [V·∇b + ∑_{ℓ=1}^3 λ a_j(h²Δb_ℓ + h∇h·∇b_ℓ) + λ a_j hΔh](x_i)
    + β/N ∑_{i<k} pairTerm(x_i, shortLift(x_i - x_k))`.

Ingredients:
* `TorusPair.commonDeriv_potential` (`D_V U`) and `MidFreq.commonDeriv2_potential_general`
  (`D_v² U` for fields with self-transport);
* `MidFreq.commonDeriv_oneBody` and `torusDiv_locField` (`D_v div D_v` is one-body);
* the closed forms of `eq:plain-covariance` proved in `MPRewrite/Family.lean`
  (`∑_v B(v,v) = a_j h² tr B`, `∑_v (v·∇)v = a_j h∇h`, `∑_v v·∇div v = a_j hΔh`), as `HasSum`s,
  so every family sum is a genuine sum (no `tsum` junk value is used);
* summability of `∑_v D²G(z)(v_i - v_k, v_i - v_k)` (`summable_bilin_diff`);
* the periodic shift `torusRep x_i - torusRep x_k ↦ shortLift(x_i - x_k)` (a lattice vector),
  under which `∇G`, `D²G`, `V`, `v` and `W = ∑_v (v·∇)v` are invariant.
-/

open Real Finset
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.Providers.SmoothCase.MPRewrite

open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.SmoothCase.MiddleCore
open RieszPoincare.Providers.SmoothCase.MidFreq RieszPoincare.Providers.TorusKernel
open RieszPoincareDraft RieszPoincare.Providers.TorusIBP
open RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-! ### Periodic shifts -/

lemma fderiv_shift_invariant {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : (E d) → F} {p : E d} (hG : ∀ z, G (z + p) = G z) (z : E d) :
    fderiv ℝ G (z + p) = fderiv ℝ G z := by
  rw [← fderiv_comp_add_right]
  congr 1
  funext x
  exact hG x

lemma lift_add_null {F : Type*} (g : UnitAddTorus (Fin d) → F) {p : E d}
    (hp : torusProj d p = 0) (z : E d) : g (torusProj d (z + p)) = g (torusProj d z) := by
  rw [torusProj_add, hp, add_zero]

/-! ### Linearity of the background derivatives -/

lemma fderiv_add3 {B₁ B₂ B₃ : (E d) → ℝ} (h₁ : ContDiff ℝ ∞ B₁) (h₂ : ContDiff ℝ ∞ B₂)
    (h₃ : ContDiff ℝ ∞ B₃) (c₀ : ℝ) :
    fderiv ℝ (fun z => B₁ z + B₂ z + B₃ z + c₀) =
      fun y => fderiv ℝ B₁ y + fderiv ℝ B₂ y + fderiv ℝ B₃ y := by
  funext y
  have d1 : Differentiable ℝ B₁ := h₁.differentiable (by simp)
  have d2 : Differentiable ℝ B₂ := h₂.differentiable (by simp)
  have d3 : Differentiable ℝ B₃ := h₃.differentiable (by simp)
  rw [fderiv_add_const, fderiv_fun_add ((d1 y).fun_add (d2 y)) (d3 y), fderiv_fun_add (d1 y) (d2 y)]

lemma fderiv2_add3 {B₁ B₂ B₃ : (E d) → ℝ} (h₁ : ContDiff ℝ ∞ B₁) (h₂ : ContDiff ℝ ∞ B₂)
    (h₃ : ContDiff ℝ ∞ B₃) (c₀ : ℝ) (y : E d) :
    fderiv ℝ (fderiv ℝ (fun z => B₁ z + B₂ z + B₃ z + c₀)) y =
      fderiv ℝ (fderiv ℝ B₁) y + fderiv ℝ (fderiv ℝ B₂) y + fderiv ℝ (fderiv ℝ B₃) y := by
  rw [fderiv_add3 h₁ h₂ h₃ c₀]
  have d1 : Differentiable ℝ (fderiv ℝ B₁) :=
    (h₁.fderiv_right (m := 1) (by norm_cast)).differentiable (by simp)
  have d2 : Differentiable ℝ (fderiv ℝ B₂) :=
    (h₂.fderiv_right (m := 1) (by norm_cast)).differentiable (by simp)
  have d3 : Differentiable ℝ (fderiv ℝ B₃) :=
    (h₃.fderiv_right (m := 1) (by norm_cast)).differentiable (by simp)
  rw [fderiv_fun_add ((d1 y).fun_add (d2 y)) (d3 y), fderiv_fun_add (d1 y) (d2 y)]

/-! ### The final bookkeeping -/

lemma rewrite_algebra {N : ℕ} (β lam : ℝ) (a b c e : Fin N → ℝ) (P Q T : Fin N → Fin N → ℝ) :
    -(-∑ i, a i + β * ((N : ℝ)⁻¹ * ∑ i, ∑ k, if i < k then P i k else 0)) -
        lam * (-∑ i, (b i + c i) +
          β * ((N : ℝ)⁻¹ * ∑ i, ∑ k, if i < k then Q i k + T i k else 0)) +
        lam * ∑ i, e i =
      ∑ i, (a i + lam * (b i + c i) + lam * e i) +
        β * ((N : ℝ)⁻¹ * ∑ i, ∑ k, if i < k then -P i k - lam * (T i k + Q i k) else 0) := by
  have h1 : ∑ i, ∑ k, (if i < k then -P i k - lam * (T i k + Q i k) else 0) =
      -(∑ i, ∑ k, if i < k then P i k else 0) -
        lam * ∑ i, ∑ k, if i < k then Q i k + T i k else 0 := by
    rw [mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [h1]
  simp only [sum_add_distrib, ← mul_sum]
  ring

/-! ### `RewriteStep` -/

/-- **`RewriteStep`** (L1033–L1058, L1080–L1110, `eq:plain-covariance`). -/
theorem rewriteStep : RewriteStep := by
  intro d hd s a hs hsd ha ξ hξ hξ2 j c R hR lam N β b b₁ b₂ b₃ c₀ hb hb₁ hb₂ hb₃ V hV X hX
  have hd1 : 1 ≤ d := by omega
  -- the background
  have hBeq : (fun z => b (torusProj d z)) =
      fun z => (b₁ ∘ torusProj d) z + (b₂ ∘ torusProj d) z + (b₃ ∘ torusProj d) z + c₀ :=
    funext fun z => hb _
  have hBs : ContDiff ℝ ∞ (fun z => b (torusProj d z)) := by
    rw [hBeq]; exact ((hb₁.add hb₂).add hb₃).add contDiff_const
  have hdB : ∀ y, fderiv ℝ (fun z => b (torusProj d z)) y =
      fderiv ℝ (b₁ ∘ torusProj d) y + fderiv ℝ (b₂ ∘ torusProj d) y +
        fderiv ℝ (b₃ ∘ torusProj d) y := fun y => by
    rw [hBeq]; exact congrFun (fderiv_add3 hb₁ hb₂ hb₃ c₀) y
  have hd2B : ∀ y, fderiv ℝ (fderiv ℝ (fun z => b (torusProj d z))) y =
      fderiv ℝ (fderiv ℝ (b₁ ∘ torusProj d)) y + fderiv ℝ (fderiv ℝ (b₂ ∘ torusProj d)) y +
        fderiv ℝ (fderiv ℝ (b₃ ∘ torusProj d)) y := fun y => by
    rw [hBeq]; exact fderiv2_add3 hb₁ hb₂ hb₃ c₀ y
  have hqb : ∀ x, Real.log ((Real.exp ∘ b) x) = b x := fun x => Real.log_exp _
  have hU : Upot d s a N β b = fun X => -∑ i, Real.log ((Real.exp ∘ b) (X i)) +
      β * PairEnergy (RieszKernel d s a 0) X := by
    funext X; simp only [Upot, Function.comp_apply, Real.log_exp]
  -- `∑_v D_v² U`
  have hD2 : famSecond (locField d j c ξ R) (fun X => -∑ i, Real.log ((Real.exp ∘ b) (X i)) +
      β * PairEnergy (RieszKernel d s a 0) X) X =
      -∑ i, (fderiv ℝ (fun z => b (torusProj d z)) (torusRep d (X i))
          ((aJ d ξ R * HL d j c (torusRep d (X i))) • gradient (HL d j c) (torusRep d (X i))) +
        (aJ d ξ R * HL d j c (torusRep d (X i)) ^ 2) •
          ∑ a, fderiv ℝ (fderiv ℝ (fun z => b (torusProj d z))) (torusRep d (X i))
            (EuclideanSpace.single a 1) (EuclideanSpace.single a 1)) +
      β * ((N : ℝ)⁻¹ * ∑ i, ∑ k, if i < k then
        (fderiv ℝ (fun z => RieszKernel d s a 0 (torusProj d z))
            (torusRep d (X i) - torusRep d (X k))
            ((aJ d ξ R * HL d j c (torusRep d (X i))) • gradient (HL d j c) (torusRep d (X i)) -
              (aJ d ξ R * HL d j c (torusRep d (X k))) •
                gradient (HL d j c) (torusRep d (X k))) +
          ∑' v : LocIdx d R, fderiv ℝ (fderiv ℝ (fun z => RieszKernel d s a 0 (torusProj d z)))
            (torusRep d (X i) - torusRep d (X k))
            (locField d j c ξ R v (X i) - locField d j c ξ R v (X k))
            (locField d j c ξ R v (X i) - locField d j c ξ R v (X k)))
        else 0) := by
    unfold famSecond
    rw [tsum_congr fun v => commonDeriv2_potential_general hsd (Real.exp ∘ b) b hqb hBs
      (locField d j c ξ R v) (contDiff_locField_lift j c ξ v) hX]
    refine HasSum.tsum_eq ?_
    refine ((hasSum_sum fun i _ => ?_).neg).add
      (((hasSum_sum fun i _ => hasSum_sum fun k _ => ?_).mul_left _).mul_left _)
    · have h1 := (hasSum_selfTransport hd1 hξ hR j c (torusRep d (X i))).mapL
        (fderiv ℝ (fun z => b (torusProj d z)) (torusRep d (X i)))
      have h2 := hasSum_locField_bilin hd1 hξ hR j c
        (fderiv ℝ (fderiv ℝ (fun z => b (torusProj d z))) (torusRep d (X i))) (torusRep d (X i))
      rw [torusProj_torusRep] at h1 h2
      exact h1.add h2
    · by_cases hik : i < k
      · simp only [hik, if_true]
        have hA := (hasSum_selfTransport hd1 hξ hR j c (torusRep d (X i))).sub
          (hasSum_selfTransport hd1 hξ hR j c (torusRep d (X k)))
        rw [torusProj_torusRep, torusProj_torusRep] at hA
        exact (hA.mapL (fderiv ℝ (fun z => RieszKernel d s a 0 (torusProj d z))
          (torusRep d (X i) - torusRep d (X k)))).add
          (summable_bilin_diff hd1 hξ R j c _ (X i) (X k)).hasSum
      · simp only [hik, if_false]
        exact hasSum_zero
  -- `∑_v D_v div D_v`
  have hD3 : famDivDer (N := N) (locField d j c ξ R) X =
      ∑ i, aJ d ξ R * HL d j c (torusRep d (X i)) *
        ∑ a, fderiv ℝ (fderiv ℝ (HL d j c)) (torusRep d (X i)) (EuclideanSpace.single a 1)
          (EuclideanSpace.single a 1) := by
    unfold famDivDer
    have hv : ∀ v : LocIdx d R, commonDeriv (locField d j c ξ R v)
        (commonDiv (N := N) (locField d j c ξ R v)) X =
        ∑ i, fderiv ℝ (fun z => torusDiv (locField d j c ξ R v) (torusProj d z))
          (torusRep d (X i)) (locField d j c ξ R v (X i)) := fun v => by
      have hψ : Differentiable ℝ (fun z => torusDiv (locField d j c ξ R v) (torusProj d z)) := by
        rw [show (fun z => torusDiv (locField d j c ξ R v) (torusProj d z)) = psiL d j c ξ v from
          funext (torusDiv_locField j c ξ hR v)]
        exact (contDiff_psiL j c ξ v).differentiable (by simp)
      exact commonDeriv_oneBody _ hψ (fun y => by simp only [commonDiv, configLift_label]) X
    rw [tsum_congr hv]
    refine HasSum.tsum_eq (hasSum_sum fun i _ => ?_)
    have h := hasSum_divTransport hd1 hξ hR j c (torusRep d (X i))
    rwa [torusProj_torusRep] at h
  -- the pair terms, after the periodic shift
  have hpair : ∀ i k : Fin N,
      pairTerm d j c s a ξ R lam V (torusRep d (X i)) (shortLift d (X i - X k)) =
        -fderiv ℝ (fun z => RieszKernel d s a 0 (torusProj d z))
            (torusRep d (X i) - torusRep d (X k)) (V (X i) - V (X k)) -
          lam * ((∑' v : LocIdx d R,
              fderiv ℝ (fderiv ℝ (fun z => RieszKernel d s a 0 (torusProj d z)))
                (torusRep d (X i) - torusRep d (X k))
                (locField d j c ξ R v (X i) - locField d j c ξ R v (X k))
                (locField d j c ξ R v (X i) - locField d j c ξ R v (X k))) +
            fderiv ℝ (fun z => RieszKernel d s a 0 (torusProj d z))
              (torusRep d (X i) - torusRep d (X k))
              ((aJ d ξ R * HL d j c (torusRep d (X i))) • gradient (HL d j c) (torusRep d (X i)) -
                (aJ d ξ R * HL d j c (torusRep d (X k))) •
                  gradient (HL d j c) (torusRep d (X k)))) := fun i k => by
    set p : E d := torusRep d (X i) - torusRep d (X k) - shortLift d (X i - X k) with hp_def
    have hp : torusProj d p = 0 := by
      simp only [p, torusProj_sub, torusProj_torusRep, torusProj_shortLift, sub_self]
    have hz : torusRep d (X i) - torusRep d (X k) = shortLift d (X i - X k) + p := by
      simp only [p]; abel
    have hx : torusRep d (X i) - shortLift d (X i - X k) = torusRep d (X k) + p := by
      simp only [p]; abel
    have hprojx : torusProj d (torusRep d (X i) - shortLift d (X i - X k)) = X k := by
      rw [torusProj_sub, torusProj_torusRep, torusProj_shortLift, sub_sub_cancel]
    have hK : ∀ z, kerL d s a (z + p) = kerL d s a z := fun z =>
      lift_add_null (RieszKernel d s a 0) hp z
    have hG1 : fderiv ℝ (kerL d s a) (shortLift d (X i - X k)) =
        fderiv ℝ (fun z => RieszKernel d s a 0 (torusProj d z))
          (torusRep d (X i) - torusRep d (X k)) := by
      rw [hz]; exact (fderiv_shift_invariant hK _).symm
    have hG2 : fderiv ℝ (fderiv ℝ (kerL d s a)) (shortLift d (X i - X k)) =
        fderiv ℝ (fderiv ℝ (fun z => RieszKernel d s a 0 (torusProj d z)))
          (torusRep d (X i) - torusRep d (X k)) := by
      rw [hz]; exact (fderiv_shift_invariant (fderiv_shift_invariant hK) _).symm
    have hWx : accW d j c ξ R (torusRep d (X i)) =
        (aJ d ξ R * HL d j c (torusRep d (X i))) • gradient (HL d j c) (torusRep d (X i)) :=
      (hasSum_selfTransport hd1 hξ hR j c (torusRep d (X i))).tsum_eq
    have hWy : accW d j c ξ R (torusRep d (X i) - shortLift d (X i - X k)) =
        (aJ d ξ R * HL d j c (torusRep d (X k))) • gradient (HL d j c) (torusRep d (X k)) := by
      rw [hx]
      unfold accW
      have e : ∀ v : LocIdx d R,
          fderiv ℝ (fun y' => locField d j c ξ R v (torusProj d y')) (torusRep d (X k) + p)
            (locField d j c ξ R v (torusProj d (torusRep d (X k) + p))) =
          fderiv ℝ (fun y' => locField d j c ξ R v (torusProj d y')) (torusRep d (X k))
            (locField d j c ξ R v (torusProj d (torusRep d (X k)))) := fun v => by
        rw [fderiv_shift_invariant (fun z => lift_add_null (locField d j c ξ R v) hp z),
          lift_add_null (locField d j c ξ R v) hp]
      rw [tsum_congr e]
      exact (hasSum_selfTransport hd1 hξ hR j c (torusRep d (X k))).tsum_eq
    unfold pairTerm
    rw [hG1, hG2, hWx, hWy, hprojx, torusProj_torusRep]
  -- the one-body terms
  have hpl : profL d j c = HL d j c := rfl
  have hone : ∀ i : Fin N,
      firstTerm V (b ∘ torusProj d) (torusRep d (X i)) +
          secVar d j c ξ R lam (b₁ ∘ torusProj d) (torusRep d (X i)) +
          secVar d j c ξ R lam (b₂ ∘ torusProj d) (torusRep d (X i)) +
          secVar d j c ξ R lam (b₃ ∘ torusProj d) (torusRep d (X i)) +
          divTerm d j c ξ R lam (torusRep d (X i)) =
        fderiv ℝ (fun z => b (torusProj d z)) (torusRep d (X i)) (V (X i)) +
          lam * (fderiv ℝ (fun z => b (torusProj d z)) (torusRep d (X i))
              ((aJ d ξ R * HL d j c (torusRep d (X i))) • gradient (HL d j c) (torusRep d (X i))) +
            (aJ d ξ R * HL d j c (torusRep d (X i)) ^ 2) •
              ∑ a, fderiv ℝ (fderiv ℝ (fun z => b (torusProj d z))) (torusRep d (X i))
                (EuclideanSpace.single a 1) (EuclideanSpace.single a 1)) +
          lam * (aJ d ξ R * HL d j c (torusRep d (X i)) *
            ∑ a, fderiv ℝ (fderiv ℝ (HL d j c)) (torusRep d (X i)) (EuclideanSpace.single a 1)
              (EuclideanSpace.single a 1)) := fun i => by
    have hfirst : firstTerm V (b ∘ torusProj d) (torusRep d (X i)) =
        fderiv ℝ (fun z => b (torusProj d z)) (torusRep d (X i)) (V (X i)) := by
      unfold firstTerm; rw [torusProj_torusRep]; rfl
    rw [hfirst, hd2B, hdB]
    simp only [secVar, divTerm, laplL, hpl, ContinuousLinearMap.add_apply, map_smul, smul_eq_mul,
      sum_add_distrib]
    ring
  -- assemble
  rw [hU, commonDeriv_potential hsd (Real.exp ∘ b) b hqb hBs V hX, hD2, hD3]
  refine (rewrite_algebra β lam _ _ _ _ _ _ _).trans ?_
  congr 1
  · exact sum_congr rfl fun i _ => (hone i).symm
  · congr 2
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    split_ifs
    · exact (hpair i k).symm
    · rfl

end RieszPoincare.Providers.SmoothCase.MPRewrite
