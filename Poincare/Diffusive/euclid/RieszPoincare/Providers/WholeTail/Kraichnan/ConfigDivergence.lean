import RieszPoincare.Providers.WholeTail.Kraichnan.FieldDerivatives
import RieszPoincare.Providers.WholeTail.Kraichnan.AnnulusGibbs

/-!
# Configuration-level divergence term of the `Σ_w` identity

For the common deformation `D_w` (`(D_w)_i = w(x_i)`): `div D_w (X) = ∑_i div w(x_i)` and
`D_w div D_w (X) = ∑_i w(x_i)·∇ div w(x_i)`; summed over the fields (source L2064–L2066,
L2138–L2139): `∑_w D_w div D_w (X) = c_M ∑_i h(x_i) Δh(x_i)` for a positive `C²` envelope.
-/

open MeasureTheory Set Filter Topology
open RieszPoincare.EuclidIBP
open scoped RealInnerProductSpace

namespace RieszPoincare.WholeTail.Kraichnan

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

lemma particlePosition_commonField (v : (E n) → E n) (X : ParticleConfig (n + 1) N) (i : Fin N) :
    ParticlePosition (commonField v X) i = v (ParticlePosition X i) := by
  ext j; rfl

lemma cdiv_commonField {v : (E n) → E n} (hv : ContDiff ℝ 1 v) :
    cdiv (commonField (N := N) v) = fun X => ∑ i, odiv v (ParticlePosition X i) := by
  funext X
  exact div_commonField hv X

lemma dD_sum_comp {g : (E n) → ℝ} (hg : Differentiable ℝ g) (v : (E n) → E n)
    (X : ParticleConfig (n + 1) N) :
    dD (fun X => ∑ i, g (ParticlePosition X i)) (commonField v) X =
      ∑ i, fderiv ℝ g (ParticlePosition X i) (v (ParticlePosition X i)) := by
  have hd : HasFDerivAt (fun X : ParticleConfig (n + 1) N => ∑ i, g (ParticlePosition X i))
      (∑ i, (fderiv ℝ g (ParticlePosition X i)).comp (posCLM (n + 1) N i)) X := by
    refine HasFDerivAt.fun_sum (u := Finset.univ)
      (A := fun i (X : ParticleConfig (n + 1) N) => g (ParticlePosition X i)) fun i _ => ?_
    exact (hg _).hasFDerivAt.comp X (posCLM (n + 1) N i).hasFDerivAt
  unfold dD
  rw [hd.fderiv, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ContinuousLinearMap.comp_apply, posCLM_apply, particlePosition_commonField]

lemma contDiff_envField {ξ : ℝ} {h : (E n) → ℝ} (hh : ContDiff ℝ 2 h) (k : E n)
    (m : Fin (n + 1)) (c : Bool) : ContDiff ℝ 2 (envField n ξ h k m c) := by
  have hin : ContDiff ℝ 2 (fun x : E n => ⟪k, x⟫) := contDiff_const.inner ℝ contDiff_id
  have ht : ContDiff ℝ 2 (fun x : E n => trig c ⟪k, x⟫) := by
    cases c
    · exact Real.contDiff_sin.comp hin
    · exact Real.contDiff_cos.comp hin
  have hs : ContDiff ℝ 2 (fun x : E n => ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ) / 2) * h x *
      trig c ⟪k, x⟫) := (contDiff_const.mul hh).mul ht
  exact hs.smul (contDiff_const (c := transv k m))

lemma sum4_comm (f : Fin (n + 1) → Bool → Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∑ m, ∑ c, ∑ i, ∑ j, f m c i j = ∑ i, ∑ j, ∑ m, ∑ c, f m c i j :=
  calc ∑ m, ∑ c, ∑ i, ∑ j, f m c i j = ∑ m, ∑ i, ∑ c, ∑ j, f m c i j :=
        Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = ∑ m, ∑ i, ∑ j, ∑ c, f m c i j :=
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ m, ∑ j, ∑ c, f m c i j := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ m, ∑ c, f m c i j := Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- `D_w div D_w (X) = ∑_i w(x_i)·∇ div w(x_i)`. -/
lemma dD_cdiv_commonField {ξ : ℝ} {h : (E n) → ℝ} (hh : ContDiff ℝ 2 h) (k : E n)
    (m : Fin (n + 1)) (c : Bool) (X : ParticleConfig (n + 1) N) :
    dD (cdiv (commonField (N := N) (envField n ξ h k m c))) (commonField (envField n ξ h k m c)) X =
      ∑ i, fderiv ℝ (odiv (envField n ξ h k m c)) (ParticlePosition X i)
        (envField n ξ h k m c (ParticlePosition X i)) := by
  rw [cdiv_commonField ((contDiff_envField hh k m c).of_le one_le_two)]
  refine dD_sum_comp ?_ _ X
  rw [odiv_envField (hh.differentiable two_ne_zero)]
  have hin : Differentiable ℝ (fun x : E n => ⟪k, x⟫) :=
    (differentiable_const k).inner ℝ differentiable_id
  have ht : Differentiable ℝ (fun x : E n => trig c ⟪k, x⟫) := by
    cases c
    · exact Real.differentiable_sin.comp hin
    · exact Real.differentiable_cos.comp hin
  have hD : Differentiable ℝ (fun x => fderiv ℝ h x (transv k m)) :=
    ((hh.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero).clm_apply
      (differentiable_const _)
  exact ((differentiable_const _).mul ht).mul hD

/-- **`∑_w D_w div D_w (X) = c_M ∑_i h(x_i) Δh(x_i)`** for an envelope `h > 0`. -/
theorem wSum_config_div {ξ : ℝ} (hξ : 0 ≤ ξ) (M : ℝ) {h : (E n) → ℝ} (hh : ContDiff ℝ 2 h)
    (hpos : ∀ x, 0 < h x) (X : ParticleConfig (n + 1) N) :
    wSum n M (fun k m c => dD (cdiv (commonField (N := N) (envField n ξ h k m c)))
        (commonField (envField n ξ h k m c)) X) =
      ∑ i, cM n ξ M * h (ParticlePosition X i) * ∑ j, fderiv ℝ (fderiv ℝ h) (ParticlePosition X i)
        (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) := by
  simp_rw [dD_cdiv_commonField hh]
  -- integrability of each particle's term
  have hI : ∀ i, Integrable fun k : E n => annInd M ‖k‖ * ∑ m, ∑ c,
      fderiv ℝ (odiv (envField n ξ h k m c)) (ParticlePosition X i)
        (envField n ξ h k m c (ParticlePosition X i)) := by
    intro i
    set x := ParticlePosition X i
    have hx : h x ≠ 0 := (hpos x).ne'
    have e : ∀ k : E n, annInd M ‖k‖ * ∑ m, ∑ c, fderiv ℝ (odiv (envField n ξ h k m c)) x
        (envField n ξ h k m c x) = (h x)⁻¹ * ∑ a, ∑ b,
          fderiv ℝ (fderiv ℝ h) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) *
          (annInd M ‖k‖ * ∑ m, ∑ c, ⟪envField n ξ h k m c x, EuclideanSpace.single a 1⟫ *
            ⟪envField n ξ h k m c x, EuclideanSpace.single b 1⟫) := by
      intro k
      have hp : ∀ m c, fderiv ℝ (odiv (envField n ξ h k m c)) x (envField n ξ h k m c x) =
          (h x)⁻¹ * ∑ a, ∑ b, fderiv ℝ (fderiv ℝ h) x (EuclideanSpace.single a 1)
            (EuclideanSpace.single b 1) * (⟪envField n ξ h k m c x, EuclideanSpace.single a 1⟫ *
              ⟪envField n ξ h k m c x, EuclideanSpace.single b 1⟫) := by
        intro m c; rw [← h_mul_fderiv_odiv hh]; field_simp
      simp_rw [hp, Finset.mul_sum]
      rw [sum4_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun c _ => by ring
    simp_rw [e]
    exact (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (integrable_covTerm hξ M h x _ _).const_mul _).const_mul _
  unfold wSum
  have hsw : ∀ k : E n, annInd M ‖k‖ * ∑ m, ∑ c, ∑ i,
      fderiv ℝ (odiv (envField n ξ h k m c)) (ParticlePosition X i)
        (envField n ξ h k m c (ParticlePosition X i)) =
      ∑ i, annInd M ‖k‖ * ∑ m, ∑ c, fderiv ℝ (odiv (envField n ξ h k m c)) (ParticlePosition X i)
        (envField n ξ h k m c (ParticlePosition X i)) := by
    intro k
    simp only [Finset.mul_sum]
    exact (Finset.sum_congr rfl fun m _ => Finset.sum_comm).trans Finset.sum_comm
  simp_rw [hsw]
  rw [integral_finsetSum _ fun i _ => hI i]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := wSum_field_div' hξ M hh (hpos (ParticlePosition X i)).ne'
  unfold wSum at this
  exact this

end RieszPoincare.WholeTail.Kraichnan
