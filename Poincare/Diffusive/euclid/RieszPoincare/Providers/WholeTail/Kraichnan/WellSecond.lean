import RieszPoincare.Providers.WholeTail.Kraichnan.ConfigDivergence

/-!
# The well part of `∑_w D_w² U` at particle level

Step 1 of the `eq:weighted-force` route (source L2156–L2159): for the common deformation
`D_w` (`(D_w)_i = w(x_i)`) and a `C²` one-particle potential `V`,

  `∑_w D_w² ∑_i V(x_i) = ∑_i c_M (h(x_i)² ΔV(x_i) + h(x_i) ∇h(x_i)·∇V(x_i))`,

i.e. `∑_i {A(x_i) : D²V(x_i) + B_w(x_i)·∇V(x_i)}` with `A = c_M h² I`, `B_w = c_M h ∇h`.
Also: linearity helpers for `wSum` (`WInt`, `wSum_add`, `wSum_finsetSum`).
-/

open MeasureTheory Set Filter Topology
open RieszPoincare.EuclidIBP
open scoped RealInnerProductSpace

namespace RieszPoincare.WholeTail.Kraichnan

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- Integrability of the `k`-integrand of `wSum`. -/
def WInt (n : ℕ) (M : ℝ) (F : (E n) → Fin (n + 1) → Bool → ℝ) : Prop :=
  Integrable fun k : E n => annInd M ‖k‖ * ∑ m, ∑ c, F k m c

lemma WInt.add {M : ℝ} {F G : (E n) → Fin (n + 1) → Bool → ℝ} (hF : WInt n M F)
    (hG : WInt n M G) : WInt n M (fun k m c => F k m c + G k m c) := by
  unfold WInt at *
  refine (hF.add hG).congr (Eventually.of_forall fun k => ?_)
  simp only [Pi.add_apply, Finset.sum_add_distrib]; ring

lemma WInt.const_mul {M : ℝ} {F : (E n) → Fin (n + 1) → Bool → ℝ} (hF : WInt n M F) (C : ℝ) :
    WInt n M (fun k m c => C * F k m c) := by
  unfold WInt at *
  refine (hF.const_mul C).congr (Eventually.of_forall fun k => ?_)
  simp only [← Finset.mul_sum]; ring

lemma WInt.finsetSum {ι : Type*} (s : Finset ι) {M : ℝ}
    {F : ι → (E n) → Fin (n + 1) → Bool → ℝ} (hF : ∀ i ∈ s, WInt n M (F i)) :
    WInt n M (fun k m c => ∑ i ∈ s, F i k m c) := by
  unfold WInt at *
  refine (integrable_finsetSum s hF).congr (Eventually.of_forall fun k => ?_)
  simp only [Finset.mul_sum]
  exact ((Finset.sum_congr rfl fun m _ => Finset.sum_comm).trans Finset.sum_comm).symm

lemma wSum_add {M : ℝ} {F G : (E n) → Fin (n + 1) → Bool → ℝ} (hF : WInt n M F)
    (hG : WInt n M G) :
    wSum n M (fun k m c => F k m c + G k m c) = wSum n M F + wSum n M G := by
  unfold wSum
  rw [← integral_add hF hG]
  congr 1; funext k
  simp only [Finset.sum_add_distrib]; ring

lemma wSum_sub {M : ℝ} {F G : (E n) → Fin (n + 1) → Bool → ℝ} (hF : WInt n M F)
    (hG : WInt n M G) :
    wSum n M (fun k m c => F k m c - G k m c) = wSum n M F - wSum n M G := by
  unfold wSum
  rw [← integral_sub hF hG]
  congr 1; funext k
  simp only [Finset.sum_sub_distrib]; ring

lemma wSum_finsetSum {ι : Type*} (s : Finset ι) {M : ℝ}
    {F : ι → (E n) → Fin (n + 1) → Bool → ℝ} (hF : ∀ i ∈ s, WInt n M (F i)) :
    wSum n M (fun k m c => ∑ i ∈ s, F i k m c) = ∑ i ∈ s, wSum n M (F i) := by
  unfold wSum
  rw [← integral_finsetSum s hF]
  congr 1; funext k
  simp only [Finset.mul_sum]
  exact (Finset.sum_congr rfl fun m _ => Finset.sum_comm).trans Finset.sum_comm

lemma wSum_congr {M : ℝ} {F G : (E n) → Fin (n + 1) → Bool → ℝ}
    (h : ∀ k m c, F k m c = G k m c) : wSum n M F = wSum n M G := by
  have : F = G := funext fun k => funext fun m => funext fun c => h k m c
  rw [this]

lemma WInt.congr {M : ℝ} {F G : (E n) → Fin (n + 1) → Bool → ℝ} (hF : WInt n M F)
    (h : ∀ k m c, F k m c = G k m c) : WInt n M G := by
  have : F = G := funext fun k => funext fun m => funext fun c => h k m c
  rwa [← this]

/-- Integrability of a bilinear form in the field values. -/
lemma wInt_bilin {ξ : ℝ} (hξ : 0 ≤ ξ) (M : ℝ) (h : (E n) → ℝ) (x : E n)
    (B : Fin (n + 1) → Fin (n + 1) → ℝ) :
    WInt n M (fun k m c => ∑ i, ∑ j, B i j * (⟪envField n ξ h k m c x, EuclideanSpace.single i 1⟫ *
      ⟪envField n ξ h k m c x, EuclideanSpace.single j 1⟫)) := by
  have := WInt.finsetSum (n := n) (M := M) Finset.univ (fun i _ => WInt.finsetSum Finset.univ
    (fun j _ => WInt.const_mul (integrable_covTerm hξ M h x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)) (B i j)))
  exact this

/-- `D²g(x)(w,w) = ∑_{ij} ∂_i∂_j g (w·e_i)(w·e_j)`. -/
lemma bilin_expand_inner (B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ) (u : E n) :
    B u u = ∑ i, ∑ j, B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
      (⟪u, EuclideanSpace.single i 1⟫ * ⟪u, EuclideanSpace.single j 1⟫) := by
  rw [bilin_expand B u u]
  simp only [inner_single_right']

/-- Integrability of the acceleration term where `h(x) ≠ 0`. -/
lemma wInt_accel {ξ : ℝ} (hξ : 0 ≤ ξ) (M : ℝ) {h : (E n) → ℝ} {x : E n}
    (hh : DifferentiableAt ℝ h x) (hx : h x ≠ 0) (v : E n) :
    WInt n M (fun k m c => ⟪fderiv ℝ (envField n ξ h k m c) x (envField n ξ h k m c x), v⟫) := by
  refine ((wInt_bilin hξ M h x fun i j => fderiv ℝ h x (EuclideanSpace.single i 1) * v j).const_mul
    (h x)⁻¹).congr fun k m c => ?_
  rw [← h_mul_accel hh]; field_simp

/-- Second directional derivative of a one-body sum along a common deformation. -/
lemma dD_dD_sum_comp {g : (E n) → ℝ} (hg : ContDiff ℝ 2 g) {v : (E n) → E n}
    (hv : Differentiable ℝ v) (X : ParticleConfig (n + 1) N) :
    dD (dD (fun X => ∑ i, g (ParticlePosition X i)) (commonField v)) (commonField v) X =
      ∑ i, (fderiv ℝ (fderiv ℝ g) (ParticlePosition X i) (v (ParticlePosition X i))
          (v (ParticlePosition X i)) +
        fderiv ℝ g (ParticlePosition X i) (fderiv ℝ v (ParticlePosition X i)
          (v (ParticlePosition X i)))) := by
  have hg1 : Differentiable ℝ g := hg.differentiable two_ne_zero
  have hD : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have e : dD (fun X => ∑ i, g (ParticlePosition X i)) (commonField (N := N) v) =
      fun X => ∑ i, (fun x => fderiv ℝ g x (v x)) (ParticlePosition X i) := by
    funext X; exact dD_sum_comp hg1 v X
  have hG : Differentiable ℝ (fun x => fderiv ℝ g x (v x)) := hD.clm_apply hv
  rw [e, dD_sum_comp hG v X]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_clm_apply (hD _) (hv _)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  ring

/-- Per particle: `∑_w (D²V(w,w) + ∇V·(w·∇)w)(x) = c_M (h²ΔV + h ∇h·∇V)(x)`. -/
lemma wSum_well_point {ξ : ℝ} (hξ : 0 ≤ ξ) (M : ℝ) {h : (E n) → ℝ} {x : E n}
    (hh : DifferentiableAt ℝ h x) (hx : h x ≠ 0) (V : (E n) → ℝ) :
    WInt n M (fun k m c => fderiv ℝ (fderiv ℝ V) x (envField n ξ h k m c x)
        (envField n ξ h k m c x) +
      fderiv ℝ V x (fderiv ℝ (envField n ξ h k m c) x (envField n ξ h k m c x))) ∧
    wSum n M (fun k m c => fderiv ℝ (fderiv ℝ V) x (envField n ξ h k m c x)
        (envField n ξ h k m c x) +
      fderiv ℝ V x (fderiv ℝ (envField n ξ h k m c) x (envField n ξ h k m c x))) =
      cM n ξ M * (h x ^ 2 * ∑ j, fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single j 1) + h x * fderiv ℝ h x (gradient V x)) := by
  have e1 : ∀ k m c, fderiv ℝ (fderiv ℝ V) x (envField n ξ h k m c x) (envField n ξ h k m c x) =
      ∑ i, ∑ j, fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
        (⟪envField n ξ h k m c x, EuclideanSpace.single i 1⟫ *
          ⟪envField n ξ h k m c x, EuclideanSpace.single j 1⟫) :=
    fun k m c => bilin_expand_inner _ _
  have e2 : ∀ k m c, fderiv ℝ V x (fderiv ℝ (envField n ξ h k m c) x (envField n ξ h k m c x)) =
      ⟪fderiv ℝ (envField n ξ h k m c) x (envField n ξ h k m c x), gradient V x⟫ := by
    intro k m c
    rw [real_inner_comm, inner_gradient_eq_fderiv]
  have i1 := (wInt_bilin hξ M h x fun i j =>
    fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).congr
      fun k m c => (e1 k m c).symm
  have i2 := (wInt_accel hξ M hh hx (gradient V x)).congr fun k m c => (e2 k m c).symm
  refine ⟨i1.add i2, ?_⟩
  rw [wSum_add i1 i2, wSum_congr e1, wSum_congr e2, wSum_bilin hξ M h x,
    wSum_field_accel' hξ M hh hx]
  ring

/-- **Step 1: the well part of `∑_w D_w² U`.**
`∑_w D_w² ∑_i V(x_i) = ∑_i c_M (h(x_i)² ΔV(x_i) + h(x_i) ∇h(x_i)·∇V(x_i))` for a positive
`C²` envelope and `V ∈ C²`. -/
theorem wSum_config_well {ξ : ℝ} (hξ : 0 ≤ ξ) (M : ℝ) {h : (E n) → ℝ} (hh : ContDiff ℝ 2 h)
    (hpos : ∀ x, 0 < h x) {V : (E n) → ℝ} (hV : ContDiff ℝ 2 V) (X : ParticleConfig (n + 1) N) :
    wSum n M (fun k m c => dD (dD (fun X => ∑ i, V (ParticlePosition X i))
        (commonField (envField n ξ h k m c))) (commonField (envField n ξ h k m c)) X) =
      ∑ i, cM n ξ M * (h (ParticlePosition X i) ^ 2 *
          ∑ j, fderiv ℝ (fderiv ℝ V) (ParticlePosition X i) (EuclideanSpace.single j 1)
            (EuclideanSpace.single j 1) +
        h (ParticlePosition X i) * fderiv ℝ h (ParticlePosition X i)
          (gradient V (ParticlePosition X i))) := by
  have hdiff : ∀ k m c, Differentiable ℝ (envField n ξ h k m c) := fun k m c =>
    (contDiff_envField hh k m c).differentiable two_ne_zero
  have hdh : Differentiable ℝ h := hh.differentiable two_ne_zero
  rw [wSum_congr fun k m c => dD_dD_sum_comp hV (hdiff k m c) X]
  rw [wSum_finsetSum _ fun i _ => (wSum_well_point hξ M (hdh _) (hpos _).ne' V).1]
  exact Finset.sum_congr rfl fun i _ => (wSum_well_point hξ M (hdh _) (hpos _).ne' V).2

end RieszPoincare.WholeTail.Kraichnan
