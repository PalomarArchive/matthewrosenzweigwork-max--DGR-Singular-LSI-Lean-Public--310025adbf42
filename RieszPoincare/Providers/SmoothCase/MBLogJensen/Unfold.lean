module

public import RieszPoincare.Providers.SmoothCase.MacroBnd.Interfaces
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

@[expose] public section

set_option autoImplicit false

/-!
# Unfolding `ℝ^d`-integrals of small-support functions to `𝕋^d`, and periodization

Infrastructure for `eq:macrobnd#jensen-sup-bound` / `eq:macrobnd#log-density-H1`
(proof-route: Euclidean mollification of the periodic lift, `ContDiffBump` + Mathlib's
a.e. convergence of normed-bump convolutions).

* `integral_unfold`, `lintegral_unfold`: for `f` vanishing outside `ball x (1/2)` and `G` on
  `𝕋^d`, `∫_{ℝ^d} f(y) G(π y) dy = ∫_{𝕋^d} f(x + s(t - π x)) G(t) dt` (`s = shortLift`);
* `per ψ = ψ ∘ s ∘ π` for `ψ` supported in `ball 0 (1/4)` is locally a translate of `ψ`,
  hence smooth when `ψ` is, with `D(per ψ)(w) = Dψ(s(π w))`;
* `torusDist_triangle`, `torusDist_self`, `torusDist_le_diam`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

namespace RieszPoincare.Providers.SmoothCase.MBLogJensen

open RieszPoincareDraft RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusKernel

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

lemma abs_apply_le_norm (a : E d) (j : Fin d) : |a j| ≤ ‖a‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le a j

/-- A vector with all coordinates in `[-1/2, 1/2)` is its own centred representative. -/
lemma shortLift_torusProj {a : E d} (ha : ∀ j, -(1 / 2 : ℝ) ≤ a j ∧ a j < 1 / 2) :
    shortLift d (torusProj d a) = a := by
  ext j
  simp only [shortLift, torusProj, PiLp.toLp_apply]
  have hmem : a j ∈ Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1) := ⟨(ha j).1, by linarith [(ha j).2]⟩
  rw [AddCircle.equivIco_coe_eq hmem]

lemma shortLift_torusProj_of_norm {a : E d} (ha : ‖a‖ < 1 / 2) :
    shortLift d (torusProj d a) = a :=
  shortLift_torusProj fun j => by
    have h := abs_lt.mp (lt_of_le_of_lt (abs_apply_le_norm a j) ha)
    exact ⟨h.1.le, h.2⟩

lemma torusProj_sub_shortLift (w : E d) :
    torusProj d (w - shortLift d (torusProj d w)) = 0 := by
  rw [TorusPair.torusProj_sub, torusProj_shortLift, sub_self]

lemma torusProj_zero (d : ℕ) : torusProj d (0 : E d) = 0 := by
  funext j; simp [torusProj]

/-! ### Torus distance -/

lemma torusDist_self (x : UnitAddTorus (Fin d)) : torusDist x x = 0 := by
  refine le_antisymm ?_ (torusDist_nonneg x x)
  rw [torusDist_eq]
  have := norm_shortLift_le (d := d) (x := x - x) (z := 0) (by rw [torusProj_zero, sub_self])
  simpa using this

lemma torusDist_triangle (x y z : UnitAddTorus (Fin d)) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  rw [torusDist_eq, torusDist_eq, torusDist_eq]
  refine (norm_shortLift_le (z := shortLift d (x - y) + shortLift d (y - z)) ?_).trans
    (norm_add_le _ _)
  rw [TorusPair.torusProj_add, torusProj_shortLift, torusProj_shortLift]
  abel

lemma torusDist_le_diam (x y : UnitAddTorus (Fin d)) : torusDist x y ≤ MacroBnd.torusDiam d := by
  rw [torusDist_eq, MacroBnd.torusDiam]
  have h := norm_sq_le_of_half (abs_shortLift_le (x - y))
  have h4 : Real.sqrt ((d : ℝ) / 4) = Real.sqrt d / 2 := by
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← h4, ← Real.sqrt_sq (norm_nonneg (shortLift d (x - y)))]
  exact Real.sqrt_le_sqrt h

/-! ### Periodization -/

/-- Periodization `w ↦ ψ(s(π w))` of a function supported in `ball 0 (1/4)`. -/
noncomputable def per (ψ : (E d) → ℝ) (w : E d) : ℝ := ψ (shortLift d (torusProj d w))

lemma per_local {ψ : (E d) → ℝ} (hψ : ∀ y, ψ y ≠ 0 → ‖y‖ < 1 / 4) (w₀ w : E d)
    (hw : ‖w - w₀‖ < 1 / 4) :
    per ψ w = ψ (w - (w₀ - shortLift d (torusProj d w₀))) := by
  set k₀ := w₀ - shortLift d (torusProj d w₀) with hk₀
  have hk0 : torusProj d k₀ = 0 := torusProj_sub_shortLift w₀
  set c := shortLift d (torusProj d w) with hc
  unfold per
  rw [← hc]
  have key : ψ c ≠ 0 ∨ ψ (w - k₀) ≠ 0 → c = w - k₀ := by
    rintro (h | h)
    · have hn := hψ _ h
      set k := w - c with hk
      have hkp : torusProj d k = 0 := by
        rw [hk, TorusPair.torusProj_sub, hc, torusProj_shortLift, sub_self]
      have h1 : ‖w₀ - k‖ < 1 / 2 := by
        have : w₀ - k = -(w - w₀) + c := by rw [hk]; abel
        rw [this]
        calc ‖-(w - w₀) + c‖ ≤ ‖w - w₀‖ + ‖c‖ := by
              refine (norm_add_le _ _).trans ?_; rw [norm_neg]
          _ < 1 / 2 := by linarith
      have h2 : torusProj d (w₀ - k) = torusProj d w₀ := by
        rw [TorusPair.torusProj_sub, hkp, sub_zero]
      have h3 : shortLift d (torusProj d w₀) = w₀ - k := by
        rw [← h2]; exact shortLift_torusProj_of_norm h1
      rw [hk₀, h3, hk]; abel
    · have hn := hψ _ h
      have h2 : torusProj d (w - k₀) = torusProj d w := by
        rw [TorusPair.torusProj_sub, hk0, sub_zero]
      rw [hc, ← h2]
      exact shortLift_torusProj_of_norm (by linarith)
  by_cases hck : c = w - k₀
  · rw [hck]
  · have h1 : ψ c = 0 := by by_contra h; exact hck (key (Or.inl h))
    have h2 : ψ (w - k₀) = 0 := by by_contra h; exact hck (key (Or.inr h))
    rw [h1, h2]

lemma per_eventuallyEq {ψ : (E d) → ℝ} (hψ : ∀ y, ψ y ≠ 0 → ‖y‖ < 1 / 4) (w₀ : E d) :
    per ψ =ᶠ[𝓝 w₀] fun w => ψ (w - (w₀ - shortLift d (torusProj d w₀))) := by
  filter_upwards [Metric.ball_mem_nhds w₀ (by norm_num : (0 : ℝ) < 1 / 4)] with w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  exact per_local hψ w₀ w hw

lemma contDiff_per {ψ : (E d) → ℝ} (hψ : ∀ y, ψ y ≠ 0 → ‖y‖ < 1 / 4) {n : WithTop ℕ∞}
    (hc : ContDiff ℝ n ψ) : ContDiff ℝ n (per ψ) := by
  rw [contDiff_iff_contDiffAt]
  intro w₀
  exact ((hc.comp (contDiff_id.sub contDiff_const)).contDiffAt).congr_of_eventuallyEq
    (per_eventuallyEq hψ w₀)

lemma fderiv_per {ψ : (E d) → ℝ} (hψ : ∀ y, ψ y ≠ 0 → ‖y‖ < 1 / 4) (w₀ : E d) :
    fderiv ℝ (per ψ) w₀ = fderiv ℝ ψ (shortLift d (torusProj d w₀)) := by
  rw [(per_eventuallyEq hψ w₀).fderiv_eq, fderiv_comp_sub, sub_sub_cancel]

/-! ### Unfolding -/

/-- The half-open centred box `(-1/2, 1/2]^d`. -/
def box (d : ℕ) : Set (Fin d → ℝ) := Set.univ.pi fun _ => Ioc (-(1 / 2 : ℝ)) (-(1 / 2) + 1)

lemma measurableSet_box : MeasurableSet (box d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

lemma coverMap_eq_torusProj (u : Fin d → ℝ) : coverMap d u = torusProj d (WithLp.toLp 2 u) := rfl

lemma half_le_norm_of_not_mem_box {u : Fin d → ℝ} (hu : u ∉ box d) :
    1 / 2 ≤ ‖(WithLp.toLp 2 u : E d)‖ := by
  simp only [box, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioc, not_forall,
    not_and_or, not_lt, not_le] at hu
  obtain ⟨j, hj⟩ := hu
  have h := abs_apply_le_norm (WithLp.toLp 2 u : E d) j
  simp only [PiLp.toLp_apply] at h
  rcases hj with hj | hj
  · have : 1 / 2 ≤ |u j| := by rw [abs_of_neg (by linarith)]; linarith
    linarith
  · have : 1 / 2 ≤ |u j| := by rw [abs_of_pos (by linarith)]; linarith
    linarith

lemma box_aux {β : Type*} [Zero β] {f : (E d) → β} {x : E d}
    (hf : ∀ y, f y ≠ 0 → ‖y - x‖ < 1 / 2) {u : Fin d → ℝ} (hu : u ∈ box d) :
    f (x + WithLp.toLp 2 u) = f (x + shortLift d (coverMap d u)) := by
  have hu' := fun j => hu j (mem_univ j)
  by_cases hlt : ∀ j, u j < 1 / 2
  · rw [coverMap_eq_torusProj, shortLift_torusProj]
    intro j
    simp only [PiLp.toLp_apply]
    exact ⟨(hu' j).1.le, hlt j⟩
  · push_neg at hlt
    obtain ⟨j, hj⟩ := hlt
    have hj' : u j = -(1 / 2) + 1 := le_antisymm (by have := (hu' j).2; linarith)
      (by linarith)
    have h1 : f (x + WithLp.toLp 2 u) = 0 := by
      by_contra hne
      have h := hf _ hne
      rw [add_sub_cancel_left] at h
      have h' := abs_apply_le_norm (WithLp.toLp 2 u : E d) j
      simp only [PiLp.toLp_apply, hj'] at h'
      norm_num at h'
      linarith
    have h2 : f (x + shortLift d (coverMap d u)) = 0 := by
      by_contra hne
      have h := hf _ hne
      rw [add_sub_cancel_left] at h
      have hc : shortLift d (coverMap d u) j = -(1 / 2) := by
        simp only [shortLift, coverMap, PiLp.toLp_apply, hj']
        rw [AddCircle.coe_add_period]
        rw [AddCircle.equivIco_coe_eq (show (-(1 / 2) : ℝ) ∈ Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1)
          from ⟨le_rfl, by norm_num⟩)]
      have h' := abs_apply_le_norm (shortLift d (coverMap d u)) j
      rw [hc] at h'
      norm_num at h'
      linarith
    rw [h1, h2]

/-- **Unfolding** (Bochner form). -/
theorem integral_unfold (x : E d) {f : (E d) → ℝ} (hfm : Measurable f)
    (hf : ∀ y, f y ≠ 0 → ‖y - x‖ < 1 / 2) {G : UnitAddTorus (Fin d) → ℝ} (hG : Measurable G) :
    ∫ y, f y * G (torusProj d y) = ∫ t, f (x + shortLift d (t - torusProj d x)) * G t := by
  set K : (E d) → ℝ := fun u => f (x + u) * G (torusProj d (x + u)) with hK
  set Ψ : UnitAddTorus (Fin d) → ℝ :=
    fun t => f (x + shortLift d t) * G (torusProj d x + t) with hΨ
  have e1 : ∫ y, f y * G (torusProj d y) = ∫ u, K u :=
    (integral_add_left_eq_self (fun y => f y * G (torusProj d y)) x).symm
  have e2 : ∫ u, K u = ∫ u : Fin d → ℝ, K (WithLp.toLp 2 u) :=
    ((PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding K).symm
  have e3 : ∫ u : Fin d → ℝ, K (WithLp.toLp 2 u) = ∫ u in box d, K (WithLp.toLp 2 u) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
    have h := half_le_norm_of_not_mem_box hu
    have : f (x + WithLp.toLp 2 u) = 0 := by
      by_contra hne
      have := hf _ hne
      rw [add_sub_cancel_left] at this
      linarith
    simp [hK, this]
  have e4 : ∫ u in box d, K (WithLp.toLp 2 u) = ∫ u in box d, Ψ (coverMap d u) := by
    refine setIntegral_congr_fun measurableSet_box fun u hu => ?_
    simp only [hK, hΨ]
    rw [box_aux hf hu, TorusPair.torusProj_add, coverMap_eq_torusProj]
  have hΨm : Measurable Ψ :=
    (hfm.comp (measurable_const.add measurable_shortLift)).mul
      (hG.comp (measurable_const_add _))
  have e5 : ∫ u in box d, Ψ (coverMap d u) = ∫ t, Ψ t := by
    rw [box, show (volume : Measure (Fin d → ℝ)) = Measure.pi fun _ => volume from rfl,
      Measure.restrict_pi_pi, ← measurePreserving_coverMap.map_eq]
    exact (integral_map measurePreserving_coverMap.measurable.aemeasurable
      hΨm.aestronglyMeasurable).symm
  have e6 : ∫ t, Ψ t = ∫ t, Ψ (t - torusProj d x) :=
    (integral_sub_right_eq_self Ψ (torusProj d x)).symm
  rw [e1, e2, e3, e4, e5, e6]
  simp only [hΨ, add_sub_cancel]

/-- **Unfolding** (lower-integral form). -/
theorem lintegral_unfold (x : E d) {f : (E d) → ℝ≥0∞} (hfm : Measurable f)
    (hf : ∀ y, f y ≠ 0 → ‖y - x‖ < 1 / 2) {G : UnitAddTorus (Fin d) → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ y, f y * G (torusProj d y) = ∫⁻ t, f (x + shortLift d (t - torusProj d x)) * G t := by
  set K : (E d) → ℝ≥0∞ := fun u => f (x + u) * G (torusProj d (x + u)) with hK
  set Ψ : UnitAddTorus (Fin d) → ℝ≥0∞ :=
    fun t => f (x + shortLift d t) * G (torusProj d x + t) with hΨ
  have e1 : ∫⁻ y, f y * G (torusProj d y) = ∫⁻ u, K u :=
    (lintegral_add_left_eq_self (fun y => f y * G (torusProj d y)) x).symm
  have e2 : ∫⁻ u, K u = ∫⁻ u : Fin d → ℝ, K (WithLp.toLp 2 u) :=
    ((PiLp.volume_preserving_toLp (Fin d)).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 _).measurableEmbedding K).symm
  have e3 : ∫⁻ u : Fin d → ℝ, K (WithLp.toLp 2 u) = ∫⁻ u in box d, K (WithLp.toLp 2 u) := by
    refine (setLIntegral_eq_of_support_subset fun u hu => ?_).symm
    by_contra hbox
    have h := half_le_norm_of_not_mem_box hbox
    have : f (x + WithLp.toLp 2 u) = 0 := by
      by_contra hne
      have := hf _ hne
      rw [add_sub_cancel_left] at this
      linarith
    exact hu (by simp [hK, this])
  have e4 : ∫⁻ u in box d, K (WithLp.toLp 2 u) = ∫⁻ u in box d, Ψ (coverMap d u) := by
    refine setLIntegral_congr_fun measurableSet_box fun u hu => ?_
    simp only [hK, hΨ]
    rw [box_aux hf hu, TorusPair.torusProj_add, coverMap_eq_torusProj]
  have hΨm : Measurable Ψ :=
    (hfm.comp (measurable_const.add measurable_shortLift)).mul
      (hG.comp (measurable_const_add _))
  have e5 : ∫⁻ u in box d, Ψ (coverMap d u) = ∫⁻ t, Ψ t := by
    rw [box, show (volume : Measure (Fin d → ℝ)) = Measure.pi fun _ => volume from rfl,
      Measure.restrict_pi_pi, ← measurePreserving_coverMap.map_eq]
    exact (lintegral_map hΨm measurePreserving_coverMap.measurable).symm
  have e6 : ∫⁻ t, Ψ t = ∫⁻ t, Ψ (t - torusProj d x) :=
    (lintegral_sub_right_eq_self Ψ (torusProj d x)).symm
  rw [e1, e2, e3, e4, e5, e6]
  simp only [hΨ, add_sub_cancel]

end RieszPoincare.Providers.SmoothCase.MBLogJensen
