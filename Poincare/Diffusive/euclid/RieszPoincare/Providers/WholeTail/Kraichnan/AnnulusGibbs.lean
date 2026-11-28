import RieszPoincare.Providers.WholeTail.Kraichnan.ParamGibbs
import RieszPoincare.Providers.WholeTail.Kraichnan.CutoffField

/-!
# The finite-frequency `Σ_w` second-order identity under the Gibbs law

Items (1)–(3) of the Kraichnan route for `prop:whole-tail` (source L2131–L2138, the application of
`eq:general-second` "at a finite upper frequency cutoff", summed over the fields of
`eq:whole-tail-fields` with `1 ≤ |k| ≤ M`):

`param_gibbs_second_order` is instantiated per `(m,c)` with the jointly `C²` cut-off family
`cfgField`, on the compact annulus `{1 ≤ |k| ≤ M}`; there the slice `X ↦ cfgField(k,X)` is the
common deformation `D_w`, `w = envField k m c`.  Summing over `(m,c)` gives, with
`∑_w F = wSum n M F = ∫ 1_{1≤|k|≤M} ∑_m ∑_c F`,

  `E_P[∑_w H²(D_w div D_w − D_w² U)] = E_P[∑_w (D_w H)²] − E_P[∑_w (D_w H + H(div D_w − D_w U))²]
      ≤ E_P[∑_w (D_w H)²]`

for every `C¹` compactly supported `H`, every `C²` envelope `h` and every `M`.
-/

open MeasureTheory Set Filter Topology Function
open RieszPoincare.EuclidIBP
open scoped RealInnerProductSpace

namespace RieszPoincare.WholeTail.Kraichnan

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- The frequency annulus `{1 ≤ |k| ≤ M}`. -/
def annulus (n : ℕ) (M : ℝ) : Set (E n) := {k | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ M}

lemma measurableSet_annulus (M : ℝ) : MeasurableSet (annulus n M) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

lemma isCompact_annulus (M : ℝ) : IsCompact (annulus n M) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · exact (Metric.isBounded_closedBall (x := (0 : E n)) (r := M)).subset fun k hk => by
      simpa using hk.2

lemma annInd_mul_eq_indicator (M : ℝ) (g : (E n) → ℝ) (k : E n) :
    annInd M ‖k‖ * g k = (annulus n M).indicator g k := by
  by_cases hk : k ∈ annulus n M
  · have : ‖k‖ ∈ Icc 1 M := hk
    simp [annInd, indicator_of_mem this, indicator_of_mem hk]
  · have : ‖k‖ ∉ Icc 1 M := hk
    simp [annInd, indicator_of_notMem this, indicator_of_notMem hk]

/-- `∑_w F = ∑_m ∑_c ∫_{1≤|k|≤M} F(k,m,c)` when each slice is integrable on the annulus. -/
lemma wSum_eq_sum (M : ℝ) {F : (E n) → Fin (n + 1) → Bool → ℝ}
    (hF : ∀ m c, IntegrableOn (fun k => F k m c) (annulus n M)) :
    wSum n M F = ∑ m, ∑ c, ∫ k in annulus n M, F k m c := by
  unfold wSum
  simp_rw [annInd_mul_eq_indicator M (fun k => ∑ m, ∑ c, F k m c)]
  rw [integral_indicator (measurableSet_annulus M), integral_finsetSum _ fun m _ =>
    integrable_finsetSum _ fun c _ => hF m c]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum _ fun c _ => hF m c]

lemma wSum_nonneg (M : ℝ) {F : (E n) → Fin (n + 1) → Bool → ℝ} (hF : ∀ k m c, 0 ≤ F k m c) :
    0 ≤ wSum n M F := by
  unfold wSum
  refine integral_nonneg fun k => mul_nonneg ?_ (Finset.sum_nonneg fun m _ =>
    Finset.sum_nonneg fun c _ => hF k m c)
  unfold annInd; exact indicator_nonneg (fun _ _ => zero_le_one) _

/-- On the annulus, the slice of the cut-off family is the common deformation `D_w`. -/
lemma cfgField_slice (ξ : ℝ) (h : (E n) → ℝ) (m : Fin (n + 1)) (c : Bool) {k : E n}
    (hk : 1 ≤ ‖k‖) :
    (fun X => cfgField (N := N) ξ h m c (k, X)) = commonField (envField n ξ h k m c) := by
  funext X
  ext ij
  rw [cfgField_eq ξ h m c hk X ij]
  rfl

/-- **Finite-frequency `Σ_w` second-order identity under the Gibbs law.** -/
theorem annulus_gibbs_second_order (hN : 0 < N) {s coupling : ℝ} (hs : 0 < s) (hc : 0 ≤ coupling)
    (V : OneParticle (n + 1) → ℝ) (hV : ContDiff ℝ 2 V) (ξ : ℝ) {h : (E n) → ℝ}
    (hh : ContDiff ℝ 2 h) (M : ℝ) {H : ParticleConfig (n + 1) N → ℝ} (hH : ContDiff ℝ 1 H)
    (hHc : HasCompactSupport H) :
    let P := GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0
    let U := gibbsEnergy (n + 1) N V s coupling
    let D : (E n) → Fin (n + 1) → Bool → ParticleConfig (n + 1) N → ParticleConfig (n + 1) N :=
      fun k m c => commonField (envField n ξ h k m c)
    Integrable (fun X => wSum n M fun k m c => gLP U H (D k m c) X) P ∧
    Integrable (fun X => wSum n M fun k m c => gR1 H (D k m c) X) P ∧
    Integrable (fun X => wSum n M fun k m c => gR2 U H (D k m c) X) P ∧
    ∫ X, (wSum n M fun k m c => gLP U H (D k m c) X) ∂P =
      ∫ X, (wSum n M fun k m c => gR1 H (D k m c) X) ∂P -
        ∫ X, (wSum n M fun k m c => gR2 U H (D k m c) X) ∂P ∧
    ∫ X, (wSum n M fun k m c => gLP U H (D k m c) X) ∂P ≤
      ∫ X, (wSum n M fun k m c => gR1 H (D k m c) X) ∂P := by
  intro P U D
  set S := annulus n M
  have hS : IsCompact S := isCompact_annulus M
  have hslice : ∀ m c, ∀ k ∈ S, (fun X => cfgField (N := N) ξ h m c (k, X)) = D k m c :=
    fun m c k hk => cfgField_slice ξ h m c hk.1
  -- per-(m,c) results, transported from `cfgField` to `D`
  have per : ∀ m c,
      Integrable (fun X => ∫ k in S, gLP U H (D k m c) X) P ∧
      Integrable (fun X => ∫ k in S, gR1 H (D k m c) X) P ∧
      Integrable (fun X => ∫ k in S, gR2 U H (D k m c) X) P ∧
      ∫ X, (∫ k in S, gLP U H (D k m c) X) ∂P =
        ∫ X, (∫ k in S, gR1 H (D k m c) X) ∂P - ∫ X, (∫ k in S, gR2 U H (D k m c) X) ∂P ∧
      (∀ᵐ X ∂P, IntegrableOn (fun k => gLP U H (D k m c) X) S ∧
        IntegrableOn (fun k => gR1 H (D k m c) X) S ∧
        IntegrableOn (fun k => gR2 U H (D k m c) X) S) := by
    intro m c
    obtain ⟨i1, i2, i3, heq, hae⟩ := param_gibbs_second_order hN hs hc V hV hS hH hHc
      (contDiff_cfgField (N := N) (ξ := ξ) hh m c)
    have c1 : ∀ X, ∫ k in S, gLP U H (fun X => cfgField (N := N) ξ h m c (k, X)) X =
        ∫ k in S, gLP U H (D k m c) X := fun X =>
      setIntegral_congr_fun (measurableSet_annulus M) fun k hk => by rw [hslice m c k hk]
    have c2 : ∀ X, ∫ k in S, gR1 H (fun X => cfgField (N := N) ξ h m c (k, X)) X =
        ∫ k in S, gR1 H (D k m c) X := fun X =>
      setIntegral_congr_fun (measurableSet_annulus M) fun k hk => by rw [hslice m c k hk]
    have c3 : ∀ X, ∫ k in S, gR2 U H (fun X => cfgField (N := N) ξ h m c (k, X)) X =
        ∫ k in S, gR2 U H (D k m c) X := fun X =>
      setIntegral_congr_fun (measurableSet_annulus M) fun k hk => by rw [hslice m c k hk]
    rw [funext c1] at i1 heq
    rw [funext c2] at i2 heq
    rw [funext c3] at i3 heq
    refine ⟨i1, i2, i3, heq, ?_⟩
    filter_upwards [hae] with X ⟨h1, h2, h3⟩
    refine ⟨h1.congr_fun (fun k hk => by simp only; rw [hslice m c k hk]) (measurableSet_annulus M),
      h2.congr_fun (fun k hk => by simp only; rw [hslice m c k hk]) (measurableSet_annulus M),
      h3.congr_fun (fun k hk => by simp only; rw [hslice m c k hk]) (measurableSet_annulus M)⟩
  -- a.e. expansion of `wSum`
  have hall : ∀ᵐ X ∂P, ∀ m c, IntegrableOn (fun k => gLP U H (D k m c) X) S ∧
      IntegrableOn (fun k => gR1 H (D k m c) X) S ∧
      IntegrableOn (fun k => gR2 U H (D k m c) X) S := by
    rw [ae_all_iff]; intro m; rw [ae_all_iff]; intro c; exact (per m c).2.2.2.2
  have eL : (fun X => wSum n M fun k m c => gLP U H (D k m c) X) =ᵐ[P]
      fun X => ∑ m, ∑ c, ∫ k in S, gLP U H (D k m c) X := by
    filter_upwards [hall] with X hX using wSum_eq_sum M fun m c => (hX m c).1
  have eR1 : (fun X => wSum n M fun k m c => gR1 H (D k m c) X) =ᵐ[P]
      fun X => ∑ m, ∑ c, ∫ k in S, gR1 H (D k m c) X := by
    filter_upwards [hall] with X hX using wSum_eq_sum M fun m c => (hX m c).2.1
  have eR2 : (fun X => wSum n M fun k m c => gR2 U H (D k m c) X) =ᵐ[P]
      fun X => ∑ m, ∑ c, ∫ k in S, gR2 U H (D k m c) X := by
    filter_upwards [hall] with X hX using wSum_eq_sum M fun m c => (hX m c).2.2
  have jL : Integrable (fun X => ∑ m, ∑ c, ∫ k in S, gLP U H (D k m c) X) P :=
    integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun c _ => (per m c).1
  have jR1 : Integrable (fun X => ∑ m, ∑ c, ∫ k in S, gR1 H (D k m c) X) P :=
    integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun c _ => (per m c).2.1
  have jR2 : Integrable (fun X => ∑ m, ∑ c, ∫ k in S, gR2 U H (D k m c) X) P :=
    integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun c _ => (per m c).2.2.1
  have hid : ∫ X, (wSum n M fun k m c => gLP U H (D k m c) X) ∂P =
      ∫ X, (wSum n M fun k m c => gR1 H (D k m c) X) ∂P -
        ∫ X, (wSum n M fun k m c => gR2 U H (D k m c) X) ∂P := by
    rw [integral_congr_ae eL, integral_congr_ae eR1, integral_congr_ae eR2,
      integral_finsetSum _ fun m _ => integrable_finsetSum _ fun c _ => (per m c).1,
      integral_finsetSum _ fun m _ => integrable_finsetSum _ fun c _ => (per m c).2.1,
      integral_finsetSum _ fun m _ => integrable_finsetSum _ fun c _ => (per m c).2.2.1,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finsetSum _ fun c _ => (per m c).1,
      integral_finsetSum _ fun c _ => (per m c).2.1,
      integral_finsetSum _ fun c _ => (per m c).2.2.1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => (per m c).2.2.2.1
  refine ⟨jL.congr eL.symm, jR1.congr eR1.symm, jR2.congr eR2.symm, hid, ?_⟩
  rw [hid]
  have : 0 ≤ ∫ X, (wSum n M fun k m c => gR2 U H (D k m c) X) ∂P :=
    integral_nonneg fun X => wSum_nonneg M fun k m c => sq_nonneg _
  linarith

end RieszPoincare.WholeTail.Kraichnan
