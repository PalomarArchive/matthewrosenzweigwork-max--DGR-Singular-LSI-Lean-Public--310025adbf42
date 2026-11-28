import RieszPoincare.Providers.Rperturb.Interfaces
import RieszPoincare.Providers.WholeMain.Assembly
import RieszPoincare.Providers.EuclidBulkWire.Main

set_option autoImplicit false

/-!
# Assembly of `cor:Rperturb` from the §4.6 node statements

* `perturbedWellBounds` (node `cor:Rperturb#perturbed-well-bounds`, L3651–L3654): a normalized
  smooth perturbed well `V = V₀ − b` is a `PerturbedLocalWell` and a `GradGrowthWell` with a
  constant depending only on `λ, Λ, C₀, L`.
* `smoothBackgroundExtension_of_parts` (node `cor:Rperturb#smooth-background-extension`,
  L3651–L3655): the contradiction argument of `sec:closeeu` (L3332–L3368) for `V = V₀ − b`, with
  inputs (i)–(v) supplied by the node `Prop`s of `Interfaces.lean`.
* `cor_Rperturb_of_parts`: the frozen `cor_Rperturb_DRAFT` type (script-copied verbatim) from
  `MollificationClosureStmt` and the node `Prop`s, with `pr:euclidean-bulk` supplied by the
  integrated `EuclidBulkWire.euclideanBulk`.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.Rperturb

open RieszPoincare.Providers.EuclidBulk
open RieszPoincare.Providers.WholeMain
open RieszPoincare.WholeTail
open RieszPoincare.EuclidMacro (smoothWell_of_wellAssumptions wellGradConst)

variable {d : ℕ}

/-! ### Normalization -/

theorem smoothBackground_sub_const {L α : ℝ} {w : OneParticle d → ℝ}
    (hw : SmoothBackground d L α w) (c : ℝ) : SmoothBackground d L α (fun x => w x - c) := by
  obtain ⟨h1, h2, h3⟩ := hw
  have hf : fderiv ℝ (fun x => w x - c) = fderiv ℝ w := funext fun x => fderiv_sub_const c
  refine ⟨h1.sub contDiff_const, fun x => ?_, fun hα x y hxy => ?_⟩
  · rw [hf]; exact h2 x
  · rw [hf]; exact h3 hα x y hxy

theorem perturbedNormClass_sub {lam Lam C₀ L α : ℝ} {V : OneParticle d → ℝ}
    (hV : PerturbedClass d lam Lam C₀ L α V) :
    PerturbedNormClass d lam Lam C₀ L α (fun x => V x - V 0) := by
  obtain ⟨V₀, w, hV₀, hw, rfl⟩ := hV
  refine ⟨fun x => V₀ x - V₀ 0, fun x => w x - w 0, smoothWellClass_sub_const hV₀ (V₀ 0),
    sub_self _, smoothBackground_sub_const hw (w 0), sub_self _, ?_⟩
  funext x; ring

/-- The smooth-background inequality over the normalized class gives it over the class. -/
theorem perturbed_of_normalized {s b B lam Lam C₀ L α C : ℝ}
    (h : PerturbedIneq d s b B lam Lam C₀ L α C) :
    ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ V : OneParticle d → ℝ, PerturbedClass d lam Lam C₀ L α V →
    ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      LawVariance (wholeLaw d N s b β V) f ≤ C * PhysicalEnergy (wholeLaw d N s b β V) f := by
  intro N hN β hβ0 hβB V hV f hf hfc
  have := h N hN β hβ0 hβB (fun x => V x - V 0) (perturbedNormClass_sub hV) f hf hfc
  rwa [wholeLaw_sub_const] at this

/-! ### `cor:Rperturb#perturbed-well-bounds` -/

theorem one_le_bracket (x : OneParticle d) : 1 ≤ bracket x := by
  unfold bracket
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg x])

theorem norm_gradient_eq_norm_fderiv (w : OneParticle d → ℝ) (x : OneParticle d) :
    ‖gradient w x‖ = ‖fderiv ℝ w x‖ := by
  simp [gradient]

/-- The common constant of `cor:Rperturb#perturbed-well-bounds`. -/
noncomputable def pertConst (lam Lam C₀ L : ℝ) : ℝ := max Lam (wellGradConst lam Lam C₀) + L

/-- **Node `cor:Rperturb#perturbed-well-bounds`** (L3651–L3654), in the form consumed by
`eq:Rmeso` and the microscopic exclusion: `V = V₀ − b` is a `PerturbedLocalWell` and a
`GradGrowthWell` with constant `pertConst λ Λ C₀ L`. -/
theorem perturbedWellBounds {lam Lam C₀ L α : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam)
    (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L) {V : OneParticle d → ℝ}
    (hV : PerturbedNormClass d lam Lam C₀ L α V) :
    PerturbedLocalWell d (pertConst lam Lam C₀ L) L α V ∧
      GradGrowthWell d (pertConst lam Lam C₀ L) V := by
  obtain ⟨V₀, w, ⟨h1, h2, h3⟩, h0, hw, -, rfl⟩ := hV
  have hS := smoothWell_of_wellAssumptions h1 hlam hLam hC₀ h2 h3 h0
  set Λ₁ := max Lam (wellGradConst lam Lam C₀) with hΛ₁
  have hΛ₁0 : 0 < Λ₁ := lt_of_lt_of_le hLam (le_max_left _ _)
  have hle : Λ₁ ≤ pertConst lam Lam C₀ L := by
    simp only [pertConst, ← hΛ₁]; linarith
  have hgrad : ∀ x, ‖gradient V₀ x‖ ≤ Λ₁ * bracket x := hS.2.2.1
  have hhess : ∀ x u, fderiv ℝ (fderiv ℝ V₀) x u u ≤ Λ₁ * ‖u‖ ^ 2 := hS.2.2.2
  refine ⟨⟨V₀, w, ⟨h1, fun x u => (hhess x u).trans ?_, fun x => (hgrad x).trans ?_⟩, hw, rfl⟩,
    hS.1.sub hw.1, fun x => ?_⟩
  · exact mul_le_mul_of_nonneg_right hle (by positivity)
  · exact mul_le_mul_of_nonneg_right hle (bracket_pos x).le
  · have hd0 : DifferentiableAt ℝ V₀ x := (h1.differentiable (by simp)).differentiableAt
    have hdw : DifferentiableAt ℝ w x := (hw.1.differentiable (by simp)).differentiableAt
    have hsub : gradient (fun x => V₀ x - w x) x = gradient V₀ x - gradient w x := by
      simp only [gradient]
      rw [show (fun x => V₀ x - w x) = V₀ - w from rfl, fderiv_sub hd0 hdw, map_sub]
    rw [hsub]
    have hb1 := one_le_bracket x
    have hwx : ‖gradient w x‖ ≤ L := by rw [norm_gradient_eq_norm_fderiv]; exact hw.2.1 x
    calc ‖gradient V₀ x - gradient w x‖ ≤ ‖gradient V₀ x‖ + ‖gradient w x‖ := norm_sub_le _ _
      _ ≤ Λ₁ * bracket x + L * bracket x := by
          gcongr
          · exact hgrad x
          · calc ‖gradient w x‖ ≤ L := hwx
              _ = L * 1 := (mul_one L).symm
              _ ≤ L * bracket x := mul_le_mul_of_nonneg_left hb1 hL
      _ = pertConst lam Lam C₀ L * bracket x := by simp only [pertConst, ← hΛ₁]; ring

theorem pertConst_pos {lam Lam C₀ L : ℝ} (hLam : 0 < Lam) (hL : 0 ≤ L) :
    0 < pertConst lam Lam C₀ L :=
  add_pos_of_pos_of_nonneg (lt_of_lt_of_le hLam (le_max_left _ _)) hL

/-! ### `cor:Rperturb#smooth-background-extension` -/

/-- **Node `cor:Rperturb#smooth-background-extension`** (L3651–L3655, through
`sec:closeeu#smooth-well-contradiction` and `#parameter-choice`), assembled from inputs
(i)–(v). -/
theorem smoothBackgroundExtension_of_parts (hFT : PFailingTestReductionStmt)
    (hTail : PConfinementTailStmt) (hFS : PFixedScaleExclusionStmt) (hMeso : PRmesoStmt)
    (hMicro : MicroExclusionGradStmt) : SmoothBackgroundExtensionStmt := by
  intro d s b B lam Lam C₀ L α hP
  suffices hC : ∃ C : ℝ, 0 ≤ C ∧ PerturbedIneq d s b B lam Lam C₀ L α C by
    obtain ⟨C, hC0, hC⟩ := hC
    exact ⟨C, hC0, perturbed_of_normalized hC⟩
  by_contra hfail
  obtain ⟨⟨hd, hs1, hs2, hb, hlam, hLam, hC₀⟩, hL, hα0, hα1, hsα⟩ := hP
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  set u := wholeU d s with hu
  have hsu : s < u := by rw [hu, wholeU]; linarith
  -- parameter choice (`#parameter-choice`, L3345–L3350)
  obtain ⟨hlo0, hlo⟩ := micro_window hs0 hsu
  set η := ((2 * s + 3) / ((2 * s + 4) * u - s) + 1 / u) / 2 with hη
  have hηlo : (2 * s + 3) / ((2 * s + 4) * u - s) < η := by rw [hη]; linarith
  have hηhi : η < 1 / u := by rw [hη]; linarith
  have hη0 : 0 < η := by linarith
  set Lam' := pertConst lam Lam C₀ L with hLam'
  have hLam'0 : 0 < Lam' := pertConst_pos hLam hL
  have hP' : RperturbParams d s b lam Lam C₀ L α :=
    ⟨⟨hd, hs1, hs2, hb, hlam, hLam, hC₀⟩, hL, hα0, hα1, hsα⟩
  obtain ⟨K₀, M₀, hFT'⟩ := hFT d s b B lam Lam C₀ L α hP'
  obtain ⟨a, CT, ha, hTail'⟩ := hTail d s b B lam Lam C₀ L α hP'
  obtain ⟨Kρ, hFS'⟩ := hFS d s b B lam Lam C₀ L α hP'
  obtain ⟨M₁, hMicro'⟩ := hMicro d s b B Lam' hd hs1 hs2 hb hLam'0 η hηlo hηhi
  set K := max (max K₀ (Kρ + 1)) 2 with hK
  set M := max M₀ M₁ with hM
  have hKK₀ : K₀ ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKρ : Kρ < K :=
    lt_of_lt_of_le (lt_add_one Kρ) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hK1 : 1 < K := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  -- the countersequence (input (i))
  obtain ⟨N, βs, Vs, g, hseq, hwell, hsym, hG⟩ :=
    hFT' K hKK₀ M (le_max_left _ _) hfail
  have hbounds := fun k => perturbedWellBounds hlam hLam hC₀ hL (hwell k)
  -- the parameter `T` and the scale `r₀`
  set T := 8 * max CT 1 with hT
  have hT0 : 0 < T := by rw [hT]; positivity
  have hCT : CT / T ≤ 1 / 8 := by
    rw [div_le_iff₀ hT0, hT]
    have := le_max_left CT 1
    linarith
  obtain ⟨hA, hbox⟩ := hTail' N βs Vs g hseq hwell
  obtain ⟨r₀, hr₀, hmeso⟩ := hMeso d s b B Lam' L α hd hs1 hs2 hb hLam'0 hL hα0 hα1 hsα K hK1
    M a ha T η hη0 hηhi N βs Vs g hseq (fun k => (hbounds k).1) (1 / 8) (by norm_num)
  have hfix := hFS' K hKρ M a ha T r₀ hr₀ N βs Vs g hseq hwell
  have hmic := hMicro' M (le_max_right _ _) K hK1 a ha T N βs Vs g hseq
    (fun k => (hbounds k).2) fun k => (hsym k).1
  have h8 : (0 : ℝ) < 1 / 8 := by norm_num
  obtain ⟨k, hGk, hboxk, hAk, hfixk, hmesok, hmick⟩ :=
    ((eventually_le_of_tendsto_zero hG h8).and ((eventually_le_of_tendsto_zero hbox h8).and
      ((hA T hT0).and ((eventually_le_of_tendsto_zero hfix h8).and
        (hmeso.and (eventually_le_of_tendsto_zero hmic h8)))))).exists
  -- `ν_k(univ) = 1`, but the cover gives `ν_k(univ) ≤ 6/8`
  set ν := testMeasure (wholeLaw d (N k) s b (βs k) (Vs k)) (g k) with hν
  have huniv : ν Set.univ = 1 := testMeasure_univ (hseq.2.2.2.2.1 k)
  have hAk' : ν {X | T < logMax a X} ≤ ENNReal.ofReal (1 / 8) :=
    hAk.trans (ENNReal.ofReal_le_ofReal hCT)
  have hcov := measure_mono (μ := ν)
    (compl_bulkGood_subset (d := d) s K u M (N k) a T η r₀)
  have hsplit : ν Set.univ ≤ ν (bulkGood d s K u M (N k)) + ν (bulkGood d s K u M (N k))ᶜ := by
    rw [← Set.union_compl_self (bulkGood d s K u M (N k))]
    exact measure_union_le _ _
  have hsum : ν Set.univ ≤ ENNReal.ofReal (1 / 8) * 6 := by
    refine hsplit.trans ?_
    refine (add_le_add hGk (hcov.trans ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add hboxk hAk')) hfixk)) hmesok)) hmick)))).trans ?_
    apply le_of_eq
    ring
  rw [huniv, show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)] at hsum
  have : (1 / 8 : ℝ) * 6 < 1 := by norm_num
  exact absurd hsum (not_le.2 ((ENNReal.ofReal_lt_one).2 this))

/-! ### The frozen target -/

/-- **`cor:Rperturb`** (frozen `RieszPoincareDraft.cor_Rperturb_DRAFT` type, script-copied
verbatim) from `MollificationClosureStmt` and the node statements, with `pr:euclidean-bulk`
supplied by the integrated `EuclidBulkWire.euclideanBulk`. -/
theorem cor_Rperturb_of_parts (hClose : MollificationClosureStmt)
    (hFT : EuclideanBulkStmt → PFailingTestReductionStmt) (hTail : PConfinementTailStmt)
    (hFS : PFixedScaleExclusionStmt) (hMeso : PRmesoStmt) (hMicro : MicroExclusionGradStmt)
    (d : ℕ) (hd : 2 ≤ d) (s bds B lam Lam C0 L α : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hC0 : 0 ≤ C0) (hL : 0 ≤ L)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hsα : s + 1 - α < (d : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ V₀ w : OneParticle d → ℝ, LocallyLipschitz V₀ →
      ∀ x₀ : OneParticle d,
        (∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
          ∀ ξ : OneParticle d,
          ∫ x, V₀ x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ ≤ Lam * ‖ξ‖ ^ 2 * ∫ x, φ x) →
        (∀ᵐ x, lam * ‖x - x₀‖ ^ 2 - C0 ≤ inner ℝ (x - x₀) (gradient V₀ x)) →
        LipschitzWith L.toNNReal w →
        (0 < α → Differentiable ℝ w ∧
          ∀ x y, dist x y < 1 → ‖fderiv ℝ w x - fderiv ℝ w y‖ ≤ L * ‖x - y‖ ^ α) →
        let P := GibbsLaw (N := N) (ReferenceLaw (fun x => V₀ x - w x) (fun _ => 1))
          s (s * bds * β) 0
        ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          LawVariance P f ≤ C * PhysicalEnergy P f :=
  hClose (smoothBackgroundExtension_of_parts (hFT EuclidBulkWire.euclideanBulk) hTail hFS hMeso
    hMicro) d hd s bds B lam Lam C0 L α hs hsd hb hlam hLam hC0 hL hα0 hα1 hsα

end RieszPoincare.Providers.Rperturb
