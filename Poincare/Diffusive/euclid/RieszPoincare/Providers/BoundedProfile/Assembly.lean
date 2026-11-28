import RieszPoincare.Providers.BoundedProfile.Interfaces
import RieszPoincare.Providers.WholeMain.Assembly

set_option autoImplicit false

/-!
# Assembly of `thm:boundedprofile` from the §4.7 node statements

Source §4.7 `sec:Rbounded` (L3666–L4172), statement L203–L218.

* `compl_admissible_subset`: outside `𝒜_N` some retained level is a first violation, which is
  fixed (`r > r₀`), intermediate (`N^{-η} ≤ r ≤ r₀`) or microscopic (`r ≤ N^{-η}`)
  (L4161–L4165).
* `sufficiencySmooth_of_parts` (node `thm:boundedprofile#sufficiency-smooth`): the contradiction
  L4161–L4169.  A failing smooth-class inequality gives (`#failing-test-reduction`) tests with
  `ν_N(𝒜_N) → 0`; the fixed, intermediate and microscopic exclusions give
  `limsup ν_N(𝒜_N^c) < 1`, contradicting `ν_N(univ) = 1`.
* `thm_boundedprofile_of_parts`: the frozen `thm_boundedprofile_DRAFT` type (script-copied
  verbatim) from `SufficiencyStmt` and `ConverseStmt`.
* `thm_boundedprofile_of_nodes`: the frozen type from all node `Prop`s.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.BoundedProfile

open RieszPoincare.Providers.EuclidBulk
open RieszPoincare.Providers.WholeMain (testMeasure SymmetricTest Retained FirstViolation wholeU
  inv_two_pow_anti testMeasure_univ eventually_le_of_tendsto_zero micro_window)

variable {d : ℕ}

/-! ### Covering `𝒜_N^c` -/

/-- Outside `𝒜_N` some retained level is a first violation. -/
theorem exists_firstViolation_of_notMem_admissible {s K u : ℝ} {M N : ℕ}
    {X : ParticleConfig d N} (hX : X ∉ admissible d s K u M N) :
    ∃ j : ℕ, Retained s N j ∧ FirstViolation K u M j X := by
  classical
  have hadm : ¬ BulkAdmissible s K u M N X := hX
  unfold BulkAdmissible at hadm
  push Not at hadm
  have hex : ∃ j : ℕ, Retained s N j ∧ ∃ κ : Fin d → ℤ, bulkCap K u M N j < cellCount j κ X := by
    obtain ⟨j, hj, κ, hκ⟩ := hadm
    exact ⟨j, hj, κ, hκ⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro j' hj' κ
  have hmin := Nat.find_min hex hj'
  have hret : Retained s N j' :=
    le_trans (Nat.find_spec hex).1 (inv_two_pow_anti hj'.le)
  by_contra hc
  exact hmin ⟨hret, κ, lt_of_not_ge hc⟩

theorem compl_admissible_subset (s K u : ℝ) (M N : ℕ) (η r₀ : ℝ) :
    (admissible d s K u M N)ᶜ ⊆
      fixedLevelEvent s K u M N r₀ ∪ mesoLevelEvent s K u M N η r₀ ∪
        microLevelEvent s K u M N η := by
  intro X hX
  obtain ⟨j, hret, hF⟩ := exists_firstViolation_of_notMem_admissible hX
  by_cases h1 : r₀ < ((2 : ℝ) ^ j)⁻¹
  · exact Or.inl (Or.inl ⟨j, hret, h1, hF⟩)
  by_cases h2 : (N : ℝ) ^ (-η) ≤ ((2 : ℝ) ^ j)⁻¹
  · exact Or.inl (Or.inr ⟨j, hret, h2, le_of_not_gt h1, hF⟩)
  · exact Or.inr ⟨j, hret, (lt_of_not_ge h2).le, hF⟩

/-! ### The contradiction argument (L4161–L4169) -/

/-- **Node `thm:boundedprofile#sufficiency-smooth`**, assembled from the node statements. -/
theorem sufficiencySmooth_of_parts (hFT : BPFailingTestReductionStmt)
    (hFL : BPFixedLevelExclusionStmt) (hIE : BPIntermediateExclusionStmt)
    (hME : BPMicroExclusionStmt) : SufficiencySmoothStmt := by
  intro d s bds hP B L C₁ κ α
  by_contra hfail
  obtain ⟨hd, hs1, hs2, hb⟩ := hP
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  set u := wholeU d s with hu
  have hsu : s < u := by rw [hu, wholeU]; linarith
  obtain ⟨hlo0, hlo⟩ := micro_window hs0 hsu
  set η := ((2 * s + 3) / ((2 * s + 4) * u - s) + 1 / u) / 2 with hη
  have hηlo : (2 * s + 3) / ((2 * s + 4) * u - s) < η := by rw [hη]; linarith
  have hηhi : η < 1 / u := by rw [hη]; linarith
  have hη0 : 0 < η := by linarith
  obtain ⟨K₀, M₀, hFT'⟩ := hFT d s bds ⟨hd, hs1, hs2, hb⟩ B L C₁ κ α
  obtain ⟨Kρ, hFL'⟩ := hFL d s bds ⟨hd, hs1, hs2, hb⟩ B L C₁ κ α
  obtain ⟨M₁, hME'⟩ := hME d s bds ⟨hd, hs1, hs2, hb⟩ B L C₁ κ α η hηlo hηhi
  set K := max (max K₀ (Kρ + 1)) 6 with hK
  set M := max M₀ M₁ with hM
  have hKK₀ : K₀ ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKρ : Kρ < K :=
    lt_of_lt_of_le (lt_add_one Kρ) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hK5 : 5 < K := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hK1 : 1 < K := by linarith
  obtain ⟨N, βs, bs, g, hseq, -, hA⟩ := hFT' K hKK₀ M (le_max_left _ _) hfail
  obtain ⟨r₀, hr₀, hmeso⟩ :=
    hIE d s bds ⟨hd, hs1, hs2, hb⟩ B L C₁ κ α K hK5 M η hη0 hηhi N βs bs g hseq (1 / 8)
      (by norm_num)
  have hfix := hFL' K hKρ M r₀ hr₀ N βs bs g hseq
  have hmic := hME' M (le_max_right _ _) K hK1 N βs bs g hseq
  have h4 : (0 : ℝ) < 1 / 8 := by norm_num
  obtain ⟨k, hAk, hfixk, hmesok, hmick⟩ :=
    ((eventually_le_of_tendsto_zero hA h4).and ((eventually_le_of_tendsto_zero hfix h4).and
      (hmeso.and (eventually_le_of_tendsto_zero hmic h4)))).exists
  set ν := testMeasure (bpLaw d (N k) s bds (βs k) (bs k)) (g k) with hν
  have huniv : ν Set.univ = 1 := testMeasure_univ (hseq.2.2.2.2.2.2.1 k)
  have hcov := measure_mono (μ := ν) (compl_admissible_subset (d := d) s K u M (N k) η r₀)
  have hsplit : ν Set.univ ≤
      ν (admissible d s K u M (N k)) + ν (admissible d s K u M (N k))ᶜ := by
    rw [← Set.union_compl_self (admissible d s K u M (N k))]
    exact measure_union_le _ _
  have hsum : ν Set.univ ≤ ENNReal.ofReal (1 / 8) * 4 := by
    refine hsplit.trans ?_
    refine (add_le_add hAk (hcov.trans ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add hfixk hmesok)) hmick)))).trans ?_
    apply le_of_eq
    ring
  rw [huniv, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)] at hsum
  have : (1 / 8 : ℝ) * 4 < 1 := by norm_num
  exact absurd hsum (not_le.2 ((ENNReal.ofReal_lt_one).2 this))

/-! ### The frozen statement -/

/-- **`thm:boundedprofile`** (frozen `RieszPoincareDraft.thm_boundedprofile_DRAFT` type,
script-copied verbatim) from its two halves. -/
theorem thm_boundedprofile_of_parts (hSuff : SufficiencyStmt) (hConv : ConverseStmt)
 (d : ℕ) (hd : 2 ≤ d) (s bds : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds) :
    -- sufficiency: `C_P(q dx) ≤ C₁` gives a uniform labeled inequality
    (∀ B L C₁ κ α : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ b : OneParticle d → ℝ, 0 ≤ L → LipschitzWith L.toNNReal b → ∫ x, Real.exp (b x) = 1 →
        ((∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
            ∀ ξ : OneParticle d,
            -κ * ‖ξ‖ ^ 2 * ∫ x, φ x ≤ ∫ x, b x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ) ∨
         (0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < (d : ℝ) ∧
            (0 < α → Differentiable ℝ b ∧
              ∀ x y, ‖fderiv ℝ b x - fderiv ℝ b y‖ ≤ L * ‖x - y‖ ^ α))) →
        let q := ReferenceLaw (fun x => -b x) (fun _ => 1)
        (∀ h : OneParticle d → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
          LawVariance q h ≤ C₁ * ∫ x, ‖gradient h x‖ ^ 2 ∂q) →
        let P := GibbsLaw (N := N) q s (s * bds * β) 0
        ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          LawVariance P f ≤ C * PhysicalEnergy P f) ∧
    -- converse: `C_P(q dx) = ∞` gives `C_P(ℙ) = ∞` for each `N ≥ 2` and finite `β ≥ 0`
    (∀ L κ α : ℝ, ∀ b : OneParticle d → ℝ, 0 ≤ L → LipschitzWith L.toNNReal b →
        ∫ x, Real.exp (b x) = 1 →
        ((∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
            ∀ ξ : OneParticle d,
            -κ * ‖ξ‖ ^ 2 * ∫ x, φ x ≤ ∫ x, b x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ) ∨
         (0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < (d : ℝ) ∧
            (0 < α → Differentiable ℝ b ∧
              ∀ x y, ‖fderiv ℝ b x - fderiv ℝ b y‖ ≤ L * ‖x - y‖ ^ α))) →
        let q := ReferenceLaw (fun x => -b x) (fun _ => 1)
        (¬ ∃ C₁ : ℝ, ∀ h : OneParticle d → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
          LawVariance q h ≤ C₁ * ∫ x, ‖gradient h x‖ ^ 2 ∂q) →
        ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β →
          ¬ ∃ C : ℝ, ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
            LawVariance (GibbsLaw (N := N) q s (s * bds * β) 0) f ≤
              C * PhysicalEnergy (GibbsLaw (N := N) q s (s * bds * β) 0) f) := by
  refine ⟨fun B L C₁ κ α => ?_, ?_⟩
  · obtain ⟨C, hC0, hC⟩ := hSuff d s bds ⟨hd, hs, hsd, hb⟩ B L C₁ κ α
    refine ⟨C, hC0, ?_⟩
    intro N hN β hβ0 hβB b hL hLip hint halt q hPI P f hf hfc
    exact hC N hN β hβ0 hβB b ⟨hL, hLip, hint, halt⟩ hPI f hf hfc
  · intro L κ α b hL hLip hint halt q hnot N hN β hβ0
    exact hConv d s bds ⟨hd, hs, hsd, hb⟩ L κ α b ⟨hL, hLip, hint, halt⟩ hnot N hN β hβ0

/-- **`thm:boundedprofile`** (frozen type, script-copied verbatim) from all node `Prop`s of the
chain. -/
theorem thm_boundedprofile_of_nodes
    (hFT : WholeSpaceBulkStmt → FixedNGapStmt → BPFailingTestReductionStmt)
    (hWSB : WholeSpaceBulkStmt) (hFN : FixedNGapStmt) (hFL : BPFixedLevelExclusionStmt)
    (hIE : BPIntermediateExclusionStmt) (hME : BPMicroExclusionStmt)
    (hMoll : MollifyReferenceStmt) (hConv : ConverseStmt)
 (d : ℕ) (hd : 2 ≤ d) (s bds : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds) :
    -- sufficiency: `C_P(q dx) ≤ C₁` gives a uniform labeled inequality
    (∀ B L C₁ κ α : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ b : OneParticle d → ℝ, 0 ≤ L → LipschitzWith L.toNNReal b → ∫ x, Real.exp (b x) = 1 →
        ((∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
            ∀ ξ : OneParticle d,
            -κ * ‖ξ‖ ^ 2 * ∫ x, φ x ≤ ∫ x, b x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ) ∨
         (0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < (d : ℝ) ∧
            (0 < α → Differentiable ℝ b ∧
              ∀ x y, ‖fderiv ℝ b x - fderiv ℝ b y‖ ≤ L * ‖x - y‖ ^ α))) →
        let q := ReferenceLaw (fun x => -b x) (fun _ => 1)
        (∀ h : OneParticle d → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
          LawVariance q h ≤ C₁ * ∫ x, ‖gradient h x‖ ^ 2 ∂q) →
        let P := GibbsLaw (N := N) q s (s * bds * β) 0
        ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          LawVariance P f ≤ C * PhysicalEnergy P f) ∧
    -- converse: `C_P(q dx) = ∞` gives `C_P(ℙ) = ∞` for each `N ≥ 2` and finite `β ≥ 0`
    (∀ L κ α : ℝ, ∀ b : OneParticle d → ℝ, 0 ≤ L → LipschitzWith L.toNNReal b →
        ∫ x, Real.exp (b x) = 1 →
        ((∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
            ∀ ξ : OneParticle d,
            -κ * ‖ξ‖ ^ 2 * ∫ x, φ x ≤ ∫ x, b x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ) ∨
         (0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < (d : ℝ) ∧
            (0 < α → Differentiable ℝ b ∧
              ∀ x y, ‖fderiv ℝ b x - fderiv ℝ b y‖ ≤ L * ‖x - y‖ ^ α))) →
        let q := ReferenceLaw (fun x => -b x) (fun _ => 1)
        (¬ ∃ C₁ : ℝ, ∀ h : OneParticle d → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
          LawVariance q h ≤ C₁ * ∫ x, ‖gradient h x‖ ^ 2 ∂q) →
        ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β →
          ¬ ∃ C : ℝ, ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
            LawVariance (GibbsLaw (N := N) q s (s * bds * β) 0) f ≤
              C * PhysicalEnergy (GibbsLaw (N := N) q s (s * bds * β) 0) f) :=
  thm_boundedprofile_of_parts (hMoll (sufficiencySmooth_of_parts (hFT hWSB hFN) hFL hIE hME))
    hConv d hd s bds hs hsd hb

end RieszPoincare.Providers.BoundedProfile
