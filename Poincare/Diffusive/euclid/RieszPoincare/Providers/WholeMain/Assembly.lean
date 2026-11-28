import RieszPoincare.Providers.WholeMain.Interfaces
import RieszPoincare.Providers.EuclidMacro.WellBounds

set_option autoImplicit false

/-!
# Assembly of `th:whole` from the §4.4–§4.5 node statements

Source §4.5 `sec:closeeu` (L3331–L3391).

* `smoothWellApplication_of_parts` (node `sec:closeeu#smooth-well-application`, through
  `#smooth-well-contradiction`): the contradiction argument L3332–L3368.  A failing smooth-well
  inequality gives (`#failing-test-reduction`) tests with `ν_N(G_N) → 0`; with the parameter
  choice of `#parameter-choice` (`u = (d+s)/2`, `D = 2s+3`, `η` in the microscopic window, `K`
  above the bulk threshold and the `pr:macroeu` density bound, `M` above the bulk and
  microscopic thresholds), `G_N^c` is covered by `(Ω_N^N)^c`, `{A > T}`, and the fixed,
  intermediate and microscopic first-violation events, so `limsup ν_N(G_N^c) < 1`, which
  contradicts `ν_N(G_N^c) → 1`.  The `V − V(0)` shift is proved here (`referenceLaw_sub_const`).
* `th_whole_of_smoothWell` (nodes `#mollified-wells`, `#smooth-to-rough-limit`, `th:whole`): the
  final paragraph L3370–L3390.  The common Gaussian envelope is derived from the smooth
  `eq:wellbounds` (`ray_lower_bound`).
* `th_whole_of_parts`: the frozen `th_whole_DRAFT` type (copied verbatim) from the node `Prop`s,
  `EuclideanBulkStmt` and `MacroEuStmt`.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.WholeMain

open RieszPoincare.Providers.EuclidBulk
open RieszPoincare.WholeTail
open RieszPoincare.EuclidMacro (smoothWell_of_wellAssumptions wellGradConst ray_lower_bound
  MacroEuStmt)

variable {d : ℕ}

/-! ### The `V − V(0)` shift -/

/-- The reference law is unchanged by adding a constant to the potential. -/
theorem referenceLaw_sub_const (V b : OneParticle d → ℝ) (c : ℝ) :
    ReferenceLaw (fun x => V x - c) b = ReferenceLaw V b := by
  have he : Real.exp c ≠ 0 := Real.exp_ne_zero c
  have hZ : ReferencePartition (fun x => V x - c) b = Real.exp c * ReferencePartition V b := by
    unfold ReferencePartition
    rw [← integral_const_mul]
    congr 1; funext x
    rw [show -(V x - c) = -V x + c by ring, Real.exp_add]; ring
  unfold ReferenceLaw
  rw [hZ]
  congr 1; funext x
  congr 1
  rw [show -(V x - c) = -V x + c by ring, Real.exp_add]
  calc (Real.exp c * ReferencePartition V b)⁻¹ * (b x * (Real.exp (-V x) * Real.exp c))
      = (Real.exp c * (Real.exp c)⁻¹) * ((ReferencePartition V b)⁻¹ * (b x * Real.exp (-V x))) := by
        rw [mul_inv]; ring
    _ = (ReferencePartition V b)⁻¹ * (b x * Real.exp (-V x)) := by
        rw [mul_inv_cancel₀ he, one_mul]

theorem wholeLaw_sub_const (N : ℕ) (s b β : ℝ) (V : OneParticle d → ℝ) (c : ℝ) :
    wholeLaw d N s b β (fun x => V x - c) = wholeLaw d N s b β V := by
  simp only [wholeLaw, referenceLaw_sub_const]

theorem smoothWellClass_sub_const {lam Lam C₀ : ℝ} {V : OneParticle d → ℝ}
    (hV : SmoothWellClass d lam Lam C₀ V) (c : ℝ) :
    SmoothWellClass d lam Lam C₀ (fun x => V x - c) := by
  obtain ⟨h1, h2, h3⟩ := hV
  have hf : fderiv ℝ (fun x => V x - c) = fderiv ℝ V := funext fun x => fderiv_sub_const c
  have hg : gradient (fun x => V x - c) = gradient V := by
    funext x; simp only [gradient, hf]
  refine ⟨h1.sub contDiff_const, ?_, ?_⟩
  · intro x u; rw [hf]; exact h2 x u
  · intro x; rw [hg]; exact h3 x

/-- The smooth-well inequality over the normalized class (`V(0) = 0`) gives it over the class. -/
theorem smoothWell_of_normalized {s b B lam Lam C₀ C : ℝ}
    (h : SmoothWellIneq d s b B lam Lam C₀ C) :
    ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ V : OneParticle d → ℝ, SmoothWellClass d lam Lam C₀ V →
    ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      LawVariance (wholeLaw d N s b β V) f ≤ C * PhysicalEnergy (wholeLaw d N s b β V) f := by
  intro N hN β hβ0 hβB V hV f hf hfc
  have := h N hN β hβ0 hβB (fun x => V x - V 0) (smoothWellClass_sub_const hV (V 0))
    (sub_self _) f hf hfc
  rwa [wholeLaw_sub_const] at this

/-! ### Covering `G_N^c` -/

theorem inv_two_pow_anti {j j' : ℕ} (h : j' ≤ j) : ((2 : ℝ) ^ j)⁻¹ ≤ ((2 : ℝ) ^ j')⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)

/-- Outside `G_N`, some particle leaves `Ω_N` or some retained level is a first violation. -/
theorem exists_firstViolation {s K u : ℝ} {M N : ℕ} {X : ParticleConfig d N}
    (hX : X ∉ bulkGood d s K u M N) (hbox : X ∈ inBox d N) :
    ∃ j : ℕ, Retained s N j ∧ FirstViolation K u M j X := by
  classical
  have hadm : ¬ BulkAdmissible s K u M N X := fun h => hX ⟨h, hbox⟩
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

theorem compl_bulkGood_subset (s K u : ℝ) (M N : ℕ) (a T η r₀ : ℝ) :
    (bulkGood d s K u M N)ᶜ ⊆
      (inBox d N)ᶜ ∪ {X | T < logMax a X} ∪ fixedScaleEvent s K u M N a T r₀ ∪
        mesoEvent s K u M N a T η r₀ ∪ microEvent s K u M N a T η := by
  intro X hX
  by_cases hbox : X ∈ inBox d N
  swap
  · exact Or.inl (Or.inl (Or.inl (Or.inl hbox)))
  by_cases hA : T < logMax a X
  · exact Or.inl (Or.inl (Or.inl (Or.inr hA)))
  have hA' : logMax a X ≤ T := le_of_not_gt hA
  obtain ⟨j, hret, hF⟩ := exists_firstViolation hX hbox
  by_cases h1 : r₀ < ((2 : ℝ) ^ j)⁻¹
  · exact Or.inl (Or.inl (Or.inr ⟨hA', j, hret, h1, hF⟩))
  by_cases h2 : (N : ℝ) ^ (-η) ≤ ((2 : ℝ) ^ j)⁻¹
  · exact Or.inl (Or.inr ⟨hA', j, hret, h2, le_of_not_gt h1, hF⟩)
  · exact Or.inr ⟨hA', j, hret, (lt_of_not_ge h2).le, hF⟩

/-! ### The contradiction argument -/

theorem testMeasure_univ {N : ℕ} {P : Measure (ParticleConfig d N)}
    {g : ParticleConfig d N → ℝ} (h : ∫ X, g X ^ 2 ∂P = 1) :
    testMeasure P g Set.univ = 1 := by
  have hint : Integrable (fun X => g X ^ 2) P := by
    by_contra hni
    rw [integral_undef hni] at h
    norm_num at h
  rw [testMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun X => sq_nonneg _), h,
    ENNReal.ofReal_one]

theorem eventually_le_of_tendsto_zero {f : ℕ → ℝ≥0∞} (h : Tendsto f atTop (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ k in atTop, f k ≤ ENNReal.ofReal ε :=
  (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).mono fun _ hk => hk.le

/-- The microscopic window `D/((D+1)u − s) < 1/u` with `D = 2s+3`, `u = (d+s)/2`. -/
theorem micro_window {s u : ℝ} (hs : 0 < s) (hsu : s < u) :
    0 < (2 * s + 3) / ((2 * s + 4) * u - s) ∧ (2 * s + 3) / ((2 * s + 4) * u - s) < 1 / u := by
  have hu : 0 < u := hs.trans hsu
  have hpos : 0 < (2 * s + 4) * u - s := by nlinarith
  refine ⟨div_pos (by linarith) hpos, ?_⟩
  rw [div_lt_div_iff₀ hpos hu]
  nlinarith

/-- **Node `sec:closeeu#smooth-well-application`** (through `#smooth-well-contradiction`,
`#parameter-choice`), assembled from the node statements. -/
theorem smoothWellApplication_of_parts (hFT : FailingTestReductionStmt)
    (hTail : ConfinementTailStmt) (hFS : FixedScaleExclusionStmt) (hMeso : RmesoStmt)
    (hMicro : MicroExclusionStmt) : SmoothWellApplicationStmt := by
  intro d s b B lam Lam C₀ hP
  suffices hC : ∃ C : ℝ, 0 ≤ C ∧ SmoothWellIneq d s b B lam Lam C₀ C by
    obtain ⟨C, hC0, hC⟩ := hC
    exact ⟨C, hC0, smoothWell_of_normalized hC⟩
  by_contra hfail
  obtain ⟨hd, hs1, hs2, hb, hlam, hLam, hC₀⟩ := hP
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
  set Lam' := max Lam (wellGradConst lam Lam C₀) with hLam'
  have hLam'0 : 0 < Lam' := lt_of_lt_of_le hLam (le_max_left _ _)
  obtain ⟨K₀, M₀, hFT'⟩ := hFT d s b B lam Lam C₀ ⟨hd, hs1, hs2, hb, hlam, hLam, hC₀⟩
  obtain ⟨a, CT, ha, hTail'⟩ := hTail d s b B lam Lam C₀ ⟨hd, hs1, hs2, hb, hlam, hLam, hC₀⟩
  obtain ⟨Kρ, hFS'⟩ := hFS d s b B lam Lam C₀ ⟨hd, hs1, hs2, hb, hlam, hLam, hC₀⟩
  obtain ⟨M₁, hMicro'⟩ := hMicro d s b B Lam' hd hs1 hs2 hb hLam'0 η hηlo hηhi
  set K := max (max K₀ (Kρ + 1)) 2 with hK
  set M := max M₀ M₁ with hM
  have hKK₀ : K₀ ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKρ : Kρ < K := lt_of_lt_of_le (lt_add_one Kρ) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hK1 : 1 < K := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  -- the countersequence (`#failing-test-reduction`)
  obtain ⟨N, βs, Vs, g, hseq, hwell, hsym, hG⟩ :=
    hFT' K hKK₀ M (le_max_left _ _) hfail
  have hRloc : ∀ k, RlocalWell d Lam' (Vs k) := by
    intro k
    have h := smoothWell_of_wellAssumptions (hwell k).1.1 hlam hLam hC₀ (hwell k).1.2.1
      (hwell k).1.2.2 (hwell k).2
    exact ⟨h.1, h.2.2.2, h.2.2.1⟩
  -- the parameter `T` and the scale `r₀`
  set T := 8 * max CT 1 with hT
  have hT0 : 0 < T := by rw [hT]; positivity
  have hCT : CT / T ≤ 1 / 8 := by
    rw [div_le_iff₀ hT0, hT]
    have := le_max_left CT 1
    linarith
  obtain ⟨hA, hbox⟩ := hTail' N βs Vs g hseq hwell
  obtain ⟨r₀, hr₀, hmeso⟩ := hMeso d s b B Lam' hd hs1 hs2 hb hLam'0 K hK1 M a ha T η hη0
    hηhi N βs Vs g hseq hRloc (1 / 8) (by norm_num)
  have hfix := hFS' K hKρ M a ha T r₀ hr₀ N βs Vs g hseq hwell
  have hmic := hMicro' M (le_max_right _ _) K hK1 a ha T N βs Vs g hseq hRloc fun k => (hsym k).1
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

/-! ### From smooth wells to locally Lipschitz wells -/

/-- Uniform Gaussian envelope for wells that, translated to `x₀`, lie in the smooth class and
converge at `x₀` (from `ray_lower_bound`, `eq:wellbounds`). -/
theorem gaussian_envelope {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam) (hC₀ : 0 ≤ C₀)
    {Vs : ℕ → OneParticle d → ℝ} {x₀ : OneParticle d}
    (hVs : ∀ k, SmoothWellClass d lam Lam C₀ (fun y => Vs k (y + x₀)))
    (hbdd : BddBelow (Set.range fun k => Vs k x₀)) :
    ∃ c C₁ : ℝ, 0 < c ∧ ∀ k x, c * ‖x‖ ^ 2 - C₁ ≤ Vs k x := by
  obtain ⟨B₀, hB₀⟩ := hbdd
  set A := C₀ + Lam with hA
  refine ⟨lam / 8, -B₀ + 2 * (A ^ 2 / lam) + lam / 4 * ‖x₀‖ ^ 2, by positivity, fun k x => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hVs k
  have hray := ray_lower_bound h1 hlam.le hLam.le hC₀ h2 h3 (x - x₀)
  simp only [zero_add, sub_add_cancel] at hray
  rw [← hA] at hray
  have hk : B₀ ≤ Vs k x₀ := hB₀ ⟨k, rfl⟩
  set t := ‖x - x₀‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  have hsq : lam / 4 * (t - 2 * A / lam) ^ 2 = lam / 4 * t ^ 2 - A * t + A ^ 2 / lam := by
    field_simp; ring
  have hsq0 : 0 ≤ lam / 4 * (t - 2 * A / lam) ^ 2 := by positivity
  have hx : ‖x‖ ≤ t + ‖x₀‖ := by
    calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
      _ ≤ t + ‖x₀‖ := norm_add_le _ _
  have hx2 : ‖x‖ ^ 2 ≤ 2 * t ^ 2 + 2 * ‖x₀‖ ^ 2 := by
    have h0 : 0 ≤ ‖x‖ := norm_nonneg _
    nlinarith [sq_nonneg (t - ‖x₀‖), norm_nonneg x₀]
  have hA2 : 0 ≤ A ^ 2 / lam := by positivity
  have hx3 := mul_le_mul_of_nonneg_left hx2 (by positivity : (0 : ℝ) ≤ lam / 8)
  have e1 : B₀ + lam / 4 * t ^ 2 - A ^ 2 / lam ≤ Vs k x := by
    rw [hsq] at hsq0; linarith
  have e2 : lam / 8 * (2 * t ^ 2 + 2 * ‖x₀‖ ^ 2) = lam / 4 * t ^ 2 + lam / 4 * ‖x₀‖ ^ 2 := by
    ring
  rw [e2] at hx3
  linarith

/-- **`th:whole` from the smooth-well inequality** (`sec:closeeu#mollified-wells`,
`#smooth-to-rough-limit`, L3370–L3390), with the translation bridge. -/
theorem th_whole_of_smoothWell (hSW : SmoothWellApplicationStmt) (hMoll : MollifiedWellsStmt)
    (hLim : SmoothToRoughLimitStmt) (hTr : WholeLawTranslationStmt)
    (d : ℕ) (hd : 2 ≤ d) (s bds B lam Lam C0 : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hC0 : 0 ≤ C0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ V : OneParticle d → ℝ, LocallyLipschitz V →
      ∀ x₀ : OneParticle d,
        (∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
          ∀ ξ : OneParticle d,
          ∫ x, V x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ ≤ Lam * ‖ξ‖ ^ 2 * ∫ x, φ x) →
        (∀ᵐ x, lam * ‖x - x₀‖ ^ 2 - C0 ≤ inner ℝ (x - x₀) (gradient V x)) →
        let P := GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (s * bds * β) 0
        ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          LawVariance P f ≤ C * PhysicalEnergy P f := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  obtain ⟨C', hC'0, hM⟩ := hMoll d lam Lam C0 hlam hLam hC0
  obtain ⟨C, hC0', hSW'⟩ := hSW d s bds B (lam / 2) Lam C'
    ⟨hd, hs, hsd, hb, half_pos hlam, hLam, hC'0⟩
  refine ⟨C, hC0', ?_⟩
  intro N hN β hβ0 hβB V hV x₀ hHess hrad P f hf hfc
  obtain ⟨Vs, hVs, hconv⟩ := hM V hV x₀ hHess hrad
  have hcont : ∀ k, Continuous (Vs k) := by
    intro k
    have h : Continuous fun y => Vs k (y + x₀) := (hVs k).1.continuous
    have e : Vs k = fun x => (fun y => Vs k (y + x₀)) (x - x₀) := by
      funext x; simp
    rw [e]; exact h.comp (continuous_id.sub continuous_const)
  have hk : ∀ k, LawVariance (wholeLaw d N s bds β (Vs k)) f ≤
      C * PhysicalEnergy (wholeLaw d N s bds β (Vs k)) f := by
    intro k
    obtain ⟨h1, h2⟩ := hTr d N s bds β (Vs k) x₀ f (hcont k) hf hfc
    rw [← h1, ← h2]
    exact hSW' N hN β hβ0 hβB _ (hVs k) _ (hf.comp (contDiff_id.add contDiff_const))
      (hfc.comp_homeomorph (Homeomorph.addRight (shiftConfig N x₀)))
  have hpt : Tendsto (fun k => Vs k x₀) atTop (𝓝 (V x₀)) :=
    (tendstoLocallyUniformlyOn_univ.2 hconv).tendsto_at (Set.mem_univ x₀)
  have henv := gaussian_envelope (half_pos hlam) hLam hC'0 hVs hpt.bddBelow_range
  exact hLim d N s bds β C hd hN hs0 hsd hb hβ0 Vs V hcont hconv henv f hf hfc hk

/-- **`th:whole`** (frozen `RieszPoincareDraft.th_whole_DRAFT` type, copied verbatim) from the
§4.4–§4.5 node statements, the audited `EuclideanBulkStmt` (`pr:euclidean-bulk`) and
`MacroEuStmt` (`pr:macroeu`). -/
theorem th_whole_of_parts
    (hFT : EuclideanBulkStmt → FailingTestReductionStmt) (hTail : ConfinementTailStmt)
    (hFS : MacroEuStmt → FixedScaleExclusionStmt) (hMeso : RmesoStmt)
    (hMicro : MicroExclusionStmt) (hMoll : MollifiedWellsStmt) (hLim : SmoothToRoughLimitStmt)
    (hTr : WholeLawTranslationStmt) (hBulk : EuclideanBulkStmt) (hMacro : MacroEuStmt)
    (d : ℕ) (hd : 2 ≤ d) (s bds B lam Lam C0 : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hC0 : 0 ≤ C0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ V : OneParticle d → ℝ, LocallyLipschitz V →
      ∀ x₀ : OneParticle d,
        (∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
          ∀ ξ : OneParticle d,
          ∫ x, V x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ ≤ Lam * ‖ξ‖ ^ 2 * ∫ x, φ x) →
        (∀ᵐ x, lam * ‖x - x₀‖ ^ 2 - C0 ≤ inner ℝ (x - x₀) (gradient V x)) →
        let P := GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (s * bds * β) 0
        ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          LawVariance P f ≤ C * PhysicalEnergy P f :=
  th_whole_of_smoothWell
    (smoothWellApplication_of_parts (hFT hBulk) hTail (hFS hMacro) hMeso hMicro)
    hMoll hLim hTr d hd s bds B lam Lam C0 hs hsd hb hlam hLam hC0

end RieszPoincare.Providers.WholeMain
