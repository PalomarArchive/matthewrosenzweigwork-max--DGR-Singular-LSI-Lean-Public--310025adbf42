import RieszPoincare.Providers.BoundedProfile.Interfaces
import RieszPoincare.Providers.WholeFTR.Steps
import RieszPoincare.Providers.WholeFTR.SymmetrizeMain
import RieszPoincare.Providers.Norm.Normalization

set_option autoImplicit false

/-!
# `thm:boundedprofile#failing-test-reduction` (source L3755–L3761)

`failingTestReduction_of_parts : WholeSpaceBulkStmt → FixedNGapStmt → BPFailingTestReductionStmt`.

Route: as in the audited `WholeFTR.ftr_of_steps` (`sec:closeeu#failing-test-reduction`), with
`pr:euclidean-bulk` replaced by `#whole-space-bulk` (event `𝒜_N`, no box) and the bounded-`N`
exclusion replaced by `#fixed-n-gap` (L3755–L3756: "fixed `N` handled, so `N → ∞`").  If the
inequality fails at the constant `k + 1 + ∑_{n ≤ k} C_n`, the failing size is `> k`; the
normalized centred test `v = (f − E f)/√Var f` has `ℰ(v) ≤ 1/(k+1)`; the square symmetrization
with cutoff (`WholeFTR.symmetrized_cutoff_core`, generic in the law) gives symmetric
nonnegative `C_c^∞` tests; the centering calculation and the centered bulk inequality on `𝒜_N`
give `E[g² 1_{𝒜_N}] ≤ C_b/(k+1) + (1 − P(𝒜_N))/P(𝒜_N) + 1/(k+1) → 0`.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.BoundedProfile

open RieszPoincare.Providers.EuclidBulk
open RieszPoincare.Providers.WholeMain (testMeasure SymmetricTest relabel wholeU wholeLaw)
open RieszPoincare.Providers.WholeFTR (affineTest affineTest_props integrable_affineTest
  setIntegral_sq_le_centered setIntegral_centered_affine physicalEnergy_affineTest
  integrable_of_contDiff_compact symmetrized_cutoff_core testMeasure_eq_ofReal cellCount_relabel
  particlePosition_relabel contDiff_affineTest gradient_affineTest continuous_gradient_of_contDiff)

variable {d : ℕ}

theorem measurableSet_admissible (d : ℕ) (s K u : ℝ) (M N : ℕ) :
    MeasurableSet (admissible d s K u M N) := by
  have : admissible d s K u M N =
      ⋂ j : ℕ, ⋂ (_ : (N : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ j)⁻¹), ⋂ κ : Fin d → ℤ,
        {X : ParticleConfig d N | cellCount j κ X ≤ bulkCap K u M N j} := by
    ext X; simp [admissible, BulkAdmissible]
  rw [this]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun κ => ?_
  exact measurableSet_count_le (n := N) (measurableSet_dyadicCell d j κ) (bulkCap K u M N j)

theorem relabel_mem_admissible {N : ℕ} (s K u : ℝ) (M : ℕ) (σ : Equiv.Perm (Fin N))
    (X : ParticleConfig d N) :
    relabel σ X ∈ admissible d s K u M N ↔ X ∈ admissible d s K u M N := by
  simp only [admissible, BulkAdmissible, Set.mem_ofPred_eq, cellCount_relabel]

theorem bpLaw_isProbability (hd0 : 0 < d) {N : ℕ} {s bds β : ℝ} (hs : 0 < s)
    (hκ : 0 ≤ s * bds * β) {b : OneParticle d → ℝ} (hint : ∫ x, Real.exp (b x) = 1) :
    IsProbabilityMeasure (bpLaw d N s bds β b) :=
  (RieszPoincare.Providers.Norm.gibbsLaw_expRef_isProbability (N := N) hd0 hs hκ b hint).1

/-- **`thm:boundedprofile#failing-test-reduction`** (L3755–L3761) from `#whole-space-bulk` and
`#fixed-n-gap`. -/
theorem failingTestReduction_of_parts (hWSB : WholeSpaceBulkStmt) (hFN : FixedNGapStmt) :
    BPFailingTestReductionStmt := by
  intro d s bds hP B L C₁ κ α
  obtain ⟨hd, hs1, hs2, hb⟩ := hP
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hd0 : 0 < d := by omega
  set u := wholeU d s with hu
  obtain ⟨K₀, M₀, hKM⟩ := hWSB d s bds ⟨hd, hs1, hs2, hb⟩ B L C₁ κ α
  refine ⟨K₀, M₀, fun K hK M hM hfail => ?_⟩
  obtain ⟨hsmall, Cb, hCb0, hcent⟩ := hKM K hK M hM
  -- fixed `N` (`#fixed-n-gap`)
  have hBN' : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (2 ≤ n → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ b : OneParticle d → ℝ, SmoothBPClass s L κ α C₁ b →
      ∀ f : ParticleConfig d n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        LawVariance (bpLaw d n s bds β b) f ≤ C * PhysicalEnergy (bpLaw d n s bds β b) f) := by
    intro n
    by_cases hn : 2 ≤ n
    · obtain ⟨C, hC0, hC⟩ := hFN d s bds ⟨hd, hs1, hs2, hb⟩ B L C₁ κ α n hn
      exact ⟨C, hC0, fun _ => hC⟩
    · exact ⟨0, le_rfl, fun h => absurd h hn⟩
  choose Cf hCf0 hCf using hBN'
  set Cmax : ℕ → ℝ := fun k => ((k : ℝ) + 1) + ∑ n ∈ Finset.range (k + 1), Cf n with hCmax
  have hsum0 : ∀ k, 0 ≤ ∑ n ∈ Finset.range (k + 1), Cf n :=
    fun k => Finset.sum_nonneg fun n _ => hCf0 n
  have hCmax_ge : ∀ k n, n ≤ k → Cf n ≤ Cmax k := fun k n hnk => by
    have := Finset.single_le_sum (f := Cf) (fun i _ => hCf0 i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hnk))
    have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    simp only [hCmax]
    linarith
  have hCmax_pos : ∀ k : ℕ, (k : ℝ) + 1 ≤ Cmax k := fun k => by
    simp only [hCmax]; linarith [hsum0 k]
  -- failure at the constant `Cmax k` forces `N > k`
  have hex : ∀ k : ℕ, ∃ (n : ℕ) (β : ℝ) (b : OneParticle d → ℝ) (f : ParticleConfig d n → ℝ),
      k < n ∧ 2 ≤ n ∧ 0 ≤ β ∧ β ≤ B ∧ SmoothBPClass s L κ α C₁ b ∧
        ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
        Cmax k * PhysicalEnergy (bpLaw d n s bds β b) f < LawVariance (bpLaw d n s bds β b) f := by
    intro k
    by_contra hk
    apply hfail
    refine ⟨Cmax k, by linarith [hCmax_pos k], fun n hn β hβ hβB b hbc f hf hfc => ?_⟩
    by_contra hlt
    push Not at hlt
    rcases le_or_gt n k with hnk | hnk
    · have h1 := hCf n hn β hβ hβB b hbc f hf hfc
      have hE : 0 ≤ PhysicalEnergy (bpLaw d n s bds β b) f :=
        integral_nonneg fun X => sq_nonneg _
      have := mul_le_mul_of_nonneg_right (hCmax_ge k n hnk) hE
      linarith
    · exact hk ⟨n, β, b, f, hnk, hn, hβ, hβB, hbc, hf, hfc, hlt⟩
  choose Nn βn bn fn hkN hN2 hβ0 hβB hbn hf hfc hlt using hex
  -- per-index facts
  have hPprob : ∀ n, IsProbabilityMeasure (bpLaw d (Nn n) s bds (βn n) (bn n)) := fun n =>
    bpLaw_isProbability hd0 hs0 (by have := hβ0 n; positivity) (hbn n).2.1.2.2.1
  have hE0 : ∀ n, 0 ≤ PhysicalEnergy (bpLaw d (Nn n) s bds (βn n) (bn n)) (fn n) :=
    fun n => integral_nonneg fun X => sq_nonneg _
  have hVpos : ∀ n, 0 < variance (fn n) (bpLaw d (Nn n) s bds (βn n) (bn n)) := fun n =>
    lt_of_le_of_lt (mul_nonneg (by linarith [hCmax_pos n]) (hE0 n)) (hlt n)
  set an : ℕ → ℝ := fun n =>
    (Real.sqrt (variance (fn n) (bpLaw d (Nn n) s bds (βn n) (bn n))))⁻¹ with han
  set cn : ℕ → ℝ := fun n => ∫ Y, fn n Y ∂bpLaw d (Nn n) s bds (βn n) (bn n) with hcn
  have hvp := fun n => @affineTest_props d (Nn n) (bpLaw d (Nn n) s bds (βn n) (bn n))
    (hPprob n) (fn n) (hf n) (hfc n) (hVpos n)
  have hEv : ∀ n, PhysicalEnergy (bpLaw d (Nn n) s bds (βn n) (bn n))
      (affineTest (fn n) (an n) (cn n)) ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    rw [(hvp n).2.2, div_le_div_iff₀ (hVpos n) (by positivity), one_mul]
    have h1 := hlt n
    have h2 := mul_le_mul_of_nonneg_right (hCmax_pos n) (hE0 n)
    simp only [LawVariance] at h1
    linarith
  -- the symmetrized tests
  have hGm : ∀ n, MeasurableSet (admissible d s K u M (Nn n)) :=
    fun n => measurableSet_admissible d s K u M (Nn n)
  have hsym : ∀ n, ∃ g : ParticleConfig d (Nn n) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      SymmetricTest g ∧ (∀ X, 0 ≤ g X) ∧ ∫ X, g X ^ 2 ∂bpLaw d (Nn n) s bds (βn n) (bn n) = 1 ∧
      PhysicalEnergy (bpLaw d (Nn n) s bds (βn n) (bn n)) g ≤
        PhysicalEnergy (bpLaw d (Nn n) s bds (βn n) (bn n)) (affineTest (fn n) (an n) (cn n)) +
          1 / ((n : ℝ) + 1) ∧
      ∫ X in admissible d s K u M (Nn n), g X ^ 2 ∂bpLaw d (Nn n) s bds (βn n) (bn n) ≤
        ∫ X in admissible d s K u M (Nn n), affineTest (fn n) (an n) (cn n) X ^ 2
          ∂bpLaw d (Nn n) s bds (βn n) (bn n) + 1 / ((n : ℝ) + 1) := by
    intro n
    have hint := (hbn n).2.1.2.2.1
    have hκ : 0 ≤ s * bds * βn n := by have := hβ0 n; positivity
    have hprob := RieszPoincare.Providers.Norm.gibbsLaw_expRef_isProbability (N := Nn n) hd0 hs0
      hκ (bn n) hint
    have : IsProbabilityMeasure (wholeLaw d (Nn n) s bds (βn n) (fun x => -bn n x)) := hprob.1
    have : IsProbabilityMeasure (ReferenceLaw (fun x => -bn n x) (fun _ => 1)) := hprob.2.2.2.1
    obtain ⟨C, hC⟩ := (hf n).continuous.bounded_above_of_compact_support (hfc n)
    have hgc : HasCompactSupport (gradient (fn n)) := by
      have h := ((hfc n).fderiv (𝕜 := ℝ))
      exact h.comp_left (g := (InnerProductSpace.toDual ℝ (ParticleConfig d (Nn n))).symm)
        (by simp)
    obtain ⟨Cg, hCg⟩ :=
      (continuous_gradient_of_contDiff (hf n)).bounded_above_of_compact_support hgc
    refine symmetrized_cutoff_core (V := fun x => -bn n x) (contDiff_affineTest (hf n) (an n) (cn n))
      (Bv := |an n| * (C + |cn n|)) (Bg := |an n| * Cg) (fun X => ?_) (fun X => ?_) (hvp n).2.1
      (hGm n) (relabel_mem_admissible s K u M) (by positivity)
    · rw [affineTest, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have := hC X
      rw [Real.norm_eq_abs] at this
      calc |fn n X - cn n| ≤ |fn n X| + |cn n| := abs_sub _ _
        _ ≤ C + |cn n| := by linarith
    · rw [gradient_affineTest (hf n), norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hCg X) (abs_nonneg _)
  choose g hgc hgcs hgsym hgnn hgnorm hgE hgG using hsym
  -- the centering calculation and the bulk inequality on `𝒜_N`
  have hbound : ∀ n, 0 < (bpLaw d (Nn n) s bds (βn n) (bn n)).real (admissible d s K u M (Nn n)) →
      ∫ X in admissible d s K u M (Nn n), g n X ^ 2 ∂bpLaw d (Nn n) s bds (βn n) (bn n) ≤
        Cb * (1 / ((n : ℝ) + 1)) +
          (1 - (bpLaw d (Nn n) s bds (βn n) (bn n)).real (admissible d s K u M (Nn n))) /
            (bpLaw d (Nn n) s bds (βn n) (bn n)).real (admissible d s K u M (Nn n)) +
          1 / ((n : ℝ) + 1) := by
    intro n hp
    have := hPprob n
    set P := bpLaw d (Nn n) s bds (βn n) (bn n)
    set G := admissible d s K u M (Nn n)
    have hfi : Integrable (fn n) P := integrable_of_contDiff_compact (hf n).continuous (hfc n)
    obtain ⟨hvi, hvi2⟩ := integrable_affineTest (P := P) (hf n).continuous (hfc n) (an n) (cn n)
    have hcs := setIntegral_sq_le_centered (μ := P) (hGm n) hvi hvi2 (hvp n).1 (hvp n).2.1 hp
    have hc := hcent (Nn n) (hN2 n) (βn n) (hβ0 n) (hβB n) (bn n) (hbn n) (fn n) (hf n) (hfc n)
    rw [setIntegral_centered_affine hfi (an n) (cn n) hp] at hcs
    have hEeq : PhysicalEnergy P (affineTest (fn n) (an n) (cn n)) =
        an n ^ 2 * PhysicalEnergy P (fn n) := physicalEnergy_affineTest P (hf n) _ _
    have h1 : an n ^ 2 * ∫ X in G, (fn n X - (∫ Y in G, fn n Y ∂P) / P.real G) ^ 2 ∂P ≤
        Cb * PhysicalEnergy P (affineTest (fn n) (an n) (cn n)) := by
      rw [hEeq]
      have := mul_le_mul_of_nonneg_left hc (sq_nonneg (an n))
      linarith
    have h2 : Cb * PhysicalEnergy P (affineTest (fn n) (an n) (cn n)) ≤
        Cb * (1 / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left (hEv n) hCb0
    have h3 := hgG n
    linarith
  -- the subsequence `φ` with `N ∘ φ` strictly increasing
  obtain ⟨φ, hφs⟩ : ∃ φ : ℕ → ℕ, ∀ k, φ (k + 1) = Nn (φ k) :=
    ⟨fun k => Nat.rec 0 (fun _ m => Nn m) k, fun k => rfl⟩
  have hφk : ∀ k, k ≤ φ k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => rw [hφs]; exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hkN _))
  have hmono : StrictMono fun k => Nn (φ k) := strictMono_nat_of_lt_succ fun k => by
    show Nn (φ k) < Nn (φ (k + 1))
    rw [hφs]; exact hkN _
  have hinv : Tendsto (fun k : ℕ => 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => by positivity) (fun k => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have : (k : ℝ) ≤ φ k := by exact_mod_cast hφk k
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hNt : Tendsto (fun k => Nn (φ k)) atTop atTop := hmono.tendsto_atTop
  have hPc : Tendsto (fun k => (bpLaw d (Nn (φ k)) s bds (βn (φ k)) (bn (φ k))).real
      (admissible d s K u M (Nn (φ k)))ᶜ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hsmall (ε / 2) (half_pos hε)
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (tendsto_atTop.mp hNt N₀)
    refine ⟨k₀, fun k hk => ?_⟩
    have h := hN₀ (Nn (φ k)) (hk₀ k hk) (βn (φ k)) (hβ0 _) (hβB _) (bn (φ k)) (hbn (φ k))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    linarith
  have hp : Tendsto (fun k => (bpLaw d (Nn (φ k)) s bds (βn (φ k)) (bn (φ k))).real
      (admissible d s K u M (Nn (φ k)))) atTop (𝓝 1) := by
    have e : ∀ k, (bpLaw d (Nn (φ k)) s bds (βn (φ k)) (bn (φ k))).real
        (admissible d s K u M (Nn (φ k))) = 1 - (bpLaw d (Nn (φ k)) s bds (βn (φ k))
          (bn (φ k))).real (admissible d s K u M (Nn (φ k)))ᶜ := fun k => by
      have := hPprob (φ k)
      rw [measureReal_compl (hGm _), probReal_univ]
      ring
    simp_rw [e]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hPc
  refine ⟨fun k => Nn (φ k), fun k => βn (φ k), fun k => bn (φ k), fun k => g (φ k),
    ⟨hmono, fun k => hN2 _, fun k => ⟨hβ0 _, hβB _⟩, fun k => hbn _, fun k => ⟨hgc _, hgcs _⟩,
      fun k => hgsym _, fun k => hgnorm _, ?_⟩, fun k => hgnn _, ?_⟩
  · -- `ℰ(f_N) → 0`
    have h2 := hinv.const_mul 2
    rw [mul_zero] at h2
    refine squeeze_zero (fun k => integral_nonneg fun X => sq_nonneg _) (fun k => ?_) h2
    have := hgE (φ k)
    have := hEv (φ k)
    linarith
  · -- `E[f_N² 1_{𝒜_N}] → 0`
    have hbd : Tendsto (fun k => Cb * (1 / (((φ k : ℕ) : ℝ) + 1)) +
        (1 - (bpLaw d (Nn (φ k)) s bds (βn (φ k)) (bn (φ k))).real
          (admissible d s K u M (Nn (φ k)))) /
          (bpLaw d (Nn (φ k)) s bds (βn (φ k)) (bn (φ k))).real
            (admissible d s K u M (Nn (φ k))) + 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
      have := ((hinv.const_mul Cb).add (((tendsto_const_nhds (x := (1 : ℝ))).sub hp).div hp
        one_ne_zero)).add hinv
      simpa using this
    have hbd' := (ENNReal.continuous_ofReal.tendsto 0).comp hbd
    rw [ENNReal.ofReal_zero] at hbd'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd'
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hp.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with k hpk
    have := hPprob (φ k)
    rw [testMeasure_eq_ofReal (hgc _).continuous (hgcs _) (hGm _)]
    exact ENNReal.ofReal_le_ofReal (hbound (φ k) hpk)

end RieszPoincare.Providers.BoundedProfile
