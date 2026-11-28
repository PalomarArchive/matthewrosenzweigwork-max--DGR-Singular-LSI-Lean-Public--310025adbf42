import RieszPoincare.Providers.WholeFTR.Basic

set_option autoImplicit false

/-!
# `sec:closeeu#failing-test-reduction`: source steps and their assembly

Source `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §4.5 `sec:closeeu`
L3332–L3343; well-reference verification L2265–L2312; bounded-`N` exclusion L2514–L2518;
centering and square symmetrization `sec:reduction` L297–L330; core closure L85.

One `Prop` per remaining source step (graph `depgraph/DEPGRAPH.md`):

* `ReferenceDensityBoundsStmt` — `eq:wellbounds#reference-density-bounds` as used by
  `pr:euclidean-bulk#well-reference-hypotheses` (L2265–L2269): for the centred well family
  `{q_V = Z_V⁻¹e^{-V}}` the five non-Poincaré fields of `BulkReferenceFamily` (positivity,
  normalization and locally Lipschitz logarithm; common density bound; uniform
  `N q(Ω_N^c) = o(1)`; `|∇log q| ≤ C(1+|x|)`; common mass of `(-1,1)^d`).
* `UniformCubePoincareStmt` — `pr:euclidean-bulk#uniform-cube-poincare` (L2269–L2312): a common
  Poincaré constant for the conditionings of `q_V dx` on every `(-R,R)^d`, `R ≥ 1`.
* `BoundedNExclusionStmt` — `pr:euclidean-bulk#bounded-n-exclusion` (L2514–L2518), stated as its
  consequence: at each fixed `N` the labeled inequality holds with a constant uniform over
  `β ∈ [0,B]` and the centred class (no bounded-`N` countersequence exists).
* `SymmetrizedCutoffStmt` — `eq:bad#square-symmetrization` (L314–L330) followed by the regularized
  root, spatial cutoff and normalization of L3341–L3343 (`eq:PI#core-closure`, L85): a
  normalized test `v = a(f − c)` is replaced by a symmetric nonnegative `C_c^∞` test `g` with
  `E g² = 1`, energy and squared mass on any permutation-invariant event at most those of `v`
  plus `δ`.

`WellReferenceHypothesesStmt` (node `pr:euclidean-bulk#well-reference-hypotheses`) is assembled
from the first two (`wellReferenceHypotheses_of_steps`).  `ftr_of_steps` proves
`FailingTestReductionStmt` from `EuclideanBulkStmt` and the step `Prop`s: the extraction of a
countersequence with `N → ∞` (bounded `N` excluded), the normalization, the centering calculation
of `sec:reduction` (L297–L303, `setIntegral_sq_le_centered`) and the bulk inequality on `G_N`.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.WholeFTR

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeMain

/-- The centred well family `{q_V = Z_V⁻¹ e^{-V} : V smooth in the class, V(0) = 0}`. -/
def wellFamily (d : ℕ) (lam Lam C₀ : ℝ) : Set (OneParticle d → ℝ) :=
  {q | ∃ V : OneParticle d → ℝ, SmoothWellClass d lam Lam C₀ V ∧ V 0 = 0 ∧
    q = EuclidMacro.refDensity V}

/-- **`eq:wellbounds#reference-density-bounds`** as used by
`pr:euclidean-bulk#well-reference-hypotheses` (L2265–L2269). -/
def ReferenceDensityBoundsStmt : Prop :=
  ∀ (d : ℕ) (lam Lam C₀ : ℝ), 2 ≤ d → 0 < lam → 0 < Lam → 0 ≤ C₀ →
  ∃ qh Cg m : ℝ, 0 < m ∧
    (∀ q ∈ wellFamily d lam Lam C₀,
      (∀ x, 0 < q x) ∧ ∫ x, q x = 1 ∧ LocallyLipschitz fun x => Real.log (q x)) ∧
    (∀ q ∈ wellFamily d lam Lam C₀, ∀ x, q x ≤ qh) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ q ∈ wellFamily d lam Lam C₀,
      (N : ℝ) * (refLaw q).real (openCube d (bulkRadius N))ᶜ ≤ ε) ∧
    (∀ q ∈ wellFamily d lam Lam C₀,
      ∀ᵐ x, ‖gradient (fun y => Real.log (q y)) x‖ ≤ Cg * (1 + ‖x‖)) ∧
    (∀ q ∈ wellFamily d lam Lam C₀, m ≤ (refLaw q).real (openCube d 1))

/-- **`pr:euclidean-bulk#uniform-cube-poincare`** (L2269–L2312): the conditionings of `q_V dx`
on `(-R,R)^d`, `R ≥ 1`, have a common Poincaré constant over the centred class. -/
def UniformCubePoincareStmt : Prop :=
  ∀ (d : ℕ) (lam Lam C₀ : ℝ), 2 ≤ d → 0 < lam → 0 < Lam → 0 ≤ C₀ →
  ∃ CP : ℝ, ∀ q ∈ wellFamily d lam Lam C₀, ∀ R : ℝ, 1 ≤ R →
    ∀ h : OneParticle d → ℝ, ContDiff ℝ ∞ h →
      variance h (cond (refLaw q) (openCube d R)) ≤
        CP * ∫ x, ‖gradient h x‖ ^ 2 ∂(cond (refLaw q) (openCube d R))

/-- **`pr:euclidean-bulk#well-reference-hypotheses`** (L2265–L2312): the centred well family
satisfies all hypotheses of `pr:euclidean-bulk` with common constants. -/
def WellReferenceHypothesesStmt : Prop :=
  ∀ (d : ℕ) (lam Lam C₀ : ℝ), 2 ≤ d → 0 < lam → 0 < Lam → 0 ≤ C₀ →
  ∃ qh Cg CP m : ℝ, 0 < m ∧ BulkReferenceFamily d (wellFamily d lam Lam C₀) qh Cg CP m

/-- **`pr:euclidean-bulk#bounded-n-exclusion`** (L2514–L2518), in its consequence form: at each
fixed `N` there is no countersequence, i.e. the labeled inequality holds with a constant uniform
over `β ∈ [0,B]` and the centred class. -/
def BoundedNExclusionStmt : Prop :=
  ∀ (d : ℕ) (s b B lam Lam C₀ : ℝ), WholeParams d s b lam Lam C₀ →
  ∀ N : ℕ, 2 ≤ N → ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ V : OneParticle d → ℝ, SmoothWellClass d lam Lam C₀ V → V 0 = 0 →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    LawVariance (wholeLaw d N s b β V) f ≤ C * PhysicalEnergy (wholeLaw d N s b β V) f

/-- **`eq:bad#square-symmetrization`** with the regularized root, spatial cutoff and
normalization of L3341–L3343 (`eq:PI#core-closure`): from a normalized test `v = a(f − c)`
(`f ∈ C_c^∞`, `E v² = 1`) and a permutation-invariant event `A`, for every `δ > 0` a symmetric
nonnegative `C_c^∞` test `g` with `E g² = 1`, `ℰ(g) ≤ ℰ(v) + δ` and
`E[g² 1_A] ≤ E[v² 1_A] + δ`. -/
def SymmetrizedCutoffStmt : Prop :=
  ∀ (d : ℕ) (s b lam Lam C₀ : ℝ), WholeParams d s b lam Lam C₀ →
  ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β →
  ∀ V : OneParticle d → ℝ, SmoothWellClass d lam Lam C₀ V → V 0 = 0 →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ a c : ℝ,
    ∫ X, affineTest f a c X ^ 2 ∂wholeLaw d N s b β V = 1 →
  ∀ A : Set (ParticleConfig d N), MeasurableSet A →
    (∀ (σ : Equiv.Perm (Fin N)) (X : ParticleConfig d N), relabel σ X ∈ A ↔ X ∈ A) →
  ∀ δ : ℝ, 0 < δ →
  ∃ g : ParticleConfig d N → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ SymmetricTest g ∧
    (∀ X, 0 ≤ g X) ∧ ∫ X, g X ^ 2 ∂wholeLaw d N s b β V = 1 ∧
    PhysicalEnergy (wholeLaw d N s b β V) g ≤
      PhysicalEnergy (wholeLaw d N s b β V) (affineTest f a c) + δ ∧
    ∫ X in A, g X ^ 2 ∂wholeLaw d N s b β V ≤
      ∫ X in A, affineTest f a c X ^ 2 ∂wholeLaw d N s b β V + δ

/-- `#well-reference-hypotheses` from its two steps. -/
theorem wellReferenceHypotheses_of_steps (hRD : ReferenceDensityBoundsStmt)
    (hUCP : UniformCubePoincareStmt) : WellReferenceHypothesesStmt := by
  intro d lam Lam C₀ hd hlam hLam hC₀
  obtain ⟨qh, Cg, m, hm, h1, h2, h3, h4, h6⟩ := hRD d lam Lam C₀ hd hlam hLam hC₀
  obtain ⟨CP, h5⟩ := hUCP d lam Lam C₀ hd hlam hLam hC₀
  exact ⟨qh, Cg, CP, m, hm, h1, h2, h3, h4, h5, h6⟩

/-- `testMeasure P g A = ∫_A g² dP` for a bounded continuous `g` and finite `P`. -/
theorem testMeasure_eq_ofReal {N : ℕ} {d : ℕ} {P : Measure (ParticleConfig d N)}
    [IsFiniteMeasure P] {g : ParticleConfig d N → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) {A : Set (ParticleConfig d N)} (hA : MeasurableSet A) :
    testMeasure P g A = ENNReal.ofReal (∫ X in A, g X ^ 2 ∂P) := by
  have hi : Integrable (fun X => g X ^ 2) P :=
    integrable_of_contDiff_compact (hg.pow 2) (hgc.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))
  rw [testMeasure, withDensity_apply _ hA,
    ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_of_all _ fun X => sq_nonneg _)]

/-- **`sec:closeeu#failing-test-reduction`** (L3332–L3343) from `pr:euclidean-bulk` and the
step `Prop`s. -/
theorem ftr_of_steps (hB : EuclideanBulkStmt) (hRD : ReferenceDensityBoundsStmt)
    (hUCP : UniformCubePoincareStmt) (hBN : BoundedNExclusionStmt)
    (hSym : SymmetrizedCutoffStmt) : FailingTestReductionStmt := by
  intro d s b B lam Lam C₀ hP
  obtain ⟨hd, hs1, hs2, hb, hlam, hLam, hC₀⟩ := hP
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hd0 : 0 < d := by omega
  set u := wholeU d s with hu
  have hsu : s < u := by rw [hu, wholeU]; linarith
  have hud : u < d := by rw [hu, wholeU]; linarith
  obtain ⟨qh, Cg, CP, m, hm, hfam⟩ :=
    wellReferenceHypotheses_of_steps hRD hUCP d lam Lam C₀ hd hlam hLam hC₀
  obtain ⟨K₀, M₀, hKM⟩ := hB d s b B u hd hs0 hs2 hb hsu hud _ qh Cg CP m hm hfam
  refine ⟨K₀, M₀, fun K hK M hM hfail => ?_⟩
  obtain ⟨hsmall, Cb, hCb0, hcent⟩ := hKM K hK M hM
  -- bounded `N` (`pr:euclidean-bulk#bounded-n-exclusion`)
  have hBN' : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (2 ≤ n → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ V : OneParticle d → ℝ, SmoothWellClass d lam Lam C₀ V → V 0 = 0 →
      ∀ f : ParticleConfig d n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        LawVariance (wholeLaw d n s b β V) f ≤ C * PhysicalEnergy (wholeLaw d n s b β V) f) := by
    intro n
    by_cases hn : 2 ≤ n
    · obtain ⟨C, hC0, hC⟩ := hBN d s b B lam Lam C₀ ⟨hd, hs1, hs2, hb, hlam, hLam, hC₀⟩ n hn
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
  have hex : ∀ k : ℕ, ∃ (n : ℕ) (β : ℝ) (V : OneParticle d → ℝ) (f : ParticleConfig d n → ℝ),
      k < n ∧ 2 ≤ n ∧ 0 ≤ β ∧ β ≤ B ∧ SmoothWellClass d lam Lam C₀ V ∧ V 0 = 0 ∧
        ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
        Cmax k * PhysicalEnergy (wholeLaw d n s b β V) f < LawVariance (wholeLaw d n s b β V) f := by
    intro k
    by_contra hk
    apply hfail
    refine ⟨Cmax k, by linarith [hCmax_pos k], fun n hn β hβ hβB V hV hV0 f hf hfc => ?_⟩
    by_contra hlt
    push Not at hlt
    rcases le_or_gt n k with hnk | hnk
    · have h1 := hCf n hn β hβ hβB V hV hV0 f hf hfc
      have hE : 0 ≤ PhysicalEnergy (wholeLaw d n s b β V) f :=
        integral_nonneg fun X => sq_nonneg _
      have := mul_le_mul_of_nonneg_right (hCmax_ge k n hnk) hE
      linarith
    · exact hk ⟨n, β, V, f, hnk, hn, hβ, hβB, hV, hV0, hf, hfc, hlt⟩
  choose Nn βn Vn fn hkN hN2 hβ0 hβB hVn hV0 hf hfc hlt using hex
  -- per-index facts
  have hPprob : ∀ n, IsProbabilityMeasure (wholeLaw d (Nn n) s b (βn n) (Vn n)) := fun n =>
    isProbabilityMeasure_wholeLaw hd0 hs0 hb (hβ0 n) hlam hLam hC₀ (hVn n) (hV0 n)
  have hE0 : ∀ n, 0 ≤ PhysicalEnergy (wholeLaw d (Nn n) s b (βn n) (Vn n)) (fn n) :=
    fun n => integral_nonneg fun X => sq_nonneg _
  have hVpos : ∀ n, 0 < variance (fn n) (wholeLaw d (Nn n) s b (βn n) (Vn n)) := fun n =>
    lt_of_le_of_lt (mul_nonneg (by linarith [hCmax_pos n]) (hE0 n)) (hlt n)
  set an : ℕ → ℝ := fun n =>
    (Real.sqrt (variance (fn n) (wholeLaw d (Nn n) s b (βn n) (Vn n))))⁻¹ with han
  set cn : ℕ → ℝ := fun n => ∫ Y, fn n Y ∂wholeLaw d (Nn n) s b (βn n) (Vn n) with hcn
  have hvp := fun n => @affineTest_props d (Nn n) (wholeLaw d (Nn n) s b (βn n) (Vn n))
    (hPprob n) (fn n) (hf n) (hfc n) (hVpos n)
  have hEv : ∀ n, PhysicalEnergy (wholeLaw d (Nn n) s b (βn n) (Vn n))
      (affineTest (fn n) (an n) (cn n)) ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    rw [(hvp n).2.2, div_le_div_iff₀ (hVpos n) (by positivity), one_mul]
    have h1 := hlt n
    have h2 := mul_le_mul_of_nonneg_right (hCmax_pos n) (hE0 n)
    simp only [LawVariance] at h1
    linarith
  -- the symmetrized tests
  have hGm : ∀ n, MeasurableSet (bulkGood d s K u M (Nn n)) :=
    fun n => measurableSet_bulkGood d s K u M (Nn n)
  have hsym := fun n => hSym d s b lam Lam C₀ ⟨hd, hs1, hs2, hb, hlam, hLam, hC₀⟩ (Nn n) (hN2 n)
    (βn n) (hβ0 n) (Vn n) (hVn n) (hV0 n) (fn n) (hf n) (hfc n) (an n) (cn n) (hvp n).2.1
    (bulkGood d s K u M (Nn n)) (hGm n) (relabel_mem_bulkGood s K u M)
    (1 / ((n : ℝ) + 1)) (by positivity)
  choose g hgc hgcs hgsym hgnn hgnorm hgE hgG using hsym
  -- the centering calculation and the bulk inequality on `G_N`
  have hbound : ∀ n, 0 < (wholeLaw d (Nn n) s b (βn n) (Vn n)).real (bulkGood d s K u M (Nn n)) →
      ∫ X in bulkGood d s K u M (Nn n), g n X ^ 2 ∂wholeLaw d (Nn n) s b (βn n) (Vn n) ≤
        Cb * (1 / ((n : ℝ) + 1)) +
          (1 - (wholeLaw d (Nn n) s b (βn n) (Vn n)).real (bulkGood d s K u M (Nn n))) /
            (wholeLaw d (Nn n) s b (βn n) (Vn n)).real (bulkGood d s K u M (Nn n)) +
          1 / ((n : ℝ) + 1) := by
    intro n hp
    have := hPprob n
    set P := wholeLaw d (Nn n) s b (βn n) (Vn n)
    set G := bulkGood d s K u M (Nn n)
    have hfi : Integrable (fn n) P := integrable_of_contDiff_compact (hf n).continuous (hfc n)
    obtain ⟨hvi, hvi2⟩ := integrable_affineTest (P := P) (hf n).continuous (hfc n) (an n) (cn n)
    have hcs := setIntegral_sq_le_centered (μ := P) (hGm n) hvi hvi2 (hvp n).1 (hvp n).2.1 hp
    have hq : EuclidMacro.refDensity (Vn n) ∈ wellFamily d lam Lam C₀ :=
      ⟨Vn n, hVn n, hV0 n, rfl⟩
    have hc := (hcent (Nn n) (hN2 n) (βn n) (hβ0 n) (hβB n) _ hq).1 (fn n) (hf n) (hfc n)
    rw [bulkLaw_refDensity] at hc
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
  have hPc : Tendsto (fun k => (wholeLaw d (Nn (φ k)) s b (βn (φ k)) (Vn (φ k))).real
      (bulkGood d s K u M (Nn (φ k)))ᶜ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hsmall (ε / 2) (half_pos hε)
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (tendsto_atTop.mp hNt N₀)
    refine ⟨k₀, fun k hk => ?_⟩
    have h := hN₀ (Nn (φ k)) (hk₀ k hk) (βn (φ k)) (hβ0 _) (hβB _) _
      ⟨Vn (φ k), hVn _, hV0 _, rfl⟩
    rw [bulkLaw_refDensity] at h
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    linarith
  have hp : Tendsto (fun k => (wholeLaw d (Nn (φ k)) s b (βn (φ k)) (Vn (φ k))).real
      (bulkGood d s K u M (Nn (φ k)))) atTop (𝓝 1) := by
    have e : ∀ k, (wholeLaw d (Nn (φ k)) s b (βn (φ k)) (Vn (φ k))).real
        (bulkGood d s K u M (Nn (φ k))) = 1 - (wholeLaw d (Nn (φ k)) s b (βn (φ k))
          (Vn (φ k))).real (bulkGood d s K u M (Nn (φ k)))ᶜ := fun k => by
      have := hPprob (φ k)
      rw [measureReal_compl (hGm _), probReal_univ]
      ring
    simp_rw [e]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hPc
  refine ⟨fun k => Nn (φ k), fun k => βn (φ k), fun k => Vn (φ k), fun k => g (φ k),
    ⟨hmono, fun k => hN2 _, fun k => ⟨hβ0 _, hβB _⟩, fun k => ⟨hgc _, hgcs _⟩,
      fun k => hgnorm _, ?_⟩, fun k => ⟨hVn _, hV0 _⟩, fun k => ⟨hgsym _, hgnn _⟩, ?_⟩
  · -- `ℰ(f_N) → 0`
    have h2 := hinv.const_mul 2
    rw [mul_zero] at h2
    refine squeeze_zero (fun k => integral_nonneg fun X => sq_nonneg _) (fun k => ?_) h2
    have := hgE (φ k)
    have := hEv (φ k)
    linarith
  · -- `E[f_N² 1_{G_N}] → 0`
    have hbd : Tendsto (fun k => Cb * (1 / (((φ k : ℕ) : ℝ) + 1)) +
        (1 - (wholeLaw d (Nn (φ k)) s b (βn (φ k)) (Vn (φ k))).real
          (bulkGood d s K u M (Nn (φ k)))) /
          (wholeLaw d (Nn (φ k)) s b (βn (φ k)) (Vn (φ k))).real
            (bulkGood d s K u M (Nn (φ k))) + 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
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

end RieszPoincare.Providers.WholeFTR
