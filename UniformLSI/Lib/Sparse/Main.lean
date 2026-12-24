module

public import Mathlib
public import UniformLSI.Lib.Sparse.Final
public import UniformLSI.Lib.Seeds.Profile

/-!
# `prop:sparse-jumps`

The far replacement form at the positive Coulomb core is bounded by the Dirichlet form and the
replacement form weighted by any kept row from which at most `b` pair weights were deleted,
uniformly in `N`, `β ≤ B`, `ε ≤ R²` and the references `q`.  `sparse_jumps` restricts both
forms to any measurable sets `A i`; `sparse_jumps_far` is the unrestricted form and
`sparse_jumps_trunc` the form with both weights cut to the rows `H < fullRow`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Sparse

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.CondPI UniformLSI.Lib.ReplGap
  UniformLSI.Lib.Replace

noncomputable section

theorem jumpFormOn_congr_ae {d N : ℕ} (G : Torus d → ℝ) (β : ℝ) {q q' : Fin N → Torus d → ℝ}
    (h : ∀ i, q i =ᵐ[torusHaar d] q' i) (A : Fin N → Set (Config d N × Config d 1))
    (w : Fin N → Config d N → ℝ) (f : Config d N → ℝ) :
    jumpFormOn G β q A w f = jumpFormOn G β q' A w f := by
  unfold jumpFormOn
  rw [GlobalPI.repLaw_congr_ae G β h]
  simp_rw [siteCond_congr_ae G β h]

theorem jumpFormOn_univ {d N : ℕ} (G : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ)
    (w : Fin N → Config d N → ℝ) (f : Config d N → ℝ) :
    jumpFormOn G β q (fun _ => Set.univ) w f = jumpForm G β q w f := by
  simp [jumpFormOn, jumpForm]

theorem jumpFormOn_row {d N : ℕ} (G : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ)
    (P : Fin N → Config d N → Prop) [∀ i X, Decidable (P i X)]
    (w : Fin N → Config d N → ℝ) (f : Config d N → ℝ) :
    jumpFormOn G β q (fun i => {p | P i p.1}) w f =
      jumpForm G β q (fun i X => if P i X then w i X else 0) f := by
  unfold jumpFormOn jumpForm
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Filter.Eventually.of_forall
    fun X => ?_)
  by_cases h : P i X
  · simp [h]
  · simp [h]

theorem sparse_jumps (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (p : ℕ) (hp : 1 < p)
    {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1 / 16) (B qlo qhi : ℝ) (hqlo : 0 < qlo) (b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (β : ℝ), 0 ≤ β → β ≤ B → ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) ≤ R ^ 2 →
      ∀ q : Fin N → Torus d → ℝ, (∀ i, Measurable (q i)) →
      (∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi) →
      (∀ i, ∫ x, q i x ∂torusHaar d = 1) →
      ∀ t : Fin N → Config d N → ℝ, (∀ i, Measurable (t i)) →
      (∀ i X, t i X ≤ fullRow (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) X i) →
      (∀ i X, ∃ D ⊆ Finset.univ.erase i, D.card ≤ b ∧
        ∑ j ∈ Finset.univ.erase i \ D, β / N * shortKernel d ((d : ℝ) - 2) a p R ε (X i - X j)
          ≤ t i X) →
      ∀ A : Fin N → Set (Config d N × Config d 1), (∀ i, MeasurableSet (A i)) →
      ∀ (f : Config d N → ℝ) (hf : IsSmoothTest f),
        jumpFormOn (shortKernel d ((d : ℝ) - 2) a p R ε) β q A
            (fun i X => farRow (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) (Real.sqrt ε) X i)
            f ≤
          C * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β q +
            C * jumpFormOn (shortKernel d ((d : ℝ) - 2) a p R ε) β q A t f := by
  obtain ⟨cp, Cp, Mp, Kp, hcp, hcC, -, hprof⟩ := Seeds.hs_profile d hd a ha p hp hR hR1
  obtain ⟨ℓ₀, CA, hℓ₀, hCA, hPAF⟩ := pair_annulus_form d hd a ha p hp hR hR1 B qlo qhi hqlo
  obtain ⟨CJ, hCJ, hJF⟩ := jumpForm_one_le d hd a ha p hp hR hR1 B qlo qhi hqlo
  set qH := max qlo qhi with hqH
  set Bp := max B 0 with hBp
  set c0 := Bp * qH * shortMass d ((d : ℝ) - 2) a p R with hc0
  set L := min ℓ₀ (1 / 2) with hLdef
  set σ : ℝ := ((d : ℝ) - 2) / 2 with hσ
  set H0 := Bp * Cp * ((2 * L) ^ 2) ^ (-σ) + 1 with hH0
  have hCp : 0 ≤ Cp := hcp.le.trans hcC
  have hBp0 : 0 ≤ Bp := le_max_right _ _
  have hqH0 : 0 ≤ qH := hqlo.le.trans (le_max_left _ _)
  have hL : 0 < L := lt_min hℓ₀ (by norm_num)
  have hL2 : L ≤ 1 / 2 := min_le_right _ _
  have hH01 : 1 ≤ H0 := by
    have : 0 ≤ Bp * Cp * ((2 * L) ^ 2) ^ (-σ) := by positivity
    linarith
  set C1 := b * H0 * CJ + Cp * (CA * (Kt d + Bp)) * (3 * b * CJ + 5 * b * L ^ 2 +
    Real.exp c0 * (qH * 6 ^ d * (2 * L ^ 4 * Bp * Cp))) with hC1
  set C2 := 1 + b * (Cp / cp * 148 ^ σ) with hC2
  have hC20 : 0 ≤ C2 := by positivity
  refine ⟨max C1 C2, le_max_of_le_right hC20, ?_⟩
  intro N β hβ hβB ε hε hεR q hqm hqb hq1 t htm ht hD A hA f hf
  have hE0 : ∀ (μ : Measure (Config d N)), 0 ≤ ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂μ :=
    fun μ => integral_nonneg fun _ => sq_nonneg _
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp only [jumpFormOn, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
    exact mul_nonneg (le_max_of_le_right hC20) (hE0 _)
  have hlohi : qlo ≤ qhi := by
    obtain ⟨x, hx⟩ := (hqb ⟨0, hN⟩).exists
    exact hx.1.trans hx.2
  obtain ⟨q3, hq3m, hq3b, hq3ae, hq31⟩ := clamp_facts hqm hlohi hqb hq1
  rw [jumpFormOn_congr_ae _ β hq3ae, jumpFormOn_congr_ae _ β hq3ae,
    GlobalPI.repLaw_congr_ae _ β hq3ae]
  set S := shortKernel d ((d : ℝ) - 2) a p R ε with hS
  have hq3b' : ∀ i z, qlo ≤ q3 i z ∧ q3 i z ≤ qH := fun i z =>
    ⟨(hq3b i z).1, (hq3b i z).2.trans (le_max_right _ _)⟩
  have hq3ae' : ∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q3 i x ∧ q3 i x ≤ qhi :=
    fun i => Filter.Eventually.of_forall fun x => hq3b i x
  have hs : Std S β q3 qH := std_short d hd ha hp hR ε hβ hqlo hq3m hq3b' hq31
  have hSint : ∫ x, S x ∂torusHaar d = shortMass d ((d : ℝ) - 2) a p R :=
    (short_facts d hd ha hp hR ε).2.2.2.2
  have hβBp : β ≤ Bp := hβB.trans (le_max_left _ _)
  have hZ : ∀ X i, Real.exp (-c0) ≤ siteZ S β q3 X i := fun X i => by
    have h := siteZ_bounds' hs.gm hs.g0 hs.gi hβ hβBp hs.qm hs.q0 hs.qle hs.q1 X i
    rw [hSint] at h
    exact h.1
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  have hG : ∀ x : Torus d, cp * (torusDist x ^ 2 + (ε : ℝ)) ^ (-σ) ≤ S x ∧
      S x ≤ Cp * (torusDist x ^ 2 + (ε : ℝ)) ^ (-σ) :=
    fun x => (hprof ε hεR).1 x (Or.inl hε.ne')
  have hPA : ∀ ℓ (hℓ : 0 < ℓ), ℓ ≤ L → Real.sqrt (ε : ℝ) ≤ 2 * ℓ → ∀ i j (hij : i ≠ j),
      β / N * ℓ ^ (-(d : ℝ)) *
        ∫ X, (pairAnnulus i j ℓ).indicator
          (fun X => ∫ Y, testV f i j b ℓ X Y ^ 2 ∂siteCond S β q3 X i) X ∂repLaw S β q3 ≤
      CA * ∫ X, ∫ Y, (pairGradSq (testV f i j b ℓ) i j (isSmoothTest_testV hℓ hf hij) X Y +
        β * testV f i j b ℓ X Y ^ 2) ∂siteCond S β q3 X i ∂repLaw S β q3 := by
    intro ℓ hℓ hℓL hsq i j hij
    exact hPAF N β hβ hβB ε hε hεR q3 hq3m hq3ae' hq31 ℓ hℓ (hℓL.trans (min_le_left _ _)) hsq
      i j hij (testV f i j b ℓ) (measurable_testV hf i j b ℓ) (bdd_testV hℓ hf i j b)
      (isSmoothTest_testV hℓ hf hij) (measurable_pairGradSq (measurable_testV hf i j b ℓ) i j _)
      (bdd_pairGradSq_testV hℓ (hℓL.trans hL2) hf hij)
  have hJ1 := hJF N β hβ hβB ε hε hεR q3 hq3m hq3ae' hq31 f hf
  have hH0B : Bp * Cp * ((2 * L) ^ 2) ^ (-(((d : ℝ) - 2) / 2)) ≤ H0 := by
    rw [hH0]; linarith
  have hcore := sparse_core hd hs hZ hβBp hε0 hqH0 hcp hCp hG hL hL2 hH01 hH0B hf b hCA hPA
    hJ1 t htm ht hD A hA
  have hlam : 0 ≤ β / N := by positivity
  have hS0 : ∀ x, 0 ≤ S x := (short_facts d hd ha hp hR ε).2.1
  have ht0 : ∀ i X, 0 ≤ t i X := fun i X => by
    obtain ⟨D, -, -, hDt⟩ := hD i X
    exact (Finset.sum_nonneg fun j _ => mul_nonneg hlam (hS0 _)).trans hDt
  have hJt : 0 ≤ jumpFormOn S β q3 A t f := by
    rw [jumpFormOn_eq]
    exact Finset.sum_nonneg fun i _ => integral_nonneg fun X =>
      mul_nonneg (ht0 i X) (inA_nonneg A f i X)
  refine hcore.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hE0 _)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hJt

theorem sparse_jumps_far (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (p : ℕ) (hp : 1 < p)
    {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1 / 16) (B qlo qhi : ℝ) (hqlo : 0 < qlo) (b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (β : ℝ), 0 ≤ β → β ≤ B → ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) ≤ R ^ 2 →
      ∀ q : Fin N → Torus d → ℝ, (∀ i, Measurable (q i)) →
      (∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi) →
      (∀ i, ∫ x, q i x ∂torusHaar d = 1) →
      ∀ t : Fin N → Config d N → ℝ, (∀ i, Measurable (t i)) →
      (∀ i X, t i X ≤ fullRow (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) X i) →
      (∀ i X, ∃ D ⊆ Finset.univ.erase i, D.card ≤ b ∧
        ∑ j ∈ Finset.univ.erase i \ D, β / N * shortKernel d ((d : ℝ) - 2) a p R ε (X i - X j)
          ≤ t i X) →
      ∀ (f : Config d N → ℝ) (hf : IsSmoothTest f),
        jumpForm (shortKernel d ((d : ℝ) - 2) a p R ε) β q
            (fun i X => farRow (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) (Real.sqrt ε) X i)
            f ≤
          C * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β q +
            C * jumpForm (shortKernel d ((d : ℝ) - 2) a p R ε) β q t f := by
  obtain ⟨C, hC, h⟩ := sparse_jumps d hd a ha p hp hR hR1 B qlo qhi hqlo b
  refine ⟨C, hC, fun N β hβ hβB ε hε hεR q hqm hqb hq1 t htm ht hD f hf => ?_⟩
  have h1 := h N β hβ hβB ε hε hεR q hqm hqb hq1 t htm ht hD (fun _ => Set.univ)
    (fun _ => MeasurableSet.univ) f hf
  rw [jumpFormOn_univ, jumpFormOn_univ] at h1
  exact h1

theorem sparse_jumps_trunc (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (p : ℕ) (hp : 1 < p)
    {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1 / 16) (B qlo qhi : ℝ) (hqlo : 0 < qlo) (b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ,
      ∀ (N : ℕ) (β : ℝ), 0 ≤ β → β ≤ B → ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) ≤ R ^ 2 →
      ∀ q : Fin N → Torus d → ℝ, (∀ i, Measurable (q i)) →
      (∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi) →
      (∀ i, ∫ x, q i x ∂torusHaar d = 1) →
      ∀ t : Fin N → Config d N → ℝ, (∀ i, Measurable (t i)) →
      (∀ i X, t i X ≤ fullRow (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) X i) →
      (∀ i X, ∃ D ⊆ Finset.univ.erase i, D.card ≤ b ∧
        ∑ j ∈ Finset.univ.erase i \ D, β / N * shortKernel d ((d : ℝ) - 2) a p R ε (X i - X j)
          ≤ t i X) →
      ∀ (f : Config d N → ℝ) (hf : IsSmoothTest f),
        jumpForm (shortKernel d ((d : ℝ) - 2) a p R ε) β q
            (fun i X => if H < fullRow (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) X i
              then farRow (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) (Real.sqrt ε) X i
              else 0) f ≤
          C * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β q +
            C * jumpForm (shortKernel d ((d : ℝ) - 2) a p R ε) β q
              (fun i X => if H < fullRow (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) X i
                then t i X else 0) f := by
  obtain ⟨C, hC, h⟩ := sparse_jumps d hd a ha p hp hR hR1 B qlo qhi hqlo b
  refine ⟨C, hC, fun H N β hβ hβB ε hε hεR q hqm hqb hq1 t htm ht hD f hf => ?_⟩
  have hSm := (short_facts d hd ha hp hR ε).1
  have hA : ∀ i, MeasurableSet {y : Config d N × Config d 1 |
      H < fullRow (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) y.1 i} := fun i =>
    measurableSet_lt measurable_const ((measurable_fullRow hSm (β / N) i).comp measurable_fst)
  have h1 := h N β hβ hβB ε hε hεR q hqm hqb hq1 t htm ht hD
    (fun i => {y : Config d N × Config d 1 |
      H < fullRow (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) y.1 i}) hA f hf
  rw [jumpFormOn_row _ β q (fun i X => H < fullRow (shortKernel d ((d : ℝ) - 2) a p R ε)
      (β / N) X i),
    jumpFormOn_row _ β q (fun i X => H < fullRow (shortKernel d ((d : ℝ) - 2) a p R ε)
      (β / N) X i)] at h1
  exact h1

end

end UniformLSI.Lib.Sparse
