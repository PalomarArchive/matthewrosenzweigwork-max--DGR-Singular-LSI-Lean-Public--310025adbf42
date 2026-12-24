module

/-
Torus instance of `eq:periodic-bulk-diagonal` (App. A, L4336–L4477).

INTERNAL PROVIDER DEFINITIONS (citing L4336–L4345, L4355–L4361, L4403–L4446):
* `torusCap K M N u j = max M ⌈K N (2^{-j})^u⌉` — the occupation limit `k(r)`, `r = 2^{-j}`;
* `torusAdm d J K M N u` — all occupation limits hold on the dyadic levels `0, …, J`
  (`h_N = 2^{-J}`), the event `𝒢_N`; `P* = P(· | 𝒢_N)` has density
  `c · e^{-aE} 1{adm}` against `σ^{⊗N}` (`c` the normalization);
* `torusG d s κ c₀ x y = g(x - y) + c₀`, `g = RieszKernel d s κ 0`, `G = g + c ≥ 0` (L4355);
* the constrained tagged law `ν*_Y = tiltMeas σ (tilt …)` (`Disintegration.lean`) with
  `σ = q·m`.

`torus_diagonal`: with `Γ = Q ∫ G dm`,
`z₀ = e^{-aNΓ} - ∑_{j ≤ J} (N/k_j) Q 2^{-jd} > 0` and
`4 (aΓ + ∑_{j ≤ J, k_j ≤ N} Q 2^{-jd}) ≤ z₀`, every `f ∈ L²(P*)` satisfies
`∑_i ‖L_i f‖² ≥ (z₀/2) ⟪f, -L f⟫`.
-/
public import RieszPoincare.Providers.PeriodicBulk.TorusCells

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Set Finset
open scoped InnerProductSpace

/-- Occupation limit `k(2^{-j}) = max{M, ⌈K N 2^{-ju}⌉}` (L4340). -/
noncomputable def torusCap (K : ℝ) (M N : ℕ) (u : ℝ) (j : ℕ) : ℕ :=
  max M ⌈K * N * (((2 : ℝ) ^ j)⁻¹) ^ u⌉₊

/-- Occupation-limit admissibility on the dyadic grid of `𝕋^d` down to level `J`. -/
def torusAdm (d J : ℕ) (K : ℝ) (M N : ℕ) (u : ℝ) : ∀ n, (Fin n → UnitAddTorus (Fin d)) → Prop :=
  occAdm (torusIdx d) J (torusCap K M N u)

/-- `G(x, y) = g(x - y) + c₀` with `g` the periodic Riesz kernel. -/
noncomputable def torusG (d : ℕ) (s κ c₀ : ℝ) (x y : UnitAddTorus (Fin d)) : ℝ :=
  RieszKernel d s κ 0 (x - y) + c₀

noncomputable local instance torusAdmDec (d J : ℕ) (K : ℝ) (M N : ℕ) (u : ℝ) (n : ℕ)
    (Y : Fin n → UnitAddTorus (Fin d)) : Decidable (torusAdm d J K M N u n Y) :=
  Classical.dec _

variable (d : ℕ) (hd : 2 ≤ d) (s κ : ℝ) (hs : (d : ℝ) - 2 < s) (hsd : s < d) (hκ : 0 < κ)
  (c₀ : ℝ) (hc₀ : ∀ x, 0 ≤ RieszKernel d s κ 0 x + c₀)
  (q : UnitAddTorus (Fin d) → ℝ) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x) (Q : ℝ)
  (hqQ : ∀ x, q x ≤ Q)
  [IsProbabilityMeasure ((volume : Measure (UnitAddTorus (Fin d))).withDensity
    fun x => ENNReal.ofReal (q x))]
  (J : ℕ) (K : ℝ) (M N : ℕ) (hM : 0 < M) (u : ℝ) (a : ℝ) (ha : 0 ≤ a)
  (c : ℝ) (hc : 0 < c)

include hd hs hsd hκ in
lemma measurable_torusG : Measurable fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
    torusG d s κ c₀ p.1 p.2 :=
  ((RieszPoincare.Providers.TorusKernel.rieszKernel_facts d hd s κ hs hsd hκ).1.comp
    (measurable_fst.sub measurable_snd)).add_const c₀

include hd hs hsd hκ in
lemma torusG_symm (x y : UnitAddTorus (Fin d)) : torusG d s κ c₀ x y = torusG d s κ c₀ y x := by
  unfold torusG
  rw [← (RieszPoincare.Providers.TorusKernel.rieszKernel_facts d hd s κ hs hsd hκ).2.2.1 (x - y),
    neg_sub]

omit [IsProbabilityMeasure ((volume : Measure (UnitAddTorus (Fin d))).withDensity
    fun x => ENNReal.ofReal (q x))] in
include hd hs hsd hκ hqm hq0 hqQ in
lemma torusG_integrable (y : UnitAddTorus (Fin d)) :
    Integrable (fun z => torusG d s κ c₀ z y) ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) := by
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  obtain ⟨hgm, hgi, -, -⟩ := RieszPoincare.Providers.TorusKernel.rieszKernel_facts d hd s κ hs hsd hκ
  rw [integrable_withDensity_ofReal _ hqm hq0]
  have hG : Integrable (fun z => RieszKernel d s κ 0 (z - y) + c₀)
      (volume : Measure (UnitAddTorus (Fin d))) :=
    (hgi.comp_sub_right y).add (integrable_const c₀)
  have hm : Measurable fun z => q z * torusG d s κ c₀ z y :=
    hqm.mul ((hgm.comp (f := fun z : UnitAddTorus (Fin d) => z - y)
      (measurable_id.sub_const y)).add_const c₀)
  refine (hG.norm.const_mul Q).mono hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have hQ : 0 ≤ Q := (hq0 z).trans (hqQ z)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq0 z),
    abs_of_nonneg (mul_nonneg hQ (norm_nonneg _))]
  exact mul_le_mul (hqQ z) (le_of_eq (Real.norm_eq_abs _).symm) (abs_nonneg _) hQ

omit [IsProbabilityMeasure ((volume : Measure (UnitAddTorus (Fin d))).withDensity
    fun x => ENNReal.ofReal (q x))] in
include hd hs hsd hκ hc₀ hqm hq0 hqQ in
lemma torusG_mass (y : UnitAddTorus (Fin d)) : ∫ z, torusG d s κ c₀ z y ∂((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) ≤ (Q * ∫ x, (RieszKernel d s κ 0 x + c₀) ∂(volume : Measure (UnitAddTorus (Fin d)))) := by
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  obtain ⟨hgm, hgi, -, -⟩ := RieszPoincare.Providers.TorusKernel.rieszKernel_facts d hd s κ hs hsd hκ
  rw [integral_withDensity_ofReal _ hqm hq0]
  have hG : Integrable (fun z => RieszKernel d s κ 0 (z - y) + c₀)
      (volume : Measure (UnitAddTorus (Fin d))) :=
    (hgi.comp_sub_right y).add (integrable_const c₀)
  have hint : Integrable (fun z => q z * torusG d s κ c₀ z y) (volume : Measure (UnitAddTorus (Fin d))) :=
    (integrable_withDensity_ofReal _ hqm hq0 _).1 (torusG_integrable d hd s κ hs hsd hκ c₀ q hqm hq0 Q hqQ y)
  calc ∫ z, q z * torusG d s κ c₀ z y ∂volume
      ≤ ∫ z, Q * (RieszKernel d s κ 0 (z - y) + c₀) ∂volume :=
        integral_mono hint (hG.const_mul Q) fun z =>
          mul_le_mul_of_nonneg_right (hqQ z) (hc₀ _)
    _ = (Q * ∫ x, (RieszKernel d s κ 0 x + c₀) ∂(volume : Measure (UnitAddTorus (Fin d)))) := by
        rw [integral_const_mul]
        congr 1
        exact integral_sub_right_eq_self (fun x => RieszKernel d s κ 0 x + c₀) y

include hd hs hsd hκ hc₀ hqm hq0 hqQ hM ha hc in
/-- **`eq:periodic-bulk-diagonal` on the torus** (L4475–L4477). -/
theorem torus_diagonal
    (hρm : Measurable fun X : Fin N → UnitAddTorus (Fin d) =>
      c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X)
    (hbm : Measurable (gibbsB (N := N) (torusG d s κ c₀) a (torusAdm d J K M N u)))
    (hρ0 : ∀ X : Fin N → UnitAddTorus (Fin d),
      0 ≤ c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X)
    (hb1 : ∀ p : (Fin N → UnitAddTorus (Fin d)) × UnitAddTorus (Fin d),
      gibbsB (torusG d s κ c₀) a (torusAdm d J K M N u) p ≤ 1)
    (hbal : ∀ i : Fin N, ∀ p,
      (fun X => c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X) (exch i p).1 *
        gibbsB (torusG d s κ c₀) a (torusAdm d J K M N u) (exch i p) =
      (fun X => c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X) p.1 *
        gibbsB (torusG d s κ c₀) a (torusAdm d J K M N u) p)
    (hz₀ : 0 < Real.exp (-a * N * (Q * ∫ x, (RieszKernel d s κ 0 x + c₀) ∂(volume : Measure (UnitAddTorus (Fin d))))) -
      ∑ j ∈ range (J + 1), (N : ℝ) / torusCap K M N u j * (Q * ((2 : ℝ) ^ j)⁻¹ ^ d))
    (hsmall : 4 * (a * (Q * ∫ x, (RieszKernel d s κ 0 x + c₀) ∂(volume : Measure (UnitAddTorus (Fin d)))) + ∑ j ∈ (range (J + 1)).filter (fun j => torusCap K M N u j ≤ N),
        Q * ((2 : ℝ) ^ j)⁻¹ ^ d) ≤
      Real.exp (-a * N * (Q * ∫ x, (RieszKernel d s κ 0 x + c₀) ∂(volume : Measure (UnitAddTorus (Fin d))))) -
        ∑ j ∈ range (J + 1), (N : ℝ) / torusCap K M N u j * (Q * ((2 : ℝ) ^ j)⁻¹ ^ d))
    (f : Lp ℝ 2 (Pstar ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) fun X : Fin N → UnitAddTorus (Fin d) =>
      c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X)) :
    (Real.exp (-a * N * (Q * ∫ x, (RieszKernel d s κ 0 x + c₀) ∂(volume : Measure (UnitAddTorus (Fin d))))) -
        ∑ j ∈ range (J + 1), (N : ℝ) / torusCap K M N u j * (Q * ((2 : ℝ) ^ j)⁻¹ ^ d)) / 2 *
      ⟪f, Tgen ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) (fun X : Fin N → UnitAddTorus (Fin d) =>
          c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X)
        (gibbsB (torusG d s κ c₀) a (torusAdm d J K M N u)) hρm hbm hρ0 hb1 hbal f⟫_ℝ ≤
      ∑ i, ‖Lop ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) (fun X : Fin N → UnitAddTorus (Fin d) =>
          c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X)
        (gibbsB (torusG d s κ c₀) a (torusAdm d J K M N u)) hρm hbm hρ0 hb1 hbal i f‖ ^ 2 := by
  have hQ : 0 ≤ Q := (hq0 0).trans (hqQ 0)
  exact occ_diagonal ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) (torusIdx d) (measurable_torusIdx d) J (torusCap K M N u)
    (fun j => lt_of_lt_of_le hM (le_max_left _ _)) (fun j => Q * ((2 : ℝ) ^ j)⁻¹ ^ d)
    (fun j κ' => sigma_torusIdx_le d q Q hQ hqQ j κ') (torusG d s κ c₀)
    (torusG_symm d hd s κ hs hsd hκ c₀) (fun x y => hc₀ _)
    (measurable_torusG d hd s κ hs hsd hκ c₀) (Q * ∫ x, (RieszKernel d s κ 0 x + c₀) ∂(volume : Measure (UnitAddTorus (Fin d))))
    (torusG_mass d hd s κ hs hsd hκ c₀ hc₀ q hqm hq0 Q hqQ)
    (torusG_integrable d hd s κ hs hsd hκ c₀ q hqm hq0 Q hqQ) a ha c hc hρm hbm hρ0 hb1 hbal
    hz₀ hsmall f

end RieszPoincare.Providers.PeriodicBulk
