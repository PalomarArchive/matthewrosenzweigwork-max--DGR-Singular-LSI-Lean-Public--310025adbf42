module

public import Mathlib
public import UniformLSI.Lib.Cluster.Main
public import UniformLSI.Lib.Cluster.Cylinder
public import UniformLSI.Lib.Seeds.Profile
public import UniformLSI.Lib.Core.GibbsClosable
public import UniformLSI.Lib.SelSeeds.Meas
public import UniformLSI.Lib.Replace.Main

/-!
# Coulomb core closure: the exponential moment of the large-row count

`M₀ = #{j : t_j^{(k-1)} > T₀}` is dominated, off collisions, by the large-cluster count with
`K = k + 1` of the bare rows `δ^{-(d-2)}` (profile comparison of the short kernel), so
`prop:large-cluster-moments` with the cylinder bounds gives `P(e^{M₀}) ≤ C` uniformly.
Namespace `UniformLSI.Lib.CoulombCore`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace UniformLSI.Lib.CoulombCore

open UniformLSI UniformLSI.Lib.Seeds UniformLSI.Lib.Cluster UniformLSI.Lib.PosSplit
  UniformLSI.Lib.ReplGap

variable {d N : ℕ}

/-- Off collisions, the `(k-1)`-deleted row is dominated by the bare row with the `k` nearest
labels (`j` included) removed. -/
theorem rowTail_le_rowSum {G : Torus d → ℝ} (hG0 : ∀ x, 0 ≤ G x) {Cp s : ℝ}
    (hGp : ∀ x, x ≠ 0 → G x ≤ Cp * torusDist x ^ (-s)) {lam : ℝ} (hlam : 0 ≤ lam) {k : ℕ}
    (hk : 1 ≤ k) {X : Config d N} (hX : ∀ i j, i ≠ j → X i ≠ X j) (j : Fin N) :
    rowTail G lam (k - 1) Finset.univ X j ≤ lam * Cp * rowSum s (k + 1) X j := by
  classical
  set σ := Tuple.sort (fun l => torusDist (X j - X l)) with hσ
  have hN : 0 < N := Fin.pos j
  have hσ0 : σ ⟨0, hN⟩ = j := by
    have h := sortedDist_zero X j hN
    unfold sortedDist at h
    have h' : X j - X (σ ⟨0, hN⟩) = 0 := (torusDist_eq_zero_iff _).1 h
    by_contra hne
    exact hX _ _ hne (sub_eq_zero.1 h').symm
  set A := (Finset.univ.filter fun n : Fin N => (n : ℕ) < k).map σ.toEmbedding with hA
  have hjA : j ∈ A := Finset.mem_map.2 ⟨⟨0, hN⟩, by simp; omega, hσ0⟩
  have hAc : A.card ≤ k := by
    rw [Finset.card_map]
    refine (Finset.card_le_card_of_injOn (fun n : Fin N => (n : ℕ)) (t := Finset.range k)
      (by intro n hn; simpa using hn) Fin.val_injective.injOn).trans (by simp)
  have hT : A.erase j ⊆ Finset.univ.erase j :=
    Finset.erase_subset_erase j (Finset.subset_univ A)
  have hTc : (A.erase j).card ≤ k - 1 := by
    rw [Finset.card_erase_of_mem hjA]; omega
  have h1 := rowAfter_le_sum_sdiff (k - 1) (Finset.univ.erase j)
    (fun l => lam * G (X j - X l)) (fun l => mul_nonneg hlam (hG0 _)) (A.erase j) hT hTc
  have hset : Finset.univ.erase j \ A.erase j = Finset.univ \ A := by
    ext l
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    constructor
    · rintro ⟨h1, h2⟩ hl
      exact h2 ⟨h1, hl⟩
    · intro h
      exact ⟨fun e => h (e ▸ hjA), fun h' => h h'.2⟩
  have hmap : Finset.univ \ A =
      (Finset.univ.filter fun n : Fin N => k ≤ (n : ℕ)).map σ.toEmbedding := by
    ext l
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_filter, Equiv.toEmbedding_apply, hA]
    constructor
    · intro hl
      refine ⟨σ.symm l, ?_, by simp⟩
      by_contra hlt
      push Not at hlt
      exact hl ⟨σ.symm l, hlt, by simp⟩
    · rintro ⟨n, hn, rfl⟩ ⟨m, hm, hmn⟩
      have := σ.injective hmn
      subst this
      omega
  have hsum : ∑ l ∈ Finset.univ \ A, torusDist (X j - X l) ^ (-s) = rowSum s (k + 1) X j := by
    rw [hmap, Finset.sum_map]
    unfold rowSum
    simp only [Nat.add_sub_cancel]
    rfl
  calc rowTail G lam (k - 1) Finset.univ X j
      ≤ ∑ l ∈ Finset.univ.erase j \ A.erase j, lam * G (X j - X l) := h1
    _ = ∑ l ∈ Finset.univ \ A, lam * G (X j - X l) := by rw [hset]
    _ ≤ ∑ l ∈ Finset.univ \ A, lam * (Cp * torusDist (X j - X l) ^ (-s)) := by
        refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (hGp _ ?_) hlam
        have hlj : l ≠ j := fun e => (Finset.mem_sdiff.1 hl).2 (e ▸ hjA)
        exact sub_ne_zero.2 (hX j l (Ne.symm hlj))
    _ = lam * Cp * rowSum s (k + 1) X j := by
        rw [← hsum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring

/-- `M₀ ≤ M_{T'}` (the large-cluster count with `K = k + 1`) off collisions, `T₀ = C_p T'/2`. -/
theorem bigRows_le_clusterCount {G : Torus d → ℝ} (hG0 : ∀ x, 0 ≤ G x) {Cp s : ℝ} (hCp : 0 < Cp)
    (hGp : ∀ x, x ≠ 0 → G x ≤ Cp * torusDist x ^ (-s)) {β : ℝ} (hβ : 0 ≤ β) {k : ℕ}
    (hk : 1 ≤ k) (T' : ℝ) {X : Config d N} (hX : ∀ i j, i ≠ j → X i ≠ X j) :
    bigRows G (β / N) k (Cp * T' / 2) X ≤ clusterCount s β T' (k + 1) X := by
  have hlam : 0 ≤ β / N := div_nonneg hβ (Nat.cast_nonneg _)
  unfold bigRows clusterCount
  refine Finset.card_le_card fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  have h := rowTail_le_rowSum hG0 hGp hlam hk hX j
  have : Cp * (T' / 2) < Cp * (β / N * rowSum s (k + 1) X j) := by
    calc Cp * (T' / 2) = Cp * T' / 2 := by ring
      _ < rowTail G (β / N) (k - 1) Finset.univ X j := hj
      _ ≤ β / N * Cp * rowSum s (k + 1) X j := h
      _ = Cp * (β / N * rowSum s (k + 1) X j) := by ring
  exact lt_of_mul_lt_mul_left this hCp.le

/-- The profile bound of the short kernel by the bare power. -/
theorem short_le_bare (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (p : ℕ) (hp : 1 < p) {R : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1 / 16) :
    ∃ Cp M : ℝ, 0 < Cp ∧ ∀ ε : ℝ≥0, (ε : ℝ) ≤ R ^ 2 →
      (∀ x : Torus d, x ≠ 0 →
        shortKernel d ((d : ℝ) - 2) a p R ε x ≤ Cp * torusDist x ^ (-((d : ℝ) - 2))) ∧
      ∫ x, shortKernel d ((d : ℝ) - 2) a p R ε x ∂torusHaar d ≤ M := by
  obtain ⟨c, Cp, M, K, hc, hcC, -, hprof⟩ := hs_profile d hd a ha p hp hR hR1
  have hCp : 0 < Cp := hc.trans_le hcC
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨Cp, M, hCp, fun ε hεR => ⟨fun x hx => ?_, (hprof ε hεR).2.1⟩⟩
  have hup := ((hprof ε hεR).1 x (Or.inr hx)).2
  have hx0 := torusDist_pos hx
  have hle : (torusDist x ^ 2 + (ε : ℝ)) ^ (-(((d : ℝ) - 2) / 2)) ≤
      (torusDist x ^ 2) ^ (-(((d : ℝ) - 2) / 2)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by simp) (by linarith)
  have he : (torusDist x ^ 2) ^ (-(((d : ℝ) - 2) / 2)) = torusDist x ^ (-((d : ℝ) - 2)) := by
    rw [← Real.rpow_natCast (torusDist x) 2, ← Real.rpow_mul hx0.le]
    congr 1
    push_cast
    ring
  rw [he] at hle
  exact hup.trans (mul_le_mul_of_nonneg_left hle hCp.le)

/-- **Exponential moment of `M₀`** (`prop:large-cluster-moments` with `K = k + 1` and the
cylinder bounds). -/
theorem exp_moment (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (p : ℕ) (hp : 1 < p) {R : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1 / 16) (B Q : ℝ) (k : ℕ) (hk : 1 ≤ k) (hdk : d ≤ 2 * k + 2) :
    ∃ T₀ CM : ℝ, 0 ≤ T₀ ∧ 1 ≤ CM ∧
      ∀ (N : ℕ) (β : ℝ), 0 ≤ β → β ≤ B → ∀ ε : ℝ≥0, (ε : ℝ) ≤ R ^ 2 →
      ∀ q : Fin N → Torus d → ℝ, (∀ i, Measurable (q i)) →
      (∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x ∧ q i x ≤ Q) →
      (∀ i, ∫ x, q i x ∂torusHaar d = 1) →
      ∀ [IsProbabilityMeasure (repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β q)],
        ∫ X, Real.exp (bigRows (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) k T₀ X : ℝ)
          ∂repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β q ≤ CM := by
  obtain ⟨Cp, Mp, hCp, hbare⟩ := short_le_bare d hd a ha p hp hR hR1
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set s : ℝ := (d : ℝ) - 2 with hsdef
  have hs : 0 < s := by linarith
  have hsd : s < d := by linarith
  have hKd : 1 ≤ ((d : ℝ) / s - 1) * (((k + 1 : ℕ) : ℝ) - 1) := by
    rw [div_sub_one hs.ne', show (d : ℝ) - s = 2 by ring]
    push_cast
    rw [show (k : ℝ) + 1 - 1 = k by ring, div_mul_eq_mul_div, le_div_iff₀ hs]
    have : (d : ℝ) ≤ 2 * k + 2 := by exact_mod_cast hdk
    linarith
  obtain ⟨T'₀, C, hmom⟩ := large_cluster_moments d s hs hsd (k + 1) (by omega) hKd
    (Q * Real.exp (B * Q * Mp)) B 1
  set T' := max T'₀ 0 with hT'
  refine ⟨Cp * T' / 2, max C 1, by positivity, le_max_right _ _, ?_⟩
  intro N β hβ hβB ε hεR q hqm hqb hq1 _
  obtain ⟨hSm, hS0, -, hSi, -⟩ := Replace.short_facts d hd ha hp hR ε
  have hMB := cylinder_bounds _ hSm hS0 hSi Mp (hbare ε hεR).2 β B hβ hβB q hqm Q hqb hq1
  have hl := hmom T' (le_max_left _ _) N β hβ hβB _ hMB
  have hnull : configHaar d N (collisionSet d N) = 0 := Core.configHaar_collisionSet (by omega)
  have hac : repLaw (shortKernel d s a p R ε) β q ≪ configHaar d N := by
    unfold ReplGap.repLaw
    exact withDensity_absolutelyContinuous _ _
  have h0 : ∀ᵐ X ∂configHaar d N, X ∉ collisionSet d N :=
    ae_iff.2 (by simpa only [not_not, Set.ofPred_mem_eq] using hnull)
  have hae : ∀ᵐ X ∂repLaw (shortKernel d s a p R ε) β q,
      (bigRows (shortKernel d s a p R ε) (β / N) k (Cp * T' / 2) X : ℝ) ≤
        (clusterCount s β T' (k + 1) X : ℝ) := by
    filter_upwards [hac.ae_le h0] with X hX
    exact Nat.cast_le.2 (bigRows_le_clusterCount hS0 hCp (hbare ε hεR).1 hβ hk T'
      (fun i j hij heq => hX ⟨i, j, hij, heq⟩))
  have hexpm : AEStronglyMeasurable (fun X => Real.exp
      (bigRows (shortKernel d s a p R ε) (β / N) k (Cp * T' / 2) X : ℝ))
      (repLaw (shortKernel d s a p R ε) β q) :=
    (SelSeeds.measurable_bigRows hSm _ _ _).exp.aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun X => (Real.exp_pos _).le)
    hexpm]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc ∫⁻ X, ENNReal.ofReal (Real.exp
        (bigRows (shortKernel d s a p R ε) (β / N) k (Cp * T' / 2) X : ℝ))
        ∂repLaw (shortKernel d s a p R ε) β q
      ≤ ∫⁻ X, ENNReal.ofReal (Real.exp (1 * (clusterCount s β T' (k + 1) X : ℝ)))
          ∂repLaw (shortKernel d s a p R ε) β q :=
        lintegral_mono_ae (hae.mono fun X hX =>
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by rw [one_mul]; exact hX)))
    _ ≤ ENNReal.ofReal C := hl
    _ ≤ ENNReal.ofReal (max C 1) := ENNReal.ofReal_le_ofReal (le_max_left _ _)

end UniformLSI.Lib.CoulombCore

end
