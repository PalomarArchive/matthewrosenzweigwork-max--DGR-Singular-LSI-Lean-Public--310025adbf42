import RieszPoincare.Providers.WholeMicro.Population

set_option autoImplicit false

/-!
# Permitted widths (`sec:Rlocal#micro-exterior-pair-oscillation`, L3247–L3252, L3268–L3269)

`widths : WidthsStep`.  Route (source L3247–L3252): on `F(r)` the population of `U_0` (half-side
`C_U ℓ/2`) and of `J_w` (half-side `≤ 2ℓ`) is `≤ C₁ m_ℓ` (`pop_le`).  A width `w` is excluded
only if some site `x` of `U_0` has a coordinate `|x_k − c_k| ∈ (w/2, w/2 + δ)`, i.e.
`w ∈ (2|x_k − c_k| − 2δ, 2|x_k − c_k|)`: each site and face removes an interval of length `2δ`,
`δ = c₀ ℓ/m_ℓ`, so at most `2 d C₁ m_ℓ δ = 2 d C₁ c₀ ℓ ≤ ℓ/2` is removed from `[3ℓ, 4ℓ]` for
`c₀ ≤ 1/(4 d C₁)`.  Compliance of the exterior labels on coarser levels is inherited from
`F(r)`.
-/

open MeasureTheory Real Set
open scoped ENNReal

namespace RieszPoincare.Providers.WholeMicro

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
  RieszPoincare.Providers.WholeRmeso

variable {d : ℕ}

lemma tileLevel_le {αm : ℝ} (hα0 : 0 ≤ αm) (hα1 : αm ≤ 1) (j : ℕ) : tileLevel αm j ≤ j := by
  have h1 : ((tileLevel αm j : ℕ) : ℝ) ≤ αm * j := Nat.floor_le (by positivity)
  have h2 : αm * (j : ℝ) ≤ j := by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  exact_mod_cast h1.trans h2

lemma side_le_ell {αm : ℝ} (hα0 : 0 ≤ αm) (hα1 : αm ≤ 1) (j : ℕ) : side j ≤ ell αm j :=
  side_anti (tileLevel_le hα0 hα1 j)

lemma ell_le_one (αm : ℝ) (j : ℕ) : ell αm j ≤ 1 := side_le_one _

lemma closedCube_mono (c : OneParticle d) {ρ ρ' : ℝ} (h : ρ ≤ ρ') :
    closedCube c ρ ⊆ closedCube c ρ' := fun x hx k => (hx k).trans h

/-- The excluded widths. -/
noncomputable def badWidths {N : ℕ} (c : OneParticle d) (ρU δ : ℝ) (X : ParticleConfig d N) :
    Set ℝ :=
  ⋃ i ∈ (by classical exact Finset.univ.filter fun i => ParticlePosition X i ∈ closedCube c ρU :
      Finset (Fin N)),
    ⋃ k : Fin d, Ioo (2 * |ParticlePosition X i k - c k| - 2 * δ) (2 * |ParticlePosition X i k - c k|)

lemma volume_badWidths_le {N : ℕ} (c : OneParticle d) (ρU : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (X : ParticleConfig d N) :
    volume (badWidths c ρU δ X) ≤ ENNReal.ofReal
      ((by classical exact (Finset.univ.filter fun i => ParticlePosition X i ∈ closedCube c ρU).card
        : ℕ) * (d * (2 * δ))) := by
  classical
  unfold badWidths
  refine (measure_biUnion_finset_le _ _).trans ?_
  have h1 : ∀ i ∈ Finset.univ.filter fun i => ParticlePosition X i ∈ closedCube c ρU,
      volume (⋃ k : Fin d, Ioo (2 * |ParticlePosition X i k - c k| - 2 * δ)
        (2 * |ParticlePosition X i k - c k|)) ≤ ENNReal.ofReal (d * (2 * δ)) := by
    intro i _
    refine (measure_iUnion_fintype_le _ _).trans ?_
    simp only [Real.volume_Ioo, sub_sub_cancel]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((Finset.univ.filter fun i =>
      ParticlePosition X i ∈ closedCube c ρU).card : ℝ)), ENNReal.ofReal_natCast]

/-- **`sec:Rlocal#micro-exterior-pair-oscillation`**, permitted widths (L3247–L3252). -/
theorem widths : WidthsStep := by
  classical
  intro d u K αm C_U M hu hK hα0 hα1 hCU
  set V₀ := C_U
  set CP := (2 * V₀ + 3) ^ d * 4 ^ u
  have hCP : 0 ≤ CP := by positivity
  set C₁ := CP * ((M : ℝ) + 1 + K) * (C_U / 2) ^ u with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set c₀ := 1 / (4 * d * C₁ + 1) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  have hc₀1 : 4 * d * C₁ * c₀ ≤ 1 := by
    rw [hc₀, mul_one_div, div_le_one (by positivity)]; linarith
  refine ⟨c₀, C₁, hc₀0, hC₁0, ?_⟩
  intro N j hj X hcomp c
  set ℓ := ell αm j
  have hℓ0 : 0 < ℓ := ell_pos αm j
  have hℓ1 : ℓ ≤ 1 := ell_le_one αm j
  have hjℓ : side j ≤ ℓ := side_le_ell hα0.le hα1.le j
  set mℓ := mEll N u ℓ
  have hmℓ : 1 ≤ mℓ := by
    simp only [mℓ, mEll]; have : 0 ≤ (N : ℝ) * ℓ ^ u := by positivity
    linarith
  set δ := c₀ * ℓ / mℓ
  have hδ0 : 0 ≤ δ := by positivity
  have hcomp' : ∀ j' < j, ∀ κ : Fin d → ℤ, (Finset.univ.filter fun m =>
      True ∧ dyadicIndex j' (ParticlePosition X m) = κ).card ≤ bulkCap K u M N j' := by
    intro j' hj' κ
    simpa [cellCount] using hcomp j' hj' κ
  have hV₀ : 1 ≤ V₀ := by simp only [V₀]; linarith
  have hu2 : (1 : ℝ) ≤ (C_U / 2) ^ u := Real.one_le_rpow (by linarith) hu
  -- population bound in the form `C₁ m_ℓ`
  have hpopC : ∀ v : ℝ, side j ≤ v → v ≤ C_U * ℓ / 2 →
      ((Finset.univ.filter fun m => ParticlePosition X m ∈ closedCube c v).card : ℝ) ≤
        C₁ * mℓ := by
    intro v hv1 hv2
    have hv0 : 0 < v := (side_pos j).trans_le hv1
    have hv3 : v ≤ V₀ := by
      have : C_U * ℓ / 2 ≤ C_U := by nlinarith
      linarith
    have h := pop_le (fun _ => True) hu hK hV₀ hj hcomp' c hv1 hv3
    have e : (Finset.univ.filter fun m => True ∧ ParticlePosition X m ∈ closedCube c v) =
        Finset.univ.filter fun m => ParticlePosition X m ∈ closedCube c v := by
      congr 1; ext m; simp
    rw [e] at h
    refine h.trans ?_
    have hvu : v ^ u ≤ (C_U / 2) ^ u * ℓ ^ u := by
      rw [← Real.mul_rpow (by positivity) hℓ0.le]
      exact Real.rpow_le_rpow hv0.le (by linarith) hu
    have hKN : 0 ≤ K * N := mul_nonneg hK (Nat.cast_nonneg _)
    have hNl : 0 ≤ (N : ℝ) * ℓ ^ u := by positivity
    have h1 : (M : ℝ) + 1 + K * N * v ^ u ≤ ((M : ℝ) + 1 + K) * (C_U / 2) ^ u * mℓ := by
      simp only [mℓ, mEll]
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      have a1 : K * N * v ^ u ≤ K * (C_U / 2) ^ u * (N * ℓ ^ u) := by
        calc K * N * v ^ u ≤ K * N * ((C_U / 2) ^ u * ℓ ^ u) :=
              mul_le_mul_of_nonneg_left hvu hKN
          _ = K * (C_U / 2) ^ u * (N * ℓ ^ u) := by ring
      have a2 : (M : ℝ) + 1 ≤ ((M : ℝ) + 1) * (C_U / 2) ^ u := by nlinarith
      have a3 : 0 ≤ ((M : ℝ) + 1) * (C_U / 2) ^ u * (N * ℓ ^ u) := by positivity
      have a4 : 0 ≤ K * (C_U / 2) ^ u := by positivity
      nlinarith
    calc CP * ((M : ℝ) + 1 + K * N * v ^ u) ≤ CP * (((M : ℝ) + 1 + K) * (C_U / 2) ^ u * mℓ) :=
          mul_le_mul_of_nonneg_left h1 hCP
      _ = C₁ * mℓ := by simp only [C₁]; ring
  -- the good widths contain `[3ℓ, 4ℓ] \ bad`
  have hsub : Icc (3 * ℓ) (4 * ℓ) \ badWidths c (C_U * ℓ / 2) δ X ⊆
      {w : ℝ | w ∈ Icc (3 * ℓ) (4 * ℓ) ∧ permitted K u M N j c (w / 2) (C_U * ℓ / 2)
        (c₀ * ℓ / mℓ) (C₁ * mℓ) X} := by
    rintro w ⟨hw, hbad⟩
    refine ⟨hw, ?_, ?_, ?_⟩
    · -- (i) mobile count
      have hw2 : w / 2 ≤ 2 * ℓ := by linarith [hw.2]
      have hmono : mobileSet c (w / 2) X ⊆
          Finset.univ.filter fun m => ParticlePosition X m ∈ closedCube c (2 * ℓ) := by
        intro m hm
        simp only [mobileSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        exact closedCube_mono c hw2 hm
      have hc := Finset.card_le_card hmono
      have hc' : ((mobileSet c (w / 2) X).card : ℝ) ≤
          ((Finset.univ.filter fun m => ParticlePosition X m ∈ closedCube c (2 * ℓ)).card : ℝ) := by
        exact_mod_cast hc
      exact hc'.trans (hpopC (2 * ℓ) (by linarith) (by nlinarith))
    · -- (ii) exterior sites of `U_0` keep distance `δ`
      intro i hext hU hopen
      apply hbad
      simp only [closedCube, Set.mem_setOf_eq, not_forall, not_le] at hext
      obtain ⟨k, hk⟩ := hext
      have hk2 := hopen k
      simp only [badWidths, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        exists_prop]
      refine ⟨i, hU, k, ?_, ?_⟩ <;> simp only at hk hk2 ⊢ <;> linarith
    · -- (iii) exterior compliance on coarser levels
      intro j' hj' κ
      refine le_trans (Finset.card_le_card fun m hm => ?_) (hcomp j' hj' κ)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      exact hm.2
  -- volume count
  set SU := Finset.univ.filter fun i => ParticlePosition X i ∈ closedCube c (C_U * ℓ / 2)
  have hSU : (SU.card : ℝ) ≤ C₁ * mℓ := hpopC _ (by nlinarith) le_rfl
  have hbadv := volume_badWidths_le c (C_U * ℓ / 2) hδ0 X
  have hbadle : (SU.card : ℝ) * (d * (2 * δ)) ≤ ℓ / 2 := by
    have e : (C₁ * mℓ) * (d * (2 * δ)) = 2 * d * C₁ * c₀ * ℓ := by
      simp only [δ]; field_simp
    have h1 : (SU.card : ℝ) * (d * (2 * δ)) ≤ (C₁ * mℓ) * (d * (2 * δ)) :=
      mul_le_mul_of_nonneg_right hSU (by positivity)
    rw [e] at h1
    have : 2 * d * C₁ * c₀ * ℓ ≤ ℓ / 2 := by nlinarith
    linarith
  calc ENNReal.ofReal (ℓ / 2) = ENNReal.ofReal ℓ - ENNReal.ofReal (ℓ / 2) := by
        rw [← ENNReal.ofReal_sub _ (by positivity)]; congr 1; ring
    _ ≤ volume (Icc (3 * ℓ) (4 * ℓ)) - volume (badWidths c (C_U * ℓ / 2) δ X) := by
        rw [Real.volume_Icc, show 4 * ℓ - 3 * ℓ = ℓ by ring]
        exact tsub_le_tsub_left (hbadv.trans (ENNReal.ofReal_le_ofReal hbadle)) _
    _ ≤ volume (Icc (3 * ℓ) (4 * ℓ) \ badWidths c (C_U * ℓ / 2) δ X) := le_measure_diff
    _ ≤ _ := measure_mono hsub

end RieszPoincare.Providers.WholeMicro
