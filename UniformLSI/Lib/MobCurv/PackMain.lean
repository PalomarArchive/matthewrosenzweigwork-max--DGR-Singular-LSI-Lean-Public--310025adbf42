module

public import Mathlib
public import UniformLSI.Lib.MobCurv.PackR
public import UniformLSI.Lib.MobCurv.PackClaim

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Matrix

namespace UniformLSI.Lib.MobCurv

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.Mobile UniformLSI.Lib.CondPI
  UniformLSI.Lib.Kernel

noncomputable section

theorem pairGain_symm {d m : ℕ} (b : Torus d → ℝ) (L α cg : ℝ) (ε : ℝ≥0) (X : Config d m)
    (i j : Fin m) : pairGain d m b L α cg ε X i j = pairGain d m b L α cg ε X j i := by
  unfold pairGain
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [td_swap X i j, aW_symm b (mcScale k) L X i j, add_comm (aW b (mcScale k) L X j i (X i))]

theorem nW_le_shell {d m : ℕ} {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) (hCb : 1 ≤ Cb)
    {ℓ L δ : ℝ} (hL : 1 ≤ L) (hℓ : 0 < ℓ) (hδ : 0 < δ) (hℓδ : ℓ ≤ 4 * δ) (X : Config d m)
    (i j : Fin m) :
    nW b ℓ L X i j (X i) ≤ 1 + 2 ^ (((d : ℝ) + 1) / 2) *
      ∑ k ∈ Finset.univ.erase i,
        ((1 + torusDist (X i - X k) / (4 * L * Real.sqrt Cb * δ)) ^ (d + 1))⁻¹ := by
  unfold nW
  have h1 : ∑ k ∈ (Finset.univ.erase i).erase j, chiW d b ℓ L (X i - X k) ≤
      ∑ k ∈ (Finset.univ.erase i).erase j, 2 ^ (((d : ℝ) + 1) / 2) *
        ((1 + torusDist (X i - X k) / (4 * L * Real.sqrt Cb * δ)) ^ (d + 1))⁻¹ :=
    Finset.sum_le_sum fun k _ => chiW_le_shell hb hCb hL hℓ hδ hℓδ _
  have hsC0 : 0 < Real.sqrt Cb := Real.sqrt_pos.2 (by linarith)
  have h2 : ∑ k ∈ (Finset.univ.erase i).erase j, 2 ^ (((d : ℝ) + 1) / 2) *
        ((1 + torusDist (X i - X k) / (4 * L * Real.sqrt Cb * δ)) ^ (d + 1))⁻¹ ≤
      ∑ k ∈ Finset.univ.erase i, 2 ^ (((d : ℝ) + 1) / 2) *
        ((1 + torusDist (X i - X k) / (4 * L * Real.sqrt Cb * δ)) ^ (d + 1))⁻¹ := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun k _ _ => ?_
    have := div_nonneg (torusDist_nonneg (X i - X k)) (by positivity : 0 ≤ 4 * L * Real.sqrt Cb * δ)
    positivity
  rw [Finset.mul_sum]
  linarith


theorem E_bound {EA R E S CL : ℝ} (hEA : 0 ≤ EA) (hR : 0 ≤ R) (hE : E = EA + R) (hS : 0 ≤ S)
    (hCL : 0 ≤ CL) (hcs : EA ^ 2 ≤ S * (CL * E)) : E ≤ 4 * CL * S + 2 * R := by
  by_cases h : E ≤ 2 * R
  · have : 0 ≤ 4 * CL * S := by positivity
    linarith
  · have h2 : 2 * R < E := not_le.1 h
    have hEpos : 0 < E := by linarith
    have hEA2 : E / 2 ≤ EA := by linarith
    have h3 : (E / 2) ^ 2 ≤ EA ^ 2 := pow_le_pow_left₀ (by linarith) hEA2 2
    have h4 : E ^ 2 / 4 ≤ S * (CL * E) := by nlinarith
    have h5 : E ≤ 4 * CL * S := by
      by_contra hc
      have : 4 * CL * S < E := not_le.1 hc
      have : S * (CL * E) * 4 < E * E := by nlinarith [mul_pos hEpos hEpos]
      nlinarith
    linarith [mul_nonneg hR hR]

theorem pack_main (d : ℕ) (hd : 3 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {b : Torus d → ℝ}
    {Cb : ℝ} (hb : ChartQuad d b Cb) (hCb : 1 ≤ Cb) {L : ℝ} (hL : 1 ≤ L) {cg : ℝ} (hcg : 0 < cg) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ (m : ℕ), 2 ≤ m → ∀ (ε : ℝ≥0), 0 < (ε : ℝ) → ∀ X : Config d m,
      (m : ℝ) ^ (α / (d : ℝ)) * ∑ i, (max (mcNear X i) (Real.sqrt ε)) ^ (-((d : ℝ) - α)) ≤
        Cp * (∑ p ∈ pairs m, pairGain d m b L α cg ε X p.1 p.2 + (m : ℝ) ^ 2 +
          ∑ p ∈ pairs m, hk d (ε : ℝ) (X p.1 - X p.2)) := by
  classical
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hτ1 : (1 : ℝ) ≤ (d : ℝ) - α := by linarith
  obtain ⟨CR, hCR, hRb⟩ := R_bound d hd hα0 hα1
  obtain ⟨Cs, hCs, hshell⟩ := claim_shell d hτ1
  set Λ : ℝ := 4 * L * Real.sqrt Cb with hΛ
  have hsC : 1 ≤ Real.sqrt Cb := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hCb
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ]; nlinarith [mul_le_mul hL hsC zero_le_one (by linarith : (0 : ℝ) ≤ L)]
  set c1 : ℝ := cg * 2 ^ (α - 1) with hc1
  have hc1p : 0 < c1 := by positivity
  set CL : ℝ := 1 + 2 ^ (((d : ℝ) + 1) / 2) * (Cs * Λ ^ (d + 1)) with hCL
  have hCL1 : 1 ≤ CL := by
    have : 0 ≤ 2 ^ (((d : ℝ) + 1) / 2) * (Cs * Λ ^ (d + 1)) := by positivity
    linarith
  refine ⟨max (8 * CL / c1) (2 * CR), le_trans (by positivity) (le_max_left _ _), ?_⟩
  intro m hm ε hε X
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hh : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  set δ : Fin m → ℝ := mcNear X with hδdef
  set h : ℝ := Real.sqrt ε with hhdef
  set bm : ℝ := min (1 / 4) ((m : ℝ) ^ (-(1 / (d : ℝ)))) with hbm
  have hbm0 : 0 < bm := lt_min (by norm_num) (Real.rpow_pos_of_pos hm0 _)
  set τ : ℝ := (d : ℝ) - α with hτdef
  set θ : ℝ := (m : ℝ) ^ (α / (d : ℝ)) with hθdef
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hm0 _
  choose j hj1 hj2 using fun i => exists_near X hm i
  set A : Finset (Fin m) := Finset.univ.filter (fun i => h ≤ δ i ∧ δ i ≤ bm / 4) with hA
  set Ac : Finset (Fin m) := Finset.univ.filter (fun i => ¬ (h ≤ δ i ∧ δ i ≤ bm / 4)) with hAc
  have hδsep : ∀ k k' : Fin m, k ≠ k' → δ k ≤ torusDist (X k - X k') :=
    fun k k' hkk => mcNear_le X (Ne.symm hkk)
  have hAh : ∀ i ∈ A, h ≤ δ i := fun i hi => by
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi.1
  have hApos : ∀ i ∈ A, 0 < δ i := fun i hi => lt_of_lt_of_le hh (hAh i hi)
  -- scales
  have hscale : ∀ i ∈ A, ∃ k : ℕ, 2 * δ i ≤ mcScale k ∧ mcScale k < 4 * δ i ∧ mcScaleOn d m ε k := by
    intro i hi
    have hi' : h ≤ δ i ∧ δ i ≤ bm / 4 := by
      simpa only [hA, Finset.mem_filter, Finset.mem_univ, true_and] using hi
    have hb4 : bm ≤ 1 / 4 := min_le_left _ _
    obtain ⟨k, hk1, hk2⟩ := exists_scale (hApos i hi) (by linarith [hi'.2])
    refine ⟨k, hk1, hk2, ?_, ?_⟩
    · linarith [hi'.1, hApos i hi]
    · exact le_min (by linarith [hb4, hi'.2]) (by linarith [min_le_right (1 / 4 : ℝ) ((m : ℝ) ^ (-(1 / (d : ℝ)))), hi'.2])
  choose! kk hkk1 hkk2 hkkon using hscale
  set n : Fin m → ℝ := fun i => nW b (mcScale (kk i)) L X i (j i) (X i) with hn
  have hn1 : ∀ i, 1 ≤ n i := fun i => nW_ge_one hb _ _ _ _ _ _
  -- the sums
  set Eset : ℝ := ∑ i, (max (δ i) h) ^ (-τ) with hEset
  set EA : ℝ := ∑ i ∈ A, δ i ^ (-τ) with hEA
  set Rs : ℝ := ∑ i ∈ Ac, (max (δ i) h) ^ (-τ) with hRs
  have hrho : ∀ i, 0 ≤ (max (δ i) h) ^ (-τ) := fun i => Real.rpow_nonneg (le_trans hh.le (le_max_right _ _)) _
  have hEsplit : Eset = EA + Rs := by
    rw [hEset, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => h ≤ δ i ∧ δ i ≤ bm / 4)]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [max_eq_left ((hAh i hi))]
  have hEA0 : 0 ≤ EA := Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hApos i hi).le _
  have hRs0 : 0 ≤ Rs := Finset.sum_nonneg fun i _ => hrho i
  have hE0 : 0 ≤ Eset := by rw [hEsplit]; linarith
  -- claim: `∑_{A} δ^{-τ} n ≤ CL * Eset`
  have hclaim := hshell m X δ A h Λ hh hΛ1 hδsep hAh
  have hGle : ∑ i ∈ A, δ i ^ (-τ) * n i ≤ CL * Eset := by
    have hterm : ∀ i ∈ A, δ i ^ (-τ) * n i ≤ δ i ^ (-τ) + 2 ^ (((d : ℝ) + 1) / 2) *
        (δ i ^ (-τ) * ∑ k ∈ Finset.univ.erase i, shellF d X δ Λ i k) := by
      intro i hi
      have hpos := hApos i hi
      have hnle := nW_le_shell hb hCb hL (mcScale_pos (kk i)) hpos (hkk2 i hi).le X i (j i)
      have : n i ≤ 1 + 2 ^ (((d : ℝ) + 1) / 2) * ∑ k ∈ Finset.univ.erase i, shellF d X δ Λ i k := hnle
      have h0 : 0 ≤ δ i ^ (-τ) := Real.rpow_nonneg hpos.le _
      calc δ i ^ (-τ) * n i ≤ δ i ^ (-τ) * (1 + 2 ^ (((d : ℝ) + 1) / 2) *
            ∑ k ∈ Finset.univ.erase i, shellF d X δ Λ i k) := mul_le_mul_of_nonneg_left this h0
        _ = _ := by ring
    have h1 := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have hEAle : EA ≤ Eset := by
      rw [hEsplit]; linarith
    have h2 : 2 ^ (((d : ℝ) + 1) / 2) * ∑ i ∈ A, δ i ^ (-τ) * ∑ k ∈ Finset.univ.erase i, shellF d X δ Λ i k ≤
        2 ^ (((d : ℝ) + 1) / 2) * (Cs * Λ ^ (d + 1) * Eset) :=
      mul_le_mul_of_nonneg_left hclaim (by positivity)
    have h3 : CL * Eset = Eset + 2 ^ (((d : ℝ) + 1) / 2) * (Cs * Λ ^ (d + 1) * Eset) := by
      rw [hCL]; ring
    linarith
  -- Cauchy-Schwarz
  set S : ℝ := ∑ i ∈ A, δ i ^ (-τ) / n i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i hi =>
    div_nonneg (Real.rpow_nonneg (hApos i hi).le _) (by linarith [hn1 i])
  have hcs : EA ^ 2 ≤ S * (CL * Eset) := by
    by_cases hAe : A = ∅
    · rw [hEA, hAe]; simp only [Finset.sum_empty]; norm_num
      positivity
    · have hgpos : ∀ i ∈ A, 0 < δ i ^ (-τ) * n i := fun i hi =>
        mul_pos (Real.rpow_pos_of_pos (hApos i hi) _) (by linarith [hn1 i])
      have hsed := Finset.sq_sum_div_le_sum_sq_div A (fun i => δ i ^ (-τ)) hgpos
      have hG : 0 < ∑ i ∈ A, δ i ^ (-τ) * n i :=
        Finset.sum_pos hgpos (Finset.nonempty_iff_ne_empty.2 hAe)
      have hSeq : ∑ i ∈ A, (δ i ^ (-τ)) ^ 2 / (δ i ^ (-τ) * n i) = S := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have : 0 < δ i ^ (-τ) := Real.rpow_pos_of_pos (hApos i hi) _
        have : 0 < n i := by linarith [hn1 i]
        field_simp
      rw [hSeq, div_le_iff₀ hG] at hsed
      calc EA ^ 2 ≤ S * ∑ i ∈ A, δ i ^ (-τ) * n i := hsed
        _ ≤ S * (CL * Eset) := mul_le_mul_of_nonneg_left hGle hS0
  have hEb := E_bound hEA0 hRs0 hEsplit hS0 (by linarith) hcs
  -- gain
  have hgain : ∀ i ∈ A, c1 * (θ * (δ i ^ (-τ) / n i)) ≤ pairGain d m b L α cg ε X i (j i) := by
    intro i hi
    have := pairGain_ge (L := L) hb hα0 hcg ε hε X i (j i) (hApos i hi) (hj2 i).symm (hAh i hi) (kk i)
      (hkk1 i hi) (hkk2 i hi) (hkkon i hi)
    refine le_trans (le_of_eq ?_) this
    simp only [hn, hc1, hθdef, hτdef]
    ring
  have hGsum : c1 * (θ * S) ≤ ∑ i ∈ A, pairGain d m b L α cg ε X i (j i) := by
    rw [hS, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum hgain
  have hGnn : ∀ i k, 0 ≤ pairGain d m b L α cg ε X i k := fun i k => pairGain_nonneg hb hcg.le ε X i k
  have hGord := sum_ordered_le (fun i k => pairGain d m b L α cg ε X i k)
    (fun i k => pairGain_symm b L α cg ε X i k) hGnn j hj1
  have hGA : ∑ i ∈ A, pairGain d m b L α cg ε X i (j i) ≤ ∑ i, pairGain d m b L α cg ε X i (j i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hGnn _ _
  -- remainder
  have hRb' := hRb m hm ε hε X
  set PG : ℝ := ∑ p ∈ pairs m, pairGain d m b L α cg ε X p.1 p.2 with hPG
  set PH : ℝ := ∑ p ∈ pairs m, hk d (ε : ℝ) (X p.1 - X p.2) with hPH
  have hPG0 : 0 ≤ PG := Finset.sum_nonneg fun p _ => hGnn _ _
  have hPH0 : 0 ≤ PH := Finset.sum_nonneg fun p _ => (hk_pos hε _).le
  -- final
  have hfin : θ * Eset ≤ 4 * CL * (θ * S) + 2 * (θ * Rs) := by
    have := mul_le_mul_of_nonneg_left hEb hθ0.le
    linarith
  have hθS : θ * S ≤ 2 * PG / c1 := by
    rw [le_div_iff₀ hc1p]
    have : c1 * (θ * S) ≤ 2 * PG := by
      have := hGsum.trans (hGA.trans hGord)
      simpa [hPG] using this
    linarith
  have hθR : θ * Rs ≤ CR * ((m : ℝ) ^ 2 + PH) := hRb'
  have hCLc : 0 ≤ 4 * CL := by linarith
  have h1 : 4 * CL * (θ * S) ≤ 4 * CL * (2 * PG / c1) := mul_le_mul_of_nonneg_left hθS hCLc
  have hmax1 : 8 * CL / c1 ≤ max (8 * CL / c1) (2 * CR) := le_max_left _ _
  have hmax2 : 2 * CR ≤ max (8 * CL / c1) (2 * CR) := le_max_right _ _
  have e1 : 4 * CL * (2 * PG / c1) = (8 * CL / c1) * PG := by field_simp; ring
  have e2 : (8 * CL / c1) * PG ≤ max (8 * CL / c1) (2 * CR) * PG := mul_le_mul_of_nonneg_right hmax1 hPG0
  have e3 : 2 * (CR * ((m : ℝ) ^ 2 + PH)) ≤ max (8 * CL / c1) (2 * CR) * ((m : ℝ) ^ 2 + PH) := by
    have : 0 ≤ (m : ℝ) ^ 2 + PH := by positivity
    calc 2 * (CR * ((m : ℝ) ^ 2 + PH)) = (2 * CR) * ((m : ℝ) ^ 2 + PH) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmax2 this
  calc θ * Eset ≤ 4 * CL * (θ * S) + 2 * (θ * Rs) := hfin
    _ ≤ (8 * CL / c1) * PG + 2 * (CR * ((m : ℝ) ^ 2 + PH)) := by
        have := mul_le_mul_of_nonneg_left hθR (by norm_num : (0 : ℝ) ≤ 2)
        linarith
    _ ≤ max (8 * CL / c1) (2 * CR) * PG + max (8 * CL / c1) (2 * CR) * ((m : ℝ) ^ 2 + PH) := by linarith
    _ = _ := by ring

end
end UniformLSI.Lib.MobCurv
