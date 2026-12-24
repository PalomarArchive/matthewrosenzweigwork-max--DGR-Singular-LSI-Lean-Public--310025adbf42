module

public import RieszPoincare.Providers.SmoothCase.MiddleCore.Interfaces

@[expose] public section

set_option autoImplicit false

/-!
# The trace part of `eq:cov` for the localized family (source L1059–L1068)

* `lattice_tail_le` — `∑_{k ∈ F} |k|^{-(d+ξ)} ≤ C R^{-ξ}` for every finite set `F` of frequencies
  with `|k| ≥ R` (dyadic-free shell count over the integer boxes `[-n,n]^d`).
* `trace_le` — `∑_{v ∈ S} |v(x)|² ≤ C R^{-ξ} χ(x)` for every finite subfamily `S` of the
  localized family with radius `R` (`tr A ≤ C r^ξ K_j^{-ξ} χ`, first line of `eq:cov`, in the
  finite-subfamily form used by `eq:middle#test-derivative-costs`).
-/

open Finset Real

namespace RieszPoincare.Providers.SmoothCase.MidTestCost

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
  RieszPoincare.Providers.SmoothCase.MiddleCore RieszPoincare.Providers.TorusPair
  RieszPoincareDraft

variable {d : ℕ}

/-- 1D tail: `∑_{m < M, ρ ≤ m+1} (m+1)^{-1-ξ} ≤ (1 + ξ⁻¹) 2^ξ ρ^{-ξ}`. -/
lemma tail1D {ξ : ℝ} (hξ : 0 < ξ) {ρ : ℝ} (hρ : 0 < ρ) (M : ℕ) :
    ∑ m ∈ range M, (if ρ ≤ (m : ℝ) + 1 then ((m : ℝ) + 1) ^ (-1 - ξ) else 0) ≤
      (1 + ξ⁻¹) * 2 ^ ξ * ρ ^ (-ξ) := by
  have hterm0 : ∀ m : ℕ, 0 ≤ ((m : ℝ) + 1) ^ (-1 - ξ) := fun m =>
    Real.rpow_nonneg (by positivity) _
  have hξi : 0 ≤ ξ⁻¹ := (inv_pos.2 hξ).le
  have h2ρ : 2 ^ ξ * ρ ^ (-ξ) = (2 / ρ) ^ ξ := by
    rw [Real.div_rpow (by norm_num) hρ.le, Real.rpow_neg hρ.le, div_eq_mul_inv]
  rcases le_or_gt ρ 2 with h2 | h2
  · have h1 : ∑ m ∈ range M, (if ρ ≤ (m : ℝ) + 1 then ((m : ℝ) + 1) ^ (-1 - ξ) else 0) ≤
        ∑ m ∈ range M, ((m : ℝ) + 1) ^ (-1 - ξ) :=
      sum_le_sum fun m _ => by
        split_ifs
        · exact le_rfl
        · exact hterm0 m
    have h3 : (1 : ℝ) ≤ 2 ^ ξ * ρ ^ (-ξ) := by
      rw [h2ρ]
      exact Real.one_le_rpow ((one_le_div hρ).2 h2) hξ.le
    have := full_sum hξ M
    calc _ ≤ 1 + ξ⁻¹ := h1.trans this
      _ = (1 + ξ⁻¹) * 1 := by ring
      _ ≤ (1 + ξ⁻¹) * (2 ^ ξ * ρ ^ (-ξ)) := by gcongr
      _ = _ := by ring
  · set n : ℕ := ⌈ρ⌉₊ - 1 with hn
    have hceil : ρ ≤ (⌈ρ⌉₊ : ℝ) := Nat.le_ceil ρ
    have hc3 : 3 ≤ ⌈ρ⌉₊ := by
      have : (2 : ℝ) < ⌈ρ⌉₊ := lt_of_lt_of_le h2 hceil
      exact_mod_cast this
    have hn1 : 1 ≤ n := by omega
    have hnρ : ρ / 2 ≤ (n : ℝ) := by
      have : ((⌈ρ⌉₊ - 1 : ℕ) : ℝ) = (⌈ρ⌉₊ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hn, this]; linarith
    have hsub : (range M).filter (fun m : ℕ => ρ ≤ (m : ℝ) + 1) ⊆ Ico n M := by
      intro m hm
      rw [mem_filter, mem_range] at hm
      have hc : ⌈ρ⌉₊ ≤ m + 1 := Nat.ceil_le.2 (by exact_mod_cast hm.2)
      exact mem_Ico.2 ⟨by omega, hm.1⟩
    rw [← sum_filter]
    calc _ ≤ ∑ m ∈ Ico n M, ((m : ℝ) + 1) ^ (-1 - ξ) :=
          sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hterm0 m
      _ ≤ ξ⁻¹ * (n : ℝ) ^ (-ξ) := tail_sum hξ hn1 M
      _ ≤ ξ⁻¹ * (ρ / 2) ^ (-ξ) := by
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) hnρ (by linarith)) hξi
      _ = ξ⁻¹ * (2 ^ ξ * ρ ^ (-ξ)) := by
          rw [Real.div_rpow hρ.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp
      _ ≤ (1 + ξ⁻¹) * 2 ^ ξ * ρ ^ (-ξ) := by
          have : 0 ≤ 2 ^ ξ * ρ ^ (-ξ) := by positivity
          nlinarith

/-- Lattice tail: `∑_{k ∈ F} |k|^{-(d+ξ)} ≤ C R^{-ξ}` when every `k ∈ F` has `|k| ≥ R > 0`. -/
theorem lattice_tail_le (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ F : Finset (Fin d → ℤ),
      (∀ k ∈ F, R ≤ ‖freqVec k‖) → ∑ k ∈ F, rieszWeight d ξ k ≤ C * R ^ (-ξ) := by
  classical
  set A : ℝ := 2 * d * 3 ^ (d - 1) with hA
  have hA0 : 0 ≤ A := by positivity
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  refine ⟨A * ((1 + ξ⁻¹) * 2 ^ ξ * (√(d : ℝ)) ^ ξ), by positivity, fun R hR F hF => ?_⟩
  set f : (Fin d → ℤ) → ℝ := fun k => if R ≤ ‖freqVec k‖ then rieszWeight d ξ k else 0 with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => by
    simp only [f]
    split_ifs
    · exact rieszWeight_nonneg _ _
    · exact le_rfl
  have hFf : ∑ k ∈ F, rieszWeight d ξ k = ∑ k ∈ F, f k :=
    sum_congr rfl fun k hk => by simp [f, hF k hk]
  obtain ⟨M, hM⟩ : ∃ M : ℕ, F ⊆ intBox d M := by
    refine ⟨F.sup fun k => univ.sup fun j => (k j).natAbs, fun k hk => ?_⟩
    simp only [intBox, Fintype.mem_piFinset, Finset.mem_Icc]
    intro j
    have h1 : (k j).natAbs ≤ univ.sup fun j => (k j).natAbs :=
      Finset.le_sup (f := fun j => (k j).natAbs) (mem_univ j)
    have h2 : (univ.sup fun j => (k j).natAbs) ≤ F.sup fun k => univ.sup fun j => (k j).natAbs :=
      Finset.le_sup (f := fun k => univ.sup fun j => (k j).natAbs) hk
    have := h1.trans h2
    constructor <;> omega
  have hsum : ∑ k ∈ F, f k ≤ ∑ k ∈ intBox d M, f k :=
    sum_le_sum_of_subset_of_nonneg hM fun k _ _ => hf0 k
  rw [sum_eq_sum_range_sdiff (intBox d) intBox_mono f M] at hsum
  have hbox0 : ∑ k ∈ intBox d 0, f k = 0 := by
    have : intBox d 0 = {0} := by
      ext k; simp [intBox, funext_iff]
    have h0 : freqVec (0 : Fin d → ℤ) = 0 := by ext; simp [freqVec]
    simp [this, f, h0, not_le.2 hR]
  rw [hbox0, zero_add] at hsum
  set ρ : ℝ := R / √(d : ℝ) with hρ
  have hρ0 : 0 < ρ := div_pos hR hsd
  have hshell : ∀ m ∈ range M, ∑ k ∈ intBox d (m + 1) \ intBox d m, f k ≤
      A * (if ρ ≤ (m : ℝ) + 1 then ((m : ℝ) + 1) ^ (-1 - ξ) else 0) := by
    intro m _
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    by_cases hρm : ρ ≤ (m : ℝ) + 1
    · rw [if_pos hρm]
      have hterm : ∀ k ∈ intBox d (m + 1) \ intBox d m,
          f k ≤ ((m : ℝ) + 1) ^ (-((d : ℝ) + ξ)) := by
        intro k hk
        rw [Finset.mem_sdiff] at hk
        have hlow := le_norm_freqVec_of_not_mem hk.2
        simp only [f]
        split_ifs
        · exact Real.rpow_le_rpow_of_nonpos hm1 hlow (by linarith)
        · exact Real.rpow_nonneg hm1.le _
      calc _ ≤ ∑ _k ∈ intBox d (m + 1) \ intBox d m, ((m : ℝ) + 1) ^ (-((d : ℝ) + ξ)) :=
            sum_le_sum hterm
        _ = ((intBox d (m + 1) \ intBox d m).card : ℝ) * ((m : ℝ) + 1) ^ (-((d : ℝ) + ξ)) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (2 * d * (3 * ((m : ℝ) + 1)) ^ (d - 1)) * ((m : ℝ) + 1) ^ (-((d : ℝ) + ξ)) :=
            mul_le_mul_of_nonneg_right (card_intBox_sdiff m) (Real.rpow_nonneg hm1.le _)
        _ = A * ((m : ℝ) + 1) ^ (-1 - ξ) := by
            have hpow : ((m : ℝ) + 1) ^ (d - 1) * ((m : ℝ) + 1) ^ (-((d : ℝ) + ξ)) =
                ((m : ℝ) + 1) ^ (-1 - ξ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_add hm1, Nat.cast_sub hd]
              congr 1; push_cast; ring
            rw [hA, mul_pow, ← hpow]
            ring
    · rw [if_neg hρm, mul_zero]
      refine le_of_eq (sum_eq_zero fun k hk => ?_)
      rw [Finset.mem_sdiff] at hk
      have hup := norm_freqVec_le_of_mem hk.1
      push_cast at hup
      simp only [f]
      rw [if_neg]
      intro hRk
      apply hρm
      rw [hρ, div_le_iff₀ hsd]
      linarith
  have hρpow : ρ ^ (-ξ) = R ^ (-ξ) * (√(d : ℝ)) ^ ξ := by
    rw [hρ, Real.div_rpow hR.le hsd.le, Real.rpow_neg hsd.le, div_eq_mul_inv, inv_inv]
  calc ∑ k ∈ F, rieszWeight d ξ k = ∑ k ∈ F, f k := hFf
    _ ≤ _ := hsum
    _ ≤ ∑ m ∈ range M, A * (if ρ ≤ (m : ℝ) + 1 then ((m : ℝ) + 1) ^ (-1 - ξ) else 0) :=
        sum_le_sum hshell
    _ = A * ∑ m ∈ range M, (if ρ ≤ (m : ℝ) + 1 then ((m : ℝ) + 1) ^ (-1 - ξ) else 0) := by
        rw [mul_sum]
    _ ≤ A * ((1 + ξ⁻¹) * 2 ^ ξ * ρ ^ (-ξ)) := by
        gcongr; exact tail1D hξ hρ0 M
    _ = _ := by rw [hρpow]; ring

/-- `|v(x)|² ≤ χ(x) |k|^{-(d+ξ)}` for one member of the localized family. -/
lemma norm_locField_sq_le (j : ℕ) (c : UnitAddTorus (Fin d)) (ξ R : ℝ) (v : LocIdx d R)
    (x : UnitAddTorus (Fin d)) :
    ‖locField d j c ξ R v x‖ ^ 2 ≤ chiP d j c x * rieszWeight d ξ v.1.1 := by
  unfold locField chiP rieszWeight
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hP : ‖projPerp (freqVec v.1.1) (EuclideanSpace.single v.2.1 1)‖ ≤ 1 := by
    refine ((projPerp (freqVec v.1.1)).le_opNorm _).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one]
    exact norm_projPerp_le _
  have hP2 : ‖projPerp (freqVec v.1.1) (EuclideanSpace.single v.2.1 1)‖ ^ 2 ≤ 1 := by
    have := norm_nonneg (projPerp (freqVec v.1.1) (EuclideanSpace.single v.2.1 1))
    nlinarith
  set θ := 2 * π * inner ℝ (freqVec v.1.1) (torusRep d x)
  have hcs : ((if v.2.2 then Real.cos else Real.sin) θ) ^ 2 ≤ 1 := by
    split_ifs
    · exact Real.cos_sq_le_one θ
    · exact Real.sin_sq_le_one θ
  have hw : (‖freqVec v.1.1‖ ^ (-((d : ℝ) + ξ) / 2)) ^ 2 = ‖freqVec v.1.1‖ ^ (-((d : ℝ) + ξ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  rw [mul_pow, mul_pow, hw]
  have h1 : 0 ≤ profH d j c x ^ 2 * ‖freqVec v.1.1‖ ^ (-((d : ℝ) + ξ)) := by positivity
  have h2 : 0 ≤ ((if v.2.2 then Real.cos else Real.sin) θ) ^ 2 := sq_nonneg _
  calc profH d j c x ^ 2 * ‖freqVec v.1.1‖ ^ (-((d : ℝ) + ξ)) *
        ((if v.2.2 then Real.cos else Real.sin) θ) ^ 2 *
        ‖projPerp (freqVec v.1.1) (EuclideanSpace.single v.2.1 1)‖ ^ 2
      ≤ profH d j c x ^ 2 * ‖freqVec v.1.1‖ ^ (-((d : ℝ) + ξ)) * 1 * 1 := by gcongr
    _ = _ := by ring

/-- **Trace bound** (first line of `eq:cov`, finite subfamilies):
`∑_{v ∈ S} |v(x)|² ≤ C R^{-ξ} χ(x)`. -/
theorem trace_le (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (c : UnitAddTorus (Fin d)) (R : ℝ), 0 < R →
      ∀ (S : Finset (LocIdx d R)) (x : UnitAddTorus (Fin d)),
        ∑ v ∈ S, ‖locField d j c ξ R v x‖ ^ 2 ≤ C * R ^ (-ξ) * chiP d j c x := by
  classical
  obtain ⟨Ct, hCt, htail⟩ := lattice_tail_le hd hξ
  refine ⟨(2 * d) * Ct, by positivity, fun j c R hR S x => ?_⟩
  have hχ : 0 ≤ chiP d j c x := sq_nonneg _
  set T : Finset (LocIdx d R) := (S.image Prod.fst) ×ˢ (univ : Finset (Fin d × Bool))
  have hST : S ⊆ T := fun v hv => mem_product.2 ⟨mem_image_of_mem _ hv, mem_univ _⟩
  set F : Finset (Fin d → ℤ) := (S.image Prod.fst).map ⟨Subtype.val, Subtype.val_injective⟩
  have hF : ∀ k ∈ F, R ≤ ‖freqVec k‖ := by
    intro k hk
    obtain ⟨a, -, rfl⟩ := mem_map.1 hk
    exact a.2
  calc ∑ v ∈ S, ‖locField d j c ξ R v x‖ ^ 2
      ≤ ∑ v ∈ S, chiP d j c x * rieszWeight d ξ v.1.1 :=
        sum_le_sum fun v _ => norm_locField_sq_le j c ξ R v x
    _ ≤ ∑ v ∈ T, chiP d j c x * rieszWeight d ξ v.1.1 :=
        sum_le_sum_of_subset_of_nonneg hST fun v _ _ =>
          mul_nonneg hχ (rieszWeight_nonneg _ _)
    _ = ∑ a ∈ S.image Prod.fst, ∑ _b : Fin d × Bool, chiP d j c x * rieszWeight d ξ a.1 := by
        rw [sum_product]
    _ = (2 * d) * chiP d j c x * ∑ k ∈ F, rieszWeight d ξ k := by
        rw [sum_map]
        simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
          nsmul_eq_mul, Function.Embedding.coeFn_mk]
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        push_cast; ring
    _ ≤ (2 * d) * chiP d j c x * (Ct * R ^ (-ξ)) := by
        gcongr; exact htail R hR F hF
    _ = _ := by ring

/-- `(K_j / r)^{-ξ} ≤ r^ξ`. -/
lemma locRad_rpow_le (mexp j : ℕ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    locRad mexp j ^ (-ξ) ≤ (((2 : ℝ) ^ j)⁻¹) ^ ξ := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have hle : (2 : ℝ) ^ j ≤ locRad mexp j := by
    unfold locRad
    have : (1 : ℝ) ≤ (1 + (j : ℝ)) ^ mexp := one_le_pow₀ (by linarith [(j.cast_nonneg : (0:ℝ) ≤ j)])
    nlinarith
  calc locRad mexp j ^ (-ξ) ≤ ((2 : ℝ) ^ j) ^ (-ξ) :=
        Real.rpow_le_rpow_of_nonpos h2 hle (by linarith)
    _ = _ := by rw [Real.rpow_neg h2.le, Real.inv_rpow h2.le]

end RieszPoincare.Providers.SmoothCase.MidTestCost
