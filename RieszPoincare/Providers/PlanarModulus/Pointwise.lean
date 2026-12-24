module

public import RieszPoincare.Providers.PlanarModulus.Interaction

@[expose] public section

/-!
# `th:planar#modulus-interaction`, configuration form (App. B.4, L5380–L5422)

`modulus_interaction`: given the structural data `d, s, a, B, q₋, q₊, ω`, there are `r₀`, `K₀`
(with `m₀ ≤ 1`) and `C` such that for every `q` with `q₋ ≤ q ≤ q₊` and modulus `ω` of `1/q`,
every `N`, `J ≥ 2`, `η > 0`, `0 ≤ β ≤ B` and every collision-free configuration,

  `q₊⁻¹ J^{1-η} (n_* - η⁻¹)_+ - C N ≤ ∑_i q(x_i)⁻¹ (∂_{t_i} W_i - W_i β ∂_{t_i} H_N)`.

Parameter order as in the source (graph NOTE): `c` (kernel) first, then `K₀ = B c s (2/q₋+2) q₊/2`,
then `r₀` with `2 K₀ ∫ h_{r₀} ≤ 1` (`eq:rough-h-small`), then `C = 2/q₋ + B (4/q₋) max(C_loc, C_far(r₀))`.
-/

set_option autoImplicit false

open Finset MeasureTheory Set Filter
open RieszPoincare.Providers.Planar
open RieszPoincareDraft (torusProj)

namespace RieszPoincare.Providers.PlanarModulus

variable {d : ℕ}

/-- Merge of the two pair sums. -/
lemma merge_pair_sums {N : ℕ} (K₀ β : ℝ) (F G : Fin N → Fin N → ℝ) :
    K₀ / N * (∑ x, ∑ y, if x < y then F x y + F y x else 0) -
        β * ((N : ℝ)⁻¹ * ∑ x, ∑ y, if x < y then G x y else 0) =
      (N : ℝ)⁻¹ * ∑ x, ∑ y, if x < y then K₀ * (F x y + F y x) - β * G x y else 0 := by
  have h : ∀ x y : Fin N, (if x < y then K₀ * (F x y + F y x) - β * G x y else 0) =
      K₀ * (if x < y then F x y + F y x else 0) - β * (if x < y then G x y else 0) := by
    intro x y; split_ifs <;> ring
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- **`th:planar#modulus-interaction`**. -/
theorem modulus_interaction (hd : 2 ≤ d) {s a : ℝ} (hs : 0 < s) (hs1 : s < 1) (ha : 0 < a)
    (k : Fin d) {w : ℝ → ℝ} (hw0 : ∀ r, 0 ≤ w r) (hwm : MonotoneOn w (Ici 0))
    (hwi : IntegrableOn (fun r => w r * r ^ (-1 - s)) (Ioc 0 1))
    {B qlo qhi : ℝ} (hqlo : 0 < qlo) (hqlohi : qlo ≤ qhi) (hB : 0 ≤ B) :
    ∃ r₀ K₀ C : ℝ, 0 < r₀ ∧ 0 ≤ K₀ ∧ Integrable (hMaj s w r₀) ∧
      mZero s w r₀ K₀ ≤ 1 ∧ 0 ≤ C ∧
      ∀ (q : UnitAddTorus (Fin d) → ℝ), (∀ x, qlo ≤ q x ∧ q x ≤ qhi) →
      (∀ x y : EuclideanSpace ℝ (Fin d),
        |1 / q (torusProj d x) - 1 / q (torusProj d y)| ≤ w ‖x - y‖) →
      ∀ (N J : ℕ) [NeZero J], 2 ≤ J → ∀ η : ℝ, 0 < η → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ X : Configuration d N, (∀ x y, x ≠ y → X x ≠ X y) →
        (J : ℝ) ^ (1 - η) / qhi * max ((PlanarMain.binMax J k X : ℝ) - 1 / η) 0 - C * N ≤
          ∑ i, (modDW J (η * Real.log J) (phiDer s w r₀ K₀) k X i -
            modW J (η * Real.log J) (PhiFun s w r₀ K₀) k X i * β *
              partialEnergy (RieszKernel d s a 0) X i k) / q (X i) := by
  have hsd : s < (d : ℝ) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨c, hc, C1, hC1, hnear⟩ := kDer_near hd hs hsd ha k
  set K₀ : ℝ := B * c * s * (2 / qlo + 2) * qhi / 2 with hK₀def
  have hqhi : 0 < qhi := hqlo.trans_le hqlohi
  have hK₀ : 0 ≤ K₀ := by positivity
  obtain ⟨r₀, hr₀, hr₀4, hint, hsmall⟩ :=
    rough_h_small hs hs1 hw0 hwm hwi (ε := 1 / (2 * K₀ + 1)) (by positivity)
  have hm : mZero s w r₀ K₀ ≤ 1 := by
    refine m0_le_one hs hw0 hwm hint hK₀ ?_
    have h1 : K₀ * (2 * ∫ v, hMaj s w r₀ v) ≤ K₀ * (2 * (1 / (2 * K₀ + 1))) :=
      mul_le_mul_of_nonneg_left (by linarith) hK₀
    have h2 : K₀ * (2 * (1 / (2 * K₀ + 1))) ≤ 1 := by
      rw [show K₀ * (2 * (1 / (2 * K₀ + 1))) = 2 * K₀ / (2 * K₀ + 1) by ring,
        div_le_one (by positivity)]
      linarith
    linarith
  have hm0 : 0 ≤ mZero s w r₀ K₀ := mZero_nonneg hs hw0 hwm (r₀ := r₀) hK₀
  obtain ⟨C2, hC2, hfar⟩ := kDer_far (a := a) hsd k hr₀
  set M : ℝ := max C1 C2
  set C : ℝ := 2 / qlo + B * (4 / qlo) * M with hCdef
  have hM : 0 ≤ M := le_max_of_le_left hC1
  have hC : 0 ≤ C := by positivity
  refine ⟨r₀, K₀, C, hr₀, hK₀, hint, hm, hC, ?_⟩
  intro q hq hmod N J _ hJ η hη β hβ hβB X hcf
  set lam : ℝ := η * Real.log J with hlamdef
  have hlam : 0 ≤ lam := by
    have : (1 : ℝ) < J := by exact_mod_cast hJ
    exact mul_nonneg hη.le (Real.log_pos this).le
  set Φ := PhiFun s w r₀ K₀
  set φ := phiDer s w r₀ K₀
  have hΦper : Function.Periodic Φ 1 := Phi_periodic hs hw0 hwm hint
  have hΦ0 : Φ 0 = 0 := Phi_zero
  have hΦinc : ∀ x y : ℝ, x ≤ y → -(y - x) ≤ Φ y - Φ x := fun x y hxy =>
    Phi_sub_ge hs hw0 hwm hint hK₀ hm hxy
  have hΦb : ∀ x, |Φ x| ≤ 1 := abs_Phi_le_one hs hw0 hwm hint hK₀ hm
  set Wv : Fin N → ℝ := fun i => modW J lam Φ k X i with hWv
  set V : Fin N → ℝ := fun i => Wv i / q (X i) with hV
  have hWb : ∀ i, |Wv i| ≤ 2 := fun i => abs_modW_le J lam k hΦb X i
  have hVb : ∀ i, |V i| ≤ 2 / qlo := by
    intro i
    have hQ := hq (X i)
    have hQ0 : 0 < q (X i) := hqlo.trans_le hQ.1
    simp only [hV, abs_div, abs_of_pos hQ0]
    calc |Wv i| / q (X i) ≤ 2 / q (X i) := div_le_div_of_nonneg_right (hWb i) hQ0.le
      _ ≤ 2 / qlo := div_le_div_of_nonneg_left (by norm_num) hqlo hQ.1
  -- Step 1: split the integrand
  have e1 : ∑ i, (modDW J lam φ k X i - modW J lam Φ k X i * β *
        partialEnergy (RieszKernel d s a 0) X i k) / q (X i) =
      ∑ i, modDW J lam φ k X i / q (X i) -
        β * ∑ i, V i * partialEnergy (RieszKernel d s a 0) X i k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hV, hWv]
    ring
  -- Step 2: the drift as a pair sum
  have e2 := sum_mul_partialEnergy (a := a) hsd X hcf k V
  -- Step 3: `eq:extra`
  have hextra := rough_extra J k hJ hη q hqlo hq (hCirc s w r₀) φ hm0 hm (fun u => rfl) X
  -- Step 4: ordered pairs to unordered pairs
  set F : Fin N → Fin N → ℝ := fun x y => hCirc s w r₀ (coordT k X x - coordT k X y) / q (X x)
  have e4 := sum_erase_eq_sum_lt F
  -- Step 5: pair bound
  set G : Fin N → Fin N → ℝ := fun x y => (V x - V y) * kDer d s a k (minImage (X x - X y))
  have hpair : ∀ x y : Fin N, x < y →
      -(B * (4 / qlo) * M) ≤ K₀ * (F x y + F y x) - β * G x y := by
    intro x y hxy
    have hne : x ≠ y := hxy.ne
    set u := minImage (X x - X y) with hu
    set z := u k
    set R := ‖u‖
    have hR : 0 < R := norm_pos_iff.2 (minImage_ne_zero (sub_ne_zero.2 (hcf x y hne)))
    have hzR : |z| ≤ R := norm_minImage_component_le _ k
    have hFxy : F x y = hMaj s w r₀ |z| / q (X x) := by
      simp only [F, hCirc, norm_coordT_sub k X x y]; rfl
    have hFyx : F y x = hMaj s w r₀ |z| / q (X y) := by
      simp only [F, hCirc, norm_coordT_sub' k X x y]; rfl
    have hmodxy : |1 / q (X x) - 1 / q (X y)| ≤ w R := modulus_minImage q w hmod X x y
    have hrank1 : 0 ≤ z → -2 * z / qlo - 2 * w R ≤ V x - V y := by
      intro hz
      have hr := modW_rank J lam k hlam hΦper hΦ0 hΦinc X y x
      rw [fract_coordT_sub_of_nonneg k X x y hz] at hr
      exact vel_diff_lower hqlo (hq (X y)).1 (hq (X x)).1 hz hr (hWb y) hmodxy
    have hrank2 : z < 0 → -2 * (-z) / qlo - 2 * w R ≤ V y - V x := by
      intro hz
      have hr := modW_rank J lam k hlam hΦper hΦ0 hΦinc X x y
      rw [fract_coordT_sub_of_neg k X x y hz] at hr
      exact vel_diff_lower hqlo (hq (X x)).1 (hq (X y)).1 (by linarith) hr (hWb x)
        (by rw [abs_sub_comm]; exact hmodxy)
    have hHψ : 0 < |z| → R ≤ r₀ → R ^ (-s) + w R * R ^ (-s - 1) ≤ hMaj s w r₀ |z| :=
      fun hz hRr => psiMod_le_hMaj hs hw0 hwm hz hzR hRr
    have hn : R ≤ r₀ → |kDer d s a k u + c * s * R ^ (-s - 2) * z| ≤ C1 := fun hRr =>
      hnear u hR (by linarith)
    have hf : r₀ < R → |kDer d s a k u| ≤ C2 := fun hRr =>
      hfar u (fun m => abs_minImage_le _ m) hRr.le
    have hpb := pair_bound hs hc hβ hβB hqlo (le_of_eq hK₀def.symm) hC1 hC2 (hq (X x))
      (hq (X y)) (hVb x) (hVb y) hR hzR (hw0 R) hrank1 hrank2
      (hMaj_nonneg hs hw0 hwm r₀ |z|) hHψ hn hf
    rw [hFxy, hFyx]
    simp only [G]
    linarith
  -- Step 6: sum the pair bounds
  have hsum : -((N : ℝ) * N * (B * (4 / qlo) * M)) ≤
      ∑ x, ∑ y, if x < y then K₀ * (F x y + F y x) - β * G x y else 0 := by
    have hpt : ∀ x y : Fin N, -(B * (4 / qlo) * M) ≤
        if x < y then K₀ * (F x y + F y x) - β * G x y else 0 := by
      intro x y
      split_ifs with hxy
      · exact hpair x y hxy
      · have : 0 ≤ B * (4 / qlo) * M := by positivity
        linarith
    calc -((N : ℝ) * N * (B * (4 / qlo) * M)) = ∑ _x : Fin N, ∑ _y : Fin N, -(B * (4 / qlo) * M) := by
          simp; ring
      _ ≤ _ := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
  -- combine
  have hNN : (N : ℝ)⁻¹ * ((N : ℝ) * N * (B * (4 / qlo) * M)) = N * (B * (4 / qlo) * M) := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0; simp
    · have : (N : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      field_simp
  have hNinv : 0 ≤ (N : ℝ)⁻¹ := by positivity
  have hmerge := merge_pair_sums K₀ β F G
  rw [e1, e2]
  rw [e4] at hextra
  have hfinal : (N : ℝ)⁻¹ * -((N : ℝ) * N * (B * (4 / qlo) * M)) ≤
      (N : ℝ)⁻¹ * ∑ x, ∑ y, if x < y then K₀ * (F x y + F y x) - β * G x y else 0 :=
    mul_le_mul_of_nonneg_left hsum hNinv
  rw [mul_neg, hNN] at hfinal
  have hCN : C * N = 2 * N / qlo + N * (B * (4 / qlo) * M) := by
    rw [hCdef]; ring
  have e5 : K₀ / ↑N * ∑ x, ∑ y, (if x < y then F x y + F y x else 0) =
      K₀ / ↑N * ∑ i, ∑ j ∈ univ.erase i, hCirc s w r₀ (coordT k X i - coordT k X j) / q (X i) := by
    rw [e4]
  linarith

end RieszPoincare.Providers.PlanarModulus
