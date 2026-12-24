module

public import RieszPoincare.Providers.SmoothCase.MicroLevel.ViolVolume

@[expose] public section

set_option autoImplicit false

/-!
# `eq:microsum#violation-probability` (L1496–L1506)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart).

> Write `A_T` for violation in some `r`-subcube of `T`. It is impossible if `n ≤ k(r)`.
> Otherwise `n/k(r) ≤ C(ℓ/r)^u`. The conditional density bound and the binomial estimate
> `C(n,k) ≤ (en/k)^k` give, for all large `N`, `P(A_T | data) ≤ C(ℓ/r)^d [C(r/ℓ)^{d-u}]^M`.

* `choose_mul_pow_le`: `C(n,m) t^m ≤ (eB)^M` when `n t ≤ B m`, `eB ≤ 1`, `M ≤ m`
  (`C(n,m) ≤ n^m/m!`, `m^m/m! ≤ e^m`);
* `exists_subcell_of_tileViol`: on the fibre, a violation of the tile forces `k(r) + 1` mobile
  labels in one `r`-subcube of the tile;
* `violationProb : ViolationProbStmt`.
-/

open MeasureTheory Finset Set Filter
open scoped ENNReal Topology

namespace RieszPoincare.Providers.SmoothCase.MicroLevel

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.PeriodicBulk
  RieszPoincare.Providers.PeriodicBulk.Assembly3 RieszPoincare.Providers.PeriodicBulk.Assembly4
  RieszPoincare.Providers.PeriodicBulk.Assembly5

variable {d N : ℕ}

/-- Binomial estimate (L1499–L1501). -/
lemma choose_mul_pow_le {n m M : ℕ} {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B) (hMm : M ≤ m)
    (hnt : (n : ℝ) * t ≤ B * m) (h1 : Real.exp 1 * B ≤ 1) :
    (n.choose m : ℝ) * t ^ m ≤ (Real.exp 1 * B) ^ M := by
  have hc : (n.choose m : ℝ) ≤ (n : ℝ) ^ m / (m.factorial : ℝ) := Nat.choose_le_pow_div m n
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hexp : (m : ℝ) ^ m / m.factorial ≤ Real.exp 1 ^ m := by
    have := Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m
    rwa [← Real.exp_nat_mul, mul_one]
  calc (n.choose m : ℝ) * t ^ m ≤ (n : ℝ) ^ m / m.factorial * t ^ m := by gcongr
    _ = ((n : ℝ) * t) ^ m / m.factorial := by rw [mul_pow]; ring
    _ ≤ (B * m) ^ m / m.factorial := by gcongr
    _ = B ^ m * ((m : ℝ) ^ m / m.factorial) := by rw [mul_pow]; ring
    _ ≤ B ^ m * Real.exp 1 ^ m := by gcongr
    _ = (Real.exp 1 * B) ^ m := by rw [mul_pow]; ring
    _ ≤ (Real.exp 1 * B) ^ M := pow_le_pow_of_le_one (by positivity) h1 hMm

lemma cellN_eq_of_torusIdx_eq {j : ℕ} {z z' : UnitAddTorus (Fin d)}
    (h : torusIdx d j z = torusIdx d j z') : cellN j z = cellN j z' := by
  funext a
  simp only [cellN]
  rw [show circIdx j (z a) = circIdx j (z' a) from congrFun h a]

/-- On the fibre, a violation of the tile forces `k(r) + 1` mobile labels in one `r`-subcube. -/
lemma exists_subcell_of_tileViol {K : ℝ} {M : ℕ} {u : ℝ} {j i : ℕ} {x : Fin d → Fin (2 ^ i)}
    {S : Finset (Fin N)} {X Y : Configuration d N} {ρ : ℝ} (hρ : ((2 : ℝ) ^ i)⁻¹ ≤ ρ)
    (hext : ∀ k ∉ S, ρ < ‖X k - cen i fun a => (x a : ℕ)‖)
    (h : tileViol K M N u j i x (blockMerge S X Y)) :
    ∃ y : Fin d → Fin (2 ^ j), torusCap K M N u j + 1 ≤
      (by classical exact (S.filter fun k => Y k ∈ {z : UnitAddTorus (Fin d) |
        cellN j z = (fun a => (y a : ℕ)) ∧ cellN i z = fun a => (x a : ℕ)}).card) := by
  classical
  obtain ⟨κ, hκ⟩ := h
  set F := univ.filter fun k => torusIdx d j (blockMerge S X Y k) = κ ∧
    cellN i (blockMerge S X Y k) = fun a => (x a : ℕ) with hF
  have hFc : torusCap K M N u j < F.card := by convert hκ using 2
  have hpos : 0 < F.card := lt_of_le_of_lt (Nat.zero_le _) hFc
  obtain ⟨k₀, hk₀⟩ := Finset.card_pos.1 hpos
  simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hk₀
  refine ⟨fun a => ⟨cellN j (blockMerge S X Y k₀) a, cellN_lt j _ a⟩, ?_⟩
  have hmemS : ∀ k ∈ F, k ∈ S := by
    intro k hk
    simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    by_contra hkS
    have h1 := norm_sub_cen_lt (fun a => (x a).2) hk.2
    rw [blockMerge_of_not_mem _ _ hkS] at h1
    linarith [hext k hkS]
  have hsub : F ⊆ S.filter fun k => Y k ∈ {z : UnitAddTorus (Fin d) |
      cellN j z = (fun a => ((⟨cellN j (blockMerge S X Y k₀) a, cellN_lt j _ a⟩ :
        Fin (2 ^ j)) : ℕ)) ∧ cellN i z = fun a => (x a : ℕ)} := by
    intro k hk
    have hkS := hmemS k hk
    simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rw [blockMerge_of_mem _ _ hkS] at hk
    simp only [Finset.mem_filter, mem_setOf_eq]
    refine ⟨hkS, ?_, hk.2⟩
    exact cellN_eq_of_torusIdx_eq (hk.1.trans hk₀.1.symm)
  have := Finset.card_le_card hsub
  convert (show torusCap K M N u j + 1 ≤ _ from (Nat.succ_le_of_lt hFc).trans this) using 2

/-- The volume of the violation event on the fibre (L1502–L1506). -/
lemma volume_violation_le {K : ℝ} {M : ℕ} {u : ℝ} {j i : ℕ} (x : Fin d → Fin (2 ^ i))
    {S : Finset (Fin N)} {X : Configuration d N} {w : ℝ} (hw : 0 ≤ w)
    (hρ : ((2 : ℝ) ^ i)⁻¹ ≤ w / 2)
    (hext : ∀ k ∉ S, w / 2 < ‖X k - cen i fun a => (x a : ℕ)‖) :
    volume (mobileEvent S (cen i fun a => (x a : ℕ)) (w / 2) ∩
        {Y | tileViol K M N u j i x (blockMerge S X Y)}) ≤
      ENNReal.ofReal ((S.card.choose (torusCap K M N u j + 1) : ℝ) *
        (w ^ d) ^ (S.card - (torusCap K M N u j + 1)) *
        ((((2 : ℝ) ^ j)⁻¹ ^ d) ^ (torusCap K M N u j + 1 - 1) * ((2 : ℝ) ^ i)⁻¹ ^ d)) := by
  classical
  set c := cen i fun a => (x a : ℕ) with hc
  set m := torusCap K M N u j + 1 with hm
  set Q : (Fin d → Fin (2 ^ j)) → Set (UnitAddTorus (Fin d)) := fun y =>
    {z | cellN j z = (fun a => (y a : ℕ)) ∧ cellN i z = fun a => (x a : ℕ)} with hQ
  set J : Set (UnitAddTorus (Fin d)) := {z | ‖z - c‖ ≤ w / 2} with hJ
  have hsub : mobileEvent S c (w / 2) ∩ {Y | tileViol K M N u j i x (blockMerge S X Y)} ⊆
      ⋃ y : Fin d → Fin (2 ^ j), {Y : Configuration d N | (∀ k ∈ S, Y k ∈ J) ∧
        m ≤ (S.filter fun k => Y k ∈ Q y).card} := by
    rintro Y ⟨hE, hA⟩
    obtain ⟨y, hy⟩ := exists_subcell_of_tileViol hρ hext hA
    refine Set.mem_iUnion.2 ⟨y, fun k hk => hE k hk, ?_⟩
    convert hy using 2
  have hvJ : volume J ≤ ENNReal.ofReal (w ^ d) := by
    have := volume_normBall_closed_le c (ρ := w / 2) (by positivity)
    rwa [show 2 * (w / 2) = w by ring] at this
  calc volume (mobileEvent S c (w / 2) ∩ {Y | tileViol K M N u j i x (blockMerge S X Y)})
      ≤ volume (⋃ y : Fin d → Fin (2 ^ j), {Y : Configuration d N | (∀ k ∈ S, Y k ∈ J) ∧
          m ≤ (S.filter fun k => Y k ∈ Q y).card}) := measure_mono hsub
    _ ≤ ∑ y : Fin d → Fin (2 ^ j), volume {Y : Configuration d N | (∀ k ∈ S, Y k ∈ J) ∧
          m ≤ (S.filter fun k => Y k ∈ Q y).card} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ y : Fin d → Fin (2 ^ j), (S.card.choose m : ℝ≥0∞) *
          (volume (Q y) ^ m * ENNReal.ofReal (w ^ d) ^ (S.card - m)) := by
        refine Finset.sum_le_sum fun y _ => ?_
        refine le_trans (le_of_eq ?_) ((volume_many_le S m (Q y) J).trans ?_)
        · congr 1
          ext Y
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by convert h2⟩
        · gcongr
    _ = (S.card.choose m : ℝ≥0∞) * ENNReal.ofReal (w ^ d) ^ (S.card - m) *
          ∑ y : Fin d → Fin (2 ^ j), volume (Q y) ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
    _ ≤ (S.card.choose m : ℝ≥0∞) * ENNReal.ofReal (w ^ d) ^ (S.card - m) *
          ENNReal.ofReal ((((2 : ℝ) ^ j)⁻¹ ^ d) ^ (m - 1) * ((2 : ℝ) ^ i)⁻¹ ^ d) := by
        gcongr
        exact sum_subcell_pow_le j i _ (by omega)
    _ = _ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]

/-- A bounded density integrates to at most `bound × volume`. -/
lemma setIntegral_le_of_bound {s : Set (Configuration d N)} (hs : MeasurableSet s)
    {ψ : Configuration d N → ℝ} (hψm : Measurable ψ) (hψ0 : ∀ Y, 0 ≤ ψ Y) {L V : ℝ}
    (hL : 0 ≤ L) (hb : ∀ Y ∈ s, ψ Y ≤ L) (hvol : volume s ≤ ENNReal.ofReal V) (hV : 0 ≤ V) :
    ∫ Y in s, ψ Y ≤ L * V := by
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  have hint : IntegrableOn ψ s := by
    refine Measure.integrableOn_of_bounded (M := L) (measure_ne_top _ _)
      hψm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hs] with Y hY
    rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 Y)]; exact hb Y hY
  calc ∫ Y in s, ψ Y ≤ ∫ _ in s, L := setIntegral_mono_on hint
        (integrableOn_const (measure_ne_top _ _)) hs hb
    _ = volume.real s * L := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ V * L := by
        gcongr
        exact ENNReal.toReal_le_of_le_ofReal hV hvol
    _ = L * V := mul_comm _ _

/-- The final arithmetic of the conditional probability (L1499–L1503). -/
lemma viol_final_arith {C₂ Z w r ℓ ch P : ℝ} {n m d : ℕ} (hw : 0 < w) (hr : 0 < r)
    (hℓ : 0 < ℓ) (hZ : 0 ≤ Z) (hC₂ : 0 ≤ C₂) (hP : 0 ≤ P) (hm : 1 ≤ m)
    (hbin : ch * ((r / w) ^ d) ^ m ≤ P) (hchz : n < m → ch = 0) :
    C₂ * Z / (w ^ d) ^ n * (ch * (w ^ d) ^ (n - m) * ((r ^ d) ^ (m - 1) * ℓ ^ d)) ≤
      C₂ * Z * ((ℓ / r) ^ d * P) := by
  by_cases hnm : m ≤ n
  · have e1 : (w ^ d) ^ n = (w ^ d) ^ (n - m) * (w ^ d) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hnm]
    have e2 : (r ^ d) ^ m = (r ^ d) ^ (m - 1) * r ^ d := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    have key : C₂ * Z / (w ^ d) ^ n * (ch * (w ^ d) ^ (n - m) * ((r ^ d) ^ (m - 1) * ℓ ^ d)) =
        C₂ * Z * ((ℓ / r) ^ d * (ch * ((r / w) ^ d) ^ m)) := by
      rw [e1, div_pow, div_pow, div_pow, e2]
      field_simp
    rw [key]
    gcongr
  · have := hchz (by omega)
    rw [this]
    simp only [zero_mul, mul_zero]
    positivity

end RieszPoincare.Providers.SmoothCase.MicroLevel
