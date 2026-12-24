module

public import Mathlib
public import UniformLSI.Lib.Sparse.Main
public import UniformLSI.Lib.Seeds.Mark
public import UniformLSI.Lib.SelSeeds.Meas
public import UniformLSI.Lib.ReplGap.SeqOp
public import UniformLSI.Lib.Replace.Main

/-!
# Coulomb core closure: the jump split and the exchanged endpoint

For the replacement form `J[t] = ∑_i ∬ t_i(X) |f(X) - f(X^{i→z})|² dν_i(z) dP(X)`:

* `jump_split`: `J[t] ≤ H J[1] + 2 P(f² ∑_i t_i 1{t_i>H}) + 2 ∑_i P(t_i 1{t_i>H} K_i f²)`;
* `integral_mul_siteOp`: the one-site exchange `P(h K_i F) = P((K_i h) F)`;
* `siteOp_high_le`: at the exchanged endpoint, with `t_i` the `k`-deleted row,
  `ν_i(t_i 1{t_i>H}) ≤ 2 q₊ e^{β q₊ ∫g} e^{-H} λ M m_i` (mark geometry, `U_i ≥ t_i`);
* `exchange_le`: the sum over `i`, bounded by `e^{-H} P(M₀ f²)`.

Namespace `UniformLSI.Lib.CoulombCore`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace UniformLSI.Lib.CoulombCore

open UniformLSI UniformLSI.Lib.ReplGap UniformLSI.Lib.Seeds

variable {d N : ℕ} {g : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ} {qp : ℝ}

theorem mul_exp_neg_le {H t : ℝ} (hH : 1 ≤ H) (ht : H ≤ t) :
    t * Real.exp (-t) ≤ H * Real.exp (-H) := by
  have hx : 0 ≤ t - H := by linarith
  have h1 := Real.add_one_le_exp (t - H)
  have e : Real.exp (-H) = Real.exp (-t) * Real.exp (t - H) := by
    rw [← Real.exp_add]; ring_nf
  have hpos := Real.exp_pos (-t)
  have h2 : t ≤ H * Real.exp (t - H) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ H),
      mul_nonneg (by linarith : (0 : ℝ) ≤ H - 1) hx]
  rw [e]
  calc t * Real.exp (-t) = Real.exp (-t) * t := mul_comm _ _
    _ ≤ Real.exp (-t) * (H * Real.exp (t - H)) := mul_le_mul_of_nonneg_left h2 hpos.le
    _ = H * (Real.exp (-t) * Real.exp (t - H)) := by ring

theorem siteOp_mul_inv (i : Fin N) (h k : Config d N → ℝ)
    (hk : ∀ X z, k (Function.update X i z) = k X) (X : Config d N) :
    siteOp g β q i (fun Z => h Z * k Z) X = siteOp g β q i h X * k X := by
  unfold siteOp
  have e : (fun z => siteWeight g β q X i z * (h (Function.update X i z) *
      k (Function.update X i z))) =
      fun z => siteWeight g β q X i z * h (Function.update X i z) * k X := by
    funext z; rw [hk]; ring
  rw [e, integral_mul_const]
  ring

theorem bm_siteOp (hs : Std g β q qp) (i : Fin N) {h : Config d N → ℝ} (hh : BM h) :
    BM (siteOp g β q i h) :=
  bm_foldOp hs [i] hh

/-- The one-site exchange `P(h K_i F) = P((K_i h) F)`. -/
theorem integral_mul_siteOp (hs : Std g β q qp) (i : Fin N) {h F : Config d N → ℝ}
    (hh : BM h) (hF : BM F) :
    ∫ X, h X * siteOp g β q i F X ∂repLaw g β q =
      ∫ X, siteOp g β q i h X * F X ∂repLaw g β q := by
  have h1 := integral_siteOp hs i (hh.mul (bm_siteOp hs i hF))
  have h2 := integral_siteOp hs i ((bm_siteOp hs i hh).mul hF)
  rw [← h1, ← h2]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  have e1 := siteOp_mul_inv (g := g) (β := β) (q := q) i h (siteOp g β q i F)
    (fun X z => Replace.siteOp_update_self i F X z) X
  have e2 := siteOp_mul_inv (g := g) (β := β) (q := q) i F (siteOp g β q i h)
    (fun X z => Replace.siteOp_update_self i h X z) X
  have e3 : (fun Z => siteOp g β q i h Z * F Z) = fun Z => F Z * siteOp g β q i h Z :=
    funext fun Z => mul_comm _ _
  rw [e1, e3, e2, mul_comm]

/-- `t_i ≤ ∑_{j ≠ i} λ g(x_i - x_j)`. -/
theorem rowTail_le_sum {lam : ℝ} (hlam : 0 ≤ lam) (hg0 : ∀ x, 0 ≤ g x) (k : ℕ)
    (X : Config d N) (i : Fin N) :
    rowTail g lam k Finset.univ X i ≤ ∑ j ∈ Finset.univ.erase i, lam * g (X i - X j) := by
  have h := rowAfter_le_sum_sdiff k (Finset.univ.erase i) (fun j => lam * g (X i - X j))
    (fun j => mul_nonneg hlam (hg0 _)) ∅ (Finset.empty_subset _) (by simp)
  rw [Finset.sdiff_empty] at h
  exact h

theorem rowTail_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (hg0 : ∀ x, 0 ≤ g x) (k : ℕ)
    (X : Config d N) (i : Fin N) : 0 ≤ rowTail g lam k Finset.univ X i :=
  rowAfter_nonneg k _ _ fun _ => mul_nonneg hlam (hg0 _)

/-- The high part `t_i 1{t_i > H}` is bounded and measurable. -/
theorem bm_high (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) {CG : ℝ} (hgb : ∀ x, g x ≤ CG)
    {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) (H : ℝ) (i : Fin N) :
    BM (fun X : Config d N => if H < rowTail g lam k Finset.univ X i
      then rowTail g lam k Finset.univ X i else 0) := by
  have hm := SelSeeds.measurable_rowTail hgm lam k Finset.univ i (N := N)
  refine ⟨Measurable.ite (measurableSet_lt measurable_const hm) hm measurable_const,
    ∑ _j : Fin N, lam * CG, fun X => ?_⟩
  have h0 := rowTail_nonneg hlam hg0 k X i
  have h1 := rowTail_le_sum hlam hg0 k X i
  have h2 : ∑ j ∈ Finset.univ.erase i, lam * g (X i - X j) ≤ ∑ j : Fin N, lam * g (X i - X j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun _ _ _ => mul_nonneg hlam (hg0 _)
  have h3 : ∑ j : Fin N, lam * g (X i - X j) ≤ ∑ _j : Fin N, lam * CG :=
    Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (hgb _) hlam
  dsimp only
  split_ifs
  · rw [abs_of_nonneg h0]; linarith
  · rw [abs_zero]; linarith

/-- The row `t_i` is bounded and measurable. -/
theorem bm_rowTail (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) {CG : ℝ} (hgb : ∀ x, g x ≤ CG)
    {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) (i : Fin N) :
    BM (fun X : Config d N => rowTail g lam k Finset.univ X i) := by
  obtain ⟨hm, C, hC⟩ := bm_high hgm hg0 hgb hlam k (-1) i
  refine ⟨SelSeeds.measurable_rowTail hgm lam k Finset.univ i, C, fun X => ?_⟩
  have h0 := rowTail_nonneg hlam hg0 k X i
  have := hC X
  simp only [show -1 < rowTail g lam k Finset.univ X i by linarith, ↓reduceIte] at this
  exact this

/-- The weight `(1 + t_i) 1{t_i > H}` is bounded and measurable. -/
theorem bm_high1 (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) {CG : ℝ} (hgb : ∀ x, g x ≤ CG)
    {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) (H : ℝ) (i : Fin N) :
    BM (fun X : Config d N => if H < rowTail g lam k Finset.univ X i
      then 1 + rowTail g lam k Finset.univ X i else 0) := by
  obtain ⟨hm, C, hC⟩ := bm_rowTail hgm hg0 hgb hlam k i (N := N)
  refine ⟨Measurable.ite (measurableSet_lt measurable_const hm) (measurable_const.add hm)
    measurable_const, 1 + C, fun X => ?_⟩
  have h0 := rowTail_nonneg hlam hg0 k X i
  have h1 := hC X
  rw [abs_of_nonneg h0] at h1
  dsimp only
  split_ifs
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_zero]; linarith [abs_nonneg (rowTail g lam k Finset.univ X i)]

/-- **The exchanged endpoint, one label.** -/
theorem siteOp_high_le (hs : Std g β q qp) {D : ℝ} (hD0 : 0 < D) (hD : Doubling g D) {M : ℝ}
    (hM : ∫ x, g x ∂torusHaar d ≤ M) {k : ℕ} (hk : 1 ≤ k) {H T₀ : ℝ} (hH : 1 ≤ H)
    (hT₀ : 0 ≤ T₀) (hHT : 2 * D * T₀ ≤ H) (X : Config d N) (i : Fin N) :
    siteOp g β q i (fun Z => if H < rowTail g (β / N) k Finset.univ Z i
        then rowTail g (β / N) k Finset.univ Z i else 0) X ≤
      2 * qp * Real.exp (β * qp * ∫ x, g x ∂torusHaar d) * Real.exp (-H) *
        (β / N * M * ((marked g (β / N) k T₀ X i).card : ℝ)) := by
  have hlam : 0 ≤ β / N := div_nonneg hs.β0 (Nat.cast_nonneg _)
  have hqp : 0 ≤ qp := (hs.q0 i 0).trans (hs.qle i 0)
  have hDT : 0 ≤ D * T₀ := mul_nonneg hD0.le hT₀
  have hTT : T₀ < H / D := by
    rw [lt_div_iff₀ hD0]; nlinarith
  have hZ := hs.siteZ_pos X i
  have hZge := hs.siteZ_ge X i
  have hg0 := hs.g0
  have hgi := hs.gi
  set c0 : ℝ := 2 * qp * Real.exp (-H) with hc0
  have hc00 : 0 ≤ c0 := by positivity
  -- pointwise bound
  have hpt : ∀ z, siteWeight g β q X i z *
      (if H < rowTail g (β / N) k Finset.univ (Function.update X i z) i
        then rowTail g (β / N) k Finset.univ (Function.update X i z) i else 0) ≤
      c0 * markPot g (β / N) k T₀ X i z := by
    intro z
    have hw0 := siteWeight_nonneg (g := g) (β := β) hs.q0 X i z
    have hmp0 : 0 ≤ markPot g (β / N) k T₀ X i z :=
      Finset.sum_nonneg fun j _ => mul_nonneg hlam (hg0 _)
    by_cases hHt : H < rowTail g (β / N) k Finset.univ (Function.update X i z) i
    · simp only [hHt, ↓reduceIte]
      set t := rowTail g (β / N) k Finset.univ (Function.update X i z) i with ht
      have hgeo := (hs_mark_geometry hg0 hD hlam hk hH hT₀ hTT X i z).2 hHt
      have ht_le : t ≤ sitePot g β X i z := by
        have h := rowTail_le_sum hlam hg0 k (Function.update X i z) i
        refine h.trans (le_of_eq ?_)
        unfold sitePot
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hw : siteWeight g β q X i z ≤ qp * Real.exp (-t) := by
        unfold siteWeight
        exact mul_le_mul (hs.qle i z) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le hqp
      have hte := mul_exp_neg_le hH hHt.le
      have hHm : H ≤ 2 * markPot g (β / N) k T₀ X i z := by linarith
      have ht0 : 0 ≤ t := by linarith
      calc siteWeight g β q X i z * t ≤ qp * Real.exp (-t) * t :=
            mul_le_mul_of_nonneg_right hw ht0
        _ = qp * (t * Real.exp (-t)) := by ring
        _ ≤ qp * (H * Real.exp (-H)) := mul_le_mul_of_nonneg_left hte hqp
        _ ≤ qp * (2 * markPot g (β / N) k T₀ X i z * Real.exp (-H)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hHm (Real.exp_pos _).le) hqp
        _ = c0 * markPot g (β / N) k T₀ X i z := by rw [hc0]; ring
    · simp only [hHt, ↓reduceIte, mul_zero]
      exact mul_nonneg hc00 hmp0
  -- integral of the marked potential
  have hmpi : ∀ j, Integrable (fun z => β / N * g (z - X j)) (torusHaar d) :=
    fun j => (hgi.comp_sub_right (X j)).const_mul _
  have hmpint : ∫ z, markPot g (β / N) k T₀ X i z ∂torusHaar d =
      β / N * ((marked g (β / N) k T₀ X i).card : ℝ) * ∫ x, g x ∂torusHaar d := by
    unfold markPot
    rw [integral_finsetSum _ fun j _ => hmpi j]
    simp only [integral_const_mul, integral_sub_right_eq_self, Finset.sum_const, nsmul_eq_mul]
    ring
  have hnum : ∫ z, siteWeight g β q X i z *
      (if H < rowTail g (β / N) k Finset.univ (Function.update X i z) i
        then rowTail g (β / N) k Finset.univ (Function.update X i z) i else 0) ∂torusHaar d ≤
      c0 * (β / N * ((marked g (β / N) k T₀ X i).card : ℝ) * ∫ x, g x ∂torusHaar d) := by
    rw [← hmpint, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => ?_)
      ((integrable_finsetSum _ fun j _ => hmpi j).const_mul c0)
      (Eventually.of_forall hpt)
    have hw0 := siteWeight_nonneg (g := g) (β := β) hs.q0 X i z
    have := rowTail_nonneg hlam hg0 k (Function.update X i z) i
    simp only
    split_ifs
    · exact mul_nonneg hw0 this
    · simp
  set V := c0 * (β / N * ((marked g (β / N) k T₀ X i).card : ℝ) * ∫ x, g x ∂torusHaar d)
    with hV
  have hV0 : 0 ≤ V := by
    have : 0 ≤ ∫ x, g x ∂torusHaar d := integral_nonneg hg0
    positivity
  set A := β * qp * ∫ x, g x ∂torusHaar d with hA
  have hstep : V / siteZ g β q X i ≤ V * Real.exp A := by
    rw [div_le_iff₀ hZ]
    calc V = V * (Real.exp A * Real.exp (-A)) := by rw [← Real.exp_add]; simp
      _ ≤ V * (Real.exp A * siteZ g β q X i) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZge (Real.exp_pos _).le) hV0
      _ = V * Real.exp A * siteZ g β q X i := by ring
  unfold siteOp
  calc (∫ z, siteWeight g β q X i z *
        (if H < rowTail g (β / N) k Finset.univ (Function.update X i z) i
          then rowTail g (β / N) k Finset.univ (Function.update X i z) i else 0) ∂torusHaar d) /
        siteZ g β q X i ≤ V / siteZ g β q X i := div_le_div_of_nonneg_right hnum hZ.le
    _ ≤ V * Real.exp A := hstep
    _ = 2 * qp * Real.exp A * Real.exp (-H) *
        (β / N * (∫ x, g x ∂torusHaar d) * ((marked g (β / N) k T₀ X i).card : ℝ)) := by
        rw [hV, hc0]; ring
    _ ≤ 2 * qp * Real.exp A * Real.exp (-H) *
        (β / N * M * ((marked g (β / N) k T₀ X i).card : ℝ)) := by
        gcongr

/-- **The exchanged endpoint, summed over labels.** -/
theorem exchange_le (hs : Std g β q qp) (hqp : 0 ≤ qp) {CG : ℝ} (hgb : ∀ x, g x ≤ CG) {D : ℝ}
    (hD0 : 0 < D) (hD : Doubling g D) {M : ℝ} (hM : ∫ x, g x ∂torusHaar d ≤ M) {k : ℕ}
    (hk : 1 ≤ k) {H T₀ : ℝ} (hH : 1 ≤ H) (hT₀ : 0 ≤ T₀) (hHT : 2 * D * T₀ ≤ H)
    {F : Config d N → ℝ} (hF : BM F) (hF0 : ∀ X, 0 ≤ F X) :
    ∑ i, ∫ X, (if H < rowTail g (β / N) k Finset.univ X i
        then rowTail g (β / N) k Finset.univ X i else 0) * siteOp g β q i F X ∂repLaw g β q ≤
      2 * qp * Real.exp (β * qp * ∫ x, g x ∂torusHaar d) * Real.exp (-H) * M * β *
        ∫ X, (bigRows g (β / N) k T₀ X : ℝ) * F X ∂repLaw g β q := by
  have := hs.isProb
  have hlam : 0 ≤ β / N := div_nonneg hs.β0 (Nat.cast_nonneg _)
  have hM0 : 0 ≤ M := (integral_nonneg hs.g0).trans hM
  have hφ := fun i => bm_high hs.gm hs.g0 hgb hlam k H i (N := N)
  have hbig : BM (fun X : Config d N => (bigRows g (β / N) k T₀ X : ℝ)) :=
    ⟨SelSeeds.measurable_bigRows hs.gm _ _ _, N, fun X => by
      rw [Nat.abs_cast]
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)⟩
  set c0 := 2 * qp * Real.exp (β * qp * ∫ x, g x ∂torusHaar d) * Real.exp (-H) with hc0
  have hc00 : 0 ≤ c0 := by positivity
  have hlN : β / N * N ≤ β := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; simp [hs.β0]
    · rw [div_mul_cancel₀ _ (Nat.cast_pos.2 hN).ne']
  have hpt : ∀ X, ∑ i, siteOp g β q i (fun Z => if H < rowTail g (β / N) k Finset.univ Z i
      then rowTail g (β / N) k Finset.univ Z i else 0) X ≤
      c0 * M * β * (bigRows g (β / N) k T₀ X : ℝ) := by
    intro X
    have hm : ∀ i, ((marked g (β / N) k T₀ X i).card : ℝ) ≤ (bigRows g (β / N) k T₀ X : ℝ) :=
      fun i => by
        have h := (hs_mark_geometry hs.g0 hD hlam hk hH hT₀ (by
          rw [lt_div_iff₀ hD0]; nlinarith [mul_nonneg hD0.le hT₀]) X i (X i)).1
        rw [Function.update_eq_self] at h
        exact_mod_cast h
    calc ∑ i, siteOp g β q i (fun Z => if H < rowTail g (β / N) k Finset.univ Z i
          then rowTail g (β / N) k Finset.univ Z i else 0) X
        ≤ ∑ _i : Fin N, c0 * (β / N * M * (bigRows g (β / N) k T₀ X : ℝ)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (siteOp_high_le hs hD0 hD hM hk hH hT₀ hHT X i).trans ?_
          rw [← hc0]
          gcongr
          exact_mod_cast hm i
      _ = c0 * M * (β / N * N) * (bigRows g (β / N) k T₀ X : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ c0 * M * β * (bigRows g (β / N) k T₀ X : ℝ) := by
          gcongr
  rw [Finset.sum_congr rfl fun i _ => integral_mul_siteOp hs i (hφ i) hF,
    ← integral_finsetSum _ fun i _ => ((bm_siteOp hs i (hφ i)).mul hF).integrable,
    ← integral_const_mul]
  refine integral_mono (BM.integrable (BM.sum _ fun i _ => (bm_siteOp hs i (hφ i)).mul hF))
    ((hbig.mul hF).const_mul _).integrable fun X => ?_
  simp only
  rw [← Finset.sum_mul]
  calc (∑ i, siteOp g β q i (fun Z => if H < rowTail g (β / N) k Finset.univ Z i
        then rowTail g (β / N) k Finset.univ Z i else 0) X) * F X
      ≤ (c0 * M * β * (bigRows g (β / N) k T₀ X : ℝ)) * F X :=
        mul_le_mul_of_nonneg_right (hpt X) (hF0 X)
    _ = c0 * M * β * ((bigRows g (β / N) k T₀ X : ℝ) * F X) := by ring

/-- **The jump split**: `J[t] ≤ H J[1] + 2 P(f² ∑ t_i 1{t_i>H}) + 2 ∑_i P(t_i 1{t_i>H} K_i f²)`,
from `|a - b|² ≤ 2a² + 2b²` on `{t_i > H}`. -/
theorem jump_split (hs : Std g β q qp) {t : Fin N → Config d N → ℝ} (ht : ∀ i, BM (t i))
    (ht0 : ∀ i X, 0 ≤ t i X) {H : ℝ} (hH : 0 ≤ H) {f : Config d N → ℝ} (hf : IsSmoothTest f) :
    Replace.jumpForm g β q t f ≤ H * Replace.jumpForm g β q (fun _ _ => 1) f +
      2 * ∫ X, f X ^ 2 * ∑ i, (if H < t i X then t i X else 0) ∂repLaw g β q +
      2 * ∑ i, ∫ X, (if H < t i X then t i X else 0) * siteOp g β q i (fun Z => f Z ^ 2) X
        ∂repLaw g β q := by
  have := hs.isProb
  have hfb := SmoothTransfer.bm_of_isSmoothTest hf
  have hF : BM (fun Z : Config d N => f Z ^ 2) := hfb.pow 2
  have hφ : ∀ i, BM (fun X => if H < t i X then t i X else 0) := fun i => by
    obtain ⟨C, hC0, hC⟩ := (ht i).exists_bound
    refine ⟨Measurable.ite (measurableSet_lt measurable_const (ht i).1) (ht i).1
      measurable_const, C, fun X => ?_⟩
    dsimp only
    split_ifs
    · exact hC X
    · simpa using hC0
  have hι : ∀ i, BM (fun X => ∫ Y, (f X - f (Function.update X i (Y 0))) ^ 2
      ∂siteCond g β q X i) := fun i => Sparse.bm_inner hs i (Sparse.bm_gsq hf i)
  have hι0 : ∀ i X, 0 ≤ ∫ Y, (f X - f (Function.update X i (Y 0))) ^ 2 ∂siteCond g β q X i :=
    fun i X => integral_nonneg fun _ => sq_nonneg _
  have hιle : ∀ i X, ∫ Y, (f X - f (Function.update X i (Y 0))) ^ 2 ∂siteCond g β q X i ≤
      2 * f X ^ 2 + 2 * siteOp g β q i (fun Z => f Z ^ 2) X := by
    intro i X
    have := Sparse.siteCond_isProb hs X i
    have hb1 : Integrable (fun Y : Config d 1 => (f X - f (Function.update X i (Y 0))) ^ 2)
        (siteCond g β q X i) := (Sparse.bm_slice (Sparse.bm_gsq hf i) X).integrable
    have hb2 : BM (fun Y : Config d 1 => f (Function.update X i (Y 0)) ^ 2) :=
      hF.comp ((measurable_update X).comp (measurable_pi_apply 0))
    have e : ∫ Y, f (Function.update X i (Y 0)) ^ 2 ∂siteCond g β q X i =
        siteOp g β q i (fun Z => f Z ^ 2) X :=
      integral_siteCond hs X i (fun z => f (Function.update X i z) ^ 2)
    calc ∫ Y, (f X - f (Function.update X i (Y 0))) ^ 2 ∂siteCond g β q X i
        ≤ ∫ Y, (2 * f X ^ 2 + 2 * f (Function.update X i (Y 0)) ^ 2) ∂siteCond g β q X i :=
          integral_mono hb1 ((integrable_const _).add (hb2.integrable.const_mul 2)) fun Y => by
            nlinarith [sq_nonneg (f X + f (Function.update X i (Y 0)))]
      _ = 2 * f X ^ 2 + 2 * siteOp g β q i (fun Z => f Z ^ 2) X := by
          rw [integral_add (integrable_const _) (hb2.integrable.const_mul 2), integral_const,
            integral_const_mul, e]
          simp
  have key : ∀ i, ∫ X, t i X * ∫ Y, (f X - f (Function.update X i (Y 0))) ^ 2
        ∂siteCond g β q X i ∂repLaw g β q ≤
      H * ∫ X, 1 * ∫ Y, (f X - f (Function.update X i (Y 0))) ^ 2
        ∂siteCond g β q X i ∂repLaw g β q +
      2 * ∫ X, (if H < t i X then t i X else 0) * f X ^ 2 ∂repLaw g β q +
      2 * ∫ X, (if H < t i X then t i X else 0) * siteOp g β q i (fun Z => f Z ^ 2) X
        ∂repLaw g β q := by
    intro i
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (((BM.const 1).mul (hι i)).const_mul H).integrable
        (((hφ i).mul hF).const_mul 2).integrable,
      ← integral_add ((((BM.const 1).mul (hι i)).const_mul H).add
        (((hφ i).mul hF).const_mul 2)).integrable
        (((hφ i).mul (bm_siteOp hs i hF)).const_mul 2).integrable]
    refine integral_mono ((ht i).mul (hι i)).integrable
      (((((BM.const 1).mul (hι i)).const_mul H).add (((hφ i).mul hF).const_mul 2)).add
        (((hφ i).mul (bm_siteOp hs i hF)).const_mul 2)).integrable fun X => ?_
    have h0 := hι0 i X
    have h1 := hιle i X
    have hsq : 0 ≤ siteOp g β q i (fun Z => f Z ^ 2) X :=
      siteOp_nonneg hs i (fun Z => sq_nonneg (f Z)) X
    dsimp only
    split_ifs with hHt
    · have := mul_le_mul_of_nonneg_left h1 (ht0 i X)
      nlinarith [mul_nonneg hH h0]
    · push Not at hHt
      have := mul_le_mul_of_nonneg_right hHt h0
      nlinarith
  have e2 : ∫ X, f X ^ 2 * ∑ i, (if H < t i X then t i X else 0) ∂repLaw g β q =
      ∑ i, ∫ X, (if H < t i X then t i X else 0) * f X ^ 2 ∂repLaw g β q := by
    rw [← integral_finsetSum _ fun i _ => ((hφ i).mul hF).integrable]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  unfold Replace.jumpForm
  rw [e2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => key i

end UniformLSI.Lib.CoulombCore

end
