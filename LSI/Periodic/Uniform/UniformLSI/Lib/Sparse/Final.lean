module

public import Mathlib
public import UniformLSI.Lib.Sparse.Core

/-!
# The Std-level form of `prop:sparse-jumps`
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Sparse

open UniformLSI UniformLSI.Lib.Calculus UniformLSI.Lib.Mobile UniformLSI.Lib.PosSplit
  UniformLSI.Lib.GlobalPI UniformLSI.Lib.ReplGap UniformLSI.Lib.Replace

noncomputable section

variable {d N : ℕ} {G : Torus d → ℝ} {β qp : ℝ} {q : Fin N → Torus d → ℝ}

/-- The restricted inner integral `∫ 1_{A_i}(X, Y) |f(X) - f(X^{i→Y})|² ν_i^X(dY)`. -/
def inA (G : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ)
    (A : Fin N → Set (Config d N × Config d 1)) (f : Config d N → ℝ) (i : Fin N)
    (X : Config d N) : ℝ :=
  ∫ Y, (A i).indicator (fun _ => (1 : ℝ)) (X, Y) *
    (f X - f (Function.update X i (Y 0))) ^ 2 ∂siteCond G β q X i

theorem jumpFormOn_eq (A : Fin N → Set (Config d N × Config d 1))
    (w : Fin N → Config d N → ℝ) (f : Config d N → ℝ) :
    jumpFormOn G β q A w f = ∑ i, ∫ X, w i X * inA G β q A f i X ∂repLaw G β q := rfl

theorem ind_le_one (s : Set (Config d N × Config d 1)) (p : Config d N × Config d 1) :
    s.indicator (fun _ => (1 : ℝ)) p ≤ 1 := by
  classical
  rw [Set.indicator_apply]; split_ifs <;> norm_num

theorem ind_nonneg (s : Set (Config d N × Config d 1)) (p : Config d N × Config d 1) :
    0 ≤ s.indicator (fun _ => (1 : ℝ)) p := by
  classical
  rw [Set.indicator_apply]; split_ifs <;> norm_num

theorem bm_indG {f : Config d N → ℝ} (hf : IsSmoothTest f) {s : Set (Config d N × Config d 1)}
    (hs : MeasurableSet s) (i : Fin N) :
    BM (Function.uncurry fun (X : Config d N) (Y : Config d 1) =>
      s.indicator (fun _ => (1 : ℝ)) (X, Y) * (f X - f (Function.update X i (Y 0))) ^ 2) := by
  refine bm_uncurry ?_
  have h1 : BM fun p : Config d N × Config d 1 => s.indicator (fun _ => (1 : ℝ)) p :=
    ⟨measurable_const.indicator hs, 1, fun p => by
      rw [abs_of_nonneg (ind_nonneg s p)]; exact ind_le_one s p⟩
  have hfb := SmoothTransfer.bm_of_isSmoothTest hf
  have h2 : BM fun p : Config d N × Config d 1 =>
      (f p.1 - f (Function.update p.1 i (p.2 0))) ^ 2 :=
    ((hfb.comp measurable_fst).sub (hfb.comp (measurable_updY i))).pow 2
  exact h1.mul h2

theorem inA_nonneg (A : Fin N → Set (Config d N × Config d 1)) (f : Config d N → ℝ)
    (i : Fin N) (X : Config d N) : 0 ≤ inA G β q A f i X :=
  integral_nonneg fun _ => mul_nonneg (ind_nonneg _ _) (sq_nonneg _)

theorem inA_le (hs : Std G β q qp) {A : Fin N → Set (Config d N × Config d 1)}
    (hA : ∀ i, MeasurableSet (A i)) {f : Config d N → ℝ} (hf : IsSmoothTest f) (i : Fin N)
    (X : Config d N) : inA G β q A f i X ≤ jumpInner G β q f i X := by
  have := siteCond_isProb hs X i
  refine integral_mono (bm_slice (bm_indG hf (hA i) i) X).integrable
    (bm_slice (bm_gsq hf i) X).integrable fun Y => ?_
  have := ind_le_one (A i) (X, Y)
  have := sq_nonneg (f X - f (Function.update X i (Y 0)))
  nlinarith

theorem bm_inA (hs : Std G β q qp) {A : Fin N → Set (Config d N × Config d 1)}
    (hA : ∀ i, MeasurableSet (A i)) {f : Config d N → ℝ} (hf : IsSmoothTest f) (i : Fin N) :
    BM (inA G β q A f i) :=
  bm_inner hs i (bm_indG hf (hA i) i)

theorem exists_K {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) (P : ℕ → Prop) :
    ∃ K : Finset ℕ, (∀ k, Real.sqrt ε < 2 * dyad L k → P k → k ∈ K) ∧
      ∀ k ∈ K, Real.sqrt ε < 2 * dyad L k ∧ P k := by
  classical
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (2 * L / Real.sqrt ε) (by norm_num : (1 : ℝ) < 2)
  refine ⟨(Finset.range M).filter fun k => Real.sqrt ε < 2 * dyad L k ∧ P k,
    fun k h1 h2 => ?_, fun k hk => (Finset.mem_filter.1 hk).2⟩
  refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, h1, h2⟩
  by_contra hk
  push Not at hk
  have h3 : dyad L k ≤ dyad L M := dyad_anti hL hk
  have h4 : 2 * dyad L M < Real.sqrt ε := by
    unfold dyad
    rw [div_lt_iff₀ hs] at hM
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith
  linarith

/-- `N ∑_{k ∈ K} ℓ_k^{d+2} ≤ 2 L⁴ B C`. -/
theorem N_sum_le (hd : 3 ≤ d) {L Cp H0 Bp : ℝ} (hL : 0 < L) (hCp : 0 ≤ Cp) (hH0 : 1 ≤ H0)
    (hβ : 0 ≤ β) (hβB : β ≤ Bp) {K : Finset ℕ}
    (hK : ∀ k ∈ K, H0 < β / N * Cp * (dyad L k ^ 2) ^ (-(((d : ℝ) - 2) / 2))) :
    (N : ℝ) * ∑ k ∈ K, dyad L k ^ (d + 2) ≤ 2 * L ^ 4 * Bp * Cp := by
  have hBp : 0 ≤ Bp := hβ.trans hβB
  have hlam : 0 ≤ β / N := by positivity
  have hNl : (N : ℝ) * (β / N) ≤ Bp := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; simp [hBp]
    · rw [mul_div_cancel₀ _ (by positivity)]; exact hβB
  have hH0p : 0 < H0 := by linarith
  have hk1 : ∀ k ∈ K, dyad L k ^ (d - 2) ≤ β / N * Cp / H0 := by
    intro k hk
    have h := hK k hk
    rw [rpow_sq_neg (dyad_pos hL k) (by omega)] at h
    have hx : 0 < dyad L k ^ (d - 2) := pow_pos (dyad_pos hL k) _
    rw [le_div_iff₀ hH0p]
    rw [← div_eq_mul_inv, lt_div_iff₀ hx] at h
    linarith
  have hS := sum_dyad_pow_le_of_le hL (by positivity) (by omega) K hk1
  have h2 : ∑ k ∈ K, dyad L k ^ (d + 2) ≤ L ^ 4 * ∑ k ∈ K, dyad L k ^ (d - 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have e : d + 2 = (d - 2) + 4 := by omega
    rw [e, pow_add, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (dyad_pos hL k).le (dyad_le hL k) 4)
      (pow_nonneg (dyad_pos hL k).le _)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc (N : ℝ) * ∑ k ∈ K, dyad L k ^ (d + 2)
      ≤ N * (L ^ 4 * (2 * (β / N * Cp / H0))) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hS (by positivity))) hN0
    _ = 2 * L ^ 4 * Cp * (N * (β / N)) / H0 := by ring
    _ ≤ 2 * L ^ 4 * Cp * Bp / H0 := by
        gcongr
    _ ≤ 2 * L ^ 4 * Cp * Bp := div_le_self (by positivity) hH0
    _ = 2 * L ^ 4 * Bp * Cp := by ring

theorem bm_mTerm {lam Cp σ L : ℝ} (hL : 0 < L) (b : ℕ) (K : Finset ℕ) (i : Fin N) :
    BM (mTerm (d := d) lam Cp σ L b K i) := by
  have h : BM fun X : Config d N => ∑ j ∈ Finset.univ.erase i, ∑ k ∈ K,
      lam * Cp * (dyad L k ^ 2) ^ (-σ) *
        (annI i j (dyad L k) X * psiF X i j b (dyad L k) (X i) ^ 2) :=
    BM.sum _ fun j _ => BM.sum _ fun k _ =>
      ((bm_annI i j _).mul ((bm_psiC i j b (dyad_pos hL k)).pow 2)).const_mul _
  exact h

/-- Per-label form of the majorant inequality, integrated. -/
theorem label_le (hs : Std G β q qp) {A : Fin N → Set (Config d N × Config d 1)}
    (hA : ∀ i, MeasurableSet (A i)) {f : Config d N → ℝ} (hf : IsSmoothTest f) (i : Fin N)
    {w t m : Config d N → ℝ} (hw : BM w) (ht : BM t) (hm : BM m) (ht0 : ∀ X, 0 ≤ t X)
    (hm0 : ∀ X, 0 ≤ m X) {Kf c : ℝ} (hKf : 0 ≤ Kf) (hc : 0 ≤ c)
    (hle : ∀ X, w X ≤ Kf * t X + c + m X) :
    ∫ X, w X * inA G β q A f i X ∂repLaw G β q ≤
      Kf * ∫ X, t X * inA G β q A f i X ∂repLaw G β q +
        c * ∫ X, jumpInner G β q f i X ∂repLaw G β q +
        ∫ X, m X * jumpInner G β q f i X ∂repLaw G β q := by
  have := hs.isProb
  have hI := bm_inA hs hA hf i
  have hJ := bm_jumpInner hs (SmoothTransfer.bm_of_isSmoothTest hf) i
  have i1 : Integrable (fun X => Kf * (t X * inA G β q A f i X)) (repLaw G β q) :=
    ((ht.mul hI).const_mul Kf).integrable
  have i2 : Integrable (fun X => c * jumpInner G β q f i X) (repLaw G β q) :=
    (hJ.const_mul c).integrable
  have i3 : Integrable (fun X => m X * jumpInner G β q f i X) (repLaw G β q) :=
    (hm.mul hJ).integrable
  have i12 : Integrable (fun X => Kf * (t X * inA G β q A f i X) + c * jumpInner G β q f i X)
      (repLaw G β q) := i1.add i2
  have i123 : Integrable (fun X => Kf * (t X * inA G β q A f i X) + c * jumpInner G β q f i X +
      m X * jumpInner G β q f i X) (repLaw G β q) := i12.add i3
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2, ← integral_add i12 i3]
  refine integral_mono (hw.mul hI).integrable i123 fun X => ?_
  have h0 := inA_nonneg (G := G) (β := β) (q := q) A f i X
  have h1 := inA_le hs hA hf i X
  have := mul_le_mul_of_nonneg_right (hle X) h0
  have := mul_le_mul_of_nonneg_left h1 hc
  have := mul_le_mul_of_nonneg_left h1 (hm0 X)
  have := mul_nonneg hKf (mul_nonneg (ht0 X) h0)
  simp only
  nlinarith

/-- `prop:sparse-jumps` for a fixed law satisfying the standing assumptions. -/
theorem sparse_core (hd : 3 ≤ d) (hs : Std G β q qp) {c0 : ℝ}
    (hZ : ∀ X i, Real.exp (-c0) ≤ siteZ G β q X i) {Bp : ℝ} (hβB : β ≤ Bp) {eps : ℝ}
    (heps : 0 < eps) (hqp : 0 ≤ qp) {cp Cp : ℝ} (hcp : 0 < cp) (hCp : 0 ≤ Cp)
    (hG : ∀ x : Torus d, cp * (torusDist x ^ 2 + eps) ^ (-(((d : ℝ) - 2) / 2)) ≤ G x ∧
      G x ≤ Cp * (torusDist x ^ 2 + eps) ^ (-(((d : ℝ) - 2) / 2)))
    {L : ℝ} (hL : 0 < L) (hL2 : L ≤ 1 / 2) {H0 : ℝ} (hH0 : 1 ≤ H0)
    (hH0B : Bp * Cp * ((2 * L) ^ 2) ^ (-(((d : ℝ) - 2) / 2)) ≤ H0)
    {f : Config d N → ℝ} (hf : IsSmoothTest f) (b : ℕ) {CA : ℝ} (hCA : 0 ≤ CA)
    (hPA : ∀ ℓ (hℓ : 0 < ℓ), ℓ ≤ L → Real.sqrt eps ≤ 2 * ℓ → ∀ i j (hij : i ≠ j),
      β / N * ℓ ^ (-(d : ℝ)) *
        ∫ X, (pairAnnulus i j ℓ).indicator
          (fun X => ∫ Y, testV f i j b ℓ X Y ^ 2 ∂siteCond G β q X i) X ∂repLaw G β q ≤
      CA * ∫ X, ∫ Y, (pairGradSq (testV f i j b ℓ) i j (isSmoothTest_testV hℓ hf hij) X Y +
        β * testV f i j b ℓ X Y ^ 2) ∂siteCond G β q X i ∂repLaw G β q)
    {CJ : ℝ} (hJ1 : jumpForm G β q (fun _ _ => 1) f ≤
      CJ * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw G β q)
    (t : Fin N → Config d N → ℝ) (htm : ∀ i, Measurable (t i))
    (ht : ∀ i X, t i X ≤ fullRow G (β / N) X i)
    (hD : ∀ i X, ∃ D ⊆ Finset.univ.erase i, D.card ≤ b ∧
      ∑ j ∈ Finset.univ.erase i \ D, β / N * G (X i - X j) ≤ t i X)
    (A : Fin N → Set (Config d N × Config d 1)) (hA : ∀ i, MeasurableSet (A i)) :
    jumpFormOn G β q A (fun i X => farRow G (β / N) (Real.sqrt eps) X i) f ≤
      (b * H0 * CJ + Cp * (CA * (Kt d + Bp)) * (3 * b * CJ + 5 * b * L ^ 2 +
          Real.exp c0 * (qp * 6 ^ d * (2 * L ^ 4 * Bp * Cp)))) *
          ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw G β q +
        (1 + b * (Cp / cp * 148 ^ (((d : ℝ) - 2) / 2))) * jumpFormOn G β q A t f := by
  have := hs.isProb
  set σ : ℝ := ((d : ℝ) - 2) / 2 with hσ
  set lam : ℝ := β / N with hlamdef
  set E := ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw G β q with hE
  set Kf : ℝ := 1 + b * (Cp / cp * 148 ^ σ) with hKf
  have hβ := hs.β0
  have hBp : 0 ≤ Bp := hβ.trans hβB
  have hσ0 : 0 ≤ σ := by
    rw [hσ]; have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hlam : 0 ≤ lam := by positivity
  have hlamB : lam ≤ Bp := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · rw [hlamdef, hN]; simp [hBp]
    · exact (div_le_self hβ (by exact_mod_cast hN)).trans hβB
  have hG0 : ∀ x, 0 ≤ G x := fun x =>
    (mul_nonneg hcp.le (Real.rpow_nonneg (by positivity) _)).trans (hG x).1
  set CG : ℝ := Cp * eps ^ (-σ) with hCG
  have hGb : ∀ x, G x ≤ CG := fun x => (hG x).2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos heps (by nlinarith [torusDist_nonneg x]) (by linarith)) hCp)
  have hρ : ∀ r : ℝ, 0 < r → H0 < lam * Cp * (r ^ 2 + eps) ^ (-σ) → r < 2 * L := by
    intro r hr h
    by_contra hc
    push Not at hc
    have h1 : (r ^ 2 + eps) ^ (-σ) ≤ ((2 * L) ^ 2) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
    have h2 : lam * Cp * (r ^ 2 + eps) ^ (-σ) ≤ Bp * Cp * ((2 * L) ^ 2) ^ (-σ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hlamB hCp) h1 (by positivity) (by positivity)
    linarith
  obtain ⟨K, hK1, hK2⟩ := exists_K hL heps (fun k => H0 < lam * Cp * (dyad L k ^ 2) ^ (-σ))
  -- the pointwise majorant
  have hmaj : ∀ i X, farRow G lam (Real.sqrt eps) X i ≤
      Kf * t i X + b * H0 + mTerm lam Cp σ L b K i X := by
    intro i X
    obtain ⟨D, hDs, hDb, hDt⟩ := hD i X
    exact farRow_le_majorant (by omega) heps hcp hCp hlam (by linarith) hL hL2 hG hρ
      (fun k h1 h2 => hK1 k h1 h2) X i hDs hDb hDt
  have ht0 : ∀ i X, 0 ≤ t i X := fun i X => by
    obtain ⟨D, -, -, hDt⟩ := hD i X
    exact (Finset.sum_nonneg fun j _ => mul_nonneg hlam (hG0 _)).trans hDt
  have hbt : ∀ i, BM (t i) := fun i => ⟨htm i, N * (lam * CG), fun X => by
    rw [abs_of_nonneg (ht0 i X)]
    refine (ht i X).trans ?_
    unfold fullRow
    calc ∑ j ∈ Finset.univ.erase i, lam * G (X i - X j)
        ≤ ∑ j ∈ Finset.univ.erase i, lam * CG :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hGb _) hlam
      _ ≤ ∑ _j : Fin N, lam * CG :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
            mul_nonneg hlam ((hG0 0).trans (hGb 0))
      _ = N * (lam * CG) := by simp⟩
  have hper : ∀ i, ∫ X, farRow G lam (Real.sqrt eps) X i * inA G β q A f i X ∂repLaw G β q ≤
      Kf * ∫ X, t i X * inA G β q A f i X ∂repLaw G β q +
        b * H0 * ∫ X, jumpInner G β q f i X ∂repLaw G β q +
        ∫ X, mTerm lam Cp σ L b K i X * jumpInner G β q f i X ∂repLaw G β q := fun i =>
    label_le hs hA hf i (bm_farRow hs.gm hG0 hGb lam (Real.sqrt eps) i) (hbt i)
      (bm_mTerm hL b K i) (ht0 i) (mTerm_nonneg hlam hCp b K i) (by positivity) (by positivity)
      (hmaj i)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hper i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [sum_jumpInner_eq] at hsum
  have hM := main_sum_le hs hZ hβB hf b hL hL2 K hCp hCA hBp
    (fun i k hk j hij => hPA (dyad L k) (dyad_pos hL k) (dyad_le hL k) (hK2 k hk).1.le i j hij)
  have hNS := N_sum_le hd hL hCp hH0 hβ hβB (K := K) fun k hk => (hK2 k hk).2
  have hE0 : 0 ≤ E := integral_gradSq_nonneg hf
  set J1 := jumpForm G β q (fun _ _ => 1) f with hJ1def
  set CC := Cp * (CA * (Kt d + Bp)) with hCC
  have hCC0 : 0 ≤ CC := mul_nonneg hCp (mul_nonneg hCA (add_nonneg Kt_pos.le hBp))
  set S := ∑ k ∈ K, dyad L k ^ (d + 2) with hS
  set X4 := Real.exp c0 * (qp * 6 ^ d * (2 * L ^ 4 * Bp * Cp)) with hX4
  have hNc : (N : ℝ) * (Real.exp c0 * (qp * 6 ^ d * S)) * E ≤ X4 * E := by
    refine mul_le_mul_of_nonneg_right ?_ hE0
    calc (N : ℝ) * (Real.exp c0 * (qp * 6 ^ d * S))
        = Real.exp c0 * (qp * 6 ^ d * (N * S)) := by ring
      _ ≤ X4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNS (by positivity))
          (Real.exp_pos _).le
  have hin : 3 * b * J1 + 5 * b * L ^ 2 * E + N * (Real.exp c0 * (qp * 6 ^ d * S)) * E ≤
      3 * b * (CJ * E) + 5 * b * L ^ 2 * E + X4 * E :=
    add_le_add (add_le_add (mul_le_mul_of_nonneg_left hJ1 (by positivity)) le_rfl) hNc
  rw [jumpFormOn_eq, jumpFormOn_eq]
  calc ∑ i, ∫ X, farRow G lam (Real.sqrt eps) X i * inA G β q A f i X ∂repLaw G β q
      ≤ Kf * ∑ i, ∫ X, t i X * inA G β q A f i X ∂repLaw G β q + b * H0 * J1 +
          ∑ i, ∫ X, mTerm lam Cp σ L b K i X * jumpInner G β q f i X ∂repLaw G β q := hsum
    _ ≤ Kf * ∑ i, ∫ X, t i X * inA G β q A f i X ∂repLaw G β q + b * H0 * (CJ * E) +
          CC * (3 * b * (CJ * E) + 5 * b * L ^ 2 * E + X4 * E) :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hJ1 (by positivity)))
          (hM.trans (mul_le_mul_of_nonneg_left hin hCC0))
    _ = _ := by ring

end

end UniformLSI.Lib.Sparse
