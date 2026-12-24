module

/-
The block Poincaré inequality on the lifted cube `Q^S` (App. A, L4846–L4855):

> `2 D₀|Q| E_μ[Var_{μ_i} f] ≤ 2 D₀ |Q| Var_μ f ≤ C_{K,M} l^{d+2} E_μ[∑_{k∈S} |∇_k f|²]`.
> For the last step use Lemma `lem:periodic-bulk-cube`. At large `N` the cube lies in a local
> kernel chart and has side comparable to `l`. The external field and the `q`-factors give a
> multiplier of bounded ratio on `Q^S`, and `a l^{-s} ≤ B D₁^s`.

INTERNAL PROVIDER STATEMENT (no frozen counterpart). `block_poincare`: in the lifted block
coordinates `y ∈ ℝ^{|S|×d}` (`blockLift S X`, exterior `X_{S^c}` frozen), on a box `Q = ∏_a
[b_a, b_a + L_a]` with `L_a ∈ [l/2, l]`, `l ≤ 1/2`, the variance of `f ∘ blockLift S X` under the
block Gibbs weight `W(X^{S ← lift y})` restricted to `Q^S` is at most
`C l² ∫_{Q^S} ∑_{k ∈ S} |∇_k f|² W`, provided `|S| ≤ n₀`, `a c_{d,s} l^{-s} ≤ D` and the exterior
field `|a crossSum| ≤ Γ` on `Q^S` (`a = β/N`). `C` depends only on `d, s, κ, n₀, B, q₋, q₊, D, Γ`.

Proof: `gibbsWeight_blockLift` writes the weight as `e^{-H_A} · blockMult · outConst`;
`blockMult_ratio` bounds the ratio of `blockMult` on `Q^S`; `periodic_bulk_cube_rect` gives the
inequality for `e^{-H_A} blockMult`, and the positive constant `outConst` cancels in the mean and
multiplies both sides; `blockLift_gradient_sq` identifies `‖∇(f ∘ blockLift)‖²`.
-/
public import RieszPoincare.Providers.PeriodicBulk.Assembly3.BlockMult
public import RieszPoincare.Providers.BulkCube.Main

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly3

open MeasureTheory Finset
open RieszPoincare.Providers.BulkCube RieszPoincare.Providers.TorusCrs
open RieszPoincare.Providers.PeriodicBulk.Assembly

variable {d : ℕ}

lemma outConst_pos {N : ℕ} {s κ β ql : ℝ} (hql : 0 < ql) {q : UnitAddTorus (Fin d) → ℝ}
    (hq : ∀ x, ql ≤ q x) (S : Finset (Fin N)) (X : Configuration d N) :
    0 < outConst s κ β q S X :=
  mul_pos (Real.exp_pos _) (Finset.prod_pos fun _ _ => hql.trans_le (hq _))

/-- **Block Poincaré inequality on the lifted cube** (L4846–L4855). -/
theorem block_poincare (hd : 2 ≤ d) {s κ : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ)) (hκ : 0 < κ)
    (n₀ : ℕ) (B ql qh D Γ : ℝ) (hql : 0 < ql) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ q : UnitAddTorus (Fin d) → ℝ, Measurable q → (∀ x, ql ≤ q x ∧ q x ≤ qh) →
      ∀ S : Finset (Fin N), S.card ≤ n₀ → ∀ X : Configuration d N,
      ∀ l : ℝ, 0 < l → l ≤ 1 / 2 → ∀ b L : Fin d → ℝ, (∀ a, l / 2 ≤ L a ∧ L a ≤ l) →
      β * (N : ℝ)⁻¹ * localCoeff d s κ * l ^ (-s) ≤ D →
      (∀ y ∈ boxConfig (n := S.card) b L,
        |β * (N : ℝ)⁻¹ * crossSum (RieszKernel d s κ 0) S X y| ≤ Γ) →
      ∀ f ∈ SmoothCore d N,
        ∫ y in boxConfig (n := S.card) b L, (f (blockLift S X y) -
            (∫ y' in boxConfig (n := S.card) b L, f (blockLift S X y') *
              GibbsWeight (RieszKernel d s κ 0) q β (blockLift S X y')) /
            ∫ y' in boxConfig (n := S.card) b L,
              GibbsWeight (RieszKernel d s κ 0) q β (blockLift S X y')) ^ 2 *
            GibbsWeight (RieszKernel d s κ 0) q β (blockLift S X y) ≤
          C * l ^ 2 * ∫ y in boxConfig (n := S.card) b L,
            (∑ k ∈ S, ∑ a : Fin d, (CoordinateGradient f (blockLift S X y) (k, a)) ^ 2) *
              GibbsWeight (RieszKernel d s κ 0) q β (blockLift S X y) := by
  obtain ⟨C1, hC1, hC1b⟩ := kernel_sub_local_bounded d s κ hs hsd (δ := 1 / 2) (by norm_num)
  obtain ⟨c0, -, hc0⟩ := RieszL1Foundation d hd s κ hs.le
    hsd hκ
  have hgeven : ∀ x, RieszKernel d s κ 0 (-x) = RieszKernel d s κ 0 x := (hc0 0 le_rfl).2.2.2.1
  set R : ℝ := Real.exp (2 * (B * (n₀ : ℝ) ^ 2 * C1) + 2 * Γ) * (max 1 (qh / ql)) ^ n₀ with hR
  set Dc : ℝ := max D R with hDc
  obtain ⟨Cc, hCc0, hCc⟩ := periodic_bulk_cube_rect hd hs n₀ Dc
  refine ⟨Cc, hCc0, ?_⟩
  intro N hN β hβ0 hβB q hqm hqb S hS X l hl hl2 b L hL hAD hΓ f hf
  have hB : 0 ≤ B := hβ0.trans hβB
  have hql' : ∀ x, ql ≤ q x := fun x => (hqb x).1
  have hqlqh : 1 ≤ qh / ql := by
    rw [le_div_iff₀ hql, one_mul]; exact (hqb 0).1.trans (hqb 0).2
  -- the multiplier and its ratio
  set m := blockMult s κ β q S X with hm
  have hLδ : ∀ a, 0 ≤ L a ∧ L a ≤ 1 - 1 / 2 := fun a =>
    ⟨by linarith [(hL a).1], by linarith [(hL a).2]⟩
  have hratio : ∀ y ∈ boxConfig (n := S.card) b L, ∀ y' ∈ boxConfig (n := S.card) b L,
      m y ≤ Dc * m y' := by
    intro y hy y' hy'
    have h := blockMult_ratio hC1 hC1b hN hβ0 hβB hql hqb S X hLδ hΓ hy hy'
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (blockMult_pos hql hql' S X y').le)
    refine le_trans ?_ (le_max_right _ _)
    have hcard : (S.card : ℝ) ≤ n₀ := by exact_mod_cast hS
    have e1 : Real.exp (2 * (B * (S.card : ℝ) ^ 2 * C1) + 2 * Γ) ≤
        Real.exp (2 * (B * (n₀ : ℝ) ^ 2 * C1) + 2 * Γ) := by
      refine Real.exp_le_exp.2 ?_
      have : (S.card : ℝ) ^ 2 ≤ (n₀ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hcard 2
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hB hC1)]
    have e2 : (qh / ql) ^ S.card ≤ (max 1 (qh / ql)) ^ n₀ :=
      (pow_le_pow_left₀ (by linarith) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) hS)
    exact mul_le_mul e1 e2 (by positivity) (by positivity)
  have hmm : Measurable m := measurable_blockMult hd hs.le hsd hκ β hqm S X
  have hmpos : ∀ y ∈ boxConfig (n := S.card) b L, 0 < m y :=
    fun y _ => blockMult_pos hql hql' S X y
  have hA0 : 0 ≤ β * (N : ℝ)⁻¹ * localCoeff d s κ := by
    have := localCoeff_pos d s κ hs hsd hκ
    positivity
  have hAD' : β * (N : ℝ)⁻¹ * localCoeff d s κ * l ^ (-s) ≤ Dc := hAD.trans (le_max_left _ _)
  obtain ⟨hf1, -⟩ := blockLift_gradient_sq hf S X 0
  have key := hCc S.card hS l hl b L hL _ hA0 hAD' m hmm hmpos hratio _ hf1
  set c := outConst s κ β q S X with hcdef
  have hc : 0 < c := outConst_pos hql hql' S X
  set A := β * (N : ℝ)⁻¹ * localCoeff d s κ with hAdef
  set F : EuclideanSpace ℝ (Fin S.card × Fin d) → ℝ := fun y => f (blockLift S X y) with hFdef
  set e : EuclideanSpace ℝ (Fin S.card × Fin d) → ℝ :=
    fun y => Real.exp (-rieszInteraction A s y) * m y with hedef
  have hW : ∀ y, GibbsWeight (RieszKernel d s κ 0) q β (blockLift S X y) = e y * c :=
    fun y => gibbsWeight_blockLift hgeven β q S X y
  have hgr : ∀ y, (∑ k ∈ S, ∑ a : Fin d, (CoordinateGradient f (blockLift S X y) (k, a)) ^ 2) =
      ‖gradient F y‖ ^ 2 := fun y => (blockLift_gradient_sq hf S X y).2.symm
  simp_rw [hW, hgr]
  change ∫ y in boxConfig (n := S.card) b L, (F y - (∫ y' in boxConfig (n := S.card) b L,
      F y' * (e y' * c)) / ∫ y' in boxConfig (n := S.card) b L, e y' * c) ^ 2 * (e y * c) ≤
    Cc * l ^ 2 * ∫ y in boxConfig (n := S.card) b L, ‖gradient F y‖ ^ 2 * (e y * c)
  have i1 : ∫ y in boxConfig (n := S.card) b L, F y * (e y * c) =
      (∫ y in boxConfig (n := S.card) b L, F y * e y) * c := by
    rw [← integral_mul_const]; congr 1; funext y; ring
  have i2 : ∫ y in boxConfig (n := S.card) b L, e y * c =
      (∫ y in boxConfig (n := S.card) b L, e y) * c := integral_mul_const _ _
  rw [i1, i2, mul_div_mul_right _ _ hc.ne']
  set μ := (∫ y in boxConfig (n := S.card) b L, F y * e y) /
    ∫ y in boxConfig (n := S.card) b L, e y
  have i3 : ∫ y in boxConfig (n := S.card) b L, (F y - μ) ^ 2 * (e y * c) =
      (∫ y in boxConfig (n := S.card) b L, (F y - μ) ^ 2 * e y) * c := by
    rw [← integral_mul_const]; congr 1; funext y; ring
  have i4 : ∫ y in boxConfig (n := S.card) b L, ‖gradient F y‖ ^ 2 * (e y * c) =
      (∫ y in boxConfig (n := S.card) b L, ‖gradient F y‖ ^ 2 * e y) * c := by
    rw [← integral_mul_const]; congr 1; funext y; ring
  rw [i3, i4]
  calc (∫ y in boxConfig (n := S.card) b L, (F y - μ) ^ 2 * e y) * c
      ≤ (Cc * l ^ 2 * ∫ y in boxConfig (n := S.card) b L, ‖gradient F y‖ ^ 2 * e y) * c :=
        mul_le_mul_of_nonneg_right key hc.le
    _ = _ := by ring

end RieszPoincare.Providers.PeriodicBulk.Assembly3
