module

public import Mathlib
public import UniformLSI.Lib.HighRow.Product
public import UniformLSI.Lib.SelSeeds.Pair

/-!
# The tests `f √(π_ω + δ)`

For labeled weights `p i` with values in `[0,1]`, the product weight
`π_ω = ∏ᵢ r(pᵢ, ωᵢ)` and `δ > 0`, the test `f √(π_ω + δ)` is Lipschitz on the cover when `f` is a
smooth test and the `pᵢ` are Lipschitz on the cover, and at points where all lifts are
differentiable its cover gradient satisfies
`‖∇(f √(π+δ))‖² ≤ 2(π+δ)‖∇f‖² + f² ‖∇π‖² / (2(π+δ))`.
-/

@[expose] public section

open Finset
open scoped NNReal

namespace UniformLSI.Lib.HighRow

open UniformLSI UniformLSI.Lib.GroundState

noncomputable section

variable {d N : ℕ}

/-- The product weight `π_ω(X) = ∏ᵢ r(pᵢ(X), ωᵢ)`. -/
def pw (p : Fin N → Config d N → ℝ) (ω : Fin N → Bool) (X : Config d N) : ℝ :=
  ∏ i, rr (p i X) (ω i)

/-- The test `f √(π_ω + δ)`. -/
def tw (p : Fin N → Config d N → ℝ) (ω : Fin N → Bool) (δ : ℝ) (f : Config d N → ℝ)
    (X : Config d N) : ℝ :=
  f X * Real.sqrt (pw p ω X + δ)

theorem pw_nonneg {p : Fin N → Config d N → ℝ} {X : Config d N}
    (h01 : ∀ i, 0 ≤ p i X ∧ p i X ≤ 1) (ω : Fin N → Bool) : 0 ≤ pw p ω X :=
  prodW_nonneg h01 ω

theorem pw_le_one {p : Fin N → Config d N → ℝ} {X : Config d N}
    (h01 : ∀ i, 0 ≤ p i X ∧ p i X ≤ 1) (ω : Fin N → Bool) : pw p ω X ≤ 1 :=
  prod_le_one₀ (fun i _ => rr_nonneg (h01 i) _) fun i _ => rr_le_one (h01 i) _

theorem sv_map {E F : Type*} [AddCommGroup E] [AddCommGroup F] (e : E →+ F) (g : E) (b : Bool) :
    e (sv g b) = sv (e g) b := by
  cases b <;> simp [sv]

theorem norm_gradient_eq (F : Cover d N → ℝ) (y : Cover d N) :
    ‖gradient F y‖ = ‖fderiv ℝ F y‖ := by
  unfold gradient
  rw [LinearIsometryEquiv.norm_map]

/-- **Gradient bound for `f √(π_ω + δ)`.** -/
theorem norm_covGrad_tw_sq_le (f : Config d N → ℝ) (p : Fin N → Config d N → ℝ)
    (ω : Fin N → Bool) {δ : ℝ} (hδ : 0 < δ) (X : Config d N)
    (hf : DifferentiableAt ℝ (f ∘ coverProj) (coverRep X))
    (hp : ∀ i, DifferentiableAt ℝ (p i ∘ coverProj) (coverRep X))
    (h01 : ∀ i, 0 ≤ p i X ∧ p i X ≤ 1) :
    ‖covGrad (tw p ω δ f) X‖ ^ 2 ≤
      2 * (pw p ω X + δ) * ‖covGrad f X‖ ^ 2 +
        f X ^ 2 / (2 * (pw p ω X + δ)) *
          ‖∑ i, (∏ j ∈ univ.erase i, rr (p j X) (ω j)) • sv (covGrad (p i) X) (ω i)‖ ^ 2 := by
  set y := coverRep X with hy
  have hXy : coverProj y = X := Calculus.coverProj_coverRep X
  set P : Fin N → Cover d N → ℝ := fun i => p i ∘ coverProj with hP
  set F : Cover d N → ℝ := f ∘ coverProj with hF
  have hPy : ∀ i, P i y = p i X := fun i => by simp [hP, hXy]
  have hFy : F y = f X := by simp [hF, hXy]
  have hr : ∀ i, HasFDerivAt (fun z => rr (P i z) (ω i)) (sv (fderiv ℝ (P i) y) (ω i)) y := by
    intro i
    cases ω i
    · have h : HasFDerivAt (fun z => 1 - P i z) (-fderiv ℝ (P i) y) y :=
        (hp i).hasFDerivAt.const_sub (1 : ℝ)
      exact h
    · exact (hp i).hasFDerivAt
  have hPr := HasFDerivAt.finsetProd (u := univ) (fun i _ => hr i)
  set Pr := ∏ i, rr (P i y) (ω i) with hPrdef
  have hPrX : Pr = pw p ω X := by simp only [hPrdef, hPy, pw]
  have hpos : 0 < Pr + δ := by
    have h0 := pw_nonneg h01 ω
    rw [hPrX]; linarith
  set DPr := ∑ i, (∏ j ∈ univ.erase i, rr (P j y) (ω j)) • sv (fderiv ℝ (P i) y) (ω i) with hDPr
  have hsq := (hPr.add_const δ).sqrt hpos.ne'
  have hv := (hf.hasFDerivAt).mul hsq
  have hv' : HasFDerivAt (tw p ω δ f ∘ coverProj)
      (F y • ((1 / (2 * Real.sqrt (Pr + δ))) • DPr) + Real.sqrt (Pr + δ) • fderiv ℝ F y) y := hv
  have hg : ‖covGrad (tw p ω δ f) X‖ =
      ‖F y • ((1 / (2 * Real.sqrt (Pr + δ))) • DPr) + Real.sqrt (Pr + δ) • fderiv ℝ F y‖ := by
    unfold covGrad
    rw [norm_gradient_eq, hv'.fderiv]
  have hDPrn : ‖DPr‖ =
      ‖∑ i, (∏ j ∈ univ.erase i, rr (p j X) (ω j)) • sv (covGrad (p i) X) (ω i)‖ := by
    rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ (Cover d N)).symm DPr, hDPr,
      map_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul]
    simp only [hPy]
    congr 1
    exact sv_map ((InnerProductSpace.toDual ℝ (Cover d N)).symm.toLinearEquiv.toAddMonoidHom)
      _ _
  have hFn : ‖fderiv ℝ F y‖ = ‖covGrad f X‖ := by
    unfold covGrad; rw [norm_gradient_eq]
  have hs0 : 0 < Real.sqrt (Pr + δ) := Real.sqrt_pos.2 hpos
  have hss : Real.sqrt (Pr + δ) ^ 2 = Pr + δ := Real.sq_sqrt hpos.le
  set a := |F y| * (1 / (2 * Real.sqrt (Pr + δ))) * ‖DPr‖ with ha
  set b := Real.sqrt (Pr + δ) * ‖fderiv ℝ F y‖ with hb
  have hnorm : ‖covGrad (tw p ω δ f) X‖ ≤ a + b := by
    rw [hg]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.sqrt (Pr + δ))), abs_of_pos hs0, ha, hb]
    ring
  have h2 : ‖covGrad (tw p ω δ f) X‖ ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    have h0 : 0 ≤ ‖covGrad (tw p ω δ f) X‖ := norm_nonneg _
    nlinarith [sq_nonneg (a - b)]
  have ha2 : a ^ 2 = F y ^ 2 / (4 * (Pr + δ)) * ‖DPr‖ ^ 2 := by
    rw [ha, mul_pow, mul_pow, sq_abs, div_pow, mul_pow, hss]
    field_simp
    ring
  have hb2 : b ^ 2 = (Pr + δ) * ‖fderiv ℝ F y‖ ^ 2 := by rw [hb, mul_pow, hss]
  rw [← hDPrn, ← hFn, ← hPrX, ← hFy]
  have e : 2 * (F y ^ 2 / (4 * (Pr + δ)) * ‖DPr‖ ^ 2) =
      F y ^ 2 / (2 * (Pr + δ)) * ‖DPr‖ ^ 2 := by
    field_simp; ring
  rw [ha2, hb2] at h2
  linarith

/-- `|∏ aᵢ - ∏ bᵢ| ≤ ∑ |aᵢ - bᵢ|` for factors in `[0,1]`. -/
theorem abs_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [prod_insert hx, prod_insert hx, sum_insert hx]
    have hA0 : 0 ≤ ∏ i ∈ s, b i := prod_nonneg fun i _ => (hb i).1
    have hA1 : ∏ i ∈ s, b i ≤ 1 := prod_le_one₀ (fun i _ => (hb i).1) fun i _ => (hb i).2
    have e : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a x - b x) * ∏ i ∈ s, b i := by ring
    rw [e]
    calc |a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a x - b x) * ∏ i ∈ s, b i|
        ≤ |a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| + |(a x - b x) * ∏ i ∈ s, b i| :=
          abs_add_le _ _
      _ ≤ 1 * |∏ i ∈ s, a i - ∏ i ∈ s, b i| + |a x - b x| * 1 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (ha x).1, abs_of_nonneg hA0]
          gcongr
          · exact (ha x).2
      _ ≤ |a x - b x| + ∑ i ∈ s, |a i - b i| := by linarith

theorem lipschitz_of_abs_le {g : Cover d N → ℝ} (C : ℝ)
    (h : ∀ z z', |g z - g z'| ≤ C * dist z z') : ∃ K : ℝ≥0, LipschitzWith K g :=
  ⟨C.toNNReal, LipschitzWith.of_dist_le_mul fun z z' => by
    rw [Real.dist_eq]
    exact (h z z').trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) dist_nonneg)⟩

/-- **The tests `f √(π_ω + δ)` are Lipschitz on the cover.** -/
theorem lipschitz_tw {f : Config d N → ℝ} (hf : IsSmoothTest f) {p : Fin N → Config d N → ℝ}
    (hp : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (p i ∘ coverProj))
    (h01 : ∀ i X, 0 ≤ p i X ∧ p i X ≤ 1) (ω : Fin N → Bool) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ≥0, LipschitzWith K (tw p ω δ f ∘ coverProj) := by
  choose Kp hKp using hp
  obtain ⟨Kf, hKf⟩ := SelSeeds.lipschitz_of_isSmoothTest hf
  obtain ⟨Mf, hMf⟩ := exists_bound_of_isSmoothTest hf
  set Kπ : ℝ := ∑ i, (Kp i : ℝ) with hKπ
  have hπ : ∀ z z' : Cover d N, |pw p ω (coverProj z) - pw p ω (coverProj z')| ≤
      Kπ * dist z z' := by
    intro z z'
    refine (abs_prod_sub_prod_le univ _ _ (fun i => ⟨rr_nonneg (h01 i _) _, rr_le_one (h01 i _) _⟩)
      (fun i => ⟨rr_nonneg (h01 i _) _, rr_le_one (h01 i _) _⟩)).trans ?_
    rw [hKπ, sum_mul]
    refine sum_le_sum fun i _ => ?_
    have h1 : |rr (p i (coverProj z)) (ω i) - rr (p i (coverProj z')) (ω i)| =
        |p i (coverProj z) - p i (coverProj z')| := by
      cases ω i
      · simp only [rr_false]; rw [abs_sub_comm]; ring_nf
      · rfl
    rw [h1]
    have := (hKp i).dist_le_mul z z'
    rwa [Real.dist_eq] at this
  have hsd : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hS : ∀ z z' : Cover d N,
      |Real.sqrt (pw p ω (coverProj z) + δ) - Real.sqrt (pw p ω (coverProj z') + δ)| ≤
        Kπ / Real.sqrt δ * dist z z' := by
    intro z z'
    set u := pw p ω (coverProj z) + δ
    set u' := pw p ω (coverProj z') + δ
    have hu : δ ≤ u := by linarith [pw_nonneg (fun i => h01 i (coverProj z)) ω]
    have hu' : δ ≤ u' := by linarith [pw_nonneg (fun i => h01 i (coverProj z')) ω]
    have hsu : Real.sqrt δ ≤ Real.sqrt u := Real.sqrt_le_sqrt hu
    have hsu' : Real.sqrt δ ≤ Real.sqrt u' := Real.sqrt_le_sqrt hu'
    have hsum : 0 < Real.sqrt u + Real.sqrt u' := by linarith
    have e : Real.sqrt u - Real.sqrt u' = (u - u') / (Real.sqrt u + Real.sqrt u') := by
      rw [eq_div_iff hsum.ne']
      have h1 := Real.sq_sqrt (show 0 ≤ u by linarith)
      have h2 := Real.sq_sqrt (show 0 ≤ u' by linarith)
      nlinarith
    rw [e, abs_div, abs_of_pos hsum]
    have huu : |u - u'| ≤ Kπ * dist z z' := by
      have := hπ z z'; simp only [u, u']; ring_nf; ring_nf at this; linarith
    rw [div_le_iff₀ hsum]
    have hK0 : 0 ≤ Kπ * dist z z' := (abs_nonneg _).trans huu
    calc |u - u'| ≤ Kπ * dist z z' := huu
      _ = Kπ / Real.sqrt δ * dist z z' * Real.sqrt δ := by field_simp
      _ ≤ Kπ / Real.sqrt δ * dist z z' * (Real.sqrt u + Real.sqrt u') := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hSb : ∀ z : Cover d N, |Real.sqrt (pw p ω (coverProj z) + δ)| ≤ Real.sqrt (1 + δ) := by
    intro z
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_sqrt
    have : pw p ω (coverProj z) ≤ 1 := pw_le_one (fun i => h01 i _) ω
    linarith
  refine lipschitz_of_abs_le (Mf * (Kπ / Real.sqrt δ) + Real.sqrt (1 + δ) * Kf) fun z z' => ?_
  simp only [Function.comp, tw]
  have hF := hKf.dist_le_mul z z'
  rw [Real.dist_eq] at hF
  simp only [Function.comp] at hF
  have e : f (coverProj z) * Real.sqrt (pw p ω (coverProj z) + δ) -
      f (coverProj z') * Real.sqrt (pw p ω (coverProj z') + δ) =
      f (coverProj z) * (Real.sqrt (pw p ω (coverProj z) + δ) -
        Real.sqrt (pw p ω (coverProj z') + δ)) +
      Real.sqrt (pw p ω (coverProj z') + δ) * (f (coverProj z) - f (coverProj z')) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have hM0 : 0 ≤ Mf := (abs_nonneg _).trans (hMf (coverProj z))
  have h1 : |f (coverProj z)| * |Real.sqrt (pw p ω (coverProj z) + δ) -
      Real.sqrt (pw p ω (coverProj z') + δ)| ≤ Mf * (Kπ / Real.sqrt δ * dist z z') :=
    mul_le_mul (hMf _) (hS z z') (abs_nonneg _) hM0
  have h2 : |Real.sqrt (pw p ω (coverProj z') + δ)| * |f (coverProj z) - f (coverProj z')| ≤
      Real.sqrt (1 + δ) * (Kf * dist z z') :=
    mul_le_mul (hSb z') hF (abs_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

end

end UniformLSI.Lib.HighRow
