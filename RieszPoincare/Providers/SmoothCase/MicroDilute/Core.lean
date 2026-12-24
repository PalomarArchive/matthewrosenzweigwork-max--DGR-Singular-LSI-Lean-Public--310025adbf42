module

public import RieszPoincare.Providers.SmoothCase.MicroDilute.Scale

@[expose] public section

set_option autoImplicit false

/-!
# `eq:microsum#apply-dilute` at fixed data (source L1478–L1495)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart).

> After rescaling to the unit cube, ... `γ = βn/(Nw^s)` obeys `γ n^A ≤ CΓ = o(1)`. For `n ≥ 1`
> Lemma `lem:dilute` therefore gives the conditional Poincaré coefficient `Cw²` for symmetric
> mobile tests and a bound `C` on the joint density relative to iid uniform positions. Both bounds
> survive the multiplier since logarithmic oscillation `D_0` costs at most `e^{D_0}`.

* `DiluteBody d s c C`: the conclusion of `dilute_euclid` with constant `C`.
* `apply_dilute_core`: for one tile, width `w = 2ρ < 1`, mobile set `S ≠ ∅` and exterior `X`:
  if the rescaled coupling satisfies `A |S|^{2s+4} ≤ c_{d,s}` and the block multiplier has
  log-oscillation `≤ D₀` on the lifted `J_w`-box, then the Gibbs conditional of the mobile labels
  on `J_w^S` has Poincaré coefficient `e^{D₀} C (2ρ)²` for symmetric tests and density
  `≤ e^{D₀} C` relative to iid uniform positions (`|J_w| = (2ρ)^d`).
-/

open MeasureTheory Finset
open RieszPoincare.Providers.TorusCrs RieszPoincare.Providers.PeriodicBulk
  RieszPoincare.Providers.PeriodicBulk.Assembly RieszPoincare.Providers.PeriodicBulk.Assembly3
  RieszPoincare.Providers.PeriodicBulk.Assembly5 RieszPoincare.Providers.BulkCube
  RieszPoincare.Providers.SmoothCase.MicroLevel RieszPoincare.Providers.Chamber
  RieszPoincare.Providers.SmoothCase.Micro

namespace RieszPoincare.Providers.SmoothCase.MicroDilute

/-- The body of `dilute_euclid` with constant `C`. -/
def DiluteBody (d : ℕ) (s c C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ A : ℝ, 0 ≤ A → A * (n : ℝ) ^ (2 * s + 3 + 1) ≤ c →
    ∀ (m : EuclideanSpace ℝ (Fin n × Fin d) → ℝ) (D₀ : ℝ), Measurable m → (∀ y, 0 < m y) →
    (∀ y ∈ box01 n d, ∀ y' ∈ box01 n d, m y ≤ Real.exp D₀ * m y') →
    (∀ F : EuclideanSpace ℝ (Fin n × Fin d) → ℝ, ContDiff ℝ 1 F →
      (∀ (σ : Equiv.Perm (Fin n)) (x : Fin n × Fin d → ℝ),
        F (WithLp.toLp 2 (permP σ x)) = F (WithLp.toLp 2 x)) →
      ∫ y in box01 n d, (F y - (∫ y' in box01 n d,
          F y' * (Real.exp (-rieszInteraction A s y') * m y')) /
          ∫ y' in box01 n d, Real.exp (-rieszInteraction A s y') * m y') ^ 2 *
          (Real.exp (-rieszInteraction A s y) * m y) ≤
        Real.exp D₀ * C * ∫ y in box01 n d,
          ‖gradient F y‖ ^ 2 * (Real.exp (-rieszInteraction A s y) * m y)) ∧
    ∀ y ∈ box01 n d, Real.exp (-rieszInteraction A s y) * m y ≤
      Real.exp D₀ * C * ∫ y' in box01 n d, Real.exp (-rieszInteraction A s y') * m y'

theorem diluteBody_exists {d : ℕ} (hd : 0 < d) {s c : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ))
    (hc : 0 < c) : ∃ C : ℝ, 0 ≤ C ∧ DiluteBody d s c C :=
  dilute_euclid hd hs hsd hc

variable {d N : ℕ}

lemma blockMult_exp_pos {s a β : ℝ} (b : UnitAddTorus (Fin d) → ℝ) (S : Finset (Fin N))
    (X : Configuration d N) (y : EuclideanSpace ℝ (Fin S.card × Fin d)) :
    0 < blockMult s a β (fun x => Real.exp (b x)) S X y := by
  unfold blockMult
  exact mul_pos (Real.exp_pos _) (Finset.prod_pos fun _ _ => Real.exp_pos _)

lemma outConst_exp_pos {s a β : ℝ} (b : UnitAddTorus (Fin d) → ℝ) (S : Finset (Fin N))
    (X : Configuration d N) : 0 < outConst s a β (fun x => Real.exp (b x)) S X := by
  unfold outConst
  exact mul_pos (Real.exp_pos _) (Finset.prod_pos fun _ _ => Real.exp_pos _)

lemma measurable_chartT {n : ℕ} (c : UnitAddTorus (Fin d)) (ρ : ℝ) :
    Measurable (chartT (n := n) c ρ) :=
  (continuous_const.add (continuous_const_smul _)).measurable

/-- **`eq:microsum#apply-dilute` at fixed data.** -/
theorem apply_dilute_core (hd : 2 ≤ d) {s a : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    {Cd : ℝ} (hCd : DiluteBody d s (localCoeff d s a) Cd) {β : ℝ} (hβ : 0 ≤ β)
    {b : UnitAddTorus (Fin d) → ℝ} (hbm : Measurable b) (S : Finset (Fin N)) (hS : 1 ≤ S.card)
    (X : Configuration d N) (c : UnitAddTorus (Fin d)) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : 2 * ρ < 1)
    {D₀ : ℝ}
    (hcond : β * (N : ℝ)⁻¹ * localCoeff d s a * (2 * ρ) ^ (-s) * (S.card : ℝ) ^ (2 * s + 3 + 1) ≤
      localCoeff d s a)
    (hosc : ∀ y ∈ boxConfig (n := S.card) (fun a => cRep c a - ρ) (fun _ => 2 * ρ),
      ∀ y' ∈ boxConfig (n := S.card) (fun a => cRep c a - ρ) (fun _ => 2 * ρ),
      blockMult s a β (fun x => Real.exp (b x)) S X y ≤
        Real.exp D₀ * blockMult s a β (fun x => Real.exp (b x)) S X y') :
    let W := GibbsWeight (RieszKernel d s a 0) (fun y => Real.exp (b y)) β
    let E := mobileEvent S c ρ
    (∀ f ∈ SmoothCore d N, (∀ (σ : Equiv.Perm (Fin N)) (Z : Configuration d N),
        f (Z ∘ σ) = f Z) →
      ∫ Y in E, (f (blockMerge S X Y) -
          (∫ Y' in E, f (blockMerge S X Y') * W (blockMerge S X Y')) /
            ∫ Y' in E, W (blockMerge S X Y')) ^ 2 * W (blockMerge S X Y) ≤
        Real.exp D₀ * Cd * (2 * ρ) ^ 2 * ∫ Y in E,
          (∑ k ∈ S, ∑ a' : Fin d, (CoordinateGradient f (blockMerge S X Y) (k, a')) ^ 2) *
            W (blockMerge S X Y)) ∧
    ∀ Y ∈ E, ((2 * ρ) ^ d) ^ S.card * W (blockMerge S X Y) ≤
      Real.exp D₀ * Cd * ∫ Y' in E, W (blockMerge S X Y') := by
  intro W E
  have hgm := measurable_rieszKernel hd a hs0.le hsd ha
  have hgeven : ∀ x, RieszKernel d s a 0 (-x) = RieszKernel d s a 0 x := by
    obtain ⟨c0, -, hc0⟩ := RieszL1Foundation d hd s a hs0.le hsd ha
    exact (hc0 0 le_rfl).2.2.2.1
  have hqm : Measurable fun y => Real.exp (b y) := hbm.exp
  have hWm : Measurable W := TorusKernel.gibbsWeight_measurable _ _ hgm hqm β
  set q : UnitAddTorus (Fin d) → ℝ := fun y => Real.exp (b y) with hq
  set A : ℝ := β * (N : ℝ)⁻¹ * localCoeff d s a * (2 * ρ) ^ (-s) with hA
  have hA0 : 0 ≤ A := by
    have := localCoeff_pos d s a hs0 hsd ha
    positivity
  set m : EuclideanSpace ℝ (Fin S.card × Fin d) → ℝ :=
    fun Y => blockMult s a β q S X (chartT c ρ Y) * outConst s a β q S X with hmdef
  have hm : Measurable m :=
    ((measurable_blockMult hd hs0.le hsd ha β hqm S X).comp (measurable_chartT c ρ)).mul_const _
  have hm0 : ∀ Y, 0 < m Y := fun Y => mul_pos (blockMult_exp_pos b S X _) (outConst_exp_pos b S X)
  have hosc' : ∀ y ∈ box01 S.card d, ∀ y' ∈ box01 S.card d, m y ≤ Real.exp D₀ * m y' := by
    intro y hy y' hy'
    have h := hosc _ (chartT_mem c hρ hy) _ (chartT_mem c hρ hy')
    have h0 := (outConst_exp_pos (s := s) (a := a) (β := β) b S X).le
    calc m y ≤ Real.exp D₀ * blockMult s a β q S X (chartT c ρ y') * outConst s a β q S X :=
          mul_le_mul_of_nonneg_right h h0
      _ = Real.exp D₀ * m y' := by rw [hmdef]; ring
  have hcond' : A * (S.card : ℝ) ^ (2 * s + 3 + 1) ≤ localCoeff d s a := by rw [hA]; exact hcond
  obtain ⟨hP, hD⟩ := hCd S.card hS A hA0 hcond' m D₀ hm hm0 hosc'
  have hW : ∀ Y, W (blockLift S X (chartT c ρ Y)) = Real.exp (-rieszInteraction A s Y) * m Y :=
    fun Y => gibbsWeight_affine hgeven β q S X c hρ Y
  set κ : ℝ := (2 * ρ) ^ Fintype.card (Fin S.card × Fin d) with hκ
  have hκ0 : 0 < κ := by positivity
  constructor
  · intro f hf hsym
    have hfm : Measurable f := (smoothCore_lift hf).2.1
    have hgr : Measurable fun Z : Configuration d N =>
        ∑ k ∈ S, ∑ a : Fin d, (CoordinateGradient f Z (k, a)) ^ 2 :=
      Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun a _ =>
        (measurable_coordinateGradient_apply hf (k, a)).pow_const 2
    rw [setIntegral_mobileEvent S X c hρ hρ1 (fun Z => f Z * W Z) (hfm.mul hWm),
      setIntegral_mobileEvent S X c hρ hρ1 (fun Z => W Z) hWm, mul_div_mul_left _ _ hκ0.ne']
    set μ := (∫ Y in box01 S.card d, f (blockLift S X (chartT c ρ Y)) *
        W (blockLift S X (chartT c ρ Y))) /
      ∫ Y in box01 S.card d, W (blockLift S X (chartT c ρ Y)) with hμ
    rw [setIntegral_mobileEvent S X c hρ hρ1 (fun Z => (f Z - μ) ^ 2 * W Z)
        (((hfm.sub measurable_const).pow_const 2).mul hWm),
      setIntegral_mobileEvent S X c hρ hρ1 (fun Z => (∑ k ∈ S, ∑ a : Fin d,
        (CoordinateGradient f Z (k, a)) ^ 2) * W Z) (hgr.mul hWm)]
    simp only [hW] at hμ ⊢
    set F : EuclideanSpace ℝ (Fin S.card × Fin d) → ℝ :=
      fun Y => f (blockLift S X (chartT c ρ Y)) with hF
    have hFC : ContDiff ℝ 1 F := (gradient_blockLift_affine hf S X c hρ 0).1
    have key := hP F hFC (fun σ x => symm_blockLift_affine hsym S X c ρ σ x)
    have hg : ∀ Y, ‖gradient F Y‖ ^ 2 = (2 * ρ) ^ 2 * ∑ k ∈ S, ∑ a : Fin d,
        (CoordinateGradient f (blockLift S X (chartT c ρ Y)) (k, a)) ^ 2 :=
      fun Y => (gradient_blockLift_affine hf S X c hρ Y).2
    simp only [hg] at key
    rw [← hμ] at key
    have e : ∫ Y in box01 S.card d, (2 * ρ) ^ 2 * (∑ k ∈ S, ∑ a : Fin d,
        (CoordinateGradient f (blockLift S X (chartT c ρ Y)) (k, a)) ^ 2) *
          (Real.exp (-rieszInteraction A s Y) * m Y) =
        (2 * ρ) ^ 2 * ∫ Y in box01 S.card d, (∑ k ∈ S, ∑ a : Fin d,
          (CoordinateGradient f (blockLift S X (chartT c ρ Y)) (k, a)) ^ 2) *
            (Real.exp (-rieszInteraction A s Y) * m Y) := by
      rw [← integral_const_mul]
      congr 1; funext Y; ring
    rw [e] at key
    calc κ * ∫ Y in box01 S.card d, (F Y - μ) ^ 2 * (Real.exp (-rieszInteraction A s Y) * m Y)
        ≤ κ * (Real.exp D₀ * Cd * ((2 * ρ) ^ 2 * ∫ Y in box01 S.card d,
          (∑ k ∈ S, ∑ a : Fin d, (CoordinateGradient f (blockLift S X (chartT c ρ Y)) (k, a)) ^ 2) *
            (Real.exp (-rieszInteraction A s Y) * m Y))) :=
          mul_le_mul_of_nonneg_left key hκ0.le
      _ = _ := by ring
  · intro Y hY
    have hY' : Y ∈ blockBoxEvent S (fun a => cRep c a - ρ) (fun _ => 2 * ρ) := by
      rw [← mobileEvent_eq S c hρ.le]; exact hY
    obtain ⟨y, hy, hyY⟩ := hY'
    have hmerge : blockMerge S X Y = blockLift S X y := by
      rw [blockMerge_eq_blockInsert, ← hyY]; rfl
    have hybox : y ∈ boxConfig (n := S.card) (fun a => cRep c a - ρ) (fun _ => 2 * ρ) := hy
    set Y₀ : EuclideanSpace ℝ (Fin S.card × Fin d) :=
      (2 * ρ)⁻¹ • (y - shiftVec (fun a => cRep c a - ρ)) with hY₀
    have hT : chartT c ρ Y₀ = y := by
      rw [chartT, hY₀, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]; abel
    have hY₀box : Y₀ ∈ box01 S.card d := by
      have h := (mem_box_affine (n := S.card) (b := fun a => cRep c a - ρ)
        (L := fun _ => 2 * ρ) (by linarith : (0 : ℝ) < 2 * ρ) Y₀).1 (by
          rw [← chartT, hT]; exact hybox)
      have e : (fun _ : Fin d => 2 * ρ / (2 * ρ)) = fun _ => (1 : ℝ) :=
        funext fun _ => div_self (by positivity)
      rw [e] at h; exact h
    have hd' := hD Y₀ hY₀box
    rw [← hW, hT] at hd'
    rw [setIntegral_mobileEvent S X c hρ hρ1 (fun Z => W Z) hWm, hmerge]
    simp only [hW]
    have hκe : ((2 * ρ) ^ d) ^ S.card = κ := by
      rw [hκ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← pow_mul, Nat.mul_comm d]
    rw [hκe]
    calc κ * W (blockLift S X y) ≤ κ * (Real.exp D₀ * Cd * ∫ y' in box01 S.card d,
          Real.exp (-rieszInteraction A s y') * m y') := mul_le_mul_of_nonneg_left hd' hκ0.le
      _ = _ := by ring

end RieszPoincare.Providers.SmoothCase.MicroDilute
