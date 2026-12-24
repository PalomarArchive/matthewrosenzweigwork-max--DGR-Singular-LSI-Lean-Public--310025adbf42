module

public import Mathlib
public import UniformLSI.Lib.ReplGap.Basic

/-!
# Replacement dynamics: detailed balance and the energy identity

The one-site pair formula for `P`, detailed balance of each one-site replacement move, the
energy identity `𝓔_J(f) = ½ ∑_i P ∫ w_i (f(X^{i→z}) - f)² = ∑_i P[Z_i Var_{ν_i} f]`, the bounds
`e^{-Bq⁺‖g‖₁} ≤ Z_i ≤ 1`, and `P[(L_J f)²] ≤ 4N² P[f²]`.
-/

@[expose] public section

open MeasureTheory Filter

namespace UniformLSI.Lib.ReplGap

open UniformLSI UniformLSI.Lib.CondPI

/-! ### Weighted quadratic identities on a probability space -/

section Weighted

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

theorem integral_weight_sq_sub' {w G : α → ℝ} (hw : BM w) (hG : BM G) (c : ℝ) :
    ∫ x, w x * (G x - c) ^ 2 ∂μ =
      ∫ x, w x * G x ^ 2 ∂μ - 2 * c * ∫ x, w x * G x ∂μ + c ^ 2 * ∫ x, w x ∂μ := by
  have h1 : (fun x => w x * (G x - c) ^ 2) =
      fun x => (w x * G x ^ 2 - 2 * c * (w x * G x)) + c ^ 2 * w x := by
    funext x; ring
  rw [h1, integral_add ((hw.mul (hG.pow 2)).sub ((hw.mul hG).const_mul _)).integrable
      (hw.const_mul _).integrable,
    integral_sub (hw.mul (hG.pow 2)).integrable ((hw.mul hG).const_mul _).integrable,
    integral_const_mul, integral_const_mul]

theorem integral_weight_quad {w G : α → ℝ} (hw : BM w) (hG : BM G) (A B C : ℝ) :
    ∫ x, w x * (A - 2 * G x * B + G x ^ 2 * C) ∂μ =
      A * ∫ x, w x ∂μ - 2 * B * ∫ x, w x * G x ∂μ + C * ∫ x, w x * G x ^ 2 ∂μ := by
  have h1 : (fun x => w x * (A - 2 * G x * B + G x ^ 2 * C)) =
      fun x => (A * w x - 2 * B * (w x * G x)) + C * (w x * G x ^ 2) := by
    funext x; ring
  rw [h1, integral_add ((hw.const_mul _).sub ((hw.mul hG).const_mul _)).integrable
      ((hw.mul (hG.pow 2)).const_mul _).integrable,
    integral_sub (hw.const_mul _).integrable ((hw.mul hG).const_mul _).integrable,
    integral_const_mul, integral_const_mul, integral_const_mul]

theorem sq_integral_weight_le {w G : α → ℝ} (hw : BM w) (hw0 : ∀ x, 0 ≤ w x) (hG : BM G)
    (hZ : 0 < ∫ x, w x ∂μ) :
    (∫ x, w x * G x ∂μ) ^ 2 ≤ (∫ x, w x ∂μ) * ∫ x, w x * G x ^ 2 ∂μ := by
  have h0 : 0 ≤ ∫ x, w x * (G x - (∫ x, w x * G x ∂μ) / ∫ x, w x ∂μ) ^ 2 ∂μ :=
    integral_nonneg fun x => mul_nonneg (hw0 x) (sq_nonneg _)
  rw [integral_weight_sq_sub' hw hG] at h0
  generalize ∫ x, w x ∂μ = Z at *
  generalize ∫ x, w x * G x ∂μ = m1 at *
  generalize ∫ x, w x * G x ^ 2 ∂μ = m2 at *
  have e : m2 - 2 * (m1 / Z) * m1 + (m1 / Z) ^ 2 * Z = (Z * m2 - m1 ^ 2) / Z := by
    field_simp
    ring
  rw [e] at h0
  have h2 := mul_nonneg h0 hZ.le
  rw [div_mul_cancel₀ _ hZ.ne'] at h2
  linarith

/-- `∫∫ w(x) w(z) (G z - G x)² = 2 (Z m₂ - m₁²)`. -/
theorem integral_integral_weight_sq {w G : α → ℝ} (hw : BM w) (hG : BM G) :
    ∫ x, ∫ z, w x * w z * (G z - G x) ^ 2 ∂μ ∂μ =
      2 * ((∫ x, w x ∂μ) * ∫ x, w x * G x ^ 2 ∂μ - (∫ x, w x * G x ∂μ) ^ 2) := by
  have h1 : ∀ x, ∫ z, w x * w z * (G z - G x) ^ 2 ∂μ =
      w x * ((∫ z, w z * G z ^ 2 ∂μ) - 2 * G x * (∫ z, w z * G z ∂μ) +
        G x ^ 2 * ∫ z, w z ∂μ) := fun x => by
    simp_rw [mul_assoc (w x)]
    rw [integral_const_mul, integral_weight_sq_sub' hw hG]
  simp_rw [h1]
  rw [integral_weight_quad hw hG]
  ring

end Weighted

variable {d N : ℕ}

/-! ### The bounds on `Z_i` -/

section Bounds

variable {g : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ} {qp : ℝ}

theorem siteZ_bounds' (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hgi : Integrable g (torusHaar d)) {B : ℝ} (hβ0 : 0 ≤ β) (hβB : β ≤ B)
    (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i z, 0 ≤ q i z) (hqle : ∀ i z, q i z ≤ qp)
    (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1) (X : Config d N) (i : Fin N) :
    Real.exp (-(B * qp * ∫ x, g x ∂torusHaar d)) ≤ siteZ g β q X i ∧ siteZ g β q X i ≤ 1 := by
  have hw : BM (fun z => siteWeight g β q X i z) :=
    (bm_siteWeight hgm hg0 hβ0 hqm hq0 hqle i).comp (measurable_prodMk_left (x := X))
  have hqi : Integrable (q i) (torusHaar d) :=
    BM.integrable ⟨hqm i, qp, fun z => by rw [abs_of_nonneg (hq0 i z)]; exact hqle i z⟩
  refine ⟨?_, ?_⟩
  swap
  · calc siteZ g β q X i ≤ ∫ z, q i z ∂torusHaar d := by
          unfold siteZ
          exact integral_mono hw.integrable hqi fun z => siteWeight_le hg0 hβ0 hq0 X i z
      _ = 1 := hq1 i
  have hqp : 0 ≤ qp := (hq0 i 0).trans (hqle i 0)
  have hgI : 0 ≤ ∫ x, g x ∂torusHaar d := integral_nonneg hg0
  have hgx : ∀ x : Torus d, Integrable (fun z => g (z - x)) (torusHaar d) := fun x =>
    hgi.comp_sub_right x
  have hqgx : ∀ x : Torus d, Integrable (fun z => q i z * g (z - x)) (torusHaar d) := fun x =>
    (hgx x).bdd_mul (hqm i).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hq0 i z)]; exact hqle i z)
  have hqUe : (fun z => q i z * sitePot g β X i z) =
      fun z => β / N * ∑ j ∈ Finset.univ.erase i, q i z * g (z - X j) := by
    funext z
    simp only [sitePot, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hqU : Integrable (fun z => q i z * sitePot g β X i z) (torusHaar d) := by
    rw [hqUe]
    exact (integrable_finsetSum _ fun j _ => hqgx (X j)).const_mul _
  obtain ⟨a, ha_def⟩ : ∃ a, a = ∫ z, q i z * sitePot g β X i z ∂torusHaar d := ⟨_, rfl⟩
  have ha : a ≤ B * qp * ∫ x, g x ∂torusHaar d := by
    rw [ha_def, hqUe, integral_const_mul, integral_finsetSum _ fun j _ => hqgx (X j)]
    have h1 : ∀ j, ∫ z, q i z * g (z - X j) ∂torusHaar d ≤ qp * ∫ x, g x ∂torusHaar d :=
      fun j => by
        rw [← integral_sub_right_eq_self g (X j), ← integral_const_mul]
        exact integral_mono (hqgx (X j)) ((hgx (X j)).const_mul qp) fun z =>
          mul_le_mul_of_nonneg_right (hqle i z) (hg0 _)
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos i).ne'
    calc β / N * ∑ j ∈ Finset.univ.erase i, ∫ z, q i z * g (z - X j) ∂torusHaar d
        ≤ β / N * ∑ _j : Fin N, qp * ∫ x, g x ∂torusHaar d := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hβ0 (Nat.cast_nonneg _))
          exact (Finset.sum_le_sum fun j _ => h1 j).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ => mul_nonneg hqp hgI)
      _ = β * (qp * ∫ x, g x ∂torusHaar d) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
      _ ≤ B * qp * ∫ x, g x ∂torusHaar d := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hβB (mul_nonneg hqp hgI)
  have hpt : ∀ z, q i z * (Real.exp (-a) * (1 + a)) -
      Real.exp (-a) * (q i z * sitePot g β X i z) ≤ siteWeight g β q X i z := fun z => by
    have h := Real.add_one_le_exp (a - sitePot g β X i z)
    have h2 : Real.exp (-a) * (a - sitePot g β X i z + 1) ≤
        Real.exp (-sitePot g β X i z) := by
      calc Real.exp (-a) * (a - sitePot g β X i z + 1)
          ≤ Real.exp (-a) * Real.exp (a - sitePot g β X i z) :=
            mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
        _ = Real.exp (-sitePot g β X i z) := by rw [← Real.exp_add]; ring_nf
    calc q i z * (Real.exp (-a) * (1 + a)) - Real.exp (-a) * (q i z * sitePot g β X i z)
        = q i z * (Real.exp (-a) * (a - sitePot g β X i z + 1)) := by ring
      _ ≤ q i z * Real.exp (-sitePot g β X i z) := mul_le_mul_of_nonneg_left h2 (hq0 i z)
  have hint : ∫ z, (q i z * (Real.exp (-a) * (1 + a)) -
      Real.exp (-a) * (q i z * sitePot g β X i z)) ∂torusHaar d = Real.exp (-a) := by
    rw [integral_sub (hqi.mul_const _) (hqU.const_mul _), integral_mul_const, integral_const_mul,
      hq1 i, ← ha_def]
    ring
  have hlow : Real.exp (-a) ≤ siteZ g β q X i := by
    rw [← hint]
    unfold siteZ
    exact integral_mono ((hqi.mul_const _).sub (hqU.const_mul _)) hw.integrable hpt
  exact (Real.exp_le_exp.2 (neg_le_neg ha)).trans hlow

end Bounds

/-! ### Standing hypotheses: derived facts -/

namespace Std

variable {g : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ} {qp : ℝ}

theorem of (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hge : ∀ x, g (-x) = g x)
    (hgi : Integrable g (torusHaar d)) (hβ : 0 ≤ β) (hqm : ∀ i, Measurable (q i))
    (hq : ∀ i z, 0 ≤ q i z ∧ q i z ≤ qp) (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1) :
    Std g β q qp :=
  ⟨hgm, hg0, hge, hgi, hβ, hqm, fun i z => (hq i z).1, fun i z => (hq i z).2, hq1⟩

theorem isProb (hs : Std g β q qp) : IsProbabilityMeasure (repLaw g β q) :=
  repLaw_isProbability' hs.gm hs.g0 hs.β0 hs.qm hs.q0 hs.qle hs.q1

theorem bm_w (hs : Std g β q qp) (X : Config d N) (i : Fin N) :
    BM (fun z => siteWeight g β q X i z) :=
  (bm_siteWeight hs.gm hs.g0 hs.β0 hs.qm hs.q0 hs.qle i).comp (measurable_prodMk_left (x := X))

theorem siteZ_pos (hs : Std g β q qp) (X : Config d N) (i : Fin N) : 0 < siteZ g β q X i :=
  (Real.exp_pos _).trans_le
    (siteZ_bounds' (B := β) hs.gm hs.g0 hs.gi hs.β0 le_rfl hs.qm hs.q0 hs.qle hs.q1 X i).1

theorem siteZ_le_one (hs : Std g β q qp) (X : Config d N) (i : Fin N) : siteZ g β q X i ≤ 1 :=
  (siteZ_bounds' (B := β) hs.gm hs.g0 hs.gi hs.β0 le_rfl hs.qm hs.q0 hs.qle hs.q1 X i).2

theorem bm_siteZ (hs : Std g β q qp) (i : Fin N) : BM (fun X : Config d N => siteZ g β q X i) :=
  (bm_siteWeight hs.gm hs.g0 hs.β0 hs.qm hs.q0 hs.qle i).integral_right

end Std

/-! ### The one-site functional `∫_P ∫ w_i Φ(X, X^{i→z})` -/

/-- `∫_P ∫ w_i(X, z) Φ(X, X^{i→z}) dm(z) dP(X)`. -/
noncomputable def siteInt (g : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ) (i : Fin N)
    (Φ : Config d N → Config d N → ℝ) : ℝ :=
  ∫ X, ∫ z, siteWeight g β q X i z * Φ X (Function.update X i z) ∂torusHaar d ∂repLaw g β q

section SiteInt

variable {g : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ} {qp : ℝ}

theorem bm_siteIntegrand (hs : Std g β q qp) (i : Fin N) {Φ : Config d N → Config d N → ℝ}
    (hΦ : BM (Function.uncurry Φ)) :
    BM (fun p : Config d N × Torus d =>
      siteWeight g β q p.1 i p.2 * Φ p.1 (Function.update p.1 i p.2)) :=
  (bm_siteWeight hs.gm hs.g0 hs.β0 hs.qm hs.q0 hs.qle i).mul
    (hΦ.comp (measurable_fst.prodMk (measurable_update_pair i)))

theorem bm_siteInner (hs : Std g β q qp) (i : Fin N) {Φ : Config d N → Config d N → ℝ}
    (hΦ : BM (Function.uncurry Φ)) :
    BM (fun X => ∫ z, siteWeight g β q X i z * Φ X (Function.update X i z) ∂torusHaar d) :=
  (bm_siteIntegrand hs i hΦ).integral_right

theorem integrable_siteInner (hs : Std g β q qp) (i : Fin N) {Φ : Config d N → Config d N → ℝ}
    (hΦ : BM (Function.uncurry Φ)) (X : Config d N) :
    Integrable (fun z => siteWeight g β q X i z * Φ X (Function.update X i z)) (torusHaar d) :=
  ((bm_siteIntegrand hs i hΦ).comp (measurable_prodMk_left (x := X))).integrable

theorem siteInt_congr {i : Fin N} {Φ Ψ : Config d N → Config d N → ℝ}
    (h : ∀ X Y, Φ X Y = Ψ X Y) : siteInt g β q i Φ = siteInt g β q i Ψ := by
  have : Φ = Ψ := funext fun X => funext fun Y => h X Y
  rw [this]

theorem siteInt_add (hs : Std g β q qp) (i : Fin N) {Φ Ψ : Config d N → Config d N → ℝ}
    (hΦ : BM (Function.uncurry Φ)) (hΨ : BM (Function.uncurry Ψ)) :
    siteInt g β q i (fun X Y => Φ X Y + Ψ X Y) = siteInt g β q i Φ + siteInt g β q i Ψ := by
  have := hs.isProb
  unfold siteInt
  rw [← integral_add (bm_siteInner hs i hΦ).integrable (bm_siteInner hs i hΨ).integrable]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [mul_add]
  exact integral_add (integrable_siteInner hs i hΦ X) (integrable_siteInner hs i hΨ X)

theorem siteInt_neg (i : Fin N) (Φ : Config d N → Config d N → ℝ) :
    siteInt g β q i (fun X Y => -Φ X Y) = -siteInt g β q i Φ := by
  unfold siteInt
  simp only [mul_neg, integral_neg]

theorem siteInt_const_mul (i : Fin N) (c : ℝ) (Φ : Config d N → Config d N → ℝ) :
    siteInt g β q i (fun X Y => c * Φ X Y) = c * siteInt g β q i Φ := by
  unfold siteInt
  have : ∀ X z, siteWeight g β q X i z * (c * Φ X (Function.update X i z)) =
      c * (siteWeight g β q X i z * Φ X (Function.update X i z)) := fun X z => by ring
  simp_rw [this, integral_const_mul]

theorem siteInt_sub (hs : Std g β q qp) (i : Fin N) {Φ Ψ : Config d N → Config d N → ℝ}
    (hΦ : BM (Function.uncurry Φ)) (hΨ : BM (Function.uncurry Ψ)) :
    siteInt g β q i (fun X Y => Φ X Y - Ψ X Y) = siteInt g β q i Φ - siteInt g β q i Ψ := by
  have hΨ' : BM (Function.uncurry fun X Y => -Ψ X Y) := hΨ.neg
  rw [siteInt_congr (Ψ := fun X Y => Φ X Y + -Ψ X Y) fun X Y => sub_eq_add_neg _ _,
    siteInt_add hs i hΦ hΨ', siteInt_neg, sub_eq_add_neg]

theorem siteInt_left (i : Fin N) (h : Config d N → ℝ) :
    siteInt g β q i (fun X _ => h X) = ∫ X, siteZ g β q X i * h X ∂repLaw g β q := by
  unfold siteInt siteZ
  simp_rw [integral_mul_const]

/-- One-site disintegration of `P`. -/
theorem integral_repLaw_site (hs : Std g β q qp) (i : Fin N) {h : Config d N → ℝ} (hh : BM h) :
    ∫ X, h X ∂repLaw g β q =
      (∫ X, restW g β q i X *
        ∫ z, siteWeight g β q X i z * h (Function.update X i z) ∂torusHaar d
          ∂configHaar d N) / Zp g β q := by
  rw [integral_repLaw hs.gm hs.g0 hs.β0 hs.qm hs.q0 hs.qle hs.q1,
    integral_update i (((bm_gibbsWeight hs.gm hs.g0 hs.β0 hs.qm hs.q0 hs.qle).mul hh).integrable)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [gibbsWeight_update hs.ge]
  ring

/-- The pair formula: `∫_P ∫ w Φ(X, X^{i→z}) = Zp⁻¹ ∫ R_i ∫∫ w(x) w(z) Φ(X^{i→x}, X^{i→z})`. -/
theorem siteInt_eq (hs : Std g β q qp) (i : Fin N) {Φ : Config d N → Config d N → ℝ}
    (hΦ : BM (Function.uncurry Φ)) :
    siteInt g β q i Φ =
      (∫ X, restW g β q i X * ∫ x, ∫ z, siteWeight g β q X i x * siteWeight g β q X i z *
        Φ (Function.update X i x) (Function.update X i z) ∂torusHaar d ∂torusHaar d
          ∂configHaar d N) / Zp g β q := by
  unfold siteInt
  rw [integral_repLaw_site hs i (bm_siteInner hs i hΦ)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [siteWeight_update_self, Function.update_idem]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  ring

theorem integral_integral_comm_of_bm {F : Torus d → Torus d → ℝ}
    (hF : BM (Function.uncurry F)) :
    ∫ x, ∫ z, F x z ∂torusHaar d ∂torusHaar d = ∫ x, ∫ z, F z x ∂torusHaar d ∂torusHaar d :=
  integral_integral_swap hF.integrable

/-- Detailed balance of the `i`-th replacement move. -/
theorem siteInt_swap (hs : Std g β q qp) (i : Fin N) {Φ : Config d N → Config d N → ℝ}
    (hΦ : BM (Function.uncurry Φ)) :
    siteInt g β q i Φ = siteInt g β q i (fun X Y => Φ Y X) := by
  have hΦ' : BM (Function.uncurry fun X Y => Φ Y X) := hΦ.comp measurable_swap
  rw [siteInt_eq hs i hΦ, siteInt_eq hs i hΦ']
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only
  congr 1
  have hw := hs.bm_w X i
  have hup : Measurable fun z : Torus d => Function.update X i z := measurable_update X
  have hF : BM (Function.uncurry fun x z : Torus d => siteWeight g β q X i x *
      siteWeight g β q X i z * Φ (Function.update X i z) (Function.update X i x)) :=
    ((hw.comp measurable_fst).mul (hw.comp measurable_snd)).mul
      (hΦ.comp ((hup.comp measurable_snd).prodMk (hup.comp measurable_fst)))
  rw [integral_integral_comm_of_bm hF]
  refine integral_congr_ae (Eventually.of_forall fun x =>
    integral_congr_ae (Eventually.of_forall fun z => ?_))
  simp only
  ring

end SiteInt

/-! ### One-site conditional: variance formula -/

section SiteVar

variable {g : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ} {qp : ℝ}

theorem integral_siteCond (hs : Std g β q qp) (X : Config d N) (i : Fin N) (h : Torus d → ℝ) :
    ∫ Y, h (Y 0) ∂siteCond g β q X i =
      (∫ z, siteWeight g β q X i z * h z ∂torusHaar d) / siteZ g β q X i := by
  have hZ : condZ (q i) (sitePot g β X i) = siteZ g β q X i := by
    unfold condZ siteZ siteWeight
    exact integral_config_one (fun z => q i z * Real.exp (-sitePot g β X i z))
  have hZ0 : 0 ≤ siteZ g β q X i := (hs.siteZ_pos X i).le
  have hm : Measurable fun Y : Config d 1 => ENNReal.ofReal
      (q i (Y 0) * Real.exp (-sitePot g β X i (Y 0)) / condZ (q i) (sitePot g β X i)) :=
    ENNReal.measurable_ofReal.comp
      (Measurable.div_const ((hs.bm_w X i).1.comp (measurable_pi_apply 0)) _)
  unfold siteCond condRef
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul]
  rw [integral_config_one (fun z => (ENNReal.ofReal (q i z * Real.exp (-sitePot g β X i z) /
    condZ (q i) (sitePot g β X i))).toReal * h z), hZ, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (div_nonneg (siteWeight_nonneg hs.q0 X i z) hZ0 :
    0 ≤ q i z * Real.exp (-sitePot g β X i z) / siteZ g β q X i)]
  unfold siteWeight
  ring

theorem siteVar_update_self (f : Config d N → ℝ) (X : Config d N) (i : Fin N) (x : Torus d) :
    siteVar g β q f (Function.update X i x) i = siteVar g β q f X i := by
  have : sitePot g β (Function.update X i x) i = sitePot g β X i :=
    funext (sitePot_update_self X i x)
  unfold siteVar siteCond
  simp only [Function.update_idem, this]

/-- `Z² Var_ν(f) = Z m₂ - m₁²`. -/
theorem siteZ_sq_mul_siteVar (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f)
    (X : Config d N) (i : Fin N) :
    siteZ g β q X i ^ 2 * siteVar g β q f X i =
      siteZ g β q X i * ∫ z, siteWeight g β q X i z * f (Function.update X i z) ^ 2 ∂torusHaar d -
        (∫ z, siteWeight g β q X i z * f (Function.update X i z) ∂torusHaar d) ^ 2 := by
  have hZ := hs.siteZ_pos X i
  have hF : BM (fun z => f (Function.update X i z)) := hf.comp (measurable_update X)
  have e1 := integral_siteCond hs X i (fun z => f (Function.update X i z))
  have e2 := integral_siteCond hs X i (fun z => (f (Function.update X i z) -
    (∫ z, siteWeight g β q X i z * f (Function.update X i z) ∂torusHaar d) /
      siteZ g β q X i) ^ 2)
  unfold siteVar
  rw [e1, e2, integral_weight_sq_sub' (hs.bm_w X i) hF,
    show (∫ x, siteWeight g β q X i x ∂torusHaar d) = siteZ g β q X i from rfl]
  field_simp
  ring

theorem siteVar_nonneg (f : Config d N → ℝ) (X : Config d N) (i : Fin N) :
    0 ≤ siteVar g β q f X i :=
  integral_nonneg fun _ => sq_nonneg _

theorem Std.bm_Zvar (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) (i : Fin N) :
    BM (fun X => siteZ g β q X i * siteVar g β q f X i) := by
  have hm1 : BM (fun X => ∫ z, siteWeight g β q X i z * f (Function.update X i z) ∂torusHaar d) :=
    bm_siteInner hs i (Φ := fun _ Y => f Y) (hf.comp measurable_snd)
  have hm2 : BM (fun X =>
      ∫ z, siteWeight g β q X i z * f (Function.update X i z) ^ 2 ∂torusHaar d) :=
    bm_siteInner hs i (Φ := fun _ Y => f Y ^ 2) ((hf.pow 2).comp measurable_snd)
  have hmZ := hs.bm_siteZ i
  have heq : ∀ X, siteZ g β q X i * siteVar g β q f X i =
      (∫ z, siteWeight g β q X i z * f (Function.update X i z) ^ 2 ∂torusHaar d) -
        (∫ z, siteWeight g β q X i z * f (Function.update X i z) ∂torusHaar d) ^ 2 /
          siteZ g β q X i := fun X => by
    have h := siteZ_sq_mul_siteVar hs hf X i
    have hZ := hs.siteZ_pos X i
    calc siteZ g β q X i * siteVar g β q f X i
        = siteZ g β q X i ^ 2 * siteVar g β q f X i / siteZ g β q X i := by
          rw [eq_div_iff hZ.ne']; ring
      _ = _ := by rw [h, sub_div, mul_div_cancel_left₀ _ hZ.ne']
  obtain ⟨C, hC⟩ := hm2.2
  refine ⟨?_, C, fun X => ?_⟩
  · rw [show (fun X => siteZ g β q X i * siteVar g β q f X i) = _ from funext heq]
    exact hm2.1.sub ((hm1.1.pow_const 2).div hmZ.1)
  · rw [abs_of_nonneg (mul_nonneg (hs.siteZ_pos X i).le (siteVar_nonneg f X i)), heq X]
    have h1 := div_nonneg (sq_nonneg
      (∫ z, siteWeight g β q X i z * f (Function.update X i z) ∂torusHaar d))
      (hs.siteZ_pos X i).le
    have h2 := le_abs_self
      (∫ z, siteWeight g β q X i z * f (Function.update X i z) ^ 2 ∂torusHaar d)
    linarith [hC X]

/-- `∫_P ∫ w_i (f(X^{i→z}) - f(X))² = 2 P[Z_i Var_{ν_i}(f)]`. -/
theorem siteInt_sq (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) (i : Fin N) :
    siteInt g β q i (fun X Y => (f Y - f X) ^ 2) =
      2 * ∫ X, siteZ g β q X i * siteVar g β q f X i ∂repLaw g β q := by
  have hΦ : BM (Function.uncurry fun X Y : Config d N => (f Y - f X) ^ 2) :=
    ((hf.comp measurable_snd).sub (hf.comp measurable_fst)).pow 2
  rw [siteInt_eq hs i hΦ, integral_repLaw_site hs i (hs.bm_Zvar hf i), ← mul_div_assoc,
    ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [siteZ_update_self, siteVar_update_self]
  rw [integral_mul_const,
    show (∫ x, siteWeight g β q X i x ∂torusHaar d) = siteZ g β q X i from rfl]
  have h2 : ∫ x, ∫ z, siteWeight g β q X i x * siteWeight g β q X i z *
      (f (Function.update X i z) - f (Function.update X i x)) ^ 2 ∂torusHaar d ∂torusHaar d =
      2 * (siteZ g β q X i * ∫ z, siteWeight g β q X i z * f (Function.update X i z) ^ 2
        ∂torusHaar d -
        (∫ z, siteWeight g β q X i z * f (Function.update X i z) ∂torusHaar d) ^ 2) :=
    integral_integral_weight_sq (hs.bm_w X i) (hf.comp (measurable_update X))
  rw [h2, ← siteZ_sq_mul_siteVar hs hf X i]
  ring

end SiteVar

/-! ### The energy identity -/

section Energy

variable {g : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ} {qp : ℝ}

theorem Std.bm_jumpGen (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) :
    BM (jumpGen g β q f) :=
  BM.sum _ fun i _ => bm_siteInner hs i (Φ := fun X Y => f Y - f X)
    ((hf.comp measurable_snd).sub (hf.comp measurable_fst))

theorem integral_mul_jumpGen (hs : Std g β q qp) {f h : Config d N → ℝ} (hf : BM f)
    (hh : BM h) :
    ∫ X, h X * jumpGen g β q f X ∂repLaw g β q =
      ∑ i, siteInt g β q i (fun X Y => h X * (f Y - f X)) := by
  have := hs.isProb
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)), Integrable (fun X => h X *
      ∫ z, siteWeight g β q X i z * (f (Function.update X i z) - f X) ∂torusHaar d)
      (repLaw g β q) := fun i _ =>
    (hh.mul (bm_siteInner hs i (Φ := fun X Y => f Y - f X)
      ((hf.comp measurable_snd).sub (hf.comp measurable_fst)))).integrable
  unfold jumpGen
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  ring

theorem siteInt_comm (hs : Std g β q qp) {f h : Config d N → ℝ} (hf : BM f) (hh : BM h)
    (i : Fin N) :
    siteInt g β q i (fun X Y => h X * (f Y - f X)) =
      siteInt g β q i (fun X Y => f X * (h Y - h X)) := by
  have b1 : BM (Function.uncurry fun X Y : Config d N => h X * f Y) :=
    (hh.comp measurable_fst).mul (hf.comp measurable_snd)
  have b2 : BM (Function.uncurry fun X _ : Config d N => h X * f X) :=
    (hh.comp measurable_fst).mul (hf.comp measurable_fst)
  have b3 : BM (Function.uncurry fun X Y : Config d N => f X * h Y) :=
    (hf.comp measurable_fst).mul (hh.comp measurable_snd)
  have b4 : BM (Function.uncurry fun X _ : Config d N => f X * h X) :=
    (hf.comp measurable_fst).mul (hh.comp measurable_fst)
  calc siteInt g β q i (fun X Y => h X * (f Y - f X))
      = siteInt g β q i (fun X Y => h X * f Y) - siteInt g β q i (fun X _ => h X * f X) := by
        rw [← siteInt_sub hs i b1 b2]; exact siteInt_congr fun X Y => mul_sub _ _ _
    _ = siteInt g β q i (fun X Y => f X * h Y) - siteInt g β q i (fun X _ => f X * h X) := by
        rw [siteInt_swap hs i b1]
        congr 1
        · exact siteInt_congr fun X Y => mul_comm _ _
        · exact siteInt_congr fun X Y => mul_comm _ _
    _ = siteInt g β q i (fun X Y => f X * (h Y - h X)) := by
        rw [← siteInt_sub hs i b3 b4]; exact siteInt_congr fun X Y => (mul_sub _ _ _).symm

theorem siteInt_energy (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) (i : Fin N) :
    siteInt g β q i (fun X Y => f X * (f Y - f X)) =
      -(1 / 2 * siteInt g β q i (fun X Y => (f Y - f X) ^ 2)) := by
  have b1 : BM (Function.uncurry fun X Y : Config d N => f X * (f Y - f X)) :=
    (hf.comp measurable_fst).mul ((hf.comp measurable_snd).sub (hf.comp measurable_fst))
  have b2 : BM (Function.uncurry fun X Y : Config d N => f Y * (f X - f Y)) :=
    (hf.comp measurable_snd).mul ((hf.comp measurable_fst).sub (hf.comp measurable_snd))
  have h1 := siteInt_swap hs i b1
  have h2 := siteInt_add hs i b1 b2
  have h3 : siteInt g β q i (fun X Y => f X * (f Y - f X) + f Y * (f X - f Y)) =
      -siteInt g β q i (fun X Y => (f Y - f X) ^ 2) := by
    rw [← siteInt_neg]; exact siteInt_congr fun X Y => by ring
  have h4 : siteInt g β q i (fun X Y => f Y * (f X - f Y)) =
      siteInt g β q i (fun X Y => f X * (f Y - f X)) := h1.symm
  rw [h4] at h2
  linarith

/-- `𝓔_J(f) = ½ ∑_i ∫_P ∫ w_i (f(X^{i→z}) - f(X))²`. -/
theorem jumpEnergy_eq_half (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) :
    jumpEnergy g β q f = 1 / 2 * ∑ i, siteInt g β q i (fun X Y => (f Y - f X) ^ 2) := by
  unfold jumpEnergy
  rw [integral_mul_jumpGen hs hf hf, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [siteInt_energy hs hf i, neg_neg]

theorem siteInt_sq_nonneg (i : Fin N) (hq0 : ∀ i z, 0 ≤ q i z) (f : Config d N → ℝ) :
    0 ≤ siteInt g β q i (fun X Y => (f Y - f X) ^ 2) :=
  integral_nonneg fun X => integral_nonneg fun z =>
    mul_nonneg (siteWeight_nonneg hq0 X i z) (sq_nonneg _)

theorem Std.jumpEnergy_nonneg (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) :
    0 ≤ jumpEnergy g β q f := by
  rw [jumpEnergy_eq_half hs hf]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => siteInt_sq_nonneg i hs.q0 f)

theorem Std.integral_jumpGen_sq_le (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) :
    ∫ X, jumpGen g β q f X ^ 2 ∂repLaw g β q ≤ 4 * N ^ 2 * ∫ X, f X ^ 2 ∂repLaw g β q := by
  have := hs.isProb
  have b : ∀ i : Fin N, BM (fun X => ∫ z, siteWeight g β q X i z *
      (2 * f (Function.update X i z) ^ 2 + 2 * f X ^ 2) ∂torusHaar d) := fun i =>
    bm_siteInner hs i (Φ := fun X Y => 2 * f Y ^ 2 + 2 * f X ^ 2)
      (((hf.pow 2).comp measurable_snd).const_mul 2 |>.add (((hf.pow 2).comp measurable_fst).const_mul 2))
  have hpt : ∀ X, jumpGen g β q f X ^ 2 ≤ N * ∑ i, ∫ z, siteWeight g β q X i z *
      (2 * f (Function.update X i z) ^ 2 + 2 * f X ^ 2) ∂torusHaar d := fun X => by
    unfold jumpGen
    refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
    have hG : BM (fun z => f (Function.update X i z) - f X) :=
      (hf.comp (measurable_update X)).sub (BM.const _)
    have hw := hs.bm_w X i
    have hcs := sq_integral_weight_le (μ := torusHaar d) hw (siteWeight_nonneg hs.q0 X i) hG
      (hs.siteZ_pos X i)
    have hnn : 0 ≤ ∫ z, siteWeight g β q X i z * (f (Function.update X i z) - f X) ^ 2
        ∂torusHaar d :=
      integral_nonneg fun z => mul_nonneg (siteWeight_nonneg hs.q0 X i z) (sq_nonneg _)
    calc (∫ z, siteWeight g β q X i z * (f (Function.update X i z) - f X) ∂torusHaar d) ^ 2
        ≤ siteZ g β q X i * ∫ z, siteWeight g β q X i z * (f (Function.update X i z) - f X) ^ 2
            ∂torusHaar d := hcs
      _ ≤ 1 * ∫ z, siteWeight g β q X i z * (f (Function.update X i z) - f X) ^ 2
            ∂torusHaar d := mul_le_mul_of_nonneg_right (hs.siteZ_le_one X i) hnn
      _ = ∫ z, siteWeight g β q X i z * (f (Function.update X i z) - f X) ^ 2 ∂torusHaar d :=
          one_mul _
      _ ≤ _ := integral_mono (hw.mul (hG.pow 2)).integrable
          (hw.mul (((hf.comp (measurable_update X)).pow 2).const_mul 2 |>.add
            ((BM.const (f X ^ 2)).const_mul 2))).integrable fun z => by
            refine mul_le_mul_of_nonneg_left ?_ (siteWeight_nonneg hs.q0 X i z)
            nlinarith [sq_nonneg (f (Function.update X i z) + f X)]
  have hR : BM (fun X => (N : ℝ) * ∑ i, ∫ z, siteWeight g β q X i z *
      (2 * f (Function.update X i z) ^ 2 + 2 * f X ^ 2) ∂torusHaar d) :=
    (BM.sum _ fun i _ => b i).const_mul _
  have hZf : ∀ i : Fin N, ∫ X, siteZ g β q X i * f X ^ 2 ∂repLaw g β q ≤
      ∫ X, f X ^ 2 ∂repLaw g β q := fun i =>
    integral_mono ((hs.bm_siteZ i).mul (hf.pow 2)).integrable (hf.pow 2).integrable fun X =>
      mul_le_of_le_one_left (sq_nonneg _) (hs.siteZ_le_one X i)
  have bY : BM (Function.uncurry fun _ Y : Config d N => f Y ^ 2) := (hf.pow 2).comp measurable_snd
  have bX : BM (Function.uncurry fun X _ : Config d N => f X ^ 2) := (hf.pow 2).comp measurable_fst
  have bY2 : BM (Function.uncurry fun _ Y : Config d N => 2 * f Y ^ 2) := bY.const_mul 2
  have bX2 : BM (Function.uncurry fun X _ : Config d N => 2 * f X ^ 2) := bX.const_mul 2
  have hsite : ∀ i : Fin N, siteInt g β q i (fun X Y => 2 * f Y ^ 2 + 2 * f X ^ 2) =
      4 * ∫ X, siteZ g β q X i * f X ^ 2 ∂repLaw g β q := fun i => by
    have hdb : siteInt g β q i (fun _ Y => f Y ^ 2) = siteInt g β q i (fun X _ => f X ^ 2) :=
      (siteInt_swap hs i bX).symm
    rw [siteInt_add hs i bY2 bX2, siteInt_const_mul,
      siteInt_const_mul, hdb, siteInt_left]
    ring
  calc ∫ X, jumpGen g β q f X ^ 2 ∂repLaw g β q
      ≤ ∫ X, (N : ℝ) * ∑ i, ∫ z, siteWeight g β q X i z *
          (2 * f (Function.update X i z) ^ 2 + 2 * f X ^ 2) ∂torusHaar d ∂repLaw g β q :=
        integral_mono ((hs.bm_jumpGen hf).pow 2).integrable hR.integrable hpt
    _ = N * ∑ i, siteInt g β q i (fun X Y => 2 * f Y ^ 2 + 2 * f X ^ 2) := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => (b i).integrable]
        rfl
    _ = N * ∑ i : Fin N, 4 * ∫ X, siteZ g β q X i * f X ^ 2 ∂repLaw g β q := by
        simp_rw [hsite]
    _ ≤ N * ∑ _i : Fin N, 4 * ∫ X, f X ^ 2 ∂repLaw g β q :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hZf i) (by norm_num)) (Nat.cast_nonneg _)
    _ = 4 * N ^ 2 * ∫ X, f X ^ 2 ∂repLaw g β q := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Energy

/-! ### Public statements -/

section Public

variable {g : Torus d → ℝ}

theorem repLaw_isProbability (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hgi : Integrable g (torusHaar d)) {β : ℝ} (hβ : 0 ≤ β)
    {q : Fin N → Torus d → ℝ} {qp : ℝ} (hqm : ∀ i, Measurable (q i))
    (hq : ∀ i z, 0 ≤ q i z ∧ q i z ≤ qp) (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1) :
    IsProbabilityMeasure (repLaw g β q) := by
  -- `hgi` is part of the statement but not needed for this conclusion.
  have _ : Integrable g (torusHaar d) := hgi
  exact repLaw_isProbability' hgm hg0 hβ hqm (fun i z => (hq i z).1) (fun i z => (hq i z).2) hq1

theorem siteZ_bounds (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hgi : Integrable g (torusHaar d)) {β B : ℝ} (hβ0 : 0 ≤ β) (hβB : β ≤ B)
    {q : Fin N → Torus d → ℝ} {qp : ℝ} (hqm : ∀ i, Measurable (q i))
    (hq : ∀ i z, 0 ≤ q i z ∧ q i z ≤ qp) (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1)
    (X : Config d N) (i : Fin N) :
    Real.exp (-(B * qp * ∫ x, g x ∂torusHaar d)) ≤ siteZ g β q X i ∧ siteZ g β q X i ≤ 1 :=
  siteZ_bounds' hgm hg0 hgi hβ0 hβB hqm (fun i z => (hq i z).1) (fun i z => (hq i z).2) hq1 X i

theorem detailed_balance (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hge : ∀ x, g (-x) = g x)
    (hgi : Integrable g (torusHaar d)) {β : ℝ} (hβ : 0 ≤ β)
    {q : Fin N → Torus d → ℝ} {qp : ℝ} (hqm : ∀ i, Measurable (q i))
    (hq : ∀ i z, 0 ≤ q i z ∧ q i z ≤ qp) (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1)
    (i : Fin N) (Φ : Config d N → Config d N → ℝ) (hΦm : Measurable (Function.uncurry Φ))
    (hΦb : ∃ C, ∀ X Y, |Φ X Y| ≤ C) :
    ∫ X, ∫ z, siteWeight g β q X i z * Φ X (Function.update X i z) ∂torusHaar d
        ∂repLaw g β q =
      ∫ X, ∫ z, siteWeight g β q X i z * Φ (Function.update X i z) X ∂torusHaar d
        ∂repLaw g β q := by
  obtain ⟨C, hC⟩ := hΦb
  exact siteInt_swap (Std.of hgm hg0 hge hgi hβ hqm hq hq1) i ⟨hΦm, C, fun p => hC p.1 p.2⟩

theorem integral_mul_jumpGen_comm (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hge : ∀ x, g (-x) = g x) (hgi : Integrable g (torusHaar d)) {β : ℝ} (hβ : 0 ≤ β)
    {q : Fin N → Torus d → ℝ} {qp : ℝ} (hqm : ∀ i, Measurable (q i))
    (hq : ∀ i z, 0 ≤ q i z ∧ q i z ≤ qp) (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1)
    {f h : Config d N → ℝ} (hfm : Measurable f) (hfb : ∃ C, ∀ X, |f X| ≤ C)
    (hhm : Measurable h) (hhb : ∃ C, ∀ X, |h X| ≤ C) :
    ∫ X, h X * jumpGen g β q f X ∂repLaw g β q = ∫ X, f X * jumpGen g β q h X ∂repLaw g β q := by
  have hs := Std.of hgm hg0 hge hgi hβ hqm hq hq1
  have hf : BM f := ⟨hfm, hfb⟩
  have hh : BM h := ⟨hhm, hhb⟩
  rw [integral_mul_jumpGen hs hf hh, integral_mul_jumpGen hs hh hf]
  exact Finset.sum_congr rfl fun i _ => siteInt_comm hs hf hh i

theorem integral_jumpGen_sq_le (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hge : ∀ x, g (-x) = g x) (hgi : Integrable g (torusHaar d)) {β : ℝ} (hβ : 0 ≤ β)
    {q : Fin N → Torus d → ℝ} {qp : ℝ} (hqm : ∀ i, Measurable (q i))
    (hq : ∀ i z, 0 ≤ q i z ∧ q i z ≤ qp) (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1)
    {f : Config d N → ℝ} (hfm : Measurable f) (hfb : ∃ C, ∀ X, |f X| ≤ C) :
    ∫ X, jumpGen g β q f X ^ 2 ∂repLaw g β q ≤ 4 * N ^ 2 * ∫ X, f X ^ 2 ∂repLaw g β q :=
  (Std.of hgm hg0 hge hgi hβ hqm hq hq1).integral_jumpGen_sq_le ⟨hfm, hfb⟩

theorem replacement_energy (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hge : ∀ x, g (-x) = g x) (hgi : Integrable g (torusHaar d)) {β : ℝ} (hβ : 0 ≤ β)
    {q : Fin N → Torus d → ℝ} {qp : ℝ} (hqm : ∀ i, Measurable (q i))
    (hq : ∀ i z, 0 ≤ q i z ∧ q i z ≤ qp) (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1)
    {f : Config d N → ℝ} (hfm : Measurable f) (hfb : ∃ C, ∀ X, |f X| ≤ C) :
    jumpEnergy g β q f = 1 / 2 * ∑ i, ∫ X, ∫ z, siteWeight g β q X i z *
        (f (Function.update X i z) - f X) ^ 2 ∂torusHaar d ∂repLaw g β q ∧
      jumpEnergy g β q f = ∑ i, ∫ X, siteZ g β q X i * siteVar g β q f X i ∂repLaw g β q := by
  have hs := Std.of hgm hg0 hge hgi hβ hqm hq hq1
  have hf : BM f := ⟨hfm, hfb⟩
  have h1 := jumpEnergy_eq_half hs hf
  refine ⟨h1, ?_⟩
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [siteInt_sq hs hf i]
  ring

theorem jumpEnergy_nonneg (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hge : ∀ x, g (-x) = g x) (hgi : Integrable g (torusHaar d)) {β : ℝ} (hβ : 0 ≤ β)
    {q : Fin N → Torus d → ℝ} {qp : ℝ} (hqm : ∀ i, Measurable (q i))
    (hq : ∀ i z, 0 ≤ q i z ∧ q i z ≤ qp) (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1)
    {f : Config d N → ℝ} (hfm : Measurable f) (hfb : ∃ C, ∀ X, |f X| ≤ C) :
    0 ≤ jumpEnergy g β q f :=
  (Std.of hgm hg0 hge hgi hβ hqm hq hq1).jumpEnergy_nonneg ⟨hfm, hfb⟩

end Public

end UniformLSI.Lib.ReplGap
