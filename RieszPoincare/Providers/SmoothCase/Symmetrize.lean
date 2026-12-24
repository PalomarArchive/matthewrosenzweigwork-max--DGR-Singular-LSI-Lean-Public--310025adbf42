module

public import RieszPoincare.Providers.SmoothCase.Relabel

@[expose] public section

set_option autoImplicit false

/-!
# `eq:bad#square-symmetrization` (source L314–L330)

> `A_N(X) = (N!)⁻¹ ∑_π v_N(πX)²`, `f_{N,ε} = √((ε + A_N)/(1 + ε))`.  Permutation invariance gives
> `E_P[f²] = 1`. Differentiation and Cauchy–Schwarz in the permutation sum give
> `|∇f|² ≤ (1+ε)⁻¹ (N!)⁻¹ ∑_π |∇(v_N ∘ π)|²`. For each permutation-invariant event `A`,
> `E_P[f² 1_A] = (E_P[v² 1_A] + ε P(A))/(1 + ε)`.

Here `πX = X ∘ π`, `N! = card (Perm (Fin N))`, and `P = CanonicalLaw g q β` with `g` even.
-/

open MeasureTheory Filter Topology
open scoped ContDiff

namespace RieszPoincare.Providers.SmoothCase

variable {d N : ℕ}

/-- `A_N(X) = (N!)⁻¹ ∑_π v(X ∘ π)²`. -/
noncomputable def symSq (v : Configuration d N → ℝ) (X : Configuration d N) : ℝ :=
  ((Fintype.card (Equiv.Perm (Fin N)) : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin N), v (X ∘ σ) ^ 2

/-- `f_{N,ε} = √((ε + A_N)/(1 + ε))`. -/
noncomputable def symTest (ε : ℝ) (v : Configuration d N → ℝ) (X : Configuration d N) : ℝ :=
  Real.sqrt ((ε + symSq v X) / (1 + ε))

theorem card_perm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
  exact_mod_cast Fintype.card_pos

theorem symSq_nonneg (v : Configuration d N → ℝ) (X : Configuration d N) : 0 ≤ symSq v X :=
  mul_nonneg (inv_nonneg.mpr card_perm_pos.le)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem symSq_relabel (v : Configuration d N → ℝ) (τ : Equiv.Perm (Fin N))
    (X : Configuration d N) : symSq v (X ∘ τ) = symSq v X := by
  unfold symSq
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => v (X ∘ σ) ^ 2)

theorem symTest_relabel (ε : ℝ) (v : Configuration d N → ℝ) (τ : Equiv.Perm (Fin N))
    (X : Configuration d N) : symTest ε v (X ∘ τ) = symTest ε v X := by
  rw [symTest, symTest, symSq_relabel]

theorem symTest_nonneg (ε : ℝ) (v : Configuration d N → ℝ) (X : Configuration d N) :
    0 ≤ symTest ε v X := Real.sqrt_nonneg _

theorem symTest_sq {ε : ℝ} (hε : 0 ≤ ε) (v : Configuration d N → ℝ) (X : Configuration d N) :
    symTest ε v X ^ 2 = (ε + symSq v X) / (1 + ε) :=
  Real.sq_sqrt (div_nonneg (add_nonneg hε (symSq_nonneg v X)) (by linarith))

theorem symTest_mem_smoothCore {ε : ℝ} (hε : 0 < ε) {v : Configuration d N → ℝ}
    (hv : v ∈ SmoothCore d N) : symTest ε v ∈ SmoothCore d N := by
  have hVσ : ∀ σ : Equiv.Perm (Fin N),
      ContDiff ℝ ∞ (fun z => v (ConfigurationLift d N z ∘ σ)) :=
    fun σ => relabel_mem_smoothCore hv σ
  show ContDiff ℝ ∞ (fun z => Real.sqrt ((ε + symSq v (ConfigurationLift d N z)) / (1 + ε)))
  refine ContDiff.sqrt ?_ fun z => ?_
  · refine ContDiff.div_const (contDiff_const.add (contDiff_const.mul ?_)) _
    exact ContDiff.sum fun σ _ => (hVσ σ).pow 2
  · exact (div_pos (add_pos_of_pos_of_nonneg hε (symSq_nonneg v _)) (by linarith)).ne'

/-! ### Permutation-invariant integrals -/

variable {g q : UnitAddTorus (Fin d) → ℝ} {β : ℝ}

theorem setIntegral_relabel (hg : ∀ x, g (-x) = g x) (σ : Equiv.Perm (Fin N))
    {A : Set (Configuration d N)} (hA : MeasurableSet A) (hAinv : ∀ X, X ∘ σ ∈ A ↔ X ∈ A)
    (h : Configuration d N → ℝ) :
    ∫ X in A, h (X ∘ σ) ∂(CanonicalLaw g q β) = ∫ X in A, h X ∂(CanonicalLaw g q β) := by
  rw [← integral_indicator hA, ← integral_indicator hA]
  have e : A.indicator (fun X => h (X ∘ σ)) = fun X => A.indicator h (X ∘ σ) := by
    funext X
    by_cases hX : X ∈ A
    · rw [Set.indicator_of_mem hX, Set.indicator_of_mem ((hAinv X).2 hX)]
    · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem (fun h' => hX ((hAinv X).1 h'))]
  rw [e]
  exact integral_relabel g q hg β σ _

/-- `E_P[A_N 1_A] = E_P[v² 1_A]` for a permutation-invariant event `A`. -/
theorem setIntegral_symSq (hg : ∀ x, g (-x) = g x)
    [IsFiniteMeasure (CanonicalLaw (N := N) g q β)] {v : Configuration d N → ℝ}
    (hv : v ∈ SmoothCore d N) {A : Set (Configuration d N)} (hA : MeasurableSet A)
    (hAinv : ∀ σ : Equiv.Perm (Fin N), ∀ X, X ∘ σ ∈ A ↔ X ∈ A) :
    ∫ X in A, symSq v X ∂(CanonicalLaw g q β) = ∫ X in A, v X ^ 2 ∂(CanonicalLaw g q β) := by
  have hint : ∀ σ : Equiv.Perm (Fin N), Integrable (fun X => v (X ∘ σ) ^ 2)
      ((CanonicalLaw (N := N) g q β).restrict A) := fun σ =>
    (integrable_sq_of_smoothCore (relabel_mem_smoothCore hv σ) _).restrict
  unfold symSq
  rw [integral_const_mul, integral_finsetSum _ fun σ _ => hint σ]
  simp_rw [setIntegral_relabel hg _ hA (hAinv _) (fun X => v X ^ 2)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ card_perm_pos.ne', one_mul]

/-- `E_P[f² 1_A] = (E_P[v² 1_A] + ε P(A))/(1 + ε)` for a permutation-invariant event `A`. -/
theorem setIntegral_symTest_sq (hg : ∀ x, g (-x) = g x)
    [IsFiniteMeasure (CanonicalLaw (N := N) g q β)] {ε : ℝ} (hε : 0 ≤ ε)
    {v : Configuration d N → ℝ} (hv : v ∈ SmoothCore d N) {A : Set (Configuration d N)}
    (hA : MeasurableSet A) (hAinv : ∀ σ : Equiv.Perm (Fin N), ∀ X, X ∘ σ ∈ A ↔ X ∈ A) :
    ∫ X in A, symTest ε v X ^ 2 ∂(CanonicalLaw g q β) =
      (∫ X in A, v X ^ 2 ∂(CanonicalLaw g q β) + ε * (CanonicalLaw g q β).real A) /
        (1 + ε) := by
  have hint : Integrable (fun X => symSq v X) ((CanonicalLaw (N := N) g q β).restrict A) := by
    unfold symSq
    exact (integrable_finsetSum _ fun σ _ =>
      (integrable_sq_of_smoothCore (relabel_mem_smoothCore hv σ) _).restrict).const_mul _
  simp_rw [symTest_sq hε, div_eq_mul_inv]
  rw [integral_mul_const, integral_add (integrable_const _) hint, setIntegral_symSq hg hv hA hAinv,
    setIntegral_const, smul_eq_mul]
  ring

/-! ### The gradient bound -/

/-- Cauchy–Schwarz step of L322–L326, for one direction. -/
theorem sym_dir_bound {ι : Type*} [Fintype ι] [Nonempty ι] (a g : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ((1 / (2 * Real.sqrt ((ε + (Fintype.card ι : ℝ)⁻¹ * ∑ i, a i ^ 2) / (1 + ε)))) *
        (((Fintype.card ι : ℝ)⁻¹ * ∑ i, (2 * a i) * g i) / (1 + ε))) ^ 2 ≤
      (1 + ε)⁻¹ * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, g i ^ 2) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 < n := by simp [n, Fintype.card_pos]
  set Q := ∑ i, a i ^ 2
  set G := ∑ i, g i ^ 2
  set S := ∑ i, a i * g i
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hG : 0 ≤ G := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hCS : S ^ 2 ≤ Q * G := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h2S : ∑ i, (2 * a i) * g i = 2 * S := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2S]
  set A := n⁻¹ * Q
  have hA : 0 ≤ A := mul_nonneg (inv_nonneg.mpr hn.le) hQ
  have hεA : 0 < ε + A := by linarith
  have h1ε : 0 < 1 + ε := by linarith
  have hH : 0 < (ε + A) / (1 + ε) := div_pos hεA h1ε
  have hsq : Real.sqrt ((ε + A) / (1 + ε)) ^ 2 = (ε + A) / (1 + ε) := Real.sq_sqrt hH.le
  have hs0 : 0 < Real.sqrt ((ε + A) / (1 + ε)) := Real.sqrt_pos.mpr hH
  have lhs : ((1 / (2 * Real.sqrt ((ε + A) / (1 + ε)))) * ((n⁻¹ * (2 * S)) / (1 + ε))) ^ 2 =
      n⁻¹ ^ 2 * S ^ 2 / ((1 + ε) * (ε + A)) := by
    simp only [mul_pow, div_pow, hsq]
    field_simp
  rw [lhs, div_le_iff₀ (mul_pos h1ε hεA)]
  -- `n⁻² S² ≤ n⁻² Q G = n⁻¹ A G ≤ (1+ε)⁻¹ n⁻¹ G (1+ε)(ε+A)`
  have hk : n⁻¹ ^ 2 * S ^ 2 ≤ n⁻¹ * A * G := by
    have : n⁻¹ ^ 2 * S ^ 2 ≤ n⁻¹ ^ 2 * (Q * G) :=
      mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
    calc _ ≤ n⁻¹ ^ 2 * (Q * G) := this
      _ = n⁻¹ * A * G := by simp only [A]; ring
  have hk2 : n⁻¹ * A * G ≤ n⁻¹ * (ε + A) * G :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
      (inv_nonneg.mpr hn.le)) hG
  calc n⁻¹ ^ 2 * S ^ 2 ≤ n⁻¹ * (ε + A) * G := hk.trans hk2
    _ = (1 + ε)⁻¹ * (n⁻¹ * G) * ((1 + ε) * (ε + A)) := by
        field_simp

/-- **Gradient bound** (L322–L326): `|∇f_{N,ε}|² ≤ (1+ε)⁻¹ (N!)⁻¹ ∑_π |∇(v ∘ π)|²`. -/
theorem norm_coordinateGradient_symTest_sq_le {ε : ℝ} (hε : 0 < ε)
    {v : Configuration d N → ℝ} (hv : v ∈ SmoothCore d N) (X : Configuration d N) :
    ‖CoordinateGradient (symTest ε v) X‖ ^ 2 ≤
      (1 + ε)⁻¹ * (((Fintype.card (Equiv.Perm (Fin N)) : ℝ))⁻¹ *
        ∑ σ : Equiv.Perm (Fin N), ‖CoordinateGradient (fun Y => v (Y ∘ σ)) X‖ ^ 2) := by
  set n : ℝ := (Fintype.card (Equiv.Perm (Fin N)) : ℝ)
  set y : EuclideanSpace ℝ (Fin N × Fin d) :=
    WithLp.toLp 2 (fun ij => (AddCircle.equivIco (1 : ℝ) 0 (X ij.1 ij.2) : ℝ))
  set V : Equiv.Perm (Fin N) → EuclideanSpace ℝ (Fin N × Fin d) → ℝ :=
    fun σ z => v (ConfigurationLift d N z ∘ σ)
  have hV : ∀ σ, ContDiff ℝ ∞ (V σ) := fun σ => relabel_mem_smoothCore hv σ
  have hVd : ∀ σ, HasFDerivAt (V σ) (fderiv ℝ (V σ) y) y :=
    fun σ => ((hV σ).differentiable (by simp) y).hasFDerivAt
  set H : EuclideanSpace ℝ (Fin N × Fin d) → ℝ :=
    fun z => (ε + n⁻¹ * ∑ σ, V σ z ^ 2) / (1 + ε)
  have hHpos : 0 < H y := div_pos (add_pos_of_pos_of_nonneg hε
    (mul_nonneg (inv_nonneg.mpr card_perm_pos.le) (Finset.sum_nonneg fun σ _ => sq_nonneg _)))
    (by linarith)
  have hsq : ∀ σ, HasFDerivAt (fun z => V σ z ^ 2)
      ((2 * V σ y) • fderiv ℝ (V σ) y) y := fun σ => by
    have h := (hVd σ).mul (hVd σ)
    have e1 : (fun z => V σ z ^ 2) = V σ * V σ := by funext z; simp [sq]
    rw [e1]
    refine h.congr_fderiv ?_
    rw [two_mul, add_smul]
  have hH : HasFDerivAt H ((1 + ε)⁻¹ • (n⁻¹ • ∑ σ, (2 * V σ y) • fderiv ℝ (V σ) y)) y := by
    have h1 := ((HasFDerivAt.sum (u := Finset.univ) fun σ _ => hsq σ).const_mul n⁻¹).const_add ε
    have eH : H = fun z => (ε + n⁻¹ * ∑ σ, V σ z ^ 2) * (1 + ε)⁻¹ := by
      funext z; simp only [H, div_eq_mul_inv]
    rw [eH]
    have h2 := h1.mul_const (1 + ε)⁻¹
    simp only [Finset.sum_apply] at h2
    exact h2
  have hF : HasFDerivAt (fun z => Real.sqrt (H z))
      ((1 / (2 * Real.sqrt (H y))) • ((1 + ε)⁻¹ • (n⁻¹ • ∑ σ, (2 * V σ y) •
        fderiv ℝ (V σ) y))) y :=
    hH.sqrt hHpos.ne'
  have hFeq : (fun z => symTest ε v (ConfigurationLift d N z)) = fun z => Real.sqrt (H z) := rfl
  have hdir : ∀ e, (fderiv ℝ (fun z => symTest ε v (ConfigurationLift d N z)) y e) ^ 2 ≤
      (1 + ε)⁻¹ * (n⁻¹ * ∑ σ, (fderiv ℝ (V σ) y e) ^ 2) := by
    intro e
    rw [hFeq, hF.fderiv]
    have hb := sym_dir_bound (ι := Equiv.Perm (Fin N)) (fun σ => V σ y)
      (fun σ => fderiv ℝ (V σ) y e) hε
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      smul_eq_mul]
    convert hb using 2
    simp only [H]
    ring
  rw [norm_coordinateGradient_sq]
  calc ∑ ij : Fin N × Fin d, (fderiv ℝ (fun z => symTest ε v (ConfigurationLift d N z)) y
        (EuclideanSpace.single ij 1)) ^ 2
      ≤ ∑ ij : Fin N × Fin d, (1 + ε)⁻¹ * (n⁻¹ * ∑ σ, (fderiv ℝ (V σ) y
          (EuclideanSpace.single ij 1)) ^ 2) := Finset.sum_le_sum fun ij _ => hdir _
    _ = (1 + ε)⁻¹ * (n⁻¹ * ∑ σ, ∑ ij : Fin N × Fin d, (fderiv ℝ (V σ) y
          (EuclideanSpace.single ij 1)) ^ 2) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    _ = _ := by
        congr 2
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [norm_coordinateGradient_sq]

/-- **Energy bound** (L322–L330): `E_P(f_{N,ε}) ≤ (1+ε)⁻¹ E_P(v) ≤ E_P(v)`. -/
theorem energy_symTest_le (hg : ∀ x, g (-x) = g x)
    [IsFiniteMeasure (CanonicalLaw (N := N) g q β)] {ε : ℝ} (hε : 0 < ε)
    {v : Configuration d N → ℝ} (hv : v ∈ SmoothCore d N) :
    energy (symTest ε v) (CanonicalLaw g q β) ≤ energy v (CanonicalLaw g q β) := by
  set P := CanonicalLaw (N := N) g q β
  have hint : ∀ {w : Configuration d N → ℝ}, w ∈ SmoothCore d N →
      Integrable (fun X => ‖CoordinateGradient w X‖ ^ 2) P := fun {w} hw => by
    obtain ⟨hm, C, hC⟩ := Mollify.coordinateGradient_sq_bounded hw
    exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun X => by
      rw [Real.norm_eq_abs]; exact hC X)
  have hE0 : 0 ≤ energy v P := integral_nonneg fun X => sq_nonneg _
  have hn := card_perm_pos (N := N)
  calc energy (symTest ε v) P
      ≤ ∫ X, (1 + ε)⁻¹ * (((Fintype.card (Equiv.Perm (Fin N)) : ℝ))⁻¹ *
          ∑ σ : Equiv.Perm (Fin N), ‖CoordinateGradient (fun Y => v (Y ∘ σ)) X‖ ^ 2) ∂P := by
        refine integral_mono (hint (symTest_mem_smoothCore hε hv)) ?_ fun X =>
          norm_coordinateGradient_symTest_sq_le hε hv X
        exact ((integrable_finsetSum _ fun σ _ =>
          hint (relabel_mem_smoothCore hv σ)).const_mul _).const_mul _
    _ = (1 + ε)⁻¹ * energy v P := by
        rw [integral_const_mul, integral_const_mul,
          integral_finsetSum _ fun σ _ => hint (relabel_mem_smoothCore hv σ)]
        simp_rw [norm_coordinateGradient_relabel hv]
        have hr : ∀ σ : Equiv.Perm (Fin N),
            ∫ X, ‖CoordinateGradient v (X ∘ σ)‖ ^ 2 ∂P = energy v P :=
          fun σ => integral_relabel g q hg β σ (fun X => ‖CoordinateGradient v X‖ ^ 2)
        simp_rw [hr]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
    _ ≤ energy v P := by
        have : (1 + ε)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        nlinarith

end RieszPoincare.Providers.SmoothCase
