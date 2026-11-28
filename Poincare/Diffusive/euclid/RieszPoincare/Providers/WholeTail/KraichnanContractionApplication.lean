import RieszPoincare.Providers.WholeTail.PilotCopy.KraichnanRieszContraction

/-!
# `prop:whole-tail#kraichnan-contraction-application`

Source L2091–L2098.  The homogeneous increment tensor
`c_ξ φ(x) |z|^ξ (I − ξ/(d+ξ−1) ẑ⊗ẑ)` contracted with `D²g(z)`, `g = b|·|^{-s}`, equals
`-b c_ξ φ(x) s (d−1)(d−t) |z|^{-t}/(d+ξ−1)`, which is negative on the source range.
Here `φ(x) = e^{a R(x)}`, `R(x) = ⟨x⟩ = (1+|x|²)^{1/2}`.  `c_ξ > 0` is the separate node
`prop:whole-tail#increment-tensor-positivity`; it enters here as the binder `hcξ`
(as in the graph's EDGE list), and `a` is an arbitrary real.
-/

namespace RieszPoincare.WholeTail

/-- **`prop:whole-tail#kraichnan-contraction-application`.** -/
theorem kraichnanContractionApplication
    (d : ℕ) (hd : 2 ≤ d) (s t ξ b cξ a : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (hb : 0 < b) (hst : s < t) (htd : t < (d : ℝ))
    (hξ : ξ = 2 + s - t) (hcξ : 0 < cξ)
    (x z : EuclideanSpace ℝ (Fin d)) (hz : z ≠ 0) :
    let φx : ℝ := Real.exp (a * Real.sqrt (1 + ‖x‖ ^ 2))
    let Q : Matrix (Fin d) (Fin d) ℝ := fun i j =>
      cξ * φx * ‖z‖ ^ ξ *
        ((1 : Matrix (Fin d) (Fin d) ℝ) i j
          - ξ / ((d : ℝ) + ξ - 1) * (z i / ‖z‖) * (z j / ‖z‖))
    let D2g : Matrix (Fin d) (Fin d) ℝ := fun i j =>
      fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => b * ‖y‖ ^ (-s))) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    ∑ i, ∑ j, Q i j * D2g i j
        = -(b * cξ * φx * s * ((d : ℝ) - 1) * ((d : ℝ) - t) / ((d : ℝ) + ξ - 1)) * ‖z‖ ^ (-t)
      ∧ ∑ i, ∑ j, Q i j * D2g i j < 0 := by
  intro φx Q D2g
  have hφ : 0 < φx := Real.exp_pos _
  have hc : 0 < cξ * φx := mul_pos hcξ hφ
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : 0 < (d : ℝ) + ξ - 1 := by rw [hξ]; linarith
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) => b * ‖y‖ ^ (-s))
      = b • (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ (-s)) := by
    funext y; simp [smul_eq_mul]
  have hD : ∀ i j, D2g i j = b *
      fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ (-s))) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro i j
    simp only [D2g, hfun, fderiv_const_smul_field]
    rw [fderiv_const_smul_field (𝕜 := ℝ)
      (f := fderiv ℝ fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ (-s)) b]
    rfl
  have hid := kraichnanRiesz_contraction_DRAFT d hd s t ξ (cξ * φx) hξ hden.ne' z hz
  have hneg := kraichnanRiesz_contraction_neg_DRAFT d hd s t ξ (cξ * φx) hs hsd hst htd hξ hc z hz
  simp only at hid hneg
  have hsum : ∑ i, ∑ j, Q i j * D2g i j = b * ∑ i, ∑ j,
      (cξ * φx * ‖z‖ ^ ξ * ((1 : Matrix (Fin d) (Fin d) ℝ) i j
          - ξ / ((d : ℝ) + ξ - 1) * (z i / ‖z‖) * (z j / ‖z‖))) *
      fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ (-s))) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hD]
    simp only [Q]
    ring
  refine ⟨?_, ?_⟩
  · rw [hsum, hid]; ring
  · rw [hsum]; exact mul_neg_of_pos_of_neg hb hneg

end RieszPoincare.WholeTail
