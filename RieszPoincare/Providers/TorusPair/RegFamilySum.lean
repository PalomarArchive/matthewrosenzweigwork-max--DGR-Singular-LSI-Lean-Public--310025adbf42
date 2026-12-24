module

public import RieszPoincare.Providers.TorusPair.RegPairHessian
public import RieszPoincare.Providers.TorusPair.PairIncrement
public import RieszPoincare.Providers.TorusPair.CovarianceScalar

@[expose] public section

/-!
# The pair Hessian summed over a shear family (`sec:pair#pair-hessian-sum`, L420–L424;
`sec:pair#shear-covariance-scalar`, L500–L503)

For the sine–cosine family over a signed-permutation-symmetric finite frequency set `K ∌ 0`
(scalar covariance `a = (1 - 1/d)∑_K w_k`) and a collision-free configuration `X`:
`∑_v D_v² U(X) = -a ∑_i Δb̃(y_i) + β N⁻¹ ∑_{i<j} S^K_w(z_{ij}) : D²G(z_{ij})`,
with `z_{ij}` the shortest lift of `x_i - x_j` (`shortLift`).

Ingredients: polarization of the scalar covariance (`sum_bilin_of_cov`), the conversion of
`frob` (linear-map form) to `hessPair` (bilinear form) (`frob_clmOfBilin`), and periodicity of
`S^K_w` and of `D²G` under lattice shifts (`hessPair_partial_periodic`).
-/

open MeasureTheory Real Set Filter Topology Finset
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.TorusPair

open RieszPoincareDraft RieszPoincare.Providers.TorusIBP RieszPoincare.Providers.TorusKernel

variable {d N : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- `u = ∑_i ⟨e_i, u⟩ e_i`. -/
lemma sum_inner_single_smul (u : E d) :
    ∑ i, ⟪EuclideanSpace.single i (1 : ℝ), u⟫ • EuclideanSpace.single i (1 : ℝ) = u := by
  have := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' u
  simp only [EuclideanSpace.basisFun_apply] at this
  simpa using this

lemma bilin_expand_left (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) (u w : E d) :
    B u w = ∑ i, ⟪EuclideanSpace.single i (1 : ℝ), u⟫ * B (EuclideanSpace.single i 1) w := by
  conv_lhs => rw [← sum_inner_single_smul u]
  simp [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]

lemma bilin_expand_right (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) (u w : E d) :
    B u w = ∑ i, ⟪EuclideanSpace.single i (1 : ℝ), w⟫ * B u (EuclideanSpace.single i 1) := by
  conv_lhs => rw [← sum_inner_single_smul w]
  simp [map_sum, map_smul]

/-- The linear map `A` with `⟨u, A w⟩ = B(u, w)`. -/
noncomputable def clmOfBilin (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) : (E d) →L[ℝ] (E d) :=
  ∑ i, (B (EuclideanSpace.single i 1)).smulRight (EuclideanSpace.single i (1 : ℝ))

lemma inner_clmOfBilin (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) (u w : E d) :
    ⟪u, clmOfBilin B w⟫ = B u w := by
  rw [bilin_expand_left B u w]
  simp only [clmOfBilin, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    inner_sum, inner_smul_right]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_comm]; ring

/-- `frob S A_B = hessPair S B`. -/
lemma frob_clmOfBilin (S : (E d) →L[ℝ] (E d)) (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) :
    frob S (clmOfBilin B) = hessPair S B := by
  simp only [frob, inner_clmOfBilin, hessPair]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [bilin_expand_left B]

/-- Polarization of a scalar covariance: if `∑_v ⟨V_v, u⟩² = a|u|²` for all `u`, then
`∑_v B(V_v, V_v) = a ∑_j B(e_j, e_j)` for every bilinear form `B`. -/
lemma sum_bilin_of_cov {ι : Type*} [Fintype ι] (V : ι → E d) (a : ℝ)
    (hV : ∀ u, ∑ v, ⟪V v, u⟫ ^ 2 = a * ‖u‖ ^ 2) (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) :
    ∑ v, B (V v) (V v) = a * ∑ j, B (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) := by
  have hpol : ∀ j k : Fin d, ∑ v, ⟪V v, EuclideanSpace.single j (1 : ℝ)⟫ *
      ⟪V v, EuclideanSpace.single k (1 : ℝ)⟫ =
      a * ⟪EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single k (1 : ℝ)⟫ := fun j k => by
    have h1 := hV (EuclideanSpace.single j 1 + EuclideanSpace.single k 1)
    have h2 := hV (EuclideanSpace.single j 1 - EuclideanSpace.single k 1)
    simp only [inner_add_right, inner_sub_right] at h1 h2
    rw [@norm_add_sq_real, @norm_sub_sq_real] at *
    have h3 : ∑ v, (⟪V v, EuclideanSpace.single j (1 : ℝ)⟫ + ⟪V v, EuclideanSpace.single k 1⟫) ^ 2 -
        ∑ v, (⟪V v, EuclideanSpace.single j (1 : ℝ)⟫ - ⟪V v, EuclideanSpace.single k 1⟫) ^ 2 =
        4 * ∑ v, ⟪V v, EuclideanSpace.single j (1 : ℝ)⟫ * ⟪V v, EuclideanSpace.single k 1⟫ := by
      rw [← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      ring
    rw [h1, h2] at h3
    linarith
  have hexp : ∀ v, B (V v) (V v) = ∑ j, ∑ k, ⟪EuclideanSpace.single j (1 : ℝ), V v⟫ *
      ⟪EuclideanSpace.single k (1 : ℝ), V v⟫ *
      B (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) := fun v => by
    rw [bilin_expand_left]
    refine sum_congr rfl fun j _ => ?_
    rw [bilin_expand_right, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    ring
  have hpol' : ∀ j k : Fin d, ∑ v, ⟪EuclideanSpace.single j (1 : ℝ), V v⟫ *
      ⟪EuclideanSpace.single k (1 : ℝ), V v⟫ =
      a * ⟪EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single k (1 : ℝ)⟫ := fun j k => by
    rw [← hpol j k]
    exact sum_congr rfl fun v _ => by
      rw [real_inner_comm (V v) (EuclideanSpace.single j 1),
        real_inner_comm (V v) (EuclideanSpace.single k 1)]
  simp only [hexp]
  rw [sum_comm]
  simp only [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  rw [sum_eq_single j]
  · rw [← sum_mul, hpol' j j]
    simp
  · intro k _ hkj
    rw [← sum_mul, hpol' j k]
    simp [EuclideanSpace.inner_single_left, Ne.symm hkj]
  · simp

/-! ### Periodicity under lattice shifts -/

lemma fderiv_periodic {F : (E d) → ℝ} {p : E d} (hF : ∀ z, F (z + p) = F z) (z : E d) :
    fderiv ℝ F (z + p) = fderiv ℝ F z := by
  rw [← fderiv_comp_add_right]
  congr 1
  funext x
  exact hF x

lemma fderiv_fderiv_periodic {F : (E d) → ℝ} {p : E d} (hF : ∀ z, F (z + p) = F z) (z : E d) :
    fderiv ℝ (fderiv ℝ F) (z + p) = fderiv ℝ (fderiv ℝ F) z := by
  rw [← fderiv_comp_add_right]
  congr 1
  funext x
  exact fderiv_periodic hF x

lemma covTerm_periodic (w : (Fin d → ℤ) → ℝ) (z : E d) (n k : Fin d → ℤ) :
    covTerm w (z + WithLp.toLp 2 (fun j => (n j : ℝ))) k = covTerm w z k := by
  unfold covTerm
  rw [inner_add_right, inner_freqVec_int, mul_add,
    show 2 * π * (((∑ j, k j * n j : ℤ)) : ℝ) = ((∑ j, k j * n j : ℤ) : ℝ) * (2 * π) by ring,
    Real.cos_add_int_mul_two_pi]

/-- The partial pair contraction is unchanged under a lattice shift of `z`. -/
lemma hessPair_partial_periodic (w : (Fin d → ℤ) → ℝ) (K : Finset (Fin d → ℤ))
    (g : UnitAddTorus (Fin d) → ℝ) (z : E d) (n : Fin d → ℤ) :
    hessPair (∑ k ∈ K, covTerm w (z + WithLp.toLp 2 (fun j => (n j : ℝ))) k)
        (fderiv ℝ (fderiv ℝ (fun y => g (torusProj d y))) (z + WithLp.toLp 2 (fun j => (n j : ℝ)))) =
      hessPair (∑ k ∈ K, covTerm w z k) (fderiv ℝ (fderiv ℝ (fun y => g (torusProj d y))) z) := by
  simp only [covTerm_periodic]
  rw [fderiv_fderiv_periodic (fun y => lift_periodic g n y)]

/-! ### The family sum -/

/-- Field properties of each member of the sine–cosine family. -/
lemma shearFamily_member {ι : Type*} (K : Finset (Fin d → ℤ))
    (Ev : (Fin d → ℤ) → ι → E d) (hEk : ∀ k i, ⟪Ev k i, freqVec k⟫ = 0)
    (w : (Fin d → ℤ) → ℝ) (hw : ∀ k, 0 ≤ w k) (v : K × ι × Bool) :
    ContDiff ℝ ∞ (fun z => shearFamily K Ev w v (torusProj d z)) ∧
    (∀ x, torusDiv (shearFamily K Ev w v) x = 0) ∧
    (∀ x, fderiv ℝ (fun z => shearFamily K Ev w v (torusProj d z)) (torusRep d x)
      (shearFamily K Ev w v x) = 0) := by
  obtain ⟨k, i, b⟩ := v
  have hek : ⟪freqVec k.1, Ev k.1 i⟫ = 0 := by rw [real_inner_comm]; exact hEk k.1 i
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := shearFamily_fields k.1 hek (hw k.1)
  cases b
  · exact ⟨h2, h4, h6⟩
  · exact ⟨h1, h3, h5⟩

/-- The shear covariance scalar `a = (1 - 1/d) ∑_K w_k`. -/
noncomputable def covScalar (d : ℕ) (K : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℝ) : ℝ :=
  (1 - 1 / (d : ℝ)) * ∑ k ∈ K, w k

/-- The partial covariance `S^K_w(z) = ∑_{k∈K} 2 w_k (1 - cos 2πk·z) P_k`. -/
noncomputable def covSK (w : (Fin d → ℤ) → ℝ) (K : Finset (Fin d → ℤ)) (z : E d) :
    (E d) →L[ℝ] (E d) :=
  ∑ k ∈ K, covTerm w z k

/-- Laplacian of a function on the lift. -/
noncomputable def lapl (B : (E d) → ℝ) (p : E d) : ℝ :=
  ∑ j, fderiv ℝ (fderiv ℝ B) p (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)

/-- **sec:pair#pair-hessian-sum (family form) + sec:pair#shear-covariance-scalar.**  For a
signed-permutation-symmetric finite `K ∌ 0`, orthonormal bases `Ev k` of `k^⊥`, weights
`w ≥ 0`, and a collision-free `X`:
`∑_v D_v² U(X) = -a ∑_i Δb̃(y_i) + β N⁻¹ ∑_{i<j} S^K_w(z_{ij}) : D²G(z_{ij})`,
`a = covScalar d K w`, `z_{ij} = shortLift (x_i - x_j)`. -/
theorem family_sum_D2U {ι : Type*} [Fintype ι] {s a β : ℝ} (hsd : s < (d : ℝ))
    (q b : UnitAddTorus (Fin d) → ℝ) (hqb : ∀ x, Real.log (q x) = b x)
    (hb : ContDiff ℝ ∞ (fun z => b (torusProj d z)))
    (K : Finset (Fin d → ℤ)) (hK : (0 : Fin d → ℤ) ∉ K) (Ev : (Fin d → ℤ) → ι → E d)
    (hE : ∀ k, Orthonormal ℝ (Ev k)) (hcard : Fintype.card ι + 1 = d)
    (hEk : ∀ k i, ⟪Ev k i, freqVec k⟫ = 0) (w : (Fin d → ℤ) → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hflip : ∀ k ∈ K, ∀ i, flipAt i k ∈ K ∧ w (flipAt i k) = w k)
    (hswap : ∀ k ∈ K, ∀ i j, k ∘ Equiv.swap i j ∈ K ∧ w (k ∘ Equiv.swap i j) = w k)
    {X : Configuration d N} (hX : X ∉ CollisionSet d N) :
    ∑ v, commonDeriv (shearFamily K Ev w v) (commonDeriv (shearFamily K Ev w v)
        (fun X => -∑ i, Real.log (q (X i)) + β * PairEnergy (RieszKernel d s a 0) X)) X =
      -(covScalar d K w * ∑ i, lapl (fun z => b (torusProj d z)) (torusRep d (X i))) +
        β * ((N : ℝ)⁻¹ * ∑ i, ∑ j, if i < j then
          hessPair (covSK w K (shortLift d (X i - X j)))
            (fderiv ℝ (fderiv ℝ (fun z => RieszKernel d s a 0 (torusProj d z)))
              (shortLift d (X i - X j))) else 0) := by
  set V := shearFamily K Ev w
  set B : (E d) → ℝ := fun z => b (torusProj d z)
  set φ : (E d) → ℝ := fun z => RieszKernel d s a 0 (torusProj d z)
  have hcov := (shear_covariance_scalar K hK Ev hE hcard hEk w hw hflip hswap).1
  have hterm : ∀ v, commonDeriv (V v) (commonDeriv (V v)
      (fun X => -∑ i, Real.log (q (X i)) + β * PairEnergy (RieszKernel d s a 0) X)) X =
      -∑ i, fderiv ℝ (fderiv ℝ B) (torusRep d (X i)) (V v (X i)) (V v (X i)) +
        β * ((N : ℝ)⁻¹ * ∑ i, ∑ j, if i < j then
          fderiv ℝ (fderiv ℝ φ) (torusRep d (X i) - torusRep d (X j)) (V v (X i) - V v (X j))
            (V v (X i) - V v (X j)) else 0) := fun v => by
    obtain ⟨h1, -, h3⟩ := shearFamily_member K Ev hEk w hw v
    exact commonDeriv_commonDeriv_potential hsd q b hqb hb (V v) h1 h3 hX
  simp only [hterm]
  rw [sum_add_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum]
  congr 1
  · congr 1
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_bilin_of_cov (fun v => V v (X i)) _ (hcov (X i))]
    rfl
  · congr 2
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_ite_irrel, sum_const_zero]
    congr 1
    have hpair := pair_hessian_sum K hK Ev hE hcard hEk w hw
      (clmOfBilin (fderiv ℝ (fderiv ℝ φ) (torusRep d (X i) - torusRep d (X j)))) (X i) (X j)
    simp only [inner_clmOfBilin, frob_clmOfBilin] at hpair
    rw [hpair]
    obtain ⟨n, hn⟩ := torusRep_sub_eq (X i) (X j)
    rw [hn]
    exact hessPair_partial_periodic w K _ _ n

end RieszPoincare.Providers.TorusPair
