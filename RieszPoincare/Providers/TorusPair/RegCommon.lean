module

public import RieszPoincare.Providers.TorusPair.RegMomentMain

@[expose] public section

/-!
# Common-deformation source bound for annular families (`eq:regularity-common`, L565–L576)

For the annular shear families of `lem:ann` (weights uniform of total mass one on
`R ≤ |k| ≤ 2R`; only the family is used here, none of `lem:ann`'s conclusions), the
background source is bounded below through `eq:score-oneibp` and `eq:regularity-moment`
(applied to `h / ‖h‖_{L²(P)}`, i.e. by homogeneity in `h`), giving
`-E_P[h² ∑_v D_v² βH_N] ≤ C N (E_P(h) + E_P[h²])` uniformly in the annulus.
-/

open MeasureTheory Real Set Filter Topology Finset
open scoped ContDiff RealInnerProductSpace ENNReal NNReal

namespace RieszPoincare.Providers.TorusPair

open RieszPoincareDraft RieszPoincare.Providers.TorusIBP RieszPoincare.Providers.TorusKernel

universe u

variable {d N : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-! ### The annular family -/

/-- The annulus `{k ∈ ℤ^d : R ≤ |k| ≤ 2R}`. -/
noncomputable def annulus (d R : ℕ) : Finset (Fin d → ℤ) :=
  (intBox d (2 * R)).filter fun k => (R : ℝ) ≤ ‖freqVec k‖ ∧ ‖freqVec k‖ ≤ 2 * R

lemma mem_annulus {R : ℕ} {k : Fin d → ℤ} :
    k ∈ annulus d R ↔ (R : ℝ) ≤ ‖freqVec k‖ ∧ ‖freqVec k‖ ≤ 2 * R := by
  unfold annulus
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  simp only [intBox, Fintype.mem_piFinset, Finset.mem_Icc]
  intro j
  have h1 : |((k j : ℤ) : ℝ)| ≤ 2 * R := by
    have := PiLp.norm_apply_le (freqVec k) j
    rw [Real.norm_eq_abs, show (freqVec k) j = ((k j : ℤ) : ℝ) from rfl] at this
    linarith [h.2]
  have h2 : |k j| ≤ 2 * (R : ℤ) := by exact_mod_cast h1
  push_cast
  constructor <;> linarith [abs_le.1 h2]

/-- Uniform weights of total mass one on the annulus. -/
noncomputable def annWeight (d R : ℕ) (_k : Fin d → ℤ) : ℝ := ((annulus d R).card : ℝ)⁻¹

lemma annWeight_sum_le (R : ℕ) : ∑ k ∈ annulus d R, annWeight d R k ≤ 1 := by
  unfold annWeight
  rw [sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (annulus d R).card with h | h
  · simp [h]
  · rw [mul_inv_cancel₀ (by exact_mod_cast h.ne')]

lemma zero_not_mem_annulus {R : ℕ} (hR : 1 ≤ R) : (0 : Fin d → ℤ) ∉ annulus d R := by
  rw [mem_annulus]
  have h0 : freqVec (0 : Fin d → ℤ) = 0 := by ext; simp [freqVec]
  rw [h0, norm_zero]
  intro h
  have : (1 : ℝ) ≤ R := by exact_mod_cast hR
  linarith [h.1]

lemma norm_freqVec_eq_of_sq {k k' : Fin d → ℤ} (h : ‖freqVec k'‖ ^ 2 = ‖freqVec k‖ ^ 2) :
    ‖freqVec k'‖ = ‖freqVec k‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

lemma annulus_flip (R : ℕ) :
    ∀ k ∈ annulus d R, ∀ i, flipAt i k ∈ annulus d R ∧
      annWeight d R (flipAt i k) = annWeight d R k := fun k hk i => by
  refine ⟨?_, rfl⟩
  rw [mem_annulus] at hk ⊢
  rw [norm_freqVec_eq_of_sq (norm_sq_freqVec_flipAt i k)]
  exact hk

lemma annulus_swap (R : ℕ) :
    ∀ k ∈ annulus d R, ∀ i j, k ∘ Equiv.swap i j ∈ annulus d R ∧
      annWeight d R (k ∘ Equiv.swap i j) = annWeight d R k := fun k hk i j => by
  refine ⟨?_, rfl⟩
  rw [mem_annulus] at hk ⊢
  rw [norm_freqVec_eq_of_sq (norm_sq_freqVec_swap i j k)]
  exact hk

lemma annWeight_nonneg (R : ℕ) (k : Fin d → ℤ) : 0 ≤ annWeight d R k := by
  unfold annWeight; positivity

/-! ### The pair part of a family sum -/

lemma lapl_const (c : ℝ) (p : E d) : lapl (fun _ : E d => c) p = 0 := by
  simp [lapl]

/-- For the pure pair energy `βH_N`: `∑_v D_v²(βH_N)(X) = β N⁻¹ ∑_{i<j} S^K_w : D²G`. -/
theorem family_sum_D2_pair {ι : Type*} [Fintype ι] {s a β : ℝ} (hsd : s < (d : ℝ))
    (K : Finset (Fin d → ℤ)) (hK : (0 : Fin d → ℤ) ∉ K) (Ev : (Fin d → ℤ) → ι → E d)
    (hE : ∀ k, Orthonormal ℝ (Ev k)) (hcard : Fintype.card ι + 1 = d)
    (hEk : ∀ k i, ⟪Ev k i, freqVec k⟫ = 0) (w : (Fin d → ℤ) → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hflip : ∀ k ∈ K, ∀ i, flipAt i k ∈ K ∧ w (flipAt i k) = w k)
    (hswap : ∀ k ∈ K, ∀ i j, k ∘ Equiv.swap i j ∈ K ∧ w (k ∘ Equiv.swap i j) = w k)
    {X : Configuration d N} (hX : X ∉ CollisionSet d N) :
    ∑ v, commonDeriv (shearFamily K Ev w v) (commonDeriv (shearFamily K Ev w v)
        (fun X => β * PairEnergy (RieszKernel d s a 0) X)) X =
      β * ((N : ℝ)⁻¹ * pairContr s a (covSK w K) X) := by
  have hU : (fun X : Configuration d N => β * PairEnergy (RieszKernel d s a 0) X) =
      fun X => -∑ i, Real.log ((fun _ : UnitAddTorus (Fin d) => (1 : ℝ)) (X i)) +
        β * PairEnergy (RieszKernel d s a 0) X := funext fun X => by simp
  rw [hU, family_sum_D2U (a := a) hsd (fun _ => 1) (fun _ => 0) (fun x => by simp) contDiff_const
    K hK Ev hE hcard hEk w hw hflip hswap hX]
  simp only [lapl_const, sum_const_zero, mul_zero, neg_zero, zero_add]
  rfl

/-! ### Homogeneous form of the moment bound -/

lemma coordinateGradient_const_mul (r : ℝ) {h : Configuration d N → ℝ}
    (hh : Differentiable ℝ (fun y => h (ConfigurationLift d N y))) (X : Configuration d N) :
    CoordinateGradient (fun X => r * h X) X = r • CoordinateGradient h X := by
  ext ij
  rw [coordinateGradient_eq, coordinateGradient_eq, PiLp.smul_apply, PiLp.toLp_apply,
    PiLp.toLp_apply, smul_eq_mul]
  have : fderiv ℝ (fun y => r * h (ConfigurationLift d N y)) (configRep d N X) =
      r • fderiv ℝ (fun y => h (ConfigurationLift d N y)) (configRep d N X) :=
    ((hh _).hasFDerivAt.const_mul r).fderiv
  rw [this]
  rfl

/-- **eq:regularity-moment, homogeneous form**: `I_t(h) ≤ C (E_P[h²] + E_P(h))` for every
smooth `h` (by applying `regularity_moment` to `h / ‖h‖`). -/
theorem regularity_moment_hom (hd : 2 ≤ d) {s a B κ α t : ℝ} (L : ℝ≥0)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hαd : s + 1 - α < d)
    (ht : max (((d : ℝ) + s) / 2) (s + 1 - α) < t) (htd : t < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ (c : ℝ) (b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ),
      ContDiff ℝ ∞ (fun z => b₁ (torusProj d z)) →
      ContDiff ℝ ∞ (fun z => b₂ (torusProj d z)) →
      ContDiff ℝ ∞ (fun z => b₃ (torusProj d z)) →
      LipschitzWith L (fun z => b₁ (torusProj d z)) →
      LipschitzWith L (fun z => b₂ (torusProj d z)) →
      LipschitzWith L (fun z => b₃ (torusProj d z)) →
      (∀ z, -κ ≤ ∑ j, fderiv ℝ (fderiv ℝ (fun z => b₁ (torusProj d z))) z
        (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) →
      (∀ z u, fderiv ℝ (fderiv ℝ (fun z => b₂ (torusProj d z))) z u u ≤ κ * ‖u‖ ^ 2) →
      (0 < α → ∀ z z', ‖fderiv ℝ (fun z => b₃ (torusProj d z)) z -
        fderiv ℝ (fun z => b₃ (torusProj d z)) z'‖ ≤ L * ‖z - z'‖ ^ α) →
      ∀ h : Configuration d N → ℝ, h ∈ SmoothCore d N →
      let P := CanonicalLaw (N := N) (RieszKernel d s a 0)
        (fun x => Real.exp (c + b₁ x + b₂ x + b₃ x)) β
      β / (N : ℝ) ^ 2 * ∫ X, h X ^ 2 *
          ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-t) else 0) ∂P ≤
        C * (∫ X, h X ^ 2 ∂P + ∫ X, ‖CoordinateGradient h X‖ ^ 2 ∂P) := by
  obtain ⟨C, hC⟩ := regularity_moment (B := B) (κ := κ) hd L hs hsd ha hα0 hα1 hαd ht htd
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro N hN β hβ hβB c b₁ b₂ b₃ hb₁ hb₂ hb₃ hL₁ hL₂ hL₃ hΔ₁ hD₂ hH₃ h hhS P
  have hd1 : 1 ≤ d := by omega
  have hhS' : ContDiff ℝ ∞ (fun y => h (ConfigurationLift d N y)) := hhS
  have hh1 : ContDiff ℝ 1 (fun y => h (ConfigurationLift d N y)) := hhS'.of_le (by simp)
  have hb : ContDiff ℝ ∞ (fun z => (fun x => c + b₁ x + b₂ x + b₃ x) (torusProj d z)) :=
    ((contDiff_const.add hb₁).add hb₂).add hb₃
  obtain ⟨-, hq0, -, hqm, Q, hqQ⟩ := expRef_facts (b := fun x => c + b₁ x + b₂ x + b₃ x) hb
  have : IsFiniteMeasure P :=
    isFiniteMeasure_canonicalLaw hd hs hsd ha hβ (fun x => (hq0 x).le) hqQ
  have hhm : Measurable h := measurable_of_lift hh1.continuous
  obtain ⟨Ch, hCh⟩ := exists_abs_le_of_lift hh1.continuous
  have hh2 : Integrable (fun X => h X ^ 2) P :=
    integrable_of_abs_le (hhm.pow_const 2) (C := Ch ^ 2) fun X => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hCh X) 2
  set m := ∫ X, h X ^ 2 ∂P
  set Eh := ∫ X, ‖CoordinateGradient h X‖ ^ 2 ∂P
  have hm0 : 0 ≤ m := integral_nonneg fun X => sq_nonneg _
  have hE0 : 0 ≤ Eh := integral_nonneg fun X => sq_nonneg _
  set S : Configuration d N → ℝ := fun X =>
    ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-t) else 0)
  rcases hm0.eq_or_lt with hm | hm
  · -- `h = 0` a.e.
    have hz : (fun X => h X ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun X => sq_nonneg _) hh2).1 hm.symm
    have : ∫ X, h X ^ 2 * S X ∂P = 0 := by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (by
        filter_upwards [hz] with X hX
        simp only [Pi.zero_apply] at hX
        rw [hX, zero_mul])]
      simp
    rw [this, mul_zero]
    exact mul_nonneg (le_max_right _ _) (by linarith)
  · -- normalize
    set r := (√m)⁻¹
    have hr2 : r ^ 2 = m⁻¹ := by rw [inv_pow, Real.sq_sqrt hm0]
    set f : Configuration d N → ℝ := fun X => r * h X
    have hfS : f ∈ SmoothCore d N := by
      show ContDiff ℝ ∞ (fun y => r * h (ConfigurationLift d N y))
      exact contDiff_const.mul hhS'
    have hf2 : ∀ X, f X ^ 2 = m⁻¹ * h X ^ 2 := fun X => by simp only [f]; rw [mul_pow, hr2]
    have hfm : ∫ X, f X ^ 2 ∂P = 1 := by
      simp only [hf2]; rw [integral_const_mul, inv_mul_cancel₀ hm.ne']
    have hgf : ∀ X, ‖CoordinateGradient f X‖ ^ 2 = m⁻¹ * ‖CoordinateGradient h X‖ ^ 2 :=
      fun X => by
        rw [coordinateGradient_const_mul r (hh1.differentiable one_ne_zero), norm_smul,
          mul_pow, Real.norm_eq_abs, sq_abs, hr2]
    have hmain := hC N hN β hβ hβB c b₁ b₂ b₃ hb₁ hb₂ hb₃ hL₁ hL₂ hL₃ hΔ₁ hD₂ hH₃ f hfS hfm
    simp only [hf2, hgf, mul_assoc, integral_const_mul] at hmain
    -- multiply through by `m`
    have h1 : β / (N : ℝ) ^ 2 * ∫ X, h X ^ 2 * S X ∂P ≤ C * (m + Eh) := by
      have e : β / (N : ℝ) ^ 2 * (m⁻¹ * ∫ X, h X ^ 2 * S X ∂P) =
          m⁻¹ * (β / (N : ℝ) ^ 2 * ∫ X, h X ^ 2 * S X ∂P) := by ring
      have e2 : C * (1 + m⁻¹ * Eh) = m⁻¹ * (C * (m + Eh)) := by field_simp
      rw [e, e2] at hmain
      exact le_of_mul_le_mul_left hmain (inv_pos.mpr hm)
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))

/-! ### `eq:regularity-common` -/

lemma rpow_le_of_le_sqrt {p t : ℝ} (hp : 0 < p) (hpt : p ≤ t) (r : ℝ) (hr : 0 ≤ r)
    (hrd : r ≤ √(d : ℝ)) : r ^ (-p) ≤ (√(d : ℝ)) ^ (t - p) * r ^ (-t) := by
  rcases hr.eq_or_lt with rfl | hr0
  · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]; simp
  · have e : r ^ (-p) = r ^ (t - p) * r ^ (-t) := by rw [← Real.rpow_add hr0]; congr 1; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr0.le hrd (by linarith))
      (Real.rpow_nonneg hr0.le _)

lemma common_arith {Hh T a₀ κ L Cb β N Ninv m Eh D1 Ia Mt It B np Ct : ℝ} (hβ : 0 ≤ β)
    (hβB : β ≤ B) (hN1 : 1 ≤ N) (hNinv : Ninv = N⁻¹) (ha0 : 0 ≤ a₀) (ha1 : a₀ ≤ 1) (hL : 0 ≤ L)
    (hCb : 0 ≤ Cb) (hm : 0 ≤ m) (hE : 0 ≤ Eh) (hD1 : 0 ≤ D1) (hMt : 0 ≤ Mt) (hnp0 : 0 ≤ np)
    (hnpN : np ≤ N ^ 2)
    (hsec : T - Hh ≤ D1 * 1 * N * Eh)
    (hlow : -(a₀ * κ * N * m) - 2 * (N * (a₀ * L) ^ 2 * m + Eh) - 2 * (N * (3 * L) * (a₀ * L) * m) -
      a₀ * Cb * β * Ninv * Ia ≤ T)
    (hIa : Ia ≤ 2 * np * m + Mt * It) (hIa0 : 0 ≤ Ia)
    (hIt : β / N ^ 2 * (2 * It) ≤ Ct * (m + Eh)) (hIt0 : 0 ≤ It) (hCt : 0 ≤ Ct) :
    -Hh ≤ (D1 + 2 + Cb * Mt * Ct + |κ| + 2 * L ^ 2 + 6 * L ^ 2 + 2 * Cb * B) * N * (Eh + m) := by
  subst hNinv
  have hN0 : 0 < N := by linarith
  have hk : a₀ * Cb * β * N⁻¹ * Ia ≤ Cb * β * N⁻¹ * (2 * np * m + Mt * It) := by
    have h0 : 0 ≤ Cb * β * N⁻¹ := by positivity
    calc a₀ * Cb * β * N⁻¹ * Ia ≤ 1 * Cb * β * N⁻¹ * Ia := by
          have := mul_le_mul_of_nonneg_right ha1 (mul_nonneg h0 hIa0)
          linarith [show a₀ * Cb * β * N⁻¹ * Ia = a₀ * (Cb * β * N⁻¹ * Ia) by ring,
            show 1 * Cb * β * N⁻¹ * Ia = 1 * (Cb * β * N⁻¹ * Ia) by ring]
      _ ≤ Cb * β * N⁻¹ * (2 * np * m + Mt * It) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hIa h0
  have hnp : β * N⁻¹ * np ≤ B * N := by
    calc β * N⁻¹ * np ≤ β * N⁻¹ * N ^ 2 := mul_le_mul_of_nonneg_left hnpN (by positivity)
      _ = β * N := by field_simp
      _ ≤ B * N := mul_le_mul_of_nonneg_right hβB hN0.le
  have hIt' : β * N⁻¹ * It ≤ N * (Ct * (m + Eh)) / 2 := by
    have e : β / N ^ 2 * (2 * It) = 2 * (β * N⁻¹ * It) / N := by field_simp
    rw [e, div_le_iff₀ hN0] at hIt
    linarith
  have t1 : Cb * β * N⁻¹ * (2 * np * m + Mt * It) ≤
      2 * Cb * B * N * m + Cb * Mt * (N * (Ct * (m + Eh)) / 2) := by
    have e : Cb * β * N⁻¹ * (2 * np * m + Mt * It) =
        2 * Cb * m * (β * N⁻¹ * np) + Cb * Mt * (β * N⁻¹ * It) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hnp (by positivity : (0 : ℝ) ≤ 2 * Cb * m)
    have := mul_le_mul_of_nonneg_left hIt' (by positivity : (0 : ℝ) ≤ Cb * Mt)
    linarith
  have t2 : a₀ * κ * N * m ≤ |κ| * N * m := by
    have : a₀ * κ ≤ |κ| := (mul_le_mul_of_nonneg_left (le_abs_self κ) ha0).trans
      (by nlinarith [abs_nonneg κ])
    have := mul_le_mul_of_nonneg_right this (mul_nonneg hN0.le hm)
    linarith [show a₀ * κ * N * m = a₀ * κ * (N * m) by ring,
      show |κ| * N * m = |κ| * (N * m) by ring]
  have t3 : N * (a₀ * L) ^ 2 * m ≤ N * L ^ 2 * m := by
    have : (a₀ * L) ^ 2 ≤ L ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ha0 ha1)
    have := mul_le_mul_of_nonneg_left this (mul_nonneg hN0.le hm)
    linarith [show N * (a₀ * L) ^ 2 * m = N * m * (a₀ * L) ^ 2 by ring,
      show N * L ^ 2 * m = N * m * L ^ 2 by ring]
  have t4 : N * (3 * L) * (a₀ * L) * m ≤ 3 * L ^ 2 * N * m := by
    have : a₀ * L ≤ L := mul_le_of_le_one_left hL ha1
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ N * (3 * L) * m)
    linarith
  have hEN : 2 * Eh ≤ 2 * N * Eh := by
    have := mul_le_mul_of_nonneg_right hN1 hE
    linarith
  have hCtE : Cb * Mt * (N * (Ct * (m + Eh)) / 2) ≤ Cb * Mt * Ct * N * (Eh + m) := by
    have : 0 ≤ Cb * Mt * Ct * N * (Eh + m) := by positivity
    linarith
  have hfin : (D1 + 2 + Cb * Mt * Ct + |κ| + 2 * L ^ 2 + 6 * L ^ 2 + 2 * Cb * B) * N * (Eh + m) =
      D1 * N * Eh + D1 * N * m + 2 * N * Eh + 2 * N * m + Cb * Mt * Ct * N * (Eh + m) +
      |κ| * N * Eh + |κ| * N * m + 2 * L ^ 2 * N * Eh + 2 * L ^ 2 * N * m +
      6 * L ^ 2 * N * Eh + 6 * L ^ 2 * N * m + 2 * Cb * B * N * Eh + 2 * Cb * B * N * m := by ring
  have hpos : 0 ≤ D1 * N * m + 2 * N * m + |κ| * N * Eh + 2 * L ^ 2 * N * Eh +
      6 * L ^ 2 * N * Eh + 2 * Cb * B * N * Eh := by
    have : 0 ≤ B := hβ.trans hβB
    positivity
  rw [hfin]
  linarith

/-- **eq:regularity-common.**  Under the hypotheses of `thm:scoreextension` with smooth summands,
there is `C` (depending only on `d, s, a, B, L, κ, α`) such that for all `N ≥ 2`, `0 ≤ β ≤ B`,
admissible `q = e^{c+b₁+b₂+b₃}`, every annulus `R ≥ 1` (weights uniform of mass one on
`R ≤ |k| ≤ 2R`, sine–cosine fields over orthonormal bases `Ev k` of `k^⊥`) and smooth `h`:
`-E_P[h² ∑_v D_v² βH_N] ≤ C N (E_P(h) + E_P[h²])`. -/
theorem regularity_common (hd : 2 ≤ d) {s a B κ α : ℝ} (L : ℝ≥0)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hαd : s + 1 - α < d) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ (c : ℝ) (b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ),
      ContDiff ℝ ∞ (fun z => b₁ (torusProj d z)) →
      ContDiff ℝ ∞ (fun z => b₂ (torusProj d z)) →
      ContDiff ℝ ∞ (fun z => b₃ (torusProj d z)) →
      LipschitzWith L (fun z => b₁ (torusProj d z)) →
      LipschitzWith L (fun z => b₂ (torusProj d z)) →
      LipschitzWith L (fun z => b₃ (torusProj d z)) →
      (∀ z, -κ ≤ ∑ j, fderiv ℝ (fderiv ℝ (fun z => b₁ (torusProj d z))) z
        (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) →
      (∀ z u, fderiv ℝ (fderiv ℝ (fun z => b₂ (torusProj d z))) z u u ≤ κ * ‖u‖ ^ 2) →
      (0 < α → ∀ z z', ‖fderiv ℝ (fun z => b₃ (torusProj d z)) z -
        fderiv ℝ (fun z => b₃ (torusProj d z)) z'‖ ≤ L * ‖z - z'‖ ^ α) →
      ∀ R : ℕ, 1 ≤ R → ∀ (ι : Type u) [Fintype ι] (Ev : (Fin d → ℤ) → ι → E d),
      (∀ k, Orthonormal ℝ (Ev k)) → Fintype.card ι + 1 = d → (∀ k i, ⟪Ev k i, freqVec k⟫ = 0) →
      ∀ h : Configuration d N → ℝ, h ∈ SmoothCore d N →
      let P := CanonicalLaw (N := N) (RieszKernel d s a 0)
        (fun x => Real.exp (c + b₁ x + b₂ x + b₃ x)) β;
      -∫ X, h X ^ 2 * (∑ v, commonDeriv (shearFamily (annulus d R) Ev (annWeight d R) v)
          (commonDeriv (shearFamily (annulus d R) Ev (annWeight d R) v)
            (fun X => β * PairEnergy (RieszKernel d s a 0) X)) X) ∂P ≤
        C * N * (∫ X, ‖CoordinateGradient h X‖ ^ 2 ∂P + ∫ X, h X ^ 2 ∂P) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 1 ≤ d := by omega
  have hs0 : 0 < s := by linarith
  obtain ⟨t, ht, htd, hst, -, -⟩ := exponent_t (d : ℝ) s α hs hsd hαd
  have hp3 : s + 1 - α < t := (le_max_right _ _).trans_lt ht
  obtain ⟨Ct, hCt, hmom⟩ := regularity_moment_hom (B := B) (κ := κ) hd L hs hsd ha hα0 hα1 hαd
    ht htd
  obtain ⟨Cb, hCb, hback⟩ := background_lower (κ := κ) hd L hs hsd ha hα0 hαd
  set Mt := (√(d : ℝ)) ^ (t - s) + (√(d : ℝ)) ^ (t - (s + 1 - α))
  have hMt : 0 ≤ Mt := by positivity
  refine ⟨((d : ℝ) - 1) + 2 + Cb * Mt * Ct + |κ| + 2 * L ^ 2 + 6 * L ^ 2 + 2 * Cb * B, ?_⟩
  intro N hN β hβ hβB c b₁ b₂ b₃ hb₁ hb₂ hb₃ hL₁ hL₂ hL₃ hΔ₁ hD₂ hH₃ R hR ι _ Ev hEo hcard hEk
    h hhS P
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hhS' : ContDiff ℝ ∞ (fun y => h (ConfigurationLift d N y)) := hhS
  have hh1 : ContDiff ℝ 1 (fun y => h (ConfigurationLift d N y)) := hhS'.of_le (by simp)
  set b : UnitAddTorus (Fin d) → ℝ := fun x => c + b₁ x + b₂ x + b₃ x
  have hb : ContDiff ℝ ∞ (fun z => b (torusProj d z)) :=
    ((contDiff_const.add hb₁).add hb₂).add hb₃
  obtain ⟨-, hq0, -, hqm, Q, hqQ⟩ := expRef_facts hb
  have : IsFiniteMeasure P :=
    isFiniteMeasure_canonicalLaw hd hs hsd ha hβ (fun x => (hq0 x).le) hqQ
  have hhm : Measurable h := measurable_of_lift hh1.continuous
  obtain ⟨Ch, hCh⟩ := exists_abs_le_of_lift hh1.continuous
  set K := annulus d R
  set w := annWeight d R
  have hK := zero_not_mem_annulus (d := d) hR
  -- summed second-order inequality with `W = 1`
  obtain ⟨-, hHi, hsec⟩ := family_second_bound (N := N) hd hs hsd ha hβ b hb K hK Ev hEo hcard hEk
    w (annWeight_nonneg R) (annulus_flip R) (annulus_swap R) (annWeight_sum_le R) h hh1
  have hsc := (shear_covariance_scalar K hK Ev hEo hcard hEk w (annWeight_nonneg R)
    (annulus_flip R) (annulus_swap R)).2 1 (annWeight_sum_le R)
  obtain ⟨-, hlow⟩ := hback N β hβ c b₁ b₂ b₃ hb₁ hb₂ hb₃ hL₁ hL₂ hL₃ hΔ₁ hD₂ hH₃
    (covScalar d K w) hsc.1 h hh1
  -- the left side is the pair part
  have hLHS : ∫ X, h X ^ 2 * (∑ v, commonDeriv (shearFamily K Ev w v)
      (commonDeriv (shearFamily K Ev w v) (fun X => β * PairEnergy (RieszKernel d s a 0) X)) X) ∂P =
      ∫ X, h X ^ 2 * (β * ((N : ℝ)⁻¹ * pairContr s a (covSK w K) X)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [ae_not_collision_canonical hd1 (RieszKernel d s a 0) _ β] with X hX
    rw [family_sum_D2_pair (a := a) hsd K hK Ev hEo hcard hEk w (annWeight_nonneg R)
      (annulus_flip R) (annulus_swap R) hX]
  rw [hLHS]
  -- the moment bound for `h`
  have hmom' := hmom N hN β hβ hβB c b₁ b₂ b₃ hb₁ hb₂ hb₃ hL₁ hL₂ hL₃ hΔ₁ hD₂ hH₃ h hhS
  -- compare the pair-source integral with the `t`-moment
  have hT : Integrable (pairPow (N := N) t) P := integrable_pairSum fun i j hij =>
    integrable_torusDist_rpow hd hs hsd ha hβ hqm (fun x => (hq0 x).le) hqQ htd hij.ne
  have hhT : Integrable (fun X => h X ^ 2 * pairPow t X) P := integrable_sq_mul hhm hCh hT
  have hh2 : Integrable (fun X => h X ^ 2) P :=
    integrable_of_abs_le (hhm.pow_const 2) (C := Ch ^ 2) fun X => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hCh X) 2
  have hSa : Integrable (fun X => h X ^ 2 * ∑ i, ∑ j, (if i < j then
      2 + torusDist (X i) (X j) ^ (-s) + torusDist (X i) (X j) ^ (-(s + 1 - α)) else 0)) P := by
    refine integrable_sq_mul hhm hCh (integrable_pairSum fun i j hij => ?_)
    exact ((integrable_const 2).add (integrable_torusDist_rpow hd hs hsd ha hβ hqm
      (fun x => (hq0 x).le) hqQ hsd hij.ne)).add (integrable_torusDist_rpow hd hs hsd ha hβ hqm
      (fun x => (hq0 x).le) hqQ hαd hij.ne)
  set np : ℝ := ∑ i : Fin N, ∑ j : Fin N, (if i < j then (1 : ℝ) else 0)
  have hIa : ∫ X, h X ^ 2 * ∑ i, ∑ j, (if i < j then
      2 + torusDist (X i) (X j) ^ (-s) + torusDist (X i) (X j) ^ (-(s + 1 - α)) else 0) ∂P ≤
      2 * np * ∫ X, h X ^ 2 ∂P + Mt * ∫ X, h X ^ 2 * pairPow t X ∂P := by
    have hpt : ∀ X : Configuration d N, (∑ i, ∑ j, (if i < j then
        2 + torusDist (X i) (X j) ^ (-s) + torusDist (X i) (X j) ^ (-(s + 1 - α)) else 0)) ≤
        Mt * pairPow t X + 2 * np := fun X => by
      rw [pairPow, ← pairSum_affine]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      split_ifs
      · have h1 := rpow_le_of_le_sqrt hs0 hst.le _ (torusDist_nonneg (X i) (X j))
          (torusDist_le_sqrt _ _)
        have h2 := rpow_le_of_le_sqrt (p := s + 1 - α) (by linarith) hp3.le _
          (torusDist_nonneg (X i) (X j)) (torusDist_le_sqrt _ _)
        have h0 := Real.rpow_nonneg (torusDist_nonneg (X i) (X j)) (-t)
        simp only [Mt]
        nlinarith
      · rfl
    have hi : Integrable (fun X => Mt * (h X ^ 2 * pairPow t X) + 2 * np * h X ^ 2) P :=
      (hhT.const_mul _).add (hh2.const_mul _)
    have h1 := integral_mono hSa hi fun X => by
      have := mul_le_mul_of_nonneg_left (hpt X) (sq_nonneg (h X))
      simp only
      nlinarith
    rw [integral_add (hhT.const_mul _) (hh2.const_mul _), integral_const_mul,
      integral_const_mul] at h1
    linarith
  have hIt : β / (N : ℝ) ^ 2 * (2 * ∫ X, h X ^ 2 * pairPow t X ∂P) ≤
      Ct * (∫ X, h X ^ 2 ∂P + ∫ X, ‖CoordinateGradient h X‖ ^ 2 ∂P) := by
    have e : ∫ X, h X ^ 2 * ∑ i, ∑ k, (if i ≠ k then torusDist (X i) (X k) ^ (-t) else 0) ∂P =
        2 * ∫ X, h X ^ 2 * pairPow t X ∂P := by
      rw [← integral_const_mul]
      congr 1; funext X
      rw [offDiag_eq_two_lt, pairPow]; ring
    rw [← e]; exact hmom'
  have hdd : ((Fintype.card ι : ℕ) : ℝ) = (d : ℝ) - 1 := by
    have : Fintype.card ι = d - 1 := by omega
    rw [this, Nat.cast_sub hd1]; simp
  rw [hdd] at hsec
  have hIa0 : 0 ≤ ∫ X, h X ^ 2 * ∑ i, ∑ j, (if i < j then
      2 + torusDist (X i) (X j) ^ (-s) + torusDist (X i) (X j) ^ (-(s + 1 - α)) else 0) ∂P :=
    integral_nonneg fun X => mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => sum_nonneg fun j _ => by
      split_ifs
      · have := Real.rpow_nonneg (torusDist_nonneg (X i) (X j)) (-s)
        have := Real.rpow_nonneg (torusDist_nonneg (X i) (X j)) (-(s + 1 - α))
        linarith
      · rfl)
  exact common_arith hβ hβB hN1 rfl hsc.1 hsc.2 L.2 hCb (integral_nonneg fun X => sq_nonneg _)
    (integral_nonneg fun X => sq_nonneg _) (by linarith) hMt pairCount_nonneg pairCount_le
    hsec hlow hIa hIa0 hIt
    (integral_nonneg fun X => mul_nonneg (sq_nonneg _) (pairPow_nonneg t X)) hCt

end RieszPoincare.Providers.TorusPair
