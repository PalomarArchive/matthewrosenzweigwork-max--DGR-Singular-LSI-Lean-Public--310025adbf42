import RieszPoincare.Providers.EuclidReplGap.Kernel
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Euclidean replacement gap for fixed parameters (E-18)

Source: §4.3, `pr:euclidean-bulk#replacement-gap` (L2407–L2430), with
`#replacement-single-coordinate` (L2361–L2381) and `#kernel-bounds` (L2390–L2407).

`eu_gap_core`: for `σ` a probability measure with `σ ≤ Q dx` on which `aG` is positive
semidefinite, the normalised constrained law `P* = c e^{-aE} 1{adm} σ^{⊗N}`, `a = β/N`,
`0 ≤ β ≤ B`, and `K`, then `N`, above explicit thresholds, every bounded measurable `f` has
`(z_*/8) Var_{P*} f ≤ J(f)`, `z_* = e^{-BΓ}`, `J(f) = ∑_i ½ ∫ ρ b (f(X^{i→z}) - f(X))²`.
Inputs: the generic `abstract_replacement_gap` and `occ_diagonal` (copied torus files), the
Euclidean kernel bounds (`Kernel.lean`), and the threshold arithmetic below (adapted from the torus
`Thresholds.lean`, with the Euclidean caps `bulkCap`).
-/

set_option autoImplicit false

open MeasureTheory Set Finset ProbabilityTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace RieszPoincare.Providers.EuclidReplGap

open RieszPoincare.Providers.PeriodicBulk
open RieszPoincare.Providers.EuclidBulk (dyadicIndex dyadicCell bulkCap)
open RieszPoincare.Providers.EuclidBulkCore (euG gridLevel)

attribute [local instance] occDec

/-! ### Threshold arithmetic -/

/-- `y_j^e = (2^{-e})^j` for `y_j = 2^{-j}`. -/
lemma inv_two_pow_rpow' (j : ℕ) (e : ℝ) :
    (((2 : ℝ) ^ j)⁻¹) ^ e = (((2 : ℝ) ^ e)⁻¹) ^ j := by
  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (by norm_num), inv_pow,
    ← Real.rpow_mul_natCast (by norm_num), mul_comm]

/-- **Forbidden-mass sum** (L2367–L2373): `∑_{j ≤ J} (N/k_j) Q 2^{-jd} ≤ (Q/K)/(1 - 2^{-(d-u)})`. -/
lemma eu_forbidden_geom_le (d : ℕ) (K : ℝ) (hK : 0 < K) (M N : ℕ) (hN : 0 < N) (u : ℝ)
    (hud : u < d) (Q : ℝ) (hQ : 0 ≤ Q) (J : ℕ) :
    ∑ j ∈ range (J + 1), (N : ℝ) / bulkCap K u M N j * (Q * ((2 : ℝ) ^ j)⁻¹ ^ d) ≤
      Q / K / (1 - ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹) := by
  set r : ℝ := ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by linarith))
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hterm : ∀ j ∈ range (J + 1),
      (N : ℝ) / bulkCap K u M N j * (Q * ((2 : ℝ) ^ j)⁻¹ ^ d) ≤ Q / K * r ^ j := by
    intro j _
    set y : ℝ := ((2 : ℝ) ^ j)⁻¹ with hy
    have hy0 : 0 < y := by positivity
    have hyu : 0 < y ^ u := Real.rpow_pos_of_pos hy0 u
    have hk := bulkCap_ge K u M N j
    have hkpos : 0 < K * N * y ^ u := by positivity
    have h1 : (N : ℝ) / bulkCap K u M N j ≤ 1 / (K * y ^ u) := by
      rw [div_le_div_iff₀ (hkpos.trans_le hk) (by positivity)]
      nlinarith
    have hyd : y ^ d = y ^ u * y ^ ((d : ℝ) - u) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hy0]; ring_nf
    have hyr : y ^ ((d : ℝ) - u) = r ^ j := by rw [hy, inv_two_pow_rpow']
    calc (N : ℝ) / bulkCap K u M N j * (Q * y ^ d) ≤ 1 / (K * y ^ u) * (Q * y ^ d) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Q / K * r ^ j := by
          rw [hyd, ← hyr]; field_simp
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, div_eq_mul_inv (Q / K)]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hQ hK.le)
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := J + 1) hr0 hr1
  rw [Finset.range_eq_Ico]
  simpa [div_eq_mul_inv] using this

/-- **Saturated-cell sum**: if `N' ≤ t K N`, then `∑_{j ≤ J, k_j ≤ N'} Q 2^{-jd} ≤ 2 Q t^{d/u}`. -/
lemma eu_sat_geom_le (d : ℕ) (hd : 1 ≤ d) (K : ℝ) (hK : 0 < K) (M N : ℕ) (hN : 0 < N) (u : ℝ)
    (hu : 0 < u) (Q : ℝ) (hQ : 0 ≤ Q) (J N' : ℕ) (t : ℝ) (ht : (N' : ℝ) ≤ t * (K * N)) :
    ∑ j ∈ (range (J + 1)).filter (fun j => bulkCap K u M N j ≤ N'),
        Q * ((2 : ℝ) ^ j)⁻¹ ^ d ≤ 2 * Q * t ^ ((d : ℝ) / u) := by
  set S := (range (J + 1)).filter (fun j => bulkCap K u M N j ≤ N')
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlev : ∀ j ∈ S, ((2 : ℝ) ^ j)⁻¹ ^ d ≤ t ^ ((d : ℝ) / u) := by
    intro j hj
    have hj' := (Finset.mem_filter.1 hj).2
    set y : ℝ := ((2 : ℝ) ^ j)⁻¹
    have hy0 : 0 < y := by positivity
    have hk := bulkCap_ge K u M N j
    have h1 : K * N * y ^ u ≤ t * (K * N) :=
      hk.trans ((by exact_mod_cast hj' : (bulkCap K u M N j : ℝ) ≤ N').trans ht)
    have hKN : 0 < K * N := by positivity
    have h2 : y ^ u ≤ t := by nlinarith [Real.rpow_pos_of_pos hy0 u]
    have ht0 : 0 ≤ t := (Real.rpow_pos_of_pos hy0 u).le.trans h2
    have h3 : y ≤ t ^ (1 / u) := by
      have := Real.rpow_le_rpow (Real.rpow_pos_of_pos hy0 u).le h2 (by positivity : 0 ≤ 1 / u)
      rwa [← Real.rpow_mul hy0.le, mul_one_div_cancel hu.ne', Real.rpow_one] at this
    calc y ^ d ≤ (t ^ (1 / u)) ^ d := pow_le_pow_left₀ hy0.le h3 d
      _ = t ^ ((d : ℝ) / u) := by
          rw [← Real.rpow_mul_natCast ht0]; ring_nf
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.sum_empty]
    have : 0 ≤ t ^ ((d : ℝ) / u) := by
      rcases le_or_gt 0 t with ht0 | ht0
      · positivity
      · exfalso
        have : (0 : ℝ) ≤ N' := Nat.cast_nonneg _
        nlinarith [mul_pos hK hNr]
    positivity
  set j₀ := S.min' hS
  have hj₀ : j₀ ∈ S := S.min'_mem hS
  set r : ℝ := ((2 : ℝ) ^ d)⁻¹
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd)
  have hpow : ∀ j, ((2 : ℝ) ^ j)⁻¹ ^ d = r ^ j := by
    intro j; rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  have hsub : S ⊆ Ico j₀ (J + 1) := by
    intro j hj
    have := S.min'_le j hj
    have hjJ := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    exact Finset.mem_Ico.2 ⟨this, hjJ⟩
  calc ∑ j ∈ S, Q * ((2 : ℝ) ^ j)⁻¹ ^ d = Q * ∑ j ∈ S, r ^ j := by
        rw [Finset.mul_sum]; simp_rw [hpow]
    _ ≤ Q * ∑ j ∈ Ico j₀ (J + 1), r ^ j :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun j _ _ => pow_nonneg hr0 j) hQ
    _ ≤ Q * (r ^ j₀ / (1 - r)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hr0 (by linarith)) hQ
    _ ≤ Q * (2 * r ^ j₀) := by
        refine mul_le_mul_of_nonneg_left ?_ hQ
        rw [div_le_iff₀ (by linarith)]
        nlinarith [pow_nonneg hr0 j₀]
    _ ≤ 2 * Q * t ^ ((d : ℝ) / u) := by
        rw [← hpow]
        nlinarith [hlev j₀ hj₀]

/-- **Numeric thresholds of the single-coordinate step** (L2373–L2381): under explicit lower
bounds on `K` and then `N`, for all `0 ≤ β ≤ B` and `a = β/N`, the insertion normalizer satisfies
`z_*/2 ≤ z₀(a) = e^{-aNΓ} - ∑_j (N/k_j) Q 2^{-jd}` and `4 (aΓ + ∑_{k_j ≤ N} Q 2^{-jd}) ≤ z_*/2`,
`z_* = e^{-BΓ}`. -/
lemma eu_thresholds (d : ℕ) (hd : 1 ≤ d) (K : ℝ) (hK : 0 < K) (M N : ℕ) (hN : 0 < N)
    (u : ℝ) (hu : 0 < u) (hud : u < d) (Q : ℝ) (hQ : 0 ≤ Q) (J : ℕ) (Γ B β : ℝ) (hΓ : 0 ≤ Γ)
    (hβB : β ≤ B)
    (hK1 : 4 * (Q / K / (1 - ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹)) ≤ Real.exp (-(B * Γ)))
    (hK2 : 32 * Q * (2 / K) ^ ((d : ℝ) / u) ≤ Real.exp (-(B * Γ)))
    (hN1 : 16 * B * Γ ≤ N * Real.exp (-(B * Γ))) :
    Real.exp (-(B * Γ)) / 2 ≤ Real.exp (-(β / N) * N * Γ) -
        ∑ j ∈ range (J + 1), (N : ℝ) / bulkCap K u M N j * (Q * ((2 : ℝ) ^ j)⁻¹ ^ d) ∧
      4 * (β / N * Γ + ∑ j ∈ (range (J + 1)).filter (fun j => bulkCap K u M N j ≤ N),
        Q * ((2 : ℝ) ^ j)⁻¹ ^ d) ≤ Real.exp (-(B * Γ)) / 2 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set e := Real.exp (-(B * Γ))
  have he : 0 < e := Real.exp_pos _
  have e1 : e ≤ Real.exp (-(β / N) * N * Γ) := by
    apply Real.exp_le_exp.2
    rw [neg_mul, neg_mul, div_mul_cancel₀ β hNr.ne', neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right hβB hΓ
  have e2 := eu_forbidden_geom_le d K hK M N hN u hud Q hQ J
  have e3 := eu_sat_geom_le d hd K hK M N hN u hu Q hQ J N (2 / K)
    (by rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hK.ne']; linarith)
  have e4 : β / N * Γ ≤ B * Γ / N := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hβB hΓ) hNr.le
  have e5 : 4 * (B * Γ / N) ≤ e / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ hNr (by norm_num)]; linarith
  constructor <;> linarith

/-! ### The gap for fixed parameters -/

/-- **`pr:euclidean-bulk#replacement-gap` for fixed `K, M, N, β`** (abstract `σ` form). -/
theorem eu_gap_core {d : ℕ} (hd : 2 ≤ d) {s b : ℝ} (hs : 0 < s) (hsd : s < d) (hb : 0 ≤ b)
    (σ : Measure (OneParticle d)) [IsProbabilityMeasure σ] (Q : ℝ) (hQ : 0 ≤ Q)
    (hσQ : ∀ g : OneParticle d → ℝ≥0∞, ∫⁻ x, g x ∂σ ≤ ENNReal.ofReal Q * ∫⁻ x, g x)
    (hpsd : ∀ a : ℝ, 0 ≤ a → ∀ F : OneParticle d → ℝ, Measurable F →
      Integrable (fun z => F z ^ 2) σ → 0 ≤ kform σ (fun z v => a * euG s b z v) F F)
    (K u : ℝ) (hK : 0 < K) (hu : 0 < u) (hud : u < d) (M N : ℕ) (hM : 2 ≤ M) (hN : 0 < N)
    (B β : ℝ) (hβ0 : 0 ≤ β) (hβB : β ≤ B)
    (hK1 : 4 * (Q / K / (1 - ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹)) ≤ Real.exp (-(B * euΓ d s b Q)))
    (hK2 : 128 * Q * (2 / K) ^ ((d : ℝ) / u) ≤ Real.exp (-(B * euΓ d s b Q)))
    (hK3 : 128 * Q * B * b * euω d s (Real.sqrt d * (2 / K) ^ (1 / u)) ≤
      Real.exp (-(B * euΓ d s b Q)))
    (hN1 : 64 * B * euΓ d s b Q ≤ N * Real.exp (-(B * euΓ d s b Q)))
    (hN2 : 64 * (B * b * (Real.sqrt d * (2 / K) ^ (1 / u)) ^ (-s)) ^ 2 ≤
      N * Real.exp (-(B * euΓ d s b Q)))
    (hN3 : B * b * (Real.sqrt d * (2 / K) ^ (1 / u)) ^ (-s) ≤ N)
    (c : ℝ) (hc : 0 < c)
    [IsProbabilityMeasure (Pstar σ fun X : Fin N → OneParticle d =>
      c * gibbsRho (euG s b) (β / N) (eadm d s K u M N) X)]
    (f : (Fin N → OneParticle d) → ℝ) (hfm : Measurable f) (C : ℝ) (hfC : ∀ X, |f X| ≤ C) :
    Real.exp (-(B * euΓ d s b Q)) / 8 *
        Var[f; Pstar σ fun X : Fin N → OneParticle d =>
          c * gibbsRho (euG s b) (β / N) (eadm d s K u M N) X] ≤
      ∑ i, (1 / 2) * ∫ p, (c * gibbsRho (euG s b) (β / N) (eadm d s K u M N) p.1) *
        gibbsB (euG s b) (β / N) (eadm d s K u M N) p *
          (f (Function.update p.1 i p.2) - f p.1) ^ 2
        ∂((Measure.pi fun _ : Fin N => σ).prod σ) := by
  have hd1 : 1 ≤ d := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set a := β / N with ha_def
  have ha : 0 ≤ a := div_nonneg hβ0 hNr.le
  have hNa : (N : ℝ) * a = β := by rw [ha_def]; field_simp
  have hB : 0 ≤ B := hβ0.trans hβB
  set Γ := euΓ d s b Q with hΓdef
  have hΓ : 0 ≤ Γ := euΓ_nonneg s hb hQ
  set e := Real.exp (-(B * Γ)) with hedef
  have he : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hB hΓ))
  set rad := Real.sqrt d * (2 / K) ^ (1 / u) with hraddef
  have hrad0 : 0 < rad := mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hd1))
    (Real.rpow_pos_of_pos (div_pos two_pos hK) _)
  set ω := euω d s rad with hωdef
  have hω0 : 0 ≤ ω := euω_nonneg s rad
  have hKd : 0 ≤ (2 / K) ^ ((d : ℝ) / u) := Real.rpow_nonneg (div_pos two_pos hK).le _
  have hQK : 0 ≤ Q * (2 / K) ^ ((d : ℝ) / u) := mul_nonneg hQ hKd
  -- well-formedness of the Gibbs data
  have hadm : ∀ n, MeasurableSet {Y : Fin n → OneParticle d | eadm d s K u M N n Y} :=
    fun n => measurableSet_eadm s K u M N n
  have hGm := measurable_euG (d := d) s b
  have hρm := measurable_gibbsRho (euG s b) a (eadm d s K u M N) hGm hadm c (N := N)
  have hbm := measurable_gibbsB (euG s b) a (eadm d s K u M N) hGm hadm (N := N)
  have hρ0 : ∀ X : Fin N → OneParticle d, 0 ≤ c * gibbsRho (euG s b) a (eadm d s K u M N) X :=
    fun X => gibbsRho_nonneg _ a _ c hc.le X
  have hb1 : ∀ p : (Fin N → OneParticle d) × OneParticle d,
      gibbsB (euG s b) a (eadm d s K u M N) p ≤ 1 :=
    fun p => gibbsB_le_one _ a _ ha (fun x y => euG_nonneg hb x y) p
  have hperm := occAdm_perm (fun j (x : OneParticle d) => dyadicIndex j x) (gridLevel s N)
    (fun j => bulkCap K u M N j)
  have hmono := occAdm_mono (fun j (x : OneParticle d) => dyadicIndex j x) (gridLevel s N)
    (fun j => bulkCap K u M N j)
  have hbal : ∀ i : Fin N, ∀ p,
      (fun X => c * gibbsRho (euG s b) a (eadm d s K u M N) X) (exch i p).1 *
        gibbsB (euG s b) a (eadm d s K u M N) (exch i p) =
      (fun X => c * gibbsRho (euG s b) a (eadm d s K u M N) X) p.1 *
        gibbsB (euG s b) a (eadm d s K u M N) p :=
    fun i p => gibbs_hbal _ a _ (euG_symm s b) hperm hmono c i p
  have hb0 := gibbsB_nonneg (euG s b) a (eadm d s K u M N) (N := N)
  -- the one-body inputs
  have hcell : ∀ j κ, σ.real ((fun j (x : OneParticle d) => dyadicIndex j x) j ⁻¹' {κ}) ≤
      Q * ((2 : ℝ) ^ j)⁻¹ ^ d := fun j κ =>
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hQ (by positivity))
      (sigma_cell_le σ Q hσQ hQ j κ)
  have hrow1 : ∀ y, ∫⁻ z, ENNReal.ofReal (euG s b z y) ∂σ ≤ ENNReal.ofReal Γ := by
    intro y
    have h := row_aG σ Q hσQ hd1 hs hsd hb hQ 1 zero_le_one y
    simp only [one_mul] at h
    refine (le_of_eq (lintegral_congr fun z => ?_)).trans h
    rw [abs_of_nonneg (euG_nonneg hb y z), euG_symm]
  have hGi : ∀ y, Integrable (fun z => euG s b z y) σ := fun y =>
    ⟨(hGm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z => euG_nonneg hb z y)).2
        ((hrow1 y).trans_lt ENNReal.ofReal_lt_top)⟩
  have hGΓ : ∀ y, ∫ z, euG s b z y ∂σ ≤ Γ := fun y => by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun z => euG_nonneg hb z y) (hGi y).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hΓ (hrow1 y)
  -- the single-coordinate (diagonal) bound
  obtain ⟨t1, t2⟩ := eu_thresholds d hd1 K hK M N hN u hu hud Q hQ (gridLevel s N) Γ B β hΓ hβB
    hK1 (by linarith) (by linarith [mul_nonneg hB hΓ])
  have hdiag : ∀ g : Lp ℝ 2 (Pstar σ fun X : Fin N → OneParticle d =>
      c * gibbsRho (euG s b) a (eadm d s K u M N) X),
      e / 2 / 2 * ⟪g, Tgen σ (fun X : Fin N → OneParticle d =>
          c * gibbsRho (euG s b) a (eadm d s K u M N) X)
        (gibbsB (euG s b) a (eadm d s K u M N)) hρm hbm hρ0 hb1 hbal g⟫_ℝ ≤
      ∑ i, ‖Lop σ (fun X : Fin N → OneParticle d =>
          c * gibbsRho (euG s b) a (eadm d s K u M N) X)
        (gibbsB (euG s b) a (eadm d s K u M N)) hρm hbm hρ0 hb1 hbal i g‖ ^ 2 := by
    intro g
    have key := occ_diagonal σ (fun j (x : OneParticle d) => dyadicIndex j x)
      (fun j => measurable_dyadicIndex j) (gridLevel s N) (fun j => bulkCap K u M N j)
      (fun j => lt_of_lt_of_le two_pos (bulkCap_two_le hM j)) (fun j => Q * ((2 : ℝ) ^ j)⁻¹ ^ d)
      hcell (euG s b) (euG_symm s b) (fun x y => euG_nonneg hb x y) hGm Γ hGΓ hGi a ha c hc
      hρm hbm hρ0 hb1 hbal (by linarith) (by linarith) g
    have hJ := inner_Tgen_nonneg σ _ _ hρm hbm hρ0 hb1 hbal hb0 g
    refine le_trans ?_ key
    exact mul_le_mul_of_nonneg_right (by linarith) hJ
  -- the crossed terms
  set S := ∑ j ∈ (Finset.range (gridLevel s N + 1)).filter
    (fun j => bulkCap K u M N j ≤ N + 1), Q * ((2 : ℝ) ^ j)⁻¹ ^ d with hSdef
  have hS : S ≤ 2 * Q * (2 / K) ^ ((d : ℝ) / u) :=
    eu_sat_geom_le d hd1 K hK M N hN u hu Q hQ (gridLevel s N) (N + 1) (2 / K) (by
      rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hK.ne']; push_cast; linarith)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => mul_nonneg hQ (by positivity)
  have haΓ : a * Γ ≤ e / 64 := by
    rw [ha_def, div_mul_eq_mul_div, div_le_iff₀ hNr]
    linarith [mul_le_mul_of_nonneg_right hβB hΓ]
  have hNω : (N : ℝ) * (2 * (Q * (a * b * ω))) ≤ e / 64 := by
    have h1 : (N : ℝ) * (2 * (Q * (a * b * ω))) = 2 * Q * b * ω * β := by
      rw [← hNa]; ring
    have h2 : 0 ≤ 2 * Q * b * ω := mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hQ) hb) hω0
    rw [h1]
    linarith [mul_le_mul_of_nonneg_left hβB h2]
  set t := b * rad ^ (-s) with htdef
  have ht0 : 0 ≤ t := mul_nonneg hb (Real.rpow_nonneg hrad0.le _)
  have hNr2 : (N : ℝ) * (a * b * rad ^ (-s)) ^ 2 ≤ e / 64 := by
    have eq1 : (N : ℝ) * (a * b * rad ^ (-s)) ^ 2 = β ^ 2 * t ^ 2 / N := by
      rw [ha_def, htdef]; field_simp
    rw [eq1, div_le_iff₀ hNr]
    have h1 : β ^ 2 * t ^ 2 ≤ (B * t) ^ 2 := by
      have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hβ0 hβB 2) (sq_nonneg t)
      linarith [mul_pow B t 2]
    have hN2' : 64 * (B * t) ^ 2 ≤ N * e := by
      have : B * b * rad ^ (-s) = B * t := by rw [htdef]; ring
      rw [← this]; exact hN2
    linarith
  have hsmall : a * b * rad ^ (-s) ≤ 1 := by
    have h1 : a * b * rad ^ (-s) = β * t / N := by rw [ha_def, htdef]; field_simp
    rw [h1, div_le_one hNr]
    have h2 : β * t ≤ B * t := mul_le_mul_of_nonneg_right hβB ht0
    have h3 : B * t ≤ N := by
      have : B * b * rad ^ (-s) = B * t := by rw [htdef]; ring
      rw [← this]; exact hN3
    linarith
  set ε := 2 * (Q * (a * b * ω)) + (a * b * rad ^ (-s)) ^ 2 with hεdef
  have hε : 0 ≤ ε := add_nonneg (mul_nonneg two_pos.le (mul_nonneg hQ
    (mul_nonneg (mul_nonneg ha hb) hω0))) (sq_nonneg _)
  set D := a * Γ + S with hDdef
  have hD : 0 ≤ D := add_nonneg (mul_nonneg ha hΓ) hS0
  have hbr : e / 8 ≤ e / 2 / 2 - 2 * (N * ε + D) := by
    have : (N : ℝ) * ε = N * (2 * (Q * (a * b * ω))) + N * (a * b * rad ^ (-s)) ^ 2 := by
      rw [hεdef]; ring
    rw [hDdef, this]
    linarith
  have hTm := measurable_maskT (euG s b) a (eadm d s K u M N) hGm hadm (N := N)
  have hTmem := maskT_mem (euG s b) a (eadm d s K u M N) ha (fun x y => euG_nonneg hb x y)
    (N := N)
  have hlow : ∀ X : Fin N → OneParticle d, ∀ F : OneParticle d → ℝ, Measurable F →
      Integrable (fun z => F z ^ 2) σ →
      -ε * ∫ z, F z ^ 2 ∂σ ≤ kform σ (maskT (euG s b) a (eadm d s K u M N) X) F F :=
    fun X F hFm hF2 => kernel_lower σ Q hσQ hd1 hs hsd hb hQ K hK u hu M N hM hN a ha hsmall
      (hpsd a ha) X F hFm hF2
  have hup : ∀ X : Fin N → OneParticle d, ∀ F : OneParticle d → ℝ, Measurable F →
      Integrable (fun z => F z ^ 2) σ →
      kform σ (maskT (euG s b) a (eadm d s K u M N) X) F F ≤ D * ∫ z, F z ^ 2 ∂σ :=
    fun X F hFm hF2 => kernel_upper σ Q hσQ hd1 hs hsd hb hQ K u M N hM a ha X F hFm hF2
  have hjoint0 : ∀ i : Fin N, ∀ p, jointW (fun X => c * gibbsRho (euG s b) a
      (eadm d s K u M N) X) (gibbsB (euG s b) a (eadm d s K u M N))
      (maskT (euG s b) a (eadm d s K u M N)) (exchV i 0 p) =
      jointW (fun X => c * gibbsRho (euG s b) a (eadm d s K u M N) X)
      (gibbsB (euG s b) a (eadm d s K u M N)) (maskT (euG s b) a (eadm d s K u M N)) p := by
    intro i p
    rw [jointW_maskT, jointW_maskT, jointW_const_mul', jointW_const_mul',
      jointW_gibbs_exch0 (euG s b) (euG_symm s b) a (eadm d s K u M N) hperm hmono i p]
  have hjoint1 : ∀ j : Fin N, ∀ p, jointW (fun X => c * gibbsRho (euG s b) a
      (eadm d s K u M N) X) (gibbsB (euG s b) a (eadm d s K u M N))
      (maskT (euG s b) a (eadm d s K u M N)) (exchV j 1 p) =
      jointW (fun X => c * gibbsRho (euG s b) a (eadm d s K u M N) X)
      (gibbsB (euG s b) a (eadm d s K u M N)) (maskT (euG s b) a (eadm d s K u M N)) p := by
    intro j p
    rw [jointW_maskT, jointW_maskT, jointW_const_mul', jointW_const_mul',
      jointW_gibbs_exch1 (euG s b) (euG_symm s b) a (eadm d s K u M N) hperm hmono j p]
  -- forbidden proposals have `σ`-mass `≤ 1/4`
  have hmass : ∀ W : Fin N → OneParticle d,
      0 < c * gibbsRho (euG s b) a (eadm d s K u M N) W →
      σ {z | ¬ 0 < c * gibbsRho (euG s b) a (eadm d s K u M N) W *
        gibbsB (euG s b) a (eadm d s K u M N) (W, z)} ≤ ENNReal.ofReal (1 / 4) := by
    intro W hW
    have hWadm : eadm d s K u M N N W := by
      by_contra h
      simp only [gibbsRho, if_neg h, mul_zero] at hW
      exact lt_irrefl _ hW
    have hsub : {z | ¬ 0 < c * gibbsRho (euG s b) a (eadm d s K u M N) W *
        gibbsB (euG s b) a (eadm d s K u M N) (W, z)} ⊆
        {z | ¬ eadm d s K u M N (N + 1) (addPt W z)} := by
      intro z hz h
      apply hz
      refine mul_pos hW ?_
      simp only [gibbsB]
      rw [if_pos h, mul_one]
      exact Real.exp_pos _
    refine (measure_mono hsub).trans ((forbidden_mass_le' σ
      (fun j (x : OneParticle d) => dyadicIndex j x) (gridLevel s N)
      (fun j => bulkCap K u M N j) (fun j => lt_of_lt_of_le two_pos (bulkCap_two_le hM j))
      (fun j => Q * ((2 : ℝ) ^ j)⁻¹ ^ d) hcell W hWadm 0).trans (ENNReal.ofReal_le_ofReal ?_))
    have := eu_forbidden_geom_le d K hK M N hN u hud Q hQ (gridLevel s N)
    linarith
  have hεm : 2 * ENNReal.ofReal (1 / 4) < 1 := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    rw [ENNReal.ofReal_lt_one]; norm_num
  -- the test function in `L²(P*)`
  have hmem : MemLp f 2 (Pstar σ fun X : Fin N → OneParticle d =>
      c * gibbsRho (euG s b) a (eadm d s K u M N) X) :=
    MemLp.of_bound hfm.aestronglyMeasurable C (Filter.Eventually.of_forall fun X => by
      rw [Real.norm_eq_abs]; exact hfC X)
  have hfL := MemLp.coeFn_toLp hmem
  have hgap := abstract_replacement_gap σ (fun X : Fin N → OneParticle d =>
      c * gibbsRho (euG s b) a (eadm d s K u M N) X)
    (gibbsB (euG s b) a (eadm d s K u M N)) hρm hbm hρ0 hb1 hbal hb0
    (maskT (euG s b) a (eadm d s K u M N)) hTm (fun X z v => (hTmem X z v).1)
    (fun X z v => (hTmem X z v).2) ε D hε hlow hup hjoint0 hjoint1 hD (e / 2) hdiag
    (by linarith) (ENNReal.ofReal (1 / 4)) hεm hmass (hmem.toLp f)
  rw [inner_Tgen_formula σ _ _ hρm hbm hρ0 hb1 hbal hb0 (hmem.toLp f) f hfL,
    variance_congr hfL] at hgap
  exact le_trans (mul_le_mul_of_nonneg_right hbr (variance_nonneg _ _)) hgap

end RieszPoincare.Providers.EuclidReplGap
