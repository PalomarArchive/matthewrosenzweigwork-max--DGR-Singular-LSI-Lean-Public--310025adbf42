import RieszPoincare.Providers.EuclidFourier.ShearFinite
import RieszPoincare.Providers.BgIbp.Bounds
import RieszPoincare.Providers.PFixedScale.Assembly
import RieszPoincare.Providers.EuclidMacro.WellBounds

set_option autoImplicit false

/-!
# LD-1M, part (ii): the annular straight-shear bound for the well `V₀ − w`

Source L3780–L3802 (`thm:boundedprofile#shear-moment-bounds`, gradient-modulus alternative):
"integrate the one-body term `∑ div(A∇b)(xᵢ)` once; the constant scalar covariance `A`".
For the straight shears `w_{k,m,c}` on `A_R` the second-order inequality of
`EuclidFourier.ShearFinite` holds for any `C²` well.  The `w`-part of the one-body term is
`∑ᵢ ∑_m D²w(xᵢ)(P_k e_m, P_k e_m)` (`bgk`), whose average over the annulus is **isotropic**
(`integral_bgk`, through the audited `Kraichnan.radMom_eq`): `|A_R| (n/(n+1)) Δw`.  So it is the
`w`-part of `eq:eu-background-ibp` with constant scalar covariance `γ = |A_R| n/(n+1)` and no
acceleration (`BgIbp.gbg_abs_le` = the integrated form of `BgIbp.gbg_identity`), whose terms are
bounded by `|∇w| ≤ L` and the Hölder pair bound `|z|^{-s-1}|∇w(x)−∇w(y)| ≤ 2L(|z|^{-t₀}+1)`
(`pair_pt_le`, `t₀ ≥ s+1−α`).  `shearPert_aux` is used in `Main.lean` at `V₀ = 0`, `Λ = 0`,
`G = 0`, `w = b`, `t₀ = t`.

**Copy-adaptation (provenance).**  All declarations below are copied from the sibling root


`PAnnular` was integrated).  The two source files are byte-identical (same sha256) to
`frozen/euclid/RieszPoincare/Providers/PAnnular/{ShearPert,ShearStep}.lean`, integrated on
2026-11-26; at integration this file can be replaced by an import of `PAnnular.ShearStep`.
* `RieszPoincare/Providers/PAnnular/ShearPert.lean`, sha256
  8920ce7c68b8afedfecfc9aaf8d4aaef1b3e9aa592a1beb97ab792da49e93eb9: every declaration from
  `bgk` to `bg_bound`, verbatim;
* `RieszPoincare/Providers/PAnnular/ShearStep.lean`, sha256
  c257563e817234f19d7d37848d74a268bc3e6f7caffadaeb830d0f5d70632ea4: `integrable_pairNegT` and
  `shearPert_aux`, verbatim (`pAnnularShear` not copied).
Those files are in turn copy-adapted from the same-root audited
`RieszPoincare/Providers/EuclidFourier/ShearFinite.lean` (sha256
89c4a2364ff0872534dc2db84452dbada27b1d01c333b24957fd951c5bdc2d1f; `shearFinite_aux`,
`sum_well_le`, `sum_gLP_ge`), with `sum_well_le` replaced by the exact one-body term `bgk` and the
`BgIbp` background integration by parts.  Substitutions made here: the namespace
`RieszPoincare.Providers.PAnnular` ↦ `RieszPoincare.Providers.LD1M`; the import
`PAnnular.Steps` dropped (unused by these declarations; its own imports `PFixedScale.Interfaces`
and `EuclidFourier.HighFreq` are reached through `PFixedScale.Assembly` and
`EuclidFourier.ShearFinite`); this module docstring.  No proof line changed.
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff

namespace RieszPoincare.Providers.LD1M

open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore RieszPoincare.EuclidFourier
open RieszPoincare.EuclidLimReg RieszPoincare.EuclidIBP RieszPoincare.WholeTail
open RieszPoincare.WholeTail.Kraichnan RieszPoincare.Providers.BgIbp
open RieszPoincare.Providers.Rperturb RieszPoincare.Providers.WholeMain
open RieszPoincare.Providers.PFixedScale

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-! ### The `w`-part of the shear second variation and its isotropy -/

/-- `∑_m D²w(x)(P_k e_m, P_k e_m)`. -/
noncomputable def bgk (w : (E n) → ℝ) (k x : E n) : ℝ :=
  ∑ m, fderiv ℝ (fderiv ℝ w) x (transv k m) (transv k m)

lemma eq_sum_single (u : E n) : u = ∑ i, u i • (EuclideanSpace.single i (1 : ℝ) : E n) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr u]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

lemma clm2_coord (H : (E n) →L[ℝ] (E n) →L[ℝ] ℝ) (u v : E n) :
    H u v = ∑ i, ∑ j, u i * v j *
      H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  conv_lhs => rw [eq_sum_single u, eq_sum_single v]
  simp only [map_sum, ContinuousLinearMap.sum_apply, map_smul, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma inner_single_single (i j : Fin (n + 1)) :
    ⟪(EuclideanSpace.single i (1 : ℝ) : E n), EuclideanSpace.single j 1⟫ =
      if i = j then 1 else 0 := by
  rw [inner_single_right']
  simp [EuclideanSpace.single_apply, eq_comm]

/-- Coordinate form of `bgk`, for `k ≠ 0`. -/
lemma bgk_coord (w : (E n) → ℝ) {k : E n} (hk : k ≠ 0) (x : E n) :
    bgk w k x = ∑ i, ∑ j, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) * ((if i = j then 1 else 0) - k i * k j / ‖k‖ ^ 2) := by
  unfold bgk
  have hc : ∀ m, fderiv ℝ (fderiv ℝ w) x (transv k m) (transv k m) =
      ∑ i, ∑ j, (transv k m) i * (transv k m) j *
        fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    fun m => clm2_coord _ _ _
  simp_rw [hc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := sum_transv k (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) hk
  simp_rw [inner_single_right'] at h
  rw [show (EuclideanSpace.single i (1 : ℝ) : E n) j = if i = j then 1 else 0 by
    rw [← inner_single_right', inner_single_single]] at h
  rw [← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- The radial indicator of `[R, 2R]`. -/
noncomputable def annF (R : ℝ) : ℝ → ℝ := (Icc R (2 * R)).indicator fun _ => 1

lemma annF_norm (R : ℝ) :
    (fun k : E n => annF R ‖k‖) = (freqAnnulus (d := n + 1) R).indicator fun _ => 1 := by
  funext k
  by_cases hk : k ∈ freqAnnulus (d := n + 1) R
  · rw [indicator_of_mem hk, annF, indicator_of_mem]; exact ⟨hk.1, hk.2⟩
  · rw [indicator_of_notMem hk, annF, indicator_of_notMem]
    exact fun h => hk ⟨h.1, h.2⟩

lemma integrable_annF (R : ℝ) : Integrable (fun k : E n => annF R ‖k‖) := by
  rw [annF_norm]
  haveI : IsFiniteMeasure (volume.restrict (freqAnnulus (d := n + 1) R)) :=
    isFiniteMeasure_restrict.2 (volume_freqAnnulus_lt_top R).ne
  have h1 : IntegrableOn (fun _ : E n => (1 : ℝ)) (freqAnnulus (d := n + 1) R) :=
    integrable_const 1
  exact h1.integrable_indicator (measurableSet_freqAnnulus R)

lemma integral_annF (R : ℝ) :
    ∫ k : E n, annF R ‖k‖ = volume.real (freqAnnulus (d := n + 1) R) := by
  rw [annF_norm]
  exact integral_indicator_one (measurableSet_freqAnnulus R)

lemma annF_zero {R : ℝ} (hR : 0 < R) : annF R 0 = 0 := by
  rw [annF, indicator_of_notMem]
  intro h; linarith [h.1]

lemma indicator_eq_radMom (R : ℝ) (i j : Fin (n + 1)) :
    (freqAnnulus (d := n + 1) R).indicator (fun k : E n => k i * k j / ‖k‖ ^ 2) =
      radMom n (annF R) i j := by
  funext k
  have := congrFun (annF_norm (n := n) R) k
  unfold radMom
  by_cases hk : k ∈ freqAnnulus (d := n + 1) R
  · rw [indicator_of_mem hk, this, indicator_of_mem hk, one_mul]
  · rw [indicator_of_notMem hk, this, indicator_of_notMem hk, zero_mul]

lemma integrableOn_radQ (R : ℝ) (i j : Fin (n + 1)) :
    IntegrableOn (fun k : E n => k i * k j / ‖k‖ ^ 2) (freqAnnulus (d := n + 1) R) := by
  rw [← integrable_indicator_iff (measurableSet_freqAnnulus R), indicator_eq_radMom]
  exact integrable_radMom (integrable_annF R) i j

lemma setIntegral_radQ {R : ℝ} (hR : 0 < R) (i j : Fin (n + 1)) :
    ∫ k in freqAnnulus (d := n + 1) R, k i * k j / ‖k‖ ^ 2 =
      if i = j then volume.real (freqAnnulus (d := n + 1) R) / (n + 1) else 0 := by
  rw [← integral_indicator (measurableSet_freqAnnulus R), indicator_eq_radMom,
    radMom_eq (integrable_annF R) (annF_zero hR), integral_annF]

lemma bgk_eqOn (w : (E n) → ℝ) {R : ℝ} (hR : 0 < R) (x : E n) :
    EqOn (fun k => bgk w k x) (fun k => ∑ i, ∑ j, fderiv ℝ (fderiv ℝ w) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
          ((if i = j then 1 else 0) - k i * k j / ‖k‖ ^ 2)) (freqAnnulus (d := n + 1) R) :=
  fun k hk => bgk_coord w (ne_zero_of_mem_freqAnnulus hR hk) x

lemma integrableOn_bgk (w : (E n) → ℝ) {R : ℝ} (hR : 0 < R) (x : E n) :
    IntegrableOn (fun k => bgk w k x) (freqAnnulus (d := n + 1) R) := by
  haveI : IsFiniteMeasure (volume.restrict (freqAnnulus (d := n + 1) R)) :=
    isFiniteMeasure_restrict.2 (volume_freqAnnulus_lt_top R).ne
  refine IntegrableOn.congr_fun ?_ (bgk_eqOn w hR x).symm (measurableSet_freqAnnulus R)
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  exact ((integrable_const _).sub (integrableOn_radQ R i j)).const_mul _

/-- **Isotropy**: `∫_{A_R} ∑_m D²w(x)(P_k e_m, P_k e_m) dk = |A_R| (n/(n+1)) Δw(x)`. -/
lemma integral_bgk (w : (E n) → ℝ) {R : ℝ} (hR : 0 < R) (x : E n) :
    ∫ k in freqAnnulus (d := n + 1) R, bgk w k x =
      volume.real (freqAnnulus (d := n + 1) R) * (n / (n + 1)) * lap w x := by
  haveI : IsFiniteMeasure (volume.restrict (freqAnnulus (d := n + 1) R)) :=
    isFiniteMeasure_restrict.2 (volume_freqAnnulus_lt_top R).ne
  rw [setIntegral_congr_fun (measurableSet_freqAnnulus R) (bgk_eqOn w hR x)]
  have hI : ∀ i j : Fin (n + 1), IntegrableOn (fun k : E n =>
      fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
        ((if i = j then 1 else 0) - k i * k j / ‖k‖ ^ 2)) (freqAnnulus (d := n + 1) R) :=
    fun i j => ((integrable_const _).sub (integrableOn_radQ R i j)).const_mul _
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
  simp_rw [integral_finsetSum _ fun j _ => hI _ j]
  set Vol := volume.real (freqAnnulus (d := n + 1) R)
  have hterm : ∀ i j : Fin (n + 1), ∫ k in freqAnnulus (d := n + 1) R,
      fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
        ((if i = j then 1 else 0) - k i * k j / ‖k‖ ^ 2) =
      if i = j then fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) * (Vol * (n / (n + 1))) else 0 := by
    intro i j
    rw [integral_const_mul, integral_sub (integrable_const _) (integrableOn_radQ R i j),
      setIntegral_const, setIntegral_radQ hR, smul_eq_mul]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    split_ifs
    · field_simp; ring
    · simp
  simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  unfold lap
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-! ### Pointwise second variation for `V₀ − w` -/

lemma fderiv_fderiv_sub {V₀ w : (E n) → ℝ} (hV₀ : ContDiff ℝ 2 V₀) (hw : ContDiff ℝ 2 w)
    (x : E n) :
    fderiv ℝ (fderiv ℝ (fun y => V₀ y - w y)) x =
      fderiv ℝ (fderiv ℝ V₀) x - fderiv ℝ (fderiv ℝ w) x := by
  have hD : fderiv ℝ (fun y => V₀ y - w y) = fun y => fderiv ℝ V₀ y - fderiv ℝ w y := by
    funext y
    exact fderiv_fun_sub (hV₀.differentiable two_ne_zero y) (hw.differentiable two_ne_zero y)
  rw [hD]
  exact fderiv_fun_sub (((hV₀.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) x)
    (((hw.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) x)

/-- Per particle: `∑_{m,c} D_w²(V₀ − w) ≤ Λ n − bgk w k x`. -/
lemma sum_well_le_pert {V₀ w : (E n) → ℝ} (hV₀ : ContDiff ℝ 2 V₀) (hw : ContDiff ℝ 2 w)
    {Lam : ℝ} (hH : ∀ x u, fderiv ℝ (fderiv ℝ V₀) x u u ≤ Lam * ‖u‖ ^ 2) {k : E n}
    (hk : k ≠ 0) (x : E n) :
    ∑ m, ∑ c, (fderiv ℝ (fderiv ℝ (fun y => V₀ y - w y)) x (wF k m c x) (wF k m c x) +
      fderiv ℝ (fun y => V₀ y - w y) x (fderiv ℝ (wF k m c) x (wF k m c x))) ≤
      Lam * n - bgk w k x := by
  have hpt : ∀ m c, fderiv ℝ (fderiv ℝ (fun y => V₀ y - w y)) x (wF k m c x) (wF k m c x) +
      fderiv ℝ (fun y => V₀ y - w y) x (fderiv ℝ (wF k m c) x (wF k m c x)) ≤
      Lam * (trig c ⟪k, x⟫ ^ 2 * ‖transv k m‖ ^ 2) -
        trig c ⟪k, x⟫ ^ 2 * fderiv ℝ (fderiv ℝ w) x (transv k m) (transv k m) := by
    intro m c
    rw [accel_wF, map_zero, add_zero, fderiv_fderiv_sub hV₀ hw, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.sub_apply]
    have h1 := hH x (wF k m c x)
    have e : fderiv ℝ (fderiv ℝ w) x (wF k m c x) (wF k m c x) =
        trig c ⟪k, x⟫ ^ 2 * fderiv ℝ (fderiv ℝ w) x (transv k m) (transv k m) := by
      simp only [wF_apply, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    have e2 : ‖wF k m c x‖ ^ 2 = trig c ⟪k, x⟫ ^ 2 * ‖transv k m‖ ^ 2 := by
      rw [wF_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [e2] at h1
    linarith
  have hm : ∀ m, ∑ c : Bool, (Lam * (trig c ⟪k, x⟫ ^ 2 * ‖transv k m‖ ^ 2) -
      trig c ⟪k, x⟫ ^ 2 * fderiv ℝ (fderiv ℝ w) x (transv k m) (transv k m)) =
      Lam * ‖transv k m‖ ^ 2 - fderiv ℝ (fderiv ℝ w) x (transv k m) (transv k m) := by
    intro m
    have := RieszPoincare.EuclidFourier.sum_trig_sq ⟪k, x⟫
    rw [Fintype.sum_bool] at this ⊢
    linear_combination (Lam * ‖transv k m‖ ^ 2 -
      fderiv ℝ (fderiv ℝ w) x (transv k m) (transv k m)) * this
  calc _ ≤ ∑ m, ∑ c : Bool, (Lam * (trig c ⟪k, x⟫ ^ 2 * ‖transv k m‖ ^ 2) -
        trig c ⟪k, x⟫ ^ 2 * fderiv ℝ (fderiv ℝ w) x (transv k m) (transv k m)) :=
        Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun c _ => hpt m c
    _ = Lam * n - bgk w k x := by
        simp_rw [hm]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_norm_transv_sq k hk]
        rfl

/-- Pointwise lower bound for `∑_{m,c} gLP` with `V = V₀ − w`, off collisions. -/
lemma sum_gLP_ge_pert {V₀ w : (E n) → ℝ} (hV₀ : ContDiff ℝ 2 V₀) (hw : ContDiff ℝ 2 w)
    {Lam s c₀ : ℝ} (hs : s ≠ 0)
    (hH : ∀ x u, fderiv ℝ (fderiv ℝ V₀) x u u ≤ Lam * ‖u‖ ^ 2) {k : E n} (hk : k ≠ 0)
    (f : ParticleConfig (n + 1) N → ℝ) {X : ParticleConfig (n + 1) N}
    (hX : X ∉ CollisionSet (n + 1) N) :
    f X ^ 2 * (c₀ / N / s * ∑ i : Fin N, ∑ j : Fin N,
        (if i < j then shearK s k (ParticlePosition X i - ParticlePosition X j) else 0) -
        N * (Lam * n) + ∑ i, bgk w k (ParticlePosition X i)) ≤
      ∑ m, ∑ c, gLP (gibbsEnergy (n + 1) N (fun y => V₀ y - w y) s c₀) f
        (commonField (wF k m c)) X := by
  have e : ∑ m, ∑ c, gLP (gibbsEnergy (n + 1) N (fun y => V₀ y - w y) s c₀) f
      (commonField (wF k m c)) X =
      f X ^ 2 * -(∑ m, ∑ c, dD (dD (gibbsEnergy (n + 1) N (fun y => V₀ y - w y) s c₀)
        (commonField (wF k m c))) (commonField (wF k m c)) X) := by
    simp only [gLP, cdiv_wF, dD_zero_fun, zero_sub, mul_neg, Finset.sum_neg_distrib,
      ← Finset.mul_sum]
  rw [e, sum_dD_dD_energy (hV₀.sub hw) hs c₀ hk hX]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hw' : ∑ i : Fin N, ∑ m, ∑ c, (fderiv ℝ (fderiv ℝ (fun y => V₀ y - w y))
      (ParticlePosition X i) (wF k m c (ParticlePosition X i)) (wF k m c (ParticlePosition X i)) +
      fderiv ℝ (fun y => V₀ y - w y) (ParticlePosition X i) (fderiv ℝ (wF k m c)
        (ParticlePosition X i) (wF k m c (ParticlePosition X i)))) ≤
      ∑ i : Fin N, (Lam * n - bgk w k (ParticlePosition X i)) :=
    Finset.sum_le_sum fun i _ => sum_well_le_pert hV₀ hw hH hk _
  rw [Finset.sum_sub_distrib] at hw'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hw'
  linarith

/-! ### The background integration by parts -/

/-- `|z|^{-s-1}|∇w(x)−∇w(y)| ≤ 2L(|z|^{-t₀} + 1)` for `t₀ ≥ s + 1 − α`. -/
lemma pair_pt_le {L α s t₀ : ℝ} (hs : 0 < s) (hα0 : 0 ≤ α) (ht : s + 1 - α ≤ t₀)
    {w : (E n) → ℝ} (hw : SmoothBackground (n + 1) L α w) (c : ℝ) {x y : E n}
    (hxy : 0 < ‖x - y‖) :
    ‖x - y‖ ^ (-s - 1) * (|c| * ‖fderiv ℝ w x - fderiv ℝ w y‖ + |c - c| * L) ≤
      2 * L * |c| * (‖x - y‖ ^ (-t₀) + 1) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hw.2.1 0)
  rw [sub_self, abs_zero, zero_mul, add_zero]
  have hρt : 0 ≤ ‖x - y‖ ^ (-t₀) := Real.rpow_nonneg hxy.le _
  have hρs : 0 ≤ ‖x - y‖ ^ (-s - 1) := Real.rpow_nonneg hxy.le _
  have hc := abs_nonneg c
  rcases lt_or_ge ‖x - y‖ 1 with h1 | h1
  · have hg : ‖fderiv ℝ w x - fderiv ℝ w y‖ ≤ 2 * L * ‖x - y‖ ^ α := by
      rcases hα0.eq_or_lt with h0 | hpos
      · rw [← h0, Real.rpow_zero, mul_one]
        refine (norm_sub_le _ _).trans ?_
        linarith [hw.2.1 x, hw.2.1 y]
      · have := hw.2.2 hpos x y (by rw [dist_eq_norm]; exact h1)
        have : 0 ≤ L * ‖x - y‖ ^ α := mul_nonneg hL (Real.rpow_nonneg (norm_nonneg _) _)
        nlinarith
    have hpow : ‖x - y‖ ^ (-s - 1) * ‖x - y‖ ^ α ≤ ‖x - y‖ ^ (-t₀) := by
      rw [← Real.rpow_add hxy]
      exact Real.rpow_le_rpow_of_exponent_ge hxy h1.le (by linarith)
    calc ‖x - y‖ ^ (-s - 1) * (|c| * ‖fderiv ℝ w x - fderiv ℝ w y‖)
        ≤ ‖x - y‖ ^ (-s - 1) * (|c| * (2 * L * ‖x - y‖ ^ α)) := by gcongr
      _ = 2 * L * |c| * (‖x - y‖ ^ (-s - 1) * ‖x - y‖ ^ α) := by ring
      _ ≤ 2 * L * |c| * (‖x - y‖ ^ (-t₀) + 1) := by gcongr; linarith
  · have hg : ‖fderiv ℝ w x - fderiv ℝ w y‖ ≤ 2 * L :=
      (norm_sub_le _ _).trans (by linarith [hw.2.1 x, hw.2.1 y])
    have hle : ‖x - y‖ ^ (-s - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    calc ‖x - y‖ ^ (-s - 1) * (|c| * ‖fderiv ℝ w x - fderiv ℝ w y‖)
        ≤ 1 * (|c| * (2 * L)) := by
          gcongr
      _ ≤ 2 * L * |c| * (‖x - y‖ ^ (-t₀) + 1) := by
          have := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hL) hc) hρt
          nlinarith

lemma integrable_f2_dps (hN : 0 < N) {s coupling t : ℝ} (hs : 0 < s) (hc : 0 ≤ coupling)
    {V : (E n) → ℝ} (hV : ContDiff ℝ 1 V) {f : ParticleConfig (n + 1) N → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (ht : t < ((n + 1 : ℕ) : ℝ)) :
    Integrable (fun X => f X ^ 2 * distinctPairSum t X)
      (GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0) := by
  have hf2c : HasCompactSupport fun X => f X ^ 2 := by
    have : (fun X => f X ^ 2) = fun X => f X * f X := funext fun X => sq _
    rw [this]; exact hfc.mul_left
  unfold distinctPairSum
  simp_rw [Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [ne_eq, hij, not_false_eq_true, if_true]
    exact integrable_gibbs_mul_rpow hN hs hc hV (hf.pow 2) hf2c hij ht

/-- Pointwise: the pair sum of `pt_pair_le` for constant `γ` is `≤ 2L|γ|(∑_{i≠j}|z|^{-t₀} + N²)`. -/
lemma pair_sum_le {L α s t₀ : ℝ} (hs : 0 < s) (hα0 : 0 ≤ α) (ht : s + 1 - α ≤ t₀)
    {w : (E n) → ℝ} (hw : SmoothBackground (n + 1) L α w) (c : ℝ)
    {X : ParticleConfig (n + 1) N} (hX : X ∉ CollisionSet (n + 1) N) :
    (∑ i : Fin N, ∑ j : Fin N, if i < j then
        ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s - 1) *
          (|(fun _ : E n => c) (ParticlePosition X i)| *
              ‖fderiv ℝ w (ParticlePosition X i) - fderiv ℝ w (ParticlePosition X j)‖ +
            |(fun _ : E n => c) (ParticlePosition X i) -
              (fun _ : E n => c) (ParticlePosition X j)| * L) else 0) ≤
      2 * L * |c| * (distinctPairSum t₀ X + (N : ℝ) ^ 2) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hw.2.1 0)
  have h2 : (0 : ℝ) ≤ 2 * L * |c| := by positivity
  have hsq : (N : ℝ) ^ 2 = ∑ _i : Fin N, ∑ _j : Fin N, (1 : ℝ) := by simp; ring
  rw [hsq, distinctPairSum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i < j
  · have hne : i ≠ j := ne_of_lt hij
    have hpos : 0 < ‖ParticlePosition X i - ParticlePosition X j‖ := by
      refine norm_pos_iff.2 fun h0 => hX ⟨i, j, hij, sub_eq_zero.mp h0⟩
    rw [if_pos hij, if_pos hne]
    exact pair_pt_le hs hα0 ht hw c hpos
  · rw [if_neg hij]
    have : 0 ≤ (if i ≠ j then ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-t₀) else 0) := by
      split_ifs
      · exact Real.rpow_nonneg (norm_nonneg _) _
      · exact le_rfl
    positivity

/-- **Background bound.**  For constant `γ`, under the Gibbs law of `V₀ − w`:
`|γ E[f² ∑ Δw(xᵢ)]| ≤ |γ| (L(G N E[f²⟨μ_N,⟨x⟩⟩] + N L E f²) + L N (E f² + ℰ)
   + 2 L b s (β/N)(E[f² ∑_{i≠j}|z|^{-t₀}] + N² E f²))`. -/
theorem bg_bound (hN : 0 < N) {s b β L α t₀ G γ : ℝ} (hs : 0 < s) (hb : 0 < b) (hβ : 0 < β)
    (hα0 : 0 ≤ α) (ht : s + 1 - α ≤ t₀) (htd : t₀ < ((n + 1 : ℕ) : ℝ))
    {V₀ w : (E n) → ℝ} (hV₀ : ContDiff ℝ 2 V₀) (hG : ∀ x, ‖gradient V₀ x‖ ≤ G * bracket x)
    (hw : SmoothBackground (n + 1) L α w)
    {f : ParticleConfig (n + 1) N → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    |γ * ∫ X, f X ^ 2 * ∑ i, lap w (ParticlePosition X i)
        ∂(macroLaw (n + 1) N s b β (fun x => V₀ x - w x))| ≤
      |γ| * (L * (G * N * ∫ X, f X ^ 2 * empiricalPairing X bracket
            ∂(macroLaw (n + 1) N s b β (fun x => V₀ x - w x)) +
          N * L * ∫ X, f X ^ 2 ∂(macroLaw (n + 1) N s b β (fun x => V₀ x - w x))) +
        L * N * (∫ X, f X ^ 2 ∂(macroLaw (n + 1) N s b β (fun x => V₀ x - w x)) +
          PhysicalEnergy (macroLaw (n + 1) N s b β (fun x => V₀ x - w x)) f) +
        2 * L * b * s * (β / N) *
          (∫ X, f X ^ 2 * distinctPairSum t₀ X ∂(macroLaw (n + 1) N s b β (fun x => V₀ x - w x)) +
            (N : ℝ) ^ 2 * ∫ X, f X ^ 2 ∂(macroLaw (n + 1) N s b β (fun x => V₀ x - w x)))) := by
  set P := macroLaw (n + 1) N s b β (fun x => V₀ x - w x) with hPdef
  have hP : P = GibbsLaw (N := N) (ReferenceLaw (fun x => V₀ x - w x) (fun _ => 1)) s
      (β * b * s) 0 := rfl
  have hc : 0 ≤ β * b * s := by positivity
  have hL : 0 ≤ L := (norm_nonneg _).trans (hw.2.1 0)
  have hw2 : ContDiff ℝ 2 w := hw.1.of_le (by norm_cast)
  have hV1 : ContDiff ℝ 1 (fun x => V₀ x - w x) := (hV₀.sub hw2).of_le (by norm_cast)
  have hγ1 : ContDiff ℝ 1 (fun _ : E n => γ) := contDiff_const
  have hfz : ∀ X, X ∉ tsupport f → f X = 0 := fun X hX => image_eq_zero_of_notMem_tsupport hX
  have hp : ∀ i : Fin N, Continuous fun X : ParticleConfig (n + 1) N => ParticlePosition X i :=
    fun i => (posCLM (n + 1) N i).continuous
  have hvan : ∀ g : ParticleConfig (n + 1) N → ℝ, Continuous g →
      Integrable (fun X => f X ^ 2 * g X) P := fun g hg =>
    integrable_gibbs_of_vanish hN hs hc hV1 hfc ((hf.continuous.pow 2).mul hg)
      fun X hX => by simp [hfz X hX]
  have hbr : Continuous fun X : ParticleConfig (n + 1) N => ∑ i, bracket (ParticlePosition X i) :=
    continuous_finsetSum _ fun i _ => by
      unfold bracket; exact (continuous_const.add ((hp i).norm.pow 2)).sqrt
  have hgc : Continuous fun X => ‖gradient f X‖ ^ 2 := continuous_gradient_sq hf
  -- majorants
  set c := β * b * s with hcdef
  set A₁ : ParticleConfig (n + 1) N → ℝ := fun X =>
    f X ^ 2 * (|γ| * L * (G * ∑ i, bracket (ParticlePosition X i) + N * L)) with hA₁
  set A₂ : ParticleConfig (n + 1) N → ℝ := fun X =>
    (f X ^ 2 + ‖gradient f X‖ ^ 2) / 2 * (L * √(∑ i : Fin N, (fun _ : E n => γ)
      (ParticlePosition X i) ^ 2)) with hA₂
  set A₃ : ParticleConfig (n + 1) N → ℝ := fun X =>
    f X ^ 2 * (c / N * (2 * L * |γ| * (distinctPairSum t₀ X + (N : ℝ) ^ 2))) with hA₃
  have hf2I : Integrable (fun X => f X ^ 2) P := by
    simpa using hvan (fun _ => 1) continuous_const
  have hdI : Integrable (fun X => f X ^ 2 * distinctPairSum t₀ X) P :=
    integrable_f2_dps hN hs hc hV1 hf.continuous hfc htd
  have hgI : Integrable (fun X => ‖gradient f X‖ ^ 2) P :=
    integrable_gibbs_of_vanish hN hs hc hV1 hfc hgc fun X hX => by
      simp [fderiv_eq_zero_of_notMem_tsupport hX, gradient]
  have iA₁ : Integrable A₁ P := hvan _ (continuous_const.mul ((continuous_const.mul hbr).add
    continuous_const))
  have iA₂ : Integrable A₂ P := ((hf2I.add hgI).div_const 2).mul_const _
  have iA₃ : Integrable A₃ P := by
    have := (hdI.add (hf2I.mul_const ((N : ℝ) ^ 2))).const_mul (c / N * (2 * L * |γ|))
    refine this.congr (Eventually.of_forall fun X => ?_)
    simp only [hA₃, Pi.add_apply]; ring
  have hcoll : ∀ᵐ X ∂P, X ∉ CollisionSet (n + 1) N :=
    measure_eq_zero_iff_ae_notMem.1 (gibbsLaw_collisionSet_eq_zero hN hs (by positivity) _
      hV1.continuous)
  have key := gbg_abs_le (N := N) hN hs hc (hV₀.of_le (by norm_cast)) hw2 hγ1 hf hfc
    (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) (A₄ := fun _ => 0) iA₁ iA₂ iA₃ (integrable_zero _ _ _)
    (fun X => (pt_well_le (hV₀.differentiable two_ne_zero) (hw2.differentiable two_ne_zero)
      hw.2.1 f X).trans (by
        show _ ≤ f X ^ 2 * (|γ| * L * (G * ∑ i, bracket (ParticlePosition X i) + N * L))
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hγL : 0 ≤ |γ| * L := by positivity
        calc ∑ i, |(fun _ : E n => γ) (ParticlePosition X i)| * L *
              (‖gradient V₀ (ParticlePosition X i)‖ + L)
            ≤ ∑ i, |γ| * L * (G * bracket (ParticlePosition X i) + L) :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
                (by linarith [hG (ParticlePosition X i)]) hγL
          _ = |γ| * L * (G * ∑ i, bracket (ParticlePosition X i) + N * L) := by
              simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              try ring))
    (fun X => (pt_test_le hw.2.1 f X).trans (by
        simp only [hA₂]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith [sq_nonneg (|f X| - ‖gradient f X‖), sq_abs (f X)]))
    (by
      filter_upwards [hcoll] with X hX
      refine (pt_pair_le hw.2.1 hs hc f hX).trans ?_
      simp only [hA₃]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (pair_sum_le hs hα0 ht hw γ hX) (by positivity))
    (fun X => by simp [gAccel])
  -- identify the left side
  have hlhs : ∫ X, f X ^ 2 * ∑ i, gSecond (fun _ : E n => γ) w (ParticlePosition X i) ∂P =
      γ * ∫ X, f X ^ 2 * ∑ i, lap w (ParticlePosition X i) ∂P := by
    have hgs : ∀ x, gSecond (fun _ : E n => γ) w x = γ * lap w x := fun x => by
      simp [gSecond, gAccel]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [hgs, ← Finset.mul_sum]
    ring
  rw [← hP, hlhs] at key
  refine key.trans ?_
  -- evaluate the majorant integrals
  have e1 : ∫ X, A₁ X ∂P = |γ| * (L * (G * N * ∫ X, f X ^ 2 * empiricalPairing X bracket ∂P +
      N * L * ∫ X, f X ^ 2 ∂P)) := by
    have hEP : ∀ X : ParticleConfig (n + 1) N,
        ∑ i, bracket (ParticlePosition X i) = N * empiricalPairing X bracket := by
      intro X; unfold empiricalPairing
      have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      field_simp
    have hEPI : Integrable (fun X => f X ^ 2 * empiricalPairing X bracket) P := by
      refine (hvan _ hbr).const_mul ((N : ℝ)⁻¹) |>.congr (Eventually.of_forall fun X => ?_)
      simp only [empiricalPairing]; ring
    have hfun : A₁ = fun X => (|γ| * L * G * N) * (f X ^ 2 * empiricalPairing X bracket) +
        (|γ| * L * N * L) * f X ^ 2 := by
      funext X; simp only [hA₁, hEP]; ring
    rw [hfun, integral_add (hEPI.const_mul _) (hf2I.const_mul _), integral_const_mul,
      integral_const_mul]
    ring
  have e2 : ∫ X, A₂ X ∂P = (∫ X, f X ^ 2 ∂P + PhysicalEnergy P f) / 2 *
      (L * √((N : ℝ) * γ ^ 2)) := by
    simp only [hA₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [integral_mul_const, integral_div, integral_add hf2I hgI]
    rfl
  have e3 : ∫ X, A₃ X ∂P = c / N * (2 * L * |γ|) * (∫ X, f X ^ 2 * distinctPairSum t₀ X ∂P +
      (N : ℝ) ^ 2 * ∫ X, f X ^ 2 ∂P) := by
    rw [← integral_const_mul, ← integral_add hdI (hf2I.const_mul _), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [hA₃]; ring
  have hsq : √((N : ℝ) * γ ^ 2) ≤ N * |γ| := by
    rw [show (N : ℝ) * |γ| = √(((N : ℝ) * |γ|) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt ?_
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg γ)
  have hF0 : 0 ≤ ∫ X, f X ^ 2 ∂P := integral_nonneg fun X => sq_nonneg _
  have hE0 : 0 ≤ PhysicalEnergy P f := integral_nonneg fun X => sq_nonneg _
  rw [e1, e2, e3]
  simp only [integral_zero, mul_zero, add_zero]
  have h2 : 2 * ((∫ X, f X ^ 2 ∂P + PhysicalEnergy P f) / 2 * (L * √((N : ℝ) * γ ^ 2))) ≤
      |γ| * (L * N * (∫ X, f X ^ 2 ∂P + PhysicalEnergy P f)) := by
    have : L * √((N : ℝ) * γ ^ 2) ≤ L * (N * |γ|) := mul_le_mul_of_nonneg_left hsq hL
    nlinarith
  have h3 : c / N * (2 * L * |γ|) * (∫ X, f X ^ 2 * distinctPairSum t₀ X ∂P +
      (N : ℝ) ^ 2 * ∫ X, f X ^ 2 ∂P) = |γ| * (2 * L * b * s * (β / N) *
        (∫ X, f X ^ 2 * distinctPairSum t₀ X ∂P + (N : ℝ) ^ 2 * ∫ X, f X ^ 2 ∂P)) := by
    rw [hcdef]; ring
  rw [h3]
  nlinarith [h2]

/-- Integrability of `f² ∑_{i≠j} negT` (block `(I)` of `shearFinite_aux`). -/
lemma integrable_pairNegT (hN : 0 < N) {s c R : ℝ} (hs : 0 < s) (hsd : s < ((n + 1 : ℕ) : ℝ))
    (hc : 0 ≤ c) (hR0 : 0 < R) {V : OneParticle (n + 1) → ℝ} (hV1 : ContDiff ℝ 1 V)
    {f : ParticleConfig (n + 1) N → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable (fun X => f X ^ 2 * pairNegT s R X)
      (GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s c 0) := by
  have hf2c : HasCompactSupport fun X => f X ^ 2 := by
    have : (fun X => f X ^ 2) = fun X => f X * f X := funext fun X => sq _
    rw [this]; exact hfc.mul_left
  unfold pairNegT
  simp_rw [Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [ne_eq, hij, not_false_eq_true, if_true]
    have hb' := integrable_gibbs_mul_rpow hN hs hc hV1 (hf.pow 2) hf2c hij hsd
    refine (hb'.const_mul (cK (n + 1) s * (2 * R) ^ 2)).mono' ?_ ?_
    · exact ((hf.pow 2).measurable.mul ((measurable_negT s R).comp
        ((EuclidFourier.continuous_particlePosition i).sub
          (EuclidFourier.continuous_particlePosition j)).measurable)).aestronglyMeasurable
    · refine Eventually.of_forall fun X => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have := abs_negT_le hs (d := n + 1) (by omega) hR0
        (ParticlePosition X i - ParticlePosition X j)
      calc f X ^ 2 * |negT s R (ParticlePosition X i - ParticlePosition X j)|
          ≤ f X ^ 2 * (cK (n + 1) s * (2 * R) ^ 2 *
            ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s)) :=
            mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ = _ := by simp only [Pi.pow_apply]; ring

/-- **Finite-`N` annular straight-shear bound for `V = V₀ − w`**, dimension `n + 1`,
`N ≥ 2`, `β > 0`. -/
theorem shearPert_aux (hN2 : 2 ≤ N) {s b Lam β R L α t₀ G : ℝ} (hs : 0 < s)
    (hsd : s < ((n + 1 : ℕ) : ℝ)) (hb : 0 < b) (hβ : 0 < β) (hα0 : 0 ≤ α)
    (ht : s + 1 - α ≤ t₀) (htd : t₀ < ((n + 1 : ℕ) : ℝ)) (hG0 : 0 ≤ G)
    {V₀ w : OneParticle (n + 1) → ℝ} (hV₀ : ContDiff ℝ 2 V₀)
    (hH : ∀ x u, fderiv ℝ (fderiv ℝ V₀) x u u ≤ Lam * ‖u‖ ^ 2)
    (hG : ∀ x, ‖gradient V₀ x‖ ≤ G * bracket x) (hw : SmoothBackground (n + 1) L α w)
    {f : ParticleConfig (n + 1) N → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hR : 1 ≤ R) :
    β * b * ∫ X, f X ^ 2 * pairNegT s R X ∂(macroLaw (n + 1) N s b β (fun x => V₀ x - w x)) ≤
      2 * N * (N * n * (PhysicalEnergy (macroLaw (n + 1) N s b β (fun x => V₀ x - w x)) f +
          Lam * ∫ X, f X ^ 2 ∂(macroLaw (n + 1) N s b β (fun x => V₀ x - w x))) +
        (L * (G * N * ∫ X, f X ^ 2 * empiricalPairing X bracket
            ∂(macroLaw (n + 1) N s b β (fun x => V₀ x - w x)) +
          N * L * ∫ X, f X ^ 2 ∂(macroLaw (n + 1) N s b β (fun x => V₀ x - w x))) +
        L * N * (∫ X, f X ^ 2 ∂(macroLaw (n + 1) N s b β (fun x => V₀ x - w x)) +
          PhysicalEnergy (macroLaw (n + 1) N s b β (fun x => V₀ x - w x)) f) +
        2 * L * b * s * (β / N) *
          (∫ X, f X ^ 2 * distinctPairSum t₀ X ∂(macroLaw (n + 1) N s b β (fun x => V₀ x - w x)) +
            (N : ℝ) ^ 2 * ∫ X, f X ^ 2 ∂(macroLaw (n + 1) N s b β (fun x => V₀ x - w x))))) := by
  have hw2 : ContDiff ℝ 2 w := hw.1.of_le (by norm_cast)
  have hL : 0 ≤ L := (norm_nonneg _).trans (hw.2.1 0)
  have hbg := bg_bound (N := N) (by omega) hs hb hβ hα0 ht htd hV₀ hG hw hf hfc
    (γ := volume.real (freqAnnulus (d := n + 1) R) * ((n : ℝ) / (n + 1)))
  set V : OneParticle (n + 1) → ℝ := fun x => V₀ x - w x with hVdef
  have hV : ContDiff ℝ 2 V := hV₀.sub hw2
  set P := macroLaw (n + 1) N s b β V with hPdef
  have hP : P = GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (β * b * s) 0 := rfl
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 < β * b * s := by positivity
  have hR0 : 0 < R := by linarith
  set S := freqAnnulus (d := n + 1) R with hSdef
  have hAm : MeasurableSet S := measurableSet_freqAnnulus R
  set Vol := volume.real S with hVol
  have hVol0 : 0 < Vol := volume_freqAnnulus_pos' hR0
  set γ : ℝ := Vol * ((n : ℝ) / (n + 1)) with hγ
  have hV1 : ContDiff ℝ 1 V := hV.of_le one_le_two
  have hcc : ∀ g : ParticleConfig (n + 1) N → ℝ, Continuous g → HasCompactSupport g →
      Integrable g P := by
    intro g hg hgc
    have := integrable_gibbs_mul_rpow hN hs hc.le hV1 hg hgc (i := ⟨0, by omega⟩)
      (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff]) (t := 0) (by positivity)
    have e : (fun X : ParticleConfig (n + 1) N => g X * ‖ParticlePosition X ⟨0, by omega⟩ -
        ParticlePosition X ⟨1, by omega⟩‖ ^ (-(0 : ℝ))) = g := by funext X; simp
    rw [e] at this; exact this
  have hf2c : HasCompactSupport fun X => f X ^ 2 := by
    have : (fun X => f X ^ 2) = fun X => f X * f X := funext fun X => sq _
    rw [this]; exact hfc.mul_left
  have hf2 : Integrable (fun X => f X ^ 2) P := hcc _ (hf.continuous.pow 2) hf2c
  have hpairI : Integrable (fun X => f X ^ 2 * pairNegT s R X) P :=
    integrable_pairNegT hN hs hsd hc.le hR0 hV1 hf.continuous hfc
  have hlapc : Continuous fun X : ParticleConfig (n + 1) N =>
      ∑ i, lap w (ParticlePosition X i) :=
    continuous_finsetSum _ fun i _ => (continuous_lap hw2).comp (EuclidFourier.continuous_particlePosition i)
  have hlapI : Integrable (fun X => f X ^ 2 * ∑ i, lap w (ParticlePosition X i)) P :=
    hcc _ ((hf.continuous.pow 2).mul hlapc) hf2c.mul_right
  -- (II) second-order inequalities
  have hper : ∀ m c,
      Integrable (fun X => ∫ k in S,
        gLP (gibbsEnergy (n + 1) N V s (β * b * s)) f (commonField (wF k m c)) X) P ∧
      Integrable (fun X => ∫ k in S, gR1 f (commonField (wF k m c)) X) P ∧
      ∫ X, (∫ k in S, gLP (gibbsEnergy (n + 1) N V s (β * b * s)) f (commonField (wF k m c)) X)
        ∂P ≤ ∫ X, (∫ k in S, gR1 f (commonField (wF k m c)) X) ∂P ∧
      ∀ᵐ X ∂P,
        IntegrableOn (fun k => gLP (gibbsEnergy (n + 1) N V s (β * b * s)) f
          (commonField (wF k m c)) X) S ∧
        IntegrableOn (fun k => gR1 f (commonField (wF k m c)) X) S :=
    fun m c => per_mc (n := n) hN hs hc.le hV hR hf hfc m c
  have hcoll : ∀ᵐ X ∂P, X ∉ CollisionSet (n + 1) N :=
    measure_eq_zero_iff_ae_notMem.1 (gibbsLaw_collisionSet_eq_zero hN hs hc V hV.continuous)
  have hall : ∀ᵐ X ∂P, ∀ m c,
      IntegrableOn (fun k => gLP (gibbsEnergy (n + 1) N V s (β * b * s)) f
        (commonField (wF k m c)) X) S ∧
      IntegrableOn (fun k => gR1 f (commonField (wF k m c)) X) S := by
    rw [ae_all_iff]; intro m; rw [ae_all_iff]; intro c; exact (hper m c).2.2.2
  set κ : ℝ := β * b * s / N / s with hκ
  have hκ' : κ = β * b / N := by rw [hκ]; field_simp
  -- (III) lower bound for the left side
  have hlow : ∀ᵐ X ∂P, f X ^ 2 * (Vol * (κ * (pairNegT s R X / 2)) - Vol * (N * (Lam * n)) +
      γ * ∑ i, lap w (ParticlePosition X i)) ≤
      ∑ m, ∑ c, ∫ k in S, gLP (gibbsEnergy (n + 1) N V s (β * b * s)) f
        (commonField (wF k m c)) X := by
    filter_upwards [hcoll, hall] with X hX hXi
    have hsum : ∑ m, ∑ c, ∫ k in S, gLP (gibbsEnergy (n + 1) N V s (β * b * s)) f
        (commonField (wF k m c)) X = ∫ k in S, ∑ m, ∑ c,
          gLP (gibbsEnergy (n + 1) N V s (β * b * s)) f (commonField (wF k m c)) X := by
      rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun c _ => (hXi m c).1]
      simp_rw [integral_finsetSum _ fun c _ => (hXi _ c).1]
    have hQI : IntegrableOn (fun k => ∑ i : Fin N, ∑ j : Fin N,
        (if i < j then shearK s k (ParticlePosition X i - ParticlePosition X j) else 0)) S := by
      refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
      split_ifs
      · exact integrableOn_shearK hs _
      · exact integrableOn_zero
    haveI : IsFiniteMeasure (volume.restrict S) :=
      isFiniteMeasure_restrict.2 (volume_freqAnnulus_lt_top R).ne
    have hBI : IntegrableOn (fun k => ∑ i, bgk w k (ParticlePosition X i)) S :=
      integrable_finsetSum _ fun i _ => integrableOn_bgk w hR0 _
    have hlhs : f X ^ 2 * (Vol * (κ * (pairNegT s R X / 2)) - Vol * (N * (Lam * n)) +
        γ * ∑ i, lap w (ParticlePosition X i)) =
        ∫ k in S, f X ^ 2 * (κ * ∑ i : Fin N, ∑ j : Fin N,
          (if i < j then shearK s k (ParticlePosition X i - ParticlePosition X j) else 0) -
          N * (Lam * n) + ∑ i, bgk w k (ParticlePosition X i)) := by
      have j1 := integral_add ((hQI.const_mul κ).sub (integrable_const ((N : ℝ) * (Lam * n))))
        hBI
      have j2 := integral_sub (hQI.const_mul κ) (integrable_const ((N : ℝ) * (Lam * n)))
      simp only [Pi.sub_apply, Pi.add_apply] at j1 j2
      rw [integral_const_mul, j1, j2, integral_const_mul,
        integral_Q hs hR0 X, setIntegral_const, smul_eq_mul, ← hVol,
        integral_finsetSum _ fun i _ => integrableOn_bgk w hR0 _]
      simp_rw [integral_bgk w hR0]
      rw [hγ, Finset.mul_sum]
      ring
    rw [hsum, hlhs]
    refine setIntegral_mono_on ((((hQI.const_mul κ).sub (integrable_const _)).add hBI).const_mul _)
      (integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun c _ => (hXi m c).1) hAm
      fun k hk => ?_
    exact sum_gLP_ge_pert hV₀ hw2 hs.ne' hH (ne_zero_of_mem_freqAnnulus hR0 hk) f hX
  -- (IV) upper bound for the right side
  have hup : ∀ᵐ X ∂P, ∑ m, ∑ c, ∫ k in S, gR1 f (commonField (wF k m c)) X ≤
      Vol * (N * n * ‖gradient f X‖ ^ 2) := by
    filter_upwards [hall] with X hXi
    haveI : IsFiniteMeasure (volume.restrict S) :=
      isFiniteMeasure_restrict.2 (volume_freqAnnulus_lt_top R).ne
    have hsumR : ∑ m, ∑ c, ∫ k in S, gR1 f (commonField (wF k m c)) X =
        ∫ k in S, ∑ m, ∑ c, gR1 f (commonField (wF k m c)) X := by
      rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun c _ => (hXi m c).2]
      simp_rw [integral_finsetSum _ fun c _ => (hXi _ c).2]
    rw [hsumR]
    calc ∫ k in S, ∑ m, ∑ c, gR1 f (commonField (wF k m c)) X
        ≤ ∫ _k in S, (N * n * ‖gradient f X‖ ^ 2 : ℝ) :=
          setIntegral_mono_on (integrable_finsetSum _ fun m _ =>
            integrable_finsetSum _ fun c _ => (hXi m c).2) (integrable_const _) hAm
            fun k hk => sum_sq_dD_le (ne_zero_of_mem_freqAnnulus hR0 hk) X
      _ = _ := by rw [setIntegral_const, smul_eq_mul, ← hVol]
  -- (V) integrate
  have hgI : Integrable (fun X => ‖gradient f X‖ ^ 2) P :=
    hcc _ (continuous_gradient_sq hf) (hasCompactSupport_gradient_sq hfc)
  have hLsum : ∫ X, (∑ m, ∑ c, ∫ k in S, gLP (gibbsEnergy (n + 1) N V s (β * b * s)) f
      (commonField (wF k m c)) X) ∂P = ∑ m, ∑ c, ∫ X, (∫ k in S,
        gLP (gibbsEnergy (n + 1) N V s (β * b * s)) f (commonField (wF k m c)) X) ∂P := by
    rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun c _ => (hper m c).1]
    simp_rw [integral_finsetSum _ fun c _ => (hper _ c).1]
  have hRsum : ∫ X, (∑ m, ∑ c, ∫ k in S, gR1 f (commonField (wF k m c)) X) ∂P =
      ∑ m, ∑ c, ∫ X, (∫ k in S, gR1 f (commonField (wF k m c)) X) ∂P := by
    rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun c _ => (hper m c).2.1]
    simp_rw [integral_finsetSum _ fun c _ => (hper _ c).2.1]
  have hmid : ∑ m, ∑ c, ∫ X, (∫ k in S, gLP (gibbsEnergy (n + 1) N V s (β * b * s)) f
      (commonField (wF k m c)) X) ∂P ≤
      ∑ m, ∑ c, ∫ X, (∫ k in S, gR1 f (commonField (wF k m c)) X) ∂P :=
    Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun c _ => (hper m c).2.2.1
  have hLI : Integrable (fun X => f X ^ 2 * (Vol * (κ * (pairNegT s R X / 2)) -
      Vol * (N * (Lam * n)) + γ * ∑ i, lap w (ParticlePosition X i))) P := by
    have := ((hpairI.const_mul (Vol * κ / 2)).sub (hf2.const_mul (Vol * (N * (Lam * n))))).add
      (hlapI.const_mul γ)
    refine this.congr (Eventually.of_forall fun X => ?_)
    simp only [Pi.sub_apply, Pi.add_apply]; ring
  have hA : ∫ X, f X ^ 2 * (Vol * (κ * (pairNegT s R X / 2)) - Vol * (N * (Lam * n)) +
      γ * ∑ i, lap w (ParticlePosition X i)) ∂P ≤
      ∫ X, (∑ m, ∑ c, ∫ k in S, gLP (gibbsEnergy (n + 1) N V s (β * b * s)) f
        (commonField (wF k m c)) X) ∂P :=
    integral_mono_ae hLI
      (integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun c _ => (hper m c).1) hlow
  have hB : ∫ X, (∑ m, ∑ c, ∫ k in S, gR1 f (commonField (wF k m c)) X) ∂P ≤
      ∫ X, Vol * (N * n * ‖gradient f X‖ ^ 2) ∂P :=
    integral_mono_ae (integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun c _ =>
      (hper m c).2.1) (hgI.const_mul _ |>.const_mul _) hup
  have hAval : ∫ X, f X ^ 2 * (Vol * (κ * (pairNegT s R X / 2)) - Vol * (N * (Lam * n)) +
      γ * ∑ i, lap w (ParticlePosition X i)) ∂P =
      Vol * κ / 2 * ∫ X, f X ^ 2 * pairNegT s R X ∂P -
        Vol * (N * (Lam * n)) * ∫ X, f X ^ 2 ∂P +
        γ * ∫ X, f X ^ 2 * ∑ i, lap w (ParticlePosition X i) ∂P := by
    have j1 := integral_add ((hpairI.const_mul (Vol * κ / 2)).sub
      (hf2.const_mul (Vol * (N * (Lam * n))))) (hlapI.const_mul γ)
    have j2 := integral_sub (hpairI.const_mul (Vol * κ / 2)) (hf2.const_mul (Vol * (N * (Lam * n))))
    simp only [Pi.sub_apply, Pi.add_apply] at j1 j2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← j2, ← j1]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only; ring
  have hBval : ∫ X, Vol * (N * n * ‖gradient f X‖ ^ 2) ∂P =
      Vol * (N * n) * PhysicalEnergy P f := by
    rw [PhysicalEnergy, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [EuclideanGradient]; ring
  have key : Vol * κ / 2 * ∫ X, f X ^ 2 * pairNegT s R X ∂P -
      Vol * (N * (Lam * n)) * ∫ X, f X ^ 2 ∂P +
      γ * ∫ X, f X ^ 2 * ∑ i, lap w (ParticlePosition X i) ∂P ≤
        Vol * (N * n) * PhysicalEnergy P f := by
    linarith [hA, hB, hLsum, hRsum, hmid]
  -- the background term
  set Qb : ℝ := L * (G * N * ∫ X, f X ^ 2 * empiricalPairing X bracket ∂P +
          N * L * ∫ X, f X ^ 2 ∂P) +
        L * N * (∫ X, f X ^ 2 ∂P + PhysicalEnergy P f) +
        2 * L * b * s * (β / N) *
          (∫ X, f X ^ 2 * distinctPairSum t₀ X ∂P + (N : ℝ) ^ 2 * ∫ X, f X ^ 2 ∂P) with hQb
  have hF0 : 0 ≤ ∫ X, f X ^ 2 ∂P := integral_nonneg fun X => sq_nonneg _
  have hE0 : 0 ≤ PhysicalEnergy P f := integral_nonneg fun X => sq_nonneg _
  have hEm0 : 0 ≤ ∫ X, f X ^ 2 * empiricalPairing X bracket ∂P := by
    refine integral_nonneg fun X => mul_nonneg (sq_nonneg _) ?_
    unfold empiricalPairing
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      (zero_le_one.trans (one_le_bracket _)))
  have hEd0 : 0 ≤ ∫ X, f X ^ 2 * distinctPairSum t₀ X ∂P :=
    integral_nonneg fun X => mul_nonneg (sq_nonneg _) (distinctPairSum_nonneg t₀ X)
  have hQb0 : 0 ≤ Qb := by
    have h1 : 0 ≤ β / N := by positivity
    positivity
  have hγle : |γ| ≤ Vol := by
    rw [abs_of_nonneg (by positivity), hγ]
    have : (n : ℝ) / (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  have hbg' : -(γ * ∫ X, f X ^ 2 * ∑ i, lap w (ParticlePosition X i) ∂P) ≤ Vol * Qb := by
    have h1 := (neg_le_abs _).trans hbg
    exact h1.trans (mul_le_mul_of_nonneg_right hγle hQb0)
  have key2 : Vol * (κ / 2 * ∫ X, f X ^ 2 * pairNegT s R X ∂P) ≤
      Vol * (N * n * (PhysicalEnergy P f + Lam * ∫ X, f X ^ 2 ∂P) + Qb) := by
    linarith [key, hbg']
  have key3 := le_of_mul_le_mul_left key2 hVol0
  rw [hκ'] at key3
  have e : β * b * ∫ X, f X ^ 2 * pairNegT s R X ∂P =
      2 * N * (β * b / N / 2 * ∫ X, f X ^ 2 * pairNegT s R X ∂P) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left key3 (by positivity)

end RieszPoincare.Providers.LD1M
