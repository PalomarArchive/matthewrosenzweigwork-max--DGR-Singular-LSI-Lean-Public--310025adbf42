import RieszPoincare.Providers.EuclidFourier.HighFreq
import RieszPoincare.Providers.WholeTail.Kraichnan.AnnulusGibbs
import RieszPoincare.Providers.WholeTail.Kraichnan.ConfigSecond
import RieszPoincare.Providers.WholeTail.Kraichnan.ConfigIntegrable
import RieszPoincare.Providers.WholeTail.Kraichnan.GradBound

/-!
# The finite-`N` annular straight-shear bound (`ShearFiniteStmt`)

Source L2591–L2657 (`pr:macroeu#annular-shear-kernel`, `#annular-shear-bound`): the straight shears
`w_{k,m,c}(x) = trig_c(k·x) P_k e_m` (`c ∈ {cos, sin}`, `m < d`), `k` uniform on
`A_R = {R ≤ |k| ≤ 2R}`, `R ≥ 1`, are divergence free with vanishing accelerations.  The
parameter-integrated second-order identity `param_gibbs_second_order` (the audited
`prop:whole-tail` machinery, applied to the jointly `C²` cut-off family `cfgField` with zero
`ξ`-weight) gives

  `E_P[f² ∑_{m,c} ∫_{A_R} (−D_w² U)] ≤ E_P[∑_{m,c} ∫_{A_R} (D_w f)²]`.

Off collisions `∑_{m,c} D_w² U = ∑_i P_k : D²V(xᵢ) − (βb/N) ∑_{i<j} shearK s k (xᵢ − xⱼ)`, the
well part is `≤ N Λ (d−1)` and the kinetic part is `≤ N (d−1) |∇f|²`; averaging over `A_R`
gives `βb E_P[f² ∑_{i≠j} negT] ≤ 2N²(d−1)(𝓔(f) + Λ E_P f²)`.
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff

namespace RieszPoincare.EuclidFourier

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidLimReg RieszPoincare.EuclidMacro
open RieszPoincare.WholeTail.Kraichnan RieszPoincare.EuclidIBP

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- The `ξ`-weight that makes the amplitude `|k|^0 = 1`. -/
noncomputable def ξ0 (n : ℕ) : ℝ := -(((n + 1 : ℕ) : ℝ))

/-- The straight shear `w_{k,m,c}(x) = trig_c(k·x) P_k e_m`. -/
noncomputable def wF (k : E n) (m : Fin (n + 1)) (c : Bool) : (E n) → E n :=
  envField n (ξ0 n) (fun _ => 1) k m c

lemma amp_ξ0 (k : E n) : amp n (ξ0 n) k = 1 := by
  unfold amp ξ0
  rw [show -(((n + 1 : ℕ) : ℝ) + -(((n + 1 : ℕ) : ℝ))) / 2 = 0 by ring, Real.rpow_zero]

lemma wF_apply (k : E n) (m : Fin (n + 1)) (c : Bool) (x : E n) :
    wF k m c x = trig c ⟪k, x⟫ • transv k m := by
  rw [wF, envField_eq, amp_ξ0]; simp

lemma contDiff_wF (k : E n) (m : Fin (n + 1)) (c : Bool) : ContDiff ℝ 2 (wF k m c) :=
  contDiff_envField contDiff_const k m c

lemma fderiv_wF (k : E n) (m : Fin (n + 1)) (c : Bool) (x u : E n) :
    fderiv ℝ (wF k m c) x u = (trigD c ⟪k, x⟫ * ⟪k, u⟫) • transv k m := by
  rw [wF, fderiv_envField (differentiableAt_const _), amp_ξ0]
  simp

lemma accel_wF (k : E n) (m : Fin (n + 1)) (c : Bool) (x : E n) :
    fderiv ℝ (wF k m c) x (wF k m c x) = 0 := by
  rw [fderiv_wF, wF_apply, inner_smul_right, inner_k_transv]; simp

lemma odiv_wF (k : E n) (m : Fin (n + 1)) (c : Bool) : odiv (wF k m c) = fun _ => 0 := by
  rw [wF, odiv_envField (differentiable_const _)]
  funext x; simp

lemma cdiv_wF (k : E n) (m : Fin (n + 1)) (c : Bool) :
    cdiv (commonField (N := N) (wF k m c)) = fun _ => 0 := by
  rw [cdiv_commonField ((contDiff_wF k m c).of_le one_le_two), odiv_wF]; simp

lemma dD_const_zero (Y : ParticleConfig (n + 1) N → ParticleConfig (n + 1) N)
    (X : ParticleConfig (n + 1) N) : dD (fun _ => (0 : ℝ)) Y X = 0 := by
  simp [dD]

/-! ### Trigonometric and transverse sums -/

lemma sum_trig_sq_diff (a b : ℝ) :
    ∑ c : Bool, (trig c a - trig c b) ^ 2 = 2 * (1 - Real.cos (a - b)) := by
  rw [Fintype.sum_bool]
  simp only [trig, Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

lemma sum_trig_sq (a : ℝ) : ∑ c : Bool, trig c a ^ 2 = 1 := by
  rw [Fintype.sum_bool]; simp only [trig]; linarith [Real.sin_sq_add_cos_sq a]

lemma norm_transv_sq (k : E n) (hk : k ≠ 0) (m : Fin (n + 1)) :
    ‖transv k m‖ ^ 2 = 1 - k m * k m / ‖k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_transv, inner_k_transv, mul_zero, sub_zero]
  unfold transv
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single_apply,
    if_true]
  rw [real_inner_comm (EuclideanSpace.single m 1) k, ← coord_eq_inner]; ring

lemma sum_norm_transv_sq (k : E n) (hk : k ≠ 0) : ∑ m, ‖transv k m‖ ^ 2 = n := by
  have hk2 : ‖k‖ ^ 2 ≠ 0 := by have := norm_pos_iff.2 hk; positivity
  simp_rw [norm_transv_sq k hk]
  have hsum1 : ∑ _m : Fin (n + 1), (1 : ℝ) = n + 1 := by simp
  rw [Finset.sum_sub_distrib, hsum1, ← Finset.sum_div]
  have : ∑ m, k m * k m = ‖k‖ ^ 2 := by rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  rw [this, div_self hk2]; ring

lemma sum_inner_transv_sq (k z : E n) (hk : k ≠ 0) :
    ∑ m, ⟪z, transv k m⟫ ^ 2 = proj k z := by
  have := sum_transv k z z hk
  rw [show ∑ m, ⟪z, transv k m⟫ ^ 2 = ∑ m, ⟪transv k m, z⟫ * ⟪transv k m, z⟫ from
    Finset.sum_congr rfl fun m _ => by rw [real_inner_comm, sq], this,
    real_inner_self_eq_norm_sq, proj]
  ring

/-! ### Pointwise second derivatives off collisions -/

lemma hess_rpow_apply {s : ℝ} {z : E n} (hz : z ≠ 0) (u : E n) :
    fderiv ℝ (fderiv ℝ fun y : E n => ‖y‖ ^ (-s)) z u u =
      -s * ‖z‖ ^ (-s - 2) * ‖u‖ ^ 2 + s * (s + 2) * ‖z‖ ^ (-s - 4) * ⟪z, u⟫ ^ 2 := by
  rw [RieszPilot.fderiv_fderiv_norm_rpow_apply (-s) hz u u, real_inner_self_eq_norm_sq]; ring

/-- `∑_{m,c} D_w² |xᵢ − xⱼ|^{-s} = −shearK s k (xᵢ − xⱼ)` for `i < j`, off collisions. -/
lemma sum_dD_dD_pair {s : ℝ} {k : E n} (hk : k ≠ 0) {i j : Fin N} (hij : i < j)
    {X : ParticleConfig (n + 1) N} (hX : X ∉ CollisionSet (n + 1) N) :
    ∑ m, ∑ c, dD (dD (pairFn s i j) (commonField (wF k m c))) (commonField (wF k m c)) X =
      -shearK s k (ParticlePosition X i - ParticlePosition X j) := by
  set z := ParticlePosition X i - ParticlePosition X j with hz
  have hz0 : z ≠ 0 := fun h0 => hX ⟨i, j, hij, sub_eq_zero.mp h0⟩
  have hG := contDiffAt_rpow_norm (s := s) hz0
  have hterm : ∀ m c, dD (dD (pairFn s i j) (commonField (wF k m c))) (commonField (wF k m c)) X =
      (trig c ⟪k, ParticlePosition X i⟫ - trig c ⟪k, ParticlePosition X j⟫) ^ 2 *
        (-s * ‖z‖ ^ (-s - 2) * ‖transv k m‖ ^ 2 +
          s * (s + 2) * ‖z‖ ^ (-s - 4) * ⟪z, transv k m⟫ ^ 2) := by
    intro m c
    rw [dD_dD_pairFn ((contDiff_wF k m c).differentiable two_ne_zero) hij hX,
      dD_dD_pair ((contDiff_wF k m c).differentiable two_ne_zero) i j hG, accel_wF, accel_wF,
      sub_self, map_zero, add_zero, ← hz, wF_apply, wF_apply, ← sub_smul, hess_rpow_apply hz0,
      norm_smul, inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  simp_rw [hterm]
  have hsplit : ∀ m, ∑ c : Bool, (trig c ⟪k, ParticlePosition X i⟫ -
      trig c ⟪k, ParticlePosition X j⟫) ^ 2 * (-s * ‖z‖ ^ (-s - 2) * ‖transv k m‖ ^ 2 +
        s * (s + 2) * ‖z‖ ^ (-s - 4) * ⟪z, transv k m⟫ ^ 2) =
      2 * (1 - Real.cos ⟪k, z⟫) * (-s * ‖z‖ ^ (-s - 2) * ‖transv k m‖ ^ 2 +
        s * (s + 2) * ‖z‖ ^ (-s - 4) * ⟪z, transv k m⟫ ^ 2) := by
    intro m
    rw [← Finset.sum_mul, sum_trig_sq_diff, hz, inner_sub_right]
  simp_rw [hsplit]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_norm_transv_sq k hk, sum_inner_transv_sq k z hk, shearK]
  push_cast
  ring

/-- Per particle: `∑_{m,c} D_w²V ≤ Λ n`. -/
lemma sum_well_le {V : OneParticle (n + 1) → ℝ} {Lam : ℝ}
    (hH : ∀ x u, fderiv ℝ (fderiv ℝ V) x u u ≤ Lam * ‖u‖ ^ 2) {k : E n} (hk : k ≠ 0) (x : E n) :
    ∑ m, ∑ c, (fderiv ℝ (fderiv ℝ V) x (wF k m c x) (wF k m c x) +
      fderiv ℝ V x (fderiv ℝ (wF k m c) x (wF k m c x))) ≤ Lam * n := by
  have hpt : ∀ m c, fderiv ℝ (fderiv ℝ V) x (wF k m c x) (wF k m c x) +
      fderiv ℝ V x (fderiv ℝ (wF k m c) x (wF k m c x)) ≤
      Lam * (trig c ⟪k, x⟫ ^ 2 * ‖transv k m‖ ^ 2) := by
    intro m c
    rw [accel_wF, map_zero, add_zero]
    refine (hH x _).trans (le_of_eq ?_)
    rw [wF_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  calc ∑ m, ∑ c, (fderiv ℝ (fderiv ℝ V) x (wF k m c x) (wF k m c x) +
        fderiv ℝ V x (fderiv ℝ (wF k m c) x (wF k m c x)))
      ≤ ∑ m, ∑ c, Lam * (trig c ⟪k, x⟫ ^ 2 * ‖transv k m‖ ^ 2) :=
        Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun c _ => hpt m c
    _ = Lam * n := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_trig_sq, one_mul,
          sum_norm_transv_sq k hk]

/-- Kinetic bound: `∑_{m,c} (D_w f)² ≤ N n |∇f|²`. -/
lemma sum_sq_dD_le {f : ParticleConfig (n + 1) N → ℝ} {k : E n} (hk : k ≠ 0)
    (X : ParticleConfig (n + 1) N) :
    ∑ m, ∑ c, dD f (commonField (wF k m c)) X ^ 2 ≤ N * n * ‖gradient f X‖ ^ 2 := by
  have hpt : ∀ m c, dD f (commonField (wF k m c)) X ^ 2 ≤
      ‖gradient f X‖ ^ 2 * ∑ i, trig c ⟪k, ParticlePosition X i⟫ ^ 2 * ‖transv k m‖ ^ 2 := by
    intro m c
    unfold dD
    rw [← inner_gradient_eq_fderiv]
    have h1 : ⟪gradient f X, commonField (wF k m c) X⟫ ^ 2 ≤
        ‖gradient f X‖ ^ 2 * ‖commonField (N := N) (wF k m c) X‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    refine h1.trans (le_of_eq ?_)
    rw [norm_sq_config' (commonField (N := N) (wF k m c) X)]
    refine congrArg (‖gradient f X‖ ^ 2 * ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [particlePosition_commonField, wF_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  calc ∑ m, ∑ c, dD f (commonField (wF k m c)) X ^ 2
      ≤ ∑ m, ∑ c, ∑ i, ‖gradient f X‖ ^ 2 * (trig c ⟪k, ParticlePosition X i⟫ ^ 2 *
          ‖transv k m‖ ^ 2) := Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun c _ => by
            rw [← Finset.mul_sum]; exact hpt m c
    _ = ∑ m, ∑ i, ∑ c, ‖gradient f X‖ ^ 2 * (trig c ⟪k, ParticlePosition X i⟫ ^ 2 *
          ‖transv k m‖ ^ 2) := Finset.sum_congr rfl fun m _ => by rw [Finset.sum_comm]
    _ = ∑ m, ∑ _i : Fin N, ‖gradient f X‖ ^ 2 * ‖transv k m‖ ^ 2 := by
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
        rw [show ∑ c, ‖gradient f X‖ ^ 2 * (trig c ⟪k, ParticlePosition X i⟫ ^ 2 *
            ‖transv k m‖ ^ 2) = ‖gradient f X‖ ^ 2 * ‖transv k m‖ ^ 2 *
              ∑ c, trig c ⟪k, ParticlePosition X i⟫ ^ 2 by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring,
          sum_trig_sq, mul_one]
    _ = N * n * ‖gradient f X‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum, ← Finset.mul_sum, sum_norm_transv_sq k hk]
        ring


/-! ### Pointwise sum of `gLP` off collisions -/

lemma sum_comm3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

lemma sum_comm4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e := by
  calc ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ a, ∑ c, ∑ e, ∑ b, f a b c e := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ e, ∑ b, f a b c e := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_comm

lemma dD_zero_fun (Y : ParticleConfig (n + 1) N → ParticleConfig (n + 1) N) :
    dD (fun _ : ParticleConfig (n + 1) N => (0 : ℝ)) Y = fun _ => 0 := by
  funext X; exact dD_const_zero Y X

/-- `∑_{m,c} D_w² U = ∑_i ∑_{m,c} D_w²V(xᵢ) − (coupling/(N s)) ∑_{i<j} shearK`. -/
lemma sum_dD_dD_energy {V : OneParticle (n + 1) → ℝ} (hV : ContDiff ℝ 2 V) {s : ℝ} (hs : s ≠ 0)
    (coupling : ℝ) {k : E n} (hk : k ≠ 0) {X : ParticleConfig (n + 1) N}
    (hX : X ∉ CollisionSet (n + 1) N) :
    ∑ m, ∑ c, dD (dD (gibbsEnergy (n + 1) N V s coupling) (commonField (wF k m c)))
        (commonField (wF k m c)) X =
      ∑ i, ∑ m, ∑ c, (fderiv ℝ (fderiv ℝ V) (ParticlePosition X i)
          (wF k m c (ParticlePosition X i)) (wF k m c (ParticlePosition X i)) +
        fderiv ℝ V (ParticlePosition X i) (fderiv ℝ (wF k m c) (ParticlePosition X i)
          (wF k m c (ParticlePosition X i)))) -
      coupling / N / s * ∑ i : Fin N, ∑ j : Fin N,
        (if i < j then shearK s k (ParticlePosition X i - ParticlePosition X j) else 0) := by
  have hY : ∀ m c, Differentiable ℝ (commonField (N := N) (wF k m c)) := fun m c =>
    (contDiff_commonField ((contDiff_wF k m c).of_le one_le_two)).differentiable one_ne_zero
  have hw : ∀ m c, Differentiable ℝ (wF k m c) := fun m c =>
    (contDiff_wF k m c).differentiable two_ne_zero
  simp_rw [dD_dD_energy hV hs coupling (hY _ _) hX, dD_dD_sum_comp hV (hw _ _) X]
  have hpair : ∀ i j : Fin N, ∑ m, ∑ c, dD (dD (pairFn s i j) (commonField (wF k m c)))
      (commonField (wF k m c)) X =
      -(if i < j then shearK s k (ParticlePosition X i - ParticlePosition X j) else 0) := by
    intro i j
    by_cases hij : i < j
    · rw [if_pos hij, sum_dD_dD_pair hk hij hX]
    · have h0 : pairFn (n := n) (N := N) s i j = fun _ => 0 := by
        funext Y; simp [pairFn, hij]
      simp [h0, dD_zero_fun, hij]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_comm3, sum_comm4]
  simp_rw [hpair]
  congr 2
  · exact sum_comm3 _
  simp only [Finset.sum_neg_distrib, mul_neg, sub_eq_add_neg]


/-- Pointwise lower bound for `∑_{m,c} gLP`, off collisions. -/
lemma sum_gLP_ge {V : OneParticle (n + 1) → ℝ} (hV : ContDiff ℝ 2 V) {Lam s c₀ : ℝ} (hs : s ≠ 0)
    (hH : ∀ x u, fderiv ℝ (fderiv ℝ V) x u u ≤ Lam * ‖u‖ ^ 2) {k : E n} (hk : k ≠ 0)
    (f : ParticleConfig (n + 1) N → ℝ) {X : ParticleConfig (n + 1) N}
    (hX : X ∉ CollisionSet (n + 1) N) :
    f X ^ 2 * (c₀ / N / s * ∑ i : Fin N, ∑ j : Fin N,
        (if i < j then shearK s k (ParticlePosition X i - ParticlePosition X j) else 0) -
        N * (Lam * n)) ≤
      ∑ m, ∑ c, gLP (gibbsEnergy (n + 1) N V s c₀) f (commonField (wF k m c)) X := by
  have e : ∑ m, ∑ c, gLP (gibbsEnergy (n + 1) N V s c₀) f (commonField (wF k m c)) X =
      f X ^ 2 * -(∑ m, ∑ c, dD (dD (gibbsEnergy (n + 1) N V s c₀) (commonField (wF k m c)))
        (commonField (wF k m c)) X) := by
    simp only [gLP, cdiv_wF, dD_zero_fun, zero_sub, mul_neg, Finset.sum_neg_distrib,
      ← Finset.mul_sum]
  rw [e, sum_dD_dD_energy hV hs c₀ hk hX]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hw : ∑ i : Fin N, ∑ m, ∑ c, (fderiv ℝ (fderiv ℝ V) (ParticlePosition X i)
      (wF k m c (ParticlePosition X i)) (wF k m c (ParticlePosition X i)) +
      fderiv ℝ V (ParticlePosition X i) (fderiv ℝ (wF k m c) (ParticlePosition X i)
        (wF k m c (ParticlePosition X i)))) ≤ N * (Lam * n) := by
    calc _ ≤ ∑ _i : Fin N, Lam * (n : ℝ) :=
          Finset.sum_le_sum fun i _ => sum_well_le hH hk _
      _ = N * (Lam * n) := by simp
  linarith

/-- The annulus is compact. -/
lemma isCompact_freqAnnulus (R : ℝ) : IsCompact (freqAnnulus (d := n + 1) R) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · exact (Metric.isBounded_closedBall (x := (0 : E n)) (r := 2 * R)).subset fun k hk => by
      simpa using hk.2

lemma volume_freqAnnulus_pos' {R : ℝ} (hR : 0 < R) : 0 < volume.real (freqAnnulus (d := n + 1) R) :=
  volume_freqAnnulus_pos hR (ℓ := EuclideanSpace.single 0 1) (by simp)

lemma measurable_negT (s R : ℝ) : Measurable (negT (d := n + 1) s R) := by
  unfold negT
  refine Measurable.const_mul ?_ _
  haveI : SFinite (volume.restrict (freqAnnulus (d := n + 1) R)) := inferInstance
  exact ((measurable_shearK_uncurry (d := n + 1) s).stronglyMeasurable.integral_prod_left
    (μ := volume.restrict (freqAnnulus R))).measurable

lemma integrableOn_shearK {s R : ℝ} (hs : 0 < s) (z : E n) :
    IntegrableOn (fun k => shearK s k z) (freqAnnulus (d := n + 1) R) := by
  haveI : IsFiniteMeasure (volume.restrict (freqAnnulus (d := n + 1) R)) :=
    isFiniteMeasure_restrict.2 (volume_freqAnnulus_lt_top R).ne
  refine (integrable_const (cK (n + 1) s * (2 * R) ^ 2 * ‖z‖ ^ (-s))).mono'
    ((measurable_shearK_uncurry (d := n + 1) s).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_freqAnnulus R)] with k hk
  rw [Real.norm_eq_abs]
  refine (abs_shearK_le hs (by omega) k z).trans ?_
  have : ‖k‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hk.2 2
  have := Real.rpow_nonneg (norm_nonneg z) (-s)
  have := cK_nonneg (d := n + 1) hs (by omega)
  unfold cK at *
  gcongr

lemma setIntegral_shearK {s R : ℝ} (hR : 0 < R) (z : E n) :
    ∫ k in freqAnnulus (d := n + 1) R, shearK s k z =
      volume.real (freqAnnulus (d := n + 1) R) * negT s R z := by
  have hV := volume_freqAnnulus_pos' (n := n) hR
  unfold negT; field_simp

lemma sum_lt_negT_eq {s R : ℝ} (X : ParticleConfig (n + 1) N) :
    ∑ i : Fin N, ∑ j : Fin N, (if i < j then negT s R (ParticlePosition X i - ParticlePosition X j)
      else 0) = pairNegT s R X / 2 := by
  have h := sum_ne_eq_two_mul_sum_lt (fun i j : Fin N =>
    negT s R (ParticlePosition X i - ParticlePosition X j)) (fun i j => by
      rw [← negT_neg, neg_sub])
  unfold pairNegT; rw [h]; ring


/-- Per `(m, c)`: the parameter-integrated second-order inequality on `A_R` (`R ≥ 1`). -/
lemma per_mc (hN : 0 < N) {s c₀ R : ℝ} (hs : 0 < s) (hc : 0 ≤ c₀) {V : OneParticle (n + 1) → ℝ}
    (hV : ContDiff ℝ 2 V) (hR : 1 ≤ R) {f : ParticleConfig (n + 1) N → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (m : Fin (n + 1)) (c : Bool) :
    Integrable (fun X => ∫ k in freqAnnulus (d := n + 1) R,
      gLP (gibbsEnergy (n + 1) N V s c₀) f (commonField (wF k m c)) X)
      (GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s c₀ 0) ∧
    Integrable (fun X => ∫ k in freqAnnulus (d := n + 1) R, gR1 f (commonField (wF k m c)) X)
      (GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s c₀ 0) ∧
    ∫ X, (∫ k in freqAnnulus (d := n + 1) R,
      gLP (gibbsEnergy (n + 1) N V s c₀) f (commonField (wF k m c)) X)
        ∂(GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s c₀ 0) ≤
      ∫ X, (∫ k in freqAnnulus (d := n + 1) R, gR1 f (commonField (wF k m c)) X)
        ∂(GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s c₀ 0) ∧
    ∀ᵐ X ∂(GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s c₀ 0),
      IntegrableOn (fun k => gLP (gibbsEnergy (n + 1) N V s c₀) f (commonField (wF k m c)) X)
        (freqAnnulus (d := n + 1) R) ∧
      IntegrableOn (fun k => gR1 f (commonField (wF k m c)) X) (freqAnnulus (d := n + 1) R) := by
  have hAm := measurableSet_freqAnnulus (d := n + 1) R
  have hslice : ∀ k ∈ freqAnnulus (d := n + 1) R,
      (fun X => cfgField (N := N) (ξ0 n) (fun _ => (1 : ℝ)) m c (k, X)) =
        commonField (wF k m c) := fun k hk =>
    cfgField_slice (ξ0 n) (fun _ => (1 : ℝ)) m c (le_trans hR hk.1)
  obtain ⟨i1, i2, i3, heq, hae⟩ := param_gibbs_second_order hN hs hc V hV
    (isCompact_freqAnnulus R) hf hfc
    (contDiff_cfgField (N := N) (ξ := ξ0 n) (h := fun _ => (1 : ℝ)) contDiff_const m c)
  have c1 : ∀ X, ∫ k in freqAnnulus (d := n + 1) R, gLP (gibbsEnergy (n + 1) N V s c₀) f
      (fun X => cfgField (N := N) (ξ0 n) (fun _ => (1 : ℝ)) m c (k, X)) X =
      ∫ k in freqAnnulus (d := n + 1) R, gLP (gibbsEnergy (n + 1) N V s c₀) f
        (commonField (wF k m c)) X := fun X =>
    setIntegral_congr_fun hAm fun k hk => by rw [hslice k hk]
  have c2 : ∀ X, ∫ k in freqAnnulus (d := n + 1) R, gR1 f
      (fun X => cfgField (N := N) (ξ0 n) (fun _ => (1 : ℝ)) m c (k, X)) X =
      ∫ k in freqAnnulus (d := n + 1) R, gR1 f (commonField (wF k m c)) X := fun X =>
    setIntegral_congr_fun hAm fun k hk => by rw [hslice k hk]
  have hR2 : 0 ≤ ∫ X, (∫ k in freqAnnulus (d := n + 1) R, gR2 (gibbsEnergy (n + 1) N V s c₀) f
      (fun X => cfgField (N := N) (ξ0 n) (fun _ => (1 : ℝ)) m c (k, X)) X)
        ∂(GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s c₀ 0) :=
    integral_nonneg fun X => setIntegral_nonneg hAm fun k _ => sq_nonneg _
  rw [funext c1] at i1 heq
  rw [funext c2] at i2 heq
  refine ⟨i1, i2, by linarith, ?_⟩
  filter_upwards [hae] with X ⟨h1, h2, _h3⟩
  exact ⟨h1.congr_fun (fun k hk => by simp only; rw [hslice k hk]) hAm,
    h2.congr_fun (fun k hk => by simp only; rw [hslice k hk]) hAm⟩


lemma integral_Q {s R : ℝ} (hs : 0 < s) (hR : 0 < R) (X : ParticleConfig (n + 1) N) :
    ∫ k in freqAnnulus (d := n + 1) R, ∑ i : Fin N, ∑ j : Fin N,
      (if i < j then shearK s k (ParticlePosition X i - ParticlePosition X j) else 0) =
      volume.real (freqAnnulus (d := n + 1) R) * (pairNegT s R X / 2) := by
  have hI : ∀ i j : Fin N, IntegrableOn (fun k => if i < j then
      shearK s k (ParticlePosition X i - ParticlePosition X j) else 0)
      (freqAnnulus (d := n + 1) R) := by
    intro i j; split_ifs
    · exact integrableOn_shearK hs _
    · exact integrableOn_zero
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
  simp_rw [integral_finsetSum _ fun j _ => hI _ j]
  rw [← sum_lt_negT_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · exact setIntegral_shearK hR _
  · simp

lemma continuous_gradient_sq {f : ParticleConfig (n + 1) N → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous fun X => ‖gradient f X‖ ^ 2 :=
  (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
    (hf.continuous_fderiv one_ne_zero)).norm).pow 2

lemma hasCompactSupport_gradient_sq {f : ParticleConfig (n + 1) N → ℝ}
    (hfc : HasCompactSupport f) : HasCompactSupport fun X => ‖gradient f X‖ ^ 2 := by
  have h1 : HasCompactSupport (fderiv ℝ f) := hfc.fderiv (𝕜 := ℝ)
  have h2 : HasCompactSupport fun X => (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ f X) :=
    h1.comp_left (map_zero _)
  exact h2.comp_left (g := fun v => ‖v‖ ^ 2) (by simp)


/-- **Finite-`N` annular straight-shear bound**, dimension `n + 1`, `N ≥ 2`. -/
theorem shearFinite_aux (hN2 : 2 ≤ N) {s b Lam β R : ℝ} (hs : 0 < s)
    (hsd : s < ((n + 1 : ℕ) : ℝ)) (hb : 0 < b) (hβ : 0 < β) {V : OneParticle (n + 1) → ℝ}
    (hV : ContDiff ℝ 2 V) (hH : ∀ x u, fderiv ℝ (fderiv ℝ V) x u u ≤ Lam * ‖u‖ ^ 2)
    {f : ParticleConfig (n + 1) N → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hR : 1 ≤ R) :
    Integrable (fun X => f X ^ 2 * pairNegT s R X) (macroLaw (n + 1) N s b β V) ∧
    β * b * ∫ X, f X ^ 2 * pairNegT s R X ∂(macroLaw (n + 1) N s b β V) ≤
      2 * (N : ℝ) ^ 2 * (n : ℝ) * (PhysicalEnergy (macroLaw (n + 1) N s b β V) f +
        Lam * ∫ X, f X ^ 2 ∂(macroLaw (n + 1) N s b β V)) := by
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
  -- (I) integrability of `f² ∑_{i≠j} negT`
  have hpairI : Integrable (fun X => f X ^ 2 * pairNegT s R X) P := by
    unfold pairNegT
    simp_rw [Finset.mul_sum]
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [ne_eq, hij, not_false_eq_true, if_true]
      have hb' := integrable_gibbs_mul_rpow hN hs hc.le hV1 (hf.continuous.pow 2) hf2c hij hsd
      refine (hb'.const_mul (cK (n + 1) s * (2 * R) ^ 2)).mono' ?_ ?_
      · exact ((hf.continuous.pow 2).measurable.mul ((measurable_negT s R).comp
          ((continuous_particlePosition i).sub
            (continuous_particlePosition j)).measurable)).aestronglyMeasurable
      · refine Eventually.of_forall fun X => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        have := abs_negT_le hs (d := n + 1) (by omega) hR0
          (ParticlePosition X i - ParticlePosition X j)
        calc f X ^ 2 * |negT s R (ParticlePosition X i - ParticlePosition X j)|
            ≤ f X ^ 2 * (cK (n + 1) s * (2 * R) ^ 2 *
              ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s)) :=
              mul_le_mul_of_nonneg_left this (sq_nonneg _)
          _ = _ := by simp only [Pi.pow_apply]; ring
  refine ⟨hpairI, ?_⟩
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
  have hlow : ∀ᵐ X ∂P, f X ^ 2 * (Vol * (κ * (pairNegT s R X / 2)) - Vol * (N * (Lam * n))) ≤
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
    have hlhs : f X ^ 2 * (Vol * (κ * (pairNegT s R X / 2)) - Vol * (N * (Lam * n))) =
        ∫ k in S, f X ^ 2 * (κ * ∑ i : Fin N, ∑ j : Fin N,
          (if i < j then shearK s k (ParticlePosition X i - ParticlePosition X j) else 0) -
          N * (Lam * n)) := by
      rw [integral_const_mul, integral_sub (hQI.const_mul κ) (integrable_const _),
        integral_const_mul, integral_Q hs hR0 X, setIntegral_const, smul_eq_mul, ← hVol]
      ring
    rw [hsum, hlhs]
    refine setIntegral_mono_on ((hQI.const_mul κ).sub (integrable_const _) |>.const_mul _)
      (integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun c _ => (hXi m c).1) hAm
      fun k hk => ?_
    exact sum_gLP_ge hV hs.ne' hH (ne_zero_of_mem_freqAnnulus hR0 hk) f hX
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
  have hA : ∫ X, f X ^ 2 * (Vol * (κ * (pairNegT s R X / 2)) - Vol * (N * (Lam * n))) ∂P ≤
      ∫ X, (∑ m, ∑ c, ∫ k in S, gLP (gibbsEnergy (n + 1) N V s (β * b * s)) f
        (commonField (wF k m c)) X) ∂P := by
    refine integral_mono_ae ?_
      (integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun c _ => (hper m c).1) hlow
    have := (hpairI.const_mul (Vol * κ / 2)).sub (hf2.const_mul (Vol * (N * (Lam * n))))
    refine this.congr (Eventually.of_forall fun X => ?_)
    simp only [Pi.sub_apply]; ring
  have hB : ∫ X, (∑ m, ∑ c, ∫ k in S, gR1 f (commonField (wF k m c)) X) ∂P ≤
      ∫ X, Vol * (N * n * ‖gradient f X‖ ^ 2) ∂P :=
    integral_mono_ae (integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun c _ =>
      (hper m c).2.1) (hgI.const_mul _ |>.const_mul _) hup
  have hAval : ∫ X, f X ^ 2 * (Vol * (κ * (pairNegT s R X / 2)) - Vol * (N * (Lam * n))) ∂P =
      Vol * κ / 2 * ∫ X, f X ^ 2 * pairNegT s R X ∂P -
        Vol * (N * (Lam * n)) * ∫ X, f X ^ 2 ∂P := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hpairI.const_mul _)
      (hf2.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only; ring
  have hBval : ∫ X, Vol * (N * n * ‖gradient f X‖ ^ 2) ∂P =
      Vol * (N * n) * PhysicalEnergy P f := by
    rw [PhysicalEnergy, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [EuclideanGradient]; ring
  have key : Vol * κ / 2 * ∫ X, f X ^ 2 * pairNegT s R X ∂P -
      Vol * (N * (Lam * n)) * ∫ X, f X ^ 2 ∂P ≤ Vol * (N * n) * PhysicalEnergy P f := by
    linarith [hA, hB, hLsum, hRsum, hmid]
  rw [hκ'] at key
  have key2 : β * b / N / 2 * ∫ X, f X ^ 2 * pairNegT s R X ∂P ≤
      N * n * (PhysicalEnergy P f + Lam * ∫ X, f X ^ 2 ∂P) := by
    have := key
    rw [show Vol * (β * b / N) / 2 * ∫ X, f X ^ 2 * pairNegT s R X ∂P -
        Vol * (N * (Lam * n)) * ∫ X, f X ^ 2 ∂P =
        Vol * (β * b / N / 2 * ∫ X, f X ^ 2 * pairNegT s R X ∂P -
          N * (Lam * n) * ∫ X, f X ^ 2 ∂P) by ring,
      show Vol * (N * n) * PhysicalEnergy P f = Vol * (N * n * PhysicalEnergy P f) by ring] at this
    have := le_of_mul_le_mul_left this hVol0
    linarith
  have e : β * b * ∫ X, f X ^ 2 * pairNegT s R X ∂P =
      2 * N * (β * b / N / 2 * ∫ X, f X ^ 2 * pairNegT s R X ∂P) := by
    field_simp
  rw [e]
  calc 2 * N * (β * b / N / 2 * ∫ X, f X ^ 2 * pairNegT s R X ∂P)
      ≤ 2 * N * (N * n * (PhysicalEnergy P f + Lam * ∫ X, f X ^ 2 ∂P)) :=
        mul_le_mul_of_nonneg_left key2 (by positivity)
    _ = _ := by ring

/-- **`ShearFiniteStmt`.** -/
theorem shearFinite : ShearFiniteStmt := by
  intro d s b Lam hK hLam N hN β hβ V hV hH f hf hfc R hR
  obtain ⟨hd, hs1, hsd, hb⟩ := hK
  have hs : 0 < s := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                        linarith
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hcast : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
  rw [hcast]
  rcases Nat.lt_or_ge N 2 with hN1 | hN2
  · -- `N = 1`: no pairs
    have hN1' : N = 1 := by omega
    subst hN1'
    have h0 : ∀ X : ParticleConfig (n + 1) 1, pairNegT s R X = 0 := by
      intro X; unfold pairNegT; simp [Fin.eq_zero]
    simp_rw [h0, mul_zero, integral_zero, mul_zero]
    refine ⟨integrable_zero _ _ _, ?_⟩
    have hE : 0 ≤ PhysicalEnergy (macroLaw (n + 1) 1 s b β V) f :=
      integral_nonneg fun X => sq_nonneg _
    have hF : 0 ≤ ∫ X, f X ^ 2 ∂(macroLaw (n + 1) 1 s b β V) := integral_nonneg fun X => sq_nonneg _
    positivity
  · exact shearFinite_aux hN2 hs hsd hb hβ (hV.of_le (by norm_cast)) hH
      (hf.of_le (by norm_cast)) hfc hR

/-- **`LimitHighFreqStmt`** (`pr:macroeu#limit-density-regularity`, high-frequency half). -/
theorem limitHighFreq : RieszPoincare.EuclidLimReg.LimitHighFreqStmt :=
  limitHighFreq_of_shearFinite shearFinite

/-- **`LimitRegularityStmt`**, with E-15's finite pair energy. -/
theorem limitRegularity : LimitRegularityStmt :=
  limitRegularity_of_highFreq limitHighFreq

end RieszPoincare.EuclidFourier
