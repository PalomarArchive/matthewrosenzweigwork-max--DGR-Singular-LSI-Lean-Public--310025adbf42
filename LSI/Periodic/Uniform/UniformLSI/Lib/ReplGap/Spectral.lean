module

public import Mathlib
public import UniformLSI.Lib.ReplGap.Finite

/-!
# Replacement dynamics: from coercivity to the spectral gap (2.14)

An elementary replacement for the spectral theorem. For a symmetric nonnegative operator
`0 ≤ T ≤ 1` on a semi-inner-product space with `ker T = 0` in the quantitative form
`‖u‖² ≤ C ⟨u, T u⟩`, the coercivity `κ ⟨u, T u⟩ ≤ ‖T u‖²` implies `κ ‖u‖² ≤ ⟨u, T u⟩`.

Proof: with `B = I - T` and `g_n = Bⁿ u`, the quantity `X_n = ⟨(T - κ) g_n, g_{n+1}⟩` satisfies
`⟨u, T u⟩ - κ‖u‖² - X_n ≥ ½ Coer(g_n) ≥ 0` (each step adds `½ Coer(g_n + g_{n+1}) ≥ 0`), while
`‖g_n‖² ≤ ρⁿ ‖u‖²` with `ρ < 1`, so `X_n → 0`.

It is applied to `T = -(2N)⁻¹ L_J` on the bounded measurable functions with `P`-mean zero.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace UniformLSI.Lib.ReplGap

open UniformLSI UniformLSI.Lib.CondPI

variable {d N : ℕ}

/-! ### The abstract lemma -/

section Abstract

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem gap_of_coercive (ip : LinearMap.BilinForm ℝ V) (T : V →ₗ[ℝ] V) {C κ : ℝ}
    (hC : 0 < C) (hκ : 0 < κ)
    (hsymm : ∀ u v, ip u v = ip v u) (hpos : ∀ u, 0 ≤ ip u u)
    (hT : ∀ u v, ip (T u) v = ip u (T v)) (hE : ∀ u, 0 ≤ ip u (T u))
    (hbd : ∀ u, ip (T u) (T u) ≤ ip u u)
    (hcoer : ∀ u, κ * ip u (T u) ≤ ip (T u) (T u))
    (hgap : ∀ u, ip u u ≤ C * ip u (T u)) (u : V) :
    κ * ip u u ≤ ip u (T u) := by
  -- normalization of the Gram entries of `h, T h, T² h`
  have r1 : ∀ h, ip (T h) h = ip h (T h) := fun h => hsymm _ _
  have r2 : ∀ h, ip (T (T h)) h = ip (T h) (T h) := fun h =>
    (hsymm _ _).trans (hT h (T h)).symm
  have r3 : ∀ h, ip h (T (T h)) = ip (T h) (T h) := fun h => (hT h (T h)).symm
  have r4 : ∀ h, ip (T (T h)) (T h) = ip (T h) (T (T h)) := fun h => hsymm _ _
  -- `⟨T h, T² h⟩ ≤ ‖T h‖²`
  have L1 : ∀ h, ip (T h) (T (T h)) ≤ ip (T h) (T h) := fun h => by
    have h1 := hpos (T h - T (T h))
    have h2 := hbd (T h)
    simp only [map_sub, LinearMap.sub_apply] at h1
    rw [r4] at h1
    linarith
  -- `‖T h‖² ≤ ⟨h, T h⟩`
  have L2 : ∀ h, ip (T h) (T h) ≤ ip h (T h) := fun h => by
    have h1 := hE (h - T h)
    simp only [map_sub, LinearMap.sub_apply] at h1
    rw [r3] at h1
    linarith [L1 h]
  -- `‖B h‖² ≤ ‖h‖² - ⟨h, T h⟩`
  have L3 : ∀ h, ip (h - T h) (h - T h) ≤ ip h h - ip h (T h) := fun h => by
    simp only [map_sub, LinearMap.sub_apply]
    rw [r1]
    linarith [L2 h]
  -- contraction
  set ρ : ℝ := max (1 - C⁻¹) 0 with hρ
  have hρ0 : 0 ≤ ρ := le_max_right _ _
  have hρ1 : ρ < 1 := max_lt (by linarith [inv_pos.2 hC]) one_pos
  have L4 : ∀ h, ip (h - T h) (h - T h) ≤ ρ * ip h h := fun h => by
    have hg : C⁻¹ * ip h h ≤ ip h (T h) := by
      rw [inv_mul_le_iff₀ hC]; exact hgap h
    have := L3 h
    have h5 : (1 - C⁻¹) * ip h h ≤ ρ * ip h h :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos h)
    linarith
  set B : V → V := fun h => h - T h with hB
  have hit : ∀ n, B^[n + 1] u = B (B^[n] u) := fun n => Function.iterate_succ_apply' B n u
  have L5 : ∀ n, ip (B^[n] u) (B^[n] u) ≤ ρ ^ n * ip u u := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hit, pow_succ]
      calc ip (B (B^[n] u)) (B (B^[n] u)) ≤ ρ * ip (B^[n] u) (B^[n] u) := L4 _
        _ ≤ ρ * (ρ ^ n * ip u u) := mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ n * ρ * ip u u := by ring
  -- the invariant `Ψ - X_n ≥ ½ Coer(g_n)`
  have inv : ∀ n, 1 / 2 * (ip (T (B^[n] u)) (T (B^[n] u)) - κ * ip (B^[n] u) (T (B^[n] u))) ≤
      (ip u (T u) - κ * ip u u) - ip (T (B^[n] u) - κ • B^[n] u) (B (B^[n] u)) := by
    intro n
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id_eq, hB, map_sub, map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      try simp only [r1 u]
      linarith [hcoer u]
    | succ n ih =>
      have hc := hcoer (B^[n] u + B (B^[n] u))
      rw [hit]
      revert ih hc
      generalize B^[n] u = h
      intro ih hc
      simp only [hB, map_sub, map_add, map_smul, LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at ih hc ⊢
      try simp only [r1 h] at ih
      try simp only [r3 h, r4 h] at hc
      try simp only [r1 h, r2 h, r3 h, r4 h]
      linarith
  -- `X_n → 0`
  have hXlow : ∀ n, -((1 + κ ^ 2 / 2) * (ρ ^ n * ip u u)) ≤
      ip (T (B^[n] u) - κ • B^[n] u) (B (B^[n] u)) := by
    intro n
    have h5 := mul_le_mul_of_nonneg_left (L5 n) (by positivity : (0 : ℝ) ≤ 1 + κ ^ 2 / 2)
    revert h5
    generalize B^[n] u = h
    intro h5
    have hp := hpos ((T h - κ • h) + B h)
    have hb := hbd h
    have hk := mul_nonneg hκ.le (hE h)
    have he := hE h
    have hl2 := L2 h
    simp only [hB, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul] at hp ⊢
    try simp only [r1 h] at hp
    try simp only [r1 h]
    linarith
  have hlim : Tendsto (fun n : ℕ => -((1 + κ ^ 2 / 2) * (ρ ^ n * ip u u))) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (ip u u)).const_mul
      (1 + κ ^ 2 / 2)
    simpa using this.neg
  have hΨ0 : 0 ≤ ip u (T u) - κ * ip u u := le_of_tendsto' hlim fun n => by
    have h1 := inv n
    have h2 := hcoer (B^[n] u)
    linarith [hXlow n]
  linarith

end Abstract

/-! ### Bounded measurable functions of mean zero -/

section MeanZero

variable (P : Measure (Config d N)) [IsFiniteMeasure P]

/-- Bounded measurable functions with `P`-mean zero. -/
def mzSub : Submodule ℝ (Config d N → ℝ) where
  carrier := {u | BM u ∧ ∫ X, u X ∂P = 0}
  add_mem' := fun {u v} hu hv => ⟨hu.1.add hv.1, by
    simp only [Pi.add_apply]
    rw [integral_add hu.1.integrable hv.1.integrable, hu.2, hv.2, add_zero]⟩
  zero_mem' := ⟨BM.const 0, by simp⟩
  smul_mem' := fun a u hu => ⟨hu.1.const_mul a, by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, hu.2, mul_zero]⟩

variable {P}

theorem mem_mzSub {u : Config d N → ℝ} : u ∈ mzSub P ↔ BM u ∧ ∫ X, u X ∂P = 0 := Iff.rfl

theorem mzSub_bm (u : mzSub P) : BM (u : Config d N → ℝ) := (mem_mzSub.1 u.2).1

theorem mzSub_mean (u : mzSub P) : ∫ X, (u : Config d N → ℝ) X ∂P = 0 := (mem_mzSub.1 u.2).2

variable (P)

/-- The `L²(P)` pairing on `mzSub P`. -/
noncomputable def ipMz : LinearMap.BilinForm ℝ (mzSub P) :=
  LinearMap.mk₂ ℝ (fun u v => ∫ X, (u : Config d N → ℝ) X * (v : Config d N → ℝ) X ∂P)
    (fun u v w => by
      simp only [Submodule.coe_add, Pi.add_apply, add_mul]
      exact integral_add ((mzSub_bm u).mul (mzSub_bm w)).integrable
        ((mzSub_bm v).mul (mzSub_bm w)).integrable)
    (fun a u w => by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
      exact integral_const_mul a _)
    (fun u v w => by
      simp only [Submodule.coe_add, Pi.add_apply, mul_add]
      exact integral_add ((mzSub_bm u).mul (mzSub_bm v)).integrable
        ((mzSub_bm u).mul (mzSub_bm w)).integrable)
    (fun a u w => by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a]
      exact integral_const_mul a _)

theorem ipMz_apply (u v : mzSub P) :
    ipMz P u v = ∫ X, (u : Config d N → ℝ) X * (v : Config d N → ℝ) X ∂P := rfl

end MeanZero

/-! ### Linearity of `L_J` on bounded measurable functions -/

section Linear

variable {g : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ} {qp : ℝ}

theorem Std.jumpGen_add (hs : Std g β q qp) {u v : Config d N → ℝ} (hu : BM u) (hv : BM v)
    (X : Config d N) : jumpGen g β q (u + v) X = jumpGen g β q u X + jumpGen g β q v X := by
  unfold jumpGen
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_add
    (integrable_siteInner hs i (Φ := fun X Y => u Y - u X)
      ((hu.comp measurable_snd).sub (hu.comp measurable_fst)) X)
    (integrable_siteInner hs i (Φ := fun X Y => v Y - v X)
      ((hv.comp measurable_snd).sub (hv.comp measurable_fst)) X)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply]
  ring

theorem jumpGen_smul (a : ℝ) (u : Config d N → ℝ) (X : Config d N) :
    jumpGen g β q (a • u) X = a * jumpGen g β q u X := by
  unfold jumpGen
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem jumpGen_sub_const (u : Config d N → ℝ) (m : ℝ) (X : Config d N) :
    jumpGen g β q (fun Y => u Y - m) X = jumpGen g β q u X := by
  unfold jumpGen
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  ring

theorem Std.integral_jumpGen (hs : Std g β q qp) {u : Config d N → ℝ} (hu : BM u) :
    ∫ X, jumpGen g β q u X ∂repLaw g β q = 0 := by
  have h := integral_mul_jumpGen_comm hs.gm hs.g0 hs.ge hs.gi hs.β0 hs.qm
    (fun i z => ⟨hs.q0 i z, hs.qle i z⟩) hs.q1 hu.1 hu.2 (h := fun _ => (1 : ℝ))
    measurable_const ⟨1, fun _ => by norm_num⟩
  have h1 : jumpGen g β q (fun _ => (1 : ℝ)) = fun _ => 0 := by
    funext X; unfold jumpGen; simp
  rw [h1] at h
  simpa using h

end Linear

/-! ### The operator `T = -(2N)⁻¹ L_J` on `mzSub P` -/

section Op

variable {g : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ} {qp : ℝ}

/-- `T u = -c L_J u` as a linear map on the mean-zero bounded measurable functions. -/
noncomputable def opMz (hs : Std g β q qp) [IsFiniteMeasure (repLaw g β q)] (c : ℝ) :
    mzSub (repLaw g β q) →ₗ[ℝ] mzSub (repLaw g β q) where
  toFun u := ⟨fun X => c * -jumpGen g β q (u : Config d N → ℝ) X,
    ((hs.bm_jumpGen (mzSub_bm u)).neg.const_mul c), by
      rw [integral_const_mul, integral_neg, hs.integral_jumpGen (mzSub_bm u), neg_zero,
        mul_zero]⟩
  map_add' u v := by
    apply Subtype.ext
    funext X
    simp only [Submodule.coe_add, Pi.add_apply]
    rw [hs.jumpGen_add (mzSub_bm u) (mzSub_bm v)]
    ring
  map_smul' a u := by
    apply Subtype.ext
    funext X
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [jumpGen_smul]
    ring

theorem opMz_apply (hs : Std g β q qp) [IsFiniteMeasure (repLaw g β q)] (c : ℝ)
    (u : mzSub (repLaw g β q)) (X : Config d N) :
    (opMz hs c u : Config d N → ℝ) X = c * -jumpGen g β q (u : Config d N → ℝ) X := rfl

theorem Std.varP_le_of_coercive (hs : Std g β q qp) {κ : ℝ} (hκ : 0 < κ)
    (hcoer : ∀ f : Config d N → ℝ, Measurable f → (∃ C, ∀ X, |f X| ≤ C) →
      κ * jumpEnergy g β q f ≤ ∫ X, jumpGen g β q f X ^ 2 ∂repLaw g β q)
    {f : Config d N → ℝ} (hf : BM f) :
    κ * varP (repLaw g β q) f ≤ jumpEnergy g β q f := by
  have := hs.isProb
  have hgapf := fun {u : Config d N → ℝ} (hu : BM u) => hs.finite_gap (B := β) le_rfl hu
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have h0 := hgapf hf
    have hN0 : (N : ℝ) = 0 := by exact_mod_cast hN
    rw [hN0] at h0
    simp only [mul_zero, zero_mul] at h0
    have hE := hs.jumpEnergy_nonneg hf
    nlinarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set c : ℝ := 1 / (2 * N) with hc
  have hc0 : 0 < c := by positivity
  set CN : ℝ := 4 * N * Real.exp (β * qp * (∫ z, g z ∂torusHaar d) * (3 * N - 1) / 2) with hCN
  have hCN0 : 0 < CN := by positivity
  set ip := ipMz (repLaw g β q)
  set T := opMz hs c
  have hipT : ∀ u v : mzSub (repLaw g β q), ip (T u) v =
      -c * ∫ X, (v : Config d N → ℝ) X * jumpGen g β q (u : Config d N → ℝ) X
        ∂repLaw g β q := fun u v => by
    simp only [ip, T, ipMz_apply, opMz_apply]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only
    ring
  have hipE : ∀ u : mzSub (repLaw g β q), ip u (T u) = c * jumpEnergy g β q u := fun u => by
    simp only [ip, T, ipMz_apply, opMz_apply, jumpEnergy]
    rw [← integral_neg, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only
    ring
  have hipTT : ∀ u : mzSub (repLaw g β q), ip (T u) (T u) =
      c ^ 2 * ∫ X, jumpGen g β q (u : Config d N → ℝ) X ^ 2 ∂repLaw g β q := fun u => by
    simp only [ip, T, ipMz_apply, opMz_apply]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only
    ring
  have hvar : ∀ u : mzSub (repLaw g β q), varP (repLaw g β q) u = ip u u := fun u => by
    simp only [varP, ip, ipMz_apply, mzSub_mean u, sub_zero]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only
    ring
  have key := gap_of_coercive ip T (C := CN / c) (κ := κ * c) (by positivity)
    (by positivity)
    (fun u v => by
      simp only [ip, ipMz_apply]
      exact integral_congr_ae (Eventually.of_forall fun X => mul_comm _ _))
    (fun u => by
      simp only [ip, ipMz_apply]
      exact integral_nonneg fun X => mul_self_nonneg _)
    (fun u v => by
      have hs' : ip u (T v) = ip (T v) u := by
        simp only [ip, ipMz_apply]
        exact integral_congr_ae (Eventually.of_forall fun X => mul_comm _ _)
      rw [hs', hipT u v, hipT v u, integral_mul_jumpGen_comm hs.gm hs.g0 hs.ge hs.gi hs.β0
        hs.qm (fun i z => ⟨hs.q0 i z, hs.qle i z⟩) hs.q1 (mzSub_bm u).1 (mzSub_bm u).2
        (mzSub_bm v).1 (mzSub_bm v).2])
    (fun u => by rw [hipE u]; exact mul_nonneg hc0.le (hs.jumpEnergy_nonneg (mzSub_bm u)))
    (fun u => by
      rw [hipTT u]
      have h := hs.integral_jumpGen_sq_le (mzSub_bm u)
      have e : ip u u = ∫ X, (u : Config d N → ℝ) X ^ 2 ∂repLaw g β q := by
        simp only [ip, ipMz_apply, sq]
      rw [e]
      calc c ^ 2 * ∫ X, jumpGen g β q (u : Config d N → ℝ) X ^ 2 ∂repLaw g β q
          ≤ c ^ 2 * (4 * N ^ 2 * ∫ X, (u : Config d N → ℝ) X ^ 2 ∂repLaw g β q) :=
            mul_le_mul_of_nonneg_left h (sq_nonneg c)
        _ = ∫ X, (u : Config d N → ℝ) X ^ 2 ∂repLaw g β q := by
            rw [← mul_assoc, show c ^ 2 * (4 * (N : ℝ) ^ 2) = 1 by rw [hc]; field_simp; norm_num,
              one_mul])
    (fun u => by
      rw [hipE u, hipTT u]
      have h := hcoer u (mzSub_bm u).1 (mzSub_bm u).2
      calc κ * c * (c * jumpEnergy g β q u) = c ^ 2 * (κ * jumpEnergy g β q u) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg c))
    (fun u => by
      rw [← hvar u, hipE u, show CN / c * (c * jumpEnergy g β q u) =
        CN * jumpEnergy g β q u by field_simp]
      exact hgapf (mzSub_bm u))
  -- apply to `u = f - P f`
  set m := ∫ X, f X ∂repLaw g β q with hm
  have hu : (fun X => f X - m) ∈ mzSub (repLaw g β q) := mem_mzSub.2 ⟨hf.sub (BM.const m), by
    rw [integral_sub hf.integrable (integrable_const m)]
    simp [← hm]⟩
  have k := key ⟨_, hu⟩
  rw [← hvar, hipE] at k
  have hE : jumpEnergy g β q (fun X => f X - m) = jumpEnergy g β q f := by
    unfold jumpEnergy
    simp_rw [jumpGen_sub_const]
    rw [integral_congr_ae (Eventually.of_forall fun X => sub_mul (f X) m (jumpGen g β q f X)),
      integral_sub (hf.mul (hs.bm_jumpGen hf)).integrable
        ((hs.bm_jumpGen hf).const_mul m).integrable,
      integral_const_mul, hs.integral_jumpGen hf, mul_zero, sub_zero]
  have hV : varP (repLaw g β q) (fun X => f X - m) = varP (repLaw g β q) f := by
    unfold varP
    rw [integral_sub hf.integrable (integrable_const m)]
    simp [← hm]
  change κ * c * varP (repLaw g β q) (fun X => f X - m) ≤
    c * jumpEnergy g β q (fun X => f X - m) at k
  rw [hE, hV] at k
  have := mul_le_mul_of_nonneg_left k (inv_pos.2 hc0).le
  rw [show c⁻¹ * (κ * c * varP (repLaw g β q) f) = κ * varP (repLaw g β q) f by
      field_simp,
    show c⁻¹ * (c * jumpEnergy g β q f) = jumpEnergy g β q f by field_simp] at this
  exact this

end Op

/-! ### Public statement -/

section Public

variable {g : Torus d → ℝ}

/-- Spectral theorem step: coercivity with `κ > 0` gives the gap `κ Var_P ≤ 𝓔_J`
(the kernel of `-L_J` is the constants by (2.15)). -/
theorem varP_le_of_coercive (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hge : ∀ x, g (-x) = g x) (hgi : Integrable g (torusHaar d)) {β : ℝ} (hβ : 0 ≤ β)
    {q : Fin N → Torus d → ℝ} {qp : ℝ} (hqm : ∀ i, Measurable (q i))
    (hq : ∀ i z, 0 ≤ q i z ∧ q i z ≤ qp) (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1)
    {κ : ℝ} (hκ : 0 < κ)
    (hcoer : ∀ f : Config d N → ℝ, Measurable f → (∃ C, ∀ X, |f X| ≤ C) →
      κ * jumpEnergy g β q f ≤ ∫ X, jumpGen g β q f X ^ 2 ∂repLaw g β q)
    {f : Config d N → ℝ} (hfm : Measurable f) (hfb : ∃ C, ∀ X, |f X| ≤ C) :
    κ * varP (repLaw g β q) f ≤ jumpEnergy g β q f :=
  (Std.of hgm hg0 hge hgi hβ hqm hq hq1).varP_le_of_coercive hκ hcoer ⟨hfm, hfb⟩

end Public

end UniformLSI.Lib.ReplGap
