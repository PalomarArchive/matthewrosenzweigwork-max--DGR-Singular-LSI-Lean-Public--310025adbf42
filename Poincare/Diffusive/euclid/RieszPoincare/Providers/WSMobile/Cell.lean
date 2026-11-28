import RieszPoincare.Providers.WSMobile.Generic
import RieszPoincare.Providers.WSMobile.OneBody
import RieszPoincare.Providers.WSMobile.Overlap

/-!
# One cell of the mobile-block comparison on `ℝ^d` (E-45): `wsCellBlock_of_parts`


1. `D = 2d·3^{M₁+1} + ⌈2 L d A⌉`, `A = 2·3^{M₁}`, `l = 2^{-(J+D)}`, `h = 2^{-J}`: every cube
   `Q_j = {|x - c_C|_∞ < ρ_j}`, `ρ_j = 2·3^j l`, `j ≤ M₁ + 1`, lies in the `h`-ball about `c_C`
   (`D₀ l < h`), and `e^b` varies by at most `e` on `B̄(c_C, d A l)` (`2 L d A l ≤ 1`);
2. on the local-bounds event (strict-ball count `≤ M₁` at mesh `h`), `select` gives the first empty
   annulus `j ≤ M₁` and `S = {i} ∪ {k : x_k ∈ Q_j}`, `|S| ≤ M₁ + 1`; the event is relaxed to the
   exterior event `extEv` (labels of `S^c` outside `3Q_j`, truncated row sum `≤ Cr`) — the anchor
   `X_{S^c}` inherits the local bounds by monotonicity; the pointwise cover is summed over all
   `(j, S)`, no measurable selector;
3. field `≤ B bds 2^{sD} Cr` (separation `≥ l`, `field_bound`), coupling
   `(β/N) bds ρ_j^{-s} ≤ B bds 2^{sD}` using `(2^s)^J ≤ N`, `ν_Y(Q) ≤ e^{A₀} σ(Q)` (`WSTagUpperStmt`),
   `σ(Q) ≤ e² (2A)^d p_C` (`bpRef_supCube_le`);
4. `cube_step_gen` (slot, `WSSlotStmt`) and the unclipped block Poincaré inequality
   (`WSBlockPoincareStmt`, `n₀ = M₁ + 1`): coefficient `C l²`;
5. at fixed `X, j` only `S = {k : x_k ∈ Q_j}` occurs (`sum_ev_le`), `≤ M₁ + 1` tags and levels.


`mobileBlock_of_parts` in `RieszPoincare/Providers/EuclidMobile/Assembly.lean`
(sha256 `c67895710b88105173269beb77c1a13ecfcea363f951efc5e833f023bd381104`, identical in
`frozen/euclid`).  Substitutions: `admissible_local_counts`/`extAdm ↦` the hypothesis event
`WSLocalBounds s J M₁ Cr i (cfgOf X)` (`measurableSet_wsLB`, `wsLB_update`); `gridLevel s N ↦ J`
with `side_rpow_neg_le ↦ (2^s)^J ≤ N`; `D = 2d·3^{M₁+1} ↦ D₀ + ⌈2 L d A⌉`; `density_ratio' ↦
exp_ratio_of_lip`; `tagLaw_le_smul ↦ WSTagUpperStmt`; `bulkSigma ↦ bpRef b`,
`sigma_supCube_le ↦ bpRef_supCube_le`, `bulkSigma_cell_pos ↦ bpRef_cell_pos`; `cubeLaw ↦
wsPiLaw`; `tag_bound/term_full ↦ tag_bound_gen/term_bound_gen + const_bound` with
`GenSlot` from `WSSlotStmt`; `BlockPoincareStmt ↦ WSBlockPoincareStmt`; `wTerm ↦ locEnergy`;
the box conditions (`hcR`, `cellBox`) are dropped.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Metric
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.WSMobile

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.BoundedProfile
open RieszPoincare.Providers.WholeSpaceBulk RieszPoincare.Providers.WSLarge
open RieszPoincare.Providers.EuclidBulkCore (cfgOf ofCfg euG side cellCenter labelGradSq
  continuous_cfgOf)
open RieszPoincare.Providers.EuclidCondVar (side_pos side_le_one max_side_rpow_le norm_le_coord'
  cell_coord labelGradSq_nonneg continuous_gradient')
open RieszPoincare.Providers.EuclidMobile (supCube blkSet extEv measurableSet_extEv extEv_congr
  measurableSet_blkSet measurableSet_supCube supCube_mono select sum_ev_le field_bound const_bound
  sum_assemble mem_closedBall_of_coord)

variable {d N : ℕ}

lemma pos_cfgOf {n : ℕ} (Y : Fin n → OneParticle d) (a : Fin n) :
    ParticlePosition (cfgOf Y) a = Y a := rfl

/-- The local-bounds event of label `i` does not depend on `x_i`. -/
lemma wsLB_update (s : ℝ) (J M₁ : ℕ) (Cr : ℝ) (i : Fin N) (X : Fin N → OneParticle d)
    (y : OneParticle d) :
    WSLocalBounds s J M₁ Cr i (cfgOf (Function.update X i y)) ↔
      WSLocalBounds s J M₁ Cr i (cfgOf X) := by
  have hf : ∀ x, (Finset.univ.filter fun l => l ≠ i ∧
      ‖ParticlePosition (cfgOf (Function.update X i y)) l - x‖ < side J) =
      Finset.univ.filter fun l => l ≠ i ∧ ‖ParticlePosition (cfgOf X) l - x‖ < side J := by
    intro x
    refine Finset.filter_congr fun l _ => ?_
    rw [pos_cfgOf, pos_cfgOf]
    constructor
    · rintro ⟨hl, h⟩; exact ⟨hl, by rwa [Function.update_of_ne hl] at h⟩
    · rintro ⟨hl, h⟩; exact ⟨hl, by rwa [Function.update_of_ne hl]⟩
  have hs : ∀ x, ∑ l ∈ Finset.univ.erase i,
      (max ‖x - ParticlePosition (cfgOf (Function.update X i y)) l‖ (side J)) ^ (-s) =
      ∑ l ∈ Finset.univ.erase i, (max ‖x - ParticlePosition (cfgOf X) l‖ (side J)) ^ (-s) :=
    fun x => Finset.sum_congr rfl fun l hl => by
      rw [pos_cfgOf, pos_cfgOf,
        Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  unfold WSLocalBounds
  simp only [hf, hs]

/-- **One cell** (L2491–L2499) from the slot disintegration, `ν_Y ≤ e^{A₀} σ`, and the unclipped
block Poincaré inequality. -/
theorem wsCellBlock_of_parts (hSl : WSSlotStmt) (hTU : WSTagUpperStmt)
    (hBP : WSBlockPoincareStmt) : WSCellBlockStmt := by
  classical
  intro d s bds hpar B L C₁ κ α M₁ Cr
  have hpar' := hpar
  obtain ⟨hd2, hsd2, -, hbds⟩ := hpar'
  have hd : 1 ≤ d := by omega
  have hs : 0 < s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  set L' : ℝ := max L 0 with hL'
  set A : ℕ := 2 * 3 ^ M₁ with hA
  set D₀ : ℕ := 2 * d * 3 ^ (M₁ + 1) with hD₀
  set D : ℕ := D₀ + ⌈2 * L' * d * A⌉₊ with hD
  have hA1 : 1 ≤ A := by rw [hA]; have := Nat.one_le_pow M₁ 3 (by norm_num); omega
  have hAD₀ : A ≤ D₀ := by
    rw [hA, hD₀, pow_succ]
    calc 2 * 3 ^ M₁ ≤ 2 * 1 * (3 ^ M₁ * 3) := by omega
      _ ≤ 2 * d * (3 ^ M₁ * 3) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hd)
  have hD₀D : D₀ ≤ D := Nat.le_add_right _ _
  have hD2 : (D : ℝ) < 2 ^ D := by exact_mod_cast Nat.lt_two_pow_self
  have hLD : 2 * L' * d * A ≤ (2 : ℝ) ^ D := by
    refine (Nat.le_ceil _).trans (le_trans ?_ hD2.le)
    exact_mod_cast Nat.le_add_left _ _
  set B' : ℝ := max B 0 with hB'
  set Cr' : ℝ := max Cr 0 with hCr'
  have hB'0 : 0 ≤ B' := le_max_right _ _
  have hCr'0 : 0 ≤ Cr' := le_max_right _ _
  set E2 : ℝ := ((2 : ℝ) ^ D) ^ s with hE2
  have hE20 : 0 ≤ E2 := by positivity
  set Γ : ℝ := B' * bds * E2 * (1 + Cr') with hΓ
  obtain ⟨Kb, hKb0, hKb⟩ := hBP d s bds hpar B L C₁ κ α (M₁ + 1) Γ
  obtain ⟨A₀, hA₀⟩ := hTU d s bds hpar B L C₁ κ α
  set Cν : ℝ := Real.exp A₀ with hCν
  set Cpre : ℝ := 4 * Cν * (Real.exp 1 ^ 2 * (2 * (A : ℝ)) ^ d) * Kb * (A : ℝ) ^ 2 with hCpre
  have hCpre0 : 0 ≤ Cpre := by positivity
  refine ⟨D, A, Cpre * ((M₁ : ℝ) + 1) ^ 2, by positivity, ?_⟩
  intro N hN2 J hJ β hβ hβB b hb F hFs hFc κc κc' hκc'
  have hb' := hb
  obtain ⟨hbs, ⟨hL0, hLip, hint, -⟩, -⟩ := hb'
  have hbc : Continuous b := hbs.continuous
  have hN1' : 1 ≤ N := by omega
  have hσ := bpRef_isProb hint
  obtain ⟨κP, -, hκP⟩ := wsPiLaw_eq_withDensity (N := N) hd hs hbds hβ hint
  have hS : GenSlot (wsPiLaw d N s bds β b) (tagLawS (bpRef b) s bds β) := by
    rw [hκP]; exact hSl d N (bpRef b) hσ hN1' s bds β hbds.le hβ κP
  set P := wsPiLaw d N s bds β b with hP
  have hFcont : Continuous F := hFs.continuous
  set h := side J with hh
  set l := side (J + D) with hl
  have hl0 : 0 < l := side_pos _
  have hh0 : 0 < h := side_pos _
  have hh1 : h ≤ 1 := side_le_one _
  have hlh : l * 2 ^ D = h := by
    rw [hl, hh]; unfold side
    rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  have hD₀l : (D₀ : ℝ) * l < h := by
    have h2 : (D₀ : ℝ) < 2 ^ D := lt_of_le_of_lt (by exact_mod_cast hD₀D) hD2
    rw [← hlh, mul_comm l]
    exact mul_lt_mul_of_pos_right h2 hl0
  have hAl : (A : ℝ) * l ≤ D₀ * l :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hAD₀) hl0.le
  have hAl1 : (A : ℝ) * l ≤ 1 := by linarith
  have hLip2 : 2 * L * (d * (A * l)) ≤ 1 := by
    have hLL : L ≤ L' := le_max_left _ _
    calc 2 * L * (d * (A * l)) = (2 * L * d * A) * l := by ring
      _ ≤ (2 * L' * d * A) * l := by gcongr
      _ ≤ 2 ^ D * l := by gcongr
      _ = h := by rw [mul_comm]; exact hlh
      _ ≤ 1 := hh1
  set c := cellCenter (J + D) κc with hc
  set ρ : ℕ → ℝ := fun j => 2 * 3 ^ j * l with hρ
  have hρl : ∀ j, l ≤ ρ j := fun j => by
    have h3 : (1 : ℝ) ≤ 2 * 3 ^ j := by
      have : (1 : ℝ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
      linarith only [this]
    simp only [hρ]
    calc l = 1 * l := (one_mul l).symm
      _ ≤ 2 * 3 ^ j * l := mul_le_mul_of_nonneg_right h3 hl0.le
  have hρA : ∀ j < M₁ + 1, ρ j ≤ A * l := fun j hj => by
    simp only [hρ, hA]; push_cast
    have : (3 : ℝ) ^ j ≤ 3 ^ M₁ := pow_le_pow_right₀ (by norm_num) (by omega)
    exact mul_le_mul_of_nonneg_right (by linarith only [this]) hl0.le
  -- cell geometry
  have hCQ0 : ∀ x ∈ dyadicCell d (J + D) κc, x ∈ supCube c (2 * l) := fun x hx k => by
    have := cell_coord hx k; linarith
  have hcc : ∀ k, |cellCenter (J + D) κc' k - c k| ≤ l := by
    intro k
    have e : cellCenter (J + D) κc' k - c k = ((κc' k : ℝ) - κc k) * l := by
      simp only [hc, cellCenter, PiLp.toLp_apply]; ring
    rw [e, abs_mul, abs_of_pos hl0]
    have hk := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hκc' k)
    have : |(κc' k : ℝ) - κc k| ≤ 1 := by
      rw [abs_le]
      constructor
      · have : κc k - 1 ≤ κc' k := hk.1
        have : (κc k : ℝ) - 1 ≤ κc' k := by exact_mod_cast this
        linarith
      · have : κc' k ≤ κc k + 1 := hk.2
        have : (κc' k : ℝ) ≤ κc k + 1 := by exact_mod_cast this
        linarith
    exact mul_le_of_le_one_left hl0.le this
  have hC'Q0 : ∀ x ∈ dyadicCell d (J + D) κc', x ∈ supCube c (2 * l) := fun x hx k => by
    have h1 := cell_coord hx k
    have h2 := hcc k
    have : |x k - c k| ≤ |x k - cellCenter (J + D) κc' k| + |cellCenter (J + D) κc' k - c k| := by
      have := abs_add_le (x k - cellCenter (J + D) κc' k) (cellCenter (J + D) κc' k - c k)
      rwa [sub_add_sub_cancel] at this
    linarith
  -- the cell mass
  set σ := bpRef b with hσdef
  set p := σ.real (dyadicCell d (J + D) κc) with hp
  have hp0 : 0 < p := bpRef_cell_pos hbc hint (J + D) κc
  have hσC : σ (dyadicCell d (J + D) κc) = ENNReal.ofReal p := by
    rw [hp, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  -- the families
  set fam : Fin N → Finset (Finset (Fin N)) :=
    fun i => Finset.univ.filter fun S => i ∈ S ∧ S.card ≤ M₁ + 1 with hfam
  set Ev : ℕ → Finset (Fin N) → Set (Fin N → OneParticle d) :=
    fun j S => extEv S c (ρ j) h Cr s ∩ blkSet S c (ρ j) with hEv
  have hEvm : ∀ j S, MeasurableSet (Ev j S) := fun j S =>
    (measurableSet_extEv S c (ρ j) Cr s hh0).inter (measurableSet_blkSet S c (ρ j))
  set GS : Finset (Fin N) → (Fin N → OneParticle d) → ℝ≥0∞ :=
    fun S X => ENNReal.ofReal (∑ k ∈ S, labelGradSq F k (cfgOf X)) with hGS
  set Cterm : ℝ≥0∞ := ENNReal.ofReal (Cpre * l ^ 2) with hCterm
  -- coupling and field bounds
  have hlpow : l ^ (-s) ≤ E2 * N := by
    have h1 := max_side_rpow_le hs (le_refl (0 : ℝ)) J D
    rw [max_eq_right (side_pos _).le, max_eq_right (side_pos _).le] at h1
    have h2 : h ^ (-s) ≤ N := by
      rw [hh]; unfold side
      rw [inv_rpow_neg' (by positivity), two_pow_rpow']
      exact hJ
    calc l ^ (-s) ≤ E2 * h ^ (-s) := h1
      _ ≤ E2 * N := mul_le_mul_of_nonneg_left h2 hE20
  have hcoup : ∀ j, β / N * bds * ρ j ^ (-s) ≤ Γ := by
    intro j
    have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h1 : ρ j ^ (-s) ≤ l ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos hl0 (hρl j) (by linarith)
    calc β / N * bds * ρ j ^ (-s) ≤ β / N * bds * (E2 * N) := by
          gcongr; exact h1.trans hlpow
      _ = β * bds * E2 := by field_simp
      _ ≤ B' * bds * E2 := by gcongr; exact hβB.trans (le_max_left _ _)
      _ ≤ Γ := le_mul_of_one_le_right (by positivity) (by linarith)
  have hfar : ∀ {r : ℝ}, l ≤ r → r ^ (-s) ≤ E2 * (max r h) ^ (-s) := by
    intro r hr
    have h1 := max_side_rpow_le hs (hl0.le.trans hr) J D
    rwa [max_eq_left hr] at h1
  have hfield : ∀ (j : ℕ) (S : Finset (Fin N)), ∀ X ∈ extEv S c (ρ j) h Cr s,
      ∀ y : OneParticle d, (∀ k, |y k - c k| ≤ ρ j) →
        β / N * ∑ k ∈ Sᶜ, euG s bds y (X k) ≤ Γ := fun j S =>
    field_bound c S hbds hβ (hβB.trans (le_max_left _ _)) (le_max_left _ _) hCr'0 hE20 hΓ
      (hρl j) (fun r hr => hfar hr) (by omega)
  -- the one-body ratio
  have hratioA : ∀ z ∈ closedBall c (d * (A * l)), ∀ w ∈ closedBall c (d * (A * l)),
      Real.exp (b z) ≤ Real.exp 1 * Real.exp (b w) := exp_ratio_of_lip hL0 hLip hLip2
  have hratio : ∀ j < M₁ + 1, ∀ z ∈ closedBall c (d * ρ j), ∀ w ∈ closedBall c (d * ρ j),
      Real.exp (b z) ≤ Real.exp 1 * Real.exp (b w) := by
    intro j hj z hz w hw
    have hsub : closedBall c (d * ρ j) ⊆ closedBall c (d * (A * l)) :=
      closedBall_subset_closedBall (mul_le_mul_of_nonneg_left (hρA j hj) (Nat.cast_nonneg _))
    exact hratioA z (hsub hz) w (hsub hw)
  -- the term bound for one `(j, S)`
  have hterm : ∀ i : Fin N, ∀ j ∈ Finset.range (M₁ + 1), ∀ S ∈ fam i,
      ENNReal.ofReal p⁻¹ * ∫⁻ X, (Ev j S).indicator 1 X *
        ∫⁻ z in supCube c (ρ j), ENNReal.ofReal ((F (cfgOf X) -
          F (cfgOf (Function.update X i z))) ^ 2) ∂tagLawS σ s bds β i X ∂P ≤
        Cterm * ∫⁻ X, (Ev j S).indicator (GS S) X ∂P := by
    intro i j hj S hS'
    have hj' := Finset.mem_range.1 hj
    obtain ⟨hiS, hcard⟩ := (Finset.mem_filter.1 hS').2
    have hρ0 : 0 < ρ j := lt_of_lt_of_le hl0 (hρl j)
    have hρ1 : ρ j ≤ 1 := (hρA j hj').trans hAl1
    obtain ⟨mean, hmm, hmS, hineq⟩ := hKb N hN2 β hβ hβB b hb F hFs hFc S hcard c (ρ j) hρ0 hρ1
      (hcoup j) (hratio j hj') (extEv S c (ρ j) h Cr s)
      (measurableSet_extEv S c (ρ j) Cr s hh0)
      (fun X Y hXY => extEv_congr S c (ρ j) h Cr s hXY) (hfield j S)
    have hts := term_bound_gen hS hFcont i hiS c (ρ j) (measurableSet_extEv S c (ρ j) Cr s hh0)
      (fun X Y hXY => extEv_congr S c (ρ j) h Cr s hXY) hmm hmS hineq
      (Cq := ENNReal.ofReal Cν * σ (supCube c (ρ j)))
      (fun X => hA₀ N hN2 β hβ hβB b hb i X _ (measurableSet_supCube c (ρ j)))
    have hrA : (d : ℝ) * ρ j ≤ d * (A * l) :=
      mul_le_mul_of_nonneg_left (hρA j hj') (Nat.cast_nonneg _)
    have hhA : (d : ℝ) * (l / 2) ≤ d * (A * l) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hA1' : (1 : ℝ) ≤ A := by exact_mod_cast hA1
      have := mul_le_mul_of_nonneg_right hA1' hl0.le
      linarith only [this, hl0]
    have hmass : σ (supCube c (ρ j)) ≤
        ENNReal.ofReal (Real.exp 1 ^ 2 * (2 * ρ j / l) ^ d) * ENNReal.ofReal p := by
      rw [← hσC]
      exact bpRef_supCube_le hint (J + D) κc hρ0.le (r := d * (A * l))
        (le_trans (by positivity) hrA)
        (fun x hx => closedBall_subset_closedBall hrA (mem_closedBall_of_coord fun k => (hx k).le))
        (fun x hx => closedBall_subset_closedBall hhA (mem_closedBall_of_coord fun k => (hx k).le))
        hratioA
    have hconst := const_bound (A := A) (Kb := Kb) (Cν := Cν) d hp0 hl0 hρ0 (hρA j hj')
      (Real.exp_pos A₀).le hKb0 hmass
    calc ENNReal.ofReal p⁻¹ * ∫⁻ X, (Ev j S).indicator 1 X *
          ∫⁻ z in supCube c (ρ j), ENNReal.ofReal ((F (cfgOf X) -
            F (cfgOf (Function.update X i z))) ^ 2) ∂tagLawS σ s bds β i X ∂P
        ≤ ENNReal.ofReal p⁻¹ * (4 * (ENNReal.ofReal Cν * σ (supCube c (ρ j))) *
            (ENNReal.ofReal (Kb * ρ j ^ 2) * ∫⁻ X, (Ev j S).indicator (GS S) X ∂P)) := by
          gcongr
      _ = (ENNReal.ofReal p⁻¹ * (4 * (ENNReal.ofReal Cν * σ (supCube c (ρ j))) *
            ENNReal.ofReal (Kb * ρ j ^ 2))) * ∫⁻ X, (Ev j S).indicator (GS S) X ∂P := by ring
      _ ≤ Cterm * ∫⁻ X, (Ev j S).indicator (GS S) X ∂P := by
          gcongr
  -- one tag
  have hi : ∀ i : Fin N, ∫⁻ X, {X : Fin N → OneParticle d |
      WSLocalBounds s J M₁ Cr i (cfgOf X)}.indicator
        (fun X => gridLow σ s bds β F i X (J + D) κc κc') X ∂P ≤
      ∑ j ∈ Finset.range (M₁ + 1), ∑ S ∈ fam i,
        Cterm * ∫⁻ X, (Ev j S).indicator (GS S) X ∂P := by
    intro i
    refine (tag_bound_gen hS hFcont i (measurableSet_wsLB s J M₁ Cr i)
      (fun X y => wsLB_update s J M₁ Cr i X y)
      (measurableSet_dyadicCell d (J + D) κc) (measurableSet_dyadicCell d (J + D) κc')
      (ENNReal.ofReal p⁻¹) (Finset.range (M₁ + 1)) (fam i) Ev hEvm (fun j => supCube c (ρ j))
      (fun j => measurableSet_supCube c (ρ j)) (fun j z hz => supCube_mono c ?_ (hC'Q0 z hz))
      ?_).trans ?_
    · have : (1 : ℝ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
      simp only [hρ]
      exact mul_le_mul_of_nonneg_right (by linarith only [this]) hl0.le
    · intro X hX hXi
      have hX' : WSLocalBounds s J M₁ Cr i (cfgOf X) := hX
      have hcount : (Finset.univ.filter fun k => k ≠ i ∧
          X k ∈ supCube c (2 * 3 ^ (M₁ + 1) * l)).card ≤ M₁ := by
        refine le_trans (Finset.card_le_card fun k hk => ?_) (hX'.1 c)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        refine ⟨hk.1, ?_⟩
        rw [pos_cfgOf]
        refine lt_of_le_of_lt ?_ hD₀l
        have := norm_le_coord' (x := X k - c) (r := 2 * 3 ^ (M₁ + 1) * l)
          fun k' => by simpa only [PiLp.sub_apply] using (hk.2 k').le
        calc ‖X k - c‖ ≤ d * (2 * 3 ^ (M₁ + 1) * l) := this
          _ = D₀ * l := by rw [hD₀]; push_cast; ring
      have hrow : ∀ y : OneParticle d, (N : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase i,
          (max ‖y - X k‖ h) ^ (-s) ≤ Cr := fun y => by
        have := hX'.2 y
        simpa only [pos_cfgOf] using this
      exact select i X c hl0 h Cr s M₁ (hCQ0 _ hXi) hcount hrow
    · exact Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun S hS' => hterm i j hj S hS'
  -- the RHS
  have hGSm : ∀ S, Measurable (GS S) := fun S => ENNReal.measurable_ofReal.comp
    (Finset.measurable_sum _ fun k _ => (continuous_labelGradSq hFs k).measurable)
  have hlev : ∀ j < M₁ + 1, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card ≤ M₁ + 1),
      ∫⁻ X, (Ev j S).indicator (GS S) X ∂P ≤ ∫⁻ X, locEnergy F (J + D) A κc X ∂P := by
    intro j hj
    rw [← lintegral_finsetSum _ fun S _ => (hGSm S).indicator (hEvm j S)]
    refine lintegral_mono fun X => ?_
    refine (sum_ev_le X c (hl0.le.trans (hρl j)) h Cr s _
      (fun k X => labelGradSq F k (cfgOf X)) fun k X => labelGradSq_nonneg F k _).trans ?_
    unfold locEnergy
    refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun k _ => ?_)
    refine mul_le_mul_of_nonneg_right ?_ (labelGradSq_nonneg F k _)
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (fun c' => (h1 c').trans_le (hρA j hj)) h2
    · norm_num
    · exact le_rfl
  -- assembly of the sums
  calc ∑ i : Fin N, ∫⁻ X, {X : Fin N → OneParticle d |
        WSLocalBounds s J M₁ Cr i (cfgOf X)}.indicator
          (fun X => gridLow σ s bds β F i X (J + D) κc κc') X ∂P
      ≤ ∑ i : Fin N, ∑ j ∈ Finset.range (M₁ + 1), ∑ S ∈ fam i,
          Cterm * ∫⁻ X, (Ev j S).indicator (GS S) X ∂P := Finset.sum_le_sum fun i _ => hi i
    _ ≤ Cterm * (((M₁ + 1 : ℕ) : ℝ≥0∞) * (((M₁ + 1 : ℕ) : ℝ≥0∞) *
          ∫⁻ X, locEnergy F (J + D) A κc X ∂P)) :=
        sum_assemble M₁ Cterm _ (fun j S => ∫⁻ X, (Ev j S).indicator (GS S) X ∂P)
          fun j hj => hlev j (Finset.mem_range.1 hj)
    _ = ENNReal.ofReal (Cpre * ((M₁ : ℝ) + 1) ^ 2 * l ^ 2) *
          ∫⁻ X, locEnergy F (J + D) A κc X ∂P := by
        rw [hCterm, ← ENNReal.ofReal_natCast, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        push_cast
        ring

end RieszPoincare.Providers.WSMobile
