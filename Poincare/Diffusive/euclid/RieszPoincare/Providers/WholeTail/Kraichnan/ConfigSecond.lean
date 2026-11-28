import RieszPoincare.Providers.WholeTail.Kraichnan.PairBound
import RieszPoincare.Providers.EuclidIBP.SecondOrder

/-!
# `∑_w D_w² U` and `∑_w D_w div D_w` at a non-collision configuration

For the envelope fields `w = envField n ξ (envH n a) k m c` and the Gibbs energy
`U = ∑_i V(x_i) + (κ s)∑_{i<j}|x_i−x_j|^{-s}` (`κ = coupling/(N s)`), at every configuration off
the collision set:

  `∑_w D_w² U = ∑_i c_M (h²ΔV + h∇h·∇V)(x_i) + κ ∑_{i<j} pairWM(x_i, x_j)`   (`wSum_dDdD_energy`),
  `∑_w D_w div D_w ≥ 0`                                                     (`wSum_div_nonneg`),

with the `k`-integrability (`WInt`) of both per-field integrands.
-/

open MeasureTheory Set Filter Topology
open RieszPoincare.EuclidIBP
open scoped RealInnerProductSpace

namespace RieszPoincare.WholeTail.Kraichnan

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- Second directional derivative of a function locally equal to a finite linear combination of
`C²`-at-`X` functions. -/
lemma dD_dD_sum_local {ι : Type*} (s : Finset ι) (κ : ι → ℝ)
    {F : ParticleConfig (n + 1) N → ℝ} (Fl : ι → ParticleConfig (n + 1) N → ℝ)
    {Y : ParticleConfig (n + 1) N → ParticleConfig (n + 1) N} (hY : Differentiable ℝ Y)
    {X : ParticleConfig (n + 1) N} (hF : F =ᶠ[𝓝 X] fun Z => ∑ l ∈ s, κ l * Fl l Z)
    (hFl : ∀ l ∈ s, ContDiffAt ℝ 2 (Fl l) X) :
    dD (dD F Y) Y X = ∑ l ∈ s, κ l * dD (dD (Fl l) Y) Y X := by
  have hev : ∀ᶠ Z in 𝓝 X, (F =ᶠ[𝓝 Z] fun Z => ∑ l ∈ s, κ l * Fl l Z) ∧
      ∀ l ∈ s, DifferentiableAt ℝ (Fl l) Z := by
    refine hF.eventuallyEq_nhds.and ?_
    rw [eventually_all_finset]
    intro l hl
    exact ((hFl l hl).eventually (by simp)).mono fun Z hZ => hZ.differentiableAt two_ne_zero
  have hloc : dD F Y =ᶠ[𝓝 X] fun Z => ∑ l ∈ s, κ l * dD (Fl l) Y Z := by
    filter_upwards [hev] with Z ⟨hFZ, hdZ⟩
    have hs : HasFDerivAt (fun Z => ∑ l ∈ s, κ l * Fl l Z)
        (∑ l ∈ s, κ l • fderiv ℝ (Fl l) Z) Z :=
      HasFDerivAt.fun_sum fun l hl => ((hdZ l hl).hasFDerivAt.const_mul (κ l))
    unfold dD
    rw [hFZ.fderiv_eq, hs.fderiv]
    simp [ContinuousLinearMap.sum_apply, smul_eq_mul]
  have hdiff : ∀ l ∈ s, DifferentiableAt ℝ (dD (Fl l) Y) X := fun l hl =>
    (((hFl l hl).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (hY X)
  have hs : HasFDerivAt (fun Z => ∑ l ∈ s, κ l * dD (Fl l) Y Z)
      (∑ l ∈ s, κ l • fderiv ℝ (dD (Fl l) Y) X) X :=
    HasFDerivAt.fun_sum fun l hl => (hdiff l hl).hasFDerivAt.const_mul (κ l)
  show fderiv ℝ (dD F Y) X (Y X) = _
  rw [hloc.fderiv_eq, hs.fderiv]
  simp [ContinuousLinearMap.sum_apply, smul_eq_mul, dD]

/-- The pair function `X ↦ 1_{i<j}|x_i − x_j|^{-s}`. -/
noncomputable def pairFn (s : ℝ) (i j : Fin N) (X : ParticleConfig (n + 1) N) : ℝ :=
  if i < j then ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s) else 0

lemma gibbsEnergy_eq (V : OneParticle (n + 1) → ℝ) {s : ℝ} (hs : s ≠ 0) (coupling : ℝ) :
    gibbsEnergy (n + 1) N V s coupling = fun X => ∑ l : Option (Fin N × Fin N),
      (Option.elim l 1 fun _ => coupling / N / s) *
        Option.elim l (∑ i, V (ParticlePosition X i)) fun p => pairFn s p.1 p.2 X := by
  funext X
  rw [Fintype.sum_option]
  simp only [Option.elim, one_mul, gibbsEnergy, PairInteraction, RieszKernel, if_true, pairFn]
  congr 1
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · field_simp
  · simp

lemma contDiffAt_pairFn {s : ℝ} (i j : Fin N) {X : ParticleConfig (n + 1) N}
    (hX : X ∉ CollisionSet (n + 1) N) : ContDiffAt ℝ 2 (pairFn s i j) X := by
  unfold pairFn
  by_cases hij : i < j
  · simp only [hij, if_true]
    have hz : ParticlePosition X i - ParticlePosition X j ≠ 0 := fun h0 =>
      hX ⟨i, j, hij, sub_eq_zero.mp h0⟩
    have hL : ContDiffAt ℝ 2 (fun Z : ParticleConfig (n + 1) N => diffCLM n N i j Z) X :=
      (diffCLM n N i j).contDiff.contDiffAt
    exact ((contDiffAt_norm ℝ hz).comp X hL).rpow_const_of_ne (norm_ne_zero_iff.mpr hz)
  · simp only [hij, if_false]; exact contDiffAt_const

lemma contDiff_sumV {V : OneParticle (n + 1) → ℝ} (hV : ContDiff ℝ 2 V) :
    ContDiff ℝ 2 (fun X : ParticleConfig (n + 1) N => ∑ i, V (ParticlePosition X i)) :=
  ContDiff.sum fun i _ => hV.comp (posCLM (n + 1) N i).contDiff

/-- Off collisions: `D_w²U = D_w²∑V + κ ∑_{(i,j)} D_w² pairFn_{ij}`. -/
lemma dD_dD_energy {V : OneParticle (n + 1) → ℝ} (hV : ContDiff ℝ 2 V) {s : ℝ} (hs : s ≠ 0)
    (coupling : ℝ) {Y : ParticleConfig (n + 1) N → ParticleConfig (n + 1) N}
    (hY : Differentiable ℝ Y) {X : ParticleConfig (n + 1) N} (hX : X ∉ CollisionSet (n + 1) N) :
    dD (dD (gibbsEnergy (n + 1) N V s coupling) Y) Y X =
      dD (dD (fun X => ∑ i, V (ParticlePosition X i)) Y) Y X +
        coupling / N / s * ∑ i, ∑ j, dD (dD (pairFn s i j) Y) Y X := by
  rw [gibbsEnergy_eq V hs coupling]
  rw [dD_dD_sum_local Finset.univ _ _ hY (Eventually.of_forall fun Z => rfl) fun l _ => ?_]
  · rw [Fintype.sum_option]
    simp only [Option.elim, one_mul]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  · cases l with
    | none => exact (contDiff_sumV hV).contDiffAt
    | some p => exact contDiffAt_pairFn p.1 p.2 hX

/-- Per field: `D_w² pairFn_{ij}` in closed form (for `i < j`, off collisions). -/
lemma dD_dD_pairFn {s : ℝ} {v : (E n) → E n} (hv : Differentiable ℝ v) {i j : Fin N}
    (hij : i < j) {X : ParticleConfig (n + 1) N} (hX : X ∉ CollisionSet (n + 1) N) :
    dD (dD (pairFn s i j) (commonField v)) (commonField v) X =
      dD (dD (fun Y => (fun y : E n => ‖y‖ ^ (-s)) (ParticlePosition Y i - ParticlePosition Y j))
        (commonField v)) (commonField v) X := by
  have : pairFn (n := n) (N := N) s i j =
      fun Y => (fun y : E n => ‖y‖ ^ (-s)) (ParticlePosition Y i - ParticlePosition Y j) := by
    funext Y; simp [pairFn, hij]
  rw [this]

lemma contDiffAt_rpow_norm {s : ℝ} {z : E n} (hz : z ≠ 0) :
    ContDiffAt ℝ 2 (fun y : E n => ‖y‖ ^ (-s)) z :=
  (contDiffAt_norm ℝ hz).rpow_const_of_ne (norm_ne_zero_iff.mpr hz)

/-- `WInt` and value of the per-field pair term. -/
lemma wSum_pairFn (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (M a : ℝ) {s : ℝ}
    (i j : Fin N) {X : ParticleConfig (n + 1) N} (hX : X ∉ CollisionSet (n + 1) N) :
    WInt n M (fun k m c => dD (dD (pairFn s i j) (commonField (envField n ξ (envH n a) k m c)))
        (commonField (envField n ξ (envH n a) k m c)) X) ∧
    wSum n M (fun k m c => dD (dD (pairFn s i j) (commonField (envField n ξ (envH n a) k m c)))
        (commonField (envField n ξ (envH n a) k m c)) X) =
      if i < j then pairWM n ξ s M a (ParticlePosition X i) (ParticlePosition X j) else 0 := by
  have hh : ContDiff ℝ 2 (envH n a) := (contDiff_envH a).of_le (by norm_cast)
  have hdiff : ∀ k m c, Differentiable ℝ (envField n ξ (envH n a) k m c) := fun k m c =>
    (contDiff_envField hh k m c).differentiable two_ne_zero
  by_cases hij : i < j
  · simp only [hij, if_true]
    have hz : ParticlePosition X i - ParticlePosition X j ≠ 0 := fun h0 =>
      hX ⟨i, j, hij, sub_eq_zero.mp h0⟩
    have hG := contDiffAt_rpow_norm (s := s) hz
    have e := fun k m c => (dD_dD_pairFn (s := s) (hdiff k m c) hij hX).trans
      (dD_dD_pair (hdiff k m c) i j hG)
    set x := ParticlePosition X i
    set y := ParticlePosition X j
    have hdh : Differentiable ℝ (envH n a) := hh.differentiable two_ne_zero
    have i1 := (wSum_hess_incr hn hξ0 hξ2 M (envH n a) x y
      (fderiv ℝ (fderiv ℝ fun y : E n => ‖y‖ ^ (-s)) (x - y))).1
    have ix := wInt_accel hξ0.le M (hdh x) (envH_pos a x).ne'
      (gradient (fun y : E n => ‖y‖ ^ (-s)) (x - y))
    have iy := wInt_accel hξ0.le M (hdh y) (envH_pos a y).ne'
      (gradient (fun y : E n => ‖y‖ ^ (-s)) (x - y))
    refine ⟨(i1.add (ix.add (iy.const_mul (-1)))).congr fun k m c => ?_, ?_⟩
    · rw [e k m c, ← inner_gradient_eq_fderiv (fun y : E n => ‖y‖ ^ (-s)), inner_sub_right,
        real_inner_comm (gradient (fun y : E n => ‖y‖ ^ (-s)) (x - y))
          (fderiv ℝ (envField n ξ (envH n a) k m c) x _),
        real_inner_comm (gradient (fun y : E n => ‖y‖ ^ (-s)) (x - y))
          (fderiv ℝ (envField n ξ (envH n a) k m c) y _)]
      ring
    · rw [wSum_congr fun k m c => dD_dD_pairFn (s := s) (hdiff k m c) hij hX,
        wSum_config_pair hn hξ0 hξ2 M hh (envH_pos a) i j hG]
      rfl
  · simp only [hij, if_false]
    have h0 : ∀ k m c, dD (dD (pairFn (n := n) s i j)
        (commonField (envField n ξ (envH n a) k m c)))
        (commonField (envField n ξ (envH n a) k m c)) X = 0 := by
      intro k m c
      have : pairFn (n := n) (N := N) s i j = fun _ => 0 := by funext Y; simp [pairFn, hij]
      have h00 : dD (fun _ : ParticleConfig (n + 1) N => (0 : ℝ))
          (commonField (envField n ξ (envH n a) k m c)) = fun _ => 0 := by
        funext Z; simp [dD]
      rw [this, h00]; simp [dD]
    refine ⟨?_, ?_⟩
    · unfold WInt; simp [h0]
    · unfold wSum; simp [h0]

/-- `WInt` of the well term. -/
lemma wInt_well {ξ : ℝ} (hξ0 : 0 < ξ) (M a : ℝ) {V : OneParticle (n + 1) → ℝ}
    (hV : ContDiff ℝ 2 V) (X : ParticleConfig (n + 1) N) :
    WInt n M (fun k m c => dD (dD (fun X => ∑ i, V (ParticlePosition X i))
      (commonField (envField n ξ (envH n a) k m c)))
      (commonField (envField n ξ (envH n a) k m c)) X) := by
  have hh : ContDiff ℝ 2 (envH n a) := (contDiff_envH a).of_le (by norm_cast)
  have hdiff : ∀ k m c, Differentiable ℝ (envField n ξ (envH n a) k m c) := fun k m c =>
    (contDiff_envField hh k m c).differentiable two_ne_zero
  have hdh : Differentiable ℝ (envH n a) := hh.differentiable two_ne_zero
  exact (WInt.finsetSum Finset.univ fun i _ =>
    (wSum_well_point hξ0.le M (hdh _) (envH_pos a _).ne' V).1).congr
    fun k m c => (dD_dD_sum_comp hV (hdiff k m c) X).symm

/-- **`∑_w D_w² U` off collisions**, with integrability. -/
theorem wSum_dDdD_energy (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (M a : ℝ)
    {V : OneParticle (n + 1) → ℝ} (hV : ContDiff ℝ 2 V) {s : ℝ} (hs : s ≠ 0) (coupling : ℝ)
    {X : ParticleConfig (n + 1) N} (hX : X ∉ CollisionSet (n + 1) N) :
    WInt n M (fun k m c => dD (dD (gibbsEnergy (n + 1) N V s coupling)
      (commonField (envField n ξ (envH n a) k m c)))
      (commonField (envField n ξ (envH n a) k m c)) X) ∧
    wSum n M (fun k m c => dD (dD (gibbsEnergy (n + 1) N V s coupling)
      (commonField (envField n ξ (envH n a) k m c)))
      (commonField (envField n ξ (envH n a) k m c)) X) =
      ∑ i, cM n ξ M * (envH n a (ParticlePosition X i) ^ 2 *
          ∑ j, fderiv ℝ (fderiv ℝ V) (ParticlePosition X i) (EuclideanSpace.single j 1)
            (EuclideanSpace.single j 1) +
        envH n a (ParticlePosition X i) * fderiv ℝ (envH n a) (ParticlePosition X i)
          (gradient V (ParticlePosition X i))) +
      coupling / N / s * ∑ i, ∑ j,
        (if i < j then pairWM n ξ s M a (ParticlePosition X i) (ParticlePosition X j) else 0) := by
  have hh : ContDiff ℝ 2 (envH n a) := (contDiff_envH a).of_le (by norm_cast)
  have hdiff : ∀ k m c, Differentiable ℝ (commonField (N := N) (envField n ξ (envH n a) k m c)) :=
    fun k m c => (contDiff_commonField ((contDiff_envField hh k m c).of_le one_le_two)).differentiable
      one_ne_zero
  have e := fun k m c => dD_dD_energy (N := N) hV hs coupling (hdiff k m c) hX
  have iW := wInt_well (N := N) hξ0 M a hV X
  have iP : ∀ i j, WInt n M (fun k m c => dD (dD (pairFn s i j)
      (commonField (envField n ξ (envH n a) k m c)))
      (commonField (envField n ξ (envH n a) k m c)) X) :=
    fun i j => (wSum_pairFn hn hξ0 hξ2 M a i j hX).1
  have iPP : WInt n M (fun k m c => ∑ i, ∑ j, dD (dD (pairFn s i j)
      (commonField (envField n ξ (envH n a) k m c)))
      (commonField (envField n ξ (envH n a) k m c)) X) :=
    WInt.finsetSum _ fun i _ => WInt.finsetSum _ fun j _ => iP i j
  refine ⟨(iW.add (iPP.const_mul (coupling / N / s))).congr fun k m c => (e k m c).symm, ?_⟩
  rw [wSum_congr e, wSum_add iW (iPP.const_mul _), ← wSum_const_mul,
    wSum_finsetSum _ fun i _ => WInt.finsetSum _ fun j _ => iP i j]
  simp_rw [wSum_finsetSum _ fun j _ => iP _ j, fun i j => (wSum_pairFn (s := s) hn hξ0 hξ2 M a
    (N := N) i j hX).2]
  rw [wSum_config_well hξ0.le M hh (envH_pos a) hV X]

/-- `WInt` and nonnegativity of `∑_w D_w div D_w` for the envelope `e^{aR/2}`, `a ≥ 0`. -/
theorem wSum_div_nonneg {ξ : ℝ} (hξ0 : 0 < ξ) (M : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (X : ParticleConfig (n + 1) N) :
    WInt n M (fun k m c => dD (cdiv (commonField (N := N) (envField n ξ (envH n a) k m c)))
        (commonField (envField n ξ (envH n a) k m c)) X) ∧
    0 ≤ wSum n M (fun k m c => dD (cdiv (commonField (N := N) (envField n ξ (envH n a) k m c)))
        (commonField (envField n ξ (envH n a) k m c)) X) := by
  have hh : ContDiff ℝ 2 (envH n a) := (contDiff_envH a).of_le (by norm_cast)
  refine ⟨?_, ?_⟩
  · refine (WInt.finsetSum Finset.univ fun i _ =>
      ((wInt_bilin hξ0.le M (envH n a) (ParticlePosition X i) fun p q =>
        fderiv ℝ (fderiv ℝ (envH n a)) (ParticlePosition X i) (EuclideanSpace.single p 1)
          (EuclideanSpace.single q 1)).const_mul (envH n a (ParticlePosition X i))⁻¹)).congr
      fun k m c => ?_
    rw [dD_cdiv_commonField hh]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← h_mul_fderiv_odiv hh]
    field_simp [(envH_pos a (ParticlePosition X i)).ne']
  · rw [wSum_config_div hξ0.le M hh (envH_pos a) X]
    refine Finset.sum_nonneg fun i _ => ?_
    have := cM_nonneg (n := n) ξ M
    have := (envH_pos a (ParticlePosition X i)).le
    have := laplacian_envH_nonneg (n := n) ha (ParticlePosition X i)
    positivity

end RieszPoincare.WholeTail.Kraichnan
