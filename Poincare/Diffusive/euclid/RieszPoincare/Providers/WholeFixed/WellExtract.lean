import RieszPoincare.Providers.EuclidMacro.WellBounds
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false

/-!
# Well extraction (existence half of `pr:macroeu#well-extraction`, source L2523–L2525)

Smooth wells with `V(0) = 0`, `D²V ≤ ΛI` and `x·∇V(x) ≥ λ|x|² − C₀` are pointwise bounded
(`eq:wellbounds`: `−A₁ ≤ V(x) ≤ G|x| + Λ|x|²/2`) and locally equi-Lipschitz
(`|∇V(x)| ≤ L⟨x⟩`), hence equicontinuous; by the Arzelà–Ascoli theorem (Mathlib,
`ArzelaAscoli.isCompact_closure_of_isClosedEmbedding` on `X →ᵤ[compacts] ℝ`, whose uniformity
is countably generated) a subsequence converges locally uniformly.
-/

open Filter Topology Set
open scoped RealInnerProductSpace ContDiff Uniformity UniformConvergence

namespace RieszPoincare.Providers.WholeFixed

open RieszPoincare.EuclidMacro RieszPoincare.WholeTail

variable {d : ℕ}

/-- **Arzelà–Ascoli on `ℝ^d`**: a pointwise bounded equicontinuous sequence of real functions
has a locally uniformly convergent subsequence. -/
theorem exists_subseq_tendstoLocallyUniformly (F : ℕ → OneParticle d → ℝ)
    (hbd : ∀ x, ∃ C : ℝ, ∀ k, |F k x| ≤ C) (heq : Equicontinuous F) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ V : OneParticle d → ℝ,
      TendstoLocallyUniformly (fun k => F (φ k)) V atTop := by
  classical
  let 𝔖 : Set (Set (OneParticle d)) := {K | IsCompact K}
  have : IsCountablyGenerated (𝓤 (OneParticle d →ᵤ[𝔖] ℝ)) :=
    UniformOnFun.isCountablyGenerated_uniformity 𝔖 (t := fun n : ℕ => Metric.closedBall 0 n)
      (fun n => isCompact_closedBall _ _)
      (fun m n h => Metric.closedBall_subset_closedBall (by exact_mod_cast h))
      (fun K hK => by
        obtain ⟨r, hr⟩ := (IsCompact.isBounded hK).subset_closedBall 0
        exact ⟨⌈r⌉₊, hr.trans (Metric.closedBall_subset_closedBall (Nat.le_ceil r))⟩)
  let G : ℕ → (OneParticle d →ᵤ[𝔖] ℝ) := fun k => UniformOnFun.ofFun 𝔖 (F k)
  have hcpt : IsCompact (closure (Set.range G)) := by
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (F := UniformOnFun.toFun 𝔖)
      (fun K hK => hK) IsClosedEmbedding.id ?_ ?_
    · intro K _
      have h1 : Equicontinuous ((↑) : Set.range F → OneParticle d → ℝ) :=
        equicontinuous_iff_range.1 heq
      exact h1.equicontinuousOn K
    · intro K _ x _
      obtain ⟨C, hC⟩ := hbd x
      refine ⟨Set.Icc (-C) C, isCompact_Icc, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact abs_le.1 (hC k)
  obtain ⟨a, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (x := G) (fun n => subset_closure ⟨n, rfl⟩)
  refine ⟨φ, hφ, UniformOnFun.toFun 𝔖 a, ?_⟩
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  exact (UniformOnFun.tendsto_iff_tendstoUniformlyOn.1 hlim) K hK

lemma bracket_le_one_add_norm (x : OneParticle d) : bracket x ≤ 1 + ‖x‖ := by
  unfold bracket
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [norm_nonneg x]

lemma norm_fderiv_eq_norm_gradient (V : OneParticle d → ℝ) (x : OneParticle d) :
    ‖fderiv ℝ V x‖ = ‖gradient V x‖ := by
  simp [gradient]

/-- Smooth centred wells with the common bounds are equicontinuous. -/
theorem wells_equicontinuous {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam) (hC₀ : 0 ≤ C₀)
    (Vs : ℕ → OneParticle d → ℝ) (hVs : ∀ k, ContDiff ℝ ∞ (Vs k))
    (hH : ∀ k x u, fderiv ℝ (fderiv ℝ (Vs k)) x u u ≤ Lam * ‖u‖ ^ 2)
    (hrad : ∀ k x, lam * ‖x‖ ^ 2 - C₀ ≤ ⟪x, gradient (Vs k) x⟫) (h0 : ∀ k, Vs k 0 = 0) :
    Equicontinuous Vs := by
  intro x₀
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  set L := wellGradConst lam Lam C₀
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  set Lb := L * (‖x₀‖ + 2) + 1
  have hLb : 0 < Lb := by positivity
  refine ⟨min 1 (ε / Lb), lt_min one_pos (div_pos hε hLb), fun x hx k => ?_⟩
  have hx1 : dist x x₀ < 1 := hx.trans_le (min_le_left _ _)
  have hx2 : dist x x₀ < ε / Lb := hx.trans_le (min_le_right _ _)
  have hmem : ∀ y ∈ Metric.ball x₀ 1, ‖fderiv ℝ (Vs k) y‖ ≤ Lb := by
    intro y hy
    rw [norm_fderiv_eq_norm_gradient]
    have h1 := norm_gradient_le (hVs k) hlam hLam hC₀ (hH k) (hrad k) (h0 k) y
    have h2 : bracket y ≤ ‖x₀‖ + 2 := by
      have := bracket_le_one_add_norm y
      have : ‖y‖ ≤ ‖x₀‖ + 1 := by
        have h := norm_le_norm_add_norm_sub' y x₀
        rw [Metric.mem_ball, dist_eq_norm] at hy
        linarith
      linarith
    calc ‖gradient (Vs k) y‖ ≤ L * bracket y := h1
      _ ≤ L * (‖x₀‖ + 2) := mul_le_mul_of_nonneg_left h2 hL
      _ ≤ Lb := by simp [Lb]
  have hmv := (convex_ball x₀ 1).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => ((hVs k).differentiable (by simp)).differentiableAt) hmem
    (Metric.mem_ball_self one_pos) (Metric.mem_ball.2 hx1)
  rw [dist_comm, dist_eq_norm]
  rw [dist_eq_norm] at hx2
  calc ‖Vs k x - Vs k x₀‖ ≤ Lb * ‖x - x₀‖ := hmv
    _ < Lb * (ε / Lb) := mul_lt_mul_of_pos_left hx2 hLb
    _ = ε := by field_simp

/-- Smooth centred wells with the common bounds are pointwise bounded. -/
theorem wells_pointwise_bounded {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam)
    (hC₀ : 0 ≤ C₀)
    (Vs : ℕ → OneParticle d → ℝ) (hVs : ∀ k, ContDiff ℝ ∞ (Vs k))
    (hH : ∀ k x u, fderiv ℝ (fderiv ℝ (Vs k)) x u u ≤ Lam * ‖u‖ ^ 2)
    (hrad : ∀ k x, lam * ‖x‖ ^ 2 - C₀ ≤ ⟪x, gradient (Vs k) x⟫) (h0 : ∀ k, Vs k 0 = 0)
    (x : OneParticle d) : ∃ C : ℝ, ∀ k, |Vs k x| ≤ C := by
  refine ⟨wellA1 lam Lam C₀ + (Real.sqrt (2 * Lam * wellA1 lam Lam C₀) * ‖x‖ +
    Lam / 2 * ‖x‖ ^ 2), fun k => ?_⟩
  have hlo := neg_wellA1_le (hVs k) hlam hLam.le hC₀ (hH k) (hrad k) (h0 k) x
  have hup := le_quadratic (hVs k) hlam hLam hC₀ (hH k) (hrad k) (h0 k) x
  have hA : 0 ≤ wellA1 lam Lam C₀ := by unfold wellA1; positivity
  have hB : 0 ≤ Real.sqrt (2 * Lam * wellA1 lam Lam C₀) * ‖x‖ + Lam / 2 * ‖x‖ ^ 2 := by
    positivity
  rw [abs_le]; constructor <;> linarith

/-- **Well extraction** (existence half of `pr:macroeu#well-extraction`, L2523–L2525): smooth
centred wells with the common bounds of `th:whole` have a locally uniformly convergent
subsequence. -/
theorem wells_subseq {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam) (hC₀ : 0 ≤ C₀)
    (Vs : ℕ → OneParticle d → ℝ) (hVs : ∀ k, ContDiff ℝ ∞ (Vs k))
    (hH : ∀ k x u, fderiv ℝ (fderiv ℝ (Vs k)) x u u ≤ Lam * ‖u‖ ^ 2)
    (hrad : ∀ k x, lam * ‖x‖ ^ 2 - C₀ ≤ ⟪x, gradient (Vs k) x⟫) (h0 : ∀ k, Vs k 0 = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ V : OneParticle d → ℝ,
      TendstoLocallyUniformly (fun k => Vs (φ k)) V atTop :=
  exists_subseq_tendstoLocallyUniformly Vs
    (wells_pointwise_bounded hlam hLam hC₀ Vs hVs hH hrad h0)
    (wells_equicontinuous hlam hLam hC₀ Vs hVs hH hrad h0)

end RieszPoincare.Providers.WholeFixed
