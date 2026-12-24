module

public import Mathlib
public import UniformLSI.Lib.Sparse.Defs
public import UniformLSI.Lib.Mobile.IBP

/-!
# Coordinate substitutions and two-label fibres

`subst c σ u` fills the labels `k` with `σ k = some l` by `u l` and keeps `c k` otherwise.  The
two-label fibre `pairUpd X i j` is such a substitution.  We record smoothness and the gradient of
compositions with substitutions, the fibre Fubini identity, and measurability of derivatives
depending measurably on a parameter.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Sparse

open UniformLSI UniformLSI.Lib.Calculus UniformLSI.Lib.Mobile UniformLSI.Lib.GroundState
  UniformLSI.Lib.ReplGap

noncomputable section

variable {d m n : ℕ}

/-! ### Substitutions -/

/-- Fill the labels `k` with `σ k = some l` by `u l`; keep `c k` otherwise. -/
def subst (c : Config d n) (σ : Fin n → Option (Fin m)) (u : Config d m) : Config d n :=
  fun k => (σ k).elim (c k) u

/-- The linear part of the cover lift of `subst`. -/
def substLin (σ : Fin n → Option (Fin m)) : Cover d m →L[ℝ] Cover d n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 fun kp : Fin n × Fin d =>
        (σ kp.1).elim 0 (fun l => y (l, kp.2))
      map_add' := fun y y' => by
        ext kp
        rcases h : σ kp.1 with _ | l <;> simp [h]
      map_smul' := fun a y => by
        ext kp
        rcases h : σ kp.1 with _ | l <;> simp [h] }

/-- The constant part of the cover lift of `subst`. -/
def substBase (c : Config d n) (σ : Fin n → Option (Fin m)) : Cover d n :=
  WithLp.toLp 2 fun kp : Fin n × Fin d => (σ kp.1).elim (coverRep c kp) (fun _ => 0)

theorem substLin_apply (σ : Fin n → Option (Fin m)) (y : Cover d m) (kp : Fin n × Fin d) :
    substLin (d := d) σ y kp = (σ kp.1).elim 0 (fun l => y (l, kp.2)) := rfl

theorem coverProj_substLift (c : Config d n) (σ : Fin n → Option (Fin m)) (y : Cover d m) :
    coverProj (substBase c σ + substLin σ y) = subst c σ (coverProj y) := by
  funext k p
  simp only [coverProj, subst, substBase, PiLp.add_apply, substLin_apply]
  rcases hk : σ k with _ | l
  · simp only [Option.elim, add_zero]
    have := congrFun (congrFun (coverProj_coverRep c) k) p
    simpa [coverProj] using this
  · simp [Option.elim]
    rfl

theorem comp_subst_coverProj (F : Config d n → ℝ) (c : Config d n) (σ : Fin n → Option (Fin m)) :
    (fun u => F (subst c σ u)) ∘ coverProj =
      (F ∘ coverProj) ∘ fun y => substBase c σ + substLin σ y := by
  funext y
  simp only [Function.comp_apply, coverProj_substLift]

theorem isSmoothTest_comp_subst {F : Config d n → ℝ} (hF : IsSmoothTest F) (c : Config d n)
    (σ : Fin n → Option (Fin m)) : IsSmoothTest fun u => F (subst c σ u) := by
  unfold IsSmoothTest at hF ⊢
  rw [comp_subst_coverProj]
  exact hF.comp (contDiff_const.add (substLin σ).contDiff)

theorem substLin_single_of_unique (σ : Fin n → Option (Fin m)) {k : Fin n} {l : Fin m}
    (hk : σ k = some l) (huniq : ∀ k', σ k' = some l → k' = k) (p : Fin d) :
    substLin σ (EuclideanSpace.single (l, p) (1 : ℝ)) = EuclideanSpace.single (k, p) 1 := by
  ext ⟨k', p'⟩
  rw [substLin_apply]
  rcases hk' : σ k' with _ | l'
  · simp only [Option.elim]
    have : k' ≠ k := fun h => by rw [h, hk] at hk'; cases hk'
    simp [this]
  · simp only [Option.elim]
    by_cases hl : l' = l
    · subst hl
      have := huniq k' hk'
      subst this
      simp [PiLp.single_apply]
    · have : k' ≠ k := fun h => by rw [h, hk] at hk'; exact hl (Option.some_injective _ hk').symm
      simp [hl, this]

theorem substLin_single_of_none (σ : Fin n → Option (Fin m)) {l : Fin m}
    (hnone : ∀ k', σ k' ≠ some l) (p : Fin d) :
    substLin σ (EuclideanSpace.single (l, p) (1 : ℝ)) = 0 := by
  ext ⟨k', p'⟩
  rw [substLin_apply]
  rcases hk' : σ k' with _ | l'
  · simp [Option.elim]
  · have hl : l' ≠ l := fun h => hnone k' (h ▸ hk')
    simp [Option.elim, hl]

theorem fderiv_comp_subst {F : Config d n → ℝ} (hF : IsSmoothTest F) (c : Config d n)
    (σ : Fin n → Option (Fin m)) (y : Cover d m) (e : Cover d m) :
    fderiv ℝ ((fun u => F (subst c σ u)) ∘ coverProj) y e =
      fderiv ℝ (F ∘ coverProj) (substBase c σ + substLin σ y) (substLin σ e) := by
  rw [comp_subst_coverProj]
  have hA : HasFDerivAt (fun y : Cover d m => substBase c σ + substLin σ y) (substLin σ) y := by
    simpa using (substLin σ).hasFDerivAt.const_add (substBase c σ)
  have hFd : DifferentiableAt ℝ (F ∘ coverProj) (substBase c σ + substLin σ y) :=
    (hF.differentiable (by simp)) _
  rw [(hFd.hasFDerivAt.comp y hA).fderiv]
  rfl

theorem gradEntry_comp_subst_of_unique {F : Config d n → ℝ} (hF : IsSmoothTest F)
    (c : Config d n) (σ : Fin n → Option (Fin m)) (u : Config d m) {k : Fin n} {l : Fin m}
    (hk : σ k = some l) (huniq : ∀ k', σ k' = some l → k' = k) (p : Fin d) :
    gradEntry (fun u => F (subst c σ u)) u (l, p) = gradEntry F (subst c σ u) (k, p) := by
  unfold gradEntry
  rw [fderiv_comp_subst hF, substLin_single_of_unique σ hk huniq,
    ← fderiv_coverRep_coverProj F _ (k, p), coverProj_substLift, coverProj_coverRep]

theorem gradEntry_comp_subst_of_none {F : Config d n → ℝ} (hF : IsSmoothTest F)
    (c : Config d n) (σ : Fin n → Option (Fin m)) (u : Config d m) {l : Fin m}
    (hnone : ∀ k', σ k' ≠ some l) (p : Fin d) :
    gradEntry (fun u => F (subst c σ u)) u (l, p) = 0 := by
  unfold gradEntry
  rw [fderiv_comp_subst hF, substLin_single_of_none σ hnone, map_zero]

theorem measurable_subst (σ : Fin n → Option (Fin m)) :
    Measurable fun p : Config d n × Config d m => subst p.1 σ p.2 := by
  refine Measurable.of_eval fun k => ?_
  rcases hk : σ k with _ | l
  · simp only [subst, hk, Option.elim]
    exact (measurable_pi_apply k).comp measurable_fst
  · simp only [subst, hk, Option.elim]
    exact (measurable_pi_apply l).comp measurable_snd

/-! ### The gradient norm on `Config d 2` -/

theorem norm_labeledGradient_sq_two {F : Config d 2 → ℝ} (hF : IsSmoothTest F) (u : Config d 2) :
    ‖labeledGradient F hF u‖ ^ 2 =
      (∑ p, gradEntry F u (0, p) ^ 2) + ∑ p, gradEntry F u (1, p) ^ 2 := by
  rw [norm_labeledGradient_sq hF, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [sq]

theorem gradEntry_eq_labeledGradient {F : Config d m → ℝ} (hF : IsSmoothTest F) (u : Config d m)
    (c : Fin m × Fin d) : gradEntry F u c = labeledGradient F hF u c := by
  unfold gradEntry labeledGradient
  rw [Poincare.gradient_apply]

/-! ### The pair substitution -/

/-- The substitution realizing `pairUpd X i j`. -/
def pairσ {N : ℕ} (i j : Fin N) : Fin N → Option (Fin 2) :=
  fun k => if k = j then some 1 else if k = i then some 0 else none

theorem pairUpd_eq_subst {N : ℕ} (X : Config d N) (i j : Fin N) (u : Config d 2) :
    pairUpd X i j u = subst X (pairσ i j) u := by
  funext k
  simp only [pairUpd, subst, pairσ, Function.update_apply]
  split_ifs <;> rfl

theorem pairUpd_apply_left {N : ℕ} (X : Config d N) {i j : Fin N} (hij : i ≠ j)
    (u : Config d 2) : pairUpd X i j u i = u 0 := by
  simp [pairUpd, hij]

theorem pairUpd_apply_right {N : ℕ} (X : Config d N) (i j : Fin N) (u : Config d 2) :
    pairUpd X i j u j = u 1 := by
  simp [pairUpd]

theorem pairUpd_apply_other {N : ℕ} (X : Config d N) {i j k : Fin N} (hki : k ≠ i) (hkj : k ≠ j)
    (u : Config d 2) : pairUpd X i j u k = X k := by
  simp [pairUpd, hki, hkj]

theorem pairUpd_pairUpd {N : ℕ} (X : Config d N) (i j : Fin N) (u u' : Config d 2) :
    pairUpd (pairUpd X i j u) i j u' = pairUpd X i j u' := by
  funext k
  simp only [pairUpd, Function.update_apply]
  split_ifs <;> rfl

theorem pairUpd_self {N : ℕ} (X : Config d N) {i j : Fin N} (hij : i ≠ j) :
    pairUpd X i j ![X i, X j] = X := by
  funext k
  simp only [pairUpd, Function.update_apply]
  split_ifs with h1 h2
  · subst h1; rfl
  · subst h2; rfl
  · rfl

theorem pairUpd_vec {N : ℕ} (X : Config d N) {i j : Fin N} (hij : i ≠ j) (u : Config d 2) :
    ![pairUpd X i j u i, pairUpd X i j u j] = u := by
  rw [pairUpd_apply_left X hij, pairUpd_apply_right]
  funext l
  fin_cases l <;> rfl

theorem measurable_pairUpd {N : ℕ} (i j : Fin N) :
    Measurable fun p : Config d N × Config d 2 => pairUpd p.1 i j p.2 := by
  have e : (fun p : Config d N × Config d 2 => pairUpd p.1 i j p.2) =
      fun p => subst p.1 (pairσ i j) p.2 := funext fun p => pairUpd_eq_subst p.1 i j p.2
  rw [e]
  exact measurable_subst _

theorem pairσ_left {N : ℕ} {i j : Fin N} (hij : i ≠ j) : pairσ i j i = some 0 := by
  simp [pairσ, hij]

theorem pairσ_right {N : ℕ} (i j : Fin N) : pairσ i j j = some 1 := by
  simp [pairσ]

theorem pairσ_uniq0 {N : ℕ} {i j : Fin N} (k : Fin N) (h : pairσ i j k = some 0) : k = i := by
  unfold pairσ at h
  split_ifs at h with h1 h2
  · exact absurd (Option.some_injective _ h) (by decide)
  · exact h2

theorem pairσ_uniq1 {N : ℕ} {i j : Fin N} (k : Fin N) (h : pairσ i j k = some 1) : k = j := by
  unfold pairσ at h
  split_ifs at h with h1 h2
  · exact h1
  · exact absurd (Option.some_injective _ h) (by decide)

theorem isSmoothTest_pairUpd {N : ℕ} {F : Config d N → ℝ} (hF : IsSmoothTest F) (X : Config d N)
    (i j : Fin N) : IsSmoothTest fun u : Config d 2 => F (pairUpd X i j u) := by
  simp_rw [pairUpd_eq_subst]
  exact isSmoothTest_comp_subst hF X _

theorem gradEntry_pairUpd_left {N : ℕ} {F : Config d N → ℝ} (hF : IsSmoothTest F)
    (X : Config d N) {i j : Fin N} (hij : i ≠ j) (u : Config d 2) (p : Fin d) :
    gradEntry (fun u : Config d 2 => F (pairUpd X i j u)) u (0, p) =
      gradEntry F (pairUpd X i j u) (i, p) := by
  simp_rw [pairUpd_eq_subst]
  exact gradEntry_comp_subst_of_unique hF X _ u (pairσ_left hij) pairσ_uniq0 p

theorem gradEntry_pairUpd_right {N : ℕ} {F : Config d N → ℝ} (hF : IsSmoothTest F)
    (X : Config d N) (i j : Fin N) (u : Config d 2) (p : Fin d) :
    gradEntry (fun u : Config d 2 => F (pairUpd X i j u)) u (1, p) =
      gradEntry F (pairUpd X i j u) (j, p) := by
  simp_rw [pairUpd_eq_subst]
  exact gradEntry_comp_subst_of_unique hF X _ u (pairσ_right i j) pairσ_uniq1 p

/-- The fibre gradient of a smooth test: `|∇_i f|² + |∇_j f|²`. -/
theorem norm_labeledGradient_pairUpd {N : ℕ} {F : Config d N → ℝ} (hF : IsSmoothTest F)
    (X : Config d N) {i j : Fin N} (hij : i ≠ j) (u : Config d 2) :
    ‖labeledGradient (fun u : Config d 2 => F (pairUpd X i j u)) (isSmoothTest_pairUpd hF X i j) u‖
        ^ 2 =
      GlobalPI.blk (labeledGradient F hF (pairUpd X i j u)) i +
        GlobalPI.blk (labeledGradient F hF (pairUpd X i j u)) j := by
  rw [norm_labeledGradient_sq_two]
  simp only [gradEntry_pairUpd_left hF X hij, gradEntry_pairUpd_right hF X i j,
    gradEntry_eq_labeledGradient hF, GlobalPI.blk]

/-! ### Fibre Fubini -/

theorem integral_fin_two {F : Config d 2 → ℝ} (hF : Integrable F (configHaar d 2)) :
    ∫ u, F u ∂configHaar d 2 = ∫ a, ∫ b, F ![a, b] ∂torusHaar d ∂torusHaar d := by
  have hmp' := (measurePreserving_finTwoArrow (torusHaar d)).symm
  have hint : Integrable (fun p : Torus d × Torus d => F (MeasurableEquiv.finTwoArrow.symm p))
      ((torusHaar d).prod (torusHaar d)) :=
    hmp'.integrable_comp_of_integrable hF
  rw [show configHaar d 2 = Measure.pi fun _ : Fin 2 => torusHaar d from rfl,
    ← hmp'.integral_comp' (g := F), integral_prod _ hint]
  rfl

theorem integral_pairUpd {N : ℕ} {i j : Fin N} (hij : i ≠ j) {F : Config d N → ℝ}
    (hF : BM F) :
    ∫ X, F X ∂configHaar d N = ∫ X, ∫ u, F (pairUpd X i j u) ∂configHaar d 2 ∂configHaar d N := by
  have _ := hij
  have hG : BM fun X : Config d N => ∫ b, F (Function.update X j b) ∂torusHaar d :=
    BM.integral_right (F := fun p : Config d N × Torus d => F (Function.update p.1 j p.2))
      (hF.comp (ReplGap.measurable_update_pair j))
  rw [ReplGap.integral_update (d := d) j hF.integrable,
    ReplGap.integral_update (d := d) i hG.integrable]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only
  have hm : Measurable fun u : Config d 2 => F (pairUpd X i j u) :=
    hF.1.comp ((measurable_pairUpd i j).comp (measurable_const.prodMk measurable_id))
  obtain ⟨C, hC⟩ := hF.2
  rw [integral_fin_two (F := fun u => F (pairUpd X i j u)) (BM.integrable ⟨hm, C, fun u => hC _⟩)]
  rfl

/-! ### Measurability of parametrized derivatives -/

theorem measurable_coverProj : Measurable (coverProj : Cover d m → Config d m) := by
  refine Measurable.of_eval fun k => Measurable.of_eval fun p => ?_
  exact (AddCircle.measurable_mk' (a := (1 : ℝ))).comp
    ((continuous_apply (k, p)).comp (PiLp.continuous_ofLp 2 _)).measurable

theorem measurable_fderiv_apply_param {α : Type*} [MeasurableSpace α] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (F : α → E → ℝ) (hF : Measurable (Function.uncurry F))
    (hd : ∀ a, Differentiable ℝ (F a)) {x : α → E} (hx : Measurable x) (e : E) :
    Measurable fun a => fderiv ℝ (F a) (x a) e := by
  set g : ℕ → α → ℝ := fun n a =>
    ((n : ℝ) + 1) * (F a (x a + ((n : ℝ) + 1)⁻¹ • e) - F a (x a)) with hg
  have hgm : ∀ n, Measurable (g n) := fun n =>
    measurable_const.mul ((hF.comp (measurable_id.prodMk (hx.add_const _))).sub
      (hF.comp (measurable_id.prodMk hx)))
  refine measurable_of_tendsto_metrizable hgm (tendsto_pi_nhds.2 fun a => ?_)
  have hder : HasDerivAt (fun t : ℝ => F a (x a + t • e)) (fderiv ℝ (F a) (x a) e) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => x a + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (x a)
    have h2 := (hd a (x a + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    simp only [zero_smul, add_zero] at h2
    exact h2
  have hsl := hder.tendsto_slope_zero
  have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · exact tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => by simp
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      positivity
  refine (hsl.comp ht).congr fun n => ?_
  simp only [Function.comp_apply, zero_add, inv_inv, smul_eq_mul, hg, zero_smul, add_zero]

theorem measurable_gradEntry_param {α : Type*} [MeasurableSpace α] (G : α → Config d m → ℝ)
    (hG : Measurable fun p : α × Config d m => G p.1 p.2) (hs : ∀ a, IsSmoothTest (G a))
    {x : α → Config d m} (hx : Measurable x) (c : Fin m × Fin d) :
    Measurable fun a => gradEntry (G a) (x a) c := by
  unfold gradEntry
  exact measurable_fderiv_apply_param (fun a y => G a (coverProj y))
    (hG.comp (measurable_fst.prodMk (measurable_coverProj.comp measurable_snd)))
    (fun a => (hs a).differentiable (by simp)) (measurable_coverRep.comp hx) _

theorem measurable_pairGradSq {N : ℕ} {v : Config d N → Config d 1 → ℝ}
    (hvm : Measurable (Function.uncurry v)) (i j : Fin N)
    (hv : ∀ X Y, IsSmoothTest fun u : Config d 2 => v (pairUpd X i j u) Y) :
    Measurable (Function.uncurry (pairGradSq v i j hv)) := by
  have e : Function.uncurry (pairGradSq v i j hv) = fun a : Config d N × Config d 1 =>
      ∑ c, gradEntry (fun u : Config d 2 => v (pairUpd a.1 i j u) a.2) ![a.1 i, a.1 j] c ^ 2 := by
    funext a
    simp only [Function.uncurry, pairGradSq]
    rw [norm_labeledGradient_sq]
    simp only [dotProduct, sq]
  rw [e]
  refine Finset.measurable_sum _ fun c _ => (Measurable.pow_const ?_ 2)
  refine measurable_gradEntry_param (fun a : Config d N × Config d 1 => fun u : Config d 2 =>
    v (pairUpd a.1 i j u) a.2) ?_ (fun a => hv a.1 a.2) ?_ c
  · exact hvm.comp (((measurable_pairUpd i j).comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd)).prodMk (measurable_snd.comp measurable_fst))
  · refine measurable_pi_iff.2 fun l => ?_
    fin_cases l
    · exact (measurable_pi_apply i).comp measurable_fst
    · exact (measurable_pi_apply j).comp measurable_fst

end

end UniformLSI.Lib.Sparse
