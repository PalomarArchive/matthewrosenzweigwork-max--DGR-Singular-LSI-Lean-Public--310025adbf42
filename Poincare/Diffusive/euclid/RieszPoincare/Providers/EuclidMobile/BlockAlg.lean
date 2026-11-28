import RieszPoincare.Providers.EuclidMobile.Interfaces
import RieszPoincare.Providers.EuclidBulkCore.Upstream.BulkCube.Main
import RieszPoincare.Providers.CubePoincare.Euclidean

/-!
# Block coordinates for the mobile block (E-22)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart). Source L2494–L2497: the labels of `S` are
moved as one configuration `y ∈ ℝ^{|S| × d}` (`ParticleConfig d |S|`), the exterior `X_{S^c}`
frozen.

* `blkIns S X y`: the labels of `S` (in increasing order, `blkEquiv S`) at the particles of `y`,
  the others at `X`;
* `pairSum_split`: `∑_{a<b} = ∑_{a<b ∈ S} + ∑_{a ∈ S, b ∉ S} + ∑_{a<b ∉ S}` (symmetric kernel);
* `theta_pairSum_blkIns`: `θ ∑_{a<b} G = H_{θ b}(y) + θ (cross + outer)` with `H` the block Riesz
  interaction of `lem:periodic-bulk-cube`;
* `blk_gradient`: `y ↦ F(X^{S←y})` is `C¹` and `|∇_y|² = ∑_{k ∈ S} |∇_k F|²`.
-/

set_option autoImplicit false

open MeasureTheory Metric
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.EuclidMobile

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.EuclidBulkCore
  RieszPoincare.Providers.TagEuclid

variable {d N : ℕ}

/-- The increasing enumeration of `S`. -/
noncomputable def blkEquiv (S : Finset (Fin N)) : Fin S.card ≃o {x // x ∈ S} :=
  S.orderIsoOfFin rfl

/-- `X^{S ← y}`: the labels of `S` at the particles of `y`, the others at `X`. -/
noncomputable def blkIns (S : Finset (Fin N)) (X : Fin N → OneParticle d)
    (y : ParticleConfig d S.card) : Fin N → OneParticle d :=
  fun k => if h : k ∈ S then ParticlePosition y ((blkEquiv S).symm ⟨k, h⟩) else X k

lemma blkIns_of_notMem {S : Finset (Fin N)} (X : Fin N → OneParticle d)
    (y : ParticleConfig d S.card) {k : Fin N} (hk : k ∉ S) : blkIns S X y k = X k := by
  simp [blkIns, hk]

lemma blkIns_equiv {S : Finset (Fin N)} (X : Fin N → OneParticle d)
    (y : ParticleConfig d S.card) (a : Fin S.card) :
    blkIns S X y (blkEquiv S a) = ParticlePosition y a := by
  simp [blkIns, (blkEquiv S a).2]

lemma blkIns_congr {S : Finset (Fin N)} {X Y : Fin N → OneParticle d}
    (hXY : ∀ k ∉ S, X k = Y k) (y : ParticleConfig d S.card) : blkIns S X y = blkIns S Y y := by
  funext k
  by_cases hk : k ∈ S
  · simp [blkIns, hk]
  · rw [blkIns_of_notMem _ _ hk, blkIns_of_notMem _ _ hk, hXY k hk]

lemma measurable_blkIns (S : Finset (Fin N)) :
    Measurable fun p : (Fin N → OneParticle d) × ParticleConfig d S.card => blkIns S p.1 p.2 := by
  refine measurable_pi_lambda _ fun k => ?_
  by_cases hk : k ∈ S
  · simp only [blkIns, hk, dite_true]
    exact (measurable_particlePosition _).comp measurable_snd
  · simp only [blkIns, hk, dite_false]
    exact (measurable_pi_apply k).comp measurable_fst

lemma sum_mem_eq_sum_equiv {M : Type*} [AddCommMonoid M] (S : Finset (Fin N)) (f : Fin N → M) :
    ∑ k ∈ S, f k = ∑ a : Fin S.card, f (blkEquiv S a) := by
  rw [← Finset.sum_coe_sort S f]
  exact (Equiv.sum_comp (blkEquiv S).toEquiv (fun x : {x // x ∈ S} => f x)).symm

/-! ### Splitting the pair sum -/

lemma pairSum_split {α : Type*} (g : α → α → ℝ) (hg : ∀ x y, g x y = g y x)
    (S : Finset (Fin N)) (Y : Fin N → α) :
    pairSum g Y = (∑ a ∈ S, ∑ b ∈ S, if a < b then g (Y a) (Y b) else 0) +
      ∑ a ∈ S, ∑ b ∈ Sᶜ, g (Y a) (Y b) +
      ∑ a ∈ Sᶜ, ∑ b ∈ Sᶜ, if a < b then g (Y a) (Y b) else 0 := by
  unfold pairSum
  set F : Fin N → Fin N → ℝ := fun a b => if a < b then g (Y a) (Y b) else 0 with hF
  show ∑ a, ∑ b, F a b = (∑ a ∈ S, ∑ b ∈ S, F a b) + ∑ a ∈ S, ∑ b ∈ Sᶜ, g (Y a) (Y b) +
    ∑ a ∈ Sᶜ, ∑ b ∈ Sᶜ, F a b
  have h1 : ∀ a, ∑ b, F a b = ∑ b ∈ S, F a b + ∑ b ∈ Sᶜ, F a b :=
    fun a => (Finset.sum_add_sum_compl S _).symm
  rw [← Finset.sum_add_sum_compl S]
  simp_rw [h1, Finset.sum_add_distrib]
  have hmix : ∑ a ∈ S, ∑ b ∈ Sᶜ, F a b + ∑ a ∈ Sᶜ, ∑ b ∈ S, F a b =
      ∑ a ∈ S, ∑ b ∈ Sᶜ, g (Y a) (Y b) := by
    rw [Finset.sum_comm (s := Sᶜ) (t := S), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hab : a ≠ b := fun h => (Finset.mem_compl.1 hb) (h ▸ ha)
    rcases lt_or_gt_of_ne hab with h | h
    · simp [hF, h, not_lt.2 h.le]
    · simp [hF, h, not_lt.2 h.le, hg (Y b) (Y a)]
  linarith [hmix]

/-! ### The block weight -/

/-- The cross field `∑_{a} ∑_{k ∉ S} G(y_a - x_k)`. -/
noncomputable def blkCross (s b : ℝ) (S : Finset (Fin N)) (X : Fin N → OneParticle d)
    (y : ParticleConfig d S.card) : ℝ :=
  ∑ a : Fin S.card, ∑ k ∈ Sᶜ, rieszG s b (ParticlePosition y a) (X k)

/-- The exterior pair sum `∑_{a<b ∉ S} G(x_a - x_b)`. -/
noncomputable def blkOuter (s b : ℝ) (S : Finset (Fin N)) (X : Fin N → OneParticle d) : ℝ :=
  ∑ a ∈ Sᶜ, ∑ k ∈ Sᶜ, if a < k then rieszG s b (X a) (X k) else 0

lemma theta_pairSum_blkIns (s b θ : ℝ) (S : Finset (Fin N)) (X : Fin N → OneParticle d)
    (y : ParticleConfig d S.card) :
    θ * pairSum (rieszG s b) (blkIns S X y) =
      BulkCube.rieszInteraction (θ * b) s y + θ * (blkCross s b S X y + blkOuter s b S X) := by
  rw [pairSum_split (rieszG s b) (rieszG_symm s b) S]
  have hin : (∑ a ∈ S, ∑ k ∈ S, if a < k then rieszG s b (blkIns S X y a) (blkIns S X y k)
      else 0) = b * ∑ a : Fin S.card, ∑ a' : Fin S.card,
        if a < a' then ‖BulkCube.particle y a - BulkCube.particle y a'‖ ^ (-s) else 0 := by
    rw [sum_mem_eq_sum_equiv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_mem_eq_sum_equiv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    have hlt : ((blkEquiv S a : Fin N) < blkEquiv S a') ↔ a < a' := by
      rw [← Subtype.coe_lt_coe.symm.trans (Iff.rfl)]
      exact (blkEquiv S).lt_iff_lt
    simp only [blkIns_equiv, hlt]
    split_ifs
    · rfl
    · simp
  have hcr : ∑ a ∈ S, ∑ k ∈ Sᶜ, rieszG s b (blkIns S X y a) (blkIns S X y k) =
      blkCross s b S X y := by
    rw [sum_mem_eq_sum_equiv]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k hk => ?_
    rw [blkIns_equiv, blkIns_of_notMem _ _ (Finset.mem_compl.1 hk)]
  have hout : (∑ a ∈ Sᶜ, ∑ k ∈ Sᶜ, if a < k then rieszG s b (blkIns S X y a) (blkIns S X y k)
      else 0) = blkOuter s b S X := by
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun k hk => ?_
    rw [blkIns_of_notMem _ _ (Finset.mem_compl.1 ha), blkIns_of_notMem _ _ (Finset.mem_compl.1 hk)]
  rw [hin, hcr, hout, BulkCube.rieszInteraction]
  ring

/-! ### The gradient in block coordinates -/

/-- The linear part of `y ↦ X^{S←y}` in configuration coordinates. -/
noncomputable def blkLin (S : Finset (Fin N)) :
    ParticleConfig d S.card →ₗ[ℝ] ParticleConfig d N where
  toFun y := WithLp.toLp 2 fun p : Fin N × Fin d =>
    if h : p.1 ∈ S then y ((blkEquiv S).symm ⟨p.1, h⟩, p.2) else 0
  map_add' y z := by
    ext p
    simp only [PiLp.add_apply, PiLp.toLp_apply]
    split_ifs <;> simp
  map_smul' r y := by
    ext p
    simp only [PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

lemma cfgOf_blkIns (S : Finset (Fin N)) (X : Fin N → OneParticle d)
    (y : ParticleConfig d S.card) :
    cfgOf (blkIns S X y) = LinearMap.toContinuousLinearMap (blkLin S) y +
      WithLp.toLp 2 (fun p : Fin N × Fin d => if p.1 ∈ S then 0 else X p.1 p.2) := by
  ext p
  simp only [cfgOf, blkIns, LinearMap.coe_toContinuousLinearMap', blkLin, LinearMap.coe_mk,
    AddHom.coe_mk, PiLp.add_apply, PiLp.toLp_apply]
  by_cases h : p.1 ∈ S
  · simp [h, ParticlePosition]
  · simp [h]

lemma blkLin_single (S : Finset (Fin N)) (a : Fin S.card) (c : Fin d) :
    blkLin S (EuclideanSpace.single (a, c) (1 : ℝ)) =
      EuclideanSpace.single (((blkEquiv S a : {x // x ∈ S}) : Fin N), c) (1 : ℝ) := by
  ext p
  simp only [blkLin, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
    PiLp.single_apply]
  by_cases h : p.1 ∈ S
  · rw [dif_pos h]
    have key : ((blkEquiv S).symm ⟨p.1, h⟩ = a) ↔ p.1 = (blkEquiv S a : Fin N) := by
      constructor
      · intro e; rw [← e]; simp
      · intro e
        rw [OrderIso.symm_apply_eq]
        exact Subtype.ext e
    split_ifs with H1 H2 H2
    · rfl
    · obtain ⟨h1', h2'⟩ := Prod.mk.inj H1
      exact (H2 (Prod.ext (key.1 h1') h2')).elim
    · exact (H1 (Prod.ext (key.2 (show p.1 = _ from congrArg Prod.fst H2))
        (show p.2 = c from congrArg Prod.snd H2))).elim
    · rfl
  · rw [dif_neg h, if_neg]
    intro e
    apply h
    rw [congrArg Prod.fst e]
    exact (blkEquiv S a).2

/-- **Block gradient**: `y ↦ F(X^{S←y})` is `C¹` and `|∇_y F(X^{S←y})|² = ∑_{k∈S} |∇_k F|²`. -/
lemma blk_gradient {F : ParticleConfig d N → ℝ} (hF : ContDiff ℝ ∞ F) (S : Finset (Fin N))
    (X : Fin N → OneParticle d) :
    ContDiff ℝ 1 (fun y : ParticleConfig d S.card => F (cfgOf (blkIns S X y))) ∧
    ∀ y, ‖gradient (fun y : ParticleConfig d S.card => F (cfgOf (blkIns S X y))) y‖ ^ 2 =
      ∑ k ∈ S, labelGradSq F k (cfgOf (blkIns S X y)) := by
  classical
  set L := LinearMap.toContinuousLinearMap (blkLin (d := d) S)
  set v : ParticleConfig d N :=
    WithLp.toLp 2 (fun p : Fin N × Fin d => if p.1 ∈ S then 0 else X p.1 p.2)
  have hfun : (fun y : ParticleConfig d S.card => F (cfgOf (blkIns S X y))) =
      fun y => F (L y + v) := funext fun y => by rw [cfgOf_blkIns]
  rw [hfun]
  refine ⟨(hF.comp (L.contDiff.add contDiff_const)).of_le (by exact_mod_cast le_top), ?_⟩
  intro y
  have hd : HasFDerivAt (fun y => F (L y + v)) ((fderiv ℝ F (L y + v)).comp L) y :=
    ((hF.differentiable (by simp)).differentiableAt.hasFDerivAt).comp y
      (L.hasFDerivAt.add_const v)
  rw [CubePoincare.norm_gradient_sq, hd.fderiv, ← cfgOf_blkIns, Fintype.sum_prod_type,
    sum_mem_eq_sum_equiv (M := ℝ) S]
  simp only [labelGradSq]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply]
  have hL : L (EuclideanSpace.single (a, c) 1) =
      EuclideanSpace.single (((blkEquiv S a : {x // x ∈ S}) : Fin N), c) (1 : ℝ) :=
    blkLin_single S a c
  rw [hL, ← CubePoincare.gradient_apply_eq]
  rfl

end RieszPoincare.Providers.EuclidMobile
