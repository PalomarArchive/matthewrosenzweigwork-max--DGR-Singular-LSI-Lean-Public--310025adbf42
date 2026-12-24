module

/-
The block multiplier on the lifted cube `Q^S` (App. A, L4852–L4855):

> At large `N` the cube lies in a local kernel chart and has side comparable to `l`. The external
> field and the `q`-factors give a multiplier of bounded ratio on `Q^S`, and `a l^{-s} ≤ B D_1^s`.

INTERNAL PROVIDER STATEMENTS (no frozen counterpart). For `y ∈ ℝ^{|S|×d}` and the block lift
`Z = blockLift S X y` (labels of `S` at `TorusLift(y_a)` via the order-preserving `blockEquiv`):

* `pairSum_blockLift`: `∑_{i<j} g(Z_i - Z_j) = ∑_{a<b} g(y_a - y_b) + ∑_a ∑_{k ∉ S} g(y_a - X_k)
  + ∑_{i<j ∉ S} g(X_i - X_j)` (`g` even);
* `gibbsWeight_blockLift`: `W(Z) = e^{-H_A(y)} · blockMult(y) · outConst`, `A = β N⁻¹ c_{d,s}`,
  `H_A` the Euclidean Riesz interaction of the `|S|` block particles, `outConst` independent of `y`;
* `blockMult_ratio`: on a box with sides `≤ 1 - δ`, if `|β N⁻¹ ∑_a ∑_{k∉S} g(y_a - X_k)| ≤ Γ` on the
  box, then `blockMult(y) ≤ e^{2B|S|²C + 2Γ} (q₊/q₋)^{|S|} blockMult(y')`;
* `cross_le`: the external field bound `|β N⁻¹ ∑_a ∑_{k∉S} g(·)| ≤ B |S| C_g (1 + F)` from
  `|g(z)| ≤ C_g(1 + ‖z‖^{-s})` (`rieszKernel_abs_le`) and `N⁻¹ ∑_{k ∉ S} ‖y_a - X_k‖^{-s} ≤ F`.
-/
public import RieszPoincare.Providers.PeriodicBulk.Assembly3.BlockLift
public import RieszPoincare.Providers.PeriodicBulk.Assembly3.KernelSup

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly3

open MeasureTheory Finset
open RieszPoincare.Providers.BulkCube RieszPoincare.Providers.TorusCrs
open RieszPoincare.Providers.PeriodicBulk.Assembly

variable {d N : ℕ}

lemma torusLift_sub (u v : EuclideanSpace ℝ (Fin d)) :
    TorusLift d u - TorusLift d v = TorusLift d (u - v) := by
  funext a
  simp [TorusLift]

lemma blockLift_apply_symm (S : Finset (Fin N)) (X : Configuration d N)
    (y : EuclideanSpace ℝ (Fin S.card × Fin d)) (a : Fin S.card) :
    blockLift S X y ((blockEquiv S).symm a) = TorusLift d (particle y a) := by
  simp only [blockLift, blockInsert, dif_pos ((blockEquiv S).symm a).2, Subtype.coe_eta,
    Equiv.apply_symm_apply]
  rfl

lemma blockLift_apply_of_not_mem (S : Finset (Fin N)) (X : Configuration d N)
    (y : EuclideanSpace ℝ (Fin S.card × Fin d)) {k : Fin N} (hk : k ∉ S) :
    blockLift S X y k = X k := by
  simp only [blockLift, blockInsert, dif_neg hk]

lemma sum_mem_eq_sum_blockEquiv {M : Type*} [AddCommMonoid M] (S : Finset (Fin N))
    (h : Fin N → M) : ∑ k ∈ S, h k = ∑ a : Fin S.card, h ((blockEquiv S).symm a) :=
  (Finset.sum_coe_sort S h).symm.trans ((blockEquiv S).symm.sum_comp (fun x : S => h x)).symm

lemma prod_mem_eq_prod_blockEquiv {M : Type*} [CommMonoid M] (S : Finset (Fin N))
    (h : Fin N → M) : ∏ k ∈ S, h k = ∏ a : Fin S.card, h ((blockEquiv S).symm a) :=
  (Finset.prod_coe_sort S h).symm.trans ((blockEquiv S).symm.prod_comp (fun x : S => h x)).symm

/-- `∑_a ∑_{k ∉ S} g(y_a - X_k)`: the interaction of the block with the exterior. -/
noncomputable def crossSum (g : UnitAddTorus (Fin d) → ℝ) (S : Finset (Fin N))
    (X : Configuration d N) (y : EuclideanSpace ℝ (Fin S.card × Fin d)) : ℝ :=
  ∑ a : Fin S.card, ∑ k ∈ Sᶜ, g (TorusLift d (particle y a) - X k)

/-- `∑_{i<j, i,j ∉ S} g(X_i - X_j)`: the exterior self-interaction. -/
noncomputable def outSum (g : UnitAddTorus (Fin d) → ℝ) (S : Finset (Fin N))
    (X : Configuration d N) : ℝ :=
  ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, if i < j then g (X i - X j) else 0

/-- **Pair split for the block lift.** -/
theorem pairSum_blockLift (g : UnitAddTorus (Fin d) → ℝ) (hg : ∀ x, g (-x) = g x)
    (S : Finset (Fin N)) (X : Configuration d N) (y : EuclideanSpace ℝ (Fin S.card × Fin d)) :
    (∑ i : Fin N, ∑ j : Fin N,
        if i < j then g (blockLift S X y i - blockLift S X y j) else 0) =
      (∑ a : Fin S.card, ∑ b : Fin S.card,
        if a < b then g (TorusLift d (particle y a - particle y b)) else 0) +
      crossSum g S X y + outSum g S X := by
  classical
  set Z := blockLift S X y with hZ
  set T : Fin N → Fin N → ℝ := fun i j => if i < j then g (Z i - Z j) else 0 with hT
  have hsplit : ∀ φ : Fin N → ℝ, ∑ i, φ i = ∑ i ∈ S, φ i + ∑ i ∈ Sᶜ, φ i :=
    fun φ => (Finset.sum_add_sum_compl S φ).symm
  have e1 : ∑ i, ∑ j, T i j = (∑ i ∈ S, ∑ j ∈ S, T i j + ∑ i ∈ S, ∑ j ∈ Sᶜ, T i j) +
      (∑ i ∈ Sᶜ, ∑ j ∈ S, T i j + ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, T i j) := by
    rw [hsplit]
    simp_rw [hsplit (T _), Finset.sum_add_distrib]
  -- the in-block part
  have hin : ∑ i ∈ S, ∑ j ∈ S, T i j = ∑ a : Fin S.card, ∑ b : Fin S.card,
      if a < b then g (TorusLift d (particle y a - particle y b)) else 0 := by
    rw [sum_mem_eq_sum_blockEquiv]
    refine Fintype.sum_congr _ _ fun a => ?_
    rw [sum_mem_eq_sum_blockEquiv]
    refine Fintype.sum_congr _ _ fun b => ?_
    simp only [hT, hZ, blockLift_apply_symm, torusLift_sub, blockEquiv_symm_lt_iff]
  -- the cross part
  have hcross : ∑ i ∈ S, ∑ j ∈ Sᶜ, T i j + ∑ i ∈ Sᶜ, ∑ j ∈ S, T i j = crossSum g S X y := by
    rw [Finset.sum_comm (s := Sᶜ) (t := S), ← Finset.sum_add_distrib]
    unfold crossSum
    rw [sum_mem_eq_sum_blockEquiv]
    refine Fintype.sum_congr _ _ fun a => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkS : k ∉ S := Finset.mem_compl.1 hk
    set i := ((blockEquiv S).symm a : Fin N)
    have hik : i ≠ k := fun h => hkS (h ▸ ((blockEquiv S).symm a).2)
    have hZi : Z i = TorusLift d (particle y a) := blockLift_apply_symm S X y a
    have hZk : Z k = X k := blockLift_apply_of_not_mem S X y hkS
    simp only [hT, hZi, hZk]
    rcases lt_or_gt_of_ne hik with h | h
    · rw [if_pos h, if_neg (not_lt.2 h.le), add_zero]
    · rw [if_neg (not_lt.2 h.le), if_pos h, zero_add, ← neg_sub, hg]
  have hout : ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, T i j = outSum g S X := by
    unfold outSum
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    simp only [hT, hZ, blockLift_apply_of_not_mem S X y (Finset.mem_compl.1 hi),
      blockLift_apply_of_not_mem S X y (Finset.mem_compl.1 hj)]
  change ∑ i, ∑ j, T i j = _
  rw [e1, hin, hout, add_assoc, ← hcross]
  ring

/-- The block multiplier: `e^{-β N⁻¹ (∑_{a<b}(g - c|·|^{-s})(y_a - y_b) + crossSum)} ∏_a q(y_a)`. -/
noncomputable def blockMult (s κ β : ℝ) (q : UnitAddTorus (Fin d) → ℝ) (S : Finset (Fin N))
    (X : Configuration d N) (y : EuclideanSpace ℝ (Fin S.card × Fin d)) : ℝ :=
  Real.exp (-(β * (N : ℝ)⁻¹ *
      (localPairDev (N := S.card) s κ y + crossSum (RieszKernel d s κ 0) S X y))) *
    ∏ a : Fin S.card, q (TorusLift d (particle y a))

/-- The exterior factor of the Gibbs weight (independent of the block positions). -/
noncomputable def outConst (s κ β : ℝ) (q : UnitAddTorus (Fin d) → ℝ) (S : Finset (Fin N))
    (X : Configuration d N) : ℝ :=
  Real.exp (-(β * (N : ℝ)⁻¹ * outSum (RieszKernel d s κ 0) S X)) * ∏ k ∈ Sᶜ, q (X k)

/-- **Factorisation of the block Gibbs weight**: `W(X^{S←lift y}) = e^{-H_A(y)} m(y) c_X`. -/
theorem gibbsWeight_blockLift {s κ : ℝ} (hg : ∀ x, RieszKernel d s κ 0 (-x) = RieszKernel d s κ 0 x)
    (β : ℝ) (q : UnitAddTorus (Fin d) → ℝ) (S : Finset (Fin N)) (X : Configuration d N)
    (y : EuclideanSpace ℝ (Fin S.card × Fin d)) :
    GibbsWeight (RieszKernel d s κ 0) q β (blockLift S X y) =
      Real.exp (-rieszInteraction (β * (N : ℝ)⁻¹ * localCoeff d s κ) s y) *
        blockMult s κ β q S X y * outConst s κ β q S X := by
  classical
  unfold GibbsWeight PairEnergy ProductDensity blockMult outConst
  rw [pairSum_blockLift _ hg, ← Finset.prod_mul_prod_compl S, prod_mem_eq_prod_blockEquiv]
  simp only [blockLift_apply_symm]
  rw [Finset.prod_congr rfl fun k hk => congrArg q
    (blockLift_apply_of_not_mem S X y (Finset.mem_compl.1 hk))]
  have hin : (∑ a : Fin S.card, ∑ b : Fin S.card,
      if a < b then RieszKernel d s κ 0 (TorusLift d (particle y a - particle y b)) else 0) =
      localCoeff d s κ * (∑ a : Fin S.card, ∑ b : Fin S.card,
        if a < b then ‖particle y a - particle y b‖ ^ (-s) else 0) +
      localPairDev (N := S.card) s κ y := by
    unfold localPairDev
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  rw [hin]
  unfold rieszInteraction
  have e : Real.exp (-β * ((N : ℝ)⁻¹ * (localCoeff d s κ * (∑ a : Fin S.card, ∑ b : Fin S.card,
      if a < b then ‖particle y a - particle y b‖ ^ (-s) else 0) +
      localPairDev (N := S.card) s κ y + crossSum (RieszKernel d s κ 0) S X y +
      outSum (RieszKernel d s κ 0) S X))) =
      Real.exp (-(β * (N : ℝ)⁻¹ * localCoeff d s κ * ∑ a : Fin S.card, ∑ b : Fin S.card,
        if a < b then ‖particle y a - particle y b‖ ^ (-s) else 0)) *
      Real.exp (-(β * (N : ℝ)⁻¹ *
        (localPairDev (N := S.card) s κ y + crossSum (RieszKernel d s κ 0) S X y))) *
      Real.exp (-(β * (N : ℝ)⁻¹ * outSum (RieszKernel d s κ 0) S X)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [e]
  ring

/-- `blockMult > 0` when `q ≥ q₋ > 0`. -/
lemma blockMult_pos {s κ β ql : ℝ} (hql : 0 < ql) {q : UnitAddTorus (Fin d) → ℝ}
    (hq : ∀ x, ql ≤ q x) (S : Finset (Fin N)) (X : Configuration d N)
    (y : EuclideanSpace ℝ (Fin S.card × Fin d)) : 0 < blockMult s κ β q S X y :=
  mul_pos (Real.exp_pos _) (Finset.prod_pos fun _ _ => hql.trans_le (hq _))

lemma measurable_particle {n : ℕ} (i : Fin n) :
    Measurable fun X : EuclideanSpace ℝ (Fin n × Fin d) => particle X i :=
  (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_lambda _ fun a => (measurable_pi_apply (i, a)).comp
      (PiLp.continuous_ofLp 2 _).measurable)

lemma measurable_blockMult (hd : 2 ≤ d) {s κ : ℝ} (hs : 0 ≤ s) (hsd : s < (d : ℝ)) (hκ : 0 < κ)
    (β : ℝ) {q : UnitAddTorus (Fin d) → ℝ} (hq : Measurable q) (S : Finset (Fin N))
    (X : Configuration d N) : Measurable (blockMult s κ β q S X) := by
  have hg := measurable_rieszKernel hd κ hs hsd hκ
  have hlift : Measurable (TorusLift d) := (lift_continuous d).measurable
  have hdev : Measurable (localPairDev (N := S.card) (d := d) s κ) := by
    unfold localPairDev
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    refine Measurable.ite (MeasurableSet.const _) ?_ measurable_const
    exact (hg.comp (hlift.comp ((measurable_particle i).sub (measurable_particle j)))).sub
      (measurable_const.mul (((measurable_particle i).sub (measurable_particle j)).norm.pow_const _))
  have hcr : Measurable (crossSum (RieszKernel d s κ 0) S X) := by
    unfold crossSum
    exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun k _ =>
      hg.comp ((hlift.comp (measurable_particle a)).sub measurable_const)
  unfold blockMult
  exact (((measurable_const.mul (hdev.add hcr)).neg).exp).mul
    (Finset.measurable_prod _ fun a _ => hq.comp (hlift.comp (measurable_particle a)))

/-- **Bounded-ratio block multiplier** (L4852–L4855): on a box with sides `≤ 1 - δ`, if the
exterior field satisfies `|β N⁻¹ crossSum| ≤ Γ` on the box, then
`m(y) ≤ e^{2B|S|²C + 2Γ} (q₊/q₋)^{|S|} m(y')`. -/
theorem blockMult_ratio {s κ δ C B β ql qh Γ : ℝ} (hC : 0 ≤ C)
    (hCb : ∀ y : EuclideanSpace ℝ (Fin d), (∀ a, |y a| ≤ 1 - δ) →
      |RieszKernel d s κ 0 (TorusLift d y) - localCoeff d s κ * ‖y‖ ^ (-s)| ≤ C)
    (hN : 0 < N) (hβ0 : 0 ≤ β) (hβB : β ≤ B) (hql : 0 < ql) {q : UnitAddTorus (Fin d) → ℝ}
    (hqb : ∀ x, ql ≤ q x ∧ q x ≤ qh) (S : Finset (Fin N)) (X : Configuration d N)
    {b L : Fin d → ℝ} (hL : ∀ a, 0 ≤ L a ∧ L a ≤ 1 - δ)
    (hΓ : ∀ y ∈ boxConfig (n := S.card) b L,
      |β * (N : ℝ)⁻¹ * crossSum (RieszKernel d s κ 0) S X y| ≤ Γ)
    {y y' : EuclideanSpace ℝ (Fin S.card × Fin d)} (hy : y ∈ boxConfig b L)
    (hy' : y' ∈ boxConfig b L) :
    blockMult s κ β q S X y ≤
      (Real.exp (2 * (B * (S.card : ℝ) ^ 2 * C) + 2 * Γ) * (qh / ql) ^ S.card) *
        blockMult s κ β q S X y' := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
  have hB : 0 ≤ B := hβ0.trans hβB
  have key : ∀ z ∈ boxConfig (n := S.card) b L,
      |β * (N : ℝ)⁻¹ * (localPairDev (N := S.card) s κ z +
        crossSum (RieszKernel d s κ 0) S X z)| ≤ B * (S.card : ℝ) ^ 2 * C + Γ := by
    intro z hz
    have h1 := abs_localPairDev_le hC hCb hL hz
    have h2 := hΓ z hz
    rw [mul_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ h2)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ β * (N : ℝ)⁻¹)]
    calc β * (N : ℝ)⁻¹ * |localPairDev (N := S.card) s κ z|
        ≤ B * 1 * ((S.card : ℝ) ^ 2 * C) := by
          gcongr
      _ = B * (S.card : ℝ) ^ 2 * C := by ring
  have kX := abs_le.1 (key y hy)
  have kY := abs_le.1 (key y' hy')
  have hpX : ∏ a : Fin S.card, q (TorusLift d (particle y a)) ≤ qh ^ S.card := by
    calc ∏ a : Fin S.card, q (TorusLift d (particle y a)) ≤ ∏ _a : Fin S.card, qh :=
          Finset.prod_le_prod (fun a _ => hql.le.trans (hqb _).1) fun a _ => (hqb _).2
      _ = qh ^ S.card := by simp
  have hpY : ql ^ S.card ≤ ∏ a : Fin S.card, q (TorusLift d (particle y' a)) := by
    calc ql ^ S.card = ∏ _a : Fin S.card, ql := by simp
      _ ≤ ∏ a : Fin S.card, q (TorusLift d (particle y' a)) :=
          Finset.prod_le_prod (fun a _ => hql.le) fun a _ => (hqb _).1
  have hqlN : 0 < ql ^ S.card := pow_pos hql _
  set E := B * (S.card : ℝ) ^ 2 * C + Γ with hE
  unfold blockMult
  calc Real.exp (-(β * (N : ℝ)⁻¹ * (localPairDev (N := S.card) s κ y +
          crossSum (RieszKernel d s κ 0) S X y))) *
        ∏ a : Fin S.card, q (TorusLift d (particle y a))
      ≤ Real.exp E * qh ^ S.card := by
        gcongr
        · exact Finset.prod_nonneg fun a _ => hql.le.trans (hqb _).1
        · linarith [kX.1]
    _ = (Real.exp (2 * (B * (S.card : ℝ) ^ 2 * C) + 2 * Γ) * (qh / ql) ^ S.card) *
          (Real.exp (-E) * ql ^ S.card) := by
        have e : Real.exp (2 * (B * (S.card : ℝ) ^ 2 * C) + 2 * Γ) * Real.exp (-E) =
            Real.exp E := by
          rw [← Real.exp_add]; congr 1; rw [hE]; ring
        calc Real.exp E * qh ^ S.card
            = (Real.exp (2 * (B * (S.card : ℝ) ^ 2 * C) + 2 * Γ) * Real.exp (-E)) *
                ((qh / ql) ^ S.card * ql ^ S.card) := by
              rw [e, div_pow, div_mul_cancel₀ _ hqlN.ne']
          _ = _ := by ring
    _ ≤ _ := by
        have h0 : 0 ≤ Real.exp (2 * (B * (S.card : ℝ) ^ 2 * C) + 2 * Γ) * (qh / ql) ^ S.card := by
          have : 0 ≤ qh / ql := div_nonneg (hql.le.trans ((hqb 0).1.trans (hqb 0).2)) hql.le
          positivity
        exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.2 (by linarith [kY.2]))
          hpY hqlN.le (Real.exp_pos _).le) h0

/-- **External field bound**: if `|g(z)| ≤ C_g (1 + ‖z‖^{-s})` and, for every block particle,
`N⁻¹ ∑_{k ∉ S} ‖y_a - X_k‖^{-s} ≤ F`, then `|β N⁻¹ crossSum| ≤ B |S| C_g (1 + F)`. -/
theorem abs_cross_le {s κ Cg B β F : ℝ} (hCg : 0 ≤ Cg)
    (hgb : ∀ z : UnitAddTorus (Fin d), |RieszKernel d s κ 0 z| ≤ Cg * (1 + ‖z‖ ^ (-s)))
    (hN : 0 < N) (hβ0 : 0 ≤ β) (hβB : β ≤ B) (S : Finset (Fin N)) (X : Configuration d N)
    (y : EuclideanSpace ℝ (Fin S.card × Fin d))
    (hF : ∀ a, (N : ℝ)⁻¹ * ∑ k ∈ Sᶜ, ‖TorusLift d (particle y a) - X k‖ ^ (-s) ≤ F) :
    |β * (N : ℝ)⁻¹ * crossSum (RieszKernel d s κ 0) S X y| ≤ B * S.card * (Cg * (1 + F)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hB : 0 ≤ B := hβ0.trans hβB
  have hcard : ((Sᶜ).card : ℝ) ≤ N := by
    have := Finset.card_le_univ (Sᶜ)
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have ha : ∀ a : Fin S.card, (N : ℝ)⁻¹ * |∑ k ∈ Sᶜ,
      RieszKernel d s κ 0 (TorusLift d (particle y a) - X k)| ≤ Cg * (1 + F) := by
    intro a
    have h1 : |∑ k ∈ Sᶜ, RieszKernel d s κ 0 (TorusLift d (particle y a) - X k)| ≤
        Cg * ((Sᶜ).card : ℝ) + Cg * ∑ k ∈ Sᶜ, ‖TorusLift d (particle y a) - X k‖ ^ (-s) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ => hgb _).trans (le_of_eq ?_)
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.mul_sum]
      ring
    have h2 := hF a
    calc (N : ℝ)⁻¹ * |∑ k ∈ Sᶜ, RieszKernel d s κ 0 (TorusLift d (particle y a) - X k)|
        ≤ (N : ℝ)⁻¹ * (Cg * ((Sᶜ).card : ℝ) +
            Cg * ∑ k ∈ Sᶜ, ‖TorusLift d (particle y a) - X k‖ ^ (-s)) := by gcongr
      _ = Cg * ((N : ℝ)⁻¹ * ((Sᶜ).card : ℝ)) +
            Cg * ((N : ℝ)⁻¹ * ∑ k ∈ Sᶜ, ‖TorusLift d (particle y a) - X k‖ ^ (-s)) := by ring
      _ ≤ Cg * 1 + Cg * F := by
          gcongr
          rw [inv_mul_le_iff₀ hNr]; linarith
      _ = Cg * (1 + F) := by ring
  unfold crossSum
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ β * (N : ℝ)⁻¹)]
  calc β * (N : ℝ)⁻¹ * |∑ a : Fin S.card, ∑ k ∈ Sᶜ,
        RieszKernel d s κ 0 (TorusLift d (particle y a) - X k)|
      ≤ β * ∑ a : Fin S.card, (N : ℝ)⁻¹ * |∑ k ∈ Sᶜ,
        RieszKernel d s κ 0 (TorusLift d (particle y a) - X k)| := by
        rw [mul_assoc, ← Finset.mul_sum]
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ B * ∑ _a : Fin S.card, Cg * (1 + F) :=
        mul_le_mul hβB (Finset.sum_le_sum fun a _ => ha a)
          (Finset.sum_nonneg fun a _ => by positivity) hB
    _ = B * S.card * (Cg * (1 + F)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end RieszPoincare.Providers.PeriodicBulk.Assembly3
