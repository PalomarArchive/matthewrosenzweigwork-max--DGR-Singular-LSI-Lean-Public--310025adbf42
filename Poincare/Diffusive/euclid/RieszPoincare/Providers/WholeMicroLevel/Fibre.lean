import RieszPoincare.Providers.WholeMicro.Dilute
import RieszPoincare.Providers.EuclidMobile.BlockPoincare
import RieszPoincare.Providers.EuclidIBP.GibbsDensity
import RieszPoincare.Providers.Norm.Normalization
import RieszPoincare.Providers.WholeRmeso.Assembly

set_option autoImplicit false

/-!
# Disintegration of the whole-space law over the mobile set (`sec:Rlocal#micro-exclusion`)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart; helpers with distinct names).

Source L3262–L3307 ("Condition on the identities of the `m'` mobile particles and on all exterior
positions … Integrate the preceding inequality over the exterior"): for a closed sup-cube `J`
(centre `c`, half-side `ρ`), the law `P = wholeLaw` is disintegrated over the mobile set
`S = {i : x_i ∈ J}` and the exterior positions (`EuclidMobile.lintegral_pi_blkIns`).  On the
fibre `(S, X_{S^c})` with exterior outside `J`, the conditional law of the mobile labels
`y ∈ J^S` has Lebesgue density proportional to
`fibW(y) = fibOut · exp(−λ ∑_{a<b} |y_a − y_b|^{-s} − Φ(y))`, `λ = bβ/N`,
`Φ(y) = (β/N) ∑_a ∑_{k ∉ S} b |y_a − x_k|^{-s} + ∑_a V(y_a)` (`fibPhi`), where
`fibOut = e^{-(β/N)∑_{k<k' ∉ S} b|x_k − x_{k'}|^{-s}}` (or `0` on exterior collisions); the
equality holds off the Lebesgue-null internal collision set (Lean's `‖0‖^{-s} = 0` versus the
frozen `InteractionWeight = 0` on collisions).

* `lintegral_wholeLaw_le`: if, for every mobile set `S` and every exterior outside `J`, the
  fibre integrals of `H₁` are at most those of `H₂` (against `fibW`), then `∫ H₁ dP ≤ ∫ H₂ dP`.
  The law with `∫ e^{-V} = ∞` is the zero measure and is trivial.
-/

open MeasureTheory
open scoped ENNReal

namespace RieszPoincare.Providers.WholeMicroLevel

open RieszPoincare.Providers.WholeMicro RieszPoincare.Providers.WholeMain
  RieszPoincare.Providers.EuclidMobile
open RieszPoincare.Providers.TagEuclid (rieszG pairSum)
open RieszPoincare.Providers.EuclidBulkCore (cfgOf)

variable {d N : ℕ}

/-! ### The fibre weight -/

/-- `Φ(y) = (β/N) ∑_a ∑_{k ∉ S} b |y_a − x_k|^{-s} + ∑_a V(y_a)`. -/
noncomputable def fibPhi (s b β : ℝ) (V : OneParticle d → ℝ) (S : Finset (Fin N))
    (X : Fin N → OneParticle d) (y : ParticleConfig d S.card) : ℝ :=
  β / N * blkCross s b S X y + ∑ a, V (ParticlePosition y a)

/-- A collision among the exterior labels. -/
def OuterColl (S : Finset (Fin N)) (X : Fin N → OneParticle d) : Prop :=
  ∃ k k' : Fin N, k ∉ S ∧ k' ∉ S ∧ k < k' ∧ X k = X k'

open Classical in
/-- The exterior factor `e^{-(β/N) ∑_{k<k' ∉ S} b|x_k − x_{k'}|^{-s}}` (`0` on exterior
collisions when `β > 0`). -/
noncomputable def fibOut (s b β : ℝ) (S : Finset (Fin N)) (X : Fin N → OneParticle d) : ℝ :=
  if 0 < β ∧ OuterColl S X then 0 else Real.exp (-(β / N * blkOuter s b S X))

/-- The unnormalised fibre weight `fibOut · exp(−λ pairE − Φ)`, `λ = bβ/N`. -/
noncomputable def fibW (s b β : ℝ) (V : OneParticle d → ℝ) (S : Finset (Fin N))
    (X : Fin N → OneParticle d) (y : ParticleConfig d S.card) : ℝ :=
  fibOut s b β S X * Real.exp (-(b * β / N * pairE s y) - fibPhi s b β V S X y)

lemma fibOut_nonneg (s b β : ℝ) (S : Finset (Fin N)) (X : Fin N → OneParticle d) :
    0 ≤ fibOut s b β S X := by
  unfold fibOut; split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

lemma fibW_nonneg (s b β : ℝ) (V : OneParticle d → ℝ) (S : Finset (Fin N))
    (X : Fin N → OneParticle d) (y : ParticleConfig d S.card) : 0 ≤ fibW s b β V S X y :=
  mul_nonneg (fibOut_nonneg s b β S X) (Real.exp_pos _).le

lemma measurable_pairE (s : ℝ) (n : ℕ) : Measurable (pairE (d := d) (n := n) s) := by
  unfold pairE
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
  split_ifs
  · exact (((TagEuclid.measurable_particlePosition a).sub
      (TagEuclid.measurable_particlePosition b)).norm.pow_const _)
  · exact measurable_const

lemma measurable_fibPhi (s b β : ℝ) {V : OneParticle d → ℝ} (hV : Measurable V)
    (S : Finset (Fin N)) (X : Fin N → OneParticle d) :
    Measurable (fibPhi s b β V S X) := by
  have h1 : Measurable fun y : ParticleConfig d S.card => blkCross s b S X y :=
    (measurable_blkCross s b S).comp (f := fun y : ParticleConfig d S.card => (X, y))
      (measurable_const.prodMk measurable_id)
  have h2 : Measurable fun y : ParticleConfig d S.card => ∑ a, V (ParticlePosition y a) :=
    Finset.measurable_sum _ fun a _ => hV.comp (TagEuclid.measurable_particlePosition a)
  exact (h1.const_mul (β / N)).add h2

lemma measurable_fibW (s b β : ℝ) {V : OneParticle d → ℝ} (hV : Measurable V)
    (S : Finset (Fin N)) (X : Fin N → OneParticle d) :
    Measurable (fibW s b β V S X) :=
  measurable_const.mul ((measurable_const.mul (measurable_pairE s _)).neg.sub
    (measurable_fibPhi s b β hV S X)).exp

/-! ### Collisions of the merged configuration -/

lemma blkIns_apply_mem {S : Finset (Fin N)} (X : Fin N → OneParticle d)
    (y : ParticleConfig d S.card) {k : Fin N} (hk : k ∈ S) :
    blkIns S X y k = ParticlePosition y ((blkEquiv S).symm ⟨k, hk⟩) := by
  simp [blkIns, hk]

lemma cfgOf_blkIns_notMem_collision {S : Finset (Fin N)} {X : Fin N → OneParticle d}
    {y : ParticleConfig d S.card} {c : OneParticle d} {ρ : ℝ} (hy : y ∈ boxSet S.card c ρ)
    (hext : ∀ k ∉ S, X k ∉ closedCube c ρ) (hyc : y ∉ CollisionSet d S.card)
    (hout : ¬ OuterColl S X) : cfgOf (blkIns S X y) ∉ CollisionSet d N := by
  rintro ⟨i, j, hij, he⟩
  rw [particlePosition_cfgOf, particlePosition_cfgOf] at he
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · rw [blkIns_apply_mem X y hi, blkIns_apply_mem X y hj] at he
    refine hyc ⟨(blkEquiv S).symm ⟨i, hi⟩, (blkEquiv S).symm ⟨j, hj⟩, ?_, he⟩
    exact (blkEquiv S).symm.lt_iff_lt.2 (Subtype.mk_lt_mk.2 hij)
  · rw [blkIns_apply_mem X y hi, blkIns_of_notMem X y hj] at he
    exact hext j hj (he ▸ hy _)
  · rw [blkIns_of_notMem X y hi, blkIns_apply_mem X y hj] at he
    exact hext i hi (he.symm ▸ hy _)
  · rw [blkIns_of_notMem X y hi, blkIns_of_notMem X y hj] at he
    exact hout ⟨i, j, hi, hj, hij, he⟩

lemma cfgOf_blkIns_mem_collision {S : Finset (Fin N)} {X : Fin N → OneParticle d}
    (y : ParticleConfig d S.card) (hout : OuterColl S X) :
    cfgOf (blkIns S X y) ∈ CollisionSet d N := by
  obtain ⟨k, k', hk, hk', hlt, he⟩ := hout
  refine ⟨k, k', hlt, ?_⟩
  rw [particlePosition_cfgOf, particlePosition_cfgOf, blkIns_of_notMem X y hk,
    blkIns_of_notMem X y hk']
  exact he

/-- `rieszInteraction` of a block is `λ · pairE`. -/
lemma rieszInteraction_eq_pairE {n : ℕ} (A s : ℝ) (y : ParticleConfig d n) :
    BulkCube.rieszInteraction A s y = A * pairE s y := rfl

/-- **The fibre weight** (off internal collisions, exterior outside the cube):
`IW(X^{S←y}) e^{-∑_a V(y_a)} = fibW(y)`. -/
lemma interactionWeight_blkIns {s b β : ℝ} (hs : 0 < s) (hb : 0 < b) (hβ : 0 ≤ β)
    (V : OneParticle d → ℝ)
    {S : Finset (Fin N)} {X : Fin N → OneParticle d} {y : ParticleConfig d S.card}
    {c : OneParticle d} {ρ : ℝ} (hy : y ∈ boxSet S.card c ρ)
    (hext : ∀ k ∉ S, X k ∉ closedCube c ρ) (hyc : y ∉ CollisionSet d S.card) :
    InteractionWeight s (s * b * β) 0 (cfgOf (blkIns S X y)) *
        Real.exp (-∑ a, V (ParticlePosition y a)) = fibW s b β V S X y := by
  classical
  rcases hβ.eq_or_lt with h0 | hpos
  · subst h0
    simp [InteractionWeight, fibW, fibOut, fibPhi]
  · have hcz : s * b * β ≠ 0 := by positivity
    by_cases hout : OuterColl S X
    · have hcoll := cfgOf_blkIns_mem_collision (X := X) y hout
      have hIW : InteractionWeight s (s * b * β) 0 (cfgOf (blkIns S X y)) = 0 := by
        unfold InteractionWeight
        rw [if_neg hcz, if_pos ⟨rfl, hcoll⟩]
      rw [hIW, zero_mul, fibW, fibOut, if_pos ⟨hpos, hout⟩, zero_mul]
    · have hnc := cfgOf_blkIns_notMem_collision hy hext hyc hout
      rw [EuclidBulkCore.interactionWeight_eq_exp hs hnc,
        ← EuclidBulkCore.pairInteraction_eq_riesz hs]
      have e1 : PairInteraction s (s * b * β) 0 (cfgOf (blkIns S X y)) =
          β / N * pairSum (rieszG s b) (blkIns S X y) :=
        TagEuclid.pairInteraction_configEquiv hs.ne' (blkIns S X y)
      rw [e1, theta_pairSum_blkIns, rieszInteraction_eq_pairE, fibW, fibOut,
        if_neg (fun h => hout h.2), fibPhi, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

/-! ### The mobile set of a merged configuration -/

lemma measurableSet_closedCube (c : OneParticle d) (ρ : ℝ) : MeasurableSet (closedCube c ρ) := by
  have : closedCube c ρ = ⋂ k, {x : OneParticle d | |x k - c k| ≤ ρ} := by
    ext x; simp [closedCube]
  rw [this]
  exact MeasurableSet.iInter fun k =>
    measurableSet_le (by fun_prop : Continuous fun x : OneParticle d => |x k - c k|).measurable
      measurable_const

lemma mem_mobileSet {c : OneParticle d} {ρ : ℝ} {X : ParticleConfig d N} {i : Fin N} :
    i ∈ mobileSet c ρ X ↔ ParticlePosition X i ∈ closedCube c ρ := by
  simp [mobileSet]

lemma measurableSet_mobileSet_eq (c : OneParticle d) (ρ : ℝ) (S : Finset (Fin N)) :
    MeasurableSet {X : ParticleConfig d N | mobileSet c ρ X = S} := by
  classical
  have : {X : ParticleConfig d N | mobileSet c ρ X = S} =
      ⋂ i, (fun X : ParticleConfig d N => ParticlePosition X i) ⁻¹'
        (if i ∈ S then closedCube c ρ else (closedCube c ρ)ᶜ) := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    constructor
    · rintro rfl i
      by_cases hi : i ∈ mobileSet c ρ X
      · rw [if_pos hi]; exact mem_mobileSet.1 hi
      · rw [if_neg hi]; exact fun h => hi (mem_mobileSet.2 h)
    · intro h
      ext i
      have := h i
      rw [mem_mobileSet]
      by_cases hi : i ∈ S
      · rw [if_pos hi] at this; simp [this, hi]
      · rw [if_neg hi] at this; simp only [hi, iff_false]; exact this
  rw [this]
  refine MeasurableSet.iInter fun i => TagEuclid.measurable_particlePosition i ?_
  split_ifs
  · exact measurableSet_closedCube c ρ
  · exact (measurableSet_closedCube c ρ).compl

lemma mobileSet_blkIns_eq_iff {S : Finset (Fin N)} (X : Fin N → OneParticle d)
    (y : ParticleConfig d S.card) (c : OneParticle d) (ρ : ℝ) :
    mobileSet c ρ (cfgOf (blkIns S X y)) = S ↔
      y ∈ boxSet S.card c ρ ∧ ∀ k ∉ S, X k ∉ closedCube c ρ := by
  have hm : ∀ k, k ∈ mobileSet c ρ (cfgOf (blkIns S X y)) ↔ blkIns S X y k ∈ closedCube c ρ := by
    intro k; rw [mem_mobileSet, particlePosition_cfgOf]
  constructor
  · intro h
    refine ⟨fun a => ?_, fun k hk => ?_⟩
    · have hk : ((blkEquiv S a : {x // x ∈ S}) : Fin N) ∈ mobileSet c ρ (cfgOf (blkIns S X y)) := by
        rw [h]; exact (blkEquiv S a).2
      rw [hm, blkIns_equiv] at hk; exact hk
    · have : k ∉ mobileSet c ρ (cfgOf (blkIns S X y)) := by rw [h]; exact hk
      rw [hm, blkIns_of_notMem X y hk] at this; exact this
  · rintro ⟨hy, hext⟩
    ext k; rw [hm]
    by_cases hk : k ∈ S
    · simp only [hk, iff_true]; rw [blkIns_apply_mem X y hk]; exact hy _
    · simp only [hk, iff_false]; rw [blkIns_of_notMem X y hk]; exact hext k hk

lemma prod_refDensity (V : OneParticle d → ℝ) {n : ℕ} (y : ParticleConfig d n) :
    ∏ a, EuclidIBP.refDensity V (ParticlePosition y a) =
      (ReferencePartition V (fun _ => 1))⁻¹ ^ n * Real.exp (-∑ a, V (ParticlePosition y a)) := by
  unfold EuclidIBP.refDensity
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.sum_neg_distrib, Real.exp_sum]
  simp

/-! ### The disintegration -/

/-- **Disintegration over the mobile set** (L3262–L3307, "integrate over the exterior"): fibre
inequalities for every mobile set and every exterior outside `J` give the inequality under `P`. -/
theorem lintegral_wholeLaw_le (hd : 1 ≤ d) (hN : 1 ≤ N) {s b β : ℝ} (hs : 0 < s) (hb : 0 < b)
    (hβ : 0 ≤ β) {V : OneParticle d → ℝ} (hVc : Continuous V) (c : OneParticle d) (ρ : ℝ)
    {H₁ H₂ : ParticleConfig d N → ℝ≥0∞} (hH₁ : Measurable H₁) (hH₂ : Measurable H₂)
    (hfib : ∀ (S : Finset (Fin N)) (X : Fin N → OneParticle d),
      (∀ k ∉ S, X k ∉ closedCube c ρ) →
      ∫⁻ y in boxSet S.card c ρ, ENNReal.ofReal (fibW s b β V S X y) *
          H₁ (cfgOf (blkIns S X y)) ≤
        ∫⁻ y in boxSet S.card c ρ, ENNReal.ofReal (fibW s b β V S X y) *
          H₂ (cfgOf (blkIns S X y))) :
    ∫⁻ X, H₁ X ∂wholeLaw d N s b β V ≤ ∫⁻ X, H₂ X ∂wholeLaw d N s b β V := by
  classical
  by_cases hint : Integrable fun x => Real.exp (-V x)
  swap
  · rw [WholeRmeso.wholeLaw_eq_zero_of_not_integrable hN hint]; simp
  obtain ⟨-, -, -, hσp, -⟩ := Norm.gibbsLaw_isProbability (N := N) (by omega : 0 < d) hs
    (by positivity : 0 ≤ s * b * β) V hint
  set σ := ReferenceLaw V (fun _ : OneParticle d => (1 : ℝ)) with hσ
  set Zinv := (GibbsPartition (N := N) σ s (s * b * β) 0)⁻¹ with hZinv
  set Zv := (ReferencePartition V (fun _ : OneParticle d => (1 : ℝ)))⁻¹ with hZv
  have hZv0 : 0 ≤ Zv := inv_nonneg.2 (integral_nonneg fun x => by positivity)
  have hZinv0 : 0 ≤ Zinv := inv_nonneg.2 (EuclidIBP.gibbsPartition_nonneg V s _)
  set ρP : ParticleConfig d N → ℝ≥0∞ := fun X =>
    ENNReal.ofReal (Zinv * InteractionWeight s (s * b * β) 0 X) with hρP
  have hρm : Measurable ρP := ENNReal.measurable_ofReal.comp
    (measurable_const.mul (Norm.measurable_interactionWeight _ _))
  have hcfg : Measurable (cfgOf : (Fin N → OneParticle d) → ParticleConfig d N) :=
    EuclidBulkCore.measurable_cfgOf_local
  have hP : ∀ H : ParticleConfig d N → ℝ≥0∞, Measurable H →
      ∫⁻ X, H X ∂wholeLaw d N s b β V =
        ∫⁻ Y, ρP (cfgOf Y) * H (cfgOf Y) ∂(Measure.pi fun _ : Fin N => σ) := by
    intro H hH
    change ∫⁻ X, H X ∂(Measure.map cfgOf (Measure.pi fun _ : Fin N => σ)).withDensity ρP = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hρm hH]
    exact lintegral_map (hρm.mul hH) hcfg
  have hq : Continuous (EuclidIBP.refDensity V) := by unfold EuclidIBP.refDensity; fun_prop
  have hfibm : ∀ n : ℕ, ∃ cH : ℝ≥0∞, ∀ g : ParticleConfig d n → ℝ≥0∞, Measurable g →
      ∫⁻ y, g y ∂((Measure.pi fun _ : Fin n => σ).map cfgOf) =
        cH * ∫⁻ y, ENNReal.ofReal (∏ a, EuclidIBP.refDensity V (ParticlePosition y a)) * g y := by
    intro n
    obtain ⟨cH, -, -, hc⟩ := EuclidBulkCore.configHaar_eq_smul (d := d) (N := n)
    refine ⟨cH, fun g hg => ?_⟩
    have h1 : (Measure.pi fun _ : Fin n => σ).map cfgOf = ConfigurationReference d n σ := rfl
    have hρ'm : Measurable fun y : ParticleConfig d n =>
        ENNReal.ofReal (∏ a, EuclidIBP.refDensity V (ParticlePosition y a)) :=
      ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun a _ =>
        hq.measurable.comp (TagEuclid.measurable_particlePosition a))
    rw [h1, hσ, EuclidIBP.referenceLaw_eq,
      EuclidIBP.configurationReference_withDensity _ hq (EuclidIBP.refDensity_nonneg V), hc,
      withDensity_smul_measure, lintegral_smul_measure,
      lintegral_withDensity_eq_lintegral_mul _ hρ'm hg, smul_eq_mul]
    rfl
  -- the mobile-set decomposition
  set ind : Finset (Fin N) → (ParticleConfig d N → ℝ≥0∞) → ParticleConfig d N → ℝ≥0∞ :=
    fun S H => {X | mobileSet c ρ X = S}.indicator H with hind
  have hdec : ∀ H : ParticleConfig d N → ℝ≥0∞, ∀ X, H X = ∑ S : Finset (Fin N), ind S H X := by
    intro H X
    rw [Finset.sum_eq_single (mobileSet c ρ X)]
    · simp [hind]
    · intro S _ hS
      simp only [hind]
      exact Set.indicator_of_notMem (fun h => hS h.symm) _
    · simp
  have hindm : ∀ S H, Measurable H → Measurable (ind S H) := fun S H hH =>
    hH.indicator (measurableSet_mobileSet_eq c ρ S)
  have hsplit : ∀ H : ParticleConfig d N → ℝ≥0∞, Measurable H →
      ∫⁻ X, H X ∂wholeLaw d N s b β V = ∑ S : Finset (Fin N),
        ∫⁻ Y, ∫⁻ y, ρP (cfgOf (blkIns S Y y)) * ind S H (cfgOf (blkIns S Y y))
          ∂((Measure.pi fun _ : Fin S.card => σ).map cfgOf) ∂(Measure.pi fun _ : Fin N => σ) := by
    intro H hH
    rw [hP H hH]
    have e : ∀ Y : Fin N → OneParticle d, ρP (cfgOf Y) * H (cfgOf Y) =
        ∑ S : Finset (Fin N), ρP (cfgOf Y) * ind S H (cfgOf Y) := by
      intro Y; rw [← Finset.mul_sum, ← hdec]
    simp_rw [e]
    have hm : ∀ S, Measurable fun Y : Fin N → OneParticle d => ρP (cfgOf Y) * ind S H (cfgOf Y) :=
      fun S => (hρm.comp hcfg).mul ((hindm S H hH).comp hcfg)
    rw [lintegral_finsetSum _ fun S _ => hm S]
    refine Finset.sum_congr rfl fun S _ => ?_
    exact lintegral_pi_blkIns σ S (hm S)
  -- the inner integral
  have hinner : ∀ (S : Finset (Fin N)), ∃ K : ℝ≥0∞, ∀ (H : ParticleConfig d N → ℝ≥0∞),
      Measurable H → ∀ Y : Fin N → OneParticle d,
      ∫⁻ y, ρP (cfgOf (blkIns S Y y)) * ind S H (cfgOf (blkIns S Y y))
          ∂((Measure.pi fun _ : Fin S.card => σ).map cfgOf) =
        if (∀ k ∉ S, Y k ∉ closedCube c ρ) then
          K * ∫⁻ y in boxSet S.card c ρ, ENNReal.ofReal (fibW s b β V S Y y) *
            H (cfgOf (blkIns S Y y))
        else 0 := by
    intro S
    obtain ⟨cH, hcH⟩ := hfibm S.card
    refine ⟨cH * ENNReal.ofReal (Zv ^ S.card * Zinv), fun H hH Y => ?_⟩
    have hgm : Measurable fun y : ParticleConfig d S.card =>
        ρP (cfgOf (blkIns S Y y)) * ind S H (cfgOf (blkIns S Y y)) :=
      ((hρm.comp hcfg).mul ((hindm S H hH).comp hcfg)).comp (measurable_blkIns_left S Y)
    rw [hcH _ hgm]
    have hind' : ∀ y, ind S H (cfgOf (blkIns S Y y)) =
        if y ∈ boxSet S.card c ρ ∧ (∀ k ∉ S, Y k ∉ closedCube c ρ) then
          H (cfgOf (blkIns S Y y)) else 0 := by
      intro y
      simp only [hind, Set.indicator, Set.mem_ofPred_eq, mobileSet_blkIns_eq_iff]
    split_ifs with hext
    · have hbox := measurableSet_boxSet (n := S.card) c ρ
      rw [mul_assoc]
      congr 1
      rw [← lintegral_indicator hbox, ← lintegral_const_mul]
      · refine lintegral_congr_ae ?_
        have hnull : ∀ᵐ y ∂(volume : Measure (ParticleConfig d S.card)),
            y ∉ CollisionSet d S.card :=
          measure_eq_zero_iff_ae_notMem.1 (EuclidBulkCore.volume_collision_null hd)
        filter_upwards [hnull] with y hyc
        rw [hind' y]
        by_cases hy : y ∈ boxSet S.card c ρ
        · rw [if_pos ⟨hy, hext⟩, Set.indicator_of_mem hy]
          have key : ENNReal.ofReal (∏ a, EuclidIBP.refDensity V (ParticlePosition y a)) *
              ρP (cfgOf (blkIns S Y y)) =
              ENNReal.ofReal (Zv ^ S.card * Zinv) * ENNReal.ofReal (fibW s b β V S Y y) := by
            rw [hρP, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun a _ =>
                EuclidIBP.refDensity_nonneg V _),
              ← ENNReal.ofReal_mul (by positivity), prod_refDensity,
              ← interactionWeight_blkIns hs hb hβ V hy hext hyc]
            congr 1
            ring
          rw [← mul_assoc, key, mul_assoc]
        · rw [if_neg (fun h => hy h.1), Set.indicator_of_notMem hy, mul_zero, mul_zero, mul_zero]
      · exact (((ENNReal.measurable_ofReal.comp (measurable_fibW s b β hVc.measurable S Y)).mul
          (hH.comp (hcfg.comp (measurable_blkIns_left S Y)))).indicator hbox)
    · have h0 : ∫⁻ y, ENNReal.ofReal (∏ a, EuclidIBP.refDensity V (ParticlePosition y a)) *
          (ρP (cfgOf (blkIns S Y y)) * ind S H (cfgOf (blkIns S Y y))) = 0 := by
        refine (lintegral_congr fun y => ?_).trans lintegral_zero
        rw [hind' y, if_neg (fun h => hext h.2), mul_zero, mul_zero]
      rw [h0, mul_zero]
  rw [hsplit H₁ hH₁, hsplit H₂ hH₂]
  refine Finset.sum_le_sum fun S _ => lintegral_mono fun Y => ?_
  obtain ⟨K, hK⟩ := hinner S
  rw [hK H₁ hH₁ Y, hK H₂ hH₂ Y]
  split_ifs with hext
  · exact mul_le_mul_of_nonneg_left (hfib S Y hext) bot_le
  · exact le_rfl

end RieszPoincare.Providers.WholeMicroLevel
