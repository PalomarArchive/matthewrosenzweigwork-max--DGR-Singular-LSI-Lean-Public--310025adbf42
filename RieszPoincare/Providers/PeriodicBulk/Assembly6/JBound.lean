module

/-
`prop:periodic-bulk#replacement-to-gradient` (App. A, L4867–L4873):

> In `P(𝒢_N) J(f)`, discard the old–new interaction and the insertion restrictions, retaining
> only admissibility of `Y = X_{-i}`. The old tag then has its unrestricted law `ν_Y`, and the new
> endpoint measure is `Z_Y ν_Y` with `Z_Y ≤ 1`. The resulting upper bound is the last displayed
> left side [`∑_i ∫_{Y adm} Var_{ν_Y} f dP_{-i}(Y)`].

INTERNAL PROVIDER STATEMENTS (no frozen counterpart).

* `lintegral_double_eq_two_var`: `∫∫ |φ(z) - φ(x)|² dν dν = 2 Var_ν φ` (bounded `φ`);
* `tagWeightG_le_div`: `q(z) e^{-U^G_Y(z)} ≤ dν_Y/dm (z)`, from `Z_Y ≤ 1` (`tagZG_le_one`);
* `slot_J_le`: for one slot `i`,
  `∫ ρ* b |F(X^{i→z}) - F(X)|² dσ^{⊗N} dσ ≤ κ₀ · 2 ∫ 1_{Y adm} Var_{ν_Y} f dP`,
  where `P* = κ₀ • P|_{𝒢_N}` (`pstar_eq_smul_restrict`).
-/
public import RieszPoincare.Providers.PeriodicBulk.Assembly6.Bridge
public import RieszPoincare.Providers.PeriodicBulk.Assembly5.LocalBlock

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly6

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal
open RieszPoincare.Providers.PeriodicBulk RieszPoincare.Providers.PeriodicBulk.Assembly2
  RieszPoincare.Providers.PeriodicBulk.Assembly3 RieszPoincare.Providers.PeriodicBulk.Assembly4
  RieszPoincare.Providers.PeriodicBulk.Assembly5

attribute [local instance] torusAdmDec

/-- **The complete-refresh form is twice the variance**: `∫∫ |φ(z) - φ(x)|² dν dν = 2 Var_ν φ`. -/
lemma lintegral_double_eq_two_var {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {φ : Ω → ℝ} (hφm : Measurable φ) {C : ℝ} (hC : ∀ x, |φ x| ≤ C) :
    ∫⁻ x, ∫⁻ z, ENNReal.ofReal ((φ z - φ x) ^ 2) ∂ν ∂ν = ENNReal.ofReal (2 * Var[φ; ν]) := by
  have hb : ∀ x z, (φ z - φ x) ^ 2 ≤ (2 * C) ^ 2 := fun x z => by
    have h1 : |φ z - φ x| ≤ 2 * C := abs_le.2
      ⟨by linarith [abs_le.1 (hC x), abs_le.1 (hC z)], by linarith [abs_le.1 (hC x), abs_le.1 (hC z)]⟩
    calc (φ z - φ x) ^ 2 = |φ z - φ x| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * C) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hφi : Integrable φ ν := Integrable.of_bound hφm.aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
  have hφ2 : Integrable (fun x => φ x ^ 2) ν := Integrable.of_bound
    (hφm.pow_const 2).aestronglyMeasurable (C ^ 2) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2)
  have hjm : Measurable fun p : Ω × Ω => (φ p.2 - φ p.1) ^ 2 :=
    ((hφm.comp measurable_snd).sub (hφm.comp measurable_fst)).pow_const 2
  have hin : ∀ x, Integrable (fun z => (φ z - φ x) ^ 2) ν := fun x =>
    Integrable.of_bound ((hφm.sub measurable_const).pow_const 2).aestronglyMeasurable
      ((2 * C) ^ 2) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hb x z)
  have hout : Integrable (fun x => ∫ z, (φ z - φ x) ^ 2 ∂ν) ν := by
    refine Integrable.of_bound
      (StronglyMeasurable.integral_prod_right' (ν := ν) hjm.stronglyMeasurable).aestronglyMeasurable
      ((2 * C) ^ 2) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z => sq_nonneg _)]
    calc ∫ z, (φ z - φ x) ^ 2 ∂ν ≤ ∫ _z, (2 * C) ^ 2 ∂ν :=
          integral_mono (hin x) (integrable_const _) fun z => hb x z
      _ = (2 * C) ^ 2 := by simp
  calc ∫⁻ x, ∫⁻ z, ENNReal.ofReal ((φ z - φ x) ^ 2) ∂ν ∂ν
      = ∫⁻ x, ENNReal.ofReal (∫ z, (φ z - φ x) ^ 2 ∂ν) ∂ν :=
        lintegral_congr fun x => (ofReal_integral_eq_lintegral_ofReal (hin x)
          (ae_of_all _ fun z => sq_nonneg _)).symm
    _ = ENNReal.ofReal (∫ x, ∫ z, (φ z - φ x) ^ 2 ∂ν ∂ν) :=
        (ofReal_integral_eq_lintegral_ofReal hout
          (ae_of_all _ fun x => integral_nonneg fun z => sq_nonneg _)).symm
    _ = ENNReal.ofReal (2 * Var[φ; ν]) := by
        congr 1
        have h := double_cube_eq ν (Q := Set.univ) hφi hφ2
        simp only [Measure.restrict_univ, probReal_univ, mul_one, div_one] at h
        rw [variance_eq_integral hφm.aemeasurable, ← h]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only
        ring

variable {d N : ℕ}

/-- `q(z) e^{-U^G_Y(z)} ≤ dν_Y/dm (z)` (from `Z_Y ≤ 1`, L4869–L4871). -/
lemma tagWeightG_le_div (g q : UnitAddTorus (Fin d) → ℝ) (hgm : Measurable g) (c : ℝ)
    (hc : 0 ≤ c) (hgl : ∀ x, -c ≤ g x) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x)
    (hq1 : ∫ x, q x = 1) (β : ℝ) (hβ : 0 ≤ β) (i : Fin N) (X : Configuration d N)
    (z : UnitAddTorus (Fin d)) :
    tagWeightG g q β c i X z ≤ tagWeight g q β i X z / ∫ y, tagWeight g q β i X y := by
  have hqi : Integrable q (volume : Measure (UnitAddTorus (Fin d))) := by
    by_contra h; rw [integral_undef h] at hq1; exact zero_ne_one hq1
  have hZ := tagZ_pos g q hgm c hc hgl hqm hq0 β hβ hqi (by rw [hq1]; exact one_pos) i X
  set E := Real.exp (-(β / N * ((univ.erase i).card * c)))
  have hG1 := tagZG_le_one g q hgm c hgl hqm hq0 hq1 β hβ i X
  have heq : ∀ y, tagWeightG g q β c i X y = E * tagWeight g q β i X y := fun y =>
    tagWeightG_eq g q β c i X y
  simp_rw [heq] at hG1
  rw [integral_const_mul] at hG1
  rw [heq, le_div_iff₀ hZ]
  have hT := tagWeight_nonneg g q hq0 β i X z
  calc E * tagWeight g q β i X z * ∫ y, tagWeight g q β i X y
      = (E * ∫ y, tagWeight g q β i X y) * tagWeight g q β i X z := by ring
    _ ≤ 1 * tagWeight g q β i X z := mul_le_mul_of_nonneg_right hG1 hT
    _ = tagWeight g q β i X z := one_mul _

/-- The integrand of `J` restricted to one slot, bounded pointwise (L4867–L4871): drop the
old–new interaction `G(z, x_i) ≥ 0`, the insertion indicator, and keep only `adm X_{-i}`. -/
lemma slot_pointwise {s κ : ℝ} (hg : ∀ x, RieszKernel d s κ 0 (-x) = RieszKernel d s κ 0 x)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hgl : ∀ x, -c₀ ≤ RieszKernel d s κ 0 x) {q : UnitAddTorus (Fin d) → ℝ}
    (hgm : Measurable (RieszKernel d s κ 0)) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x)
    (hq1 : ∫ x, q x = 1) {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (J : ℕ) (K : ℝ) (M : ℕ) (u : ℝ)
    {Zc : ℝ} (hZc : 0 ≤ Zc) (f : Configuration d (n + 1) → ℝ) (i : Fin (n + 1))
    (X : Configuration d (n + 1)) (z : UnitAddTorus (Fin d)) :
    (∏ j, q (X j)) * q z * (Zc * gibbsRho (torusG d s κ c₀) (β / ((n + 1 : ℕ) : ℝ))
        (torusAdm d J K M (n + 1) u) X * gibbsB (torusG d s κ c₀) (β / ((n + 1 : ℕ) : ℝ))
        (torusAdm d J K M (n + 1) u) (X, z) * incr f i (X, z) ^ 2) ≤
      Zc * torusCst (n + 1) β c₀ * GibbsWeight (RieszKernel d s κ 0) q β X *
        ({X : Configuration d (n + 1) | torusAdm d J K M (n + 1) u n
          (fun l => X (i.succAbove l))}.indicator 1 X) *
        (tagWeight (RieszKernel d s κ 0) q β i X z /
          ∫ y, tagWeight (RieszKernel d s κ 0) q β i X y) *
        (f (Function.update X i z) - f X) ^ 2 := by
  set g := RieszKernel d s κ 0
  set a : ℝ := β / ((n + 1 : ℕ) : ℝ)
  have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have ha : 0 ≤ a := div_nonneg hβ hNpos.le
  have hprod := prod_mul_gibbsRho hg c₀ q β J K M u (Nat.succ_pos n) X
  have hW0 : 0 ≤ GibbsWeight g q β X :=
    mul_nonneg (Real.exp_pos _).le (prod_nonneg fun j _ => hq0 _)
  have hcst := (torusCst_pos (n + 1) β c₀).le
  -- the admissibility indicator
  have hadm : (if torusAdm d J K M (n + 1) u (n + 1) X then (1 : ℝ) else 0) ≤
      {X : Configuration d (n + 1) | torusAdm d J K M (n + 1) u n
        (fun l => X (i.succAbove l))}.indicator 1 X := by
    split_ifs with h
    · rw [Set.indicator_of_mem (torusAdm_comp i.succAbove (Fin.succAbove_right_injective) h)]
      rfl
    · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  -- the rate: `q(z) b(X, z) ≤ q(z) e^{-U^G_Y(z)} ≤ dν_Y/dm`
  have hrate : q z * gibbsB (torusG d s κ c₀) a (torusAdm d J K M (n + 1) u) (X, z) ≤
      tagWeight g q β i X z / ∫ y, tagWeight g q β i X y := by
    refine le_trans ?_ (tagWeightG_le_div g q hgm c₀ hc₀ hgl hqm hq0 hq1 β hβ i X z)
    unfold gibbsB tagWeightG
    refine mul_le_mul_of_nonneg_left ?_ (hq0 z)
    have hsum : ∑ j, torusG d s κ c₀ z (X j) =
        torusG d s κ c₀ z (X i) + ∑ j ∈ univ.erase i, (g (z - X j) + c₀) :=
      (add_sum_erase univ _ (mem_univ i)).symm
    have hGi : 0 ≤ torusG d s κ c₀ z (X i) := by
      unfold torusG; linarith [hgl (z - X i)]
    rw [hsum]
    have hind : (if torusAdm d J K M (n + 1) u (n + 1 + 1) (addPt X z) then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    calc Real.exp (-a * (torusG d s κ c₀ z (X i) + ∑ j ∈ univ.erase i, (g (z - X j) + c₀))) *
          (if torusAdm d J K M (n + 1) u (n + 1 + 1) (addPt X z) then (1 : ℝ) else 0)
        ≤ Real.exp (-a * (torusG d s κ c₀ z (X i) + ∑ j ∈ univ.erase i, (g (z - X j) + c₀))) * 1 :=
          mul_le_mul_of_nonneg_left hind (Real.exp_pos _).le
      _ ≤ Real.exp (-(β / ((n + 1 : ℕ) : ℝ) * ∑ j ∈ univ.erase i, (g (z - X j) + c₀))) := by
          rw [mul_one]
          refine Real.exp_le_exp.2 ?_
          have := mul_nonneg ha hGi
          simp only [a] at this ⊢
          nlinarith
  have hb0 : 0 ≤ gibbsB (torusG d s κ c₀) a (torusAdm d J K M (n + 1) u) (X, z) := by
    unfold gibbsB; split_ifs <;> positivity
  have hincr : incr f i (X, z) = f (Function.update X i z) - f X := rfl
  calc (∏ j, q (X j)) * q z * (Zc * gibbsRho (torusG d s κ c₀) a
        (torusAdm d J K M (n + 1) u) X * gibbsB (torusG d s κ c₀) a
        (torusAdm d J K M (n + 1) u) (X, z) * incr f i (X, z) ^ 2)
      = Zc * ((∏ j, q (X j)) * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M (n + 1) u) X) *
          (q z * gibbsB (torusG d s κ c₀) a (torusAdm d J K M (n + 1) u) (X, z)) *
          (f (Function.update X i z) - f X) ^ 2 := by rw [hincr]; ring
    _ = Zc * torusCst (n + 1) β c₀ * GibbsWeight g q β X *
          (if torusAdm d J K M (n + 1) u (n + 1) X then (1 : ℝ) else 0) *
          (q z * gibbsB (torusG d s κ c₀) a (torusAdm d J K M (n + 1) u) (X, z)) *
          (f (Function.update X i z) - f X) ^ 2 := by rw [hprod]; ring
    _ ≤ _ := by
        have hind0 : 0 ≤ {X : Configuration d (n + 1) | torusAdm d J K M (n + 1) u n
            (fun l => X (i.succAbove l))}.indicator (1 : Configuration d (n + 1) → ℝ) X :=
          Set.indicator_nonneg (fun _ _ => zero_le_one) _
        gcongr
        · exact mul_nonneg (hq0 z) hb0

/-- **`prop:periodic-bulk#replacement-to-gradient`, one slot** (L4867–L4871): with
`P* = Zc e^{-aE_G} 1_{𝒢_N} σ^{⊗N} = κ₀ • P|_{𝒢_N}`, `κ₀ = Zc e^{-a c₀ N(N-1)/2} ∫ GibbsWeight`,
`∫ ρ* b |F(X^{i→z}) - F(X)|² dσ^{⊗N} dσ ≤ κ₀ · 2 ∫ 1_{X_{-i} adm} Var_{ν_{X_{-i}}} f dP`. -/
theorem slot_J_le {s κ : ℝ} (hgm : Measurable (RieszKernel d s κ 0))
    (hg : ∀ x, RieszKernel d s κ 0 (-x) = RieszKernel d s κ 0 x)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hgl : ∀ x, -c₀ ≤ RieszKernel d s κ 0 x) {q : UnitAddTorus (Fin d) → ℝ}
    (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x) {Q : ℝ} (hqQ : ∀ x, q x ≤ Q)
    (hq1 : ∫ x, q x = 1) {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (J : ℕ) (K : ℝ) (M : ℕ) (u : ℝ)
    {Zc : ℝ} (hZc : 0 ≤ Zc) {f : Configuration d (n + 1) → ℝ} (hfm : Measurable f) {Cf : ℝ}
    (hfC : ∀ X, |f X| ≤ Cf) (i : Fin (n + 1)) :
    ∫⁻ p, ENNReal.ofReal (Zc * gibbsRho (torusG d s κ c₀) (β / ((n + 1 : ℕ) : ℝ))
        (torusAdm d J K M (n + 1) u) p.1 * gibbsB (torusG d s κ c₀) (β / ((n + 1 : ℕ) : ℝ))
        (torusAdm d J K M (n + 1) u) p * incr f i p ^ 2)
      ∂((Measure.pi fun _ : Fin (n + 1) => (volume : Measure (UnitAddTorus (Fin d))).withDensity
          fun x => ENNReal.ofReal (q x)).prod
        ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x))) ≤
      ENNReal.ofReal (Zc * torusCst (n + 1) β c₀ *
          ∫ Y, GibbsWeight (RieszKernel d s κ 0) q β Y
            ∂(volume : Measure (Configuration d (n + 1)))) *
        (2 * ∫⁻ X, ENNReal.ofReal ({X : Configuration d (n + 1) |
            torusAdm d J K M (n + 1) u n (fun l => X (i.succAbove l))}.indicator
            (fun X => Var[fun x => f (Function.update X i x); tagLaw (RieszKernel d s κ 0) q β i X])
            X) ∂(CanonicalLaw (RieszKernel d s κ 0) q β)) := by
  set g := RieszKernel d s κ 0 with hgdef
  set a : ℝ := β / ((n + 1 : ℕ) : ℝ) with hadef
  have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have ha : 0 ≤ a := div_nonneg hβ hNpos.le
  set A : Set (Configuration d (n + 1)) :=
    {X | torusAdm d J K M (n + 1) u n (fun l => X (i.succAbove l))} with hAdef
  have hA : MeasurableSet A := measurableSet_torusAdm_comp J K M u i.succAbove
  set W := ∫ Y, GibbsWeight g q β Y ∂(volume : Measure (Configuration d (n + 1))) with hWdef
  have hqi : Integrable q (volume : Measure (UnitAddTorus (Fin d))) := by
    by_contra h; rw [integral_undef h] at hq1; exact zero_ne_one hq1
  have hq1' : 0 < ∫ x, q x := by rw [hq1]; exact one_pos
  have hW : 0 < W :=
    (Misc.gibbsWeight_normalizer_of_pos (N := n + 1) g q hgm c₀ hc₀ hgl hq0 hq1' β hβ).2.1
  have hGWm : Measurable (GibbsWeight (N := n + 1) g q β) :=
    RieszPoincare.Providers.TorusKernel.gibbsWeight_measurable g q hgm hqm β
  have hW0 : ∀ X, 0 ≤ GibbsWeight (N := n + 1) g q β X := fun X =>
    mul_nonneg (Real.exp_pos _).le (prod_nonneg fun j _ => hq0 _)
  set c : ℝ := Zc * torusCst (n + 1) β c₀ with hcdef
  have hc : 0 ≤ c := mul_nonneg hZc (torusCst_pos _ _ _).le
  set T := tagWeight g q β i with hTdef
  have hTm := measurable_tagWeight g q hgm hqm β i
  have hZtm := measurable_tagZ g q hgm hqm β i
  have hT0 : ∀ X x, 0 ≤ T X x := tagWeight_nonneg g q hq0 β i
  have hZt0 : ∀ X, 0 < ∫ y, T X y := fun X => tagZ_pos g q hgm c₀ hc₀ hgl hqm hq0 β hβ hqi hq1' i X
  -- measurability of the integrand of `J`
  have hGm : Measurable fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      torusG d s κ c₀ p.1 p.2 := by
    unfold torusG; exact (hgm.comp (measurable_fst.sub measurable_snd)).add_const c₀
  have hadm : ∀ m, MeasurableSet {Y : Fin m → UnitAddTorus (Fin d) |
      torusAdm d J K M (n + 1) u m Y} := fun m =>
    measurableSet_occAdm (torusIdx d) (measurable_torusIdx d) J (torusCap K M (n + 1) u) m
  have hρm := measurable_gibbsRho (N := n + 1) (torusG d s κ c₀) a (torusAdm d J K M (n + 1) u)
    hGm hadm Zc
  have hbm := measurable_gibbsB (N := n + 1) (torusG d s κ c₀) a (torusAdm d J K M (n + 1) u)
    hGm hadm
  have hJm : Measurable fun p : Configuration d (n + 1) × UnitAddTorus (Fin d) =>
      ENNReal.ofReal (Zc * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M (n + 1) u) p.1 *
        gibbsB (torusG d s κ c₀) a (torusAdm d J K M (n + 1) u) p * incr f i p ^ 2) :=
    ENNReal.measurable_ofReal.comp (((hρm.comp measurable_fst).mul hbm).mul
      ((measurable_incr f hfm i).pow_const 2))
  have hqd : Measurable fun x : UnitAddTorus (Fin d) => ENNReal.ofReal (q x) :=
    ENNReal.measurable_ofReal.comp hqm
  have hpd : Measurable fun X : Configuration d (n + 1) => ENNReal.ofReal (∏ j, q (X j)) :=
    ENNReal.measurable_ofReal.comp
      (Finset.measurable_prod _ fun j _ => hqm.comp (measurable_pi_apply j))
  -- the dominating integrand
  set F : Configuration d (n + 1) × UnitAddTorus (Fin d) → ℝ := fun p =>
    c * GibbsWeight g q β p.1 * (A.indicator 1 p.1) * (T p.1 p.2 / ∫ y, T p.1 y) *
      (f (Function.update p.1 i p.2) - f p.1) ^ 2 with hFdef
  have hupd : Measurable fun p : Configuration d (n + 1) × UnitAddTorus (Fin d) =>
      Function.update p.1 i p.2 := measurable_update'
  have hFm : Measurable F := by
    refine ((((measurable_const.mul (hGWm.comp measurable_fst)).mul
      ((measurable_const.indicator hA).comp measurable_fst)).mul
      (hTm.div (hZtm.comp measurable_fst))).mul ?_)
    exact ((hfm.comp hupd).sub (hfm.comp measurable_fst)).pow_const 2
  -- Step 1: Haar densities, and the pointwise bound
  have step1 : ∫⁻ p, ENNReal.ofReal (Zc * gibbsRho (torusG d s κ c₀) a
        (torusAdm d J K M (n + 1) u) p.1 * gibbsB (torusG d s κ c₀) a
        (torusAdm d J K M (n + 1) u) p * incr f i p ^ 2)
      ∂((Measure.pi fun _ : Fin (n + 1) => (volume : Measure (UnitAddTorus (Fin d))).withDensity
          fun x => ENNReal.ofReal (q x)).prod
        ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x))) ≤
      ∫⁻ p, ENNReal.ofReal (F p)
        ∂((volume : Measure (Configuration d (n + 1))).prod
          (volume : Measure (UnitAddTorus (Fin d)))) := by
    have hdm : Measurable fun z : Configuration d (n + 1) × UnitAddTorus (Fin d) =>
        ENNReal.ofReal (∏ j, q (z.1 j)) * ENNReal.ofReal (q z.2) :=
      (hpd.comp measurable_fst).mul (hqd.comp measurable_snd)
    rw [pi_withDensity_ofReal _ hqm hq0 hqQ, ← volume_pi, prod_withDensity hpd hqd,
      lintegral_withDensity_eq_lintegral_mul _ hdm hJm]
    refine lintegral_mono fun p => ?_
    simp only [Pi.mul_apply]
    have h0 : 0 ≤ ∏ j, q (p.1 j) := prod_nonneg fun j _ => hq0 _
    rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (mul_nonneg h0 (hq0 _))]
    exact ENNReal.ofReal_le_ofReal (slot_pointwise hg hc₀ hgl hgm hqm hq0 hq1 hβ J K M u hZc f i
      p.1 p.2)
  -- Step 2: the dominating integral is `κ₀ ∫ H dP`
  set H : Configuration d (n + 1) → ℝ≥0∞ := A.indicator fun X =>
    ∫⁻ z, ENNReal.ofReal ((f (Function.update X i z) - f X) ^ 2) ∂(tagLaw g q β i X) with hHdef
  have hHm : Measurable H := by
    refine Measurable.indicator ?_ hA
    exact measurable_lintegral_tagLaw g q hgm hqm β i (G := fun p =>
      ENNReal.ofReal ((f (Function.update p.1 i p.2) - f p.1) ^ 2))
      (ENNReal.measurable_ofReal.comp (((hfm.comp hupd).sub (hfm.comp measurable_fst)).pow_const 2))
  have hP : ∀ G : Configuration d (n + 1) → ℝ≥0∞, ∫⁻ X, G X ∂(CanonicalLaw g q β) =
      ∫⁻ X, ENNReal.ofReal (GibbsWeight g q β X / W) * G X := by
    intro G
    unfold CanonicalLaw NormalizedTilt
    exact lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (ENNReal.measurable_ofReal.comp (hGWm.div_const _))
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) G
  have step2 : ∫⁻ p, ENNReal.ofReal (F p)
        ∂((volume : Measure (Configuration d (n + 1))).prod
          (volume : Measure (UnitAddTorus (Fin d)))) =
      ENNReal.ofReal (c * W) * ∫⁻ X, H X ∂(CanonicalLaw g q β) := by
    rw [lintegral_prod (fun p => ENNReal.ofReal (F p))
      (ENNReal.measurable_ofReal.comp hFm).aemeasurable, hP,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun X => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hc hW.le),
      show c * W * (GibbsWeight g q β X / W) = c * GibbsWeight g q β X by field_simp]
    by_cases hX : X ∈ A
    · simp only [H, F, Set.indicator_of_mem hX, Pi.one_apply, mul_one]
      rw [lintegral_tagLaw_eq g q hgm hqm β i X, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun z => ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hc (hW0 X)),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hc (hW0 X)) (div_nonneg (hT0 X z)
          (hZt0 X).le))]
    · simp only [H, F, Set.indicator_of_notMem hX, mul_zero, zero_mul, ENNReal.ofReal_zero,
        lintegral_zero]
  -- Step 3: the slot disintegration and the complete-refresh form
  have step3 : ∫⁻ X, H X ∂(CanonicalLaw g q β) ≤
      2 * ∫⁻ X, ENNReal.ofReal (A.indicator
        (fun X => Var[fun x => f (Function.update X i x); tagLaw g q β i X]) X)
        ∂(CanonicalLaw g q β) := by
    rw [lintegral_canonicalLaw_slot g q hgm hg c₀ hc₀ hgl hqm hq0 hqi hq1' β hβ i H hHm,
      ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    refine lintegral_mono fun X => le_of_eq ?_
    have hAupd : ∀ x, (Function.update X i x ∈ A ↔ X ∈ A) := fun x => by
      simp only [A, Set.mem_setOf_eq]
      have : (fun l => Function.update X i x (i.succAbove l)) = fun l => X (i.succAbove l) :=
        funext fun l => Function.update_of_ne (Fin.succAbove_ne i l) _ _
      rw [this]
    by_cases hX : X ∈ A
    · have hν := isProbabilityMeasure_tagLaw g q hgm c₀ hc₀ hgl hqm hq0 hq1 β hβ i X
      have hHx : ∀ x, H (Function.update X i x) = ∫⁻ z, ENNReal.ofReal
          ((f (Function.update X i z) - f (Function.update X i x)) ^ 2) ∂(tagLaw g q β i X) := by
        intro x
        simp only [H, Set.indicator_of_mem ((hAupd x).2 hX), tagLaw_update,
          Function.update_idem]
      simp_rw [hHx]
      rw [lintegral_double_eq_two_var (tagLaw g q β i X) (φ := fun x => f (Function.update X i x))
        (hfm.comp (measurable_update X))
        (fun x => hfC _), Set.indicator_of_mem hX, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_ofNat]
    · have hHx : ∀ x, H (Function.update X i x) = 0 := fun x => by
        simp only [H, Set.indicator_of_notMem (mt (hAupd x).1 hX)]
      simp_rw [hHx, lintegral_zero]
      rw [Set.indicator_of_notMem hX, ENNReal.ofReal_zero, mul_zero]
  calc _ ≤ _ := step1
    _ = _ := step2
    _ ≤ ENNReal.ofReal (c * W) * (2 * ∫⁻ X, ENNReal.ofReal (A.indicator
        (fun X => Var[fun x => f (Function.update X i x); tagLaw g q β i X]) X)
        ∂(CanonicalLaw g q β)) := by gcongr

end RieszPoincare.Providers.PeriodicBulk.Assembly6
