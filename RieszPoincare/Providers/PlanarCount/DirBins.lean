module

public import RieszPoincare.Providers.PlanarCount.DirAux

@[expose] public section

/-!
# Null sets and the projected bins (App. B, `lm:count`, bins `I_ℓ`)

* `ae_coord_ne_const`, `ae_offGrid`, `ae_coord_distinct`: a.e. the `k₀`-coordinates are pairwise
  distinct and avoid the grid `ℤ/J` ("exact projected ties have Lebesgue measure zero");
* `oCoord_injective`, `oCoord_not_mem_binGrid`;
* `binMax_le_binCount`: off the grid, `n_*` (with the bins of `PlanarMain.Defs`) is the
  occupation of one bin of the oriented coordinates (a reflection of the bins when `o = -1`).
-/

set_option autoImplicit false

open MeasureTheory Set Filter Finset
open scoped ENNReal ContDiff Topology
open RieszPoincare.Providers.Planar (binIndex)

namespace RieszPoincare.Providers.PlanarCount

variable {d N : ℕ}

theorem ae_coord_ne_const (j : Fin N) (m : Fin d) (c : UnitAddCircle) :
    ∀ᵐ X : Configuration d N, X j m ≠ c := by
  have hS : MeasurableSet {X : Configuration d N | X j m = c} :=
    measurableSet_eq_fun ((measurable_pi_apply m).comp (measurable_pi_apply j)) measurable_const
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [← lintegral_indicator_one hS,
    lintegral_eq_lintegral_circle_line ((measurable_one.indicator hS)) j m]
  have : ∀ X : Configuration d N, ∫⁻ θ : UnitAddCircle,
      {X : Configuration d N | X j m = c}.indicator 1 (lineCfg X j m θ) = 0 := by
    intro X
    have hset : ∀ θ : UnitAddCircle,
        {X : Configuration d N | X j m = c}.indicator (1 : Configuration d N → ℝ≥0∞)
          (lineCfg X j m θ) = ({c} : Set UnitAddCircle).indicator 1 θ := by
      intro θ
      simp only [Set.indicator, Set.mem_setOf_eq, Set.mem_singleton_iff, lineCfg_apply_self,
        Pi.one_apply, Function.update_self]
    simp only [hset]
    rw [lintegral_indicator_one (measurableSet_singleton _)]
    exact measure_singleton _
  simp [this]

theorem ae_offGrid (J : ℕ) (k₀ : Fin d) :
    ∀ᵐ X : Configuration d N, ∀ j : Fin N, ∀ z : ℤ,
      X j k₀ ≠ (((z : ℝ) / J : ℝ) : UnitAddCircle) := by
  rw [ae_all_iff]; intro j
  rw [ae_all_iff]; intro z
  exact ae_coord_ne_const j k₀ _

theorem ae_coord_distinct (k₀ : Fin d) :
    ∀ᵐ X : Configuration d N, ∀ a b : Fin N, a ≠ b → X a k₀ ≠ X b k₀ := by
  rw [ae_all_iff]; intro a
  rw [ae_all_iff]; intro b
  by_cases hab : a = b
  · exact Eventually.of_forall fun X h => absurd hab h
  · exact (ae_coord_ne hab k₀).mono fun X hX _ => hX

lemma rep_mem (θ : UnitAddCircle) :
    0 ≤ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) ∧ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) < 1 := by
  have := (AddCircle.equivIco (1 : ℝ) 0 θ).2
  simp only [Set.mem_Ico, zero_add] at this
  exact this

theorem oCoord_injective {o : ℝ} (ho : o = 1 ∨ o = -1) (k₀ : Fin d) (X : Configuration d N)
    (h : ∀ a b : Fin N, a ≠ b → X a k₀ ≠ X b k₀) : Function.Injective (oCoord o k₀ X) := by
  intro a b hab
  by_contra hne
  apply h a b hne
  unfold oCoord at hab
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 hab
  set ra := (AddCircle.equivIco (1 : ℝ) 0 (X a k₀) : ℝ)
  set rb := (AddCircle.equivIco (1 : ℝ) 0 (X b k₀) : ℝ)
  have hra := rep_mem (X a k₀)
  have hrb := rep_mem (X b k₀)
  have hdiff : ra - rb = o * z := by
    rcases ho with rfl | rfl
    · linarith
    · linarith
  have hz0 : z = 0 := by
    have h1 : |(z : ℝ)| < 1 := by
      have : |ra - rb| < 1 := by rw [abs_lt]; constructor <;> linarith
      rw [hdiff] at this
      rcases ho with rfl | rfl <;> simpa using this
    have : |z| < 1 := by exact_mod_cast h1
    rcases abs_lt.1 this with ⟨h2, h3⟩
    omega
  have hreq : ra = rb := by rw [hz0] at hdiff; simp at hdiff; linarith
  have e1 : ((ra : ℝ) : UnitAddCircle) = X a k₀ := AddCircle.coe_equivIco
  have e2 : ((rb : ℝ) : UnitAddCircle) = X b k₀ := AddCircle.coe_equivIco
  rw [← e1, ← e2, hreq]

lemma rep_mul_not_int {J : ℕ} {θ : UnitAddCircle} (hθ : ∀ z : ℤ, θ ≠ (((z : ℝ) / J : ℝ) : UnitAddCircle))
    (hJ : 0 < J) (z : ℤ) : (J : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) ≠ z := by
  intro h
  apply hθ z
  have e1 : (((AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) : ℝ) : UnitAddCircle) = θ := AddCircle.coe_equivIco
  rw [← e1]
  congr 1
  have hJ' : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  rw [← h, mul_div_cancel_left₀ _ hJ']

theorem oCoord_not_mem_binGrid {o : ℝ} (ho : o = 1 ∨ o = -1) (k₀ : Fin d) (X : Configuration d N)
    {J : ℕ} (hJ : 0 < J) (j : Fin N)
    (h : ∀ z : ℤ, X j k₀ ≠ (((z : ℝ) / J : ℝ) : UnitAddCircle)) :
    oCoord o k₀ X j ∉ binGrid J := by
  rintro ⟨z, hz⟩
  have hJ' : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  obtain ⟨r, hr⟩ : ∃ r, r = (AddCircle.equivIco (1 : ℝ) 0 (X j k₀) : ℝ) := ⟨_, rfl⟩
  have hfr : Int.fract (o * r) = z / J := by rw [hr]; exact hz.symm
  rw [Int.fract] at hfr
  have hz' : (z : ℝ) = J * (o * r - ⌊o * r⌋) := by rw [hfr]; field_simp
  -- `J r = o (z + J ⌊o r⌋)` is an integer
  apply rep_mul_not_int h hJ (if o = 1 then z + J * ⌊o * r⌋ else -(z + J * ⌊o * r⌋))
  rw [← hr]
  rcases ho with rfl | rfl
  · simp only [if_true]; push_cast; linarith
  · simp only [show (-1 : ℝ) ≠ 1 by norm_num, if_false]; push_cast; linarith

/-- Off the grid, the bin of `t_j` is the (possibly reflected) bin of `x_{j,k₀}`. -/
theorem binIndex_oCoord {o : ℝ} (ho : o = 1 ∨ o = -1) (k₀ : Fin d) (X : Configuration d N)
    {J : ℕ} [NeZero J] (j : Fin N) (h : ∀ z : ℤ, X j k₀ ≠ (((z : ℝ) / J : ℝ) : UnitAddCircle))
    (ℓ : ℕ) (hℓ : RieszPoincare.Providers.PlanarMain.binIdx J (X j k₀) = (ℓ : ℤ)) :
    ((binIndex J (oCoord o k₀ X j) : ℕ) = if o = 1 then ℓ else J - 1 - ℓ) := by
  have hJ : 0 < J := NeZero.pos J
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  set r := (AddCircle.equivIco (1 : ℝ) 0 (X j k₀) : ℝ) with hrdef
  have hr := rep_mem (X j k₀)
  unfold RieszPoincare.Providers.PlanarMain.binIdx at hℓ
  rw [← hrdef, Int.floor_eq_iff] at hℓ
  push_cast at hℓ
  have hne : (J : ℝ) * r ≠ ℓ := by exact_mod_cast rep_mul_not_int h hJ ℓ
  have hlo : (ℓ : ℝ) < J * r := lt_of_le_of_ne hℓ.1 (Ne.symm hne)
  have hJl : ℓ + 1 ≤ J := by
    have : (ℓ : ℝ) < J := by nlinarith [hr.2]
    exact_mod_cast this
  have hbin := RieszPoincare.Providers.Planar.binIndex_spec J (oCoord o k₀ X j)
    (oCoord_mem o k₀ X j).1 (oCoord_mem o k₀ X j).2
  rcases ho with rfl | rfl
  · simp only [if_true]
    have ht : oCoord 1 k₀ X j = r := by
      unfold oCoord; rw [one_mul, Int.fract_eq_self.2 hr]
    rw [ht] at hbin
    have h1 : (binIndex J r : ℕ) < ℓ + 1 := by
      have : ((binIndex J r : ℕ) : ℝ) < ℓ + 1 := by linarith [hbin.1, hℓ.2]
      exact_mod_cast this
    have h2 : ℓ < (binIndex J r : ℕ) + 1 := by
      have : (ℓ : ℝ) < (binIndex J r : ℕ) + 1 := by linarith [hbin.2, hℓ.1]
      exact_mod_cast this
    rw [ht]; omega
  · simp only [show (-1 : ℝ) ≠ 1 by norm_num, if_false]
    have hr0 : r ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hlo; exact absurd hlo (not_lt.2 (Nat.cast_nonneg ℓ))
    have ht : oCoord (-1) k₀ X j = 1 - r := by
      unfold oCoord
      rw [neg_one_mul, Int.fract_neg, Int.fract_eq_self.2 hr]
      rw [Int.fract_eq_self.2 hr]; exact hr0
    rw [ht] at hbin
    have hJl' : ((J - 1 - ℓ : ℕ) : ℝ) = J - 1 - ℓ := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have h1 : (binIndex J (1 - r) : ℕ) < J - 1 - ℓ + 1 := by
      have : ((binIndex J (1 - r) : ℕ) : ℝ) < ((J - 1 - ℓ : ℕ) : ℝ) + 1 := by
        rw [hJl']; nlinarith [hbin.1]
      exact_mod_cast this
    have h2 : J - 1 - ℓ < (binIndex J (1 - r) : ℕ) + 1 := by
      have : ((J - 1 - ℓ : ℕ) : ℝ) < ((binIndex J (1 - r) : ℕ) : ℝ) + 1 := by
        rw [hJl']; nlinarith [hbin.2]
      exact_mod_cast this
    rw [ht]; omega

/-- Off the grid, `n_* ≤ n_{ℓ₀}` for an oriented bin `ℓ₀`. -/
theorem binMax_le_binCount {o : ℝ} (ho : o = 1 ∨ o = -1) (k₀ : Fin d) (X : Configuration d N)
    {J : ℕ} [NeZero J] (h : ∀ j : Fin N, ∀ z : ℤ, X j k₀ ≠ (((z : ℝ) / J : ℝ) : UnitAddCircle)) :
    ∃ ℓ₀ : Fin J, (RieszPoincare.Providers.PlanarMain.binMax J k₀ X : ℝ) ≤
      RieszPoincare.Providers.Planar.binCount (fun k => binIndex J (oCoord o k₀ X k)) ℓ₀ := by
  have hJ : 0 < J := NeZero.pos J
  obtain ⟨ℓ, hℓmem, hℓ⟩ := Finset.exists_mem_eq_sup (Finset.range J)
    (Finset.nonempty_range_iff.2 hJ.ne') (fun ℓ => RieszPoincare.Providers.PlanarMain.binCount J k₀ X ℓ)
  have hℓJ : ℓ < J := Finset.mem_range.1 hℓmem
  refine ⟨⟨if o = 1 then ℓ else J - 1 - ℓ, by split_ifs <;> omega⟩, ?_⟩
  unfold RieszPoincare.Providers.PlanarMain.binMax
  rw [hℓ]
  unfold RieszPoincare.Providers.PlanarMain.binCount RieszPoincare.Providers.Planar.binCount
  exact_mod_cast Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact Fin.ext (binIndex_oCoord ho k₀ X i (h i) ℓ hi)

end RieszPoincare.Providers.PlanarCount
