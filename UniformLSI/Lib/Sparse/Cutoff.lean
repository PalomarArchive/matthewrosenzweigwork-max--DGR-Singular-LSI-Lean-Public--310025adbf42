module

public import Mathlib
public import UniformLSI.Lib.Sparse.Mollify
public import UniformLSI.Lib.PosSplit.ShortProfile

/-!
# The two cutoffs of `prop:sparse-jumps`

* `chiR ℓ`: a smooth radial pair cutoff, `= 1` on `ℓ ≤ r < 2ℓ`, vanishing (with its gradient)
  outside `ℓ/2 ≤ r ≤ 5ℓ/2`, gradient `≤ 4 C₁/ℓ`;
* `psiF X i j b ℓ`: a smooth cutoff in the position of label `i`, built from the other labels
  `k ≠ i, j` only, `= 1` where fewer than `b` of them are within `12ℓ`, vanishing (with its
  gradient) unless fewer than `b` are within `9ℓ`, gradient `≤ C₁/ℓ`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Sparse

open UniformLSI UniformLSI.Lib.Mobile UniformLSI.Lib.PosSplit

noncomputable section

variable {d N : ℕ}

theorem torusDist_le_sub_add (x y : Torus d) : torusDist x ≤ torusDist (x - y) + torusDist y := by
  have := torusDist_tri x y 0
  simpa only [sub_zero] using this

theorem measurable_torusDist : Measurable fun x : Torus d => torusDist x :=
  continuous_torusDist.measurable

/-! ### The radial cutoff -/

open Classical in
/-- `1{3ℓ/4 ≤ r < 9ℓ/4}`. -/
def annInd (ℓ : ℝ) (x : Torus d) : ℝ :=
  if 3 * ℓ / 4 ≤ torusDist x ∧ torusDist x < 9 * ℓ / 4 then 1 else 0

/-- The radial pair cutoff. -/
def chiR (ℓ : ℝ) : Torus d → ℝ := mol (ℓ / 4) (annInd ℓ)

theorem measurable_annInd (ℓ : ℝ) : Measurable (annInd (d := d) ℓ) := by
  classical
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_le measurable_const measurable_torusDist).inter
    (measurableSet_lt measurable_torusDist measurable_const)

theorem annInd_nonneg (ℓ : ℝ) (x : Torus d) : 0 ≤ annInd ℓ x := by
  unfold annInd; split_ifs <;> norm_num

theorem annInd_le_one (ℓ : ℝ) (x : Torus d) : annInd ℓ x ≤ 1 := by
  unfold annInd; split_ifs <;> norm_num

theorem abs_annInd_le (ℓ : ℝ) (x : Torus d) : |annInd ℓ x| ≤ 1 := by
  rw [abs_of_nonneg (annInd_nonneg ℓ x)]; exact annInd_le_one ℓ x

variable {ℓ : ℝ}

theorem chiR_nonneg (hℓ : 0 < ℓ) (x : Torus d) : 0 ≤ chiR ℓ x :=
  mol_nonneg (by positivity) (annInd_nonneg ℓ) x

theorem chiR_le_one (hℓ : 0 < ℓ) (x : Torus d) : chiR ℓ x ≤ 1 :=
  mol_le_one (by positivity) (measurable_annInd ℓ) (annInd_nonneg ℓ) (annInd_le_one ℓ) x

theorem chiR_eq_one (hℓ : 0 < ℓ) (hℓ2 : ℓ ≤ 2) {x : Torus d} (h1 : ℓ ≤ torusDist x)
    (h2 : torusDist x < 2 * ℓ) : chiR ℓ x = 1 := by
  refine mol_eq_of_ball (by positivity) (by linarith) fun y hy => ?_
  have a1 := torusDist_le_sub_add x y
  have a2 := torusDist_le_sub_add y x
  rw [torusDist_comm x y] at a1
  unfold annInd
  rw [ite_pos' ⟨by linarith, by linarith⟩]

theorem chiR_eq_zero (hℓ : 0 < ℓ) (hℓ2 : ℓ ≤ 2) {x : Torus d}
    (h : torusDist x < ℓ / 2 ∨ 5 * ℓ / 2 < torusDist x) : chiR ℓ x = 0 := by
  refine mol_eq_of_ball (by positivity) (by linarith) fun y hy => ?_
  have a1 := torusDist_le_sub_add x y
  have a2 := torusDist_le_sub_add y x
  rw [torusDist_comm x y] at a1
  unfold annInd
  rw [ite_neg']
  rintro ⟨b1, b2⟩
  rcases h with h | h <;> linarith

theorem contDiff_chiR (hℓ : 0 < ℓ) : ContDiff ℝ ∞ (chartFn (chiR (d := d) ℓ)) :=
  contDiff_chartFn_mol (by positivity) (measurable_annInd ℓ) (abs_annInd_le ℓ)

theorem norm_fderiv_chiR_le (hℓ : 0 < ℓ) (w : Eucl d) :
    ‖fderiv ℝ (chartFn (chiR (d := d) ℓ)) w‖ ≤ 4 * C1 d / ℓ := by
  have h := norm_fderiv_mol_le (δ := ℓ / 4) (by positivity) (measurable_annInd (d := d) ℓ)
    (abs_annInd_le ℓ) w
  have e : (ℓ / 4)⁻¹ * C1 d * 1 = 4 * C1 d / ℓ := by field_simp
  rw [e] at h
  exact h

theorem fderiv_chiR_eq_zero (hℓ : 0 < ℓ) (hℓ2 : ℓ ≤ 2) {w : Eucl d}
    (h : torusDist (liftE d w) < ℓ / 2 ∨ 5 * ℓ / 2 < torusDist (liftE d w)) :
    fderiv ℝ (chartFn (chiR (d := d) ℓ)) w = 0 := by
  have hc := continuous_torusDist_liftE d
  have hU : IsOpen {w' : Eucl d | torusDist (liftE d w') < ℓ / 2 ∨
      5 * ℓ / 2 < torusDist (liftE d w')} :=
    (isOpen_lt hc continuous_const).union (isOpen_lt continuous_const hc)
  have hev : chartFn (chiR (d := d) ℓ) =ᶠ[𝓝 w] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (hU.mem_nhds h) fun w' hw' => chiR_eq_zero hℓ hℓ2 hw'
  rw [hev.fderiv_eq, fderiv_const_apply]

theorem measurable_mol {δ : ℝ} {G : Torus d → ℝ} (hG : Measurable G) : Measurable (mol δ G) := by
  have h := measurable_mol_param (δ := δ) (fun (_ : Unit) => G) (hG.comp measurable_snd)
  exact h.comp (f := fun x : Torus d => ((), x)) (measurable_const.prodMk measurable_id)

theorem measurable_chiR (ℓ : ℝ) : Measurable (chiR (d := d) ℓ) :=
  measurable_mol (measurable_annInd ℓ)

/-! ### The neighbour-count cutoff -/

open Classical in
/-- `1{fewer than b labels k ≠ i, j within 11ℓ of y}`. -/
def fewInd (X : Config d N) (i j : Fin N) (b : ℕ) (ℓ : ℝ) (y : Torus d) : ℝ :=
  if (nearSet X i j y (11 * ℓ)).card < b then 1 else 0

/-- The smoothed count cutoff, as a function of the position of label `i`. -/
def psiF (X : Config d N) (i j : Fin N) (b : ℕ) (ℓ : ℝ) : Torus d → ℝ := mol ℓ (fewInd X i j b ℓ)

theorem fewInd_nonneg (X : Config d N) (i j : Fin N) (b : ℕ) (ℓ : ℝ) (y : Torus d) :
    0 ≤ fewInd X i j b ℓ y := by
  unfold fewInd; split_ifs <;> norm_num

theorem fewInd_le_one (X : Config d N) (i j : Fin N) (b : ℕ) (ℓ : ℝ) (y : Torus d) :
    fewInd X i j b ℓ y ≤ 1 := by
  unfold fewInd; split_ifs <;> norm_num

theorem abs_fewInd_le (X : Config d N) (i j : Fin N) (b : ℕ) (ℓ : ℝ) (y : Torus d) :
    |fewInd X i j b ℓ y| ≤ 1 := by
  rw [abs_of_nonneg (fewInd_nonneg X i j b ℓ y)]; exact fewInd_le_one X i j b ℓ y

theorem card_nearSet_ge_iff (X : Config d N) (i j : Fin N) (y : Torus d) (ρ : ℝ) (b : ℕ) :
    b ≤ (nearSet X i j y ρ).card ↔
      ∃ T ∈ (pairO i j).powersetCard b, ∀ k ∈ T, torusDist (y - X k) < ρ := by
  classical
  constructor
  · intro h
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq h
    refine ⟨T, Finset.mem_powersetCard.2 ⟨hT.trans (Finset.filter_subset _ _), hTc⟩,
      fun k hk => ?_⟩
    have := hT hk
    simp only [nearSet, Finset.mem_filter] at this
    exact this.2
  · rintro ⟨T, hT, hk⟩
    rw [Finset.mem_powersetCard] at hT
    rw [← hT.2]
    refine Finset.card_le_card fun k hkT => ?_
    simp only [nearSet, Finset.mem_filter]
    exact ⟨hT.1 hkT, hk k hkT⟩

theorem measurable_fewInd (i j : Fin N) (b : ℕ) (ℓ : ℝ) :
    Measurable fun p : Config d N × Torus d => fewInd p.1 i j b ℓ p.2 := by
  classical
  have hS : MeasurableSet {p : Config d N × Torus d | b ≤ (nearSet p.1 i j p.2 (11 * ℓ)).card} := by
    have e : {p : Config d N × Torus d | b ≤ (nearSet p.1 i j p.2 (11 * ℓ)).card} =
        ⋃ T ∈ (pairO i j).powersetCard b, ⋂ k ∈ T,
          {p : Config d N × Torus d | torusDist (p.2 - p.1 k) < 11 * ℓ} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, exists_prop]
      exact card_nearSet_ge_iff p.1 i j p.2 _ b
    rw [e]
    refine Finset.measurableSet_biUnion _ fun T _ => Finset.measurableSet_biInter _ fun k _ => ?_
    exact measurableSet_lt (measurable_torusDist.comp
      (measurable_snd.sub ((measurable_pi_apply k).comp measurable_fst))) measurable_const
  have e2 : (fun p : Config d N × Torus d => fewInd p.1 i j b ℓ p.2) =
      fun p => if p ∈ {p : Config d N × Torus d | b ≤ (nearSet p.1 i j p.2 (11 * ℓ)).card}
        then 0 else 1 := by
    funext p
    simp only [fewInd, Set.mem_ofPred_eq]
    by_cases h : b ≤ (nearSet p.1 i j p.2 (11 * ℓ)).card
    · rw [ite_pos' h, ite_neg' (not_lt.2 h)]
    · rw [ite_neg' h, ite_pos' (not_le.1 h)]
  rw [e2]
  exact Measurable.ite hS measurable_const measurable_const

theorem measurable_psiF_param (i j : Fin N) (b : ℕ) (ℓ : ℝ) :
    Measurable fun p : Config d N × Torus d => psiF p.1 i j b ℓ p.2 :=
  measurable_mol_param (fun X => fewInd X i j b ℓ) (measurable_fewInd i j b ℓ)

theorem measurable_psiC (i j : Fin N) (b : ℕ) (ℓ : ℝ) :
    Measurable fun X : Config d N => psiF X i j b ℓ (X i) := by
  have h := (measurable_psiF_param i j b ℓ).comp (f := fun X : Config d N => (X, X i))
    (measurable_id.prodMk (measurable_pi_apply i))
  simpa only [Function.comp_def] using h

theorem psiF_nonneg (hℓ : 0 < ℓ) (X : Config d N) (i j : Fin N) (b : ℕ) (x : Torus d) :
    0 ≤ psiF X i j b ℓ x :=
  mol_nonneg hℓ (fewInd_nonneg X i j b ℓ) x

theorem measurable_fewInd_X (X : Config d N) (i j : Fin N) (b : ℕ) (ℓ : ℝ) :
    Measurable (fewInd X i j b ℓ) := by
  have h := (measurable_fewInd i j b ℓ).comp (f := fun y : Torus d => (X, y))
    (measurable_const.prodMk measurable_id)
  simpa only [Function.comp_def] using h

theorem psiF_le_one (hℓ : 0 < ℓ) (X : Config d N) (i j : Fin N) (b : ℕ) (x : Torus d) :
    psiF X i j b ℓ x ≤ 1 :=
  mol_le_one hℓ (measurable_fewInd_X X i j b ℓ) (fewInd_nonneg X i j b ℓ)
    (fewInd_le_one X i j b ℓ) x

theorem psiF_eq_one (hℓ : 0 < ℓ) (hℓ2 : ℓ ≤ 1 / 2) (X : Config d N) (i j : Fin N) (b : ℕ)
    {x : Torus d} (h : (nearSet X i j x (12 * ℓ)).card < b) : psiF X i j b ℓ x = 1 := by
  refine mol_eq_of_ball hℓ hℓ2 fun y hy => ?_
  have hsub : nearSet X i j y (11 * ℓ) ⊆ nearSet X i j x (12 * ℓ) := by
    have := nearSet_mono X i j (ρ := 11 * ℓ) (y := y) (y' := x)
      (δ := ℓ) (by rw [torusDist_comm]; exact hy.le)
    refine this.trans (nearSet_mono_radius X i j x (by linarith))
  unfold fewInd
  rw [ite_pos' ((Finset.card_le_card hsub).trans_lt h)]

theorem psiF_eq_zero_near (hℓ : 0 < ℓ) (hℓ2 : ℓ ≤ 1 / 2) (X : Config d N) (i j : Fin N) (b : ℕ)
    {x x' : Torus d} (h : ¬ (nearSet X i j x (9 * ℓ)).card < b)
    (hx' : torusDist (x' - x) < ℓ / 2) : psiF X i j b ℓ x' = 0 := by
  refine mol_eq_of_ball hℓ hℓ2 fun y hy => ?_
  have hyx : torusDist (y - x) ≤ 3 * ℓ / 2 := by
    have := torusDist_tri y x' x
    linarith
  have hsub : nearSet X i j x (9 * ℓ) ⊆ nearSet X i j y (11 * ℓ) :=
    (nearSet_mono X i j hyx).trans (nearSet_mono_radius X i j y (by linarith))
  unfold fewInd
  rw [ite_neg']
  intro hlt
  exact h ((Finset.card_le_card hsub).trans_lt hlt)

theorem contDiff_psiF (hℓ : 0 < ℓ) (X : Config d N) (i j : Fin N) (b : ℕ) :
    ContDiff ℝ ∞ (chartFn (psiF X i j b ℓ)) :=
  contDiff_chartFn_mol hℓ (measurable_fewInd_X X i j b ℓ) (abs_fewInd_le X i j b ℓ)

theorem norm_fderiv_psiF_le (hℓ : 0 < ℓ) (X : Config d N) (i j : Fin N) (b : ℕ) (w : Eucl d) :
    ‖fderiv ℝ (chartFn (psiF X i j b ℓ)) w‖ ≤ C1 d / ℓ := by
  have h := norm_fderiv_mol_le hℓ (measurable_fewInd_X X i j b ℓ) (abs_fewInd_le X i j b ℓ) w
  rw [mul_one, inv_mul_eq_div] at h
  exact h

theorem fderiv_psiF_eq_zero (hℓ : 0 < ℓ) (hℓ2 : ℓ ≤ 1 / 2) (X : Config d N) (i j : Fin N)
    (b : ℕ) {w : Eucl d} (h : ¬ (nearSet X i j (liftE d w) (9 * ℓ)).card < b) :
    fderiv ℝ (chartFn (psiF X i j b ℓ)) w = 0 := by
  have hc : Continuous fun w' : Eucl d => torusDist (liftE d w' - liftE d w) :=
    continuous_torusDist.comp (continuous_liftE.sub continuous_const)
  have hU : IsOpen {w' : Eucl d | torusDist (liftE d w' - liftE d w) < ℓ / 2} :=
    isOpen_lt hc continuous_const
  have hw : w ∈ {w' : Eucl d | torusDist (liftE d w' - liftE d w) < ℓ / 2} := by
    simp only [Set.mem_ofPred_eq, sub_self]
    rw [show torusDist (0 : Torus d) = 0 by simp [torusDist]]
    positivity
  have hev : chartFn (psiF X i j b ℓ) =ᶠ[𝓝 w] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (hU.mem_nhds hw) fun w' hw' =>
      psiF_eq_zero_near hℓ hℓ2 X i j b h hw'
  rw [hev.fderiv_eq, fderiv_const_apply]

theorem nearSet_pairUpd (X : Config d N) {i j : Fin N} (u : Config d 2) (y : Torus d) (ρ : ℝ) :
    nearSet (pairUpd X i j u) i j y ρ = nearSet X i j y ρ := by
  classical
  unfold nearSet
  refine Finset.filter_congr fun k hk => ?_
  have hk' := mem_pairO hk
  rw [pairUpd_apply_other X hk'.1 hk'.2]

theorem psiF_pairUpd (X : Config d N) (i j : Fin N) (b : ℕ) (ℓ : ℝ) (u : Config d 2) :
    psiF (pairUpd X i j u) i j b ℓ = psiF X i j b ℓ := by
  unfold psiF fewInd
  simp_rw [nearSet_pairUpd]

end

end UniformLSI.Lib.Sparse
