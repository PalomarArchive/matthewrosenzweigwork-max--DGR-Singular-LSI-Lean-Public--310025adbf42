/-
One-slot disintegration of the constrained Gibbs law (App. A, L4443–L4446 and L4475–L4477).

For slot `i`, the law `P*(dX) = ρ(X) σ^{⊗N}(dX)` with `ρ = c e^{-a E} 1{adm}` disintegrates as
`P* = P*_{-i}(dY) ν*_Y(dx)`. We never form the `(N-1)`-point configuration `Y = X_{-i}`
explicitly: every `Y`-quantity is written as a function of `X` that does not depend on `x_i`
(`Em i`, `tilt i X`, `Zst i X`), and the disintegration is

  `∫ H dσ^{⊗N} = ∫ (∫ H(X^{i→x}) dσ(x)) dσ^{⊗N}(X)`        (`integral_slot_disint`),
  `ρ(X^{i→x}) = c e^{-a E_{-i}(X)} · tilt_i(X, x)`            (`gibbsRho_update`),

with `tilt_i(X, x) = e^{-a ∑_{j≠i} G(x, x_j)} 1{X^{i→x} adm} = e^{-U_Y(x)} 1{Y + x adm}`
the unnormalized constrained tagged density (L4443), `Z*_Y = ∫ tilt_i(X, ·) dσ`.
-/
import RieszPoincare.Providers.EuclidReplGap.Upstream.PeriodicBulk.GibbsJoint
import RieszPoincare.Providers.EuclidReplGap.Upstream.PeriodicBulk.ConditionalGap
import RieszPoincare.Providers.EuclidReplGap.Upstream.PeriodicBulk.AbstractGapFinal

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Set Finset

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

section Disint

variable (σ : Measure Ω) [IsProbabilityMeasure σ]

/-- **One-slot disintegration of `σ^{⊗N}`**: `(X, x) ↦ X^{i→x}` pushes `σ^{⊗N} ⊗ σ` to
`σ^{⊗N}`, so `∫ H = ∫∫ H(X^{i→x}) dσ(x) dσ^{⊗N}(X)`. -/
theorem integral_slot_disint (i : Fin N) (H : (Fin N → Ω) → ℝ)
    (hH : Integrable H (Measure.pi fun _ : Fin N => σ)) :
    Integrable (fun p : (Fin N → Ω) × Ω => H (Function.update p.1 i p.2))
        ((Measure.pi fun _ : Fin N => σ).prod σ) ∧
      ∫ X, H X ∂(Measure.pi fun _ : Fin N => σ) =
        ∫ X, ∫ x, H (Function.update X i x) ∂σ ∂(Measure.pi fun _ : Fin N => σ) := by
  set π := Measure.pi fun _ : Fin N => σ
  have h1 : Integrable (fun p : (Fin N → Ω) × Ω => H p.1) (π.prod σ) := by
    simpa using hH.mul_prod (integrable_const (1 : ℝ))
  have h2 : Integrable (fun p : (Fin N → Ω) × Ω => H (Function.update p.1 i p.2)) (π.prod σ) :=
    (measurePreserving_exch σ i).integrable_comp_of_integrable h1
  refine ⟨h2, ?_⟩
  have e1 : ∫ p, H p.1 ∂(π.prod σ) = ∫ X, H X ∂π := by
    simpa using integral_prod_mul (μ := π) (ν := σ) H (fun _ => (1 : ℝ))
  have e2 : ∫ p, H (Function.update p.1 i p.2) ∂(π.prod σ) = ∫ p, H p.1 ∂(π.prod σ) :=
    integral_exch_of_symm σ i (fun p => H p.1)
  rw [← e1, ← e2, integral_prod _ h2]

end Disint

/-! ### Splitting off the energy of one slot -/

section Energy

variable (G : Ω → Ω → ℝ)

/-- Energy of the other labels, `E_{-i}(X) = E(X) - ∑_{j≠i} G(x_i, x_j)`. -/
noncomputable def Em (i : Fin N) (X : Fin N → Ω) : ℝ :=
  pairEnergy G X - ∑ j ∈ univ.erase i, G (X i) (X j)

omit [MeasurableSpace Ω] in
lemma Em_eq (hG : ∀ x y, G x y = G y x) (i : Fin N) (X : Fin N → Ω) :
    Em G i X = (1 / 2) * ∑ j ∈ univ.erase i, ∑ k ∈ univ.erase i,
      (if j = k then 0 else G (X j) (X k)) := by
  unfold Em pairEnergy
  set f : Fin N → Fin N → ℝ := fun j k => if j = k then 0 else G (X j) (X k) with hf
  have hout : (∑ j, ∑ k, f j k) = ∑ k, f i k + ∑ j ∈ univ.erase i, ∑ k, f j k :=
    (Finset.add_sum_erase _ _ (mem_univ i)).symm
  have hi : (∑ k, f i k) = ∑ k ∈ univ.erase i, G (X i) (X k) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ i)]
    simp only [hf, if_pos rfl, zero_add]
    exact Finset.sum_congr rfl fun k hk => if_neg (ne_of_mem_erase hk).symm
  have hrow : ∀ j ∈ univ.erase i, (∑ k, f j k) = G (X j) (X i) + ∑ k ∈ univ.erase i, f j k := by
    intro j hj
    rw [← Finset.add_sum_erase _ _ (mem_univ i)]
    simp only [hf, if_neg (ne_of_mem_erase hj)]
  rw [hout, hi, Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
  have hcol : (∑ j ∈ univ.erase i, G (X j) (X i)) = ∑ j ∈ univ.erase i, G (X i) (X j) :=
    Finset.sum_congr rfl fun j _ => hG _ _
  rw [hcol]
  ring

omit [MeasurableSpace Ω] in
/-- `E_{-i}` does not depend on `x_i`. -/
lemma Em_update (hG : ∀ x y, G x y = G y x) (i : Fin N) (X : Fin N → Ω) (x : Ω) :
    Em G i (Function.update X i x) = Em G i X := by
  rw [Em_eq G hG, Em_eq G hG]
  congr 1
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hj), Function.update_of_ne (ne_of_mem_erase hk)]

omit [MeasurableSpace Ω] in
lemma pairEnergy_update (hG : ∀ x y, G x y = G y x) (i : Fin N) (X : Fin N → Ω) (x : Ω) :
    pairEnergy G (Function.update X i x) = Em G i X + ∑ j ∈ univ.erase i, G x (X j) := by
  have h := Em_update G hG i X x
  unfold Em at h
  rw [Function.update_self] at h
  have : ∑ j ∈ univ.erase i, G x (Function.update X i x j) = ∑ j ∈ univ.erase i, G x (X j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [this] at h
  unfold Em; linarith

end Energy

/-! ### The constrained tagged density and the missing-rate kernel of one slot -/

section Slot

variable (G : Ω → Ω → ℝ) (a : ℝ) (adm : ∀ n, (Fin n → Ω) → Prop) [∀ n Y, Decidable (adm n Y)]

/-- Unnormalized constrained tagged density of slot `i` (L4443, `Y = X_{-i}`):
`tilt_i(X, x) = e^{-U_Y(x)} 1{Y + x adm}`, `U_Y(x) = a ∑_{j≠i} G(x, x_j)`. It does not depend
on `x_i`; `Z*_Y = ∫ tilt_i(X, ·) dσ` and `ν*_Y = tiltMeas σ (tilt_i X)`. -/
noncomputable def tilt (i : Fin N) (X : Fin N → Ω) (x : Ω) : ℝ :=
  Real.exp (-a * ∑ j ∈ univ.erase i, G x (X j)) *
    (if adm N (Function.update X i x) then 1 else 0)

/-- Symmetric missing-rate kernel `R_Y(x,z)` (L4446–L4454): for individually admissible
`x, z`, `R_Y(x,z) = 1 - e^{-aG(x,z)} 1{Y + x + z adm}`; it is set to `0` otherwise (a
`ν*_Y`-null region). -/
noncomputable def missRate (i : Fin N) (X : Fin N → Ω) (x z : Ω) : ℝ :=
  if adm N (Function.update X i x) ∧ adm N (Function.update X i z) then
    1 - Real.exp (-a * G x z) *
      (if adm (N + 1) (addPt (Function.update X i x) z) then 1 else 0)
  else 0

omit [MeasurableSpace Ω] in
lemma gibbsRho_update (hG : ∀ x y, G x y = G y x) (i : Fin N) (X : Fin N → Ω) (x : Ω) :
    gibbsRho G a adm (Function.update X i x) =
      Real.exp (-a * Em G i X) * tilt G a adm i X x := by
  unfold gibbsRho tilt
  rw [pairEnergy_update G hG,
    show -a * (Em G i X + ∑ j ∈ univ.erase i, G x (X j)) =
      -a * Em G i X + -a * ∑ j ∈ univ.erase i, G x (X j) by ring, Real.exp_add]
  ring

omit [MeasurableSpace Ω] in
lemma addPt_update_swap (X : Fin N → Ω) (i : Fin N) (x z : Ω) :
    addPt (Function.update X i z) x =
      addPt (Function.update X i x) z ∘ Equiv.swap i.castSucc (Fin.last N) := by
  have h := addPt_exch (Function.update X i x) z i
  rwa [Function.update_idem, Function.update_self] at h

variable (hperm : ∀ n (Y : Fin n → Ω) (e : Equiv.Perm (Fin n)), adm n (Y ∘ e) ↔ adm n Y)
  (hmono : ∀ n (Y : Fin n → Ω) z, adm (n + 1) (addPt Y z) → adm n Y)

omit [MeasurableSpace Ω] [∀ n Y, Decidable (adm n Y)] in
include hperm in
lemma adm_addPt_update_comm (X : Fin N → Ω) (i : Fin N) (x z : Ω) :
    adm (N + 1) (addPt (Function.update X i x) z) ↔
      adm (N + 1) (addPt (Function.update X i z) x) := by
  rw [addPt_update_swap, hperm]

include hperm hmono in
omit [MeasurableSpace Ω] [∀ n Y, Decidable (adm n Y)] in
lemma adm_of_addPt_update (X : Fin N → Ω) (i : Fin N) (x z : Ω)
    (h : adm (N + 1) (addPt (Function.update X i x) z)) : adm N (Function.update X i z) :=
  hmono _ _ _ ((adm_addPt_update_comm adm hperm X i x z).1 h)

include hperm hmono in
omit [MeasurableSpace Ω] in
/-- **Conditional replacement rate** (L4446–L4448): for `X^{i→x}` admissible,
`b(X^{i→x}, z) = tilt_i(X, z) (1 - R_Y(x, z))`. -/
lemma gibbsB_update (hG : ∀ x y, G x y = G y x) (i : Fin N) (X : Fin N → Ω) (x z : Ω)
    (hx : adm N (Function.update X i x)) :
    gibbsB G a adm (Function.update X i x, z) =
      tilt G a adm i X z * (1 - missRate G a adm i X x z) := by
  have hsum : ∑ j, G z (Function.update X i x j) = G z x + ∑ j ∈ univ.erase i, G z (X j) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  unfold gibbsB tilt missRate
  simp only
  rw [hsum]
  by_cases hA : adm (N + 1) (addPt (Function.update X i x) z)
  · have hz := adm_of_addPt_update adm hperm hmono X i x z hA
    simp only [hA, hz, hx, and_self, if_true, mul_one, sub_sub_cancel]
    rw [hG z x, show -a * (G x z + ∑ j ∈ univ.erase i, G z (X j)) =
        -a * ∑ j ∈ univ.erase i, G z (X j) + -a * G x z by ring, Real.exp_add]
  · simp only [hA, if_false, mul_zero, sub_zero, hx, true_and]
    split_ifs <;> ring

include hperm in
omit [MeasurableSpace Ω] in
lemma missRate_symm (hG : ∀ x y, G x y = G y x) (i : Fin N) (X : Fin N → Ω) (x z : Ω) :
    missRate G a adm i X x z = missRate G a adm i X z x := by
  unfold missRate
  have hc := adm_addPt_update_comm adm hperm X i x z
  rw [hG x z]
  by_cases h12 : adm N (Function.update X i x) ∧ adm N (Function.update X i z)
  · rw [if_pos h12, if_pos (show adm N (Function.update X i z) ∧ adm N (Function.update X i x)
      from ⟨h12.2, h12.1⟩)]
    by_cases hA : adm (N + 1) (addPt (Function.update X i x) z)
    · rw [if_pos hA, if_pos (hc.1 hA)]
    · rw [if_neg hA, if_neg (fun h => hA (hc.2 h))]
  · rw [if_neg h12, if_neg (show ¬(adm N (Function.update X i z) ∧ adm N (Function.update X i x))
      from fun h => h12 ⟨h.2, h.1⟩)]

omit [MeasurableSpace Ω] in
lemma missRate_mem (ha : 0 ≤ a) (hG0 : ∀ x y, 0 ≤ G x y) (i : Fin N) (X : Fin N → Ω)
    (x z : Ω) : 0 ≤ missRate G a adm i X x z ∧ missRate G a adm i X x z ≤ 1 := by
  have h1 : Real.exp (-a * G x z) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hG0 x z])
  have h0 := Real.exp_pos (-a * G x z)
  unfold missRate
  split_ifs <;> constructor <;> nlinarith

omit [MeasurableSpace Ω] in
lemma tilt_mem (ha : 0 ≤ a) (hG0 : ∀ x y, 0 ≤ G x y) (i : Fin N) (X : Fin N → Ω) (x : Ω) :
    0 ≤ tilt G a adm i X x ∧ tilt G a adm i X x ≤ 1 := by
  have hs : 0 ≤ ∑ j ∈ univ.erase i, G x (X j) := Finset.sum_nonneg fun j _ => hG0 _ _
  have h1 : Real.exp (-a * ∑ j ∈ univ.erase i, G x (X j)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith)
  have h0 := Real.exp_pos (-a * ∑ j ∈ univ.erase i, G x (X j))
  unfold tilt
  split_ifs <;> constructor <;> nlinarith

omit [MeasurableSpace Ω] in
lemma tilt_eq_zero (i : Fin N) (X : Fin N → Ω) (x : Ω)
    (hx : ¬ adm N (Function.update X i x)) : tilt G a adm i X x = 0 := by
  unfold tilt; rw [if_neg hx, mul_zero]

/-! Measurability from measurable `G` and measurable admissibility sets. -/

lemma measurable_addPt : Measurable fun p : (Fin N → Ω) × Ω => addPt p.1 p.2 := by
  refine measurable_pi_lambda _ fun k => ?_
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simpa [addPt] using measurable_snd
  · simp only [addPt, Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

variable (hGm : Measurable fun q : Ω × Ω => G q.1 q.2)
  (hadm : ∀ n, MeasurableSet {Y : Fin n → Ω | adm n Y})

include hGm hadm in
lemma measurable_tilt (i : Fin N) (X : Fin N → Ω) : Measurable (tilt G a adm i X) := by
  have hS : Measurable fun x => ∑ j ∈ univ.erase i, G x (X j) :=
    Finset.measurable_sum _ fun j _ => hGm.comp (measurable_id.prodMk measurable_const)
  have hA : MeasurableSet {x : Ω | adm N (Function.update X i x)} :=
    (measurable_update X) (hadm N)
  exact (measurable_const.mul hS).exp.mul (Measurable.ite hA measurable_const measurable_const)

include hGm hadm in
lemma measurable_missRate (i : Fin N) (X : Fin N → Ω) :
    Measurable fun q : Ω × Ω => missRate G a adm i X q.1 q.2 := by
  have hu : Measurable fun x : Ω => Function.update X i x := measurable_update X
  have hA1 : MeasurableSet {q : Ω × Ω | adm N (Function.update X i q.1)} :=
    (hu.comp measurable_fst) (hadm N)
  have hA2 : MeasurableSet {q : Ω × Ω | adm N (Function.update X i q.2)} :=
    (hu.comp measurable_snd) (hadm N)
  have hA3 : MeasurableSet {q : Ω × Ω | adm (N + 1) (addPt (Function.update X i q.1) q.2)} :=
    (measurable_addPt.comp ((hu.comp measurable_fst).prodMk measurable_snd)) (hadm (N + 1))
  unfold missRate
  refine Measurable.ite (hA1.inter hA2) ?_ measurable_const
  exact measurable_const.sub ((measurable_const.mul hGm).exp.mul
    (Measurable.ite hA3 measurable_const measurable_const))

end Slot

end RieszPoincare.Providers.PeriodicBulk
