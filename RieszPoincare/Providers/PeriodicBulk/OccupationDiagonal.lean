module

/-
`eq:periodic-bulk-diagonal` for occupation-limit admissibility (App. A, L4421–L4477), on an
abstract probability space `(Ω, σ)` with levels of cells `idx j`, caps `k_j > 0`, and cell
`σ`-masses `σ(Q) ≤ m_j` at level `j`; `G ≥ 0` symmetric with `∫ G(·, y) dσ ≤ Γ`.

* `tilt_integral_lower` (`prop:periodic-bulk#insertion-mass`, L4429–L4438, with Jensen as in
  L4356–L4361): if `Z*_Y > 0` then
  `Z*_Y ≥ e^{-aNΓ} - ∑_{j ≤ J} (N/k_j) m_j`;
* `missRate_row_bound` (L4446–L4454): `∫ tilt(z) R_Y(x,z) dσ(z) ≤ aΓ + ∑_{j ≤ J, k_j ≤ N} m_j`;
* `occ_diagonal`: with `z₀ = e^{-aNΓ} - ∑_j (N/k_j) m_j > 0` and
  `4 (aΓ + ∑_{k_j ≤ N} m_j) ≤ z₀`, `∑_i ‖L_i f‖² ≥ (z₀/2) J(f)` (L4475–L4477).

Also: the well-formedness facts for the Gibbs data (`gibbsB_le_one`, `gibbs_hbal`,
`measurable_gibbsRho`, `measurable_gibbsB`), so that consumers can build the operators.
-/
public import RieszPoincare.Providers.PeriodicBulk.OccupationAdm
public import Mathlib.Analysis.Convex.Integral

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Set Finset
open scoped InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

section GibbsWF

variable (G : Ω → Ω → ℝ) (a : ℝ) (adm : ∀ n, (Fin n → Ω) → Prop) [∀ n Y, Decidable (adm n Y)]

omit [MeasurableSpace Ω] in
lemma gibbsB_le_one (ha : 0 ≤ a) (hG0 : ∀ x y, 0 ≤ G x y) (p : (Fin N → Ω) × Ω) :
    gibbsB G a adm p ≤ 1 := by
  have hs : 0 ≤ ∑ j, G p.2 (p.1 j) := Finset.sum_nonneg fun j _ => hG0 _ _
  have h1 : Real.exp (-a * ∑ j, G p.2 (p.1 j)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  unfold gibbsB; split_ifs <;> linarith [Real.exp_pos (-a * ∑ j, G p.2 (p.1 j))]

omit [MeasurableSpace Ω] in
lemma gibbsRho_nonneg (c : ℝ) (hc : 0 ≤ c) (X : Fin N → Ω) : 0 ≤ c * gibbsRho G a adm X := by
  unfold gibbsRho; split_ifs <;> positivity

omit [MeasurableSpace Ω] in
/-- Detailed balance for `ρ = c e^{-aE} 1{adm}`, `b = gibbsB` (from `gibbs_exchange_symm`). -/
lemma gibbs_hbal (hG : ∀ x y, G x y = G y x)
    (hperm : ∀ n (Y : Fin n → Ω) (e : Equiv.Perm (Fin n)), adm n (Y ∘ e) ↔ adm n Y)
    (hmono : ∀ n (Y : Fin n → Ω) z, adm (n + 1) (addPt Y z) → adm n Y) (c : ℝ)
    (i : Fin N) (p : (Fin N → Ω) × Ω) :
    (fun X => c * gibbsRho G a adm X) (exch i p).1 * gibbsB G a adm (exch i p) =
      (fun X => c * gibbsRho G a adm X) p.1 * gibbsB G a adm p := by
  have h := gibbs_exchange_symm G hG a adm hperm (hmono N) i p
  simp only at h ⊢
  unfold gibbsRho gibbsB
  rw [mul_assoc c, mul_assoc c, h]

variable (hGm : Measurable fun q : Ω × Ω => G q.1 q.2)
  (hadm : ∀ n, MeasurableSet {Y : Fin n → Ω | adm n Y})

include hGm hadm in
lemma measurable_gibbsRho (c : ℝ) : Measurable fun X : Fin N → Ω => c * gibbsRho G a adm X := by
  have hE : Measurable fun X : Fin N → Ω => pairEnergy G X := by
    unfold pairEnergy
    refine measurable_const.mul (Finset.measurable_sum _ fun j _ => Finset.measurable_sum _
      fun k _ => ?_)
    by_cases h : j = k
    · simp only [h, if_true]; exact measurable_const
    · simp only [h, if_false]
      exact hGm.comp (f := fun X : Fin N → Ω => (X j, X k))
        ((measurable_pi_apply j).prodMk (measurable_pi_apply k))
  unfold gibbsRho
  exact measurable_const.mul ((measurable_const.mul hE).exp.mul
    (Measurable.ite (hadm N) measurable_const measurable_const))

include hGm hadm in
lemma measurable_gibbsB : Measurable (gibbsB (N := N) G a adm) := by
  unfold gibbsB
  have hS : Measurable fun p : (Fin N → Ω) × Ω => ∑ j, G p.2 (p.1 j) :=
    Finset.measurable_sum _ fun j _ =>
      hGm.comp (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst))
  exact (measurable_const.mul hS).exp.mul
    (Measurable.ite (measurable_addPt (hadm (N + 1))) measurable_const measurable_const)

end GibbsWF

section Occ

variable {ι : Type*} [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [Countable ι]
  (σ : Measure Ω) [IsProbabilityMeasure σ]
  (idx : ℕ → Ω → ι) (hidx : ∀ j, Measurable (idx j)) (J : ℕ) (kcap : ℕ → ℕ)
  (hk : ∀ j, 0 < kcap j) (m : ℕ → ℝ) (hcell : ∀ j κ, σ.real (idx j ⁻¹' {κ}) ≤ m j)
  (G : Ω → Ω → ℝ) (hG : ∀ x y, G x y = G y x) (hG0 : ∀ x y, 0 ≤ G x y)
  (hGm : Measurable fun q : Ω × Ω => G q.1 q.2) (Γ : ℝ)
  (hGΓ : ∀ y, ∫ z, G z y ∂σ ≤ Γ)
  (hGi : ∀ y, Integrable (fun z => G z y) σ)
  (a : ℝ) (ha : 0 ≤ a)

noncomputable local instance occDec : ∀ (J : ℕ) (kcap : ℕ → ℕ) (n : ℕ) (Y : Fin n → Ω),
    Decidable (occAdm idx J kcap n Y) := fun _ _ _ _ => Classical.dec _

omit [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
  [IsProbabilityMeasure σ] in
include hcell in
lemma m_nonneg (j : ℕ) [Nonempty Ω] : 0 ≤ m j :=
  measureReal_nonneg.trans (hcell j (idx j (Classical.arbitrary Ω)))

omit [IsProbabilityMeasure σ] in
include hG0 hGΓ in
lemma Γ_nonneg [Nonempty Ω] : 0 ≤ Γ :=
  (integral_nonneg fun z => hG0 z _).trans (hGΓ (Classical.arbitrary Ω))

include hidx hk hcell hG0 hGm hGi hGΓ ha in
/-- **Constrained partition lower bound** (`prop:periodic-bulk#insertion-mass`). -/
theorem tilt_integral_lower (i : Fin N) (X : Fin N → Ω)
    (hZ : 0 < ∫ x, tilt G a (occAdm idx J kcap) i X x ∂σ) :
    Real.exp (-a * N * Γ) - ∑ j ∈ range (J + 1), (N : ℝ) / kcap j * m j ≤
      ∫ x, tilt G a (occAdm idx J kcap) i X x ∂σ := by
  have hne : Nonempty Ω := ⟨X i⟩
  have hadm := measurableSet_occAdm idx hidx J kcap
  have hΓ := Γ_nonneg σ G hG0 Γ hGΓ
  -- `Y = X_{-i}` is admissible
  obtain ⟨x0, hx0⟩ : ∃ x0, occAdm idx J kcap N (Function.update X i x0) := by
    by_contra h
    push Not at h
    have : (fun x => tilt G a (occAdm idx J kcap) i X x) = fun _ => 0 :=
      funext fun x => tilt_eq_zero G a _ i X x (h x)
    rw [this, integral_zero] at hZ; exact lt_irrefl _ hZ
  have hY : ∀ j ≤ J, ∀ κ, cntm idx i j X κ ≤ kcap j := by
    intro j hj κ
    have := hx0 j hj κ
    rw [cellCount_update] at this
    omega
  set U' := ⋃ j ∈ range (J + 1), ⋃ κ ∈ satCells idx kcap i j X, idx j ⁻¹' {κ}
  have hU'm : MeasurableSet U' :=
    Finset.measurableSet_biUnion _ fun j _ => Finset.measurableSet_biUnion _ fun κ _ =>
      (hidx j) (measurableSet_singleton κ)
  have hsub := forbidden_subset idx J kcap hk i X hY
  set S : Ω → ℝ := fun z => ∑ l ∈ univ.erase i, G z (X l)
  have hSi : Integrable S σ := integrable_finsetSum _ fun l _ => hGi (X l)
  have hSm : Measurable S :=
    Finset.measurable_sum _ fun l _ => hGm.comp (measurable_id.prodMk measurable_const)
  have hEi : Integrable (fun z => Real.exp (-a * S z)) σ := by
    refine (integrable_const (1 : ℝ)).mono (measurable_const.mul hSm).exp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    have : 0 ≤ S z := Finset.sum_nonneg fun l _ => hG0 _ _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_one]
    exact Real.exp_le_one_iff.2 (by nlinarith)
  -- pointwise `tilt ≥ e^{-aS} - 1_{U'}`
  have hpt : ∀ z, Real.exp (-a * S z) - U'.indicator 1 z ≤ tilt G a (occAdm idx J kcap) i X z := by
    intro z
    have hle : Real.exp (-a * S z) ≤ 1 := by
      have : 0 ≤ S z := Finset.sum_nonneg fun l _ => hG0 _ _
      exact Real.exp_le_one_iff.2 (by nlinarith)
    unfold tilt
    by_cases hz : occAdm idx J kcap N (Function.update X i z)
    · rw [if_pos hz]
      have : 0 ≤ U'.indicator (1 : Ω → ℝ) z := Set.indicator_nonneg (fun _ _ => zero_le_one) _
      simp only [S] at this ⊢; linarith
    · rw [if_neg hz, Set.indicator_of_mem (hsub hz)]
      simp only [S, Pi.one_apply, mul_zero]; linarith
  have hTi : Integrable (tilt G a (occAdm idx J kcap) i X) σ :=
    integrable_tilt σ (measurable_tilt G a _ hGm hadm i X)
      (fun x => (tilt_mem G a _ ha hG0 i X x).1) (fun x => (tilt_mem G a _ ha hG0 i X x).2)
  have hIi : Integrable (U'.indicator (1 : Ω → ℝ)) σ := (integrable_const 1).indicator hU'm
  have h1 : ∫ z, Real.exp (-a * S z) ∂σ - σ.real U' ≤
      ∫ x, tilt G a (occAdm idx J kcap) i X x ∂σ := by
    rw [← integral_indicator_one hU'm, ← integral_sub hEi hIi]
    exact integral_mono (hEi.sub hIi) hTi hpt
  -- Jensen
  have hJ : Real.exp (∫ z, -a * S z ∂σ) ≤ ∫ z, Real.exp (-a * S z) ∂σ :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => mem_univ _) (hSi.const_mul (-a)) hEi
  have hSint : ∫ z, S z ∂σ ≤ N * Γ := by
    rw [integral_finsetSum _ fun l _ => hGi (X l)]
    calc ∑ l ∈ univ.erase i, ∫ z, G z (X l) ∂σ ≤ ∑ l ∈ univ.erase i, Γ :=
          Finset.sum_le_sum fun l _ => hGΓ _
      _ = (N - 1 : ℕ) * Γ := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ i), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ ≤ N * Γ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) hΓ
  have hexp : Real.exp (-a * N * Γ) ≤ ∫ z, Real.exp (-a * S z) ∂σ := by
    refine le_trans (Real.exp_le_exp.2 ?_) hJ
    rw [integral_const_mul]; nlinarith
  -- forbidden mass
  have hU' : σ.real U' ≤ ∑ j ∈ range (J + 1), (N : ℝ) / kcap j * m j := by
    refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hcard := card_satCells_mul_le idx kcap i j X
    have hkj : (0 : ℝ) < kcap j := by exact_mod_cast hk j
    have hm := m_nonneg σ idx m hcell j
    calc ∑ κ ∈ satCells idx kcap i j X, σ.real (idx j ⁻¹' {κ})
        ≤ ∑ κ ∈ satCells idx kcap i j X, m j := Finset.sum_le_sum fun κ _ => hcell j κ
      _ = (satCells idx kcap i j X).card * m j := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) / kcap j * m j := by
          refine mul_le_mul_of_nonneg_right ?_ hm
          rw [le_div_iff₀ hkj]
          have : ((satCells idx kcap i j X).card * kcap j : ℕ) ≤ N := hcard.trans (Nat.sub_le _ _)
          exact_mod_cast this
  linarith

include hidx hcell hG hG0 hGm hGi hGΓ ha in
/-- **Row mass of the missing-rate kernel** (L4446–L4454). -/
theorem missRate_row_bound (i : Fin N) (X : Fin N → Ω) (x : Ω) :
    ∫ z, tilt G a (occAdm idx J kcap) i X z * missRate G a (occAdm idx J kcap) i X x z ∂σ ≤
      a * Γ + ∑ j ∈ (range (J + 1)).filter (fun j => kcap j ≤ N), m j := by
  have hne : Nonempty Ω := ⟨x⟩
  have hadm := measurableSet_occAdm idx hidx J kcap
  have hΓ := Γ_nonneg σ G hG0 Γ hGΓ
  have hm0 : 0 ≤ ∑ j ∈ (range (J + 1)).filter (fun j => kcap j ≤ N), m j :=
    Finset.sum_nonneg fun j _ => m_nonneg σ idx m hcell j
  by_cases hx : occAdm idx J kcap N (Function.update X i x)
  swap
  · have : (fun z => tilt G a (occAdm idx J kcap) i X z *
        missRate G a (occAdm idx J kcap) i X x z) = fun _ => 0 := by
      funext z; unfold missRate; rw [if_neg (fun h => hx h.1), mul_zero]
    rw [this, integral_zero]; nlinarith
  set U := ⋃ j ∈ (range (J + 1)).filter (fun j => kcap j ≤ N), idx j ⁻¹' {idx j x}
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ fun j _ =>
    (hidx j) (measurableSet_singleton _)
  have hsub := pairfail_subset idx J kcap i X x hx
  have hpt : ∀ z, tilt G a (occAdm idx J kcap) i X z * missRate G a (occAdm idx J kcap) i X x z ≤
      a * G x z + U.indicator 1 z := by
    intro z
    have ht := tilt_mem G a (occAdm idx J kcap) ha hG0 i X z
    have hR := missRate_mem G a (occAdm idx J kcap) ha hG0 i X x z
    have hI : 0 ≤ U.indicator (1 : Ω → ℝ) z := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have haG : 0 ≤ a * G x z := mul_nonneg ha (hG0 _ _)
    by_cases hz : occAdm idx J kcap N (Function.update X i z)
    swap
    · rw [tilt_eq_zero G a _ i X z hz, zero_mul]; linarith
    by_cases hA : occAdm idx J kcap (N + 1) (addPt (Function.update X i x) z)
    · have hRe : missRate G a (occAdm idx J kcap) i X x z = 1 - Real.exp (-a * G x z) := by
        unfold missRate; rw [if_pos ⟨hx, hz⟩, if_pos hA, mul_one]
      have := Real.add_one_le_exp (-a * G x z)
      rw [hRe]
      nlinarith
    · rw [Set.indicator_of_mem (hsub ⟨hz, hA⟩), Pi.one_apply]
      nlinarith
  have hTi : Integrable (fun z => tilt G a (occAdm idx J kcap) i X z *
      missRate G a (occAdm idx J kcap) i X x z) σ := by
    have hRm : Measurable fun z => missRate G a (occAdm idx J kcap) i X x z :=
      (measurable_missRate G a _ hGm hadm i X).comp (f := fun z : Ω => (x, z))
        (measurable_const.prodMk measurable_id)
    refine (integrable_const (1 : ℝ)).mono ((measurable_tilt G a _ hGm hadm i X).mul
      hRm).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    have ht := tilt_mem G a (occAdm idx J kcap) ha hG0 i X z
    have hR := missRate_mem G a (occAdm idx J kcap) ha hG0 i X x z
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, abs_of_nonneg (mul_nonneg ht.1 hR.1)]
    nlinarith
  have hGx : Integrable (fun z => G x z) σ := by
    simpa [hG x] using hGi x
  have hIi : Integrable (U.indicator (1 : Ω → ℝ)) σ := (integrable_const 1).indicator hUm
  calc _ ≤ ∫ z, a * G x z + U.indicator 1 z ∂σ := integral_mono hTi ((hGx.const_mul a).add hIi) hpt
    _ = a * ∫ z, G x z ∂σ + σ.real U := by
        rw [integral_add (hGx.const_mul a) hIi, integral_const_mul, integral_indicator_one hUm]
    _ ≤ a * Γ + ∑ j ∈ (range (J + 1)).filter (fun j => kcap j ≤ N), m j := by
        have h1 : ∫ z, G x z ∂σ ≤ Γ := by simpa [hG x] using hGΓ x
        have h2 : σ.real U ≤ ∑ j ∈ (range (J + 1)).filter (fun j => kcap j ≤ N), m j :=
          (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ => hcell j _)
        nlinarith

variable (c : ℝ) (hc : 0 < c)
  (hρm : Measurable fun X : Fin N → Ω => c * gibbsRho G a (occAdm idx J kcap) X)
  (hbm : Measurable (gibbsB (N := N) G a (occAdm idx J kcap)))
  (hρ0 : ∀ X : Fin N → Ω, 0 ≤ c * gibbsRho G a (occAdm idx J kcap) X)
  (hb1 : ∀ p : (Fin N → Ω) × Ω, gibbsB G a (occAdm idx J kcap) p ≤ 1)
  (hbal : ∀ i : Fin N, ∀ p, (fun X => c * gibbsRho G a (occAdm idx J kcap) X) (exch i p).1 *
      gibbsB G a (occAdm idx J kcap) (exch i p) =
        (fun X => c * gibbsRho G a (occAdm idx J kcap) X) p.1 * gibbsB G a (occAdm idx J kcap) p)

include hidx hk hcell hG hG0 hGm hGi hGΓ ha hc in
/-- **`eq:periodic-bulk-diagonal`** (L4475–L4477) for occupation-limit admissibility, with
`z₀ = e^{-aNΓ} - ∑_{j ≤ J} (N/k_j) m_j` and `δ = (aΓ + ∑_{k_j ≤ N} m_j)/z₀ ≤ 1/4`. -/
theorem occ_diagonal
    (hz₀ : 0 < Real.exp (-a * N * Γ) - ∑ j ∈ range (J + 1), (N : ℝ) / kcap j * m j)
    (hsmall : 4 * (a * Γ + ∑ j ∈ (range (J + 1)).filter (fun j => kcap j ≤ N), m j) ≤
      Real.exp (-a * N * Γ) - ∑ j ∈ range (J + 1), (N : ℝ) / kcap j * m j)
    (f : Lp ℝ 2 (Pstar σ fun X : Fin N → Ω => c * gibbsRho G a (occAdm idx J kcap) X)) :
    (Real.exp (-a * N * Γ) - ∑ j ∈ range (J + 1), (N : ℝ) / kcap j * m j) / 2 *
      ⟪f, Tgen σ (fun X : Fin N → Ω => c * gibbsRho G a (occAdm idx J kcap) X)
        (gibbsB G a (occAdm idx J kcap)) hρm hbm hρ0 hb1 hbal f⟫_ℝ ≤
      ∑ i, ‖Lop σ (fun X : Fin N → Ω => c * gibbsRho G a (occAdm idx J kcap) X)
        (gibbsB G a (occAdm idx J kcap)) hρm hbm hρ0 hb1 hbal i f‖ ^ 2 := by
  set z₀ := Real.exp (-a * N * Γ) - ∑ j ∈ range (J + 1), (N : ℝ) / kcap j * m j
  set ρ₁ := a * Γ + ∑ j ∈ (range (J + 1)).filter (fun j => kcap j ≤ N), m j
  have hadm := measurableSet_occAdm idx hidx J kcap
  have hperm := occAdm_perm idx J kcap
  have hmono := occAdm_mono idx J kcap
  refine gibbs_diagonal σ G hG hG0 hGm a ha (occAdm idx J kcap) hadm hperm hmono c hc hρm hbm
    hρ0 hb1 hbal z₀ (ρ₁ / z₀) (by rw [div_le_iff₀ hz₀]; linarith)
    (fun i X hZ => tilt_integral_lower σ idx hidx J kcap hk m hcell G hG0 hGm Γ hGΓ hGi a ha
      i X hZ) (fun i X hZ x => ?_) f
  have hlow := tilt_integral_lower σ idx hidx J kcap hk m hcell G hG0 hGm Γ hGΓ hGi a ha i X hZ
  have hrow := missRate_row_bound σ idx hidx J kcap m hcell G hG hG0 hGm Γ hGΓ hGi a ha i X x
  have hne : Nonempty Ω := ⟨x⟩
  have hρ₁ : 0 ≤ ρ₁ := add_nonneg (mul_nonneg ha (Γ_nonneg σ G hG0 Γ hGΓ))
    (Finset.sum_nonneg fun j _ => m_nonneg σ idx m hcell j)
  calc _ ≤ ρ₁ := hrow
    _ = ρ₁ / z₀ * z₀ := by field_simp
    _ ≤ ρ₁ / z₀ * _ := mul_le_mul_of_nonneg_left hlow (div_nonneg hρ₁ hz₀.le)

end Occ

end RieszPoincare.Providers.PeriodicBulk
