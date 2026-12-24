module

public import Mathlib

@[expose] public section

/-!
# Efron–Stein inequality for products of probability measures

For a bounded measurable function `F` of finitely many independent coordinates,
`Var F ≤ ∑ᵢ E[Varᵢ F]`, where `Varᵢ` is the variance in the `i`-th coordinate with the
others frozen. This is the tensorisation step `eq:tensorization` used for the product cube
Poincaré inequality (`lem:dilute#cube-poincare`); the constant does not depend on the
number of coordinates.
-/

set_option autoImplicit false

open MeasureTheory Function

namespace RieszPoincare.Providers.CubePoincare

/-- Centred second moment `∫ (F - ∫ F)²` of `F` under `μ` (the variance when `μ` is a
probability measure). -/
noncomputable def cvar {α : Type*} [MeasurableSpace α] (μ : Measure α) (F : α → ℝ) : ℝ :=
  ∫ x, (F x - ∫ y, F y ∂μ) ^ 2 ∂μ

section Basic

variable {α : Type*} [MeasurableSpace α]

lemma cvar_nonneg (μ : Measure α) (F : α → ℝ) : 0 ≤ cvar μ F :=
  integral_nonneg fun _ => sq_nonneg _

lemma integrable_of_bdd {μ : Measure α} [IsFiniteMeasure μ] {F : α → ℝ} (hF : Measurable F)
    {M : ℝ} (hM : ∀ x, |F x| ≤ M) : Integrable F μ :=
  Integrable.of_bound hF.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)

lemma abs_integral_le_of_bdd (μ : Measure α) [IsProbabilityMeasure μ] {F : α → ℝ} {M : ℝ}
    (hM : ∀ x, |F x| ≤ M) : |∫ x, F x ∂μ| ≤ M := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := F) (C := M)
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)
  simpa [Real.norm_eq_abs] using this

lemma abs_sq_sub_le {a c M : ℝ} (h : |a| ≤ M) : |(a - c) ^ 2| ≤ (M + |c|) ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  have h1 : |a - c| ≤ |a| + |c| := abs_sub _ _
  exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2

/-- Shift identity: `∫ (F - c)² = cvar F + (∫ F - c)²` for a probability measure. -/
lemma integral_sq_sub_const (μ : Measure α) [IsProbabilityMeasure μ] {F : α → ℝ}
    (hF : Measurable F) {M : ℝ} (hM : ∀ x, |F x| ≤ M) (c : ℝ) :
    ∫ x, (F x - c) ^ 2 ∂μ = cvar μ F + (∫ x, F x ∂μ - c) ^ 2 := by
  set m := ∫ x, F x ∂μ with hm
  have hpt : ∀ x, (F x - c) ^ 2 = ((F x - m) ^ 2 + (2 * (m - c)) * (F x - m)) + (m - c) ^ 2 := by
    intro x; ring
  have hFi : Integrable F μ := integrable_of_bdd hF hM
  have hsq : Integrable (fun x => (F x - m) ^ 2) μ :=
    integrable_of_bdd ((hF.sub_const m).pow_const 2) (fun x => abs_sq_sub_le (hM x))
  have hlin : Integrable (fun x => (2 * (m - c)) * (F x - m)) μ :=
    (hFi.sub (integrable_const m)).const_mul _
  simp_rw [hpt]
  have hsum : Integrable (fun x => (F x - m) ^ 2 + (2 * (m - c)) * (F x - m)) μ := hsq.add hlin
  rw [integral_add hsum (integrable_const _), integral_add hsq hlin,
    integral_const_mul, integral_sub hFi (integrable_const m)]
  simp [cvar, ← hm]

/-- Jensen: `(∫ F)² ≤ ∫ F²` for a probability measure. -/
lemma sq_integral_le (μ : Measure α) [IsProbabilityMeasure μ] {F : α → ℝ}
    (hF : Measurable F) {M : ℝ} (hM : ∀ x, |F x| ≤ M) :
    (∫ x, F x ∂μ) ^ 2 ≤ ∫ x, F x ^ 2 ∂μ := by
  have := integral_sq_sub_const μ hF hM 0
  simp only [sub_zero] at this
  rw [this]
  linarith [cvar_nonneg μ F]

/-- `cvar` of a bounded measurable family is measurable in the parameter. -/
lemma measurable_cvar {X : Type*} [MeasurableSpace X] (μ : Measure α) [IsProbabilityMeasure μ]
    {Φ : X × α → ℝ} (hΦ : Measurable Φ) :
    Measurable fun x => cvar μ (fun s => Φ (x, s)) := by
  unfold cvar
  have hc : Measurable fun x => ∫ t, Φ (x, t) ∂μ :=
    hΦ.stronglyMeasurable.integral_prod_right'.measurable
  have h2 : Measurable fun p : X × α => (Φ p - ∫ t, Φ (p.1, t) ∂μ) ^ 2 :=
    (hΦ.sub (hc.comp measurable_fst)).pow_const 2
  exact h2.stronglyMeasurable.integral_prod_right'.measurable

lemma abs_cvar_le (μ : Measure α) [IsProbabilityMeasure μ] {F : α → ℝ} {M : ℝ}
    (hM : ∀ x, |F x| ≤ M) : |cvar μ F| ≤ (M + M) ^ 2 := by
  have hm := abs_integral_le_of_bdd μ hM
  refine abs_integral_le_of_bdd μ fun x => ?_
  exact (abs_sq_sub_le (c := ∫ y, F y ∂μ) (hM x)).trans
    (pow_le_pow_left₀ (by linarith [abs_nonneg (F x), hM x, abs_nonneg (∫ y, F y ∂μ)]) (by linarith) 2)

end Basic

section TwoFactor

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Efron–Stein for two independent factors. -/
theorem cvar_prod_le (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {F : α × β → ℝ} (hF : Measurable F) {M : ℝ}
    (hM : ∀ p, |F p| ≤ M) :
    cvar (μ.prod ν) F ≤
      ∫ y, cvar μ (fun x => F (x, y)) ∂ν + ∫ x, cvar ν (fun y => F (x, y)) ∂μ := by
  set m := ∫ p, F p ∂(μ.prod ν) with hm
  set g : β → ℝ := fun y => ∫ x, F (x, y) ∂μ with hg
  set h : α → ℝ := fun x => ∫ y, F (x, y) ∂ν with hh
  have hgm : Measurable g := hF.stronglyMeasurable.integral_prod_left'.measurable
  have hhm : Measurable h := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hgb : ∀ y, |g y| ≤ M := fun y => abs_integral_le_of_bdd μ fun x => hM (x, y)
  have hhb : ∀ x, |h x| ≤ M := fun x => abs_integral_le_of_bdd ν fun y => hM (x, y)
  have hmb : |m| ≤ M := abs_integral_le_of_bdd _ hM
  have hFx : ∀ y, Measurable fun x => F (x, y) := fun y => hF.comp (measurable_id.prodMk measurable_const)
  have hFy : ∀ x, Measurable fun y => F (x, y) := fun x => hF.comp (measurable_const.prodMk measurable_id)
  -- Step 1: Fubini and the shift identity on each fibre.
  have hint1 : Integrable (fun p : α × β => (F p - m) ^ 2) (μ.prod ν) :=
    integrable_of_bdd ((hF.sub_const m).pow_const 2) fun p => abs_sq_sub_le (hM p)
  have step1 : cvar (μ.prod ν) F =
      ∫ y, cvar μ (fun x => F (x, y)) ∂ν + ∫ y, (g y - m) ^ 2 ∂ν := by
    have : cvar (μ.prod ν) F = ∫ y, ∫ x, (F (x, y) - m) ^ 2 ∂μ ∂ν := by
      rw [cvar, ← hm, integral_prod_symm _ hint1]
    rw [this]
    have hfib : ∀ y, ∫ x, (F (x, y) - m) ^ 2 ∂μ = cvar μ (fun x => F (x, y)) + (g y - m) ^ 2 :=
      fun y => integral_sq_sub_const μ (hFx y) (fun x => hM (x, y)) m
    simp_rw [hfib]
    refine integral_add ?_ ?_
    · exact integrable_of_bdd (measurable_cvar μ (hF.comp measurable_swap))
        fun y => abs_cvar_le μ fun x => hM (x, y)
    · exact integrable_of_bdd ((hgm.sub_const m).pow_const 2) fun y => abs_sq_sub_le (hgb y)
  rw [step1]
  gcongr
  -- Step 2: the fluctuation of the fibre means.
  have hmh : m = ∫ x, h x ∂μ := integral_prod _ (integrable_of_bdd hF hM)
  have hD : ∀ y, g y - m = ∫ x, (F (x, y) - h x) ∂μ := by
    intro y
    rw [integral_sub (integrable_of_bdd (hFx y) fun x => hM (x, y))
      (integrable_of_bdd hhm hhb), hmh]
  have hK : Measurable fun p : α × β => F p - h p.1 := hF.sub (hhm.comp measurable_fst)
  have hKb : ∀ p : α × β, |F p - h p.1| ≤ M + M := fun p =>
    (abs_sub _ _).trans (add_le_add (hM p) (hhb p.1))
  have hK2 : Integrable (fun p : α × β => (F p - h p.1) ^ 2) (μ.prod ν) :=
    integrable_of_bdd (hK.pow_const 2) fun p => by
      simpa using abs_sq_sub_le (c := 0) (hKb p)
  calc ∫ y, (g y - m) ^ 2 ∂ν
      ≤ ∫ y, ∫ x, (F (x, y) - h x) ^ 2 ∂μ ∂ν := by
        refine integral_mono ?_ ?_ fun y => ?_
        · exact integrable_of_bdd ((hgm.sub_const m).pow_const 2) fun y => abs_sq_sub_le (hgb y)
        · exact hK2.integral_prod_right
        · rw [hD y]
          exact sq_integral_le μ (hK.comp (measurable_id.prodMk measurable_const))
            fun x => hKb (x, y)
    _ = ∫ x, ∫ y, (F (x, y) - h x) ^ 2 ∂ν ∂μ := (integral_integral_swap hK2).symm
    _ = ∫ x, cvar ν (fun y => F (x, y)) ∂μ := rfl

end TwoFactor

section Product

variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]

lemma measurable_fin_cons {n : ℕ} :
    Measurable fun p : α × (Fin n → α) => (Fin.cons p.1 p.2 : Fin (n + 1) → α) := by
  rw [measurable_pi_iff]
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · simpa using measurable_fst
  · simp only [Fin.cons_succ]; exact (measurable_pi_apply k).comp measurable_snd

/-- Efron–Stein on `Fin n` coordinates. -/
theorem cvar_pi_fin_le : ∀ (n : ℕ) (F : (Fin n → α) → ℝ), Measurable F → ∀ M : ℝ,
    (∀ x, |F x| ≤ M) →
    cvar (Measure.pi fun _ : Fin n => ν) F ≤
      ∑ j, ∫ x, cvar ν (fun s => F (update x j s)) ∂(Measure.pi fun _ : Fin n => ν) := by
  intro n
  induction n with
  | zero =>
    intro F _ M _
    have hc : F = fun _ => F default := funext fun x => congrArg F (Subsingleton.elim _ _)
    rw [hc]
    simp [cvar]
  | succ n ih =>
    intro F hF M hM
    set Pn := Measure.pi fun _ : Fin n => ν
    set P := Measure.pi fun _ : Fin (n + 1) => ν
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm
    have htr : ∀ Φ : (Fin (n + 1) → α) → ℝ,
        ∫ x, Φ x ∂P = ∫ p, Φ (Fin.cons p.1 p.2) ∂(ν.prod Pn) := by
      intro Φ
      rw [← hmp.integral_comp' Φ]
      simp [Fin.consEquiv]; rfl
    set G : α × (Fin n → α) → ℝ := fun p => F (Fin.cons p.1 p.2) with hG
    have hGm : Measurable G := hF.comp measurable_fin_cons
    have hGb : ∀ p, |G p| ≤ M := fun p => hM _
    have hcv : cvar P F = cvar (ν.prod Pn) G := by
      simp only [cvar]
      rw [htr (fun x => (F x - ∫ y, F y ∂P) ^ 2), htr F]
    have hGa : ∀ a, Measurable fun y => G (a, y) := fun a =>
      hGm.comp (measurable_const.prodMk measurable_id)
    -- the `j = 0` term
    have hupd0 : ∀ (p : α × (Fin n → α)) (s : α),
        F (update (Fin.cons p.1 p.2 : Fin (n + 1) → α) 0 s) = G (s, p.2) := by
      intro p s; simp [hG, Fin.update_cons_zero]
    have hupdS : ∀ (p : α × (Fin n → α)) (k : Fin n) (s : α),
        F (update (Fin.cons p.1 p.2 : Fin (n + 1) → α) k.succ s) = G (p.1, update p.2 k s) := by
      intro p k s; simp [hG, Fin.cons_update]
    -- measurability of the per-coordinate terms
    have hT0m : Measurable fun y : Fin n → α => cvar ν (fun s => G (s, y)) :=
      measurable_cvar ν (hGm.comp measurable_swap)
    have hTkm : ∀ k : Fin n, Measurable fun p : α × (Fin n → α) =>
        cvar ν (fun s => G (p.1, update p.2 k s)) := by
      intro k
      refine measurable_cvar ν (Φ := fun q : (α × (Fin n → α)) × α => G (q.1.1, update q.1.2 k q.2)) ?_
      exact hGm.comp (measurable_fst.fst.prodMk
        ((measurable_update' (a := k)).comp (measurable_fst.snd.prodMk measurable_snd)))
    have hcb : ∀ (φ : α → ℝ), (∀ s, |φ s| ≤ M) → |cvar ν φ| ≤ (M + M) ^ 2 :=
      fun φ hφ => abs_cvar_le ν hφ
    have hTk_int : ∀ k : Fin n, Integrable (fun p : α × (Fin n → α) =>
        cvar ν (fun s => G (p.1, update p.2 k s))) (ν.prod Pn) :=
      fun k => integrable_of_bdd (hTkm k) fun p => hcb _ fun s => hGb _
    have hRHS : ∑ j, ∫ x, cvar ν (fun s => F (update x j s)) ∂P =
        ∫ y, cvar ν (fun s => G (s, y)) ∂Pn +
          ∫ a, ∑ k, ∫ y, cvar ν (fun s => G (a, update y k s)) ∂Pn ∂ν := by
      rw [Fin.sum_univ_succ]
      congr 1
      · rw [htr]
        simp only [hupd0]
        rw [integral_prod (fun p : α × (Fin n → α) => cvar ν (fun s => G (s, p.2)))
          (integrable_of_bdd (hT0m.comp measurable_snd) fun p => hcb _ fun s => hGb _)]
        simp
      · rw [integral_finsetSum _ fun k _ => (hTk_int k).integral_prod_left]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [htr]
        simp only [hupdS]
        exact integral_prod _ (hTk_int k)
    rw [hcv, hRHS]
    refine (cvar_prod_le ν Pn hGm hGb).trans (add_le_add le_rfl ?_)
    refine integral_mono ?_ ?_ fun a => ?_
    · exact integrable_of_bdd (measurable_cvar Pn hGm) fun a => abs_cvar_le Pn fun y => hGb _
    · exact integrable_finsetSum _ fun k _ => (hTk_int k).integral_prod_left
    · exact ih (fun y => G (a, y)) (hGa a) M fun y => hGb _

/-- **Efron–Stein inequality** for a product of identical probability measures over a finite
index type: `Var F ≤ ∑ᵢ E[Varᵢ F]`. -/
theorem cvar_pi_le {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (ι → α) → ℝ)
    (hF : Measurable F) (M : ℝ) (hM : ∀ x, |F x| ≤ M) :
    cvar (Measure.pi fun _ : ι => ν) F ≤
      ∑ i, ∫ x, cvar ν (fun s => F (update x i s)) ∂(Measure.pi fun _ : ι => ν) := by
  set n := Fintype.card ι
  set e : ι ≃ Fin n := Fintype.equivFin ι
  set E := MeasurableEquiv.piCongrLeft (fun _ : ι => α) e.symm
  have hmp := (measurePreserving_piCongrLeft (fun _ : ι => ν) e.symm).symm
  have hEs : ∀ x : ι → α, E.symm x = fun k => x (e.symm k) := fun x => rfl
  have htr : ∀ Φ : (Fin n → α) → ℝ,
      ∫ x, Φ (E.symm x) ∂(Measure.pi fun _ : ι => ν) = ∫ y, Φ y ∂(Measure.pi fun _ : Fin n => ν) :=
    fun Φ => hmp.integral_comp' Φ
  set F' : (Fin n → α) → ℝ := fun y => F (E y) with hF'
  have hFF : ∀ x, F x = F' (E.symm x) := fun x => by simp [hF']
  have hF'm : Measurable F' := hF.comp E.measurable
  have key := cvar_pi_fin_le ν n F' hF'm M fun y => hM _
  have hL : cvar (Measure.pi fun _ : ι => ν) F = cvar (Measure.pi fun _ : Fin n => ν) F' := by
    simp only [cvar, hFF]
    rw [htr F', htr (fun y => (F' y - ∫ y, F' y ∂(Measure.pi fun _ : Fin n => ν)) ^ 2)]
  have hupd : ∀ (x : ι → α) (i : ι) (s : α), E.symm (update x i s) = update (E.symm x) (e i) s := by
    intro x i s
    rw [hEs, hEs]
    have := update_comp_equiv x e.symm i s
    simpa [Function.comp_def] using this
  have hR : ∀ i, ∫ x, cvar ν (fun s => F (update x i s)) ∂(Measure.pi fun _ : ι => ν) =
      ∫ y, cvar ν (fun s => F' (update y (e i) s)) ∂(Measure.pi fun _ : Fin n => ν) := by
    intro i
    simp only [hFF, hupd]
    exact htr (fun y => cvar ν (fun s => F' (update y (e i) s)))
  rw [hL, Finset.sum_congr rfl fun i _ => hR i]
  refine key.trans (le_of_eq ?_)
  exact (e.sum_comp fun k => ∫ y, cvar ν (fun s => F' (update y k s))
    ∂(Measure.pi fun _ : Fin n => ν)).symm

/-- Resampling one coordinate of a product measure preserves it. -/
theorem measurePreserving_update {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    MeasurePreserving (fun p : (ι → α) × α => update p.1 i p.2)
      ((Measure.pi fun _ : ι => ν).prod ν) (Measure.pi fun _ : ι => ν) := by
  refine ⟨measurable_update', (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (ι → α) × α => update p.1 i p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (update s i Set.univ) ×ˢ s i := by
    ext ⟨x, r⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · simpa [hj] using h1 j
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hu : ∀ j, ν (update s i Set.univ j) = update (fun j => ν (s j)) i 1 j := by
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [Finset.prod_congr rfl fun j _ => hu j, Finset.prod_update_of_mem (Finset.mem_univ i),
    one_mul, Finset.sdiff_singleton_eq_erase, mul_comm,
    Finset.mul_prod_erase _ (fun j => ν (s j)) (Finset.mem_univ i)]

/-- Integrating out one coordinate and integrating over the rest recovers the full integral. -/
theorem integral_integral_update {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    {g : (ι → α) → ℝ} (hg : Integrable g (Measure.pi fun _ : ι => ν)) :
    ∫ x, ∫ r, g (update x i r) ∂ν ∂(Measure.pi fun _ : ι => ν) =
      ∫ x, g x ∂(Measure.pi fun _ : ι => ν) := by
  have hmp := measurePreserving_update ν i
  have hgi : Integrable (fun p : (ι → α) × α => g (update p.1 i p.2))
      ((Measure.pi fun _ : ι => ν).prod ν) :=
    (hmp.integrable_comp hg.aestronglyMeasurable).2 hg
  rw [← integral_prod (fun p : (ι → α) × α => g (update p.1 i p.2)) hgi]
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hg.aestronglyMeasurable)]

end Product

end RieszPoincare.Providers.CubePoincare
