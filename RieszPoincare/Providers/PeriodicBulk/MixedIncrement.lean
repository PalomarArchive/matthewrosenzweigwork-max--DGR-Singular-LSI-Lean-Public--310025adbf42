module

/-
`prop:periodic-bulk#mixed-increment` (App. A, L4480–L4503), abstract `(Ω, σ)` form.

* `klein_increment_integral`: for a measure invariant under two commuting measurable
  involutions `s, t`, `∫ (B - A)(C - A) = (1/4) ∫ (D - B - C + A)²` with `A = g`, `B = g ∘ s`,
  `C = g ∘ t`, `D = g ∘ s ∘ t` (averaging over the four exchanges, L4492–L4499).
* `exchV i k`: exchange of label `x_i` with the `k`-th proposal `z_k`; it preserves
  `σ^{⊗N} ⊗ σ^{⊗m}`.
* `mixed_increment_nonneg`: for a weight on the `N+2` points `(X, z, v)` invariant under
  `x_i ↔ z` and `x_j ↔ v` (`i ≠ j`), the rectangle part of `⟨L_i f, L_j f⟩` is
  `(1/4) ∫ w (D - B - C + A)² ≥ 0`.
-/
public import RieszPoincare.Providers.Planar.Absorption
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Set Finset

/-- **Four-exchange averaging** (abstract form of L4492–L4499), with a weight `w`
invariant under both exchanges. -/
theorem klein_increment_integral {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (s t : E → E) (hs : MeasurePreserving s μ μ) (ht : MeasurePreserving t μ μ)
    (hs_emb : MeasurableEmbedding s) (ht_emb : MeasurableEmbedding t)
    (hss : ∀ p, s (s p) = p) (htt : ∀ p, t (t p) = p) (hst : ∀ p, s (t p) = t (s p))
    (w : E → ℝ) (hws : ∀ p, w (s p) = w p) (hwt : ∀ p, w (t p) = w p) (g : E → ℝ)
    (hint : Integrable (fun p => w p * ((g (s p) - g p) * (g (t p) - g p))) μ) :
    ∫ p, w p * ((g (s p) - g p) * (g (t p) - g p)) ∂μ =
      (1 / 4) * ∫ p, w p * (g (s (t p)) - g (s p) - g (t p) + g p) ^ 2 ∂μ := by
  set F : E → ℝ := fun p => w p * ((g (s p) - g p) * (g (t p) - g p))
  have h1 : ∫ p, F (s p) ∂μ = ∫ p, F p ∂μ := hs.integral_comp hs_emb F
  have h2 : ∫ p, F (t p) ∂μ = ∫ p, F p ∂μ := ht.integral_comp ht_emb F
  have h3 : ∫ p, F (s (t p)) ∂μ = ∫ p, F p ∂μ := by
    rw [ht.integral_comp ht_emb (fun p => F (s p)), h1]
  have i1 : Integrable (fun p => F (s p)) μ := (hs.integrable_comp_emb hs_emb).2 hint
  have i2 : Integrable (fun p => F (t p)) μ := (ht.integrable_comp_emb ht_emb).2 hint
  have i3 : Integrable (fun p => F (s (t p))) μ := (ht.integrable_comp_emb ht_emb).2 i1
  have hpt : ∀ p, F p + F (s p) + F (t p) + F (s (t p)) =
      w p * (g (s (t p)) - g (s p) - g (t p) + g p) ^ 2 := by
    intro p
    have e1 : t (s (t p)) = s p := by rw [← hst, htt]
    simp only [F, hss, htt, e1, hws, hwt]
    rw [hst]
    have := RieszPoincare.Providers.Planar.mixed_increment_identity (g p) (g (s p)) (g (t p))
      (g (t (s p)))
    rw [hst] at *
    linear_combination (4 * w p) * this
  have hsum : ∫ p, F p ∂μ + ∫ p, F (s p) ∂μ + ∫ p, F (t p) ∂μ + ∫ p, F (s (t p)) ∂μ =
      ∫ p, w p * (g (s (t p)) - g (s p) - g (t p) + g p) ^ 2 ∂μ := by
    have j1 : Integrable (fun p => F p + F (s p)) μ := hint.add i1
    have j2 : Integrable (fun p => F p + F (s p) + F (t p)) μ := j1.add i2
    rw [← integral_add hint i1, ← integral_add j1 i2, ← integral_add j2 i3]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [h1, h2, h3] at hsum
  change ∫ p, F p ∂μ = _
  linarith

/-! ### Exchanges of labels with proposals -/

variable {Ω : Type*} [MeasurableSpace Ω] {N m : ℕ}

/-- Exchange of label `x_i` with proposal `z_k`. -/
def exchV (i : Fin N) (k : Fin m) (p : (Fin N → Ω) × (Fin m → Ω)) :
    (Fin N → Ω) × (Fin m → Ω) :=
  (Function.update p.1 i (p.2 k), Function.update p.2 k (p.1 i))

omit [MeasurableSpace Ω] in
@[simp] lemma exchV_exchV (i : Fin N) (k : Fin m) (p : (Fin N → Ω) × (Fin m → Ω)) :
    exchV i k (exchV i k p) = p := by
  obtain ⟨X, Z⟩ := p
  simp [exchV]

omit [MeasurableSpace Ω] in
lemma exchV_comm (i j : Fin N) (hij : i ≠ j) (k l : Fin m) (hkl : k ≠ l)
    (p : (Fin N → Ω) × (Fin m → Ω)) :
    exchV i k (exchV j l p) = exchV j l (exchV i k p) := by
  obtain ⟨X, Z⟩ := p
  simp only [exchV, Function.update_of_ne hij, Function.update_of_ne hij.symm,
    Function.update_of_ne hkl, Function.update_of_ne hkl.symm]
  rw [Function.update_comm hij, Function.update_comm hkl]

lemma measurable_update_coord {α : Type*} [MeasurableSpace α] {n : ℕ} (F : α → Fin n → Ω)
    (hF : Measurable F) (i : Fin n) (v : α → Ω) (hv : Measurable v) :
    Measurable fun a => Function.update (F a) i (v a) := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j = i
  · subst h; simpa using hv
  · simp only [Function.update_of_ne h]; exact (measurable_pi_apply j).comp hF

lemma measurable_exchV (i : Fin N) (k : Fin m) : Measurable (exchV (Ω := Ω) i k) :=
  Measurable.prodMk
    (measurable_update_coord (fun p : (Fin N → Ω) × (Fin m → Ω) => p.1) measurable_fst i
      (fun p => p.2 k) ((measurable_pi_apply k).comp measurable_snd))
    (measurable_update_coord (fun p : (Fin N → Ω) × (Fin m → Ω) => p.2) measurable_snd k
      (fun p => p.1 i) ((measurable_pi_apply i).comp measurable_fst))

/-- `exchV i k` as a measurable equivalence. -/
def exchVEquiv (i : Fin N) (k : Fin m) :
    ((Fin N → Ω) × (Fin m → Ω)) ≃ᵐ ((Fin N → Ω) × (Fin m → Ω)) where
  toFun := exchV i k
  invFun := exchV i k
  left_inv := exchV_exchV i k
  right_inv := exchV_exchV i k
  measurable_toFun := measurable_exchV i k
  measurable_invFun := measurable_exchV i k

omit [MeasurableSpace Ω] in
lemma exchV_preimage_box (i : Fin N) (k : Fin m) (s : Fin N → Set Ω) (t : Fin m → Set Ω) :
    exchV i k ⁻¹' (Set.univ.pi s ×ˢ Set.univ.pi t) =
      Set.univ.pi (Function.update s i (t k)) ×ˢ Set.univ.pi (Function.update t k (s i)) := by
  ext ⟨X, Z⟩
  simp only [exchV, Set.mem_preimage, mem_prod, mem_univ_pi]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, fun l => ?_⟩
    · by_cases hj : j = i
      · subst hj; simpa using h2 k
      · simpa [Function.update_of_ne hj] using h1 j
    · by_cases hl : l = k
      · subst hl; simpa using h1 i
      · simpa [Function.update_of_ne hl] using h2 l
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, fun l => ?_⟩
    · by_cases hj : j = i
      · subst hj; simpa using h2 k
      · simpa [Function.update_of_ne hj] using h1 j
    · by_cases hl : l = k
      · subst hl; simpa using h1 i
      · simpa [Function.update_of_ne hl] using h2 l

lemma prod_update_measure (σ : Measure Ω) {n : ℕ} (s : Fin n → Set Ω) (i : Fin n) (u : Set Ω) :
    (∏ j, σ (Function.update s i u j)) * σ (s i) = (∏ j, σ (s j)) * σ u := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => σ (s j)) (Finset.mem_univ i)]
  have : ∏ j ∈ Finset.univ.erase i, σ (Function.update s i u j) =
      ∏ j ∈ Finset.univ.erase i, σ (s j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this, Function.update_self]
  ring

/-- `x_i ↔ z_k` preserves `σ^{⊗N} ⊗ σ^{⊗m}`. -/
theorem measurePreserving_exchV (σ : Measure Ω) [SigmaFinite σ] (i : Fin N) (k : Fin m) :
    MeasurePreserving (exchV i k) ((Measure.pi fun _ : Fin N => σ).prod
      (Measure.pi fun _ : Fin m => σ)) ((Measure.pi fun _ : Fin N => σ).prod
      (Measure.pi fun _ : Fin m => σ)) := by
  refine ⟨measurable_exchV i k, ?_⟩
  symm
  refine Measure.prod_eq_generateFrom generateFrom_pi generateFrom_pi isPiSystem_pi
    isPiSystem_pi (Measure.FiniteSpanningSetsIn.pi fun _ => σ.toFiniteSpanningSetsIn)
    (Measure.FiniteSpanningSetsIn.pi fun _ => σ.toFiniteSpanningSetsIn) ?_
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  have hs' : ∀ j, MeasurableSet (s j) := fun j => hs j (Set.mem_univ j)
  have ht' : ∀ j, MeasurableSet (t j) := fun j => ht j (Set.mem_univ j)
  have hmeas : MeasurableSet (Set.univ.pi s ×ˢ Set.univ.pi t) :=
    (MeasurableSet.univ_pi hs').prod (MeasurableSet.univ_pi ht')
  rw [Measure.map_apply (measurable_exchV i k) hmeas, exchV_preimage_box, Measure.prod_prod,
    Measure.pi_pi, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun l => σ (Function.update t k (s i) l))
      (Finset.mem_univ k), Function.update_self]
  have : ∏ l ∈ Finset.univ.erase k, σ (Function.update t k (s i) l) =
      ∏ l ∈ Finset.univ.erase k, σ (t l) :=
    Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [this, ← Finset.mul_prod_erase Finset.univ (fun l => σ (t l)) (Finset.mem_univ k)]
  have h := prod_update_measure σ s i (t k)
  calc (∏ j, σ (Function.update s i (t k) j)) * (σ (s i) * ∏ l ∈ Finset.univ.erase k, σ (t l))
      = ((∏ j, σ (Function.update s i (t k) j)) * σ (s i)) *
          ∏ l ∈ Finset.univ.erase k, σ (t l) := by ring
    _ = _ := by rw [h]; ring

/-- **Mixed-increment nonnegativity** (`prop:periodic-bulk#mixed-increment`, L4480–L4503).
On `(X, (z, v))` with measure `σ^{⊗N} ⊗ σ^{⊗2}`, let `w` be a weight invariant under the
exchanges `x_i ↔ z` and `x_j ↔ v` (`i ≠ j`; the Gibbs weight on the `N+2` points restricted
to admissibility). Then the rectangle part of `⟨L_i f, L_j f⟩`,
`∫ w (B - A)(C - A)` with `A = f(X)`, `B = f(X^{i→z})`, `C = f(X^{j→v})`,
equals `(1/4) ∫ w (D - B - C + A)² ≥ 0`, `D = f(X^{i→z, j→v})`. -/
theorem mixed_increment_nonneg (σ : Measure Ω) [SigmaFinite σ] (i j : Fin N) (hij : i ≠ j)
    (w : (Fin N → Ω) × (Fin 2 → Ω) → ℝ) (hw0 : ∀ p, 0 ≤ w p)
    (hwi : ∀ p, w (exchV i 0 p) = w p) (hwj : ∀ p, w (exchV j 1 p) = w p)
    (f : (Fin N → Ω) → ℝ)
    (hint : Integrable (fun p => w p * ((f (exchV i 0 p).1 - f p.1) * (f (exchV j 1 p).1 - f p.1)))
      ((Measure.pi fun _ : Fin N => σ).prod (Measure.pi fun _ : Fin 2 => σ))) :
    ∫ p, w p * ((f (exchV i 0 p).1 - f p.1) * (f (exchV j 1 p).1 - f p.1))
        ∂((Measure.pi fun _ : Fin N => σ).prod (Measure.pi fun _ : Fin 2 => σ)) =
      (1 / 4) * ∫ p, w p * (f (exchV i 0 (exchV j 1 p)).1 - f (exchV i 0 p).1
          - f (exchV j 1 p).1 + f p.1) ^ 2
        ∂((Measure.pi fun _ : Fin N => σ).prod (Measure.pi fun _ : Fin 2 => σ)) ∧
    0 ≤ ∫ p, w p * ((f (exchV i 0 p).1 - f p.1) * (f (exchV j 1 p).1 - f p.1))
        ∂((Measure.pi fun _ : Fin N => σ).prod (Measure.pi fun _ : Fin 2 => σ)) := by
  have hk : (0 : Fin 2) ≠ 1 := by decide
  have hid := klein_increment_integral _ _ _ (measurePreserving_exchV σ i 0)
    (measurePreserving_exchV σ j 1) (exchVEquiv i 0).measurableEmbedding
    (exchVEquiv j 1).measurableEmbedding (exchV_exchV i 0) (exchV_exchV j 1)
    (fun p => exchV_comm i j hij 0 1 hk p) w hwi hwj (fun p => f p.1) hint
  refine ⟨hid, ?_⟩
  rw [hid]
  exact mul_nonneg (by norm_num) (integral_nonneg fun p => mul_nonneg (hw0 p) (sq_nonneg _))

end RieszPoincare.Providers.PeriodicBulk
