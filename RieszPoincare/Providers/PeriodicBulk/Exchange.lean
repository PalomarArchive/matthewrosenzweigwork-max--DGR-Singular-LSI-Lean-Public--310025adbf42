module

/-
`prop:periodic-bulk#replacement-process` (App. A, L4403–L4419), abstract `(Ω, σ)` form
(the interface of L2402–L2410).

* `exch i : (X, z) ↦ (X^{i→z}, x_i)` is a measurable involution preserving `σ^{⊗N} ⊗ σ`;
* `gibbs_exchange_symm`: the Gibbs form of the weight on `N+1` points makes
  `ρ(X) b_X(z)` invariant under `x_i ↔ z` (detailed balance);
* `replacement_dirichlet_identity`: from that invariance,
  `⟨f, L_i f⟩ = -(1/2) ∫∫ ρ b |f(X^{i→z}) - f(X)|²`, i.e. the formula for `J`.
-/
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Set Finset

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- The exchange `x_i ↔ z`: `(X, z) ↦ (X^{i→z}, x_i)`. -/
def exch (i : Fin N) (p : (Fin N → Ω) × Ω) : (Fin N → Ω) × Ω :=
  (Function.update p.1 i p.2, p.1 i)

omit [MeasurableSpace Ω] in
@[simp] lemma exch_fst (i : Fin N) (p : (Fin N → Ω) × Ω) :
    (exch i p).1 = Function.update p.1 i p.2 := rfl

omit [MeasurableSpace Ω] in
@[simp] lemma exch_snd (i : Fin N) (p : (Fin N → Ω) × Ω) : (exch i p).2 = p.1 i := rfl

omit [MeasurableSpace Ω] in
@[simp] lemma exch_exch (i : Fin N) (p : (Fin N → Ω) × Ω) : exch i (exch i p) = p := by
  obtain ⟨X, z⟩ := p
  simp [exch]

lemma measurable_exch (i : Fin N) : Measurable (exch (Ω := Ω) i) := by
  refine Measurable.prodMk ?_ ((measurable_pi_apply i).comp measurable_fst)
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j = i
  · subst h
    simp only [Function.update_self]; exact measurable_snd
  · simp only [Function.update_of_ne h]; exact (measurable_pi_apply j).comp measurable_fst

/-- `exch i` as a measurable equivalence (it is an involution). -/
def exchEquiv (i : Fin N) : ((Fin N → Ω) × Ω) ≃ᵐ ((Fin N → Ω) × Ω) where
  toFun := exch i
  invFun := exch i
  left_inv := exch_exch i
  right_inv := exch_exch i
  measurable_toFun := measurable_exch i
  measurable_invFun := measurable_exch i

omit [MeasurableSpace Ω] in
lemma exch_preimage_box (i : Fin N) (s : Fin N → Set Ω) (t : Set Ω) :
    exch i ⁻¹' (Set.univ.pi s ×ˢ t) = Set.univ.pi (Function.update s i t) ×ˢ s i := by
  ext ⟨X, z⟩
  simp only [Set.mem_preimage, mem_prod, mem_univ_pi, exch_fst, exch_snd]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, by simpa using h1 i⟩
    by_cases hj : j = i
    · subst hj; simpa using h2
    · simpa [Function.update_of_ne hj] using h1 j
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, by simpa using h1 i⟩
    by_cases hj : j = i
    · subst hj; simpa using h2
    · simpa [Function.update_of_ne hj] using h1 j

/-- The exchange `x_i ↔ z` preserves `σ^{⊗N} ⊗ σ`. -/
theorem measurePreserving_exch (σ : Measure Ω) [SigmaFinite σ] (i : Fin N) :
    MeasurePreserving (exch i) ((Measure.pi fun _ : Fin N => σ).prod σ)
      ((Measure.pi fun _ : Fin N => σ).prod σ) := by
  refine ⟨measurable_exch i, ?_⟩
  symm
  refine Measure.prod_eq_generateFrom generateFrom_pi MeasurableSpace.generateFrom_measurableSet isPiSystem_pi
    MeasurableSpace.isPiSystem_measurableSet (Measure.FiniteSpanningSetsIn.pi fun _ => σ.toFiniteSpanningSetsIn)
    σ.toFiniteSpanningSetsIn ?_
  rintro _ ⟨s, hs, rfl⟩ t ht
  have hs' : ∀ j, MeasurableSet (s j) := fun j => hs j (Set.mem_univ j)
  have hmeas : MeasurableSet (Set.univ.pi s ×ˢ t) :=
    (MeasurableSet.univ_pi hs').prod ht
  rw [Measure.map_apply (measurable_exch i) hmeas, exch_preimage_box, Measure.prod_prod,
    Measure.pi_pi, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => σ (s j)) (Finset.mem_univ i)]
  have : ∏ j ∈ Finset.univ.erase i, σ (Function.update s i t j) =
      ∏ j ∈ Finset.univ.erase i, σ (s j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this, Function.update_self]
  ring

/-- Invariance of a weighted integral under the exchange, for a weight `w` with
`w ∘ exch i = w` (the form of detailed balance used in the source). -/
theorem integral_exch_of_symm (σ : Measure Ω) [SigmaFinite σ] (i : Fin N)
    (g : (Fin N → Ω) × Ω → ℝ) :
    ∫ p, g (exch i p) ∂((Measure.pi fun _ : Fin N => σ).prod σ) =
      ∫ p, g p ∂((Measure.pi fun _ : Fin N => σ).prod σ) :=
  (measurePreserving_exch σ i).integral_comp' (f := exchEquiv i) g

/-- **Dirichlet-form identity** (`prop:periodic-bulk#replacement-process`, L4414–L4419):
if `w(X,z) = ρ(X) b_X(z)` is invariant under `x_i ↔ z`, then
`∫∫ w f(X) (f(X^{i→z}) - f(X)) = -(1/2) ∫∫ w (f(X^{i→z}) - f(X))²`.
Only the integrability of the left integrand is assumed. -/
theorem replacement_dirichlet_identity (σ : Measure Ω) [SigmaFinite σ] (i : Fin N)
    (w : (Fin N → Ω) × Ω → ℝ) (hw : ∀ p, w (exch i p) = w p) (f : (Fin N → Ω) → ℝ)
    (hint : Integrable (fun p => w p * f p.1 * (f (exch i p).1 - f p.1))
      ((Measure.pi fun _ : Fin N => σ).prod σ)) :
    ∫ p, w p * f p.1 * (f (exch i p).1 - f p.1) ∂((Measure.pi fun _ : Fin N => σ).prod σ) =
      -(1 / 2) * ∫ p, w p * (f (exch i p).1 - f p.1) ^ 2
        ∂((Measure.pi fun _ : Fin N => σ).prod σ) := by
  set μ := (Measure.pi fun _ : Fin N => σ).prod σ
  set F : (Fin N → Ω) × Ω → ℝ := fun p => w p * f p.1 * (f (exch i p).1 - f p.1)
  have hswap : ∫ p, F (exch i p) ∂μ = ∫ p, F p ∂μ := integral_exch_of_symm σ i F
  have hint' : Integrable (fun p => F (exch i p)) μ :=
    ((measurePreserving_exch σ i).integrable_comp_emb (exchEquiv i).measurableEmbedding).2 hint
  have hsum : ∀ p, F p + F (exch i p) = -(w p * (f (exch i p).1 - f p.1) ^ 2) := by
    intro p
    simp only [F, exch_exch, hw]
    ring
  have h2 : ∫ p, F p ∂μ + ∫ p, F (exch i p) ∂μ =
      -∫ p, w p * (f (exch i p).1 - f p.1) ^ 2 ∂μ := by
    rw [← integral_add hint hint', ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall hsum)
  rw [hswap] at h2
  change ∫ p, F p ∂μ = _
  linarith

/-! ### Gibbs form implies the exchange symmetry -/

/-- Pair energy `∑_{j<k} G(y_j, y_k)`, written as half the off-diagonal sum. -/
noncomputable def pairEnergy {n : ℕ} (G : Ω → Ω → ℝ) (Y : Fin n → Ω) : ℝ :=
  (1 / 2) * ∑ j, ∑ k, if j = k then 0 else G (Y j) (Y k)

omit [MeasurableSpace Ω] in
lemma pairEnergy_perm {n : ℕ} (G : Ω → Ω → ℝ) (Y : Fin n → Ω) (e : Equiv.Perm (Fin n)) :
    pairEnergy G (Y ∘ e) = pairEnergy G Y := by
  unfold pairEnergy
  congr 1
  set F : Fin n → Fin n → ℝ := fun j k => if j = k then 0 else G (Y j) (Y k)
  have hF : ∀ j k, (if j = k then (0:ℝ) else G ((Y ∘ e) j) ((Y ∘ e) k)) = F (e j) (e k) := by
    intro j k; simp [F, e.injective.eq_iff]
  simp_rw [hF]
  rw [← Equiv.sum_comp e (fun j => ∑ k, F j k)]
  exact Finset.sum_congr rfl fun j _ => Equiv.sum_comp e (fun k => F (e j) k)

omit [MeasurableSpace Ω] in
lemma pairEnergy_snoc (G : Ω → Ω → ℝ) (hG : ∀ x y, G x y = G y x) (X : Fin N → Ω) (z : Ω) :
    pairEnergy G (Fin.snoc (α := fun _ => Ω) X z) = pairEnergy G X + ∑ j, G z (X j) := by
  unfold pairEnergy
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_inj,
    (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne', if_false, if_true,
    Finset.sum_add_distrib]
  simp only [add_zero]
  rw [show (∑ j, G (X j) z) = ∑ j, G z (X j) from Finset.sum_congr rfl fun j _ => hG _ _]
  ring

/-- Configuration `X + z` on `N+1` sites (the new point last). -/
def addPt (X : Fin N → Ω) (z : Ω) : Fin (N + 1) → Ω := Fin.snoc (α := fun _ => Ω) X z

omit [MeasurableSpace Ω] in
lemma addPt_exch (X : Fin N → Ω) (z : Ω) (i : Fin N) :
    addPt (Function.update X i z) (X i) =
      addPt X z ∘ Equiv.swap i.castSucc (Fin.last N) := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp [addPt, Equiv.swap_apply_right]
  · by_cases hj : j = i
    · subst hj; simp [addPt, Equiv.swap_apply_left]
    · have h1 : j.castSucc ≠ i.castSucc := fun h => hj (Fin.castSucc_injective _ h)
      have h2 : j.castSucc ≠ Fin.last N := (Fin.castSucc_lt_last _).ne
      simp [addPt, Equiv.swap_apply_of_ne_of_ne h1 h2, Function.update_of_ne hj]

omit [MeasurableSpace Ω] in
/-- **Detailed balance from the Gibbs form** (`prop:periodic-bulk#replacement-process`,
L4408–L4413). Admissibility `adm` is any predicate on finite configurations invariant under
relabeling and inherited by sub-configurations (`adm (X + z) → adm X`); `G` is a symmetric
pair potential and `a` the coupling. With
`ρ(X) = e^{-a E(X)} 1{X adm}` and `b_X(z) = e^{-a ∑_j G(z,x_j)} 1{X + z adm}`,
the product `ρ(X) b_X(z)` is the Gibbs weight on `N+1` points restricted to admissibility,
hence invariant under `x_i ↔ z`. -/
theorem gibbs_exchange_symm (G : Ω → Ω → ℝ) (hG : ∀ x y, G x y = G y x) (a : ℝ)
    (adm : ∀ n, (Fin n → Ω) → Prop) [∀ n Y, Decidable (adm n Y)]
    (hperm : ∀ n (Y : Fin n → Ω) (e : Equiv.Perm (Fin n)), adm n (Y ∘ e) ↔ adm n Y)
    (hmono : ∀ (Y : Fin N → Ω) z, adm (N + 1) (addPt Y z) → adm N Y)
    (i : Fin N) (p : (Fin N → Ω) × Ω) :
    let ρ : (Fin N → Ω) → ℝ := fun X => Real.exp (-a * pairEnergy G X) * (if adm N X then 1 else 0)
    let b : (Fin N → Ω) → Ω → ℝ := fun X z =>
      Real.exp (-a * ∑ j, G z (X j)) * (if adm (N + 1) (addPt X z) then 1 else 0)
    ρ (exch i p).1 * b (exch i p).1 (exch i p).2 = ρ p.1 * b p.1 p.2 := by
  intro ρ b
  obtain ⟨X, z⟩ := p
  -- both sides equal `exp(-a E(X+z)) 1{X+z adm}`
  have key : ∀ (Y : Fin N → Ω) (w : Ω), ρ Y * b Y w =
      Real.exp (-a * pairEnergy G (addPt Y w)) * (if adm (N + 1) (addPt Y w) then 1 else 0) := by
    intro Y w
    simp only [ρ, b, addPt, pairEnergy_snoc G hG]
    by_cases h : adm (N + 1) (Fin.snoc (α := fun _ => Ω) Y w)
    · have hY : adm N Y := hmono Y w h
      simp only [h, hY, if_true, mul_one]
      rw [← Real.exp_add]; ring_nf
    · simp [h]
  simp only [exch]
  rw [key, key, addPt_exch, pairEnergy_perm]
  simp only [hperm]

end RieszPoincare.Providers.PeriodicBulk
