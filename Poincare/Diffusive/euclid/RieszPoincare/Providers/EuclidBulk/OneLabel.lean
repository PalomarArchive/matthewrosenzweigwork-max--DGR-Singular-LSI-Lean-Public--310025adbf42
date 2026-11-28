import RieszPoincare.Providers.TagEuclid.GasBounds

/-!
# One-label domination and the `k`-label occupation bound for abstract gases

Graph nodes `pr:euclidean-bulk#one-label-domination` (L2322–L2336) and the probabilistic part
of `eq:eu-cell-probability` (L2337–L2343), in unnormalised (Lebesgue-integral) form on
`Fin (n+1) → α` with product reference `μ^{n+1}` and weight `gasW g θ` of the TagEuclid gas.

* `tagW_lintegral_ge`: Jensen, `∫ e^{-U_Y} dμ ≥ e^{-θ n K}` for a.e. exterior `Y`;
* `insert_dom`: for a functional `H` not depending on label `i`,
  `∫ F(Yᵢ) H(Y) w ≤ e^{θ n K} (∫ F dμ) ∫ H(Y) w` ("the conditional law of one label given any
  partial information on the others is `≤ e^{θ n K} μ`");
* `lintegral_all_mem_le`: successive conditioning, `∫ 1{Yₘ ∈ S ∀ m ∈ T} w ≤ (e^{θnK} μ S)^{|T|} Z`;
* `lintegral_count_gt_le`: union bound, `∫ 1{#{l : Y_l ∈ S} > k} w ≤ binom(n+1,k+1) (e^{θnK} μ S)^{k+1} Z`.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace RieszPoincare.Providers.EuclidBulk

open RieszPoincare.Providers.TagEuclid

variable {α : Type*} [MeasurableSpace α]

section bounds

variable (μ : Measure α) [IsProbabilityMeasure μ] (g : α → α → ℝ)
  (hg : Measurable (Function.uncurry g)) (hgs : ∀ x y, g x y = g y x) (hg0 : ∀ x y, 0 ≤ g x y)
  {θ : ℝ} (hθ : 0 ≤ θ) {K : ℝ} (hK0 : 0 ≤ K)
  (hK : ∀ᵐ y ∂μ, ∫⁻ x, ENNReal.ofReal (g x y) ∂μ ≤ ENNReal.ofReal K)

include hg hg0 hθ hK0 hK in
/-- Jensen lower bound for the one-tag normaliser (`Z_Y ≥ e^{-θ n K}`, L2324–L2326). -/
theorem tagW_lintegral_ge (n : ℕ) :
    ∀ᵐ Y ∂(Measure.pi fun _ : Fin n => μ),
      ENNReal.ofReal (Real.exp (-(θ * n * K))) ≤ ∫⁻ x, tagW g θ x Y ∂μ := by
  have hae : ∀ᵐ Y ∂(Measure.pi fun _ : Fin n => μ), ∀ j, ∫⁻ x, ENNReal.ofReal (g x (Y j)) ∂μ ≤
      ENNReal.ofReal K := by
    rw [ae_all_iff]
    intro j
    exact (measurePreserving_eval (fun _ : Fin n => μ) j).quasiMeasurePreserving.ae hK
  refine hae.mono fun Y hY => ?_
  have hJ := exp_neg_jensen μ (fun x => θ * ∑ j, g x (Y j))
    (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
      hg.comp (f := fun x => (x, Y j)) (by fun_prop)))
    (fun x => mul_nonneg hθ (Finset.sum_nonneg fun j _ => hg0 _ _)) (θ * n * K)
    (by positivity) ?_
  · simpa [tagW] using hJ
  · refine (lintegral_ofReal_mul_sum_le μ hθ (fun j x => g x (Y j)) (fun j x => hg0 _ _)
      (fun j => hg.comp (f := fun x => (x, Y j)) (by fun_prop)) _ hY).trans_eq ?_
    rw [measure_univ, mul_one, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hθ, ENNReal.ofReal_natCast]
    ring

/-- Insertion of label `i` at the position `x` into an exterior configuration `Y`. -/
def ins {n : ℕ} (i : Fin (n + 1)) (x : α) (Y : Fin n → α) : Fin (n + 1) → α :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) i).symm (x, Y)

lemma ins_eq {n : ℕ} (i : Fin (n + 1)) (x : α) (Y : Fin n → α) :
    ins i x Y = Fin.insertNth (α := fun _ => α) i x Y := rfl

lemma measurable_ins {n : ℕ} (i : Fin (n + 1)) :
    Measurable fun p : α × (Fin n → α) => ins i p.1 p.2 :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) i).symm.measurable

lemma measurable_ins_left {n : ℕ} (i : Fin (n + 1)) (x : α) :
    Measurable (ins (n := n) i x) := by
  unfold ins
  exact (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) i).symm.measurable.comp
    measurable_prodMk_left

lemma measurable_tagW_left (g : α → α → ℝ) (hg : Measurable (Function.uncurry g)) (θ : ℝ)
    {n : ℕ} (x : α) : Measurable fun Y : Fin n → α => tagW g θ x Y :=
  (measurable_tagW g hg θ n).comp (f := fun Y : Fin n → α => (x, Y)) measurable_prodMk_left

lemma update_ins {n : ℕ} (i : Fin (n + 1)) (x x' : α) (Y : Fin n → α) :
    Function.update (ins i x Y) i x' = ins i x' Y := by
  rw [ins_eq, ins_eq, Fin.update_insertNth]

lemma ins_self {n : ℕ} (i : Fin (n + 1)) (Y : Fin (n + 1) → α) :
    ins i (Y i) (fun j => Y (i.succAbove j)) = Y :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) i).symm_apply_apply Y

omit [MeasurableSpace α] in
lemma gasW_succAbove (g : α → α → ℝ) (hgs : ∀ x y, g x y = g y x) (θ : ℝ) {n : ℕ}
    (i : Fin (n + 1)) (Y : Fin (n + 1) → α) :
    gasW g θ Y = gasW g θ (fun j => Y (i.succAbove j)) * tagW g θ (Y i) (fun j => Y (i.succAbove j)) := by
  unfold gasW tagW
  rw [pairSum_succAbove g hgs Y i, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

include hg hgs in
/-- Insertion identity with an exterior functional: integrating out label `i`. -/
theorem lintegral_insert_ext {n : ℕ} (i : Fin (n + 1)) (F : α → ℝ≥0∞) (hF : Measurable F)
    (H : (Fin (n + 1) → α) → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ Y, F (Y i) * H Y * gasW g θ Y ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      ∫⁻ x, F x * ∫⁻ Y, H (ins i x Y) * (gasW g θ Y * tagW g θ x Y)
        ∂(Measure.pi fun _ : Fin n => μ) ∂μ := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) i
  have hep := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i
  let Ψ : α × (Fin n → α) → ℝ≥0∞ := fun p =>
    F p.1 * (H (ins i p.1 p.2) * (gasW g θ p.2 * tagW g θ p.1 p.2))
  have hΨm : Measurable Ψ :=
    (hF.comp measurable_fst).mul ((hH.comp (measurable_ins i)).mul
      (((measurable_gasW g hg θ n).comp measurable_snd).mul (measurable_tagW g hg θ n)))
  have hpt : ∀ Y : Fin (n + 1) → α, F (Y i) * H Y * gasW g θ Y = Ψ (e Y) := by
    intro Y
    have h1 : e Y = (Y i, fun j => Y (i.succAbove j)) := rfl
    rw [h1]
    simp only [Ψ]
    rw [ins_self i Y, gasW_succAbove g hgs θ i Y]
    ring
  have h2 : ∫⁻ Y, F (Y i) * H Y * gasW g θ Y ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      ∫⁻ p, Ψ p ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) := by
    rw [lintegral_congr hpt]
    exact hep.lintegral_comp hΨm
  rw [h2, lintegral_prod _ hΨm.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hm : Measurable fun Y : Fin n → α => H (ins i x Y) * (gasW g θ Y * tagW g θ x Y) :=
    (hH.comp (measurable_ins_left i x)).mul
      ((measurable_gasW g hg θ n).mul (measurable_tagW_left g hg θ x))
  simp only [Ψ]
  exact lintegral_const_mul _ hm

include hg hgs hg0 hθ hK0 hK in
/-- **One-label domination** (L2327–L2330): if `H` does not depend on label `i`, then
`∫ F(Yᵢ) H w ≤ e^{θ n K} (∫ F dμ) ∫ H w`. -/
theorem insert_dom {n : ℕ} (i : Fin (n + 1)) (F : α → ℝ≥0∞) (hF : Measurable F)
    (H : (Fin (n + 1) → α) → ℝ≥0∞) (hH : Measurable H)
    (hHi : ∀ Y x, H (Function.update Y i x) = H Y) :
    ∫⁻ Y, F (Y i) * H Y * gasW g θ Y ∂(Measure.pi fun _ : Fin (n + 1) => μ) ≤
      ENNReal.ofReal (Real.exp (θ * n * K)) * (∫⁻ x, F x ∂μ) *
        ∫⁻ Y, H Y * gasW g θ Y ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
  have : Nonempty α := μ.nonempty_of_neZero
  obtain ⟨x₀⟩ := this
  set π := Measure.pi fun _ : Fin n => μ
  have hHx : ∀ x x' (Y : Fin n → α), H (ins i x Y) = H (ins i x' Y) := by
    intro x x' Y
    rw [← hHi (ins i x Y) x', update_ins]
  set A := ∫⁻ Y, H (ins i x₀ Y) * gasW g θ Y ∂π
  have hins : Measurable fun Y : Fin n → α => ins i x₀ Y := measurable_ins_left i x₀
  have hHm' : Measurable fun Y : Fin n → α => H (ins i x₀ Y) := hH.comp hins
  -- upper bound for the left side
  have hL : ∫⁻ Y, F (Y i) * H Y * gasW g θ Y ∂(Measure.pi fun _ : Fin (n + 1) => μ) ≤
      (∫⁻ x, F x ∂μ) * A := by
    rw [lintegral_insert_ext μ g hg hgs i F hF H hH, ← lintegral_mul_const _ hF]
    refine lintegral_mono fun x => mul_le_mul_right ?_ _
    refine lintegral_mono fun Y => ?_
    rw [hHx x x₀ Y]
    calc H (ins i x₀ Y) * (gasW g θ Y * tagW g θ x Y)
        ≤ H (ins i x₀ Y) * (gasW g θ Y * 1) :=
          mul_le_mul_right (mul_le_mul_right (tagW_le_one g hg0 hθ x Y) _) _
      _ = H (ins i x₀ Y) * gasW g θ Y := by rw [mul_one]
  -- lower bound for the right side
  have hR : ENNReal.ofReal (Real.exp (-(θ * n * K))) * A ≤
      ∫⁻ Y, H Y * gasW g θ Y ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
    have h1 := lintegral_insert_ext μ g hg hgs (θ := θ) i (fun _ => 1) measurable_const H hH
    simp only [one_mul] at h1
    rw [h1]
    have hmeas : Measurable (Function.uncurry fun (x : α) (Y : Fin n → α) =>
        H (ins i x₀ Y) * (gasW g θ Y * tagW g θ x Y)) :=
      (hHm'.comp measurable_snd).mul (((measurable_gasW g hg θ n).comp measurable_snd).mul
        (measurable_tagW g hg θ n))
    have h2 : ∫⁻ x, ∫⁻ Y, H (ins i x Y) * (gasW g θ Y * tagW g θ x Y) ∂π ∂μ =
        ∫⁻ x, ∫⁻ Y, H (ins i x₀ Y) * (gasW g θ Y * tagW g θ x Y) ∂π ∂μ := by
      refine lintegral_congr fun x => lintegral_congr fun Y => ?_
      rw [hHx x x₀ Y]
    rw [h2, lintegral_lintegral_swap hmeas.aemeasurable]
    calc ENNReal.ofReal (Real.exp (-(θ * n * K))) * A
        = ∫⁻ Y, ENNReal.ofReal (Real.exp (-(θ * n * K))) * (H (ins i x₀ Y) * gasW g θ Y) ∂π :=
          (lintegral_const_mul _ (hHm'.mul (measurable_gasW g hg θ n))).symm
      _ ≤ _ := by
        refine lintegral_mono_ae ((tagW_lintegral_ge μ g hg hg0 hθ hK0 hK n).mono fun Y hY => ?_)
        have hmx : Measurable fun x => tagW g θ x Y :=
          (measurable_tagW g hg θ n).comp (f := fun x => (x, Y)) (by fun_prop)
        calc ENNReal.ofReal (Real.exp (-(θ * n * K))) * (H (ins i x₀ Y) * gasW g θ Y)
            = (H (ins i x₀ Y) * gasW g θ Y) * ENNReal.ofReal (Real.exp (-(θ * n * K))) :=
              mul_comm _ _
          _ ≤ (H (ins i x₀ Y) * gasW g θ Y) * ∫⁻ x, tagW g θ x Y ∂μ := mul_le_mul_right hY _
          _ = ∫⁻ x, H (ins i x₀ Y) * (gasW g θ Y * tagW g θ x Y) ∂μ := by
              rw [← lintegral_const_mul _ hmx]
              simp_rw [mul_assoc]
  have hc : ENNReal.ofReal (Real.exp (θ * n * K)) * ENNReal.ofReal (Real.exp (-(θ * n * K))) =
      1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
  calc ∫⁻ Y, F (Y i) * H Y * gasW g θ Y ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      ≤ (∫⁻ x, F x ∂μ) * A := hL
    _ = ENNReal.ofReal (Real.exp (θ * n * K)) * (∫⁻ x, F x ∂μ) *
          (ENNReal.ofReal (Real.exp (-(θ * n * K))) * A) := by
        rw [mul_comm (ENNReal.ofReal (Real.exp (θ * n * K))), mul_assoc, ← mul_assoc _ _ A, hc,
          one_mul]
    _ ≤ _ := mul_le_mul_right hR _

/-- The indicator of `{Y | ∀ m ∈ T, Y m ∈ S}`. -/
noncomputable def allMem {m : ℕ} (S : Set α) (T : Finset (Fin m)) (Y : Fin m → α) : ℝ≥0∞ :=
  Set.indicator {Y : Fin m → α | ∀ l ∈ T, Y l ∈ S} 1 Y

omit [MeasurableSpace α] in
lemma allMem_insert {m : ℕ} (S : Set α) {T : Finset (Fin m)} {i : Fin m} (Y : Fin m → α) :
    allMem S (insert i T) Y = S.indicator 1 (Y i) * allMem S T Y := by
  classical
  unfold allMem
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.forall_mem_insert, Pi.one_apply]
  split_ifs <;> simp_all

lemma measurable_allMem {m : ℕ} {S : Set α} (hS : MeasurableSet S) (T : Finset (Fin m)) :
    Measurable (allMem S T) := by
  unfold allMem
  refine measurable_const.indicator ?_
  have : {Y : Fin m → α | ∀ l ∈ T, Y l ∈ S} = ⋂ l ∈ T, (fun Y : Fin m → α => Y l) ⁻¹' S := by
    ext Y; simp
  rw [this]
  exact Finset.measurableSet_biInter _ fun l _ => measurable_pi_apply l hS

omit [MeasurableSpace α] in
lemma allMem_update {m : ℕ} (S : Set α) {T : Finset (Fin m)} {i : Fin m} (hi : i ∉ T)
    (Y : Fin m → α) (x : α) : allMem S T (Function.update Y i x) = allMem S T Y := by
  classical
  have h : (∀ l ∈ T, Function.update Y i x l ∈ S) ↔ (∀ l ∈ T, Y l ∈ S) := by
    refine forall₂_congr fun l hl => ?_
    rw [Function.update_of_ne (by rintro rfl; exact hi hl)]
  unfold allMem
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, h]

include hg hgs hg0 hθ hK0 hK in
/-- **Successive conditioning** (L2330–L2336): `∫ 1{Yₘ ∈ S, m ∈ T} w ≤ (e^{θnK} μ S)^{|T|} Z`. -/
theorem lintegral_all_mem_le {n : ℕ} {S : Set α} (hS : MeasurableSet S) (T : Finset (Fin (n + 1))) :
    ∫⁻ Y, allMem S T Y * gasW g θ Y ∂(Measure.pi fun _ : Fin (n + 1) => μ) ≤
      (ENNReal.ofReal (Real.exp (θ * n * K)) * μ S) ^ T.card * gasZ μ g θ (n + 1) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, pow_zero, one_mul, gasZ]
    refine lintegral_mono fun Y => ?_
    simp [allMem]
  | @insert i T hi ih =>
    have hS1 : Measurable (S.indicator (1 : α → ℝ≥0∞)) := measurable_const.indicator hS
    calc ∫⁻ Y, allMem S (insert i T) Y * gasW g θ Y ∂(Measure.pi fun _ : Fin (n + 1) => μ)
        = ∫⁻ Y, S.indicator 1 (Y i) * allMem S T Y * gasW g θ Y
            ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
          refine lintegral_congr fun Y => ?_
          rw [allMem_insert]
      _ ≤ ENNReal.ofReal (Real.exp (θ * n * K)) * (∫⁻ x, S.indicator 1 x ∂μ) *
            ∫⁻ Y, allMem S T Y * gasW g θ Y ∂(Measure.pi fun _ : Fin (n + 1) => μ) :=
          insert_dom μ g hg hgs hg0 hθ hK0 hK i _ hS1 _ (measurable_allMem hS T)
            (fun Y x => allMem_update S hi Y x)
      _ ≤ ENNReal.ofReal (Real.exp (θ * n * K)) * μ S *
            ((ENNReal.ofReal (Real.exp (θ * n * K)) * μ S) ^ T.card * gasZ μ g θ (n + 1)) := by
          rw [lintegral_indicator_one hS]
          exact mul_le_mul_right ih _
      _ = _ := by rw [Finset.card_insert_of_notMem hi, pow_succ]; ring

omit [MeasurableSpace α] in
lemma count_gt_subset {m : ℕ} [DecidableEq (Fin m)] (S : Set α) [DecidablePred (· ∈ S)] (k : ℕ)
    (Y : Fin m → α) (hY : k < (Finset.univ.filter fun l => Y l ∈ S).card) :
    ∃ T ∈ Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin m)), ∀ l ∈ T, Y l ∈ S := by
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq (s := Finset.univ.filter fun l => Y l ∈ S)
    (n := k + 1) (by omega)
  refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, fun l hl => ?_⟩
  exact (Finset.mem_filter.mp (hT hl)).2

include hg hgs hg0 hθ hK0 hK in
/-- **Union over labels** (L2337–L2341):
`∫ 1{#{l : Y_l ∈ S} > k} w ≤ binom(n+1, k+1) (e^{θnK} μ S)^{k+1} Z`. -/
theorem lintegral_count_gt_le {n : ℕ} {S : Set α} (hS : MeasurableSet S) [DecidablePred (· ∈ S)]
    (k : ℕ) :
    ∫⁻ Y, Set.indicator {Y : Fin (n + 1) → α | k < (Finset.univ.filter fun l => Y l ∈ S).card} 1 Y *
        gasW g θ Y ∂(Measure.pi fun _ : Fin (n + 1) => μ) ≤
      ((n + 1).choose (k + 1) : ℝ≥0∞) *
        ((ENNReal.ofReal (Real.exp (θ * n * K)) * μ S) ^ (k + 1) * gasZ μ g θ (n + 1)) := by
  classical
  set 𝒯 := Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin (n + 1)))
  have hpt : ∀ Y : Fin (n + 1) → α,
      Set.indicator {Y : Fin (n + 1) → α | k < (Finset.univ.filter fun l => Y l ∈ S).card} 1 Y ≤
        ∑ T ∈ 𝒯, allMem S T Y := by
    intro Y
    by_cases hY : k < (Finset.univ.filter fun l => Y l ∈ S).card
    · rw [Set.indicator_of_mem (by exact hY)]
      obtain ⟨T, hT, hTS⟩ := count_gt_subset S k Y hY
      refine le_trans ?_ (Finset.single_le_sum (f := fun T => allMem S T Y)
        (fun _ _ => by simp) hT)
      simp [allMem, Set.indicator_of_mem (show Y ∈ {Y : Fin (n + 1) → α | ∀ l ∈ T, Y l ∈ S}
        from hTS)]
    · rw [Set.indicator_of_notMem (by exact hY)]
      exact by simp
  calc ∫⁻ Y, Set.indicator {Y : Fin (n + 1) → α |
          k < (Finset.univ.filter fun l => Y l ∈ S).card} 1 Y * gasW g θ Y
          ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      ≤ ∫⁻ Y, ∑ T ∈ 𝒯, allMem S T Y * gasW g θ Y ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
        refine lintegral_mono fun Y => ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_left (hpt Y) _
    _ = ∑ T ∈ 𝒯, ∫⁻ Y, allMem S T Y * gasW g θ Y ∂(Measure.pi fun _ : Fin (n + 1) => μ) :=
        lintegral_finsetSum _ fun T _ => (measurable_allMem hS T).mul (measurable_gasW g hg θ _)
    _ ≤ ∑ T ∈ 𝒯, (ENNReal.ofReal (Real.exp (θ * n * K)) * μ S) ^ (k + 1) *
          gasZ μ g θ (n + 1) := by
        refine Finset.sum_le_sum fun T hT => ?_
        have := lintegral_all_mem_le μ g hg hgs hg0 hθ hK0 hK hS T
        rwa [(Finset.mem_powersetCard.mp hT).2] at this
    _ = _ := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

end bounds

end RieszPoincare.Providers.EuclidBulk
