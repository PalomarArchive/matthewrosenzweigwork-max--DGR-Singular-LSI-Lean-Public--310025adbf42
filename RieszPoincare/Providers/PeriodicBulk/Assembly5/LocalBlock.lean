module

/-
`prop:periodic-bulk#local-block-gradient` (App. A, L4823–L4866):

> `∑_i ∫_{Y admissible} Var_{ν_Y} f dP_{-i}(Y) ≤ C_{K,M} ∫ ∑_i |∇_i f|² dP`.

INTERNAL PROVIDER STATEMENT (graph node `prop:periodic-bulk#local-block-gradient`; no frozen
anchor). Encoding (as in `Assembly2.OneTag`): the exterior is `Y = X_{-i}`; `ν_Y = tagLaw g q β i X`
and the admissibility `torusAdm … (X ∘ i.succAbove)` depend on `X` only through `X_{-i}`, so
integrating against `P = CanonicalLaw g q β` is integrating against the marginal `P_{-i}`. The test
function on the tag slot is `x ↦ f(X^{i→x})`. Standing data: `d ≥ 2`, `0 < s < d`, `s < u`,
`K ≥ 0`, `κ > 0`, `0 ≤ β ≤ B`, `q₋ ≤ q ≤ q₊` pointwise (`q₋ > 0`), `∫ q = 1`, `N = n + 1`,
`h_N = 2^{-J}` with `N^{-1/s} ≤ h_N < 2N^{-1/s}`, `f ∈ SmoothCore`. The constant depends only on
`d, s, κ, u, K, M, B, q₋, q₊`. The source's "for N large" is not needed (the bound holds for all N).

Proof (L4823–L4866): `periodic_bulk_grid` with `D₁ = 2^m`, `m = 2m_* + 5`, bounds the variance
by cell doubles (`ofReal_var_le`); each is treated by `term_bound`, the constants rescale by
`scale_le` (`l^{-d-2} · |Q| · l_Q² ≲ 1`), and `count_bound` undoes the block normalisation.
-/
public import RieszPoincare.Providers.PeriodicBulk.Assembly5.LocalCount

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly5

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal
open RieszPoincare.Providers.PeriodicBulk RieszPoincare.Providers.PeriodicBulk.Assembly2
  RieszPoincare.Providers.PeriodicBulk.Assembly3 RieszPoincare.Providers.PeriodicBulk.Assembly4
  RieszPoincare.Providers.TorusCrs

variable {d : ℕ}

lemma hm8_aux (mS : ℕ) : (8 : ℝ) * 3 ^ (mS + 1) ≤ 2 ^ (2 * mS + 5) := by
  have h1 : 3 ^ mS ≤ 4 ^ mS := Nat.pow_le_pow_left (by norm_num) mS
  have h2 : 2 ^ (2 * mS + 5) = 32 * 4 ^ mS := by
    rw [pow_add, pow_mul]; norm_num; ring
  have : 8 * 3 ^ (mS + 1) ≤ 2 ^ (2 * mS + 5) := by rw [h2, pow_succ]; omega
  exact_mod_cast this

/-- Superadditivity of the lower integral over a finite sum. -/
lemma sum_lintegral_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (s : Finset ι)
    (F : ι → α → ℝ≥0∞) : ∑ k ∈ s, ∫⁻ x, F k x ∂μ ≤ ∫⁻ x, ∑ k ∈ s, F k x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    refine (add_le_add le_rfl ih).trans ((le_lintegral_add _ _).trans (le_of_eq ?_))
    refine lintegral_congr fun x => ?_
    rw [sum_insert ha]

/-- Rescaling of the per-block constant: `l^{-d-2} · D₀(4ρ)^d · C_b (2ρ)² ≤ K_max`. -/
lemma scale_le {C₁ D₀ Cb : ℝ} (hC₁ : 0 ≤ C₁) (hD₀ : 0 ≤ D₀) (hCb : 0 ≤ Cb) (J m mS j : ℕ)
    (hj : j ≤ mS) (I : ℝ≥0∞) :
    ENNReal.ofReal (C₁ * ((2 ^ (J + m) : ℕ) : ℝ) ^ (d + 2)) *
        (4 * ENNReal.ofReal (D₀ * (2 * (2 * (3 ^ j * (2 * ((2 : ℝ) ^ (J + m))⁻¹)))) ^ d) *
          (ENNReal.ofReal (Cb * (2 * (3 ^ j * (2 * ((2 : ℝ) ^ (J + m))⁻¹))) ^ 2) * I)) ≤
      ENNReal.ofReal (4 * C₁ * D₀ * Cb * (8 * 3 ^ mS) ^ d * (4 * 3 ^ mS) ^ 2) * I := by
  set t : ℝ := (2 : ℝ) ^ (J + m) with ht
  have ht0 : 0 < t := by positivity
  have hnn : ((2 ^ (J + m) : ℕ) : ℝ) = t := by rw [ht]; push_cast; ring
  rw [hnn]
  have e : C₁ * t ^ (d + 2) * (4 * (D₀ * (2 * (2 * (3 ^ j * (2 * t⁻¹)))) ^ d) *
      (Cb * (2 * (3 ^ j * (2 * t⁻¹))) ^ 2)) =
      4 * C₁ * D₀ * Cb * (8 * 3 ^ j) ^ d * (4 * 3 ^ j) ^ 2 := by
    have h1 : t ^ (d + 2) = t ^ d * t ^ 2 := pow_add _ _ _
    have h2 : (2 * (2 * (3 ^ j * (2 * t⁻¹)))) ^ d * t ^ d = (8 * 3 ^ j : ℝ) ^ d := by
      rw [← mul_pow]; congr 1; field_simp; ring
    have h3 : (2 * (3 ^ j * (2 * t⁻¹))) ^ 2 * t ^ 2 = (4 * 3 ^ j : ℝ) ^ 2 := by
      rw [← mul_pow]; congr 1; field_simp; ring
    rw [h1, ← h2, ← h3]; ring
  have hle : 4 * C₁ * D₀ * Cb * (8 * 3 ^ j) ^ d * (4 * 3 ^ j) ^ 2 ≤
      4 * C₁ * D₀ * Cb * (8 * 3 ^ mS) ^ d * (4 * 3 ^ mS) ^ 2 := by
    have h3 : (3 : ℝ) ^ j ≤ 3 ^ mS := pow_le_pow_right₀ (by norm_num) hj
    gcongr
  calc ENNReal.ofReal (C₁ * t ^ (d + 2)) *
        (4 * ENNReal.ofReal (D₀ * (2 * (2 * (3 ^ j * (2 * t⁻¹)))) ^ d) *
          (ENNReal.ofReal (Cb * (2 * (3 ^ j * (2 * t⁻¹))) ^ 2) * I))
      = ENNReal.ofReal (C₁ * t ^ (d + 2) * (4 * (D₀ * (2 * (2 * (3 ^ j * (2 * t⁻¹)))) ^ d) *
          (Cb * (2 * (3 ^ j * (2 * t⁻¹))) ^ 2))) * I := by
        have ha : 0 ≤ C₁ * t ^ (d + 2) := by positivity
        have hb : 0 ≤ D₀ * (2 * (2 * (3 ^ j * (2 * t⁻¹)))) ^ d := by positivity
        rw [ENNReal.ofReal_mul (p := C₁ * t ^ (d + 2)) ha,
          ENNReal.ofReal_mul (p := 4 * (D₀ * (2 * (2 * (3 ^ j * (2 * t⁻¹)))) ^ d)) (by positivity),
          ENNReal.ofReal_mul (p := 4) (by norm_num), ENNReal.ofReal_ofNat]
        ring
    _ ≤ _ := by rw [e]; gcongr

/-- **The grid step, pointwise** (L4780–L4821, `eq:periodic-bulk-grid` in lintegral form). -/
lemma ofReal_var_le {n J m : ℕ} {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (ν : Measure (UnitAddTorus (Fin d)))
    (i : Fin (n + 1)) (f : Configuration d (n + 1) → ℝ) (X : Configuration d (n + 1))
    (hvar : Var[fun x => f (Function.update X i x); ν] ≤
      C₁ * ((2 ^ (J + m) : ℕ) : ℝ) ^ (d + 2) *
        (∑ x : Fin d → Fin (2 ^ (J + m)),
            cellDouble ν (cellN (J + m)) (fun x => f (Function.update X i x))
              (fun a => (x a : ℕ)) (fun a => (x a : ℕ)) +
          ∑ x : Fin d → Fin (2 ^ (J + m)), ∑ a,
            edgeDouble (2 ^ (J + m)) ν (cellN (J + m)) (fun x => f (Function.update X i x))
              (fun b => (x b : ℕ)) a)) :
    ENNReal.ofReal (Var[fun x => f (Function.update X i x); ν]) ≤
      ENNReal.ofReal (C₁ * ((2 ^ (J + m) : ℕ) : ℝ) ^ (d + 2)) *
        ∑ w : Fin d → Fin (2 ^ (J + m)), ∑ o : Option (Fin d),
          ∫⁻ x in cellN (J + m) ⁻¹' {fun a => (w a : ℕ)},
            ∫⁻ z in cellN (J + m) ⁻¹' {nbr (fun a => (w a : ℕ)) o},
              ENNReal.ofReal ((f (Function.update X i x) - f (Function.update X i z)) ^ 2) ∂ν ∂ν := by
  set φ : UnitAddTorus (Fin d) → ℝ := fun x => f (Function.update X i x)
  have hedge0 : ∀ (w : Fin d → Fin (2 ^ (J + m))) a,
      0 ≤ edgeDouble (2 ^ (J + m)) ν (cellN (J + m)) φ (fun b => (w b : ℕ)) a := by
    intro w a; unfold edgeDouble; split_ifs
    · exact cellDouble_nonneg _ _ _ _ _
    · exact le_rfl
  refine (ENNReal.ofReal_le_ofReal hvar).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  refine (ENNReal.ofReal_add_le).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun w _ => cellDouble_nonneg _ _ _ _ _,
    ENNReal.ofReal_sum_of_nonneg fun w _ => sum_nonneg fun a _ => hedge0 w a, ← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  rw [Fintype.sum_option, ENNReal.ofReal_sum_of_nonneg fun a _ => hedge0 w a]
  refine add_le_add (ofReal_cellDouble_le _ _ _ _ _) (sum_le_sum fun a _ => ?_)
  unfold edgeDouble
  split_ifs
  · exact ofReal_cellDouble_le _ _ _ _ _
  · rw [ENNReal.ofReal_zero]; exact zero_le

/-- **`prop:periodic-bulk#local-block-gradient`, lintegral form** (no measurability of
`X ↦ Var_{ν_Y}` needed; the form consumed by `#replacement-to-gradient`). -/
theorem local_block_gradient_lintegral (hd : 2 ≤ d) {s κ u K : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ))
    (hκ : 0 < κ) (hsu : s < u) (hK : 0 ≤ K) (M : ℕ) (B ql qh : ℝ) (hql : 0 < ql) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n J : ℕ,
      ((n + 1 : ℕ) : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ J)⁻¹ →
      ((2 : ℝ) ^ J)⁻¹ < 2 * ((n + 1 : ℕ) : ℝ) ^ (-(1 / s)) →
      ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ q : UnitAddTorus (Fin d) → ℝ, Measurable q → (∀ x, ql ≤ q x ∧ q x ≤ qh) →
      ∫ x, q x = 1 →
      ∀ f ∈ SmoothCore d (n + 1),
        ∑ i : Fin (n + 1), ∫⁻ X, ENNReal.ofReal ({X : Configuration d (n + 1) |
            torusAdm d J K M (n + 1) u n (fun l => X (i.succAbove l))}.indicator
            (fun X => Var[fun x => f (Function.update X i x); tagLaw (RieszKernel d s κ 0) q β i X])
            X) ∂(CanonicalLaw (RieszKernel d s κ 0) q β) ≤
          ENNReal.ofReal (C * ∫ X, ‖CoordinateGradient f X‖ ^ 2
            ∂(CanonicalLaw (RieszKernel d s κ 0) q β)) := by
  set mS := mStar d u K M with hmS
  set m := 2 * mS + 5 with hmdef
  have hm1 : 1 ≤ m := by omega
  have hm8 : (8 : ℝ) * 3 ^ (mStar d u K M + 1) ≤ 2 ^ m := hm8_aux mS
  obtain ⟨C₁, hC₁, hgrid⟩ := periodic_bulk_grid hd hs hsd hκ hsu hK M m hm1 B ql qh hql
  obtain ⟨D₀, hD₀, hcube⟩ := tagLaw_cube_le hd hs hsd hκ B qh
  obtain ⟨Cg, hCg, hgb⟩ := rieszKernel_abs_le hd hs hsd hκ
  obtain ⟨Cb, hCb, hBP⟩ := block_poincare_torus hd hs hsd hκ (mS + 1) B ql qh
    (B * localCoeff d s κ * ((2 : ℝ) ^ m) ^ s)
    (B * ((mS + 1 : ℕ) : ℝ) * (Cg * (1 + ((2 : ℝ) ^ m) ^ s * fieldConst d s u K M))) hql
  set Kmax : ℝ := 4 * C₁ * D₀ * Cb * (8 * 3 ^ mS) ^ d * (4 * 3 ^ mS) ^ 2 with hKmax
  set cnt : ℝ := ((d : ℝ) + 1) * ((mS : ℝ) + 1) * ((mS : ℝ) + 1) * (4 * 3 ^ mS + 2) ^ d
    with hcnt
  have hKmax0 : 0 ≤ Kmax := by positivity
  have hcnt0 : 0 ≤ cnt := by positivity
  refine ⟨Kmax * cnt, by positivity, ?_⟩
  intro n J hJ hJ' β hβ hβB q hqm hq hq1 f hf
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  set g := RieszKernel d s κ 0 with hgdef
  set P := CanonicalLaw (N := n + 1) g q β with hPdef
  have hgm : Measurable g := Assembly.measurable_rieszKernel hd κ hs.le hsd hκ
  obtain ⟨c₀, hc₀, hgl⟩ := Assembly.rieszKernel_lower hd κ hs.le hsd hκ
  have hq0 : ∀ x, 0 ≤ q x := fun x => hql.le.trans (hq x).1
  have hq1' : 0 < ∫ x, q x := by rw [hq1]; exact one_pos
  have : IsProbabilityMeasure P :=
    (RieszPoincare.Providers.Misc.gibbsWeight_normalizer_of_pos g q hgm c₀ hc₀ hgl hq0 hq1' β
      hβ).2.2
  obtain ⟨-, hfm, ⟨Mf, hMf⟩, hem, ⟨Me, hMe⟩⟩ := Assembly.smoothCore_lift hf
  have hint : Integrable (fun X => ‖CoordinateGradient f X‖ ^ 2) P :=
    Integrable.of_bound hem.aestronglyMeasurable Me (Filter.Eventually.of_forall fun X => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hMe X)
  have hRHS : ∫⁻ X, ENNReal.ofReal (‖CoordinateGradient f X‖ ^ 2) ∂P =
      ENNReal.ofReal (∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun X => sq_nonneg _)).symm
  have hI0 : 0 ≤ ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P := integral_nonneg fun X => sq_nonneg _
  -- notation
  set Adm : Fin (n + 1) → Set (Configuration d (n + 1)) := fun i =>
    {X | torusAdm d J K M (n + 1) u n (fun l => X (i.succAbove l))} with hAdm
  have hAdmm : ∀ i, MeasurableSet (Adm i) := fun i =>
    measurableSet_torusAdm_comp J K M u i.succAbove
  set K₁ : ℝ := C₁ * ((2 ^ (J + m) : ℕ) : ℝ) ^ (d + 2) with hK₁
  set LD : Fin (n + 1) → (Fin d → Fin (2 ^ (J + m))) → Option (Fin d) →
      Configuration d (n + 1) → ℝ≥0∞ := fun i w o =>
    cellLD g q β i f (cellN (J + m) ⁻¹' {fun a => (w a : ℕ)})
      (cellN (J + m) ⁻¹' {nbr (fun a => (w a : ℕ)) o}) with hLD
  have hLDm : ∀ i w o, Measurable (LD i w o) := fun i w o =>
    measurable_cellLD g q hgm hqm β i hfm (measurable_cellN _ (measurableSet_singleton _))
      (measurable_cellN _ (measurableSet_singleton _))
  set Ib : (Fin d → Fin (2 ^ (J + m))) → ℕ → Finset (Fin (n + 1)) → Configuration d (n + 1) →
      ℝ≥0∞ := fun w j S =>
    (extEvent J K M u S (cen (J + m) fun a => (w a : ℕ))
        (3 ^ j * (2 * ((2 : ℝ) ^ (J + m))⁻¹)) ∩
      blockBoxEvent S (fun a => cRep (cen (J + m) fun a => (w a : ℕ)) a -
          3 ^ j * (2 * ((2 : ℝ) ^ (J + m))⁻¹))
        (fun _ => 2 * (3 ^ j * (2 * ((2 : ℝ) ^ (J + m))⁻¹)))).indicator
      (fun X => ENNReal.ofReal (∑ k ∈ S, ∑ a : Fin d, (CoordinateGradient f X (k, a)) ^ 2))
    with hIb
  set 𝒮 : Fin (n + 1) → Finset (Finset (Fin (n + 1))) := fun i =>
    univ.filter (fun S : Finset (Fin (n + 1)) => i ∈ S ∧ S.card ≤ mS + 1) with h𝒮
  -- per tag
  have hterm : ∀ i : Fin (n + 1),
      ∫⁻ X, ENNReal.ofReal ((Adm i).indicator
        (fun X => Var[fun x => f (Function.update X i x); tagLaw g q β i X]) X) ∂P ≤
      ∑ w, ∑ o : Option (Fin d), ∑ j ∈ range (mS + 1), ∑ S ∈ 𝒮 i,
        ENNReal.ofReal Kmax * ∫⁻ X, Ib w j S X ∂P := by
    intro i
    have hpt : ∀ X, ENNReal.ofReal ((Adm i).indicator
        (fun X => Var[fun x => f (Function.update X i x); tagLaw g q β i X]) X) ≤
        ENNReal.ofReal K₁ * ∑ w, ∑ o : Option (Fin d), (Adm i).indicator (LD i w o) X := by
      intro X
      by_cases hX : X ∈ Adm i
      · rw [Set.indicator_of_mem hX]
        simp only [Set.indicator_of_mem hX]
        exact ofReal_var_le hC₁ _ i f X (hgrid n J hJ hJ' β hβ hβB q hqm hq hq1 i X hX _
          (hfm.comp (measurable_update X)) Mf fun x => hMf _)
      · rw [Set.indicator_of_notMem hX, ENNReal.ofReal_zero]; exact zero_le
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum _ fun w _ => Finset.measurable_sum _ fun o _ =>
        (hLDm i w o).indicator (hAdmm i)]
    simp only [mul_sum]
    refine sum_le_sum fun w _ => ?_
    rw [lintegral_finsetSum _ fun o _ => (hLDm i w o).indicator (hAdmm i), mul_sum]
    refine sum_le_sum fun o _ => ?_
    have htb := term_bound hd hs hsd hκ hsu hK M hql hCg hgb hCb hJ hJ' hm8 hβ hβB hqm hq hq1
      (fun i X c r hr => hcube (n + 1) β hβ hβB q hqm (fun x => ⟨hq0 x, (hq x).2⟩) hq1 i X c r hr)
      hf (fun S hS X l hl hl2 b L hL hAD hΓ =>
        hBP (n + 1) (Nat.succ_pos n) β hβ hβB q hqm hq S hS X l hl hl2 b L hL hAD hΓ f hf) i w o
    refine (mul_le_mul_of_nonneg_left htb zero_le).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [mul_sum]
    refine sum_le_sum fun S _ => ?_
    exact scale_le hC₁ hD₀ hCb J m mS j (by have := mem_range.1 hj; omega) _
  -- assemble
  calc ∑ i : Fin (n + 1), ∫⁻ X, ENNReal.ofReal ((Adm i).indicator
          (fun X => Var[fun x => f (Function.update X i x); tagLaw g q β i X]) X) ∂P
      ≤ ∑ i : Fin (n + 1), ∑ w, ∑ o : Option (Fin d), ∑ j ∈ range (mS + 1), ∑ S ∈ 𝒮 i,
          ENNReal.ofReal Kmax * ∫⁻ X, Ib w j S X ∂P := sum_le_sum fun i _ => hterm i
    _ ≤ ENNReal.ofReal Kmax * ∫⁻ X, ∑ i : Fin (n + 1), ∑ w, ∑ o : Option (Fin d),
          ∑ j ∈ range (mS + 1), ∑ S ∈ 𝒮 i, Ib w j S X ∂P := by
        simp only [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        refine (sum_le_sum fun i _ => (sum_le_sum fun w _ => (sum_le_sum fun o _ =>
          (sum_le_sum fun j _ => sum_lintegral_le P _ _).trans
            (sum_lintegral_le P _ _)).trans (sum_lintegral_le P _ _)).trans
              (sum_lintegral_le P _ _)).trans (sum_lintegral_le P _ _)
    _ ≤ ENNReal.ofReal Kmax * ∫⁻ X, ENNReal.ofReal cnt *
          ENNReal.ofReal (‖CoordinateGradient f X‖ ^ 2) ∂P :=
        mul_le_mul_of_nonneg_left (lintegral_mono fun X => count_bound J m mS K M u f X) zero_le
    _ = ENNReal.ofReal (Kmax * cnt * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hRHS, ← mul_assoc,
          ← ENNReal.ofReal_mul hKmax0, ← ENNReal.ofReal_mul (by positivity)]

/-- **`prop:periodic-bulk#local-block-gradient`** (App. A, L4823–L4866). -/
theorem local_block_gradient (hd : 2 ≤ d) {s κ u K : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ))
    (hκ : 0 < κ) (hsu : s < u) (hK : 0 ≤ K) (M : ℕ) (B ql qh : ℝ) (hql : 0 < ql) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n J : ℕ,
      ((n + 1 : ℕ) : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ J)⁻¹ →
      ((2 : ℝ) ^ J)⁻¹ < 2 * ((n + 1 : ℕ) : ℝ) ^ (-(1 / s)) →
      ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ q : UnitAddTorus (Fin d) → ℝ, Measurable q → (∀ x, ql ≤ q x ∧ q x ≤ qh) →
      ∫ x, q x = 1 →
      ∀ f ∈ SmoothCore d (n + 1),
        ∑ i : Fin (n + 1), ∫ X, {X : Configuration d (n + 1) |
            torusAdm d J K M (n + 1) u n (fun l => X (i.succAbove l))}.indicator
            (fun X => Var[fun x => f (Function.update X i x); tagLaw (RieszKernel d s κ 0) q β i X])
            X ∂(CanonicalLaw (RieszKernel d s κ 0) q β) ≤
          C * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂(CanonicalLaw (RieszKernel d s κ 0) q β) := by
  obtain ⟨C, hC, h⟩ := local_block_gradient_lintegral hd hs hsd hκ hsu hK M B ql qh hql
  refine ⟨C, hC, fun n J hJ hJ' β hβ hβB q hqm hq hq1 f hf => ?_⟩
  have hR : 0 ≤ C * ∫ X, ‖CoordinateGradient f X‖ ^ 2
      ∂(CanonicalLaw (N := n + 1) (RieszKernel d s κ 0) q β) :=
    mul_nonneg hC (integral_nonneg fun X => sq_nonneg _)
  rw [← ENNReal.ofReal_le_ofReal_iff hR]
  refine le_trans (le_of_eq ?_) ((sum_le_sum fun i _ => ofReal_integral_le _ fun X =>
    Set.indicator_nonneg (fun X _ => variance_nonneg _ _) X).trans
    (h n J hJ hJ' β hβ hβB q hqm hq hq1 f hf))
  exact ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun X =>
    Set.indicator_nonneg (fun X _ => variance_nonneg _ _) X

end RieszPoincare.Providers.PeriodicBulk.Assembly5
