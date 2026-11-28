import RieszPoincare.Providers.EuclidMobile.AssemblyParts

/-!
# `pr:euclidean-bulk#mobile-block-poincare` from its parts (E-22)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §4.3, L2491–L2499.

`mobileBlock_of_parts : SlotStmt → BlockPoincareStmt → MobileBlockStmt`.

Route (source steps, with `l = h_N 2^{-D}`, `D = 2d·3^{M₁+1}`, `ρ_j = 2·3^j l`,
`Q_j = supCube c_C ρ_j`, `A = 2·3^{M₁}`):
1. the Bochner grid term is bounded by its lower-integral form; label `i` is disintegrated
   (`SlotStmt`): the first cell variable becomes `x_i ∈ C`;
2. for admissible `X_{-i}` with `x_i ∈ C`, `select` gives the first empty annulus `j ≤ M₁` and
   `S = {i} ∪ {k ≠ i : x_k ∈ Q_j}`; `C' ⊆ Q_j`; the integrand is relaxed to the event
   `extEv ∩ blkSet` (exterior conditions retained, old and new endpoint in `Q_j`);
3. `cube_step` (`ν_Y(Q_j) ≤ e^{A₀} σ(Q_j)`), then `BlockPoincareStmt` (coefficient `K ρ_j²`);
4. `σ(Q_j) ≤ e² (2A)^d p_C` (bounded density ratio), `ρ_j ≤ A l`;
5. overlap: at fixed `X, j` only `S = {k : x_k ∈ Q_j}` occurs, at most `M₁ + 1` tags, `M₁ + 1`
   levels, and `Q_j ⊆ {|x - c_C|_∞ < A l}`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Metric
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.EuclidMobile

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.EuclidBulkCore
  RieszPoincare.Providers.EuclidCondVar

/-- **`pr:euclidean-bulk#mobile-block-poincare`** from the slot disintegration and the block
Poincaré inequality. -/
theorem mobileBlock_of_parts (hSlot : SlotStmt) (hBP : BlockPoincareStmt) : MobileBlockStmt := by
  classical
  intro d s b B u 𝒬 qh Cg CP m hset
  have hset' := hset
  obtain ⟨hd2, hs, hsd, hb, hsu, -, hm, hF⟩ := hset'
  have hd : 1 ≤ d := by omega
  refine ⟨1, 0, fun K hK M _ => ?_⟩
  obtain ⟨M₁, Cr, hcnt⟩ := admissible_local_counts (d := d) hs hsu (show (0 : ℝ) < K by linarith) M
  set D : ℕ := 2 * d * 3 ^ (M₁ + 1) with hD
  set A : ℕ := 2 * 3 ^ M₁ with hA
  have hA1 : 1 ≤ A := by rw [hA]; have := Nat.one_le_pow M₁ 3 (by norm_num); omega
  have hAD : A ≤ D := by
    rw [hA, hD, pow_succ]
    calc 2 * 3 ^ M₁ ≤ 2 * 1 * (3 ^ M₁ * 3) := by omega
      _ ≤ 2 * d * (3 ^ M₁ * 3) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hd)
  set B' : ℝ := max B 0 with hB'
  set Cr' : ℝ := max Cr 0 with hCr'
  have hB'0 : 0 ≤ B' := le_max_right _ _
  have hCr'0 : 0 ≤ Cr' := le_max_right _ _
  set E2 : ℝ := ((2 : ℝ) ^ D) ^ s with hE2
  have hE20 : 0 ≤ E2 := by positivity
  set Γ : ℝ := B' * b * E2 * (1 + Cr') with hΓ
  obtain ⟨Kb, hKb0, hKb⟩ := hBP d s b B u 𝒬 qh Cg CP m hset (M₁ + 1) Γ
  obtain ⟨A₀, hA₀⟩ := tagLaw_le_smul hset B
  obtain ⟨N₁, hρr⟩ := density_ratio' hset D A hA1
  set Cν : ℝ := Real.exp A₀ with hCν
  set Cpre : ℝ := 4 * Cν * (Real.exp 1 ^ 2 * (2 * (A : ℝ)) ^ d) * Kb * (A : ℝ) ^ 2 with hCpre
  have hCpre0 : 0 ≤ Cpre := by positivity
  refine ⟨D, A, Cpre * ((M₁ : ℝ) + 1) ^ 2, max N₁ 2, by positivity, ?_⟩
  intro N hN β hβ hβB q hq F hFs hFc κ hκ κ' hκ' hκκ'
  have hN2 : 2 ≤ N := le_of_max_le_right hN
  have hN1 : N₁ ≤ N := le_of_max_le_left hN
  have hN1' : 1 ≤ N := by omega
  obtain ⟨hq0, hq1, -⟩ := hF.1 q hq
  have hqm := measurable_q_of_family hF hq
  have := isProbability_bulkSigma hm hF hq N
  have hΩ := refLaw_openCube_ne_zero hm hF hq N
  have hPfin : IsFiniteMeasure (cubeLaw d N s b β q) := by unfold cubeLaw; infer_instance
  have hFcont : Continuous F := hFs.continuous
  have hFm : Measurable fun X : Fin N → OneParticle d => F (cfgOf X) :=
    (hFcont.comp continuous_cfgOf).measurable
  set J₀ := gridLevel s N with hJ₀
  set J := J₀ + D with hJ
  set h := side J₀ with hh
  set l := side J with hl
  have hl0 : 0 < l := side_pos J
  have hh0 : 0 < h := side_pos J₀
  have hh1 : h ≤ 1 := side_le_one J₀
  have hlh : l * 2 ^ D = h := by
    rw [hl, hh, hJ]; unfold side
    rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  have hDl : (D : ℝ) * l < h := by
    have h1 : D < 2 ^ D := Nat.lt_two_pow_self
    have h2 : (D : ℝ) < 2 ^ D := by exact_mod_cast h1
    rw [← hlh, mul_comm l]
    exact mul_lt_mul_of_pos_right h2 hl0
  have hAl : (A : ℝ) * l ≤ D * l :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hAD) hl0.le
  have hAl1 : (A : ℝ) * l ≤ 1 := by linarith
  set c := cellCenter J κ with hc
  set ρ : ℕ → ℝ := fun j => 2 * 3 ^ j * l with hρ
  have hρl : ∀ j, l ≤ ρ j := fun j => by
    have h3 : (1 : ℝ) ≤ 2 * 3 ^ j := by
      have : (1 : ℝ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
      linarith only [this]
    simp only [hρ]
    calc l = 1 * l := (one_mul l).symm
      _ ≤ 2 * 3 ^ j * l := mul_le_mul_of_nonneg_right h3 hl0.le
  have hρA : ∀ j < M₁ + 1, ρ j ≤ A * l := fun j hj => by
    simp only [hρ, hA]; push_cast
    have : (3 : ℝ) ^ j ≤ 3 ^ M₁ := pow_le_pow_right₀ (by norm_num) (by omega)
    exact mul_le_mul_of_nonneg_right (by linarith only [this]) hl0.le
  -- cell geometry
  have hcR : ∀ k, |c k| ≤ bulkRadius N := by
    intro k
    have hmem : c ∈ supCube c (l / 2) := fun k => by simp; positivity
    exact ((supCube_half_subset (d := d) hκ hmem).2 k).le
  have hCQ0 : ∀ x ∈ dyadicCell d J κ, x ∈ supCube c (2 * l) := fun x hx k => by
    have := cell_coord hx k; linarith
  have hcc : ∀ k, |cellCenter J κ' k - c k| ≤ l := by
    intro k
    have e : cellCenter J κ' k - c k = ((κ' k : ℝ) - κ k) * l := by
      simp only [hc, cellCenter, PiLp.toLp_apply]; ring
    rw [e, abs_mul, abs_of_pos hl0]
    have : |(κ' k : ℝ) - κ k| ≤ 1 := by
      rcases hκκ' with ⟨-, h⟩ | rfl
      · have := h k
        rw [abs_sub_comm]; exact_mod_cast this
      · simp
    exact mul_le_of_le_one_left hl0.le this
  have hC'Q0 : ∀ x ∈ dyadicCell d J κ', x ∈ supCube c (2 * l) := fun x hx k => by
    have h1 := cell_coord hx k
    have h2 := hcc k
    have : |x k - c k| ≤ |x k - cellCenter J κ' k| + |cellCenter J κ' k - c k| := by
      have := abs_add_le (x k - cellCenter J κ' k) (cellCenter J κ' k - c k)
      rwa [sub_add_sub_cancel] at this
    linarith
  -- the cell mass
  set σ := bulkSigma d N q with hσ
  set p := σ.real (dyadicCell d J κ) with hp
  have hp0 : 0 < p := bulkSigma_cell_pos hm hF hq N J hκ
  have hσC : σ (dyadicCell d J κ) = ENNReal.ofReal p := by
    rw [hp, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  set P := cubeLaw d N s b β q with hP
  -- the families
  set fam : Fin N → Finset (Finset (Fin N)) :=
    fun i => Finset.univ.filter fun S => i ∈ S ∧ S.card ≤ M₁ + 1 with hfam
  set Ev : ℕ → Finset (Fin N) → Set (Fin N → OneParticle d) :=
    fun j S => extEv S c (ρ j) h Cr s ∩ blkSet S c (ρ j) with hEv
  have hEvm : ∀ j S, MeasurableSet (Ev j S) := fun j S =>
    (measurableSet_extEv S c (ρ j) Cr s hh0).inter (measurableSet_blkSet S c (ρ j))
  set GS : Finset (Fin N) → (Fin N → OneParticle d) → ℝ≥0∞ :=
    fun S X => ENNReal.ofReal (∑ k ∈ S, labelGradSq F k (cfgOf X)) with hGS
  set TQ : ℕ → Fin N → (Fin N → OneParticle d) → ℝ≥0∞ := fun j i X =>
    ∫⁻ z in supCube c (ρ j), ENNReal.ofReal ((F (cfgOf X) - F (cfgOf (Function.update X i z))) ^ 2)
      ∂tagLaw d N s b β q i X with hTQ
  have hupd : ∀ i : Fin N, Measurable fun p : (Fin N → OneParticle d) × OneParticle d =>
      Function.update p.1 i p.2 := fun i => measurable_update'
  have hTQm : ∀ j i, Measurable (TQ j i) := fun j i =>
    measurable_setLIntegral_tagLaw s b β i (measurableSet_supCube c (ρ j))
      (ENNReal.measurable_ofReal.comp
        (((hFm.comp measurable_fst).sub (hFm.comp (hupd i))).pow_const 2))
  set Cterm : ℝ≥0∞ := ENNReal.ofReal (Cpre * l ^ 2) with hCterm
  -- coupling and field bounds
  have hlpow : l ^ (-s) ≤ E2 * N := by
    have h1 := max_side_rpow_le hs (le_refl (0 : ℝ)) J₀ D
    rw [max_eq_right (side_pos _).le, max_eq_right (side_pos _).le] at h1
    calc l ^ (-s) ≤ E2 * h ^ (-s) := h1
      _ ≤ E2 * N := mul_le_mul_of_nonneg_left (side_rpow_neg_le hs hN1') hE20
  have hcoup : ∀ j, β / N * b * ρ j ^ (-s) ≤ Γ := by
    intro j
    have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h1 : ρ j ^ (-s) ≤ l ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos hl0 (hρl j) (by linarith)
    calc β / N * b * ρ j ^ (-s) ≤ β / N * b * (E2 * N) := by
          gcongr; exact h1.trans hlpow
      _ = β * b * E2 := by field_simp
      _ ≤ B' * b * E2 := by gcongr; exact hβB.trans (le_max_left _ _)
      _ ≤ Γ := le_mul_of_one_le_right (by positivity) (by linarith)
  have hfar : ∀ {r : ℝ}, l ≤ r → r ^ (-s) ≤ E2 * (max r h) ^ (-s) := by
    intro r hr
    have h1 := max_side_rpow_le hs (hl0.le.trans hr) J₀ D
    rwa [max_eq_left hr] at h1
  have hfield : ∀ (j : ℕ) (S : Finset (Fin N)), ∀ X ∈ extEv S c (ρ j) h Cr s,
      ∀ y : OneParticle d, (∀ k, |y k - c k| ≤ ρ j) →
        β / N * ∑ k ∈ Sᶜ, euG s b y (X k) ≤ Γ := fun j S =>
    field_bound c S hb hβ (hβB.trans (le_max_left _ _)) (le_max_left _ _) hCr'0 hE20 hΓ
      (hρl j) (fun r hr => hfar hr) (by omega)

  have hratio : ∀ j < M₁ + 1, ∀ z ∈ closedBall c (d * ρ j), ∀ w ∈ closedBall c (d * ρ j),
      q z ≤ Real.exp 1 * q w := by
    intro j hj z hz w hw
    have hsub : closedBall c (d * ρ j) ⊆ closedBall c (d * (A * l)) :=
      closedBall_subset_closedBall (mul_le_mul_of_nonneg_left (hρA j hj) (Nat.cast_nonneg _))
    exact hρr N hN1 q hq κ hκ z (hsub hz) w (hsub hw)
  -- the term bound for one `(j, S)`
  have hterm : ∀ i : Fin N, ∀ j ∈ Finset.range (M₁ + 1), ∀ S ∈ fam i,
      ENNReal.ofReal p⁻¹ * ∫⁻ X, (Ev j S).indicator 1 X * TQ j i X ∂P ≤
        Cterm * ∫⁻ X, (Ev j S).indicator (GS S) X ∂P := by
    intro i j hj S hS
    have hj' := Finset.mem_range.1 hj
    obtain ⟨hiS, hcard⟩ := (Finset.mem_filter.1 hS).2
    have hρ0 : 0 < ρ j := lt_of_lt_of_le hl0 (hρl j)
    have hρ1 : ρ j ≤ 1 := (hρA j hj').trans hAl1
    obtain ⟨mean, hmm, hmS, hineq⟩ := hKb N hN2 β hβ hβB q hq F hFs hFc S hcard c (ρ j) hρ0 hρ1
      hcR (hcoup j) (hratio j hj') (extEv S c (ρ j) h Cr s)
      (measurableSet_extEv S c (ρ j) Cr s hh0)
      (fun X Y hXY => extEv_congr S c (ρ j) h Cr s hXY) (hfield j S)
    have hA1' : (1 : ℝ) ≤ A := by exact_mod_cast hA1
    refine (term_full hSlot hd hN1' hs hb hβ hq0 hq1 hqm hΩ hFcont i hiS hκ hρ0 (hρA j hj') hA1'
      (Real.exp_pos _).le hKb0 (hρr N hN1 q hq κ hκ) (measurableSet_extEv S c (ρ j) Cr s hh0)
      (fun X Y hXY => extEv_congr S c (ρ j) h Cr s hXY) hmm hmS hineq
      (fun X => hA₀ N hN2 β hβ hβB q hq i X _ (measurableSet_supCube c (ρ j))) hp0).trans
      (le_of_eq ?_)
    rw [hCterm, hCpre]
  -- one tag
  have hi : ∀ i : Fin N, ∫⁻ X, ENNReal.ofReal ({X | extAdm s K u M i X}.indicator (fun X =>
      p⁻¹ * ∫ x in dyadicCell d J κ, ∫ z in dyadicCell d J κ',
        (F (cfgOf (Function.update X i x)) - F (cfgOf (Function.update X i z))) ^ 2
        ∂tagLaw d N s b β q i X ∂tagLaw d N s b β q i X) X) ∂P ≤
      ∑ j ∈ Finset.range (M₁ + 1), ∑ S ∈ fam i,
        Cterm * ∫⁻ X, (Ev j S).indicator (GS S) X ∂P := by
    intro i
    refine (tag_bound hSlot hd hN1' hs hb hβ hq0 hq1 hqm hΩ hFcont i
      (measurableSet_extAdm s K u M i) (fun X y => extAdm_update s K u M i X y)
      (measurableSet_dyadicCell d J κ) (measurableSet_dyadicCell d J κ') hp0.le
      (Finset.range (M₁ + 1)) (fam i) Ev hEvm (fun j => supCube c (ρ j))
      (fun j => measurableSet_supCube c (ρ j)) (fun j z hz => supCube_mono c ?_ (hC'Q0 z hz))
      ?_).trans ?_
    · have : (1 : ℝ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
      simp only [hρ]
      exact mul_le_mul_of_nonneg_right (by linarith only [this]) hl0.le
    · intro X hX hXi
      have hcount : (Finset.univ.filter fun k => k ≠ i ∧
          X k ∈ supCube c (2 * 3 ^ (M₁ + 1) * l)).card ≤ M₁ := by
        refine le_trans (Finset.card_le_card fun k hk => ?_) ((hcnt N hN2 i X hX).1 c)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        refine ⟨hk.1, lt_of_le_of_lt ?_ hDl⟩
        have := norm_le_coord' (x := X k - c) (r := 2 * 3 ^ (M₁ + 1) * l)
          fun k' => by simpa only [PiLp.sub_apply] using (hk.2 k').le
        calc ‖X k - c‖ ≤ d * (2 * 3 ^ (M₁ + 1) * l) := this
          _ = D * l := by rw [hD]; push_cast; ring
      exact select i X c hl0 h Cr s M₁ (hCQ0 _ hXi) hcount (fun y => (hcnt N hN2 i X hX).2 y)
    · exact Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun S hS => hterm i j hj S hS

  -- the RHS
  set W : (Fin N → OneParticle d) → ℝ := wTerm F J A κ with hW
  obtain ⟨CF, hCF⟩ := exists_bound_gradient hFs hFc
  have hWint : Integrable W P := by
    refine Integrable.of_bound (measurable_wTerm hFs J A κ).aestronglyMeasurable (CF ^ 2)
      (Filter.Eventually.of_forall fun X => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (wTerm_nonneg F J A κ X)]
    exact (wTerm_le F J A κ X).trans (pow_le_pow_left₀ (norm_nonneg _) (hCF _) 2)
  have hWl : ∫⁻ X, ENNReal.ofReal (W X) ∂P = ENNReal.ofReal (∫ X, W X ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hWint
      (Filter.Eventually.of_forall fun X => wTerm_nonneg F J A κ X)).symm
  have hGSm : ∀ S, Measurable (GS S) := fun S => ENNReal.measurable_ofReal.comp
    (Finset.measurable_sum _ fun k _ => by
      have : Continuous fun X : Fin N → OneParticle d => labelGradSq F k (cfgOf X) := by
        unfold labelGradSq
        exact continuous_finsetSum _ fun c _ =>
          (((PiLp.continuous_apply 2 _ (k, c)).comp (continuous_gradient' hFs)).comp
            continuous_cfgOf).pow 2
      exact this.measurable)
  have hlev : ∀ j < M₁ + 1, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card ≤ M₁ + 1),
      ∫⁻ X, (Ev j S).indicator (GS S) X ∂P ≤ ∫⁻ X, ENNReal.ofReal (W X) ∂P := by
    intro j hj
    rw [← lintegral_finsetSum _ fun S _ => (hGSm S).indicator (hEvm j S)]
    refine lintegral_mono fun X => ?_
    refine (sum_ev_le X c (hl0.le.trans (hρl j)) h Cr s _
      (fun k X => labelGradSq F k (cfgOf X)) fun k X => labelGradSq_nonneg F k _).trans ?_
    refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun k _ => ?_)
    refine mul_le_mul_of_nonneg_right ?_ (labelGradSq_nonneg F k _)
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (fun c' => (h1 c').trans_le (hρA j hj)) h2
    · norm_num
    · exact le_rfl
  -- assembly of the sums
  calc ∑ i : Fin N, ∫⁻ X, ENNReal.ofReal ({X | extAdm s K u M i X}.indicator (fun X =>
          p⁻¹ * ∫ x in dyadicCell d J κ, ∫ z in dyadicCell d J κ',
            (F (cfgOf (Function.update X i x)) - F (cfgOf (Function.update X i z))) ^ 2
            ∂tagLaw d N s b β q i X ∂tagLaw d N s b β q i X) X) ∂P
      ≤ ∑ i : Fin N, ∑ j ∈ Finset.range (M₁ + 1), ∑ S ∈ fam i,
          Cterm * ∫⁻ X, (Ev j S).indicator (GS S) X ∂P := Finset.sum_le_sum fun i _ => hi i
    _ ≤ Cterm * (((M₁ + 1 : ℕ) : ℝ≥0∞) * (((M₁ + 1 : ℕ) : ℝ≥0∞) *
          ∫⁻ X, ENNReal.ofReal (W X) ∂P)) :=
        sum_assemble M₁ Cterm _ (fun j S => ∫⁻ X, (Ev j S).indicator (GS S) X ∂P)
          fun j hj => hlev j (Finset.mem_range.1 hj)
    _ = ENNReal.ofReal (Cpre * ((M₁ : ℝ) + 1) ^ 2 * l ^ 2 * ∫ X, W X ∂P) := by
        rw [hWl, hCterm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        ring

end RieszPoincare.Providers.EuclidMobile
