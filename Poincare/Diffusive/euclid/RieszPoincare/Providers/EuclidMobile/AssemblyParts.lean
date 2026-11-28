import RieszPoincare.Providers.EuclidMobile.Steps

/-!
# Parts of the mobile-block assembly (E-22)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart), split out of `mobileBlock_of_parts`.

* `field_bound` (L2491–L2493, L2495): on the exterior event, the exterior field
  `a ∑_{k ∉ S} G(y - x_k)` is at most `Γ` on the closed cube (separation `≥ l`, truncated row sum);
* `term_bound` (L2493–L2497): `cube_step` followed by the block Poincaré inequality;
* `const_bound`: the constants `p_C^{-1} σ(Q) ρ² ≤ e² (2A)^d A² l²`;
* `tag_bound` (L2491–L2493): the lower-integral form of the grid term, the slot disintegration of
  the first cell variable, and the covering by the selected `(j, S)`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Metric
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.EuclidMobile

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.EuclidBulkCore
  RieszPoincare.Providers.EuclidCondVar

variable {d N : ℕ}

/-- **Exterior field bound** on the closed cube. -/
lemma field_bound {s b β B' Cr Cr' E2 Γ l h ρ : ℝ} (c : OneParticle d) (S : Finset (Fin N))
    (hb : 0 < b) (hβ : 0 ≤ β) (hβB : β ≤ B') (hCr : Cr ≤ Cr') (hCr'0 : 0 ≤ Cr') (hE20 : 0 ≤ E2)
    (hΓ : Γ = B' * b * E2 * (1 + Cr')) (hlρ : l ≤ ρ)
    (hfar : ∀ r : ℝ, l ≤ r → r ^ (-s) ≤ E2 * (max r h) ^ (-s)) (hN : 0 < N) :
    ∀ X ∈ extEv S c ρ h Cr s, ∀ y : OneParticle d, (∀ k, |y k - c k| ≤ ρ) →
      β / N * ∑ k ∈ Sᶜ, euG s b y (X k) ≤ Γ := by
  intro X hX y hy
  have hk : ∀ k ∈ Sᶜ, euG s b y (X k) ≤ b * (E2 * (max ‖y - X k‖ h) ^ (-s)) := by
    intro k hk
    have hXk := hX.1 k (Finset.mem_compl.1 hk)
    simp only [supCube, Set.mem_ofPred_eq, not_forall, not_lt] at hXk
    obtain ⟨k', hk'⟩ := hXk
    have h1 : 2 * ρ ≤ |y k' - X k k'| := by
      have h0 := hy k'
      have t : |X k k' - c k'| ≤ |X k k' - y k'| + |y k' - c k'| := by
        have := abs_add_le (X k k' - y k') (y k' - c k')
        rwa [sub_add_sub_cancel] at this
      have t2 : |X k k' - y k'| = |y k' - X k k'| := abs_sub_comm _ _
      linarith
    have h2 : |y k' - X k k'| ≤ ‖y - X k‖ := by
      have := PiLp.norm_apply_le (y - X k) k'
      rwa [Real.norm_eq_abs, PiLp.sub_apply] at this
    have hρ0 : 0 ≤ ρ := by linarith [abs_nonneg (y k' - c k'), hy k']
    have h3 : l ≤ ‖y - X k‖ := by linarith
    unfold euG
    exact mul_le_mul_of_nonneg_left (hfar _ h3) hb.le
  have hrow := hX.2 y
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  calc β / N * ∑ k ∈ Sᶜ, euG s b y (X k)
      ≤ β / N * ∑ k ∈ Sᶜ, b * (E2 * (max ‖y - X k‖ h) ^ (-s)) := by
        gcongr with k hk'; exact hk k hk'
    _ = β * b * E2 * ((N : ℝ)⁻¹ * ∑ k ∈ Sᶜ, (max ‖y - X k‖ h) ^ (-s)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, div_eq_mul_inv]; ring
    _ ≤ β * b * E2 * Cr := by gcongr
    _ ≤ β * b * E2 * Cr' := by gcongr
    _ ≤ B' * b * E2 * Cr' := by gcongr
    _ ≤ Γ := by
        rw [hΓ]
        have hB' : 0 ≤ B' := hβ.trans hβB
        exact mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg (mul_nonneg hB' hb.le) hE20)

/-- **Term bound**: `cube_step` and the block Poincaré inequality for one `(i, j, S)`. -/
lemma term_bound (hSlot : SlotStmt) {s b β : ℝ} {q : OneParticle d → ℝ} (hd : 1 ≤ d)
    (hN : 1 ≤ N) (hs : 0 < s) (hb : 0 < b) (hβ : 0 ≤ β) (hq0 : ∀ x, 0 < q x)
    (hq1 : ∫ x, q x = 1) (hqm : Measurable q) (hΩ : refLaw q (openCube d (bulkRadius N)) ≠ 0)
    [IsFiniteMeasure (bulkSigma d N q)] {F : ParticleConfig d N → ℝ} (hFc : Continuous F)
    (i : Fin N) {S : Finset (Fin N)} (hiS : i ∈ S) (c : OneParticle d) (ρ : ℝ)
    {A : Set (Fin N → OneParticle d)} (hAm : MeasurableSet A)
    (hAc : ∀ X Y : Fin N → OneParticle d, (∀ k ∉ S, X k = Y k) → (X ∈ A ↔ Y ∈ A))
    {mean : (Fin N → OneParticle d) → ℝ} (hmm : Measurable mean)
    (hmS : ∀ X Y : Fin N → OneParticle d, (∀ k ∉ S, X k = Y k) → mean X = mean Y) {Kb : ℝ}
    (hineq : ∫⁻ X, (A ∩ blkSet S c ρ).indicator
        (fun X => ENNReal.ofReal ((F (cfgOf X) - mean X) ^ 2)) X ∂cubeLaw d N s b β q ≤
      ENNReal.ofReal (Kb * ρ ^ 2) * ∫⁻ X, (A ∩ blkSet S c ρ).indicator
        (fun X => ENNReal.ofReal (∑ k ∈ S, labelGradSq F k (cfgOf X))) X ∂cubeLaw d N s b β q)
    {Cq : ℝ≥0∞} (hCq : ∀ X, tagLaw d N s b β q i X (supCube c ρ) ≤ Cq) :
    ∫⁻ X, (A ∩ blkSet S c ρ).indicator 1 X *
        ∫⁻ z in supCube c ρ, ENNReal.ofReal ((F (cfgOf X) - F (cfgOf (Function.update X i z))) ^ 2)
          ∂tagLaw d N s b β q i X ∂cubeLaw d N s b β q ≤
      4 * Cq * (ENNReal.ofReal (Kb * ρ ^ 2) * ∫⁻ X, (A ∩ blkSet S c ρ).indicator
        (fun X => ENNReal.ofReal (∑ k ∈ S, labelGradSq F k (cfgOf X))) X ∂cubeLaw d N s b β q) := by
  set Q := supCube c ρ with hQ
  set R : (Fin N → OneParticle d) → ℝ≥0∞ := (A ∩ blkSet (S.erase i) c ρ).indicator 1 with hR
  have hRm : Measurable R :=
    measurable_one.indicator (hAm.inter (measurableSet_blkSet _ c ρ))
  have hRi : ∀ X y, R (Function.update X i y) = R X := by
    classical
    intro X y
    have e1 := hAc (Function.update X i y) X
      (fun k hk => Function.update_of_ne (fun h => hk (by rw [h]; exact hiS)) _ _)
    have e2 := blkSet_congr (S.erase i) c ρ (X := Function.update X i y) (Y := X)
      (fun k hk => Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _)
    simp only [hR, Set.indicator_apply, Set.mem_inter_iff, e1, e2, Pi.one_apply]
  have hEvR : ∀ X, (A ∩ blkSet S c ρ).indicator (1 : (Fin N → OneParticle d) → ℝ≥0∞) X =
      R X * Q.indicator 1 (X i) := by
    classical
    intro X
    simp only [hR, Set.indicator_apply, Set.mem_inter_iff, Pi.one_apply, mem_blkSet_iff hiS c ρ X]
    split_ifs <;> simp_all
  have hmi : ∀ X y, mean (Function.update X i y) = mean X := fun X y =>
    hmS _ _ (fun k hk => Function.update_of_ne (fun h => hk (by rw [h]; exact hiS)) _ _)
  have hFm : Measurable fun X : Fin N → OneParticle d => F (cfgOf X) :=
    (hFc.comp continuous_cfgOf).measurable
  have hcs := cube_step hSlot hd hN hs hb hβ hq0 hq1 hqm hΩ i hFm hmm hmi
    (measurableSet_supCube c ρ) hRm hRi hCq
  have hEvg : ∀ X, R X * Q.indicator 1 (X i) * ENNReal.ofReal ((F (cfgOf X) - mean X) ^ 2) =
      (A ∩ blkSet S c ρ).indicator (fun X => ENNReal.ofReal ((F (cfgOf X) - mean X) ^ 2)) X := by
    intro X
    rw [← hEvR]
    by_cases hX : X ∈ A ∩ blkSet S c ρ
    · rw [Set.indicator_of_mem hX, Set.indicator_of_mem hX, Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem hX, zero_mul]
  calc ∫⁻ X, (A ∩ blkSet S c ρ).indicator 1 X *
        ∫⁻ z in Q, ENNReal.ofReal ((F (cfgOf X) - F (cfgOf (Function.update X i z))) ^ 2)
          ∂tagLaw d N s b β q i X ∂cubeLaw d N s b β q
      = ∫⁻ X, R X * Q.indicator 1 (X i) *
        ∫⁻ z in Q, ENNReal.ofReal ((F (cfgOf X) - F (cfgOf (Function.update X i z))) ^ 2)
          ∂tagLaw d N s b β q i X ∂cubeLaw d N s b β q := by simp_rw [hEvR]
    _ ≤ 4 * Cq * ∫⁻ X, R X * Q.indicator 1 (X i) * ENNReal.ofReal ((F (cfgOf X) - mean X) ^ 2)
          ∂cubeLaw d N s b β q := hcs
    _ = 4 * Cq * ∫⁻ X, (A ∩ blkSet S c ρ).indicator
          (fun X => ENNReal.ofReal ((F (cfgOf X) - mean X) ^ 2)) X ∂cubeLaw d N s b β q := by
        rw [lintegral_congr hEvg]
    _ ≤ _ := by gcongr

/-- **Constants**. -/
lemma const_bound {p Cν Kb ρ l A : ℝ} {σQ : ℝ≥0∞} (d : ℕ) (hp0 : 0 < p) (hl0 : 0 < l)
    (hρ0 : 0 < ρ) (hρA : ρ ≤ A * l) (hCν : 0 ≤ Cν) (hKb : 0 ≤ Kb)
    (hσQ : σQ ≤ ENNReal.ofReal (Real.exp 1 ^ 2 * (2 * ρ / l) ^ d) * ENNReal.ofReal p) :
    ENNReal.ofReal p⁻¹ * (4 * (ENNReal.ofReal Cν * σQ) * ENNReal.ofReal (Kb * ρ ^ 2)) ≤
      ENNReal.ofReal (4 * Cν * (Real.exp 1 ^ 2 * (2 * A) ^ d) * Kb * A ^ 2 * l ^ 2) := by
  have hA0 : 0 ≤ A := by
    by_contra h
    push Not at h
    nlinarith
  set E : ℝ := Real.exp 1 ^ 2 * (2 * ρ / l) ^ d with hE
  have hE0 : 0 ≤ E := by positivity
  have e : ENNReal.ofReal p⁻¹ * (4 * (ENNReal.ofReal Cν * (ENNReal.ofReal E * ENNReal.ofReal p)) *
      ENNReal.ofReal (Kb * ρ ^ 2)) =
      ENNReal.ofReal (p⁻¹ * (4 * (Cν * (E * p)) * (Kb * ρ ^ 2))) := by
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hp0.le),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * (Cν * (E * p))),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_mul hCν,
      ENNReal.ofReal_mul hE0, ENNReal.ofReal_ofNat]
  calc ENNReal.ofReal p⁻¹ * (4 * (ENNReal.ofReal Cν * σQ) * ENNReal.ofReal (Kb * ρ ^ 2))
      ≤ ENNReal.ofReal p⁻¹ * (4 * (ENNReal.ofReal Cν * (ENNReal.ofReal E * ENNReal.ofReal p)) *
          ENNReal.ofReal (Kb * ρ ^ 2)) := by gcongr
    _ = ENNReal.ofReal (p⁻¹ * (4 * (Cν * (E * p)) * (Kb * ρ ^ 2))) := e
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hpp : p⁻¹ * (4 * (Cν * (E * p)) * (Kb * ρ ^ 2)) = 4 * Cν * E * (Kb * ρ ^ 2) := by
          field_simp
        rw [hpp, hE]
        have h1 : 2 * ρ / l ≤ 2 * A := by
          rw [div_le_iff₀ hl0]; linarith
        have h2 : (2 * ρ / l) ^ d ≤ (2 * A) ^ d := pow_le_pow_left₀ (by positivity) h1 d
        have h3 : ρ ^ 2 ≤ A ^ 2 * l ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ hρ0.le hρA 2
        calc 4 * Cν * (Real.exp 1 ^ 2 * (2 * ρ / l) ^ d) * (Kb * ρ ^ 2)
            ≤ 4 * Cν * (Real.exp 1 ^ 2 * (2 * A) ^ d) * (Kb * (A ^ 2 * l ^ 2)) := by gcongr
          _ = _ := by ring

/-- **One tag** (L2491–L2493): lower-integral form, slot disintegration, covering. -/
lemma tag_bound (hSlot : SlotStmt) {s b β : ℝ} {q : OneParticle d → ℝ} (hd : 1 ≤ d)
    (hN : 1 ≤ N) (hs : 0 < s) (hb : 0 < b) (hβ : 0 ≤ β) (hq0 : ∀ x, 0 < q x)
    (hq1 : ∫ x, q x = 1) (hqm : Measurable q) (hΩ : refLaw q (openCube d (bulkRadius N)) ≠ 0)
    [IsFiniteMeasure (bulkSigma d N q)] {F : ParticleConfig d N → ℝ} (hFc : Continuous F)
    (i : Fin N) {E0 : Set (Fin N → OneParticle d)} (hE0m : MeasurableSet E0)
    (hE0i : ∀ X y, Function.update X i y ∈ E0 ↔ X ∈ E0)
    {C C' : Set (OneParticle d)} (hCm : MeasurableSet C) (hC'm : MeasurableSet C') {p : ℝ}
    (hp0 : 0 ≤ p) (J : Finset ℕ) (fam : Finset (Finset (Fin N)))
    (Ev : ℕ → Finset (Fin N) → Set (Fin N → OneParticle d))
    (hEvm : ∀ j S, MeasurableSet (Ev j S)) (Qs : ℕ → Set (OneParticle d))
    (hQm : ∀ j, MeasurableSet (Qs j)) (hC'Q : ∀ j, C' ⊆ Qs j)
    (hcover : ∀ X ∈ E0, X i ∈ C → ∃ j ∈ J, ∃ S ∈ fam, X ∈ Ev j S) :
    ∫⁻ X, ENNReal.ofReal (E0.indicator (fun X => p⁻¹ * ∫ x in C, ∫ z in C',
        (F (cfgOf (Function.update X i x)) - F (cfgOf (Function.update X i z))) ^ 2
        ∂tagLaw d N s b β q i X ∂tagLaw d N s b β q i X) X) ∂cubeLaw d N s b β q ≤
      ∑ j ∈ J, ∑ S ∈ fam, ENNReal.ofReal p⁻¹ * ∫⁻ X, (Ev j S).indicator 1 X *
        ∫⁻ z in Qs j, ENNReal.ofReal ((F (cfgOf X) - F (cfgOf (Function.update X i z))) ^ 2)
          ∂tagLaw d N s b β q i X ∂cubeLaw d N s b β q := by
  set P := cubeLaw d N s b β q with hP
  have hFm : Measurable fun X : Fin N → OneParticle d => F (cfgOf X) :=
    (hFc.comp continuous_cfgOf).measurable
  have hupd : Measurable fun p : (Fin N → OneParticle d) × OneParticle d =>
      Function.update p.1 i p.2 := measurable_update'
  have hφ : Measurable fun p : (Fin N → OneParticle d) × OneParticle d =>
      ENNReal.ofReal ((F (cfgOf p.1) - F (cfgOf (Function.update p.1 i p.2))) ^ 2) :=
    ENNReal.measurable_ofReal.comp (((hFm.comp measurable_fst).sub (hFm.comp hupd)).pow_const 2)
  set TQ : ℕ → (Fin N → OneParticle d) → ℝ≥0∞ := fun j X =>
    ∫⁻ z in Qs j, ENNReal.ofReal ((F (cfgOf X) - F (cfgOf (Function.update X i z))) ^ 2)
      ∂tagLaw d N s b β q i X with hTQ
  have hTQm : ∀ j, Measurable (TQ j) := fun j =>
    measurable_setLIntegral_tagLaw s b β i (hQm j) hφ
  set Ind : (Fin N → OneParticle d) → ℝ≥0∞ := E0.indicator 1 with hInd
  have hIndm : Measurable Ind := measurable_one.indicator hE0m
  have hIndi : ∀ X y, Ind (Function.update X i y) = Ind X := by
    classical
    intro X y
    simp only [hInd, Set.indicator_apply, hE0i, Pi.one_apply]
  set Tc : (Fin N → OneParticle d) → ℝ≥0∞ := fun X =>
    ∫⁻ z in C', ENNReal.ofReal ((F (cfgOf X) - F (cfgOf (Function.update X i z))) ^ 2)
      ∂tagLaw d N s b β q i X with hTc
  have hTcm : Measurable Tc := measurable_setLIntegral_tagLaw s b β i hC'm hφ
  set G : (Fin N → OneParticle d) → ℝ≥0∞ := fun X => C.indicator 1 (X i) * Tc X with hG
  have hGm : Measurable G :=
    ((measurable_one.indicator hCm).comp (measurable_pi_apply i)).mul hTcm
  have hGx : ∀ X, ∫⁻ x, G (Function.update X i x) ∂tagLaw d N s b β q i X =
      ∫⁻ x in C, ∫⁻ z in C', ENNReal.ofReal ((F (cfgOf (Function.update X i x)) -
        F (cfgOf (Function.update X i z))) ^ 2) ∂tagLaw d N s b β q i X
        ∂tagLaw d N s b β q i X := by
    intro X
    rw [← lintegral_indicator hCm]
    congr 1
    funext x
    simp only [hG, hTc, Function.update_self, tagLaw_update, Function.update_idem]
    by_cases hx : x ∈ C <;> simp [hx]
  have hA : ∀ X, ENNReal.ofReal (E0.indicator (fun X => p⁻¹ * ∫ x in C, ∫ z in C',
      (F (cfgOf (Function.update X i x)) - F (cfgOf (Function.update X i z))) ^ 2
      ∂tagLaw d N s b β q i X ∂tagLaw d N s b β q i X) X) ≤
      ENNReal.ofReal p⁻¹ * (Ind X * ∫⁻ x, G (Function.update X i x) ∂tagLaw d N s b β q i X) := by
    intro X
    rw [hGx]
    by_cases hX : X ∈ E0
    · rw [Set.indicator_of_mem hX, hInd, Set.indicator_of_mem hX, Pi.one_apply, one_mul,
        ENNReal.ofReal_mul (inv_nonneg.2 hp0)]
      gcongr
      refine (ofReal_integral_le_lintegral _
        (fun x => integral_nonneg fun z => sq_nonneg _)).trans (lintegral_mono fun x => ?_)
      exact ofReal_integral_le_lintegral _ fun z => sq_nonneg _
    · rw [Set.indicator_of_notMem hX, ENNReal.ofReal_zero]; exact zero_le
  have hsel : ∀ X, Ind X * G X ≤ ∑ j ∈ J, ∑ S ∈ fam, (Ev j S).indicator 1 X * TQ j X := by
    intro X
    by_cases hX : X ∈ E0
    · by_cases hXi : X i ∈ C
      · obtain ⟨j, hj, S, hS, hXS⟩ := hcover X hX hXi
        have h1 : Ind X * G X ≤ (Ev j S).indicator 1 X * TQ j X := by
          rw [hInd, Set.indicator_of_mem hX, Set.indicator_of_mem hXS]
          simp only [hG, Set.indicator_of_mem hXi, Pi.one_apply, one_mul, hTc, hTQ]
          exact lintegral_mono_set (hC'Q j)
        refine h1.trans ?_
        refine (Finset.single_le_sum (f := fun S => (Ev j S).indicator 1 X * TQ j X)
          (fun _ _ => zero_le) hS).trans ?_
        exact Finset.single_le_sum (f := fun j => ∑ S ∈ fam, (Ev j S).indicator 1 X * TQ j X)
          (fun _ _ => zero_le) hj
      · simp [hG, Set.indicator_of_notMem hXi]
    · simp [hInd, Set.indicator_of_notMem hX]
  have hslot := hSlot d N s b β q hd hN hs hb hβ hq0 hq1 hqm hΩ i Ind G hIndm hGm hIndi
  calc _ ≤ ∫⁻ X, ENNReal.ofReal p⁻¹ *
          (Ind X * ∫⁻ x, G (Function.update X i x) ∂tagLaw d N s b β q i X) ∂P :=
        lintegral_mono hA
    _ = ENNReal.ofReal p⁻¹ * ∫⁻ X, Ind X * G X ∂P := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hslot]
    _ ≤ ENNReal.ofReal p⁻¹ * ∫⁻ X, ∑ j ∈ J, ∑ S ∈ fam, (Ev j S).indicator 1 X * TQ j X ∂P := by
        gcongr with X; exact hsel X
    _ = ∑ j ∈ J, ∑ S ∈ fam, ENNReal.ofReal p⁻¹ * ∫⁻ X, (Ev j S).indicator 1 X * TQ j X ∂P := by
        rw [lintegral_finsetSum, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_finsetSum, Finset.mul_sum]
          intro S _
          exact (measurable_one.indicator (hEvm j S)).mul (hTQm j)
        · intro j _
          exact Finset.measurable_sum _ fun S _ => (measurable_one.indicator (hEvm j S)).mul (hTQm j)

/-- **Term bound with constants** for one `(i, j, S)`: `term_bound`, the mass ratio and
`const_bound`. -/
lemma term_full (hSlot : SlotStmt) {s b β : ℝ} {q : OneParticle d → ℝ} (hd : 1 ≤ d)
    (hN : 1 ≤ N) (hs : 0 < s) (hb : 0 < b) (hβ : 0 ≤ β) (hq0 : ∀ x, 0 < q x)
    (hq1 : ∫ x, q x = 1) (hqm : Measurable q) (hΩ : refLaw q (openCube d (bulkRadius N)) ≠ 0)
    [IsFiniteMeasure (bulkSigma d N q)] {F : ParticleConfig d N → ℝ} (hFc : Continuous F)
    (i : Fin N) {S : Finset (Fin N)} (hiS : i ∈ S) {J : ℕ} {κ : Fin d → ℤ}
    (hκ : κ ∈ cellBox d (bulkRadius N) J) {ρ A Cν Kb : ℝ} (hρ0 : 0 < ρ)
    (hρA : ρ ≤ A * side J) (hA1 : 1 ≤ A) (hCν : 0 ≤ Cν) (hKb : 0 ≤ Kb)
    (hratio : ∀ z ∈ closedBall (cellCenter J κ) (d * (A * side J)),
      ∀ w ∈ closedBall (cellCenter J κ) (d * (A * side J)), q z ≤ Real.exp 1 * q w)
    {Ae : Set (Fin N → OneParticle d)} (hAm : MeasurableSet Ae)
    (hAc : ∀ X Y : Fin N → OneParticle d, (∀ k ∉ S, X k = Y k) → (X ∈ Ae ↔ Y ∈ Ae))
    {mean : (Fin N → OneParticle d) → ℝ} (hmm : Measurable mean)
    (hmS : ∀ X Y : Fin N → OneParticle d, (∀ k ∉ S, X k = Y k) → mean X = mean Y)
    (hineq : ∫⁻ X, (Ae ∩ blkSet S (cellCenter J κ) ρ).indicator
        (fun X => ENNReal.ofReal ((F (cfgOf X) - mean X) ^ 2)) X ∂cubeLaw d N s b β q ≤
      ENNReal.ofReal (Kb * ρ ^ 2) * ∫⁻ X, (Ae ∩ blkSet S (cellCenter J κ) ρ).indicator
        (fun X => ENNReal.ofReal (∑ k ∈ S, labelGradSq F k (cfgOf X))) X ∂cubeLaw d N s b β q)
    (hA₀ : ∀ X, tagLaw d N s b β q i X (supCube (cellCenter J κ) ρ) ≤
      ENNReal.ofReal Cν * bulkSigma d N q (supCube (cellCenter J κ) ρ))
    (hp0 : 0 < (bulkSigma d N q).real (dyadicCell d J κ)) :
    ENNReal.ofReal ((bulkSigma d N q).real (dyadicCell d J κ))⁻¹ *
        ∫⁻ X, (Ae ∩ blkSet S (cellCenter J κ) ρ).indicator 1 X *
          ∫⁻ z in supCube (cellCenter J κ) ρ,
            ENNReal.ofReal ((F (cfgOf X) - F (cfgOf (Function.update X i z))) ^ 2)
            ∂tagLaw d N s b β q i X ∂cubeLaw d N s b β q ≤
      ENNReal.ofReal (4 * Cν * (Real.exp 1 ^ 2 * (2 * A) ^ d) * Kb * A ^ 2 * side J ^ 2) *
        ∫⁻ X, (Ae ∩ blkSet S (cellCenter J κ) ρ).indicator
          (fun X => ENNReal.ofReal (∑ k ∈ S, labelGradSq F k (cfgOf X))) X
          ∂cubeLaw d N s b β q := by
  set c := cellCenter J κ with hc
  set l := side J with hl
  have hl0 : 0 < l := side_pos J
  set p := (bulkSigma d N q).real (dyadicCell d J κ) with hp
  have hσC : bulkSigma d N q (dyadicCell d J κ) = ENNReal.ofReal p := by
    rw [hp, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hts := term_bound hSlot hd hN hs hb hβ hq0 hq1 hqm hΩ hFc i hiS c ρ hAm hAc hmm hmS
    hineq hA₀
  have hmass : bulkSigma d N q (supCube c ρ) ≤
      ENNReal.ofReal (Real.exp 1 ^ 2 * (2 * ρ / l) ^ d) * ENNReal.ofReal p := by
    rw [← hσC]
    have hrA : d * ρ ≤ d * (A * l) := mul_le_mul_of_nonneg_left hρA (Nat.cast_nonneg _)
    have hhA : d * (l / 2) ≤ d * (A * l) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have := mul_le_mul_of_nonneg_right hA1 hl0.le
      linarith only [this, hl0]
    refine sigma_supCube_le hq0 hq1 N J hκ hρ0.le (r := d * (A * l)) (le_trans (by positivity) hrA)
      (fun x hx => closedBall_subset_closedBall hrA (mem_closedBall_of_coord fun k => (hx k).le))
      (fun x hx => closedBall_subset_closedBall hhA (mem_closedBall_of_coord fun k => (hx k).le))
      hratio
  have hconst := const_bound (A := A) (Kb := Kb) d hp0 hl0 hρ0 hρA hCν hKb hmass
  calc ENNReal.ofReal p⁻¹ * ∫⁻ X, (Ae ∩ blkSet S c ρ).indicator 1 X *
        ∫⁻ z in supCube c ρ, ENNReal.ofReal ((F (cfgOf X) - F (cfgOf (Function.update X i z))) ^ 2)
          ∂tagLaw d N s b β q i X ∂cubeLaw d N s b β q
      ≤ ENNReal.ofReal p⁻¹ * (4 * (ENNReal.ofReal Cν * bulkSigma d N q (supCube c ρ)) *
          (ENNReal.ofReal (Kb * ρ ^ 2) * ∫⁻ X, (Ae ∩ blkSet S c ρ).indicator
            (fun X => ENNReal.ofReal (∑ k ∈ S, labelGradSq F k (cfgOf X))) X
            ∂cubeLaw d N s b β q)) := mul_le_mul_right hts _
    _ = (ENNReal.ofReal p⁻¹ * (4 * (ENNReal.ofReal Cν * bulkSigma d N q (supCube c ρ)) *
          ENNReal.ofReal (Kb * ρ ^ 2))) * ∫⁻ X, (Ae ∩ blkSet S c ρ).indicator
            (fun X => ENNReal.ofReal (∑ k ∈ S, labelGradSq F k (cfgOf X))) X
            ∂cubeLaw d N s b β q := by ring
    _ ≤ _ := mul_le_mul_left hconst _

/-- **Summation over tags, levels and blocks**. -/
lemma sum_assemble (M₁ : ℕ) (Cterm L : ℝ≥0∞) (I : ℕ → Finset (Fin N) → ℝ≥0∞)
    (hlev : ∀ j ∈ Finset.range (M₁ + 1),
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card ≤ M₁ + 1), I j S ≤ L) :
    ∑ i : Fin N, ∑ j ∈ Finset.range (M₁ + 1),
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => i ∈ S ∧ S.card ≤ M₁ + 1),
          Cterm * I j S ≤
      Cterm * (((M₁ + 1 : ℕ) : ℝ≥0∞) * (((M₁ + 1 : ℕ) : ℝ≥0∞) * L)) := by
  classical
  calc ∑ i : Fin N, ∑ j ∈ Finset.range (M₁ + 1),
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => i ∈ S ∧ S.card ≤ M₁ + 1),
          Cterm * I j S
      = Cterm * ∑ j ∈ Finset.range (M₁ + 1), ∑ i : Fin N,
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => i ∈ S ∧ S.card ≤ M₁ + 1),
            I j S := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    _ ≤ Cterm * ∑ j ∈ Finset.range (M₁ + 1), (((M₁ + 1 : ℕ) : ℝ≥0∞) * L) := by
        gcongr with j hj
        refine (sum_filter_mem_le (fun S : Finset (Fin N) => S.card ≤ M₁ + 1) (M₁ + 1)
          (fun S h => h) (fun S => I j S)).trans ?_
        gcongr
        exact hlev j hj
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end RieszPoincare.Providers.EuclidMobile
