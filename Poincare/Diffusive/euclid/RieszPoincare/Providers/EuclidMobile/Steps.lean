import RieszPoincare.Providers.EuclidMobile.Tools

/-!
# Steps of `pr:euclidean-bulk#mobile-block-poincare` (E-22)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart).

* `cube_step` (L2493–L2495): with a comparison function `m` not depending on `x_i`,
  `E[R 1_Q(x_i) ∫_Q |f(X) - f(X^{i→z})|² dν_Y(z)] ≤ 4 C_Q E[R 1_Q(x_i) |f - m|²]` when
  `ν_Y(Q) ≤ C_Q` (both endpoint halves are identified by `SlotStmt`);
* `extEv`: the retained exterior conditions (labels of `S^c` outside `3Q`, truncated row sum of
  `X_{S^c}` bounded); measurable, a function of `X_{S^c}` only;
* `select` (L2491–L2493): the first empty annulus gives `(j, S)` with `i ∈ S`, `|S| ≤ M₁ + 1`;
* `sum_ev_le` (L2498): at fixed `X` and `j` at most one `S` is selected, namely the labels in `Q_j`;
* `sum_filter_mem_le`: the tag sum gives the factor `|S| ≤ M₁ + 1`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Metric
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.EuclidMobile

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.EuclidBulkCore
  RieszPoincare.Providers.EuclidCondVar

variable {d N : ℕ}

noncomputable instance (c : OneParticle d) (ρ : ℝ) : DecidablePred (· ∈ supCube c ρ) :=
  fun x => inferInstanceAs (Decidable (∀ k, |x k - c k| < ρ))

lemma ofReal_sq_sub_le (a b m : ℝ) :
    ENNReal.ofReal ((a - b) ^ 2) ≤
      2 * ENNReal.ofReal ((a - m) ^ 2) + 2 * ENNReal.ofReal ((b - m) ^ 2) := by
  have h : (a - b) ^ 2 ≤ 2 * (a - m) ^ 2 + 2 * (b - m) ^ 2 := by
    nlinarith [sq_nonneg (a + b - 2 * m)]
  calc _ ≤ ENNReal.ofReal (2 * (a - m) ^ 2 + 2 * (b - m) ^ 2) := ENNReal.ofReal_le_ofReal h
    _ = _ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

lemma measurable_setLIntegral_tagLaw {q : OneParticle d → ℝ} [IsFiniteMeasure (bulkSigma d N q)]
    (s b β : ℝ) (i : Fin N) {Q : Set (OneParticle d)} (hQ : MeasurableSet Q)
    {φ : (Fin N → OneParticle d) × OneParticle d → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable fun X => ∫⁻ z in Q, φ (X, z) ∂tagLaw d N s b β q i X := by
  have h := measurable_lintegral_tagLaw (q := q) s b β i (hφ.indicator (measurable_snd hQ))
  convert h using 1
  funext X
  rw [← lintegral_indicator hQ]
  rfl

/-! ### The cube step -/

/-- **Cube step** (L2493–L2495). -/
lemma cube_step (hSlot : SlotStmt) {s b β : ℝ} {q : OneParticle d → ℝ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (hs : 0 < s) (hb : 0 < b) (hβ : 0 ≤ β) (hq0 : ∀ x, 0 < q x) (hq1 : ∫ x, q x = 1)
    (hqm : Measurable q) (hΩ : refLaw q (openCube d (bulkRadius N)) ≠ 0)
    [IsFiniteMeasure (bulkSigma d N q)] (i : Fin N)
    {f mean : (Fin N → OneParticle d) → ℝ} (hf : Measurable f) (hmean : Measurable mean)
    (hmi : ∀ X y, mean (Function.update X i y) = mean X)
    {Q : Set (OneParticle d)} (hQ : MeasurableSet Q)
    {R : (Fin N → OneParticle d) → ℝ≥0∞} (hR : Measurable R)
    (hRi : ∀ X y, R (Function.update X i y) = R X)
    {Cq : ℝ≥0∞} (hCq : ∀ X, tagLaw d N s b β q i X Q ≤ Cq) :
    ∫⁻ X, R X * Q.indicator 1 (X i) *
        ∫⁻ z in Q, ENNReal.ofReal ((f X - f (Function.update X i z)) ^ 2)
          ∂tagLaw d N s b β q i X ∂cubeLaw d N s b β q ≤
      4 * Cq * ∫⁻ X, R X * Q.indicator 1 (X i) * ENNReal.ofReal ((f X - mean X) ^ 2)
        ∂cubeLaw d N s b β q := by
  set P := cubeLaw d N s b β q
  set g : (Fin N → OneParticle d) → ℝ≥0∞ := fun X => ENNReal.ofReal ((f X - mean X) ^ 2) with hg
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp ((hf.sub hmean).pow_const 2)
  have hupd : Measurable fun p : (Fin N → OneParticle d) × OneParticle d =>
      Function.update p.1 i p.2 := measurable_update'
  set T : (Fin N → OneParticle d) → ℝ≥0∞ :=
    fun X => ∫⁻ z in Q, g (Function.update X i z) ∂tagLaw d N s b β q i X with hT
  set V : (Fin N → OneParticle d) → ℝ≥0∞ := fun X => tagLaw d N s b β q i X Q with hV
  have hTm : Measurable T := measurable_setLIntegral_tagLaw s b β i hQ (hgm.comp hupd)
  have hVm : Measurable V := by
    have h := measurable_setLIntegral_tagLaw (q := q) s b β i hQ
      (φ := fun _ => (1 : ℝ≥0∞)) measurable_const
    convert h using 1
    funext X
    simp [hV]
  have hTi : ∀ X y, T (Function.update X i y) = T X := by
    intro X y; simp only [hT, tagLaw_update, Function.update_idem]
  have hVi : ∀ X y, V (Function.update X i y) = V X := by
    intro X y; simp only [hV, tagLaw_update]
  have hind : Measurable fun X : Fin N → OneParticle d => Q.indicator (1 : OneParticle d → ℝ≥0∞) (X i) :=
    (measurable_one.indicator hQ).comp (measurable_pi_apply i)
  -- pointwise splitting
  have hpt : ∀ X, ∫⁻ z in Q, ENNReal.ofReal ((f X - f (Function.update X i z)) ^ 2)
      ∂tagLaw d N s b β q i X ≤ 2 * V X * g X + 2 * T X := by
    intro X
    calc _ ≤ ∫⁻ z in Q, (2 * g X + 2 * g (Function.update X i z)) ∂tagLaw d N s b β q i X :=
          lintegral_mono fun z => by
            have := ofReal_sq_sub_le (f X) (f (Function.update X i z)) (mean X)
            simp only [hg, hmi]
            exact this
      _ = 2 * V X * g X + 2 * T X := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ (by norm_num)]
          simp only [hV, hT]
          ring
  -- the two slot identities
  have hI1 : ∀ X, ∫⁻ x, Q.indicator (1 : OneParticle d → ℝ≥0∞) x ∂tagLaw d N s b β q i X = V X :=
    fun X => lintegral_indicator_one hQ
  have hI2 : ∀ X, ∫⁻ x, Q.indicator (1 : OneParticle d → ℝ≥0∞) x * g (Function.update X i x)
      ∂tagLaw d N s b β q i X = T X := by
    intro X
    simp only [hT]
    rw [← lintegral_indicator hQ]
    congr 1
    funext x
    by_cases hx : x ∈ Q <;> simp [hx]
  have h1 := hSlot d N s b β q hd hN hs hb hβ hq0 hq1 hqm hΩ i (fun X => R X * T X)
    (fun X => Q.indicator 1 (X i)) (hR.mul hTm) hind (fun X y => by simp only [hRi, hTi])
  have h2 := hSlot d N s b β q hd hN hs hb hβ hq0 hq1 hqm hΩ i (fun X => R X * V X)
    (fun X => Q.indicator 1 (X i) * g X) (hR.mul hVm) (hind.mul hgm)
    (fun X y => by simp only [hRi, hVi])
  simp only [Function.update_self, hI1, hI2] at h1 h2
  have hA : ∫⁻ X, R X * Q.indicator 1 (X i) * T X ∂P =
      ∫⁻ X, R X * Q.indicator 1 (X i) * V X * g X ∂P := by
    calc ∫⁻ X, R X * Q.indicator 1 (X i) * T X ∂P = ∫⁻ X, R X * T X * V X ∂P := by
          rw [h1]; exact lintegral_congr fun X => by ring
      _ = ∫⁻ X, R X * V X * T X ∂P := lintegral_congr fun X => by ring
      _ = _ := by rw [h2]; exact lintegral_congr fun X => by ring
  have hm1 : Measurable fun X => R X * Q.indicator 1 (X i) * V X * g X :=
    ((hR.mul hind).mul hVm).mul hgm
  have hm2 : Measurable fun X => R X * Q.indicator 1 (X i) * T X := (hR.mul hind).mul hTm
  have hm3 : Measurable fun X => R X * Q.indicator 1 (X i) * g X := (hR.mul hind).mul hgm
  calc ∫⁻ X, R X * Q.indicator 1 (X i) * ∫⁻ z in Q, ENNReal.ofReal ((f X -
          f (Function.update X i z)) ^ 2) ∂tagLaw d N s b β q i X ∂P
      ≤ ∫⁻ X, (2 * (R X * Q.indicator 1 (X i) * V X * g X) +
          2 * (R X * Q.indicator 1 (X i) * T X)) ∂P := lintegral_mono fun X => by
        calc R X * Q.indicator 1 (X i) * _ ≤ R X * Q.indicator 1 (X i) * (2 * V X * g X + 2 * T X) :=
              mul_le_mul_right (hpt X) _
          _ = _ := by ring
    _ = 2 * ∫⁻ X, R X * Q.indicator 1 (X i) * V X * g X ∂P +
          2 * ∫⁻ X, R X * Q.indicator 1 (X i) * T X ∂P := by
        rw [lintegral_add_left (hm1.const_mul 2), lintegral_const_mul _ hm1,
          lintegral_const_mul _ hm2]
    _ = 4 * ∫⁻ X, V X * (R X * Q.indicator 1 (X i) * g X) ∂P := by
        rw [hA, ← two_add_two_eq_four, add_mul]
        congr 1 <;> congr 1 <;> exact lintegral_congr fun X => by ring
    _ ≤ 4 * ∫⁻ X, Cq * (R X * Q.indicator 1 (X i) * g X) ∂P := by
        gcongr with X
        exact hCq X
    _ = 4 * Cq * ∫⁻ X, R X * Q.indicator 1 (X i) * g X ∂P := by
        rw [lintegral_const_mul _ hm3, mul_assoc]

/-! ### Events -/

/-- The retained exterior conditions: labels of `S^c` outside `supCube c (3ρ)`, and the
truncated row sum of `X_{S^c}` bounded by `Cr`. -/
def extEv (S : Finset (Fin N)) (c : OneParticle d) (ρ h Cr s : ℝ) :
    Set (Fin N → OneParticle d) :=
  {X | (∀ k ∉ S, X k ∉ supCube c (3 * ρ)) ∧
    ∀ y : OneParticle d, (N : ℝ)⁻¹ * ∑ k ∈ Sᶜ, (max ‖y - X k‖ h) ^ (-s) ≤ Cr}

lemma measurableSet_extEv (S : Finset (Fin N)) (c : OneParticle d) (ρ Cr s : ℝ) {h : ℝ}
    (hh : 0 < h) : MeasurableSet (extEv S c ρ h Cr s) := by
  have h1 : MeasurableSet {X : Fin N → OneParticle d | ∀ k ∉ S, X k ∉ supCube c (3 * ρ)} := by
    have : {X : Fin N → OneParticle d | ∀ k ∉ S, X k ∉ supCube c (3 * ρ)} =
        ⋂ k ∈ Sᶜ, (fun X : Fin N → OneParticle d => X k) ⁻¹' (supCube c (3 * ρ))ᶜ := by
      ext X; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun k _ =>
      measurable_pi_apply k (measurableSet_supCube c _).compl
  have h2 : IsClosed {X : Fin N → OneParticle d |
      ∀ y : OneParticle d, (N : ℝ)⁻¹ * ∑ k ∈ Sᶜ, (max ‖y - X k‖ h) ^ (-s) ≤ Cr} := by
    have : {X : Fin N → OneParticle d |
        ∀ y : OneParticle d, (N : ℝ)⁻¹ * ∑ k ∈ Sᶜ, (max ‖y - X k‖ h) ^ (-s) ≤ Cr} =
        ⋂ y : OneParticle d, {X : Fin N → OneParticle d |
          (N : ℝ)⁻¹ * ∑ k ∈ Sᶜ, (max ‖y - X k‖ h) ^ (-s) ≤ Cr} := by
      ext X; simp
    rw [this]
    refine isClosed_iInter fun y => isClosed_le ?_ continuous_const
    refine continuous_const.mul (continuous_finsetSum _ fun k _ => ?_)
    exact ((continuous_const.sub (continuous_apply k)).norm.max continuous_const).rpow_const
      fun X => Or.inl (ne_of_gt (lt_max_of_lt_right hh))
  exact h1.inter h2.measurableSet

lemma extEv_congr (S : Finset (Fin N)) (c : OneParticle d) (ρ h Cr s : ℝ)
    {X Y : Fin N → OneParticle d} (hXY : ∀ k ∉ S, X k = Y k) :
    X ∈ extEv S c ρ h Cr s ↔ Y ∈ extEv S c ρ h Cr s := by
  have hsum : ∀ y : OneParticle d, ∑ k ∈ Sᶜ, (max ‖y - X k‖ h) ^ (-s) =
      ∑ k ∈ Sᶜ, (max ‖y - Y k‖ h) ^ (-s) := fun y =>
    Finset.sum_congr rfl fun k hk => by rw [hXY k (Finset.mem_compl.1 hk)]
  simp only [extEv, Set.mem_ofPred_eq, hsum]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun k hk => by rw [← hXY k hk]; exact h1 k hk, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun k hk => by rw [hXY k hk]; exact h1 k hk, h2⟩

lemma measurableSet_blkSet (S : Finset (Fin N)) (c : OneParticle d) (ρ : ℝ) :
    MeasurableSet (blkSet S c ρ) := by
  have : blkSet S c ρ = ⋂ k ∈ S, (fun X : Fin N → OneParticle d => X k) ⁻¹' supCube c ρ := by
    ext X; simp [blkSet]
  rw [this]
  exact Finset.measurableSet_biInter _ fun k _ =>
    measurable_pi_apply k (measurableSet_supCube c ρ)

lemma blkSet_congr (S : Finset (Fin N)) (c : OneParticle d) (ρ : ℝ)
    {X Y : Fin N → OneParticle d} (hXY : ∀ k ∈ S, X k = Y k) :
    X ∈ blkSet S c ρ ↔ Y ∈ blkSet S c ρ := by
  constructor
  · intro h k hk; rw [← hXY k hk]; exact h k hk
  · intro h k hk; rw [hXY k hk]; exact h k hk

lemma mem_blkSet_iff {S : Finset (Fin N)} {i : Fin N} (hi : i ∈ S) (c : OneParticle d) (ρ : ℝ)
    (X : Fin N → OneParticle d) :
    X ∈ blkSet S c ρ ↔ X ∈ blkSet (S.erase i) c ρ ∧ X i ∈ supCube c ρ := by
  constructor
  · intro h; exact ⟨fun k hk => h k (Finset.mem_of_mem_erase hk), h i hi⟩
  · rintro ⟨h1, h2⟩ k hk
    by_cases hki : k = i
    · rw [hki]; exact h2
    · exact h1 k (Finset.mem_erase.2 ⟨hki, hk⟩)

lemma supCube_mono (c : OneParticle d) {ρ ρ' : ℝ} (h : ρ ≤ ρ') : supCube c ρ ⊆ supCube c ρ' :=
  fun _ hx k => (hx k).trans_le h

/-! ### Selection of `(j, S)` -/

/-- **Selection** (L2491–L2493): the first empty annulus. -/
lemma select (i : Fin N) (X : Fin N → OneParticle d) (c : OneParticle d) {l : ℝ} (hl : 0 < l)
    (h Cr s : ℝ) (M₁ : ℕ) (hXi : X i ∈ supCube c (2 * l))
    (hcount : (Finset.univ.filter fun k => k ≠ i ∧
      X k ∈ supCube c (2 * 3 ^ (M₁ + 1) * l)).card ≤ M₁)
    (hrow : ∀ y : OneParticle d,
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase i, (max ‖y - X k‖ h) ^ (-s) ≤ Cr) :
    ∃ j ∈ Finset.range (M₁ + 1), ∃ S ∈ Finset.univ.filter
      (fun S : Finset (Fin N) => i ∈ S ∧ S.card ≤ M₁ + 1),
      X ∈ extEv S c (2 * 3 ^ j * l) h Cr s ∩ blkSet S c (2 * 3 ^ j * l) := by
  classical
  set T : ℕ → Finset (Fin N) := fun j =>
    Finset.univ.filter fun k => k ≠ i ∧ X k ∈ supCube c (2 * 3 ^ j * l) with hTdef
  have hrad : ∀ j j' : ℕ, j ≤ j' → (2 : ℝ) * 3 ^ j * l ≤ 2 * 3 ^ j' * l := fun j j' h => by
    gcongr; norm_num
  have hTmono : ∀ j j', j ≤ j' → T j ⊆ T j' := fun j j' h k hk => by
    simp only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨hk.1, supCube_mono c (hrad j j' h) hk.2⟩
  obtain ⟨j, hj, hst⟩ := exists_stable T (fun j => hTmono j (j + 1) (by omega)) M₁ hcount
  refine ⟨j, Finset.mem_range.2 (by omega), insert i (T j), ?_, ?_, ?_⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_insert_self _ _, ?_⟩
    calc (insert i (T j)).card ≤ (T j).card + 1 := Finset.card_insert_le _ _
      _ ≤ (T (M₁ + 1)).card + 1 := by
          have := Finset.card_le_card (hTmono j (M₁ + 1) (by omega)); omega
      _ ≤ M₁ + 1 := by
          have hT1 : (T (M₁ + 1)).card ≤ M₁ := hcount
          omega
  · refine ⟨fun k hk hXk => ?_, fun y => ?_⟩
    · have hki : k ≠ i := fun h => hk (h ▸ Finset.mem_insert_self _ _)
      have hkT : k ∉ T j := fun h => hk (Finset.mem_insert_of_mem h)
      apply hkT
      apply hst
      simp only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hki, ?_⟩
      have : (2 : ℝ) * 3 ^ (j + 1) * l = 3 * (2 * 3 ^ j * l) := by ring
      rw [this]; exact hXk
    · refine le_trans ?_ (hrow y)
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ =>
        Real.rpow_nonneg (le_max_of_le_left (norm_nonneg _)) _
      rw [Finset.mem_compl] at hk
      exact Finset.mem_erase.2 ⟨fun h => hk (h ▸ Finset.mem_insert_self _ _), Finset.mem_univ _⟩
  · intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact supCube_mono c (by
        have : (1 : ℝ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
        nlinarith) hXi
    · simp only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact hk.2

/-! ### Counting -/

/-- **At most one block per level** (L2498). -/
lemma sum_ev_le (X : Fin N → OneParticle d) (c : OneParticle d) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h Cr s : ℝ) (fam : Finset (Finset (Fin N))) (g : Fin N → (Fin N → OneParticle d) → ℝ)
    (_hg : ∀ k X, 0 ≤ g k X) :
    ∑ S ∈ fam, (extEv S c ρ h Cr s ∩ blkSet S c ρ).indicator
        (fun X => ENNReal.ofReal (∑ k ∈ S, g k X)) X ≤
      ENNReal.ofReal (∑ k, (if X k ∈ supCube c ρ then (1 : ℝ) else 0) * g k X) := by
  classical
  set S₀ : Finset (Fin N) := Finset.univ.filter fun k => X k ∈ supCube c ρ
  have key : ∀ S, X ∈ extEv S c ρ h Cr s ∩ blkSet S c ρ → S = S₀ := by
    intro S hS
    ext k
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hk; exact hS.2 k hk
    · intro hk
      by_contra hkS
      exact hS.1.1 k hkS (supCube_mono c (by linarith) hk)
  calc ∑ S ∈ fam, (extEv S c ρ h Cr s ∩ blkSet S c ρ).indicator
        (fun X => ENNReal.ofReal (∑ k ∈ S, g k X)) X
      ≤ ∑ S ∈ fam, if S = S₀ then ENNReal.ofReal (∑ k ∈ S₀, g k X) else 0 :=
        Finset.sum_le_sum fun S _ => by
          by_cases hX : X ∈ extEv S c ρ h Cr s ∩ blkSet S c ρ
          · rw [Set.indicator_of_mem hX, if_pos (key S hX), key S hX]
          · rw [Set.indicator_of_notMem hX]; exact zero_le
    _ ≤ ENNReal.ofReal (∑ k ∈ S₀, g k X) := by
        rw [Finset.sum_ite_eq']
        split_ifs <;> simp
    _ = _ := by
        congr 1
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

/-- **Tag count**: summing over tags `i ∈ S` costs at most `n ≥ |S|`. -/
lemma sum_filter_mem_le {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Finset ι → Prop)
    [DecidablePred P] (n : ℕ) (hP : ∀ S, P S → S.card ≤ n) (f : Finset ι → ℝ≥0∞) :
    ∑ i, ∑ S ∈ Finset.univ.filter (fun S => i ∈ S ∧ P S), f S ≤
      n * ∑ S ∈ Finset.univ.filter P, f S := by
  calc ∑ i, ∑ S ∈ Finset.univ.filter (fun S => i ∈ S ∧ P S), f S
      = ∑ i, ∑ S ∈ Finset.univ.filter P, if i ∈ S then f S else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter, Finset.filter_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext S; simp [and_comm]
    _ = ∑ S ∈ Finset.univ.filter P, ∑ i, if i ∈ S then f S else 0 := Finset.sum_comm
    _ = ∑ S ∈ Finset.univ.filter P, (S.card : ℝ≥0∞) * f S := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
    _ ≤ ∑ S ∈ Finset.univ.filter P, (n : ℝ≥0∞) * f S := by
        gcongr with S hS
        exact_mod_cast hP S (Finset.mem_filter.1 hS).2
    _ = _ := by rw [Finset.mul_sum]

lemma side_rpow_neg_le {s : ℝ} (hs : 0 < s) (hN : 1 ≤ N) :
    side (gridLevel s N) ^ (-s) ≤ N := by
  unfold side
  rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv, two_pow_rpow']
  exact two_rpow_pow_gridLevel_le hs hN

end RieszPoincare.Providers.EuclidMobile
