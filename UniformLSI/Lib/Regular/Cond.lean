module

public import Mathlib
public import UniformLSI.Lib.Regular.Defs
public import UniformLSI.Lib.Completion.Main
public import UniformLSI.Lib.GlobalPI.Slice

/-!
# One-site bookkeeping for the core law

The conditional law of a Gibbs measure at one site is (a.e.) the hole law `condRef`; a uniform
hole LSI therefore gives `CoreDefectiveLSI` through the factorization of `common_completion`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace UniformLSI.Lib.Regular

open UniformLSI UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState UniformLSI.Lib.SmallStrength
  UniformLSI.Lib.Reveal UniformLSI.Lib.GlobalPI
open UniformLSI.Lib.Kernel (hk hk_pos)

variable {d : ℕ}

/-! ### Generic transport facts -/

theorem entropyExt_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β)
    (μ : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure (μ.map e)] (F : β → ℝ≥0)
    (hF : AEMeasurable F (μ.map e)) (hF' : AEMeasurable (F ∘ e) μ) :
    entropyExt (μ.map e) F hF = entropyExt μ (F ∘ e) hF' := by
  unfold entropyExt
  rw [integrable_map_equiv e, integral_map_equiv, integral_map_equiv]
  rfl

theorem condRef_eq_of_mul {q U q' U' : Torus d → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ x, q x * Real.exp (-U x) = c * (q' x * Real.exp (-U' x))) :
    condRef q U = condRef q' U' := by
  have hZ : condZ q U = c * condZ q' U' := by
    unfold condZ
    simp_rw [h]
    rw [integral_const_mul]
  unfold condRef
  rw [hZ]
  congr 1
  funext X
  rw [h, mul_div_mul_left _ _ hc.ne']

/-! ### The one-site index -/

/-- The complement of `{i}ᶜ` is a singleton. -/
instance uniqueB {N : ℕ} (i : Fin N) : Unique {j // j ∉ ({i}ᶜ : Finset (Fin N))} where
  default := ⟨i, by simp⟩
  uniq j := Subtype.ext (by simpa using j.2)

/-- The hole coordinates as a one-particle configuration. -/
def eB {N : ℕ} (i : Fin N) :
    ({j // j ∉ ({i}ᶜ : Finset (Fin N))} → Torus d) ≃ᵐ Config d 1 :=
  (MeasurableEquiv.funUnique _ (Torus d)).trans (MeasurableEquiv.funUnique (Fin 1) (Torus d)).symm

theorem eB_apply {N : ℕ} (i : Fin N) (y : {j // j ∉ ({i}ᶜ : Finset (Fin N))} → Torus d)
    (k : Fin 1) : eB i y k = y ⟨i, by simp⟩ := rfl

theorem eB_symm_apply {N : ℕ} (i : Fin N) (Y : Config d 1)
    (j : {j // j ∉ ({i}ᶜ : Finset (Fin N))}) : (eB i).symm Y j = Y 0 := rfl

theorem measurePreserving_eB {N : ℕ} (i : Fin N) :
    MeasurePreserving (eB (d := d) i) (μι d {j // j ∉ ({i}ᶜ : Finset (Fin N))})
      (configHaar d 1) := by
  show MeasurePreserving ((MeasurableEquiv.funUnique _ (Torus d)).trans
    (MeasurableEquiv.funUnique (Fin 1) (Torus d)).symm) (Measure.pi fun _ => torusHaar d)
    (Measure.pi fun _ => torusHaar d)
  convert (measurePreserving_funUnique (torusHaar d) {j // j ∉ ({i}ᶜ : Finset (Fin N))}).trans
    (measurePreserving_funUnique (torusHaar d) (Fin 1)).symm

/-! ### The conditional law of a Gibbs measure at one site -/

theorem symm_eB_eq_update {N : ℕ} (i : Fin N) (xA : {j // j ∈ ({i}ᶜ : Finset (Fin N))} → Torus d)
    (Y : Config d 1) :
    (splitEquiv (X := fun _ : Fin N => Torus d) ({i}ᶜ : Finset (Fin N))).symm (xA, (eB i).symm Y) =
      Function.update
        ((splitEquiv (X := fun _ : Fin N => Torus d) ({i}ᶜ : Finset (Fin N))).symm
          (xA, fun _ => 0)) i (Y 0) := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    exact splitEquiv_symm_notMem _ xA _ ⟨j, by simp⟩
  · rw [Function.update_of_ne hj]
    have hjA : j ∈ ({i}ᶜ : Finset (Fin N)) := by simpa using hj
    rw [splitEquiv_symm_mem _ xA _ ⟨j, hjA⟩, splitEquiv_symm_mem _ xA _ ⟨j, hjA⟩]

theorem wt_GB_eB {N : ℕ} (G : Data d (Fin N)) (i : Fin N)
    (xA : {j // j ∈ ({i}ᶜ : Finset (Fin N))} → Torus d) (Y : Config d 1) :
    wt (GB G ({i}ᶜ) xA) ((eB i).symm Y) =
      G.q i (Y 0) * Real.exp (-(G.φ (Y 0) + ∑ a, G.v (Y 0 - xA a))) := by
  have hpe : peS (GB G ({i}ᶜ) xA).v (GB G ({i}ᶜ) xA).S ((eB i).symm Y) = 0 := by
    unfold peS
    have : ∀ a : {j // j ∉ ({i}ᶜ : Finset (Fin N))},
        (Finset.univ : Finset {j // j ∉ ({i}ᶜ : Finset (Fin N))}).erase a = ∅ := by
      intro a
      ext b
      simp [Subsingleton.elim b a]
    simp [GB]
  unfold wt
  rw [hpe]
  simp [GB, eB_symm_apply, mul_comm]
  rfl


theorem entropyExt_congr_measure {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : μ = ν) (F : Ω → ℝ≥0)
    (hF : AEMeasurable F μ) (hF' : AEMeasurable F ν) :
    entropyExt μ F hF = entropyExt ν F hF' := by
  subst h; rfl

theorem entropyExt_congr_fun {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {F F' : Ω → ℝ≥0} (h : F = F')
    (hF : AEMeasurable F μ) (hF' : AEMeasurable F' μ) :
    entropyExt μ F hF = entropyExt μ F' hF' := by
  subst h; rfl

theorem map_Qm_GB {N : ℕ} {G : Data d (Fin N)} {M : ℝ} (hG : G.Ok M) (i : Fin N)
    (xA : {j // j ∈ ({i}ᶜ : Finset (Fin N))} → Torus d) :
    (Qm (GB G ({i}ᶜ) xA)).map (eB i) =
      condRef (G.q i) (fun x => G.φ x + ∑ a, G.v (x - xA a)) := by
  have hB := GB_ok hG ({i}ᶜ) xA
  have hmp := measurePreserving_eB (d := d) i
  set U : Torus d → ℝ := fun x => G.φ x + ∑ a, G.v (x - xA a) with hU
  have hwt : ∀ y, wt (GB G ({i}ᶜ) xA) y =
      G.q i ((eB i y) 0) * Real.exp (-U ((eB i y) 0)) := by
    intro y
    rw [← wt_GB_eB, MeasurableEquiv.symm_apply_apply]
  have hZ : ZN (GB G ({i}ᶜ) xA) = condZ (G.q i) U := by
    unfold ZN condZ
    simp_rw [hwt]
    exact hmp.integral_comp (eB i).measurableEmbedding
      (fun Y : Config d 1 => G.q i (Y 0) * Real.exp (-U (Y 0)))
  have hZp : 0 < condZ (G.q i) U := hZ ▸ ZN_pos hB
  ext s hs
  rw [Measure.map_apply (eB i).measurable hs]
  unfold Qm condRef
  rw [Measure.smul_apply, smul_eq_mul, withDensity_wt_univ hB,
    withDensity_apply _ ((eB i).measurable hs), withDensity_apply _ hs]
  have h1 : ∫⁻ y in (eB i) ⁻¹' s, ENNReal.ofReal (wt (GB G ({i}ᶜ) xA) y)
      ∂μι d {j // j ∉ ({i}ᶜ : Finset (Fin N))} =
      ∫⁻ Y in s, ENNReal.ofReal (G.q i (Y 0) * Real.exp (-U (Y 0))) ∂configHaar d 1 := by
    simp_rw [hwt]
    exact hmp.setLIntegral_comp_preimage_emb (eB i).measurableEmbedding
      (fun Y : Config d 1 => ENNReal.ofReal (G.q i (Y 0) * Real.exp (-U (Y 0)))) s
  rw [h1, hZ]
  have h2 : ∀ Y : Config d 1, ENNReal.ofReal (G.q i (Y 0) * Real.exp (-U (Y 0)) / condZ (G.q i) U)
      = ENNReal.ofReal (G.q i (Y 0) * Real.exp (-U (Y 0))) * (ENNReal.ofReal (condZ (G.q i) U))⁻¹ :=
    fun Y => by rw [ENNReal.ofReal_div_of_pos hZp, div_eq_mul_inv]
  simp_rw [h2]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hZp).ne'), mul_comm]

theorem condLaw_ae {N : ℕ} {G : Data d (Fin N)} {M : ℝ} (hG : G.Ok M) (hS : G.S = Finset.univ)
    (i : Fin N) [IsProbabilityMeasure (Qm G)] :
    ∀ᵐ xA ∂(splitMeasure (X := fun _ : Fin N => Torus d) (Qm G) ({i}ᶜ)).fst,
      condLaw (X := fun _ : Fin N => Torus d) (Qm G) ({i}ᶜ) xA = Qm (GB G ({i}ᶜ) xA) := by
  have h := split_eq_compProd hG hS ({i}ᶜ)
  have := condKer_isMarkov hG ({i}ᶜ)
  filter_upwards [eq_condKernel_of_measure_eq_compProd (condKer G ({i}ᶜ)) h] with xA hx
  rw [← hx, condKer_eq_Qm hG]


/-- The hole potential `x ↦ φ(x) + Σ_a v(x - x_a)`. -/
noncomputable def holePot {N : ℕ} (G : Data d (Fin N)) (i : Fin N)
    (xA : {j // j ∈ ({i}ᶜ : Finset (Fin N))} → Torus d) (x : Torus d) : ℝ :=
  G.φ x + ∑ a, G.v (x - xA a)

/-- **One-site bookkeeping.** A uniform one-site LSI for the hole laws bounds the integrated
conditional entropies of a Gibbs measure by the block energy. -/
theorem site_bound {N : ℕ} {G : Data d (Fin N)} {M : ℝ} (hG : G.Ok M) (hS : G.S = Finset.univ)
    (P : Measure (Config d N)) [IsProbabilityMeasure P] (hP : P = Qm G)
    {u : Config d N → ℝ} (hu : IsSmoothTest u) (i : Fin N) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (xA : {j // j ∈ ({i}ᶜ : Finset (Fin N))} → Torus d)
      [IsProbabilityMeasure (condRef (G.q i) (holePot G i xA))]
      (f : Config d 1 → ℝ) (hf : IsSmoothTest f),
      entropyExt (condRef (G.q i) (holePot G i xA)) (fun X => (f X ^ 2).toNNReal)
          ((measurable_of_isSmoothTest hf).pow_const 2).real_toNNReal.aemeasurable ≤
        ENNReal.ofReal (C * ∫ X, ‖labeledGradient f hf X‖ ^ 2
          ∂condRef (G.q i) (holePot G i xA))) :
    ∫⁻ xA, condEnt (X := fun _ : Fin N => Torus d) P (fun X => (u X ^ 2).toNNReal)
        ((measurable_of_isSmoothTest hu).pow_const 2).real_toNNReal ({i}ᶜ) xA
        ∂(splitMeasure (X := fun _ : Fin N => Torus d) P ({i}ᶜ)).fst ≤
      ENNReal.ofReal (C * ∫ X, blk (labeledGradient u hu X) i ∂P) := by
  subst hP
  set A : Finset (Fin N) := {i}ᶜ with hA
  set e := splitEquiv (X := fun _ : Fin N => Torus d) A with he
  set g : Config d N → ℝ := fun X => blk (labeledGradient u hu X) i with hg
  have hgB := bm_blk_labeledGradient hu i
  have hg0 : ∀ X, 0 ≤ g X := fun X => blk_nonneg _ _
  have hgi : Integrable (g ∘ e.symm) (splitMeasure (X := fun _ : Fin N => Torus d) (Qm G) A) := by
    obtain ⟨Cg, hCg⟩ := hgB.2
    exact Integrable.of_bound (hgB.1.comp e.symm.measurable).aestronglyMeasurable Cg
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hCg _)
  -- pointwise bound on the conditional entropies
  have hpt : ∀ᵐ xA ∂(splitMeasure (X := fun _ : Fin N => Torus d) (Qm G) A).fst,
      condEnt (X := fun _ : Fin N => Torus d) (Qm G) (fun X => (u X ^ 2).toNNReal)
        ((measurable_of_isSmoothTest hu).pow_const 2).real_toNNReal A xA ≤
      ENNReal.ofReal (C * ∫ y, (g ∘ e.symm) (xA, y)
        ∂condLaw (X := fun _ : Fin N => Torus d) (Qm G) A xA) := by
    filter_upwards [condLaw_ae hG hS i] with xA hx
    have hB := GB_ok hG A xA
    have := Qm_isProb hB
    have hmap : (Qm (GB G A xA)).map (eB i) = condRef (G.q i) (holePot G i xA) :=
      map_Qm_GB hG i xA
    have : IsProbabilityMeasure ((Qm (GB G A xA)).map (eB i)) :=
      inferInstance
    have : IsProbabilityMeasure (condRef (G.q i) (holePot G i xA)) := by
      rw [← hmap]; infer_instance
    set X₀ : Config d N := e.symm (xA, fun _ => 0) with hX₀
    have hsl : ∀ Y : Config d 1, e.symm (xA, (eB i).symm Y) = Function.update X₀ i (Y 0) :=
      fun Y => symm_eB_eq_update i xA Y
    have hfs := isSmoothTest_slice hu X₀ i
    have hH := hC xA (slice u X₀ i) hfs
    -- entropy side
    have hE : condEnt (X := fun _ : Fin N => Torus d) (Qm G) (fun X => (u X ^ 2).toNNReal)
        ((measurable_of_isSmoothTest hu).pow_const 2).real_toNNReal A xA =
        entropyExt (condRef (G.q i) (holePot G i xA)) (fun X => (slice u X₀ i X ^ 2).toNNReal)
          ((measurable_of_isSmoothTest hfs).pow_const 2).real_toNNReal.aemeasurable := by
      unfold condEnt
      refine (entropyExt_congr_measure hx _ _
        (((measurable_of_isSmoothTest hu).pow_const 2).real_toNNReal.comp
          (e.symm.measurable.comp measurable_prodMk_left)).aemeasurable).trans ?_
      have hF : (fun y => (fun X => (u X ^ 2).toNNReal) (e.symm (xA, y))) =
          (fun Y => (slice u X₀ i Y ^ 2).toNNReal) ∘ (eB i) := by
        funext y
        simp only [Function.comp_apply, slice]
        rw [← hsl, MeasurableEquiv.symm_apply_apply]
      refine (entropyExt_congr_fun _ hF _
        (((measurable_of_isSmoothTest hfs).pow_const 2).real_toNNReal.comp
          (eB i).measurable).aemeasurable).trans ?_
      rw [← entropyExt_map_equiv (eB i) (Qm (GB G A xA)) _
        ((measurable_of_isSmoothTest hfs).pow_const 2).real_toNNReal.aemeasurable]
      exact entropyExt_congr_measure (by rw [hmap]) _ _ _
    -- energy side
    have hG2 : ∫ Y, ‖labeledGradient (slice u X₀ i) hfs Y‖ ^ 2
        ∂condRef (G.q i) (holePot G i xA) =
        ∫ y, (g ∘ e.symm) (xA, y) ∂condLaw (X := fun _ : Fin N => Torus d) (Qm G) A xA := by
      rw [hx, ← hmap, integral_map_equiv]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [Function.comp_apply, hg]
      rw [norm_sq_labeledGradient_slice hu X₀ i, ← hsl, MeasurableEquiv.symm_apply_apply]
    rw [hE]
    calc _ ≤ _ := hH
      _ = _ := by rw [hG2]
  -- integrate
  have hφi := hgi.integral_condKernel
  have hφ0 : ∀ xA, 0 ≤ C * ∫ y, (g ∘ e.symm) (xA, y)
      ∂condLaw (X := fun _ : Fin N => Torus d) (Qm G) A xA :=
    fun xA => mul_nonneg hC0 (integral_nonneg fun y => hg0 _)
  calc _ ≤ ∫⁻ xA, ENNReal.ofReal (C * ∫ y, (g ∘ e.symm) (xA, y)
        ∂condLaw (X := fun _ : Fin N => Torus d) (Qm G) A xA)
        ∂(splitMeasure (X := fun _ : Fin N => Torus d) (Qm G) A).fst := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (∫ xA, C * ∫ y, (g ∘ e.symm) (xA, y)
        ∂condLaw (X := fun _ : Fin N => Torus d) (Qm G) A xA
        ∂(splitMeasure (X := fun _ : Fin N => Torus d) (Qm G) A).fst) :=
      (ofReal_integral_eq_lintegral_ofReal (hφi.const_mul C)
        (Eventually.of_forall hφ0)).symm
    _ = _ := by
      rw [integral_const_mul]
      congr 2
      rw [Measure.integral_condKernel hgi, integral_map_equiv]
      simp only [Function.comp_apply, he, MeasurableEquiv.symm_apply_apply]


/-! ### From a uniform hole LSI to the core defective LSI -/

theorem abs_heatSmooth_le_of_bound {G : Torus d → ℝ} (hGi : Integrable G (torusHaar d)) {M : ℝ}
    (hM : ∀ x, |G x| ≤ M) {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (x : Torus d) :
    |heatSmooth G ε x| ≤ M := by
  rw [heatSmooth_of_pos G hε]
  have hi : Integrable (fun w => hk d ε (x - w) * G w) (torusHaar d) :=
    Completion.integrable_hk_sub_mul hGi hε x
  calc |∫ w, hk d ε (x - w) * G w ∂torusHaar d| ≤ ∫ w, |hk d ε (x - w) * G w| ∂torusHaar d :=
        abs_integral_le_integral_abs
    _ ≤ ∫ w, M * hk d ε (x - w) ∂torusHaar d := by
        refine integral_mono hi.abs ((integrable_hk_sub hε x).const_mul M) fun w => ?_
        rw [abs_mul, abs_of_pos (hk_pos hε _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hM w) (hk_pos hε _).le
    _ = M := by rw [integral_const_mul, integral_hk_sub hε x, mul_one]

theorem core_of_hole (d : ℕ) (hd : 2 ≤ d) (s a B qlo qhi : ℝ) (hs : 0 ≤ s)
    (hsd : s ≤ (d : ℝ) - 2) (ha : 0 < a) (hqlo : 0 < qlo) (p : ℕ)
    (hp : ((d : ℝ) - s) / 2 < p)
    (hhole : ∀ bm bp : ℝ, 0 < bm → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ι : Type} [Fintype ι] (γ : ι → ℝ≥0) (pin : ι → Torus d),
        (∑ l, (γ l : ℝ)) ≤ B → ∀ ε : ℝ≥0, 0 < (ε : ℝ) →
        ∀ b : Torus d → ℝ, Measurable b → (∀ z, bm ≤ b z ∧ b z ≤ bp) →
        ∀ [IsProbabilityMeasure (condRef b fun x => ∑ l, (γ l : ℝ) *
            kernel d s a hd hs (hsd.trans_lt (sub_lt_self (d : ℝ) two_pos)) ha ε (x - pin l))]
          (f : Config d 1 → ℝ) (hf : IsSmoothTest f),
          entropyExt (condRef b fun x => ∑ l, (γ l : ℝ) *
              kernel d s a hd hs (hsd.trans_lt (sub_lt_self (d : ℝ) two_pos)) ha ε (x - pin l))
              (fun X => (f X ^ 2).toNNReal)
              ((measurable_of_isSmoothTest hf).pow_const 2).real_toNNReal.aemeasurable ≤
            ENNReal.ofReal (C * ∫ X, ‖labeledGradient f hf X‖ ^ 2
              ∂condRef b fun x => ∑ l, (γ l : ℝ) *
                kernel d s a hd hs (hsd.trans_lt (sub_lt_self (d : ℝ) two_pos)) ha ε (x - pin l))) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 16 ∧ ∃ A : ℝ, 0 ≤ A ∧
      Completion.CoreDefectiveLSI d s a p B qlo qhi R A 0 := by
  have hsd' : s < d := hsd.trans_lt (sub_lt_self (d : ℝ) two_pos)
  have hd1 : 1 ≤ d := by omega
  obtain ⟨R, hR, hR16, ⟨Cat, hCat, hfact⟩, -⟩ :=
    Completion.common_completion d hd s a B qlo qhi hs hsd ha hqlo p hp
  set KR := PosSplit.longKernel d s a p R with hKR
  have hKRc : Continuous KR := Completion.continuous_longKernel hsd' p hR hd1
  have hKRi : Integrable KR (torusHaar d) := PosSplit.integrable_longKernel a hsd' p R
  obtain ⟨MR, hMR0, hMR⟩ := SmoothTransfer.exists_abs_le_of_continuous hKRc
  set B' := max B 0 with hB'
  have hB'0 : 0 ≤ B' := le_max_right _ _
  set Qlo := qlo * Real.exp (-2 * B' * MR) with hQlo
  set Qhi := max qhi qlo * Real.exp (2 * B' * MR) with hQhi
  have hQlo0 : 0 < Qlo := mul_pos hqlo (Real.exp_pos _)
  have hQloQhi : Qlo ≤ Qhi := by
    refine mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (hqlo.le.trans (le_max_right _ _))
    nlinarith [mul_nonneg hB'0 hMR0]
  set bm := Qlo * Real.exp (-(B' * MR)) with hbm
  set bp := Qhi * Real.exp (B' * MR) with hbp
  obtain ⟨Ch, hCh0, hCh⟩ := hhole bm bp (mul_pos hQlo0 (Real.exp_pos _))
  refine ⟨R, hR, hR16, Cat * Ch, mul_nonneg (by linarith) hCh0, ?_⟩
  intro N hN β hβ hβB ε hε hεR q hqm hqb hq1 r _ _ u hu
  have hεr : 0 < (ε : ℝ) := hε
  have hβB' : β ≤ B' := hβB.trans (le_max_left _ _)
  have hN0 : 0 < N := by omega
  have hlohi : qlo ≤ qhi := by
    obtain ⟨x, hx⟩ := (hqb ⟨0, hN0⟩).exists
    exact hx.1.trans hx.2
  -- the tilt and its bounds
  set K := heatSmooth KR ε with hK
  have hKc : Continuous K := Completion.continuous_heatSmooth hKRi hεr
  have hKM : ∀ x, |K x| ≤ MR := abs_heatSmooth_le_of_bound hKRi hMR hεr
  set q2 := SmoothTransfer.tiltRef K β q r with hq2
  have hq2m : ∀ i, Measurable (q2 i) := SmoothTransfer.measurable_tiltRef hKc β hqm r
  have hq2b : ∀ i, ∀ᵐ x ∂torusHaar d, Qlo ≤ q2 i x ∧ q2 i x ≤ Qhi := by
    intro i
    filter_upwards [SmoothTransfer.tiltRef_bounds hKc hKM hβ hqm hqlo.le hqb hq1 r i] with x hx
    refine ⟨le_trans ?_ hx.1, hx.2.trans ?_⟩
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hqlo.le
      nlinarith [mul_nonneg hB'0 hMR0]
    · refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        (hqlo.le.trans (le_max_right _ _))
      nlinarith [mul_nonneg hB'0 hMR0]
  have hq21 : ∀ i, ∫ x, q2 i x ∂torusHaar d = 1 := SmoothTransfer.integral_tiltRef hKc β hqm
    (fun i => (hqb i).mono fun _ hx => hqlo.le.trans hx.1) hq1 r
  -- the clamp
  set q3 : Fin N → Torus d → ℝ := fun i x => max Qlo (min (q2 i x) Qhi) with hq3
  have hq3m : ∀ i, Measurable (q3 i) := fun i =>
    measurable_const.max ((hq2m i).min measurable_const)
  have hq3b : ∀ i x, Qlo ≤ q3 i x ∧ q3 i x ≤ Qhi := fun i x =>
    ⟨le_max_left _ _, max_le hQloQhi (min_le_right _ _)⟩
  have hq3ae : ∀ i, q2 i =ᵐ[torusHaar d] q3 i := fun i => by
    filter_upwards [hq2b i] with x hx
    show q2 i x = max Qlo (min (q2 i x) Qhi)
    rw [min_eq_left hx.2, max_eq_right hx.1]
  have hq31 : ∀ i, ∫ x, q3 i x ∂torusHaar d = 1 := fun i => by
    rw [← integral_congr_ae (hq3ae i), hq21 i]
  -- the short kernel
  obtain ⟨hSm, hS0, hSe, hSi, -⟩ := PosSplit.shortKernel_regular d s a hd hs hsd' ha p hp hR ε
  set S := PosSplit.shortKernel d s a p R ε with hS
  set v : Torus d → ℝ := fun y => β / N * S y with hv
  have hb : 0 ≤ β / N := div_nonneg hβ (Nat.cast_nonneg _)
  have hvok : VOk v := ⟨measurable_const.mul hSm, fun y => mul_nonneg hb (hS0 y),
    fun y => by simp only [hv, hSe y], hSi.const_mul _⟩
  set G := pinData (k := N) (J := 0) v (fun l => l.elim0) (fun l => l.elim0) q3 with hG
  have hGok : G.Ok Qhi := pinData_ok hvok _ (fun l => l.elim0) _ q3 hq3m
    (fun i x => hQlo0.le.trans (hq3b i x).1) (fun i x => (hq3b i x).2) hq31
  have hPG : Completion.coreLaw d s a p R ε β q r = Qm G := by
    show ReplGap.repLaw S β q2 = Qm G
    rw [GlobalPI.repLaw_congr_ae _ _ hq3ae,
      CoreFact.repLaw_eq_pinnedLaw S hSm hS0 β hβ q3 hq3m
        (fun i x => hQlo0.le.trans (hq3b i x).1) Qhi (fun i x => (hq3b i x).2) hq31
        (fun l => l.elim0) (fun l => l.elim0)]
    exact pinnedLaw_eq_Qm hvok.ve _ _ q3
  -- the hole laws
  have hhole' : ∀ i : Fin N, ∀ (xA : {j // j ∈ ({i}ᶜ : Finset (Fin N))} → Torus d)
      [IsProbabilityMeasure (condRef (G.q i) (holePot G i xA))]
      (f : Config d 1 → ℝ) (hf : IsSmoothTest f),
      entropyExt (condRef (G.q i) (holePot G i xA)) (fun X => (f X ^ 2).toNNReal)
          ((measurable_of_isSmoothTest hf).pow_const 2).real_toNNReal.aemeasurable ≤
        ENNReal.ofReal (Ch * ∫ X, ‖labeledGradient f hf X‖ ^ 2
          ∂condRef (G.q i) (holePot G i xA)) := by
    intro i xA hinst f hf
    set γ : {j // j ∈ ({i}ᶜ : Finset (Fin N))} → ℝ≥0 := fun _ => (β / N).toNNReal with hγ
    have hγr : ∀ l, (γ l : ℝ) = β / N := fun l => Real.coe_toNNReal _ hb
    have hcard : (Fintype.card {j // j ∈ ({i}ᶜ : Finset (Fin N))} : ℝ) ≤ N := by
      exact_mod_cast (Fintype.card_subtype_le _).trans (Fintype.card_fin N).le
    have hsum : (∑ l, (γ l : ℝ)) ≤ B := by
      simp only [hγr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      calc (Fintype.card {j // j ∈ ({i}ᶜ : Finset (Fin N))} : ℝ) * (β / N) ≤ N * (β / N) := mul_le_mul_of_nonneg_right hcard hb
        _ = β := by field_simp
        _ ≤ B := hβB
    set w : Torus d → ℝ := fun x => ∑ a, β / N * K (x - xA a) with hw
    have hwb : ∀ x, |w x| ≤ B' * MR := by
      intro x
      calc |w x| ≤ ∑ a : {j // j ∈ ({i}ᶜ : Finset (Fin N))}, |β / N * K (x - xA a)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : {j // j ∈ ({i}ᶜ : Finset (Fin N))}, β / N * MR := Finset.sum_le_sum fun a _ => by
            rw [abs_mul, abs_of_nonneg hb]
            exact mul_le_mul_of_nonneg_left (hKM _) hb
        _ = (Fintype.card {j // j ∈ ({i}ᶜ : Finset (Fin N))} : ℝ) * (β / N) * MR := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
        _ ≤ N * (β / N) * MR := by
            gcongr
        _ = β * MR := by field_simp
        _ ≤ B' * MR := mul_le_mul_of_nonneg_right hβB' hMR0
    set bf : Torus d → ℝ := fun x => q3 i x * Real.exp (w x) with hbf
    have hbfm : Measurable bf := (hq3m i).mul (Finset.measurable_sum _ fun a _ =>
      measurable_const.mul (hKc.measurable.comp (measurable_id.sub_const _))).exp
    have hbfb : ∀ z, bm ≤ bf z ∧ bf z ≤ bp := by
      intro z
      have h1 := abs_le.1 (hwb z)
      constructor
      · exact mul_le_mul (hq3b i z).1 (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
          (hQlo0.le.trans (hq3b i z).1)
      · exact mul_le_mul (hq3b i z).2 (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
          (hQlo0.le.trans hQloQhi)
    set U' : Torus d → ℝ := fun x => ∑ l, (γ l : ℝ) *
      kernel d s a hd hs (hsd.trans_lt (sub_lt_self (d : ℝ) two_pos)) ha ε (x - xA l) with hU'
    set sc := Completion.splitConst d s a p R with hsc
    have heq : condRef (G.q i) (holePot G i xA) = condRef bf U' := by
      refine condRef_eq_of_mul (c := Real.exp (-((Fintype.card {j // j ∈ ({i}ᶜ : Finset (Fin N))} : ℝ) * (β / N) * sc)))
        (Real.exp_pos _) fun x => ?_
      have hsplit : ∀ y, S y = kernel d s a hd hs hsd' ha ε y - K y + sc := fun y => by
        rw [Completion.kernel_eq_split s a hd hs hsd' ha hp hR hεr y]; ring
      have hhp : holePot G i xA x = U' x - w x + (Fintype.card {j // j ∈ ({i}ᶜ : Finset (Fin N))} : ℝ) * (β / N) * sc := by
        simp only [holePot, hG, pinData, Finset.univ_eq_empty, Finset.sum_empty, zero_add, hU',
          hw, hγr, hv, hsplit]
        simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      show q3 i x * Real.exp (-holePot G i xA x) = _
      rw [hhp, hbf]
      simp only
      rw [show -(U' x - w x + (Fintype.card {j // j ∈ ({i}ᶜ : Finset (Fin N))} : ℝ) * (β / N) * sc) =
        -((Fintype.card {j // j ∈ ({i}ᶜ : Finset (Fin N))} : ℝ) * (β / N) * sc) + (w x + -U' x) by ring, Real.exp_add,
        Real.exp_add]
      ring
    have hinst' : IsProbabilityMeasure (condRef bf U') := by rw [← heq]; exact hinst
    have h := hCh γ xA hsum ε hεr bf hbfm hbfb f hf
    rw [@entropyExt_congr_measure _ _ _ _ hinst hinst' heq _ _
      ((measurable_of_isSmoothTest hf).pow_const 2).real_toNNReal.aemeasurable, heq]
    exact h
  -- assemble
  set P := Completion.coreLaw d s a p R ε β q r with hP
  set F : Config d N → ℝ≥0 := fun X => (u X ^ 2).toNNReal with hF
  have hFm : Measurable F := ((measurable_of_isSmoothTest hu).pow_const 2).real_toNNReal
  have hFi : Integrable (fun X => (F X : ℝ)) P := by
    obtain ⟨Cu, hCu⟩ := exists_bound_of_isSmoothTest hu
    refine Integrable.of_bound hFm.coe_nnreal_real.aestronglyMeasurable (Cu ^ 2)
      (Eventually.of_forall fun X => ?_)
    show ‖((u X ^ 2).toNNReal : ℝ)‖ ≤ Cu ^ 2
    rw [Real.coe_toNNReal _ (sq_nonneg _), Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := hCu X
    nlinarith [abs_nonneg (u X), sq_abs (u X)]
  have h1 := hfact N β hβ hβB ε hεR q hqm
    (fun i => (hqb i).mono fun _ hx => ⟨hqlo.le.trans hx.1, hx.2⟩) hq1 r F hFm hFi
  have hsite : ∀ i : Fin N, ∫⁻ xA, condEnt (X := fun _ : Fin N => Torus d) P F hFm ({i}ᶜ) xA
      ∂(splitMeasure (X := fun _ : Fin N => Torus d) P ({i}ᶜ)).fst ≤
      ENNReal.ofReal (Ch * ∫ X, blk (labeledGradient u hu X) i ∂P) := fun i =>
    site_bound hGok rfl P hPG hu i hCh0 (hhole' i)
  have hblk : ∀ i, 0 ≤ Ch * ∫ X, blk (labeledGradient u hu X) i ∂P := fun i =>
    mul_nonneg hCh0 (integral_nonneg fun X => blk_nonneg _ _)
  have hsum : ∑ i : Fin N, ENNReal.ofReal (Ch * ∫ X, blk (labeledGradient u hu X) i ∂P) =
      ENNReal.ofReal (Ch * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂P) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hblk i, ← Finset.mul_sum,
      ← integral_finsetSum _ fun i _ => (bm_blk_labeledGradient hu i).integrable]
    congr 2
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    exact (norm_sq_eq_sum_blk _).symm
  calc entropyExt P (fun X => (u X ^ 2).toNNReal)
        ((measurable_of_isSmoothTest hu).pow_const 2).real_toNNReal.aemeasurable
      ≤ ENNReal.ofReal Cat * ∑ i : Fin N, ∫⁻ xA,
          condEnt (X := fun _ : Fin N => Torus d) P F hFm ({i}ᶜ) xA
          ∂(splitMeasure (X := fun _ : Fin N => Torus d) P ({i}ᶜ)).fst := h1
    _ ≤ ENNReal.ofReal Cat * ENNReal.ofReal (Ch * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂P) := by
        rw [← hsum]
        gcongr with i
        exact hsite i
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by linarith), zero_mul, add_zero, mul_assoc]

end UniformLSI.Lib.Regular

end
