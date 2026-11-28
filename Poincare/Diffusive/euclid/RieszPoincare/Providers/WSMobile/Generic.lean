import RieszPoincare.Providers.WSMobile.Basic
import RieszPoincare.Providers.EuclidMobile.AssemblyParts

/-!
# Cube step, term bound and tag bound for an abstract slot law (E-45)

INTERNAL PROVIDER STATEMENTS (conditional helpers with distinct names; their `GenSlot`
hypothesis is discharged by `wsSlot` at the single use in `Cell.lean`).


* `cube_step_gen` from `cube_step` in `RieszPoincare/Providers/EuclidMobile/Steps.lean`
  (sha256 `eb030325cd019464d7432f14278da279a63f2869713ee6df960f6f74bf5160dd`);
* `term_bound_gen`, `tag_bound_gen` from `term_bound`, `tag_bound` in
  `RieszPoincare/Providers/EuclidMobile/AssemblyParts.lean`
  (sha256 `8b3140a1560571f774aa18460e50d5316bf95b8707a39df2519762f30b329296`).
Both files are identical in `frozen/euclid`.  Substitutions: `cubeLaw d N s b β q ↦` an abstract
`P`; `tagLaw d N s b β q i ↦ ν i`; `SlotStmt` and its premises (`hd hN hs hb hβ hq0 hq1 hqm hΩ`)
`↦` `hS : GenSlot P ν` (slot identity `hS.2.2`, `tagLaw_update ↦ hS.1`,
`measurable_setLIntegral_tagLaw ↦ GenSlot.measurable_setLIntegral` from `hS.2.1`).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Metric
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.WSMobile

open RieszPoincare.Providers.EuclidBulkCore (cfgOf labelGradSq continuous_cfgOf)
open RieszPoincare.Providers.EuclidMobile (supCube blkSet ofReal_sq_sub_le measurableSet_blkSet
  blkSet_congr mem_blkSet_iff)

variable {d N : ℕ} {P : Measure (Fin N → OneParticle d)}
  {ν : Fin N → (Fin N → OneParticle d) → Measure (OneParticle d)}

lemma GenSlot.measurable_setLIntegral (hS : GenSlot P ν) (i : Fin N) {Q : Set (OneParticle d)}
    (hQ : MeasurableSet Q) {φ : (Fin N → OneParticle d) × OneParticle d → ℝ≥0∞}
    (hφ : Measurable φ) : Measurable fun X => ∫⁻ z in Q, φ (X, z) ∂ν i X := by
  have h := hS.2.1 i _ (hφ.indicator (measurable_snd hQ))
  convert h using 1
  funext X
  rw [← lintegral_indicator hQ]
  rfl

/-- **Cube step** (L2493–L2495) for an abstract slot law. -/
lemma cube_step_gen (hS : GenSlot P ν) (i : Fin N)
    {f mean : (Fin N → OneParticle d) → ℝ} (hf : Measurable f) (hmean : Measurable mean)
    (hmi : ∀ X y, mean (Function.update X i y) = mean X)
    {Q : Set (OneParticle d)} (hQ : MeasurableSet Q)
    {R : (Fin N → OneParticle d) → ℝ≥0∞} (hR : Measurable R)
    (hRi : ∀ X y, R (Function.update X i y) = R X)
    {Cq : ℝ≥0∞} (hCq : ∀ X, ν i X Q ≤ Cq) :
    ∫⁻ X, R X * Q.indicator 1 (X i) *
        ∫⁻ z in Q, ENNReal.ofReal ((f X - f (Function.update X i z)) ^ 2) ∂ν i X ∂P ≤
      4 * Cq * ∫⁻ X, R X * Q.indicator 1 (X i) * ENNReal.ofReal ((f X - mean X) ^ 2) ∂P := by
  set g : (Fin N → OneParticle d) → ℝ≥0∞ := fun X => ENNReal.ofReal ((f X - mean X) ^ 2) with hg
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp ((hf.sub hmean).pow_const 2)
  have hupd : Measurable fun p : (Fin N → OneParticle d) × OneParticle d =>
      Function.update p.1 i p.2 := measurable_update'
  set T : (Fin N → OneParticle d) → ℝ≥0∞ :=
    fun X => ∫⁻ z in Q, g (Function.update X i z) ∂ν i X with hT
  set V : (Fin N → OneParticle d) → ℝ≥0∞ := fun X => ν i X Q with hV
  have hTm : Measurable T := hS.measurable_setLIntegral i hQ (hgm.comp hupd)
  have hVm : Measurable V := by
    have h := hS.measurable_setLIntegral i hQ (φ := fun _ => (1 : ℝ≥0∞)) measurable_const
    convert h using 1
    funext X
    simp [hV]
  have hTi : ∀ X y, T (Function.update X i y) = T X := by
    intro X y; simp only [hT, hS.1, Function.update_idem]
  have hVi : ∀ X y, V (Function.update X i y) = V X := by
    intro X y; simp only [hV, hS.1]
  have hind : Measurable fun X : Fin N → OneParticle d =>
      Q.indicator (1 : OneParticle d → ℝ≥0∞) (X i) :=
    (measurable_one.indicator hQ).comp (measurable_pi_apply i)
  have hpt : ∀ X, ∫⁻ z in Q, ENNReal.ofReal ((f X - f (Function.update X i z)) ^ 2) ∂ν i X ≤
      2 * V X * g X + 2 * T X := by
    intro X
    calc _ ≤ ∫⁻ z in Q, (2 * g X + 2 * g (Function.update X i z)) ∂ν i X :=
          lintegral_mono fun z => by
            have := ofReal_sq_sub_le (f X) (f (Function.update X i z)) (mean X)
            simp only [hg, hmi]
            exact this
      _ = 2 * V X * g X + 2 * T X := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ (by norm_num)]
          simp only [hV, hT]
          ring
  have hI1 : ∀ X, ∫⁻ x, Q.indicator (1 : OneParticle d → ℝ≥0∞) x ∂ν i X = V X :=
    fun X => lintegral_indicator_one hQ
  have hI2 : ∀ X, ∫⁻ x, Q.indicator (1 : OneParticle d → ℝ≥0∞) x * g (Function.update X i x)
      ∂ν i X = T X := by
    intro X
    simp only [hT]
    rw [← lintegral_indicator hQ]
    congr 1
    funext x
    by_cases hx : x ∈ Q <;> simp [hx]
  have h1 := hS.2.2 i (fun X => R X * T X) (fun X => Q.indicator 1 (X i)) (hR.mul hTm) hind
    (fun X y => by simp only [hRi, hTi])
  have h2 := hS.2.2 i (fun X => R X * V X) (fun X => Q.indicator 1 (X i) * g X) (hR.mul hVm)
    (hind.mul hgm) (fun X y => by simp only [hRi, hVi])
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
          f (Function.update X i z)) ^ 2) ∂ν i X ∂P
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

/-- **Term bound** (L2493–L2497): `cube_step_gen` followed by a block Poincaré inequality. -/
lemma term_bound_gen (hS : GenSlot P ν) {F : ParticleConfig d N → ℝ} (hFc : Continuous F)
    (i : Fin N) {S : Finset (Fin N)} (hiS : i ∈ S) (c : OneParticle d) (ρ : ℝ)
    {A : Set (Fin N → OneParticle d)} (hAm : MeasurableSet A)
    (hAc : ∀ X Y : Fin N → OneParticle d, (∀ k ∉ S, X k = Y k) → (X ∈ A ↔ Y ∈ A))
    {mean : (Fin N → OneParticle d) → ℝ} (hmm : Measurable mean)
    (hmS : ∀ X Y : Fin N → OneParticle d, (∀ k ∉ S, X k = Y k) → mean X = mean Y) {Kb : ℝ}
    (hineq : ∫⁻ X, (A ∩ blkSet S c ρ).indicator
        (fun X => ENNReal.ofReal ((F (cfgOf X) - mean X) ^ 2)) X ∂P ≤
      ENNReal.ofReal (Kb * ρ ^ 2) * ∫⁻ X, (A ∩ blkSet S c ρ).indicator
        (fun X => ENNReal.ofReal (∑ k ∈ S, labelGradSq F k (cfgOf X))) X ∂P)
    {Cq : ℝ≥0∞} (hCq : ∀ X, ν i X (supCube c ρ) ≤ Cq) :
    ∫⁻ X, (A ∩ blkSet S c ρ).indicator 1 X *
        ∫⁻ z in supCube c ρ, ENNReal.ofReal ((F (cfgOf X) - F (cfgOf (Function.update X i z))) ^ 2)
          ∂ν i X ∂P ≤
      4 * Cq * (ENNReal.ofReal (Kb * ρ ^ 2) * ∫⁻ X, (A ∩ blkSet S c ρ).indicator
        (fun X => ENNReal.ofReal (∑ k ∈ S, labelGradSq F k (cfgOf X))) X ∂P) := by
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
  have hcs := cube_step_gen hS i hFm hmm hmi
    (RieszPoincare.Providers.EuclidMobile.measurableSet_supCube c ρ) hRm hRi hCq
  have hEvg : ∀ X, R X * Q.indicator 1 (X i) * ENNReal.ofReal ((F (cfgOf X) - mean X) ^ 2) =
      (A ∩ blkSet S c ρ).indicator (fun X => ENNReal.ofReal ((F (cfgOf X) - mean X) ^ 2)) X := by
    intro X
    rw [← hEvR]
    by_cases hX : X ∈ A ∩ blkSet S c ρ
    · rw [Set.indicator_of_mem hX, Set.indicator_of_mem hX, Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem hX, zero_mul]
  calc ∫⁻ X, (A ∩ blkSet S c ρ).indicator 1 X *
        ∫⁻ z in Q, ENNReal.ofReal ((F (cfgOf X) - F (cfgOf (Function.update X i z))) ^ 2)
          ∂ν i X ∂P
      = ∫⁻ X, R X * Q.indicator 1 (X i) *
        ∫⁻ z in Q, ENNReal.ofReal ((F (cfgOf X) - F (cfgOf (Function.update X i z))) ^ 2)
          ∂ν i X ∂P := by simp_rw [hEvR]
    _ ≤ 4 * Cq * ∫⁻ X, R X * Q.indicator 1 (X i) * ENNReal.ofReal ((F (cfgOf X) - mean X) ^ 2)
          ∂P := hcs
    _ = 4 * Cq * ∫⁻ X, (A ∩ blkSet S c ρ).indicator
          (fun X => ENNReal.ofReal ((F (cfgOf X) - mean X) ^ 2)) X ∂P := by
        rw [lintegral_congr hEvg]
    _ ≤ _ := by gcongr

/-- **One tag** (L2491–L2493): lower-integral grid term, slot disintegration of the first cell
variable, and the covering by the selected `(j, S)`. -/
lemma tag_bound_gen (hS : GenSlot P ν) {F : ParticleConfig d N → ℝ} (hFc : Continuous F)
    (i : Fin N) {E0 : Set (Fin N → OneParticle d)} (hE0m : MeasurableSet E0)
    (hE0i : ∀ X y, Function.update X i y ∈ E0 ↔ X ∈ E0)
    {C C' : Set (OneParticle d)} (hCm : MeasurableSet C) (hC'm : MeasurableSet C')
    (cp : ℝ≥0∞) (J : Finset ℕ) (fam : Finset (Finset (Fin N)))
    (Ev : ℕ → Finset (Fin N) → Set (Fin N → OneParticle d))
    (hEvm : ∀ j S, MeasurableSet (Ev j S)) (Qs : ℕ → Set (OneParticle d))
    (hQm : ∀ j, MeasurableSet (Qs j)) (hC'Q : ∀ j, C' ⊆ Qs j)
    (hcover : ∀ X ∈ E0, X i ∈ C → ∃ j ∈ J, ∃ S ∈ fam, X ∈ Ev j S) :
    ∫⁻ X, E0.indicator (fun X => cp * ∫⁻ x in C, ∫⁻ z in C',
        ENNReal.ofReal ((F (cfgOf (Function.update X i x)) - F (cfgOf (Function.update X i z))) ^ 2)
        ∂ν i X ∂ν i X) X ∂P ≤
      ∑ j ∈ J, ∑ S ∈ fam, cp * ∫⁻ X, (Ev j S).indicator 1 X *
        ∫⁻ z in Qs j, ENNReal.ofReal ((F (cfgOf X) - F (cfgOf (Function.update X i z))) ^ 2)
          ∂ν i X ∂P := by
  have hFm : Measurable fun X : Fin N → OneParticle d => F (cfgOf X) :=
    (hFc.comp continuous_cfgOf).measurable
  have hupd : Measurable fun p : (Fin N → OneParticle d) × OneParticle d =>
      Function.update p.1 i p.2 := measurable_update'
  have hφ : Measurable fun p : (Fin N → OneParticle d) × OneParticle d =>
      ENNReal.ofReal ((F (cfgOf p.1) - F (cfgOf (Function.update p.1 i p.2))) ^ 2) :=
    ENNReal.measurable_ofReal.comp (((hFm.comp measurable_fst).sub (hFm.comp hupd)).pow_const 2)
  set TQ : ℕ → (Fin N → OneParticle d) → ℝ≥0∞ := fun j X =>
    ∫⁻ z in Qs j, ENNReal.ofReal ((F (cfgOf X) - F (cfgOf (Function.update X i z))) ^ 2)
      ∂ν i X with hTQ
  have hTQm : ∀ j, Measurable (TQ j) := fun j => hS.measurable_setLIntegral i (hQm j) hφ
  set Ind : (Fin N → OneParticle d) → ℝ≥0∞ := E0.indicator 1 with hInd
  have hIndm : Measurable Ind := measurable_one.indicator hE0m
  have hIndi : ∀ X y, Ind (Function.update X i y) = Ind X := by
    classical
    intro X y
    simp only [hInd, Set.indicator_apply, hE0i, Pi.one_apply]
  set Tc : (Fin N → OneParticle d) → ℝ≥0∞ := fun X =>
    ∫⁻ z in C', ENNReal.ofReal ((F (cfgOf X) - F (cfgOf (Function.update X i z))) ^ 2)
      ∂ν i X with hTc
  have hTcm : Measurable Tc := hS.measurable_setLIntegral i hC'm hφ
  set G : (Fin N → OneParticle d) → ℝ≥0∞ := fun X => C.indicator 1 (X i) * Tc X with hG
  have hGm : Measurable G :=
    ((measurable_one.indicator hCm).comp (measurable_pi_apply i)).mul hTcm
  have hGx : ∀ X, ∫⁻ x, G (Function.update X i x) ∂ν i X =
      ∫⁻ x in C, ∫⁻ z in C', ENNReal.ofReal ((F (cfgOf (Function.update X i x)) -
        F (cfgOf (Function.update X i z))) ^ 2) ∂ν i X ∂ν i X := by
    intro X
    rw [← lintegral_indicator hCm]
    congr 1
    funext x
    simp only [hG, hTc, Function.update_self, hS.1, Function.update_idem]
    by_cases hx : x ∈ C <;> simp [hx]
  have hA : ∀ X, E0.indicator (fun X => cp * ∫⁻ x in C, ∫⁻ z in C',
      ENNReal.ofReal ((F (cfgOf (Function.update X i x)) - F (cfgOf (Function.update X i z))) ^ 2)
      ∂ν i X ∂ν i X) X ≤ cp * (Ind X * ∫⁻ x, G (Function.update X i x) ∂ν i X) := by
    intro X
    rw [hGx]
    by_cases hX : X ∈ E0
    · rw [Set.indicator_of_mem hX, hInd, Set.indicator_of_mem hX, Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem hX]; exact zero_le
  have hsel : ∀ X, Ind X * G X ≤ ∑ j ∈ J, ∑ S ∈ fam, (Ev j S).indicator 1 X * TQ j X := by
    intro X
    by_cases hX : X ∈ E0
    · by_cases hXi : X i ∈ C
      · obtain ⟨j, hj, S, hS', hXS⟩ := hcover X hX hXi
        have h1 : Ind X * G X ≤ (Ev j S).indicator 1 X * TQ j X := by
          rw [hInd, Set.indicator_of_mem hX, Set.indicator_of_mem hXS]
          simp only [hG, Set.indicator_of_mem hXi, Pi.one_apply, one_mul, hTc, hTQ]
          exact lintegral_mono_set (hC'Q j)
        refine h1.trans ?_
        refine (Finset.single_le_sum (f := fun S => (Ev j S).indicator 1 X * TQ j X)
          (fun _ _ => zero_le) hS').trans ?_
        exact Finset.single_le_sum (f := fun j => ∑ S ∈ fam, (Ev j S).indicator 1 X * TQ j X)
          (fun _ _ => zero_le) hj
      · simp [hG, Set.indicator_of_notMem hXi]
    · simp [hInd, Set.indicator_of_notMem hX]
  have hslot := hS.2.2 i Ind G hIndm hGm hIndi
  calc _ ≤ ∫⁻ X, cp * (Ind X * ∫⁻ x, G (Function.update X i x) ∂ν i X) ∂P :=
        lintegral_mono hA
    _ = cp * ∫⁻ X, Ind X * G X ∂P := by
        have hm : Measurable fun X => Ind X * ∫⁻ x, G (Function.update X i x) ∂ν i X :=
          hIndm.mul (hS.2.1 i (fun p => G (Function.update p.1 i p.2)) (hGm.comp hupd))
        rw [lintegral_const_mul cp hm, hslot]
    _ ≤ cp * ∫⁻ X, ∑ j ∈ J, ∑ S ∈ fam, (Ev j S).indicator 1 X * TQ j X ∂P := by
        gcongr with X; exact hsel X
    _ = ∑ j ∈ J, ∑ S ∈ fam, cp * ∫⁻ X, (Ev j S).indicator 1 X * TQ j X ∂P := by
        rw [lintegral_finsetSum, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_finsetSum, Finset.mul_sum]
          intro S _
          exact (measurable_one.indicator (hEvm j S)).mul (hTQm j)
        · intro j _
          exact Finset.measurable_sum _ fun S _ => (measurable_one.indicator (hEvm j S)).mul (hTQm j)

end RieszPoincare.Providers.WSMobile
