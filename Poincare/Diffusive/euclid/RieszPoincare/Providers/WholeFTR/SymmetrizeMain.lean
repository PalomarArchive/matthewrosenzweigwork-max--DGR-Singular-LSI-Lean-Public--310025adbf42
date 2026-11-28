import RieszPoincare.Providers.WholeFTR.Symmetrize

set_option autoImplicit false

/-!
# Proof of `SymmetrizedCutoffStmt` (`eq:bad#square-symmetrization`, L3341–L3343, L85)
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.WholeFTR

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeMain

variable {d N : ℕ}

theorem integrable_of_bdd_continuous {P : Measure (ParticleConfig d N)} [IsFiniteMeasure P]
    {h : ParticleConfig d N → ℝ} (hc : Continuous h) {C : ℝ} (hC : ∀ X, |h X| ≤ C) :
    Integrable h P :=
  Integrable.of_bound hc.aestronglyMeasurable C (ae_of_all _ fun X => by
    rw [Real.norm_eq_abs]; exact hC X)

theorem setIntegral_relabel_of {P : Measure (ParticleConfig d N)} (σ : Equiv.Perm (Fin N))
    (hmp : MeasurePreserving (relabelLIE σ).toMeasurableEquiv P P)
    {A : Set (ParticleConfig d N)} (hA : MeasurableSet A)
    (hAinv : ∀ X, relabel σ X ∈ A ↔ X ∈ A) (h : ParticleConfig d N → ℝ) :
    ∫ X in A, h (relabel σ X) ∂P = ∫ X in A, h X ∂P := by
  rw [← integral_indicator hA, ← integral_indicator hA]
  have e : A.indicator (fun X => h (relabel σ X)) = fun X => A.indicator h (relabel σ X) := by
    funext X
    by_cases hX : X ∈ A
    · rw [Set.indicator_of_mem hX, Set.indicator_of_mem ((hAinv X).2 hX)]
    · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem (fun h' => hX ((hAinv X).1 h'))]
  rw [e]
  have := hmp.integral_comp' (f := (relabelLIE σ).toMeasurableEquiv) (A.indicator h)
  simpa [relabelLIE_apply] using this

/-- The core construction for a fixed whole-space law. -/
theorem symmetrized_cutoff_core {s b β : ℝ} {V : OneParticle d → ℝ}
    [IsProbabilityMeasure (wholeLaw d N s b β V)] [SigmaFinite (ReferenceLaw V (fun _ => 1))]
    {v : ParticleConfig d N → ℝ} (hv : ContDiff ℝ ∞ v) {Bv Bg : ℝ} (hBv : ∀ X, |v X| ≤ Bv)
    (hBg : ∀ X, ‖gradient v X‖ ≤ Bg) (hv1 : ∫ X, v X ^ 2 ∂wholeLaw d N s b β V = 1)
    {A : Set (ParticleConfig d N)} (hA : MeasurableSet A)
    (hAinv : ∀ (σ : Equiv.Perm (Fin N)) (X : ParticleConfig d N), relabel σ X ∈ A ↔ X ∈ A)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ParticleConfig d N → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ SymmetricTest g ∧
      (∀ X, 0 ≤ g X) ∧ ∫ X, g X ^ 2 ∂wholeLaw d N s b β V = 1 ∧
      PhysicalEnergy (wholeLaw d N s b β V) g ≤ PhysicalEnergy (wholeLaw d N s b β V) v + δ ∧
      ∫ X in A, g X ^ 2 ∂wholeLaw d N s b β V ≤ ∫ X in A, v X ^ 2 ∂wholeLaw d N s b β V + δ := by
  set P := wholeLaw d N s b β V with hPdef
  set ε : ℝ := δ / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hεδ : ε < δ := by linarith
  set W := rootSq ε v with hWdef
  set gk : ℕ → ParticleConfig d N → ℝ := fun k => cutRoot ((k : ℝ) + 1) ε v with hgk
  have hmp : ∀ σ : Equiv.Perm (Fin N),
      MeasurePreserving (relabelLIE σ).toMeasurableEquiv P P :=
    fun σ => measurePreserving_relabel_wholeLaw σ
  have hBg0 : 0 ≤ Bg := (norm_nonneg _).trans (hBg 0)
  have hvc : Continuous v := hv.continuous
  -- basic bounds
  have hW2 : ∀ X, W X ^ 2 = ε + symSq v X := fun X => rootSq_sq hε.le v X
  have hWb : ∀ X, W X ^ 2 ≤ ε + Bv ^ 2 := fun X => by rw [hW2]; linarith [symSq_le hBv X]
  have hW0 : ∀ X, 0 ≤ W X := fun X => Real.sqrt_nonneg _
  set BW := Real.sqrt (ε + Bv ^ 2)
  have hWB : ∀ X, W X ≤ BW := fun X => Real.le_sqrt_of_sq_le (hWb X)
  have hgW : ∀ k X, gk k X ^ 2 ≤ W X ^ 2 := fun k X => by
    simp only [hgk, cutRoot, mul_pow]
    have h1 := cutoff_nonneg (d := d) (N := N) ((k : ℝ) + 1) X
    have h2 := cutoff_le_one (d := d) (N := N) ((k : ℝ) + 1) X
    have : cutoff ((k : ℝ) + 1) X ^ 2 ≤ 1 := by nlinarith
    have hw := sq_nonneg (rootSq ε v X)
    nlinarith
  have hgk0 : ∀ k X, 0 ≤ gk k X := fun k X =>
    mul_nonneg (cutoff_nonneg _ X) (Real.sqrt_nonneg _)
  have hgkc : ∀ k, ContDiff ℝ ∞ (gk k) := fun k => contDiff_cutRoot _ hε hv
  have hWc : ContDiff ℝ ∞ W := contDiff_rootSq hε hv
  -- gradient bounds
  have hWg : ∀ X, ‖gradient W X‖ ≤ Bg := by
    intro X
    have h := norm_gradient_rootSq_sq_le hε hv X
    have h2 : (nPerm N)⁻¹ * ∑ σ : Equiv.Perm (Fin N), ‖gradient v (relabel σ X)‖ ^ 2 ≤ Bg ^ 2 := by
      have := symSq_le (v := fun Y => ‖gradient v Y‖) (Bv := Bg)
        (fun Y => by rw [abs_of_nonneg (norm_nonneg _)]; exact hBg Y) X
      simpa [symSq] using this
    exact (sq_le_sq₀ (norm_nonneg _) hBg0).1 (h.trans h2)
  obtain ⟨Cc, hCc0, hCc⟩ := exists_norm_gradient_cutoff_le (d := d) (N := N)
  have hgkg : ∀ k X, ‖gradient (gk k) X‖ ≤ Bg + BW * Cc := fun k X => by
    have h := norm_gradient_cutRoot_le (R := (k : ℝ) + 1) hε hv X
    have h1 := hCc ((k : ℝ) + 1) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) X
    have h2 : W X * ‖gradient (cutoff ((k : ℝ) + 1)) X‖ ≤ BW * Cc :=
      mul_le_mul (hWB X) h1 (norm_nonneg _) (Real.sqrt_nonneg _)
    show ‖gradient (cutRoot ((k : ℝ) + 1) ε v) X‖ ≤ _
    linarith [hWg X]
  -- pointwise eventual equality with `W`
  have hev : ∀ X, ∀ᶠ k : ℕ in atTop, gk k =ᶠ[𝓝 X] W := by
    intro X
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖X‖] with k hk
    exact cutRoot_eventuallyEq (by positivity) ε v (by linarith)
  -- permutation averages
  have hint_relabel : ∀ (h : ParticleConfig d N → ℝ), Continuous h → ∀ C, (∀ X, |h X| ≤ C) →
      ∀ σ : Equiv.Perm (Fin N), Integrable (fun X => h (relabel σ X)) P := by
    intro h hc C hC σ
    refine integrable_of_bdd_continuous (hc.comp ?_) (fun X => hC _)
    rw [← coe_relabelLIE]; exact (relabelLIE σ).continuous
  have havg : ∀ (h : ParticleConfig d N → ℝ), Continuous h → ∀ C, (∀ X, |h X| ≤ C) →
      ∀ B : Set (ParticleConfig d N), MeasurableSet B →
      (∀ (σ : Equiv.Perm (Fin N)) X, relabel σ X ∈ B ↔ X ∈ B) →
      ∫ X in B, (nPerm N)⁻¹ * ∑ σ : Equiv.Perm (Fin N), h (relabel σ X) ∂P = ∫ X in B, h X ∂P := by
    intro h hc C hC B hB hBinv
    rw [integral_const_mul, integral_finsetSum _ fun σ _ => (hint_relabel h hc C hC σ).restrict]
    simp_rw [setIntegral_relabel_of _ (hmp _) hB (hBinv _) h]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    unfold nPerm
    rw [inv_mul_cancel₀ (by exact_mod_cast Fintype.card_pos.ne'), one_mul]
  have hv2b : ∀ X, |v X ^ 2| ≤ Bv ^ 2 := fun X => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (neg_le_of_abs_le (hBv X)) (le_of_abs_le (hBv X))
  have hsymSq_set : ∀ B : Set (ParticleConfig d N), MeasurableSet B →
      (∀ (σ : Equiv.Perm (Fin N)) X, relabel σ X ∈ B ↔ X ∈ B) →
      ∫ X in B, symSq v X ∂P = ∫ X in B, v X ^ 2 ∂P := fun B hB hBinv =>
    havg (fun X => v X ^ 2) (hvc.pow 2) _ hv2b B hB hBinv
  have hsymSq_int : Integrable (symSq v) P :=
    integrable_of_bdd_continuous (contDiff_symSq hv).continuous (C := Bv ^ 2) fun X => by
      rw [abs_of_nonneg (symSq_nonneg v X)]; exact symSq_le hBv X
  have hW2int : ∀ B : Set (ParticleConfig d N), MeasurableSet B →
      (∀ (σ : Equiv.Perm (Fin N)) X, relabel σ X ∈ B ↔ X ∈ B) →
      ∫ X in B, W X ^ 2 ∂P = ε * P.real B + ∫ X in B, v X ^ 2 ∂P := by
    intro B hB hBinv
    simp_rw [hW2]
    rw [integral_add (integrable_const _) hsymSq_int.restrict, setIntegral_const, smul_eq_mul,
      hsymSq_set B hB hBinv, mul_comm]
  have hWtot : ∫ X, W X ^ 2 ∂P = ε + 1 := by
    have h := hW2int Set.univ MeasurableSet.univ (fun _ _ => Iff.rfl)
    simp only [Measure.restrict_univ, probReal_univ, mul_one] at h
    rw [h, hv1]
  -- `ℰ(W) ≤ ℰ(v)`
  have hEW : PhysicalEnergy P W ≤ PhysicalEnergy P v := by
    unfold PhysicalEnergy EuclideanGradient
    have hgv : Continuous fun X => ‖gradient v X‖ ^ 2 :=
      (continuous_gradient_of_contDiff hv).norm.pow 2
    have hgvb : ∀ X, |‖gradient v X‖ ^ 2| ≤ Bg ^ 2 := fun X => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hBg X) 2
    have h := havg (fun X => ‖gradient v X‖ ^ 2) hgv _ hgvb Set.univ MeasurableSet.univ
      (fun _ _ => Iff.rfl)
    simp only [Measure.restrict_univ] at h
    rw [← h]
    refine integral_mono ?_ ?_ fun X => norm_gradient_rootSq_sq_le hε hv X
    · refine integrable_of_bdd_continuous ((continuous_gradient_of_contDiff hWc).norm.pow 2)
        (C := Bg ^ 2) fun X => ?_
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hWg X) 2
    · exact (integrable_finsetSum _ fun σ _ => hint_relabel _ hgv _ hgvb σ).const_mul _
  -- dominated convergence for the mass and the energy
  have hZ : Tendsto (fun k => ∫ X, gk k X ^ 2 ∂P) atTop (𝓝 (ε + 1)) := by
    rw [← hWtot]
    refine tendsto_integral_of_dominated_convergence (fun _ => ε + Bv ^ 2)
      (fun k => ((hgkc k).continuous.pow 2).aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ fun X => ?_) (ae_of_all _ fun X => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (hgW k X).trans (hWb X)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev X] with k hk
      rw [hk.eq_of_nhds]
  have hE : Tendsto (fun k => PhysicalEnergy P (gk k)) atTop (𝓝 (PhysicalEnergy P W)) := by
    unfold PhysicalEnergy EuclideanGradient
    refine tendsto_integral_of_dominated_convergence (fun _ => (Bg + BW * Cc) ^ 2)
      (fun k => ((continuous_gradient_of_contDiff (hgkc k)).norm.pow 2).aestronglyMeasurable)
      (integrable_const _) (fun k => ae_of_all _ fun X => ?_) (ae_of_all _ fun X => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hgkg k X) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev X] with k hk
      simp only [gradient, hk.fderiv_eq]
  -- the set integral
  set x := ∫ X in A, v X ^ 2 ∂P
  have hx0 : 0 ≤ x := setIntegral_nonneg_of_ae_restrict (ae_of_all _ fun X => sq_nonneg _)
  have hAk : ∀ k, ∫ X in A, gk k X ^ 2 ∂P ≤ x + ε := by
    intro k
    have hWA := hW2int A hA hAinv
    have hPA : P.real A ≤ 1 := measureReal_le_one
    have h1 : ∫ X in A, gk k X ^ 2 ∂P ≤ ∫ X in A, W X ^ 2 ∂P := by
      refine setIntegral_mono ?_ ?_ (hgW k)
      · exact (integrable_of_bdd_continuous ((hgkc k).continuous.pow 2) (C := ε + Bv ^ 2)
          fun X => by rw [abs_of_nonneg (sq_nonneg _)]; exact (hgW k X).trans (hWb X)).restrict
      · exact (integrable_of_bdd_continuous (hWc.continuous.pow 2) (C := ε + Bv ^ 2)
          fun X => by rw [abs_of_nonneg (sq_nonneg _)]; exact hWb X).restrict
    rw [hWA] at h1
    nlinarith
  -- choice of the cutoff radius
  have hpos : (0 : ℝ) < ε + 1 := by linarith
  have h1 := hZ.eventually (lt_mem_nhds (show (0 : ℝ) < ε + 1 from hpos))
  have h2 : ∀ᶠ k in atTop, PhysicalEnergy P (gk k) / ∫ X, gk k X ^ 2 ∂P <
      PhysicalEnergy P v + δ := by
    have hlim := hE.div hZ hpos.ne'
    refine hlim.eventually (gt_mem_nhds ?_)
    have hEW0 : 0 ≤ PhysicalEnergy P W := integral_nonneg fun X => sq_nonneg _
    rw [div_lt_iff₀ hpos]
    nlinarith
  have h3 : ∀ᶠ k in atTop, (x + ε) / ∫ X, gk k X ^ 2 ∂P < x + δ := by
    have hlim := (tendsto_const_nhds (x := x + ε)).div hZ hpos.ne'
    refine hlim.eventually (gt_mem_nhds ?_)
    rw [div_lt_iff₀ hpos]
    nlinarith
  obtain ⟨k, hk1, hk2, hk3⟩ := (h1.and (h2.and h3)).exists
  set Z := ∫ X, gk k X ^ 2 ∂P
  set a := (Real.sqrt Z)⁻¹
  have hZ0 : 0 < Z := hk1
  have ha2 : a ^ 2 = Z⁻¹ := by rw [inv_pow, Real.sq_sqrt hZ0.le]
  have ha0 : 0 ≤ a := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hgfun : affineTest (gk k) a 0 = fun X => a * gk k X := by
    funext X; simp [affineTest]
  refine ⟨affineTest (gk k) a 0, contDiff_affineTest (hgkc k) a 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgfun]
    exact (hasCompactSupport_cutRoot (by positivity) ε v).comp_left
      (g := fun t : ℝ => a * t) (by simp)
  · intro σ X
    show a * (cutRoot ((k : ℝ) + 1) ε v (relabel σ X) - 0) =
      a * (cutRoot ((k : ℝ) + 1) ε v X - 0)
    simp only [cutRoot, cutoff_relabel, rootSq_relabel]
  · intro X; rw [hgfun]; exact mul_nonneg ha0 (hgk0 k X)
  · rw [hgfun]
    simp_rw [mul_pow]
    rw [integral_const_mul, ha2, inv_mul_cancel₀ hZ0.ne']
  · rw [physicalEnergy_affineTest P (hgkc k), ha2, ← div_eq_inv_mul]
    exact hk2.le
  · rw [hgfun]
    simp_rw [mul_pow]
    rw [integral_const_mul, ha2]
    calc Z⁻¹ * ∫ X in A, gk k X ^ 2 ∂P ≤ Z⁻¹ * (x + ε) :=
          mul_le_mul_of_nonneg_left (hAk k) (inv_nonneg.2 hZ0.le)
      _ = (x + ε) / Z := by rw [div_eq_inv_mul]
      _ ≤ x + δ := hk3.le

/-- **`SymmetrizedCutoffStmt`** (`eq:bad#square-symmetrization`, L3341–L3343, L85). -/
theorem symmetrizedCutoff : SymmetrizedCutoffStmt := by
  intro d s b lam Lam C₀ hP N hN β hβ V hV hV0 f hf hfc a c hv1 A hA hAinv δ hδ
  obtain ⟨hd, hs1, hs2, hb, hlam, hLam, hC₀⟩ := hP
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hd0 : 0 < d := by omega
  have hint := integrable_exp_neg_of_class hlam hLam hC₀ hV hV0
  have hprob := Norm.gibbsLaw_isProbability (N := N) hd0 hs0
    (by positivity : (0 : ℝ) ≤ s * b * β) V hint
  have : IsProbabilityMeasure (wholeLaw d N s b β V) := hprob.1
  have : IsProbabilityMeasure (ReferenceLaw V (fun _ => 1)) := hprob.2.2.2.1
  obtain ⟨C, hC⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have hgc : HasCompactSupport (gradient f) := by
    have h := (hfc.fderiv (𝕜 := ℝ))
    exact h.comp_left (g := (InnerProductSpace.toDual ℝ (ParticleConfig d N)).symm) (by simp)
  obtain ⟨Cg, hCg⟩ := (continuous_gradient_of_contDiff hf).bounded_above_of_compact_support hgc
  refine symmetrized_cutoff_core (contDiff_affineTest hf a c) (Bv := |a| * (C + |c|))
    (Bg := |a| * Cg) (fun X => ?_) (fun X => ?_) hv1 hA hAinv hδ
  · rw [affineTest, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
    have := hC X
    rw [Real.norm_eq_abs] at this
    calc |f X - c| ≤ |f X| + |c| := abs_sub _ _
      _ ≤ C + |c| := by linarith
  · rw [gradient_affineTest hf, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hCg X) (abs_nonneg a)

end RieszPoincare.Providers.WholeFTR
