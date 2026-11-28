import RieszPoincare.Providers.WholeMicroLevel.FibreFacts

set_option autoImplicit false

/-!
# The per-width conditional estimate (`sec:Rlocal#micro-exclusion`, L3262–L3307)

INTERNAL PROVIDER STATEMENT (no frozen counterpart; helper with a distinct name).

`perWidth_le`: at a fixed tile `τ` (level `i`, centre `c`) and width `w`, with the cube
`J_w = closedCube c (w/2)`:
`E_P[1_{permitted} 1_{A_τ} f²] ≤ E_P[1_{permitted} (2 C w² ∑_{k ∈ J_w} |∇_k f|² + 2 p f²)]`,
given, on the fibres with `n ≥ 1` permitted mobile labels,
* `lem:dilute` as applied in `ApplyDiluteStep` (Poincaré coefficient `C w²`, density `≤ C`) for
  external energies of oscillation `≤ 1` (`hdil`),
* the violation bound of `ViolationProbStep` (`hviol`),
* the one-label exterior field and one-body oscillation bounds with
  `n_max (b B · B_ef + B_V) ≤ 1` (the "total oscillation" clause).
The proof disintegrates `P` over the mobile set (`lintegral_wholeLaw_le`) and applies the
weighted conditional split (`weighted_split`) on each fibre.
-/

open MeasureTheory
open scoped ENNReal ContDiff

namespace RieszPoincare.Providers.WholeMicroLevel

open RieszPoincare.Providers.WholeMicro RieszPoincare.Providers.WholeMain
  RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeRmeso
  RieszPoincare.Providers.EuclidMobile
open RieszPoincare.Providers.EuclidBulkCore (cfgOf labelGradSq)

variable {d N : ℕ}

lemma integrableOn_of_abs_le {n : ℕ} {B : Set (ParticleConfig d n)} (hB : MeasurableSet B)
    (hfin : volume B ≠ ⊤) {g : ParticleConfig d n → ℝ} (hgm : Measurable g) {C : ℝ}
    (hgb : ∀ y ∈ B, |g y| ≤ C) : IntegrableOn g B volume := by
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hfin
  exact Integrable.of_bound hgm.aestronglyMeasurable C
    (ae_restrict_of_forall_mem hB fun y hy => by rw [Real.norm_eq_abs]; exact hgb y hy)

lemma lintegral_ofReal_eq_integral {n : ℕ} {B : Set (ParticleConfig d n)} (hB : MeasurableSet B)
    (hfin : volume B ≠ ⊤) {g : ParticleConfig d n → ℝ} (hgm : Measurable g) {C : ℝ}
    (hg0 : ∀ y ∈ B, 0 ≤ g y) (hgb : ∀ y ∈ B, g y ≤ C) :
    ∫⁻ y in B, ENNReal.ofReal (g y) = ENNReal.ofReal (∫ y in B, g y) :=
  (ofReal_integral_eq_lintegral_ofReal (integrableOn_of_abs_le hB hfin hgm fun y hy => by
    rw [abs_of_nonneg (hg0 y hy)]; exact hgb y hy) (ae_restrict_of_forall_mem hB hg0)).symm

lemma measurable_labelGradSq {f : ParticleConfig d N → ℝ} (hf : ContDiff ℝ ∞ f) (k : Fin N) :
    Measurable (labelGradSq f k) := by
  unfold labelGradSq
  refine Finset.measurable_sum _ fun c _ => ?_
  have hc := EuclidCondVar.continuous_gradient' hf
  exact ((PiLp.continuous_apply 2 _ (k, c)).comp hc).measurable.pow_const 2

lemma measurable_mobGrad {f : ParticleConfig d N → ℝ} (hf : ContDiff ℝ ∞ f) (c : OneParticle d)
    (ρ : ℝ) : Measurable fun X => ∑ k ∈ mobileSet c ρ X, labelGradSq f k X := by
  classical
  have e : (fun X => ∑ k ∈ mobileSet c ρ X, labelGradSq f k X) = fun X =>
      ∑ k, if ParticlePosition X k ∈ closedCube c ρ then labelGradSq f k X else 0 := by
    funext X
    unfold mobileSet
    rw [Finset.sum_filter]
  rw [e]
  exact Finset.measurable_sum _ fun k _ => Measurable.ite
    ((TagEuclid.measurable_particlePosition k) (measurableSet_closedCube c ρ))
    (measurable_labelGradSq hf k) measurable_const

lemma measurableSet_permitted_slice (K u : ℝ) (M N j : ℕ) (c : OneParticle d)
    (ρU δ nmax w : ℝ) :
    MeasurableSet {X : ParticleConfig d N | permitted K u M N j c (w / 2) ρU δ nmax X} :=
  (measurableSet_permitted K u M N j c ρU δ nmax).preimage
    (f := fun X : ParticleConfig d N => ((w, X) : ℝ × ParticleConfig d N))
    (measurable_const.prodMk measurable_id)

open Classical in
/-- **Per-width conditional estimate** (L3262–L3307). -/
theorem perWidth_le (hd : 2 ≤ d) (hN : 1 ≤ N) {s b β B : ℝ} (hs : 0 < s) (hb : 0 < b)
    (hβ : 0 ≤ β) (hβB : β ≤ B) {V : OneParticle d → ℝ} (hVc : Continuous V)
    {f : ParticleConfig d N → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : SymmetricTest f) {K u : ℝ} {M i j : ℕ} (τ : Fin d → ℤ) {w ρU δ nmax : ℝ}
    (hiw : side i ≤ w) {Cad p Bef Bv : ℝ} (hCad : 0 ≤ Cad) (hp : 0 ≤ p) (hBef : 0 ≤ Bef)
    (hBv : 0 ≤ Bv)
    (hdil : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ nmax → ∀ Φ : ParticleConfig d n → ℝ, Measurable Φ →
      (∀ Y ∈ boxSet n (cellCenter i τ) (w / 2), ∀ Y' ∈ boxSet n (cellCenter i τ) (w / 2),
        Φ Y - Φ Y' ≤ 1) →
      (∀ h : ParticleConfig d n → ℝ, ContDiff ℝ 1 h →
        (∀ (σ : Equiv.Perm (Fin n)) (Y : ParticleConfig d n), h (relabel σ Y) = h Y) →
        ∫ Y in boxSet n (cellCenter i τ) (w / 2), (h Y -
          (∫ Y' in boxSet n (cellCenter i τ) (w / 2),
              h Y' * Real.exp (-(b * β / N * pairE s Y') - Φ Y')) /
            ∫ Y' in boxSet n (cellCenter i τ) (w / 2),
              Real.exp (-(b * β / N * pairE s Y') - Φ Y')) ^ 2 *
          Real.exp (-(b * β / N * pairE s Y) - Φ Y) ≤
        Cad * w ^ 2 * ∫ Y in boxSet n (cellCenter i τ) (w / 2),
          ‖EuclideanGradient h Y‖ ^ 2 * Real.exp (-(b * β / N * pairE s Y) - Φ Y)) ∧
      ∀ Y ∈ boxSet n (cellCenter i τ) (w / 2),
        (w ^ d) ^ n * Real.exp (-(b * β / N * pairE s Y) - Φ Y) ≤
          Cad * ∫ Y' in boxSet n (cellCenter i τ) (w / 2),
            Real.exp (-(b * β / N * pairE s Y') - Φ Y'))
    (hviol : ∀ n : ℕ, (n : ℝ) ≤ nmax → ∀ ψ : ParticleConfig d n → ℝ, Measurable ψ →
      (∀ Y, 0 ≤ ψ Y) →
      (∀ Y ∈ boxSet n (cellCenter i τ) (w / 2),
        (w ^ d) ^ n * ψ Y ≤ Cad * ∫ Y' in boxSet n (cellCenter i τ) (w / 2), ψ Y') →
      ∫ Y in boxSet n (cellCenter i τ) (w / 2) ∩ {Y | tileViol K u M N i j τ Y}, ψ Y ≤
        p * ∫ Y in boxSet n (cellCenter i τ) (w / 2), ψ Y)
    (hfield : ∀ Z : ParticleConfig d N,
      permitted K u M N j (cellCenter i τ) (w / 2) ρU δ nmax Z →
      ∀ y y' : OneParticle d, y ∈ closedCube (cellCenter i τ) (w / 2) →
        y' ∈ closedCube (cellCenter i τ) (w / 2) →
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.univ.filter
            (fun k => ParticlePosition Z k ∉ closedCube (cellCenter i τ) (w / 2)),
          (‖y - ParticlePosition Z k‖ ^ (-s) - ‖y' - ParticlePosition Z k‖ ^ (-s)) ≤ Bef)
    (hVosc : ∀ y y' : OneParticle d, y ∈ closedCube (cellCenter i τ) (w / 2) →
      y' ∈ closedCube (cellCenter i τ) (w / 2) → V y - V y' ≤ Bv)
    (htot : nmax * (b * B * Bef + Bv) ≤ 1) :
    ∫⁻ X, {X | permitted K u M N j (cellCenter i τ) (w / 2) ρU δ nmax X ∧
        tileViol K u M N i j τ X}.indicator (fun X => ENNReal.ofReal (f X ^ 2)) X
        ∂wholeLaw d N s b β V ≤
      ∫⁻ X, {X | permitted K u M N j (cellCenter i τ) (w / 2) ρU δ nmax X}.indicator
        (fun X => ENNReal.ofReal (2 * (Cad * w ^ 2) *
          ∑ k ∈ mobileSet (cellCenter i τ) (w / 2) X, labelGradSq f k X + 2 * p * f X ^ 2)) X
        ∂wholeLaw d N s b β V := by
  set c := cellCenter (d := d) i τ with hc
  set ρ := w / 2 with hρ
  have hw0 : 0 < w := lt_of_lt_of_le (side_pos i) hiw
  have hsub : closedCube c (side i / 2) ⊆ closedCube c ρ :=
    closedCube_mono c (by rw [hρ]; linarith)
  have hPm : MeasurableSet {X : ParticleConfig d N | permitted K u M N j c ρ ρU δ nmax X} :=
    measurableSet_permitted_slice K u M N j c ρU δ nmax w
  have hTm : MeasurableSet {X : ParticleConfig d N | tileViol K u M N i j τ X} :=
    (measurable_tileViol K u M N i j τ N).setOf
  have hfm : Measurable f := hf.continuous.measurable
  have hH₁m : Measurable ({X | permitted K u M N j c ρ ρU δ nmax X ∧
      tileViol K u M N i j τ X}.indicator fun X => ENNReal.ofReal (f X ^ 2)) :=
    (ENNReal.measurable_ofReal.comp (hfm.pow_const 2)).indicator (hPm.inter hTm)
  have hH₂m : Measurable ({X | permitted K u M N j c ρ ρU δ nmax X}.indicator fun X =>
      ENNReal.ofReal (2 * (Cad * w ^ 2) * ∑ k ∈ mobileSet c ρ X, labelGradSq f k X +
        2 * p * f X ^ 2)) :=
    (ENNReal.measurable_ofReal.comp (((measurable_mobGrad hf c ρ).const_mul _).add
      ((hfm.pow_const 2).const_mul _))).indicator hPm
  refine lintegral_wholeLaw_le (by omega) hN hs hb hβ hVc c ρ hH₁m hH₂m ?_
  intro S Y hext
  set n := S.card with hn_def
  have hbox : MeasurableSet (boxSet n c ρ) := measurableSet_boxSet c ρ
  have hboxfin : volume (boxSet n c ρ) ≠ ⊤ := measurableSet_box_fin c ρ
  set Z : ParticleConfig d n → ParticleConfig d N := fun y => cfgOf (blkIns S Y y) with hZ
  have hZm : Measurable Z :=
    EuclidBulkCore.measurable_cfgOf_local.comp (measurable_blkIns_left S Y)
  have hzero : (∀ y ∈ boxSet n c ρ, ENNReal.ofReal (fibW s b β V S Y y) *
      {X | permitted K u M N j c ρ ρU δ nmax X ∧ tileViol K u M N i j τ X}.indicator
        (fun X => ENNReal.ofReal (f X ^ 2)) (Z y) = 0) →
      ∫⁻ y in boxSet n c ρ, ENNReal.ofReal (fibW s b β V S Y y) *
        {X | permitted K u M N j c ρ ρU δ nmax X ∧ tileViol K u M N i j τ X}.indicator
          (fun X => ENNReal.ofReal (f X ^ 2)) (Z y) ≤
      ∫⁻ y in boxSet n c ρ, ENNReal.ofReal (fibW s b β V S Y y) *
        {X | permitted K u M N j c ρ ρU δ nmax X}.indicator (fun X => ENNReal.ofReal
          (2 * (Cad * w ^ 2) * ∑ k ∈ mobileSet c ρ X, labelGradSq f k X + 2 * p * f X ^ 2))
          (Z y) := by
    intro h0
    rw [setLIntegral_eq_zero hbox h0]
    exact bot_le
  by_cases hP : ∃ y₀ ∈ boxSet n c ρ, permitted K u M N j c ρ ρU δ nmax (Z y₀)
  swap
  · apply hzero
    intro y hy
    rw [Set.indicator_of_notMem (fun h => hP ⟨y, hy, h.1⟩), mul_zero]
  obtain ⟨y₀, hy₀, hP₀⟩ := hP
  have hPall : ∀ y ∈ boxSet n c ρ, permitted K u M N j c ρ ρU δ nmax (Z y) :=
    fun y hy => permitted_blkIns hy₀ hy hext hP₀
  have hmob : ∀ y ∈ boxSet n c ρ, mobileSet c ρ (Z y) = S :=
    fun y hy => (mobileSet_blkIns_eq_iff Y y c ρ).2 ⟨hy, hext⟩
  have hTV : ∀ y, tileViol K u M N i j τ (Z y) ↔ tileViol K u M N i j τ y :=
    fun y => tileViol_blkIns_iff hext hsub
  have hn : (n : ℝ) ≤ nmax := by
    have := (hPall y₀ hy₀).1
    rwa [hmob y₀ hy₀] at this
  rcases Nat.eq_zero_or_pos n with hn0 | hn1
  · apply hzero
    intro y _
    have hnv : ¬ tileViol K u M N i j τ y := by
      rintro ⟨κ', hκ'⟩
      have h1 := Finset.card_le_univ (Finset.univ.filter fun a : Fin n =>
        dyadicIndex j (ParticlePosition y a) = κ' ∧ dyadicIndex i (ParticlePosition y a) = τ)
      rw [Fintype.card_fin] at h1
      omega
    rw [Set.indicator_of_notMem (fun h => hnv ((hTV y).1 h.2)), mul_zero]
  by_cases hfo : fibOut s b β S Y = 0
  · apply hzero
    intro y _
    rw [fibW, hfo, zero_mul, ENNReal.ofReal_zero, zero_mul]
  have hfo0 : 0 ≤ fibOut s b β S Y := fibOut_nonneg s b β S Y
  set Φ := fibPhi s b β V S Y with hΦ
  have hΦm : Measurable Φ := measurable_fibPhi s b β hVc.measurable S Y
  set ψ : ParticleConfig d n → ℝ := fun y => Real.exp (-(b * β / N * pairE s y) - Φ y) with hψ
  have hψm : Measurable ψ :=
    ((measurable_const.mul (measurable_pairE s n)).neg.sub hΦm).exp
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y => (Real.exp_pos _).le
  -- the total oscillation
  have hfil : Finset.univ.filter (fun k => ParticlePosition (Z y₀) k ∉ closedCube c ρ) = Sᶜ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    exact pp_blkIns_out_iff hy₀ hext k
  have hfield' : ∀ z z', z ∈ closedCube c ρ → z' ∈ closedCube c ρ →
      (N : ℝ)⁻¹ * ∑ k ∈ Sᶜ, (‖z - Y k‖ ^ (-s) - ‖z' - Y k‖ ^ (-s)) ≤ Bef := by
    intro z z' hz hz'
    have h1 := hfield (Z y₀) (hPall y₀ hy₀) z z' hz hz'
    rw [hfil] at h1
    refine le_of_eq_of_le ?_ h1
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [pp_blkIns_not Y y₀ (Finset.mem_compl.1 hk)]
  have hosc := fibPhi_osc (s := s) hb hβ hβB hBef hfield' hVosc
  have hX0 : 0 ≤ b * B * Bef + Bv := by
    have : 0 ≤ B := hβ.trans hβB
    positivity
  have hosc1 : ∀ y ∈ boxSet n c ρ, ∀ y' ∈ boxSet n c ρ, Φ y - Φ y' ≤ 1 := by
    intro y hy y' hy'
    refine (hosc y hy y' hy').trans (le_trans ?_ htot)
    exact mul_le_mul_of_nonneg_right hn hX0
  obtain ⟨hPI, hdens⟩ := hdil n hn1 hn Φ hΦm hosc1
  set h : ParticleConfig d n → ℝ := fun y => f (Z y) with hh
  obtain ⟨hh1, hgrad⟩ := blk_gradient hf S Y
  have hvar := hPI h hh1 (fun σ y => blk_symm hfs S Y σ y)
  have hprob := hviol n hn ψ hψm hψ0 hdens
  -- bounds
  obtain ⟨Mf, hMf⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨Mg, hMg⟩ := EuclidCondVar.exists_bound_gradient hf hfc
  have hψb : ∀ y ∈ boxSet n c ρ, ψ y ≤ Real.exp (1 - Φ y₀) := by
    intro y hy
    have h1 : 0 ≤ b * β / N * pairE s y := by
      have : 0 ≤ pairE s y := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs
        · exact Real.rpow_nonneg (norm_nonneg _) _
        · exact le_rfl
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      positivity
    have h2 := hosc1 y₀ hy₀ y hy
    exact Real.exp_le_exp.2 (by linarith)
  have hhm : Measurable h := hfm.comp hZm
  have hhb : ∀ y ∈ boxSet n c ρ, |h y| ≤ Mf := fun y _ => by
    have := hMf (Z y); rwa [Real.norm_eq_abs] at this
  set G : ParticleConfig d n → ℝ := fun y => ‖EuclideanGradient h y‖ ^ 2 with hG
  have hGeq : ∀ y, G y = ∑ k ∈ S, labelGradSq f k (Z y) := hgrad
  have hGm : Measurable G := by
    rw [show G = fun y => ∑ k ∈ S, labelGradSq f k (Z y) from funext hGeq]
    exact Finset.measurable_sum _ fun k _ => (measurable_labelGradSq hf k).comp hZm
  have hG0 : ∀ y, 0 ≤ G y := fun y => sq_nonneg _
  have hGb : ∀ y ∈ boxSet n c ρ, G y ≤ Mg ^ 2 := by
    intro y _
    rw [hGeq]
    calc ∑ k ∈ S, labelGradSq f k (Z y) ≤ ∑ k, labelGradSq f k (Z y) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _
      _ = ‖EuclideanGradient f (Z y)‖ ^ 2 := EuclidCondVar.sum_labelGradSq f (Z y)
      _ ≤ Mg ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hMg _) 2
  have hEm : MeasurableSet {y : ParticleConfig d n | tileViol K u M N i j τ y} :=
    (measurable_tileViol K u M N i j τ n).setOf
  have hsplit := weighted_split volume hbox hboxfin hEm hψm hψ0 hψb hhm hhb hGm hG0 hGb hp
    hvar hprob
  -- back to lower integrals
  set E := {y : ParticleConfig d n | tileViol K u M N i j τ y} with hE
  set fo := fibOut s b β S Y
  set A := Cad * w ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  have eL : ∀ y ∈ boxSet n c ρ, ENNReal.ofReal (fibW s b β V S Y y) *
      {X | permitted K u M N j c ρ ρU δ nmax X ∧ tileViol K u M N i j τ X}.indicator
        (fun X => ENNReal.ofReal (f X ^ 2)) (Z y) =
      ENNReal.ofReal fo * ENNReal.ofReal (E.indicator (fun y => h y ^ 2 * ψ y) y) := by
    intro y hy
    rw [fibW, ENNReal.ofReal_mul hfo0, mul_assoc]
    congr 1
    by_cases hyE : y ∈ E
    · rw [Set.indicator_of_mem (show Z y ∈ {X | permitted K u M N j c ρ ρU δ nmax X ∧
          tileViol K u M N i j τ X} from ⟨hPall y hy, (hTV y).2 hyE⟩),
        Set.indicator_of_mem hyE, ← ENNReal.ofReal_mul (hψ0 y), mul_comm]
    · rw [Set.indicator_of_notMem (show Z y ∉ {X | permitted K u M N j c ρ ρU δ nmax X ∧
          tileViol K u M N i j τ X} from fun hh' => hyE ((hTV y).1 hh'.2)),
        Set.indicator_of_notMem hyE, mul_zero, ENNReal.ofReal_zero]
  have eR : ∀ y ∈ boxSet n c ρ, ENNReal.ofReal (fibW s b β V S Y y) *
      {X | permitted K u M N j c ρ ρU δ nmax X}.indicator (fun X => ENNReal.ofReal
        (2 * (Cad * w ^ 2) * ∑ k ∈ mobileSet c ρ X, labelGradSq f k X + 2 * p * f X ^ 2)) (Z y) =
      ENNReal.ofReal fo * ENNReal.ofReal ((2 * A * G y + 2 * p * h y ^ 2) * ψ y) := by
    intro y hy
    rw [Set.indicator_of_mem (show Z y ∈ {X | permitted K u M N j c ρ ρU δ nmax X} from
      hPall y hy), fibW, ENNReal.ofReal_mul hfo0, mul_assoc, hmob y hy, ← hGeq y,
      ← ENNReal.ofReal_mul (hψ0 y), mul_comm (ψ y)]
  rw [setLIntegral_congr_fun hbox eL, setLIntegral_congr_fun hbox eR,
    lintegral_const_mul _ (show Measurable fun y =>
      ENNReal.ofReal (E.indicator (fun y => h y ^ 2 * ψ y) y) from
        ENNReal.measurable_ofReal.comp ((hhm.pow_const 2).mul hψm |>.indicator hEm)),
    lintegral_const_mul _ (show Measurable fun y =>
      ENNReal.ofReal ((2 * A * G y + 2 * p * h y ^ 2) * ψ y) from
        ENNReal.measurable_ofReal.comp
          ((((hGm.const_mul _).add ((hhm.pow_const 2).const_mul _))).mul hψm))]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  have hψb' : ∀ y ∈ boxSet n c ρ, ψ y ≤ Real.exp (1 - Φ y₀) := hψb
  have hh2 : ∀ y ∈ boxSet n c ρ, h y ^ 2 ≤ Mf ^ 2 := fun y hy => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hhb y hy) 2
  rw [lintegral_ofReal_eq_integral hbox hboxfin (g := fun y => E.indicator (fun y => h y ^ 2 * ψ y) y)
      ((hhm.pow_const 2).mul hψm |>.indicator hEm)
      (C := Mf ^ 2 * Real.exp (1 - Φ y₀))
      (fun y _ => Set.indicator_nonneg (fun y _ => mul_nonneg (sq_nonneg _) (hψ0 y)) y)
      (fun y hy => by
        by_cases hyE : y ∈ E
        · rw [Set.indicator_of_mem hyE]
          exact mul_le_mul (hh2 y hy) (hψb y hy) (hψ0 y) (sq_nonneg _)
        · rw [Set.indicator_of_notMem hyE]; positivity),
    lintegral_ofReal_eq_integral hbox hboxfin
      (g := fun y => (2 * A * G y + 2 * p * h y ^ 2) * ψ y)
      ((((hGm.const_mul _).add ((hhm.pow_const 2).const_mul _))).mul hψm)
      (C := (2 * A * Mg ^ 2 + 2 * p * Mf ^ 2) * Real.exp (1 - Φ y₀))
      (fun y _ => mul_nonneg (by have := hG0 y; positivity) (hψ0 y))
      (fun y hy => mul_le_mul (by
          have := hGb y hy; have := hh2 y hy
          have h1 : 2 * A * G y ≤ 2 * A * Mg ^ 2 := by gcongr
          have h2 : 2 * p * h y ^ 2 ≤ 2 * p * Mf ^ 2 := by gcongr
          linarith) (hψb y hy) (hψ0 y) (by positivity))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [setIntegral_indicator hEm]
  have iGψ : IntegrableOn (fun y => G y * ψ y) (boxSet n c ρ) volume :=
    integrableOn_of_abs_le hbox hboxfin (hGm.mul hψm) (C := Mg ^ 2 * Real.exp (1 - Φ y₀))
      fun y hy => by
        rw [abs_of_nonneg (mul_nonneg (hG0 y) (hψ0 y))]
        exact mul_le_mul (hGb y hy) (hψb y hy) (hψ0 y) ((hG0 y).trans (hGb y hy))
  have ih2ψ : IntegrableOn (fun y => h y ^ 2 * ψ y) (boxSet n c ρ) volume :=
    integrableOn_of_abs_le hbox hboxfin ((hhm.pow_const 2).mul hψm)
      (C := Mf ^ 2 * Real.exp (1 - Φ y₀)) fun y hy => by
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hψ0 y))]
        exact mul_le_mul (hh2 y hy) (hψb y hy) (hψ0 y) (sq_nonneg _)
  have e : (fun y => (2 * A * G y + 2 * p * h y ^ 2) * ψ y) =
      fun y => 2 * A * (G y * ψ y) + 2 * p * (h y ^ 2 * ψ y) := by funext y; ring
  rw [e, integral_add (iGψ.const_mul _) (ih2ψ.const_mul _), integral_const_mul,
    integral_const_mul]
  have := hsplit
  linarith

end RieszPoincare.Providers.WholeMicroLevel
