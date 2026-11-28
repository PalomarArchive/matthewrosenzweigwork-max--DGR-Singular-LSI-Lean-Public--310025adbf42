import RieszPoincare.Providers.EuclidReplGap.Core

/-!
# `pr:euclidean-bulk#replacement-gap` (E-18)

Source: §4.3, L2407–L2430 ("First choose `K` large … Next take `N` large … The replacement-process
argument then yields `Var_{P*} f ≤ C J(f)`").

`replacementGap : ReplacementGapStmt` (frozen interface `EuclidBulkCore/Interfaces.lean`).
Bridges: `P* = c e^{-aE} 1{adm} σ^{⊗N}` (`starLaw_eq_Pstar`, from E-13's `cubeLaw_eq_smul`),
`J(f) = replJ` as the Dirichlet form of the copied operator calculus (`replJ_eq_form`), and
positive semidefiniteness of `G` on `L²(σ)` from `riesz_kernel_psd_L2` (`σ = ρ_σ dx`).
The thresholds are "`K`, then `N`, large" (`eu_K_eventually`, `eu_N_eventually`).
-/

set_option autoImplicit false

open MeasureTheory Set Finset ProbabilityTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace RieszPoincare.Providers.EuclidReplGap

open RieszPoincare.Providers.PeriodicBulk
open RieszPoincare.Providers.EuclidBulk (dyadicIndex bulkCap refLaw openCube bulkRadius
  measurable_of_log)
open RieszPoincare.Providers.EuclidBulkCore (euG gridLevel bulkSigma starLaw cubeLaw admPi
  replJ insRate euAdm measurableSet_admPi cubeLaw_eq_smul measurable_gasW' ReplacementGapStmt)

attribute [local instance] occDec

/-! ### "`K`, then `N`, large" -/

/-- **`ω(L) → 0` as `L ↓ 0`** (dominated convergence, `|w|^{-s}` locally integrable). -/
lemma euω_tendsto {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    Tendsto (euω d s) (𝓝[>] 0) (𝓝 0) := by
  have hb1 : Integrable ((Metric.ball (0 : OneParticle d) 1).indicator fun w => ‖w‖ ^ (-s)) :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2
      (TagEuclid.integrableOn_ball_rpow_neg hd hsd)
  have key := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure (OneParticle d))) (l := 𝓝[>] (0 : ℝ))
    (F := fun L w => (Metric.ball (0 : OneParticle d) L).indicator (fun w => ‖w‖ ^ (-s)) w)
    (f := fun _ => 0)
    ((Metric.ball (0 : OneParticle d) 1).indicator fun w => ‖w‖ ^ (-s))
    (Eventually.of_forall fun L => (measurable_ballK s L).aestronglyMeasurable)
    (by
      have hev : ∀ᶠ L in 𝓝[>] (0 : ℝ), L ≤ 1 := nhdsWithin_le_nhds (eventually_le_nhds one_pos)
      filter_upwards [hev] with L hL
      refine Eventually.of_forall fun w => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (ballK_nonneg s L w)]
      exact Set.indicator_le_indicator_of_subset (Metric.ball_subset_ball hL)
        (fun w => Real.rpow_nonneg (norm_nonneg _) _) w)
    hb1
    (Eventually.of_forall fun w => by
      by_cases hw : w = 0
      · subst hw
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun L => ?_)
        show (0 : ℝ) = (Metric.ball (0 : OneParticle d) L).indicator (fun w => ‖w‖ ^ (-s)) 0
        by_cases h0 : (0 : OneParticle d) ∈ Metric.ball (0 : OneParticle d) L
        · rw [Set.indicator_of_mem h0, norm_zero, Real.zero_rpow (neg_ne_zero.2 hs.ne')]
        · rw [Set.indicator_of_notMem h0]
      · refine tendsto_const_nhds.congr' ?_
        have hev : ∀ᶠ L in 𝓝[>] (0 : ℝ), L < ‖w‖ :=
          nhdsWithin_le_nhds (eventually_lt_nhds (norm_pos_iff.2 hw))
        filter_upwards [hev] with L hL
        rw [Set.indicator_of_notMem]
        rw [Metric.mem_ball, dist_zero_right, not_lt]; exact hL.le)
  simp only [integral_zero] at key
  refine key.congr fun L => ?_
  rw [integral_indicator Metric.isOpen_ball.measurableSet]; rfl

/-- `L₀ = (2/K)^{1/u} ↓ 0` as `K → ∞`. -/
lemma L0_tendsto' (u : ℝ) (hu : 0 < u) :
    Tendsto (fun K : ℝ => (2 / K) ^ (1 / u)) atTop (𝓝[>] 0) := by
  have hp : 0 < 1 / u := by positivity
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h1 : Tendsto (fun K : ℝ => 2 ^ (1 / u) * K ^ (-(1 / u))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hp).const_mul (2 ^ (1 / u))
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    rw [Real.div_rpow (by norm_num) hK.le, Real.rpow_neg hK.le]
    exact (div_eq_mul_inv _ _).symm
  · filter_upwards [eventually_gt_atTop 0] with K hK
    exact Real.rpow_pos_of_pos (by positivity) _

lemma rad_tendsto {d : ℕ} (hd : 1 ≤ d) (u : ℝ) (hu : 0 < u) :
    Tendsto (fun K : ℝ => Real.sqrt d * (2 / K) ^ (1 / u)) atTop (𝓝[>] 0) := by
  have hL := L0_tendsto' u hu
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa using (tendsto_nhdsWithin_iff.1 hL).1.const_mul (Real.sqrt d)
  · filter_upwards [(tendsto_nhdsWithin_iff.1 hL).2] with K hK
    exact mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hd)) hK

/-- **The `K`-thresholds hold for all large `K`** (L2423–L2424). -/
lemma eu_K_eventually {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) (u : ℝ)
    (hu : 0 < u) (hud : u < d) (Q B b e : ℝ) (he : 0 < e) :
    ∀ᶠ K : ℝ in atTop, 4 * (Q / K / (1 - ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹)) ≤ e ∧
      128 * Q * (2 / K) ^ ((d : ℝ) / u) ≤ e ∧
      128 * Q * B * b * euω d s (Real.sqrt d * (2 / K) ^ (1 / u)) ≤ e := by
  have hdu : 0 < (d : ℝ) / u := div_pos (hu.trans hud) hu
  have h1 : Tendsto (fun K : ℝ => 4 * (Q / K / (1 - ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹))) atTop
      (𝓝 0) := by
    have : Tendsto (fun K : ℝ => Q / K) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using (this.div_const (1 - ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹)).const_mul 4
  have h2 : Tendsto (fun K : ℝ => 128 * Q * (2 / K) ^ ((d : ℝ) / u)) atTop (𝓝 0) := by
    have hK : Tendsto (fun K : ℝ => 2 ^ ((d : ℝ) / u) * K ^ (-((d : ℝ) / u))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hdu).const_mul (2 ^ ((d : ℝ) / u))
    have heq : ∀ᶠ K : ℝ in atTop, 2 ^ ((d : ℝ) / u) * K ^ (-((d : ℝ) / u)) =
        (2 / K) ^ ((d : ℝ) / u) := by
      filter_upwards [eventually_gt_atTop 0] with K hK
      rw [Real.div_rpow (by norm_num) hK.le, Real.rpow_neg hK.le]
      exact (div_eq_mul_inv _ _).symm
    simpa using (hK.congr' heq).const_mul (128 * Q)
  have h3 : Tendsto (fun K : ℝ => 128 * Q * B * b * euω d s (Real.sqrt d * (2 / K) ^ (1 / u)))
      atTop (𝓝 0) := by
    simpa using ((euω_tendsto hd hs hsd).comp (rad_tendsto hd u hu)).const_mul (128 * Q * B * b)
  filter_upwards [h1.eventually (ge_mem_nhds he), h2.eventually (ge_mem_nhds he),
    h3.eventually (ge_mem_nhds he)] with K hK1 hK2 hK3
  exact ⟨hK1, hK2, hK3⟩

/-- **The `N`-thresholds hold for all large `N`** (L2425–L2429). -/
lemma eu_N_eventually (A1 A2 A3 e : ℝ) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, A1 ≤ N * e ∧ A2 ≤ N * e ∧ A3 ≤ N := by
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) * e) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const he
  filter_upwards [h1.eventually_ge_atTop A1, h1.eventually_ge_atTop A2,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop A3] with N h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-! ### Bridges to the frozen interface -/

section Bridges

variable {d N : ℕ}

lemma gibbsRho_le_one {s b a : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (K u : ℝ) (M : ℕ)
    (X : Fin N → OneParticle d) : gibbsRho (euG s b) a (eadm d s K u M N) X ≤ 1 := by
  have hE : 0 ≤ pairEnergy (euG s b) X :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
      split_ifs
      · exact le_rfl
      · exact euG_nonneg hb _ _)
  have h1 : Real.exp (-a * pairEnergy (euG s b) X) ≤ 1 :=
    Real.exp_le_one_iff.2 (by rw [neg_mul]; exact neg_nonpos.2 (mul_nonneg ha hE))
  unfold gibbsRho
  split_ifs
  · rw [mul_one]; exact h1
  · rw [mul_zero]; exact zero_le_one

/-- **`P*` in Gibbs form**: `P* = P^Ω(· | 𝒜_N) = c e^{-aE} 1{adm} σ^{⊗N}` for some `c > 0`. -/
lemma starLaw_eq_Pstar (hd : 1 ≤ d) (hN : 1 ≤ N) {s b β K u : ℝ} {M : ℕ} (hs : 0 < s)
    (hb : 0 < b) (hβ : 0 ≤ β) {q : OneParticle d → ℝ} (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∫ x, q x = 1)
    (hΩ : refLaw q (openCube d (bulkRadius N)) ≠ 0)
    (hA : cubeLaw d N s b β q (admPi d N s K u M) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ starLaw d N s b β K u M q =
      Pstar (bulkSigma d N q) fun X => c * gibbsRho (euG s b) (β / N) (eadm d s K u M N) X := by
  obtain ⟨κ, hκ⟩ := cubeLaw_eq_smul (N := N) hd hs hb hβ hq0 hq1 hΩ
  have := TagEuclid.referenceLaw_isProbability q hq0 hq1
  have hcubeF : IsFiniteMeasure (cubeLaw d N s b β q) := by
    unfold EuclidBulkCore.cubeLaw; infer_instance
  set W := (Measure.pi fun _ : Fin N => bulkSigma d N q).withDensity
    (TagEuclid.gasW (TagEuclid.rieszG s b) (β / N)) with hW
  set A := admPi d N s K u M with hAdef
  have hAm : MeasurableSet A := measurableSet_admPi s K u M
  have hWA : W A ≠ 0 := by
    intro h; apply hA; rw [hκ, Measure.smul_apply, h, smul_zero]
  have hκtop : κ ≠ ∞ := by
    intro h
    apply measure_ne_top (cubeLaw d N s b β q) A
    rw [hκ, Measure.smul_apply, h, smul_eq_mul, ENNReal.top_mul hWA]
  have hκ0 : κ ≠ 0 := by
    intro h; apply hA; simp [hκ, h]
  set C := (cubeLaw d N s b β q A)⁻¹ * κ with hCdef
  have hCtop : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hA) hκtop
  have hC0 : C ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) hκ0
  refine ⟨C.toReal, ENNReal.toReal_pos hC0 hCtop, ?_⟩
  have hgm : Measurable (A.indicator (TagEuclid.gasW (TagEuclid.rieszG (d := d) s b) (β / N)
      (n := N))) := (measurable_gasW' s b _).indicator hAm
  have h1 : starLaw d N s b β K u M q = (Measure.pi fun _ : Fin N => bulkSigma d N q).withDensity
      (C • A.indicator (TagEuclid.gasW (TagEuclid.rieszG s b) (β / N))) := by
    rw [withDensity_smul C hgm, withDensity_indicator hAm, ← restrict_withDensity hAm, ← hW,
      EuclidBulkCore.starLaw, ProbabilityTheory.cond, ← hAdef,
      show (cubeLaw d N s b β q).restrict A = κ • W.restrict A by
        rw [hκ, Measure.restrict_smul], smul_smul]
  rw [h1, Pstar]
  congr 1
  funext X
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hX : X ∈ A
  · have hX' : eadm d s K u M N N X := (eadm_iff hs K u M hN X).2 hX
    rw [Set.indicator_of_mem hX, gibbsRho, if_pos hX', mul_one, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hCtop, TagEuclid.gasW, pairEnergy_eq_pairSum _ (euG_symm s b), neg_mul]
    rfl
  · have hX' : ¬ eadm d s K u M N N X := fun h => hX ((eadm_iff hs K u M hN X).1 h)
    rw [Set.indicator_of_notMem hX, gibbsRho, if_neg hX', mul_zero, mul_zero, mul_zero,
      ENNReal.ofReal_zero]

lemma insRate_eq (hN : 1 ≤ N) {s b β K u : ℝ} {M : ℕ} (hs : 0 < s)
    (X : Fin N → OneParticle d) (z : OneParticle d) :
    insRate s b β K u M X z = gibbsB (euG s b) (β / N) (eadm d s K u M N) (X, z) := by
  show _ = Real.exp (-(β / N) * ∑ j, euG s b z (X j)) *
    (if eadm d s K u M N (N + 1) (addPt X z) then 1 else 0)
  unfold insRate
  by_cases h : euAdm s K u M N (EuclidBulkCore.addPt X z)
  · have h' : eadm d s K u M N (N + 1) (addPt X z) := (eadm_iff hs K u M hN _).2 h
    rw [if_pos h, if_pos h', neg_mul]
  · have h' : ¬ eadm d s K u M N (N + 1) (addPt X z) :=
      fun h' => h ((eadm_iff hs K u M hN _).1 h')
    rw [if_neg h, if_neg h', mul_zero, mul_zero]

/-- **`J(f)` as the Dirichlet form** `∑_i ½ ∫ ρ b (f(X^{i→z}) - f(X))² d(σ^{⊗N} ⊗ σ)`. -/
lemma replJ_eq_form (hN : 1 ≤ N) {s b β K u : ℝ} {M : ℕ} (hs : 0 < s) (hb : 0 ≤ b)
    (hβ : 0 ≤ β) {q : OneParticle d → ℝ} [IsProbabilityMeasure (bulkSigma d N q)]
    (c : ℝ) (hc : 0 < c)
    (hstar : starLaw d N s b β K u M q =
      Pstar (bulkSigma d N q) fun X => c * gibbsRho (euG s b) (β / N) (eadm d s K u M N) X)
    (f : (Fin N → OneParticle d) → ℝ) (hfm : Measurable f) (C : ℝ) (hC : ∀ X, |f X| ≤ C) :
    replJ d N s b β K u M q f =
      ∑ i, (1 / 2) * ∫ p, (c * gibbsRho (euG s b) (β / N) (eadm d s K u M N) p.1) *
        gibbsB (euG s b) (β / N) (eadm d s K u M N) p *
          (f (Function.update p.1 i p.2) - f p.1) ^ 2
        ∂((Measure.pi fun _ : Fin N => bulkSigma d N q).prod (bulkSigma d N q)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : 0 ≤ β / N := div_nonneg hβ hNr.le
  have hadm : ∀ n, MeasurableSet {Y : Fin n → OneParticle d | eadm d s K u M N n Y} :=
    fun n => measurableSet_eadm s K u M N n
  have hGm := measurable_euG (d := d) s b
  have hρm := measurable_gibbsRho (euG s b) (β / N) (eadm d s K u M N) hGm hadm c (N := N)
  have hbm := measurable_gibbsB (euG s b) (β / N) (eadm d s K u M N) hGm hadm (N := N)
  have hρ0 : ∀ X : Fin N → OneParticle d,
      0 ≤ c * gibbsRho (euG s b) (β / N) (eadm d s K u M N) X :=
    fun X => gibbsRho_nonneg _ _ _ c hc.le X
  have hb0 := gibbsB_nonneg (euG s b) (β / N) (eadm d s K u M N) (N := N)
  have hb1 : ∀ p : (Fin N → OneParticle d) × OneParticle d,
      gibbsB (euG s b) (β / N) (eadm d s K u M N) p ≤ 1 :=
    fun p => gibbsB_le_one _ _ _ ha (fun x y => euG_nonneg hb x y) p
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (fun _ => 0))
  rw [EuclidBulkCore.replJ, hstar]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hupd : Measurable fun p : (Fin N → OneParticle d) × OneParticle d =>
      f (Function.update p.1 i p.2) := hfm.comp (measurable_exch i).fst
  have hint : Integrable (fun p : (Fin N → OneParticle d) × OneParticle d =>
      (c * gibbsRho (euG s b) (β / N) (eadm d s K u M N) p.1) *
        gibbsB (euG s b) (β / N) (eadm d s K u M N) p *
          (f (Function.update p.1 i p.2) - f p.1) ^ 2)
      ((Measure.pi fun _ : Fin N => bulkSigma d N q).prod (bulkSigma d N q)) := by
    refine Integrable.of_bound ((((hρm.comp measurable_fst).mul hbm).mul
      ((hupd.sub (hfm.comp measurable_fst)).pow_const 2))).aestronglyMeasurable
      (c * (2 * C) ^ 2) (Eventually.of_forall fun p => ?_)
    have h1 : c * gibbsRho (euG s b) (β / N) (eadm d s K u M N) p.1 ≤ c := by
      have := mul_le_mul_of_nonneg_left (gibbsRho_le_one (s := s) hb ha K u M p.1) hc.le
      rwa [mul_one] at this
    have h2 : (f (Function.update p.1 i p.2) - f p.1) ^ 2 ≤ (2 * C) ^ 2 := by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have := abs_sub (f (Function.update p.1 i p.2)) (f p.1)
      linarith [hC (Function.update p.1 i p.2), hC p.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hρ0 _) (hb0 _)) (sq_nonneg _))]
    calc _ ≤ c * 1 * (2 * C) ^ 2 :=
          mul_le_mul (mul_le_mul h1 (hb1 p) (hb0 p) hc.le) h2 (sq_nonneg _) (by positivity)
      _ = c * (2 * C) ^ 2 := by ring
  have hP : ∀ G : (Fin N → OneParticle d) → ℝ,
      ∫ X, G X ∂(Pstar (bulkSigma d N q) fun X =>
        c * gibbsRho (euG s b) (β / N) (eadm d s K u M N) X) =
      ∫ X, (c * gibbsRho (euG s b) (β / N) (eadm d s K u M N) X) * G X
        ∂(Measure.pi fun _ : Fin N => bulkSigma d N q) := fun G =>
    integral_withDensity_ofReal _ hρm hρ0 G
  rw [hP, integral_prod _ hint]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [insRate_eq hN hs X z]
  ring

end Bridges

/-! ### The node -/

/-- **`pr:euclidean-bulk#replacement-gap`** (L2407–L2430): for `K`, then `N`, large,
`Var_{P*} f ≤ C J(f)` uniformly in `β ∈ [0,B]` and the family, with `C = 8 e^{BΓ}`. -/
theorem replacementGap : ReplacementGapStmt := by
  intro d s b B u 𝒬 qh Cg CP m hset
  obtain ⟨hd, hs, hsd, hb, hsu, hud, hm, hF⟩ := hset
  have hd1 : 1 ≤ d := by omega
  have hu : 0 < u := hs.trans hsu
  set Q := max qh 0 / m with hQdef
  have hQ : 0 ≤ Q := div_nonneg (le_max_right _ _) hm.le
  set e := Real.exp (-(B * euΓ d s b Q)) with hedef
  have he : 0 < e := Real.exp_pos _
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1
    ((eu_K_eventually hd1 hs hsd u hu hud Q B b e he).and (eventually_gt_atTop 0))
  refine ⟨K₀, 2, fun K hK M hM => ?_⟩
  obtain ⟨⟨hK1, hK2, hK3⟩, hKpos⟩ := hK₀ K hK
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    ((eu_N_eventually (64 * B * euΓ d s b Q)
      (64 * (B * b * (Real.sqrt d * (2 / K) ^ (1 / u)) ^ (-s)) ^ 2)
      (B * b * (Real.sqrt d * (2 / K) ^ (1 / u)) ^ (-s)) e he).and (eventually_ge_atTop 1))
  refine ⟨8 / e, N₀, by positivity, fun N hN β hβ0 hβB q hq f hfm hfb => ?_⟩
  obtain ⟨⟨hN1, hN2, hN3⟩, hNge⟩ := hN₀ N hN
  obtain ⟨hqpos, hq1, hlog⟩ := hF.1 q hq
  have hq0 : ∀ x, 0 ≤ q x := fun x => (hqpos x).le
  have hqm : Measurable q := measurable_of_log hqpos hlog
  have hqh : ∀ x, q x ≤ qh := hF.2.1 q hq
  have hm1 : m ≤ (refLaw q).real (openCube d 1) := hF.2.2.2.2.2 q hq
  obtain ⟨C, hC⟩ := hfb
  have hNpos : 0 < N := by omega
  -- the one-body law
  have := bulkSigma_isProb N hq0 hq1 hm hm1
  have hρQ : ∀ x, sigDens d N q x ≤ Q := fun x =>
    (sigDens_le N hq0 hq1 hqh hm hm1 x).trans (div_le_div_of_nonneg_right (le_max_left _ _) hm.le)
  have hσQ : ∀ g : OneParticle d → ℝ≥0∞,
      ∫⁻ x, g x ∂(bulkSigma d N q) ≤ ENNReal.ofReal Q * ∫⁻ x, g x := fun g => by
    rw [bulkSigma_eq N hq0 hq1 hm hm1]
    exact lintegral_dens_le _ (measurable_sigDens N hqm) Q hρQ g
  have hpsd : ∀ a : ℝ, 0 ≤ a → ∀ F : OneParticle d → ℝ, Measurable F →
      Integrable (fun z => F z ^ 2) (bulkSigma d N q) →
      0 ≤ kform (bulkSigma d N q) (fun z v => a * euG s b z v) F F := by
    intro a ha F hFm hF2
    rw [bulkSigma_eq N hq0 hq1 hm hm1] at hF2 ⊢
    have hmemF : MemLp F 2 (volume.withDensity fun x => ENNReal.ofReal (sigDens d N q x)) :=
      (memLp_two_iff_integrable_sq hFm.aestronglyMeasurable).2 hF2
    have h := EuclidKernelPSD.riesz_kernel_psd_L2 hd1 hs hsd (mul_nonneg ha hb.le)
      (measurable_sigDens N hqm) (sigDens_nonneg N hq0 hq1 hm hm1) hρQ (integrable_sigDens N hq1)
      hFm.aestronglyMeasurable hmemF
    have heq : (fun p : OneParticle d × OneParticle d => F p.1 * (a * euG s b p.1 p.2) * F p.2) =
        fun p => F p.1 * ((a * b) * ‖p.1 - p.2‖ ^ (-s)) * F p.2 := by
      funext p; unfold euG; ring
    simp only [kform]
    rw [heq]
    exact h.2
  -- the split on `P^Ω(𝒜_N)`
  by_cases hA : cubeLaw d N s b β q (admPi d N s K u M) = 0
  · have h0 : starLaw d N s b β K u M q = 0 := by
      rw [EuclidBulkCore.starLaw]; exact ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hA
    rw [EuclidBulkCore.replJ, h0]
    simp
  have hΩ := refLaw_cube_ne_zero N hq0 hq1 hm hm1
  obtain ⟨c, hc, hstar⟩ := starLaw_eq_Pstar hd1 hNge hs hb hβ0 hq0 hq1 hΩ hA
  have hcubeF : IsFiniteMeasure (cubeLaw d N s b β q) := by
    have := TagEuclid.referenceLaw_isProbability q hq0 hq1
    unfold EuclidBulkCore.cubeLaw; infer_instance
  have : IsProbabilityMeasure (Pstar (bulkSigma d N q) fun X : Fin N → OneParticle d =>
      c * gibbsRho (euG s b) (β / N) (eadm d s K u M N) X) := by
    rw [← hstar, EuclidBulkCore.starLaw]; exact cond_isProbabilityMeasure hA
  have hcore := eu_gap_core hd hs hsd hb.le (bulkSigma d N q) Q hQ hσQ hpsd K u hKpos hu hud
    M N hM hNpos B β hβ0 hβB hK1 hK2 hK3 hN1 hN2 hN3 c hc f hfm C hC
  rw [replJ_eq_form hNge hs hb.le hβ0 c hc hstar f hfm C hC, hstar]
  set V := Var[f; Pstar (bulkSigma d N q) fun X : Fin N → OneParticle d =>
    c * gibbsRho (euG s b) (β / N) (eadm d s K u M N) X]
  calc V = 8 / e * (e / 8 * V) := by field_simp
    _ ≤ 8 / e * _ := mul_le_mul_of_nonneg_left hcore (by positivity)

end RieszPoincare.Providers.EuclidReplGap
