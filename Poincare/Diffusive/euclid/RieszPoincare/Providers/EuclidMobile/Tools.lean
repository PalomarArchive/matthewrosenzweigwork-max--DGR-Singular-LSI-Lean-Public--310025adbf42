import RieszPoincare.Providers.EuclidMobile.Interfaces

/-!
# Tools for `pr:euclidean-bulk#mobile-block-poincare` (E-22)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart).

* `measurable_lintegral_tagLaw`: `X ↦ ∫⁻ φ(X, z) dν_Y(z)` is measurable;
* `tagLaw_le_smul`: `ν_Y ≤ e^{A₀} σ` for every exterior (L2286–L2289: Jensen, `Z_Y ≥ e^{-CB}`);
* `density_ratio'`: the one-body density varies by at most `e` on `B̄(c_C, d T l)` for `N` large
  (L2438, "any fixed multiple enlargement");
* `volume_supCube`, `sigma_supCube_le`: `σ(Q) ≤ e² (2ρ/l)^d σ(C)` for `C ⊆ Q` (bounded ratio);
* `exists_stable`: the pigeonhole behind the first empty annulus (L2491–L2492);
* `cube_step` (L2493–L2495): splitting the endpoint difference around a comparison function `m`
  not depending on `x_i`, both halves are identified by the slot disintegration, so
  `E[R 1_Q(x_i) ∫_Q |f(X) - f(X^{i→z})|² dν_Y(z)] ≤ 4 sup ν_Y(Q) E[R 1_Q(x_i) |f - m|²]`
  (the source's `E_μ[Var_{μ_i} f] ≤ Var_μ f` step, with the constant `4`).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Metric
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.EuclidMobile

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.EuclidBulkCore
  RieszPoincare.Providers.EuclidCondVar

variable {d N : ℕ}

/-! ### Measurability of tagged integrals -/

lemma measurable_lintegral_tagLaw {q : OneParticle d → ℝ} [IsFiniteMeasure (bulkSigma d N q)]
    (s b β : ℝ) (i : Fin N) {φ : (Fin N → OneParticle d) × OneParticle d → ℝ≥0∞}
    (hφ : Measurable φ) :
    Measurable fun X => ∫⁻ z, φ (X, z) ∂tagLaw d N s b β q i X := by
  have hρ : Measurable fun p : (Fin N → OneParticle d) × OneParticle d =>
      ENNReal.ofReal (Real.exp (-tagPot s b β i p.1 p.2) / tagZ d N s b β q i p.1) :=
    ENNReal.measurable_ofReal.comp ((measurable_tagPot s b β i).neg.exp.div
      ((measurable_tagZ' s b β i).comp measurable_fst))
  have h : ∀ X, ∫⁻ z, φ (X, z) ∂tagLaw d N s b β q i X = ∫⁻ z,
      ENNReal.ofReal (Real.exp (-tagPot s b β i X z) / tagZ d N s b β q i X) * φ (X, z)
        ∂bulkSigma d N q := by
    intro X
    unfold tagLaw
    exact lintegral_withDensity_eq_lintegral_mul _
      (hρ.comp (f := fun z => (X, z)) (by fun_prop)) (hφ.comp (f := fun z => (X, z)) (by fun_prop))
  simp_rw [h]
  exact (hρ.mul hφ).lintegral_prod_right'

/-! ### `ν_Y ≤ e^{A₀} σ` -/

/-- **Upper bound of the tagged law** (L2286–L2289): `Z_Y ≥ e^{-A₀}`, hence `ν_Y ≤ e^{A₀} σ`,
for every exterior (no admissibility). -/
lemma tagLaw_le_smul {s b u : ℝ} {𝒬 : Set (OneParticle d → ℝ)} {qh Cg CP m : ℝ}
    (hset : BulkSetting d s b u 𝒬 qh Cg CP m) (B : ℝ) :
    ∃ A₀ : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B → ∀ q ∈ 𝒬,
      ∀ (i : Fin N) (X : Fin N → OneParticle d) (T : Set (OneParticle d)), MeasurableSet T →
        tagLaw d N s b β q i X T ≤ ENNReal.ofReal (Real.exp A₀) * bulkSigma d N q T := by
  obtain ⟨hd2, hs, hsd, hb, -, -, hm, hF⟩ := hset
  have hd : 1 ≤ d := by omega
  set B' := max B 0
  set Iq := ∫ w, (ball (0 : OneParticle d) 1).indicator (fun w => qh * ‖w‖ ^ (-s)) w
  set Arow := max ((Iq + 1) / m) 0
  set A₀ := B' * b * Arow
  have hA₀0 : 0 ≤ A₀ := by positivity
  refine ⟨A₀, fun N hN β hβ hβB q hq i X T hT => ?_⟩
  obtain ⟨hq0, hq1, -⟩ := hF.1 q hq
  have hqm := measurable_q_of_family hF hq
  have hqh := hF.2.1 q hq
  have hσ := isProbability_bulkSigma hm hF hq N
  have := RieszPoincare.Providers.TagEuclid.referenceLaw_isProbability q (fun x => (hq0 x).le) hq1
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set σ := bulkSigma d N q with hσdef
  set U : OneParticle d → ℝ := fun z => tagPot s b β i X z with hU
  have hUm : Measurable U :=
    (measurable_tagPot s b β i).comp (f := fun z => (X, z)) (by fun_prop)
  have hU0 : ∀ z, 0 ≤ U z := fun z => tagPot_nonneg' hb.le hβ i X z
  set a : ℝ := β / N * b with ha
  have ha0 : 0 ≤ a := by positivity
  have hmk : ∀ y : OneParticle d, Measurable fun z : OneParticle d =>
      ENNReal.ofReal (‖z - y‖ ^ (-s)) :=
    fun y => ENNReal.measurable_ofReal.comp
      ((continuous_id.sub continuous_const).norm.measurable.pow_const _)
  have hUz : ∀ z, ENNReal.ofReal (U z) =
      ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal a * ENNReal.ofReal (‖z - X j‖ ^ (-s)) := by
    intro z
    simp only [hU, tagPot, euG, Finset.mul_sum]
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ =>
      mul_nonneg (div_nonneg hβ hNr.le) (mul_nonneg hb.le (Real.rpow_nonneg (norm_nonneg _) _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ENNReal.ofReal_mul ha0, ha, mul_assoc]
  have hcard : (((Finset.univ.erase i).card : ℕ) : ℝ) ≤ N := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.sub_le N 1
  have hrow : ∀ y, ∫⁻ z, ENNReal.ofReal (‖z - y‖ ^ (-s)) ∂σ ≤ ENNReal.ofReal Arow := by
    intro y
    have h1 := sigma_setLIntegral_le hq1 hqm N MeasurableSet.univ (hmk y)
    rw [Measure.restrict_univ, Measure.restrict_univ] at h1
    refine h1.trans ?_
    calc (refLaw q (openCube d (bulkRadius N)))⁻¹ *
          ∫⁻ z, ENNReal.ofReal (q z) * ENNReal.ofReal (‖z - y‖ ^ (-s))
        ≤ ENNReal.ofReal (1 / m) * ENNReal.ofReal (Iq + 1) :=
          mul_le_mul' (inv_refLaw_le hm N (refLaw_real_ge hF hq N))
            (lintegral_q_riesz_le hd hs.le hsd (fun x => (hq0 x).le) hq1 hqh y)
      _ = ENNReal.ofReal ((Iq + 1) / m) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
      _ ≤ ENNReal.ofReal Arow := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hUσ : ∫⁻ z, ENNReal.ofReal (U z) ∂σ ≤ ENNReal.ofReal A₀ * σ Set.univ := by
    simp_rw [hUz]
    rw [lintegral_finsetSum _ fun j _ => (hmk (X j)).const_mul _, measure_univ, mul_one]
    calc ∑ j ∈ Finset.univ.erase i, ∫⁻ z, ENNReal.ofReal a * ENNReal.ofReal (‖z - X j‖ ^ (-s)) ∂σ
        = ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal a *
            ∫⁻ z, ENNReal.ofReal (‖z - X j‖ ^ (-s)) ∂σ :=
          Finset.sum_congr rfl fun j _ => lintegral_const_mul _ (hmk (X j))
      _ ≤ ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (a * Arow) :=
          Finset.sum_le_sum fun j _ => by
            rw [ENNReal.ofReal_mul ha0]; exact mul_le_mul_of_nonneg_left (hrow (X j)) zero_le
      _ = ENNReal.ofReal (((Finset.univ.erase i).card : ℕ) * (a * Arow)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal A₀ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hβ' : β ≤ B' := hβB.trans (le_max_left _ _)
          have hArow : 0 ≤ Arow := le_max_right _ _
          calc (((Finset.univ.erase i).card : ℕ) : ℝ) * (a * Arow) ≤ N * (a * Arow) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = β * b * Arow := by rw [ha]; field_simp
            _ ≤ A₀ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβ' hb.le) hArow
  have hexpU : Integrable (fun z => Real.exp (-U z)) σ :=
    integrable_of_abs_le σ hUm.neg.exp (C := 1) fun z => by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.2 (by linarith [hU0 z])
  have hZeq : ENNReal.ofReal (tagZ d N s b β q i X) =
      ∫⁻ z, ENNReal.ofReal (Real.exp (-U z)) ∂σ :=
    ofReal_integral_eq_lintegral_ofReal hexpU (ae_of_all _ fun z => (Real.exp_pos _).le)
  have hZlo : Real.exp (-A₀) ≤ tagZ d N s b β q i X := by
    have h := lintegral_exp_neg_ge σ hUm hU0 hA₀0 hUσ
    rw [measure_univ, mul_one, ← hZeq] at h
    exact (ENNReal.ofReal_le_ofReal_iff (tagZ_nonneg' s b β q i X)).1 h
  have hZpos : 0 < tagZ d N s b β q i X := lt_of_lt_of_le (Real.exp_pos _) hZlo
  rw [tagLaw, withDensity_apply _ hT, ← setLIntegral_const]
  refine setLIntegral_mono' hT fun z _ => ENNReal.ofReal_le_ofReal ?_
  calc Real.exp (-U z) / tagZ d N s b β q i X ≤ 1 / tagZ d N s b β q i X :=
        div_le_div_of_nonneg_right (Real.exp_le_one_iff.2 (by linarith [hU0 z])) hZpos.le
    _ ≤ 1 / Real.exp (-A₀) := one_div_le_one_div_of_le (Real.exp_pos _) hZlo
    _ = Real.exp A₀ := by rw [Real.exp_neg, one_div, inv_inv]

/-! ### Density ratio on enlarged balls -/

/-- For `N` large, `q` varies by at most `e` on `B̄(c_C, d T l)` for every box cell `C`. -/
theorem density_ratio' {s b u : ℝ} {𝒬 : Set (OneParticle d → ℝ)} {qh Cg CP m : ℝ}
    (hset : BulkSetting d s b u 𝒬 qh Cg CP m) (D T : ℕ) (hT : 1 ≤ T) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ q ∈ 𝒬,
      ∀ κ ∈ cellBox d (bulkRadius N) (gridLevel s N + D),
      ∀ z ∈ closedBall (cellCenter (gridLevel s N + D) κ) (d * (T * side (gridLevel s N + D))),
      ∀ w ∈ closedBall (cellCenter (gridLevel s N + D) κ) (d * (T * side (gridLevel s N + D))),
        q z ≤ Real.exp 1 * q w := by
  obtain ⟨hd, hs, -, -, -, -, -, hF⟩ := hset
  set Cg' := max Cg 0
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨N₀, -, hN₀⟩ := eventually_radius_side (d := d) hs D
    (K₁ := Cg' * (T : ℝ) ^ 2) (by positivity)
  refine ⟨N₀, fun N hN q hq κ hκ z hz w hw => ?_⟩
  set L := gridLevel s N + D
  set l := side L
  set c := cellCenter L κ
  set R := (bulkRadius N : ℝ)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hl0 := side_pos L
  have hl1 := side_le_one L
  obtain ⟨hq0, -, hlip⟩ := hF.1 q hq
  set Lc := Cg' * (1 + d * R + d * T)
  have hcR : ‖c‖ ≤ d * R := norm_cellCenter_le hκ
  have hL : ∀ᵐ x, x ∈ closedBall c (d * (T * l)) →
      ‖fderiv ℝ (fun y => Real.log (q y)) x‖ ≤ Lc := by
    filter_upwards [hF.2.2.2.1 q hq] with x hx hxS
    rw [← norm_gradient_eq']
    have hxn : ‖x‖ ≤ d * R + d * T := by
      have := norm_sub_norm_le x c
      rw [mem_closedBall, dist_eq_norm] at hxS
      have : (d : ℝ) * (T * l) ≤ d * T := by
        have := mul_le_mul_of_nonneg_left hl1 (show (0 : ℝ) ≤ T by positivity)
        nlinarith
      linarith
    refine hx.trans ((mul_le_mul_of_nonneg_right (le_max_left Cg 0) (by positivity)).trans ?_)
    exact mul_le_mul_of_nonneg_left (by linarith) (le_max_right Cg 0)
  have hint : (interior (closedBall c (d * (T * l)))).Nonempty :=
    ⟨c, ball_subset_interior_closedBall (mem_ball_self (by positivity))⟩
  have hosc := RieszPoincare.EuclidKernelPSD.abs_sub_le_of_ae_norm_fderiv_le
    (convex_closedBall c (d * (T * l))) hint hlip hL hz hw
  have hzw : ‖z - w‖ ≤ 2 * d * T * l := by
    rw [mem_closedBall, dist_eq_norm] at hz hw
    have := norm_sub_le (z - c) (w - c)
    rw [show z - c - (w - c) = z - w by abel] at this
    linarith [norm_sub_rev w c]
  have hL0 : 0 ≤ Lc := by positivity
  have hLc : Lc ≤ T * (Cg' * (1 + d * R + d)) := by
    have hR0 : 0 ≤ R := Nat.cast_nonneg _
    have hC0 : 0 ≤ Cg' := le_max_right _ _
    have h1 := mul_nonneg (sub_nonneg.2 hT1) (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hR0)
    have : 1 + d * R + d * T ≤ T * (1 + d * R + d) := by nlinarith
    calc Lc = Cg' * (1 + d * R + d * T) := rfl
      _ ≤ Cg' * (T * (1 + d * R + d)) := mul_le_mul_of_nonneg_left this hC0
      _ = T * (Cg' * (1 + d * R + d)) := by ring
  have h1 : Real.log (q z) - Real.log (q w) ≤ 1 := by
    have := hN₀ N hN
    calc Real.log (q z) - Real.log (q w) ≤ |Real.log (q z) - Real.log (q w)| := le_abs_self _
      _ ≤ Lc * ‖z - w‖ := hosc
      _ ≤ (T * (Cg' * (1 + d * R + d))) * (2 * d * T * l) :=
          mul_le_mul hLc hzw (norm_nonneg _) (by positivity)
      _ = Cg' * (T : ℝ) ^ 2 * (1 + d * R + d) * (2 * d * l) := by ring
      _ ≤ 1 := this
  calc q z = Real.exp (Real.log (q z)) := (Real.exp_log (hq0 z)).symm
    _ ≤ Real.exp (1 + Real.log (q w)) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp 1 * q w := by rw [Real.exp_add, Real.exp_log (hq0 w)]

/-! ### Volumes and the mass ratio `σ(Q) / σ(C)` -/

lemma measurableSet_supCube (c : OneParticle d) (ρ : ℝ) : MeasurableSet (supCube c ρ) := by
  have : supCube c ρ = ⋂ k, (fun x : OneParticle d => x k) ⁻¹' Set.Ioo (c k - ρ) (c k + ρ) := by
    ext x; simp only [supCube, abs_lt, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_Ioo]
    exact forall_congr' fun k => by constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [this]
  exact MeasurableSet.iInter fun k =>
    ((measurable_pi_apply k).comp (PiLp.continuous_ofLp 2 _).measurable) measurableSet_Ioo

lemma volume_supCube (c : OneParticle d) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (supCube c ρ) = ENNReal.ofReal ((2 * ρ) ^ d) := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (measurableSet_supCube c ρ).nullMeasurableSet]
  have : (WithLp.toLp 2 : (Fin d → ℝ) → OneParticle d) ⁻¹' supCube c ρ =
      Set.univ.pi fun k => Set.Ioo (c k - ρ) (c k + ρ) := by
    ext x
    simp only [supCube, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_Ioo, abs_lt]
    exact forall_congr' fun k => by constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [this, volume_pi_pi]
  simp only [Real.volume_Ioo, show ∀ k, c k + ρ - (c k - ρ) = 2 * ρ from fun k => by ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

lemma mem_closedBall_of_coord {c x : OneParticle d} {r : ℝ} (hx : ∀ k, |x k - c k| ≤ r) :
    x ∈ closedBall c (d * r) := by
  rw [mem_closedBall, dist_eq_norm]
  exact norm_le_coord' fun k => by simpa only [PiLp.sub_apply] using hx k

/-- The sup-cube of half-side `l/2` about the center of a box cell lies in the cell and in `Ω`. -/
lemma supCube_half_subset {R L : ℕ} {κ : Fin d → ℤ} (hκ : κ ∈ cellBox d R L) :
    supCube (cellCenter L κ) (side L / 2) ⊆ dyadicCell d L κ ∩ openCube d (R : ℝ) := by
  set l := side L
  have hl : 0 < l := side_pos L
  have h2 : (2 : ℝ) ^ L * l = 1 := by unfold l side; exact mul_inv_cancel₀ (by positivity)
  intro x hx
  unfold cellBox at hκ
  rw [Fintype.mem_piFinset] at hκ
  have hk : ∀ k, (κ k : ℝ) * l < x k ∧ x k < ((κ k : ℝ) + 1) * l := by
    intro k
    have := abs_lt.1 (hx k)
    simp only [cellCenter, PiLp.toLp_apply] at this
    constructor <;> nlinarith [this.1, this.2]
  refine ⟨?_, fun k => ?_⟩
  · show dyadicIndex L x = κ
    funext k
    simp only [dyadicIndex]
    rw [Int.floor_eq_iff]
    obtain ⟨h1, h3⟩ := hk k
    have hp : (0 : ℝ) < 2 ^ L := by positivity
    have e1 : (2 : ℝ) ^ L * ((κ k : ℝ) * l) = κ k := by rw [mul_left_comm, h2, mul_one]
    have e2 : (2 : ℝ) ^ L * (((κ k : ℝ) + 1) * l) = κ k + 1 := by rw [mul_left_comm, h2, mul_one]
    constructor
    · have := mul_le_mul_of_nonneg_left h1.le hp.le
      linarith
    · have := mul_lt_mul_of_pos_left h3 hp
      linarith
  · obtain ⟨h1, h3⟩ := hk k
    have hb := Finset.mem_Ico.1 (hκ k)
    have hb1 : -((R : ℝ) * 2 ^ L) ≤ κ k := by exact_mod_cast hb.1
    have hb2 : (κ k : ℝ) + 1 ≤ R * 2 ^ L := by exact_mod_cast hb.2
    have e1 : (R : ℝ) * 2 ^ L * l = R := by rw [mul_assoc, h2, mul_one]
    rw [abs_lt]
    constructor
    · nlinarith
    · nlinarith

/-- **Mass ratio** (L2438, L2494): if `q` varies by at most `e` on a ball `B̄(c, r)` containing
the cube `supCube c ρ` and the cube `supCube c (l/2)` (inside the cell `C`), then
`σ(supCube c ρ) ≤ e² (2ρ/l)^d σ(C)`. -/
lemma sigma_supCube_le {q : OneParticle d → ℝ} (hq0 : ∀ x, 0 < q x) (hq1 : ∫ x, q x = 1)
    (N L : ℕ) {κ : Fin d → ℤ} (hκ : κ ∈ cellBox d (bulkRadius N) L) {ρ r : ℝ} (hρ : 0 ≤ ρ)
    (hr : 0 ≤ r)
    (hQr : ∀ x ∈ supCube (cellCenter L κ) ρ, x ∈ closedBall (cellCenter L κ) r)
    (hCr : ∀ x ∈ supCube (cellCenter L κ) (side L / 2), x ∈ closedBall (cellCenter L κ) r)
    (hratio : ∀ z ∈ closedBall (cellCenter L κ) r, ∀ w ∈ closedBall (cellCenter L κ) r,
      q z ≤ Real.exp 1 * q w) :
    bulkSigma d N q (supCube (cellCenter L κ) ρ) ≤
      ENNReal.ofReal (Real.exp 1 ^ 2 * (2 * ρ / side L) ^ d) *
        bulkSigma d N q (dyadicCell d L κ) := by
  set c := cellCenter L κ
  set Ω := openCube d (bulkRadius N : ℝ)
  set l := side L
  have hl : 0 < l := side_pos L
  have hQm := measurableSet_supCube c ρ
  have hHm := measurableSet_supCube c (l / 2)
  have hΩm : MeasurableSet Ω := measurableSet_openCube _
  have hc : c ∈ closedBall c r := mem_closedBall_self hr
  have hqc := hq0 c
  set c₀ := (refLaw q Ω)⁻¹
  have hσ : ∀ T, bulkSigma d N q T = c₀ * refLaw q (Ω ∩ T) := fun T => by
    rw [bulkSigma, cond_apply hΩm]
  have hup : bulkSigma d N q (supCube c ρ) ≤
      c₀ * ENNReal.ofReal (Real.exp 1 * q c * (2 * ρ) ^ d) := by
    rw [hσ]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    refine (measure_mono Set.inter_subset_right).trans ?_
    rw [refLaw_eq_withDensity hq1, withDensity_apply _ hQm]
    calc ∫⁻ x in supCube c ρ, ENNReal.ofReal (q x)
        ≤ ∫⁻ _x in supCube c ρ, ENNReal.ofReal (Real.exp 1 * q c) :=
          setLIntegral_mono' hQm fun x hx => ENNReal.ofReal_le_ofReal (hratio x (hQr x hx) c hc)
      _ = _ := by
          rw [setLIntegral_const, volume_supCube c hρ, ← ENNReal.ofReal_mul (by positivity)]
  have hlo : c₀ * ENNReal.ofReal (q c / Real.exp 1 * l ^ d) ≤
      bulkSigma d N q (dyadicCell d L κ) := by
    have hsub := supCube_half_subset (d := d) hκ
    rw [hσ]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    refine le_trans ?_ (measure_mono fun x hx => ⟨(hsub hx).2, (hsub hx).1⟩)
    rw [refLaw_eq_withDensity hq1, withDensity_apply _ hHm]
    calc ENNReal.ofReal (q c / Real.exp 1 * l ^ d)
        = ∫⁻ _x in supCube c (l / 2), ENNReal.ofReal (q c / Real.exp 1) := by
          rw [setLIntegral_const, volume_supCube c (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
      _ ≤ ∫⁻ x in supCube c (l / 2), ENNReal.ofReal (q x) :=
          setLIntegral_mono' hHm fun x hx => ENNReal.ofReal_le_ofReal (by
            rw [div_le_iff₀ (Real.exp_pos 1)]
            have := hratio c hc x (hCr x hx)
            linarith)
  refine hup.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo zero_le)
  rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq ?_
  congr 2
  have hl' : l ^ d ≠ 0 := pow_ne_zero d hl.ne'
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  rw [div_pow]
  field_simp

/-! ### The first empty annulus -/

/-- **Pigeonhole**: an increasing family of finsets with `|T_{m+1}| ≤ m` is stable at some
`j ≤ m`. -/
lemma exists_stable {α : Type*} [DecidableEq α] (T : ℕ → Finset α)
    (hmono : ∀ j, T j ⊆ T (j + 1)) (m : ℕ) (hcard : (T (m + 1)).card ≤ m) :
    ∃ j ≤ m, T (j + 1) ⊆ T j := by
  by_contra h
  push Not at h
  have key : ∀ j ≤ m + 1, j ≤ (T j).card := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 : T j ⊂ T (j + 1) := ⟨hmono j, h j (by omega)⟩
      have := Finset.card_lt_card h2
      omega
  have := key (m + 1) le_rfl
  omega

end RieszPoincare.Providers.EuclidMobile
