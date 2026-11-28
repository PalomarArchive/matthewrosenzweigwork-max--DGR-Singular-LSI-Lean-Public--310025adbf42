import RieszPoincare.Providers.FixedNTens.Steps
import RieszPoincare.Providers.WholeSpaceBulk.Interfaces
import RieszPoincare.Providers.BoundedProfile.MollifyReference

/-!
# Fixed-`n` tensorization on all of space (lane E-38)

Proof of `WholeSpaceBulk.FixedNTensorizationStmt` (`thm:boundedprofile#heat-bath-minorization`
with the variance identities, source L3712–L3747) by the kernel-free single-sweep route of


1. `Var_P f = ½ ∫∫ |f(X) − f(X')|² dP dP` (`ofReal_variance_eq_half_lintegral`);
2. `|f(X) − f(X')|² ≤ 4 (a(X) + a(X'))`, `a(X) = ∫_{G(X)} |f(X) − f(Z)|² dσ^n(Z)`, because
   `σ^n(G(X) ∩ G(X')) ≥ 1/2` (`measure_goodSet_inter_ge`);
3. telescoping along `X → (Z₁, X_{≥2}) → … → Z` (`sq_sub_le_path`);
4. per label `k`: weight comparison (`gasW_le_path`) and the path step law
   (`lintegral_pathPt`) bound the `k`-th step by `e^K ∫ w_{-k} D_k`, where
   `D_k = ∫∫ e^{-U}(x) e^{-U}(y) |f(·^{k→x}) − f(·^{k→y})|² dσ dσ = 2 Z² Var_{ν} ≤ 2 Z Var_ν`
   (`lintegral_tilt_variance`, `Z ≤ 1`), which integrates to `2 E_P[Var(f | X_{-k})]`.

Constant: `c = 1 / (8 n e^{K})`, `K = B (n+1) b_{d,s} r^{-s}`, `r = r(n, d, L)`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.FixedNTens

open RieszPoincare.Providers.TagEuclid RieszPoincare.Providers.EuclidBulk
open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.WholeSpaceBulk
open RieszPoincare.Providers.EuclidBulkCore (cfgOf ofCfg euG)

variable {d : ℕ}

/-! ### The tilted one-label law -/

section Tilt

variable {α : Type*} [MeasurableSpace α]

/-- **Tilted variance identity.** For `ν = t σ / ∫ t dσ` (`0 < t ≤ 1`),
`∫∫ t(x) t(y) |G(x) − G(y)|² dσ dσ = 2 (∫ t dσ)² Var_ν G`. -/
theorem lintegral_tilt_variance (σ : Measure α) [IsProbabilityMeasure σ] {t : α → ℝ}
    (ht : Measurable t) (ht0 : ∀ x, 0 < t x) (ht1 : ∀ x, t x ≤ 1) {G : α → ℝ}
    (hG : Measurable G) {M : ℝ} (hM : ∀ x, |G x| ≤ M) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (t x) * (ENNReal.ofReal (t y) *
        ENNReal.ofReal ((G x - G y) ^ 2)) ∂σ ∂σ =
      2 * (∫⁻ x, ENNReal.ofReal (t x) ∂σ) * (∫⁻ x, ENNReal.ofReal (t x) ∂σ) *
        ENNReal.ofReal (variance G (σ.withDensity fun z => ENNReal.ofReal (t z / ∫ x, t x ∂σ))) := by
  set Z := ∫ x, t x ∂σ with hZdef
  have hti : Integrable t σ :=
    Integrable.of_bound ht.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (ht0 x)]; exact ht1 x)
  have hZ : 0 < Z := by
    rw [hZdef, integral_pos_iff_support_of_nonneg (fun x => (ht0 x).le) hti]
    have : Function.support t = Set.univ := Set.eq_univ_of_forall fun x => (ht0 x).ne'
    rw [this, measure_univ]; exact one_pos
  have hzeta : ∫⁻ x, ENNReal.ofReal (t x) ∂σ = ENNReal.ofReal Z :=
    (ofReal_integral_eq_lintegral_ofReal hti
      (Filter.Eventually.of_forall fun x => (ht0 x).le)).symm
  set z := ENNReal.ofReal Z with hzdef
  have hz0 : z ≠ 0 := (ENNReal.ofReal_pos.2 hZ).ne'
  have hzt : z ≠ ⊤ := ENNReal.ofReal_ne_top
  set ν := σ.withDensity fun x => ENNReal.ofReal (t x / Z) with hνdef
  have hdm : Measurable fun x => ENNReal.ofReal (t x / Z) := (ht.div_const Z).ennreal_ofReal
  have hlin : ∀ F : α → ℝ≥0∞, ∫⁻ x, F x ∂ν = z⁻¹ * ∫⁻ x, ENNReal.ofReal (t x) * F x ∂σ := by
    intro F
    rw [hνdef, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hdm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hz0)]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_div_of_pos hZ, div_eq_mul_inv]
    ring
  haveI : IsProbabilityMeasure ν := by
    constructor
    have h := hlin fun _ => 1
    simp only [mul_one, lintegral_one] at h
    rw [h, hzeta, ENNReal.inv_mul_cancel hz0 hzt]
  have hV := ofReal_variance_eq_half_lintegral ν hG hM
  rw [hlin] at hV
  have hin : ∀ x, ENNReal.ofReal (t x) * ∫⁻ y, ENNReal.ofReal ((G x - G y) ^ 2) ∂ν =
      z⁻¹ * ∫⁻ y, ENNReal.ofReal (t x) * (ENNReal.ofReal (t y) *
        ENNReal.ofReal ((G x - G y) ^ 2)) ∂σ := by
    intro x
    rw [hlin, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    ring
  simp_rw [hin] at hV
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hz0)] at hV
  rw [hV, hzeta]
  set D := ∫⁻ x, ∫⁻ y, ENNReal.ofReal (t x) * (ENNReal.ofReal (t y) *
    ENNReal.ofReal ((G x - G y) ^ 2)) ∂σ ∂σ
  have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hzz : z * z⁻¹ = 1 := ENNReal.mul_inv_cancel hz0 hzt
  calc D = (2 * 2⁻¹) * (z * z⁻¹) * (z * z⁻¹) * D := by rw [h2, hzz]; ring
    _ = 2 * z * z * (2⁻¹ * (z⁻¹ * (z⁻¹ * D))) := by ring

end Tilt

/-! ### Carrier bridges -/

/-- `e^{-U_{Y'}(z)}` with `U_{Y'}(z) = θ ∑_j b_{d,s} |z − y_j|^{-s}`. -/
noncomputable def tagT (s bds θ : ℝ) {m : ℕ} (Y' : Fin m → OneParticle d) (z : OneParticle d) :
    ℝ :=
  Real.exp (-(θ * ∑ j, rieszG s bds z (Y' j)))

lemma measurable_tagT (s bds θ : ℝ) {m : ℕ} (Y' : Fin m → OneParticle d) :
    Measurable (tagT s bds θ Y') := by
  unfold tagT rieszG
  refine (measurable_const.mul (Finset.measurable_sum _ fun j _ => ?_)).neg.exp
  exact measurable_const.mul ((measurable_id.sub measurable_const).norm.pow_const _)

lemma tagT_pos (s bds θ : ℝ) {m : ℕ} (Y' : Fin m → OneParticle d) (z : OneParticle d) :
    0 < tagT s bds θ Y' z := Real.exp_pos _

lemma tagT_le_one {s bds θ : ℝ} (hb : 0 ≤ bds) (hθ : 0 ≤ θ) {m : ℕ}
    (Y' : Fin m → OneParticle d) (z : OneParticle d) : tagT s bds θ Y' z ≤ 1 := by
  unfold tagT
  rw [Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg hθ (Finset.sum_nonneg fun j _ => rieszG_nonneg hb _ _)

lemma cfgOf_eq_configEquiv {N : ℕ} (Y : Fin N → OneParticle d) :
    cfgOf Y = configEquiv d N Y := (configEquiv_apply Y).symm

lemma ofCfg_configEquiv {N : ℕ} (Y : Fin N → OneParticle d) : ofCfg (configEquiv d N Y) = Y :=
  funext fun i => particlePosition_configEquiv Y i

lemma sum_erase_eq_sum_succAbove {m : ℕ} (k : Fin (m + 1)) (F : Fin (m + 1) → ℝ) :
    ∑ j ∈ Finset.univ.erase k, F j = ∑ j : Fin m, F (k.succAbove j) := by
  have h1 := Fin.sum_univ_succAbove F k
  have h2 := Finset.add_sum_erase Finset.univ F (Finset.mem_univ k)
  linarith

/-- The conditional variance of the frozen interface at a configuration `ins k x Y'`. -/
theorem wsTagVar_ins {m : ℕ} (s bds β : ℝ) (b : OneParticle d → ℝ)
    (f : ParticleConfig d (m + 1) → ℝ) (k : Fin (m + 1)) (x : OneParticle d)
    (Y' : Fin m → OneParticle d) :
    wsTagVar s bds β b f k (configEquiv d (m + 1) (ins k x Y')) =
      variance (fun z => f (configEquiv d (m + 1) (ins k z Y')))
        ((bpRef b).withDensity fun z => ENNReal.ofReal
          (tagT s bds (β / ((m + 1 : ℕ) : ℝ)) Y' z /
            ∫ z', tagT s bds (β / ((m + 1 : ℕ) : ℝ)) Y' z' ∂bpRef b)) := by
  have hpot : ∀ z, wsTagPot s bds β k (configEquiv d (m + 1) (ins k x Y')) z =
      β / ((m + 1 : ℕ) : ℝ) * ∑ j, rieszG s bds z (Y' j) := by
    intro z
    unfold wsTagPot
    rw [sum_erase_eq_sum_succAbove k]
    simp only [particlePosition_configEquiv, ins_apply_succAbove]
    rfl
  have hupd : ∀ z, cfgUpdate (configEquiv d (m + 1) (ins k x Y')) k z =
      configEquiv d (m + 1) (ins k z Y') := by
    intro z
    unfold cfgUpdate
    rw [ofCfg_configEquiv, update_ins, cfgOf_eq_configEquiv]
  unfold wsTagVar wsTagLaw wsTagZ
  simp only [hpot, hupd, tagT]

/-- Integrals against `bpLaw` in terms of the gas weight on labelled positions. -/
theorem lintegral_bpLaw (hd : 0 < d) {N : ℕ} {s bds β : ℝ} (hs : 0 < s) (hb : 0 < bds)
    (hβ : 0 ≤ β) {b : OneParticle d → ℝ} (hint : ∫ x, Real.exp (b x) = 1)
    (F : ParticleConfig d N → ℝ≥0∞) :
    ∫⁻ X, F X ∂bpLaw d N s bds β b =
      ENNReal.ofReal (GibbsPartition (N := N) (bpRef b) s (s * bds * β) 0)⁻¹ *
        ∫⁻ Y, gasW (rieszG s bds) (β / N) Y * F (configEquiv d N Y)
          ∂(Measure.pi fun _ : Fin N => bpRef b) := by
  haveI : IsProbabilityMeasure (bpRef b) := bpRef_isProbability hd hint
  haveI : NullSingletonClass (bpRef b) :=
    RieszPoincare.Providers.Norm.referenceLaw_nullSingleton hd _ _
  have hZ := (RieszPoincare.Providers.Norm.gibbsLaw_expRef_isProbability (N := N) hd hs
    (by positivity : 0 ≤ s * bds * β) b hint).2.1
  have hwm : Measurable fun X : ParticleConfig d N => ENNReal.ofReal
      ((GibbsPartition (N := N) (bpRef b) s (s * bds * β) 0)⁻¹ *
        InteractionWeight s (s * bds * β) 0 X) :=
    (measurable_const.mul
      (RieszPoincare.Providers.Norm.measurable_interactionWeight _ _)).ennreal_ofReal
  unfold bpLaw GibbsLaw
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hwm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    configurationReference_eq, (configEquiv d N).measurableEmbedding.lintegral_map,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ((interactionWeight_ae hs hb hβ (bpRef b)).mono fun Y hY => ?_)
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hZ.le), hY, mul_assoc]

/-! ### The two per-label bounds -/

lemma gasW_ne_top' {m : ℕ} (s bds θ : ℝ) (Y : Fin m → OneParticle d) :
    gasW (rieszG s bds) θ Y ≠ ⊤ := ENNReal.ofReal_ne_top

section PerLabel

variable {m : ℕ} {s bds θ : ℝ} (σ : Measure (OneParticle d)) [IsProbabilityMeasure σ]
  (h : (Fin (m + 1) → OneParticle d) → ℝ) (k : Fin (m + 1))

/-- `D_k(Y') = ∫∫ e^{-U}(x) e^{-U}(y) |h(Y'^{k→x}) − h(Y'^{k→y})|² dσ dσ`. -/
noncomputable def stepD (s bds θ : ℝ) (Y' : Fin m → OneParticle d) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, tagW (rieszG s bds) θ x Y' * (tagW (rieszG s bds) θ y Y' *
    ENNReal.ofReal ((h (ins k x Y') - h (ins k y Y')) ^ 2)) ∂σ ∂σ

/-- `Z_{Y'} = ∫ e^{-U_{Y'}} dσ`. -/
noncomputable def stepZ (s bds θ : ℝ) (Y' : Fin m → OneParticle d) : ℝ≥0∞ :=
  ∫⁻ x, tagW (rieszG s bds) θ x Y' ∂σ

lemma gasW_ins (s bds θ : ℝ) (x : OneParticle d) (Y' : Fin m → OneParticle d) :
    gasW (rieszG s bds) θ (ins k x Y') = gasW (rieszG s bds) θ Y' * tagW (rieszG s bds) θ x Y' := by
  rw [gasW_succAbove (rieszG s bds) (rieszG_symm s bds) θ k, ins_comp_succAbove, ins_apply_self]

variable {σ h}

lemma measurable_stepD (hh : Measurable h) (s bds θ : ℝ) :
    Measurable (stepD σ h k s bds θ) := by
  have hT := measurable_tagW (rieszG (d := d) s bds) (measurable_rieszG s bds) θ m
  have hH : Measurable fun q : ((Fin m → OneParticle d) × OneParticle d) × OneParticle d =>
      tagW (rieszG s bds) θ q.1.2 q.1.1 * (tagW (rieszG s bds) θ q.2 q.1.1 *
        ENNReal.ofReal ((h (ins k q.1.2 q.1.1) - h (ins k q.2 q.1.1)) ^ 2)) := by
    refine (hT.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_fst))).mul ((hT.comp (measurable_snd.prodMk
      (measurable_fst.comp measurable_fst))).mul ?_)
    refine (((hh.comp ((measurable_ins k).comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_fst)))).sub (hh.comp ((measurable_ins k).comp
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst))))).pow_const 2).ennreal_ofReal
  exact hH.lintegral_prod_right'.lintegral_prod_right'

lemma measurable_stepZ (s bds θ : ℝ) : Measurable (stepZ (m := m) σ s bds θ) := by
  have hT := measurable_tagW (rieszG (d := d) s bds) (measurable_rieszG s bds) θ m
  exact (hT.comp (measurable_snd.prodMk measurable_fst)).lintegral_prod_right'

/-- **Step bound, left side.** The `k`-th path step, weighted by `w(X) 1_{G(X)}(Z)`, is at most
`e^{K'} ∫ w_{-k}(Y') D_k(Y') dσ^{m}(Y')`. -/
theorem step_left (hh : Measurable h) (hs : 0 ≤ s) (hb : 0 ≤ bds) (hθ : 0 ≤ θ) {r : ℝ}
    (hr : 0 < r) :
    ∫⁻ X, gasW (rieszG s bds) θ X * ∫⁻ Z, (goodSet r X).indicator 1 Z *
        ENNReal.ofReal ((h (pathPt ((k : ℕ) + 1) X Z) - h (pathPt k X Z)) ^ 2)
          ∂(Measure.pi fun _ => σ) ∂(Measure.pi fun _ => σ) ≤
      ENNReal.ofReal (Real.exp (θ * ((((m : ℝ) + 1) ^ 2 + m) * (bds * r ^ (-s))))) *
        ∫⁻ Y', gasW (rieszG s bds) θ Y' * stepD σ h k s bds θ Y'
          ∂(Measure.pi fun _ : Fin m => σ) := by
  classical
  set π := Measure.pi fun _ : Fin (m + 1) => σ with hπ
  set πm := Measure.pi fun _ : Fin m => σ with hπm
  set eK := ENNReal.ofReal (Real.exp (θ * ((((m : ℝ) + 1) ^ 2 + m) * (bds * r ^ (-s)))))
  have hT := measurable_tagW (rieszG (d := d) s bds) (measurable_rieszG s bds) θ m
  have hW := measurable_gasW (rieszG (d := d) s bds) (measurable_rieszG s bds) θ (m + 1)
  let Φ : (Fin (m + 1) → OneParticle d) × OneParticle d → ℝ≥0∞ := fun p =>
    gasW (rieszG s bds) θ p.1 * tagW (rieszG s bds) θ p.2 (fun i => p.1 (k.succAbove i)) *
      ENNReal.ofReal ((h (Function.update p.1 k p.2) - h p.1) ^ 2)
  have hsA : Measurable fun Y : Fin (m + 1) → OneParticle d => fun i => Y (k.succAbove i) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hΦ : Measurable Φ := by
    refine ((hW.comp measurable_fst).mul (hT.comp (measurable_snd.prodMk
      (hsA.comp measurable_fst)))).mul ?_
    exact (((hh.comp measurable_update').sub (hh.comp measurable_fst)).pow_const 2).ennreal_ofReal
  -- step 1–3: pointwise weight comparison
  have h1 : ∀ X, gasW (rieszG s bds) θ X * ∫⁻ Z, (goodSet r X).indicator 1 Z *
      ENNReal.ofReal ((h (pathPt ((k : ℕ) + 1) X Z) - h (pathPt k X Z)) ^ 2) ∂π ≤
      eK * ∫⁻ Z, Φ (pathPt k X Z, Z k) ∂π := by
    intro X
    rw [← lintegral_const_mul' _ _ (gasW_ne_top' s bds θ X),
      ← lintegral_const_mul' eK _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun Z => ?_
    have hw := gasW_le_path hs hb hθ hr k k X Z
    simp only [Φ, ← pathPt_succ]
    calc gasW (rieszG s bds) θ X * ((goodSet r X).indicator 1 Z *
          ENNReal.ofReal ((h (pathPt ((k : ℕ) + 1) X Z) - h (pathPt k X Z)) ^ 2))
        = (gasW (rieszG s bds) θ X * (goodSet r X).indicator 1 Z) *
          ENNReal.ofReal ((h (pathPt ((k : ℕ) + 1) X Z) - h (pathPt k X Z)) ^ 2) := by ring
      _ ≤ (eK * (gasW (rieszG s bds) θ (pathPt k X Z) *
          tagW (rieszG s bds) θ (Z k) fun i => pathPt k X Z (k.succAbove i))) *
          ENNReal.ofReal ((h (pathPt ((k : ℕ) + 1) X Z) - h (pathPt k X Z)) ^ 2) := by
          gcongr
      _ = _ := by ring
  -- step 4–5: path step law and integration of label `k`
  have h2 : ∫⁻ X, ∫⁻ Z, Φ (pathPt k X Z, Z k) ∂π ∂π =
      ∫⁻ x, ∫⁻ Y', ∫⁻ z, Φ (ins k x Y', z) ∂σ ∂πm ∂σ := by
    rw [lintegral_pathPt σ k hΦ]
    exact lintegral_ins σ k hΦ.lintegral_prod_right'
  -- step 6: the integrand after inserting label `k`
  have h3 : ∀ x Y', ∫⁻ z, Φ (ins k x Y', z) ∂σ = gasW (rieszG s bds) θ Y' *
      ∫⁻ z, tagW (rieszG s bds) θ x Y' * (tagW (rieszG s bds) θ z Y' *
        ENNReal.ofReal ((h (ins k x Y') - h (ins k z Y')) ^ 2)) ∂σ := by
    intro x Y'
    rw [← lintegral_const_mul' _ _ (gasW_ne_top' s bds θ Y')]
    refine lintegral_congr fun z => ?_
    simp only [Φ, gasW_ins, ins_comp_succAbove, update_ins]
    rw [show (h (ins k z Y') - h (ins k x Y')) ^ 2 = (h (ins k x Y') - h (ins k z Y')) ^ 2 by
      ring]
    ring
  have hF2 : Measurable fun p : OneParticle d × (Fin m → OneParticle d) =>
      ∫⁻ z, Φ (ins k p.1 p.2, z) ∂σ :=
    (hΦ.comp (((measurable_ins k).comp measurable_fst).prodMk measurable_snd)).lintegral_prod_right'
  have h4 : ∫⁻ x, ∫⁻ Y', ∫⁻ z, Φ (ins k x Y', z) ∂σ ∂πm ∂σ =
      ∫⁻ Y', gasW (rieszG s bds) θ Y' * stepD σ h k s bds θ Y' ∂πm := by
    rw [lintegral_lintegral_swap (f := fun x Y' => ∫⁻ z, Φ (ins k x Y', z) ∂σ)
      hF2.aemeasurable]
    refine lintegral_congr fun Y' => ?_
    simp_rw [h3]
    rw [lintegral_const_mul' _ _ (gasW_ne_top' s bds θ Y')]
    rfl
  calc _ ≤ ∫⁻ X, eK * ∫⁻ Z, Φ (pathPt k X Z, Z k) ∂π ∂π := lintegral_mono h1
    _ = eK * ∫⁻ X, ∫⁻ Z, Φ (pathPt k X Z, Z k) ∂π ∂π :=
        lintegral_const_mul' eK _ ENNReal.ofReal_ne_top
    _ = _ := by rw [h2, h4]

/-- **Step bound, right side.** `∫ w_{-k} D_k ≤ 2 ∫ w(Y) Var(f | Y_{-k}) dσ^{m+1}(Y)`, using
`D_k = 2 Z² Var_ν ≤ 2 Z Var_ν` (`Z ≤ 1`). -/
theorem step_right {β : ℝ} (b : OneParticle d → ℝ) [IsProbabilityMeasure (bpRef b)]
    (f : ParticleConfig d (m + 1) → ℝ) (hfm : Measurable f) {M : ℝ} (hM : ∀ X, |f X| ≤ M)
    (hb : 0 ≤ bds) (hβ : 0 ≤ β) :
    ∫⁻ Y', gasW (rieszG s bds) (β / ((m + 1 : ℕ) : ℝ)) Y' *
        stepD (bpRef b) (fun Y => f (configEquiv d (m + 1) Y)) k s bds
          (β / ((m + 1 : ℕ) : ℝ)) Y' ∂(Measure.pi fun _ : Fin m => bpRef b) ≤
      2 * ∫⁻ Y, gasW (rieszG s bds) (β / ((m + 1 : ℕ) : ℝ)) Y *
        ENNReal.ofReal (wsTagVar s bds β b f k (configEquiv d (m + 1) Y))
          ∂(Measure.pi fun _ : Fin (m + 1) => bpRef b) := by
  set θ := β / ((m + 1 : ℕ) : ℝ) with hθdef
  have hθ : 0 ≤ θ := div_nonneg hβ (Nat.cast_nonneg _)
  set σ := bpRef b
  set hf := fun Y => f (configEquiv d (m + 1) Y) with hfdef
  have hhm : Measurable hf := hfm.comp (configEquiv d (m + 1)).measurable
  set V : (Fin m → OneParticle d) → ℝ := fun (Y' : Fin m → OneParticle d) =>
    variance (fun z => hf (ins k z Y'))
      (σ.withDensity fun z => ENNReal.ofReal (tagT s bds θ Y' z / ∫ z', tagT s bds θ Y' z' ∂σ))
    with hVdef
  have hbridge : ∀ Y, wsTagVar s bds β b f k (configEquiv d (m + 1) Y) =
      V (fun j => Y (k.succAbove j)) := by
    intro Y
    conv_lhs => rw [← ins_self k Y]
    rw [wsTagVar_ins]
  have hVD : ∀ Y' : Fin m → OneParticle d, stepD σ hf k s bds θ Y' =
      2 * stepZ σ s bds θ Y' * stepZ σ s bds θ Y' * ENNReal.ofReal (V Y') := by
    intro Y'
    have hGm : Measurable fun z => hf (ins k z Y') :=
      hhm.comp ((measurable_ins k).comp (measurable_id.prodMk measurable_const))
    exact lintegral_tilt_variance σ (measurable_tagT s bds θ Y') (tagT_pos s bds θ Y')
      (tagT_le_one hb hθ Y') hGm (fun z => hM _)
  have hZ1 : ∀ Y' : Fin m → OneParticle d, stepZ σ s bds θ Y' ≤ 1 := by
    intro Y'
    calc stepZ σ s bds θ Y' ≤ ∫⁻ _x, 1 ∂σ :=
          lintegral_mono fun x => ENNReal.ofReal_le_one.2 (tagT_le_one hb hθ Y' x)
      _ = 1 := by simp
  have hZ0 : ∀ Y' : Fin m → OneParticle d, stepZ σ s bds θ Y' ≠ 0 := by
    intro Y'
    have hti : Integrable (tagT s bds θ Y') σ :=
      Integrable.of_bound (measurable_tagT s bds θ Y').aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_pos (tagT_pos s bds θ Y' x)]
          exact tagT_le_one hb hθ Y' x)
    have hpos : 0 < ∫ x, tagT s bds θ Y' x ∂σ := by
      rw [integral_pos_iff_support_of_nonneg (fun x => (tagT_pos s bds θ Y' x).le) hti]
      have : Function.support (tagT s bds θ Y') = Set.univ :=
        Set.eq_univ_of_forall fun x => (tagT_pos s bds θ Y' x).ne'
      rw [this, measure_univ]; exact one_pos
    show ∫⁻ x, ENNReal.ofReal (tagT s bds θ Y' x) ∂σ ≠ 0
    rw [← ofReal_integral_eq_lintegral_ofReal hti
      (Filter.Eventually.of_forall fun x => (tagT_pos s bds θ Y' x).le)]
    exact (ENNReal.ofReal_pos.2 hpos).ne'
  have hZt : ∀ Y' : Fin m → OneParticle d, stepZ σ s bds θ Y' ≠ ⊤ := fun Y' => ne_top_of_le_ne_top ENNReal.one_ne_top (hZ1 Y')
  -- `ofReal (V Y') = D / (2 Z Z)`, measurable
  have hVeq : ∀ Y' : Fin m → OneParticle d, ENNReal.ofReal (V Y') =
      stepD σ hf k s bds θ Y' * (2 * stepZ σ s bds θ Y' * stepZ σ s bds θ Y')⁻¹ := by
    intro Y'
    have hne : 2 * stepZ σ s bds θ Y' * stepZ σ s bds θ Y' ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (hZ0 Y')) (hZ0 Y')
    have hnt : 2 * stepZ σ s bds θ Y' * stepZ σ s bds θ Y' ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hZt Y')) (hZt Y')
    rw [hVD Y', mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel hne hnt, one_mul]
  have hVm : Measurable fun Y' => ENNReal.ofReal (V Y') := by
    simp_rw [hVeq]
    exact (measurable_stepD k hhm s bds θ).mul
      (((measurable_const.mul (measurable_stepZ s bds θ)).mul (measurable_stepZ s bds θ)).inv)
  have hT := measurable_tagW (rieszG (d := d) s bds) (measurable_rieszG s bds) θ m
  have hWm := measurable_gasW (rieszG (d := d) s bds) (measurable_rieszG s bds) θ
  have hsA : Measurable fun Y : Fin (m + 1) → OneParticle d => fun i => Y (k.succAbove i) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply _
  -- the right side as an integral over the exterior
  have hR : ∫⁻ Y, gasW (rieszG s bds) θ Y *
      ENNReal.ofReal (wsTagVar s bds β b f k (configEquiv d (m + 1) Y))
        ∂(Measure.pi fun _ : Fin (m + 1) => σ) =
      ∫⁻ Y', gasW (rieszG s bds) θ Y' * (stepZ σ s bds θ Y' * ENNReal.ofReal (V Y'))
        ∂(Measure.pi fun _ : Fin m => σ) := by
    simp_rw [hbridge]
    rw [lintegral_ins σ k (F := fun Y => gasW (rieszG s bds) θ Y *
      ENNReal.ofReal (V fun j => Y (k.succAbove j))) ((hWm (m + 1)).mul (hVm.comp hsA))]
    simp_rw [gasW_ins, ins_comp_succAbove]
    rw [lintegral_lintegral_swap (f := fun x Y' => gasW (rieszG s bds) θ Y' *
      tagW (rieszG s bds) θ x Y' * ENNReal.ofReal (V Y'))
      ((((hWm m).comp measurable_snd).mul hT).mul (hVm.comp measurable_snd)).aemeasurable]
    refine lintegral_congr fun Y' => ?_
    have : ∀ x, gasW (rieszG s bds) θ Y' * tagW (rieszG s bds) θ x Y' * ENNReal.ofReal (V Y') =
        (gasW (rieszG s bds) θ Y' * ENNReal.ofReal (V Y')) * tagW (rieszG s bds) θ x Y' := by
      intro x; ring
    simp_rw [this]
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (gasW_ne_top' s bds θ Y') ENNReal.ofReal_ne_top)]
    rw [stepZ]
    ring
  rw [hR, ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  refine lintegral_mono fun Y' => ?_
  rw [hVD Y']
  calc gasW (rieszG s bds) θ Y' * (2 * stepZ σ s bds θ Y' * stepZ σ s bds θ Y' *
        ENNReal.ofReal (V Y'))
      ≤ gasW (rieszG s bds) θ Y' * (2 * stepZ σ s bds θ Y' * 1 * ENNReal.ofReal (V Y')) := by
        gcongr; exact hZ1 Y'
    _ = 2 * (gasW (rieszG s bds) θ Y' * (stepZ σ s bds θ Y' * ENNReal.ofReal (V Y'))) := by ring

end PerLabel

end RieszPoincare.Providers.FixedNTens
