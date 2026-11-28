import RieszPoincare.Providers.WholeRmesoDrift.Profile

set_option autoImplicit false

/-!
# Local plane-wave identities for the full family `|k| ≥ λ` (source L3014–L3027)

The field identities of `prop:whole-tail#field-covariance-identities` (`WholeTail.Kraichnan`,
proved there for the annulus `1 ≤ |k| ≤ M`) re-derived for the frequency set `{|k| ≥ λ}`
(`famSum λ`), `λ > 0`, with a general positive `C²` envelope `h`:

* `famSum_cov` — `∫_v (v·u)(v·w) = a_λ h² u·w` (`S = a_λ χ I`);
* `famSum_accel'` — `∫_v ((v·∇)v)·g = a_λ h ∇h·g` (`D = a_λ h∇h`);
* `famSum_field_div'` — `∫_v v·∇div v = a_λ h Δh`;
* `famSum_increment` — `∫_v (Δv·u)(Δv·w) = a_λ(h_x−h_y)² u·w + 2h_xh_y ∫_{|k|≥λ} incr`;
* configuration-level forms (`famSum_config_well`, `famSum_config_pair`, `famSum_config_div`).

The proofs follow the audited annulus versions line by line (only the frequency indicator and its
integrability change: `∫_{|k|≥λ}|k|^{-d-ξ} < ∞` for `ξ > 0`, `λ > 0`).
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RieszPoincare.Providers.WholeRmesoDrift

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP RieszPoincare.Providers.WholeRmeso RieszPoincare.WholeTail.Kraichnan

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- `1_{r ≥ λ}`. -/
noncomputable def indL (lam r : ℝ) : ℝ := (Ici lam).indicator (fun _ => (1 : ℝ)) r

/-- `1_{r ≥ λ} r^{-d-ξ}`. -/
noncomputable def geW (n : ℕ) (ξ lam : ℝ) : ℝ → ℝ :=
  (Ici lam).indicator fun r => r ^ (-(((n + 1 : ℕ) : ℝ) + ξ))

lemma indL_nonneg (lam r : ℝ) : 0 ≤ indL lam r := by
  unfold indL; exact indicator_nonneg (fun _ _ => zero_le_one) r

lemma indL_le_one (lam r : ℝ) : indL lam r ≤ 1 := by
  unfold indL; by_cases h : r ∈ Ici lam <;> simp [h]

lemma geW_zero {ξ lam : ℝ} (hlam : 0 < lam) : geW n ξ lam 0 = 0 := by
  unfold geW; rw [indicator_of_notMem]; simp [hlam]

lemma indL_mul_rpow (ξ lam : ℝ) (k : E n) :
    indL lam ‖k‖ * ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) = geW n ξ lam ‖k‖ := by
  unfold indL geW; by_cases h : ‖k‖ ∈ Ici lam <;> simp [h]

lemma measurableSet_ge (lam : ℝ) : MeasurableSet {k : E n | lam ≤ ‖k‖} :=
  measurableSet_le measurable_const measurable_norm

lemma indL_mul_eq_indicator (lam : ℝ) (g : (E n) → ℝ) (k : E n) :
    indL lam ‖k‖ * g k = {k : E n | lam ≤ ‖k‖}.indicator g k := by
  unfold indL
  by_cases hk : lam ≤ ‖k‖
  · rw [indicator_of_mem (show ‖k‖ ∈ Ici lam from hk),
      indicator_of_mem (show k ∈ {k : E n | lam ≤ ‖k‖} from hk), one_mul]
  · rw [indicator_of_notMem (show ‖k‖ ∉ Ici lam from hk),
      indicator_of_notMem (show k ∉ {k : E n | lam ≤ ‖k‖} from hk), zero_mul]

/-- `∫_{|k| ≥ λ} |k|^{-d-ξ} dk < ∞` for `ξ > 0`, `λ > 0`. -/
lemma integrable_geW {ξ lam : ℝ} (hξ : 0 < ξ) (hlam : 0 < lam) :
    Integrable fun k : E n => geW n ξ lam ‖k‖ := by
  set p := ((n + 1 : ℕ) : ℝ) + ξ
  have hp : 0 < p := by positivity
  have hmeas : Measurable fun k : E n => geW n ξ lam ‖k‖ :=
    (Measurable.indicator (by fun_prop) measurableSet_Ici).comp measurable_norm
  refine ((integrable_bracket (n := n) hξ).const_mul ((1 + lam⁻¹) ^ p)).mono'
    hmeas.aestronglyMeasurable (Eventually.of_forall fun k => ?_)
  unfold geW
  by_cases hk : ‖k‖ ∈ Ici lam
  · rw [indicator_of_mem hk, Real.norm_eq_abs]
    have hk' : lam ≤ ‖k‖ := hk
    have hkp : 0 < ‖k‖ := hlam.trans_le hk'
    rw [abs_of_nonneg (by positivity)]
    have h1 : 1 + ‖k‖ ≤ (1 + lam⁻¹) * ‖k‖ := by
      have : 1 ≤ lam⁻¹ * ‖k‖ := by
        rw [← div_eq_inv_mul, le_div_iff₀ hlam]; linarith
      nlinarith
    have h2 : ((1 + lam⁻¹) * ‖k‖) ^ (-p) ≤ (1 + ‖k‖) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    rw [Real.mul_rpow (by positivity) hkp.le] at h2
    have h3 : (0 : ℝ) < (1 + lam⁻¹) ^ p := by positivity
    calc ‖k‖ ^ (-p) = (1 + lam⁻¹) ^ p * ((1 + lam⁻¹) ^ (-p) * ‖k‖ ^ (-p)) := by
          rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + lam⁻¹), ← mul_assoc,
            mul_inv_cancel₀ h3.ne', one_mul]
      _ ≤ (1 + lam⁻¹) ^ p * (1 + ‖k‖) ^ (-p) := mul_le_mul_of_nonneg_left h2 h3.le
  · rw [indicator_of_notMem hk, norm_zero]; positivity

lemma aLoc_eq (ξ lam : ℝ) : aLoc n ξ lam = (n : ℝ) / (n + 1) * ∫ k : E n, geW n ξ lam ‖k‖ := by
  unfold aLoc; congr 1; congr 1; funext k; exact indL_mul_rpow ξ lam k

lemma aLoc_nonneg (ξ lam : ℝ) : 0 ≤ aLoc n ξ lam := by
  unfold aLoc
  refine mul_nonneg (by positivity) (integral_nonneg fun k => ?_)
  exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (by positivity)

/-! ### Linear algebra of `famSum` -/

/-- `k`-integrability of a family integrand on `{|k| ≥ λ}`. -/
def FInt (n : ℕ) (lam : ℝ) (F : (E n) → Fin (n + 1) → Bool → ℝ) : Prop :=
  Integrable fun k : E n => indL lam ‖k‖ * ∑ m, ∑ c, F k m c

lemma famSum_def (lam : ℝ) (F : (E n) → Fin (n + 1) → Bool → ℝ) :
    famSum lam F = ∫ k : E n, indL lam ‖k‖ * ∑ m, ∑ c, F k m c := rfl

lemma FInt.add {lam : ℝ} {F G : (E n) → Fin (n + 1) → Bool → ℝ} (hF : FInt n lam F)
    (hG : FInt n lam G) : FInt n lam (fun k m c => F k m c + G k m c) := by
  unfold FInt at *
  refine (hF.add hG).congr (Eventually.of_forall fun k => ?_)
  simp only [Pi.add_apply, Finset.sum_add_distrib]; ring

lemma FInt.const_mul {lam : ℝ} {F : (E n) → Fin (n + 1) → Bool → ℝ} (hF : FInt n lam F)
    (C : ℝ) : FInt n lam (fun k m c => C * F k m c) := by
  unfold FInt at *
  refine (hF.const_mul C).congr (Eventually.of_forall fun k => ?_)
  simp only [← Finset.mul_sum]; ring

lemma FInt.finsetSum {ι : Type*} (s : Finset ι) {lam : ℝ}
    {F : ι → (E n) → Fin (n + 1) → Bool → ℝ} (hF : ∀ i ∈ s, FInt n lam (F i)) :
    FInt n lam (fun k m c => ∑ i ∈ s, F i k m c) := by
  unfold FInt at *
  refine (integrable_finsetSum s hF).congr (Eventually.of_forall fun k => ?_)
  simp only [Finset.mul_sum]
  exact ((Finset.sum_congr rfl fun m _ => Finset.sum_comm).trans Finset.sum_comm).symm

lemma FInt.congr {lam : ℝ} {F G : (E n) → Fin (n + 1) → Bool → ℝ} (hF : FInt n lam F)
    (h : ∀ k m c, F k m c = G k m c) : FInt n lam G := by
  have : F = G := funext fun k => funext fun m => funext fun c => h k m c
  rwa [← this]

lemma famSum_add {lam : ℝ} {F G : (E n) → Fin (n + 1) → Bool → ℝ} (hF : FInt n lam F)
    (hG : FInt n lam G) :
    famSum lam (fun k m c => F k m c + G k m c) = famSum lam F + famSum lam G := by
  rw [famSum_def, famSum_def, famSum_def, ← integral_add hF hG]
  congr 1; funext k
  simp only [Finset.sum_add_distrib]; ring

lemma famSum_sub {lam : ℝ} {F G : (E n) → Fin (n + 1) → Bool → ℝ} (hF : FInt n lam F)
    (hG : FInt n lam G) :
    famSum lam (fun k m c => F k m c - G k m c) = famSum lam F - famSum lam G := by
  rw [famSum_def, famSum_def, famSum_def, ← integral_sub hF hG]
  congr 1; funext k
  simp only [Finset.sum_sub_distrib]; ring

lemma famSum_finsetSum {ι : Type*} (s : Finset ι) {lam : ℝ}
    {F : ι → (E n) → Fin (n + 1) → Bool → ℝ} (hF : ∀ i ∈ s, FInt n lam (F i)) :
    famSum lam (fun k m c => ∑ i ∈ s, F i k m c) = ∑ i ∈ s, famSum lam (F i) := by
  rw [famSum_def]
  simp_rw [famSum_def]
  rw [← integral_finsetSum s hF]
  congr 1; funext k
  simp only [Finset.mul_sum]
  exact (Finset.sum_congr rfl fun m _ => Finset.sum_comm).trans Finset.sum_comm

lemma famSum_congr {lam : ℝ} {F G : (E n) → Fin (n + 1) → Bool → ℝ}
    (h : ∀ k m c, F k m c = G k m c) : famSum lam F = famSum lam G := by
  have : F = G := funext fun k => funext fun m => funext fun c => h k m c
  rw [this]

lemma famSum_const_mul (lam C : ℝ) (F : (E n) → Fin (n + 1) → Bool → ℝ) :
    C * famSum lam F = famSum lam fun k m c => C * F k m c := by
  rw [famSum_def, famSum_def, ← integral_const_mul]
  congr 1; funext k
  simp only [← Finset.mul_sum]; ring

/-! ### Covariance -/

lemma covL_pointwise {ξ lam : ℝ} (hlam : 0 < lam) (h : (E n) → ℝ) (x u v k : E n) :
    indL lam ‖k‖ * ∑ m, ∑ c, ⟪envField n ξ h k m c x, u⟫ * ⟪envField n ξ h k m c x, v⟫
      = h x ^ 2 * (⟪u, v⟫ * geW n ξ lam ‖k‖
          - ∑ i, ∑ j, (u i * v j) * radMom n (geW n ξ lam) i j k) := by
  by_cases hk : ‖k‖ ∈ Ici lam
  · have hkp : 0 < ‖k‖ := hlam.trans_le hk
    have hk0 : k ≠ 0 := norm_pos_iff.mp hkp
    simp only [indL, geW, indicator_of_mem hk, one_mul, radMom]
    have hpt : ∀ m c, ⟪envField n ξ h k m c x, u⟫ * ⟪envField n ξ h k m c x, v⟫
        = (‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) * h x ^ 2) * (trig c ⟪k, x⟫ * trig c ⟪k, x⟫)
          * (⟪transv k m, u⟫ * ⟪transv k m, v⟫) := by
      intro m c
      unfold envField
      rw [inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
      have e : (‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ) / 2)) ^ 2 = ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hkp.le]; congr 1; push_cast; ring
      rw [← e]; ring
    set a := ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) * h x ^ 2
    have hL : ∑ m, ∑ c, ⟪envField n ξ h k m c x, u⟫ * ⟪envField n ξ h k m c x, v⟫
        = a * (⟪u, v⟫ - ⟪k, u⟫ * ⟪k, v⟫ / ‖k‖ ^ 2) := by
      simp_rw [hpt, Fintype.sum_bool]
      have e : ∀ m, a * (trig true ⟪k, x⟫ * trig true ⟪k, x⟫) * (⟪transv k m, u⟫ * ⟪transv k m, v⟫)
          + a * (trig false ⟪k, x⟫ * trig false ⟪k, x⟫) * (⟪transv k m, u⟫ * ⟪transv k m, v⟫)
          = a * (⟪transv k m, u⟫ * ⟪transv k m, v⟫) := by
        intro m
        have := sum_trig_sq ⟪k, x⟫
        rw [Fintype.sum_bool] at this
        linear_combination (a * (⟪transv k m, u⟫ * ⟪transv k m, v⟫)) * this
      simp_rw [e, ← Finset.mul_sum, sum_transv k u v hk0]
    have hR : ∑ i, ∑ j, (u i * v j) *
          (‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) * (k i * k j / ‖k‖ ^ 2))
        = ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) * (⟪k, u⟫ * ⟪k, v⟫ / ‖k‖ ^ 2) := by
      rw [inner_mul_inner_eq, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hL, hR]
    ring
  · simp [indL, geW, indicator_of_notMem hk, radMom]

lemma integrable_covL {ξ lam : ℝ} (hξ : 0 < ξ) (hlam : 0 < lam) (h : (E n) → ℝ) (x u v : E n) :
    FInt n lam (fun k m c => ⟪envField n ξ h k m c x, u⟫ * ⟪envField n ξ h k m c x, v⟫) := by
  unfold FInt
  simp_rw [covL_pointwise hlam]
  have hI := integrable_geW (n := n) hξ hlam
  exact ((hI.const_mul _).sub (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_radMom hI i j).const_mul _)).const_mul _

/-- `∫_v (v(x)·u)(v(x)·w) = a_λ h(x)² u·w`. -/
theorem famSum_cov {ξ lam : ℝ} (hξ : 0 < ξ) (hlam : 0 < lam) (h : (E n) → ℝ) (x u v : E n) :
    famSum lam (fun k m c => ⟪envField n ξ h k m c x, u⟫ * ⟪envField n ξ h k m c x, v⟫)
      = aLoc n ξ lam * h x ^ 2 * ⟪u, v⟫ := by
  rw [famSum_def]
  simp_rw [covL_pointwise hlam]
  have hI := integrable_geW (n := n) hξ hlam
  have hsumI : Integrable (fun k : E n => ∑ i, ∑ j, (u i * v j) * radMom n (geW n ξ lam) i j k) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_radMom hI i j).const_mul _
  rw [integral_const_mul, integral_sub (hI.const_mul _) hsumI, integral_const_mul,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_radMom hI i j).const_mul _]
  have hdiag : ∀ i, ∫ k, ∑ j, (u i * v j) * radMom n (geW n ξ lam) i j k
      = (u i * v i) * ((∫ k : E n, geW n ξ lam ‖k‖) / (n + 1)) := by
    intro i
    rw [integral_finsetSum _ fun j _ => (integrable_radMom hI i j).const_mul _,
      Finset.sum_eq_single i]
    · rw [integral_const_mul, radMom_eq hI (geW_zero hlam), if_pos rfl]
    · intro j _ hj; rw [integral_const_mul, radMom_eq hI (geW_zero hlam), if_neg (Ne.symm hj),
        mul_zero]
    · intro h'; exact absurd (Finset.mem_univ i) h'
  simp_rw [hdiag]
  rw [← Finset.sum_mul, ← inner_eq_sum, aLoc_eq]
  field_simp
  ring

lemma fInt_bilin {ξ lam : ℝ} (hξ : 0 < ξ) (hlam : 0 < lam) (h : (E n) → ℝ) (x : E n)
    (B : Fin (n + 1) → Fin (n + 1) → ℝ) :
    FInt n lam (fun k m c => ∑ i, ∑ j, B i j * (⟪envField n ξ h k m c x, EuclideanSpace.single i 1⟫ *
      ⟪envField n ξ h k m c x, EuclideanSpace.single j 1⟫)) :=
  FInt.finsetSum Finset.univ (fun i _ => FInt.finsetSum Finset.univ
    (fun j _ => FInt.const_mul (integrable_covL hξ hlam h x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)) (B i j)))

/-- `∫_v ∑_{ij} B_{ij}(v·e_i)(v·e_j) = a_λ h² ∑_i B_{ii}`. -/
theorem famSum_bilin {ξ lam : ℝ} (hξ : 0 < ξ) (hlam : 0 < lam) (h : (E n) → ℝ) (x : E n)
    (B : Fin (n + 1) → Fin (n + 1) → ℝ) :
    famSum lam (fun k m c => ∑ i, ∑ j, B i j * (⟪envField n ξ h k m c x, EuclideanSpace.single i 1⟫ *
      ⟪envField n ξ h k m c x, EuclideanSpace.single j 1⟫)) = aLoc n ξ lam * h x ^ 2 * ∑ i, B i i := by
  have hI : ∀ i j, FInt n lam (fun k m c => B i j *
      (⟪envField n ξ h k m c x, EuclideanSpace.single i 1⟫ *
        ⟪envField n ξ h k m c x, EuclideanSpace.single j 1⟫)) :=
    fun i j => (integrable_covL hξ hlam h x _ _).const_mul _
  rw [famSum_finsetSum _ fun i _ => FInt.finsetSum _ fun j _ => hI i j]
  simp_rw [famSum_finsetSum _ fun j _ => hI _ j, ← famSum_const_mul, famSum_cov hξ hlam]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [EuclideanSpace.inner_single_left]; ring
  · intro j _ hj
    simp [EuclideanSpace.inner_single_left, EuclideanSpace.single_apply, Ne.symm hj]
  · intro h'; exact absurd (Finset.mem_univ i) h'

/-! ### Acceleration and divergence -/

lemma fInt_accel {ξ lam : ℝ} (hξ : 0 < ξ) (hlam : 0 < lam) {h : (E n) → ℝ} {x : E n}
    (hh : DifferentiableAt ℝ h x) (hx : h x ≠ 0) (v : E n) :
    FInt n lam (fun k m c => ⟪fderiv ℝ (envField n ξ h k m c) x (envField n ξ h k m c x), v⟫) := by
  refine ((fInt_bilin hξ hlam h x fun i j =>
    fderiv ℝ h x (EuclideanSpace.single i 1) * v j).const_mul (h x)⁻¹).congr fun k m c => ?_
  rw [← h_mul_accel hh]; field_simp

/-- `∫_v ((v·∇)v)(x)·g = a_λ h(x) ∇h(x)·g` where `h(x) ≠ 0`. -/
theorem famSum_accel' {ξ lam : ℝ} (hξ : 0 < ξ) (hlam : 0 < lam) {h : (E n) → ℝ} {x : E n}
    (hh : DifferentiableAt ℝ h x) (hx : h x ≠ 0) (v : E n) :
    famSum lam (fun k m c => ⟪fderiv ℝ (envField n ξ h k m c) x (envField n ξ h k m c x), v⟫) =
      aLoc n ξ lam * h x * fderiv ℝ h x v := by
  apply mul_left_cancel₀ hx
  rw [famSum_const_mul]
  simp_rw [h_mul_accel hh]
  rw [famSum_bilin hξ hlam h x, clm_apply_eq_sum (fderiv ℝ h x) v]
  have : ∑ i, fderiv ℝ h x (EuclideanSpace.single i 1) * v i =
      ∑ i, v i * fderiv ℝ h x (EuclideanSpace.single i 1) :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [this]; ring

/-- `∫_v v·∇div v = a_λ h Δh` where `h(x) ≠ 0`. -/
theorem famSum_field_div' {ξ lam : ℝ} (hξ : 0 < ξ) (hlam : 0 < lam) {h : (E n) → ℝ}
    (hh : ContDiff ℝ 2 h) {x : E n} (hx : h x ≠ 0) :
    famSum lam (fun k m c => fderiv ℝ (odiv (envField n ξ h k m c)) x (envField n ξ h k m c x)) =
      aLoc n ξ lam * h x * ∑ i, fderiv ℝ (fderiv ℝ h) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) := by
  apply mul_left_cancel₀ hx
  rw [famSum_const_mul]
  simp_rw [h_mul_fderiv_odiv hh]
  rw [famSum_bilin hξ hlam h x]
  ring

/-! ### Well part -/

theorem famSum_well_point {ξ lam : ℝ} (hξ : 0 < ξ) (hlam : 0 < lam) {h : (E n) → ℝ} {x : E n}
    (hh : DifferentiableAt ℝ h x) (hx : h x ≠ 0) (V : (E n) → ℝ) :
    FInt n lam (fun k m c => fderiv ℝ (fderiv ℝ V) x (envField n ξ h k m c x)
        (envField n ξ h k m c x) +
      fderiv ℝ V x (fderiv ℝ (envField n ξ h k m c) x (envField n ξ h k m c x))) ∧
    famSum lam (fun k m c => fderiv ℝ (fderiv ℝ V) x (envField n ξ h k m c x)
        (envField n ξ h k m c x) +
      fderiv ℝ V x (fderiv ℝ (envField n ξ h k m c) x (envField n ξ h k m c x))) =
      aLoc n ξ lam * (h x ^ 2 * ∑ j, fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single j 1) + h x * fderiv ℝ h x (gradient V x)) := by
  have e1 : ∀ k m c, fderiv ℝ (fderiv ℝ V) x (envField n ξ h k m c x) (envField n ξ h k m c x) =
      ∑ i, ∑ j, fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
        (⟪envField n ξ h k m c x, EuclideanSpace.single i 1⟫ *
          ⟪envField n ξ h k m c x, EuclideanSpace.single j 1⟫) :=
    fun k m c => bilin_expand_inner _ _
  have e2 : ∀ k m c, fderiv ℝ V x (fderiv ℝ (envField n ξ h k m c) x (envField n ξ h k m c x)) =
      ⟪fderiv ℝ (envField n ξ h k m c) x (envField n ξ h k m c x), gradient V x⟫ := by
    intro k m c
    rw [real_inner_comm, inner_gradient_eq_fderiv]
  have i1 := (fInt_bilin hξ hlam h x fun i j =>
    fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).congr
      fun k m c => (e1 k m c).symm
  have i2 := (fInt_accel hξ hlam hh hx (gradient V x)).congr fun k m c => (e2 k m c).symm
  refine ⟨i1.add i2, ?_⟩
  rw [famSum_add i1 i2, famSum_congr e1, famSum_congr e2, famSum_bilin hξ hlam h x,
    famSum_accel' hξ hlam hh hx]
  ring

theorem famSum_config_well {ξ lam : ℝ} (hξ : 0 < ξ) (hlam : 0 < lam) {h : (E n) → ℝ}
    (hh : ContDiff ℝ 2 h) (hpos : ∀ x, 0 < h x) {V : (E n) → ℝ} (hV : ContDiff ℝ 2 V)
    (X : ParticleConfig (n + 1) N) :
    FInt n lam (fun k m c => dD (dD (fun X => ∑ i, V (ParticlePosition X i))
        (commonField (envField n ξ h k m c))) (commonField (envField n ξ h k m c)) X) ∧
    famSum lam (fun k m c => dD (dD (fun X => ∑ i, V (ParticlePosition X i))
        (commonField (envField n ξ h k m c))) (commonField (envField n ξ h k m c)) X) =
      ∑ i, aLoc n ξ lam * (h (ParticlePosition X i) ^ 2 *
          ∑ j, fderiv ℝ (fderiv ℝ V) (ParticlePosition X i) (EuclideanSpace.single j 1)
            (EuclideanSpace.single j 1) +
        h (ParticlePosition X i) * fderiv ℝ h (ParticlePosition X i)
          (gradient V (ParticlePosition X i))) := by
  have hdiff : ∀ k m c, Differentiable ℝ (envField n ξ h k m c) := fun k m c =>
    (contDiff_envField hh k m c).differentiable two_ne_zero
  have hdh : Differentiable ℝ h := hh.differentiable two_ne_zero
  have e := fun k m c => dD_dD_sum_comp hV (hdiff k m c) X
  refine ⟨(FInt.finsetSum Finset.univ fun i _ =>
    (famSum_well_point hξ hlam (hdh _) (hpos _).ne' V).1).congr fun k m c => (e k m c).symm, ?_⟩
  rw [famSum_congr e]
  rw [famSum_finsetSum _ fun i _ => (famSum_well_point hξ hlam (hdh _) (hpos _).ne' V).1]
  exact Finset.sum_congr rfl fun i _ => (famSum_well_point hξ hlam (hdh _) (hpos _).ne' V).2

/-! ### Divergence part -/

theorem famSum_config_div {ξ lam : ℝ} (hξ : 0 < ξ) (hlam : 0 < lam) {h : (E n) → ℝ}
    (hh : ContDiff ℝ 2 h) (hpos : ∀ x, 0 < h x) (X : ParticleConfig (n + 1) N) :
    famSum lam (fun k m c => dD (cdiv (commonField (N := N) (envField n ξ h k m c)))
        (commonField (envField n ξ h k m c)) X) =
      ∑ i, aLoc n ξ lam * h (ParticlePosition X i) * ∑ j, fderiv ℝ (fderiv ℝ h)
        (ParticlePosition X i) (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) := by
  simp_rw [dD_cdiv_commonField hh]
  have hI : ∀ i, FInt n lam fun k m c =>
      fderiv ℝ (odiv (envField n ξ h k m c)) (ParticlePosition X i)
        (envField n ξ h k m c (ParticlePosition X i)) := by
    intro i
    set x := ParticlePosition X i
    have hx : h x ≠ 0 := (hpos x).ne'
    refine ((fInt_bilin hξ hlam h x fun a b => fderiv ℝ (fderiv ℝ h) x (EuclideanSpace.single a 1)
      (EuclideanSpace.single b 1)).const_mul (h x)⁻¹).congr fun k m c => ?_
    rw [← h_mul_fderiv_odiv hh]; field_simp
  rw [famSum_finsetSum _ fun i _ => hI i]
  exact Finset.sum_congr rfl fun i _ => famSum_field_div' hξ hlam hh (hpos _).ne'

/-! ### Increments and the pair part -/

lemma incrL_pointwise {ξ lam : ℝ} (hlam : 0 < lam) (h : (E n) → ℝ) (x y u v k : E n) :
    indL lam ‖k‖ * ∑ m, ∑ c, ⟪envField n ξ h k m c x - envField n ξ h k m c y, u⟫ *
        ⟪envField n ξ h k m c x - envField n ξ h k m c y, v⟫
      = (h x - h y) ^ 2 * (indL lam ‖k‖ * ∑ m, ∑ c, ⟪envField n ξ (fun _ => 1) k m c x, u⟫ *
          ⟪envField n ξ (fun _ => 1) k m c x, v⟫)
        + 2 * h x * h y * (indL lam ‖k‖ * incrIntegrand n ξ (x - y) u v k) := by
  by_cases hk : ‖k‖ ∈ Ici lam
  · have hkp : 0 < ‖k‖ := hlam.trans_le hk
    have hk0 : k ≠ 0 := norm_pos_iff.mp hkp
    simp only [indL, indicator_of_mem hk, one_mul]
    set A := ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ) / 2)
    have hA : A ^ 2 = ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hkp.le]; congr 1; push_cast; ring
    have hdiff : ∀ m c, envField n ξ h k m c x - envField n ξ h k m c y =
        (A * (h x * trig c ⟪k, x⟫ - h y * trig c ⟪k, y⟫)) • transv k m := by
      intro m c; unfold envField; rw [← sub_smul]; congr 1; ring
    have hone : ∀ m c, envField n ξ (fun _ => 1) k m c x = (A * trig c ⟪k, x⟫) • transv k m := by
      intro m c; unfold envField; congr 1; ring
    simp_rw [hdiff, hone, inner_smul_left, conj_trivial]
    have e1 : ∀ m, ∑ c : Bool, A * (h x * trig c ⟪k, x⟫ - h y * trig c ⟪k, y⟫) * ⟪transv k m, u⟫ *
        (A * (h x * trig c ⟪k, x⟫ - h y * trig c ⟪k, y⟫) * ⟪transv k m, v⟫)
        = A ^ 2 * ((h x - h y) ^ 2 + 2 * h x * h y * (1 - Real.cos ⟪k, x - y⟫)) *
          (⟪transv k m, u⟫ * ⟪transv k m, v⟫) := by
      intro m
      rw [inner_sub_right, ← sum_trig_incr, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by ring
    have e2 : ∀ m, ∑ c : Bool, A * trig c ⟪k, x⟫ * ⟪transv k m, u⟫ *
        (A * trig c ⟪k, x⟫ * ⟪transv k m, v⟫) = A ^ 2 * (⟪transv k m, u⟫ * ⟪transv k m, v⟫) := by
      intro m
      have := sum_trig_sq ⟪k, x⟫
      rw [Fintype.sum_bool] at this ⊢
      linear_combination (A ^ 2 * (⟪transv k m, u⟫ * ⟪transv k m, v⟫)) * this
    simp_rw [e1, e2, ← Finset.mul_sum, sum_transv k u v hk0]
    unfold incrIntegrand
    rw [hA]; ring
  · simp [indL, indicator_of_notMem hk]

lemma integrable_indL_incr (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (lam : ℝ)
    (z u v : E n) : Integrable fun k : E n => indL lam ‖k‖ * incrIntegrand n ξ z u v k := by
  rcases eq_or_ne z 0 with hz | hz
  · subst hz; simp [incrIntegrand]
  · simp_rw [indL_mul_eq_indicator lam (incrIntegrand n ξ z u v)]
    exact (incrementTensorForm hn hξ0 hξ2 hz u v).1.indicator (measurableSet_ge lam)

theorem famSum_increment (hn : 1 ≤ n) {ξ lam : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (hlam : 0 < lam)
    (h : (E n) → ℝ) (x y u v : E n) :
    FInt n lam (fun k m c => ⟪envField n ξ h k m c x - envField n ξ h k m c y, u⟫ *
        ⟪envField n ξ h k m c x - envField n ξ h k m c y, v⟫) ∧
    famSum lam (fun k m c => ⟪envField n ξ h k m c x - envField n ξ h k m c y, u⟫ *
        ⟪envField n ξ h k m c x - envField n ξ h k m c y, v⟫)
      = aLoc n ξ lam * (h x - h y) ^ 2 * ⟪u, v⟫ +
        2 * h x * h y * ∫ k, indL lam ‖k‖ * incrIntegrand n ξ (x - y) u v k := by
  have i1 := integrable_covL (n := n) hξ0 hlam (fun _ => 1) x u v
  have i2 := integrable_indL_incr hn hξ0 hξ2 lam (x - y) u v
  refine ⟨?_, ?_⟩
  · unfold FInt
    simp_rw [incrL_pointwise hlam h x y u v]
    exact (Integrable.const_mul i1 _).add (i2.const_mul _)
  · rw [famSum_def]
    simp_rw [incrL_pointwise hlam h x y u v]
    rw [integral_add (Integrable.const_mul i1 _) (i2.const_mul _), integral_const_mul,
      integral_const_mul]
    have := famSum_cov (n := n) hξ0 hlam (fun _ => 1) x u v
    rw [famSum_def] at this
    rw [this]; ring

/-- `∫_{|k|≥λ}` increment-tensor entry. -/
noncomputable def incrL (n : ℕ) (ξ lam : ℝ) (z : E n) (a b : Fin (n + 1)) : ℝ :=
  ∫ k, indL lam ‖k‖ * incrIntegrand n ξ z (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) k

lemma famSum_hess_incr (hn : 1 ≤ n) {ξ lam : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (hlam : 0 < lam)
    (h : (E n) → ℝ) (x y : E n) (B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ) :
    FInt n lam (fun k m c => B (envField n ξ h k m c x - envField n ξ h k m c y)
        (envField n ξ h k m c x - envField n ξ h k m c y)) ∧
    famSum lam (fun k m c => B (envField n ξ h k m c x - envField n ξ h k m c y)
        (envField n ξ h k m c x - envField n ξ h k m c y)) =
      aLoc n ξ lam * (h x - h y) ^ 2 * ∑ a, B (EuclideanSpace.single a 1) (EuclideanSpace.single a 1) +
        2 * h x * h y * ∑ a, ∑ b, B (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) *
          incrL n ξ lam (x - y) a b := by
  have e : ∀ k m c, B (envField n ξ h k m c x - envField n ξ h k m c y)
      (envField n ξ h k m c x - envField n ξ h k m c y) =
      ∑ a, ∑ b, B (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) *
        (⟪envField n ξ h k m c x - envField n ξ h k m c y, EuclideanSpace.single a 1⟫ *
          ⟪envField n ξ h k m c x - envField n ξ h k m c y, EuclideanSpace.single b 1⟫) :=
    fun k m c => bilin_expand_inner _ _
  have hI : ∀ a b, FInt n lam (fun k m c => B (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) *
      (⟪envField n ξ h k m c x - envField n ξ h k m c y, EuclideanSpace.single a 1⟫ *
        ⟪envField n ξ h k m c x - envField n ξ h k m c y, EuclideanSpace.single b 1⟫)) :=
    fun a b => (famSum_increment hn hξ0 hξ2 hlam h x y _ _).1.const_mul _
  have hI' : ∀ a, FInt n lam (fun k m c => ∑ b, B (EuclideanSpace.single a 1)
      (EuclideanSpace.single b 1) *
      (⟪envField n ξ h k m c x - envField n ξ h k m c y, EuclideanSpace.single a 1⟫ *
        ⟪envField n ξ h k m c x - envField n ξ h k m c y, EuclideanSpace.single b 1⟫)) :=
    fun a => FInt.finsetSum _ fun b _ => hI a b
  refine ⟨(FInt.finsetSum _ fun a _ => hI' a).congr fun k m c => (e k m c).symm, ?_⟩
  rw [famSum_congr e, famSum_finsetSum _ fun a _ => hI' a]
  simp_rw [famSum_finsetSum _ fun b _ => hI _ b]
  simp_rw [← famSum_const_mul, (famSum_increment hn hξ0 hξ2 hlam h x y _ _).2]
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.single_apply, mul_add,
    Finset.sum_add_distrib, incrL]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp; ring
    · intro b _ hb; simp [Ne.symm hb]
    · intro h'; exact absurd (Finset.mem_univ a) h'
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring

/-- The summed pair second derivative at a configuration where `G` is `C²` near `x_i − x_j`. -/
theorem famSum_config_pair (hn : 1 ≤ n) {ξ lam : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (hlam : 0 < lam)
    {h : (E n) → ℝ} (hh : ContDiff ℝ 2 h) (hpos : ∀ x, 0 < h x) {G : (E n) → ℝ} (i j : Fin N)
    {X : ParticleConfig (n + 1) N}
    (hG : ContDiffAt ℝ 2 G (ParticlePosition X i - ParticlePosition X j)) :
    FInt n lam (fun k m c => dD (dD (fun Y => G (ParticlePosition Y i - ParticlePosition Y j))
        (commonField (envField n ξ h k m c))) (commonField (envField n ξ h k m c)) X) ∧
    famSum lam (fun k m c => dD (dD (fun Y => G (ParticlePosition Y i - ParticlePosition Y j))
        (commonField (envField n ξ h k m c))) (commonField (envField n ξ h k m c)) X) =
      aLoc n ξ lam * (h (ParticlePosition X i) - h (ParticlePosition X j)) ^ 2 *
          ∑ a, fderiv ℝ (fderiv ℝ G) (ParticlePosition X i - ParticlePosition X j)
            (EuclideanSpace.single a 1) (EuclideanSpace.single a 1) +
        2 * h (ParticlePosition X i) * h (ParticlePosition X j) *
          ∑ a, ∑ b, fderiv ℝ (fderiv ℝ G) (ParticlePosition X i - ParticlePosition X j)
            (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) *
            incrL n ξ lam (ParticlePosition X i - ParticlePosition X j) a b +
        aLoc n ξ lam * (h (ParticlePosition X i) *
            fderiv ℝ h (ParticlePosition X i) (gradient G (ParticlePosition X i -
              ParticlePosition X j)) -
          h (ParticlePosition X j) *
            fderiv ℝ h (ParticlePosition X j) (gradient G (ParticlePosition X i -
              ParticlePosition X j))) := by
  set x := ParticlePosition X i
  set y := ParticlePosition X j
  set B := fderiv ℝ (fderiv ℝ G) (x - y)
  set g := gradient G (x - y)
  have hdiff : ∀ k m c, Differentiable ℝ (envField n ξ h k m c) := fun k m c =>
    (contDiff_envField hh k m c).differentiable two_ne_zero
  have hdh : Differentiable ℝ h := hh.differentiable two_ne_zero
  have epair := fun k m c => dD_dD_pair (hdiff k m c) i j hG (X := X)
  have e2 : ∀ k m c, fderiv ℝ G (x - y)
      (fderiv ℝ (envField n ξ h k m c) x (envField n ξ h k m c x) -
        fderiv ℝ (envField n ξ h k m c) y (envField n ξ h k m c y)) =
      ⟪fderiv ℝ (envField n ξ h k m c) x (envField n ξ h k m c x), g⟫ -
        ⟪fderiv ℝ (envField n ξ h k m c) y (envField n ξ h k m c y), g⟫ := by
    intro k m c
    rw [real_inner_comm, inner_gradient_eq_fderiv, real_inner_comm, inner_gradient_eq_fderiv,
      map_sub]
  have ix := fInt_accel hξ0 hlam (hdh x) (hpos x).ne' g
  have iy := fInt_accel hξ0 hlam (hdh y) (hpos y).ne' g
  obtain ⟨i1, w1⟩ := famSum_hess_incr hn hξ0 hξ2 hlam h x y B
  have i2 : FInt n lam (fun k m c => fderiv ℝ G (x - y)
      (fderiv ℝ (envField n ξ h k m c) x (envField n ξ h k m c x) -
        fderiv ℝ (envField n ξ h k m c) y (envField n ξ h k m c y))) :=
    (ix.add ((iy.const_mul (-1)))).congr fun k m c => by rw [e2]; ring
  refine ⟨(i1.add i2).congr fun k m c => (epair k m c).symm, ?_⟩
  rw [famSum_congr epair, famSum_add i1 i2, w1, famSum_congr e2, famSum_sub ix iy,
    famSum_accel' hξ0 hlam (hdh x) (hpos x).ne', famSum_accel' hξ0 hlam (hdh y) (hpos y).ne']
  ring

/-- `∑_{ab} B_{ab} incrL_{ab} = contrLoc`. -/
lemma sum_hess_incrL_eq (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (lam s : ℝ) (z : E n) :
    ∑ a, ∑ b, hessG n s z (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) *
        incrL n ξ lam z a b = contrLoc n ξ s lam z := by
  unfold incrL contrLoc contrI
  have hJ : ∀ a b, Integrable fun k => indL lam ‖k‖ *
      (hessG n s z (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) *
        incrIntegrand n ξ z (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) k) :=
    fun a b => ((integrable_indL_incr hn hξ0 hξ2 lam z (EuclideanSpace.single a (1 : ℝ))
      (EuclideanSpace.single b 1)).const_mul (hessG n s z (EuclideanSpace.single a 1)
        (EuclideanSpace.single b 1))).congr (Eventually.of_forall fun k => by ring)
  have : (fun k : E n => (Ici lam).indicator (fun _ => (1 : ℝ)) ‖k‖ *
      ∑ a, ∑ b, hessG n s z (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) *
        incrIntegrand n ξ z (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) k) =
      fun k => ∑ a, ∑ b, indL lam ‖k‖ *
        (hessG n s z (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) *
          incrIntegrand n ξ z (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) k) := by
    funext k; simp only [Finset.mul_sum]; rfl
  rw [this, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hJ a b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hJ a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← integral_const_mul]; congr 1; funext k; ring

end RieszPoincare.Providers.WholeRmesoDrift
