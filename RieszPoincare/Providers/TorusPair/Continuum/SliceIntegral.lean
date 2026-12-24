module

public import RieszPoincare.Providers.TorusPair.Continuum.RadialRatio
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Slicing `ℝ^{n+1} = ℝ × ℝ^n` against the kernel `(|k|²)^{-q}`

* `cq n q = ∫_{ℝ^n} (1+|u|²)^{-q} du = n·|B₁|·I(n,q)`, hence
  `cq n (q+1) = (2q−n)/(2q) · cq n q` (from `radialI_succ`), and `cq n q > 0`;
* `∫_{ℝ^n}(t²+|u|²)^{-q} du = |t|^{n−2q} cq n q` for `t ≠ 0`;
* `integral_slice`: `∫_{ℝ^{n+1}} (|k|²)^{-q} g(k₀) dk = cq n q · ∫_ℝ g(t)|t|^{n−2q} dt`
  for nonnegative measurable `g` with `g(t)|t|^{n−2q}` integrable.
-/

open MeasureTheory Set Filter Topology

namespace RieszPoincare.WholeTail.Kraichnan

/-- `cq n q = ∫_{ℝ^n} (1+|u|²)^{-q} du`. -/
noncomputable def cq (n : ℕ) (q : ℝ) : ℝ :=
  ∫ u : EuclideanSpace ℝ (Fin n), (1 + ‖u‖ ^ 2) ^ (-q)

lemma finrank_E (n : ℕ) : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp

lemma radial_congr {n : ℕ} (hn : 1 ≤ n) (q : ℝ) :
    EqOn (fun y : ℝ => y ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1) •
        (1 + y ^ 2) ^ (-q)) (radialG n q) (Ioi 0) := by
  intro y hy
  simp only [finrank_E, smul_eq_mul, radialG]
  congr 1
  rw [← Real.rpow_natCast]
  congr 1
  push_cast [Nat.cast_sub hn]
  ring

lemma integrable_cq_integrand {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : (n : ℝ) < 2 * q) :
    Integrable (fun u : EuclideanSpace ℝ (Fin n) => (1 + ‖u‖ ^ 2) ^ (-q)) := by
  haveI : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  have h := (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (f := fun y : ℝ => (1 + y ^ 2) ^ (-q))).mpr ?_
  · exact h
  · refine (integrableOn_congr_fun (radial_congr hn q) measurableSet_Ioi).mpr ?_
    exact integrableOn_radialG (by exact_mod_cast hn) hq

lemma cq_eq {n : ℕ} (hn : 1 ≤ n) (q : ℝ) :
    cq n q = n * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1)
      * radialI n q := by
  haveI : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  unfold cq
  rw [integral_fun_norm_addHaar volume (fun y : ℝ => (1 + y ^ 2) ^ (-q)),
    setIntegral_congr_fun measurableSet_Ioi (radial_congr hn q), finrank_E]
  simp only [nsmul_eq_mul, smul_eq_mul, radialI]
  ring

/-- `cq n (q+1) = (2q − n)/(2q) · cq n q` for `0 < n < 2q`. -/
theorem cq_succ {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : (n : ℝ) < 2 * q) :
    cq n (q + 1) = (2 * q - n) / (2 * q) * cq n q := by
  rw [cq_eq hn, cq_eq hn, radialI_succ (by exact_mod_cast hn) hq]
  ring

theorem cq_pos {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : (n : ℝ) < 2 * q) : 0 < cq n q := by
  unfold cq
  rw [integral_pos_iff_support_of_nonneg (fun u => by positivity)
    (integrable_cq_integrand hn hq)]
  have : Function.support (fun u : EuclideanSpace ℝ (Fin n) => (1 + ‖u‖ ^ 2) ^ (-q)) = univ := by
    ext u; simp only [Function.mem_support, mem_univ, iff_true]; positivity
  rw [this, Measure.measure_univ_pos]
  exact NeZero.ne _

/-- Scaling: `∫_{ℝ^n}(t²+|u|²)^{-q} du = |t|^{n−2q} cq n q` for `t ≠ 0`. -/
theorem integral_shifted {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : (n : ℝ) < 2 * q) {t : ℝ}
    (ht : t ≠ 0) :
    Integrable (fun u : EuclideanSpace ℝ (Fin n) => (t ^ 2 + ‖u‖ ^ 2) ^ (-q)) ∧
    ∫ u : EuclideanSpace ℝ (Fin n), (t ^ 2 + ‖u‖ ^ 2) ^ (-q)
      = |t| ^ ((n : ℝ) - 2 * q) * cq n q := by
  have hat : 0 < |t| := abs_pos.mpr ht
  have hpt : ∀ u : EuclideanSpace ℝ (Fin n), (t ^ 2 + ‖u‖ ^ 2) ^ (-q)
      = |t| ^ (-2 * q) * (1 + ‖|t|⁻¹ • u‖ ^ 2) ^ (-q) := by
    intro u
    have e : t ^ 2 + ‖u‖ ^ 2 = |t| ^ 2 * (1 + ‖|t|⁻¹ • u‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_abs, mul_pow, inv_pow, sq_abs]
      field_simp
    rw [e, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hat.le]
    norm_num
  simp_rw [hpt]
  have hI := integrable_cq_integrand hn hq
  refine ⟨(hI.comp_smul (inv_ne_zero hat.ne')).const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun u : EuclideanSpace ℝ (Fin n) =>
    (1 + ‖u‖ ^ 2) ^ (-q)) (|t|⁻¹), finrank_E, smul_eq_mul]
  have e2 : |((|t|⁻¹) ^ n)⁻¹| = |t| ^ (n : ℝ) := by
    rw [inv_pow, inv_inv, abs_of_pos (by positivity), Real.rpow_natCast]
  rw [e2, cq, ← mul_assoc, ← Real.rpow_add hat]
  ring_nf

/-- The tail coordinates `(k₁,…,k_n)` of `k ∈ ℝ^{n+1}`. -/
noncomputable def tailE (n : ℕ) (k : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => k (Fin.succ i)

lemma norm_sq_split (n : ℕ) (k : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖k‖ ^ 2 = k 0 ^ 2 + ‖tailE n k‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [tailE]

lemma measurePreserving_split (n : ℕ) :
    MeasurePreserving (fun k : EuclideanSpace ℝ (Fin (n + 1)) => (k 0, tailE n k))
      volume (volume.prod volume) := by
  have h1 := PiLp.volume_preserving_ofLp (Fin (n + 1))
  have h2 := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin n))
  have h := h3.comp (h2.comp h1)
  have hf : (Prod.map id (WithLp.toLp 2) ∘ ⇑(MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0)
      ∘ WithLp.ofLp) = fun k : EuclideanSpace ℝ (Fin (n + 1)) => (k 0, tailE n k) := by
    funext k
    simp [tailE, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv]
    rfl
  rw [hf] at h
  exact h

end RieszPoincare.WholeTail.Kraichnan
