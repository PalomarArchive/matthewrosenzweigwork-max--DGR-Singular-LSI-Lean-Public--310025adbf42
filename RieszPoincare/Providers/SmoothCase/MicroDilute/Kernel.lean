module

public import RieszPoincare.Providers.PeriodicBulk.Assembly3.KernelSup

@[expose] public section

set_option autoImplicit false

/-!
# Gradient bound for the periodic Riesz kernel (`eq:microsum#exterior-field`, L1466–L1468)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart).

> For sites outside `U_T` sum `|∇g| ≤ C v^{-s-1}` on dyadic shells ...

* `fderiv_gLift_le`: the lifted kernel `g̃ = g ∘ TorusLift` satisfies
  `‖Dg̃(q)‖ ≤ C ‖TorusLift q‖^{-s-1}` off the lattice (`‖·‖` the sup-norm of `𝕋^d`): near `0` by
  the local expansion `periodicRiesz_localBounds_explicit`, away from `0` by continuity of `Dg̃` on
  a compact lattice-free set, transported to all of `ℝ^d` by periodicity.
* `gLift_sub_le` (mean value): if every point of the segment `[q₀, q₁]` has torus norm `≥ ρ > 0`,
  then `|g̃(q₁) - g̃(q₀)| ≤ C ‖q₁ - q₀‖ ρ^{-s-1}`.
-/

open MeasureTheory Set
open scoped ContDiff
open RieszPoincare.Providers.TorusCrs RieszPoincare.Providers.PeriodicBulk.Assembly
  RieszPoincare.Providers.PeriodicBulk.Assembly3

namespace RieszPoincare.Providers.SmoothCase.MicroDilute

variable {d : ℕ}

/-- The lifted kernel `g̃ = g ∘ TorusLift`. -/
noncomputable abbrev gLift (d : ℕ) (s a : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  RieszKernel d s a 0 (TorusLift d y)

lemma torusLift_add (u v : EuclideanSpace ℝ (Fin d)) :
    TorusLift d (u + v) = TorusLift d u + TorusLift d v := by
  funext a
  simp [TorusLift]

lemma isOpen_offLattice : IsOpen {y : EuclideanSpace ℝ (Fin d) | TorusLift d y ≠ 0} :=
  isOpen_compl_singleton.preimage (lift_continuous d)

lemma norm_torusLift_apply_of_abs_le (y : EuclideanSpace ℝ (Fin d)) (a : Fin d)
    (hy : |y a| ≤ 1 / 2) : ‖TorusLift d y a‖ = |y a| := by
  simp only [TorusLift]
  rw [AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero]
  simpa using hy

lemma torusLift_ne_zero_of_abs_le (y : EuclideanSpace ℝ (Fin d)) (hy : ∀ a, |y a| ≤ 1 / 2)
    (hy0 : y ≠ 0) : TorusLift d y ≠ 0 := by
  intro h
  apply hy0
  ext a
  have h1 := norm_torusLift_apply_of_abs_le y a (hy a)
  rw [h] at h1
  simp only [Pi.zero_apply, norm_zero] at h1
  simpa using (abs_eq_zero.1 h1.symm)

lemma norm_le_dim (y : EuclideanSpace ℝ (Fin d)) (hy : ∀ a, |y a| ≤ 1 / 2) :
    ‖y‖ ≤ (d : ℝ) := by
  have h2 : ‖y‖ ^ 2 ≤ (d : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ a, (y a) ^ 2 ≤ ∑ _a : Fin d, (1 : ℝ) := Finset.sum_le_sum fun a _ => by
          have := hy a
          have h0 := abs_nonneg (y a)
          rw [← sq_abs]; nlinarith
      _ = d := by simp
      _ ≤ (d : ℝ) ^ 2 := by
          rcases Nat.eq_zero_or_pos d with h | h
          · simp [h]
          · have : (1 : ℝ) ≤ d := by exact_mod_cast h
            nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Nat.cast_nonneg _) two_ne_zero).1 h2

/-- `g̃` is `C^∞` off the lattice. -/
lemma contDiffOn_gLift (s a : ℝ) (hsd : s < (d : ℝ)) :
    ContDiffOn ℝ ∞ (gLift d s a) {y | TorusLift d y ≠ 0} :=
  RieszZeroCutoffSmooth d s a hsd

lemma differentiableAt_gLift {s a : ℝ} (hsd : s < (d : ℝ)) {q : EuclideanSpace ℝ (Fin d)}
    (hq : TorusLift d q ≠ 0) : DifferentiableAt ℝ (gLift d s a) q :=
  ((contDiffOn_gLift s a hsd).contDiffAt (isOpen_offLattice.mem_nhds hq)).differentiableAt
    (by simp)

/-- Periodicity of `Dg̃`. -/
lemma fderiv_gLift_periodic (s a : ℝ) (q v : EuclideanSpace ℝ (Fin d))
    (hv : TorusLift d v = 0) : fderiv ℝ (gLift d s a) (q + v) = fderiv ℝ (gLift d s a) q := by
  have h : (fun x => gLift d s a (x + v)) = gLift d s a := by
    funext x; simp only [gLift, torusLift_add, hv, add_zero]
  rw [← fderiv_comp_add_right, h]

/-- **Gradient bound** `‖Dg̃(q)‖ ≤ C ‖TorusLift q‖^{-s-1}` off the lattice. -/
theorem fderiv_gLift_le (hd : 2 ≤ d) {s a : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ)) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : EuclideanSpace ℝ (Fin d), TorusLift d q ≠ 0 →
      ‖fderiv ℝ (gLift d s a) q‖ ≤ C * ‖TorusLift d q‖ ^ (-s - 1) := by
  obtain ⟨C1, hC1, hloc⟩ := periodicRiesz_localBounds_explicit d hd s a hs hsd ha
  set c := localCoeff d s a with hcdef
  have hc := localCoeff_pos d s a hs hsd ha
  -- the compact lattice-free set
  set K : Set (EuclideanSpace ℝ (Fin d)) := {y | (∀ a, |y a| ≤ 1 / 2) ∧ 1 / 2 ≤ ‖y‖} with hKdef
  have hKc : IsCompact K := by
    have hbox : IsCompact ((WithLp.toLp 2) '' (univ.pi fun _ : Fin d => Icc (-1 : ℝ) 1) :
        Set (EuclideanSpace ℝ (Fin d))) :=
      (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
    refine hbox.of_isClosed_subset ?_ ?_
    · have hKeq : K = (⋂ a : Fin d, {y : EuclideanSpace ℝ (Fin d) | |y a| ≤ 1 / 2}) ∩
          {y | 1 / 2 ≤ ‖y‖} := by
        ext y; simp [hKdef, Set.mem_iInter]
      rw [hKeq]
      refine IsClosed.inter ?_ (isClosed_le continuous_const continuous_norm)
      exact isClosed_iInter fun a =>
        isClosed_le ((continuous_apply (A := fun _ : Fin d => ℝ) a).comp
          (PiLp.continuous_ofLp 2 _)).abs continuous_const
    · intro y hy
      refine ⟨WithLp.ofLp y, fun a _ => ?_, by simp⟩
      have := hy.1 a
      rw [abs_le] at this
      exact ⟨by linarith, by linarith⟩
  have hKU : K ⊆ {y | TorusLift d y ≠ 0} := by
    intro y hy
    refine torusLift_ne_zero_of_abs_le y hy.1 ?_
    intro h; have := hy.2; rw [h, norm_zero] at this; norm_num at this
  have hcont : ContinuousOn (fderiv ℝ (gLift d s a)) {y | TorusLift d y ≠ 0} :=
    (contDiffOn_gLift s a hsd).continuousOn_fderiv_of_isOpen isOpen_offLattice (by simp)
  obtain ⟨C2, hC2⟩ := hKc.exists_bound_of_continuousOn (hcont.mono hKU)
  have hC2' : 0 ≤ max C2 0 := le_max_right _ _
  set Cd : ℝ := (d : ℝ) ^ (s + 1) with hCd
  have hd0 : (0 : ℝ) < d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine ⟨(C1 + max C2 0) * Cd + c * s, by positivity, fun q hq => ?_⟩
  -- reduce to the centred representative
  set z := TorusLift d q
  set q' := centeredRep z with hq'
  have hlq' : TorusLift d q' = z := torusLift_centeredRep z
  have hv : TorusLift d (q' - q) = 0 := by
    have := torusLift_add (q' - q) q
    rw [sub_add_cancel, hlq'] at this
    have h2 : TorusLift d (q' - q) = z - TorusLift d q := by rw [this]; abel
    rw [h2]; simp [z]
  have hper : fderiv ℝ (gLift d s a) q = fderiv ℝ (gLift d s a) q' := by
    have := fderiv_gLift_periodic s a q (q' - q) hv
    rw [add_sub_cancel] at this
    exact this.symm
  rw [hper]
  have hq'abs : ∀ b, |q' b| ≤ 1 / 2 := centeredRep_abs_le z
  have hzq' : ‖z‖ ≤ ‖q'‖ := norm_le_norm_centeredRep z
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hq
  have hq'0 : 0 < ‖q'‖ := hz0.trans_le hzq'
  have hq'd : ‖q'‖ ≤ d := norm_le_dim q' hq'abs
  -- ‖Dg̃(q')‖ ≤ C1 + max C2 0 + c s ‖q'‖^{-s-1}
  have hbase : ‖fderiv ℝ (gLift d s a) q'‖ ≤ C1 + max C2 0 + c * s * ‖q'‖ ^ (-s - 1) := by
    by_cases hsm : ‖q'‖ < 1 / 2
    · have h1 := (hloc q' hq'0 hsm).2.1
      have hfeq : (fun z => RieszKernel d s a 0 (RieszPoincareDraft.torusProj d z)) =
          gLift d s a := rfl
      rw [hfeq] at h1
      have hnorm : ‖(c * s * ‖q'‖ ^ (-s - 2)) • innerSL ℝ q'‖ = c * s * ‖q'‖ ^ (-s - 1) := by
        rw [norm_smul, innerSL_apply_norm, Real.norm_of_nonneg (by positivity)]
        rw [mul_assoc, ← Real.rpow_add_one hq'0.ne']
        ring_nf
      have := norm_sub_le (fderiv ℝ (gLift d s a) q' + (c * s * ‖q'‖ ^ (-s - 2)) • innerSL ℝ q')
        ((c * s * ‖q'‖ ^ (-s - 2)) • innerSL ℝ q')
      rw [add_sub_cancel_right, hnorm] at this
      have hC2'' : 0 ≤ max C2 0 := hC2'
      linarith
    · have hK : q' ∈ K := ⟨hq'abs, by linarith⟩
      have h2 := (hC2 q' hK).trans (le_max_left C2 0)
      have : 0 ≤ c * s * ‖q'‖ ^ (-s - 1) := by positivity
      linarith
  -- absorb constants: `1 ≤ d^{s+1} ‖q'‖^{-s-1}`
  have hone : 1 ≤ Cd * ‖q'‖ ^ (-s - 1) := by
    have h1 : ‖q'‖ ^ (s + 1) ≤ Cd := Real.rpow_le_rpow hq'0.le hq'd (by linarith)
    have h2 : ‖q'‖ ^ (-s - 1) * ‖q'‖ ^ (s + 1) = 1 := by
      rw [← Real.rpow_add hq'0]; simp
    have h3 : 0 ≤ ‖q'‖ ^ (-s - 1) := by positivity
    nlinarith
  have hmono : ‖q'‖ ^ (-s - 1) ≤ ‖z‖ ^ (-s - 1) :=
    Real.rpow_le_rpow_of_nonpos hz0 hzq' (by linarith)
  have hC12 : 0 ≤ C1 + max C2 0 := by positivity
  calc ‖fderiv ℝ (gLift d s a) q'‖ ≤ C1 + max C2 0 + c * s * ‖q'‖ ^ (-s - 1) := hbase
    _ ≤ (C1 + max C2 0) * (Cd * ‖q'‖ ^ (-s - 1)) + c * s * ‖q'‖ ^ (-s - 1) := by
        nlinarith
    _ = ((C1 + max C2 0) * Cd + c * s) * ‖q'‖ ^ (-s - 1) := by ring
    _ ≤ ((C1 + max C2 0) * Cd + c * s) * ‖z‖ ^ (-s - 1) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)

/-- **Mean value bound for the kernel** along a segment staying at torus distance `≥ ρ` from
the lattice. -/
theorem gLift_sub_le (hd : 2 ≤ d) {s a : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ)) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q₀ q₁ : EuclideanSpace ℝ (Fin d)) (ρ : ℝ), 0 < ρ →
      (∀ t ∈ Icc (0 : ℝ) 1, ρ ≤ ‖TorusLift d (q₀ + t • (q₁ - q₀))‖) →
      |gLift d s a q₁ - gLift d s a q₀| ≤ C * ‖q₁ - q₀‖ * ρ ^ (-s - 1) := by
  obtain ⟨C, hC0, hC⟩ := fderiv_gLift_le hd hs hsd ha
  refine ⟨C, hC0, fun q₀ q₁ ρ hρ hseg => ?_⟩
  have hmem : ∀ x ∈ segment ℝ q₀ q₁, ρ ≤ ‖TorusLift d x‖ := by
    intro x hx
    rw [segment_eq_image'] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact hseg t ht
  have hne : ∀ x ∈ segment ℝ q₀ q₁, TorusLift d x ≠ 0 := fun x hx h => by
    have := hmem x hx; rw [h, norm_zero] at this; linarith
  have hdiff : ∀ x ∈ segment ℝ q₀ q₁, DifferentiableAt ℝ (gLift d s a) x :=
    fun x hx => differentiableAt_gLift hsd (hne x hx)
  have hbd : ∀ x ∈ segment ℝ q₀ q₁, ‖fderiv ℝ (gLift d s a) x‖ ≤ C * ρ ^ (-s - 1) := by
    intro x hx
    refine (hC x (hne x hx)).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    exact Real.rpow_le_rpow_of_nonpos hρ (hmem x hx) (by linarith)
  have h := (convex_segment q₀ q₁).norm_image_sub_le_of_norm_fderiv_le hdiff hbd
    (left_mem_segment ℝ q₀ q₁) (right_mem_segment ℝ q₀ q₁)
  rw [Real.norm_eq_abs] at h
  calc _ ≤ C * ρ ^ (-s - 1) * ‖q₁ - q₀‖ := h
    _ = _ := by ring

end RieszPoincare.Providers.SmoothCase.MicroDilute
