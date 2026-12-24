module

public import RieszPoincare.Providers.SmoothCase.Micro.DiluteChamber

@[expose] public section

set_option autoImplicit false

/-!
# `lem:dilute` (source L1325–L1403)

INTERNAL PROVIDER STATEMENT (no frozen counterpart): the graph node `lem:dilute`.

> In the unit cube let `m' ≥ 1` labels have density proportional to `e^{-H_0}` against uniform
> product probability, with `H_0 = (γ/m') ∑_{i<j} G(y_i - y_j)`, `γ ≥ 0`. Suppose `G` is even,
> nonnegative and `|G(z) - c|z|^{-s}| ≤ C_0`, with `0 < s < d` and `c > 0`. Set `A = 2s + 3`.
> If `γ (m')^A ≤ 1`, the symmetric tests satisfy a Poincaré inequality with a coefficient
> depending only on `d, s, c, C_0`. The full density is bounded above by a constant relative to
> uniform product probability.

Encoding.  Labels in flat coordinates `x : Fin n × Fin d → ℝ`, the unit cube
`Chamber.cubeSet n d = [0,1]^{n×d}` (Lebesgue measure on it is the uniform product probability);
`|z|` is the Euclidean norm of `z ∈ EuclideanSpace ℝ (Fin d)`; the hypothesis on `G` is imposed
for `z ≠ 0` (`|z|^{-s}` is undefined at `0`); `G` is assumed measurable (implicit in the source:
`e^{-H_0}` is a density).  Writing `w = e^{-H_0}` (`wt γ G`) and `Z = ∫_{cube} w`, "Poincaré
coefficient `C`" is `Var_μ f ≤ C E_μ |∇f|²` for `μ = Z^{-1} w · Leb|_{cube}`, stated multiplied by
`Z`; symmetric tests are `C¹` functions with `f ∘ permP σ = f`; the density bound is
`w/Z ≤ C`.  `C` is chosen after `d, s, c, C_0` and before `n, G, γ, f`.

Route: `chamber_gibbs_poincare` (all `n ≥ 1`, endpoint `v_* = 1/(2n)`, see `DiluteChamber`), and
the reduction of the cube to the ordered chamber for permutation-invariant integrands
(`integral_cube_eq`, L1401–L1403).  Proof-route deviations: (i) `v_* = 1/(2n)` (constants only);
(ii) the case `n = 1` is covered by the same argument (the chamber is then the cube and
`H_0 = 0`), instead of the separate cube Poincaré inequality (L1339); (iii) the lower bound on
the partition function comes from the endpoint energy bound and the Jacobian (L1377–L1378),
replacing Jensen and bounded row integrals (L1337–L1338); the hypotheses `s < d`, `c > 0` are then
not needed (stronger statement).
-/

open MeasureTheory Set
open RieszPoincare.Providers.Chamber

namespace RieszPoincare.Providers.SmoothCase.Micro

variable {n d : ℕ}

/-! ### Constants -/

lemma gamma_rpow_le {γ s e : ℝ} {m : ℕ} (hm : 1 ≤ m) (hγ : 0 ≤ γ) (he : e ≤ 2 * s + 3)
    (hsmall : γ * (m : ℝ) ^ (2 * s + 3) ≤ 1) : γ * (m : ℝ) ^ e ≤ 1 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 he) hγ) hsmall

lemma K₁_le {γ s c C₀ : ℝ} {m : ℕ} (hm : 1 ≤ m) (hγ : 0 ≤ γ) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hC₀ : 0 ≤ C₀) (hsmall : γ * (m : ℝ) ^ (2 * s + 3) ≤ 1) :
    γ * m * (c * (m : ℝ) ^ s + 2 * C₀) ≤ c + 2 * C₀ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : γ * (m : ℝ) ^ (s + 1) ≤ 1 := gamma_rpow_le hm hγ (by linarith) hsmall
  have h2 : γ * (m : ℝ) ^ (1 : ℝ) ≤ 1 := gamma_rpow_le hm hγ (by linarith) hsmall
  rw [Real.rpow_add_one hm0.ne'] at h1
  rw [Real.rpow_one] at h2
  have e : γ * m * (c * (m : ℝ) ^ s + 2 * C₀) =
      c * (γ * ((m : ℝ) ^ s * m)) + 2 * C₀ * (γ * m) := by ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_left h2 hC₀]

lemma K₂_le {γ s c C₀ : ℝ} {m : ℕ} (hm : 1 ≤ m) (hγ : 0 ≤ γ) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hC₀ : 0 ≤ C₀) (hsmall : γ * (m : ℝ) ^ (2 * s + 3) ≤ 1) :
    γ * m * (c * ((m : ℝ) / (1 / (2 * m))) ^ s + C₀) ≤ c * 2 ^ s + C₀ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : γ * (m : ℝ) ^ (2 * s + 1) ≤ 1 := gamma_rpow_le hm hγ (by linarith) hsmall
  have h2 : γ * (m : ℝ) ^ (1 : ℝ) ≤ 1 := gamma_rpow_le hm hγ (by linarith) hsmall
  rw [Real.rpow_add_one hm0.ne'] at h1
  rw [Real.rpow_one] at h2
  have e1 : (m : ℝ) / (1 / (2 * m)) = 2 * (m : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]; field_simp
  have e2 : (2 * (m : ℝ) ^ (2 : ℝ)) ^ s = 2 ^ s * (m : ℝ) ^ (2 * s) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hm0.le]
  rw [e1, e2]
  have e : γ * m * (c * (2 ^ s * (m : ℝ) ^ (2 * s)) + C₀) =
      c * 2 ^ s * (γ * ((m : ℝ) ^ (2 * s) * m)) + C₀ * (γ * m) := by ring
  rw [e]
  have hc2 : 0 ≤ c * (2 : ℝ) ^ s := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hc2, mul_le_mul_of_nonneg_left h2 hC₀]

lemma C₀_nonneg (hd : 0 < d) {G : EuclideanSpace ℝ (Fin d) → ℝ} {s c C₀ : ℝ}
    (hG : ∀ z, z ≠ 0 → |G z - c * ‖z‖ ^ (-s)| ≤ C₀) : 0 ≤ C₀ := by
  refine le_trans (abs_nonneg _) (hG (WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1)) ?_)
  intro h
  have := congrArg (fun w : EuclideanSpace ℝ (Fin d) => w ⟨0, hd⟩) h
  simp at this

/-! ### The chamber estimate -/

lemma integrableOn_chamber_of_continuous' (j0 : Fin d) {φ : (Fin n × Fin d → ℝ) → ℝ}
    (hφ : Continuous φ) : IntegrableOn φ (chamberJ j0) := by
  obtain ⟨M, -, hM⟩ := exists_bound_cube hφ
  exact integrableOn_chamber_of_bound j0 hφ.measurable fun x hx => hM x hx.1

section Chamber

variable {G : EuclideanSpace ℝ (Fin d) → ℝ} {s c C₀ γ : ℝ}

/-- **`lem:dilute#transport-variance`** (L1381–L1400) on the ordered chamber, all `n ≥ 1`:
`∫_{ch} (f - m_w)² w ≤ 4 (e^{K_1} + e^{K_2}) ∫_{ch} |∇f|² w`, `w = e^{-H_0}`,
`K_1 = γ n (c n^s + 2C_0)`, `K_2 = γ n (c (2n²)^s + C_0)`. -/
theorem chamber_gibbs_poincare (hd : 0 < d) (hn : 1 ≤ n) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hG0 : ∀ z, 0 ≤ G z) (hG : ∀ z, z ≠ 0 → |G z - c * ‖z‖ ^ (-s)| ≤ C₀) (hGm : Measurable G)
    (hγ : 0 ≤ γ) {f : (Fin n × Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    ∫ x in chamberJ (n := n) ⟨0, hd⟩, (f x - (∫ y in chamberJ (n := n) ⟨0, hd⟩, f y * wt γ G y) /
        ∫ y in chamberJ (n := n) ⟨0, hd⟩, wt γ G y) ^ 2 * wt γ G x ≤
      4 * (Real.exp (γ * n * (c * (n : ℝ) ^ s + 2 * C₀)) +
        Real.exp (γ * n * (c * ((n : ℝ) / (1 / (2 * n))) ^ s + C₀))) *
        ∫ x in chamberJ (n := n) ⟨0, hd⟩, gradSq f x * wt γ G x := by
  set j0 : Fin d := ⟨0, hd⟩
  set ch := chamberJ (n := n) j0
  set w := wt (n := n) γ G
  set K₁ := γ * n * (c * (n : ℝ) ^ s + 2 * C₀)
  set K₂ := γ * n * (c * ((n : ℝ) / (1 / (2 * n))) ^ s + C₀)
  set a : ℝ := 1 / (2 * n)
  set E := ∫ x in ch, gradSq f x * w x
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by
    simp only [a]; rw [div_le_one (by positivity)]; linarith
  have hna : (n : ℝ) * a = 1 / 2 := by simp only [a]; field_simp
  have hch : MeasurableSet ch := measurableSet_chamberJ j0
  have hwm : Measurable w := measurable_wt hGm
  have hw0 : ∀ x, 0 ≤ w x := fun x => (wt_pos x).le
  have hw1 : ∀ x, w x ≤ 1 := wt_le_one hγ hG0
  have habs : ∀ x, |w x| ≤ 1 := abs_wt_le_one hγ hG0
  have hfc : Continuous f := hf.continuous
  have hE : 0 ≤ E := setIntegral_nonneg hch fun x _ => mul_nonneg (gradSq_nonneg f x) (hw0 x)
  set g : (Fin n × Fin d → ℝ) → ℝ := fun x => f (flowT j0 a x)
  have hg : ContDiff ℝ 1 g := contDiff_comp_flowT j0 hf a
  have hgc : Continuous g := hg.continuous
  set c' := ∫ y, g y ∂chamberLaw n d hd
  -- integrability
  have iw : IntegrableOn w ch := integrableOn_chamber_of_bound j0 hwm (M := 1) fun x _ => habs x
  have ifw : IntegrableOn (fun x => f x * w x) ch :=
    integrableOn_chamber_of_continuous j0 hfc hwm habs
  have iffw : IntegrableOn (fun x => f x ^ 2 * w x) ch :=
    integrableOn_chamber_of_continuous j0 (hfc.pow 2) hwm habs
  have hZ : 0 < ∫ x in ch, w x := by
    rw [integral_pos_iff_support_of_nonneg (fun x => hw0 x) iw]
    have : Function.support w = univ := Set.eq_univ_of_forall fun x => (wt_pos x).ne'
    rw [this, Measure.restrict_apply_univ, volume_chamberJ]
    simp [Nat.factorial_ne_zero]
  -- step 1: the weighted mean
  have s1 := integral_sq_sub_mean_le iw ifw iffw hZ c'
  -- step 2: split at `f ∘ T_a`
  have i21 : IntegrableOn (fun x => (g x - f x) ^ 2 * w x) ch :=
    integrableOn_chamber_of_continuous j0 ((hgc.sub hfc).pow 2) hwm habs
  have i22 : IntegrableOn (fun x => (g x - c') ^ 2 * w x) ch :=
    integrableOn_chamber_of_continuous j0 ((hgc.sub continuous_const).pow 2) hwm habs
  have i20 : IntegrableOn (fun x => (f x - c') ^ 2 * w x) ch :=
    integrableOn_chamber_of_continuous j0 ((hfc.sub continuous_const).pow 2) hwm habs
  have s2 : ∫ x in ch, (f x - c') ^ 2 * w x ≤
      2 * (∫ x in ch, (g x - f x) ^ 2 * w x) + 2 * ∫ x in ch, (g x - c') ^ 2 * w x := by
    have hsum : ∫ x in ch, (2 * ((g x - f x) ^ 2 * w x) + 2 * ((g x - c') ^ 2 * w x)) =
        2 * (∫ x in ch, (g x - f x) ^ 2 * w x) + 2 * ∫ x in ch, (g x - c') ^ 2 * w x := by
      rw [integral_add (i21.const_mul _) (i22.const_mul _), integral_const_mul,
        integral_const_mul]
    rw [← hsum]
    refine integral_mono i20 ((i21.const_mul _).add (i22.const_mul _)) fun x => ?_
    have : (f x - c') ^ 2 ≤ 2 * (g x - f x) ^ 2 + 2 * (g x - c') ^ 2 := by
      nlinarith [sq_nonneg (g x - f x + (g x - c'))]
    nlinarith [hw0 x]
  -- step 3: the path term
  have s3 : ∫ x in ch, (g x - f x) ^ 2 * w x ≤ 2 * Real.exp K₁ * E := by
    have hB : ∀ v ∈ Ioc (0 : ℝ) a, ∫ x in ch, gradSq f (flowT j0 v x) * w x ≤
        2 * Real.exp K₁ * E := fun v hv =>
      setIntegral_flowT_wt_le j0 hn hs hc hG0 hG hGm hγ (continuous_gradSq hf)
        (gradSq_nonneg f) hv.1.le (by nlinarith [hv.2])
    have h := setIntegral_sq_flowT_sub_le_of_bound j0 hn hf hwm hw0 hw1 ha0.le ha1 hB
    have hB0 : 0 ≤ 2 * Real.exp K₁ * E := by positivity
    calc _ ≤ a * n * (a * (2 * Real.exp K₁ * E)) := h
      _ = (1 / 2) * a * (2 * Real.exp K₁ * E) := by rw [mul_comm a, hna]; ring
      _ ≤ 2 * Real.exp K₁ * E := by nlinarith
  -- step 4: the chamber Poincaré inequality for `f ∘ T_a`
  have s4 : ∫ x in ch, (g x - c') ^ 2 * w x ≤ 2 * Real.exp K₂ * E := by
    have ia : IntegrableOn (fun x => (g x - c') ^ 2) ch :=
      integrableOn_chamber_of_continuous' j0 ((hgc.sub continuous_const).pow 2)
    have ib : IntegrableOn (gradSq g) ch :=
      integrableOn_chamber_of_continuous' j0 (continuous_gradSq hg)
    have ic : IntegrableOn (fun x => gradSq f (flowT j0 a x)) ch :=
      integrableOn_chamber_of_continuous' j0
        ((continuous_gradSq hf).comp (continuous_flowT j0 a))
    have id : IntegrableOn (fun x => gradSq f (flowT j0 a x) * w (flowT j0 a x)) ch :=
      integrableOn_chamber_of_continuous j0 ((continuous_gradSq hf).comp (continuous_flowT j0 a))
        (hwm.comp (continuous_flowT j0 a).measurable) fun x => habs _
    have iE : IntegrableOn (fun x => gradSq f x * w x) ch :=
      integrableOn_chamber_of_continuous j0 (continuous_gradSq hf) hwm habs
    calc ∫ x in ch, (g x - c') ^ 2 * w x ≤ ∫ x in ch, (g x - c') ^ 2 :=
          setIntegral_mono_on i22 ia hch fun x _ =>
            mul_le_of_le_one_right (sq_nonneg _) (hw1 x)
      _ ≤ ∫ x in ch, gradSq g x := chamber_poincare_unnorm hd hg
      _ ≤ ∫ x in ch, gradSq f (flowT j0 a x) :=
          setIntegral_mono_on ib ic hch fun x _ =>
            gradSq_comp_flowT_le j0 (hf.differentiable one_ne_zero) ha0.le ha1 x
      _ ≤ ∫ x in ch, Real.exp K₂ * (gradSq f (flowT j0 a x) * w (flowT j0 a x)) :=
          setIntegral_mono_on ic (id.const_mul _) hch fun x hx => by
            have h := wt_flowT_end_ge j0 hn hs hc hG hγ hx ha0 ha1 (G := G)
            have h' : 1 ≤ Real.exp K₂ * w (flowT j0 a x) := by
              have := mul_le_mul_of_nonneg_left h (Real.exp_pos K₂).le
              rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
            calc gradSq f (flowT j0 a x) = gradSq f (flowT j0 a x) * 1 := (mul_one _).symm
              _ ≤ gradSq f (flowT j0 a x) * (Real.exp K₂ * w (flowT j0 a x)) :=
                  mul_le_mul_of_nonneg_left h' (gradSq_nonneg f _)
              _ = _ := by ring
      _ = Real.exp K₂ * ∫ x in ch, (fun y => gradSq f y * w y) (flowT j0 a x) :=
          integral_const_mul _ _
      _ ≤ Real.exp K₂ * (((1 - a) ^ n)⁻¹ * E) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact setIntegral_comp_flowT_le j0 hn ha0.le (by linarith [show a ≤ 1 / 2 by nlinarith])
            ((continuous_gradSq hf).measurable.mul hwm)
            (fun x => mul_nonneg (gradSq_nonneg f x) (hw0 x)) iE
      _ ≤ Real.exp K₂ * (2 * E) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (inv_one_sub_pow_le_two hn ha0.le hna.le) hE) (Real.exp_pos _).le
      _ = 2 * Real.exp K₂ * E := by ring
  calc _ ≤ ∫ x in ch, (f x - c') ^ 2 * w x := s1
    _ ≤ 2 * (∫ x in ch, (g x - f x) ^ 2 * w x) + 2 * ∫ x in ch, (g x - c') ^ 2 * w x := s2
    _ ≤ 2 * (2 * Real.exp K₁ * E) + 2 * (2 * Real.exp K₂ * E) := by linarith [s3, s4]
    _ = 4 * (Real.exp K₁ + Real.exp K₂) * E := by ring

/-- Lower bound for the chamber partition function (L1377–L1378): `∫_{ch} e^{-H_0} ≥
e^{-K_2} |ch| / 2`. -/
theorem chamber_partition_ge (hd : 0 < d) (hn : 1 ≤ n) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hG0 : ∀ z, 0 ≤ G z) (hG : ∀ z, z ≠ 0 → |G z - c * ‖z‖ ^ (-s)| ≤ C₀) (hGm : Measurable G)
    (hγ : 0 ≤ γ) :
    Real.exp (-(γ * n * (c * ((n : ℝ) / (1 / (2 * n))) ^ s + C₀))) *
        (volume (chamberJ (n := n) (⟨0, hd⟩ : Fin d))).toReal ≤
      2 * ∫ x in chamberJ (n := n) ⟨0, hd⟩, wt γ G x := by
  set j0 : Fin d := ⟨0, hd⟩
  set ch := chamberJ (n := n) j0
  set w := wt (n := n) γ G
  set K₂ := γ * n * (c * ((n : ℝ) / (1 / (2 * n))) ^ s + C₀)
  set a : ℝ := 1 / (2 * n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by
    simp only [a]; rw [div_le_one (by positivity)]; linarith
  have hna : (n : ℝ) * a = 1 / 2 := by simp only [a]; field_simp
  have hch : MeasurableSet ch := measurableSet_chamberJ j0
  have hwm : Measurable w := measurable_wt hGm
  have habs : ∀ x, |w x| ≤ 1 := abs_wt_le_one hγ hG0
  have iw : IntegrableOn w ch := integrableOn_chamber_of_bound j0 hwm (M := 1) fun x _ => habs x
  have iwT : IntegrableOn (fun x => w (flowT j0 a x)) ch :=
    integrableOn_chamber_of_bound j0 (hwm.comp (continuous_flowT j0 a).measurable) (M := 1)
      fun x _ => habs _
  have h1 : ∫ x in ch, Real.exp (-K₂) ≤ ∫ x in ch, w (flowT j0 a x) :=
    setIntegral_mono_on (integrableOn_const (volume_chamberJ_ne_top j0)) iwT hch fun x hx =>
      wt_flowT_end_ge j0 hn hs hc hG hγ hx ha0 ha1
  have h2 : ∫ x in ch, w (flowT j0 a x) ≤ ((1 - a) ^ n)⁻¹ * ∫ x in ch, w x :=
    setIntegral_comp_flowT_le j0 hn ha0.le (by nlinarith) hwm (fun x => (wt_pos x).le) iw
  have h3 : ((1 - a) ^ n)⁻¹ * ∫ x in ch, w x ≤ 2 * ∫ x in ch, w x :=
    mul_le_mul_of_nonneg_right (inv_one_sub_pow_le_two hn ha0.le hna.le)
      (setIntegral_nonneg hch fun x _ => (wt_pos x).le)
  rw [setIntegral_const, smul_eq_mul, measureReal_def] at h1
  linarith

end Chamber

/-! ### Symmetrization: from the chamber to the cube (L1401–L1403) -/

lemma permP_eq_piCongrLeft (σ : Equiv.Perm (Fin n)) :
    permP (d := d) σ = MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin d => ℝ)
      (Equiv.prodCongr σ (Equiv.refl (Fin d))).symm := by
  funext x q
  have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n × Fin d => ℝ)
    (Equiv.prodCongr σ (Equiv.refl (Fin d))).symm x ((Equiv.prodCongr σ (Equiv.refl _)) q)
  rw [Equiv.symm_apply_apply] at this
  exact this.symm

lemma measurePreserving_permP (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (permP (d := d) σ) volume volume := by
  rw [permP_eq_piCongrLeft]
  exact volume_measurePreserving_piCongrLeft (fun _ : Fin n × Fin d => ℝ) _

lemma measurableEmbedding_permP (σ : Equiv.Perm (Fin n)) :
    MeasurableEmbedding (permP (d := d) σ) := by
  rw [permP_eq_piCongrLeft]; exact MeasurableEquiv.measurableEmbedding _

lemma preimage_permP_chamberJ (j0 : Fin d) (σ : Equiv.Perm (Fin n)) :
    permP σ ⁻¹' chamberJ j0 = permChamber j0 σ := by
  ext x
  simp only [mem_preimage, chamberJ, permChamber, mem_ofPred_eq]
  have hfc : firstCoords j0 (permP σ x) = firstCoords j0 x ∘ σ := by
    funext i; simp [firstCoords, permP]
  rw [hfc]
  refine and_congr ⟨fun h p => ?_, fun h p => h _⟩ Iff.rfl
  have := h (σ.symm p.1, p.2)
  simpa [permP] using this

lemma restrict_cubeSet_eq (j0 : Fin d) :
    volume.restrict (cubeSet n d) =
      ∑ τ : Equiv.Perm (Fin n), volume.restrict (permChamber j0 τ) := by
  ext A hA
  rw [Measure.restrict_apply hA, Measure.finsetSum_apply]
  rw [volume_inter_cube j0 A hA]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Measure.restrict_apply hA]

lemma permChamber_subset (j0 : Fin d) (τ : Equiv.Perm (Fin n)) :
    permChamber j0 τ ⊆ cubeSet n d := fun x hx p _ => hx.1 p

/-- For a permutation-invariant integrand, the cube integral is `n!` times the chamber
integral (L1401–L1403). -/
theorem integral_cube_eq (j0 : Fin d) {F : (Fin n × Fin d → ℝ) → ℝ}
    (hFi : IntegrableOn F (cubeSet n d)) (hF : ∀ (σ : Equiv.Perm (Fin n)) x, F (permP σ x) = F x) :
    ∫ x in cubeSet n d, F x = (Nat.factorial n : ℝ) * ∫ x in chamberJ j0, F x := by
  rw [restrict_cubeSet_eq j0, integral_finsetSum_measure fun τ _ =>
    hFi.mono_set (permChamber_subset j0 τ)]
  have h : ∀ τ : Equiv.Perm (Fin n), ∫ x in permChamber j0 τ, F x = ∫ x in chamberJ j0, F x := by
    intro τ
    rw [← preimage_permP_chamberJ j0 τ]
    have := (measurePreserving_permP (d := d) τ).setIntegral_preimage_emb
      (measurableEmbedding_permP τ) F (chamberJ j0)
    rw [← this]
    refine setIntegral_congr_fun ((measurableSet_chamberJ j0).preimage
      (measurableEmbedding_permP τ).measurable) fun x _ => (hF τ x).symm
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

/-! ### Invariance of the weight and of `|∇f|²` -/

lemma pdiff_permP (σ : Equiv.Perm (Fin n)) (x : Fin n × Fin d → ℝ) (i j : Fin n) :
    pdiff (permP σ x) i j = pdiff x (σ i) (σ j) := rfl

/-- `∑_{i<j} K(i,j) = ∑_{i<j} K(σi, σj)` for a symmetric `K`. -/
lemma pairSum_perm {M : Fin n → Fin n → ℝ} (hM : ∀ i j, M i j = M j i)
    (σ : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n, if i < j then M (σ i) (σ j) else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then M i j else 0 := by
  have key : ∀ M' : Fin n → Fin n → ℝ, (∀ i j, M' i j = M' j i) →
      2 * (∑ i : Fin n, ∑ j : Fin n, if i < j then M' i j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then M' i j else 0 := by
    intro M' hM'
    have hsplit : (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then M' i j else 0) =
        (∑ i : Fin n, ∑ j : Fin n, if i < j then M' i j else 0) +
          ∑ i : Fin n, ∑ j : Fin n, if j < i then M' i j else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.ne, not_lt.2 h.le]
      · simp [h]
      · simp [h, h.ne', not_lt.2 h.le]
    have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then M' i j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then M' i j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hM' j i]
    rw [hsplit, hswap]; ring
  have h1 := key (fun i j => M (σ i) (σ j)) fun i j => hM _ _
  have h2 := key M hM
  have h3 : (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then M (σ i) (σ j) else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then M i j else 0 := by
    rw [← Equiv.sum_comp σ (fun i => ∑ j : Fin n, if i ≠ j then M i j else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp σ (fun j => if σ i ≠ j then M (σ i) j else 0)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [σ.injective.ne_iff]
  linarith

lemma diluteH_permP {γ : ℝ} {G : EuclideanSpace ℝ (Fin d) → ℝ} (hGe : ∀ z, G (-z) = G z)
    (σ : Equiv.Perm (Fin n)) (x : Fin n × Fin d → ℝ) :
    diluteH γ G (permP σ x) = diluteH γ G x := by
  unfold diluteH
  simp only [pdiff_permP]
  congr 1
  refine pairSum_perm (M := fun i j => G (pdiff x i j)) (fun i j => ?_) σ
  rw [← hGe]; congr 1
  ext a; simp [pdiff_apply]

lemma wt_permP {γ : ℝ} {G : EuclideanSpace ℝ (Fin d) → ℝ} (hGe : ∀ z, G (-z) = G z)
    (σ : Equiv.Perm (Fin n)) (x : Fin n × Fin d → ℝ) : wt γ G (permP σ x) = wt γ G x := by
  unfold wt; rw [diluteH_permP hGe]

/-- `permP σ` as a continuous linear map. -/
noncomputable def permL (σ : Equiv.Perm (Fin n)) :
    (Fin n × Fin d → ℝ) →L[ℝ] (Fin n × Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.funLeft ℝ ℝ (Equiv.prodCongr σ (Equiv.refl (Fin d))))

lemma permL_apply (σ : Equiv.Perm (Fin n)) (x : Fin n × Fin d → ℝ) :
    permL σ x = permP σ x := rfl

lemma permL_single (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin d) :
    permL σ (Pi.single p 1) = (Pi.single (σ.symm p.1, p.2) 1 : Fin n × Fin d → ℝ) := by
  funext q
  rw [permL_apply]
  simp only [permP, Pi.single_apply]
  congr 1
  apply propext
  constructor
  · intro h; rw [← h]; simp
  · intro h; rw [h]; simp

/-- `|∇f|²` is invariant under relabelling for a symmetric `f`. -/
lemma gradSq_permP {f : (Fin n × Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) x, f (permP σ x) = f x) (σ : Equiv.Perm (Fin n))
    (x : Fin n × Fin d → ℝ) : gradSq f (permP σ x) = gradSq f x := by
  have hcomp : HasFDerivAt (fun y => f (permP σ y)) ((fderiv ℝ f (permP σ x)).comp (permL σ)) x :=
    (hf _).hasFDerivAt.comp x (permL σ).hasFDerivAt
  have heq : (fun y => f (permP σ y)) = f := funext (hsym σ)
  rw [heq] at hcomp
  unfold gradSq
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, permL_single]
  exact (Fintype.sum_equiv ((Equiv.prodCongr σ.symm (Equiv.refl (Fin d))))
    (fun p => (fderiv ℝ f (permP σ x) (Pi.single (σ.symm p.1, p.2) 1)) ^ 2)
    (fun p => (fderiv ℝ f (permP σ x) (Pi.single p 1)) ^ 2)
    (fun p => rfl)).symm

/-! ### `lem:dilute` -/

lemma cubeSet_eq : cubeSet n d = {x : Fin n × Fin d → ℝ | ∀ p, x p ∈ Icc (0 : ℝ) 1} :=
  Set.ext fun x => ⟨fun h p => h p (mem_univ _), fun h p _ => h p⟩

lemma integrableOn_cube_of_continuous {φ : (Fin n × Fin d → ℝ) → ℝ} (hφ : Continuous φ)
    {w : (Fin n × Fin d → ℝ) → ℝ} (hw : Measurable w) (hw1 : ∀ x, |w x| ≤ 1) :
    IntegrableOn (fun x => φ x * w x) (cubeSet n d) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_cube hφ
  refine Measure.integrableOn_of_bounded (M := M) (by rw [volume_cubeSet]; simp)
    (hφ.measurable.mul hw).aestronglyMeasurable
    ((ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Icc)).2
      (ae_of_all _ fun x hx => ?_))
  rw [Real.norm_eq_abs, abs_mul]
  calc |φ x| * |w x| ≤ M * 1 :=
        mul_le_mul (hM x fun p => hx p (mem_univ _)) (hw1 x) (abs_nonneg _) hM0
    _ = M := mul_one M

/-- **`lem:dilute`** (source L1325–L1335). -/
theorem dilute {d : ℕ} (hd : 0 < d) {s c C₀ : ℝ} (hs : 0 < s) (_hsd : s < (d : ℝ))
    (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ G : EuclideanSpace ℝ (Fin d) → ℝ, Measurable G →
      (∀ z, G (-z) = G z) → (∀ z, 0 ≤ G z) → (∀ z, z ≠ 0 → |G z - c * ‖z‖ ^ (-s)| ≤ C₀) →
      ∀ γ : ℝ, 0 ≤ γ → γ * (n : ℝ) ^ (2 * s + 3) ≤ 1 →
      (∀ f : (Fin n × Fin d → ℝ) → ℝ, ContDiff ℝ 1 f →
        (∀ (σ : Equiv.Perm (Fin n)) (x : Fin n × Fin d → ℝ), f (permP σ x) = f x) →
        ∫ x in cubeSet n d, (f x - (∫ y in cubeSet n d, f y * wt γ G y) /
            ∫ y in cubeSet n d, wt γ G y) ^ 2 * wt γ G x ≤
          C * ∫ x in cubeSet n d, gradSq f x * wt γ G x) ∧
      ∀ x : Fin n × Fin d → ℝ, wt γ G x ≤ C * ∫ y in cubeSet n d, wt γ G y := by
  set C := 4 * (Real.exp (c + 2 * C₀) + Real.exp (c * 2 ^ s + C₀))
  refine ⟨C, by positivity, fun n hn G hGm hGe hG0 hG γ hγ hsmall => ?_⟩
  set j0 : Fin d := ⟨0, hd⟩
  have hC₀ : 0 ≤ C₀ := C₀_nonneg hd hG
  have hK₁ := K₁_le hn hγ hs.le hc.le hC₀ hsmall
  have hK₂ := K₂_le hn hγ hs.le hc.le hC₀ hsmall
  set w := wt (n := n) γ G
  have hwm : Measurable w := measurable_wt hGm
  have habs : ∀ x, |w x| ≤ 1 := abs_wt_le_one hγ hG0
  have hwsym : ∀ (σ : Equiv.Perm (Fin n)) x, w (permP σ x) = w x := wt_permP hGe
  have hnf : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hZcube : ∫ y in cubeSet n d, w y = (Nat.factorial n : ℝ) * ∫ y in chamberJ j0, w y := by
    have := integral_cube_eq j0 (F := fun y => 1 * w y)
      (integrableOn_cube_of_continuous continuous_const hwm habs) fun σ x => by
        simp only [hwsym]
    simpa using this
  constructor
  · intro f hf hsym
    have hfc := hf.continuous
    have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
    have hgs := gradSq_permP hdiff hsym
    -- the means agree
    have hS : ∫ y in cubeSet n d, f y * w y =
        (Nat.factorial n : ℝ) * ∫ y in chamberJ j0, f y * w y :=
      integral_cube_eq j0 (integrableOn_cube_of_continuous hfc hwm habs) fun σ x => by
        simp only [hsym, hwsym]
    have hmean : (∫ y in cubeSet n d, f y * w y) / ∫ y in cubeSet n d, w y =
        (∫ y in chamberJ j0, f y * w y) / ∫ y in chamberJ j0, w y := by
      rw [hS, hZcube, mul_div_mul_left _ _ hnf.ne']
    rw [hmean]
    set m := (∫ y in chamberJ j0, f y * w y) / ∫ y in chamberJ j0, w y
    have hL : ∫ x in cubeSet n d, (f x - m) ^ 2 * w x =
        (Nat.factorial n : ℝ) * ∫ x in chamberJ j0, (f x - m) ^ 2 * w x :=
      integral_cube_eq j0 (integrableOn_cube_of_continuous ((hfc.sub continuous_const).pow 2)
        hwm habs) fun σ x => by simp only [hsym, hwsym]
    have hR : ∫ x in cubeSet n d, gradSq f x * w x =
        (Nat.factorial n : ℝ) * ∫ x in chamberJ j0, gradSq f x * w x :=
      integral_cube_eq j0 (integrableOn_cube_of_continuous (continuous_gradSq hf) hwm habs)
        fun σ x => by simp only [hgs, hwsym]
    rw [hL, hR]
    have hch := chamber_gibbs_poincare hd hn hs.le hc.le hG0 hG hGm hγ hf (C₀ := C₀)
    have hE : 0 ≤ ∫ x in chamberJ j0, gradSq f x * w x :=
      setIntegral_nonneg (measurableSet_chamberJ j0) fun x _ =>
        mul_nonneg (gradSq_nonneg f x) (wt_pos x).le
    have hCle : 4 * (Real.exp (γ * n * (c * (n : ℝ) ^ s + 2 * C₀)) +
        Real.exp (γ * n * (c * ((n : ℝ) / (1 / (2 * n))) ^ s + C₀))) ≤ C := by
      have := Real.exp_le_exp.2 hK₁
      have := Real.exp_le_exp.2 hK₂
      simp only [C]; linarith
    calc (Nat.factorial n : ℝ) * ∫ x in chamberJ j0, (f x - m) ^ 2 * w x
        ≤ (Nat.factorial n : ℝ) * (C * ∫ x in chamberJ j0, gradSq f x * w x) := by
          refine mul_le_mul_of_nonneg_left (hch.trans ?_) hnf.le
          exact mul_le_mul_of_nonneg_right hCle hE
      _ = C * ((Nat.factorial n : ℝ) * ∫ x in chamberJ j0, gradSq f x * w x) := by ring
  · intro x
    have hpart := chamber_partition_ge hd hn hs.le hc.le hG0 hG hGm hγ (C₀ := C₀)
    have hvol : (volume (chamberJ (n := n) j0)).toReal = ((Nat.factorial n : ℝ))⁻¹ := by
      rw [volume_chamberJ]; simp
    rw [hvol] at hpart
    have hK : Real.exp (-(c * 2 ^ s + C₀)) ≤
        Real.exp (-(γ * n * (c * ((n : ℝ) / (1 / (2 * n))) ^ s + C₀))) :=
      Real.exp_le_exp.2 (by linarith)
    -- `1 ≤ 2 e^{K} Z`
    have hZ : Real.exp (-(c * 2 ^ s + C₀)) ≤ 2 * ∫ y in cubeSet n d, w y := by
      rw [hZcube]
      have h1 : Real.exp (-(c * 2 ^ s + C₀)) * ((Nat.factorial n : ℝ))⁻¹ ≤
          2 * ∫ x in chamberJ j0, w x :=
        le_trans (mul_le_mul_of_nonneg_right hK (by positivity)) hpart
      have h2 := mul_le_mul_of_nonneg_left h1 hnf.le
      rw [mul_comm (Real.exp _), ← mul_assoc, mul_inv_cancel₀ hnf.ne', one_mul] at h2
      linarith
    have hone : 1 ≤ 2 * Real.exp (c * 2 ^ s + C₀) * ∫ y in cubeSet n d, w y := by
      have := mul_le_mul_of_nonneg_left hZ (Real.exp_pos (c * 2 ^ s + C₀)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      linarith
    have hZ0 : 0 ≤ ∫ y in cubeSet n d, w y :=
      setIntegral_nonneg (MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun y _ =>
        (wt_pos y).le
    calc w x ≤ 1 := wt_le_one hγ hG0 x
      _ ≤ 2 * Real.exp (c * 2 ^ s + C₀) * ∫ y in cubeSet n d, w y := hone
      _ ≤ C * ∫ y in cubeSet n d, w y := by
          refine mul_le_mul_of_nonneg_right ?_ hZ0
          simp only [C]
          nlinarith [Real.exp_pos (c + 2 * C₀), Real.exp_pos (c * 2 ^ s + C₀)]

end RieszPoincare.Providers.SmoothCase.Micro
