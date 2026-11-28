import RieszPoincare.Providers.WholeRmesoDrift.Identities
import RieszPoincare.Providers.WholeRmesoDrift.Pair
import RieszPoincare.Providers.WholeRmesoDrift.Population

set_option autoImplicit false

/-!
# Ingredients of `drift_of_steps`: first-order expansion, field increments, confinement terms

* `dD_energy_first` — `D_W U = ∑_i ∇V(x_i)·W(x_i) + (coupling/(Ns)) ∑_{i<l} ∇G(x_i−x_l)·(W_i − W_l)`
  off collisions (or at zero coupling);
* `W_sub_le` — `|W(x) − W(y)| ≤ C_W 17^{d/2} χ(x)|x−y|` for `|x−y| ≤ r + |x−c|/2` (mean value
  with `|∇W| ≤ C_W χ` and the comparability of `χ`);
* `well_first_le`, `well_second_le`, `neg_div_le` — the confinement and divergence terms
  (source L3114–L3122, L3140–L3144).
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RieszPoincare.Providers.WholeRmesoDrift

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP RieszPoincare.Providers.WholeRmeso RieszPoincare.WholeTail.Kraichnan

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

lemma gibbsEnergy_split (V : OneParticle (n + 1) → ℝ) {s : ℝ} (coupling : ℝ) :
    gibbsEnergy (n + 1) N V s coupling = fun Y => ∑ i, V (ParticlePosition Y i) +
      coupling / N / s * ∑ i, ∑ l, pairFn s i l Y := by
  funext Y
  simp only [gibbsEnergy, PairInteraction, RieszKernel, pairFn, if_true, eq_self_iff_true,
    ↓reduceIte]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs
  · ring
  · simp

lemma hasFDerivAt_pairFn {s : ℝ} (i l : Fin N) {X : ParticleConfig (n + 1) N}
    (hX : X ∉ CollisionSet (n + 1) N) :
    HasFDerivAt (pairFn (n := n) s i l)
      (if i < l then (fderiv ℝ (fun y : E n => ‖y‖ ^ (-s))
        (ParticlePosition X i - ParticlePosition X l)).comp (diffCLM n N i l) else 0) X := by
  by_cases hil : i < l
  · simp only [hil, if_true]
    have hz : ParticlePosition X i - ParticlePosition X l ≠ 0 := fun h0 =>
      hX ⟨i, l, hil, sub_eq_zero.mp h0⟩
    have hG : DifferentiableAt ℝ (fun y : E n => ‖y‖ ^ (-s)) (diffCLM n N i l X) := by
      rw [diffCLM_apply]
      exact (contDiffAt_rpow_norm (s := s) hz).differentiableAt two_ne_zero
    have e : pairFn (n := n) (N := N) s i l =
        fun Y => (fun y : E n => ‖y‖ ^ (-s)) (diffCLM n N i l Y) := by
      funext Y; simp [pairFn, hil]
    rw [e]
    exact hG.hasFDerivAt.comp X (diffCLM n N i l).hasFDerivAt
  · simp only [hil, if_false]
    have e : pairFn (n := n) (N := N) s i l = fun _ => 0 := by funext Y; simp [pairFn, hil]
    rw [e]; exact hasFDerivAt_const 0 X

/-- `D_W U` in closed form. -/
lemma dD_energy_first {V : OneParticle (n + 1) → ℝ} (hV : Differentiable ℝ V) (s coupling : ℝ)
    (W : (E n) → E n) {X : ParticleConfig (n + 1) N}
    (hX : coupling = 0 ∨ X ∉ CollisionSet (n + 1) N) :
    dD (gibbsEnergy (n + 1) N V s coupling) (commonField W) X =
      ∑ i, fderiv ℝ V (ParticlePosition X i) (W (ParticlePosition X i)) +
        coupling / N / s * ∑ i, ∑ l, (if i < l then
          fderiv ℝ (fun y : E n => ‖y‖ ^ (-s)) (ParticlePosition X i - ParticlePosition X l)
            (W (ParticlePosition X i) - W (ParticlePosition X l)) else 0) := by
  rcases hX with h0 | hX
  · subst h0
    rw [gibbsEnergy_zero, dD_sum_comp hV]
    simp
  · rw [gibbsEnergy_split V coupling]
    have h1 : HasFDerivAt (fun Y : ParticleConfig (n + 1) N => ∑ i, V (ParticlePosition Y i))
        (∑ i, (fderiv ℝ V (ParticlePosition X i)).comp (posCLM (n + 1) N i)) X :=
      HasFDerivAt.fun_sum (u := Finset.univ)
        (A := fun i (Y : ParticleConfig (n + 1) N) => V (ParticlePosition Y i)) fun i _ =>
          (hV _).hasFDerivAt.comp X (posCLM (n + 1) N i).hasFDerivAt
    have h2 : HasFDerivAt (fun Y : ParticleConfig (n + 1) N => ∑ i, ∑ l, pairFn s i l Y)
        (∑ i, ∑ l, (if i < l then (fderiv ℝ (fun y : E n => ‖y‖ ^ (-s))
          (ParticlePosition X i - ParticlePosition X l)).comp (diffCLM n N i l) else 0)) X :=
      HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        HasFDerivAt.fun_sum (u := Finset.univ) fun l _ => hasFDerivAt_pairFn i l hX
    have h3 : HasFDerivAt (fun Y : ParticleConfig (n + 1) N => ∑ i, V (ParticlePosition Y i) +
        coupling / N / s * ∑ i, ∑ l, pairFn s i l Y) _ X := h1.add (h2.const_mul (coupling / N / s))
    unfold dD
    rw [h3.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, posCLM_apply,
      particlePosition_commonField, smul_eq_mul]
    congr 2
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · simp [diffCLM_apply, particlePosition_commonField]
    · simp

lemma fieldProps_CW_nonneg {CW : ℝ} {j : ℕ} {c : E n} {W : (E n) → E n}
    (hW : FieldProps CW j c W) : 0 ≤ CW := by
  have h1 := (hW.2.2 c).trans' (norm_nonneg _)
  have hc : 0 < chiP j c c := by rw [chiP_eq_Qf]; exact Real.rpow_pos_of_pos (Qf_pos j c c) _
  by_contra hneg; push_neg at hneg; nlinarith

/-- Mean value bound for the field. -/
lemma W_sub_le {CW : ℝ} {j : ℕ} {c : E n} {W : (E n) → E n} (hW : FieldProps CW j c W)
    {x y : E n} (hxy : ‖x - y‖ ≤ side j + ‖x - c‖ / 2) :
    ‖W x - W y‖ ≤ CW * (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * chiP j c x * ‖x - y‖ := by
  have hd : Differentiable ℝ W := hW.1.differentiable (by simp)
  have hCW : 0 ≤ CW := fieldProps_CW_nonneg hW
  have h := mvt_ball (f := W) hd (x := x) (y := y)
    (C := CW * ((17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * chiP j c x)) fun z hz => by
      refine (hW.2.2 z).trans ?_
      have hz' : ‖x - z‖ ≤ side j + ‖x - c‖ / 2 := by
        rw [norm_sub_rev]; rw [norm_sub_rev y x] at hz; linarith
      exact mul_le_mul_of_nonneg_left (chiP_le_of_near j c hz') hCW
  rw [norm_sub_rev, norm_sub_rev y x] at h
  calc ‖W x - W y‖ ≤ CW * ((17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * chiP j c x) * ‖x - y‖ := h
    _ = _ := by ring

/-- `|∇G(z)·w| ≤ s|z|^{-s-1}|w|`. -/
lemma first_pair_le {s : ℝ} (hs : 0 < s) {z : E n} (hz : z ≠ 0) (w : E n) :
    fderiv ℝ (fun y : E n => ‖y‖ ^ (-s)) z w ≤ s * ‖z‖ ^ (-s - 1) * ‖w‖ := by
  rw [← inner_gradient_eq_fderiv]
  refine (real_inner_le_norm _ _).trans (le_of_eq ?_)
  rw [norm_gradient_norm_rpow hs hz]

lemma bracket_le (c x : E n) (j : ℕ) : bracket x ≤ 1 + ‖c‖ + RX j c x := by
  have hr := side_pos j
  have h1 : ‖x‖ ≤ ‖c‖ + ‖x - c‖ := by
    calc ‖x‖ = ‖c + (x - c)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have h2 : bracket x ≤ 1 + ‖x‖ := by
    unfold bracket
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [norm_nonneg x]
  unfold RX; linarith

/-- First-order confinement term (source L3116–L3117). -/
lemma well_first_le {Lam : ℝ} {V : OneParticle (n + 1) → ℝ} (hV : RlocalWell (n + 1) Lam V)
    (hLam : 0 ≤ Lam) {CW : ℝ} {j : ℕ} {c : E n} {W : (E n) → E n} (hW : FieldProps CW j c W)
    (x : E n) :
    fderiv ℝ V x (W x) ≤ Lam * CW * ((1 + ‖c‖) * (RX j c x * chiP j c x) +
      RX j c x ^ 2 * chiP j c x) := by
  have hCW := fieldProps_CW_nonneg hW
  have hR := RX_pos j c x
  have hχ := chiP_nonneg j c x
  rw [← inner_gradient_eq_fderiv]
  refine (real_inner_le_norm _ _).trans ?_
  have h1 := hV.2.2 x
  have h2 := hW.2.1 x
  have hb := bracket_le c x j
  calc ‖gradient V x‖ * ‖W x‖ ≤ (Lam * (1 + ‖c‖ + RX j c x)) * (CW * RX j c x * chiP j c x) :=
        mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left hb hLam)) h2 (norm_nonneg _)
          (by positivity)
    _ = _ := by ring

lemma laplacian_V_le {Lam : ℝ} {V : OneParticle (n + 1) → ℝ} (hV : RlocalWell (n + 1) Lam V)
    (x : E n) :
    ∑ a, fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single a 1) (EuclideanSpace.single a 1) ≤
      ((n + 1 : ℕ) : ℝ) * Lam := by
  calc ∑ a, fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single a 1) (EuclideanSpace.single a 1)
      ≤ ∑ _a : Fin (n + 1), Lam := by
        refine Finset.sum_le_sum fun a _ => (hV.2.1 x _).trans (le_of_eq ?_)
        simp
    _ = _ := by simp

/-- Second-order confinement term per particle:
`a(χΔV + h∇h·∇V) ≤ a χ (dΛ + (d/4)Λ(1+|c|+R)/r)`. -/
lemma well_second_le {Lam : ℝ} {V : OneParticle (n + 1) → ℝ} (hV : RlocalWell (n + 1) Lam V)
    (hLam : 0 ≤ Lam) {a : ℝ} (ha : 0 ≤ a) (j : ℕ) (c x : E n) :
    a * (profH j c x ^ 2 * ∑ b, fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single b 1)
        (EuclideanSpace.single b 1) + profH j c x * fderiv ℝ (profH j c) x (gradient V x)) ≤
      a * chiP j c x * (((n + 1 : ℕ) : ℝ) * Lam +
        ((n + 1 : ℕ) : ℝ) / 4 * Lam * (1 + ‖c‖ + RX j c x) / side j) := by
  have hr := side_pos j
  have hχ := chiP_nonneg j c x
  have h1 := laplacian_V_le hV x
  have h2 := abs_h_mul_fderiv_le j c x (gradient V x)
  have hg := (hV.2.2 x).trans (mul_le_mul_of_nonneg_left (bracket_le c x j) hLam)
  have h3 : profH j c x * fderiv ℝ (profH j c) x (gradient V x) ≤
      ((n + 1 : ℕ) : ℝ) / 4 * chiP j c x * (Lam * (1 + ‖c‖ + RX j c x)) / side j := by
    refine (le_abs_self _).trans (h2.trans ?_)
    gcongr
  rw [← chiP_eq_sq]
  have h4 : chiP j c x * ∑ b, fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single b 1)
      (EuclideanSpace.single b 1) ≤ chiP j c x * (((n + 1 : ℕ) : ℝ) * Lam) :=
    mul_le_mul_of_nonneg_left h1 hχ
  have : chiP j c x * ∑ b, fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single b 1)
      (EuclideanSpace.single b 1) + profH j c x * fderiv ℝ (profH j c) x (gradient V x) ≤
      chiP j c x * (((n + 1 : ℕ) : ℝ) * Lam +
        ((n + 1 : ℕ) : ℝ) / 4 * Lam * (1 + ‖c‖ + RX j c x) / side j) := by
    have e : ((n + 1 : ℕ) : ℝ) / 4 * chiP j c x * (Lam * (1 + ‖c‖ + RX j c x)) / side j =
        chiP j c x * (((n + 1 : ℕ) : ℝ) / 4 * Lam * (1 + ‖c‖ + RX j c x) / side j) := by ring
    rw [mul_add]; linarith
  calc a * (chiP j c x * ∑ b, fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single b 1)
        (EuclideanSpace.single b 1) + profH j c x * fderiv ℝ (profH j c) x (gradient V x))
      ≤ a * (chiP j c x * (((n + 1 : ℕ) : ℝ) * Lam +
        ((n + 1 : ℕ) : ℝ) / 4 * Lam * (1 + ‖c‖ + RX j c x) / side j)) :=
        mul_le_mul_of_nonneg_left this ha
    _ = _ := by ring

/-- Divergence term per particle: `−a hΔh ≤ a (d²+d) χ/r²`. -/
lemma neg_div_le {a : ℝ} (ha : 0 ≤ a) (j : ℕ) (c x : E n) :
    -(a * profH j c x * ∑ b, fderiv ℝ (fderiv ℝ (profH j c)) x (EuclideanSpace.single b 1)
        (EuclideanSpace.single b 1)) ≤
      a * ((((n + 1 : ℕ) : ℝ)) ^ 2 + ((n + 1 : ℕ) : ℝ)) * chiP j c x / side j ^ 2 := by
  have hr := side_pos j
  have hh := (profH_pos j c x).le
  have h1 := abs_laplacian_profH_le j c x
  have h2 : -(profH j c x * ∑ b, fderiv ℝ (fderiv ℝ (profH j c)) x (EuclideanSpace.single b 1)
      (EuclideanSpace.single b 1)) ≤ profH j c x *
        (((((n + 1 : ℕ) : ℝ)) ^ 2 + ((n + 1 : ℕ) : ℝ)) * profH j c x / side j ^ 2) := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans h1) hh
  rw [chiP_eq_sq]
  have e : profH j c x * (((((n + 1 : ℕ) : ℝ)) ^ 2 + ((n + 1 : ℕ) : ℝ)) * profH j c x /
      side j ^ 2) = ((((n + 1 : ℕ) : ℝ)) ^ 2 + ((n + 1 : ℕ) : ℝ)) * profH j c x ^ 2 /
        side j ^ 2 := by ring
  rw [e] at h2
  have := mul_le_mul_of_nonneg_left h2 ha
  calc -(a * profH j c x * ∑ b, fderiv ℝ (fderiv ℝ (profH j c)) x (EuclideanSpace.single b 1)
        (EuclideanSpace.single b 1))
      = a * -(profH j c x * ∑ b, fderiv ℝ (fderiv ℝ (profH j c)) x (EuclideanSpace.single b 1)
        (EuclideanSpace.single b 1)) := by ring
    _ ≤ _ := this
    _ = _ := by ring

/-- `r^{2−ξ} (K/r)^{-ξ} = r² K^{-ξ}`. -/
lemma side_rpow_lam (j : ℕ) {K ξ : ℝ} (hK : 0 < K) :
    side j ^ (2 - ξ) * (K / side j) ^ (-ξ) = side j ^ (2 : ℝ) * K ^ (-ξ) := by
  have hr := side_pos j
  rw [Real.div_rpow hK.le hr.le, Real.rpow_neg hr.le, div_inv_eq_mul, ← mul_assoc,
    mul_right_comm, ← Real.rpow_add hr, sub_add_cancel]

end RieszPoincare.Providers.WholeRmesoDrift
