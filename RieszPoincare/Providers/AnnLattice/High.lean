module

public import RieszPoincare.Providers.AnnLattice.Common

@[expose] public section

/-!
# `lem:ann#high-frequency` (manuscript L625–L643)

For `|ℓ| ≥ A R` the symmetric second difference is expanded to second order
(`one_add_rpow_taylor2`); after multiplication by `|P_k ℓ|²` the main term is
`p |ℓ|^{-p} gHigh(ℓ̂, k)` with error `O(|k|³/|ℓ|)`.  The lattice average of `gHigh(ℓ̂, k/R)`
converges uniformly in `ℓ̂` (`riemann_uniform`) to the continuum value
`α (d-1)(d-p)/3 > 0` (`integral_gHigh`).
-/

open Real Finset MeasureTheory Filter Topology

namespace RieszPoincare.Providers.AnnLattice

open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.Ann

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- The scalar algebra of the high-frequency expansion, in the normalized variables
`t = |k|/|ℓ|`, `w = k̂·ℓ̂`. -/
lemma alg_high {p C L t w Q ep em : ℝ} (hp : 0 < p) (hp2 : p < 2) (hC : 0 ≤ C) (hL : 0 < L)
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 10) (hw : w ^ 2 ≤ 1) (hQ : Q = L ^ 2 * (1 - w ^ 2))
    (hep : |ep| ≤ 27 * C * t ^ 3) (hem : |em| ≤ 27 * C * t ^ 3) :
    p * ((L * t) ^ 2 * (1 - w ^ 2) * (1 - (p + 2) * w ^ 2)) - (2 + 54 * C) * (L ^ 2 * t ^ 3) ≤
      Q * (2 - (1 + (-p / 2) * (t ^ 2 + 2 * t * w) +
          (-p / 2) * (-p / 2 - 1) / 2 * (t ^ 2 + 2 * t * w) ^ 2 + ep) -
        (1 + (-p / 2) * (t ^ 2 - 2 * t * w) +
          (-p / 2) * (-p / 2 - 1) / 2 * (t ^ 2 - 2 * t * w) ^ 2 + em)) := by
  have hQ0 : 0 ≤ Q := by rw [hQ]; have : 0 ≤ 1 - w ^ 2 := by linarith
                         positivity
  have hQL : Q ≤ L ^ 2 := by rw [hQ]; nlinarith [sq_nonneg w, sq_nonneg L]
  have key : Q * (2 - (1 + (-p / 2) * (t ^ 2 + 2 * t * w) +
          (-p / 2) * (-p / 2 - 1) / 2 * (t ^ 2 + 2 * t * w) ^ 2 + ep) -
        (1 + (-p / 2) * (t ^ 2 - 2 * t * w) +
          (-p / 2) * (-p / 2 - 1) / 2 * (t ^ 2 - 2 * t * w) ^ 2 + em)) =
      p * ((L * t) ^ 2 * (1 - w ^ 2) * (1 - (p + 2) * w ^ 2)) -
        Q * (p * (p + 2) / 4 * t ^ 4) - Q * (ep + em) := by
    rw [hQ]; ring
  have h4 : t ^ 4 ≤ t ^ 3 := by
    have : t ^ 4 = t ^ 3 * t := by ring
    rw [this]; nlinarith [pow_pos ht0 3]
  have hpp : p * (p + 2) / 4 ≤ 2 := by nlinarith
  have hb1 : Q * (p * (p + 2) / 4 * t ^ 4) ≤ L ^ 2 * (2 * t ^ 3) := by
    have h0 : 0 ≤ p * (p + 2) / 4 * t ^ 4 := by positivity
    have h1 : p * (p + 2) / 4 * t ^ 4 ≤ 2 * t ^ 3 := by
      have : p * (p + 2) / 4 * t ^ 4 ≤ 2 * t ^ 4 :=
        mul_le_mul_of_nonneg_right hpp (by positivity)
      linarith
    calc Q * (p * (p + 2) / 4 * t ^ 4) ≤ L ^ 2 * (p * (p + 2) / 4 * t ^ 4) :=
          mul_le_mul_of_nonneg_right hQL h0
      _ ≤ L ^ 2 * (2 * t ^ 3) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hb2 : Q * (ep + em) ≤ L ^ 2 * (54 * C * t ^ 3) := by
    have habs : |ep + em| ≤ 54 * C * t ^ 3 := by
      refine (abs_add_le _ _).trans ?_
      linarith
    have h0 : 0 ≤ 54 * C * t ^ 3 := by positivity
    calc Q * (ep + em) ≤ Q * |ep + em| := mul_le_mul_of_nonneg_left (le_abs_self _) hQ0
      _ ≤ Q * (54 * C * t ^ 3) := mul_le_mul_of_nonneg_left habs hQ0
      _ ≤ L ^ 2 * (54 * C * t ^ 3) := mul_le_mul_of_nonneg_right hQL h0
  rw [key]
  have : (2 + 54 * C) * (L ^ 2 * t ^ 3) = L ^ 2 * (2 * t ^ 3) + L ^ 2 * (54 * C * t ^ 3) := by
    ring
  linarith

lemma rpow_neg_eq_sq (w : ℝ) (hw : 0 ≤ w) (p : ℝ) : w ^ (-p) = (w ^ 2) ^ (-p / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hw]; congr 1; push_cast; ring

/-- Pointwise lower bound for one summand in the high range. -/
lemma summand_high {p C : ℝ} (hp : 0 < p) (hp2 : p < 2) (hC : 0 ≤ C)
    (hT : ∀ x : ℝ, |x| ≤ 1 / 4 →
      |(1 + x) ^ (-p / 2) - (1 + (-p / 2) * x + (-p / 2) * (-p / 2 - 1) / 2 * x ^ 2)| ≤
        C * |x| ^ 3)
    {v K : E d} (hK : 0 < ‖K‖) (hKL : 10 * ‖K‖ ≤ ‖v‖) :
    ‖v‖ ^ (-p) * (p * (‖K‖ ^ 2 - (p + 3) * (inner ℝ v K / ‖v‖) ^ 2 +
      (p + 2) * (inner ℝ v K / ‖v‖) ^ 4 / ‖K‖ ^ 2) - (2 + 54 * C) * ‖K‖ ^ 3 / ‖v‖) ≤
    ‖projPerp K v‖ ^ 2 * (2 * ‖v‖ ^ (-p) - ‖v + K‖ ^ (-p) - ‖v - K‖ ^ (-p)) := by
  have hL : 0 < ‖v‖ := by linarith
  have hs : |inner ℝ v K| ≤ ‖v‖ * ‖K‖ := abs_real_inner_le_norm v K
  have hpow : ∀ w : E d, ∀ x : ℝ, ‖w‖ ^ 2 = ‖v‖ ^ 2 * (1 + x) →
      ‖w‖ ^ (-p) = ‖v‖ ^ (-p) * (1 + x) ^ (-p / 2) := by
    intro w x hw
    have h1x : 0 ≤ 1 + x := by
      by_contra h; push Not at h
      have : ‖v‖ ^ 2 * (1 + x) < 0 := mul_neg_of_pos_of_neg (by positivity) h
      nlinarith [sq_nonneg ‖w‖]
    rw [rpow_neg_eq_sq _ (norm_nonneg w), hw, Real.mul_rpow (sq_nonneg _) h1x,
      ← rpow_neg_eq_sq _ hL.le]
  have hnp : ‖v + K‖ ^ 2 = ‖v‖ ^ 2 * (1 + (‖K‖ ^ 2 + 2 * inner ℝ v K) / ‖v‖ ^ 2) := by
    rw [norm_add_sq_real]; field_simp; ring
  have hnm : ‖v - K‖ ^ 2 = ‖v‖ ^ 2 * (1 + (‖K‖ ^ 2 - 2 * inner ℝ v K) / ‖v‖ ^ 2) := by
    rw [norm_sub_sq_real]; field_simp; ring
  have hπ : ‖projPerp K v‖ ^ 2 = ‖v‖ ^ 2 - inner ℝ v K ^ 2 / ‖K‖ ^ 2 := by
    rw [norm_projPerp_apply_sq, real_inner_comm]; ring
  obtain ⟨L, hLdef⟩ : ∃ L, L = ‖v‖ := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r, r = ‖K‖ := ⟨_, rfl⟩
  rw [← hLdef] at hL hs hpow hnp hnm hπ hKL ⊢
  rw [← hrdef] at hK hs hnp hnm hπ hKL ⊢
  obtain ⟨t, htdef⟩ : ∃ t, t = r / L := ⟨_, rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w, w = inner ℝ v K / (L * r) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [htdef]; exact div_pos hK hL
  have ht1 : t ≤ 1 / 10 := by rw [htdef, div_le_iff₀ hL]; linarith
  have hLr : 0 < L * r := mul_pos hL hK
  have hw1 : |w| ≤ 1 := by
    rw [hwdef, abs_div, abs_of_pos hLr, div_le_one hLr]; exact hs
  have hw2 : w ^ 2 ≤ 1 := by
    have := sq_abs w; nlinarith [abs_nonneg w]
  have hsv : inner ℝ v K = L ^ 2 * (t * w) := by
    rw [htdef, hwdef]; field_simp
  have hxp_eq : (r ^ 2 + 2 * inner ℝ v K) / L ^ 2 = t ^ 2 + 2 * t * w := by
    rw [hsv, htdef]; field_simp
  have hxm_eq : (r ^ 2 - 2 * inner ℝ v K) / L ^ 2 = t ^ 2 - 2 * t * w := by
    rw [hsv, htdef]; field_simp
  have hxb : ∀ x : ℝ, (x = t ^ 2 + 2 * t * w ∨ x = t ^ 2 - 2 * t * w) →
      |x| ≤ 1 / 4 ∧ |x| ≤ 3 * t := by
    intro x hx
    have htw : |2 * t * w| ≤ 2 * t := by
      rw [abs_mul, abs_mul, abs_two, abs_of_pos ht0]; nlinarith [abs_nonneg w]
    have hb : |x| ≤ t ^ 2 + 2 * t := by
      rcases hx with rfl | rfl
      · refine (abs_add_le _ _).trans ?_; rw [abs_of_nonneg (sq_nonneg t)]; linarith
      · refine (abs_sub _ _).trans ?_; rw [abs_of_nonneg (sq_nonneg t)]; linarith
    constructor <;> nlinarith
  obtain ⟨hxp1, hxp3⟩ := hxb _ (Or.inl rfl)
  obtain ⟨hxm1, hxm3⟩ := hxb _ (Or.inr rfl)
  have hcube : ∀ x : ℝ, |x| ≤ 3 * t → C * |x| ^ 3 ≤ 27 * C * t ^ 3 := by
    intro x hx
    have h1 : |x| ^ 3 ≤ (3 * t) ^ 3 := pow_le_pow_left₀ (abs_nonneg x) hx 3
    have h2 : C * |x| ^ 3 ≤ C * (3 * t) ^ 3 := mul_le_mul_of_nonneg_left h1 hC
    linarith [show C * (3 * t) ^ 3 = 27 * C * t ^ 3 by ring]
  have hep3 := (hT _ hxp1).trans (hcube _ hxp3)
  have hem3 := (hT _ hxm1).trans (hcube _ hxm3)
  have hQ : ‖projPerp K v‖ ^ 2 = L ^ 2 * (1 - w ^ 2) := by
    rw [hπ, hsv, htdef]; field_simp
  have key := alg_high hp hp2 hC hL ht0 ht1 hw2 hQ hep3 hem3
  have hG : p * (r ^ 2 - (p + 3) * (inner ℝ v K / L) ^ 2 + (p + 2) * (inner ℝ v K / L) ^ 4 / r ^ 2)
      = p * ((L * t) ^ 2 * (1 - w ^ 2) * (1 - (p + 2) * w ^ 2)) := by
    rw [hsv, htdef]; field_simp; ring
  have hE : (2 + 54 * C) * r ^ 3 / L = (2 + 54 * C) * (L ^ 2 * t ^ 3) := by
    rw [htdef]; field_simp
  rw [hpow _ _ hnp, hpow _ _ hnm, hxp_eq, hxm_eq, hG, hE]
  have hLp : 0 < L ^ (-p) := Real.rpow_pos_of_pos hL _
  have := mul_le_mul_of_nonneg_left key hLp.le
  calc _ ≤ _ := this
    _ = _ := by ring

/-- Homogeneity of `gHigh` on the rescaled annulus. -/
lemma gHigh_latPt {p : ℝ} {R : ℕ} (hR : 1 ≤ R) {k : Fin d → ℤ} (hk : k ∈ annulus d R)
    {v : E d} (hv : 0 < ‖v‖) :
    (R : ℝ) ^ 2 * gHigh p (‖v‖⁻¹ • v) (WithLp.toLp 2 (latPt R k)) =
      ‖freqVec k‖ ^ 2 - (p + 3) * (inner ℝ v (freqVec k) / ‖v‖) ^ 2 +
        (p + 2) * (inner ℝ v (freqVec k) / ‖v‖) ^ 4 / ‖freqVec k‖ ^ 2 := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hkR : (R : ℝ) ≤ ‖freqVec k‖ := (mem_annulus.1 hk).1
  have hK0 : 0 < ‖freqVec k‖ := lt_of_lt_of_le hR0 hkR
  have hn : ‖WithLp.toLp 2 (latPt R k)‖ = ‖freqVec k‖ / R := norm_toLp_latPt hR k
  have hc : cutInv (WithLp.toLp 2 (latPt R k)) = ((‖freqVec k‖ / R) ^ 2)⁻¹ := by
    rw [cutInv_of_le, hn]
    rw [hn, le_div_iff₀ hR0]; linarith
  unfold gHigh
  rw [hc, hn, toLp_latPt, inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  field_simp

/-- The high-range lattice lower bound, given the Riemann lower bound for `gHigh`. -/
lemma high_lower {p C γ : ℝ} (hd1 : 1 ≤ d) (hp : 0 < p) (hp2 : p < 2) (hC0 : 0 ≤ C)
    (hT : ∀ x : ℝ, |x| ≤ 1 / 4 →
      |(1 + x) ^ (-p / 2) - (1 + (-p / 2) * x + (-p / 2) * (-p / 2 - 1) / 2 * x ^ 2)| ≤
        C * |x| ^ 3)
    (hγ : 0 ≤ γ) {R : ℕ} (hR1 : 1 ≤ R) {ℓ : Fin d → ℤ} (h20 : 20 * (R : ℝ) ≤ ‖freqVec ℓ‖)
    (hRie : (R : ℝ) ^ d * (γ / 2) ≤ ∑ k ∈ annulus d R,
      gHigh p (‖freqVec ℓ‖⁻¹ • freqVec ℓ) (WithLp.toLp 2 (latPt R k))) :
    ‖freqVec ℓ‖ ^ (-p) * (p * (R : ℝ) ^ 2 * (γ / (2 * 5 ^ d)) -
      (2 + 54 * C) * (8 * (R : ℝ) ^ 3) / ‖freqVec ℓ‖) ≤ annLatSum d p R ℓ := by
  have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hR0 : (0 : ℝ) < R := by linarith
  set v := freqVec ℓ with hv
  set L := ‖v‖ with hLdef
  have hL0 : 0 < L := by linarith
  set gH : (Fin d → ℤ) → ℝ := fun k => gHigh p (L⁻¹ • v) (WithLp.toLp 2 (latPt R k)) with hgH
  set X : ℝ := (2 + 54 * C) * (8 * (R : ℝ) ^ 3) / L with hX
  set N : ℝ := ((annulus d R).card : ℝ) with hN
  have hN0 : 0 < N := card_annulus_pos hd1 R
  have hN5 : N ≤ (5 * (R : ℝ)) ^ d := card_annulus_le hR1
  have hLp : 0 < L ^ (-p) := Real.rpow_pos_of_pos hL0 _
  have hk : ∀ k ∈ annulus d R, L ^ (-p) * (p * ((R : ℝ) ^ 2 * gH k) - X)
      ≤ ‖projPerp (freqVec k) v‖ ^ 2 * (2 * L ^ (-p) - ‖v + freqVec k‖ ^ (-p) -
        ‖v - freqVec k‖ ^ (-p)) := by
    intro k hk
    have hkR := (mem_annulus.1 hk)
    have hK0 : 0 < ‖freqVec k‖ := lt_of_lt_of_le hR0 hkR.1
    have hKL : 10 * ‖freqVec k‖ ≤ L := by linarith [hkR.2]
    have hs := summand_high hp hp2 hC0 hT hK0 hKL
    rw [← gHigh_latPt hR1 hk hL0] at hs
    refine le_trans ?_ hs
    have hr3 : ‖freqVec k‖ ^ 3 ≤ 8 * (R : ℝ) ^ 3 := by
      have : ‖freqVec k‖ ^ 3 ≤ (2 * (R : ℝ)) ^ 3 := by gcongr; exact hkR.2
      linarith
    have : (2 + 54 * C) * ‖freqVec k‖ ^ 3 / L ≤ X := by
      rw [hX]; gcongr
    have h2 : p * ((R : ℝ) ^ 2 * gH k) - X ≤
        p * ((R : ℝ) ^ 2 * gH k) - (2 + 54 * C) * ‖freqVec k‖ ^ 3 / L := by linarith
    exact mul_le_mul_of_nonneg_left h2 hLp.le
  have hsum := Finset.sum_le_sum hk
  have hlhs : ∑ k ∈ annulus d R, L ^ (-p) * (p * ((R : ℝ) ^ 2 * gH k) - X) =
      L ^ (-p) * (p * (R : ℝ) ^ 2 * ∑ k ∈ annulus d R, gH k - N * X) := by
    have : ∀ k, L ^ (-p) * (p * ((R : ℝ) ^ 2 * gH k) - X) =
        (L ^ (-p) * p * (R : ℝ) ^ 2) * gH k - L ^ (-p) * X := fun k => by ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hlhs] at hsum
  have havg : γ / (2 * 5 ^ d) ≤ N⁻¹ * ∑ k ∈ annulus d R, gH k := by
    rw [inv_mul_eq_div, le_div_iff₀ hN0]
    have h5 : (0 : ℝ) < 5 ^ d := by positivity
    have hg0 : 0 ≤ γ / (2 * 5 ^ d) := by positivity
    calc γ / (2 * 5 ^ d) * N ≤ γ / (2 * 5 ^ d) * (5 * (R : ℝ)) ^ d :=
          mul_le_mul_of_nonneg_left hN5 hg0
      _ = (R : ℝ) ^ d * (γ / 2) := by rw [mul_pow]; field_simp
      _ ≤ _ := hRie
  rw [annLatSum_eq hp R ℓ]
  have heq : N⁻¹ * (L ^ (-p) * (p * (R : ℝ) ^ 2 * ∑ k ∈ annulus d R, gH k - N * X)) =
      L ^ (-p) * (p * (R : ℝ) ^ 2 * (N⁻¹ * ∑ k ∈ annulus d R, gH k) - X) := by
    have hNne : N ≠ 0 := hN0.ne'
    rw [mul_sub, mul_sub, mul_sub]
    field_simp
  have hmono : L ^ (-p) * (p * (R : ℝ) ^ 2 * (γ / (2 * 5 ^ d)) - X) ≤
      L ^ (-p) * (p * (R : ℝ) ^ 2 * (N⁻¹ * ∑ k ∈ annulus d R, gH k) - X) := by
    have hpR : 0 ≤ p * (R : ℝ) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left havg hpR
    exact mul_le_mul_of_nonneg_left (by linarith) hLp.le
  calc _ ≤ _ := hmono
    _ = _ := heq.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hN0.le)

/-- Uniform Riemann convergence for `gHigh` over unit directions. -/
lemma high_riemann (hd1 : 1 ≤ d) (p : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₁ : ℕ, ∀ R : ℕ, R₁ ≤ R → ∀ u : E d, ‖u‖ = 1 →
      |(∑ k ∈ annulus d R, gHigh p u (WithLp.toLp 2 (latPt R k))) / (R : ℝ) ^ d -
        ∫ y in annE d, gHigh p u y| ≤ ε := by
  have hFc : Continuous (Function.uncurry fun (u : E d) (x : Fin d → ℝ) =>
      gHigh p u (WithLp.toLp 2 x)) := by
    unfold gHigh; fun_prop
  have hK : IsCompact (Metric.sphere (0 : E d) 1) := isCompact_sphere 0 1
  have hRie := riemann_uniform hd1 hK hFc hε
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 hRie
  refine ⟨R₁, fun R hR u hu => ?_⟩
  have h := hR₁ R hR u (mem_sphere_zero_iff_norm.2 hu)
  have hI : ∫ y in annP d, gHigh p u (WithLp.toLp 2 y) = ∫ y in annE d, gHigh p u y :=
    integral_annP (fun y => gHigh p u y)
  rw [← hI]
  exact h

/-- **`lem:ann#high-frequency`**: for `|ℓ| ≥ A R`, `annLatSum ≥ c R² |ℓ|^{-p}`. -/
theorem annLat_high (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p) (hp2 : p < 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ A : ℝ, 0 < A ∧ ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∀ ℓ : Fin d → ℤ,
      A * R ≤ ‖freqVec ℓ‖ → c * (R : ℝ) ^ 2 * ‖freqVec ℓ‖ ^ (-p) ≤ annLatSum d p R ℓ := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨γ, hγ0, hγ⟩ : ∃ γ : ℝ, 0 < γ ∧
      γ = alpha4 d hd1 * ((d : ℝ) - 1) * ((d : ℝ) - p) / 3 := by
    refine ⟨_, ?_, rfl⟩
    have := alpha4_pos hd1
    have h1 : 0 < (d : ℝ) - 1 := by linarith
    have h2 : 0 < (d : ℝ) - p := by linarith
    positivity
  obtain ⟨C, hC0, hT⟩ := one_add_rpow_taylor2 (-p / 2)
  obtain ⟨R₁, hR₁⟩ := high_riemann hd1 p (half_pos hγ0)
  obtain ⟨g2, hg20, hg2⟩ : ∃ g2 : ℝ, 0 < g2 ∧ g2 = γ / (2 * 5 ^ d) :=
    ⟨_, div_pos hγ0 (by positivity), rfl⟩
  have hpg : 0 < p * g2 := mul_pos hp hg20
  obtain ⟨A, hA20, hAC⟩ : ∃ A : ℝ, 20 ≤ A ∧ 16 * (2 + 54 * C) / (p * g2) ≤ A :=
    ⟨max 20 (16 * (2 + 54 * C) / (p * g2)), le_max_left _ _, le_max_right _ _⟩
  have hA0 : 0 < A := lt_of_lt_of_le (by norm_num) hA20
  refine ⟨p * g2 / 2, half_pos hpg, A, hA0, max R₁ 1, fun R hR ℓ hℓ => ?_⟩
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hR
  have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hR0 : (0 : ℝ) < R := by linarith
  have h20 : 20 * (R : ℝ) ≤ ‖freqVec ℓ‖ :=
    le_trans (mul_le_mul_of_nonneg_right hA20 hR0.le) hℓ
  have hL0 : 0 < ‖freqVec ℓ‖ := by linarith
  have hu1 : ‖freqVec ℓ‖⁻¹ • freqVec ℓ ∈ Metric.sphere (0 : E d) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hL0,
      inv_mul_cancel₀ hL0.ne']
  have hRie' := hR₁ R (le_trans (le_max_left _ _) hR) _ (mem_sphere_zero_iff_norm.1 hu1)
  rw [integral_gHigh hd1 p (mem_sphere_zero_iff_norm.1 hu1), ← hγ] at hRie'
  have hRd : (0 : ℝ) < (R : ℝ) ^ d := by positivity
  have hsumgH : (R : ℝ) ^ d * (γ / 2) ≤ ∑ k ∈ annulus d R,
      gHigh p (‖freqVec ℓ‖⁻¹ • freqVec ℓ) (WithLp.toLp 2 (latPt R k)) := by
    have h1 := (abs_le.1 hRie').1
    have h2 : γ / 2 ≤ (∑ k ∈ annulus d R,
        gHigh p (‖freqVec ℓ‖⁻¹ • freqVec ℓ) (WithLp.toLp 2 (latPt R k))) / (R : ℝ) ^ d := by
      linarith
    rw [le_div_iff₀ hRd] at h2; linarith
  have hlow := high_lower hd1 hp hp2 hC0 hT hγ0.le hR1 h20 hsumgH
  rw [← hg2] at hlow
  refine le_trans ?_ hlow
  have hLp : 0 < ‖freqVec ℓ‖ ^ (-p) := Real.rpow_pos_of_pos hL0 _
  have hX : (2 + 54 * C) * (8 * (R : ℝ) ^ 3) / ‖freqVec ℓ‖ ≤ (R : ℝ) ^ 2 * (p * g2 / 2) := by
    have h1 : 16 * (2 + 54 * C) ≤ A * (p * g2) := by rwa [div_le_iff₀ hpg] at hAC
    have h2 : (R : ℝ) ^ 2 * (p * g2) * (A * R) ≤ (R : ℝ) ^ 2 * (p * g2) * ‖freqVec ℓ‖ :=
      mul_le_mul_of_nonneg_left hℓ (by positivity)
    have h3 : (R : ℝ) ^ 3 * (16 * (2 + 54 * C)) ≤ (R : ℝ) ^ 3 * (A * (p * g2)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [div_le_iff₀ hL0]
    have e1 : (R : ℝ) ^ 2 * (p * g2 / 2) * ‖freqVec ℓ‖ =
        ((R : ℝ) ^ 2 * (p * g2) * ‖freqVec ℓ‖) / 2 := by ring
    have e2 : (2 + 54 * C) * (8 * (R : ℝ) ^ 3) = (R : ℝ) ^ 3 * (16 * (2 + 54 * C)) / 2 := by ring
    have e3 : (R : ℝ) ^ 2 * (p * g2) * (A * R) = (R : ℝ) ^ 3 * (A * (p * g2)) := by ring
    rw [e1, e2]
    linarith
  have hmain : p * g2 / 2 * (R : ℝ) ^ 2 ≤
      p * (R : ℝ) ^ 2 * g2 - (2 + 54 * C) * (8 * (R : ℝ) ^ 3) / ‖freqVec ℓ‖ := by
    have : p * (R : ℝ) ^ 2 * g2 = 2 * ((R : ℝ) ^ 2 * (p * g2 / 2)) := by ring
    linarith
  calc p * g2 / 2 * (R : ℝ) ^ 2 * ‖freqVec ℓ‖ ^ (-p)
      = ‖freqVec ℓ‖ ^ (-p) * (p * g2 / 2 * (R : ℝ) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmain hLp.le

end RieszPoincare.Providers.AnnLattice
