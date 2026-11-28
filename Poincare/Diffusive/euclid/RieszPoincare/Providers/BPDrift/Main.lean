import RieszPoincare.Providers.BPDrift.Hessian
import RieszPoincare.Providers.BPDrift.GainDriftHess
import RieszPoincare.Providers.BPInter.Assembly

set_option autoImplicit false

/-!
# `bpDriftHessStep : BPDriftHessStep` (I-B (b), source L4101–L4107, L4120–L4127)


* `V = −b` is `C^∞`, `|∇V| ≤ L` (Lipschitz) and `D²V ≤ κ` pointwise (`hess_neg_le`, from
  `HessLowerAlt` by two integrations by parts), so `gainDriftHessStep` applies with `cc = 1`,
  `Λ = max(κ, L, 1)`, `ξ = 2 + s − u`, `m = 2`: the cell drift is bounded by
  `C(L♯² m_r r^δ + B L♯² m_r K^{s+2} r^{u−s} + K^{−ξ} m_r L♯)` uniformly in the centre (the
  close-pair gain, being `≥ 0`, is dropped here);
* weighting by `f² w_Q` and summing over the box (template: `WholeRmeso.sum_wQ_drift_le` and
  `summedSelection_of_core`, `WholeRmeso/CoreAssembly.lean`; rewritten, not copied):
  `w_Q = e^{−L̃}p_Q`, `L♯ ≤ L̃`, `L²e^{−L} ≤ 4`, `Le^{−L} ≤ 1`, `∑_Q p_Q ≤ 1` (dummy state),
  collisions are `P`-null for `β > 0`, and a non-integrable left integrand has integral `0`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.BPDrift

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP RieszPoincare.Providers.WholeRmeso
open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.BPInter

/-- Real bookkeeping: `e^{−L̃}·CD(L²m r^δ + B L² m K' r' + K'' m L) ≤ 4CD m(J r^δ + K'' + B K' r')`
for `1 ≤ L ≤ L̃`. -/
lemma exp_drift_le {CD m rδ J B Kp rus Kξ Lx Ls : ℝ} (hCD : 0 ≤ CD) (hm : 0 ≤ m)
    (hrδ : 0 ≤ rδ) (hJ : 1 ≤ J) (hB : 0 ≤ B) (hKp : 0 ≤ Kp) (hrus : 0 ≤ rus) (hKξ : 0 ≤ Kξ)
    (hL1 : 1 ≤ Lx) (hLs : Lx ≤ Ls) :
    Real.exp (-Ls) * (CD * (Lx ^ 2 * m * rδ + B * Lx ^ 2 * m * Kp * rus + Kξ * m * Lx)) ≤
      4 * CD * (m * (J * rδ + Kξ + B * Kp * rus)) := by
  have hG0 : 0 ≤ CD * (Lx ^ 2 * m * rδ + B * Lx ^ 2 * m * Kp * rus + Kξ * m * Lx) := by
    have : 0 ≤ Lx := by linarith
    positivity
  have hle : Real.exp (-Ls) ≤ Real.exp (-Lx) := Real.exp_le_exp.2 (by linarith)
  refine (mul_le_mul_of_nonneg_right hle hG0).trans ?_
  have hE2 := sq_mul_exp_neg_le (x := Lx) (by linarith)
  have hE1 := mul_exp_neg_le (x := Lx)
  have a1 := mul_le_mul_of_nonneg_right hE2 (mul_nonneg hm hrδ)
  have a2 := mul_le_mul_of_nonneg_right hE2
    (mul_nonneg (mul_nonneg (mul_nonneg hB hm) hKp) hrus)
  have a3 := mul_le_mul_of_nonneg_right hE1 (mul_nonneg hKξ hm)
  have a4 := mul_le_mul_of_nonneg_right hJ (mul_nonneg hm hrδ)
  have e1 : Real.exp (-Lx) * (CD * (Lx ^ 2 * m * rδ + B * Lx ^ 2 * m * Kp * rus + Kξ * m * Lx)) =
      CD * ((Lx ^ 2 * Real.exp (-Lx)) * (m * rδ) +
        (Lx ^ 2 * Real.exp (-Lx)) * (B * m * Kp * rus) +
        (Lx * Real.exp (-Lx)) * (Kξ * m)) := by ring
  have e2 : 4 * CD * (m * (J * rδ + Kξ + B * Kp * rus)) =
      CD * (4 * (J * (m * rδ)) + 4 * (Kξ * m) + 4 * (B * m * Kp * rus)) := by ring
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_left ?_ hCD
  have : 0 ≤ Kξ * m := mul_nonneg hKξ hm
  nlinarith

/-- Real bookkeeping of one weighted cell. -/
lemma weight_le {f2 w p E br G Z : ℝ} (hf2 : 0 ≤ f2) (hw : w = E * p) (hp : 0 ≤ p)
    (hE : 0 ≤ E) (hbr : br ≤ G) (hEG : E * G ≤ Z) : f2 * w * br ≤ f2 * (p * Z) := by
  have h0 : 0 ≤ f2 * w := by rw [hw]; positivity
  have h1 := mul_le_mul_of_nonneg_left hbr h0
  have h2 := mul_le_mul_of_nonneg_left hEG (mul_nonneg hf2 hp)
  calc f2 * w * br ≤ f2 * w * G := h1
    _ = f2 * p * (E * G) := by rw [hw]; ring
    _ ≤ f2 * p * Z := h2
    _ = _ := by ring

/-- **I-B (b) proved.** -/
theorem bpDriftHessStep : BPDriftHessStep := by
  intro d s bds hPar B L C₁ kap α η _ _
  obtain ⟨hd, hs1, hs2, hbds⟩ := hPar
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  set D : ℝ := ((n + 1 : ℕ) : ℝ) with hDdef
  have hD2 : (2 : ℝ) ≤ D := by simp only [D]; exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  set u := wholeU (n + 1) s with hudef
  have hu : u = (D + s) / 2 := rfl
  set ξ := 2 + s - u with hξdef
  have hξl : s + 2 - D < ξ := by rw [hξdef, hu]; linarith
  have hξ2 : ξ < 2 := by rw [hξdef, hu]; linarith
  have hξ1 : 1 < ξ := by rw [hξdef, hu]; linarith
  set Lam := max (max kap L) 1 with hLamdef
  have hLam1 : 1 ≤ Lam := le_max_right _ _
  have hLam0 : 0 ≤ Lam := by linarith
  have hkL : kap ≤ Lam := (le_max_left _ _).trans (le_max_left _ _)
  have hLL : L ≤ Lam := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨δ, c₀, c₁, hδ0, hδ1, hc₀, hc₀1, hc₁, hG⟩ :=
    gainDriftHessStep n s bds B Lam hn hs1 hs2 hbds hLam0 ξ hξl hξ2 2
  refine ⟨ξ, 2, δ, hξl, hξ2, by push_cast; linarith, hδ0, ?_⟩
  intro CW hCW
  obtain ⟨b₀, hb₀, CD, hCD, hG'⟩ := hG CW hCW
  refine ⟨b₀, hb₀, 1, one_pos, 4 * CD, by positivity, ?_⟩
  intro N hN β hβ0 hβB b hcls hHess f hf hfc R j _ _ W hW
  have hN1 : 1 ≤ N := by omega
  have hB : 0 ≤ B := hβ0.trans hβB
  have hb : ContDiff ℝ ∞ b := hcls.1
  have hL0 : 0 ≤ L := hcls.2.1.1
  have hLip : LipschitzWith L.toNNReal b := hcls.2.1.2.1
  have hP : IsProbabilityMeasure (bpLaw (n + 1) N s bds β b) :=
    isProbability_bpLaw (by omega) hs0 hbds.le hβ0 hcls.2.1.2.2.1
  have hFin : IsFiniteMeasure (bpLaw (n + 1) N s bds β b) := inferInstance
  -- the well `V = −b`
  have hV2 : ContDiff ℝ 2 (fun x => -b x) := hb.neg.of_le (by norm_cast)
  have hgrad : ∀ (c x : OneParticle (n + 1)),
      ‖gradient (fun x => -b x) x‖ ≤ Lam * (1 + RX j c x) := by
    intro c x
    have h1 : ‖gradient (fun x => -b x) x‖ = ‖fderiv ℝ b x‖ := by
      have e : fderiv ℝ (fun x => -b x) x = -fderiv ℝ b x := fderiv_neg
      rw [gradient, LinearIsometryEquiv.norm_map, e, norm_neg]
    have h2 : ‖fderiv ℝ b x‖ ≤ L := by
      have := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hLip
      rwa [Real.coe_toNNReal L hL0] at this
    have hR := RieszPoincare.Providers.WholeRmesoDrift.RX_pos j c x
    rw [h1]
    nlinarith
  have hHV : ∀ x u : OneParticle (n + 1),
      fderiv ℝ (fderiv ℝ fun y => -b y) x u u ≤ Lam * ‖u‖ ^ 2 := fun x u =>
    (hess_neg_le hb hHess x u).trans (mul_le_mul_of_nonneg_right hkL (sq_nonneg _))
  -- collisions are null
  have hae : ∀ᵐ X ∂bpLaw (n + 1) N s bds β b, β = 0 ∨ X ∉ CollisionSet (n + 1) N := by
    rcases hβ0.eq_or_lt with h0 | hpos
    · exact Eventually.of_forall fun X => Or.inl h0.symm
    · have h0 : bpLaw (n + 1) N s bds β b (CollisionSet (n + 1) N) = 0 :=
        gibbsLaw_collisionSet_eq_zero (by omega) hs0 (by positivity) (fun x => -b x)
          hb.continuous.neg
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with X hX using Or.inr hX
  -- constants
  set m := mr N u j with hmdef
  have hm0 : 0 ≤ m := mul_nonneg (Nat.cast_nonneg N) (Real.rpow_nonneg (side_pos j).le _)
  set K := JJ j ^ 2 with hKdef
  have hJ : 1 ≤ JJ j := by unfold JJ; have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
  have hK0 : 0 ≤ K := by positivity
  have hrδ : 0 ≤ side j ^ δ := Real.rpow_nonneg (side_pos j).le _
  have hrus : 0 ≤ side j ^ (u - s) := Real.rpow_nonneg (side_pos j).le _
  have hKs : 0 ≤ K ^ (s + 2) := Real.rpow_nonneg hK0 _
  have hKξ : 0 ≤ K ^ (-ξ) := Real.rpow_nonneg hK0 _
  set e := JJ j * side j ^ δ + K ^ (-ξ) + B * K ^ (s + 2) * side j ^ (u - s) with hedef
  have he0 : 0 ≤ e :=
    add_nonneg (add_nonneg (mul_nonneg (by linarith) hrδ) hKξ) (mul_nonneg (mul_nonneg hB hKs) hrus)
  set Z := 4 * CD * (m * e) with hZdef
  have hZ0 : 0 ≤ Z := mul_nonneg (mul_nonneg (by norm_num) hCD) (mul_nonneg hm0 he0)
  -- pointwise bound of the drift, uniform in the centre
  have hpt : ∀ (κ : Fin (n + 1) → ℤ) (X : ParticleConfig (n + 1) N),
      (β = 0 ∨ X ∉ CollisionSet (n + 1) N) →
      bpDriftBracket (n + 1) N s bds β b ξ b₀ 2 j (cellCenter j κ) (W κ) X ≤
        CD * (Locc u j X ^ 2 * m * side j ^ δ + B * Locc u j X ^ 2 * m * K ^ (s + 2) *
          side j ^ (u - s) + K ^ (-ξ) * m * Locc u j X) := by
    intro κ X hX
    have h := hG' N hN β hβ0 hβB j (cellCenter j κ) (W κ) (hW κ) 1 le_rfl (fun x => -b x) hV2
      (hgrad (cellCenter j κ)) hHV X hX
    rw [← hudef, ← hmdef] at h
    have hgain := closePairGain_nonneg s ξ c₀ (lamJ 2 j) j (cellCenter j κ) X
    have hg : 0 ≤ s * bds * β / N / s *
        (b₀ * side j ^ (2 - ξ) * (c₁ / 2) * closePairGain n s ξ c₀ (lamJ 2 j) j (cellCenter j κ) X) := by
      have := side_pos j
      positivity
    unfold bpDriftBracket
    have e1 : CD * (1 * Locc u j X ^ 2 * m * side j ^ δ + B * Locc u j X ^ 2 * m * Kj 2 j ^ (s + 2) *
        side j ^ (u - s) + Kj 2 j ^ (-ξ) * m * Locc u j X) =
        CD * (Locc u j X ^ 2 * m * side j ^ δ + B * Locc u j X ^ 2 * m * K ^ (s + 2) *
          side j ^ (u - s) + K ^ (-ξ) * m * Locc u j X) := by
      rw [one_mul]; rfl
    linarith
  -- `e^{−L̃} · (drift bound) ≤ Z`
  have hexp : ∀ X : ParticleConfig (n + 1) N, Real.exp (-Lsm u j X) *
      (CD * (Locc u j X ^ 2 * m * side j ^ δ + B * Locc u j X ^ 2 * m * K ^ (s + 2) *
        side j ^ (u - s) + K ^ (-ξ) * m * Locc u j X)) ≤ Z := fun X =>
    exp_drift_le hCD hm0 hrδ hJ hB hKs hrus hKξ (one_le_Locc u j X) (Locc_le_Lsm u hN1 j X)
  -- per cell
  have hpc : ∀ κ : Fin (n + 1) → ℤ, Continuous fun X : ParticleConfig (n + 1) N =>
      pBP u R j κ X := fun κ =>
    (contDiff_aBP (N := N) u j κ (n := 0)).continuous.div
      (contDiff_DBP (N := N) u R j (n := 0)).continuous fun X => (DBP_pos u R j X).ne'
  have hpI : ∀ κ : Fin (n + 1) → ℤ,
      Integrable (fun X => f X ^ 2 * (pBP u R j κ X * Z)) (bpLaw (n + 1) N s bds β b) :=
    fun κ => integrable_sq_mul_cont hFin hf.continuous hfc ((hpc κ).mul continuous_const)
  have hcell : ∀ κ : Fin (n + 1) → ℤ,
      ∫ X, f X ^ 2 * wBP u R j κ X *
          bpDriftBracket (n + 1) N s bds β b ξ b₀ 2 j (cellCenter j κ) (W κ) X
          ∂bpLaw (n + 1) N s bds β b ≤
        ∫ X, f X ^ 2 * (pBP u R j κ X * Z) ∂bpLaw (n + 1) N s bds β b := by
    intro κ
    have hptw : ∀ᵐ X ∂bpLaw (n + 1) N s bds β b, f X ^ 2 * wBP u R j κ X *
        bpDriftBracket (n + 1) N s bds β b ξ b₀ 2 j (cellCenter j κ) (W κ) X ≤
        f X ^ 2 * (pBP u R j κ X * Z) := by
      filter_upwards [hae] with X hX
      exact weight_le (sq_nonneg _) rfl (pBP_nonneg u R j κ X) (Real.exp_pos _).le
        (hpt κ X hX) (hexp X)
    by_cases hI : Integrable (fun X => f X ^ 2 * wBP u R j κ X *
        bpDriftBracket (n + 1) N s bds β b ξ b₀ 2 j (cellCenter j κ) (W κ) X)
        (bpLaw (n + 1) N s bds β b)
    · exact integral_mono_ae hI (hpI κ) hptw
    · rw [integral_undef hI]
      exact integral_nonneg fun X =>
        mul_nonneg (sq_nonneg _) (mul_nonneg (pBP_nonneg u R j κ X) hZ0)
  -- summation over the box
  have hf2 : Integrable (fun X => f X ^ 2) (bpLaw (n + 1) N s bds β b) := by
    have := integrable_sq_mul_cont hFin hf.continuous hfc (continuous_const (y := (1 : ℝ)))
    simpa using this
  have hsum : ∑ κ ∈ boxCells (n + 1) R j,
      ∫ X, f X ^ 2 * (pBP u R j κ X * Z) ∂bpLaw (n + 1) N s bds β b ≤
      Z * ∫ X, f X ^ 2 ∂bpLaw (n + 1) N s bds β b := by
    rw [← integral_finsetSum _ fun κ _ => hpI κ, ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun κ _ => hpI κ) (hf2.const_mul Z)
      fun X => ?_
    have hs := sum_pBP_le_one u R j X
    have e : ∑ κ ∈ boxCells (n + 1) R j, f X ^ 2 * (pBP u R j κ X * Z) =
        f X ^ 2 * Z * ∑ κ ∈ boxCells (n + 1) R j, pBP u R j κ X := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun κ _ => by ring
    show ∑ κ ∈ boxCells (n + 1) R j, f X ^ 2 * (pBP u R j κ X * Z) ≤ Z * f X ^ 2
    rw [e]
    have := mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg (f X)) hZ0)
    linarith
  refine (Finset.sum_le_sum fun κ _ => hcell κ).trans (hsum.trans ?_)
  -- final arithmetic
  have hE0 : 0 ≤ ∫ X, f X ^ 2 ∂bpLaw (n + 1) N s bds β b := integral_nonneg fun X => sq_nonneg _
  have hEn : 0 ≤ PhysicalEnergy (bpLaw (n + 1) N s bds β b) f :=
    integral_nonneg fun X => sq_nonneg _
  have hJ6 : 0 ≤ JJ j ^ 6 * ∫ X, f X ^ 2 ∂bpLaw (n + 1) N s bds β b := by positivity
  have hsq : 0 ≤ side j * √(m * (∫ X, f X ^ 2 ∂bpLaw (n + 1) N s bds β b) *
      PhysicalEnergy (bpLaw (n + 1) N s bds β b) f) :=
    mul_nonneg (side_pos j).le (Real.sqrt_nonneg _)
  have hEE : 0 ≤ m * side j ^ 2 *
      PhysicalEnergy (bpLaw (n + 1) N s bds β b) f := by
    have := side_pos j; positivity
  have h4 : 0 ≤ 4 * CD := by positivity
  have key : Z * ∫ X, f X ^ 2 ∂bpLaw (n + 1) N s bds β b =
      4 * CD * (m * e * ∫ X, f X ^ 2 ∂bpLaw (n + 1) N s bds β b) := by
    rw [hZdef]; ring
  rw [key]
  refine mul_le_mul_of_nonneg_left ?_ h4
  linarith

end RieszPoincare.Providers.BPDrift
