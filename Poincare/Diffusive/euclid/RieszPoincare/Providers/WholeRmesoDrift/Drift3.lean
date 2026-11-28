import RieszPoincare.Providers.WholeRmesoDrift.Drift2

set_option autoImplicit false

/-!
# Neighbour sums of the pair majorant (source L3076–L3101)

`inner_sum_le`: for each particle `i`, under `PopBound A r u X` and the dyadic neighbour sums
(`NeighborSumStep` with `p = s < u` and `p = s + 1 > u`),
`∑_{l≠i} Fo(x_i,x_l) ≤ A N [(M₁K^{s+2}2^u + M₂C₁) r^{u−s} χ_i + M₃(C₀ + C₁2^{s+1−u}) χ_i R_i^{u−s}]`.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RieszPoincare.Providers.WholeRmesoDrift

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP RieszPoincare.Providers.WholeRmeso RieszPoincare.WholeTail.Kraichnan

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

lemma sum_ite_le_filter {a : ℝ} (ha : 0 ≤ a) (P Q : Fin N → Prop) [DecidablePred P]
    [DecidablePred Q] (g f : Fin N → ℝ) (hPQ : ∀ l, P l → Q l) (hgf : ∀ l, P l → g l = f l)
    (hf : ∀ l, Q l → 0 ≤ f l) :
    ∑ l, (if P l then a * g l else 0) ≤ a * ∑ l ∈ Finset.univ.filter Q, f l := by
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_le_sum fun l _ => ?_
  by_cases hP : P l
  · rw [if_pos hP, if_pos (hPQ l hP), hgf l hP]
  · rw [if_neg hP]
    split_ifs with hQ
    · exact mul_nonneg ha (hf l hQ)
    · exact le_rfl

lemma inner_sum_le {u s A M1 M2 M3 K Cn0 Cn1 : ℝ} (hs : 0 < s) (hsu : s < u) (hus : u < s + 1)
    (hA : 1 ≤ A) (hCn0 : 0 ≤ Cn0) (hCn1 : 0 ≤ Cn1) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hM3 : 0 ≤ M3) (hK : 0 ≤ K)
    {j : ℕ} {X : ParticleConfig (n + 1) N} (hP : PopBound A (side j) u X)
    (hnb0 : ∀ (y : OneParticle (n + 1)) (a b : ℝ), side j ≤ a → a ≤ b →
      ∑ i ∈ Finset.univ.filter (fun i => a ≤ ‖ParticlePosition X i - y‖ ∧
          ‖ParticlePosition X i - y‖ ≤ b), ‖ParticlePosition X i - y‖ ^ (-s) ≤
        Cn0 * A * N * b ^ (u - s))
    (hnb1 : ∀ (y : OneParticle (n + 1)) (a : ℝ), side j ≤ a →
      ∑ i ∈ Finset.univ.filter (fun i => a ≤ ‖ParticlePosition X i - y‖),
          ‖ParticlePosition X i - y‖ ^ (-(s + 1)) ≤ Cn1 * A * N * a ^ (u - (s + 1)))
    (c : E n) (i : Fin N) :
    ∑ l, (if i ≠ l then Fo M1 M2 M3 K s j c (ParticlePosition X i) (ParticlePosition X l)
        else 0) ≤
      A * N * ((M1 * K ^ (s + 2) * 2 ^ u + M2 * Cn1) * side j ^ (u - s) *
          chiP j c (ParticlePosition X i) +
        M3 * (Cn0 + Cn1 * 2 ^ (s + 1 - u)) * (chiP j c (ParticlePosition X i) *
          RX j c (ParticlePosition X i) ^ (u - s))) := by
  classical
  set r := side j
  have hr := side_pos j
  have hr1 := side_le_one j
  set x := ParticlePosition X i
  set χ := chiP j c x
  set R := RX j c x
  have hχ := chiP_nonneg j c x
  have hR := RX_pos j c x
  have hrR : r ≤ R := side_le_RX j c x
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hA0 : 0 ≤ A := by linarith
  set ρ : Fin N → ℝ := fun l => ‖ParticlePosition X l - x‖
  have hρ : ∀ l, ‖x - ParticlePosition X l‖ = ρ l := fun l => norm_sub_rev _ _
  -- drop the restriction `i ≠ l`
  have hstep : ∑ l, (if i ≠ l then Fo M1 M2 M3 K s j c x (ParticlePosition X l) else 0) ≤
      ∑ l, Fo M1 M2 M3 K s j c x (ParticlePosition X l) := by
    refine Finset.sum_le_sum fun l _ => ?_
    split_ifs
    · exact le_rfl
    · exact Fo_nonneg hM1 hM2 hM3 hK j c x _
  refine hstep.trans ?_
  unfold Fo
  simp only [Finset.sum_add_distrib, hρ]
  -- component 1
  have c1 : ∑ l, (if ρ l ≤ r then M1 * K ^ (s + 2) * r ^ (-s) * χ else 0) ≤
      A * N * (M1 * K ^ (s + 2) * 2 ^ u * r ^ (u - s) * χ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.filter fun l => ρ l ≤ r).card : ℝ) ≤ A * N * (2 * r) ^ u := by
      refine le_trans ?_ (hP x (2 * r) (by linarith) (by linarith))
      refine Nat.cast_le.mpr (Finset.card_le_card fun l hl => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      show ρ l < 2 * r
      linarith
    have e : (2 * r) ^ u * (M1 * K ^ (s + 2) * r ^ (-s) * χ) =
        M1 * K ^ (s + 2) * 2 ^ u * r ^ (u - s) * χ := by
      rw [Real.mul_rpow (by norm_num) hr.le, Real.rpow_sub hr, Real.rpow_neg hr.le]
      field_simp
    calc ((Finset.univ.filter fun l => ρ l ≤ r).card : ℝ) * (M1 * K ^ (s + 2) * r ^ (-s) * χ)
        ≤ A * N * (2 * r) ^ u * (M1 * K ^ (s + 2) * r ^ (-s) * χ) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by rw [mul_assoc (A * N), e]
  -- component 2
  have c2 : ∑ l, (if r < ρ l then M2 * r * χ * ρ l ^ (-s - 1) else 0) ≤
      A * N * (M2 * Cn1 * r ^ (u - s) * χ) := by
    refine (sum_ite_le_filter (by positivity : 0 ≤ M2 * r * χ) (fun l => r < ρ l)
      (fun l => r ≤ ρ l) (fun l => ρ l ^ (-s - 1)) (fun l => ρ l ^ (-(s + 1)))
      (fun l h => h.le) (fun l _ => by ring_nf) (fun l _ => by positivity)).trans ?_
    have h := hnb1 x r le_rfl
    calc M2 * r * χ * ∑ l ∈ Finset.univ.filter (fun l => r ≤ ρ l), ρ l ^ (-(s + 1))
        ≤ M2 * r * χ * (Cn1 * A * N * r ^ (u - (s + 1))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = A * N * (M2 * Cn1 * (r * r ^ (u - (s + 1))) * χ) := by ring
      _ = _ := by
          have hr' : 0 < r := hr
          rw [show r * r ^ (u - (s + 1)) = r ^ (u - s) by
            rw [show u - s = 1 + (u - (s + 1)) by ring, Real.rpow_add hr', Real.rpow_one]]
  -- component 3
  have c3 : ∑ l, (if r < ρ l ∧ ρ l ≤ R then M3 * χ * ρ l ^ (-s) else 0) ≤
      A * N * (M3 * Cn0 * (χ * R ^ (u - s))) := by
    refine (sum_ite_le_filter (by positivity : 0 ≤ M3 * χ) (fun l => r < ρ l ∧ ρ l ≤ R)
      (fun l => r ≤ ρ l ∧ ρ l ≤ R) (fun l => ρ l ^ (-s)) (fun l => ρ l ^ (-s))
      (fun l h => ⟨h.1.le, h.2⟩) (fun l _ => rfl) (fun l _ => by positivity)).trans ?_
    have h := hnb0 x r R le_rfl hrR
    calc M3 * χ * ∑ l ∈ Finset.univ.filter (fun l => r ≤ ρ l ∧ ρ l ≤ R), ρ l ^ (-s)
        ≤ M3 * χ * (Cn0 * A * N * R ^ (u - s)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  -- component 4
  have c4 : ∑ l, (if r < ρ l ∧ R / 2 ≤ ρ l then M3 * R * χ * ρ l ^ (-s - 1) else 0) ≤
      A * N * (M3 * Cn1 * 2 ^ (s + 1 - u) * (χ * R ^ (u - s))) := by
    set a := max r (R / 2)
    have ha : r ≤ a := le_max_left _ _
    refine (sum_ite_le_filter (by positivity : 0 ≤ M3 * R * χ) (fun l => r < ρ l ∧ R / 2 ≤ ρ l)
      (fun l => a ≤ ρ l) (fun l => ρ l ^ (-s - 1)) (fun l => ρ l ^ (-(s + 1)))
      (fun l h => max_le h.1.le h.2) (fun l _ => by ring_nf) (fun l _ => by positivity)).trans ?_
    have h := hnb1 x a ha
    have hmono : a ^ (u - (s + 1)) ≤ (R / 2) ^ (u - (s + 1)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (le_max_right _ _) (by linarith)
    have e : R * (R / 2) ^ (u - (s + 1)) = 2 ^ (s + 1 - u) * R ^ (u - s) := by
      rw [Real.div_rpow hR.le (by norm_num), show u - (s + 1) = -(s + 1 - u) by ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
        show -(s + 1 - u) = (u - s) - 1 by ring, Real.rpow_sub_one hR.ne']
      field_simp
      rfl
    calc M3 * R * χ * ∑ l ∈ Finset.univ.filter (fun l => a ≤ ρ l), ρ l ^ (-(s + 1))
        ≤ M3 * R * χ * (Cn1 * A * N * a ^ (u - (s + 1))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ M3 * R * χ * (Cn1 * A * N * (R / 2) ^ (u - (s + 1))) := by
          have hC : 0 ≤ Cn1 * A * N := by positivity
          gcongr
      _ = A * N * (M3 * Cn1 * (R * (R / 2) ^ (u - (s + 1))) * χ) := by ring
      _ = _ := by rw [e]; ring
  have : A * N * ((M1 * K ^ (s + 2) * 2 ^ u + M2 * Cn1) * r ^ (u - s) * χ +
      M3 * (Cn0 + Cn1 * 2 ^ (s + 1 - u)) * (χ * R ^ (u - s))) =
      A * N * (M1 * K ^ (s + 2) * 2 ^ u * r ^ (u - s) * χ) + A * N * (M2 * Cn1 * r ^ (u - s) * χ) +
        A * N * (M3 * Cn0 * (χ * R ^ (u - s))) +
        A * N * (M3 * Cn1 * 2 ^ (s + 1 - u) * (χ * R ^ (u - s))) := by ring
  rw [this]
  linarith

end RieszPoincare.Providers.WholeRmesoDrift
