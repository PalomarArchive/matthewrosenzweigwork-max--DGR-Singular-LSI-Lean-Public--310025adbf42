import RieszPoincare.Providers.WholeRmesoDrift.Drift3

set_option autoImplicit false

/-!
# `drift_of_steps : … → DriftStep` and `driftStep : DriftStep` (`eq:Rdrift`, source L3061–L3122)

Choice of parameters (source L3012–L3013, L3092–L3113): `t = u = (d+s)/2 ∈ (s,d)`,
`ξ = 2 + s − t = 2 + (s−d)/2 ∈ (1,2)`, `m = 2` (`mξ > 2`), `δ = min(1/2, (d−s)/4)`
(`0 < δ < min(1, u−s, d−u)`), `r₀ = 1`, and `b₀ = s C_W 17^{d/2}/c₁ + 1` (large relative to

* the closed forms of `FieldIdentitiesStep` and `dD_energy_first`;
* confinement terms (`well_first_le`, `well_second_le`) and the divergence term (`neg_div_le`)
  with `a_λ ≤ C λ^{-ξ}`, `r^{2−ξ}λ^{-ξ} = r²K^{-ξ}` and the shell sums;
* the pair terms via `pair_pointwise` (close / band / far), `sum_pairs_le` and `inner_sum_le`.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RieszPoincare.Providers.WholeRmesoDrift

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP RieszPoincare.Providers.WholeRmeso RieszPoincare.WholeTail.Kraichnan

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

lemma sum_ite_combine (F P : Fin N → Fin N → ℝ) (a : ℝ) :
    ∑ i, ∑ l, (if i < l then F i l else 0) + a * ∑ i, ∑ l, (if i < l then P i l else 0) =
      ∑ i, ∑ l, (if i < l then F i l + a * P i l else 0) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

lemma one_le_Kj (j : ℕ) : 1 ≤ Kj 2 j := by
  unfold Kj JJ
  have : (1 : ℝ) ≤ 1 + j := by have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
  nlinarith

/-- One-body terms at a point `y`: first-order confinement, second-order confinement and the
divergence term, `r ≤ 1`, `λ = K/r`, `K ≥ 1`. -/
lemma one_body_le {ξ Lam CW Ca b₀ K : ℝ} (hξ0 : 0 < ξ) (hLam : 0 ≤ Lam) (hCa : 0 ≤ Ca)
    (hb₀ : 0 ≤ b₀) (hK1 : 1 ≤ K) {V : OneParticle (n + 1) → ℝ} (hV : RlocalWell (n + 1) Lam V)
    {j : ℕ} (hr1 : side j ≤ 1) {c : E n} {W : (E n) → E n} (hW : FieldProps CW j c W)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ Ca * (K / side j) ^ (-ξ)) (y : E n) :
    fderiv ℝ V y (W y) +
      b₀ * side j ^ (2 - ξ) * (a * (profH j c y ^ 2 * ∑ q, fderiv ℝ (fderiv ℝ V) y
        (EuclideanSpace.single q 1) (EuclideanSpace.single q 1) +
        profH j c y * fderiv ℝ (profH j c) y (gradient V y))) -
      b₀ * side j ^ (2 - ξ) * (a * profH j c y * ∑ q, fderiv ℝ (fderiv ℝ (profH j c)) y
        (EuclideanSpace.single q 1) (EuclideanSpace.single q 1)) ≤
      Lam * CW * (1 + ‖c‖) * (chiP j c y * RX j c y) +
        Lam * CW * (1 + ‖c‖) * (chiP j c y * RX j c y ^ 2) +
        b₀ * Ca * Lam * ((n + 1 : ℕ) : ℝ) * (1 + ‖c‖) * side j * 2 * chiP j c y +
        b₀ * Ca * Lam * ((n + 1 : ℕ) : ℝ) * (1 + ‖c‖) * side j * (chiP j c y * RX j c y) +
        b₀ * Ca * ((((n + 1 : ℕ) : ℝ)) ^ 2 + ((n + 1 : ℕ) : ℝ)) * K ^ (-ξ) * chiP j c y := by
  set D : ℝ := ((n + 1 : ℕ) : ℝ)
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hr := side_pos j
  set cc := 1 + ‖c‖
  have hcc : 1 ≤ cc := by have := norm_nonneg c; simp only [cc]; linarith
  have hK0 : 0 < K := by linarith
  set χ := chiP j c y
  set R := RX j c y
  have hχ : 0 ≤ χ := chiP_nonneg j c y
  have hR : 0 < R := RX_pos j c y
  have hCW := fieldProps_CW_nonneg hW
  have hrl : side j ^ (2 - ξ) * (K / side j) ^ (-ξ) = side j ^ 2 * K ^ (-ξ) := by
    rw [side_rpow_lam j hK0, Real.rpow_two]
  have hKξ : K ^ (-ξ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hK1 (by linarith)
  have hKξ0 : 0 ≤ K ^ (-ξ) := by positivity
  have hbr : 0 ≤ b₀ * side j ^ (2 - ξ) := by positivity
  -- first order
  have t1 := well_first_le hV hLam hW y
  have t1' : Lam * CW * (cc * (R * χ) + R ^ 2 * χ) ≤
      Lam * CW * cc * (χ * R) + Lam * CW * cc * (χ * R ^ 2) := by
    have : R ^ 2 * χ ≤ cc * (R ^ 2 * χ) := le_mul_of_one_le_left (by positivity) hcc
    have h0 : 0 ≤ Lam * CW := by positivity
    have := mul_le_mul_of_nonneg_left this h0
    have e : Lam * CW * cc * (χ * R) + Lam * CW * cc * (χ * R ^ 2) =
        Lam * CW * (cc * (R * χ)) + Lam * CW * (cc * (R ^ 2 * χ)) := by ring
    rw [e, mul_add]; linarith
  -- second order
  have t2 := well_second_le hV hLam ha0 j c y
  have hT : 0 ≤ χ * (D * Lam + D / 4 * Lam * (1 + ‖c‖ + R) / side j) := by positivity
  have t2' : b₀ * side j ^ (2 - ξ) * (a * χ * (D * Lam + D / 4 * Lam * (1 + ‖c‖ + R) / side j)) ≤
      b₀ * Ca * Lam * D * cc * side j * 2 * χ + b₀ * Ca * Lam * D * cc * side j * (χ * R) := by
    have s1 : b₀ * side j ^ (2 - ξ) * (a * χ * (D * Lam + D / 4 * Lam * (1 + ‖c‖ + R) / side j)) ≤
        b₀ * side j ^ (2 - ξ) * (Ca * (K / side j) ^ (-ξ) * (χ * (D * Lam + D / 4 * Lam * (1 + ‖c‖ + R) / side j))) := by
      refine mul_le_mul_of_nonneg_left ?_ hbr
      rw [mul_assoc a]; exact mul_le_mul_of_nonneg_right ha1 hT
    have s2 : b₀ * side j ^ (2 - ξ) * (Ca * (K / side j) ^ (-ξ) *
        (χ * (D * Lam + D / 4 * Lam * (1 + ‖c‖ + R) / side j))) =
        b₀ * Ca * K ^ (-ξ) * (side j ^ 2 * (χ * (D * Lam + D / 4 * Lam * (1 + ‖c‖ + R) / side j))) := by
      have : b₀ * side j ^ (2 - ξ) * (Ca * (K / side j) ^ (-ξ) *
          (χ * (D * Lam + D / 4 * Lam * (1 + ‖c‖ + R) / side j))) =
          b₀ * Ca * (side j ^ (2 - ξ) * (K / side j) ^ (-ξ)) *
            (χ * (D * Lam + D / 4 * Lam * (1 + ‖c‖ + R) / side j)) := by ring
      rw [this, hrl]; ring
    have s4 : side j ^ 2 * (χ * (D * Lam + D / 4 * Lam * (1 + ‖c‖ + R) / side j)) ≤
        Lam * D * cc * side j * 2 * χ + Lam * D * cc * side j * (χ * R) := by
      have e : side j ^ 2 * (χ * (D * Lam + D / 4 * Lam * (1 + ‖c‖ + R) / side j)) =
          D * Lam * side j ^ 2 * χ + D / 4 * Lam * side j * cc * χ + D / 4 * Lam * side j * (χ * R) := by
        simp only [cc]; field_simp; ring
      rw [e]
      have p1 : D * Lam * side j ^ 2 * χ ≤ Lam * D * cc * side j * χ := by
        have h1 : side j ^ 2 ≤ cc * side j := by nlinarith
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ D * Lam * χ)
        have e2 : D * Lam * side j ^ 2 * χ = D * Lam * χ * side j ^ 2 := by ring
        have e3 : Lam * D * cc * side j * χ = D * Lam * χ * (cc * side j) := by ring
        rw [e2, e3]; exact this
      have p2 : D / 4 * Lam * side j * cc * χ ≤ Lam * D * cc * side j * χ := by
        have : 0 ≤ Lam * D * cc * side j * χ := by positivity
        have e : D / 4 * Lam * side j * cc * χ = (Lam * D * cc * side j * χ) / 4 := by ring
        rw [e]; linarith
      have p3 : D / 4 * Lam * side j * (χ * R) ≤ Lam * D * cc * side j * (χ * R) := by
        have h0 : 0 ≤ Lam * D * side j * (χ * R) := by positivity
        have := mul_le_mul_of_nonneg_left hcc h0
        have e : D / 4 * Lam * side j * (χ * R) = (Lam * D * side j * (χ * R)) / 4 := by ring
        have e2 : Lam * D * cc * side j * (χ * R) = Lam * D * side j * (χ * R) * cc := by ring
        rw [e, e2]; nlinarith
      have e4 : Lam * D * cc * side j * 2 * χ = Lam * D * cc * side j * χ + Lam * D * cc * side j * χ := by ring
      rw [e4]; linarith
    have s3 : b₀ * Ca * K ^ (-ξ) * (side j ^ 2 * (χ * (D * Lam + D / 4 * Lam * (1 + ‖c‖ + R) / side j))) ≤
        b₀ * Ca * (Lam * D * cc * side j * 2 * χ + Lam * D * cc * side j * (χ * R)) := by
      have h0 : 0 ≤ side j ^ 2 * (χ * (D * Lam + D / 4 * Lam * (1 + ‖c‖ + R) / side j)) := by positivity
      have h1 : K ^ (-ξ) * (side j ^ 2 * (χ * (D * Lam + D / 4 * Lam * (1 + ‖c‖ + R) / side j))) ≤
          Lam * D * cc * side j * 2 * χ + Lam * D * cc * side j * (χ * R) := by
        calc _ ≤ 1 * (side j ^ 2 * (χ * (D * Lam + D / 4 * Lam * (1 + ‖c‖ + R) / side j))) :=
              mul_le_mul_of_nonneg_right hKξ h0
          _ ≤ _ := by rw [one_mul]; exact s4
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ b₀ * Ca)
      calc _ = b₀ * Ca * (K ^ (-ξ) * (side j ^ 2 * (χ * (D * Lam + D / 4 * Lam * (1 + ‖c‖ + R) / side j)))) := by
            ring
        _ ≤ _ := this
    calc _ ≤ _ := s1
      _ = _ := s2
      _ ≤ _ := s3
      _ = _ := by ring
  -- divergence
  have t3 := neg_div_le ha0 j c y
  have t3' : -(b₀ * side j ^ (2 - ξ) * (a * profH j c y * ∑ q, fderiv ℝ (fderiv ℝ (profH j c)) y
      (EuclideanSpace.single q 1) (EuclideanSpace.single q 1))) ≤
      b₀ * Ca * (D ^ 2 + D) * K ^ (-ξ) * χ := by
    have h1 := mul_le_mul_of_nonneg_left t3 hbr
    have s1 : b₀ * side j ^ (2 - ξ) * (a * (D ^ 2 + D) * χ / side j ^ 2) ≤
        b₀ * side j ^ (2 - ξ) * (Ca * (K / side j) ^ (-ξ) * ((D ^ 2 + D) * χ / side j ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ hbr
      have h0 : 0 ≤ (D ^ 2 + D) * χ / side j ^ 2 := by positivity
      have e1 : a * (D ^ 2 + D) * χ / side j ^ 2 = a * ((D ^ 2 + D) * χ / side j ^ 2) := by ring
      rw [e1]; exact mul_le_mul_of_nonneg_right ha1 h0
    have s2 : b₀ * side j ^ (2 - ξ) * (Ca * (K / side j) ^ (-ξ) * ((D ^ 2 + D) * χ / side j ^ 2)) =
        b₀ * Ca * (D ^ 2 + D) * K ^ (-ξ) * χ := by
      have : b₀ * side j ^ (2 - ξ) * (Ca * (K / side j) ^ (-ξ) * ((D ^ 2 + D) * χ / side j ^ 2)) =
          b₀ * Ca * (D ^ 2 + D) * χ * (side j ^ (2 - ξ) * (K / side j) ^ (-ξ)) / side j ^ 2 := by ring
      rw [this, hrl]; field_simp
    have e0 : -(b₀ * side j ^ (2 - ξ) * (a * profH j c y * ∑ q, fderiv ℝ (fderiv ℝ (profH j c)) y
        (EuclideanSpace.single q 1) (EuclideanSpace.single q 1))) =
        b₀ * side j ^ (2 - ξ) * -(a * profH j c y * ∑ q, fderiv ℝ (fderiv ℝ (profH j c)) y
        (EuclideanSpace.single q 1) (EuclideanSpace.single q 1)) := by ring
    rw [e0]
    linarith
  have t2'' : b₀ * side j ^ (2 - ξ) * (a * (profH j c y ^ 2 * ∑ q, fderiv ℝ (fderiv ℝ V) y
      (EuclideanSpace.single q 1) (EuclideanSpace.single q 1) +
      profH j c y * fderiv ℝ (profH j c) y (gradient V y))) ≤
      b₀ * side j ^ (2 - ξ) * (a * χ * (D * Lam + D / 4 * Lam * (1 + ‖c‖ + R) / side j)) :=
    mul_le_mul_of_nonneg_left t2 hbr
  have t1'' : fderiv ℝ V y (W y) ≤ Lam * CW * cc * (χ * R) + Lam * CW * cc * (χ * R ^ 2) := by
    have e : Lam * CW * ((1 + ‖c‖) * (RX j c y * chiP j c y) + RX j c y ^ 2 * chiP j c y) =
        Lam * CW * (cc * (R * χ) + R ^ 2 * χ) := rfl
    linarith
  linarith

/-- The final real-number bookkeeping of `drift_of_steps`. -/
lemma final_combine {Lam CW Ca b₀ D b B β Cpop C1 C2 Cχ Cus γ α α1 L N r ru rδ rus K2 Kξ cc
    Sχ SR1 SR2 SRu A PB : ℝ}
    (hLam : 0 ≤ Lam) (hCW : 0 ≤ CW) (hCa : 0 ≤ Ca) (hb₀ : 0 ≤ b₀) (hD : 0 ≤ D) (hb : 0 ≤ b)
    (hβ0 : 0 ≤ β) (hβB : β ≤ B) (hCpop : 1 ≤ Cpop) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hCχ : 0 ≤ Cχ)
    (hCus : 0 ≤ Cus) (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hL : 1 ≤ L) (hN : 0 ≤ N) (hr1 : r ≤ 1)
    (hr0 : 0 ≤ r) (hru : 0 ≤ ru) (hrδ0 : 0 ≤ rδ) (hrδ : r ≤ rδ) (hrus : 0 ≤ rus) (hK2 : 1 ≤ K2)
    (hKξ : 0 ≤ Kξ) (hcc : 1 ≤ cc) (hA : A = Cpop * L) (hSχ0 : 0 ≤ Sχ) (hSR10 : 0 ≤ SR1)
    (hSχ : Sχ ≤ Cχ * A * N * ru) (hSR1 : SR1 ≤ C1 * A * N * ru * rδ)
    (hSR2 : SR2 ≤ C2 * A * N * ru * rδ) (hSRu : SRu ≤ Cus * A * N * ru * rδ)
    (hα1 : α1 ≤ α * K2) (hα10 : 0 ≤ α1) (hPB0 : PB ≤ b * β * A * (α1 * rus * Sχ + γ * SRu)) :
    Lam * CW * cc * SR1 + Lam * CW * cc * SR2 + b₀ * Ca * Lam * D * cc * r * 2 * Sχ +
        b₀ * Ca * Lam * D * cc * r * SR1 + b₀ * Ca * (D ^ 2 + D) * Kξ * Sχ + PB ≤
      (((Lam * CW * (C1 + C2) + b₀ * Ca * Lam * D * (2 * Cχ + C1)) * Cpop +
          b * |B| * Cpop ^ 2 * γ * Cus) + b * Cpop ^ 2 * α * Cχ +
          b₀ * Ca * (D ^ 2 + D) * Cχ * Cpop) *
        (cc * L ^ 2 * (N * ru) * rδ + B * L ^ 2 * (N * ru) * K2 * rus + Kξ * (N * ru) * L) := by
  subst hA
  have hL0 : 0 ≤ L := by linarith
  have hCp0 : 0 ≤ Cpop := by linarith
  have hA0 : 0 ≤ Cpop * L := mul_nonneg hCp0 hL0
  have hAL : Cpop * L ≤ Cpop * L ^ 2 :=
    mul_le_mul_of_nonneg_left (by rw [sq]; exact le_mul_of_one_le_right hL0 hL) hCp0
  have hcc0 : 0 ≤ cc := by linarith
  have hB0 : 0 ≤ B := hβ0.trans hβB
  have hK20 : 0 ≤ K2 := by linarith
  set Z := Cpop * L * N * ru * rδ with hZ
  have hZ0 : 0 ≤ Z := mul_nonneg (mul_nonneg (mul_nonneg hA0 hN) hru) hrδ0
  -- one-body pieces
  have q1 : Lam * CW * cc * SR1 ≤ Lam * CW * cc * (C1 * Z) := by
    refine mul_le_mul_of_nonneg_left (hSR1.trans_eq ?_) (by positivity); rw [hZ]; ring
  have q2 : Lam * CW * cc * SR2 ≤ Lam * CW * cc * (C2 * Z) := by
    refine mul_le_mul_of_nonneg_left (hSR2.trans_eq ?_) (by positivity); rw [hZ]; ring
  have hSχr : r * Sχ ≤ Cχ * Z := by
    calc r * Sχ ≤ rδ * (Cχ * (Cpop * L) * N * ru) :=
          mul_le_mul hrδ hSχ hSχ0 hrδ0
      _ = Cχ * Z := by rw [hZ]; ring
  have q3 : b₀ * Ca * Lam * D * cc * r * 2 * Sχ ≤ b₀ * Ca * Lam * D * cc * 2 * (Cχ * Z) := by
    have := mul_le_mul_of_nonneg_left hSχr (by positivity : 0 ≤ b₀ * Ca * Lam * D * cc * 2)
    calc _ = b₀ * Ca * Lam * D * cc * 2 * (r * Sχ) := by ring
      _ ≤ _ := this
  have hSR1r : r * SR1 ≤ C1 * Z := by
    calc r * SR1 ≤ 1 * SR1 := mul_le_mul_of_nonneg_right hr1 hSR10
      _ ≤ C1 * Z := by rw [one_mul, hZ]; linarith [hSR1]
  have q4 : b₀ * Ca * Lam * D * cc * r * SR1 ≤ b₀ * Ca * Lam * D * cc * (C1 * Z) := by
    have := mul_le_mul_of_nonneg_left hSR1r (by positivity : 0 ≤ b₀ * Ca * Lam * D * cc)
    calc _ = b₀ * Ca * Lam * D * cc * (r * SR1) := by ring
      _ ≤ _ := this
  have q5 : b₀ * Ca * (D ^ 2 + D) * Kξ * Sχ ≤
      b₀ * Ca * (D ^ 2 + D) * Kξ * (Cχ * (Cpop * L) * N * ru) :=
    mul_le_mul_of_nonneg_left hSχ (by positivity)
  -- pair piece
  have p1 : α1 * rus * Sχ ≤ α * K2 * rus * (Cχ * (Cpop * L) * N * ru) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hα1 hrus) hSχ hSχ0 (by positivity)
  have p2 : γ * SRu ≤ γ * (Cus * (Cpop * L) * N * ru * rδ) := mul_le_mul_of_nonneg_left hSRu hγ
  have hbβA : 0 ≤ b * β * (Cpop * L) := by positivity
  have s1 := mul_le_mul_of_nonneg_left (add_le_add p1 p2) hbβA
  have z1 : 0 ≤ (Cpop * L) * (α * K2 * rus * (Cχ * (Cpop * L) * N * ru)) := by positivity
  have z2 : 0 ≤ (Cpop * L) * (γ * (Cus * (Cpop * L) * N * ru * rδ)) := by positivity
  have t1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβB hb) z1
  have t2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hβB.trans (le_abs_self B)) hb) z2
  -- targets
  set T1 := cc * L ^ 2 * (N * ru) * rδ with hT1
  set T2 := B * L ^ 2 * (N * ru) * K2 * rus with hT2
  set T3 := Kξ * (N * ru) * L with hT3
  have hT10 : 0 ≤ T1 := by positivity
  have hT20 : 0 ≤ T2 := by positivity
  have hT30 : 0 ≤ T3 := by positivity
  have hZT : cc * Z ≤ Cpop * T1 := by
    have h1 : cc * Z ≤ cc * (Cpop * L ^ 2 * N * ru * rδ) := by
      refine mul_le_mul_of_nonneg_left ?_ hcc0
      rw [hZ]
      have := mul_le_mul_of_nonneg_right hAL (mul_nonneg (mul_nonneg hN hru) hrδ0)
      calc Cpop * L * N * ru * rδ = Cpop * L * (N * ru * rδ) := by ring
        _ ≤ Cpop * L ^ 2 * (N * ru * rδ) := this
        _ = _ := by ring
    calc _ ≤ _ := h1
      _ = Cpop * T1 := by rw [hT1]; ring
  have hZT2 : (Cpop * L) * (Cpop * L * N * ru * rδ) ≤ Cpop ^ 2 * T1 := by
    have h0 : 0 ≤ Cpop ^ 2 * L ^ 2 * N * ru * rδ := by positivity
    calc (Cpop * L) * (Cpop * L * N * ru * rδ) = Cpop ^ 2 * L ^ 2 * N * ru * rδ := by ring
      _ ≤ Cpop ^ 2 * L ^ 2 * N * ru * rδ * cc := le_mul_of_one_le_right h0 hcc
      _ = Cpop ^ 2 * T1 := by rw [hT1]; ring
  have c1 : 0 ≤ Lam * CW * (C1 + C2) + b₀ * Ca * Lam * D * (2 * Cχ + C1) := by positivity
  have c2 : 0 ≤ b * |B| * γ * Cus := by positivity
  have u1 := mul_le_mul_of_nonneg_left hZT c1
  have u2 := mul_le_mul_of_nonneg_left hZT2 c2
  have ePb : b * B * (Cpop * L * (α * K2 * rus * (Cχ * (Cpop * L) * N * ru))) =
      b * Cpop ^ 2 * α * Cχ * T2 := by rw [hT2]; ring
  have ePc : b₀ * Ca * (D ^ 2 + D) * Kξ * (Cχ * (Cpop * L) * N * ru) =
      b₀ * Ca * (D ^ 2 + D) * Cχ * Cpop * T3 := by rw [hT3]; ring
  have eγ : b * |B| * (Cpop * L * (γ * (Cus * (Cpop * L) * N * ru * rδ))) =
      b * |B| * γ * Cus * ((Cpop * L) * (Cpop * L * N * ru * rδ)) := by ring
  have eone : Lam * CW * cc * (C1 * Z) + Lam * CW * cc * (C2 * Z) +
      b₀ * Ca * Lam * D * cc * 2 * (Cχ * Z) + b₀ * Ca * Lam * D * cc * (C1 * Z) =
      (Lam * CW * (C1 + C2) + b₀ * Ca * Lam * D * (2 * Cχ + C1)) * (cc * Z) := by ring
  set Pa := (Lam * CW * (C1 + C2) + b₀ * Ca * Lam * D * (2 * Cχ + C1)) * Cpop +
    b * |B| * Cpop ^ 2 * γ * Cus with hPa
  set Pb := b * Cpop ^ 2 * α * Cχ with hPb
  set Pc := b₀ * Ca * (D ^ 2 + D) * Cχ * Cpop with hPc
  have hPa0 : 0 ≤ Pa := by positivity
  have hPb0 : 0 ≤ Pb := by positivity
  have hPc0 : 0 ≤ Pc := by positivity
  have ePa : Pa * T1 = (Lam * CW * (C1 + C2) + b₀ * Ca * Lam * D * (2 * Cχ + C1)) * (Cpop * T1) +
      b * |B| * γ * Cus * (Cpop ^ 2 * T1) := by rw [hPa]; ring
  have hexp : (Pa + Pb + Pc) * (T1 + T2 + T3) = Pa * T1 + Pb * T2 + Pc * T3 +
      (Pa * T2 + Pa * T3 + Pb * T1 + Pb * T3 + Pc * T1 + Pc * T2) := by ring
  have hcross : 0 ≤ Pa * T2 + Pa * T3 + Pb * T1 + Pb * T3 + Pc * T1 + Pc * T2 := by positivity
  have hPBf : PB ≤ b * B * (Cpop * L * (α * K2 * rus * (Cχ * (Cpop * L) * N * ru))) +
      b * |B| * (Cpop * L * (γ * (Cus * (Cpop * L) * N * ru * rδ))) := by
    have e : b * β * (Cpop * L) * (α * K2 * rus * (Cχ * (Cpop * L) * N * ru) +
        γ * (Cus * (Cpop * L) * N * ru * rδ)) =
        b * β * (Cpop * L * (α * K2 * rus * (Cχ * (Cpop * L) * N * ru))) +
          b * β * (Cpop * L * (γ * (Cus * (Cpop * L) * N * ru * rδ))) := by ring
    linarith
  rw [hexp]
  have ePb' : Pb * T2 = b * Cpop ^ 2 * α * Cχ * T2 := by rw [hPb]
  have ePc' : Pc * T3 = b₀ * Ca * (D ^ 2 + D) * Cχ * Cpop * T3 := by rw [hPc]
  linarith

theorem drift_of_steps (hFI : FieldIdentitiesStep) (hRS : RshearStep) (hRP : RlocalPairStep)
    (hPB : PairBoundStep) (hBP : BallPopulationStep) (hSS : ShellSumStep) (hCS : ChiSumStep)
    (hNS : NeighborSumStep) : DriftStep := by
  intro d s b B Lam hd hs1 hs2 hb hLam η _ _
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  set D : ℝ := ((n + 1 : ℕ) : ℝ) with hDdef
  have hd2 : (2 : ℝ) ≤ D := by simp only [D]; exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  set u := wholeU (n + 1) s with hudef
  have hu : u = (D + s) / 2 := rfl
  have hu0 : 0 < u := by rw [hu]; linarith
  have huD : u < D := by rw [hu]; linarith
  have hsu : s < u := by rw [hu]; linarith
  have hus1 : u < s + 1 := by rw [hu]; linarith
  set ξ := 2 + s - u with hξdef
  have hξ0 : 0 < ξ := by linarith
  have hξl : s + 2 - D < ξ := by linarith
  have hξ2 : ξ < 2 := by linarith
  have hξ1 : 1 < ξ := by linarith
  set δ := min (1 / 2 : ℝ) ((D - s) / 4) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδs : δ ≤ (D - s) / 4 := min_le_right _ _
  have hδDu : δ ≤ D - u := by rw [hu]; linarith
  have hδus : δ < u - s := by rw [hu]; linarith
  refine ⟨ξ, 2, δ, hξl, hξ2, by push_cast; linarith, hδ0, ?_⟩
  intro CW hCW
  -- constants from the steps
  obtain ⟨c₀, c₁, hc₀, hc₀1, hc₁, hRP'⟩ := hRP n hn s ξ hs1 hξl hξ2
  have hRP'' : ∀ (lam : ℝ) (j : ℕ) (c x y : E n), 1 / side j ≤ lam → x ≠ y →
      ‖x - y‖ ≤ c₀ / lam → pairLoc n ξ s lam j c x y ≤
        -(c₁ * chiP j c x * ‖x - y‖ ^ (-(2 + s - ξ))) := hRP'
  obtain ⟨Cp, hCp, hPB'⟩ := hPB n hn s ξ hs0 hξ0 hξ2
  obtain ⟨Ca, hCa, haL, -⟩ := hRS n hn ξ hξ0 hξ2
  obtain ⟨Cpop, hCpop, hpop⟩ := hBP (n + 1) u hu0.le
  obtain ⟨C1, hC1, hsh1⟩ := hSS (n + 1) hd u hu0 huD 1 δ hδ0 (by linarith) (by norm_num) hδDu
  obtain ⟨C2, hC2, hsh2⟩ := hSS (n + 1) hd u hu0 huD 2 δ hδ0 (by linarith) le_rfl hδDu
  obtain ⟨Cus, hCus, hshu⟩ := hSS (n + 1) hd u hu0 huD (u - s) δ hδ0 hδus (by linarith) hδDu
  obtain ⟨Cχ, hCχ, hchi⟩ := hCS (n + 1) hd u hu0 huD
  obtain ⟨Cn0, hCn0, hnb0⟩ := hNS (n + 1) u s hu0 hs0.le
  obtain ⟨Cn1, hCn1, hnb1⟩ := hNS (n + 1) u (s + 1) hu0 (by linarith)
  have he17 : 0 ≤ (17 : ℝ) ^ (D / 2) := by positivity
  set e17 := (17 : ℝ) ^ (D / 2) with he17def
  have hM3 : 0 ≤ s * CW * e17 := mul_nonneg (mul_nonneg hs0.le hCW) he17
  set M3 := s * CW * e17 with hM3def
  have hb₀ : 0 < M3 / c₁ + 1 := by have := div_nonneg hM3 hc₁.le; linarith
  set b₀ := M3 / c₁ + 1 with hb₀def
  have hb₀c : s * CW * (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) ≤ b₀ * c₁ := by
    show M3 ≤ b₀ * c₁
    rw [hb₀def, add_mul, div_mul_cancel₀ _ hc₁.ne']; linarith
  have hM2 : 0 ≤ 2 * b₀ * Cp := by have := hb₀.le; positivity
  set M2 := 2 * b₀ * Cp with hM2def
  have hM1 : 0 ≤ (M3 + 2 * b₀ * Cp) * c₀ ^ (-(s + 2)) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hc₀.le _)
  set M1 := (M3 + 2 * b₀ * Cp) * c₀ ^ (-(s + 2)) with hM1def
  have hγ : 0 ≤ M3 * (Cn0 + Cn1 * 2 ^ (s + 1 - u)) :=
    mul_nonneg hM3 (add_nonneg hCn0 (mul_nonneg hCn1 (by positivity)))
  set γ := M3 * (Cn0 + Cn1 * 2 ^ (s + 1 - u)) with hγdef
  have hα : 0 ≤ M1 * 2 ^ u + M2 * Cn1 :=
    add_nonneg (mul_nonneg hM1 (by positivity)) (mul_nonneg hM2 hCn1)
  set α := M1 * 2 ^ u + M2 * Cn1 with hαdef
  have hPa : 0 ≤ (Lam * CW * (C1 + C2) + b₀ * Ca * Lam * D * (2 * Cχ + C1)) * Cpop +
      b * |B| * Cpop ^ 2 * γ * Cus := by
    have := hb₀.le; have := hLam.le; have : 0 ≤ D := by linarith
    positivity
  set Pa := (Lam * CW * (C1 + C2) + b₀ * Ca * Lam * D * (2 * Cχ + C1)) * Cpop +
    b * |B| * Cpop ^ 2 * γ * Cus with hPadef
  have hPb : 0 ≤ b * Cpop ^ 2 * α * Cχ := by have := hb.le; positivity
  set Pb := b * Cpop ^ 2 * α * Cχ with hPbdef
  have hPc : 0 ≤ b₀ * Ca * (D ^ 2 + D) * Cχ * Cpop := by
    have := hb₀.le; have : 0 ≤ D := by linarith
    positivity
  set Pc := b₀ * Ca * (D ^ 2 + D) * Cχ * Cpop with hPcdef
  refine ⟨b₀, hb₀, 1, one_pos, Pa + Pb + Pc, by linarith, ?_⟩
  intro N hN β hβ0 hβB V hV j _ _ c W hW X hX
  have hr := side_pos j
  have hr1 : side j ≤ 1 := side_le_one j
  have hK1 : 1 ≤ Kj 2 j := one_le_Kj j
  have hK0 : 0 < Kj 2 j := by linarith
  have hlam : 0 < lamJ 2 j := by unfold lamJ; positivity
  have hlam_def : Kj 2 j / side j = lamJ 2 j := rfl
  have hL : 1 ≤ Locc u j X := one_le_Locc u j X
  have hA : 1 ≤ Cpop * Locc u j X := one_le_mul_of_one_le_of_one_le hCpop hL
  have hA0 : 0 ≤ Cpop * Locc u j X := by linarith
  have hP : PopBound (Cpop * Locc u j X) (side j) u X := hpop N j X
  have hN0 : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hcc : 1 ≤ 1 + ‖c‖ := by have := norm_nonneg c; linarith
  have hB0 : 0 ≤ B := hβ0.trans hβB
  have hcoup : s * b * β = 0 ∨ X ∉ CollisionSet (n + 1) N := by
    rcases hX with h0 | h0
    · left; rw [h0]; ring
    · right; exact h0
  have hV2 : ContDiff ℝ 2 V := hV.1.of_le (by norm_cast)
  have hVd : Differentiable ℝ V := hV.1.differentiable (by simp)
  obtain ⟨hD2, hDiv⟩ := hFI n N hn ξ hξ0 hξ2 (lamJ 2 j) hlam j c V hV2 s (s * b * β) hs0 X hcoup
  rw [hD2, hDiv, dD_energy_first hVd s (s * b * β) W hcoup]
  -- abstract the per-particle and per-pair quantities
  obtain ⟨w1, hw1⟩ : ∃ w : Fin N → ℝ, ∀ i,
      fderiv ℝ V (ParticlePosition X i) (W (ParticlePosition X i)) = w i := ⟨_, fun _ => rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ w : Fin N → ℝ, ∀ i,
      aLoc n ξ (lamJ 2 j) * (profH j c (ParticlePosition X i) ^ 2 *
        ∑ q, fderiv ℝ (fderiv ℝ V) (ParticlePosition X i) (EuclideanSpace.single q 1)
          (EuclideanSpace.single q 1) +
        profH j c (ParticlePosition X i) * fderiv ℝ (profH j c) (ParticlePosition X i)
          (gradient V (ParticlePosition X i))) = w i := ⟨_, fun _ => rfl⟩
  obtain ⟨w3, hw3⟩ : ∃ w : Fin N → ℝ, ∀ i,
      aLoc n ξ (lamJ 2 j) * profH j c (ParticlePosition X i) *
        ∑ q, fderiv ℝ (fderiv ℝ (profH j c)) (ParticlePosition X i) (EuclideanSpace.single q 1)
          (EuclideanSpace.single q 1) = w i := ⟨_, fun _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Fin N → Fin N → ℝ, ∀ i l,
      fderiv ℝ (fun y : E n => ‖y‖ ^ (-s)) (ParticlePosition X i - ParticlePosition X l)
        (W (ParticlePosition X i) - W (ParticlePosition X l)) = F i l := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Pl, hPl⟩ : ∃ F : Fin N → Fin N → ℝ, ∀ i l,
      pairLoc n ξ s (lamJ 2 j) j c (ParticlePosition X i) (ParticlePosition X l) = F i l :=
    ⟨_, fun _ _ => rfl⟩
  simp only [hw1, hw2, hw3, hF, hPl]
  clear hD2 hDiv
  obtain ⟨ha0, ha1⟩ := haL (lamJ 2 j) hlam
  -- shell sums
  have hSχ := hchi N j (Cpop * Locc u j X) c X hA hP
  have hSR1 := hsh1 N j (Cpop * Locc u j X) c X hA hP
  have hSR2 := hsh2 N j (Cpop * Locc u j X) c X hA hP
  have hSRu := hshu N j (Cpop * Locc u j X) c X hA hP
  simp only [Real.rpow_one, Real.rpow_two] at hSR1 hSR2
  -- one-body part
  set cb := b₀ * side j ^ (2 - ξ) with hcb
  have hone : ∀ i, w1 i + cb * w2 i - cb * w3 i ≤
      Lam * CW * (1 + ‖c‖) * (chiP j c (ParticlePosition X i) * RX j c (ParticlePosition X i)) +
        Lam * CW * (1 + ‖c‖) * (chiP j c (ParticlePosition X i) *
          RX j c (ParticlePosition X i) ^ 2) +
        b₀ * Ca * Lam * D * (1 + ‖c‖) * side j * 2 * chiP j c (ParticlePosition X i) +
        b₀ * Ca * Lam * D * (1 + ‖c‖) * side j *
          (chiP j c (ParticlePosition X i) * RX j c (ParticlePosition X i)) +
        b₀ * Ca * (D ^ 2 + D) * Kj 2 j ^ (-ξ) * chiP j c (ParticlePosition X i) := by
    intro i
    have h := one_body_le hξ0 hLam.le hCa hb₀.le hK1 hV hr1 hW ha0 ha1 (ParticlePosition X i)
    rw [hw1, hw2, hw3] at h
    exact h
  have hone_sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hone i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hone_sum
  -- pair part
  have hκ : s * b * β / N / s * N = b * β := by field_simp
  have hκ0 : 0 ≤ s * b * β / N / s := by positivity
  set κ := s * b * β / N / s with hκdef
  set A := Cpop * Locc u j X with hAdef
  have hcomb := sum_ite_combine F Pl cb
  have hpairs : κ * ∑ i, ∑ l, (if i < l then F i l + cb * Pl i l else 0) ≤
      κ * ∑ i, A * N * ((M1 * Kj 2 j ^ (s + 2) * 2 ^ u + M2 * Cn1) * side j ^ (u - s) *
          chiP j c (ParticlePosition X i) +
        γ * (chiP j c (ParticlePosition X i) * RX j c (ParticlePosition X i) ^ (u - s))) := by
    by_cases hβ : β = 0
    · have : κ = 0 := by rw [hκdef, hβ]; ring
      rw [this, zero_mul, zero_mul]
    · have hXc : X ∉ CollisionSet (n + 1) N := by
        rcases hX with h0 | h0
        · exact absurd h0 hβ
        · exact h0
      refine mul_le_mul_of_nonneg_left ?_ hκ0
      have hsym := sum_pairs_le (N := N) (fun i l => F i l + cb * Pl i l)
        (fun i l => Fo M1 M2 M3 (Kj 2 j) s j c (ParticlePosition X i) (ParticlePosition X l))
        fun i l hil => by
          have hne : ParticlePosition X i ≠ ParticlePosition X l := fun h0 => hXc ⟨i, l, hil, h0⟩
          have h := pair_pointwise hs0 hξ0 hξ2 hc₀ hc₀1 hc₁ hCp hb₀ hK1 hRP'' hPB' hb₀c hW hne
          rw [hF, hlam_def, hPl] at h
          exact h
      refine hsym.trans (Finset.sum_le_sum fun i _ => ?_)
      exact inner_sum_le (n := n) hs0 hsu hus1 hA hCn0 hCn1 hM1 hM2 hM3 hK0.le hP
        (fun y a' b' ha' hab' => (hnb0 N j A y X a' b' hA hP ha' hab').1 hsu)
        (fun y a' ha' => (hnb1 N j A y X a' a' hA hP ha' le_rfl).2 hus1) c i
  -- abbreviations for the final arithmetic
  set Sχ := ∑ i, chiP j c (ParticlePosition X i)
  set SR1 := ∑ i, chiP j c (ParticlePosition X i) * RX j c (ParticlePosition X i)
  set SR2 := ∑ i, chiP j c (ParticlePosition X i) * RX j c (ParticlePosition X i) ^ 2
  set SRu := ∑ i, chiP j c (ParticlePosition X i) * RX j c (ParticlePosition X i) ^ (u - s)
  have hSχ0 : 0 ≤ Sχ := Finset.sum_nonneg fun i _ => chiP_nonneg j c _
  have hSR10 : 0 ≤ SR1 := Finset.sum_nonneg fun i _ =>
    mul_nonneg (chiP_nonneg j c _) (RX_pos j c _).le
  have hpair2 : κ * ∑ i, A * N * ((M1 * Kj 2 j ^ (s + 2) * 2 ^ u + M2 * Cn1) * side j ^ (u - s) *
        chiP j c (ParticlePosition X i) +
        γ * (chiP j c (ParticlePosition X i) * RX j c (ParticlePosition X i) ^ (u - s))) =
      b * β * A * ((M1 * Kj 2 j ^ (s + 2) * 2 ^ u + M2 * Cn1) * side j ^ (u - s) * Sχ +
        γ * SRu) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hκ]
    ring
  -- final estimate
  have hLHS : (∑ i, w1 i + κ * ∑ i, ∑ l, (if i < l then F i l else 0)) +
      cb * ((∑ i, w2 i + κ * ∑ i, ∑ l, (if i < l then Pl i l else 0)) - ∑ i, w3 i) =
      (∑ i, w1 i + cb * ∑ i, w2 i - cb * ∑ i, w3 i) +
        κ * ∑ i, ∑ l, (if i < l then F i l + cb * Pl i l else 0) := by
    rw [← hcomb]; ring
  rw [hLHS]
  refine (add_le_add hone_sum le_rfl).trans ?_
  rw [hPadef, hPbdef, hPcdef, show mr N u j = (N : ℝ) * side j ^ u from rfl]
  have hα1 : M1 * Kj 2 j ^ (s + 2) * 2 ^ u + M2 * Cn1 ≤ α * Kj 2 j ^ (s + 2) := by
    have hKs : 1 ≤ Kj 2 j ^ (s + 2) := Real.one_le_rpow hK1 (by linarith)
    have : M2 * Cn1 ≤ M2 * Cn1 * Kj 2 j ^ (s + 2) :=
      le_mul_of_one_le_right (mul_nonneg hM2 hCn1) hKs
    have e : α * Kj 2 j ^ (s + 2) =
        M1 * Kj 2 j ^ (s + 2) * 2 ^ u + M2 * Cn1 * Kj 2 j ^ (s + 2) := by rw [hαdef]; ring
    linarith only [this, e]
  have hPB0 := hpairs.trans (le_of_eq hpair2)
  exact final_combine (hLam := hLam.le) (hCW := hCW) (hCa := hCa) (hb₀ := hb₀.le)
    (hD := by linarith only [hd2]) (hb := hb.le) (hβ0 := hβ0) (hβB := hβB) (hCpop := hCpop)
    (hC1 := hC1) (hC2 := hC2) (hCχ := hCχ) (hCus := hCus) (hγ := hγ) (hα := hα) (hL := hL)
    (hN := hN0.le) (hr1 := hr1) (hr0 := hr.le) (hru := by positivity)
    (hrδ0 := by positivity)
    (hrδ := by
      calc side j = side j ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ side j ^ δ := Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith only [hδ1]))
    (hrus := by positivity) (hK2 := Real.one_le_rpow hK1 (by linarith only [hs0]))
    (hKξ := by positivity) (hcc := hcc) (hA := hAdef) (hSχ0 := hSχ0) (hSR10 := hSR10)
    (hSχ := hSχ) (hSR1 := hSR1) (hSR2 := hSR2) (hSRu := hSRu) (hα1 := hα1)
    (hα10 := by positivity) (hPB0 := hPB0)

end RieszPoincare.Providers.WholeRmesoDrift

/-- **`DriftStep`** (`eq:Rdrift` + `eq:Rplain-divergence`). -/
theorem RieszPoincare.Providers.WholeRmesoDrift.driftStep :
    RieszPoincare.Providers.WholeRmeso.DriftStep :=
  RieszPoincare.Providers.WholeRmesoDrift.drift_of_steps
    RieszPoincare.Providers.WholeRmesoDrift.fieldIdentitiesStep
    RieszPoincare.Providers.WholeRmesoDrift.rshearStep
    RieszPoincare.Providers.WholeRmesoDrift.rlocalPairStep
    RieszPoincare.Providers.WholeRmesoDrift.pairBoundStep
    RieszPoincare.Providers.WholeRmesoDrift.ballPopulationStep
    RieszPoincare.Providers.WholeRmesoDrift.shellSumStep
    RieszPoincare.Providers.WholeRmesoDrift.chiSumStep
    RieszPoincare.Providers.WholeRmesoDrift.neighborSumStep
