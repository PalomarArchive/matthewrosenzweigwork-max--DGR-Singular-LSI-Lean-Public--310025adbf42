import RieszPoincare.Providers.BPDrift.GainDrift

set_option autoImplicit false

/-!
# C1 under an upper Hessian bound: `GainDriftHessStep`

Corollary of C1 (`gainDriftStep`) when also `D²V ≤ Λ`: the explicit one-body second-order term
`b₀ r^{2−ξ} ∑_i a_λ(χΔV + h∇h·∇V)(x_i)` is bounded by `C cc L² m_r r^δ` (source L3118–L3122:
`a_λ ≤ Cλ^{−ξ}`, `r^{2−ξ}λ^{−ξ} = r²K^{−ξ}`, shell sums).  With `cc = 1` and
`|∇V| ≤ Λ` this is the drift of `BPDriftHessStep`; with `cc = 1 + |c|` it is `eq:Rdrift` of
`DriftStep` with half the gain kept, for any `t ∈ (s, d)`.

`well_second_le_cc` is a copy-adaptation of `WholeRmesoDrift.well_second_le`
(`WholeRmesoDrift/Drift1.lean`, sha256
`cc1f15c572b29776201ef99f4fcf74d5f46cf6785f65fd095e6e627348640c78`); substitutions:
`RlocalWell Λ V` ↦ `D²V ≤ Λ` and `|∇V(x)| ≤ Λ(cc + R_x)`, `1 + ‖c‖` ↦ `cc`,
`laplacian_V_le` inlined.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RieszPoincare.Providers.BPDrift

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP RieszPoincare.Providers.WholeRmeso RieszPoincare.WholeTail.Kraichnan
open RieszPoincare.Providers.WholeRmesoDrift

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- **C1 with `D²V ≤ Λ`** (no explicit one-body term). -/
def GainDriftHessStep : Prop :=
  ∀ (n : ℕ) (s b B Lam : ℝ), 1 ≤ n → ((n + 1 : ℕ) : ℝ) - 2 < s → s < ((n + 1 : ℕ) : ℝ) →
  0 < b → 0 ≤ Lam →
  ∀ ξ : ℝ, s + 2 - ((n + 1 : ℕ) : ℝ) < ξ → ξ < 2 → ∀ mexp : ℕ,
  ∃ δ c₀ c₁ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < c₁ ∧
  ∀ CW : ℝ, 0 ≤ CW → ∃ b₀ : ℝ, 0 < b₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
  ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ (j : ℕ) (c : OneParticle (n + 1)) (W : OneParticle (n + 1) → OneParticle (n + 1)),
    FieldProps CW j c W →
  ∀ cc : ℝ, 1 ≤ cc → ∀ V : OneParticle (n + 1) → ℝ, ContDiff ℝ 2 V →
    (∀ x, ‖gradient V x‖ ≤ Lam * (cc + RX j c x)) →
    (∀ x u, fderiv ℝ (fderiv ℝ V) x u u ≤ Lam * ‖u‖ ^ 2) →
  ∀ X : ParticleConfig (n + 1) N, (β = 0 ∨ X ∉ CollisionSet (n + 1) N) →
    dD (gibbsEnergy (n + 1) N V s (s * b * β)) (commonField W) X +
        b₀ * side j ^ (2 - ξ) *
          (famSum (lamJ mexp j) (fun k m b' =>
              dD (dD (gibbsEnergy (n + 1) N V s (s * b * β)) (commonField (locField ξ j c k m b')))
                (commonField (locField ξ j c k m b')) X) -
            famSum (lamJ mexp j) (fun k m b' =>
              dD (cdiv (commonField (N := N) (locField ξ j c k m b')))
                (commonField (locField ξ j c k m b')) X)) +
        s * b * β / N / s *
          (b₀ * side j ^ (2 - ξ) * (c₁ / 2) * closePairGain n s ξ c₀ (lamJ mexp j) j c X) ≤
      C * (cc * Locc (wholeU (n + 1) s) j X ^ 2 * mr N (wholeU (n + 1) s) j * side j ^ δ +
          B * Locc (wholeU (n + 1) s) j X ^ 2 * mr N (wholeU (n + 1) s) j *
            Kj mexp j ^ (s + 2) * side j ^ (wholeU (n + 1) s - s) +
          Kj mexp j ^ (-ξ) * mr N (wholeU (n + 1) s) j * Locc (wholeU (n + 1) s) j X)

/-- Second-order confinement term per particle (copy-adapted `well_second_le`). -/
lemma well_second_le_cc {Lam cc : ℝ} {V : OneParticle (n + 1) → ℝ}
    (hH : ∀ x u, fderiv ℝ (fderiv ℝ V) x u u ≤ Lam * ‖u‖ ^ 2) {j : ℕ} {c : E n}
    (hgrad : ∀ x, ‖gradient V x‖ ≤ Lam * (cc + RX j c x)) {a : ℝ} (ha : 0 ≤ a) (x : E n) :
    a * (profH j c x ^ 2 * ∑ b, fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single b 1)
        (EuclideanSpace.single b 1) + profH j c x * fderiv ℝ (profH j c) x (gradient V x)) ≤
      a * chiP j c x * (((n + 1 : ℕ) : ℝ) * Lam +
        ((n + 1 : ℕ) : ℝ) / 4 * Lam * (cc + RX j c x) / side j) := by
  have hr := side_pos j
  have hχ := chiP_nonneg j c x
  have h1 : ∑ b, fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single b 1)
      (EuclideanSpace.single b 1) ≤ ((n + 1 : ℕ) : ℝ) * Lam := by
    calc ∑ b, fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single b 1) (EuclideanSpace.single b 1)
        ≤ ∑ _b : Fin (n + 1), Lam := by
          refine Finset.sum_le_sum fun b _ => (hH x _).trans (le_of_eq ?_)
          simp
      _ = _ := by simp
  have h2 := abs_h_mul_fderiv_le j c x (gradient V x)
  have h3 : profH j c x * fderiv ℝ (profH j c) x (gradient V x) ≤
      ((n + 1 : ℕ) : ℝ) / 4 * chiP j c x * (Lam * (cc + RX j c x)) / side j := by
    refine (le_abs_self _).trans (h2.trans ?_)
    gcongr
    exact hgrad x
  rw [← chiP_eq_sq]
  have h4 : chiP j c x * ∑ b, fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single b 1)
      (EuclideanSpace.single b 1) ≤ chiP j c x * (((n + 1 : ℕ) : ℝ) * Lam) :=
    mul_le_mul_of_nonneg_left h1 hχ
  have e : ((n + 1 : ℕ) : ℝ) / 4 * chiP j c x * (Lam * (cc + RX j c x)) / side j =
      chiP j c x * (((n + 1 : ℕ) : ℝ) / 4 * Lam * (cc + RX j c x) / side j) := by ring
  have h5 : chiP j c x * ∑ b, fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single b 1)
      (EuclideanSpace.single b 1) + profH j c x * fderiv ℝ (profH j c) x (gradient V x) ≤
      chiP j c x * (((n + 1 : ℕ) : ℝ) * Lam +
        ((n + 1 : ℕ) : ℝ) / 4 * Lam * (cc + RX j c x) / side j) := by
    rw [mul_add]; linarith
  calc _ ≤ a * (chiP j c x * (((n + 1 : ℕ) : ℝ) * Lam +
        ((n + 1 : ℕ) : ℝ) / 4 * Lam * (cc + RX j c x) / side j)) :=
        mul_le_mul_of_nonneg_left h5 ha
    _ = _ := by ring

lemma closePairGain_nonneg (s ξ c₀ lam : ℝ) (j : ℕ) (c : OneParticle (n + 1))
    (X : ParticleConfig (n + 1) N) : 0 ≤ closePairGain n s ξ c₀ lam j c X := by
  unfold closePairGain
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => ?_
  split_ifs
  · exact mul_nonneg (chiP_nonneg j c _) (Real.rpow_nonneg (norm_nonneg _) _)
  · exact le_rfl

/-- **`GainDriftHessStep` proved** from C1 and the shell sums. -/
theorem gainDriftHessStep : GainDriftHessStep := by
  intro n s b B Lam hn hs1 hs2 hb hLam ξ hξl hξ2 mexp
  obtain ⟨δ, c₀, c₁, hδ0, hδ1, hc₀, hc₀1, hc₁, hG⟩ :=
    gainDriftStep n s b B Lam hn hs1 hs2 hb hLam ξ hξl hξ2 mexp
  refine ⟨δ, c₀, c₁, hδ0, hδ1, hc₀, hc₀1, hc₁, ?_⟩
  intro CW hCW
  obtain ⟨b₀, hb₀, C, hC, hG'⟩ := hG CW hCW
  have hd : 2 ≤ n + 1 := by omega
  set D : ℝ := ((n + 1 : ℕ) : ℝ) with hDdef
  have hd2 : (2 : ℝ) ≤ D := by simp only [D]; exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hξ0 : 0 < ξ := by linarith
  set u := wholeU (n + 1) s with hudef
  have hu : u = (D + s) / 2 := rfl
  have hu0 : 0 < u := by rw [hu]; linarith
  have huD : u < D := by rw [hu]; linarith
  set δ' := min (1 / 2 : ℝ) ((D - u) / 2) with hδ'def
  have hδ'0 : 0 < δ' := lt_min (by norm_num) (by linarith)
  have hδ'1 : δ' ≤ 1 / 2 := min_le_left _ _
  have hδ'D : δ' ≤ D - u := (min_le_right _ _).trans (by linarith)
  obtain ⟨Ca, hCa, haL, -⟩ := rshearStep n hn ξ hξ0 hξ2
  obtain ⟨Cpop, hCpop, hpop⟩ := ballPopulationStep (n + 1) u hu0.le
  obtain ⟨Cχ, hCχ, hchi⟩ := chiSumStep (n + 1) hd u hu0 huD
  obtain ⟨C1, hC1, hsh1⟩ := shellSumStep (n + 1) hd u hu0 huD 1 δ' hδ'0 (by linarith)
    (by norm_num) hδ'D
  have hCH : 0 ≤ b₀ * Ca * Lam * D * (2 * Cχ + C1) * Cpop := by
    have := hb₀.le; have : 0 ≤ D := by linarith
    have : 0 ≤ Cpop := by linarith
    positivity
  set CH := b₀ * Ca * Lam * D * (2 * Cχ + C1) * Cpop with hCHdef
  refine ⟨b₀, hb₀, C + CH, by linarith, ?_⟩
  intro N hN β hβ0 hβB j c W hW cc hcc V hV2 hgrad hH X hX
  have h := hG' N hN β hβ0 hβB j c W hW cc hcc V hV2 hgrad X hX
  have hr := side_pos j
  have hr1 : side j ≤ 1 := side_le_one j
  have hK1 : 1 ≤ Kj mexp j := one_le_Kj' mexp j
  have hK0 : 0 < Kj mexp j := by linarith
  have hlam : 0 < lamJ mexp j := by unfold lamJ; positivity
  have hL : 1 ≤ Locc u j X := one_le_Locc u j X
  have hA : 1 ≤ Cpop * Locc u j X := one_le_mul_of_one_le_of_one_le hCpop hL
  have hP : PopBound (Cpop * Locc u j X) (side j) u X := hpop N j X
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hcc0 : 0 ≤ cc := by linarith
  have hB0 : 0 ≤ B := hβ0.trans hβB
  -- the gain is nonnegative
  have hgain : 0 ≤ s * b * β / N / s *
      (b₀ * side j ^ (2 - ξ) * (c₁ / 2) * closePairGain n s ξ c₀ (lamJ mexp j) j c X) := by
    have := closePairGain_nonneg s ξ c₀ (lamJ mexp j) j c X
    have := hb₀.le
    positivity
  -- the one-body second-order term
  obtain ⟨ha0, ha1⟩ := haL (lamJ mexp j) hlam
  set a := aLoc n ξ (lamJ mexp j) with hadef
  have hcba : b₀ * side j ^ (2 - ξ) * a ≤ b₀ * Ca * side j ^ 2 := by
    have hrl : side j ^ (2 - ξ) * (Kj mexp j / side j) ^ (-ξ) = side j ^ 2 * Kj mexp j ^ (-ξ) := by
      rw [side_rpow_lam j hK0, Real.rpow_two]
    have hKξ : Kj mexp j ^ (-ξ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hK1 (by linarith)
    have hbr : 0 ≤ b₀ * side j ^ (2 - ξ) := by have := hb₀.le; positivity
    calc b₀ * side j ^ (2 - ξ) * a ≤ b₀ * side j ^ (2 - ξ) * (Ca * lamJ mexp j ^ (-ξ)) :=
          mul_le_mul_of_nonneg_left ha1 hbr
      _ = b₀ * Ca * (side j ^ (2 - ξ) * (Kj mexp j / side j) ^ (-ξ)) := by
          rw [show lamJ mexp j = Kj mexp j / side j from rfl]; ring
      _ = b₀ * Ca * side j ^ 2 * Kj mexp j ^ (-ξ) := by rw [hrl]; ring
      _ ≤ b₀ * Ca * side j ^ 2 * 1 := by
          have := hb₀.le
          exact mul_le_mul_of_nonneg_left hKξ (by positivity)
      _ = _ := by ring
  have hper : ∀ i, b₀ * side j ^ (2 - ξ) * (a * (profH j c (ParticlePosition X i) ^ 2 *
        ∑ q, fderiv ℝ (fderiv ℝ V) (ParticlePosition X i) (EuclideanSpace.single q 1)
          (EuclideanSpace.single q 1) +
        profH j c (ParticlePosition X i) * fderiv ℝ (profH j c) (ParticlePosition X i)
          (gradient V (ParticlePosition X i)))) ≤
      b₀ * Ca * Lam * D * cc * side j * (2 * chiP j c (ParticlePosition X i) +
        chiP j c (ParticlePosition X i) * RX j c (ParticlePosition X i)) := by
    intro i
    set x := ParticlePosition X i
    have hw := well_second_le_cc hH hgrad ha0 x
    have hχ := chiP_nonneg j c x
    have hR := RX_pos j c x
    have hbr : 0 ≤ b₀ * side j ^ (2 - ξ) := by have := hb₀.le; positivity
    have hQ : 0 ≤ chiP j c x * (D * Lam + D / 4 * Lam * (cc + RX j c x) / side j) := by
      have : 0 ≤ D := by linarith
      positivity
    have s1 := mul_le_mul_of_nonneg_left hw hbr
    have s2 : b₀ * side j ^ (2 - ξ) * (a * chiP j c x *
        (D * Lam + D / 4 * Lam * (cc + RX j c x) / side j)) ≤
        b₀ * Ca * side j ^ 2 * (chiP j c x * (D * Lam + D / 4 * Lam * (cc + RX j c x) / side j)) := by
      have e : b₀ * side j ^ (2 - ξ) * (a * chiP j c x *
          (D * Lam + D / 4 * Lam * (cc + RX j c x) / side j)) =
          (b₀ * side j ^ (2 - ξ) * a) *
            (chiP j c x * (D * Lam + D / 4 * Lam * (cc + RX j c x) / side j)) := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right hcba hQ
    have e3 : b₀ * Ca * side j ^ 2 * (chiP j c x * (D * Lam + D / 4 * Lam * (cc + RX j c x) /
        side j)) = b₀ * Ca * chiP j c x * (D * Lam * side j ^ 2 +
          D / 4 * Lam * cc * side j + D / 4 * Lam * RX j c x * side j) := by
      field_simp; ring
    have hm : 0 ≤ Lam * D := mul_nonneg hLam (by linarith)
    have hP0 : 0 ≤ b₀ * Ca * chiP j c x := by have := hb₀.le; positivity
    have f1 : D * Lam * side j ^ 2 ≤ Lam * D * cc * side j := by
      have := mul_nonneg (mul_nonneg hm hr.le) (by linarith : 0 ≤ cc - side j)
      have e : Lam * D * cc * side j - D * Lam * side j ^ 2 =
          Lam * D * side j * (cc - side j) := by ring
      linarith
    have f2 : D / 4 * Lam * cc * side j ≤ Lam * D * cc * side j := by
      have := mul_nonneg (mul_nonneg hm hcc0) hr.le
      have e : Lam * D * cc * side j - D / 4 * Lam * cc * side j =
          3 / 4 * (Lam * D * cc * side j) := by ring
      linarith
    have f3 : D / 4 * Lam * RX j c x * side j ≤ Lam * D * cc * side j * RX j c x := by
      have := mul_nonneg (mul_nonneg (mul_nonneg hm hr.le) hR.le) (by linarith : 0 ≤ cc - 1 / 4)
      have e : Lam * D * cc * side j * RX j c x - D / 4 * Lam * RX j c x * side j =
          Lam * D * side j * RX j c x * (cc - 1 / 4) := by ring
      linarith
    have s3 : b₀ * Ca * chiP j c x * (D * Lam * side j ^ 2 + D / 4 * Lam * cc * side j +
        D / 4 * Lam * RX j c x * side j) ≤
        b₀ * Ca * chiP j c x * (Lam * D * cc * side j * (2 + RX j c x)) :=
      mul_le_mul_of_nonneg_left (by linarith [f1, f2, f3]) hP0
    calc _ ≤ _ := s1
      _ ≤ _ := s2
      _ = _ := e3
      _ ≤ _ := s3
      _ = _ := by ring
  have hone : b₀ * side j ^ (2 - ξ) * oneBodySecond n ξ (lamJ mexp j) j c V X ≤
      b₀ * Ca * Lam * D * cc * side j * (2 * ∑ i, chiP j c (ParticlePosition X i) +
        ∑ i, chiP j c (ParticlePosition X i) * RX j c (ParticlePosition X i)) := by
    unfold oneBodySecond
    calc b₀ * side j ^ (2 - ξ) * ∑ i, a * (profH j c (ParticlePosition X i) ^ 2 *
          ∑ q, fderiv ℝ (fderiv ℝ V) (ParticlePosition X i) (EuclideanSpace.single q 1)
            (EuclideanSpace.single q 1) +
          profH j c (ParticlePosition X i) * fderiv ℝ (profH j c) (ParticlePosition X i)
            (gradient V (ParticlePosition X i)))
        = ∑ i, b₀ * side j ^ (2 - ξ) * (a * (profH j c (ParticlePosition X i) ^ 2 *
          ∑ q, fderiv ℝ (fderiv ℝ V) (ParticlePosition X i) (EuclideanSpace.single q 1)
            (EuclideanSpace.single q 1) +
          profH j c (ParticlePosition X i) * fderiv ℝ (profH j c) (ParticlePosition X i)
            (gradient V (ParticlePosition X i)))) := Finset.mul_sum _ _ _
      _ ≤ ∑ i, b₀ * Ca * Lam * D * cc * side j * (2 * chiP j c (ParticlePosition X i) +
          chiP j c (ParticlePosition X i) * RX j c (ParticlePosition X i)) :=
          Finset.sum_le_sum fun i _ => hper i
      _ = _ := by simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  -- shell sums
  have hSχ := hchi N j (Cpop * Locc u j X) c X hA hP
  have hSR1 := hsh1 N j (Cpop * Locc u j X) c X hA hP
  simp only [Real.rpow_one] at hSR1
  set Sχ := ∑ i, chiP j c (ParticlePosition X i)
  set SR1 := ∑ i, chiP j c (ParticlePosition X i) * RX j c (ParticlePosition X i)
  set L := Locc u j X
  have hSχ0 : 0 ≤ Sχ := Finset.sum_nonneg fun i _ => chiP_nonneg j c _
  have hSR10 : 0 ≤ SR1 := Finset.sum_nonneg fun i _ =>
    mul_nonneg (chiP_nonneg j c _) (RX_pos j c _).le
  have hrδ : side j ≤ side j ^ δ := by
    calc side j = side j ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ side j ^ δ := Real.rpow_le_rpow_of_exponent_ge hr hr1 hδ1
  have hrδ' : side j ^ δ' ≤ 1 := Real.rpow_le_one hr.le hr1 hδ'0.le
  have hru : 0 ≤ side j ^ u := by positivity
  have hrδ0 : 0 ≤ side j ^ δ := by positivity
  set Y := Cpop * L * N * side j ^ u with hYdef
  have hY : 0 ≤ Y :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hN0) hru
  have e1 : side j * Sχ ≤ side j ^ δ * (Cχ * Y) := by
    have := mul_le_mul hrδ hSχ hSχ0 hrδ0
    calc side j * Sχ ≤ side j ^ δ * (Cχ * (Cpop * L) * N * side j ^ u) := this
      _ = _ := by rw [hYdef]; ring
  have e2 : side j * SR1 ≤ side j ^ δ * (C1 * Y) := by
    have h0 : 0 ≤ C1 * Y := mul_nonneg hC1 hY
    have h1 : SR1 ≤ C1 * Y * side j ^ δ' := by
      calc SR1 ≤ C1 * (Cpop * L) * N * side j ^ u * side j ^ δ' := hSR1
        _ = _ := by rw [hYdef]; ring
    have h2 : side j * side j ^ δ' ≤ side j ^ δ :=
      (mul_le_of_le_one_right hr.le hrδ').trans hrδ
    calc side j * SR1 ≤ side j * (C1 * Y * side j ^ δ') := mul_le_mul_of_nonneg_left h1 hr.le
      _ = (side j * side j ^ δ') * (C1 * Y) := by ring
      _ ≤ side j ^ δ * (C1 * Y) := mul_le_mul_of_nonneg_right h2 h0
  have hYL : Y ≤ Cpop * L ^ 2 * N * side j ^ u := by
    have : 0 ≤ Cpop * N * side j ^ u := mul_nonneg (mul_nonneg (by linarith) hN0) hru
    have hLL : L ≤ L ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hL
    calc Y = Cpop * N * side j ^ u * L := by rw [hYdef]; ring
      _ ≤ Cpop * N * side j ^ u * L ^ 2 := mul_le_mul_of_nonneg_left hLL this
      _ = _ := by ring
  have hc0 : 0 ≤ b₀ * Ca * Lam * D * cc := by
    have := hb₀.le; have : 0 ≤ D := by linarith
    positivity
  have hfin : b₀ * Ca * Lam * D * cc * side j * (2 * Sχ + SR1) ≤
      CH * (cc * L ^ 2 * mr N u j * side j ^ δ) := by
    have k1 : side j * (2 * Sχ + SR1) ≤ side j ^ δ * ((2 * Cχ + C1) * Y) := by
      linarith [e1, e2]
    have k2 : side j ^ δ * ((2 * Cχ + C1) * Y) ≤
        side j ^ δ * ((2 * Cχ + C1) * (Cpop * L ^ 2 * N * side j ^ u)) := by
      have : 0 ≤ 2 * Cχ + C1 := by positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYL this) hrδ0
    have k3 := mul_le_mul_of_nonneg_left (k1.trans k2) hc0
    calc b₀ * Ca * Lam * D * cc * side j * (2 * Sχ + SR1)
        = b₀ * Ca * Lam * D * cc * (side j * (2 * Sχ + SR1)) := by ring
      _ ≤ _ := k3
      _ = _ := by rw [hCHdef, show mr N u j = (N : ℝ) * side j ^ u from rfl]; ring
  -- combine
  have hT2 : 0 ≤ B * L ^ 2 * mr N u j * Kj mexp j ^ (s + 2) * side j ^ (u - s) := by
    have : 0 ≤ mr N u j := mul_nonneg hN0 hru; positivity
  have hT3 : 0 ≤ Kj mexp j ^ (-ξ) * mr N u j * L := by
    have : 0 ≤ mr N u j := mul_nonneg hN0 hru; have : 0 ≤ L := by linarith
    positivity
  have hT1 : 0 ≤ cc * L ^ 2 * mr N u j * side j ^ δ := by
    have : 0 ≤ mr N u j := mul_nonneg hN0 hru; positivity
  have hCHT2 := mul_nonneg hCH hT2
  have hCHT3 := mul_nonneg hCH hT3
  linarith [hone.trans hfin]

end RieszPoincare.Providers.BPDrift
