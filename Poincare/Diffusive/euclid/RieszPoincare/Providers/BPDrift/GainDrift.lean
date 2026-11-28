import RieszPoincare.Providers.BPDrift.GainPair

set_option autoImplicit false

/-!
# C1: the gain-retaining drift (`eq:Rdrift` keeping half the pair gain)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, `eq:Rdrift`
(L3061–L3122) as used at L3622 ("Reserve half the gain in the proof of `eq:Rdrift`") and L4110.
The displayed `eq:Rdrift` (L3062–L3066) discards the pair gain; the source never states the


for every family exponent `ξ` with `s + 2 − d < ξ < 2` (i.e. every `t = 2 + s − ξ ∈ (s, d)`)
and every `m`, there are `δ ∈ (0,1]`, `c₀ ∈ (0,1]`, `c₁ > 0` and, for every field constant
`C_W`, some `b₀ > 0` and `C` such that, off collisions (or `β = 0`), for every `cc ≥ 1` and
every `V ∈ C²` with `|∇V(x)| ≤ Λ(cc + R_x)`,
`D_W U + b₀ r^{2−ξ}(∫_v D_v²U − ∫_v D_v div D_v)
   + (coupling/(Ns)) b₀ r^{2−ξ} (c₁/2) ∑_{i<l, ρ ≤ c₀/λ} χ(x_i) ρ^{−t}
 ≤ C(cc L² m_r r^δ + B L² m_r K^{s+2} r^{u−s} + K^{−ξ} m_r L)
   + b₀ r^{2−ξ} ∑_i a_λ(χΔV + h∇h·∇V)(x_i)`.
The one-body second-order term is an explicit output (no Hessian bound on `V` is assumed);
`GainDriftHessStep` is the corollary under `D²V ≤ Λ`.

**Copy provenance.** `gainDriftStep` is a copy-adaptation of `WholeRmesoDrift.drift_of_steps`
(`WholeRmesoDrift/Assembly.lean`, sha256
`42f4c253fcfa9c95e6401b32914f8747e38e5d5c2c283d9bb18526d0b560c024`).  Substitutions:
* `ξ := 2 + s − u`, `m := 2` ↦ `ξ`, `m` universally quantified (`t` general, so that the lemma
  also serves `t > s + 1 − α`); `one_le_Kj` ↦ `1 ≤ J^m` for any `m`;
* `RlocalWell Λ V` ↦ `V ∈ C²` and `|∇V| ≤ Λ(cc + R_x)`, `1 + ‖c‖` ↦ `cc`;
* `one_body_le` ↦ `one_body_gain` (second-order confinement term kept as the explicit output);
* `b₀ = M₃/c₁ + 1` ↦ `b₀ = 2(M₃/c₁ + 1)` (so `M₃ ≤ (b₀/2)c₁`), `pair_pointwise` ↦
  `pair_pointwise_gain` (constants `M₁, M₂, M₃` replaced by the summed constants of the two
  halves), and the kept gain added to the summed pair term;
* the proved step theorems are used directly (no `…Step` hypotheses); `final_combine`,
  `sum_pairs_le`, `inner_sum_le`, `sum_ite_combine` are reused unchanged by import.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RieszPoincare.Providers.BPDrift

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP RieszPoincare.Providers.WholeRmeso RieszPoincare.WholeTail.Kraichnan
open RieszPoincare.Providers.WholeRmesoDrift

variable {n N : ℕ}

/-- The close-pair gain `∑_{i<l, |x_i−x_l| ≤ c₀/λ} χ(x_i)|x_i − x_l|^{−t}`, `t = 2 + s − ξ`
(source L3036–L3060, L3615–L3623). -/
noncomputable def closePairGain (n : ℕ) (s ξ c₀ lam : ℝ) (j : ℕ) (c : OneParticle (n + 1))
    (X : ParticleConfig (n + 1) N) : ℝ :=
  ∑ i, ∑ l, if i < l ∧ ‖ParticlePosition X i - ParticlePosition X l‖ ≤ c₀ / lam then
    chiP j c (ParticlePosition X i) *
      ‖ParticlePosition X i - ParticlePosition X l‖ ^ (-(2 + s - ξ)) else 0

/-- The one-body second-order confinement term `∑_i a_λ(χΔV + h∇h·∇V)(x_i)`. -/
noncomputable def oneBodySecond (n : ℕ) (ξ lam : ℝ) (j : ℕ) (c : OneParticle (n + 1))
    (V : OneParticle (n + 1) → ℝ) (X : ParticleConfig (n + 1) N) : ℝ :=
  ∑ i, aLoc n ξ lam * (profH j c (ParticlePosition X i) ^ 2 *
      ∑ q, fderiv ℝ (fderiv ℝ V) (ParticlePosition X i) (EuclideanSpace.single q 1)
        (EuclideanSpace.single q 1) +
    profH j c (ParticlePosition X i) * fderiv ℝ (profH j c) (ParticlePosition X i)
      (gradient V (ParticlePosition X i)))

/-- **C1. Gain-retaining drift** (`eq:Rdrift` + `eq:Rplain-divergence` keeping half the
`eq:Rlocalpair` gain, one-body second-order term explicit). -/
def GainDriftStep : Prop :=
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
          Kj mexp j ^ (-ξ) * mr N (wholeU (n + 1) s) j * Locc (wholeU (n + 1) s) j X) +
        b₀ * side j ^ (2 - ξ) * oneBodySecond n ξ (lamJ mexp j) j c V X

lemma sum_ite_combine3 (F P G : Fin N → Fin N → ℝ) (a e : ℝ) :
    ∑ i, ∑ l, (if i < l then F i l else 0) + a * ∑ i, ∑ l, (if i < l then P i l else 0) +
        e * ∑ i, ∑ l, (if i < l then G i l else 0) =
      ∑ i, ∑ l, (if i < l then F i l + a * P i l + e * G i l else 0) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

lemma one_le_Kj' (mexp j : ℕ) : 1 ≤ Kj mexp j := by
  unfold Kj JJ
  exact one_le_pow₀ (by have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith)

/-- **C1 proved.** -/
theorem gainDriftStep : GainDriftStep := by
  intro n s b B Lam hn hs1 hs2 hb hLam ξ hξl hξ2 mexp
  have hd : 2 ≤ n + 1 := by omega
  set D : ℝ := ((n + 1 : ℕ) : ℝ) with hDdef
  have hd2 : (2 : ℝ) ≤ D := by simp only [D]; exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  set u := wholeU (n + 1) s with hudef
  have hu : u = (D + s) / 2 := rfl
  have hu0 : 0 < u := by rw [hu]; linarith
  have huD : u < D := by rw [hu]; linarith
  have hsu : s < u := by rw [hu]; linarith
  have hus1 : u < s + 1 := by rw [hu]; linarith
  have hξ0 : 0 < ξ := by linarith
  set δ := min (1 / 2 : ℝ) ((D - s) / 4) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδs : δ ≤ (D - s) / 4 := min_le_right _ _
  have hδDu : δ ≤ D - u := by rw [hu]; linarith
  have hδus : δ < u - s := by rw [hu]; linarith
  obtain ⟨c₀, c₁, hc₀, hc₀1, hc₁, hRP'⟩ := rlocalPairStep n hn s ξ hs1 hξl hξ2
  refine ⟨δ, c₀, c₁, hδ0, by linarith, hc₀, hc₀1, hc₁, ?_⟩
  intro CW hCW
  have hRP'' : ∀ (lam : ℝ) (j : ℕ) (c x y : OneParticle (n + 1)), 1 / side j ≤ lam → x ≠ y →
      ‖x - y‖ ≤ c₀ / lam → pairLoc n ξ s lam j c x y ≤
        -(c₁ * chiP j c x * ‖x - y‖ ^ (-(2 + s - ξ))) := hRP'
  obtain ⟨Cp, hCp, hPB'⟩ := pairBoundStep n hn s ξ hs0 hξ0 hξ2
  obtain ⟨Ca, hCa, haL, -⟩ := rshearStep n hn ξ hξ0 hξ2
  obtain ⟨Cpop, hCpop, hpop⟩ := ballPopulationStep (n + 1) u hu0.le
  obtain ⟨C1, hC1, hsh1⟩ := shellSumStep (n + 1) hd u hu0 huD 1 δ hδ0 (by linarith) (by norm_num)
    hδDu
  obtain ⟨C2, hC2, hsh2⟩ := shellSumStep (n + 1) hd u hu0 huD 2 δ hδ0 (by linarith) le_rfl hδDu
  obtain ⟨Cus, hCus, hshu⟩ := shellSumStep (n + 1) hd u hu0 huD (u - s) δ hδ0 hδus
    (by linarith) hδDu
  obtain ⟨Cχ, hCχ, hchi⟩ := chiSumStep (n + 1) hd u hu0 huD
  obtain ⟨Cn0, hCn0, hnb0⟩ := neighborSumStep (n + 1) u s hu0 hs0.le
  obtain ⟨Cn1, hCn1, hnb1⟩ := neighborSumStep (n + 1) u (s + 1) hu0 (by linarith)
  have he17 : 0 ≤ (17 : ℝ) ^ (D / 2) := by positivity
  set e17 := (17 : ℝ) ^ (D / 2) with he17def
  have hM3 : 0 ≤ s * CW * e17 := mul_nonneg (mul_nonneg hs0.le hCW) he17
  set M3 := s * CW * e17 with hM3def
  have hb₀ : 0 < 2 * (M3 / c₁ + 1) := by have := div_nonneg hM3 hc₁.le; linarith
  set b₀ := 2 * (M3 / c₁ + 1) with hb₀def
  have hb₀c : s * CW * (17 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) ≤ b₀ / 2 * c₁ := by
    show M3 ≤ b₀ / 2 * c₁
    have e : b₀ / 2 = M3 / c₁ + 1 := by rw [hb₀def]; ring
    rw [e, add_mul, div_mul_cancel₀ _ hc₁.ne']; linarith
  have hM1 : 0 ≤ (M3 + 2 * (b₀ / 2) * Cp) * c₀ ^ (-(s + 2)) +
      (s * 0 * e17 + 2 * (b₀ / 2) * Cp) * c₀ ^ (-(s + 2)) := by
    have := hb₀.le
    have h0 : 0 ≤ c₀ ^ (-(s + 2)) := Real.rpow_nonneg hc₀.le _
    simp only [mul_zero, zero_mul, zero_add]
    positivity
  set M1 := (M3 + 2 * (b₀ / 2) * Cp) * c₀ ^ (-(s + 2)) +
      (s * 0 * e17 + 2 * (b₀ / 2) * Cp) * c₀ ^ (-(s + 2)) with hM1def
  have hM2 : 0 ≤ 2 * (b₀ / 2) * Cp + 2 * (b₀ / 2) * Cp := by have := hb₀.le; positivity
  set M2 := 2 * (b₀ / 2) * Cp + 2 * (b₀ / 2) * Cp with hM2def
  have hM3g : 0 ≤ M3 + s * 0 * e17 := by simp only [mul_zero, zero_mul, add_zero]; exact hM3
  set M3g := M3 + s * 0 * e17 with hM3gdef
  have hγ : 0 ≤ M3g * (Cn0 + Cn1 * 2 ^ (s + 1 - u)) :=
    mul_nonneg hM3g (add_nonneg hCn0 (mul_nonneg hCn1 (by positivity)))
  set γ := M3g * (Cn0 + Cn1 * 2 ^ (s + 1 - u)) with hγdef
  have hα : 0 ≤ M1 * 2 ^ u + M2 * Cn1 :=
    add_nonneg (mul_nonneg hM1 (by positivity)) (mul_nonneg hM2 hCn1)
  set α := M1 * 2 ^ u + M2 * Cn1 with hαdef
  have hPa : 0 ≤ (Lam * CW * (C1 + C2) + b₀ * Ca * Lam * D * (2 * Cχ + C1)) * Cpop +
      b * |B| * Cpop ^ 2 * γ * Cus := by
    have := hb₀.le; have : 0 ≤ D := by linarith
    positivity
  set Pa := (Lam * CW * (C1 + C2) + b₀ * Ca * Lam * D * (2 * Cχ + C1)) * Cpop +
    b * |B| * Cpop ^ 2 * γ * Cus with hPadef
  have hPb : 0 ≤ b * Cpop ^ 2 * α * Cχ := by have := hb.le; positivity
  set Pb := b * Cpop ^ 2 * α * Cχ with hPbdef
  have hPc : 0 ≤ b₀ * Ca * (D ^ 2 + D) * Cχ * Cpop := by
    have := hb₀.le; have : 0 ≤ D := by linarith
    positivity
  set Pc := b₀ * Ca * (D ^ 2 + D) * Cχ * Cpop with hPcdef
  refine ⟨b₀, hb₀, Pa + Pb + Pc, by linarith, ?_⟩
  intro N hN β hβ0 hβB j c W hW cc hcc V hV2 hgrad X hX
  have hr := side_pos j
  have hr1 : side j ≤ 1 := side_le_one j
  have hK1 : 1 ≤ Kj mexp j := one_le_Kj' mexp j
  have hK0 : 0 < Kj mexp j := by linarith
  have hlam : 0 < lamJ mexp j := by unfold lamJ; positivity
  have hlam_def : Kj mexp j / side j = lamJ mexp j := rfl
  have hL : 1 ≤ Locc u j X := one_le_Locc u j X
  have hA : 1 ≤ Cpop * Locc u j X := one_le_mul_of_one_le_of_one_le hCpop hL
  have hP : PopBound (Cpop * Locc u j X) (side j) u X := hpop N j X
  have hN0 : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hB0 : 0 ≤ B := hβ0.trans hβB
  have hcoup : s * b * β = 0 ∨ X ∉ CollisionSet (n + 1) N := by
    rcases hX with h0 | h0
    · left; rw [h0]; ring
    · right; exact h0
  have hVd : Differentiable ℝ V := hV2.differentiable (by norm_num)
  obtain ⟨hD2, hDiv⟩ := fieldIdentitiesStep n N hn ξ hξ0 hξ2 (lamJ mexp j) hlam j c V hV2 s
    (s * b * β) hs0 X hcoup
  rw [hD2, hDiv, dD_energy_first hVd s (s * b * β) W hcoup]
  unfold oneBodySecond closePairGain
  simp only [ite_and]
  -- abstract the per-particle and per-pair quantities
  obtain ⟨w1, hw1⟩ : ∃ w : Fin N → ℝ, ∀ i,
      fderiv ℝ V (ParticlePosition X i) (W (ParticlePosition X i)) = w i := ⟨_, fun _ => rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ w : Fin N → ℝ, ∀ i,
      aLoc n ξ (lamJ mexp j) * (profH j c (ParticlePosition X i) ^ 2 *
        ∑ q, fderiv ℝ (fderiv ℝ V) (ParticlePosition X i) (EuclideanSpace.single q 1)
          (EuclideanSpace.single q 1) +
        profH j c (ParticlePosition X i) * fderiv ℝ (profH j c) (ParticlePosition X i)
          (gradient V (ParticlePosition X i))) = w i := ⟨_, fun _ => rfl⟩
  obtain ⟨w3, hw3⟩ : ∃ w : Fin N → ℝ, ∀ i,
      aLoc n ξ (lamJ mexp j) * profH j c (ParticlePosition X i) *
        ∑ q, fderiv ℝ (fderiv ℝ (profH j c)) (ParticlePosition X i) (EuclideanSpace.single q 1)
          (EuclideanSpace.single q 1) = w i := ⟨_, fun _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Fin N → Fin N → ℝ, ∀ i l,
      fderiv ℝ (fun y : OneParticle (n + 1) => ‖y‖ ^ (-s))
        (ParticlePosition X i - ParticlePosition X l)
        (W (ParticlePosition X i) - W (ParticlePosition X l)) = F i l := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Pl, hPl⟩ : ∃ F : Fin N → Fin N → ℝ, ∀ i l,
      pairLoc n ξ s (lamJ mexp j) j c (ParticlePosition X i) (ParticlePosition X l) = F i l :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨Gn, hGn⟩ : ∃ G : Fin N → Fin N → ℝ, ∀ i l,
      (if ‖ParticlePosition X i - ParticlePosition X l‖ ≤ c₀ / lamJ mexp j then
        chiP j c (ParticlePosition X i) *
          ‖ParticlePosition X i - ParticlePosition X l‖ ^ (-(2 + s - ξ)) else 0) = G i l :=
    ⟨_, fun _ _ => rfl⟩
  simp only [hw1, hw2, hw3, hF, hPl, hGn]
  clear hD2 hDiv
  obtain ⟨ha0, ha1⟩ := haL (lamJ mexp j) hlam
  -- shell sums
  have hSχ := hchi N j (Cpop * Locc u j X) c X hA hP
  have hSR1 := hsh1 N j (Cpop * Locc u j X) c X hA hP
  have hSR2 := hsh2 N j (Cpop * Locc u j X) c X hA hP
  have hSRu := hshu N j (Cpop * Locc u j X) c X hA hP
  simp only [Real.rpow_one, Real.rpow_two] at hSR1 hSR2
  -- one-body part (first-order and divergence terms)
  set cb := b₀ * side j ^ (2 - ξ) with hcb
  have hcb0 : 0 ≤ cb := by have := hb₀.le; positivity
  have hone : ∀ i, w1 i - cb * w3 i ≤
      Lam * CW * cc * (chiP j c (ParticlePosition X i) * RX j c (ParticlePosition X i)) +
        Lam * CW * cc * (chiP j c (ParticlePosition X i) *
          RX j c (ParticlePosition X i) ^ 2) +
        b₀ * Ca * (D ^ 2 + D) * Kj mexp j ^ (-ξ) * chiP j c (ParticlePosition X i) := by
    intro i
    have h := one_body_gain hLam hb₀.le hK1 hcc hW hgrad ha0 ha1 (ParticlePosition X i)
    rw [hw1, hw3] at h
    exact h
  have hone_sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hone i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hone_sum
  -- pair part
  have hκ : s * b * β / N / s * N = b * β := by field_simp
  have hκ0 : 0 ≤ s * b * β / N / s := by positivity
  set κ := s * b * β / N / s with hκdef
  set A := Cpop * Locc u j X with hAdef
  have hcomb := sum_ite_combine3 F Pl Gn cb (cb * (c₁ / 2))
  have hpairs : κ * ∑ i, ∑ l, (if i < l then F i l + cb * Pl i l + cb * (c₁ / 2) * Gn i l
        else 0) ≤
      κ * ∑ i, A * N * ((M1 * Kj mexp j ^ (s + 2) * 2 ^ u + M2 * Cn1) * side j ^ (u - s) *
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
      have hsym := sum_pairs_le (N := N) (fun i l => F i l + cb * Pl i l + cb * (c₁ / 2) * Gn i l)
        (fun i l => Fo M1 M2 M3g (Kj mexp j) s j c (ParticlePosition X i) (ParticlePosition X l))
        fun i l hil => by
          have hne : ParticlePosition X i ≠ ParticlePosition X l := fun h0 => hXc ⟨i, l, hil, h0⟩
          have h := pair_pointwise_gain hs0 hξ0 hξ2 hc₀ hc₀1 hc₁ hCp hb₀ hK1 hRP'' hPB' hb₀c hW
            hne
          rw [hF, hlam_def, hPl, ← hcb] at h
          have eG : cb * (c₁ / 2) * Gn i l =
              (if ‖ParticlePosition X i - ParticlePosition X l‖ ≤ c₀ / lamJ mexp j then
                cb * (c₁ / 2) * (chiP j c (ParticlePosition X i) *
                  ‖ParticlePosition X i - ParticlePosition X l‖ ^ (-(2 + s - ξ))) else 0) := by
            rw [← hGn]; split_ifs <;> ring
          show F i l + cb * Pl i l + cb * (c₁ / 2) * Gn i l ≤ _
          rw [eG]
          exact h
      refine hsym.trans (Finset.sum_le_sum fun i _ => ?_)
      exact inner_sum_le (n := n) hs0 hsu hus1 hA hCn0 hCn1 hM1 hM2 hM3g hK0.le hP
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
  have hpair2 : κ * ∑ i, A * N * ((M1 * Kj mexp j ^ (s + 2) * 2 ^ u + M2 * Cn1) *
        side j ^ (u - s) * chiP j c (ParticlePosition X i) +
        γ * (chiP j c (ParticlePosition X i) * RX j c (ParticlePosition X i) ^ (u - s))) =
      b * β * A * ((M1 * Kj mexp j ^ (s + 2) * 2 ^ u + M2 * Cn1) * side j ^ (u - s) * Sχ +
        γ * SRu) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hκ]
    ring
  have hLHS : (∑ i, w1 i + κ * ∑ i, ∑ l, (if i < l then F i l else 0)) +
      cb * ((∑ i, w2 i + κ * ∑ i, ∑ l, (if i < l then Pl i l else 0)) - ∑ i, w3 i) +
      κ * (cb * (c₁ / 2) * ∑ i, ∑ l, (if i < l then Gn i l else 0)) =
      ((∑ i, w1 i - cb * ∑ i, w3 i) +
        κ * ∑ i, ∑ l, (if i < l then F i l + cb * Pl i l + cb * (c₁ / 2) * Gn i l else 0)) +
        cb * ∑ i, w2 i := by
    rw [← hcomb]; ring
  rw [hLHS]
  refine (add_le_add_iff_right (cb * ∑ i, w2 i)).2 ?_
  have hα1 : M1 * Kj mexp j ^ (s + 2) * 2 ^ u + M2 * Cn1 ≤ α * Kj mexp j ^ (s + 2) := by
    have hKs : 1 ≤ Kj mexp j ^ (s + 2) := Real.one_le_rpow hK1 (by linarith)
    have : M2 * Cn1 ≤ M2 * Cn1 * Kj mexp j ^ (s + 2) :=
      le_mul_of_one_le_right (mul_nonneg hM2 hCn1) hKs
    have e : α * Kj mexp j ^ (s + 2) =
        M1 * Kj mexp j ^ (s + 2) * 2 ^ u + M2 * Cn1 * Kj mexp j ^ (s + 2) := by rw [hαdef]; ring
    linarith only [this, e]
  have hPB0 := hpairs.trans (le_of_eq hpair2)
  have hfin := final_combine (D := D) (Kξ := Kj mexp j ^ (-ξ)) (hLam := hLam) (hCW := hCW) (hCa := hCa) (hb₀ := hb₀.le)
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
  refine le_trans ?_ hfin
  have hc0 : 0 ≤ b₀ * Ca * Lam * D * cc * side j :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb₀.le hCa) hLam)
      (by linarith only [hd2])) (by linarith only [hcc])) hr.le
  have hx1 : 0 ≤ b₀ * Ca * Lam * D * cc * side j * 2 * Sχ :=
    mul_nonneg (mul_nonneg hc0 zero_le_two) hSχ0
  have hx2 : 0 ≤ b₀ * Ca * Lam * D * cc * side j * SR1 := mul_nonneg hc0 hSR10
  linarith only [hone_sum, hx1, hx2]

end RieszPoincare.Providers.BPDrift
