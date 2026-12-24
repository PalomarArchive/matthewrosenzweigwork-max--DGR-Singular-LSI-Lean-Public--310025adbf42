module

public import RieszPoincare.Providers.SmoothCase.MidPoint.Steps

@[expose] public section

set_option autoImplicit false

/-!
# Assembly of `eq:middlepoint` from its steps (source L1080–L1247)

`middlepoint_of_steps : RewriteStep → CloseStep → BandStep → FarStep → OneBodyStep →
  BackgroundIBPStep → FrequencyLimitStmt → MiddlepointStmt`.

Route (as in the source): rewrite the bracket as one-body plus pair terms (`RewriteStep`); keep
the close pairs (`ρ ≤ c₁r/K`) above the reserved gain (`CloseStep`); bound the band and far
pairs in absolute value (`BandStep`, `FarStep`); bound the remaining one-body terms
(`OneBodyStep`) pointwise; integrate (`∫ f² = 1`); and add the `b₂, b₃` integration by parts
together with the reserved gain (`BackgroundIBPStep`).  Collisions are `P`-null
(`canonicalLaw_collisionSet`).  Integrability of the middlepoint integrand comes from the
audited torus `eq:first` (`torus_ibp_first`) and the integrability half of
`FrequencyLimitStmt`.
-/

open MeasureTheory Finset Real Filter
open scoped ContDiff

namespace RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
open RieszPoincare.Providers.SmoothCase.MiddleCore
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusIBP RieszPoincareDraft

variable {d : ℕ}

lemma torusProj_torusRep (x : UnitAddTorus (Fin d)) : torusProj d (torusRep d x) = x := by
  funext j
  simp only [torusProj, torusRep]
  exact AddCircle.coe_equivIco

lemma inRange_mono {s a B L κ α η r₀ r₁ : ℝ} {N : ℕ} {β : ℝ}
    {b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ} {c₀ : ℝ} {f : Configuration d N → ℝ} {j : ℕ}
    (h : InRange d s a B L κ α η r₀ N β b b₁ b₂ b₃ c₀ f j) (hr : r₀ ≤ r₁) :
    InRange d s a B L κ α η r₁ N β b b₁ b₂ b₃ c₀ f j := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9.trans hr⟩

/-- One pair: close pairs are above `c_g g`; otherwise the pair is bounded below by minus its
band or far absolute value. -/
lemma pair_split {P g cg lo hi ρ : ℝ} (hclose : ρ ≤ lo → cg * g ≤ P) :
    -((if lo < ρ then (if ρ ≤ hi then |P| else 0) else 0) + (if hi < ρ then |P| else 0)) ≤
      P - cg * (if ρ ≤ lo then g else 0) := by
  by_cases h1 : ρ ≤ lo
  · have hP := hclose h1
    rw [if_pos h1]
    have a1 : 0 ≤ (if lo < ρ then (if ρ ≤ hi then |P| else 0) else 0) := by
      split_ifs <;> simp
    have a2 : 0 ≤ (if hi < ρ then |P| else 0) := by split_ifs <;> simp
    linarith
  · rw [if_neg h1, if_pos (lt_of_not_ge h1)]
    by_cases h2 : ρ ≤ hi
    · rw [if_pos h2, if_neg (not_lt.2 h2)]; linarith [neg_abs_le P]
    · rw [if_neg h2, if_pos (lt_of_not_ge h2)]; linarith [neg_abs_le P]

/-- Summed over pairs: `∑_{i<k} P - c_g ∑_{close} g ≥ -(band + far)`. -/
lemma pair_sum_lower {N : ℕ} (X : Configuration d N) (j mexp : ℕ) (c₁ cg : ℝ)
    (Pf g : Fin N → Fin N → ℝ)
    (hclose : ∀ i k, i < k →
      pairRho X i k ≤ c₁ * ((2 : ℝ) ^ j)⁻¹ / (1 + (j : ℝ)) ^ mexp → cg * g i k ≤ Pf i k) :
    -(bandAbs j mexp c₁ X Pf + farAbs j c₁ X Pf) ≤
      (∑ i, ∑ k, if i < k then Pf i k else 0) -
        cg * ∑ i, ∑ k, if i < k then
          (if pairRho X i k ≤ c₁ * ((2 : ℝ) ^ j)⁻¹ / (1 + (j : ℝ)) ^ mexp then g i k else 0)
          else 0 := by
  have hpair : ∀ i k : Fin N,
      -((if i < k then
          (if c₁ * ((2 : ℝ) ^ j)⁻¹ / (1 + (j : ℝ)) ^ mexp < pairRho X i k then
            (if pairRho X i k ≤ c₁ * ((2 : ℝ) ^ j)⁻¹ then |Pf i k| else 0) else 0) else 0) +
        (if i < k then
          (if c₁ * ((2 : ℝ) ^ j)⁻¹ < pairRho X i k then |Pf i k| else 0) else 0)) ≤
      (if i < k then Pf i k else 0) -
        cg * (if i < k then
          (if pairRho X i k ≤ c₁ * ((2 : ℝ) ^ j)⁻¹ / (1 + (j : ℝ)) ^ mexp then g i k else 0)
          else 0) := by
    intro i k
    by_cases hik : i < k
    · simp only [if_pos hik]
      exact pair_split (hclose i k hik)
    · simp [if_neg hik]
  calc -(bandAbs j mexp c₁ X Pf + farAbs j c₁ X Pf)
      = ∑ i, ∑ k, -((if i < k then
          (if c₁ * ((2 : ℝ) ^ j)⁻¹ / (1 + (j : ℝ)) ^ mexp < pairRho X i k then
            (if pairRho X i k ≤ c₁ * ((2 : ℝ) ^ j)⁻¹ then |Pf i k| else 0) else 0) else 0) +
        (if i < k then
          (if c₁ * ((2 : ℝ) ^ j)⁻¹ < pairRho X i k then |Pf i k| else 0) else 0)) := by
        simp only [bandAbs, farAbs, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    _ ≤ ∑ i, ∑ k, ((if i < k then Pf i k else 0) -
        cg * (if i < k then
          (if pairRho X i k ≤ c₁ * ((2 : ℝ) ^ j)⁻¹ / (1 + (j : ℝ)) ^ mexp then g i k else 0)
          else 0)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hpair i k
    _ = _ := by simp only [Finset.sum_sub_distrib, Finset.mul_sum]

/-- The pointwise algebra of one cube: rewrite, subtract the integrated-by-parts terms and the
reserved gain, and use the pair bound. -/
lemma core_alg {N : ℕ} (F1 S1 S2 S3 D : Fin N → ℝ) (M β Ninv SP SG band far cg : ℝ)
    (hβN : 0 ≤ β * Ninv)
    (hM : M = ∑ i, (F1 i + S1 i + S2 i + S3 i + D i) + β * (Ninv * SP))
    (hkey : -(band + far) ≤ SP - cg * SG) :
    ∑ i, (F1 i + S1 i + D i) - β * (Ninv * (band + far)) ≤
      M - ∑ i, (S2 i + S3 i) - cg * (β * (Ninv * SG)) := by
  have hs : ∑ i, (F1 i + S1 i + S2 i + S3 i + D i) =
      ∑ i, (F1 i + S1 i + D i) + ∑ i, (S2 i + S3 i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h1 := mul_le_mul_of_nonneg_left hkey hβN
  have e1 : β * Ninv * (SP - cg * SG) = β * (Ninv * SP) - cg * (β * (Ninv * SG)) := by ring
  have e2 : β * Ninv * -(band + far) = -(β * (Ninv * (band + far))) := by ring
  linarith

/-- The middlepoint bracket of the cube `κ'`. -/
noncomputable def Mbr (d j : ℕ) (κ' : Fin d → ℤ) (s a t : ℝ) (mexp : ℕ) (a₀ : ℝ) (N : ℕ)
    (β : ℝ) (b : UnitAddTorus (Fin d) → ℝ) (V : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Configuration d N) : ℝ :=
  -commonDeriv V (Upot d s a N β b) X -
    a₀ * (((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t)) *
      famSecond (locField d j (cellCenter d j κ') (2 + s - t) (locRad mexp j))
        (Upot d s a N β b) X +
    a₀ * (((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t)) *
      famDivDer (N := N) (locField d j (cellCenter d j κ') (2 + s - t) (locRad mexp j)) X

/-- **Assembly of `eq:middlepoint`** from its source steps (and the integrability half of the
frequency limit). -/
theorem middlepoint_of_steps (hRw : RewriteStep) (hCl : CloseStep) (hBd : BandStep)
    (hFr : FarStep) (hOB : OneBodyStep) (hIBP : BackgroundIBPStep) (hFL : FrequencyLimitStmt) :
    MiddlepointStmt := by
  intro d hd s a B L κ α hs hsd ha hL η hη hηu t ht mexp hm CV hCV
  have hst : s < t := by have := ht.1; linarith
  obtain ⟨a₀, ha₀, c₁, hc₁, cg, hcg, hclose⟩ :=
    hCl d hd s a hs hsd ha t hst ht.2.1 mexp CV hCV
  obtain ⟨r₁, hr₁, C₁, hC₁, hob⟩ :=
    hOB d hd s a B L κ α hs hsd ha hL η hη hηu t ht mexp hm CV hCV a₀ ha₀
  obtain ⟨r₂, hr₂, C₂, hC₂, hband⟩ :=
    hBd d hd s a B L κ α hs hsd ha hL η hη hηu t ht mexp hm CV hCV a₀ ha₀ c₁ hc₁
  obtain ⟨r₃, hr₃, C₃, hC₃, hfar⟩ :=
    hFr d hd s a B L κ α hs hsd ha hL η hη hηu t ht mexp hm CV hCV a₀ ha₀ c₁ hc₁
  obtain ⟨r₄, hr₄, C₄, hC₄, hibp⟩ :=
    hIBP d hd s a B L κ α hs hsd ha hL η hη hηu t ht mexp hm a₀ ha₀ c₁ hc₁ cg hcg
  refine ⟨a₀, ha₀, min (min r₁ r₂) (min r₃ r₄), lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄),
    C₁ + C₂ + C₃ + C₄, by positivity, ?_⟩
  intro N β b b₁ b₂ b₃ c₀ f j hR V hV
  have hR1 := inRange_mono hR ((min_le_left _ _).trans (min_le_left _ _))
  have hR2 := inRange_mono hR ((min_le_left _ _).trans (min_le_right _ _))
  have hR3 := inRange_mono hR ((min_le_right _ _).trans (min_le_left _ _))
  have hR4 := inRange_mono hR ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨-, hβ, hβB, href, hf, hnorm, -, -, -⟩ := hR
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hBnn : 0 ≤ B := hβ.trans hβB
  have hξ0 := xi_pos_of_admT hs ht
  have hξ2 := xi_lt_two_of_admT hsd ht
  have hb := contDiff_b_of_smoothRef href
  haveI := smoothLaw_isProbability hd hs hsd ha hβ (b := b) (N := N) href.1
  obtain ⟨-, hbsum, hb1, hb2, hb3, -⟩ := href
  obtain ⟨hJint, hJbd⟩ := hibp N β b b₁ b₂ b₃ c₀ f j hR4
  -- the per-cube integrands
  let I : (Fin d → ℤ) → Configuration d N → ℝ := fun κ' X =>
    hQ d ((d + s) / 2) j κ' f X ^ 2 * Mbr d j κ' s a t mexp a₀ N β b (V κ') X
  let J : (Fin d → ℤ) → Configuration d N → ℝ := fun κ' X =>
    hQ d ((d + s) / 2) j κ' f X ^ 2 *
      (∑ i, ibpBodyAt d j κ' s t mexp a₀ b₂ b₃ (torusRep d (X i)) +
        cg * (β * closeGain d j (cellCenter d j κ') s t c₁ mexp X))
  have hJi : ∀ κ', Integrable (J κ') (smoothLaw d s a N β b) := hJint
  -- integrability of the middlepoint integrand
  have hIi : ∀ κ', Integrable (I κ') (smoothLaw d s a N β b) := by
    intro κ'
    have hhQ := hQ_mem_smoothCore ((d + s) / 2) j κ' hf
    have hI2 := (hFL d hd s a hs hsd ha (2 + s - t) hξ0 hξ2 N β hβ b hb j (cellCenter d j κ')
      (locRad mexp j) (one_le_locRad mexp j) (hQ d ((d + s) / 2) j κ' f) hhQ).1
    have hq1 : ContDiff ℝ 1 (fun z => (fun x => Real.exp (b x)) (TorusLift d z)) :=
      (Real.contDiff_exp.comp hb).of_le (by exact_mod_cast le_top)
    have hV1 : ContDiff ℝ 1 (fun z => V κ' (torusProj d z)) :=
      (hV κ').1.of_le (by exact_mod_cast le_top)
    have hh1 : ContDiff ℝ 1 (fun y => hQ d ((d + s) / 2) j κ' f (ConfigurationLift d N y)) :=
      (show ContDiff ℝ ∞ (fun y => hQ d ((d + s) / 2) j κ' f (ConfigurationLift d N y)) from
        hhQ).of_le (by exact_mod_cast le_top)
    have hsq : ContDiff ℝ 1
        (fun y => (fun X => hQ d ((d + s) / 2) j κ' f X ^ 2) (ConfigurationLift d N y)) :=
      hh1.pow 2
    obtain ⟨-, -, i3, -⟩ := torus_ibp_first (N := N) hd hs0 hsd ha hβ
      (fun x => Real.exp (b x)) hq1 (fun x => Real.exp_pos _)
      (fun X => hQ d ((d + s) / 2) j κ' f X ^ 2) hsq (commonField (V κ'))
      (contDiff_commonField_lift hV1)
    have hUeq := upot_eq d s a N β b
    have i3' : Integrable (fun X => hQ d ((d + s) / 2) j κ' f X ^ 2 *
        commonDeriv (V κ') (Upot d s a N β b) X) (smoothLaw d s a N β b) := by
      refine i3.congr (Eventually.of_forall fun X => ?_)
      simp only [commonDeriv]
      rw [hUeq]
    refine (i3'.neg.add (hI2.const_mul (a₀ * (((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t))))).congr
      (Eventually.of_forall fun X => ?_)
    simp only [I, Mbr, Pi.add_apply, Pi.neg_apply]
    ring
  -- the pointwise lower bound off collisions
  obtain ⟨e₁, he₁⟩ : ∃ x : ℝ, x = mr N ((d + s) / 2) j *
      ((((2 : ℝ) ^ j)⁻¹) ^ (((d : ℝ) - (d + s) / 2) / 2) +
        ((1 + (j : ℝ)) ^ mexp) ^ (-(2 + s - t))) := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ x : ℝ, x = mr N ((d + s) / 2) j * (B * ((1 + (j : ℝ)) ^ mexp) ^ (s + 2) *
      (((2 : ℝ) ^ j)⁻¹) ^ ((d + s) / 2 - s)) := ⟨_, rfl⟩
  obtain ⟨e₃, he₃⟩ : ∃ x : ℝ, x = mr N ((d + s) / 2) j *
      (((2 : ℝ) ^ j)⁻¹) ^ (((d : ℝ) - (d + s) / 2) / 2) := ⟨_, rfl⟩
  obtain ⟨E₀, hE₀⟩ : ∃ x : ℝ, x = C₁ * e₁ + C₂ * e₂ + C₃ * e₃ := ⟨_, rfl⟩
  have hpt : ∀ X : Configuration d N, X ∉ CollisionSet d N →
      -(E₀ * f X ^ 2) ≤ ∑ κ' ∈ cellBox d j, (I κ' X - J κ' X) := by
    intro X hX
    have hβN : 0 ≤ β * (N : ℝ)⁻¹ := mul_nonneg hβ (inv_nonneg.2 (Nat.cast_nonneg N))
    have hcore : ∀ κ' : Fin d → ℤ,
        ∑ i, oneBodyAt d j κ' s t mexp a₀ (V κ') b b₁ (torusRep d (X i)) -
            β * ((N : ℝ)⁻¹ * (bandAbs j mexp c₁ X (pairAt d j κ' s a t mexp a₀ (V κ') X) +
              farAbs j c₁ X (pairAt d j κ' s a t mexp a₀ (V κ') X))) ≤
          Mbr d j κ' s a t mexp a₀ N β b (V κ') X -
            ∑ i, ibpBodyAt d j κ' s t mexp a₀ b₂ b₃ (torusRep d (X i)) -
            cg * (β * closeGain d j (cellCenter d j κ') s t c₁ mexp X) := by
      intro κ'
      have hM := hRw d hd s a hs hsd ha (2 + s - t) hξ0 hξ2 j (cellCenter d j κ')
        (locRad mexp j) (one_le_locRad mexp j) (a₀ * (((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t)))
        N β b b₁ b₂ b₃ c₀ hbsum hb1 hb2 hb3 (V κ') (hV κ').1 X hX
      have hkey := pair_sum_lower X j mexp c₁ cg (pairAt d j κ' s a t mexp a₀ (V κ') X)
        (fun i k => (((2 : ℝ) ^ j)⁻¹) ^ (t - s) * chiP d j (cellCenter d j κ') (X i) *
          pairRho X i k ^ (-t))
        (fun i k hik hle => by
          have hne : X i - X k ≠ 0 := sub_ne_zero.2 fun heq => hX ⟨i, k, hik, heq⟩
          have hpos : 0 < ‖shortLift d (X i - X k)‖ := norm_pos_iff.2 (shortLift_ne_zero hne)
          have h := hclose j κ' (V κ') (hV κ') (torusRep d (X i)) (shortLift d (X i - X k))
            hpos hle
          rw [torusProj_torusRep] at h
          calc cg * ((((2 : ℝ) ^ j)⁻¹) ^ (t - s) * chiP d j (cellCenter d j κ') (X i) *
                pairRho X i k ^ (-t))
              = cg * (((2 : ℝ) ^ j)⁻¹) ^ (t - s) * chiP d j (cellCenter d j κ') (X i) *
                ‖shortLift d (X i - X k)‖ ^ (-t) := by simp only [pairRho]; ring
            _ ≤ _ := h)
      exact core_alg _ _ _ _ _ _ β ((N : ℝ)⁻¹) _ _ _ _ cg hβN hM hkey
    have hsum : ∀ κ' ∈ cellBox d j, I κ' X - J κ' X =
        f X ^ 2 * (wS d ((d + s) / 2) j X κ' *
          (Mbr d j κ' s a t mexp a₀ N β b (V κ') X -
            ∑ i, ibpBodyAt d j κ' s t mexp a₀ b₂ b₃ (torusRep d (X i)) -
            cg * (β * closeGain d j (cellCenter d j κ') s t c₁ mexp X))) := by
      intro κ' _
      simp only [I, J, hQ_sq]
      ring
    rw [Finset.sum_congr rfl hsum, ← Finset.mul_sum]
    have hw : ∀ κ' ∈ cellBox d j,
        wS d ((d + s) / 2) j X κ' *
            ∑ i, oneBodyAt d j κ' s t mexp a₀ (V κ') b b₁ (torusRep d (X i)) -
          wS d ((d + s) / 2) j X κ' *
            (β * ((N : ℝ)⁻¹ * bandAbs j mexp c₁ X (pairAt d j κ' s a t mexp a₀ (V κ') X))) -
          wS d ((d + s) / 2) j X κ' *
            (β * ((N : ℝ)⁻¹ * farAbs j c₁ X (pairAt d j κ' s a t mexp a₀ (V κ') X))) ≤
        wS d ((d + s) / 2) j X κ' *
          (Mbr d j κ' s a t mexp a₀ N β b (V κ') X -
            ∑ i, ibpBodyAt d j κ' s t mexp a₀ b₂ b₃ (torusRep d (X i)) -
            cg * (β * closeGain d j (cellCenter d j κ') s t c₁ mexp X)) := by
      intro κ' _
      have h := mul_le_mul_of_nonneg_left (hcore κ') (wS_pos ((d + s) / 2) j X κ').le
      linarith
    have hsw := Finset.sum_le_sum hw
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsw
    have h1 := hob N β b b₁ b₂ b₃ c₀ f j hR1 V hV X hX
    have h2 := hband N β b b₁ b₂ b₃ c₀ f j hR2 V hV X hX
    have h3 := hfar N β b b₁ b₂ b₃ c₀ f j hR3 V hV X hX
    have hS : -E₀ ≤ ∑ κ' ∈ cellBox d j, wS d ((d + s) / 2) j X κ' *
          (Mbr d j κ' s a t mexp a₀ N β b (V κ') X -
            ∑ i, ibpBodyAt d j κ' s t mexp a₀ b₂ b₃ (torusRep d (X i)) -
            cg * (β * closeGain d j (cellCenter d j κ') s t c₁ mexp X)) := by
      rw [hE₀, he₁, he₂, he₃]; linarith
    have hf2 : 0 ≤ f X ^ 2 := sq_nonneg _
    have := mul_le_mul_of_nonneg_left hS hf2
    linarith
  -- integrate
  have hae : ∀ᵐ X ∂(smoothLaw d s a N β b), X ∉ CollisionSet d N :=
    measure_eq_zero_iff_ae_notMem.1 (canonicalLaw_collisionSet (by omega) _ _ _)
  have hf2i := integrable_sq_of_smoothCore hf (smoothLaw d s a N β b)
  have hdiffi : ∀ κ' ∈ cellBox d j, Integrable (fun X => I κ' X - J κ' X)
      (smoothLaw d s a N β b) := fun κ' _ => (hIi κ').sub (hJi κ')
  have hlow : -E₀ ≤ ∫ X, ∑ κ' ∈ cellBox d j, (I κ' X - J κ' X) ∂(smoothLaw d s a N β b) := by
    have hm : ∫ X, -(E₀ * f X ^ 2) ∂(smoothLaw d s a N β b) ≤
        ∫ X, ∑ κ' ∈ cellBox d j, (I κ' X - J κ' X) ∂(smoothLaw d s a N β b) :=
      integral_mono_ae (hf2i.const_mul E₀).neg (integrable_finsetSum _ hdiffi)
        (hae.mono fun X hX => hpt X hX)
    have e : ∫ X, -(E₀ * f X ^ 2) ∂(smoothLaw d s a N β b) = -E₀ := by
      rw [integral_neg, integral_const_mul, hnorm, mul_one]
    rw [e] at hm
    exact hm
  have hsplit : ∑ κ' ∈ cellBox d j, ∫ X, I κ' X ∂(smoothLaw d s a N β b) =
      ∫ X, ∑ κ' ∈ cellBox d j, (I κ' X - J κ' X) ∂(smoothLaw d s a N β b) +
        ∑ κ' ∈ cellBox d j, ∫ X, J κ' X ∂(smoothLaw d s a N β b) := by
    rw [integral_finsetSum _ hdiffi, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun κ' _ => ?_
    rw [integral_sub (hIi κ') (hJi κ')]
    ring
  refine le_of_le_of_eq (b := ∑ κ' ∈ cellBox d j, ∫ X, I κ' X ∂(smoothLaw d s a N β b)) ?_ rfl
  rw [hsplit]
  -- constants
  have hmr := mr_nonneg N ((d + s) / 2) j
  have hr0 : (0 : ℝ) < ((2 : ℝ) ^ j)⁻¹ := by positivity
  have hx : 0 ≤ (((2 : ℝ) ^ j)⁻¹) ^ (((d : ℝ) - (d + s) / 2) / 2) := by positivity
  have hy : 0 ≤ ((1 + (j : ℝ)) ^ mexp) ^ (-(2 + s - t)) := by positivity
  have hz : 0 ≤ B * ((1 + (j : ℝ)) ^ mexp) ^ (s + 2) * (((2 : ℝ) ^ j)⁻¹) ^ ((d + s) / 2 - s) := by
    positivity
  have herr : errMain d s B (2 + s - t) mexp N j = mr N ((d + s) / 2) j *
      ((((2 : ℝ) ^ j)⁻¹) ^ (((d : ℝ) - (d + s) / 2) / 2) +
        ((1 + (j : ℝ)) ^ mexp) ^ (-(2 + s - t)) +
        B * ((1 + (j : ℝ)) ^ mexp) ^ (s + 2) * (((2 : ℝ) ^ j)⁻¹) ^ ((d + s) / 2 - s)) := rfl
  have he1 : e₁ ≤ errMain d s B (2 + s - t) mexp N j := by
    rw [herr, he₁]; exact mul_le_mul_of_nonneg_left (by linarith) hmr
  have he2 : e₂ ≤ errMain d s B (2 + s - t) mexp N j := by
    rw [herr, he₂]; exact mul_le_mul_of_nonneg_left (by linarith) hmr
  have he3 : e₃ ≤ errMain d s B (2 + s - t) mexp N j := by
    rw [herr, he₃]; exact mul_le_mul_of_nonneg_left (by linarith) hmr
  have k1 := mul_le_mul_of_nonneg_left he1 hC₁
  have k2 := mul_le_mul_of_nonneg_left he2 hC₂
  have k3 := mul_le_mul_of_nonneg_left he3 hC₃
  set T : ℝ := (((2 : ℝ) ^ j)⁻¹) ^ 2 *
      √(mr N ((d + s) / 2) j * energy f (smoothLaw d s a N β b)) +
    ((2 : ℝ) ^ j)⁻¹ * (1 + (j : ℝ)) ^ 3 with hT
  have hT0 : 0 ≤ T := by positivity
  have hT1 : 0 ≤ (C₁ + C₂ + C₃) * T := by positivity
  set er := errMain d s B (2 + s - t) mexp N j
  have ex : (C₁ + C₂ + C₃ + C₄) * er + (C₁ + C₂ + C₃ + C₄) * T =
      C₁ * er + C₂ * er + C₃ * er + (C₄ * er + C₄ * T) + (C₁ + C₂ + C₃) * T := by ring
  have hJbd' : -(C₄ * er + C₄ * T) ≤
      ∑ κ' ∈ cellBox d j, ∫ X, J κ' X ∂(smoothLaw d s a N β b) := hJbd
  rw [ex]
  linarith

end RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint
