module

public import RieszPoincare.Providers.PeriodicBulk.Assembly6.Main
public import RieszPoincare.Providers.PeriodicBulkFull.Centered

@[expose] public section

/- T-G3 (PeriodicBulkFull): script copy of `RieszPoincare/Providers/PeriodicBulk/Assembly6/Main.lean`
(sha256 afb1fce7daacf597a3a2de5770da6d31a7e3b3b7c83ca6fe5c7fb74892fc702f) with `(d : ℝ) - 2 < s` replaced by `0 < s` (1 binders),
every declaration not depending on that hypothesis removed (it is imported unchanged from the
original module), and the retained declarations renamed with suffix `Full`.
Removed (imported from the original): setIntegral_centered_le_variance.
In this copy the range bullet of the original module doc below is superseded: `PeriodicBulkStmtFull`
carries the source range `0 < s < u < d` (L4336); the only change from `PeriodicBulkStmt` is the
binder `(_hs : (d : ℝ) - 2 < s)` ↦ `(_hs : 0 < s)`. -/
/-
**`prop:periodic-bulk`** (App. A, statement L4336–L4352, proof L4355–L4876), smooth-core form
(author ruling: the smooth-core form only; the closure clause of L4351–L4352 is not stated).

INTERNAL PROVIDER STATEMENT (graph node `prop:periodic-bulk`; no frozen anchor). Encoding:

* the periodic Riesz law `P = CanonicalLaw (RieszKernel d s κ 0) q β` (`eq:law`; the Tablet
  `PairEnergy` carries `N⁻¹`, so the pair coefficient is `a = β/N`); `κ > 0` is the kernel
  normalization;
* the dyadic grid down to `h_N = 2^{-J}` with `N^{-1/s} ≤ h_N < 2 N^{-1/s}` (L4339), quantified
  over every such `J` (there is exactly one);
* occupation limits `k(r) = max{M, ⌈K N r^u⌉}` on every retained cube (`torusCap`, L4340), and
  `𝒢_N = {X | torusAdm d J K M N u N X}` (L4341);
* `q` a probability density (`Measurable q`, `∫ q = 1`) with `q₋ ≤ q ≤ q₊` almost everywhere
  (L4337–L4338);
* "for all sufficiently large fixed `K, M`" (L4341–L4342) is `∃ K₀ M₀, ∀ K ≥ K₀, ∀ M ≥ M₀`, after
  the data `d, s, u, κ, B, q₋, q₊`;
* `P(𝒢_N^c) = o(1)` uniformly in `q, β` (L4342–L4344) is the `ε–N₀` form with `N₀` chosen before
  `J, β, q`;
* `E_P[f | 𝒢_N] = (∫_{𝒢_N} f dP) / P(𝒢_N)`, and the constant `C_{K,M}` is chosen before `N, J, β,
  q, f` (uniform in `N`, `β ∈ [0, B]` and `q`);
* the fixed-`N` assertion (L4349–L4351): for each `N` a constant `C_N` chosen before `β, q, f`
  (it depends only on `N, d, s, κ, q₋, q₊, B`);

  subrange `d - 2 < s`), and `s < u < d` (L4336).
-/
set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly6

open MeasureTheory Finset ProbabilityTheory Filter Topology
open scoped ENNReal

/-- **`prop:periodic-bulk`** (source L4336–L4352), smooth-core form. -/
def PeriodicBulkStmtFull : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s u κ B ql qh : ℝ) (_hs : 0 < s) (_hsd : s < (d : ℝ))
    (_hsu : s < u) (_hud : u < (d : ℝ)) (_hκ : 0 < κ) (_hql : 0 < ql),
    (∃ K₀ : ℝ, ∃ M₀ : ℕ, ∀ K : ℝ, K₀ ≤ K → ∀ M : ℕ, M₀ ≤ M →
      -- `P(𝒢_N^c) = o(1)`, uniformly in `β ∈ [0, B]` and `q`
      (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ J : ℕ,
        (N : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ J)⁻¹ → ((2 : ℝ) ^ J)⁻¹ < 2 * (N : ℝ) ^ (-(1 / s)) →
        ∀ β : ℝ, 0 ≤ β → β ≤ B →
        ∀ q : UnitAddTorus (Fin d) → ℝ, Measurable q →
          (∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))), ql ≤ q x ∧ q x ≤ qh) →
          ∫ x, q x = 1 →
          (CanonicalLaw (N := N) (RieszKernel d s κ 0) q β).real
            {X | ¬ torusAdm d J K M N u N X} ≤ ε) ∧
      -- the centered inequality on `𝒢_N`, with `C_{K,M}` uniform in `N`, `β` and `q`
      ∃ C : ℝ, 0 ≤ C ∧ ∀ N J : ℕ,
        (N : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ J)⁻¹ → ((2 : ℝ) ^ J)⁻¹ < 2 * (N : ℝ) ^ (-(1 / s)) →
        ∀ β : ℝ, 0 ≤ β → β ≤ B →
        ∀ q : UnitAddTorus (Fin d) → ℝ, Measurable q →
          (∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))), ql ≤ q x ∧ q x ≤ qh) →
          ∫ x, q x = 1 →
          ∀ f ∈ SmoothCore d N,
            ∫ X in {X : Configuration d N | torusAdm d J K M N u N X},
                (f X - (∫ Y in {X : Configuration d N | torusAdm d J K M N u N X},
                    f Y ∂(CanonicalLaw (RieszKernel d s κ 0) q β)) /
                  (CanonicalLaw (RieszKernel d s κ 0) q β).real
                    {X : Configuration d N | torusAdm d J K M N u N X}) ^ 2
                ∂(CanonicalLaw (RieszKernel d s κ 0) q β) ≤
              C * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂(CanonicalLaw (RieszKernel d s κ 0) q β)) ∧
    -- the fixed-`N` inequality for the full variance
    (∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ q : UnitAddTorus (Fin d) → ℝ, Measurable q →
        (∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))), ql ≤ q x ∧ q x ≤ qh) →
        ∫ x, q x = 1 →
        ∀ f ∈ SmoothCore d N,
          variance f (CanonicalLaw (N := N) (RieszKernel d s κ 0) q β) ≤
            C * ∫ X, ‖CoordinateGradient f X‖ ^ 2
              ∂(CanonicalLaw (N := N) (RieszKernel d s κ 0) q β))

/-- **`prop:periodic-bulk`** (App. A, L4336–L4876), smooth-core form. -/
theorem periodic_bulk_full : PeriodicBulkStmtFull := by
  intro d hd s u κ B ql qh hs hsd hsu hud hκ hql
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hu : 0 < u := hs0.trans hsu
  set g := RieszKernel d s κ 0 with hgdef
  set B' := max B 0 with hB'def
  have hB' : 0 ≤ B' := le_max_right _ _
  set Q := max qh 0 with hQdef
  have hQ : 0 ≤ Q := le_max_right _ _
  obtain ⟨c₀, hc₀, hgl, hconv⟩ := Assembly4.riesz_conv_le hd hs0.le hsd hκ
  obtain ⟨cL, -, hL⟩ := RieszL1Foundation d hd s κ hs0.le hsd hκ
  obtain ⟨hgm, hgi, -, hg, -, -⟩ := hL 0 le_rfl
  have hc₀' : ∀ x, 0 ≤ g x + c₀ := fun x => by linarith [hgl x]
  set Γ := torusΓ d s κ c₀ Q with hΓdef
  set e := Real.exp (-(B' * Γ)) with hedef
  have he : 0 < e := Real.exp_pos _
  --
  have hclamp : ∀ q : UnitAddTorus (Fin d) → ℝ, Measurable q →
      (∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))), ql ≤ q x ∧ q x ≤ qh) →
      ∫ x, q x = 1 →
      ql ≤ qh ∧ Measurable (Assembly.clampQ ql qh q) ∧
        (∀ x, ql ≤ Assembly.clampQ ql qh q x ∧ Assembly.clampQ ql qh q x ≤ qh) ∧
        (∀ x, 0 ≤ Assembly.clampQ ql qh q x) ∧ (∀ x, Assembly.clampQ ql qh q x ≤ Q) ∧
        ∫ x, Assembly.clampQ ql qh q x = 1 ∧
        ∀ (N : ℕ) (β : ℝ), CanonicalLaw (N := N) g q β =
          CanonicalLaw (N := N) g (Assembly.clampQ ql qh q) β := by
    intro q hqm hq hq1
    obtain ⟨x, hx⟩ := hq.exists
    have hlh : ql ≤ qh := hx.1.trans hx.2
    have hae := Assembly.clampQ_ae_eq hq
    refine ⟨hlh, Assembly.measurable_clampQ ql qh hqm,
      fun x => ⟨Assembly.clampQ_ge ql qh q x, Assembly.clampQ_le hlh q x⟩,
      fun x => hql.le.trans (Assembly.clampQ_ge ql qh q x),
      fun x => (Assembly.clampQ_le hlh q x).trans (le_max_left _ _), ?_,
      fun N β => Assembly.canonicalLaw_congr_ae g hae.symm β⟩
    rw [integral_congr_ae hae, hq1]
  -- the `K` thresholds
  have hKev := (torus_replacement_K_eventuallyFull d hd s κ hs hsd hκ c₀ hc₀' u hu hud Q B' e he).and
    ((eventually_gt_atTop (0 : ℝ)).and (eventually_ge_atTop
      (2 * Real.exp 1 * (Q * Real.exp (B' * c₀) * Real.exp (B' * (Q * c₀))))))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hKev
  have hdu : 0 < (d : ℝ) - u := by linarith
  refine ⟨⟨K₀, max 2 ⌈((d : ℝ) + u / 2) / ((d : ℝ) - u)⌉₊, fun K hK M hM => ?_⟩, ?_⟩
  · obtain ⟨⟨hK1, hK2, hK3⟩, hKpos, hKD⟩ := hK₀ K hK
    have hM2 : 2 ≤ M := (le_max_left _ _).trans hM
    have hMγ : (d : ℝ) + u / 2 < ((d : ℝ) - u) * (M + 1) := by
      have h1 : ((d : ℝ) + u / 2) / ((d : ℝ) - u) ≤ M :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hM)
      rw [div_le_iff₀ hdu] at h1
      nlinarith
    refine ⟨fun ε hε => ?_, ?_⟩
    · -- `P(𝒢_N^c) = o(1)` (`#occupation-tail`)
      set D := 1 - (2 : ℝ) ^ (-(((d : ℝ) - u) * (M + 1) - d - u / 2)) with hDdef
      have hlim : Tendsto (fun N : ℕ => (K * N) ^ (-(1 / 2 : ℝ)) / D) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ => K * (N : ℝ)) atTop atTop :=
          Tendsto.const_mul_atTop hKpos tendsto_natCast_atTop_atTop
        have h2 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h1
        simpa using h2.div_const D
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hlim.eventually (ge_mem_nhds hε)).and
        (eventually_gt_atTop 0))
      refine ⟨N₀, fun N hN J _ _ β hβ hβB q hqm hq hq1 => ?_⟩
      obtain ⟨-, hq'm, -, hq'0, hq'Q, hq'1, hP⟩ := hclamp q hqm hq hq1
      rw [hP N β]
      have htail := Assembly2.occupation_tail_rate g (Assembly.clampQ ql qh q) hgm hg hgi c₀ hc₀
        hgl hq'm hq'0 Q hq'Q hq'1 (Q * c₀) (hconv _ Q hq'm fun x => ⟨hq'0 x, hq'Q x⟩) B' β hβ
        (hβB.trans (le_max_left _ _)) hud hKpos hKD hMγ (hN₀ N hN).2 J
      rw [measureReal_def]
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top htail).trans ?_
      rw [ENNReal.toReal_ofReal']
      exact max_le (hN₀ N hN).1 hε.le
    · -- the centered inequality
      obtain ⟨Cloc, hCloc, hloc⟩ := Assembly5.local_block_gradient_lintegral hd hs0 hsd hκ hsu
        hKpos.le M B' ql Q hql
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
        (torus_replacement_N_eventuallyFull d hd s κ hs hsd hκ c₀ hc₀' Q B' Γ e hQ hB' he)
      choose CF hCF0 hCF using fun N : ℕ => Assembly.periodic_bulk_fixedN hd hs0 hsd hκ N B' ql Q hql
      have hS0 : 0 ≤ ∑ N ∈ range N₁, CF N := sum_nonneg fun N _ => hCF0 N
      refine ⟨8 / e * Cloc + ∑ N ∈ range N₁, CF N,
        add_nonneg (mul_nonneg (div_nonneg (by norm_num) he.le) hCloc) hS0,
        fun N J hJ hJ' β hβ hβB q hqm hq hq1 f hf => ?_⟩
      obtain ⟨hlh, hq'm, hq'b, hq'0, hq'Q, hq'1, hP⟩ := hclamp q hqm hq hq1
      rw [hP N β]
      set q' := Assembly.clampQ ql qh q
      have hβB' : β ≤ B' := hβB.trans (le_max_left _ _)
      have hE : 0 ≤ ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂(CanonicalLaw (N := N) g q' β) :=
        integral_nonneg fun X => sq_nonneg _
      by_cases hNN : N < N₁
      · -- bounded `N`: the fixed-`N` inequality
        have := Misc.canonicalLaw_isProbability (N := N) hd hs0.le hsd hκ hβ q' hq'0
          (by rw [hq'1]; exact one_pos)
        obtain ⟨-, hfm, ⟨Cf, hCf⟩, -, -⟩ := Assembly.smoothCore_lift hf
        refine (setIntegral_centered_le_variance _ _ hfm hCf).trans ?_
        refine (hCF N β hβ hβB' q' hq'm (ae_of_all _ fun x => ⟨(hq'b x).1, hq'Q x⟩) f hf).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ hE
        have := single_le_sum (fun N _ => hCF0 N) (mem_range.2 hNN)
        have h8 : 0 ≤ 8 / e * Cloc := mul_nonneg (div_nonneg (by norm_num) he.le) hCloc
        linarith
      · -- large `N`: the replacement gap and `#replacement-to-gradient`
        have hNpos : N ≠ 0 := by
          rintro rfl
          rw [Nat.cast_zero, Real.zero_rpow (by
            have : 0 < 1 / s := by positivity
            linarith)] at hJ'
          linarith [show (0 : ℝ) < ((2 : ℝ) ^ J)⁻¹ by positivity]
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hNpos
        obtain ⟨hN1, hNR⟩ := hN₁ (n + 1) (not_lt.1 hNN)
        obtain ⟨⟨hK1, hK2, hK3⟩, hKpos, -⟩ := hK₀ K hK
        have hc := centered_of_gapFull hd hs hsd hκ hc₀ hgl hq'm hq'0 hq'Q hq'1 hβ hβB' hM2 hKpos hu
          hud hK1 hK2 hK3 hN1 hNR hf hCloc
          (hloc n J hJ hJ' β hβ hβB' q' hq'm (fun x => ⟨(hq'b x).1, hq'Q x⟩) hq'1 f hf)
        refine hc.trans (mul_le_mul_of_nonneg_right ?_ hE)
        linarith
  · -- the fixed-`N` assertion
    intro N
    obtain ⟨C, hC, h⟩ := Assembly.periodic_bulk_fixedN hd hs0 hsd hκ N B ql qh hql
    exact ⟨C, hC, fun β hβ hβB q hqm hq _ f hf => h β hβ hβB q hqm hq f hf⟩

end RieszPoincare.Providers.PeriodicBulk.Assembly6
