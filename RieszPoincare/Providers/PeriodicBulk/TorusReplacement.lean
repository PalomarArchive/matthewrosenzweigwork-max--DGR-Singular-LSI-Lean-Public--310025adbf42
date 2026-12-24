module

/-
`eq:periodic-bulk-replacement` on the torus (App. A, L4562–L4644): `abstract_replacement_gap`
applied to the torus Gibbs data `ρ = c e^{-aE} 1{adm}`, `b = gibbsB`, with every premise
discharged except the normalisation of `c` (stated as `IsProbabilityMeasure (P*)`, i.e.
`c = 1/∫ e^{-aE} 1{adm} dσ^{⊗N}`) and the explicit "`K`, then `N`, large" thresholds:

* remainder kernel `Tk = maskT` (`TorusRemainder.lean`, route deviation for G-1): `hTm`, `hT0`,
  `hT1`, `hlow` (`torus_kernel_lower`), `hup` (`torus_kernel_upper`), `hjoint0/1`
  (`jointW_maskT` + `jointW_gibbs_exch0/1`);
* `hdiag`: `torus_diagonal_uniform` with `z₀ = e^{-BΓ}/2`;
* `hmass`: forbidden insertions have `σ`-mass `≤ ∑_j (N/k_j) q₊ 2^{-jd} ≤ 1/4`
  (`forbidden_mass_le`, L4421–L4432);
* bracket: `z₀/2 - 2(Nε_a + D_a) ≥ z₀/4` under the thresholds (L4579–L4593).

Conclusion (`torus_replacement_gap`): `(z_*/8) Var_{P*} f ≤ J(f)`, `z_* = e^{-BΓ}`, i.e.
`Var_{P*} f ≤ (4/z₀) J(f)` with `z₀ = z_*/2`.
-/
public import RieszPoincare.Providers.PeriodicBulk.TorusRemainder

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Set Finset ProbabilityTheory
open scoped ENNReal InnerProductSpace

section Forbidden

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [Countable ι]
  (σ : Measure Ω) [IsFiniteMeasure σ]
  (idx : ℕ → Ω → ι) (hidx : ∀ j, Measurable (idx j)) (J : ℕ) (kcap : ℕ → ℕ)
  (hk : ∀ j, 0 < kcap j) (m : ℕ → ℝ) (hcell : ∀ j κ, σ.real (idx j ⁻¹' {κ}) ≤ m j)

omit [Countable ι] in
include hidx hk hcell in
/-- **Forbidden insertion mass** (L4421–L4432): for admissible `W` of `N` sites,
`σ{z : W + z not admissible} ≤ ∑_{j ≤ J} (N/k_j) m_j`. -/
lemma forbidden_mass_le {N : ℕ} (W : Fin N → Ω) (hW : occAdm idx J kcap N W) (w₀ : Ω) :
    σ {z | ¬ occAdm idx J kcap (N + 1) (addPt W z)} ≤
      ENNReal.ofReal (∑ j ∈ range (J + 1), (N : ℝ) / kcap j * m j) := by
  set X' : Fin (N + 1) → Ω := addPt W w₀
  have hupd : ∀ z, Function.update X' (Fin.last N) z = addPt W z := fun z => by
    simp only [X', addPt]; exact Fin.update_snoc_last _ _ _
  have hcnt : ∀ j κ, cntm idx (Fin.last N) j X' κ = cellCount idx j W κ := by
    intro j κ
    have h1 := cellCount_update idx (Fin.last N) j X' w₀ κ
    rw [hupd, cellCount_addPt] at h1
    omega
  have hY : ∀ j ≤ J, ∀ κ, cntm idx (Fin.last N) j X' κ ≤ kcap j := fun j hj κ => by
    rw [hcnt]; exact hW j hj κ
  have hsub := forbidden_subset idx J kcap hk (Fin.last N) X' hY
  simp_rw [hupd] at hsub
  set U' := ⋃ j ∈ range (J + 1), ⋃ κ ∈ satCells idx kcap (Fin.last N) j X', idx j ⁻¹' {κ}
  have hU'm : MeasurableSet U' :=
    Finset.measurableSet_biUnion _ fun j _ => Finset.measurableSet_biUnion _ fun κ _ =>
      (hidx j) (measurableSet_singleton κ)
  have hU' : σ.real U' ≤ ∑ j ∈ range (J + 1), (N : ℝ) / kcap j * m j := by
    refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hcard := card_satCells_mul_le idx kcap (Fin.last N) j X'
    have hkj : (0 : ℝ) < kcap j := by exact_mod_cast hk j
    have hm : 0 ≤ m j := measureReal_nonneg.trans (hcell j (idx j w₀))
    calc ∑ κ ∈ satCells idx kcap (Fin.last N) j X', σ.real (idx j ⁻¹' {κ})
        ≤ ∑ κ ∈ satCells idx kcap (Fin.last N) j X', m j := Finset.sum_le_sum fun κ _ => hcell j κ
      _ = (satCells idx kcap (Fin.last N) j X').card * m j := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) / kcap j * m j := by
          refine mul_le_mul_of_nonneg_right ?_ hm
          rw [le_div_iff₀ hkj]
          have : ((satCells idx kcap (Fin.last N) j X').card * kcap j : ℕ) ≤ N := by
            have := hcard; simp only [Nat.add_sub_cancel] at this; exact this
          exact_mod_cast this
  calc σ {z | ¬ occAdm idx J kcap (N + 1) (addPt W z)} ≤ σ U' := measure_mono hsub
    _ = ENNReal.ofReal (σ.real U') := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hU'

end Forbidden

lemma jointW_const_mul {Ω : Type*} {N : ℕ} (c : ℝ) (ρ : (Fin N → Ω) → ℝ)
    (b : (Fin N → Ω) × Ω → ℝ) (Tk : (Fin N → Ω) → Ω → Ω → ℝ) (p : (Fin N → Ω) × (Fin 2 → Ω)) :
    jointW (fun X => c * ρ X) b Tk p = c * jointW ρ b Tk p := by
  unfold jointW; ring

attribute [local instance] torusAdmDec

variable (d : ℕ) (hd : 2 ≤ d) (s κ : ℝ) (hs : (d : ℝ) - 2 < s) (hsd : s < d) (hκ : 0 < κ)
  (c₀ : ℝ) (hc₀ : ∀ x, 0 ≤ RieszKernel d s κ 0 x + c₀) (hc₀0 : 0 ≤ c₀)
  (q : UnitAddTorus (Fin d) → ℝ) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x) (Q : ℝ)
  (hqQ : ∀ x, q x ≤ Q)
  [IsProbabilityMeasure ((volume : Measure (UnitAddTorus (Fin d))).withDensity
    fun x => ENNReal.ofReal (q x))]
  (J : ℕ) (K : ℝ) (M N : ℕ) (hM : 2 ≤ M) (u : ℝ) (c : ℝ) (hc : 0 < c)

include hd hs hsd hκ hc₀ hc₀0 hqm hq0 hqQ hM in
/-- Helper for `torus_replacement_gap`, with `a` abstracted (`N a = β`) and the diagonal bound
(`torus_diagonal_uniform`) passed in as `hdiag`. -/
theorem torus_replacement_gap_aux (B β : ℝ) (hβ0 : 0 ≤ β) (hβB : β ≤ B) (hN : 0 < N) (hK : 0 < K)
    (hu : 0 < u) (hud : u < d)
    (hK1 : 4 * (Q / K / (1 - ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹)) ≤
      Real.exp (-(B * torusΓ d s κ c₀ Q)))
    (hK2 : 128 * Q * (2 / K) ^ ((d : ℝ) / u) ≤ Real.exp (-(B * torusΓ d s κ c₀ Q)))
    (hK3 : 64 * Q * B * torusω d s κ c₀ ((2 / K) ^ (1 / u)) ≤
      Real.exp (-(B * torusΓ d s κ c₀ Q)))
    (hN1 : 64 * B * torusΓ d s κ c₀ Q ≤ N * Real.exp (-(B * torusΓ d s κ c₀ Q)))
    (hNR : ∀ a : ℝ, 0 < a → a ≤ B / N →
      64 * Q * B * torusR d s κ c₀ a ≤ a * Real.exp (-(B * torusΓ d s κ c₀ Q)))
    (a : ℝ) (hNa : (N : ℝ) * a = β)
    (hρm : Measurable fun X : Fin N → UnitAddTorus (Fin d) =>
      c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X)
    (hbm : Measurable (gibbsB (N := N) (torusG d s κ c₀) a (torusAdm d J K M N u)))
    (hρ0 : ∀ X : Fin N → UnitAddTorus (Fin d),
      0 ≤ c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X)
    (hb1 : ∀ p : (Fin N → UnitAddTorus (Fin d)) × UnitAddTorus (Fin d),
      gibbsB (torusG d s κ c₀) a (torusAdm d J K M N u) p ≤ 1)
    (hbal : ∀ i : Fin N, ∀ p,
      (fun X => c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X) (exch i p).1 *
        gibbsB (torusG d s κ c₀) a (torusAdm d J K M N u) (exch i p) =
      (fun X => c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X) p.1 *
        gibbsB (torusG d s κ c₀) a (torusAdm d J K M N u) p)
    (hdiag : ∀ g : Lp ℝ 2 (Pstar ((volume : Measure (UnitAddTorus (Fin d))).withDensity
      fun x => ENNReal.ofReal (q x)) fun X : Fin N → UnitAddTorus (Fin d) =>
      c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X),
      Real.exp (-(B * torusΓ d s κ c₀ Q)) / 2 / 2 *
      ⟪g, Tgen ((volume : Measure (UnitAddTorus (Fin d))).withDensity
          fun x => ENNReal.ofReal (q x)) (fun X : Fin N → UnitAddTorus (Fin d) =>
          c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X)
        (gibbsB (torusG d s κ c₀) a (torusAdm d J K M N u)) hρm hbm hρ0 hb1 hbal g⟫_ℝ ≤
      ∑ i, ‖Lop ((volume : Measure (UnitAddTorus (Fin d))).withDensity
          fun x => ENNReal.ofReal (q x)) (fun X : Fin N → UnitAddTorus (Fin d) =>
          c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X)
        (gibbsB (torusG d s κ c₀) a (torusAdm d J K M N u)) hρm hbm hρ0 hb1 hbal i g‖ ^ 2)
    [IsProbabilityMeasure (Pstar ((volume : Measure (UnitAddTorus (Fin d))).withDensity
      fun x => ENNReal.ofReal (q x)) fun X : Fin N → UnitAddTorus (Fin d) =>
      c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X)]
    (f : Lp ℝ 2 (Pstar ((volume : Measure (UnitAddTorus (Fin d))).withDensity
      fun x => ENNReal.ofReal (q x)) fun X : Fin N → UnitAddTorus (Fin d) =>
      c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X)) :
    Real.exp (-(B * torusΓ d s κ c₀ Q)) / 8 *
      Var[(f : (Fin N → UnitAddTorus (Fin d)) → ℝ); Pstar ((volume : Measure
        (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x))
        fun X : Fin N → UnitAddTorus (Fin d) =>
          c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X] ≤
      ⟪f, Tgen ((volume : Measure (UnitAddTorus (Fin d))).withDensity
          fun x => ENNReal.ofReal (q x)) (fun X : Fin N → UnitAddTorus (Fin d) =>
          c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X)
        (gibbsB (torusG d s κ c₀) a (torusAdm d J K M N u)) hρm hbm hρ0 hb1 hbal f⟫_ℝ := by
  have hQ : 0 ≤ Q := (hq0 0).trans (hqQ 0)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ha_def : a = β / N := by rw [eq_div_iff hNr.ne']; linarith
  have ha : 0 ≤ a := by rw [ha_def]; exact div_nonneg hβ0 hNr.le
  have hB : 0 ≤ B := hβ0.trans hβB
  set Γ := torusΓ d s κ c₀ Q
  have hΓ : 0 ≤ Γ := torusΓ_nonneg d s κ c₀ hc₀ Q hQ
  set e := Real.exp (-(B * Γ))
  have he : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  set L₀ := (2 / K) ^ (1 / u)
  set R := torusR d s κ c₀ a
  set ω := torusω d s κ c₀ L₀
  have hR0 : 0 ≤ R := integral_nonneg fun w => (remInt_mem d s κ c₀ hc₀ a ha w).1
  have hω0 : 0 ≤ ω := setIntegral_nonneg Metric.isOpen_ball.measurableSet fun w _ => hc₀ w
  have hadm := measurableSet_occAdm (torusIdx d) (measurable_torusIdx d) J (torusCap K M N u)
  have hGs := torusG_symm d hd s κ hs hsd hκ c₀
  have hperm := occAdm_perm (torusIdx d) J (torusCap K M N u)
  have hmono := occAdm_mono (torusIdx d) J (torusCap K M N u)
  -- the threshold arithmetic
  set S := ∑ j ∈ (Finset.range (J + 1)).filter (fun j => torusCap K M N u j ≤ N + 1),
    Q * ((2 : ℝ) ^ j)⁻¹ ^ d
  have hS : S ≤ 2 * Q * (2 / K) ^ ((d : ℝ) / u) :=
    sat_geom_le d (by omega) K hK M N hN u hu Q hQ J (N + 1) (2 / K) (by
      rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hK.ne']; push_cast; linarith)
  have haΓ : a * Γ ≤ e / 64 := by
    rw [ha_def, div_mul_eq_mul_div, div_le_iff₀ hNr]
    nlinarith [mul_le_mul_of_nonneg_right hβB hΓ]
  have hNRa : (N : ℝ) * (Q * R) ≤ e / 64 := by
    rcases eq_or_lt_of_le hβ0 with h0 | hpos
    · have : a = 0 := by rw [ha_def, ← h0, zero_div]
      have hR : R = 0 := by
        simp only [R, torusR, this, zero_mul, neg_zero, Real.exp_zero, sub_self]
        simp
      rw [hR]; simp; positivity
    · have hapos : 0 < a := by rw [ha_def]; exact div_pos hpos hNr
      have haB : a ≤ B / N := by rw [ha_def]; exact div_le_div_of_nonneg_right hβB hNr.le
      have h := hNR a hapos haB
      -- `N Q R = (β/a) Q R ≤ B Q R / a ≤ e/64`
      have : (N : ℝ) * (Q * R) * (64 * a) ≤ e / 64 * (64 * a) := by
        have hQR : 0 ≤ Q * R := mul_nonneg hQ hR0
        nlinarith [mul_le_mul_of_nonneg_right hβB hQR]
      exact le_of_mul_le_mul_right this (by positivity)
  have hNω : (N : ℝ) * (Q * (a * ω)) ≤ e / 64 := by
    have : (N : ℝ) * (Q * (a * ω)) = Q * β * ω := by rw [← hNa]; ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_right hβB (mul_nonneg hQ hω0)]
  set ε := Q * (R + a * ω)
  set D := a * Γ + S
  have hbr : e / 8 ≤ e / 2 / 2 - 2 * (N * ε + D) := by
    have : (N : ℝ) * ε = N * (Q * R) + N * (Q * (a * ω)) := by simp only [ε]; ring
    simp only [D]
    nlinarith
  -- premises of the abstract gap
  have hb0 := gibbsB_nonneg (torusG d s κ c₀) a (torusAdm d J K M N u) (N := N)
  have hTm := measurable_maskT (torusG d s κ c₀) a (torusAdm d J K M N u)
    (measurable_torusG d hd s κ hs hsd hκ c₀) hadm (N := N)
  have hTmem := maskT_mem (torusG d s κ c₀) a (torusAdm d J K M N u) ha (fun x y => hc₀ (x - y))
    (N := N)
  have hlow : ∀ X : Fin N → UnitAddTorus (Fin d), ∀ F : UnitAddTorus (Fin d) → ℝ, Measurable F →
      Integrable (fun z => F z ^ 2) ((volume : Measure (UnitAddTorus (Fin d))).withDensity
        fun x => ENNReal.ofReal (q x)) →
      -ε * ∫ z, F z ^ 2 ∂((volume : Measure (UnitAddTorus (Fin d))).withDensity
        fun x => ENNReal.ofReal (q x)) ≤
        kform ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x))
          (maskT (torusG d s κ c₀) a (torusAdm d J K M N u) X) F F :=
    fun X F hFm hF2 => torus_kernel_lower d hd s κ hs hsd hκ c₀ hc₀ q hqm hq0 Q hqQ J K hK M N hM
      hN u hu a ha hc₀0 X F hFm hF2
  have hup : ∀ X : Fin N → UnitAddTorus (Fin d), ∀ F : UnitAddTorus (Fin d) → ℝ, Measurable F →
      Integrable (fun z => F z ^ 2) ((volume : Measure (UnitAddTorus (Fin d))).withDensity
        fun x => ENNReal.ofReal (q x)) →
      kform ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x))
          (maskT (torusG d s κ c₀) a (torusAdm d J K M N u) X) F F ≤
        D * ∫ z, F z ^ 2 ∂((volume : Measure (UnitAddTorus (Fin d))).withDensity
          fun x => ENNReal.ofReal (q x)) :=
    fun X F hFm hF2 => torus_kernel_upper d hd s κ hs hsd hκ c₀ hc₀ q hqm hq0 Q hqQ J K M N hM
      u a ha X F hFm hF2
  have hjoint0 : ∀ i : Fin N, ∀ p, jointW (fun X => c * gibbsRho (torusG d s κ c₀) a
      (torusAdm d J K M N u) X) (gibbsB (torusG d s κ c₀) a (torusAdm d J K M N u))
      (maskT (torusG d s κ c₀) a (torusAdm d J K M N u)) (exchV i 0 p) =
      jointW (fun X => c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X)
      (gibbsB (torusG d s κ c₀) a (torusAdm d J K M N u))
      (maskT (torusG d s κ c₀) a (torusAdm d J K M N u)) p := by
    intro i p
    rw [jointW_maskT, jointW_maskT, jointW_const_mul, jointW_const_mul,
      jointW_gibbs_exch0 (torusG d s κ c₀) hGs a (torusAdm d J K M N u) hperm hmono i p]
  have hjoint1 : ∀ j : Fin N, ∀ p, jointW (fun X => c * gibbsRho (torusG d s κ c₀) a
      (torusAdm d J K M N u) X) (gibbsB (torusG d s κ c₀) a (torusAdm d J K M N u))
      (maskT (torusG d s κ c₀) a (torusAdm d J K M N u)) (exchV j 1 p) =
      jointW (fun X => c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X)
      (gibbsB (torusG d s κ c₀) a (torusAdm d J K M N u))
      (maskT (torusG d s κ c₀) a (torusAdm d J K M N u)) p := by
    intro j p
    rw [jointW_maskT, jointW_maskT, jointW_const_mul, jointW_const_mul,
      jointW_gibbs_exch1 (torusG d s κ c₀) hGs a (torusAdm d J K M N u) hperm hmono j p]
  have hQK : 0 ≤ Q * (2 / K) ^ ((d : ℝ) / u) := by positivity
  have hBΓ : 0 ≤ B * Γ := mul_nonneg hB hΓ
  have hmass : ∀ W : Fin N → UnitAddTorus (Fin d),
      0 < c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) W →
      ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x))
        {z | ¬ 0 < c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) W *
          gibbsB (torusG d s κ c₀) a (torusAdm d J K M N u) (W, z)} ≤ ENNReal.ofReal (1 / 4) := by
    intro W hW
    have hWadm : torusAdm d J K M N u N W := by
      by_contra h
      simp only [gibbsRho, if_neg h, mul_zero] at hW
      exact lt_irrefl _ hW
    have hsub : {z | ¬ 0 < c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) W *
        gibbsB (torusG d s κ c₀) a (torusAdm d J K M N u) (W, z)} ⊆
        {z | ¬ torusAdm d J K M N u (N + 1) (addPt W z)} := by
      intro z hz h
      apply hz
      refine mul_pos hW ?_
      simp only [gibbsB]
      rw [if_pos h, mul_one]
      exact Real.exp_pos _
    refine (measure_mono hsub).trans ((forbidden_mass_le _ (torusIdx d) (measurable_torusIdx d) J
      (torusCap K M N u) (fun j => lt_of_lt_of_le (by omega) (le_max_left _ _))
      (fun j => Q * ((2 : ℝ) ^ j)⁻¹ ^ d) (fun j κ' => sigma_torusIdx_le d q Q hQ hqQ j κ')
      W hWadm 0).trans (ENNReal.ofReal_le_ofReal ?_))
    have := forbidden_geom_le d K hK M N hN u hud Q hQ J
    linarith
  have hεm : 2 * ENNReal.ofReal (1 / 4) < 1 := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    rw [ENNReal.ofReal_lt_one]; norm_num
  have hgap := abstract_replacement_gap ((volume : Measure (UnitAddTorus (Fin d))).withDensity
      fun x => ENNReal.ofReal (q x)) (fun X : Fin N → UnitAddTorus (Fin d) =>
      c * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X)
    (gibbsB (torusG d s κ c₀) a (torusAdm d J K M N u)) hρm hbm hρ0 hb1 hbal hb0
    (maskT (torusG d s κ c₀) a (torusAdm d J K M N u)) hTm (fun X z v => (hTmem X z v).1)
    (fun X z v => (hTmem X z v).2) ε D
    (mul_nonneg hQ (add_nonneg hR0 (mul_nonneg ha hω0))) hlow hup hjoint0 hjoint1
    (add_nonneg (mul_nonneg ha hΓ) (by
      exact Finset.sum_nonneg fun j _ => by positivity))
    (e / 2) hdiag (by linarith) (ENNReal.ofReal (1 / 4)) hεm hmass f
  exact le_trans (mul_le_mul_of_nonneg_right hbr (variance_nonneg _ _)) hgap


include hd hs hsd hκ hc₀ hc₀0 hqm hq0 hqQ hM hc in
/-- **`eq:periodic-bulk-replacement` on the torus** (L4562–L4644): for `0 < u < d`,
`0 ≤ β ≤ B`, `a = β/N`, the normalised constrained law `P* = c e^{-aE} 1{adm} σ^{⊗N}`, and
`K`, then `N`, above explicit thresholds, every `f ∈ L²(P*)` satisfies
`(z_*/8) Var_{P*} f ≤ J(f)`, `z_* = e^{-BΓ}` (i.e. `Var ≤ (4/z₀) J` with `z₀ = z_*/2`). -/
theorem torus_replacement_gap (B β : ℝ) (hβ0 : 0 ≤ β) (hβB : β ≤ B) (hN : 0 < N) (hK : 0 < K)
    (hu : 0 < u) (hud : u < d)
    (hK1 : 4 * (Q / K / (1 - ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹)) ≤
      Real.exp (-(B * torusΓ d s κ c₀ Q)))
    (hK2 : 128 * Q * (2 / K) ^ ((d : ℝ) / u) ≤ Real.exp (-(B * torusΓ d s κ c₀ Q)))
    (hK3 : 64 * Q * B * torusω d s κ c₀ ((2 / K) ^ (1 / u)) ≤
      Real.exp (-(B * torusΓ d s κ c₀ Q)))
    (hN1 : 64 * B * torusΓ d s κ c₀ Q ≤ N * Real.exp (-(B * torusΓ d s κ c₀ Q)))
    (hNR : ∀ a : ℝ, 0 < a → a ≤ B / N →
      64 * Q * B * torusR d s κ c₀ a ≤ a * Real.exp (-(B * torusΓ d s κ c₀ Q)))
    (hρm : Measurable fun X : Fin N → UnitAddTorus (Fin d) =>
      c * gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X)
    (hbm : Measurable (gibbsB (N := N) (torusG d s κ c₀) (β / N) (torusAdm d J K M N u)))
    (hρ0 : ∀ X : Fin N → UnitAddTorus (Fin d),
      0 ≤ c * gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X)
    (hb1 : ∀ p : (Fin N → UnitAddTorus (Fin d)) × UnitAddTorus (Fin d),
      gibbsB (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) p ≤ 1)
    (hbal : ∀ i : Fin N, ∀ p,
      (fun X => c * gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X) (exch i p).1 *
        gibbsB (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) (exch i p) =
      (fun X => c * gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X) p.1 *
        gibbsB (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) p)
    [IsProbabilityMeasure (Pstar ((volume : Measure (UnitAddTorus (Fin d))).withDensity
      fun x => ENNReal.ofReal (q x)) fun X : Fin N → UnitAddTorus (Fin d) =>
      c * gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X)]
    (f : Lp ℝ 2 (Pstar ((volume : Measure (UnitAddTorus (Fin d))).withDensity
      fun x => ENNReal.ofReal (q x)) fun X : Fin N → UnitAddTorus (Fin d) =>
      c * gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X)) :
    Real.exp (-(B * torusΓ d s κ c₀ Q)) / 8 *
      Var[(f : (Fin N → UnitAddTorus (Fin d)) → ℝ); Pstar ((volume : Measure
        (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x))
        fun X : Fin N → UnitAddTorus (Fin d) =>
          c * gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X] ≤
      ⟪f, Tgen ((volume : Measure (UnitAddTorus (Fin d))).withDensity
          fun x => ENNReal.ofReal (q x)) (fun X : Fin N → UnitAddTorus (Fin d) =>
          c * gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X)
        (gibbsB (torusG d s κ c₀) (β / N) (torusAdm d J K M N u)) hρm hbm hρ0 hb1 hbal f⟫_ℝ := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hQ : 0 ≤ Q := (hq0 0).trans (hqQ 0)
  have hΓ := torusΓ_nonneg d s κ c₀ hc₀ Q hQ
  have hB : 0 ≤ B := hβ0.trans hβB
  have hBΓ : 0 ≤ B * torusΓ d s κ c₀ Q := mul_nonneg hB hΓ
  have hQK : 0 ≤ Q * (2 / K) ^ ((d : ℝ) / u) := by positivity
  exact torus_replacement_gap_aux d hd s κ hs hsd hκ c₀ hc₀ hc₀0 q hqm hq0 Q hqQ J K M N hM u c
    B β hβ0 hβB hN hK hu hud hK1 hK2 hK3 hN1 hNR (β / N) (by field_simp) hρm hbm hρ0 hb1 hbal
    (fun g => torus_diagonal_uniform d hd s κ hs hsd hκ c₀ hc₀ q hqm hq0 Q hqQ J K M N
      (by omega) u c hc B β hβ0 hβB hN hK hu hud hK1 (by linarith) (by linarith) hρm hbm hρ0 hb1
      hbal g) f


/-! ### The thresholds of `torus_replacement_gap` are satisfiable ("`K` and then `N` large") -/

section Eventually

open Filter Topology

lemma torus_singleton_null (d : ℕ) (hd : 1 ≤ d) :
    (volume : Measure (UnitAddTorus (Fin d))) {0} = 0 := by
  have : ({0} : Set (UnitAddTorus (Fin d))) = Set.pi univ fun _ => {0} := by
    ext x; simp [funext_iff]
  rw [this, volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) (addCircle_singleton_null 0)

/-- **`ω(L) → 0` as `L ↓ 0`** (L4590–L4593; dominated convergence, `G ∈ L¹`). -/
lemma torusω_tendsto (d : ℕ) (hd : 2 ≤ d) (s κ : ℝ) (hs : (d : ℝ) - 2 < s) (hsd : s < d)
    (hκ : 0 < κ) (c₀ : ℝ) (hc₀ : ∀ x, 0 ≤ RieszKernel d s κ 0 x + c₀) :
    Tendsto (torusω d s κ c₀) (𝓝[>] 0) (𝓝 0) := by
  have hgi := integrable_Gt d hd s κ hs hsd hκ c₀
  have hgm := measurable_Gt d hd s κ hs hsd hκ c₀
  have hnull := torus_singleton_null d (by omega)
  have key := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure (UnitAddTorus (Fin d)))) (l := 𝓝[>] (0 : ℝ))
    (F := fun L w => (Metric.ball (0 : UnitAddTorus (Fin d)) L).indicator
      (fun w => RieszKernel d s κ 0 w + c₀) w) (f := fun _ => 0)
    (fun w => RieszKernel d s κ 0 w + c₀)
    (Eventually.of_forall fun L => (hgm.indicator Metric.isOpen_ball.measurableSet).aestronglyMeasurable)
    (Eventually.of_forall fun L => Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun w _ => hc₀ w) w)]
      exact Set.indicator_le_self' (fun w _ => hc₀ w) w)
    hgi
    (by
      have hae : ∀ᵐ w ∂(volume : Measure (UnitAddTorus (Fin d))), w ≠ 0 :=
        compl_mem_ae_iff.2 hnull
      filter_upwards [hae] with w hw
      refine tendsto_const_nhds.congr' ?_
      have hev : ∀ᶠ L in 𝓝[>] (0 : ℝ), L < ‖w‖ :=
        nhdsWithin_le_nhds (eventually_lt_nhds (norm_pos_iff.2 hw))
      filter_upwards [hev] with L hL
      rw [Set.indicator_of_notMem]
      rw [Metric.mem_ball, dist_zero_right, not_lt]; exact hL.le)
  simp only [integral_zero] at key
  refine key.congr fun L => ?_
  rw [integral_indicator Metric.isOpen_ball.measurableSet]; rfl

/-- `L₀ = (2/K)^{1/u} ↓ 0` as `K → ∞`. -/
lemma L0_tendsto (u : ℝ) (hu : 0 < u) :
    Tendsto (fun K : ℝ => (2 / K) ^ (1 / u)) atTop (𝓝[>] 0) := by
  have hp : 0 < 1 / u := by positivity
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h1 : Tendsto (fun K : ℝ => 2 ^ (1 / u) * K ^ (-(1 / u))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hp).const_mul (2 ^ (1 / u))
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    rw [Real.div_rpow (by norm_num) hK.le, Real.rpow_neg hK.le]
    exact (div_eq_mul_inv _ _).symm
  · filter_upwards [eventually_gt_atTop 0] with K hK
    exact Real.rpow_pos_of_pos (by positivity) _

/-- **`K`-thresholds of `torus_replacement_gap` hold for all large `K`**. -/
lemma torus_replacement_K_eventually (d : ℕ) (hd : 2 ≤ d) (s κ : ℝ) (hs : (d : ℝ) - 2 < s)
    (hsd : s < d) (hκ : 0 < κ) (c₀ : ℝ) (hc₀ : ∀ x, 0 ≤ RieszKernel d s κ 0 x + c₀)
    (u : ℝ) (hu : 0 < u) (hud : u < d) (Q B e : ℝ) (he : 0 < e) :
    ∀ᶠ K : ℝ in atTop, 4 * (Q / K / (1 - ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹)) ≤ e ∧
      128 * Q * (2 / K) ^ ((d : ℝ) / u) ≤ e ∧
      64 * Q * B * torusω d s κ c₀ ((2 / K) ^ (1 / u)) ≤ e := by
  have h12 := torus_K_eventually d u hu hud Q (e / 4) (by positivity)
  have h3 : Tendsto (fun K : ℝ => 64 * Q * B * torusω d s κ c₀ ((2 / K) ^ (1 / u))) atTop
      (𝓝 0) := by
    simpa using ((torusω_tendsto d hd s κ hs hsd hκ c₀ hc₀).comp (L0_tendsto u hu)).const_mul
      (64 * Q * B)
  filter_upwards [h12, h3.eventually (ge_mem_nhds he)] with K hK hK3
  exact ⟨by linarith [hK.1], by linarith [hK.2], hK3⟩

/-- **`N`-thresholds of `torus_replacement_gap` hold for all large `N`** (`R(a) = o(a)`,
uniformly for `a ≤ B/N`, L4585–L4589). -/
lemma torus_replacement_N_eventually (d : ℕ) (hd : 2 ≤ d) (s κ : ℝ) (hs : (d : ℝ) - 2 < s)
    (hsd : s < d) (hκ : 0 < κ) (c₀ : ℝ) (hc₀ : ∀ x, 0 ≤ RieszKernel d s κ 0 x + c₀)
    (Q B Γ e : ℝ) (hQ : 0 ≤ Q) (hB : 0 ≤ B) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, 64 * B * Γ ≤ N * e ∧
      ∀ a : ℝ, 0 < a → a ≤ B / N → 64 * Q * B * torusR d s κ c₀ a ≤ a * e := by
  have h1 := torus_N_eventually (4 * B) Γ e he
  set η := e / (64 * Q * B + 1)
  have hQB : 0 ≤ 64 * Q * B := by positivity
  have hη : 0 < η := by positivity
  have hηe : 64 * Q * B * η ≤ e := by
    simp only [η]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hR := remainder_ratio_tendsto (μ := (volume : Measure (UnitAddTorus (Fin d))))
    (fun w => RieszKernel d s κ 0 w + c₀) (measurable_Gt d hd s κ hs hsd hκ c₀) hc₀
    (integrable_Gt d hd s κ hs hsd hκ c₀)
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hR.eventually (gt_mem_nhds hη))
  have h2 : ∀ᶠ N : ℕ in atTop, B / N < δ :=
    (tendsto_const_div_atTop_nhds_zero_nat B).eventually (gt_mem_nhds hδ)
  filter_upwards [h1, h2] with N hN1 hN2
  refine ⟨by linarith, fun a ha haB => ?_⟩
  have hlt : torusR d s κ c₀ a / a < η := hsub ⟨ha, haB.trans_lt hN2⟩
  have hRa : torusR d s κ c₀ a ≤ η * a := by
    rw [div_lt_iff₀ ha] at hlt; exact hlt.le
  calc 64 * Q * B * torusR d s κ c₀ a ≤ 64 * Q * B * (η * a) :=
        mul_le_mul_of_nonneg_left hRa hQB
    _ = (64 * Q * B * η) * a := by ring
    _ ≤ e * a := mul_le_mul_of_nonneg_right hηe ha.le
    _ = a * e := by ring

end Eventually

end RieszPoincare.Providers.PeriodicBulk
