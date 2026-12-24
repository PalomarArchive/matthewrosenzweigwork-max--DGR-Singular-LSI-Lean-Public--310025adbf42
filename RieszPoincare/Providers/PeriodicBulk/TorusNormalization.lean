module

/-
Normalisation of the constrained torus law `P* = P(· | 𝒢_N)` (App. A, L4433–L4438: "In
particular one can insert particles successively on sets of positive measure; admissible
configurations exist for every `N`").

* `occAdm_measure_ge`: if every forbidden-insertion bound `∑_{j ≤ J} (N/k_j) m_j ≤ 1/4`, then
  `σ^{⊗n}(admissible) ≥ (3/4)^n` for `n ≤ N` (successive insertion, `forbidden_mass_le`);
* `torusZ_pos`: the partition function `Z = ∫ e^{-aE} 1{adm} dσ^{⊗N}` is positive;
* `torus_Pstar_isProb`: with `c = Z⁻¹`, `P* = c e^{-aE} 1{adm} σ^{⊗N}` is a probability
  measure;
* `torus_replacement_gap_normalized`: `torus_replacement_gap` with `c = Z⁻¹`, so that the
  normalisation is no longer a premise.
-/
public import RieszPoincare.Providers.PeriodicBulk.TorusReplacement

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Set Finset ProbabilityTheory
open scoped ENNReal InnerProductSpace

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [Countable ι]
  (σ : Measure Ω) [IsProbabilityMeasure σ]
  (idx : ℕ → Ω → ι) (hidx : ∀ j, Measurable (idx j)) (J : ℕ) (kcap : ℕ → ℕ)
  (hk : ∀ j, 0 < kcap j) (m : ℕ → ℝ) (hcell : ∀ j κ, σ.real (idx j ⁻¹' {κ}) ≤ m j)

include hidx hk hcell in
/-- **Successive insertion** (L4433–L4438): `σ^{⊗n}(𝒢) ≥ (3/4)^n` for `n ≤ N`. -/
theorem occAdm_measure_ge (N : ℕ) (w₀ : Ω)
    (hforb : ∑ j ∈ range (J + 1), (N : ℝ) / kcap j * m j ≤ 1 / 4) :
    ∀ n ≤ N, ENNReal.ofReal (3 / 4) ^ n ≤
      (Measure.pi fun _ : Fin n => σ) {Y | occAdm idx J kcap n Y} := by
  have hm : ∀ j, 0 ≤ m j := fun j => measureReal_nonneg.trans (hcell j (idx j w₀))
  intro n
  induction n with
  | zero =>
    intro _
    have : {Y : Fin 0 → Ω | occAdm idx J kcap 0 Y} = univ := by
      ext Y; simp only [mem_ofPred_eq, mem_univ, iff_true]
      intro j _ κ; simp [cellCount]
    rw [this, measure_univ, pow_zero]
  | succ n ih =>
    intro hn
    have ihn := ih (by omega)
    set μn := Measure.pi fun _ : Fin n => σ
    set A := {Y : Fin n → Ω | occAdm idx J kcap n Y}
    have hA : MeasurableSet A := measurableSet_occAdm idx hidx J kcap n
    set S := {p : Ω × (Fin n → Ω) | occAdm idx J kcap (n + 1) (addPt p.2 p.1)}
    have hS : MeasurableSet S :=
      (measurable_addPt.comp (measurable_snd.prodMk measurable_fst)) (measurableSet_occAdm idx hidx J kcap (n + 1))
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => σ) (Fin.last n)
    have hpre : {Y : Fin (n + 1) → Ω | occAdm idx J kcap (n + 1) Y} =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) (Fin.last n)) ⁻¹' S := by
      ext f
      change occAdm idx J kcap (n + 1) f ↔ occAdm idx J kcap (n + 1)
        (addPt (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) (Fin.last n) f).2
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) (Fin.last n) f).1)
      conv_lhs => rw [← (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω)
        (Fin.last n)).symm_apply_apply f]
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
      generalize (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) (Fin.last n)) f = p
      obtain ⟨x, Y⟩ := p
      show occAdm idx J kcap (n + 1) (Fin.insertNth (α := fun _ => Ω) (Fin.last n) x Y) ↔ _
      rw [Fin.insertNth_last']
      rfl
    -- each admissible `Y` has insertion mass `≥ 3/4`
    have hins : ∀ Y ∈ A, ENNReal.ofReal (3 / 4) ≤ σ {z | occAdm idx J kcap (n + 1) (addPt Y z)} := by
      intro Y hY
      have hF := forbidden_mass_le σ idx hidx J kcap hk m hcell Y hY w₀
      have hsum : ∑ j ∈ range (J + 1), (n : ℝ) / kcap j * m j ≤ 1 / 4 := by
        refine le_trans (Finset.sum_le_sum fun j _ => ?_) hforb
        refine mul_le_mul_of_nonneg_right ?_ (hm j)
        exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : n ≤ N)) (Nat.cast_nonneg _)
      have hmeas : MeasurableSet {z | occAdm idx J kcap (n + 1) (addPt Y z)} :=
        (measurable_addPt.comp (measurable_const.prodMk measurable_id))
          (measurableSet_occAdm idx hidx J kcap (n + 1))
      have hc := prob_compl_eq_one_sub (μ := σ) hmeas
      have hcompl : {z | occAdm idx J kcap (n + 1) (addPt Y z)}ᶜ =
          {z | ¬ occAdm idx J kcap (n + 1) (addPt Y z)} := rfl
      rw [hcompl] at hc
      have h1 : σ {z | ¬ occAdm idx J kcap (n + 1) (addPt Y z)} ≤ ENNReal.ofReal (1 / 4) :=
        hF.trans (ENNReal.ofReal_le_ofReal hsum)
      have h2 : σ {z | occAdm idx J kcap (n + 1) (addPt Y z)} =
          1 - σ {z | ¬ occAdm idx J kcap (n + 1) (addPt Y z)} := by
        rw [hc, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
      rw [h2]
      calc ENNReal.ofReal (3 / 4) = 1 - ENNReal.ofReal (1 / 4) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
        _ ≤ _ := tsub_le_tsub_left h1 1
    calc ENNReal.ofReal (3 / 4) ^ (n + 1) = ENNReal.ofReal (3 / 4) ^ n * ENNReal.ofReal (3 / 4) :=
          pow_succ _ _
      _ ≤ μn A * ENNReal.ofReal (3 / 4) := mul_le_mul_left ihn _
      _ = ∫⁻ _ in A, ENNReal.ofReal (3 / 4) ∂μn := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ Y in A, σ {z | occAdm idx J kcap (n + 1) (addPt Y z)} ∂μn :=
          setLIntegral_mono' hA hins
      _ ≤ ∫⁻ Y, σ {z | occAdm idx J kcap (n + 1) (addPt Y z)} ∂μn := setLIntegral_le_lintegral _ _
      _ = (σ.prod μn) S := (Measure.prod_apply_symm hS).symm
      _ = _ := by rw [hpre, hmp.measure_preimage hS.nullMeasurableSet]

end Abstract

attribute [local instance] torusAdmDec

/-- The partition function `Z = ∫ e^{-aE} 1{adm} dσ^{⊗N}` of the constrained torus law. -/
noncomputable def torusZ (d : ℕ) (s κ c₀ : ℝ) (q : UnitAddTorus (Fin d) → ℝ) (J : ℕ) (K : ℝ)
    (M N : ℕ) (u a : ℝ) : ℝ :=
  ∫ X, gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X
    ∂(Measure.pi fun _ : Fin N => (volume : Measure (UnitAddTorus (Fin d))).withDensity
      fun x => ENNReal.ofReal (q x))

variable (d : ℕ) (hd : 2 ≤ d) (s κ : ℝ) (hs : (d : ℝ) - 2 < s) (hsd : s < d) (hκ : 0 < κ)
  (c₀ : ℝ) (hc₀ : ∀ x, 0 ≤ RieszKernel d s κ 0 x + c₀)
  (q : UnitAddTorus (Fin d) → ℝ) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x) (Q : ℝ)
  (hqQ : ∀ x, q x ≤ Q)
  [IsProbabilityMeasure ((volume : Measure (UnitAddTorus (Fin d))).withDensity
    fun x => ENNReal.ofReal (q x))]
  (J : ℕ) (K : ℝ) (M N : ℕ) (hM : 0 < M) (u : ℝ)

include hc₀ in
lemma gibbsRho_le_one (a : ℝ) (ha : 0 ≤ a) (X : Fin N → UnitAddTorus (Fin d)) :
    gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X ≤ 1 := by
  have hE : 0 ≤ pairEnergy (torusG d s κ c₀) X := by
    unfold pairEnergy
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_)
    split_ifs
    · exact le_rfl
    · exact hc₀ _
  have : Real.exp (-a * pairEnergy (torusG d s κ c₀) X) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith)
  unfold gibbsRho; split_ifs <;> linarith [Real.exp_pos (-a * pairEnergy (torusG d s κ c₀) X)]

include hd hs hsd hκ hc₀ in
lemma integrable_gibbsRho (a : ℝ) (ha : 0 ≤ a) :
    Integrable (fun X => gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X)
      (Measure.pi fun _ : Fin N => (volume : Measure (UnitAddTorus (Fin d))).withDensity
        fun x => ENNReal.ofReal (q x)) := by
  have hm := (torus_wf d hd s κ hs hsd hκ c₀ hc₀ J K M N u 1 a ha zero_le_one).1
  refine (integrable_const (1 : ℝ)).mono ?_ (Filter.Eventually.of_forall fun X => ?_)
  · simpa using hm.aestronglyMeasurable
  · have h0 := gibbsRho_nonneg (torusG d s κ c₀) a (torusAdm d J K M N u) 1 zero_le_one X
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, abs_of_nonneg (by simpa using h0)]
    exact gibbsRho_le_one d s κ c₀ hc₀ J K M N u a ha X

include hd hs hsd hκ hc₀ hq0 hqQ hM in
/-- **`Z > 0`**: admissible configurations have positive mass, under the `K`-threshold. -/
theorem torusZ_pos (hK : 0 < K) (hN : 0 < N) (hud : u < d) (a : ℝ) (ha : 0 ≤ a)
    (hforb : 4 * (Q / K / (1 - ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹)) ≤ 1) :
    0 < torusZ d s κ c₀ q J K M N u a := by
  have hQ : 0 ≤ Q := (hq0 0).trans (hqQ 0)
  set π := Measure.pi fun _ : Fin N => (volume : Measure (UnitAddTorus (Fin d))).withDensity
    fun x => ENNReal.ofReal (q x)
  have hsum := forbidden_geom_le d K hK M N hN u hud Q hQ J
  have hge := occAdm_measure_ge ((volume : Measure (UnitAddTorus (Fin d))).withDensity
      fun x => ENNReal.ofReal (q x)) (torusIdx d) (measurable_torusIdx d) J (torusCap K M N u)
    (fun j => lt_of_lt_of_le hM (le_max_left _ _)) (fun j => Q * ((2 : ℝ) ^ j)⁻¹ ^ d)
    (fun j κ' => sigma_torusIdx_le d q Q hQ hqQ j κ') N 0 (by linarith) N le_rfl
  have hpos : 0 < π {X | torusAdm d J K M N u N X} :=
    lt_of_lt_of_le (ENNReal.pow_pos (ENNReal.ofReal_pos.2 (by norm_num)) N) hge
  have hint := integrable_gibbsRho d hd s κ hs hsd hκ c₀ hc₀ q J K M N u a ha
  have hnn : 0 ≤ᵐ[π] fun X => gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X :=
    Filter.Eventually.of_forall fun X => by
      simpa using gibbsRho_nonneg (torusG d s κ c₀) a (torusAdm d J K M N u) 1 zero_le_one X
  unfold torusZ
  rw [integral_pos_iff_support_of_nonneg_ae hnn hint]
  refine lt_of_lt_of_le hpos (measure_mono fun X hX => ?_)
  simp only [Function.mem_support, gibbsRho, if_pos (show torusAdm d J K M N u N X from hX),
    mul_one]
  exact (Real.exp_pos _).ne'

include hd hs hsd hκ hc₀ hq0 hqQ hM in
/-- **Normalisation**: with `c = Z⁻¹`, `P* = c e^{-aE} 1{adm} σ^{⊗N}` is a probability
measure (`P* = P(· | 𝒢_N)`). -/
theorem torus_Pstar_isProb (hK : 0 < K) (hN : 0 < N) (hud : u < d) (a : ℝ) (ha : 0 ≤ a)
    (hforb : 4 * (Q / K / (1 - ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹)) ≤ 1) :
    IsProbabilityMeasure (Pstar ((volume : Measure (UnitAddTorus (Fin d))).withDensity
      fun x => ENNReal.ofReal (q x)) fun X : Fin N → UnitAddTorus (Fin d) =>
      (torusZ d s κ c₀ q J K M N u a)⁻¹ * gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X) := by
  have hZ := torusZ_pos d hd s κ hs hsd hκ c₀ hc₀ q hq0 Q hqQ J K M N hM u hK hN hud a ha hforb
  have hint := integrable_gibbsRho d hd s κ hs hsd hκ c₀ hc₀ q J K M N u a ha
  have hρnn : ∀ X : Fin N → UnitAddTorus (Fin d),
      0 ≤ gibbsRho (torusG d s κ c₀) a (torusAdm d J K M N u) X := fun X => by
    simpa using gibbsRho_nonneg (torusG d s κ c₀) a (torusAdm d J K M N u) 1 zero_le_one X
  constructor
  rw [Pstar, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
      (Filter.Eventually.of_forall fun X => mul_nonneg (inv_nonneg.2 hZ.le) (hρnn X)),
    integral_const_mul]
  unfold torusZ at hZ ⊢
  rw [inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]


include hd hs hsd hκ hc₀ hqm hq0 hqQ in
/-- **`eq:periodic-bulk-replacement` on the torus, normalised** (L4562–L4644): with
`P* = Z⁻¹ e^{-aE} 1{adm} σ^{⊗N} = P(· | 𝒢_N)`, `0 < u < d`, `0 ≤ β ≤ B`, `a = β/N`,
`M ≥ 2`, `c₀ ≥ 0`, and `K`, then `N`, above the explicit thresholds (satisfiable:
`torus_replacement_K_eventually`, `torus_replacement_N_eventually`),
`(z_*/8) Var_{P*} f ≤ J(f)` for every `f ∈ L²(P*)`, `z_* = e^{-BΓ}`. -/
theorem torus_replacement_gap_normalized (hc₀0 : 0 ≤ c₀) (hM2 : 2 ≤ M) (B β : ℝ) (hβ0 : 0 ≤ β)
    (hβB : β ≤ B) (hN : 0 < N) (hK : 0 < K) (hu : 0 < u) (hud : u < d)
    (hK1 : 4 * (Q / K / (1 - ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹)) ≤
      Real.exp (-(B * torusΓ d s κ c₀ Q)))
    (hK2 : 128 * Q * (2 / K) ^ ((d : ℝ) / u) ≤ Real.exp (-(B * torusΓ d s κ c₀ Q)))
    (hK3 : 64 * Q * B * torusω d s κ c₀ ((2 / K) ^ (1 / u)) ≤
      Real.exp (-(B * torusΓ d s κ c₀ Q)))
    (hN1 : 64 * B * torusΓ d s κ c₀ Q ≤ N * Real.exp (-(B * torusΓ d s κ c₀ Q)))
    (hNR : ∀ a : ℝ, 0 < a → a ≤ B / N →
      64 * Q * B * torusR d s κ c₀ a ≤ a * Real.exp (-(B * torusΓ d s κ c₀ Q)))
    (hρm : Measurable fun X : Fin N → UnitAddTorus (Fin d) =>
      (torusZ d s κ c₀ q J K M N u (β / N))⁻¹ *
        gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X)
    (hbm : Measurable (gibbsB (N := N) (torusG d s κ c₀) (β / N) (torusAdm d J K M N u)))
    (hρ0 : ∀ X : Fin N → UnitAddTorus (Fin d),
      0 ≤ (torusZ d s κ c₀ q J K M N u (β / N))⁻¹ *
        gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X)
    (hb1 : ∀ p : (Fin N → UnitAddTorus (Fin d)) × UnitAddTorus (Fin d),
      gibbsB (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) p ≤ 1)
    (hbal : ∀ i : Fin N, ∀ p,
      (fun X => (torusZ d s κ c₀ q J K M N u (β / N))⁻¹ *
        gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X) (exch i p).1 *
        gibbsB (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) (exch i p) =
      (fun X => (torusZ d s κ c₀ q J K M N u (β / N))⁻¹ *
        gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X) p.1 *
        gibbsB (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) p)
    (f : Lp ℝ 2 (Pstar ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) fun X : Fin N → UnitAddTorus (Fin d) =>
      (torusZ d s κ c₀ q J K M N u (β / N))⁻¹ *
        gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X)) :
    Real.exp (-(B * torusΓ d s κ c₀ Q)) / 8 *
      Var[(f : (Fin N → UnitAddTorus (Fin d)) → ℝ); Pstar ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x))
        fun X : Fin N → UnitAddTorus (Fin d) => (torusZ d s κ c₀ q J K M N u (β / N))⁻¹ *
          gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X] ≤
      ⟪f, Tgen ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (q x)) (fun X : Fin N → UnitAddTorus (Fin d) =>
          (torusZ d s κ c₀ q J K M N u (β / N))⁻¹ *
            gibbsRho (torusG d s κ c₀) (β / N) (torusAdm d J K M N u) X)
        (gibbsB (torusG d s κ c₀) (β / N) (torusAdm d J K M N u)) hρm hbm hρ0 hb1 hbal f⟫_ℝ := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hQ : 0 ≤ Q := (hq0 0).trans (hqQ 0)
  have ha : 0 ≤ β / N := div_nonneg hβ0 hNr.le
  have he1 : Real.exp (-(B * torusΓ d s κ c₀ Q)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by
      nlinarith [torusΓ_nonneg d s κ c₀ hc₀ Q hQ, hβ0.trans hβB])
  have hforb : 4 * (Q / K / (1 - ((2 : ℝ) ^ ((d : ℝ) - u))⁻¹)) ≤ 1 := hK1.trans he1
  have hM : 0 < M := by omega
  have hZ := torusZ_pos d hd s κ hs hsd hκ c₀ hc₀ q hq0 Q hqQ J K M N hM u hK hN hud (β / N) ha
    hforb
  have := torus_Pstar_isProb d hd s κ hs hsd hκ c₀ hc₀ q hq0 Q hqQ J K M N hM u hK hN hud
    (β / N) ha hforb
  exact torus_replacement_gap d hd s κ hs hsd hκ c₀ hc₀ hc₀0 q hqm hq0 Q hqQ J K M N hM2 u
    (torusZ d s κ c₀ q J K M N u (β / N))⁻¹ (inv_pos.2 hZ) B β hβ0 hβB hN hK hu hud hK1 hK2 hK3
    hN1 hNR hρm hbm hρ0 hb1 hbal f

end RieszPoincare.Providers.PeriodicBulk
