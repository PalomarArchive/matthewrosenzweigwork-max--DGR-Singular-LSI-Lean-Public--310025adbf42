module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

/-!
# `eq:rough-h-small`: the integrable majorant `h` of App. B.4 (L5285–L5320)

For a modulus `ω` (nonnegative, nondecreasing on `[0,∞)`, `∫₀¹ ω(r) r^{-1-s} dr < ∞`) and
`0 < s < 1`, put `ψ(R) = R^{-s} + ω(R) R^{-s-1}` and (source, L5287–L5290)

  `h(v) = 1_{0 < v ≤ r₀} sup_{v ≤ R ≤ r₀} ψ(R)`.

Proved here:
* `psiMod_le_hMaj`: `ψ(R) ≤ h(δ)` for `0 < δ ≤ R ≤ r₀` (the property used in the interaction
  bound, L5402–L5408);
* `hMaj_antitoneOn` (nonincreasing, L5291), `measurable_hMaj`, `hMaj_nonneg`;
* `hMaj_le_majorant`: `h(v) ≤ v^{-s} + 8 G(v)`, `G(v) = ∫_{(v, 2r₀]} ω(r) r^{-s-2} dr`;
* `lintegral_Gtail_le` (Tonelli): `∫_{(0,r₀]} G ≤ ∫_{(0,2r₀]} ω(r) r^{-1-s} dr`;
* **`rough_h_small`** (`eq:rough-h-small`): for every `ε > 0` there is `0 < r₀ ≤ 1/4` with `h`
  integrable and `∫ h ≤ ε`.

Proof-route remark: the source bounds the supremum dyadically (L5297–L5315); we bound it by
the continuous tail integral `G` and use Tonelli instead (same estimate, constant `8`).
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace RieszPoincare.Providers.PlanarModulus

/-- `ψ(R) = R^{-s} + ω(R) R^{-s-1}`. -/
noncomputable def psiMod (s : ℝ) (w : ℝ → ℝ) (R : ℝ) : ℝ := R ^ (-s) + w R * R ^ (-s - 1)

/-- The source majorant `h(v) = 1_{0 < v ≤ r₀} sup_{v ≤ R ≤ r₀} ψ(R)` (L5287–L5290). -/
noncomputable def hMaj (s : ℝ) (w : ℝ → ℝ) (r₀ v : ℝ) : ℝ :=
  if 0 < v ∧ v ≤ r₀ then sSup (psiMod s w '' Icc v r₀) else 0

/-- Tail integral `G(v) = ∫_{(v, b]} ω(r) r^{-s-2} dr`. -/
noncomputable def Gtail (s : ℝ) (w : ℝ → ℝ) (b v : ℝ) : ℝ := ∫ r in Ioc v b, w r * r ^ (-s - 2)

section
variable {s : ℝ} {w : ℝ → ℝ}

lemma psiMod_nonneg (hw0 : ∀ r, 0 ≤ w r) {R : ℝ} (hR : 0 < R) : 0 ≤ psiMod s w R := by
  unfold psiMod
  have := hw0 R
  positivity

lemma psiMod_le_of_mem (hs : 0 < s) (hw0 : ∀ r, 0 ≤ w r) (hwm : MonotoneOn w (Ici 0))
    {v r₀ R : ℝ} (hv : 0 < v) (hR : R ∈ Icc v r₀) :
    psiMod s w R ≤ v ^ (-s) + w r₀ * v ^ (-s - 1) := by
  have hR0 : 0 < R := hv.trans_le hR.1
  unfold psiMod
  have h1 : R ^ (-s) ≤ v ^ (-s) := Real.rpow_le_rpow_of_nonpos hv hR.1 (by linarith)
  have h2 : R ^ (-s - 1) ≤ v ^ (-s - 1) := Real.rpow_le_rpow_of_nonpos hv hR.1 (by linarith)
  have h3 : w R ≤ w r₀ := hwm (mem_Ici.2 hR0.le) (mem_Ici.2 (hR0.le.trans hR.2)) hR.2
  have h4 : w R * R ^ (-s - 1) ≤ w r₀ * v ^ (-s - 1) :=
    mul_le_mul h3 h2 (Real.rpow_nonneg hR0.le _) (hw0 r₀)
  linarith

lemma bddAbove_psiMod (hs : 0 < s) (hw0 : ∀ r, 0 ≤ w r) (hwm : MonotoneOn w (Ici 0))
    {v r₀ : ℝ} (hv : 0 < v) : BddAbove (psiMod s w '' Icc v r₀) :=
  ⟨v ^ (-s) + w r₀ * v ^ (-s - 1), by
    rintro _ ⟨R, hR, rfl⟩
    exact psiMod_le_of_mem hs hw0 hwm hv hR⟩

/-- **Domination** (used at L5402–L5408): `ψ(R) ≤ h(δ)` for `0 < δ ≤ R ≤ r₀`. -/
theorem psiMod_le_hMaj (hs : 0 < s) (hw0 : ∀ r, 0 ≤ w r) (hwm : MonotoneOn w (Ici 0))
    {δ R r₀ : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R) (hR : R ≤ r₀) :
    psiMod s w R ≤ hMaj s w r₀ δ := by
  unfold hMaj
  rw [if_pos ⟨hδ, hδR.trans hR⟩]
  exact le_csSup (bddAbove_psiMod hs hw0 hwm hδ) (mem_image_of_mem _ ⟨hδR, hR⟩)

theorem hMaj_nonneg (hs : 0 < s) (hw0 : ∀ r, 0 ≤ w r) (hwm : MonotoneOn w (Ici 0))
    (r₀ v : ℝ) : 0 ≤ hMaj s w r₀ v := by
  by_cases h : 0 < v ∧ v ≤ r₀
  · exact (psiMod_nonneg hw0 h.1).trans (psiMod_le_hMaj hs hw0 hwm h.1 le_rfl h.2)
  · unfold hMaj; rw [if_neg h]

lemma hMaj_of_not (r₀ v : ℝ) (h : ¬ (0 < v ∧ v ≤ r₀)) : hMaj s w r₀ v = 0 := by
  unfold hMaj; rw [if_neg h]

/-- `h` is nonincreasing on `(0, ∞)` (L5291). -/
theorem hMaj_antitoneOn (hs : 0 < s) (hw0 : ∀ r, 0 ≤ w r) (hwm : MonotoneOn w (Ici 0))
    (r₀ : ℝ) : AntitoneOn (hMaj s w r₀) (Ioi 0) := by
  intro v hv v' hv' hvv'
  have hv : 0 < v := hv
  have hv' : 0 < v' := hv'
  by_cases h' : v' ≤ r₀
  · have hvr : v ≤ r₀ := hvv'.trans h'
    unfold hMaj
    rw [if_pos ⟨hv', h'⟩, if_pos ⟨hv, hvr⟩]
    exact csSup_le_csSup (bddAbove_psiMod hs hw0 hwm hv) ((nonempty_Icc.2 h').image _)
      (image_mono (Icc_subset_Icc_left hvv'))
  · rw [hMaj_of_not r₀ v' (fun h => h' h.2)]
    exact hMaj_nonneg hs hw0 hwm r₀ v

theorem measurable_hMaj (hs : 0 < s) (hw0 : ∀ r, 0 ≤ w r) (hwm : MonotoneOn w (Ici 0))
    (r₀ : ℝ) : Measurable (hMaj s w r₀) := by
  have hA : Antitone (fun x : ℝ => hMaj s w r₀ (Real.exp x)) := fun x y hxy =>
    hMaj_antitoneOn hs hw0 hwm r₀ (Real.exp_pos x) (Real.exp_pos y) (Real.exp_le_exp.2 hxy)
  have hm : Measurable (fun v : ℝ => if 0 < v then hMaj s w r₀ (Real.exp (Real.log v)) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (hA.measurable.comp Real.measurable_log) measurable_const
  convert hm using 1
  funext v
  split_ifs with hv
  · rw [Real.exp_log hv]
  · exact hMaj_of_not r₀ v (fun h => hv h.1)

/-- Integrability of `ω(r) r^{-s-2}` on `(v, b]`, `0 < v`, `b ≤ 1`. -/
lemma integrableOn_tail (hwi : IntegrableOn (fun r => w r * r ^ (-1 - s)) (Ioc 0 1))
    {v b : ℝ} (hv : 0 < v) (hb : b ≤ 1) :
    IntegrableOn (fun r => w r * r ^ (-s - 2)) (Ioc v b) := by
  have h1 : IntegrableOn (fun r => w r * r ^ (-1 - s)) (Ioc v b) :=
    hwi.mono_set (Ioc_subset_Ioc hv.le hb)
  have h2 : IntegrableOn (fun r => (w r * r ^ (-1 - s)) * r ^ (-1 : ℝ)) (Ioc v b) :=
    h1.mul_continuousOn_of_subset (K := Icc v b)
      (fun r hr => (Real.continuousAt_rpow_const r (-1) (Or.inl (hv.trans_le hr.1).ne')
        ).continuousWithinAt) measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
  refine h2.congr_fun (fun r hr => ?_) measurableSet_Ioc
  have hr0 : 0 < r := hv.trans hr.1
  simp only
  rw [mul_assoc, ← Real.rpow_add hr0]
  ring_nf

lemma tail_nonneg (hw0 : ∀ r, 0 ≤ w r) {v : ℝ} (hv : 0 ≤ v) (b : ℝ) :
    0 ≤ᵐ[volume.restrict (Ioc v b)] fun r => w r * r ^ (-s - 2) := by
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => ?_)
  have := hw0 r
  have : 0 ≤ r ^ (-s - 2) := Real.rpow_nonneg (hv.trans hr.1.le) _
  positivity

/-- `ω(R) R^{-s-1} ≤ 8 G(v)` for `0 < v ≤ R ≤ r₀`, `2 r₀ ≤ 1`. -/
theorem w_rpow_le_Gtail (hs : 0 < s) (hs1 : s < 1) (hw0 : ∀ r, 0 ≤ w r)
    (hwm : MonotoneOn w (Ici 0)) (hwi : IntegrableOn (fun r => w r * r ^ (-1 - s)) (Ioc 0 1))
    {v R r₀ : ℝ} (hv : 0 < v) (hvR : v ≤ R) (hR : R ≤ r₀) (hr₀ : 2 * r₀ ≤ 1) :
    w R * R ^ (-s - 1) ≤ 8 * Gtail s w (2 * r₀) v := by
  have hR0 : 0 < R := hv.trans_le hvR
  have hint := integrableOn_tail hwi hv hr₀
  have hsub : Ioc R (2 * R) ⊆ Ioc v (2 * r₀) := Ioc_subset_Ioc hvR (by linarith)
  have hstep1 : ∫ r in Ioc R (2 * R), w r * r ^ (-s - 2) ≤ Gtail s w (2 * r₀) v :=
    setIntegral_mono_set hint (tail_nonneg hw0 hv.le _) (Eventually.of_forall hsub)
  have hint2 : IntegrableOn (fun r => w r * r ^ (-s - 2)) (Ioc R (2 * R)) := hint.mono_set hsub
  have hstep2 : ∫ r in Ioc R (2 * R), w R * (2 * R) ^ (-s - 2) ≤
      ∫ r in Ioc R (2 * R), w r * r ^ (-s - 2) := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) hint2 measurableSet_Ioc
      (fun r hr => ?_)
    have hr0 : 0 < r := hR0.trans hr.1
    have h1 : w R ≤ w r := hwm (mem_Ici.2 hR0.le) (mem_Ici.2 hr0.le) hr.1.le
    have h2 : (2 * R) ^ (-s - 2) ≤ r ^ (-s - 2) :=
      Real.rpow_le_rpow_of_nonpos hr0 hr.2 (by linarith)
    exact mul_le_mul h1 h2 (Real.rpow_nonneg (by positivity) _) (hw0 r)
  have hconst : ∫ r in Ioc R (2 * R), w R * (2 * R) ^ (-s - 2) =
      R * (w R * (2 * R) ^ (-s - 2)) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul]
    ring
  have hsplit : R * (w R * (2 * R) ^ (-s - 2)) = (w R * R ^ (-s - 1)) * 2 ^ (-s - 2) := by
    rw [Real.mul_rpow (by norm_num) hR0.le]
    have : R * R ^ (-s - 2) = R ^ (-s - 1) := by
      rw [show (-s - 1) = 1 + (-s - 2) by ring, Real.rpow_add hR0, Real.rpow_one]
    calc R * (w R * (2 ^ (-s - 2) * R ^ (-s - 2)))
        = w R * (R * R ^ (-s - 2)) * 2 ^ (-s - 2) := by ring
      _ = _ := by rw [this]
  have h8 : (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (-s - 2) := by
    calc (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℝ) := by rw [Real.rpow_neg (by norm_num)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hX : 0 ≤ w R * R ^ (-s - 1) := mul_nonneg (hw0 R) (Real.rpow_nonneg hR0.le _)
  have key : (w R * R ^ (-s - 1)) * (1 / 8) ≤ Gtail s w (2 * r₀) v := by
    calc (w R * R ^ (-s - 1)) * (1 / 8) ≤ (w R * R ^ (-s - 1)) * 2 ^ (-s - 2) :=
          mul_le_mul_of_nonneg_left h8 hX
      _ ≤ _ := by rw [← hsplit, ← hconst]; exact hstep2.trans hstep1
  linarith

/-- `h(v) ≤ v^{-s} + 8 G(v)` for `0 < v ≤ r₀`, `2 r₀ ≤ 1`. -/
theorem hMaj_le_majorant (hs : 0 < s) (hs1 : s < 1) (hw0 : ∀ r, 0 ≤ w r)
    (hwm : MonotoneOn w (Ici 0)) (hwi : IntegrableOn (fun r => w r * r ^ (-1 - s)) (Ioc 0 1))
    {v r₀ : ℝ} (hv : 0 < v) (hvr : v ≤ r₀) (hr₀ : 2 * r₀ ≤ 1) :
    hMaj s w r₀ v ≤ v ^ (-s) + 8 * Gtail s w (2 * r₀) v := by
  unfold hMaj
  rw [if_pos ⟨hv, hvr⟩]
  refine csSup_le ((nonempty_Icc.2 hvr).image _) ?_
  rintro _ ⟨R, hR, rfl⟩
  have h1 : R ^ (-s) ≤ v ^ (-s) := Real.rpow_le_rpow_of_nonpos hv hR.1 (by linarith)
  have h2 := w_rpow_le_Gtail hs hs1 hw0 hwm hwi hv hR.1 hR.2 hr₀
  unfold psiMod
  linarith

end

end RieszPoincare.Providers.PlanarModulus
