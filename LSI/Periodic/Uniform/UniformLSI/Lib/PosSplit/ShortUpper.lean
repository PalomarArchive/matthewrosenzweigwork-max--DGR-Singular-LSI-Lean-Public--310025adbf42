module

public import Mathlib
public import UniformLSI.Lib.PosSplit.UpperInt
public import UniformLSI.Lib.PosSplit.JZero

/-!
# Upper bound for the short kernel

`S_{R,ε}(x) ≲ V^{-s/2} w̄(V) + J(V) + R^{2p}` with `V = r² + ε`, and integrability of the
time integrand.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.PosSplit

open UniformLSI UniformLSI.Lib.Kernel UniformLSI.Lib.Port

noncomputable section

variable {d : ℕ} {s : ℝ} {p : ℕ} {R V : ℝ} {ε : ℝ≥0} {x : Torus d}

/-- the second majorant. -/
def F2 (d : ℕ) (s : ℝ) (p : ℕ) (R t : ℝ) : ℝ := gaussC d * (t ^ (-s / 2 - 1) * wbar p R t)

/-- the third majorant. -/
def F3 (d : ℕ) (s : ℝ) (p : ℕ) (R t : ℝ) : ℝ :=
  (1 + ∑' k, tailCoeff (d := d) 1 k) * ((R ^ 2) ^ p * t ^ (((d : ℝ) - s) / 2 - 1 - p))

/-- the total majorant. -/
def Gmaj (d : ℕ) (s : ℝ) (p : ℕ) (R V : ℝ) (ε : ℝ≥0) (t : ℝ) : ℝ :=
  (Set.Ioc 0 V).indicator (F1 d s p R V ε) t + (Set.Ioi V).indicator (F2 d s p R) t +
    (Set.Ioi 1).indicator (F3 d s p R) t

theorem F1_nonneg (hR : 0 < R) (hV : 0 < V) {t : ℝ} (ht : 0 < t) : 0 ≤ F1 d s p R V ε t := by
  unfold F1
  have := CBconst_pos d p
  have h1 := wbar_nonneg (p := p) hR ht
  have h2 : 0 ≤ (ε : ℝ) := ε.2
  have h3 := Real.rpow_pos_of_pos ht (((d : ℝ) - s) / 2 - 1 + ((p : ℝ) + d / 2))
  have h4 := Real.rpow_pos_of_pos ht (((d : ℝ) - s) / 2 - 1)
  have h5 : 0 ≤ (ε : ℝ) ^ ((p : ℝ) + d / 2) := Real.rpow_nonneg h2 _
  have h6 := Real.rpow_pos_of_pos hV (-(((p + d : ℕ)) : ℝ))
  positivity

theorem F2_nonneg (hR : 0 < R) {t : ℝ} (ht : 0 < t) : 0 ≤ F2 d s p R t := by
  unfold F2
  have := gaussC_pos d
  have h1 := wbar_nonneg (p := p) hR ht
  have h3 := Real.rpow_pos_of_pos ht (-s / 2 - 1)
  positivity

theorem F3_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ F3 d s p R t := by
  unfold F3
  have h1 := tailTsum_nonneg d
  have h3 := Real.rpow_pos_of_pos ht (((d : ℝ) - s) / 2 - 1 - p)
  positivity

theorem Gmaj_nonneg (hR : 0 < R) (hV : 0 < V) (t : ℝ) : 0 ≤ Gmaj d s p R V ε t := by
  unfold Gmaj
  have a1 : 0 ≤ (Set.Ioc 0 V).indicator (F1 d s p R V ε) t :=
    Set.indicator_nonneg (fun u hu => F1_nonneg hR hV hu.1) t
  have a2 : 0 ≤ (Set.Ioi V).indicator (F2 d s p R) t :=
    Set.indicator_nonneg (fun u hu => F2_nonneg hR (lt_trans hV hu)) t
  have a3 : 0 ≤ (Set.Ioi 1).indicator (F3 d s p R) t :=
    Set.indicator_nonneg (fun u hu => F3_nonneg (lt_trans one_pos hu)) t
  linarith

/-- pointwise domination of the integrand by the total majorant. -/
theorem integrand_le_Gmaj (hR : 0 < R) (hεle : (ε : ℝ) ≤ 1)
    {V : ℝ} (hV : V = torusDist x ^ 2 + ε) (hVpos : 0 < V) {t : ℝ} (ht : 0 < t) :
    shortIntegrand d s p R ε x t ≤ Gmaj d s p R V ε t := by
  have a1 : 0 ≤ (Set.Ioc 0 V).indicator (F1 d s p R V ε) t :=
    Set.indicator_nonneg (fun u hu => F1_nonneg hR hVpos hu.1) t
  have a2 : 0 ≤ (Set.Ioi V).indicator (F2 d s p R) t :=
    Set.indicator_nonneg (fun u hu => F2_nonneg hR (lt_trans hVpos hu)) t
  have a3 : 0 ≤ (Set.Ioi 1).indicator (F3 d s p R) t :=
    Set.indicator_nonneg (fun u hu => F3_nonneg (lt_trans one_pos hu)) t
  unfold Gmaj
  by_cases h1 : 1 < t
  · have hm : t ∈ Set.Ioi (1 : ℝ) := h1
    have := integrand_le_F3 (d := d) (s := s) (p := p) (ε := ε) (x := x) hR h1
    rw [Set.indicator_of_mem hm]
    show _ ≤ _
    unfold F3
    linarith
  · push Not at h1
    have ht2 : t + ε ≤ 2 := by linarith
    by_cases h2 : t ≤ V
    · have hm : t ∈ Set.Ioc (0 : ℝ) V := ⟨ht, h2⟩
      have := integrand_le_F1 (d := d) (s := s) (p := p) (ε := ε) (x := x) hR hV hVpos ht ht2
      rw [Set.indicator_of_mem hm]
      unfold F1 at *
      linarith
    · push Not at h2
      have hm : t ∈ Set.Ioi V := h2
      have := integrand_le_F2 (d := d) (s := s) (p := p) (ε := ε) (x := x) hR ht ht2
      rw [Set.indicator_of_mem hm]
      unfold F2 at *
      linarith

theorem integrableOn_F2 (hs : 0 ≤ s) (hp1 : 1 ≤ p) (hR : 0 < R) (hV : 0 < V) :
    IntegrableOn (F2 d s p R) (Set.Ioi V) :=
  (integrableOn_Jint hs hp1 hR hV).const_mul _

theorem integrableOn_F3 (hp : ((d : ℝ) - s) / 2 < p) :
    IntegrableOn (F3 d s p R) (Set.Ioi 1) := by
  unfold F3
  exact ((integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _).const_mul _

theorem integrable_Gmaj (hsd : s < d) (hs : 0 ≤ s) (hp : ((d : ℝ) - s) / 2 < p) (hp1 : 1 ≤ p)
    (hR : 0 < R) (hV : 0 < V) : Integrable (Gmaj d s p R V ε) := by
  unfold Gmaj
  exact (((integrableOn_F1 hsd hR V).integrable_indicator measurableSet_Ioc).add
    ((integrableOn_F2 hs hp1 hR hV).integrable_indicator measurableSet_Ioi)).add
    ((integrableOn_F3 hp).integrable_indicator measurableSet_Ioi)

theorem integral_Gmaj (hsd : s < d) (hs : 0 ≤ s) (hp : ((d : ℝ) - s) / 2 < p) (hp1 : 1 ≤ p)
    (hR : 0 < R) (hV : 0 < V) :
    ∫ t in Set.Ioi 0, Gmaj d s p R V ε t =
      (∫ t in Set.Ioc 0 V, F1 d s p R V ε t) + gaussC d * Jint s p R V +
        (1 + ∑' k, tailCoeff (d := d) 1 k) * ((R ^ 2) ^ p * (1 / ((p : ℝ) - (((d : ℝ) - s) / 2 - 1) - 1))) := by
  have hint := integrable_Gmaj (ε := ε) hsd hs hp hp1 hR hV
  have i1 := ((integrableOn_F1 (ε := ε) (p := p) hsd hR V).integrable_indicator measurableSet_Ioc).integrableOn
    (s := Set.Ioi 0)
  have i2 := ((integrableOn_F2 (d := d) (p := p) hs hp1 hR hV).integrable_indicator measurableSet_Ioi).integrableOn
    (s := Set.Ioi 0)
  have i3 := ((integrableOn_F3 (d := d) (R := R) hp).integrable_indicator measurableSet_Ioi).integrableOn
    (s := Set.Ioi 0)
  have e1 : Set.Ioi (0 : ℝ) ∩ Set.Ioc 0 V = Set.Ioc 0 V :=
    Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self
  have e2 : Set.Ioi (0 : ℝ) ∩ Set.Ioi V = Set.Ioi V :=
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hV.le)
  have e3 : Set.Ioi (0 : ℝ) ∩ Set.Ioi 1 = Set.Ioi 1 :=
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)
  have hsum : ∫ t in Set.Ioi 0, Gmaj d s p R V ε t =
      (∫ t in Set.Ioi 0, (Set.Ioc 0 V).indicator (F1 d s p R V ε) t) +
      (∫ t in Set.Ioi 0, (Set.Ioi V).indicator (F2 d s p R) t) +
      (∫ t in Set.Ioi 0, (Set.Ioi 1).indicator (F3 d s p R) t) := by
    unfold Gmaj
    exact (integral_add (i1.add i2) i3).trans (congrArg (· + _) (integral_add i1 i2))
  rw [hsum, setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioi,
    setIntegral_indicator measurableSet_Ioi,
    e1, e2, e3]
  congr 2
  · unfold F2 Jint
    rw [integral_const_mul]
  · unfold F3
    rw [integral_const_mul, integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow]
    have e : (p : ℝ) - (((d : ℝ) - s) / 2 - 1) - 1 = -(((d : ℝ) - s) / 2 - 1 - p + 1) := by ring
    rw [e, div_neg, neg_div]

theorem continuousOn_integrand_t (s : ℝ) (p : ℕ) (R : ℝ) (ε : ℝ≥0) (x : Torus d) :
    ContinuousOn (fun t : ℝ => shortIntegrand d s p R ε x t) (Set.Ioi 0) := by
  have h := (continuousOn_shortIntegrand (d := d) s p R ε).comp
    (Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ => (x, t)))
    (fun t ht => (⟨Set.mem_univ _, ht⟩ : (x, t) ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ)))
  exact h

/-- the upper bound for the time integral. -/
theorem short_upper (hs : 0 ≤ s) (hsd : s < d) (hp : ((d : ℝ) - s) / 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (ε : ℝ≥0) (x : Torus d), 0 < R → (ε : ℝ) ≤ 1 →
      (ε : ℝ) ≤ R ^ 2 → 0 < torusDist x ^ 2 + ε →
      IntegrableOn (shortIntegrand d s p R ε x) (Set.Ioi 0) ∧
        ∫ t in Set.Ioi 0, shortIntegrand d s p R ε x t ≤
          C * ((torusDist x ^ 2 + ε) ^ (-s / 2) * wbar p R (torusDist x ^ 2 + ε) +
            Jint s p R (torusDist x ^ 2 + ε) + (R ^ 2) ^ p) := by
  have hp0 : (0 : ℝ) < p := lt_trans (by linarith) hp
  have hp1 : 1 ≤ p := by exact_mod_cast hp0
  have hp0' : (0 : ℝ) ≤ p := hp0.le
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set aa : ℝ := (p : ℝ) + d / 2 with haa
  have hc1 : 0 < ((d : ℝ) - s) / 2 - 1 + aa - p + 1 := by rw [haa]; linarith
  have hc2 : 0 < ((d : ℝ) - s) / 2 := by linarith
  have hc3 : 0 < (p : ℝ) - (((d : ℝ) - s) / 2 - 1) - 1 := by linarith
  have hT := tailTsum_nonneg d
  have hA0 : 0 < CBconst d p * 2 ^ aa := mul_pos (CBconst_pos d p) (by positivity)
  have hg := gaussC_pos d
  refine ⟨CBconst d p * 2 ^ aa * (1 / (((d : ℝ) - s) / 2 - 1 + aa - p + 1) + 1 / (((d : ℝ) - s) / 2)) +
    gaussC d + (1 + ∑' k, tailCoeff (d := d) 1 k) * (1 / ((p : ℝ) - (((d : ℝ) - s) / 2 - 1) - 1)) + 1,
    by positivity, ?_⟩
  intro R ε x hR hε1 hεR hVpos
  set V : ℝ := torusDist x ^ 2 + ε with hV
  have hε0 : (0 : ℝ) ≤ ε := ε.2
  have hεV : (ε : ℝ) ≤ V := by rw [hV]; nlinarith [sq_nonneg (torusDist x)]
  have hGint := integrable_Gmaj (ε := ε) hsd hs hp hp1 hR hVpos
  have hdom : ∀ t ∈ Set.Ioi (0 : ℝ), shortIntegrand d s p R ε x t ≤ Gmaj d s p R V ε t :=
    fun t ht => integrand_le_Gmaj hR hε1 hV hVpos ht
  have hnn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ shortIntegrand d s p R ε x t :=
    fun t ht => shortIntegrand_nonneg ht
  constructor
  · refine Integrable.mono' hGint.integrableOn
      ((continuousOn_integrand_t s p R ε x).aestronglyMeasurable measurableSet_Ioi) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    rw [Real.norm_of_nonneg (hnn t ht)]
    exact hdom t ht
  · have h1 : ∫ t in Set.Ioi 0, shortIntegrand d s p R ε x t ≤
        ∫ t in Set.Ioi 0, Gmaj d s p R V ε t := by
      refine integral_mono_of_nonneg ?_ hGint.integrableOn ?_
      · exact ae_restrict_of_forall_mem measurableSet_Ioi hnn
      · exact ae_restrict_of_forall_mem measurableSet_Ioi hdom
    refine h1.trans ?_
    rw [integral_Gmaj (ε := ε) hsd hs hp hp1 hR hVpos]
    have hF1 := integral_F1_le (s := s) (p := p) (ε := ε) hsd hs hR hVpos hεR hεV
    have hX : 0 ≤ V ^ (-s / 2) * wbar p R V :=
      mul_nonneg (Real.rpow_pos_of_pos hVpos _).le (wbar_nonneg hR hVpos)
    have hJ := Jint_nonneg (s := s) (p := p) hR hVpos
    have hR2 : 0 ≤ (R ^ 2) ^ p := by positivity
    set c3 := (1 + ∑' k, tailCoeff (d := d) 1 k) * (1 / ((p : ℝ) - (((d : ℝ) - s) / 2 - 1) - 1)) with hc3def
    have hc3n : 0 ≤ c3 := by rw [hc3def]; positivity
    set c1 := CBconst d p * 2 ^ aa * (1 / (((d : ℝ) - s) / 2 - 1 + aa - p + 1) + 1 / (((d : ℝ) - s) / 2))
      with hc1def
    have hc1n : 0 ≤ c1 := by rw [hc1def]; positivity
    calc (∫ t in Set.Ioc 0 V, F1 d s p R V ε t) + gaussC d * Jint s p R V +
          (1 + ∑' k, tailCoeff (d := d) 1 k) * ((R ^ 2) ^ p *
            (1 / ((p : ℝ) - (((d : ℝ) - s) / 2 - 1) - 1)))
        ≤ c1 * (V ^ (-s / 2) * wbar p R V) + gaussC d * Jint s p R V + c3 * (R ^ 2) ^ p := by
          have : (1 + ∑' k, tailCoeff (d := d) 1 k) * ((R ^ 2) ^ p *
              (1 / ((p : ℝ) - (((d : ℝ) - s) / 2 - 1) - 1))) = c3 * (R ^ 2) ^ p := by
            rw [hc3def]; ring
          rw [this]
          have := hF1
          linarith
      _ ≤ _ := by
          nlinarith [mul_nonneg hc1n hX, mul_nonneg hg.le hJ, mul_nonneg hc3n hR2]

end

end UniformLSI.Lib.PosSplit
