module

public import RieszPoincare.Providers.SmoothCase.Macro.Empirical

@[expose] public section

set_option autoImplicit false

/-!
# Closed dyadic cells and the macroscopic violation events (`thm:scoreextension#macro-levels`)

INTERNAL PROVIDER LEMMAS for the conclusion step L1553–L1560 of the source: "each grid cube `Q`
of side `r > r₀` ... `μ(Q) ≤ C_* r^d < K r^u`".  The half-open dyadic cell
`torusIdx d j ⁻¹' {κ}` is enclosed in the closed cube `closedCell j κ` of the same side
(`torusIdx_subset_closedCell`, `volume_closedCell_le`), which allows the portmanteau theorem for
closed sets in place of the continuity-set argument of the source (L1555–L1557; a harmless
proof-route deviation).

* `empMeasure_cell`: `μ_N(cell) = cellCount / N`.
* `lt_empMeasure_closedCell`: a violation `k(r) < #(X ∩ Q)` gives `K r^u < μ_N(Q̄)`.
* `isClosed_badCell`: `{μ | K r^u ≤ μ(Q̄)}` is closed in `𝒫(𝕋^d)`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace RieszPoincare.Providers.SmoothCase.Macro

open RieszPoincare.Providers.PeriodicBulk

/-! ### Closed arcs and cells -/

/-- The closed arc `[(m-1) 2^{-j}, m 2^{-j}]` of the unit circle. -/
def closedArc (j : ℕ) (m : ℤ) : Set UnitAddCircle :=
  (fun x : ℝ => (x : UnitAddCircle)) '' Icc (((m : ℝ) - 1) / 2 ^ j) ((m : ℝ) / 2 ^ j)

theorem isClosed_closedArc (j : ℕ) (m : ℤ) : IsClosed (closedArc j m) :=
  (isCompact_Icc.image (AddCircle.continuous_mk' (1 : ℝ))).isClosed

theorem circIdx_subset_closedArc (j : ℕ) (m : ℤ) : circIdx j ⁻¹' {m} ⊆ closedArc j m := by
  intro θ hθ
  simp only [mem_preimage, mem_singleton_iff, circIdx] at hθ
  rw [Int.ceil_eq_iff] at hθ
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  refine ⟨circRep θ, ⟨?_, ?_⟩, ?_⟩
  · rw [div_le_iff₀ h2]; linarith [hθ.1]
  · rw [le_div_iff₀ h2]; linarith [hθ.2]
  · simp [circRep]

theorem volume_closedArc_le (j : ℕ) (m : ℤ) :
    volume (closedArc j m) ≤ ENNReal.ofReal ((2 : ℝ) ^ j)⁻¹ := by
  set a : ℝ := ((m : ℝ) - 1) / 2 ^ j with ha
  set b : ℝ := (m : ℝ) / 2 ^ j with hb
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have hba : b - a = ((2 : ℝ) ^ j)⁻¹ := by rw [ha, hb, ← sub_div]; simp
  have hle1 : ((2 : ℝ) ^ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  rw [AddCircle.add_projection_respects_measure (1 : ℝ) (b - 1)
    (isClosed_closedArc j m).measurableSet]
  have hsub : ((↑) : ℝ → UnitAddCircle) ⁻¹' closedArc j m ∩ Ioc (b - 1) (b - 1 + 1) ⊆
      Icc a b := by
    rintro y ⟨⟨x, ⟨hxa, hxb⟩, hxy⟩, hy1, hy2⟩
    have hxy' : ((x : ℝ) : UnitAddCircle) = y := hxy
    have hz : (((y - x : ℝ)) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, ← hxy', sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 hz
    rw [zsmul_eq_mul, mul_one] at hk
    have hk1 : (-1 : ℝ) < k := by rw [hk]; linarith
    have hk0 : (0 : ℝ) ≤ k := by
      have : (-1 : ℤ) < k := by exact_mod_cast hk1
      exact_mod_cast (show (0 : ℤ) ≤ k by omega)
    constructor <;> linarith
  refine (measure_mono hsub).trans ?_
  rw [Real.volume_Icc, hba]

/-- The closed cube of side `2^{-j}` enclosing the level-`j` cell `κ`. -/
def closedCell (d : ℕ) (j : ℕ) (κ : Fin d → ℤ) : Set (UnitAddTorus (Fin d)) :=
  Set.pi univ fun k => closedArc j (κ k)

variable {d : ℕ}

theorem isClosed_closedCell (j : ℕ) (κ : Fin d → ℤ) : IsClosed (closedCell d j κ) :=
  isClosed_set_pi fun k _ => isClosed_closedArc j (κ k)

theorem torusIdx_subset_closedCell (j : ℕ) (κ : Fin d → ℤ) :
    torusIdx d j ⁻¹' {κ} ⊆ closedCell d j κ := by
  intro x hx k _
  have hx' : torusIdx d j x = κ := hx
  exact circIdx_subset_closedArc j (κ k) (show circIdx j (x k) = κ k from congrFun hx' k)

theorem volume_closedCell_le (j : ℕ) (κ : Fin d → ℤ) :
    volume (closedCell d j κ) ≤ ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ ^ d) := by
  rw [closedCell, volume_pi_pi]
  calc ∏ k, volume (closedArc j (κ k)) ≤ ∏ _k : Fin d, ENNReal.ofReal ((2 : ℝ) ^ j)⁻¹ :=
        Finset.prod_le_prod' fun k _ => volume_closedArc_le j (κ k)
    _ = ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ ^ d) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ENNReal.ofReal_pow (by positivity)]

/-! ### Finiteness of the cell family -/

theorem circIdx_mem (j : ℕ) (θ : UnitAddCircle) : 1 ≤ circIdx j θ ∧ circIdx j θ ≤ 2 ^ j := by
  have hc := (AddCircle.equivIoc (1 : ℝ) 0 θ).2
  simp only [zero_add, mem_Ioc] at hc
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  constructor
  · have : 0 < circIdx j θ := by
      rw [circIdx, Int.ceil_pos]
      exact mul_pos h2 hc.1
    omega
  · rw [circIdx, Int.ceil_le]
    push_cast
    calc (2 : ℝ) ^ j * circRep θ ≤ 2 ^ j * 1 := mul_le_mul_of_nonneg_left hc.2 h2.le
      _ = 2 ^ j := mul_one _

/-- The (finite) set of level-`j` cell indices that can be occupied. -/
noncomputable def cellBox (d j : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc 1 (2 ^ j)

theorem torusIdx_mem_cellBox (j : ℕ) (x : UnitAddTorus (Fin d)) :
    torusIdx d j x ∈ cellBox d j :=
  Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 (circIdx_mem j (x k))

/-! ### Cell counts and empirical masses -/

variable {n : ℕ}

theorem empMeasure_cell (X : Fin n → UnitAddTorus (Fin d)) (j : ℕ) (κ : Fin d → ℤ) :
    empMeasure X (torusIdx d j ⁻¹' {κ}) =
      (n : ℝ≥0∞)⁻¹ * (cellCount (torusIdx d) j X κ : ℝ≥0∞) := by
  rw [empMeasure_apply X ((measurable_torusIdx d j) (measurableSet_singleton κ)), cellCount]
  congr 1
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : torusIdx d j (X i) = κ
  · rw [if_pos h, Set.indicator_of_mem (show X i ∈ torusIdx d j ⁻¹' {κ} from h)]
    rfl
  · rw [if_neg h, Set.indicator_of_notMem (show X i ∉ torusIdx d j ⁻¹' {κ} from h)]

/-- A violation `k(2^{-j}) < #(X ∩ Q)` at a cell `Q` forces `K r^u < μ_N(Q̄)`, `r = 2^{-j}`. -/
theorem lt_empMeasure_closedCell (hn : n ≠ 0) (K : ℝ) (M : ℕ) (u : ℝ) (j : ℕ)
    (X : Fin n → UnitAddTorus (Fin d)) (κ : Fin d → ℤ)
    (hviol : torusCap K M n u j < cellCount (torusIdx d) j X κ) :
    ENNReal.ofReal (K * (((2 : ℝ) ^ j)⁻¹) ^ u) < empMeasure X (closedCell d j κ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hcap : K * n * (((2 : ℝ) ^ j)⁻¹) ^ u < (cellCount (torusIdx d) j X κ : ℝ) := by
    have h1 : K * n * (((2 : ℝ) ^ j)⁻¹) ^ u ≤ (torusCap K M n u j : ℝ) := by
      unfold torusCap
      exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    exact h1.trans_lt (by exact_mod_cast hviol)
  calc ENNReal.ofReal (K * (((2 : ℝ) ^ j)⁻¹) ^ u)
      < ENNReal.ofReal ((cellCount (torusIdx d) j X κ : ℝ) / n) := by
        have hpos : (0 : ℝ) < (cellCount (torusIdx d) j X κ : ℝ) := by
          exact_mod_cast (Nat.zero_le _).trans_lt hviol
        rw [ENNReal.ofReal_lt_ofReal_iff', lt_div_iff₀ hn0]
        exact ⟨by linarith, div_pos hpos hn0⟩
    _ = (n : ℝ≥0∞)⁻¹ * (cellCount (torusIdx d) j X κ : ℝ≥0∞) := by
        rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hn0]
        simp
    _ = empMeasure X (torusIdx d j ⁻¹' {κ}) := (empMeasure_cell X j κ).symm
    _ ≤ empMeasure X (closedCell d j κ) := measure_mono (torusIdx_subset_closedCell j κ)

/-! ### Closedness of the bad events in `𝒫(𝕋^d)` -/

/-- `{μ ∈ 𝒫(𝕋^d) | c ≤ μ(F)}` is closed for closed `F` (upper semicontinuity of `μ ↦ μ(F)`). -/
theorem isClosed_setOf_le_measure {F : Set (UnitAddTorus (Fin d))} (hF : IsClosed F)
    (c : ℝ≥0∞) : IsClosed {μ : EmpSpace d | c ≤ μ.toMeasure F} := by
  refine IsSeqClosed.isClosed fun {μs μ} hμs hlim => ?_
  have hlim' : Tendsto (fun k => (μs k : ProbabilityMeasure (UnitAddTorus (Fin d)))) atTop
      (𝓝 (μ : ProbabilityMeasure (UnitAddTorus (Fin d)))) := hlim
  have hls := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim' hF
  have hc : c ≤ atTop.limsup fun k => (μs k).toMeasure F :=
    le_limsup_of_frequently_le (Frequently.of_forall fun k => hμs k) (by isBoundedDefault)
  exact hc.trans hls

end RieszPoincare.Providers.SmoothCase.Macro
