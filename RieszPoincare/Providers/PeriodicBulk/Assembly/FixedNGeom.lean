module

public import RieszPoincare.Providers.PeriodicBulk.Assembly.Transport

@[expose] public section

/-!
# The finite cube cover of the configuration torus (App. A, L4743–L4759)

Source (`prop:periodic-bulk#fixed-N`, L4743–L4759):

> Fix `n = N`. In each copy of the unit circle choose `n+1` disjoint closed arcs of common length
> `1/(4(n+1))`. For each coordinate, one arc avoids all `n` particles. Taking the complement of one
> arc per coordinate gives finitely many open cubes `Q` for which the domains `Q^n` cover the
> configuration torus. … All these domains contain a common product `D` of `n` disjoint small
> balls, chosen away from the union of the arcs in each coordinate.

Encoding (`δ = 1/(8(N+1))`, centres `c_m = m/(N+1)`, `m = 0, …, N`): the arc about `c_m` is
`{x : dist(x, c_m + ℤ) < δ}` (length `2δ = 1/(4(N+1))`). For `k : Fin d → Fin (N+1)` the cube is
`Q_k = ∏_a [c_{k_a} + δ, c_{k_a} + 1 - δ]` (side `1 - 2δ`), and `T_k = lift(Q_k^N)`.
The common set is `D = lift(∏_{i,a} [μ_i - δ/2, μ_i + δ/2])`, `μ_i = (i + 1/2)/(N+1)` (closed
cubes in place of balls).

* `cover_T`: the `T_k` cover `(𝕋^d)^N` (pigeonhole);
* `D_subset_T`: `D ⊆ T_k` for every `k`;
* `D_pair_sep`: on `D` every pair difference `y = x_i - x_j` (`i ≠ j`) has `|y_a| ≤ 1 - 7δ` and
  `‖y‖ ≥ 7δ`.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace RieszPoincare.Providers.PeriodicBulk.Assembly

open RieszPoincare.Providers.BulkCube

variable {d N : ℕ}

/-- `δ = 1/(8(N+1))`. -/
noncomputable def fnδ (N : ℕ) : ℝ := 1 / (8 * ((N : ℝ) + 1))

lemma fnδ_pos (N : ℕ) : 0 < fnδ N := by unfold fnδ; positivity

lemma fnδ_mul (N : ℕ) : fnδ N * ((N : ℝ) + 1) = 1 / 8 := by
  unfold fnδ; field_simp

lemma fnδ_le (N : ℕ) : fnδ N ≤ 1 / 8 := by
  have h := fnδ_mul N
  have hN : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  nlinarith [fnδ_pos N]

/-- Left corners of the cube `Q_k`: `c_{k_a} + δ`. -/
noncomputable def cubeCorner (k : Fin d → Fin (N + 1)) (a : Fin d) : ℝ :=
  ((k a : ℕ) : ℝ) / ((N : ℝ) + 1) + fnδ N

/-- `T_k = lift(Q_k^N)`. -/
def cubeT (k : Fin d → Fin (N + 1)) : Set (Configuration d N) :=
  liftImage (fun p : Fin N × Fin d => cubeCorner k p.2) (fun _ => 1 - 2 * fnδ N)

/-- Corners of the common set `D`: `μ_i - δ/2`. -/
noncomputable def dCorner (p : Fin N × Fin d) : ℝ :=
  (((p.1 : ℕ) : ℝ) + 1 / 2) / ((N : ℝ) + 1) - fnδ N / 2

/-- The common set `D`. -/
def commonD : Set (Configuration d N) :=
  liftImage (dCorner (N := N) (d := d)) (fun _ => fnδ N)

/-- A point at distance `≥ δ` from `c + ℤ` has a representative in `[c + δ, c + 1 - δ]`. -/
lemma rep_exists {c δ x : ℝ} (hgood : ∀ j : ℤ, δ ≤ |x - c - j|) :
    ∃ n : ℤ, c + δ ≤ x + n ∧ x + n ≤ c + 1 - δ := by
  refine ⟨-⌊x - c - δ⌋, ?_, ?_⟩
  · have := Int.fract_nonneg (x - c - δ)
    rw [Int.fract] at this
    push_cast; linarith
  · by_contra h
    push_neg at h
    have h1 := Int.fract_lt_one (x - c - δ)
    rw [Int.fract] at h1
    have h2 := hgood (1 + ⌊x - c - δ⌋)
    push_cast at h h2
    rw [le_abs'] at h2
    rcases h2 with h2 | h2 <;> linarith

lemma mem_cubeT_of_good (Y : EuclideanSpace ℝ (Fin N × Fin d)) (k : Fin d → Fin (N + 1))
    (hgood : ∀ (p : Fin N × Fin d) (j : ℤ),
      fnδ N ≤ |Y p - ((k p.2 : ℕ) : ℝ) / ((N : ℝ) + 1) - j|) :
    ConfigurationLift d N Y ∈ cubeT k := by
  choose n hn using fun p => rep_exists (hgood p)
  set v : EuclideanSpace ℝ (Fin N × Fin d) := WithLp.toLp 2 (fun p => ((n p : ℤ) : ℝ))
  refine ⟨Y + v, fun p => ?_, configurationLift_add_int Y v fun p => ⟨n p, rfl⟩⟩
  simp only [PiLp.add_apply, v, cubeCorner]
  constructor <;> linarith [(hn p).1, (hn p).2]

/-- Two arcs about distinct centres are disjoint. -/
lemma arc_unique {x : ℝ} {m m' : Fin (N + 1)} {j j' : ℤ}
    (h : |x - ((m : ℕ) : ℝ) / ((N : ℝ) + 1) - j| < fnδ N)
    (h' : |x - ((m' : ℕ) : ℝ) / ((N : ℝ) + 1) - j'| < fnδ N) : m = m' := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set e : ℤ := (m' : ℤ) - m + ((N : ℤ) + 1) * (j' - j) with he
  have he_real : (e : ℝ) = ((N : ℝ) + 1) *
      ((x - ((m : ℕ) : ℝ) / ((N : ℝ) + 1) - j) - (x - ((m' : ℕ) : ℝ) / ((N : ℝ) + 1) - j')) := by
    rw [he]; push_cast; field_simp; ring
  have hlt : |(e : ℝ)| < 1 := by
    rw [he_real, abs_mul, abs_of_pos hN]
    have h3 := (abs_sub _ _).trans_lt (add_lt_add h h')
    have h4 := fnδ_mul N
    calc ((N : ℝ) + 1) * |(x - ((m : ℕ) : ℝ) / ((N : ℝ) + 1) - j) -
          (x - ((m' : ℕ) : ℝ) / ((N : ℝ) + 1) - j')| < ((N : ℝ) + 1) * (fnδ N + fnδ N) :=
          mul_lt_mul_of_pos_left h3 hN
      _ = 1 / 4 := by linarith
      _ < 1 := by norm_num
  have he0 : e = 0 := by
    rw [← Int.cast_abs] at hlt
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast hlt)
  have hm := m.isLt
  have hm' := m'.isLt
  apply Fin.ext
  rcases lt_trichotomy (j' - j) 0 with hj | hj | hj
  · have : ((N : ℤ) + 1) * (j' - j) ≤ -((N : ℤ) + 1) := by nlinarith
    omega
  · rw [hj, mul_zero, add_zero] at he
    omega
  · have : ((N : ℤ) + 1) ≤ ((N : ℤ) + 1) * (j' - j) := by nlinarith
    omega

/-- **Pigeonhole** (L4745): among the `N+1` arcs one avoids all `N` points. -/
lemma exists_good_arc (x : Fin N → ℝ) :
    ∃ m : Fin (N + 1), ∀ (i : Fin N) (j : ℤ),
      fnδ N ≤ |x i - ((m : ℕ) : ℝ) / ((N : ℝ) + 1) - j| := by
  by_contra h
  push_neg at h
  choose I J hIJ using h
  obtain ⟨m, m', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt I (by simp)
  have h1 := hIJ m
  have h2 := hIJ m'
  rw [← heq] at h2
  exact hne (arc_unique h1 h2)

/-- **Cover** (L4745–L4748): the domains `T_k` cover the configuration torus. -/
theorem cover_T (Z : Configuration d N) : ∃ k : Fin d → Fin (N + 1), Z ∈ cubeT k := by
  choose k hk using fun a : Fin d => exists_good_arc (fun i : Fin N => liftSection Z (i, a))
  refine ⟨k, ?_⟩
  rw [← configurationLift_liftSection Z]
  exact mem_cubeT_of_good _ k fun p j => hk p.2 p.1 j

lemma half_le_abs_int_add_half (e : ℤ) : (1 : ℝ) / 2 ≤ |(e : ℝ) + 1 / 2| := by
  rcases le_or_gt 0 e with h | h
  · have : (0 : ℝ) ≤ e := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (e : ℝ) ≤ -1 := by exact_mod_cast (show e ≤ -1 by omega)
    rw [abs_of_neg (by linarith)]; linarith

/-- **Common set** (L4755–L4757): `D ⊆ T_k` for every `k`. -/
theorem D_subset_T (k : Fin d → Fin (N + 1)) : commonD (d := d) (N := N) ⊆ cubeT k := by
  rintro _ ⟨Y, hY, rfl⟩
  refine mem_cubeT_of_good Y k fun p j => ?_
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hY' := hY p
  simp only [dCorner] at hY'
  -- `|μ_i - c_m - j| ≥ 4δ`
  have hmid : 4 * fnδ N ≤ |(((p.1 : ℕ) : ℝ) + 1 / 2) / ((N : ℝ) + 1) -
      ((k p.2 : ℕ) : ℝ) / ((N : ℝ) + 1) - j| := by
    have hrw : (((p.1 : ℕ) : ℝ) + 1 / 2) / ((N : ℝ) + 1) - ((k p.2 : ℕ) : ℝ) / ((N : ℝ) + 1) - j =
        (((((p.1 : ℕ) : ℤ) - ((k p.2 : ℕ) : ℤ) - ((N : ℤ) + 1) * j : ℤ) : ℝ) + 1 / 2) /
          ((N : ℝ) + 1) := by
      push_cast; field_simp; ring
    rw [hrw, abs_div, abs_of_pos hN, le_div_iff₀ hN]
    have := half_le_abs_int_add_half ((((p.1 : ℕ) : ℤ) - ((k p.2 : ℕ) : ℤ) - ((N : ℤ) + 1) * j))
    have h4 := fnδ_mul N
    linarith
  have hδ := fnδ_pos N
  have hY1 : |Y p - (((p.1 : ℕ) : ℝ) + 1 / 2) / ((N : ℝ) + 1)| ≤ fnδ N / 2 := by
    rw [abs_le]; constructor <;> linarith [hY'.1, hY'.2]
  have := abs_sub_abs_le_abs_sub ((((p.1 : ℕ) : ℝ) + 1 / 2) / ((N : ℝ) + 1) -
      ((k p.2 : ℕ) : ℝ) / ((N : ℝ) + 1) - j) (Y p - ((k p.2 : ℕ) : ℝ) / ((N : ℝ) + 1) - j)
  have e : (((p.1 : ℕ) : ℝ) + 1 / 2) / ((N : ℝ) + 1) - ((k p.2 : ℕ) : ℝ) / ((N : ℝ) + 1) - j -
      (Y p - ((k p.2 : ℕ) : ℝ) / ((N : ℝ) + 1) - j) =
      -(Y p - (((p.1 : ℕ) : ℝ) + 1 / 2) / ((N : ℝ) + 1)) := by ring
  rw [e, abs_neg] at this
  linarith

/-- **Pair separation on `D`** (L4757–L4759). -/
theorem D_pair_sep (hd : 0 < d) {Y : EuclideanSpace ℝ (Fin N × Fin d)}
    (hY : Y ∈ pBox (dCorner (N := N) (d := d)) (fun _ => fnδ N)) {i j : Fin N} (hij : i ≠ j) :
    (∀ a, |(particle Y i - particle Y j) a| ≤ 1 - 7 * fnδ N) ∧
      7 * fnδ N ≤ ‖particle Y i - particle Y j‖ := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h8 := fnδ_mul N
  have hδ := fnδ_pos N
  have hcoord : ∀ a, |(particle Y i - particle Y j) a -
      ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / ((N : ℝ) + 1))| ≤ fnδ N := by
    intro a
    have hi := hY (i, a)
    have hj := hY (j, a)
    simp only [dCorner] at hi hj
    simp only [particle, PiLp.sub_apply]
    have : (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / ((N : ℝ) + 1) =
        (((i : ℕ) : ℝ) + 1 / 2) / ((N : ℝ) + 1) - (((j : ℕ) : ℝ) + 1 / 2) / ((N : ℝ) + 1) := by
      field_simp; ring
    rw [this, abs_le]
    constructor <;> linarith [hi.1, hi.2, hj.1, hj.2]
  have hij' : ((i : ℕ) : ℝ) ≠ ((j : ℕ) : ℝ) := by
    intro h; exact hij (Fin.ext (by exact_mod_cast h))
  have hdiff_ge : 1 ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
    have : ((i : ℕ) : ℤ) ≠ ((j : ℕ) : ℤ) := by
      intro h; exact hij (Fin.ext (by exact_mod_cast h))
    have h1 : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.2 this)
    have : ((|((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| : ℤ) : ℝ) = |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
      push_cast; rfl
    rw [← this]; exact_mod_cast h1
  have hdiff_le : |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ≤ N := by
    have hi := i.isLt; have hj := j.isLt
    have hi' : ((i : ℕ) : ℝ) ≤ (N : ℝ) - 1 + 1 := by
      have : (i : ℕ) + 1 ≤ N := hi
      have : ((i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast this
      linarith
    have hj' : ((j : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast (show (j : ℕ) + 1 ≤ N from hj)
    rw [abs_le]
    constructor <;> linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ _)]
  have hq_abs : |(((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / ((N : ℝ) + 1)| =
      |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| / ((N : ℝ) + 1) := by
    rw [abs_div, abs_of_pos hN]
  refine ⟨fun a => ?_, ?_⟩
  · have h1 := hcoord a
    have h2 : |(((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / ((N : ℝ) + 1)| ≤ 1 - 8 * fnδ N := by
      rw [hq_abs, div_le_iff₀ hN]
      nlinarith
    have := abs_sub_abs_le_abs_sub ((particle Y i - particle Y j) a)
      ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / ((N : ℝ) + 1))
    linarith
  · set a0 : Fin d := ⟨0, hd⟩
    have h1 := hcoord a0
    have h2 : 8 * fnδ N ≤ |(((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / ((N : ℝ) + 1)| := by
      rw [hq_abs, le_div_iff₀ hN]
      nlinarith
    have h3 := abs_sub_abs_le_abs_sub ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / ((N : ℝ) + 1))
      ((particle Y i - particle Y j) a0)
    rw [abs_sub_comm] at h3
    have h4 : |(particle Y i - particle Y j) a0| ≤ ‖particle Y i - particle Y j‖ := by
      have := PiLp.norm_apply_le (particle Y i - particle Y j) a0
      rwa [Real.norm_eq_abs] at this
    linarith

end RieszPoincare.Providers.PeriodicBulk.Assembly
