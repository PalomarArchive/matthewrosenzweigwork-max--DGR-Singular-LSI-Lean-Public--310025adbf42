import RieszPoincare.Providers.WholeRmesoDrift.Shell

set_option autoImplicit false

/-!
# Ball populations under the occupation envelope (`sec:Rlocal#occupation-envelope`, covering
clause, source L2951–L2952)

`ballPopulationStep`: every ball of radius `v ∈ [r, 4]` holds at most `C L♯ N v^u` particles,
`C = 8^u (16(d+1))^d`.
* `v ≤ 1/8`: choose `i ≤ j` with `4v ≤ 2^{-i} < 8v`; a nonempty ball `B(y,v)` lies in
  `B̄(x_l, 2^{-i}/2)` for one of its particles `l`, where `φ(2^i(· − x_l)) = 1`, so its population
  is at most `occ_{i,l} N 2^{-iu} ≤ L♯ N (8v)^u`.
* `1/8 < v ≤ 4`: the particles of `B(y,4)` fall into at most `(16(d+1))^d` lattice cells of side
  `1/(2(d+1))` (diameter `≤ 1/2`), each of population `≤ occ_{0,l} N ≤ L♯ N`

-/

open Real

namespace RieszPoincare.Providers.WholeRmesoDrift

open RieszPoincare.Providers.WholeRmeso

variable {d N : ℕ}

lemma occ_le_Locc (u : ℝ) {i j : ℕ} (hij : i ≤ j) (l : Fin N) (X : ParticleConfig d N) :
    occ u i l X ≤ Locc u j X := by
  unfold Locc
  refine le_max_of_le_right ?_
  have := le_ciSup (Finite.bddAbove_range fun p : Fin (j + 1) × Fin N => occ u p.1 p.2 X)
    (⟨i, Nat.lt_succ_of_le hij⟩, l)
  simpa using this

lemma one_le_Locc (u : ℝ) (j : ℕ) (X : ParticleConfig d N) : 1 ≤ Locc u j X :=
  le_max_left _ _

lemma ballBump_nonneg (y : OneParticle d) : 0 ≤ ballBump d y := (ballBumpData d).nonneg

lemma ballBump_eq_one {y : OneParticle d} (hy : ‖y‖ ≤ 1 / 2) : ballBump d y = 1 :=
  (ballBumpData d).one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hy)

/-- A set of particles within `2^{-i}/2` of particle `l` has at most `occ_{i,l} N 2^{-iu}`
members. -/
lemma card_le_occ (u : ℝ) (i : ℕ) (l : Fin N) (X : ParticleConfig d N) (S : Finset (Fin N))
    (hS : ∀ m ∈ S, ‖ParticlePosition X m - ParticlePosition X l‖ ≤ side i / 2) :
    (S.card : ℝ) ≤ occ u i l X * (N * side i ^ u) := by
  have hN : 0 < (N : ℝ) := by
    have : 0 < N := Fin.pos l
    exact_mod_cast this
  have hm : 0 < (N : ℝ) * side i ^ u := by have := side_pos i; positivity
  unfold occ mr
  rw [div_mul_cancel₀ _ hm.ne']
  calc (S.card : ℝ) = ∑ m ∈ S, (1 : ℝ) := by simp
    _ = ∑ m ∈ S, ballBump d ((2 : ℝ) ^ i • (ParticlePosition X m - ParticlePosition X l)) := by
        refine Finset.sum_congr rfl fun m hm => (ballBump_eq_one ?_).symm
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have := hS m hm
        unfold side at this
        have h2 : (0 : ℝ) < 2 ^ i := by positivity
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)] at this
        have := mul_le_mul_of_nonneg_left this h2.le
        rw [mul_inv_cancel₀ h2.ne'] at this
        nlinarith
    _ ≤ ∑ m, ballBump d ((2 : ℝ) ^ i • (ParticlePosition X m - ParticlePosition X l)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun m _ _ => ballBump_nonneg _

lemma side_succ (i : ℕ) : side (i + 1) = side i / 2 := by
  unfold side; rw [pow_succ]; field_simp

/-- Small radii `r ≤ v ≤ 1/8`. -/
lemma pop_small (u : ℝ) (hu : 0 ≤ u) (j : ℕ) (X : ParticleConfig d N) (y : OneParticle d)
    {v : ℝ} (hrv : side j ≤ v) (hv : v ≤ 1 / 8) :
    ((Finset.univ.filter fun i => ‖ParticlePosition X i - y‖ < v).card : ℝ) ≤
      8 ^ u * Locc u j X * N * v ^ u := by
  classical
  have hv0 : 0 < v := (side_pos j).trans_le hrv
  have hex : ∃ i : ℕ, side (i + 1) < 4 * v := ⟨j, by rw [side_succ]; linarith [side_pos j]⟩
  set i := Nat.find hex
  have hij : i ≤ j := Nat.find_min' hex (by rw [side_succ]; linarith [side_pos j])
  have hup : side i < 8 * v := by
    have := Nat.find_spec hex
    rw [side_succ] at this; linarith
  have hlow : 4 * v ≤ side i := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · rw [h0]; unfold side; norm_num; linarith
    · have hm := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hm
      exact not_lt.mp hm
  set S := Finset.univ.filter fun m => ‖ParticlePosition X m - y‖ < v
  have hRHS : 0 ≤ 8 ^ u * Locc u j X * N * v ^ u := by
    have := one_le_Locc u j X
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    positivity
  rcases S.eq_empty_or_nonempty with hS | ⟨l, hl⟩
  · rw [hS]; simpa using hRHS
  · have hl' : ‖ParticlePosition X l - y‖ < v := (Finset.mem_filter.mp hl).2
    have hcard := card_le_occ u i l X S fun m hm => by
      have hm' : ‖ParticlePosition X m - y‖ < v := (Finset.mem_filter.mp hm).2
      calc ‖ParticlePosition X m - ParticlePosition X l‖
          = ‖(ParticlePosition X m - y) - (ParticlePosition X l - y)‖ := by congr 1; abel
        _ ≤ ‖ParticlePosition X m - y‖ + ‖ParticlePosition X l - y‖ := norm_sub_le _ _
        _ ≤ side i / 2 := by linarith
    have hocc := occ_le_Locc u hij l X
    have hsi : side i ^ u ≤ (8 * v) ^ u := Real.rpow_le_rpow (side_pos i).le hup.le hu
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hocc0 : 0 ≤ occ u i l X := by
      unfold occ mr
      refine div_nonneg (Finset.sum_nonneg fun m _ => ballBump_nonneg _) ?_
      have := side_pos i; positivity
    calc (S.card : ℝ) ≤ occ u i l X * (N * side i ^ u) := hcard
      _ ≤ Locc u j X * (N * (8 * v) ^ u) := by
          have : 0 ≤ side i ^ u := by have := side_pos i; positivity
          have := one_le_Locc u j X
          gcongr
      _ = 8 ^ u * Locc u j X * N * v ^ u := by
          rw [Real.mul_rpow (by norm_num) hv0.le]; ring

/-- Lattice cell index of `x` relative to `y`, mesh `1/(2(d+1))`. -/
noncomputable def cellIdx (d : ℕ) (y x : OneParticle d) : Fin d → ℤ :=
  fun a => ⌊(x a - y a) * (2 * ((d : ℝ) + 1))⌋

lemma norm_sub_le_of_cellIdx {y x x' : OneParticle d} (h : cellIdx d y x = cellIdx d y x') :
    ‖x - x'‖ ≤ 1 / 2 := by
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 2 * ((d : ℝ) + 1) := ⟨_, rfl⟩
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hM : 0 < M := by rw [hMdef]; positivity
  have hco : ∀ a, |x a - x' a| ≤ 1 / M := by
    intro a
    have ha := congr_fun h a
    simp only [cellIdx, ← hMdef] at ha
    have h1 := Int.floor_le ((x a - y a) * M)
    have h2 := Int.lt_floor_add_one ((x a - y a) * M)
    have h3 := Int.floor_le ((x' a - y a) * M)
    have h4 := Int.lt_floor_add_one ((x' a - y a) * M)
    rw [ha] at h1 h2
    have k1 : (x' a - x a) * M ≤ 1 := by nlinarith
    have k2 : (x a - x' a) * M ≤ 1 := by nlinarith
    rw [abs_le]
    constructor
    · have : x' a - x a ≤ 1 / M := by rw [le_div_iff₀ hM]; linarith
      linarith
    · rw [le_div_iff₀ hM]; linarith
  have hsq : ‖x - x'‖ ^ 2 ≤ (1 / 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ a, ((x - x') a) ^ 2 ≤ ∑ _a : Fin d, (1 / M) ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          have := hco a
          simp only [PiLp.sub_apply]
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = d / M ^ 2 := by simp; ring
      _ ≤ (1 / 2) ^ 2 := by
          rw [div_le_iff₀ (by positivity), hMdef]
          nlinarith
  nlinarith [norm_nonneg (x - x')]

/-- Large radii `v ≤ 4`. -/
lemma pop_large (u : ℝ) (j : ℕ) (X : ParticleConfig d N) (y : OneParticle d) {v : ℝ}
    (hv : v ≤ 4) :
    ((Finset.univ.filter fun i => ‖ParticlePosition X i - y‖ < v).card : ℝ) ≤
      ((16 * ((d : ℝ) + 1)) ^ d) * Locc u j X * N := by
  classical
  set S := Finset.univ.filter fun m => ‖ParticlePosition X m - y‖ < v
  set B : ℤ := 8 * ((d : ℤ) + 1)
  set box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Ico (-B) B
  have hmaps : (S : Set (Fin N)).MapsTo (fun m => cellIdx d y (ParticlePosition X m)) box := by
    intro m hm
    have hm' : ‖ParticlePosition X m - y‖ < v := (Finset.mem_filter.mp hm).2
    simp only [box, Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, Finset.coe_Ico,
      Set.mem_Ico, forall_const]
    intro a
    have hco : |ParticlePosition X m a - y a| < 4 := by
      have := PiLp.norm_apply_le (ParticlePosition X m - y) a
      simp only [PiLp.sub_apply, Real.norm_eq_abs] at this
      linarith
    rw [abs_lt] at hco
    have hM : (0 : ℝ) < 2 * ((d : ℝ) + 1) := by positivity
    simp only [cellIdx, B]
    constructor
    · rw [Int.le_floor]; push_cast; nlinarith
    · rw [Int.floor_lt]; push_cast; nlinarith
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  push_cast
  have hfib : ∀ κ ∈ box, ((S.filter fun m => cellIdx d y (ParticlePosition X m) = κ).card : ℝ) ≤
      Locc u j X * N := by
    intro κ _
    set F := S.filter fun m => cellIdx d y (ParticlePosition X m) = κ
    rcases F.eq_empty_or_nonempty with hF | ⟨l, hl⟩
    · rw [hF]; simp only [Finset.card_empty, Nat.cast_zero]
      have := one_le_Locc u j X
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      positivity
    · have hcard := card_le_occ u 0 l X F fun m hm => by
        have h1 := (Finset.mem_filter.mp hm).2
        have h2 := (Finset.mem_filter.mp hl).2
        have := norm_sub_le_of_cellIdx (h1.trans h2.symm)
        unfold side; simpa using this
      have hocc := occ_le_Locc u (Nat.zero_le j) l X
      unfold side at hcard
      simp only [pow_zero, inv_one, Real.one_rpow, mul_one] at hcard
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
  calc ∑ κ ∈ box, ((S.filter fun m => cellIdx d y (ParticlePosition X m) = κ).card : ℝ)
      ≤ ∑ κ ∈ box, Locc u j X * N := Finset.sum_le_sum hfib
    _ = (box.card : ℝ) * (Locc u j X * N) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((16 * ((d : ℝ) + 1)) ^ d) * Locc u j X * N := by
        have : box.card = (16 * (d + 1)) ^ d := by
          simp only [box, Fintype.card_piFinset, Int.card_Ico, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, B]
          congr 1
          omega
        rw [this]; push_cast; ring

theorem ballPopulationStep : BallPopulationStep := by
  intro d u hu
  refine ⟨8 ^ u * (16 * ((d : ℝ) + 1)) ^ d, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ 8 ^ u := Real.one_le_rpow (by norm_num) hu
    have h2 : (1 : ℝ) ≤ (16 * ((d : ℝ) + 1)) ^ d := one_le_pow₀ (by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith)
    nlinarith
  intro N j X y v hrv hv4
  have hL := one_le_Locc u j X
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hv0 : 0 < v := (side_pos j).trans_le hrv
  have hD : (1 : ℝ) ≤ (16 * ((d : ℝ) + 1)) ^ d := one_le_pow₀ (by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith)
  by_cases hv : v ≤ 1 / 8
  · refine (pop_small u hu j X y hrv hv).trans ?_
    have : 0 ≤ 8 ^ u * Locc u j X * N * v ^ u := by positivity
    calc 8 ^ u * Locc u j X * N * v ^ u ≤ 8 ^ u * Locc u j X * N * v ^ u * (16 * ((d : ℝ) + 1)) ^ d :=
          le_mul_of_one_le_right this hD
      _ = _ := by ring
  · push_neg at hv
    refine (pop_large u j X y hv4).trans ?_
    have h8 : (1 : ℝ) ≤ 8 ^ u * v ^ u := by
      rw [← Real.mul_rpow (by norm_num) hv0.le]
      exact Real.one_le_rpow (by linarith) hu
    have : 0 ≤ (16 * ((d : ℝ) + 1)) ^ d * Locc u j X * N := by positivity
    calc (16 * ((d : ℝ) + 1)) ^ d * Locc u j X * N
        ≤ (16 * ((d : ℝ) + 1)) ^ d * Locc u j X * N * (8 ^ u * v ^ u) :=
          le_mul_of_one_le_right this h8
      _ = _ := by ring

end RieszPoincare.Providers.WholeRmesoDrift
