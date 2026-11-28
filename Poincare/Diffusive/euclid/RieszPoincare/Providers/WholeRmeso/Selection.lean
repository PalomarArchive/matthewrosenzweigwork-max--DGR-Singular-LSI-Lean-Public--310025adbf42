import RieszPoincare.Providers.WholeRmeso.Steps
import RieszPoincare.Providers.WholeRmeso.Basic

set_option autoImplicit false

/-!
# The selection steps of `eq:Rmeso`: centre window, occupation envelope, soft-max, `eq:Rsoft`

Proofs of `CenterWindowStep` (`sec:Rlocal#center-window`, L2919–L2936),
`OccupationEnvelopeStep` (`sec:Rlocal#occupation-envelope`, selection clause L2959–L2961),
`SoftmaxSelectionStep` (`sec:Rlocal#softmax-selection-weights`, L2963–L2991) and, from them,
`RsoftStep` (`eq:Rsoft`, L2992–L2999, pointwise form).

Route notes: the entropy bound `−∑ p log p ≤ log n` is proved from `log x ≤ x − 1` (Gibbs'
inequality against the uniform vector) instead of Jensen; the occupation bound covers a ball of
radius `2^{-i}` by the `≤ 2^d` cells of side `2^{1-i}` meeting it (the source counts the bump
supports with coarser `2r`-cells, L2959–L2961).
-/

open MeasureTheory Real

namespace RieszPoincare.Providers.WholeRmeso

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail

variable {d : ℕ}

/-! ### Caps -/

lemma le_bulkCap (K u : ℝ) (M N j : ℕ) : K * N * side j ^ u ≤ (bulkCap K u M N j : ℝ) := by
  unfold bulkCap
  rw [Nat.cast_max]
  exact le_max_of_le_right (Nat.le_ceil _)

lemma bulkCap_le {K u : ℝ} (hK : 0 ≤ K) (M N j : ℕ) :
    (bulkCap K u M N j : ℝ) ≤ M + 1 + K * N * side j ^ u := by
  unfold bulkCap
  rw [Nat.cast_max]
  have h0 : 0 ≤ K * N * side j ^ u :=
    mul_nonneg (mul_nonneg hK (Nat.cast_nonneg _)) (Real.rpow_nonneg (side_pos j).le _)
  have := Nat.ceil_lt_add_one h0
  refine max_le (by linarith) ?_
  have : (⌈K * N * (((2 : ℝ) ^ j)⁻¹) ^ u⌉₊ : ℝ) < K * N * side j ^ u + 1 := this
  linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]

/-! ### `sec:Rlocal#center-window` -/

lemma norm_le_bracket (x : OneParticle d) : ‖x‖ ≤ bracket x := by
  unfold bracket
  calc ‖x‖ = √(‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ √(1 + ‖x‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)

/-- The centre bound of `sec:Rlocal#center-window`:
`|c| < T + √d r/2 + (u/a) log(1/r)` for a violating cell on `{A ≤ T}`. -/
theorem norm_cellCenter_lt {u K a T : ℝ} {M N j : ℕ} (hu : 0 ≤ u) (hK : 1 ≤ K) (ha : 0 < a)
    (hN : 1 ≤ N) {X : ParticleConfig d N} {κ : Fin d → ℤ} (hA : logMax a X ≤ T)
    (hcap : bulkCap K u M N j < cellCount j κ X) :
    ‖cellCenter (d := d) j κ‖ < T + Real.sqrt d * (side j / 2) + u / a * (j * Real.log 2) := by
  classical
  set c := cellCenter (d := d) j κ
  set ρ := Real.sqrt d * (side j / 2)
  set S := Finset.univ.filter fun i => dyadicIndex j (ParticlePosition X i) = κ with hS
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsu : 0 < side j ^ u := Real.rpow_pos_of_pos (side_pos j) u
  -- the population exceeds `N r^u`
  have hcard : (N : ℝ) * side j ^ u < S.card := by
    have h1 := le_bulkCap K u M N j
    have h2 : (bulkCap K u M N j : ℝ) < cellCount j κ X := by exact_mod_cast hcap
    have h3 : (N : ℝ) * side j ^ u ≤ K * N * side j ^ u := by
      rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hK
    have : (cellCount j κ X : ℝ) = S.card := rfl
    linarith
  -- every particle of the cell has `⟨x⟩ ≥ |c| − ρ`
  have hpt : ∀ i ∈ S, Real.exp (a * (‖c‖ - ρ)) ≤ Real.exp (a * radii X i) := by
    intro i hi
    rw [hS, Finset.mem_filter] at hi
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ ha.le)
    have h1 : ‖ParticlePosition X i - c‖ ≤ ρ := norm_sub_cellCenter_le hi.2
    have h2 : ‖c‖ - ‖ParticlePosition X i‖ ≤ ‖ParticlePosition X i - c‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    have h3 := norm_le_bracket (ParticlePosition X i)
    simp only [radii]
    linarith
  have hW : (S.card : ℝ) * Real.exp (a * (‖c‖ - ρ)) ≤ softmaxNorm a (radii X) := by
    unfold softmaxNorm
    calc (S.card : ℝ) * Real.exp (a * (‖c‖ - ρ)) = ∑ _i ∈ S, Real.exp (a * (‖c‖ - ρ)) := by
          simp
      _ ≤ ∑ i ∈ S, Real.exp (a * radii X i) := Finset.sum_le_sum hpt
      _ ≤ ∑ i, Real.exp (a * radii X i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => (Real.exp_pos _).le
  -- `A ≤ T` gives `W ≤ N e^{aT}`
  have hWpos : 0 < softmaxNorm a (radii X) := softmaxNorm_pos (by omega) a _
  have hlog : Real.log (softmaxNorm a (radii X) / N) ≤ a * T := by
    unfold logMax at hA
    have := mul_le_mul_of_nonneg_left hA ha.le
    rwa [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at this
  have hWle : softmaxNorm a (radii X) ≤ N * Real.exp (a * T) := by
    have := (Real.log_le_iff_le_exp (div_pos hWpos hNpos)).1 hlog
    rwa [div_le_iff₀ hNpos, mul_comm] at this
  -- combine: `r^u e^{a(|c|-ρ)} < e^{aT}`
  have hlt : side j ^ u * Real.exp (a * (‖c‖ - ρ)) < Real.exp (a * T) := by
    have h1 : (N : ℝ) * side j ^ u * Real.exp (a * (‖c‖ - ρ)) <
        S.card * Real.exp (a * (‖c‖ - ρ)) :=
      mul_lt_mul_of_pos_right hcard (Real.exp_pos _)
    have h2 : (N : ℝ) * (side j ^ u * Real.exp (a * (‖c‖ - ρ))) < N * Real.exp (a * T) := by
      rw [← mul_assoc]; linarith
    exact lt_of_mul_lt_mul_left h2 hNpos.le
  rw [Real.rpow_def_of_pos (side_pos j), ← Real.exp_add, Real.exp_lt_exp, log_side] at hlt
  have : a * ‖c‖ < a * (T + ρ + u / a * (j * Real.log 2)) := by
    have e : a * (u / a * (j * Real.log 2)) = u * (j * Real.log 2) := by field_simp
    rw [mul_add, mul_add, e]; nlinarith
  exact lt_of_mul_lt_mul_left this ha.le

theorem centerWindow : CenterWindowStep := by
  intro d u K a T M N j hu hK ha hN X κ hA hcap
  classical
  have hc := norm_cellCenter_lt hu hK.le ha hN hA hcap
  have hρ : Real.sqrt d * (side j / 2) ≤ Real.sqrt d := by
    have := side_le_one j
    have := Real.sqrt_nonneg d
    nlinarith [side_pos j]
  have hW : ‖cellCenter (d := d) j κ‖ ≤ winRad d u a T j := by
    unfold winRad; linarith
  unfold cands
  rw [Finset.mem_filter]
  refine ⟨?_, hW⟩
  rw [Finset.mem_Icc]
  -- `|κ_k + 1/2| ≤ |W| 2^j`
  have hk : ∀ k, |(κ k : ℝ) + 1 / 2| ≤ |winRad d u a T j| * (2 : ℝ) ^ j := by
    intro k
    have h1 := abs_apply_le_norm (cellCenter (d := d) j κ) k
    simp only [cellCenter, PiLp.toLp_apply] at h1
    have h2 : |side j * ((κ k : ℝ) + 1 / 2)| ≤ |winRad d u a T j| :=
      h1.trans (hW.trans (le_abs_self _))
    rw [abs_mul, abs_of_pos (side_pos j)] at h2
    have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j)
    rwa [mul_comm (side j), mul_assoc, side_mul_two_pow, mul_one] at this
  have hceil := Int.le_ceil (|winRad d u a T j| * (2 : ℝ) ^ j)
  constructor
  · intro k
    have := (abs_le.1 (hk k)).1
    show -winIdx d u a T j ≤ κ k
    unfold winIdx
    have : (-(⌈|winRad d u a T j| * (2 : ℝ) ^ j⌉ + 1) : ℝ) ≤ κ k := by linarith
    exact_mod_cast this
  · intro k
    have := (abs_le.1 (hk k)).2
    show κ k ≤ winIdx d u a T j
    unfold winIdx
    have : (κ k : ℝ) ≤ ⌈|winRad d u a T j| * (2 : ℝ) ^ j⌉ + 1 := by linarith
    exact_mod_cast this

/-! ### `sec:Rlocal#occupation-envelope` (selection clause) -/

/-- Neighbours of `x_l` within `2^{-(i+1)}` lie in the `≤ 2^d` level-`i` cells
`∏ₖ {b_k, b_k + 1}`, `b_k = ⌊2^i x_{l,k} − 1/2⌋`. -/
lemma dyadicIndex_mem_of_near {i : ℕ} {x y : OneParticle d} (h : ‖y - x‖ < side (i + 1)) :
    dyadicIndex i y ∈ Fintype.piFinset fun k : Fin d =>
      ({⌊(2 : ℝ) ^ i * x k - 1 / 2⌋, ⌊(2 : ℝ) ^ i * x k - 1 / 2⌋ + 1} : Finset ℤ) := by
  rw [Fintype.mem_piFinset]
  intro k
  have hk : |y k - x k| < side (i + 1) := by
    have := abs_apply_le_norm (y - x) k
    simp only [PiLp.sub_apply] at this
    linarith
  have hs : side (i + 1) * (2 : ℝ) ^ i = 1 / 2 := by
    have := side_mul_two_pow (i + 1)
    rw [pow_succ] at this; linarith
  have h2i : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  have hb : |(2 : ℝ) ^ i * y k - (2 : ℝ) ^ i * x k| < 1 / 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos h2i, ← hs, mul_comm (side (i + 1))]
    exact mul_lt_mul_of_pos_left hk h2i
  set t := (2 : ℝ) ^ i * x k - 1 / 2
  set yy := (2 : ℝ) ^ i * y k
  have hyt : t ≤ yy := by rw [abs_lt] at hb; simp only [t, yy]; linarith
  have hyt' : yy < t + 1 := by rw [abs_lt] at hb; simp only [t, yy]; linarith
  have f1 : ⌊t⌋ ≤ ⌊yy⌋ := Int.floor_mono hyt
  have f2 : (⌊yy⌋ : ℝ) < ⌊t⌋ + 2 := by
    have := Int.floor_le yy
    have := Int.lt_floor_add_one t
    linarith
  have f2' : ⌊yy⌋ < ⌊t⌋ + 2 := by exact_mod_cast f2
  have hfin : dyadicIndex i y k = ⌊yy⌋ := rfl
  rw [hfin, Finset.mem_insert, Finset.mem_singleton]
  omega

lemma card_piFinset_pair_le (b : Fin d → ℤ) :
    (Fintype.piFinset fun k : Fin d => ({b k, b k + 1} : Finset ℤ)).card ≤ 2 ^ d := by
  rw [Fintype.card_piFinset]
  calc ∏ k, ({b k, b k + 1} : Finset ℤ).card ≤ ∏ _k : Fin d, 2 :=
        Finset.prod_le_prod' fun k _ => Finset.card_le_two
    _ = 2 ^ d := by simp

/-- Ball populations from the coarser caps:
`#{m : |x_m − x_l| < 2^{-(i+1)}} ≤ 2^d k(2^{-i})` when level `i` complies. -/
lemma card_near_le {N : ℕ} {K u : ℝ} {M : ℕ} {X : ParticleConfig d N} {i : ℕ}
    (hcomp : ∀ κ : Fin d → ℤ, cellCount i κ X ≤ bulkCap K u M N i) (l : Fin N) :
    (Finset.univ.filter fun m =>
        ‖ParticlePosition X m - ParticlePosition X l‖ < side (i + 1)).card ≤
      2 ^ d * bulkCap K u M N i := by
  classical
  set b : Fin d → ℤ := fun k => ⌊(2 : ℝ) ^ i * ParticlePosition X l k - 1 / 2⌋
  set S := Fintype.piFinset fun k : Fin d => ({b k, b k + 1} : Finset ℤ)
  set F := Finset.univ.filter fun m =>
    ‖ParticlePosition X m - ParticlePosition X l‖ < side (i + 1)
  have hmaps : (F : Set (Fin N)).MapsTo (fun m => dyadicIndex i (ParticlePosition X m)) S := by
    intro m hm
    simp only [F, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hm
    exact dyadicIndex_mem_of_near hm
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc ∑ κ ∈ S, (F.filter fun m => dyadicIndex i (ParticlePosition X m) = κ).card
      ≤ ∑ κ ∈ S, bulkCap K u M N i := by
        refine Finset.sum_le_sum fun κ _ => le_trans ?_ (hcomp κ)
        unfold cellCount
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    _ = S.card * bulkCap K u M N i := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ d * bulkCap K u M N i := Nat.mul_le_mul_right _ (card_piFinset_pair_le b)

lemma sum_ballBump_le_card {N : ℕ} (i : ℕ) (l : Fin N) (X : ParticleConfig d N) :
    ∑ m, ballBump d ((2 : ℝ) ^ i • (ParticlePosition X m - ParticlePosition X l)) ≤
      ((Finset.univ.filter fun m =>
        ‖ParticlePosition X m - ParticlePosition X l‖ < side i).card : ℝ) := by
  classical
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  split_ifs with h
  · simpa using ballBump_le_one _
  · push_cast
    by_contra hne
    have hne' : ballBump d ((2 : ℝ) ^ i • (ParticlePosition X m - ParticlePosition X l)) ≠ 0 :=
      fun h0 => hne (le_of_eq h0)
    have := norm_lt_one_of_ballBump_ne_zero hne'
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
    apply h
    have h2 := side_mul_two_pow i
    have hsp := side_pos i
    calc ‖ParticlePosition X m - ParticlePosition X l‖
        = side i * ((2 : ℝ) ^ i * ‖ParticlePosition X m - ParticlePosition X l‖) := by
          rw [← mul_assoc, h2, one_mul]
      _ < side i * 1 := mul_lt_mul_of_pos_left this hsp
      _ = side i := mul_one _

lemma card_filter_le {N : ℕ} (p : Fin N → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ℝ) ≤ N := by
  exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

theorem occupationEnvelope : OccupationEnvelopeStep := by
  intro d u K M N j hu hK hmr X hcomp
  classical
  have hN : 1 ≤ N := by
    by_contra h
    have : N = 0 := by omega
    subst this
    simp [mr] at hmr
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hK2 : 0 ≤ K * 2 ^ u := mul_nonneg hK (Real.rpow_nonneg (by norm_num) u)
  have hC1 : 1 ≤ 2 ^ d * ((M : ℝ) + 1 + K * 2 ^ u) := by
    have : 1 ≤ (M : ℝ) + 1 + K * 2 ^ u := by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    nlinarith
  unfold Locc
  refine max_le hC1 (Real.iSup_le (fun p => ?_) (by linarith))
  obtain ⟨⟨i, hi⟩, l⟩ := p
  have hij : i ≤ j := Nat.lt_succ_iff.1 hi
  simp only
  unfold occ
  have hmri : 1 ≤ mr N u i := hmr.trans (mr_anti hu hij)
  have hmrpos : 0 < mr N u i := by linarith
  rw [div_le_iff₀ hmrpos]
  refine (sum_ballBump_le_card i l X).trans ?_
  cases i with
  | zero =>
    rw [mr_zero]
    have := card_filter_le (N := N)
      (fun m => ‖ParticlePosition X m - ParticlePosition X l‖ < side 0)
    nlinarith
  | succ i' =>
    have hcomp' := hcomp i' (by omega)
    have hcard := card_near_le hcomp' l
    have hcardR : ((Finset.univ.filter fun m =>
        ‖ParticlePosition X m - ParticlePosition X l‖ < side (i' + 1)).card : ℝ) ≤
        2 ^ d * (bulkCap K u M N i' : ℝ) := by exact_mod_cast hcard
    have hcap := bulkCap_le hK M N i' (u := u)
    -- `N r_{i'}^u = 2^u m_{i'+1}`
    have hmr2 : (N : ℝ) * side i' ^ u = 2 ^ u * mr N u (i' + 1) := by
      unfold mr
      rw [side_succ i', Real.mul_rpow (by norm_num) (side_pos _).le]; ring
    have hcap' : (bulkCap K u M N i' : ℝ) ≤ M + 1 + K * 2 ^ u * mr N u (i' + 1) := by
      have : K * N * side i' ^ u = K * 2 ^ u * mr N u (i' + 1) := by
        rw [mul_assoc, hmr2]; ring
      linarith
    calc ((Finset.univ.filter fun m =>
          ‖ParticlePosition X m - ParticlePosition X l‖ < side (i' + 1)).card : ℝ)
        ≤ 2 ^ d * (M + 1 + K * 2 ^ u * mr N u (i' + 1)) := by
          refine hcardR.trans (mul_le_mul_of_nonneg_left hcap' (by positivity))
      _ ≤ 2 ^ d * ((M : ℝ) + 1 + K * 2 ^ u) * mr N u (i' + 1) := by
          have hM : (M : ℝ) + 1 ≤ ((M : ℝ) + 1) * mr N u (i' + 1) :=
            le_mul_of_one_le_right (by positivity) hmri
          nlinarith

/-! ### `sec:Rlocal#softmax-selection-weights` (selection clauses) -/

/-- Gibbs' inequality against the uniform vector: `−∑ p log p ≤ log n`. -/
theorem entropy_le_log_card {ι : Type*} (S : Finset ι) (p : ι → ℝ) (hp : ∀ Q ∈ S, 0 < p Q)
    (h1 : ∑ Q ∈ S, p Q = 1) : -∑ Q ∈ S, p Q * Real.log (p Q) ≤ Real.log S.card := by
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at h1
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  -- `p log(1/(n p)) ≤ p (1/(n p) − 1) = 1/n − p`
  have key : ∀ Q ∈ S, -(p Q * Real.log (p Q)) - p Q * Real.log S.card ≤ 1 / S.card - p Q := by
    intro Q hQ
    have hpQ := hp Q hQ
    have hpos : 0 < 1 / (S.card * p Q) := by positivity
    have hl := Real.log_le_sub_one_of_pos hpos
    rw [one_div, Real.log_inv, Real.log_mul hn.ne' hpQ.ne'] at hl
    have := mul_le_mul_of_nonneg_left hl hpQ.le
    have e : p Q * ((S.card * p Q)⁻¹ - 1) = 1 / S.card - p Q := by field_simp
    rw [e] at this
    linarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_mul, h1, Finset.sum_neg_distrib] at hsum
  have : (S.card : ℝ) * (1 / S.card) = 1 := by field_simp
  linarith

/-- **Soft-max selection**: `∑_Q p_Q x_Q ≥ x_{Q₀} − (log n)/θ`, `p_Q = e^{θ x_Q}/∑ e^{θ x}`. -/
theorem softmax_select {ι : Type*} (S : Finset ι) (x : ι → ℝ) {θ : ℝ} (hθ : 0 < θ) {Q₀ : ι}
    (hQ₀ : Q₀ ∈ S) :
    x Q₀ - Real.log S.card / θ ≤
      ∑ Q ∈ S, Real.exp (θ * x Q) / (∑ Q' ∈ S, Real.exp (θ * x Q')) * x Q := by
  set Z := ∑ Q' ∈ S, Real.exp (θ * x Q')
  have hZ : 0 < Z := Finset.sum_pos (fun Q _ => Real.exp_pos _) ⟨Q₀, hQ₀⟩
  set p : ι → ℝ := fun Q => Real.exp (θ * x Q) / Z
  have hp : ∀ Q ∈ S, 0 < p Q := fun Q _ => div_pos (Real.exp_pos _) hZ
  have hp1 : ∑ Q ∈ S, p Q = 1 := by
    simp only [p]; rw [← Finset.sum_div, div_self hZ.ne']
  have hlog : ∀ Q, Real.log (p Q) = θ * x Q - Real.log Z := fun Q => by
    simp only [p]; rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  have hent := entropy_le_log_card S p hp hp1
  have hid : ∑ Q ∈ S, p Q * Real.log (p Q) = θ * ∑ Q ∈ S, p Q * x Q - Real.log Z := by
    simp_rw [hlog, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul,
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun Q _ => by ring
  have hmax : θ * x Q₀ ≤ Real.log Z := by
    rw [← Real.log_exp (θ * x Q₀)]
    exact Real.log_le_log (Real.exp_pos _)
      (Finset.single_le_sum (f := fun Q => Real.exp (θ * x Q)) (fun _ _ => (Real.exp_pos _).le)
        hQ₀)
  have h3 : θ * (x Q₀ - Real.log S.card / θ) ≤ θ * ∑ Q ∈ S, p Q * x Q := by
    rw [mul_sub, mul_div_cancel₀ _ hθ.ne']; linarith
  exact le_of_mul_le_mul_left h3 hθ

lemma log_card_cands_le (u a T : ℝ) (hu : 0 ≤ u) (ha : 0 < a) (j : ℕ)
    (hne : (cands d u a T j).Nonempty) :
    Real.log (cands d u a T j).card ≤
      d * (Real.log (2 * (|T| + Real.sqrt d + 1 + u / a) + 5) + 2) * JJ j := by
  classical
  set c₁ := |T| + Real.sqrt d + 1 + u / a
  set B := winIdx d u a T j
  set W := winRad d u a T j
  have hc₁ : 0 ≤ c₁ := by positivity
  have hJ := one_le_JJ j
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlog2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  -- `|W| ≤ c₁ J`
  have hW : |W| ≤ c₁ * JJ j := by
    have hua : 0 ≤ u / a := div_nonneg hu ha.le
    have h1 : |W| ≤ |T| + Real.sqrt d + u / a * (j * Real.log 2) + 1 := by
      simp only [W, winRad]
      have := abs_add_le (T + Real.sqrt d + u / a * (j * Real.log 2)) 1
      have := abs_add_le (T + Real.sqrt d) (u / a * (j * Real.log 2))
      have := abs_add_le T (Real.sqrt d)
      rw [abs_of_nonneg (Real.sqrt_nonneg _)] at *
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ u / a * (j * Real.log 2))] at *
      simp only [abs_one] at *
      linarith
    have h2 : u / a * (j * Real.log 2) ≤ u / a * j :=
      mul_le_mul_of_nonneg_left (by nlinarith) hua
    simp only [c₁, JJ]
    nlinarith [Real.sqrt_nonneg d, abs_nonneg T]
  -- `2B + 1 ≤ (2c₁ + 5) J 2^j`
  have hB : (B : ℝ) ≤ |W| * 2 ^ j + 2 := by
    simp only [B, winIdx]; push_cast
    have := Int.ceil_lt_add_one (|W| * (2 : ℝ) ^ j); linarith
  have hB0 : (0 : ℤ) ≤ B := by
    have h : (0 : ℤ) ≤ ⌈|winRad d u a T j| * (2 : ℝ) ^ j⌉ := Int.ceil_nonneg (by positivity)
    show (0 : ℤ) ≤ winIdx d u a T j
    unfold winIdx; omega
  have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hBB : 2 * (B : ℝ) + 1 ≤ (2 * c₁ + 5) * JJ j * 2 ^ j := by
    have : |W| * 2 ^ j ≤ c₁ * JJ j * 2 ^ j := mul_le_mul_of_nonneg_right hW (by positivity)
    nlinarith
  -- card bound
  have hcard : ((cands d u a T j).card : ℝ) ≤ (2 * (B : ℝ) + 1) ^ d := by
    have h1 : (cands d u a T j).card ≤ (Finset.Icc (fun _ : Fin d => -B) fun _ => B).card := by
      unfold cands; exact Finset.card_filter_le _ _
    rw [Pi.card_Icc] at h1
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    have h2 : ((B + 1 - -B).toNat : ℝ) = 2 * (B : ℝ) + 1 := by
      rw [show B + 1 - -B = 2 * B + 1 by ring]
      have : (0 : ℤ) ≤ 2 * B + 1 := by omega
      rw [← Int.cast_natCast, Int.toNat_of_nonneg this]; push_cast; ring
    calc ((cands d u a T j).card : ℝ) ≤ (((B + 1 - -B).toNat ^ d : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ = (2 * (B : ℝ) + 1) ^ d := by push_cast; rw [h2]
  have hcpos : (0 : ℝ) < (cands d u a T j).card := by exact_mod_cast hne.card_pos
  have hc5 : (1 : ℝ) ≤ 2 * c₁ + 5 := by linarith
  calc Real.log (cands d u a T j).card ≤ Real.log ((2 * (B : ℝ) + 1) ^ d) :=
        Real.log_le_log hcpos hcard
    _ = d * Real.log (2 * (B : ℝ) + 1) := Real.log_pow _ _
    _ ≤ d * Real.log ((2 * c₁ + 5) * JJ j * 2 ^ j) := by
        refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hBB) (by positivity)
    _ = d * (Real.log (2 * c₁ + 5) + Real.log (JJ j) + j * Real.log 2) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_pow]
    _ ≤ d * ((Real.log (2 * c₁ + 5) + 2) * JJ j) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : Real.log (JJ j) ≤ JJ j := by
          have := Real.log_le_sub_one_of_pos (JJ_pos j); linarith
        have h2 : (j : ℝ) * Real.log 2 ≤ JJ j := by unfold JJ; nlinarith
        have h3 : 0 ≤ Real.log (2 * c₁ + 5) := Real.log_nonneg hc5
        have h4 : Real.log (2 * c₁ + 5) ≤ Real.log (2 * c₁ + 5) * JJ j :=
          le_mul_of_one_le_right h3 hJ
        nlinarith
    _ = _ := by ring

theorem softmaxSelection : SoftmaxSelectionStep := by
  intro d u a T hu ha
  refine ⟨d * (Real.log (2 * (|T| + Real.sqrt d + 1 + u / a) + 5) + 2), ?_, ?_⟩
  · have : 0 ≤ Real.log (2 * (|T| + Real.sqrt d + 1 + u / a) + 5) :=
      Real.log_nonneg (by
        have := div_nonneg hu.le ha.le; have := abs_nonneg T; have := Real.sqrt_nonneg (d : ℝ)
        linarith)
    positivity
  intro N j hmr X κ₀ hκ₀
  set C := d * (Real.log (2 * (|T| + Real.sqrt d + 1 + u / a) + 5) + 2)
  have hθ : 0 < selTemp N u j := by unfold selTemp; exact div_pos (pow_pos (JJ_pos j) 3) hmr
  have hsel := softmax_select (cands d u a T j) (fun κ => nQ j κ X) hθ hκ₀
  have hlog := log_card_cands_le u a T hu.le ha j ⟨κ₀, hκ₀⟩
  have hJ := JJ_pos j
  have e : Real.log (cands d u a T j).card / selTemp N u j =
      mr N u j * Real.log (cands d u a T j).card / JJ j ^ 3 := by
    unfold selTemp; field_simp
  have hb : mr N u j * Real.log (cands d u a T j).card / JJ j ^ 3 ≤ C * mr N u j / JJ j ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hlog hmr.le
    calc mr N u j * Real.log (cands d u a T j).card * JJ j ^ 2
        ≤ mr N u j * (C * JJ j) * JJ j ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = C * mr N u j * JJ j ^ 3 := by ring
  unfold pQ
  rw [e] at hsel
  linarith

/-! ### `eq:Rsoft` (pointwise) -/

lemma pQ_nonneg (u a T : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) :
    0 ≤ pQ u a T j κ X :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

lemma one_le_mr {N : ℕ} {u η : ℝ} (hN : 1 ≤ N) (hu : 0 ≤ u) (hηu : η * u < 1) {j : ℕ}
    (hr : (N : ℝ) ^ (-η) ≤ side j) : 1 ≤ mr N u j := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have h1 : ((N : ℝ) ^ (-η)) ^ u ≤ side j ^ u :=
    Real.rpow_le_rpow (Real.rpow_nonneg hN0.le _) hr hu
  rw [← Real.rpow_mul hN0.le] at h1
  unfold mr
  calc (1 : ℝ) ≤ (N : ℝ) ^ (1 + -η * u) := Real.one_le_rpow hN1 (by linarith)
    _ = (N : ℝ) * (N : ℝ) ^ (-η * u) := by rw [Real.rpow_add hN0, Real.rpow_one]
    _ ≤ (N : ℝ) * side j ^ u := mul_le_mul_of_nonneg_left h1 hN0.le

theorem rsoft_of_steps (hc : CenterWindowStep) (ho : OccupationEnvelopeStep)
    (hs : SoftmaxSelectionStep) : RsoftStep := by
  intro d u K a T η M hu hK ha hη hηu
  obtain ⟨Cs, hCs0, hCs⟩ := hs d u a T hu ha
  set CKM := 2 ^ d * ((M : ℝ) + 1 + K * 2 ^ u)
  refine ⟨Cs + Real.exp (CKM + 1), by positivity, ?_⟩
  intro N j hN hr X hA hF
  obtain ⟨⟨κ, hκ⟩, hcomp⟩ := hF
  have hmr := one_le_mr hN hu.le hηu hr
  have hmrpos : 0 < mr N u j := by linarith
  have hκc := hc d u K a T M N j hu.le hK ha hN X κ hA hκ
  -- `n_{Q*} ≥ m_r`
  have hn : mr N u j ≤ nQ j κ X := by
    have h1 := le_bulkCap K u M N j
    have h2 : (bulkCap K u M N j : ℝ) < cellCount j κ X := by exact_mod_cast hκ
    have h3 := cellCount_le_nQ j κ X
    have h4 : mr N u j ≤ K * N * side j ^ u := by
      unfold mr; rw [mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _)
        (Real.rpow_nonneg (side_pos j).le _)) hK.le
    linarith
  have hsel := hCs N j hmrpos X κ hκc
  -- `L̃ ≤ C_{K,M} + 1`
  have hL := ho d u K M N j hu.le (by linarith) hmr X hcomp
  have hLs := Lsm_le_Locc_add_one u hN j X
  set P := ∑ κ' ∈ cands d u a T j, pQ u a T j κ' X * nQ j κ' X
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (pQ_nonneg _ _ _ _ _ _) (nQ_nonneg _ _ _)
  have hwsum : ∑ κ' ∈ cands d u a T j, wQ u a T j κ' X * nQ j κ' X =
      Real.exp (-Lsm u j X) * P := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    unfold wQ; ring
  have hexp : P ≤ Real.exp (CKM + 1) * (Real.exp (-Lsm u j X) * P) := by
    rw [← mul_assoc, ← Real.exp_add]
    have : 1 ≤ Real.exp (CKM + 1 + -Lsm u j X) := Real.one_le_exp (by linarith)
    nlinarith
  rw [hwsum]
  set E := Real.exp (CKM + 1)
  set w := Real.exp (-Lsm u j X) * P
  have hJ2 : 0 < JJ j ^ 2 := pow_pos (JJ_pos j) 2
  -- `1 − C_s/J² ≤ m_r^{-1} P ≤ E m_r^{-1} w`
  have h1 : 1 - Cs / JJ j ^ 2 ≤ (mr N u j)⁻¹ * P := by
    rw [inv_mul_eq_div, le_div_iff₀ hmrpos, sub_mul, div_mul_eq_mul_div]
    have : Cs * mr N u j / JJ j ^ 2 = Cs * mr N u j / JJ j ^ 2 := rfl
    linarith
  have h2 : (mr N u j)⁻¹ * P ≤ E * ((mr N u j)⁻¹ * w) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hexp (inv_nonneg.2 hmrpos.le)
  have hw0 : 0 ≤ (mr N u j)⁻¹ * w :=
    mul_nonneg (inv_nonneg.2 hmrpos.le) (mul_nonneg (Real.exp_pos _).le hP0)
  have hE : 0 < E := Real.exp_pos _
  have hCsJ : Cs / JJ j ^ 2 = Cs * (JJ j ^ 2)⁻¹ := div_eq_mul_inv _ _
  have hJi : 0 ≤ (JJ j ^ 2)⁻¹ := inv_nonneg.2 hJ2.le
  nlinarith

theorem rsoft : RsoftStep := rsoft_of_steps centerWindow occupationEnvelope softmaxSelection

end RieszPoincare.Providers.WholeRmeso
