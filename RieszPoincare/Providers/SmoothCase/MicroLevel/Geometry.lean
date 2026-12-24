module

public import RieszPoincare.Providers.SmoothCase.MicroLevel.Assembly

@[expose] public section

set_option autoImplicit false

/-!
# `eq:microsum#tile-geometry` and the half-widths property (L1443–L1457, L1476–L1477)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart).

* `card_ball_le_cells`: a closed sup-ball of radius `v ≤ h/2` (`h = 2^{-n}`) meets at most `5^d`
  level-`n` cells, so it holds at most `5^d k` labels when every level-`n` cell holds `≤ k`.
* `tileGeometry : TileGeometryStmt` (L1446–L1450): on `F(r)` every ball of radius `v ≥ r` holds
  `≤ C (1 + N v^u)` labels (cover it by strictly coarser dyadic cells, which obey their caps).
* `widths_of_tileGeometry : TileGeometryStmt → WidthsStmt` (L1452–L1457, L1476–L1477): the
  widths `w` with an exterior site of `U_T` within `δ = c₀ ℓ/D` of `J_w` form a union of
  intervals of total length `≤ 2δ · #U_T ≤ ℓ/2`; every other width gives permitted data.
  Hence `widthsStmt : WidthsStmt`.
-/

open MeasureTheory Finset Set
open scoped ENNReal

namespace RieszPoincare.Providers.SmoothCase.MicroLevel

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.PeriodicBulk
  RieszPoincare.Providers.PeriodicBulk.Assembly3 RieszPoincare.Providers.PeriodicBulk.Assembly4
  RieszPoincare.Providers.PeriodicBulk.Assembly5

variable {d N : ℕ}

lemma torusIdx_eq_of_cellN {n : ℕ} {z : UnitAddTorus (Fin d)} {x : Fin d → ℕ}
    (h : cellN n z = x) : torusIdx d n z = fun a => (x a : ℤ) + 1 := by
  funext a
  have hm := (circIdx_mem n (z a)).1
  have ha := congrFun h a
  simp only [cellN] at ha
  simp only [torusIdx]
  omega

/-- A closed sup-ball of radius `v ≤ h/2`, `h = 2^{-n}`, holds at most `5^d k` labels if every
level-`n` cell holds at most `k`. -/
lemma card_ball_le_cells (n : ℕ) (X : Configuration d N) (y : UnitAddTorus (Fin d)) {v : ℝ}
    (hv0 : 0 ≤ v) (hv : v ≤ ((2 : ℝ) ^ n)⁻¹ / 2) {m : ℕ}
    (hcap : ∀ κ, cellCount (torusIdx d) n X κ ≤ m) :
    (((univ.filter fun k => ‖X k - y‖ ≤ v).card : ℕ) : ℝ) ≤ 5 ^ d * m := by
  classical
  set h : ℝ := ((2 : ℝ) ^ n)⁻¹ with hh
  have hh0 : 0 < h := by positivity
  set T := univ.filter fun x : Fin d → Fin (2 ^ n) =>
    ‖y - cen n (fun a => (x a : ℕ))‖ ≤ h + v with hT
  set cellOf : (Fin d → Fin (2 ^ n)) → Finset (Fin N) := fun x =>
    univ.filter fun k => cellN n (X k) = fun a => (x a : ℕ) with hcellOf
  have hsub : (univ.filter fun k => ‖X k - y‖ ≤ v) ⊆ T.biUnion cellOf := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    set x : Fin d → Fin (2 ^ n) := fun a => ⟨cellN n (X k) a, cellN_lt n (X k) a⟩
    refine Finset.mem_biUnion.2 ⟨x, ?_, ?_⟩
    · simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : ‖X k - cen n (fun a => (x a : ℕ))‖ < h :=
        norm_sub_cen_lt (fun a => (x a).2) rfl
      calc ‖y - cen n (fun a => (x a : ℕ))‖
          ≤ ‖y - X k‖ + ‖X k - cen n (fun a => (x a : ℕ))‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ v + h := by rw [norm_sub_rev]; linarith
        _ = h + v := add_comm _ _
    · simp only [hcellOf, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
  have hcell : ∀ x, (cellOf x).card ≤ m := by
    intro x
    refine le_trans ?_ (hcap fun a => (x a : ℤ) + 1)
    unfold cellCount
    rw [← Finset.card_filter]
    apply Finset.card_le_card
    intro k hk
    simp only [hcellOf, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact torusIdx_eq_of_cellN hk
  have hTc : (T.card : ℝ) ≤ 5 ^ d := by
    have hc := card_cells_near_le n y (ρ := h + v) (by positivity)
    have e : 2 * (h + v) * 2 ^ n + 2 ≤ 5 := by
      have : h * 2 ^ n = 1 := by rw [hh]; field_simp
      nlinarith
    exact hc.trans (pow_le_pow_left₀ (by positivity) e d)
  calc (((univ.filter fun k => ‖X k - y‖ ≤ v).card : ℕ) : ℝ)
      ≤ ((T.biUnion cellOf).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((∑ x ∈ T, (cellOf x).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ((∑ x ∈ T, m : ℕ) : ℝ) := by exact_mod_cast Finset.sum_le_sum fun x _ => hcell x
    _ = (T.card : ℝ) * m := by rw [Finset.sum_const, smul_eq_mul]; push_cast; ring
    _ ≤ 5 ^ d * m := mul_le_mul_of_nonneg_right hTc (by positivity)

lemma torusCap_le (K : ℝ) (hK : 0 ≤ K) (M N : ℕ) (u : ℝ) (n : ℕ) :
    (torusCap K M N u n : ℝ) ≤ M + 1 + K * N * (((2 : ℝ) ^ n)⁻¹) ^ u := by
  unfold torusCap
  have h0 : 0 ≤ K * N * (((2 : ℝ) ^ n)⁻¹) ^ u := by positivity
  have h1 := Nat.ceil_lt_add_one h0
  rcases le_total M ⌈K * N * (((2 : ℝ) ^ n)⁻¹) ^ u⌉₊ with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

/-- **`eq:microsum#tile-geometry`, populations** (L1446–L1450). -/
theorem tileGeometry : TileGeometryStmt := by
  intro d u K M hu hK
  refine ⟨5 ^ d * (M + 1) + 5 ^ d * K * 4 ^ u + 2 ^ u, by positivity, ?_⟩
  intro N j X hX y v hv
  have hr0 : 0 < ((2 : ℝ) ^ j)⁻¹ := by positivity
  have hv0 : 0 < v := hr0.trans_le hv
  have hvu : 0 ≤ v ^ u := by positivity
  have hcnt : (((univ.filter fun k => ‖X k - y‖ ≤ v).card : ℕ) : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  rcases le_or_gt (1 / 2) v with hbig | hsmall
  · -- the whole torus
    have h1 : (1 : ℝ) ≤ (2 * v) ^ u := Real.one_le_rpow (by linarith) hu.le
    have h2 : (2 * v) ^ u = 2 ^ u * v ^ u := Real.mul_rpow (by norm_num) hv0.le
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h3 : (N : ℝ) ≤ 2 ^ u * (N * v ^ u) := by nlinarith
    have h4 : 0 ≤ (5 ^ d * (M + 1) + 5 ^ d * K * 4 ^ u) * (1 + N * v ^ u) := by positivity
    nlinarith
  · -- a strictly coarser dyadic level `n` with `2v ≤ 2^{-n} < 4v`
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := 1 / (2 * v)) (y := (2 : ℝ))
      (by rw [le_div_iff₀ (by positivity)]; linarith) (by norm_num)
    have hh1 : 2 * v ≤ ((2 : ℝ) ^ n)⁻¹ := by
      rw [le_inv_comm₀ (by positivity) (by positivity)]
      calc ((2 : ℝ) ^ n) ≤ 1 / (2 * v) := hn1
        _ = (2 * v)⁻¹ := one_div _
    have hh2 : ((2 : ℝ) ^ n)⁻¹ < 4 * v := by
      have : (1 : ℝ) < 2 * v * 2 ^ (n + 1) := by
        rw [div_lt_iff₀ (by positivity)] at hn2; linarith
      rw [pow_succ] at this
      rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
      nlinarith
    have hnj : n < j := by
      by_contra hc
      push Not at hc
      have : ((2 : ℝ) ^ n)⁻¹ ≤ ((2 : ℝ) ^ j)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hc)
      linarith
    have hcap : ∀ κ, cellCount (torusIdx d) n X κ ≤ torusCap K M N u n := by
      have := hX.2 n hnj
      simp only [levelViol, not_exists, not_lt] at this
      exact this
    have hball := card_ball_le_cells n X y hv0.le (by linarith) hcap
    have hcapb := torusCap_le K hK M N u n
    have hpow : (((2 : ℝ) ^ n)⁻¹) ^ u ≤ 4 ^ u * v ^ u := by
      rw [← Real.mul_rpow (by norm_num) hv0.le]
      exact Real.rpow_le_rpow (by positivity) hh2.le hu.le
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hK' : K * N * (((2 : ℝ) ^ n)⁻¹) ^ u ≤ K * 4 ^ u * (N * v ^ u) := by
      have := mul_le_mul_of_nonneg_left hpow (mul_nonneg hK hN0)
      nlinarith
    have h5 : (0 : ℝ) ≤ 5 ^ d := by positivity
    have h6 : (torusCap K M N u n : ℝ) ≤ (M + 1) * (1 + N * v ^ u) + K * 4 ^ u * (N * v ^ u) := by
      have : (M + 1 : ℝ) ≤ (M + 1) * (1 + N * v ^ u) := by
        have : 0 ≤ (M + 1 : ℝ) * (N * v ^ u) := by positivity
        nlinarith
      linarith
    have h7 := mul_le_mul_of_nonneg_left h6 h5
    have h8 : 0 ≤ 2 ^ u * (1 + N * v ^ u) := by positivity
    have h9 : 0 ≤ 5 ^ d * K * 4 ^ u := by positivity
    nlinarith

/-- The bad widths: some site of `U_T` lies within `δ` outside `J_w`. -/
def badWidths (X : Configuration d N) (c : UnitAddTorus (Fin d)) (ρU δ : ℝ) : Set ℝ :=
  ⋃ k ∈ (by classical exact univ.filter fun k => ‖X k - c‖ ≤ ρU : Finset (Fin N)),
    Ioo (2 * (‖X k - c‖ - δ)) (2 * ‖X k - c‖)

lemma volume_badWidths_le (X : Configuration d N) (c : UnitAddTorus (Fin d)) {ρU δ B : ℝ}
    (hδ : 0 ≤ δ)
    (hU : (((by classical exact univ.filter fun k => ‖X k - c‖ ≤ ρU : Finset (Fin N)).card : ℕ)
      : ℝ) * (2 * δ) ≤ B) :
    volume (badWidths X c ρU δ) ≤ ENNReal.ofReal B := by
  classical
  unfold badWidths
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc ∑ k ∈ _, volume (Ioo (2 * (‖X k - c‖ - δ)) (2 * ‖X k - c‖))
      = ∑ k ∈ (univ.filter fun k => ‖X k - c‖ ≤ ρU : Finset (Fin N)), ENNReal.ofReal (2 * δ) := by
        refine Finset.sum_congr (by congr) fun k _ => ?_
        rw [Real.volume_Ioo]; congr 1; ring
    _ = ENNReal.ofReal (((univ.filter fun k => ‖X k - c‖ ≤ ρU : Finset (Fin N)).card : ℝ) *
          (2 * δ)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (by convert hU using 3)

lemma permitted_of_not_bad {K : ℝ} {M : ℕ} {u : ℝ} {j : ℕ} {X : Configuration d N}
    (hX : X ∈ firstViol d K M N u j) (c : UnitAddTorus (Fin d)) {w ρU δ nmax : ℝ}
    (hn : ((mobileSet c (w / 2) X).card : ℝ) ≤ nmax) (hw : w ∉ badWidths X c ρU δ) :
    permitted K M N u j c (w / 2) ρU δ nmax X := by
  classical
  refine ⟨hn, ?_, ?_⟩
  · intro k hk hkU
    by_contra hlt
    push Not at hlt
    apply hw
    unfold badWidths
    simp only [Set.mem_iUnion, Set.mem_Ioo]
    refine ⟨k, ?_, ?_, ?_⟩
    · convert (Finset.mem_filter.2 ⟨Finset.mem_univ k, hkU⟩ :
        k ∈ univ.filter fun k => ‖X k - c‖ ≤ ρU)
    · linarith
    · linarith
  · intro i' hi' κ
    have hcap := hX.2 i' hi'
    simp only [levelViol, not_exists, not_lt] at hcap
    refine le_trans ?_ (hcap κ)
    unfold cellCount
    rw [← Finset.card_filter]
    apply Finset.card_le_card
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.2

lemma half_widths {X : Configuration d N} (c : UnitAddTorus (Fin d)) {ℓ ρU δ : ℝ} (hℓ : 0 < ℓ)
    (P : ℝ → Prop) (hP : ∀ w ∈ Icc (3 * ℓ) (4 * ℓ), w ∉ badWidths X c ρU δ → P w)
    (hB : volume (badWidths X c ρU δ) ≤ ENNReal.ofReal (ℓ / 2)) :
    ENNReal.ofReal (ℓ / 2) ≤ volume {w : ℝ | w ∈ Icc (3 * ℓ) (4 * ℓ) ∧ P w} := by
  have hcover : Icc (3 * ℓ) (4 * ℓ) ⊆ {w : ℝ | w ∈ Icc (3 * ℓ) (4 * ℓ) ∧ P w} ∪
      badWidths X c ρU δ := by
    intro w hw
    by_cases hb : w ∈ badWidths X c ρU δ
    · exact Or.inr hb
    · exact Or.inl ⟨hw, hP w hw hb⟩
  have hvol : ENNReal.ofReal (ℓ / 2) + ENNReal.ofReal (ℓ / 2) ≤
      volume {w : ℝ | w ∈ Icc (3 * ℓ) (4 * ℓ) ∧ P w} + ENNReal.ofReal (ℓ / 2) := by
    calc ENNReal.ofReal (ℓ / 2) + ENNReal.ofReal (ℓ / 2) = volume (Icc (3 * ℓ) (4 * ℓ)) := by
          rw [Real.volume_Icc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ ≤ _ := measure_mono hcover
      _ ≤ _ := measure_union_le _ _
      _ ≤ _ := by gcongr
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hvol

/-- **Half the widths give permitted data** from the population bound (L1452–L1457,
L1476–L1477). -/
theorem widths_of_tileGeometry (hTG : TileGeometryStmt) : WidthsStmt := by
  intro d u K αm C_U M hu hK hα0 hα1 hCU
  obtain ⟨C, hC, hpop⟩ := hTG d u K M hu hK
  have hA0 : 0 ≤ C * (C_U / 2) ^ u := by positivity
  refine ⟨1 / (4 * (C * (C_U / 2) ^ u) + 1), C * 2 ^ u, by positivity, by positivity, ?_⟩
  intro N j X hX x
  have hℓ0 : 0 < ell αm j := by rw [ell]; positivity
  have hD1 : 1 ≤ Dpop N u (ell αm j) := by
    rw [Dpop]; have : 0 ≤ (N : ℝ) * ell αm j ^ u := by positivity
    linarith
  have hrℓ : ((2 : ℝ) ^ j)⁻¹ ≤ ell αm j := by
    rw [ell]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num)
      (tileLevel_le hα0.le hα1.le j))
  refine half_widths _ hℓ0 _ (fun w hw hb => permitted_of_not_bad hX _ ?_ hb) ?_
  · -- (i) the mobile count
    have hsub : mobileSet (cen (tileLevel αm j) fun a => (x a : ℕ)) (w / 2) X ⊆
        univ.filter fun k => ‖X k - cen (tileLevel αm j) fun a => (x a : ℕ)‖ ≤ 2 * ell αm j := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (mem_mobileSet.1 hk).trans (by linarith [hw.2])
    have h := hpop N j X hX (cen (tileLevel αm j) fun a => (x a : ℕ)) (2 * ell αm j)
      (by linarith)
    have e : (2 * ell αm j) ^ u = 2 ^ u * ell αm j ^ u := Real.mul_rpow (by norm_num) hℓ0.le
    have h1 : (1 : ℝ) ≤ 2 ^ u := Real.one_le_rpow (by norm_num) hu.le
    have h2 : 0 ≤ (N : ℝ) * ell αm j ^ u := by positivity
    rw [e] at h
    calc ((mobileSet _ (w / 2) X).card : ℝ) ≤ _ := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ C * (1 + N * (2 ^ u * ell αm j ^ u)) := h
      _ ≤ C * (2 ^ u * (1 + N * ell αm j ^ u)) := by gcongr; nlinarith
      _ = C * 2 ^ u * Dpop N u (ell αm j) := by rw [Dpop]; ring
  · -- the bad widths have measure `≤ ℓ/2`
    refine volume_badWidths_le X _ (by positivity) ?_
    have h := hpop N j X hX (cen (tileLevel αm j) fun a => (x a : ℕ)) (C_U * ell αm j / 2)
      (by nlinarith)
    have e : (C_U * ell αm j / 2) ^ u = (C_U / 2) ^ u * ell αm j ^ u := by
      rw [show C_U * ell αm j / 2 = (C_U / 2) * ell αm j by ring]
      exact Real.mul_rpow (by linarith) hℓ0.le
    have h1 : (1 : ℝ) ≤ (C_U / 2) ^ u := Real.one_le_rpow (by linarith) hu.le
    have h2 : 0 ≤ (N : ℝ) * ell αm j ^ u := by positivity
    rw [e] at h
    have hU : (((univ.filter fun k => ‖X k - cen (tileLevel αm j) (fun a => (x a : ℕ))‖ ≤
        C_U * ell αm j / 2).card : ℕ) : ℝ) ≤ C * (C_U / 2) ^ u * Dpop N u (ell αm j) := by
      calc _ ≤ C * (1 + N * ((C_U / 2) ^ u * ell αm j ^ u)) := h
        _ ≤ C * ((C_U / 2) ^ u * (1 + N * ell αm j ^ u)) := by gcongr; nlinarith
        _ = _ := by rw [Dpop]; ring
    set A := C * (C_U / 2) ^ u
    set D := Dpop N u (ell αm j)
    have hD0 : 0 < D := by linarith
    have hδ0 : 0 ≤ 2 * (1 / (4 * A + 1) * ell αm j / D) := by positivity
    have k1 := mul_le_mul_of_nonneg_right hU hδ0
    have k2 : A * D * (2 * (1 / (4 * A + 1) * ell αm j / D)) =
        2 * A / (4 * A + 1) * ell αm j := by field_simp
    have k3 : 2 * A / (4 * A + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have k4 : 2 * A / (4 * A + 1) * ell αm j ≤ ell αm j / 2 := by nlinarith
    convert k1.trans (k2.le.trans k4) using 3

/-- **`WidthsStmt`** (proved). -/
theorem widthsStmt : WidthsStmt := widths_of_tileGeometry tileGeometry

/-- **`eq:microsum` per-level estimate** from the two remaining nodes. -/
theorem microLevel_of_dilute_viol (hAD : ApplyDiluteStmt) (hVP : ViolationProbStmt) :
    Micro.MicroLevelStmt :=
  microLevel_of_parts widthsStmt hAD hVP

end RieszPoincare.Providers.SmoothCase.MicroLevel
