module

public import RieszPoincare.Providers.SmoothCase.MicroLevel.ViolProb

@[expose] public section

set_option autoImplicit false

/-!
# `eq:microsum#violation-probability`: the node (L1496–L1506)

INTERNAL PROVIDER STATEMENT: `violationProb : ViolationProbStmt`, and with it
`microLevel_of_dilute : ApplyDiluteStmt → MicroLevelStmt`,
`microsum_of_dilute : ApplyDiluteStmt → MicrosumStmt`.

Route: on the fibre the density bound gives `ψ ≤ C₂ Z / |J_w|^n`; the violation event lies in the
union, over the `r`-subcubes `Q` of the tile and the `k(r)+1`-subsets of the mobile labels, of
`{Y_T ∈ Q^T}`, of volume `≤ C(n, k+1) |Q|^{k+1} |J_w|^{n-k-1}`; `∑_Q |Q|^{k+1} ≤ r^{dk} ℓ^d`;
`C(n,k+1) (r/w)^{d(k+1)} ≤ (eB)^{k+1} ≤ (eB)^M` with `B = C₁(1+1/K)(r/ℓ)^{d-u}`, `eB ≤ 1` for
large `N` since `r/ℓ ≤ r^{1-α} ≤ N^{-η(1-α)}`.
-/

open MeasureTheory Finset Set Filter
open scoped ENNReal Topology

namespace RieszPoincare.Providers.SmoothCase.MicroLevel

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.PeriodicBulk
  RieszPoincare.Providers.PeriodicBulk.Assembly3 RieszPoincare.Providers.PeriodicBulk.Assembly4
  RieszPoincare.Providers.PeriodicBulk.Assembly5

lemma exists_N0 {Cb a : ℝ} (hCb : 0 ≤ Cb) (ha : 0 < a) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Cb * (N : ℝ) ^ (-a) ≤ 1 := by
  refine ⟨⌈(Cb + 1) ^ (1 / a)⌉₊ + 1, by omega, fun N hN => ?_⟩
  have hN1 : (⌈(Cb + 1) ^ (1 / a)⌉₊ : ℝ) + 1 ≤ N := by exact_mod_cast hN
  have hx : (Cb + 1) ^ (1 / a) ≤ (N : ℝ) := (Nat.le_ceil _).trans (by linarith)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN1
  have hNa : Cb + 1 ≤ (N : ℝ) ^ a := by
    have := Real.rpow_le_rpow (by positivity) hx ha.le
    rwa [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ ha.ne', Real.rpow_one] at this
  rw [Real.rpow_neg hNpos.le]
  have hpos : 0 < (N : ℝ) ^ a := by positivity
  rw [← div_eq_mul_inv, div_le_one hpos]
  linarith

/-- The fibre bound: density, volume of the violation event and the final arithmetic. -/
lemma viol_fibre_bound {d N : ℕ} {K : ℝ} {M' : ℕ} {u : ℝ} {j i : ℕ} (x : Fin d → Fin (2 ^ i))
    {S : Finset (Fin N)} {X : Configuration d N} {w C₂ P : ℝ} (hw0 : 0 < w)
    (hρ : ((2 : ℝ) ^ i)⁻¹ ≤ w / 2) (hC₂ : 0 ≤ C₂) (hP : 0 ≤ P)
    (hext : ∀ k ∉ S, w / 2 < ‖X k - cen i fun a => (x a : ℕ)‖)
    {ψ : Configuration d N → ℝ} (hψm : Measurable ψ) (hψ0 : ∀ Y, 0 ≤ ψ Y)
    (hdens : ∀ Y ∈ mobileEvent S (cen i fun a => (x a : ℕ)) (w / 2),
      (w ^ d) ^ S.card * ψ Y ≤
        C₂ * ∫ Y' in mobileEvent S (cen i fun a => (x a : ℕ)) (w / 2), ψ Y')
    (hbin : (S.card.choose (torusCap K M' N u j + 1) : ℝ) *
      ((((2 : ℝ) ^ j)⁻¹ / w) ^ d) ^ (torusCap K M' N u j + 1) ≤ P) :
    ∫ Y in mobileEvent S (cen i fun a => (x a : ℕ)) (w / 2) ∩
        {Y | tileViol K M' N u j i x (blockMerge S X Y)}, ψ Y ≤
      C₂ * (∫ Y in mobileEvent S (cen i fun a => (x a : ℕ)) (w / 2), ψ Y) *
        ((((2 : ℝ) ^ i)⁻¹ / ((2 : ℝ) ^ j)⁻¹) ^ d * P) := by
  have hEm : MeasurableSet (mobileEvent S (cen i fun a => (x a : ℕ)) (w / 2)) := by
    have e' : mobileEvent S (cen i fun a => (x a : ℕ)) (w / 2) =
        ⋂ k ∈ S, {Y : Configuration d N | ‖Y k - cen i (fun a => (x a : ℕ))‖ ≤ w / 2} := by
      ext Y; simp [mobileEvent]
    rw [e']
    exact MeasurableSet.biInter S.countable_toSet fun k _ => measurableSet_le
      ((continuous_norm.comp ((continuous_apply k).sub continuous_const)).measurable)
      measurable_const
  have hAm : MeasurableSet {Y : Configuration d N | tileViol K M' N u j i x (blockMerge S X Y)} :=
    (measurableSet_tileViol K M' N u j i x).preimage (measurable_blockMerge_right S X)
  have hZ0 : 0 ≤ ∫ Y in mobileEvent S (cen i fun a => (x a : ℕ)) (w / 2), ψ Y :=
    setIntegral_nonneg hEm fun Y _ => hψ0 Y
  have hwn : 0 < (w ^ d) ^ S.card := by positivity
  have hL0 : 0 ≤ C₂ * (∫ Y in mobileEvent S (cen i fun a => (x a : ℕ)) (w / 2), ψ Y) /
      (w ^ d) ^ S.card := by positivity
  have hb : ∀ Y ∈ mobileEvent S (cen i fun a => (x a : ℕ)) (w / 2) ∩
      {Y | tileViol K M' N u j i x (blockMerge S X Y)},
      ψ Y ≤ C₂ * (∫ Y in mobileEvent S (cen i fun a => (x a : ℕ)) (w / 2), ψ Y) /
        (w ^ d) ^ S.card := by
    intro Y hY
    rw [le_div_iff₀ hwn, mul_comm]
    exact hdens Y hY.1
  have hvol := volume_violation_le (K := K) (M := M') (u := u) (j := j) x hw0.le hρ hext
  have hint := setIntegral_le_of_bound (hEm.inter hAm) hψm hψ0 hL0 hb hvol (by positivity)
  refine hint.trans ?_
  exact viol_final_arith hw0 (by positivity) (by positivity) hZ0 hC₂ hP (by omega) hbin
    (fun h => by rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero])

/-- The binomial input `n (r/w)^d ≤ B m` (L1497–L1499). -/
lemma viol_count_bound {N : ℕ} {n cap : ℕ} {d : ℕ} {r ℓ w u e K C₁ : ℝ} (hr0 : 0 < r)
    (hrℓ : r ≤ ℓ) (hℓw : ℓ ≤ w) (hu0 : 0 < u) (he : (d : ℝ) = u + e) (hK : 0 < K)
    (hC₁ : 0 ≤ C₁) (hn : (n : ℝ) ≤ C₁ * (1 + N * ℓ ^ u)) (hcapK : K * N * r ^ u ≤ cap) :
    (n : ℝ) * (r / w) ^ d ≤ C₁ * (1 + 1 / K) * (r / ℓ) ^ e * ((cap + 1 : ℕ) : ℝ) := by
  have hℓ0 : 0 < ℓ := hr0.trans_le hrℓ
  have hq0 : 0 < r / ℓ := div_pos hr0 hℓ0
  have hq1 : r / ℓ ≤ 1 := (div_le_one hℓ0).2 hrℓ
  have hqu : (r / ℓ) ^ u ≤ 1 := Real.rpow_le_one hq0.le hq1 hu0.le
  have hqu0 : 0 ≤ (r / ℓ) ^ u := Real.rpow_nonneg hq0.le u
  have hqe0 : 0 ≤ (r / ℓ) ^ e := Real.rpow_nonneg hq0.le e
  have hru0 : 0 ≤ r ^ u := Real.rpow_nonneg hr0.le u
  have hlu : ℓ ^ u * (r / ℓ) ^ u = r ^ u := by
    rw [← Real.mul_rpow hℓ0.le hq0.le]; congr 1; field_simp
  have hm1 : (1 : ℝ) ≤ ((cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 cap
  have hNr : (N : ℝ) * r ^ u ≤ ((cap + 1 : ℕ) : ℝ) / K := by
    rw [le_div_iff₀ hK]; push_cast; nlinarith
  have hD : (n : ℝ) * (r / ℓ) ^ u ≤ C₁ * ((r / ℓ) ^ u + N * r ^ u) := by
    have := mul_le_mul_of_nonneg_right hn hqu0
    calc _ ≤ C₁ * (1 + N * ℓ ^ u) * (r / ℓ) ^ u := this
      _ = C₁ * ((r / ℓ) ^ u + N * (ℓ ^ u * (r / ℓ) ^ u)) := by ring
      _ = _ := by rw [hlu]
  have h3 : C₁ * ((r / ℓ) ^ u + N * r ^ u) ≤ C₁ * (1 + ((cap + 1 : ℕ) : ℝ) / K) := by gcongr
  have h4 : 1 + ((cap + 1 : ℕ) : ℝ) / K ≤ (1 + 1 / K) * ((cap + 1 : ℕ) : ℝ) := by
    rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]; linarith
  have hnu : (n : ℝ) * (r / ℓ) ^ u ≤ C₁ * (1 + 1 / K) * ((cap + 1 : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left h4 hC₁
    linarith
  have hrw : (r / w) ^ d ≤ (r / ℓ) ^ d :=
    pow_le_pow_left₀ (div_pos hr0 (hℓ0.trans_le hℓw)).le
      (div_le_div_of_nonneg_left hr0.le hℓ0 hℓw) d
  have hsplit : (r / ℓ) ^ d = (r / ℓ) ^ u * (r / ℓ) ^ e := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hq0, he]
  calc (n : ℝ) * (r / w) ^ d ≤ (n : ℝ) * (r / ℓ) ^ d := by gcongr
    _ = ((n : ℝ) * (r / ℓ) ^ u) * (r / ℓ) ^ e := by rw [hsplit]; ring
    _ ≤ (C₁ * (1 + 1 / K) * ((cap + 1 : ℕ) : ℝ)) * (r / ℓ) ^ e := by gcongr
    _ = _ := by ring

/-- `(r/ℓ)^e ≤ N^{-η(1-α)e}` for retained `r ≤ N^{-η}` (L1503: "for all large `N`"). -/
lemma ratio_rpow_le {N : ℕ} {r ℓ αm η e : ℝ} (hN : 0 < (N : ℝ)) (hr0 : 0 < r)
    (hℓlo : r ^ αm ≤ ℓ) (hα1 : αm < 1) (he : 0 ≤ e) (hr : r ≤ (N : ℝ) ^ (-η)) :
    (r / ℓ) ^ e ≤ (N : ℝ) ^ (-(η * (1 - αm) * e)) := by
  have hrq : r / ℓ ≤ r ^ (1 - αm) := by
    rw [Real.rpow_sub hr0, Real.rpow_one]
    exact div_le_div_of_nonneg_left hr0.le (Real.rpow_pos_of_pos hr0 _) hℓlo
  have hℓ0 : 0 < ℓ := (Real.rpow_pos_of_pos hr0 _).trans_le hℓlo
  have hrN : r ^ (1 - αm) ≤ (N : ℝ) ^ (-(η * (1 - αm))) := by
    calc r ^ (1 - αm) ≤ ((N : ℝ) ^ (-η)) ^ (1 - αm) :=
          Real.rpow_le_rpow hr0.le hr (by linarith)
      _ = _ := by rw [← Real.rpow_mul hN.le]; ring_nf
  calc (r / ℓ) ^ e ≤ ((N : ℝ) ^ (-(η * (1 - αm)))) ^ e :=
        Real.rpow_le_rpow (by positivity) (hrq.trans hrN) he
    _ = _ := by rw [← Real.rpow_mul hN.le]; ring_nf

/-- **`eq:microsum#violation-probability`** (L1496–L1506). -/
theorem violationProb : ViolationProbStmt := by
  intro d s K M hs0 hsd hK hM z η hz0 hzη C₁ C₂ hC₁ hC₂
  have hη0 : 0 < η := hz0.trans hzη
  have hα0 : 0 < z / η := div_pos hz0 hη0
  have hα1 : z / η < 1 := by rw [div_lt_one hη0]; exact hzη
  have he0 : 0 < (d : ℝ) - (d + s) / 2 := by linarith
  have hu0 : 0 < ((d : ℝ) + s) / 2 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hCb0 : 0 ≤ Real.exp 1 * (C₁ * (1 + 1 / K)) := by positivity
  obtain ⟨N₀, hN₀1, hN₀⟩ := exists_N0 hCb0 (a := η * (1 - z / η) * ((d : ℝ) - (d + s) / 2))
    (mul_pos (mul_pos hη0 (by linarith)) he0)
  refine ⟨max C₂ (Real.exp 1 * (C₁ * (1 + 1 / K))), le_max_of_le_left hC₂, N₀, ?_⟩
  intro N hN j hr x w hw S hS X hext ψ hψm hψ0 hdens
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hℓlo, -⟩ := ell_bounds hα0.le j
  have hrℓ : ((2 : ℝ) ^ j)⁻¹ ≤ ell (z / η) j :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (tileLevel_le hα0.le hα1.le j))
  have hℓ0 : 0 < ell (z / η) j := by rw [ell]; positivity
  have hw3 : 3 * ell (z / η) j ≤ w := hw.1
  have hqe := ratio_rpow_le (ℓ := ell (z / η) j) hNpos (by positivity) hℓlo hα1 he0.le hr
  have hBe : Real.exp 1 * (C₁ * (1 + 1 / K)) *
      (((2 : ℝ) ^ j)⁻¹ / ell (z / η) j) ^ ((d : ℝ) - (d + s) / 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hqe hCb0).trans (hN₀ N hN)
  have hcapK : K * N * (((2 : ℝ) ^ j)⁻¹) ^ (((d : ℝ) + s) / 2) ≤
      (torusCap K M N (((d : ℝ) + s) / 2) j : ℝ) := by
    unfold torusCap
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hMcap : M ≤ torusCap K M N (((d : ℝ) + s) / 2) j + 1 := by
    have : M ≤ torusCap K M N (((d : ℝ) + s) / 2) j := by unfold torusCap; exact le_max_left _ _
    omega
  have hq0 : 0 < ((2 : ℝ) ^ j)⁻¹ / ell (z / η) j := div_pos (by positivity) hℓ0
  have hcnt := viol_count_bound (N := N) (n := S.card) (d := d) (r := ((2 : ℝ) ^ j)⁻¹)
    (ℓ := ell (z / η) j) (w := w) (u := ((d : ℝ) + s) / 2) (e := (d : ℝ) - (d + s) / 2)
    (by positivity) hrℓ (by linarith) hu0 (by ring) hK hC₁ hS hcapK
  have hbin := choose_mul_pow_le (n := S.card) (m := torusCap K M N ((d + s) / 2) j + 1) (M := M)
    (pow_nonneg (div_pos (by positivity) (by linarith : (0 : ℝ) < w)).le d)
    (mul_nonneg (mul_nonneg hC₁ (by have := one_div_pos.2 hK; linarith))
      (Real.rpow_nonneg hq0.le _)) hMcap hcnt
    (by rw [← mul_assoc]; exact hBe)
  have hmain := viol_fibre_bound x (by linarith) (by rw [← ell]; linarith) hC₂ (by positivity)
    hext hψm hψ0 hdens hbin
  refine hmain.trans ?_
  have hmax : Real.exp 1 * (C₁ * (1 + 1 / K) *
      (((2 : ℝ) ^ j)⁻¹ / ell (z / η) j) ^ ((d : ℝ) - (d + s) / 2)) ≤
      max C₂ (Real.exp 1 * (C₁ * (1 + 1 / K))) *
        (((2 : ℝ) ^ j)⁻¹ / ell (z / η) j) ^ ((d : ℝ) - (d + s) / 2) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hpow := pow_le_pow_left₀ (by positivity) hmax M
  have hZ0 : 0 ≤ ∫ Y in mobileEvent S (cen (tileLevel (z / η) j) fun a => (x a : ℕ)) (w / 2),
      ψ Y := setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun Y => hψ0 Y)
  have h1 := mul_le_mul_of_nonneg_left hpow
    (by positivity : (0 : ℝ) ≤ (ell (z / η) j / ((2 : ℝ) ^ j)⁻¹) ^ d)
  have h2 : C₂ ≤ max C₂ (Real.exp 1 * (C₁ * (1 + 1 / K))) := le_max_left _ _
  rw [show ell (z / η) j = ((2 : ℝ) ^ tileLevel (z / η) j)⁻¹ from rfl] at h1 ⊢
  calc _ ≤ max C₂ (Real.exp 1 * (C₁ * (1 + 1 / K))) *
        (∫ Y in mobileEvent S (cen (tileLevel (z / η) j) fun a => (x a : ℕ)) (w / 2), ψ Y) *
        ((((2 : ℝ) ^ tileLevel (z / η) j)⁻¹ / ((2 : ℝ) ^ j)⁻¹) ^ d *
          (max C₂ (Real.exp 1 * (C₁ * (1 + 1 / K))) *
            (((2 : ℝ) ^ j)⁻¹ / ((2 : ℝ) ^ tileLevel (z / η) j)⁻¹) ^
              ((d : ℝ) - (d + s) / 2)) ^ M) := by
        gcongr
    _ = _ := by ring

/-- **`eq:microsum` per-level estimate** from the one remaining node `ApplyDiluteStmt`. -/
theorem microLevel_of_dilute (hAD : ApplyDiluteStmt) : Micro.MicroLevelStmt :=
  microLevel_of_dilute_viol hAD violationProb

/-- **`eq:microsum`** from the one remaining node `ApplyDiluteStmt`. -/
theorem microsum_of_dilute (hAD : ApplyDiluteStmt) : MicrosumStmt :=
  Micro.microsum_of_level (microLevel_of_dilute hAD)

end RieszPoincare.Providers.SmoothCase.MicroLevel
