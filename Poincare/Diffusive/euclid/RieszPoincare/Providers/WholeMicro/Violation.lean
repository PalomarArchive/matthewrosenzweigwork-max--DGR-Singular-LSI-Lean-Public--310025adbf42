import RieszPoincare.Providers.WholeMicro.Population

set_option autoImplicit false

/-!
# Conditional violation probability (`sec:Rlocal#micro-violation-probability`, L3283–L3296)

`violationProb : ViolationProbStep`.

Route (source L3288–L3296): a violation of the level-`j` cell `κ'` of the tile means that some
set `A` of `m = k(r) + 1` labels lies in that cell.  With the density bound
`ψ ≤ C₂ Z w^{-dn}` on `Q^n`, the event `{y_a ∈ cell κ' ∀ a ∈ A}` has weight
`≤ C₂ Z (r/w)^{dm}`; the union over the `(ℓ/r)^d` cells of the tile and the `C(n, m)` subsets
gives `C₂ Z (ℓ/r)^d (n (r/w)^d)^m/m! ≤ C₂ Z (ℓ/r)^d b^m`, `b = e n (r/w)^d/m`, and
`n/m ≤ C₁(1 + 1/K)(ℓ/r)^u` ("using both the floor and the power cap") gives
`b ≤ e C₁ (1 + 1/K)(r/ℓ)^{d-u}`; with the base `≤ 1` and `m ≥ M`, `b^m ≤ b^M`.
Proof-route deviation (constants only): the density bound enters once (pointwise bound of the
whole conditional density) rather than per label via Jensen.
-/

open MeasureTheory Real Set
open scoped ENNReal

namespace RieszPoincare.Providers.WholeMicro

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
  RieszPoincare.Providers.WholeRmeso

variable {d : ℕ}

open Classical in
/-- The coordinate box of configurations with the labels of `A` in the level-`j` cell `κ'`
(side `r`) and all labels in the closed cube of side `w` about `c`. -/
def violBox (n : ℕ) (c : OneParticle d) (w r : ℝ) (κ' : Fin d → ℤ) (A : Finset (Fin n)) :
    Set (ParticleConfig d n) :=
  {Y | ∀ p : Fin n × Fin d, Y p ∈ (if p.1 ∈ A then Icc ((κ' p.2 : ℝ) * r) (((κ' p.2 : ℝ) + 1) * r)
    else Icc (c p.2 - w / 2) (c p.2 + w / 2))}

open Classical in
lemma volume_violBox (n : ℕ) (c : OneParticle d) {w r : ℝ} (hw : 0 ≤ w) (hr : 0 ≤ r)
    (κ' : Fin d → ℤ) (A : Finset (Fin n)) :
    volume (violBox n c w r κ' A) = ENNReal.ofReal ((r ^ d) ^ A.card * (w ^ d) ^ (n - A.card)) := by
  set I : Fin n × Fin d → Set ℝ := fun p => if p.1 ∈ A then
    Icc ((κ' p.2 : ℝ) * r) (((κ' p.2 : ℝ) + 1) * r) else Icc (c p.2 - w / 2) (c p.2 + w / 2)
  have hset : violBox n c w r κ' A = (WithLp.ofLp) ⁻¹' (Set.univ.pi I) := by
    ext Y; simp [violBox, I]
  have hI : ∀ p, volume (I p) = ENNReal.ofReal (if p.1 ∈ A then r else w) := by
    intro p
    simp only [I]
    split_ifs
    · rw [Real.volume_Icc]; congr 1; ring
    · rw [Real.volume_Icc]; congr 1; ring
  rw [hset, (PiLp.volume_preserving_ofLp (Fin n × Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ => by simp only [I]; split_ifs <;> exact measurableSet_Icc).nullMeasurableSet,
    volume_pi_pi]
  simp_rw [hI]
  rw [← ENNReal.ofReal_prod_of_nonneg fun p _ => by split_ifs <;> assumption]
  congr 1
  rw [Fintype.prod_prod_type]
  have : ∀ a : Fin n, ∏ _t : Fin d, (if a ∈ A then r else w) = if a ∈ A then r ^ d else w ^ d := by
    intro a; split_ifs <;> simp
  simp_rw [this]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  congr 2
  rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
  simp [Finset.filter_mem_eq_inter]

/-- The level-`j` cells of the level-`i` tile `κ`. -/
noncomputable def subCells (i j : ℕ) (κ : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun t => Finset.Ico (κ t * 2 ^ (j - i)) (κ t * 2 ^ (j - i) + 2 ^ (j - i))

lemma card_subCells (i j : ℕ) (κ : Fin d → ℤ) : (subCells i j κ).card = (2 ^ (j - i)) ^ d := by
  unfold subCells
  rw [Fintype.card_piFinset]
  simp only [Int.card_Ico, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1

lemma mem_subCells {i j : ℕ} (hij : i ≤ j) {x : OneParticle d} :
    dyadicIndex j x ∈ subCells i j (dyadicIndex i x) := by
  unfold subCells
  rw [Fintype.mem_piFinset]
  intro t
  have hq : (2 : ℝ) ^ j = (2 : ℝ) ^ (j - i) * (2 : ℝ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hij]
  set q : ℤ := 2 ^ (j - i)
  have hq0 : (0 : ℝ) < (q : ℝ) := by simp only [q]; push_cast; positivity
  have hqR : ((q : ℤ) : ℝ) = (2 : ℝ) ^ (j - i) := by simp only [q]; push_cast; rfl
  set y := (2 : ℝ) ^ i * x t
  have e : (2 : ℝ) ^ j * x t = (q : ℝ) * y := by rw [hqR, hq]; simp only [y]; ring
  have f1 := Int.floor_le y
  have f2 := Int.lt_floor_add_one y
  simp only [dyadicIndex]
  rw [e, Finset.mem_Ico]
  constructor
  · rw [Int.le_floor]; push_cast
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left f1 hq0.le
  · rw [Int.floor_lt]; push_cast
    have : (q : ℝ) * y < (q : ℝ) * (⌊y⌋ + 1) := mul_lt_mul_of_pos_left f2 hq0
    linarith

lemma side_div_side {i j : ℕ} (hij : i ≤ j) : side i / side j = ((2 ^ (j - i) : ℕ) : ℝ) := by
  unfold side
  have hq : (2 : ℝ) ^ j = (2 : ℝ) ^ (j - i) * (2 : ℝ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hij]
  rw [hq]; push_cast; field_simp

/-- The covering of the violation event by coordinate boxes. -/
lemma viol_subset {N n i j : ℕ} (hij : i ≤ j) {K u : ℝ} {M : ℕ} (κ : Fin d → ℤ)
    (c : OneParticle d) (w : ℝ) :
    boxSet n c (w / 2) ∩ {Y | ∃ κ' : Fin d → ℤ, bulkCap K u M N j <
        (by classical exact (Finset.univ.filter fun a => dyadicIndex j (ParticlePosition Y a) = κ' ∧
          dyadicIndex i (ParticlePosition Y a) = κ).card)} ⊆
      ⋃ κ' ∈ subCells i j κ, ⋃ A ∈ Finset.powersetCard (bulkCap K u M N j + 1) Finset.univ,
        violBox n c w (side j) κ' A := by
  classical
  rintro Y ⟨hQ, κ', hκ'⟩
  set F := Finset.univ.filter fun a => dyadicIndex j (ParticlePosition Y a) = κ' ∧
    dyadicIndex i (ParticlePosition Y a) = κ
  have hF : bulkCap K u M N j < F.card := by convert hκ'
  obtain ⟨A, hAF, hAc⟩ := Finset.exists_subset_card_eq (show bulkCap K u M N j + 1 ≤ F.card from hF)
  obtain ⟨a₀, ha₀⟩ : F.Nonempty := Finset.card_pos.1 (by omega)
  have ha₀' := (Finset.mem_filter.1 ha₀).2
  have hκ'm : κ' ∈ subCells i j κ := by
    rw [← ha₀'.1, ← ha₀'.2]; exact mem_subCells hij
  refine Set.mem_biUnion hκ'm (Set.mem_biUnion (x := A) (Finset.mem_powersetCard.2
    ⟨Finset.subset_univ _, hAc⟩) ?_)
  intro p
  have hcoord : ∀ a t, (ParticlePosition Y a) t = Y (a, t) := fun a t => by
    simp [ParticlePosition]
  simp only
  split_ifs with hpA
  · have hp := (Finset.mem_filter.1 (hAF hpA)).2.1
    have hk := congrFun hp p.2
    simp only [dyadicIndex] at hk
    rw [hcoord] at hk
    have f1 := Int.floor_le ((2 : ℝ) ^ j * Y (p.1, p.2))
    have f2 := Int.lt_floor_add_one ((2 : ℝ) ^ j * Y (p.1, p.2))
    rw [hk] at f1 f2
    have hs := side_mul_two_pow j
    have hsp := side_pos j
    have e : Y p = side j * ((2 : ℝ) ^ j * Y (p.1, p.2)) := by
      rw [← mul_assoc, hs, one_mul]
    refine ⟨?_, ?_⟩
    · rw [e, mul_comm (κ' p.2 : ℝ)]; exact mul_le_mul_of_nonneg_left f1 hsp.le
    · rw [e, mul_comm ((κ' p.2 : ℝ) + 1)]; exact mul_le_mul_of_nonneg_left f2.le hsp.le
  · have hk := hQ p.1 p.2
    rw [hcoord, abs_le] at hk
    exact ⟨by linarith [hk.1], by linarith [hk.2]⟩

/-- `C(n, m) ρ^m ≤ (e n ρ/m)^m` for `m ≥ 1`, `ρ ≥ 0`. -/
lemma choose_mul_pow_le (n m : ℕ) (hm : 1 ≤ m) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (n.choose m : ℝ) * ρ ^ m ≤ (Real.exp 1 * n * ρ / m) ^ m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (n.choose m : ℝ) ≤ (n : ℝ) ^ m / m.factorial := Nat.choose_le_pow_div m n
  have h2 : (m : ℝ) ^ m / m.factorial ≤ Real.exp m := Real.pow_div_factorial_le_exp _ hm0.le m
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hmm : (0 : ℝ) < (m : ℝ) ^ m := by positivity
  calc (n.choose m : ℝ) * ρ ^ m ≤ (n : ℝ) ^ m / m.factorial * ρ ^ m :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (n * ρ / m) ^ m * ((m : ℝ) ^ m / m.factorial) := by
        rw [div_pow, mul_pow]; field_simp
    _ ≤ (n * ρ / m) ^ m * Real.exp m := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (Real.exp 1 * n * ρ / m) ^ m := by
        rw [show Real.exp (m : ℝ) = Real.exp 1 ^ m by rw [← Real.exp_nat_mul, mul_one]]
        rw [← mul_pow]; congr 1; ring

/-- **`sec:Rlocal#micro-violation-probability`** (L3283–L3296). -/
theorem violationProb : ViolationProbStep := by
  classical
  intro d u K M hu hK hM C₁ C₂ hC₁ hC₂
  set C' := Real.exp 1 * C₁ * (1 + K⁻¹) with hC'
  have hC'0 : 0 ≤ C' := by positivity
  refine ⟨max 1 (max C₂ C'), le_max_left _ _, ?_⟩
  intro N n i j hij κ c w hw hn hbase ψ hψm hψ0 hdens
  set C := max 1 (max C₂ C') with hCdef
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCC₂ : C₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCC' : C' ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  set r := side j
  set ℓ := side i
  have hr0 : 0 < r := side_pos j
  have hℓ0 : 0 < ℓ := side_pos i
  have hrℓ : r ≤ ℓ := side_anti hij
  have hw0 : 0 < w := by linarith
  set Q := boxSet (d := d) n c (w / 2)
  set Z := ∫ Y in Q, ψ Y
  have hZ0 : 0 ≤ Z := integral_nonneg fun Y => hψ0 Y
  set k := bulkCap K u M N j
  set m := k + 1
  have hkM : M ≤ k := le_max_left _ _
  have hm1 : 1 ≤ m := by omega
  have hwn : (0 : ℝ) < (w ^ d) ^ n := by positivity
  -- pointwise bound of `ψ` on `Q`
  have hψb : ∀ Y ∈ Q, ψ Y ≤ C₂ * Z / (w ^ d) ^ n := by
    intro Y hY
    rw [le_div_iff₀ hwn, mul_comm]; exact hdens Y hY
  -- the event and its volume
  set Ev := Q ∩ {Y | ∃ κ' : Fin d → ℤ, bulkCap K u M N j <
        (Finset.univ.filter fun a => dyadicIndex j (ParticlePosition Y a) = κ' ∧
          dyadicIndex i (ParticlePosition Y a) = κ).card}
  set V₁ : ℝ := (r ^ d) ^ m * (w ^ d) ^ (n - m)
  have hV₁ : 0 ≤ V₁ := by positivity
  set T := subCells i j κ
  have hvol : volume Ev ≤ ENNReal.ofReal ((T.card : ℝ) * ((n.choose m : ℝ) * V₁)) := by
    refine (measure_mono (viol_subset (N := N) (K := K) (u := u) (M := M) hij κ c w)).trans ?_
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hin : ∀ κ' ∈ T, volume (⋃ A ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
        violBox n c w r κ' A) ≤ ENNReal.ofReal ((n.choose m : ℝ) * V₁) := by
      intro κ' _
      refine (measure_biUnion_finset_le _ _).trans (le_of_eq ?_)
      have hA : ∀ A ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
          volume (violBox n c w r κ' A) = ENNReal.ofReal V₁ := by
        intro A hA
        rw [volume_violBox n c hw0.le hr0.le, (Finset.mem_powersetCard.1 hA).2]
      rw [Finset.sum_congr rfl hA, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    refine (Finset.sum_le_sum hin).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _ : (0 : ℝ) ≤ (T.card : ℝ)), ENNReal.ofReal_natCast]
  have hEvfin : volume Ev < ⊤ := hvol.trans_lt ENNReal.ofReal_lt_top
  have hreal : volume.real Ev ≤ (T.card : ℝ) * ((n.choose m : ℝ) * V₁) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hvol
  have hint : ∫ Y in Ev, ψ Y ≤ C₂ * Z / (w ^ d) ^ n * volume.real Ev := by
    have h := norm_setIntegral_le_of_norm_le_const hEvfin (f := ψ) (fun Y hY => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 Y)]; exact hψb Y hY.1)
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h)
  -- the combinatorial factor
  set ρ := (r / w) ^ d with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hchoose : (n.choose m : ℝ) * V₁ ≤ (w ^ d) ^ n * ((n.choose m : ℝ) * ρ ^ m) := by
    rcases lt_or_ge n m with hnm | hnm
    · rw [Nat.choose_eq_zero_of_lt hnm]; simp
    · have e : V₁ = (w ^ d) ^ n * ρ ^ m := by
        simp only [V₁, ρ]
        rw [div_pow, div_pow, ← pow_sub_mul_pow (w ^ d) hnm]
        field_simp
      rw [e]; ring_nf; exact le_refl _
  set b := Real.exp 1 * n * ρ / m with hb
  have hb0 : 0 ≤ b := by positivity
  have hcb := choose_mul_pow_le n m hm1 hρ0
  -- `b ≤ C'(r/ℓ)^{d-u}`
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hlr : 1 ≤ ℓ / r := (one_le_div hr0).2 hrℓ
  have hlru : 1 ≤ (ℓ / r) ^ u := Real.one_le_rpow hlr hu.le
  have hnm : (n : ℝ) ≤ C₁ * (1 + K⁻¹) * (ℓ / r) ^ u * m := by
    have hcap : K * N * r ^ u ≤ (k : ℝ) := le_bulkCap K u M N j
    have hkm : (k : ℝ) ≤ m := by exact_mod_cast Nat.le_succ k
    have e1 : (N : ℝ) * ℓ ^ u = N * r ^ u * (ℓ / r) ^ u := by
      rw [Real.div_rpow hℓ0.le hr0.le]; field_simp
    have h1 : (N : ℝ) * r ^ u ≤ K⁻¹ * m := by
      have h0 : K * ((N : ℝ) * r ^ u) ≤ m := by
        calc K * ((N : ℝ) * r ^ u) = K * N * r ^ u := by ring
          _ ≤ k := hcap
          _ ≤ m := hkm
      calc (N : ℝ) * r ^ u = K⁻¹ * (K * (N * r ^ u)) := by field_simp
        _ ≤ K⁻¹ * m := mul_le_mul_of_nonneg_left h0 (inv_nonneg.2 hK.le)
    have h2 : (1 : ℝ) ≤ m * (ℓ / r) ^ u :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm1) hlru
    calc (n : ℝ) ≤ C₁ * mEll N u ℓ := hn
      _ = C₁ * (1 + N * r ^ u * (ℓ / r) ^ u) := by rw [mEll, e1]
      _ ≤ C₁ * (m * (ℓ / r) ^ u + K⁻¹ * m * (ℓ / r) ^ u) := by
          refine mul_le_mul_of_nonneg_left (add_le_add h2 ?_) hC₁
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = C₁ * (1 + K⁻¹) * (ℓ / r) ^ u * m := by ring
  have hρle : ρ ≤ (r / ℓ) ^ d := by
    refine pow_le_pow_left₀ (by positivity) ?_ d
    exact div_le_div_of_nonneg_left hr0.le hℓ0 (by linarith)
  have hexp : (ℓ / r) ^ u * (r / ℓ) ^ d = (r / ℓ) ^ ((d : ℝ) - u) := by
    rw [← inv_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
    ring_nf
  have hbC : b ≤ C * (r / ℓ) ^ ((d : ℝ) - u) := by
    have h1 : b ≤ Real.exp 1 * (C₁ * (1 + K⁻¹) * (ℓ / r) ^ u * m) * (r / ℓ) ^ d / m := by
      simp only [b]
      refine div_le_div_of_nonneg_right ?_ hm0.le
      exact mul_le_mul (mul_le_mul_of_nonneg_left hnm (Real.exp_pos 1).le) hρle hρ0
        (by positivity)
    have h2 : Real.exp 1 * (C₁ * (1 + K⁻¹) * (ℓ / r) ^ u * m) * (r / ℓ) ^ d / m =
        C' * ((ℓ / r) ^ u * (r / ℓ) ^ d) := by
      simp only [C']; field_simp
    rw [h2, hexp] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hCC' (by positivity))
  have hb1 : b ≤ 1 := hbC.trans hbase
  have hbm : b ^ m ≤ (C * (r / ℓ) ^ ((d : ℝ) - u)) ^ M :=
    (pow_le_pow_of_le_one hb0 hb1 (by omega : M ≤ m)).trans (pow_le_pow_left₀ hb0 hbC M)
  have hT : (T.card : ℝ) = (ℓ / r) ^ d := by
    simp only [T]; rw [card_subCells, side_div_side hij]; push_cast; rfl
  -- assemble
  calc ∫ Y in Ev, ψ Y ≤ C₂ * Z / (w ^ d) ^ n * volume.real Ev := hint
    _ ≤ C₂ * Z / (w ^ d) ^ n * ((T.card : ℝ) * ((w ^ d) ^ n * ((n.choose m : ℝ) * ρ ^ m))) := by
        refine mul_le_mul_of_nonneg_left (hreal.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hchoose (Nat.cast_nonneg _)
    _ = C₂ * Z * (T.card : ℝ) * ((n.choose m : ℝ) * ρ ^ m) := by field_simp
    _ ≤ C₂ * Z * (T.card : ℝ) * b ^ m := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa [b] using hcb
    _ ≤ C * Z * (ℓ / r) ^ d * (C * (r / ℓ) ^ ((d : ℝ) - u)) ^ M := by
        rw [hT]
        have : 0 ≤ (ℓ / r) ^ d := by positivity
        have h1 : C₂ * Z * (ℓ / r) ^ d ≤ C * Z * (ℓ / r) ^ d :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC₂ hZ0) this
        exact mul_le_mul h1 hbm (pow_nonneg hb0 _) (by positivity)
    _ = C * (ℓ / r) ^ d * (C * (r / ℓ) ^ ((d : ℝ) - u)) ^ M * Z := by ring

end RieszPoincare.Providers.WholeMicro
