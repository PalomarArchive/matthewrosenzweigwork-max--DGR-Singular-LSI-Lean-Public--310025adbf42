module

/-
One oriented cell pair of `prop:periodic-bulk#local-block-gradient` (App. A, L4823–L4856).

INTERNAL PROVIDER STATEMENT (no frozen counterpart); not presented as the node.

`term_bound`: for the level-`(J+m)` cell `C = C_w` (centre `c`), a cell `C' ∼ C` (equal or the
`+e_a` neighbour), a tag `i`, and the integrated cell double over admissible exteriors,
`∫_{Y adm} ∫_C∫_{C'} |Δf|² dν_Y dν_Y dP ≤ ∑_{j ≤ m_*} ∑_{S ∋ i, |S| ≤ m_*+1}
   4 D₀ (4ρ_j)^d C_b (2ρ_j)² ∫_{A_{j,S}} ∑_{k∈S} |∇_k f|² dP`,
with `ρ_j = 3^j · 2l`, `A_{j,S} = extEvent ∩ blockBoxEvent` (the conditions retained by the
source: `S^c` admissible and outside `3Q_j`, `X_S ∈ Q_j^S`). It chains `slot_cell` (item (ii)),
`select` (items (iii), (iv)), `cube_step` (`ν_Y(Q) ≤ D₀|Q|`, `E_μ[Var_{μ_i}] ≤ Var_μ`) and
`block_step` with the block Poincaré inequality `hBP` (`block_poincare_torus`, whose premises
`hl2`, `hAD`, `hΓ` are discharged here from `8·3^{m_*+1} ≤ D₁ = 2^m`, item (v)).
The hypotheses `hcube` and `hBP` are the specialisations of the audited `tagLaw_cube_le` and
`block_poincare_torus` (instantiated by the consumer `local_block_gradient`).
-/
public import RieszPoincare.Providers.PeriodicBulk.Assembly5.SlotCell
public import RieszPoincare.Providers.PeriodicBulk.Assembly3.Pigeonhole

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly5

open MeasureTheory Finset
open scoped ENNReal
open RieszPoincare.Providers.PeriodicBulk RieszPoincare.Providers.PeriodicBulk.Assembly2
  RieszPoincare.Providers.PeriodicBulk.Assembly3 RieszPoincare.Providers.PeriodicBulk.Assembly4
  RieszPoincare.Providers.BulkCube RieszPoincare.Providers.TorusCrs

variable {d : ℕ}

/-- The cell `κ` itself (`none`) or its `+e_a` neighbour (`some a`). -/
def nbr (κ : Fin d → ℕ) : Option (Fin d) → (Fin d → ℕ)
  | none => κ
  | some a => Function.update κ a (κ a + 1)

lemma norm_cen_nbr_le (j : ℕ) (κ : Fin d → ℕ) (o : Option (Fin d)) :
    ‖cen j (nbr κ o) - cen j κ‖ ≤ ((2 : ℝ) ^ j)⁻¹ := by
  cases o with
  | none => simp only [nbr, sub_self, norm_zero]; positivity
  | some a => exact norm_cen_succ_le j κ a

lemma fieldConst_nonneg {s u K : ℝ} (hs : 0 < s) (hsu : s < u) (hK : 0 ≤ K) (M : ℕ) :
    0 ≤ fieldConst d s u K M := by
  have h1 : 1 < (2 : ℝ) ^ s := Real.one_lt_rpow (by norm_num) hs
  have h2 : (2 : ℝ) ^ (s - u) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  unfold fieldConst
  refine mul_nonneg (by positivity) (add_nonneg (div_nonneg (by positivity) (by linarith))
    (div_nonneg hK (by linarith)))

/-- `β N⁻¹ c l^{-s} ≤ B c T^s` for `l ≥ l₀ = h/T`, `h ≥ N^{-1/s}` (L4855, `al^{-s} ≤ BD₁^s`). -/
lemma coupling_le {s c B β N T h l₀ l : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (hβ : 0 ≤ β) (hβB : β ≤ B)
    (hN : 0 < N) (hT : 0 < T) (hl₀ : 0 < l₀) (hTl : h = T * l₀) (hJ : N ^ (-(1 / s)) ≤ h)
    (hl : l₀ ≤ l) : β * N⁻¹ * c * l ^ (-s) ≤ B * c * T ^ s := by
  have h0 : 0 < h := by rw [hTl]; positivity
  have h1 : l ^ (-s) ≤ l₀ ^ (-s) := Real.rpow_le_rpow_of_nonpos hl₀ hl (by linarith)
  have h2 : h ^ (-s) ≤ N := by
    have := Real.rpow_le_rpow_of_nonpos (by positivity) hJ (by linarith : -s ≤ 0)
    rwa [← Real.rpow_mul hN.le, show -(1 / s) * -s = 1 by field_simp, Real.rpow_one] at this
  have h3 : l₀ ^ (-s) = T ^ s * h ^ (-s) := by
    have : l₀ = h * T⁻¹ := by rw [hTl]; field_simp
    rw [this, Real.mul_rpow h0.le (by positivity), Real.inv_rpow hT.le, Real.rpow_neg hT.le,
      inv_inv, mul_comm]
  have hTs : 0 ≤ T ^ s := by positivity
  calc β * N⁻¹ * c * l ^ (-s) ≤ β * N⁻¹ * c * l₀ ^ (-s) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = β * c * T ^ s * (N⁻¹ * h ^ (-s)) := by rw [h3]; ring
    _ ≤ β * c * T ^ s * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [inv_mul_le_iff₀ hN]; linarith
    _ ≤ B * c * T ^ s := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβB hc) hTs

lemma measurableSet_forall_mem {N : ℕ} (S : Finset (Fin N)) (i : Fin N)
    {Q : Set (UnitAddTorus (Fin d))} (hQ : MeasurableSet Q) :
    MeasurableSet {X : Configuration d N | ∀ k ∈ S, k ≠ i → X k ∈ Q} := by
  have h : {X : Configuration d N | ∀ k ∈ S, k ≠ i → X k ∈ Q} =
      ⋂ k, {X : Configuration d N | k ∈ S → k ≠ i → X k ∈ Q} := by
    ext X; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  refine MeasurableSet.iInter fun k => ?_
  by_cases hk : k ∈ S ∧ k ≠ i
  · have : {X : Configuration d N | k ∈ S → k ≠ i → X k ∈ Q} = (fun X => X k) ⁻¹' Q := by
      ext X; simp [hk.1, hk.2]
    rw [this]; exact (measurable_pi_apply k) hQ
  · have : {X : Configuration d N | k ∈ S → k ≠ i → X k ∈ Q} = Set.univ := by
      ext X; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro h1 h2; exact absurd ⟨h1, h2⟩ hk
    rw [this]; exact MeasurableSet.univ

/-- **One block `(j, S)`** (L4843–L4856): `cube_step` followed by `block_step`. -/
theorem block_term (hd : 2 ≤ d) {s κ u K : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ)) (hκ : 0 < κ)
    (hsu : s < u) (hK : 0 ≤ K) (M : ℕ) {B ql qh : ℝ} (hql : 0 < ql) {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hgb : ∀ z : UnitAddTorus (Fin d), |RieszKernel d s κ 0 z| ≤ Cg * (1 + ‖z‖ ^ (-s)))
    {D₀ Cb : ℝ} (hCb : 0 ≤ Cb) {n J m : ℕ}
    (hJ : ((n + 1 : ℕ) : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ J)⁻¹)
    (hJ' : ((2 : ℝ) ^ J)⁻¹ < 2 * ((n + 1 : ℕ) : ℝ) ^ (-(1 / s)))
    (hm8 : (8 : ℝ) * 3 ^ (mStar d u K M + 1) ≤ 2 ^ m)
    {β : ℝ} (hβ : 0 ≤ β) (hβB : β ≤ B) {q : UnitAddTorus (Fin d) → ℝ} (hqm : Measurable q)
    (hq : ∀ x, ql ≤ q x ∧ q x ≤ qh) (hq1 : ∫ x, q x = 1)
    (hcube : ∀ (i : Fin (n + 1)) (X : Configuration d (n + 1)) (c : UnitAddTorus (Fin d)) (r : ℝ),
      0 ≤ r → tagLaw (RieszKernel d s κ 0) q β i X {x | ‖x - c‖ < r} ≤
        ENNReal.ofReal (D₀ * (2 * r) ^ d))
    {f : Configuration d (n + 1) → ℝ} (hf : f ∈ SmoothCore d (n + 1))
    (hBP : ∀ S : Finset (Fin (n + 1)), S.card ≤ mStar d u K M + 1 → ∀ X : Configuration d (n + 1),
      ∀ l : ℝ, 0 < l → l ≤ 1 / 2 → ∀ b L : Fin d → ℝ, (∀ a, l / 2 ≤ L a ∧ L a ≤ l) →
      β * ((n + 1 : ℕ) : ℝ)⁻¹ * localCoeff d s κ * l ^ (-s) ≤
        B * localCoeff d s κ * ((2 : ℝ) ^ m) ^ s →
      (∀ y ∈ boxConfig (n := S.card) b L,
        |β * ((n + 1 : ℕ) : ℝ)⁻¹ * crossSum (RieszKernel d s κ 0) S X y| ≤
          B * ((mStar d u K M + 1 : ℕ) : ℝ) *
            (Cg * (1 + ((2 : ℝ) ^ m) ^ s * fieldConst d s u K M))) →
        ∫ Y in blockBoxEvent S b L, (f (blockMerge S X Y) -
            (∫ Y' in blockBoxEvent S b L, f (blockMerge S X Y') *
              GibbsWeight (RieszKernel d s κ 0) q β (blockMerge S X Y')) /
            ∫ Y' in blockBoxEvent S b L,
              GibbsWeight (RieszKernel d s κ 0) q β (blockMerge S X Y')) ^ 2 *
            GibbsWeight (RieszKernel d s κ 0) q β (blockMerge S X Y) ≤
          Cb * l ^ 2 * ∫ Y in blockBoxEvent S b L,
            (∑ k ∈ S, ∑ a : Fin d, (CoordinateGradient f (blockMerge S X Y) (k, a)) ^ 2) *
              GibbsWeight (RieszKernel d s κ 0) q β (blockMerge S X Y))
    (i : Fin (n + 1)) (c : UnitAddTorus (Fin d)) (j : ℕ) (hjm : j ≤ mStar d u K M)
    (S : Finset (Fin (n + 1))) (hiS : i ∈ S) (hcard : S.card ≤ mStar d u K M + 1) :
    ∫⁻ X, ((extEvent J K M u S c (3 ^ j * (2 * ((2 : ℝ) ^ (J + m))⁻¹)) ∩
        {X : Configuration d (n + 1) | ∀ k ∈ S, k ≠ i → X k ∈ cubeAt c (3 ^ j * (2 * ((2 : ℝ) ^ (J + m))⁻¹))}) ∩
        {X | X i ∈ cubeAt c (3 ^ j * (2 * ((2 : ℝ) ^ (J + m))⁻¹))}).indicator
        (cellPsi (RieszKernel d s κ 0) q β i f (cubeAt c (3 ^ j * (2 * ((2 : ℝ) ^ (J + m))⁻¹)))) X
        ∂(CanonicalLaw (RieszKernel d s κ 0) q β) ≤
      4 * ENNReal.ofReal (D₀ * (2 * (2 * (3 ^ j * (2 * ((2 : ℝ) ^ (J + m))⁻¹)))) ^ d) *
        (ENNReal.ofReal (Cb * (2 * (3 ^ j * (2 * ((2 : ℝ) ^ (J + m))⁻¹))) ^ 2) *
          ∫⁻ X, (extEvent J K M u S c (3 ^ j * (2 * ((2 : ℝ) ^ (J + m))⁻¹)) ∩
              blockBoxEvent S (fun a => cRep c a - (3 ^ j * (2 * ((2 : ℝ) ^ (J + m))⁻¹)))
                (fun _ => 2 * (3 ^ j * (2 * ((2 : ℝ) ^ (J + m))⁻¹)))).indicator
            (fun X => ENNReal.ofReal (∑ k ∈ S, ∑ a : Fin d, (CoordinateGradient f X (k, a)) ^ 2)) X
            ∂(CanonicalLaw (RieszKernel d s κ 0) q β)) := by
  classical
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  set g := RieszKernel d s κ 0 with hgdef
  set P := CanonicalLaw (N := n + 1) g q β with hPdef
  set mS := mStar d u K M with hmS
  set l₀ : ℝ := ((2 : ℝ) ^ (J + m))⁻¹ with hl₀def
  set h : ℝ := ((2 : ℝ) ^ J)⁻¹ with hhdef
  set T : ℝ := (2 : ℝ) ^ m with hTdef
  set r : ℝ := 2 * l₀ with hrdef
  have hl₀ : 0 < l₀ := by positivity
  have hT1 : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hTl : h = T * l₀ := by
    simp only [hhdef, hTdef, hl₀def, pow_add]; field_simp
  have hh1 : h ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hNpos : 0 < n + 1 := Nat.succ_pos n
  have hNr : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hNpos
  -- standing facts
  have hgm : Measurable g := Assembly.measurable_rieszKernel hd κ hs.le hsd hκ
  obtain ⟨c₀, hc₀, hL⟩ := RieszL1Foundation d hd s κ hs.le hsd hκ
  have hgeven : ∀ x, g (-x) = g x := (hL 0 le_rfl).2.2.2.1
  have hgl : ∀ x, -c₀ ≤ g x := (hL 0 le_rfl).2.2.2.2.1
  have hq0 : ∀ x, 0 ≤ q x := fun x => hql.le.trans (hq x).1
  have hqi : Integrable q (volume : Measure (UnitAddTorus (Fin d))) := by
    by_contra hc; rw [integral_undef hc] at hq1; exact zero_ne_one hq1
  have hq1' : 0 < ∫ x, q x := by rw [hq1]; exact one_pos
  obtain ⟨-, hfm, ⟨Mf, hMf⟩, -, ⟨Me, hMe⟩⟩ := Assembly.smoothCore_lift hf
  have hWb := gibbsWeight_le (N := n + 1) g q hc₀ hgl (fun x => ⟨hq0 x, (hq x).2⟩) hβ
  have hWm : Measurable (GibbsWeight (N := n + 1) g q β) :=
    RieszPoincare.Providers.TorusKernel.gibbsWeight_measurable g q hgm hqm β
  have hB0 : 0 ≤ B := hβ.trans hβB
  have hcs : 0 < localCoeff d s κ := localCoeff_pos d s κ hs hsd hκ
  have h3mS : (3 : ℝ) ^ (mS + 1) * r ≤ h := by
    rw [hTl, hrdef]
    have : (3 : ℝ) ^ (mS + 1) * 2 ≤ T := by
      have h8 := hm8; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) (mS + 1)]
    nlinarith
  set A' : Set (Configuration d (n + 1)) :=
    extEvent J K M u S c (3 ^ j * r) ∩ {X | ∀ k ∈ S, k ≠ i → X k ∈ cubeAt c (3 ^ j * r)} with hA'def
  have hA'm : MeasurableSet A' :=
    (measurableSet_extEvent J K M u S c _).inter
      (measurableSet_forall_mem S i (measurableSet_cubeAt c _))
  -- geometry of the block
  set ρj : ℝ := 3 ^ j * r with hρj
  have hρj0 : 0 < ρj := by positivity
  set Q := cubeAt c ρj with hQ
  set bv : Fin d → ℝ := fun a => cRep c a - ρj with hbv
  set Lv : Fin d → ℝ := fun _ => 2 * ρj with hLv
  set E := blockBoxEvent S bv Lv with hE
  set ext := extEvent J K M u S c ρj with hext
  have hset : A' ∩ {X | X i ∈ Q} = ext ∩ E := by
    ext X
    simp only [hA'def, Set.mem_inter_iff, Set.mem_ofPred_eq, hE, hbv, hLv,
      mem_blockBoxEvent_cube S c ρj X]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun k hk => ?_⟩
      by_cases hki : k = i
      · exact hki ▸ h3
      · exact h2 k hk hki
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun k hk _ => h2 k hk⟩, h2 i hiS⟩
  -- Step C: the tag in the cube
  have hνQ : ∀ X, tagLaw g q β i X Q ≤ ENNReal.ofReal (D₀ * (2 * (2 * ρj)) ^ d) := by
    intro X
    refine (measure_mono fun x hx => ?_).trans (hcube i X c (2 * ρj) (by positivity))
    have := norm_sub_le_of_mem_cubeAt hρj0.le hx
    simp only [Set.mem_ofPred_eq]; linarith
  have hA'i : ∀ X y, Function.update X i y ∈ A' ↔ X ∈ A' := by
    intro X y
    exact and_congr (update_mem_extEvent J K M u hiS c ρj X y)
      (forall₂_congr fun k _ => imp_congr_right fun hki => by rw [Function.update_of_ne hki])
  have hstepC := cube_step g q hgm hgeven c₀ hc₀ hgl hqm hq0 hqi hq1' β hβ i
    (measurableSet_cubeAt c ρj) hA'm hA'i hνQ hfm
    (measurable_bmean S bv Lv hWm hfm) (fun X y => bmean_update hiS bv Lv _ f X y)
  -- Step D: the block Poincaré inequality
  set G : Configuration d (n + 1) → ℝ := fun Z => ∑ k ∈ S, ∑ a : Fin d,
    (CoordinateGradient f Z (k, a)) ^ 2 with hGdef
  have hGm : Measurable G := Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun a _ =>
    (measurable_coordinateGradient_apply hf (k, a)).pow_const 2
  have hG0 : ∀ Z, 0 ≤ G Z := fun Z => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    sq_nonneg _
  have hGb : ∀ Z, G Z ≤ Me := fun Z => (blockGradient_le f S Z).trans (hMe Z)
  have hl2 : 2 * ρj ≤ 1 / 2 := by
    have h1 : (3 : ℝ) ^ j ≤ 3 ^ mS := pow_le_pow_right₀ (by norm_num) hjm
    have h2 : l₀ ≤ T⁻¹ := by
      rw [show l₀ = h * T⁻¹ by rw [hTl]; field_simp]
      exact mul_le_of_le_one_left (by positivity) hh1
    have h3 : (8 : ℝ) * 3 ^ mS ≤ T := by
      have h8 := hm8
      have : (3 : ℝ) ^ mS ≤ 3 ^ (mS + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hT0 : 0 < T := by positivity
    have h4 : (8 : ℝ) * 3 ^ mS * T⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hT0]; linarith
    simp only [hρj, hrdef]
    have : 2 * (3 ^ j * (2 * l₀)) ≤ 4 * 3 ^ mS * T⁻¹ := by
      have := mul_le_mul h1 h2 hl₀.le (by positivity)
      nlinarith
    linarith
  have hP : ∀ X ∈ ext, ∫ Y in E, (f (blockMerge S X Y) -
        bmean S bv Lv (GibbsWeight g q β) f X) ^ 2 * GibbsWeight g q β (blockMerge S X Y) ≤
      Cb * (2 * ρj) ^ 2 * ∫ Y in E, G (blockMerge S X Y) * GibbsWeight g q β (blockMerge S X Y) := by
    intro X hX
    refine hBP S hcard X (2 * ρj) (by positivity) hl2 bv Lv (fun a => ⟨by simp [hLv]; linarith,
      le_rfl⟩) ?_ ?_
    · refine coupling_le hs hcs.le hβ hβB hNr (by positivity) hl₀ hTl hJ ?_
      simp only [hρj, hrdef]
      nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 3) (by norm_num) (n := j)]
    · intro y hy
      refine (cross_le_of_ext hs hsu hK hCg hgb hNpos hJ hβ hβB S X c hX hl₀ hT1 hTl.le ?_ y hy).trans ?_
      · simp only [hρj, hrdef]
        nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 3) (by norm_num) (n := j)]
      · have hF : 0 ≤ Cg * (1 + T ^ s * fieldConst d s u K M) :=
          mul_nonneg hCg (by have := fieldConst_nonneg (d := d) hs hsu hK M; positivity)
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hB0) hF
        exact_mod_cast hcard
  have hstepD := block_step g q hgm c₀ hc₀ hgl hqm hq0 hq1' β hβ S bv Lv hWb hfm hMf hGm hG0 hGb
    (measurableSet_extEvent J K M u S c ρj) (blockMerge_mem_extEvent J K M u S c ρj)
    (by positivity : 0 ≤ Cb * (2 * ρj) ^ 2) hP
  -- combine
  calc ∫⁻ X, (A' ∩ {X | X i ∈ Q}).indicator (cellPsi g q β i f Q) X ∂P
      ≤ 4 * ENNReal.ofReal (D₀ * (2 * (2 * ρj)) ^ d) * ∫⁻ X, (A' ∩ {X | X i ∈ Q}).indicator
          (fun X => ENNReal.ofReal ((f X - bmean S bv Lv (GibbsWeight g q β) f X) ^ 2)) X ∂P :=
        hstepC
    _ = 4 * ENNReal.ofReal (D₀ * (2 * (2 * ρj)) ^ d) * ∫⁻ X, (ext ∩ E).indicator
          (fun X => ENNReal.ofReal ((f X - bmean S bv Lv (GibbsWeight g q β) f X) ^ 2)) X ∂P := by
        rw [hset]
    _ ≤ 4 * ENNReal.ofReal (D₀ * (2 * (2 * ρj)) ^ d) * (ENNReal.ofReal (Cb * (2 * ρj) ^ 2) *
          ∫⁻ X, (ext ∩ E).indicator (fun X => ENNReal.ofReal (G X)) X ∂P) := by
        gcongr

/-- **One oriented cell pair** (L4823–L4856). -/
theorem term_bound (hd : 2 ≤ d) {s κ u K : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ)) (hκ : 0 < κ)
    (hsu : s < u) (hK : 0 ≤ K) (M : ℕ) {B ql qh : ℝ} (hql : 0 < ql) {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hgb : ∀ z : UnitAddTorus (Fin d), |RieszKernel d s κ 0 z| ≤ Cg * (1 + ‖z‖ ^ (-s)))
    {D₀ Cb : ℝ} (hCb : 0 ≤ Cb) {n J m : ℕ}
    (hJ : ((n + 1 : ℕ) : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ J)⁻¹)
    (hJ' : ((2 : ℝ) ^ J)⁻¹ < 2 * ((n + 1 : ℕ) : ℝ) ^ (-(1 / s)))
    (hm8 : (8 : ℝ) * 3 ^ (mStar d u K M + 1) ≤ 2 ^ m)
    {β : ℝ} (hβ : 0 ≤ β) (hβB : β ≤ B) {q : UnitAddTorus (Fin d) → ℝ} (hqm : Measurable q)
    (hq : ∀ x, ql ≤ q x ∧ q x ≤ qh) (hq1 : ∫ x, q x = 1)
    (hcube : ∀ (i : Fin (n + 1)) (X : Configuration d (n + 1)) (c : UnitAddTorus (Fin d)) (r : ℝ),
      0 ≤ r → tagLaw (RieszKernel d s κ 0) q β i X {x | ‖x - c‖ < r} ≤
        ENNReal.ofReal (D₀ * (2 * r) ^ d))
    {f : Configuration d (n + 1) → ℝ} (hf : f ∈ SmoothCore d (n + 1))
    (hBP : ∀ S : Finset (Fin (n + 1)), S.card ≤ mStar d u K M + 1 → ∀ X : Configuration d (n + 1),
      ∀ l : ℝ, 0 < l → l ≤ 1 / 2 → ∀ b L : Fin d → ℝ, (∀ a, l / 2 ≤ L a ∧ L a ≤ l) →
      β * ((n + 1 : ℕ) : ℝ)⁻¹ * localCoeff d s κ * l ^ (-s) ≤
        B * localCoeff d s κ * ((2 : ℝ) ^ m) ^ s →
      (∀ y ∈ boxConfig (n := S.card) b L,
        |β * ((n + 1 : ℕ) : ℝ)⁻¹ * crossSum (RieszKernel d s κ 0) S X y| ≤
          B * ((mStar d u K M + 1 : ℕ) : ℝ) *
            (Cg * (1 + ((2 : ℝ) ^ m) ^ s * fieldConst d s u K M))) →
        ∫ Y in blockBoxEvent S b L, (f (blockMerge S X Y) -
            (∫ Y' in blockBoxEvent S b L, f (blockMerge S X Y') *
              GibbsWeight (RieszKernel d s κ 0) q β (blockMerge S X Y')) /
            ∫ Y' in blockBoxEvent S b L,
              GibbsWeight (RieszKernel d s κ 0) q β (blockMerge S X Y')) ^ 2 *
            GibbsWeight (RieszKernel d s κ 0) q β (blockMerge S X Y) ≤
          Cb * l ^ 2 * ∫ Y in blockBoxEvent S b L,
            (∑ k ∈ S, ∑ a : Fin d, (CoordinateGradient f (blockMerge S X Y) (k, a)) ^ 2) *
              GibbsWeight (RieszKernel d s κ 0) q β (blockMerge S X Y))
    (i : Fin (n + 1)) (w : Fin d → Fin (2 ^ (J + m))) (o : Option (Fin d)) :
    ∫⁻ X, {X : Configuration d (n + 1) |
        torusAdm d J K M (n + 1) u n (fun l => X (i.succAbove l))}.indicator
        (cellLD (RieszKernel d s κ 0) q β i f (cellN (J + m) ⁻¹' {fun a => (w a : ℕ)})
          (cellN (J + m) ⁻¹' {nbr (fun a => (w a : ℕ)) o})) X
        ∂(CanonicalLaw (RieszKernel d s κ 0) q β) ≤
      ∑ j ∈ range (mStar d u K M + 1),
        ∑ S ∈ univ.filter (fun S : Finset (Fin (n + 1)) => i ∈ S ∧ S.card ≤ mStar d u K M + 1),
          4 * ENNReal.ofReal (D₀ * (2 * (2 * (3 ^ j * (2 * ((2 : ℝ) ^ (J + m))⁻¹)))) ^ d) *
            (ENNReal.ofReal (Cb * (2 * (3 ^ j * (2 * ((2 : ℝ) ^ (J + m))⁻¹))) ^ 2) *
          ∫⁻ X, (extEvent J K M u S (cen (J + m) fun a => (w a : ℕ))
              (3 ^ j * (2 * ((2 : ℝ) ^ (J + m))⁻¹)) ∩
              blockBoxEvent S (fun a => cRep (cen (J + m) fun a => (w a : ℕ)) a -
                3 ^ j * (2 * ((2 : ℝ) ^ (J + m))⁻¹))
                (fun _ => 2 * (3 ^ j * (2 * ((2 : ℝ) ^ (J + m))⁻¹)))).indicator
            (fun X => ENNReal.ofReal (∑ k ∈ S, ∑ a : Fin d, (CoordinateGradient f X (k, a)) ^ 2)) X
            ∂(CanonicalLaw (RieszKernel d s κ 0) q β)) := by
  classical
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  set g := RieszKernel d s κ 0 with hgdef
  set P := CanonicalLaw (N := n + 1) g q β with hPdef
  set mS := mStar d u K M with hmS
  set l₀ : ℝ := ((2 : ℝ) ^ (J + m))⁻¹ with hl₀def
  set h : ℝ := ((2 : ℝ) ^ J)⁻¹ with hhdef
  set T : ℝ := (2 : ℝ) ^ m with hTdef
  set wκ : Fin d → ℕ := fun a => (w a : ℕ) with hwκ
  set c := cen (J + m) wκ with hcdef
  set r : ℝ := 2 * l₀ with hrdef
  have hl₀ : 0 < l₀ := by positivity
  have hT1 : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hTl : h = T * l₀ := by
    simp only [hhdef, hTdef, hl₀def, pow_add]; field_simp
  have hh1 : h ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hNpos : 0 < n + 1 := Nat.succ_pos n
  have hNr : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hNpos
  -- standing facts
  have hgm : Measurable g := Assembly.measurable_rieszKernel hd κ hs.le hsd hκ
  obtain ⟨c₀, hc₀, hL⟩ := RieszL1Foundation d hd s κ hs.le hsd hκ
  have hgeven : ∀ x, g (-x) = g x := (hL 0 le_rfl).2.2.2.1
  have hgl : ∀ x, -c₀ ≤ g x := (hL 0 le_rfl).2.2.2.2.1
  have hq0 : ∀ x, 0 ≤ q x := fun x => hql.le.trans (hq x).1
  have hqi : Integrable q (volume : Measure (UnitAddTorus (Fin d))) := by
    by_contra hc; rw [integral_undef hc] at hq1; exact zero_ne_one hq1
  have hq1' : 0 < ∫ x, q x := by rw [hq1]; exact one_pos
  obtain ⟨-, hfm, ⟨Mf, hMf⟩, -, ⟨Me, hMe⟩⟩ := Assembly.smoothCore_lift hf
  have hWb := gibbsWeight_le (N := n + 1) g q hc₀ hgl (fun x => ⟨hq0 x, (hq x).2⟩) hβ
  have hWm : Measurable (GibbsWeight (N := n + 1) g q β) :=
    RieszPoincare.Providers.TorusKernel.gibbsWeight_measurable g q hgm hqm β
  have hB0 : 0 ≤ B := hβ.trans hβB
  have hcs : 0 < localCoeff d s κ := localCoeff_pos d s κ hs hsd hκ
  have h3mS : (3 : ℝ) ^ (mS + 1) * r ≤ h := by
    rw [hTl, hrdef]
    have : (3 : ℝ) ^ (mS + 1) * 2 ≤ T := by
      have h8 := hm8; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) (mS + 1)]
    nlinarith
  -- the sets
  set C := cellN (d := d) (J + m) ⁻¹' {wκ} with hCdef
  set C' := cellN (d := d) (J + m) ⁻¹' {nbr wκ o} with hC'def
  have hCm : MeasurableSet C := measurable_cellN (J + m) (measurableSet_singleton _)
  have hC'm : MeasurableSet C' := measurable_cellN (J + m) (measurableSet_singleton _)
  set Adm := {X : Configuration d (n + 1) |
    torusAdm d J K M (n + 1) u n (fun l => X (i.succAbove l))} with hAdm
  have hAdmm : MeasurableSet Adm := measurableSet_torusAdm_comp J K M u i.succAbove
  have hAdmi : ∀ X y, Function.update X i y ∈ Adm ↔ X ∈ Adm := by
    intro X y
    have : (fun l => Function.update X i y (i.succAbove l)) = fun l => X (i.succAbove l) :=
      funext fun l => Function.update_of_ne (Fin.succAbove_ne i l) _ _
    simp only [hAdm, Set.mem_ofPred_eq, this]
  set ρ : ℕ → ℝ := fun j => 3 ^ j * r with hρdef
  set 𝒮 := univ.filter (fun S : Finset (Fin (n + 1)) => i ∈ S ∧ S.card ≤ mS + 1) with h𝒮
  set A' : ℕ → Finset (Fin (n + 1)) → Set (Configuration d (n + 1)) := fun j S =>
    extEvent J K M u S c (ρ j) ∩ {X | ∀ k ∈ S, k ≠ i → X k ∈ cubeAt c (ρ j)} with hA'def
  -- Step A: integrate the cell double against `P_{-i}`
  rw [slot_cell g q hgm hgeven c₀ hc₀ hgl hqm hq0 hqi hq1' β hβ i hAdmm hAdmi hfm hCm hC'm]
  -- Step B: pointwise selection of `(j, S)`
  have hsel : ∀ X, (Adm ∩ {X | X i ∈ C}).indicator (cellPsi g q β i f C') X ≤
      ∑ j ∈ range (mS + 1), ∑ S ∈ 𝒮, (A' j S ∩ {X | X i ∈ cubeAt c (ρ j)}).indicator
        (cellPsi g q β i f (cubeAt c (ρ j))) X := by
    intro X
    by_cases hX : X ∈ Adm ∩ {X | X i ∈ C}
    swap
    · rw [Set.indicator_of_notMem hX]; exact zero_le
    rw [Set.indicator_of_mem hX]
    obtain ⟨hadm, hxC⟩ := hX
    have hwlt : ∀ a, wκ a < 2 ^ (J + m) := fun a => (w a).2
    have hxi : ‖X i - c‖ < r := by
      have := norm_sub_cen_lt hwlt (y := X i) (by simpa [hCdef] using hxC)
      rw [hrdef]; linarith
    have hcount : (univ.filter fun l => ‖X (i.succAbove l) - c‖ < 3 ^ mS * r).card ≤ mS := by
      refine le_trans (card_le_card fun l hl => ?_)
        (periodic_bulk_field_count hs hsu hK hNpos hJ' hadm c)
      simp only [mem_filter, mem_univ, true_and] at hl ⊢
      refine hl.trans_le (le_trans ?_ h3mS)
      have : (3 : ℝ) ^ mS ≤ 3 ^ (mS + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    have hann := exists_empty_annulus_adm hs hsu hK hNpos hJ' hadm c (by positivity) h3mS
    obtain ⟨j, hj, S, hiS, hcard, hext, hin⟩ :=
      select i X hadm c (by positivity) mS hcount hann hxi
    have hρr : r ≤ ρ j := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have hsub : C' ⊆ cubeAt c (ρ j) := by
      intro z hz
      have hz' : cellN (J + m) z = nbr wκ o := by simpa [hC'def] using hz
      have hlt : ∀ a, nbr wκ o a < 2 ^ (J + m) := fun a => hz' ▸ cellN_lt (J + m) z a
      have h1 := norm_sub_cen_lt hlt hz'
      have h2 := norm_cen_nbr_le (J + m) wκ o
      refine mem_cubeAt_of_norm_lt ?_
      calc ‖z - c‖ = ‖(z - cen (J + m) (nbr wκ o)) + (cen (J + m) (nbr wκ o) - c)‖ := by congr 1; abel
        _ ≤ ‖z - cen (J + m) (nbr wκ o)‖ + ‖cen (J + m) (nbr wκ o) - c‖ := norm_add_le _ _
        _ < l₀ + l₀ := by linarith
        _ = r := by rw [hrdef]; ring
        _ ≤ ρ j := hρr
    have hmem : X ∈ A' j S ∩ {X | X i ∈ cubeAt c (ρ j)} :=
      ⟨⟨hext, fun k hk _ => mem_cubeAt_of_norm_lt (hin k hk)⟩,
        mem_cubeAt_of_norm_lt (hin i hiS)⟩
    calc cellPsi g q β i f C' X ≤ cellPsi g q β i f (cubeAt c (ρ j)) X := lintegral_mono_set hsub
      _ = (A' j S ∩ {X | X i ∈ cubeAt c (ρ j)}).indicator
            (cellPsi g q β i f (cubeAt c (ρ j))) X := (Set.indicator_of_mem hmem _).symm
      _ ≤ ∑ S ∈ 𝒮, (A' j S ∩ {X | X i ∈ cubeAt c (ρ j)}).indicator
            (cellPsi g q β i f (cubeAt c (ρ j))) X :=
          Finset.single_le_sum (f := fun S => (A' j S ∩ {X | X i ∈ cubeAt c (ρ j)}).indicator
            (cellPsi g q β i f (cubeAt c (ρ j))) X) (fun _ _ => zero_le)
            (by simp [h𝒮, hiS, hcard])
      _ ≤ _ := Finset.single_le_sum (f := fun j => ∑ S ∈ 𝒮,
            (A' j S ∩ {X | X i ∈ cubeAt c (ρ j)}).indicator
              (cellPsi g q β i f (cubeAt c (ρ j))) X) (fun _ _ => zero_le)
            (mem_range.2 (by omega))
  have hA'm : ∀ j S, MeasurableSet (A' j S) := fun j S =>
    (measurableSet_extEvent J K M u S c (ρ j)).inter
      (measurableSet_forall_mem S i (measurableSet_cubeAt c (ρ j)))
  have hBm : ∀ j, MeasurableSet {X : Configuration d (n + 1) | X i ∈ cubeAt c (ρ j)} :=
    fun j => (measurable_pi_apply i) (measurableSet_cubeAt c (ρ j))
  refine (lintegral_mono hsel).trans ?_
  rw [lintegral_finsetSum _ fun j _ => Finset.measurable_sum _ fun S _ =>
    (measurable_cellPsi g q hgm hqm β i hfm (measurableSet_cubeAt c (ρ j))).indicator
      ((hA'm j S).inter (hBm j))]
  refine sum_le_sum fun j hj => ?_
  rw [lintegral_finsetSum _ fun S _ =>
    (measurable_cellPsi g q hgm hqm β i hfm (measurableSet_cubeAt c (ρ j))).indicator
      ((hA'm j S).inter (hBm j))]
  refine sum_le_sum fun S hS => ?_
  obtain ⟨hiS, hcard⟩ := (mem_filter.1 hS).2
  have hjm : j ≤ mS := by have := mem_range.1 hj; omega
  exact block_term hd hs hsd hκ hsu hK M hql hCg hgb hCb hJ hJ' hm8 hβ hβB hqm hq hq1 hcube hf
    hBP i c j hjm S hiS hcard

end RieszPoincare.Providers.PeriodicBulk.Assembly5
