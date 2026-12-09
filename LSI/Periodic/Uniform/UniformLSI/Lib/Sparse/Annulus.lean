module

public import Mathlib
public import UniformLSI.Lib.Sparse.Ineq
public import UniformLSI.Lib.GlobalPI.Basic
public import UniformLSI.Lib.Replace.Main

/-!
# `prop:sparse-jumps#pair-annulus-form`

Reduction of the pair annulus form to the fibre inequality: write `P(dX) ν_i^X(dz)` through the
augmented density `gibbsWeight · siteWeight`, compare `siteZ` with constants, disintegrate along the
two-label fibre `(x_i, x_j)` and apply `fibre_ineq`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Sparse

open UniformLSI UniformLSI.Lib.Calculus UniformLSI.Lib.Mobile UniformLSI.Lib.GroundState
open UniformLSI.Lib.ReplGap UniformLSI.Lib.PosSplit UniformLSI.Lib.CondPI

noncomputable section

variable {d N : ℕ}

theorem labeledGradient_congr {m : ℕ} {F G : Config d m → ℝ} (h : F = G) (hF : IsSmoothTest F)
    (hG : IsSmoothTest G) (x : Config d m) : labeledGradient F hF x = labeledGradient G hG x := by
  subst h; rfl

theorem pairGradSq_pairUpd {v : Config d N → Config d 1 → ℝ} {i j : Fin N} (hij : i ≠ j)
    (hv : ∀ X Y, IsSmoothTest fun u : Config d 2 => v (pairUpd X i j u) Y) (X : Config d N)
    (u : Config d 2) (Y : Config d 1) :
    pairGradSq v i j hv (pairUpd X i j u) Y =
      ‖labeledGradient (fun u' => v (pairUpd X i j u') Y) (hv X Y) u‖ ^ 2 := by
  unfold pairGradSq
  rw [pairUpd_vec X hij u,
    labeledGradient_congr (funext fun u' => by rw [pairUpd_pairUpd]) _ (hv X Y)]

theorem mem_pairAnnulus_pairUpd {i j : Fin N} (hij : i ≠ j) (ℓ : ℝ) (X : Config d N)
    (u : Config d 2) : pairUpd X i j u ∈ pairAnnulus i j ℓ ↔ u ∈ annSet ℓ := by
  simp [pairAnnulus, annSet, pairUpd_apply_left X hij, pairUpd_apply_right]

theorem integral_siteCond' {g : Torus d → ℝ} {β qp : ℝ} {q : Fin N → Torus d → ℝ}
    (hs : Std g β q qp) (X : Config d N) (i : Fin N) (h : Config d 1 → ℝ) :
    ∫ Y, h Y ∂siteCond g β q X i =
      (∫ z, siteWeight g β q X i z * h (fun _ => z) ∂torusHaar d) / siteZ g β q X i := by
  rw [← integral_siteCond hs X i (fun z => h (fun _ => z))]
  refine integral_congr_ae (ae_of_all _ fun Y => ?_)
  simp only
  rw [← SelSeeds.config_one_eq Y]

theorem measurable_pairUpd_left (X : Config d N) (i j : Fin N) :
    Measurable fun u : Config d 2 => pairUpd X i j u :=
  (measurable_pairUpd i j).comp (measurable_const.prodMk measurable_id)

/-- Disintegration of the augmented density along the fibre. -/
theorem fibre_integral {g : Torus d → ℝ} {β qp : ℝ} {q : Fin N → Torus d → ℝ}
    (hs : Std g β q qp) {i j : Fin N} (hij : i ≠ j) {h : Config d N → Torus d → ℝ}
    (hh : BM (Function.uncurry h)) :
    ∫ X, gibbsWeight g β q X * ∫ z, siteWeight g β q X i z * h X z ∂torusHaar d ∂configHaar d N =
      ∫ X, ∫ z, ∫ u, gibbsWeight g β q (pairUpd X i j u) *
        (siteWeight g β q (pairUpd X i j u) i z * h (pairUpd X i j u) z) ∂configHaar d 2
          ∂torusHaar d ∂configHaar d N := by
  have hgW : BM (gibbsWeight g β q : Config d N → ℝ) :=
    bm_gibbsWeight hs.gm hs.g0 hs.β0 hs.qm hs.q0 hs.qle
  have hsW := bm_siteWeight hs.gm hs.g0 hs.β0 hs.qm hs.q0 hs.qle i
  have hin : BM fun p : Config d N × Torus d => siteWeight g β q p.1 i p.2 * h p.1 p.2 :=
    hsW.mul hh
  have hΦ : BM fun X => gibbsWeight g β q X * ∫ z, siteWeight g β q X i z * h X z ∂torusHaar d :=
    hgW.mul (BM.integral_right hin)
  rw [integral_pairUpd hij hΦ]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only
  have hpm := measurable_pairUpd_left X i j
  have hK : BM fun p : Config d 2 × Torus d => gibbsWeight g β q (pairUpd X i j p.1) *
      (siteWeight g β q (pairUpd X i j p.1) i p.2 * h (pairUpd X i j p.1) p.2) :=
    (hgW.comp (hpm.comp measurable_fst)).mul
      (hin.comp ((hpm.comp measurable_fst).prodMk measurable_snd))
  have e1 : ∀ u, gibbsWeight g β q (pairUpd X i j u) * ∫ z, siteWeight g β q (pairUpd X i j u) i z *
      h (pairUpd X i j u) z ∂torusHaar d = ∫ z, gibbsWeight g β q (pairUpd X i j u) *
      (siteWeight g β q (pairUpd X i j u) i z * h (pairUpd X i j u) z) ∂torusHaar d :=
    fun u => (integral_const_mul _ _).symm
  simp_rw [e1]
  exact integral_integral_swap (f := fun u z => gibbsWeight g β q (pairUpd X i j u) *
      (siteWeight g β q (pairUpd X i j u) i z * h (pairUpd X i j u) z)) hK.integrable

theorem bm_fibre {g : Torus d → ℝ} {β qp : ℝ} {q : Fin N → Torus d → ℝ}
    (hs : Std g β q qp) (i j : Fin N) {h : Config d N → Torus d → ℝ}
    (hh : BM (Function.uncurry h)) :
    BM fun p : (Config d N × Torus d) × Config d 2 => gibbsWeight g β q (pairUpd p.1.1 i j p.2) *
      (siteWeight g β q (pairUpd p.1.1 i j p.2) i p.1.2 * h (pairUpd p.1.1 i j p.2) p.1.2) := by
  have hgW : BM (gibbsWeight g β q : Config d N → ℝ) :=
    bm_gibbsWeight hs.gm hs.g0 hs.β0 hs.qm hs.q0 hs.qle
  have hsW := bm_siteWeight hs.gm hs.g0 hs.β0 hs.qm hs.q0 hs.qle i
  have hφ : Measurable fun p : (Config d N × Torus d) × Config d 2 => pairUpd p.1.1 i j p.2 :=
    (measurable_pairUpd i j).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hψ : Measurable fun p : (Config d N × Torus d) × Config d 2 =>
      (pairUpd p.1.1 i j p.2, p.1.2) := hφ.prodMk (measurable_snd.comp measurable_fst)
  exact (hgW.comp hφ).mul ((hsW.comp hψ).mul (hh.comp hψ))

theorem bm_fibre_int {g : Torus d → ℝ} {β qp : ℝ} {q : Fin N → Torus d → ℝ}
    (hs : Std g β q qp) (i j : Fin N) {h : Config d N → Torus d → ℝ}
    (hh : BM (Function.uncurry h)) :
    BM fun X => ∫ z, ∫ u, gibbsWeight g β q (pairUpd X i j u) *
        (siteWeight g β q (pairUpd X i j u) i z * h (pairUpd X i j u) z) ∂configHaar d 2
          ∂torusHaar d := by
  have h1 := BM.integral_right (ν := configHaar d 2) (bm_fibre hs i j hh)
  exact BM.integral_right (ν := torusHaar d)
    (F := fun p : Config d N × Torus d => ∫ u, gibbsWeight g β q (pairUpd p.1 i j u) *
      (siteWeight g β q (pairUpd p.1 i j u) i p.2 * h (pairUpd p.1 i j u) p.2) ∂configHaar d 2) h1

section Assembly

variable {g : Torus d → ℝ} {β qp : ℝ} {q : Fin N → Torus d → ℝ}

/-- The annulus side: pass to the augmented density, losing `e^{c0}` from `siteZ ≥ e^{-c0}`. -/
theorem repLaw_ind_le (hs : Std g β q qp) (i : Fin N) {c0 : ℝ}
    (hZ : ∀ X, Real.exp (-c0) ≤ siteZ g β q X i) {s : Set (Config d N)} (hsm : MeasurableSet s)
    {w : Config d N → Config d 1 → ℝ}
    (hw : BM fun p : Config d N × Torus d => w p.1 (fun _ => p.2)) :
    ∫ X, s.indicator (fun X => ∫ Y, w X Y ^ 2 ∂siteCond g β q X i) X ∂repLaw g β q ≤
      Real.exp c0 * (∫ X, gibbsWeight g β q X * ∫ z, siteWeight g β q X i z *
        (s.indicator (fun _ => (1 : ℝ)) X * w X (fun _ => z) ^ 2) ∂torusHaar d
          ∂configHaar d N) / Zp g β q := by
  classical
  rw [integral_repLaw hs.gm hs.g0 hs.β0 hs.qm hs.q0 hs.qle hs.q1]
  refine div_le_div_of_nonneg_right ?_ (Zp_pos hs.gm hs.g0 hs.β0 hs.qm hs.q0 hs.qle hs.q1).le
  have hgW : BM (gibbsWeight g β q : Config d N → ℝ) :=
    bm_gibbsWeight hs.gm hs.g0 hs.β0 hs.qm hs.q0 hs.qle
  have hsW := bm_siteWeight hs.gm hs.g0 hs.β0 hs.qm hs.q0 hs.qle i
  have hind : BM (s.indicator (fun _ => (1 : ℝ))) :=
    ⟨measurable_const.indicator hsm, 1, fun X => by
      rw [Set.indicator_apply]; split_ifs <;> simp⟩
  have hin : BM fun p : Config d N × Torus d => siteWeight g β q p.1 i p.2 *
      (s.indicator (fun _ => (1 : ℝ)) p.1 * w p.1 (fun _ => p.2) ^ 2) :=
    hsW.mul ((hind.comp measurable_fst).mul (hw.pow 2))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun X => ?_)
    ((hgW.mul hin.integral_right).const_mul _).integrable (ae_of_all _ fun X => ?_)
  · refine mul_nonneg (gibbsWeight_nonneg hs.q0 X) ?_
    rw [Set.indicator_apply]
    split_ifs
    · exact integral_nonneg fun Y => sq_nonneg _
    · exact le_rfl
  · by_cases hX : X ∈ s
    · simp only [Set.indicator_of_mem hX, one_mul]
      rw [integral_siteCond' hs X i (fun Y => w X Y ^ 2)]
      have hI : 0 ≤ ∫ z, siteWeight g β q X i z * w X (fun _ => z) ^ 2 ∂torusHaar d :=
        integral_nonneg fun z => mul_nonneg (siteWeight_nonneg hs.q0 X i z) (sq_nonneg _)
      have h1 : (∫ z, siteWeight g β q X i z * w X (fun _ => z) ^ 2 ∂torusHaar d) /
          siteZ g β q X i ≤
            Real.exp c0 * ∫ z, siteWeight g β q X i z * w X (fun _ => z) ^ 2 ∂torusHaar d := by
        calc _ ≤ (∫ z, siteWeight g β q X i z * w X (fun _ => z) ^ 2 ∂torusHaar d) /
              Real.exp (-c0) := div_le_div_of_nonneg_left hI (Real.exp_pos _) (hZ X)
          _ = _ := by rw [Real.exp_neg, div_inv_eq_mul, mul_comm]
      calc gibbsWeight g β q X * ((∫ z, siteWeight g β q X i z * w X (fun _ => z) ^ 2
              ∂torusHaar d) / siteZ g β q X i)
          ≤ gibbsWeight g β q X * (Real.exp c0 *
              ∫ z, siteWeight g β q X i z * w X (fun _ => z) ^ 2 ∂torusHaar d) :=
            mul_le_mul_of_nonneg_left h1 (gibbsWeight_nonneg hs.q0 X)
        _ = _ := by ring
    · simp [Set.indicator_of_notMem hX]

/-- The energy side: `siteZ ≤ 1`. -/
theorem le_repLaw_site (hs : Std g β q qp) (i : Fin N) (hZ1 : ∀ X, siteZ g β q X i ≤ 1)
    {F : Config d N → Config d 1 → ℝ} (hF0 : ∀ X Y, 0 ≤ F X Y)
    (hF : BM fun p : Config d N × Torus d => F p.1 (fun _ => p.2)) :
    (∫ X, gibbsWeight g β q X * ∫ z, siteWeight g β q X i z * F X (fun _ => z) ∂torusHaar d
        ∂configHaar d N) / Zp g β q ≤ ∫ X, ∫ Y, F X Y ∂siteCond g β q X i ∂repLaw g β q := by
  rw [integral_repLaw hs.gm hs.g0 hs.β0 hs.qm hs.q0 hs.qle hs.q1]
  refine div_le_div_of_nonneg_right ?_ (Zp_pos hs.gm hs.g0 hs.β0 hs.qm hs.q0 hs.qle hs.q1).le
  have hgW : BM (gibbsWeight g β q : Config d N → ℝ) :=
    bm_gibbsWeight hs.gm hs.g0 hs.β0 hs.qm hs.q0 hs.qle
  have hsW := bm_siteWeight hs.gm hs.g0 hs.β0 hs.qm hs.q0 hs.qle i
  have hin : BM fun p : Config d N × Torus d =>
      siteWeight g β q p.1 i p.2 * F p.1 (fun _ => p.2) := hsW.mul hF
  have hI := hin.integral_right (ν := torusHaar d)
  obtain ⟨MF, -, hMF⟩ := hF.exists_bound
  have hIn : ∀ X, 0 ≤ ∫ z, siteWeight g β q X i z * F X (fun _ => z) ∂torusHaar d := fun X =>
    integral_nonneg fun z => mul_nonneg (siteWeight_nonneg hs.q0 X i z) (hF0 _ _)
  have e : ∀ X, ∫ Y, F X Y ∂siteCond g β q X i =
      (∫ z, siteWeight g β q X i z * F X (fun _ => z) ∂torusHaar d) / siteZ g β q X i :=
    fun X => integral_siteCond' hs X i (F X)
  simp_rw [e]
  have hR : BM fun X => (∫ z, siteWeight g β q X i z * F X (fun _ => z) ∂torusHaar d) /
      siteZ g β q X i := by
    refine ⟨hI.1.div (hs.bm_siteZ i).1, MF, fun X => ?_⟩
    have hZp := hs.siteZ_pos X i
    rw [abs_of_nonneg (div_nonneg (hIn X) hZp.le), div_le_iff₀ hZp]
    have hwi : Integrable (fun z => siteWeight g β q X i z) (torusHaar d) :=
      (hsW.comp (measurable_prodMk_left (x := X))).integrable
    calc _ ≤ ∫ z, siteWeight g β q X i z * MF ∂torusHaar d :=
          integral_mono ((hin.comp (measurable_prodMk_left (x := X))).integrable)
            (hwi.mul_const _) fun z => mul_le_mul_of_nonneg_left
              ((le_abs_self _).trans (hMF (X, z))) (siteWeight_nonneg hs.q0 X i z)
      _ = MF * siteZ g β q X i := by rw [integral_mul_const, siteZ]; ring
  refine integral_mono_of_nonneg (ae_of_all _ fun X => ?_) (hgW.mul hR).integrable
    (ae_of_all _ fun X => ?_)
  · exact mul_nonneg (gibbsWeight_nonneg hs.q0 X) (hIn X)
  · refine mul_le_mul_of_nonneg_left ?_ (gibbsWeight_nonneg hs.q0 X)
    rw [le_div_iff₀ (hs.siteZ_pos X i)]
    exact mul_le_of_le_one_right (hIn X) (hZ1 X)

theorem card_pairO_le (i j : Fin N) : ((pairO i j).card : ℝ) ≤ N := by
  exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)

/-- The fibre step: `fibre_ineq` integrated against the augmented density. -/
theorem pair_key (hs : Std g β q qp) {qlo qhi c1 CB C2 ℓ : ℝ} (hc1 : 0 < c1) (hCB : 0 ≤ CB)
    (hC2 : 0 ≤ C2) (hℓ : 0 < ℓ) (hqb : ∀ i z, qlo ≤ q i z ∧ q i z ≤ qhi)
    (hfib : ∀ q0 q1 : Torus d → ℝ, Measurable q0 → Measurable q1 →
      (∀ x, qlo ≤ q0 x ∧ q0 x ≤ qhi) → (∀ x, qlo ≤ q1 x ∧ q1 x ≤ qhi) →
      ∀ lam : ℝ, 0 ≤ lam → ∀ (O : Finset (Fin N)) (X : Config d N) (z : Torus d)
        (v : Config d 2 → ℝ) (hv : IsSmoothTest v),
        lam * c1 * ℓ ^ (-(d : ℝ)) * ∫ u, (annSet ℓ).indicator (fun u => v u ^ 2 *
            (qprod q0 q1 u * Real.exp (-fibV g lam O X z u))) u ∂configHaar d 2 ≤
          CB * ∫ u, ‖labeledGradient v hv u‖ ^ 2 *
            (qprod q0 q1 u * Real.exp (-fibV g lam O X z u)) ∂configHaar d 2 +
          lam * (2 * O.card + 1) * C2 * ∫ u, v u ^ 2 *
            (qprod q0 q1 u * Real.exp (-fibV g lam O X z u)) ∂configHaar d 2)
    {i j : Fin N} (hij : i ≠ j) {v : Config d N → Config d 1 → ℝ}
    (hv : ∀ X Y, IsSmoothTest fun u : Config d 2 => v (pairUpd X i j u) Y)
    (hvz : BM fun p : Config d N × Torus d => v p.1 (fun _ => p.2))
    (hgz : BM fun p : Config d N × Torus d => pairGradSq v i j hv p.1 (fun _ => p.2))
    (hpa : MeasurableSet (pairAnnulus (d := d) i j ℓ)) :
    β / N * ℓ ^ (-(d : ℝ)) * ∫ X, gibbsWeight g β q X * ∫ z, siteWeight g β q X i z *
        ((pairAnnulus i j ℓ).indicator (fun _ => (1 : ℝ)) X * v X (fun _ => z) ^ 2)
          ∂torusHaar d ∂configHaar d N ≤
      max CB (3 * C2) / c1 * ∫ X, gibbsWeight g β q X * ∫ z, siteWeight g β q X i z *
        (pairGradSq v i j hv X (fun _ => z) + β * v X (fun _ => z) ^ 2)
          ∂torusHaar d ∂configHaar d N := by
  classical
  have hβ := hs.β0
  have hind : BM ((pairAnnulus (d := d) i j ℓ).indicator (fun _ => (1 : ℝ))) :=
    ⟨measurable_const.indicator hpa, 1, fun X => by
      rw [Set.indicator_apply]; split_ifs <;> simp⟩
  have hAb : BM (Function.uncurry fun X (z : Torus d) =>
      (pairAnnulus i j ℓ).indicator (fun _ => (1 : ℝ)) X * v X (fun _ => z) ^ 2) :=
    (hind.comp measurable_fst).mul (hvz.pow 2)
  have hBb : BM (Function.uncurry fun X (z : Torus d) =>
      pairGradSq v i j hv X (fun _ => z) + β * v X (fun _ => z) ^ 2) :=
    hgz.add ((hvz.pow 2).const_mul β)
  have hV2 : BM (Function.uncurry fun X (z : Torus d) => v X (fun _ => z) ^ 2) := hvz.pow 2
  have hG2 : BM (Function.uncurry fun X (z : Torus d) => pairGradSq v i j hv X (fun _ => z)) :=
    hgz
  rw [fibre_integral hs hij hAb, fibre_integral hs hij hBb]
  have hFA := bm_fibre hs i j hAb
  have hFB := bm_fibre hs i j hBb
  have hKc : 0 ≤ β / N * ℓ ^ (-(d : ℝ)) := by positivity
  have hm0 : 0 ≤ max CB (3 * C2) := le_max_of_le_left hCB
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono ((bm_fibre_int hs i j hAb).const_mul _).integrable
    ((bm_fibre_int hs i j hBb).const_mul _).integrable fun X => ?_
  beta_reduce
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono
    ((hFA.integral_right.comp (measurable_prodMk_left (x := X))).const_mul _).integrable
    ((hFB.integral_right.comp (measurable_prodMk_left (x := X))).const_mul _).integrable
    fun z => ?_
  beta_reduce
  have hcf := cfac_nonneg (g := g) β hs.q0 X i j z
  have hW0 : ∀ u : Config d 2, 0 ≤ qprod (q i) (q j) u *
      Real.exp (-fibV g (β / N) (pairO i j) X z u) := fun u =>
    mul_nonneg (mul_nonneg (hs.q0 i _) (hs.q0 j _)) (Real.exp_pos _).le
  have eA : ∫ u, gibbsWeight g β q (pairUpd X i j u) * (siteWeight g β q (pairUpd X i j u) i z *
      ((pairAnnulus i j ℓ).indicator (fun _ => (1 : ℝ)) (pairUpd X i j u) *
        v (pairUpd X i j u) (fun _ => z) ^ 2)) ∂configHaar d 2 =
      cfac g β q X i j z * ∫ u, (annSet ℓ).indicator (fun u => v (pairUpd X i j u)
        (fun _ => z) ^ 2 * (qprod (q i) (q j) u *
          Real.exp (-fibV g (β / N) (pairO i j) X z u))) u ∂configHaar d 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    beta_reduce
    rw [← mul_assoc, gibbs_site_fibre hs.ge β q hij X z u]
    by_cases hu : u ∈ annSet ℓ
    · have hm : pairUpd X i j u ∈ pairAnnulus i j ℓ := (mem_pairAnnulus_pairUpd hij ℓ X u).2 hu
      simp only [Set.indicator_of_mem hm, Set.indicator_of_mem hu, qprod]
      ring
    · have hm : pairUpd X i j u ∉ pairAnnulus i j ℓ :=
        fun h => hu ((mem_pairAnnulus_pairUpd hij ℓ X u).1 h)
      simp only [Set.indicator_of_notMem hm, Set.indicator_of_notMem hu, zero_mul, mul_zero]
  have eG : ∫ u, gibbsWeight g β q (pairUpd X i j u) * (siteWeight g β q (pairUpd X i j u) i z *
      pairGradSq v i j hv (pairUpd X i j u) (fun _ => z)) ∂configHaar d 2 =
      cfac g β q X i j z * ∫ u, ‖labeledGradient (fun u => v (pairUpd X i j u) (fun _ => z))
        (hv X fun _ => z) u‖ ^ 2 * (qprod (q i) (q j) u *
          Real.exp (-fibV g (β / N) (pairO i j) X z u)) ∂configHaar d 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    beta_reduce
    rw [← mul_assoc, gibbs_site_fibre hs.ge β q hij X z u, pairGradSq_pairUpd hij hv X u]
    simp only [qprod]
    ring
  have eV : ∫ u, gibbsWeight g β q (pairUpd X i j u) * (siteWeight g β q (pairUpd X i j u) i z *
      v (pairUpd X i j u) (fun _ => z) ^ 2) ∂configHaar d 2 =
      cfac g β q X i j z * ∫ u, v (pairUpd X i j u) (fun _ => z) ^ 2 * (qprod (q i) (q j) u *
          Real.exp (-fibV g (β / N) (pairO i j) X z u)) ∂configHaar d 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    beta_reduce
    rw [← mul_assoc, gibbs_site_fibre hs.ge β q hij X z u]
    simp only [qprod]
    ring
  have hP1 := ((bm_fibre hs i j hG2).comp (measurable_prodMk_left (x := (X, z)))).integrable
    (μ := configHaar d 2)
  have hP2 := ((bm_fibre hs i j hV2).comp (measurable_prodMk_left (x := (X, z)))).integrable
    (μ := configHaar d 2)
  have eB : ∫ u, gibbsWeight g β q (pairUpd X i j u) * (siteWeight g β q (pairUpd X i j u) i z *
      (pairGradSq v i j hv (pairUpd X i j u) (fun _ => z) +
        β * v (pairUpd X i j u) (fun _ => z) ^ 2)) ∂configHaar d 2 =
      (∫ u, gibbsWeight g β q (pairUpd X i j u) * (siteWeight g β q (pairUpd X i j u) i z *
        pairGradSq v i j hv (pairUpd X i j u) (fun _ => z)) ∂configHaar d 2) +
      β * ∫ u, gibbsWeight g β q (pairUpd X i j u) * (siteWeight g β q (pairUpd X i j u) i z *
        v (pairUpd X i j u) (fun _ => z) ^ 2) ∂configHaar d 2 := by
    rw [← integral_const_mul, ← integral_add hP1 (hP2.const_mul β)]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    beta_reduce
    ring
  rw [eA, eB, eG, eV]
  have Hf := hfib (q i) (q j) (hs.qm i) (hs.qm j) (hqb i) (hqb j) (β / N) (by positivity)
    (pairO i j) X z (fun u => v (pairUpd X i j u) (fun _ => z)) (hv X fun _ => z)
  generalize (∫ u, (annSet ℓ).indicator (fun u => v (pairUpd X i j u)
        (fun _ => z) ^ 2 * (qprod (q i) (q j) u *
          Real.exp (-fibV g (β / N) (pairO i j) X z u))) u ∂configHaar d 2) = IA at Hf ⊢
  have hIG := integral_nonneg (μ := configHaar d 2) fun u => mul_nonneg (sq_nonneg ‖labeledGradient
    (fun u => v (pairUpd X i j u) (fun _ => z)) (hv X fun _ => z) u‖) (hW0 u)
  generalize (∫ u, ‖labeledGradient (fun u => v (pairUpd X i j u) (fun _ => z))
        (hv X fun _ => z) u‖ ^ 2 * (qprod (q i) (q j) u *
          Real.exp (-fibV g (β / N) (pairO i j) X z u)) ∂configHaar d 2) = IG at Hf hIG ⊢
  have hIV := integral_nonneg (μ := configHaar d 2) fun u => mul_nonneg (sq_nonneg
    (v (pairUpd X i j u) (fun _ => z))) (hW0 u)
  generalize (∫ u, v (pairUpd X i j u) (fun _ => z) ^ 2 * (qprod (q i) (q j) u *
          Real.exp (-fibV g (β / N) (pairO i j) X z u)) ∂configHaar d 2) = IV at Hf hIV ⊢
  have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos i
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt (Fin.pos i)
  have h3 : β / N * (2 * ((pairO i j).card : ℝ) + 1) ≤ 3 * β := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hN]
    have := card_pairO_le i j
    calc β * (2 * ((pairO i j).card : ℝ) + 1) ≤ β * (3 * N) :=
          mul_le_mul_of_nonneg_left (by linarith [hN1]) hβ
      _ = 3 * β * N := by ring
  have a1 : CB * IG ≤ max CB (3 * C2) * IG := mul_le_mul_of_nonneg_right (le_max_left _ _) hIG
  have a2 : β / N * (2 * ((pairO i j).card : ℝ) + 1) * C2 * IV ≤ 3 * β * C2 * IV :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hC2) hIV
  have a3 : 3 * C2 * β * IV ≤ max CB (3 * C2) * β * IV :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hβ) hIV
  have h5 : β / N * ℓ ^ (-(d : ℝ)) * IA * c1 ≤ max CB (3 * C2) * (IG + β * IV) := by
    have e5 : β / N * ℓ ^ (-(d : ℝ)) * IA * c1 = β / N * c1 * ℓ ^ (-(d : ℝ)) * IA := by ring
    rw [e5]
    linarith
  have h6 : β / N * ℓ ^ (-(d : ℝ)) * IA ≤ max CB (3 * C2) / c1 * (IG + β * IV) := by
    rw [div_mul_eq_mul_div _ c1, le_div_iff₀ hc1]
    exact h5
  calc β / N * ℓ ^ (-(d : ℝ)) * (cfac g β q X i j z * IA)
      = cfac g β q X i j z * (β / N * ℓ ^ (-(d : ℝ)) * IA) := by ring
    _ ≤ cfac g β q X i j z * (max CB (3 * C2) / c1 * (IG + β * IV)) :=
        mul_le_mul_of_nonneg_left h6 hcf
    _ = _ := by ring

end Assembly

/-- `prop:sparse-jumps#pair-annulus-form`, positive heat, tests smooth along
two-label fibres. -/
theorem pair_annulus_form (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (p : ℕ) (hp : 1 < p)
    {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1 / 16) (B qlo qhi : ℝ) (hqlo : 0 < qlo) :
    ∃ ℓ₀ C : ℝ, 0 < ℓ₀ ∧ 0 ≤ C ∧
      ∀ (N : ℕ) (β : ℝ), 0 ≤ β → β ≤ B → ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) ≤ R ^ 2 →
      ∀ q : Fin N → Torus d → ℝ, (∀ i, Measurable (q i)) →
      (∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi) →
      (∀ i, ∫ x, q i x ∂torusHaar d = 1) →
      ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ℓ₀ → Real.sqrt ε ≤ 2 * ℓ →
      ∀ i j : Fin N, i ≠ j →
      ∀ (v : Config d N → Config d 1 → ℝ), Measurable (Function.uncurry v) →
      (∃ M : ℝ, ∀ X Y, |v X Y| ≤ M) →
      ∀ (hv : ∀ X Y, IsSmoothTest fun u : Config d 2 => v (pairUpd X i j u) Y),
      Measurable (Function.uncurry (pairGradSq v i j hv)) →
      (∃ M : ℝ, ∀ X Y, pairGradSq v i j hv X Y ≤ M) →
        β / N * ℓ ^ (-(d : ℝ)) *
            ∫ X, (pairAnnulus i j ℓ).indicator
              (fun X => ∫ Y, v X Y ^ 2 ∂siteCond (shortKernel d ((d : ℝ) - 2) a p R ε) β q X i) X
              ∂repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β q ≤
          C * ∫ X, ∫ Y, (pairGradSq v i j hv X Y + β * v X Y ^ 2)
              ∂siteCond (shortKernel d ((d : ℝ) - 2) a p R ε) β q X i
              ∂repLaw (shortKernel d ((d : ℝ) - 2) a p R ε) β q := by
  classical
  set qH := max qlo qhi with hqH
  obtain ⟨c1, CB, C2, hc1, hCB, hC2, Hf⟩ :=
    fibre_ineq d hd ha hp hR hR1 qlo qH hqlo (le_max_left _ _)
  set c0 := B * qH * shortMass d ((d : ℝ) - 2) a p R with hc0
  set C' := max CB (3 * C2) / c1 with hC'
  have hC'0 : 0 ≤ C' := div_nonneg (le_max_of_le_left hCB) hc1.le
  refine ⟨1 / 16, Real.exp c0 * C', by norm_num, by positivity, ?_⟩
  intro N β hβ hβB ε hε hεR q hqm hqb hq1 ℓ hℓ hℓ0 hsq i j hij v hvm hvb hv hgm hgb
  obtain ⟨Mv, hMv⟩ := hvb
  obtain ⟨Mg, hMg⟩ := hgb
  have hlohi : qlo ≤ qhi := by
    obtain ⟨x, hx⟩ := (hqb i).exists
    exact hx.1.trans hx.2
  obtain ⟨q3, hq3m, hq3b, hq3ae, hq31⟩ := Replace.clamp_facts hqm hlohi hqb hq1
  rw [GlobalPI.repLaw_congr_ae _ β hq3ae]
  simp_rw [Replace.siteCond_congr_ae _ β hq3ae]
  set S := shortKernel d ((d : ℝ) - 2) a p R ε with hS
  have hq3b' : ∀ i z, qlo ≤ q3 i z ∧ q3 i z ≤ qH := fun i z =>
    ⟨(hq3b i z).1, (hq3b i z).2.trans (le_max_right _ _)⟩
  have hs : Std S β q3 qH := Replace.std_short d hd ha hp hR ε hβ hqlo hq3m hq3b' hq31
  have hSint : ∫ x, S x ∂torusHaar d = shortMass d ((d : ℝ) - 2) a p R :=
    (Replace.short_facts d hd ha hp hR ε).2.2.2.2
  have hZ : ∀ X, Real.exp (-c0) ≤ siteZ S β q3 X i ∧ siteZ S β q3 X i ≤ 1 := fun X => by
    have h := siteZ_bounds' hs.gm hs.g0 hs.gi hβ hβB hs.qm hs.q0 hs.qle hs.q1 X i
    rw [hSint] at h
    exact h
  have hZpos : ∀ X, 0 < siteZ S β q3 X i := fun X => hs.siteZ_pos X i
  have hgW0 : ∀ X, 0 ≤ gibbsWeight S β q3 X := gibbsWeight_nonneg hs.q0
  have hsW0 : ∀ X z, 0 ≤ siteWeight S β q3 X i z := fun X z => siteWeight_nonneg hs.q0 X i z
  have hconst : Measurable fun p : Config d N × Torus d => (p.1, (fun _ => p.2 : Config d 1)) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun _ => measurable_snd)
  have hvz : BM fun p : Config d N × Torus d => v p.1 (fun _ => p.2) :=
    ⟨hvm.comp hconst, Mv, fun p => hMv _ _⟩
  have hpa : MeasurableSet (pairAnnulus (d := d) i j ℓ) := by
    have hc : Measurable fun X : Config d N => torusDist (X i - X j) :=
      (continuous_torusDist.comp ((continuous_apply i).sub (continuous_apply j))).measurable
    exact (measurableSet_le measurable_const hc).inter (measurableSet_lt hc measurable_const)
  have hgs0 : ∀ X Y, 0 ≤ pairGradSq v i j hv X Y := fun X Y => by
    rw [pairGradSq]; exact sq_nonneg _
  have hg1 : BM fun p : Config d N × Torus d => pairGradSq v i j hv p.1 (fun _ => p.2) :=
    by
      have hm := hgm.comp hconst
      simp only [Function.comp_def, Function.uncurry_apply_pair] at hm
      exact ⟨hm, Mg, fun p => by rw [abs_of_nonneg (hgs0 _ _)]; exact hMg _ _⟩
  have hA := repLaw_ind_le hs i (fun X => (hZ X).1) hpa hvz
  have hB := le_repLaw_site hs i (fun X => (hZ X).2)
    (F := fun X Y => pairGradSq v i j hv X Y + β * v X Y ^ 2)
    (fun X Y => add_nonneg (hgs0 X Y) (mul_nonneg hβ (sq_nonneg _)))
    (hg1.add ((hvz.pow 2).const_mul β))
  beta_reduce at hB
  have hK := pair_key hs hc1 hCB hC2 hℓ hq3b'
    (fun q0 q1 h0 h1 hb0 hb1 lam hlam O X z w hw =>
      Hf ε hε hεR ℓ hℓ hℓ0 hsq q0 q1 h0 h1 hb0 hb1 lam hlam O X z w hw) hij hv hvz hg1 hpa
  have hKc : 0 ≤ β / N * ℓ ^ (-(d : ℝ)) := by positivity
  have hZp := Zp_pos hs.gm hs.g0 hβ hs.qm hs.q0 hs.qle hs.q1
  refine (mul_le_mul_of_nonneg_left hA hKc).trans ?_
  rw [show ∀ a b c e : ℝ, a * (e * b / c) = e * (a * b) / c from fun a b c e => by ring]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hK (Real.exp_pos c0).le) hZp.le).trans ?_
  rw [show ∀ a b c e : ℝ, e * (a * b) / c = e * a * (b / c) from fun a b c e => by ring]
  exact mul_le_mul_of_nonneg_left hB (by positivity)

end

end UniformLSI.Lib.Sparse
