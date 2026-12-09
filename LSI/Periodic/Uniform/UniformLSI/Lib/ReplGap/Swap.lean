module

public import Mathlib
public import UniformLSI.Lib.ReplGap.Energy

/-!
# Replacement dynamics: the cross-term symmetrization

For `i ≠ j`, the two-site functional
`T(Ψ) = ∫_P ∫∫ e^{-λ g(z-v)} w_i(X,z) w_j(X,v) Ψ(X,z,v)`
is invariant under the swaps `X_i ↔ z` and `X_j ↔ v` (detailed balance at sites `i` and `j`),
which yields the four-point formula `cross_swap`.
-/

@[expose] public section

open MeasureTheory Filter

namespace UniformLSI.Lib.ReplGap

open UniformLSI UniformLSI.Lib.CondPI

variable {d N : ℕ}

/-- `T(Ψ) = ∫_P ∫∫ e^{-λ g(z-v)} w_i(X,z) w_j(X,v) Ψ(X,z,v)`. -/
noncomputable def swapInt (g : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ) (i j : Fin N)
    (Ψ : Config d N → Torus d → Torus d → ℝ) : ℝ :=
  ∫ X, ∫ z, ∫ v, Real.exp (-(β / N * g (z - v))) * siteWeight g β q X i z *
    siteWeight g β q X j v * Ψ X z v ∂torusHaar d ∂torusHaar d ∂repLaw g β q

/-- `Φ(X, Y) = ∫ e^{-λ g(v - Y_i)} w_j(X,v) Ψ(X, Y_i, v) dv`. -/
noncomputable def phiI (g : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ) (i j : Fin N)
    (Ψ : Config d N → Torus d → Torus d → ℝ) (X Y : Config d N) : ℝ :=
  ∫ v, Real.exp (-(β / N * g (v - Y i))) * siteWeight g β q X j v * Ψ X (Y i) v ∂torusHaar d

/-- `Φ(X, Y) = ∫ e^{-λ g(z - Y_j)} w_i(X,z) Ψ(X, z, Y_j) dz`. -/
noncomputable def phiJ (g : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ) (i j : Fin N)
    (Ψ : Config d N → Torus d → Torus d → ℝ) (X Y : Config d N) : ℝ :=
  ∫ z, Real.exp (-(β / N * g (z - Y j))) * siteWeight g β q X i z * Ψ X z (Y j) ∂torusHaar d

/-- Bounded measurable three-argument functions. -/
abbrev BM3 (Ψ : Config d N → Torus d → Torus d → ℝ) : Prop :=
  BM (fun p : Config d N × (Torus d × Torus d) => Ψ p.1 p.2.1 p.2.2)

section Swap

variable {g : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ} {qp : ℝ}

theorem g_sub_comm (hge : ∀ x, g (-x) = g x) (a b : Torus d) : g (a - b) = g (b - a) := by
  rw [← hge, neg_sub]

theorem bm_expg (hs : Std g β q qp) :
    BM (fun p : Torus d × Torus d => Real.exp (-(β / N * g (p.1 - p.2)))) :=
  ⟨(measurable_const.mul (hs.gm.comp (measurable_fst.sub measurable_snd))).neg.exp, 1, fun p => by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (div_nonneg hs.β0 (Nat.cast_nonneg _)) (hs.g0 _)⟩

theorem sitePot_update_other {i j : Fin N} (hij : i ≠ j) (X : Config d N) (z v : Torus d) :
    sitePot g β (Function.update X i z) j v =
        β / N * (g (v - z) + ∑ k ∈ (Finset.univ.erase j).erase i, g (v - X k)) ∧
      sitePot g β X j v =
        β / N * (g (v - X i) + ∑ k ∈ (Finset.univ.erase j).erase i, g (v - X k)) := by
  have hmem : i ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩
  unfold sitePot
  constructor
  · rw [← Finset.add_sum_erase _ _ hmem, Function.update_self]
    congr 2
    exact Finset.sum_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  · rw [← Finset.add_sum_erase _ _ hmem]

/-- `e^{-λ g(v - X_i)} w_j(X^{i→z}, v) = e^{-λ g(v - z)} w_j(X, v)` for `i ≠ j`. -/
theorem exp_mul_siteWeight_update {i j : Fin N} (hij : i ≠ j) (X : Config d N) (z v : Torus d) :
    Real.exp (-(β / N * g (v - X i))) * siteWeight g β q (Function.update X i z) j v =
      Real.exp (-(β / N * g (v - z))) * siteWeight g β q X j v := by
  obtain ⟨h1, h2⟩ := sitePot_update_other (g := g) (β := β) hij X z v
  unfold siteWeight
  rw [h1, h2]
  set R := ∑ k ∈ (Finset.univ.erase j).erase i, g (v - X k)
  calc Real.exp (-(β / N * g (v - X i))) * (q j v * Real.exp (-(β / N * (g (v - z) + R))))
      = q j v * Real.exp (-(β / N * g (v - X i)) + -(β / N * (g (v - z) + R))) := by
        rw [Real.exp_add]; ring
    _ = q j v * Real.exp (-(β / N * g (v - z)) + -(β / N * (g (v - X i) + R))) := by
        congr 2; ring
    _ = _ := by rw [Real.exp_add]; ring

theorem bm_phiI (hs : Std g β q qp) (i j : Fin N) {Ψ : Config d N → Torus d → Torus d → ℝ}
    (hΨ : BM3 Ψ) : BM (Function.uncurry (phiI g β q i j Ψ)) := by
  have hF : BM (fun r : (Config d N × Config d N) × Torus d =>
      Real.exp (-(β / N * g (r.2 - r.1.2 i))) * siteWeight g β q r.1.1 j r.2 *
        Ψ r.1.1 (r.1.2 i) r.2) :=
    (((bm_expg hs).comp (measurable_snd.prodMk
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)))).mul
      ((bm_siteWeight hs.gm hs.g0 hs.β0 hs.qm hs.q0 hs.qle j).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
      (hΨ.comp (φ := fun r : (Config d N × Config d N) × Torus d => (r.1.1, (r.1.2 i, r.2)))
        ((measurable_fst.comp measurable_fst).prodMk
          (((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk
            measurable_snd)))
  exact hF.integral_right

theorem bm_phiJ (hs : Std g β q qp) (i j : Fin N) {Ψ : Config d N → Torus d → Torus d → ℝ}
    (hΨ : BM3 Ψ) : BM (Function.uncurry (phiJ g β q i j Ψ)) := by
  have hF : BM (fun r : (Config d N × Config d N) × Torus d =>
      Real.exp (-(β / N * g (r.2 - r.1.2 j))) * siteWeight g β q r.1.1 i r.2 *
        Ψ r.1.1 r.2 (r.1.2 j)) :=
    (((bm_expg hs).comp (measurable_snd.prodMk
        ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)))).mul
      ((bm_siteWeight hs.gm hs.g0 hs.β0 hs.qm hs.q0 hs.qle i).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
      (hΨ.comp (φ := fun r : (Config d N × Config d N) × Torus d => (r.1.1, (r.2, r.1.2 j)))
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.prodMk
            ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)))))
  exact hF.integral_right

theorem swapInt_eq_siteInt_i (hs : Std g β q qp) (i j : Fin N)
    (Ψ : Config d N → Torus d → Torus d → ℝ) :
    swapInt g β q i j Ψ = siteInt g β q i (phiI g β q i j Ψ) := by
  unfold swapInt siteInt phiI
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Function.update_self]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only
  rw [g_sub_comm hs.ge v z]
  ring

theorem swapInt_eq_siteInt_j (hs : Std g β q qp) (i j : Fin N)
    {Ψ : Config d N → Torus d → Torus d → ℝ} (hΨ : BM3 Ψ) :
    swapInt g β q i j Ψ = siteInt g β q j (phiJ g β q i j Ψ) := by
  unfold swapInt siteInt phiJ
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  have hw := bm_siteWeight hs.gm hs.g0 hs.β0 hs.qm hs.q0 hs.qle (N := N) (β := β) (q := q)
  have hF : BM (Function.uncurry fun z v : Torus d => Real.exp (-(β / N * g (z - v))) *
      siteWeight g β q X i z * siteWeight g β q X j v * Ψ X z v) :=
    (((bm_expg hs).mul ((hw i).comp (measurable_const.prodMk measurable_fst))).mul
      ((hw j).comp (measurable_const.prodMk measurable_snd))).mul
      (hΨ.comp (φ := fun p : Torus d × Torus d => (X, p)) (measurable_const.prodMk measurable_id))
  simp only
  rw [integral_integral_comm_of_bm hF]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [Function.update_self]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  ring

/-- Swap at site `i`: `Ψ ↦ Ψ(X^{i→z}, X_i, v)`. -/
def swapI (i : Fin N) (Ψ : Config d N → Torus d → Torus d → ℝ) :
    Config d N → Torus d → Torus d → ℝ :=
  fun X z v => Ψ (Function.update X i z) (X i) v

/-- Swap at site `j`: `Ψ ↦ Ψ(X^{j→v}, z, X_j)`. -/
def swapJ (j : Fin N) (Ψ : Config d N → Torus d → Torus d → ℝ) :
    Config d N → Torus d → Torus d → ℝ :=
  fun X z v => Ψ (Function.update X j v) z (X j)

theorem BM3.swapI {Ψ : Config d N → Torus d → Torus d → ℝ} (hΨ : BM3 Ψ) (i : Fin N) :
    BM3 (swapI i Ψ) :=
  hΨ.comp (φ := fun p : Config d N × (Torus d × Torus d) =>
      (Function.update p.1 i p.2.1, (p.1 i, p.2.2)))
    (((measurable_update_pair i).comp (measurable_fst.prodMk
    (measurable_fst.comp measurable_snd))).prodMk
    (((measurable_pi_apply i).comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))

theorem BM3.swapJ {Ψ : Config d N → Torus d → Torus d → ℝ} (hΨ : BM3 Ψ) (j : Fin N) :
    BM3 (swapJ j Ψ) :=
  hΨ.comp (φ := fun p : Config d N × (Torus d × Torus d) =>
      (Function.update p.1 j p.2.2, (p.2.1, p.1 j)))
    (((measurable_update_pair j).comp (measurable_fst.prodMk
    (measurable_snd.comp measurable_snd))).prodMk
    ((measurable_fst.comp measurable_snd).prodMk ((measurable_pi_apply j).comp measurable_fst)))

theorem swapInt_swapI (hs : Std g β q qp) {i j : Fin N} (hij : i ≠ j)
    {Ψ : Config d N → Torus d → Torus d → ℝ} (hΨ : BM3 Ψ) :
    swapInt g β q i j Ψ = swapInt g β q i j (swapI i Ψ) := by
  rw [swapInt_eq_siteInt_i hs, swapInt_eq_siteInt_i hs, siteInt_swap hs i (bm_phiI hs i j hΨ)]
  unfold siteInt
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  congr 1
  unfold phiI swapI
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [Function.update_self]
  rw [exp_mul_siteWeight_update hij]

theorem swapInt_swapJ (hs : Std g β q qp) {i j : Fin N} (hij : i ≠ j)
    {Ψ : Config d N → Torus d → Torus d → ℝ} (hΨ : BM3 Ψ) :
    swapInt g β q i j Ψ = swapInt g β q i j (swapJ j Ψ) := by
  rw [swapInt_eq_siteInt_j hs i j hΨ, swapInt_eq_siteInt_j hs i j (hΨ.swapJ j),
    siteInt_swap hs j (bm_phiJ hs i j hΨ)]
  unfold siteInt
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only
  congr 1
  unfold phiJ swapJ
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Function.update_self]
  rw [exp_mul_siteWeight_update hij.symm]

theorem phiI_add (hs : Std g β q qp) (i j : Fin N) {Ψ Ψ' : Config d N → Torus d → Torus d → ℝ}
    (hΨ : BM3 Ψ) (hΨ' : BM3 Ψ') (X Y : Config d N) :
    phiI g β q i j (fun X z v => Ψ X z v + Ψ' X z v) X Y =
      phiI g β q i j Ψ X Y + phiI g β q i j Ψ' X Y := by
  have hint : ∀ {Φ : Config d N → Torus d → Torus d → ℝ}, BM3 Φ →
      Integrable (fun v => Real.exp (-(β / N * g (v - Y i))) * siteWeight g β q X j v *
        Φ X (Y i) v) (torusHaar d) := fun {Φ} hΦ =>
    ((((bm_expg hs).comp (measurable_id.prodMk measurable_const)).mul (hs.bm_w X j)).mul
      (hΦ.comp (φ := fun v : Torus d => (X, (Y i, v)))
        (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).integrable
  unfold phiI
  simp only [mul_add]
  exact integral_add (hint hΨ) (hint hΨ')

theorem swapInt_add (hs : Std g β q qp) (i j : Fin N)
    {Ψ Ψ' : Config d N → Torus d → Torus d → ℝ} (hΨ : BM3 Ψ) (hΨ' : BM3 Ψ') :
    swapInt g β q i j (fun X z v => Ψ X z v + Ψ' X z v) =
      swapInt g β q i j Ψ + swapInt g β q i j Ψ' := by
  rw [swapInt_eq_siteInt_i hs, swapInt_eq_siteInt_i hs, swapInt_eq_siteInt_i hs,
    siteInt_congr (phiI_add hs i j hΨ hΨ'),
    siteInt_add hs i (bm_phiI hs i j hΨ) (bm_phiI hs i j hΨ')]

theorem swapInt_congr {i j : Fin N} {Ψ Ψ' : Config d N → Torus d → Torus d → ℝ}
    (h : ∀ X z v, Ψ X z v = Ψ' X z v) : swapInt g β q i j Ψ = swapInt g β q i j Ψ' := by
  have : Ψ = Ψ' := funext fun X => funext fun z => funext fun v => h X z v
  rw [this]

theorem Std.cross_swap (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) {i j : Fin N}
    (hij : i ≠ j) :
    ∫ X, ∫ z, ∫ v, Real.exp (-(β / N * g (z - v))) * incr g β q f X i z * incr g β q f X j v
        ∂torusHaar d ∂torusHaar d ∂repLaw g β q =
      1 / 4 * ∫ X, ∫ z, ∫ v, Real.exp (-(β / N * g (z - v))) * siteWeight g β q X i z *
        siteWeight g β q X j v * (f X - f (Function.update X i z) - f (Function.update X j v) +
          f (Function.update (Function.update X i z) j v)) ^ 2
        ∂torusHaar d ∂torusHaar d ∂repLaw g β q := by
  set Ψ0 : Config d N → Torus d → Torus d → ℝ := fun X z v =>
    (f (Function.update X i z) - f X) * (f (Function.update X j v) - f X) with hΨ0
  have hup_i : Measurable fun p : Config d N × (Torus d × Torus d) =>
      Function.update p.1 i p.2.1 :=
    (measurable_update_pair i).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hup_j : Measurable fun p : Config d N × (Torus d × Torus d) =>
      Function.update p.1 j p.2.2 :=
    (measurable_update_pair j).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hB0 : BM3 Ψ0 :=
    ((hf.comp hup_i).sub (hf.comp measurable_fst)).mul ((hf.comp hup_j).sub (hf.comp measurable_fst))
  have hB1 := hB0.swapI i
  have hB2 := hB0.swapJ j
  have hB3 := hB1.swapJ j
  have hLHS : ∫ X, ∫ z, ∫ v, Real.exp (-(β / N * g (z - v))) * incr g β q f X i z *
      incr g β q f X j v ∂torusHaar d ∂torusHaar d ∂repLaw g β q = swapInt g β q i j Ψ0 := by
    unfold swapInt incr
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [hΨ0]
    ring
  have e1 := swapInt_swapI hs hij hB0
  have e2 := swapInt_swapJ hs hij hB0
  have e3 := swapInt_swapJ hs hij hB1
  have hsum : swapInt g β q i j Ψ0 + swapInt g β q i j (swapI i Ψ0) +
      swapInt g β q i j (swapJ j Ψ0) + swapInt g β q i j (swapJ j (swapI i Ψ0)) =
      swapInt g β q i j (fun X z v => (f X - f (Function.update X i z) -
        f (Function.update X j v) + f (Function.update (Function.update X i z) j v)) ^ 2) := by
    have hB01 : BM3 (fun X z v => Ψ0 X z v + swapI i Ψ0 X z v) := hB0.add hB1
    have hB012 : BM3 (fun X z v => Ψ0 X z v + swapI i Ψ0 X z v + swapJ j Ψ0 X z v) :=
      hB01.add hB2
    rw [← swapInt_add hs i j hB0 hB1, ← swapInt_add hs i j hB01 hB2,
      ← swapInt_add hs i j hB012 hB3]
    refine swapInt_congr fun X z v => ?_
    have h1 : Function.update (Function.update X i z) i (X i) = X := by
      rw [Function.update_idem, Function.update_eq_self]
    have h2 : Function.update (Function.update X j v) j (X j) = X := by
      rw [Function.update_idem, Function.update_eq_self]
    have h3 : Function.update (Function.update X j v) i z =
        Function.update (Function.update X i z) j v := Function.update_comm hij.symm v z X
    have h4 : Function.update X j v i = X i := Function.update_of_ne hij v X
    have h5 : Function.update (Function.update (Function.update X i z) j v) i (X i) =
        Function.update X j v := by
      rw [Function.update_comm hij.symm, Function.update_idem, Function.update_eq_self]
    have h6 : Function.update (Function.update (Function.update X i z) j v) j (X j) =
        Function.update X i z := by
      rw [Function.update_idem, Function.update_comm hij, Function.update_eq_self]
    simp only [hΨ0, swapI, swapJ]
    rw [h3, h4, h1, h2, h5, h6]
    ring
  rw [hLHS]
  show swapInt g β q i j Ψ0 = 1 / 4 * swapInt g β q i j (fun X z v => (f X -
    f (Function.update X i z) - f (Function.update X j v) +
      f (Function.update (Function.update X i z) j v)) ^ 2)
  rw [← hsum, ← e1, ← e2, ← e3, ← e1]
  ring

end Swap

/-! ### Public statement -/

theorem cross_swap {g : Torus d → ℝ} (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hge : ∀ x, g (-x) = g x) (hgi : Integrable g (torusHaar d)) {β : ℝ} (hβ : 0 ≤ β)
    {q : Fin N → Torus d → ℝ} {qp : ℝ} (hqm : ∀ i, Measurable (q i))
    (hq : ∀ i z, 0 ≤ q i z ∧ q i z ≤ qp) (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1)
    {f : Config d N → ℝ} (hfm : Measurable f) (hfb : ∃ C, ∀ X, |f X| ≤ C) {i j : Fin N}
    (hij : i ≠ j) :
    ∫ X, ∫ z, ∫ v, Real.exp (-(β / N * g (z - v))) * incr g β q f X i z * incr g β q f X j v
        ∂torusHaar d ∂torusHaar d ∂repLaw g β q =
      1 / 4 * ∫ X, ∫ z, ∫ v, Real.exp (-(β / N * g (z - v))) * siteWeight g β q X i z *
        siteWeight g β q X j v * (f X - f (Function.update X i z) - f (Function.update X j v) +
          f (Function.update (Function.update X i z) j v)) ^ 2
        ∂torusHaar d ∂torusHaar d ∂repLaw g β q :=
  (Std.of hgm hg0 hge hgi hβ hqm hq hq1).cross_swap ⟨hfm, hfb⟩ hij

end UniformLSI.Lib.ReplGap
