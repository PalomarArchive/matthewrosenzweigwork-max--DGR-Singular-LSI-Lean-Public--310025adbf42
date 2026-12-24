module

public import Mathlib
public import UniformLSI.Lib.Mobile.BlockCurv

/-!
# The block matrix `E_ℓ` on the cover: smoothness, symmetry, divergence-free rows
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
open Matrix

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.PosSplit

noncomputable section

theorem contDiff_posE (d m : ℕ) (k : Fin m) : ContDiff ℝ ∞ (fun y : Cover d m => posE y k) := by
  have h : ContDiff ℝ ∞ (fun y : Cover d m => fun p : Fin d => y (k, p)) :=
    contDiff_pi.2 fun p => (EuclideanSpace.proj (k, p) : Cover d m →L[ℝ] ℝ).contDiff
  exact PiLp.contDiff_toLp.comp h

theorem coverProj_eq_liftE {d m : ℕ} (y : Cover d m) (k : Fin m) :
    coverProj y k = liftE d (posE y k) := rfl

/-- The (cover-level) weight `a_{ij}` as a function of the cover point and of a Euclidean point. -/
def Hs {d m : ℕ} (b : Torus d → ℝ) (ℓ L : ℝ) (S : Finset (Fin m))
    (p : Cover d m × Eucl d) : ℝ :=
  (1 + ∑ k ∈ S, (1 + b (liftE d (p.2 - posE p.1 k)) / (L * ℓ) ^ 2) ^ (-(((d : ℝ) + 1) / 2)))⁻¹

theorem aW_eq_Hs {d m : ℕ} (b : Torus d → ℝ) (ℓ L : ℝ) (y : Cover d m) (i j : Fin m)
    (z : Eucl d) :
    aW b ℓ L (coverProj y) i j (liftE d z) = Hs b ℓ L ((Finset.univ.erase i).erase j) (y, z) := by
  simp only [aW, nW, chiW, Hs, coverProj_eq_liftE, liftE_sub]

theorem Hs_contDiff {d m : ℕ} {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) (ℓ L : ℝ)
    (S : Finset (Fin m)) : ContDiff ℝ ∞ (Hs (d := d) (m := m) b ℓ L S) := by
  have hbE : ContDiff ℝ ∞ (Ae b) := Ae_contDiff hb.smooth
  have hbase : ∀ k : Fin m, ContDiff ℝ ∞ (fun p : Cover d m × Eucl d =>
      1 + b (liftE d (p.2 - posE p.1 k)) / (L * ℓ) ^ 2) := by
    intro k
    have h1 : ContDiff ℝ ∞ (fun p : Cover d m × Eucl d => p.2 - posE p.1 k) :=
      contDiff_snd.sub ((contDiff_posE d m k).comp contDiff_fst)
    exact contDiff_const.add ((hbE.comp h1).div_const _)
  have hpos : ∀ (k : Fin m) (p : Cover d m × Eucl d),
      1 + b (liftE d (p.2 - posE p.1 k)) / (L * ℓ) ^ 2 ≠ 0 := by
    intro k p
    have := hb.b_nonneg (liftE d (p.2 - posE p.1 k))
    have : 0 ≤ b (liftE d (p.2 - posE p.1 k)) / (L * ℓ) ^ 2 := by positivity
    linarith
  have hsum : ContDiff ℝ ∞ (fun p : Cover d m × Eucl d =>
      1 + ∑ k ∈ S, (1 + b (liftE d (p.2 - posE p.1 k)) / (L * ℓ) ^ 2) ^
        (-(((d : ℝ) + 1) / 2))) :=
    contDiff_const.add (ContDiff.sum fun k _ => (hbase k).rpow_const_of_ne (hpos k))
  refine ContDiff.inv hsum fun p => ?_
  have : 0 ≤ ∑ k ∈ S, (1 + b (liftE d (p.2 - posE p.1 k)) / (L * ℓ) ^ 2) ^
      (-(((d : ℝ) + 1) / 2)) :=
    Finset.sum_nonneg fun k _ => Real.rpow_nonneg (by
      have := hb.b_nonneg (liftE d (p.2 - posE p.1 k))
      have : 0 ≤ b (liftE d (p.2 - posE p.1 k)) / (L * ℓ) ^ 2 := by positivity
      linarith) _
  linarith

theorem isSmoothTorus_of_Ae {d : ℕ} {A : Torus d → ℝ} (h : ContDiff ℝ ∞ (Ae A)) :
    IsSmoothTorus A :=
  h.comp (PiLp.contDiff_toLp (p := 2) (𝕜 := ℝ) (E := fun _ : Fin d => ℝ))

theorem isSmoothTorus_aW {d m : ℕ} {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) (ℓ L : ℝ)
    (y : Cover d m) (i j : Fin m) : IsSmoothTorus (aW b ℓ L (coverProj y) i j) := by
  refine isSmoothTorus_of_Ae ?_
  have : Ae (aW b ℓ L (coverProj y) i j) = fun z => Hs b ℓ L ((Finset.univ.erase i).erase j) (y, z) :=
    funext fun z => aW_eq_Hs b ℓ L y i j z
  rw [this]
  exact (Hs_contDiff hb ℓ L _).comp (contDiff_const.prodMk contDiff_id)

theorem pd_slice {d m : ℕ} {H : Cover d m × Eucl d → ℝ} (hH : ContDiff ℝ ∞ H) (y : Cover d m)
    (z : Eucl d) (r : Fin d) :
    pd (fun z' => H (y, z')) r z = fderiv ℝ H (y, z) (0, EuclideanSpace.single r 1) := by
  have hd : DifferentiableAt ℝ H (y, z) := (hH.differentiable (by simp)) _
  have hc := hd.hasFDerivAt.comp z (hasFDerivAt_prodMk_right y z)
  rw [pd_apply]
  have : (fun z' => H (y, z')) = H ∘ fun z' => (y, z') := rfl
  rw [this, hc.fderiv]
  simp

theorem Cx_slice_contDiff {d m : ℕ} {F : Eucl d → ℝ} (hF : ContDiff ℝ 3 F)
    {H : Cover d m × Eucl d → ℝ} (hH : ContDiff ℝ ∞ H) {U V : Cover d m → Eucl d}
    (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) (p q : Fin d) :
    ContDiff ℝ 1 (fun y => Cx F (fun z => H (y, z)) (U y) (V y) p q) := by
  have hUV : ContDiff ℝ 1 (fun y => U y - V y) := (hU.sub hV).of_le (by simp)
  have hPP : ContDiff ℝ 1 (fun y => pd (pd F q) p (U y - V y)) := (pd_cd1 (pd_cd2 hF q) p).comp hUV
  have hP1 : ∀ r : Fin d, ContDiff ℝ 1 (fun y => pd F r (U y - V y)) := fun r =>
    ((pd_cd2 hF r).of_le (by norm_num)).comp hUV
  have hH1 : ContDiff ℝ 1 H := hH.of_le (by simp)
  have hHW : ∀ W : Cover d m → Eucl d, ContDiff ℝ ∞ W → ContDiff ℝ 1 (fun y => H (y, W y)) :=
    fun W hW => hH1.comp (contDiff_id.prodMk (hW.of_le (by simp)))
  have hDW : ∀ (W : Cover d m → Eucl d), ContDiff ℝ ∞ W → ∀ r : Fin d,
      ContDiff ℝ 1 (fun y => fderiv ℝ H (y, W y) (0, EuclideanSpace.single r 1)) := by
    intro W hW r
    have h1 : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (m := 1) (by simp)
    exact (h1.comp (contDiff_id.prodMk (hW.of_le (by simp)))).clm_apply contDiff_const
  unfold Cx
  simp only [pd_slice hH]
  exact ((hPP.neg.mul (((hHW U hU).add (hHW V hV)).div_const 2)).sub
    ((hP1 q).mul (hDW U hU p) |>.div_const 2)).add ((hP1 p).mul (hDW V hV q) |>.div_const 2)

theorem Eblock_eq_Cx {d m : ℕ} {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (L : ℝ) (y : Cover d m) (i j : Fin m) (p q : Fin d) :
    Eblock d m b ℓ L y i j p q =
      (∑ c, Cx (Fe d ℓ) (fun z => Hs b ℓ L ((Finset.univ.erase i).erase j) (y, z))
        (posE y i) (posE y j) c c) * (if p = q then 1 else 0) -
      Cx (Fe d ℓ) (fun z => Hs b ℓ L ((Finset.univ.erase i).erase j) (y, z))
        (posE y i) (posE y j) q p := by
  have hA := isSmoothTorus_aW hb ℓ L y i j
  have hAe : Ae (aW b ℓ L (coverProj y) i j) =
      fun z => Hs b ℓ L ((Finset.univ.erase i).erase j) (y, z) :=
    funext fun z => aW_eq_Hs b ℓ L y i j z
  simp only [Eblock, Eblk, Cmix_eq hℓ hℓ1 hA, hAe]

theorem Eblock_contDiff {d : ℕ} {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) (m : ℕ)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (L : ℝ) (i j : Fin m) (p q : Fin d) :
    ContDiff ℝ 1 (fun y : Cover d m => Eblock d m b ℓ L y i j p q) := by
  have hF3 : ContDiff ℝ 3 (Fe d ℓ) := (Fe_contDiff d hℓ hℓ1).of_le (by norm_num)
  have hH := Hs_contDiff hb ℓ L ((Finset.univ.erase i).erase j)
  have hcx := fun c c' => Cx_slice_contDiff hF3 hH (contDiff_posE d m i) (contDiff_posE d m j) c c'
  have : (fun y : Cover d m => Eblock d m b ℓ L y i j p q) = fun y =>
      (∑ c, Cx (Fe d ℓ) (fun z => Hs b ℓ L ((Finset.univ.erase i).erase j) (y, z))
        (posE y i) (posE y j) c c) * (if p = q then 1 else 0) -
      Cx (Fe d ℓ) (fun z => Hs b ℓ L ((Finset.univ.erase i).erase j) (y, z))
        (posE y i) (posE y j) q p :=
    funext fun y => Eblock_eq_Cx hb hℓ hℓ1 L y i j p q
  rw [this]
  have hs : ContDiff ℝ 1 (fun y : Cover d m =>
      ∑ c, Cx (Fe d ℓ) (fun z => Hs b ℓ L ((Finset.univ.erase i).erase j) (y, z))
        (posE y i) (posE y j) c c) := ContDiff.sum fun c _ => hcx c c
  exact (hs.mul contDiff_const).sub (hcx q p)

theorem Eell_continuous {d : ℕ} {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) (m : ℕ)
    {ℓ L : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (hL : 1 ≤ L) :
    Continuous (Eell d m b ℓ L) := by
  have _ := hL
  refine continuous_pi fun I => continuous_pi fun J => ?_
  unfold Eell
  by_cases h : I.1 = J.1
  · simp only [h, ite_true]; exact continuous_const
  · simp only [h, ite_false]
    exact (Eblock_contDiff hb m hℓ hℓ1 L I.1 J.1 I.2 J.2).continuous

theorem nW_symm {d m : ℕ} (b : Torus d → ℝ) (ℓ L : ℝ) (X : Config d m) (i j : Fin m)
    (z : Torus d) : nW b ℓ L X i j z = nW b ℓ L X j i z := by
  unfold nW
  rw [Finset.erase_right_comm]

theorem aW_symm {d m : ℕ} (b : Torus d → ℝ) (ℓ L : ℝ) (X : Config d m) (i j : Fin m) :
    aW b ℓ L X i j = aW b ℓ L X j i := by
  funext z
  simp only [aW, nW_symm b ℓ L X i j z]

theorem Eblock_symm {d : ℕ} {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) (m : ℕ)
    {ℓ L : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (y : Cover d m) (i j : Fin m) :
    Eblock d m b ℓ L y j i = (Eblock d m b ℓ L y i j).transpose := by
  unfold Eblock
  rw [aW_symm b ℓ L (coverProj y) j i]
  exact Eblk_symm hℓ hℓ1 (isSmoothTorus_aW hb ℓ L y i j) _ _

theorem Eell_symm {d : ℕ} {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) (m : ℕ)
    {ℓ L : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (hL : 1 ≤ L) (y : Cover d m) :
    (Eell d m b ℓ L y).transpose = Eell d m b ℓ L y := by
  have _ := hL
  funext I J
  simp only [Matrix.transpose_apply, Eell]
  by_cases h : I.1 = J.1
  · simp [h]
  · have h' : ¬ J.1 = I.1 := fun e => h e.symm
    simp only [h, h', ite_false]
    rw [Eblock_symm hb m hℓ hℓ1 y J.1 I.1]
    rfl

theorem Eblk_diff_right {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) {A : Torus d → ℝ}
    (hA : IsSmoothTorus A) (u v : Eucl d) (p q : Fin d) :
    DifferentiableAt ℝ (fun v' => Eblk d ℓ A u v' p q) v := by
  have hF3 : ContDiff ℝ 3 (Fe d ℓ) := (Fe_contDiff d hℓ hℓ1).of_le (by norm_num)
  have hG2 : ContDiff ℝ 2 (Ae A) := (Ae_contDiff hA).of_le (by simp)
  have hE : (fun v' => Eblk d ℓ A u v' p q) = fun v' =>
      (∑ c, Cx (Fe d ℓ) (Ae A) u v' c c) * (if p = q then 1 else 0) -
        Cx (Fe d ℓ) (Ae A) u v' q p := by
    funext v'
    simp only [Eblk, Cmix_eq hℓ hℓ1 hA]
  rw [hE]
  have hD := fun c c' => (Cx_deriv hF3 hG2 u v c c').1
  exact (DifferentiableAt.fun_sum (fun c _ => hD c c)).mul_const _ |>.sub (hD q p)

theorem Eell_div_free {d : ℕ} {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) (m : ℕ)
    {ℓ L : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (hL : 1 ≤ L) (y : Cover d m) (i j : Fin m)
    (hij : i ≠ j) (p : Fin d) :
    ∑ q, fderiv ℝ (fun y' => Eell d m b ℓ L y' (i, p) (j, q)) y
      (EuclideanSpace.single (j, q) 1) = 0 := by
  have _ := hL
  set A := aW b ℓ L (coverProj y) i j with hAdef
  have hA : IsSmoothTorus A := isSmoothTorus_aW hb ℓ L y i j
  have hdiv := Eblk_div_free hℓ hℓ1 hA (posE y i) (posE y j) p
  rw [← hdiv]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hEq : (fun y' : Cover d m => Eell d m b ℓ L y' (i, p) (j, q)) =
      fun y' => Eblock d m b ℓ L y' i j p q := by
    funext y'; simp [Eell, hij]
  rw [hEq]
  have hg : DifferentiableAt ℝ (fun y' : Cover d m => Eblock d m b ℓ L y' i j p q) y :=
    ((Eblock_contDiff hb m hℓ hℓ1 L i j p q).differentiable (by simp)) y
  set e : Cover d m := EuclideanSpace.single (j, q) 1 with he
  set e' : Eucl d := EuclideanSpace.single q 1 with he'
  have hline : ∀ t : ℝ, Eblock d m b ℓ L (y + t • e) i j p q =
      Eblk d ℓ A (posE y i) (posE y j + t • e') p q := by
    intro t
    have hcp : ∀ k, k ≠ j → coverProj (y + t • e) k = coverProj y k := by
      intro k hk
      funext r
      have : (e : Cover d m) (k, r) = 0 := by
        simp [he, hk]
      simp only [coverProj, PiLp.add_apply, PiLp.smul_apply, this]
      simp
    have hAA : aW b ℓ L (coverProj (y + t • e)) i j = A := by
      funext z
      simp only [aW, nW, hAdef]
      congr 2
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hcp k (Finset.ne_of_mem_erase hk)]
    have hpi : posE (y + t • e) i = posE y i := by
      ext r
      have : (e : Cover d m) (i, r) = 0 := by simp [he, hij]
      simp [posE, this]
    have hpj : posE (y + t • e) j = posE y j + t • e' := by
      ext r
      simp [posE, he, he', PiLp.single_apply]
    unfold Eblock
    rw [hAA, hpi, hpj]
  have h1 : HasDerivAt (fun t : ℝ => Eblock d m b ℓ L (y + t • e) i j p q)
      (fderiv ℝ (fun y' : Cover d m => Eblock d m b ℓ L y' i j p q) y e) 0 := by
    have hl : HasDerivAt (fun t : ℝ => y + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
    have hg' : HasFDerivAt (fun y' : Cover d m => Eblock d m b ℓ L y' i j p q)
        (fderiv ℝ (fun y' : Cover d m => Eblock d m b ℓ L y' i j p q) y) (y + (0 : ℝ) • e) := by
      simpa using hg.hasFDerivAt
    exact hg'.comp_hasDerivAt (0 : ℝ) hl
  have hh := Eblk_diff_right hℓ hℓ1 hA (posE y i) (posE y j) p q
  have h2 : HasDerivAt (fun t : ℝ => Eblk d ℓ A (posE y i) (posE y j + t • e') p q)
      (fderiv ℝ (fun v' => Eblk d ℓ A (posE y i) v' p q) (posE y j) e') 0 := by
    have hl : HasDerivAt (fun t : ℝ => posE y j + t • e') e' 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e').const_add (posE y j)
    have hh' : HasFDerivAt (fun v' => Eblk d ℓ A (posE y i) v' p q)
        (fderiv ℝ (fun v' => Eblk d ℓ A (posE y i) v' p q) (posE y j)) (posE y j + (0 : ℝ) • e') := by
      simpa using hh.hasFDerivAt
    exact hh'.comp_hasDerivAt (0 : ℝ) hl
  have h3 : (fun t : ℝ => Eblock d m b ℓ L (y + t • e) i j p q) =
      fun t => Eblk d ℓ A (posE y i) (posE y j + t • e') p q := funext hline
  rw [h3] at h1
  exact h1.unique h2

end

end UniformLSI.Lib.Mobile
