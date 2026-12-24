module

public import Mathlib
public import UniformLSI.Lib.Mobile.Blocks

/-!
# Mixed second derivatives of the pair block: explicit formula and symmetries
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
open Matrix

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.PosSplit

noncomputable section

/-- Partial derivative of a function on `ℝ^d` in the coordinate direction `p`. -/
def pd {d : ℕ} (f : Eucl d → ℝ) (p : Fin d) (z : Eucl d) : ℝ :=
  fderiv ℝ f z (EuclideanSpace.single p 1)

theorem pd_contDiff {d : ℕ} {n : ℕ} {f : Eucl d → ℝ} (hf : ContDiff ℝ ((n : ℕ∞ω) + 1) f)
    (p : Fin d) : ContDiff ℝ n (pd f p) := by
  have h : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right le_rfl
  exact h.clm_apply contDiff_const

theorem fderiv_pd {d : ℕ} {f : Eucl d → ℝ} (hf : ContDiff ℝ 2 f) (q : Fin d) (z h : Eucl d) :
    fderiv ℝ (pd f q) z h = fderiv ℝ (fderiv ℝ f) z h (EuclideanSpace.single q 1) := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) z
  have hc := (ContinuousLinearMap.apply ℝ ℝ
    (EuclideanSpace.single q (1 : ℝ))).hasFDerivAt.comp z h1.hasFDerivAt
  have e : pd f q = (⇑(ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q (1 : ℝ)))) ∘
      fderiv ℝ f := rfl
  rw [e, hc.fderiv]
  rfl

theorem fderiv_fderiv_symm {d : ℕ} {f : Eucl d → ℝ} (hf : ContDiff ℝ 2 f) (z u v : Eucl d) :
    fderiv ℝ (fderiv ℝ f) z u v = fderiv ℝ (fderiv ℝ f) z v u :=
  (hf.contDiffAt.isSymmSndFDerivAt (by simp)) u v

theorem pd_inner_formula {d : ℕ} {F G : Eucl d → ℝ} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 1 G)
    (u' v : Eucl d) (q : Fin d) :
    fderiv ℝ (fun v' => F (u' - v') * ((G u' + G v') / 2)) v (EuclideanSpace.single q 1) =
      -(pd F q (u' - v)) * ((G u' + G v) / 2) + F (u' - v) * (pd G q v / 2) := by
  have hFd : DifferentiableAt ℝ F (u' - v) := (hF.differentiable (by norm_num)) _
  have hGd : DifferentiableAt ℝ G v := (hG.differentiable (by norm_num)) _
  have h1 : HasFDerivAt (fun v' => F (u' - v'))
      ((fderiv ℝ F (u' - v)).comp (-(ContinuousLinearMap.id ℝ _))) v :=
    hFd.hasFDerivAt.comp v ((hasFDerivAt_id v).const_sub u')
  have h2 : HasFDerivAt (fun v' => (G u' + G v') / 2) ((1 / 2 : ℝ) • fderiv ℝ G v) v := by
    have := (hGd.hasFDerivAt.const_add (G u')).const_smul (1 / 2 : ℝ)
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    show _ = _
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h3 : HasFDerivAt (fun v' => F (u' - v') * ((G u' + G v') / 2)) _ v := h1.mul h2
  rw [h3.fderiv]
  simp [pd]
  ring

theorem mixed_formula {d : ℕ} {F G : Eucl d → ℝ} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 1 G)
    (u v : Eucl d) (p q : Fin d) :
    fderiv ℝ (fun u' => fderiv ℝ (fun v' => F (u' - v') * ((G u' + G v') / 2)) v
        (EuclideanSpace.single q 1)) u (EuclideanSpace.single p 1) =
      -(pd (pd F q) p (u - v)) * ((G u + G v) / 2) - pd F q (u - v) * pd G p u / 2 +
        pd F p (u - v) * (pd G q v) / 2 := by
  simp only [pd_inner_formula hF hG]
  have hF1 : ContDiff ℝ 1 (pd F q) := pd_contDiff (n := 1) (by convert hF using 1; norm_num) q
  have hG0 : DifferentiableAt ℝ G u := (hG.differentiable (by norm_num)) _
  have hFd : DifferentiableAt ℝ F (u - v) := (hF.differentiable (by norm_num)) _
  have hPd : DifferentiableAt ℝ (pd F q) (u - v) := (hF1.differentiable (by norm_num)) _
  have e1 : HasFDerivAt (fun u' => pd F q (u' - v)) (fderiv ℝ (pd F q) (u - v)) u := by
    have := hPd.hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const v)
    rw [ContinuousLinearMap.comp_id] at this
    exact this
  have e2 : HasFDerivAt (fun u' => (G u' + G v) / 2) ((1 / 2 : ℝ) • fderiv ℝ G u) u := by
    have := (hG0.hasFDerivAt.add_const (G v)).const_smul (1 / 2 : ℝ)
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    show _ = _
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have e3 : HasFDerivAt (fun u' => F (u' - v)) (fderiv ℝ F (u - v)) u := by
    have := hFd.hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const v)
    rw [ContinuousLinearMap.comp_id] at this
    exact this
  have e4 : HasFDerivAt (fun u' => -(pd F q (u' - v)) * ((G u' + G v) / 2) +
      F (u' - v) * (pd G q v / 2)) _ u := ((e1.neg).mul e2).add (e3.mul_const (pd G q v / 2))
  rw [e4.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, Pi.neg_apply, smul_eq_mul]
  simp only [fderiv_pd hF]
  simp only [pd]
  simp only [fderiv_pd hF]
  ring

theorem pd_cd1 {d : ℕ} {f : Eucl d → ℝ} (hf : ContDiff ℝ 2 f) (p : Fin d) :
    ContDiff ℝ 1 (pd f p) :=
  pd_contDiff (n := 1) (by convert hf using 1; norm_num) p

theorem pd_cd2 {d : ℕ} {f : Eucl d → ℝ} (hf : ContDiff ℝ 3 f) (p : Fin d) :
    ContDiff ℝ 2 (pd f p) :=
  pd_contDiff (n := 2) (by convert hf using 1; norm_num) p

theorem pd_cd3 {d : ℕ} {f : Eucl d → ℝ} (hf : ContDiff ℝ 4 f) (p : Fin d) :
    ContDiff ℝ 3 (pd f p) :=
  pd_contDiff (n := 3) (by convert hf using 1; norm_num) p

theorem pd_pd_symm {d : ℕ} {f : Eucl d → ℝ} (hf : ContDiff ℝ 2 f) (p q : Fin d) :
    pd (pd f p) q = pd (pd f q) p := by
  funext z
  simp only [pd]
  rw [fderiv_pd hf, fderiv_pd hf]
  exact fderiv_fderiv_symm hf z _ _

theorem pd3_symm_outer {d : ℕ} {f : Eucl d → ℝ} (hf : ContDiff ℝ 3 f) (a b c : Fin d) :
    pd (pd (pd f a) b) c = pd (pd (pd f a) c) b :=
  pd_pd_symm (pd_cd2 hf a ) b c

theorem pd3_symm_inner {d : ℕ} {f : Eucl d → ℝ} (hf : ContDiff ℝ 3 f) (a b c : Fin d) :
    pd (pd (pd f a) b) c = pd (pd (pd f b) a) c := by
  have : pd (pd f a) b = pd (pd f b) a := pd_pd_symm (hf.of_le (by norm_num)) a b
  rw [this]

/-- Explicit form of the mixed second derivative of `F(u - v) (G u + G v) / 2`. -/
def Cx {d : ℕ} (F G : Eucl d → ℝ) (u v : Eucl d) (p q : Fin d) : ℝ :=
  -(pd (pd F q) p (u - v)) * ((G u + G v) / 2) - pd F q (u - v) * pd G p u / 2 +
    pd F p (u - v) * (pd G q v) / 2

/-- The `v`-derivative of the explicit form. -/
def Dx {d : ℕ} (F G : Eucl d → ℝ) (u v : Eucl d) (p q s : Fin d) : ℝ :=
  pd (pd (pd F q) p) s (u - v) * ((G u + G v) / 2) - pd (pd F q) p (u - v) * (pd G s v / 2) +
    pd (pd F q) s (u - v) * pd G p u / 2 - pd (pd F p) s (u - v) * pd G q v / 2 +
    pd F p (u - v) * pd (pd G q) s v / 2

theorem Cx_deriv {d : ℕ} {F G : Eucl d → ℝ} (hF : ContDiff ℝ 3 F) (hG : ContDiff ℝ 2 G)
    (u v : Eucl d) (p q : Fin d) :
    DifferentiableAt ℝ (fun v' => Cx F G u v' p q) v ∧
      ∀ s, fderiv ℝ (fun v' => Cx F G u v' p q) v (EuclideanSpace.single s 1) =
        Dx F G u v p q s := by
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  have hH : DifferentiableAt ℝ (pd (pd F q) p) (u - v) :=
    ((pd_cd1 (pd_cd2 hF q) p).differentiable (by norm_num)) _
  have hPq : DifferentiableAt ℝ (pd F q) (u - v) :=
    ((pd_cd2 hF q).differentiable (by norm_num)) _
  have hPp : DifferentiableAt ℝ (pd F p) (u - v) :=
    ((pd_cd2 hF p).differentiable (by norm_num)) _
  have hGq : DifferentiableAt ℝ (pd G q) v := ((pd_cd1 hG q).differentiable (by norm_num)) _
  have hGv : DifferentiableAt ℝ G v := (hG1.differentiable (by norm_num)) _
  have sub1 : ∀ {g : Eucl d → ℝ}, DifferentiableAt ℝ g (u - v) →
      HasFDerivAt (fun v' => g (u - v')) ((fderiv ℝ g (u - v)).comp (-(ContinuousLinearMap.id ℝ _))) v :=
    fun hg => hg.hasFDerivAt.comp v ((hasFDerivAt_id v).const_sub u)
  have h2 : HasFDerivAt (fun v' => (G u + G v') / 2) ((1 / 2 : ℝ) • fderiv ℝ G v) v := by
    have := (hGv.hasFDerivAt.const_add (G u)).const_smul (1 / 2 : ℝ)
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    show _ = _
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hX := ((((sub1 hH).neg).mul h2).sub (((sub1 hPq).mul_const (pd G p u)).const_mul (1 / 2 : ℝ))).add
      (((sub1 hPp).mul hGq.hasFDerivAt).const_mul (1 / 2 : ℝ))
  have hall : HasFDerivAt (fun v' => Cx F G u v' p q) _ v :=
    hX.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
      simp only [Cx, Pi.mul_apply, Pi.neg_apply, Pi.add_apply, Pi.sub_apply]
      ring)
  refine ⟨hall.differentiableAt, fun s => ?_⟩
  rw [hall.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, _root_.sub_apply,
    ContinuousLinearMap.comp_apply, Pi.neg_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, map_neg]
  simp only [Dx, pd]
  ring

theorem liftE_neg {d : ℕ} (z : Eucl d) : liftE d (-z) = -liftE d z := by
  funext j
  simp [liftE, liftTorus]

theorem torusDist_neg {d : ℕ} (x : Torus d) : torusDist (-x) = torusDist x := by
  simp [torusDist]

/-- The cutoff on `ℝ^d`. -/
def Fe (d : ℕ) (ℓ : ℝ) : Eucl d → ℝ := fun z => cutF d ℓ (liftE d z)

/-- A torus function read on `ℝ^d`. -/
def Ae {d : ℕ} (A : Torus d → ℝ) : Eucl d → ℝ := fun z => A (liftE d z)

theorem contDiff_ofLp_fun (d : ℕ) : ContDiff ℝ ∞ (fun z : Eucl d => (fun j => z j)) :=
  contDiff_pi.2 fun j => (EuclideanSpace.proj j : Eucl d →L[ℝ] ℝ).contDiff

theorem Ae_contDiff {d : ℕ} {A : Torus d → ℝ} (hA : IsSmoothTorus A) : ContDiff ℝ ∞ (Ae A) :=
  hA.comp (contDiff_ofLp_fun d)

theorem Fe_contDiff (d : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) : ContDiff ℝ 4 (Fe d ℓ) :=
  contDiff_cutF_liftE d hℓ hℓ1

theorem Fe_neg (d : ℕ) (ℓ : ℝ) (z : Eucl d) : Fe d ℓ (-z) = Fe d ℓ z := by
  simp only [Fe, cutF, liftE_neg, torusDist_neg]

theorem pd_neg_of_even {d : ℕ} {F : Eucl d → ℝ} (hF : ContDiff ℝ 1 F) (h : ∀ z, F (-z) = F z)
    (q : Fin d) (z : Eucl d) : pd F q (-z) = -pd F q z := by
  have hd : DifferentiableAt ℝ F (-z) := (hF.differentiable (by norm_num)) _
  have hc := hd.hasFDerivAt.comp z (hasFDerivAt_id z).neg
  have e : (F ∘ fun x => -x) = F := funext h
  have h2 : fderiv ℝ F z = (fderiv ℝ F (-z)).comp (-(ContinuousLinearMap.id ℝ _)) := by
    rw [← hc.fderiv]
    simp only [Function.comp_def] at e ⊢
    rw [e]
  unfold pd
  rw [h2]
  simp

theorem pd_pd_even_of_even {d : ℕ} {F : Eucl d → ℝ} (hF : ContDiff ℝ 2 F) (h : ∀ z, F (-z) = F z)
    (p q : Fin d) (z : Eucl d) : pd (pd F q) p (-z) = pd (pd F q) p z := by
  have ho : ∀ z, pd F q (-z) = -pd F q z := pd_neg_of_even (hF.of_le (by norm_num)) h q
  have hd : DifferentiableAt ℝ (pd F q) (-z) := ((pd_cd1 hF q).differentiable (by norm_num)) _
  have hc := hd.hasFDerivAt.comp z (hasFDerivAt_id z).neg
  have e : (pd F q ∘ fun x => -x) = fun x => -pd F q x := funext ho
  have h2 : fderiv ℝ (pd F q) z = fderiv ℝ (pd F q) (-z) := by
    have h3 : fderiv ℝ (fun x => -pd F q x) z = (fderiv ℝ (pd F q) (-z)).comp (-(ContinuousLinearMap.id ℝ _)) := by
      rw [← e, hc.fderiv]
    rw [fderiv_fun_neg] at h3
    have h4 : fderiv ℝ (pd F q) z = (fderiv ℝ (pd F q) (-z)) := by
      ext w
      have := congrArg (fun L => L w) h3
      simpa using this
    exact h4
  show fderiv ℝ (pd F q) (-z) (EuclideanSpace.single p 1) =
    fderiv ℝ (pd F q) z (EuclideanSpace.single p 1)
  rw [h2]

theorem Cmix_eq {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) {A : Torus d → ℝ}
    (hA : IsSmoothTorus A) (u v : Eucl d) (p q : Fin d) :
    Cmix d ℓ A u v p q = Cx (Fe d ℓ) (Ae A) u v p q := by
  have hF2 : ContDiff ℝ 2 (Fe d ℓ) := (Fe_contDiff d hℓ hℓ1).of_le (by norm_num)
  have hG1 : ContDiff ℝ 1 (Ae A) := (Ae_contDiff hA).of_le (by simp)
  exact mixed_formula hF2 hG1 u v p q

theorem Cx_swap {d : ℕ} {F G : Eucl d → ℝ} (hF : ContDiff ℝ 2 F) (he : ∀ z, F (-z) = F z)
    (u v : Eucl d) (p q : Fin d) : Cx F G v u p q = Cx F G u v q p := by
  have h1 : v - u = -(u - v) := (neg_sub u v).symm
  have h2 : pd (pd F q) p = pd (pd F p) q := pd_pd_symm hF q p
  simp only [Cx, h1, pd_neg_of_even (hF.of_le (by norm_num)) he, pd_pd_even_of_even hF he]
  rw [h2]
  ring

theorem Cmix_swap {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) {A : Torus d → ℝ}
    (hA : IsSmoothTorus A) (u v : Eucl d) (p q : Fin d) :
    Cmix d ℓ A v u p q = Cmix d ℓ A u v q p := by
  rw [Cmix_eq hℓ hℓ1 hA, Cmix_eq hℓ hℓ1 hA]
  have hF2 : ContDiff ℝ 2 (Fe d ℓ) := (Fe_contDiff d hℓ hℓ1).of_le (by norm_num)
  exact Cx_swap hF2 (Fe_neg d ℓ) u v p q

theorem Eblk_symm {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) {A : Torus d → ℝ}
    (hA : IsSmoothTorus A) (u v : Eucl d) :
    Eblk d ℓ A v u = (Eblk d ℓ A u v).transpose := by
  funext p q
  simp only [Eblk, Matrix.transpose_apply, Cmix_swap hℓ hℓ1 hA v u]
  have : (if p = q then (1 : ℝ) else 0) = if q = p then 1 else 0 := by simp [eq_comm]
  rw [this]

theorem Dx_swap {d : ℕ} {F G : Eucl d → ℝ} (hF : ContDiff ℝ 3 F) (hG : ContDiff ℝ 2 G)
    (u v : Eucl d) (c p : Fin d) : Dx F G u v c c p = Dx F G u v c p c := by
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have h1 : pd (pd (pd F c) c) p (u - v) = pd (pd (pd F p) c) c (u - v) := by
    rw [pd3_symm_outer hF, pd3_symm_inner hF]
  have h2 : pd (pd F p) c = pd (pd F c) p := pd_pd_symm hF2 p c
  have h3 : pd (pd G p) c = pd (pd G c) p := pd_pd_symm hG p c
  simp only [Dx]
  rw [h1, h2, h3]
  ring

theorem Eblk_div_free {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) {A : Torus d → ℝ}
    (hA : IsSmoothTorus A) (u v : Eucl d) (p : Fin d) :
    ∑ q, fderiv ℝ (fun v' => Eblk d ℓ A u v' p q) v (EuclideanSpace.single q 1) = 0 := by
  have hF3 : ContDiff ℝ 3 (Fe d ℓ) := (Fe_contDiff d hℓ hℓ1).of_le (by norm_num)
  have hG2 : ContDiff ℝ 2 (Ae A) := (Ae_contDiff hA).of_le (by simp)
  have hE : ∀ (v' : Eucl d) (q : Fin d), Eblk d ℓ A u v' p q =
      (∑ c, Cx (Fe d ℓ) (Ae A) u v' c c) * (if p = q then 1 else 0) -
        Cx (Fe d ℓ) (Ae A) u v' q p := by
    intro v' q
    simp only [Eblk, Cmix_eq hℓ hℓ1 hA]
  have hq : ∀ q : Fin d, fderiv ℝ (fun v' => Eblk d ℓ A u v' p q) v (EuclideanSpace.single q 1) =
      (if p = q then 1 else 0) * (∑ c, Dx (Fe d ℓ) (Ae A) u v c c q) -
        Dx (Fe d ℓ) (Ae A) u v q p q := by
    intro q
    have hD : ∀ c c' : Fin d, HasFDerivAt (fun v' => Cx (Fe d ℓ) (Ae A) u v' c c')
        (fderiv ℝ (fun v' => Cx (Fe d ℓ) (Ae A) u v' c c') v) v :=
      fun c c' => (Cx_deriv hF3 hG2 u v c c').1.hasFDerivAt
    have hS := (HasFDerivAt.fun_sum (u := Finset.univ) (fun c _ => hD c c)).mul_const
      (if p = q then (1 : ℝ) else 0)
    have hT : HasFDerivAt (fun v' => (∑ c, Cx (Fe d ℓ) (Ae A) u v' c c) * (if p = q then (1 : ℝ) else 0) -
        Cx (Fe d ℓ) (Ae A) u v' q p) _ v := hS.sub (hD q p)
    have hfun : (fun v' => Eblk d ℓ A u v' p q) = fun v' =>
        (∑ c, Cx (Fe d ℓ) (Ae A) u v' c c) * (if p = q then 1 else 0) -
          Cx (Fe d ℓ) (Ae A) u v' q p := funext fun v' => hE v' q
    rw [hfun, hT.fderiv]
    simp only [_root_.sub_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      fun c c' => (Cx_deriv hF3 hG2 u v c c').2 q]
  simp only [hq]
  rw [Finset.sum_sub_distrib]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [sub_eq_zero]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Dx_swap hF3 hG2 u v c p

end

end UniformLSI.Lib.Mobile
