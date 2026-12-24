module

public import Mathlib
public import UniformLSI.Lib.ReplGap.Conv

/-!
# Replacement dynamics: the increments `F_i` and the expansion of `‖L_J f‖²`

With `F_i(z) = q_i(z) e^{-U_i(z)} [f(X^{i→z}) - f(X)]`:

* `P ∑_i ‖F_i‖² ≤ 2 q₊ 𝓔_J(f)`;
* the convolution bound `P ∑_{i≠j} ⟨F_i, T F_j⟩ ≥ -2q₊ [N r(λ) + λ c] 𝓔_J(f)`;
* `‖L_J f‖²` = diagonal + screened cross terms + unscreened cross terms;
* the diagonal terms dominate `e^{-B q₊ c} 𝓔_J(f)`.
-/

@[expose] public section

open MeasureTheory Filter

namespace UniformLSI.Lib.ReplGap

open UniformLSI UniformLSI.Lib.CondPI

variable {d N : ℕ}

theorem BM.ite_const {α : Type*} [MeasurableSpace α] (c : Prop) [Decidable c] {F : α → ℝ}
    (hF : BM F) : BM (fun x => if c then F x else 0) := by
  by_cases h : c
  · simpa [h] using hF
  · simpa [h] using BM.const (α := α) 0

/-- `(∑ a_i)² = ∑ a_i² + ∑_{i≠j} S_ij + ∑_{i≠j} C_ij` when `a_i a_j = S_ij + C_ij` off the
diagonal. -/
theorem sq_sum_split {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (S C : ι → ι → ℝ)
    (h : ∀ i j, i ≠ j → a i * a j = S i j + C i j) :
    (∑ i, a i) ^ 2 = ∑ i, a i ^ 2 + ∑ i, ∑ j, (if i ≠ j then S i j else 0) +
      ∑ i, ∑ j, (if i ≠ j then C i j else 0) := by
  have e : ∀ (x : ι → ι → ℝ) i, ∑ j, (if i ≠ j then x i j else 0) =
      ∑ j ∈ Finset.univ.erase i, x i j := fun x i => by
    rw [← Finset.sum_filter, Finset.filter_ne]
  simp_rw [e]
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j hj => h i j (Finset.ne_of_mem_erase hj).symm

section Incr

variable {g : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ} {qp : ℝ}

theorem bm_expNeg (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) {t : ℝ} (ht : 0 ≤ t) :
    BM (fun x => Real.exp (-(t * g x))) :=
  ⟨(hgm.const_mul t).neg.exp, 1, fun x => by
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ht (hg0 x)))⟩

theorem Std.bm_incr (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) (i : Fin N) :
    BM (fun p : Config d N × Torus d => incr g β q f p.1 i p.2) :=
  (bm_siteWeight hs.gm hs.g0 hs.β0 hs.qm hs.q0 hs.qle i).mul
    ((hf.comp (measurable_update_pair i)).sub (hf.comp measurable_fst))

theorem Std.bm_incr_slice (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f)
    (X : Config d N) (i : Fin N) : BM (incr g β q f X i) :=
  (hs.bm_incr hf i).comp (measurable_prodMk_left (x := X))

theorem Std.abs_incr_le (hs : Std g β q qp) {f : Config d N → ℝ} {Cf : ℝ}
    (hCf : ∀ X, |f X| ≤ Cf) (X : Config d N) (i : Fin N) (z : Torus d) :
    |incr g β q f X i z| ≤ qp * (Cf + Cf) := by
  have hw0 := siteWeight_nonneg (g := g) (β := β) hs.q0 X i z
  have hwq : siteWeight g β q X i z ≤ qp :=
    (siteWeight_le hs.g0 hs.β0 hs.q0 X i z).trans (hs.qle i z)
  have hd : |f (Function.update X i z) - f X| ≤ Cf + Cf := by
    have := abs_add_le (f (Function.update X i z)) (-f X)
    rw [abs_neg, ← sub_eq_add_neg] at this
    exact this.trans (add_le_add (hCf _) (hCf _))
  unfold incr
  rw [abs_mul, abs_of_nonneg hw0]
  exact mul_le_mul hwq hd (abs_nonneg _) (hw0.trans hwq)

theorem Std.bm_convOp_incr (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) {t : ℝ}
    (ht : 0 ≤ t) (j : Fin N) :
    BM (fun p : Config d N × Torus d => convOp g t (incr g β q f p.1 j) p.2) := by
  have hK := bm_expKer hs.gm hs.g0 ht
  have h3 : BM (fun r : (Config d N × Torus d) × Torus d =>
      (1 - Real.exp (-(t * g (r.1.2 - r.2)))) * incr g β q f r.1.1 j r.2) :=
    (hK.comp (φ := fun r : (Config d N × Torus d) × Torus d => r.1.2 - r.2)
      ((measurable_snd.comp measurable_fst).sub measurable_snd)).mul
      ((hs.bm_incr hf j).comp (φ := fun r : (Config d N × Torus d) × Torus d => (r.1.1, r.2))
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact h3.integral_right

theorem Std.bm_cross (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) {t : ℝ}
    (ht : 0 ≤ t) (i j : Fin N) :
    BM (fun X => ∫ z, incr g β q f X i z * convOp g t (incr g β q f X j) z ∂torusHaar d) :=
  ((hs.bm_incr hf i).mul (hs.bm_convOp_incr hf ht j)).integral_right

theorem Std.bm_screened3 (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) {t : ℝ}
    (ht : 0 ≤ t) (i j : Fin N) :
    BM (fun r : (Config d N × Torus d) × Torus d =>
      Real.exp (-(t * g (r.1.2 - r.2))) * incr g β q f r.1.1 i r.1.2 * incr g β q f r.1.1 j r.2) :=
  (((bm_expNeg hs.gm hs.g0 ht).comp
      (φ := fun r : (Config d N × Torus d) × Torus d => r.1.2 - r.2)
      ((measurable_snd.comp measurable_fst).sub measurable_snd)).mul
    ((hs.bm_incr hf i).comp (φ := fun r : (Config d N × Torus d) × Torus d => r.1)
      measurable_fst)).mul
    ((hs.bm_incr hf j).comp (φ := fun r : (Config d N × Torus d) × Torus d => (r.1.1, r.2))
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

theorem Std.bm_screened (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) {t : ℝ}
    (ht : 0 ≤ t) (i j : Fin N) :
    BM (fun X => ∫ z, ∫ v, Real.exp (-(t * g (z - v))) * incr g β q f X i z *
      incr g β q f X j v ∂torusHaar d ∂torusHaar d) :=
  (hs.bm_screened3 hf ht i j).integral_right.integral_right

/-- `P ∑_i ‖F_i‖² ≤ 2 q₊ 𝓔_J(f)`. -/
theorem Std.integral_sum_incr_sq_le (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) :
    ∫ X, ∑ i, ∫ z, incr g β q f X i z ^ 2 ∂torusHaar d ∂repLaw g β q ≤
      2 * qp * jumpEnergy g β q f := by
  have := hs.isProb
  have hΦ : BM (Function.uncurry fun X Y : Config d N => (f Y - f X) ^ 2) :=
    ((hf.comp measurable_snd).sub (hf.comp measurable_fst)).pow 2
  have b1 : ∀ i, BM (fun X => ∫ z, incr g β q f X i z ^ 2 ∂torusHaar d) := fun i =>
    ((hs.bm_incr hf i).pow 2).integral_right
  have b2 : ∀ i, BM (fun X => ∫ z, siteWeight g β q X i z *
      (f (Function.update X i z) - f X) ^ 2 ∂torusHaar d) := fun i => bm_siteInner hs i hΦ
  have hpt : ∀ X i, ∫ z, incr g β q f X i z ^ 2 ∂torusHaar d ≤
      qp * ∫ z, siteWeight g β q X i z * (f (Function.update X i z) - f X) ^ 2 ∂torusHaar d := by
    intro X i
    rw [← integral_const_mul]
    refine integral_mono ((hs.bm_incr_slice hf X i).pow 2).integrable
      ((integrable_siteInner hs i hΦ X).const_mul qp) fun z => ?_
    have hw0 := siteWeight_nonneg (g := g) (β := β) hs.q0 X i z
    have hwq : siteWeight g β q X i z ≤ qp :=
      (siteWeight_le hs.g0 hs.β0 hs.q0 X i z).trans (hs.qle i z)
    have e : incr g β q f X i z ^ 2 = siteWeight g β q X i z *
        (siteWeight g β q X i z * (f (Function.update X i z) - f X) ^ 2) := by
      unfold incr; ring
    show incr g β q f X i z ^ 2 ≤
      qp * (siteWeight g β q X i z * (f (Function.update X i z) - f X) ^ 2)
    rw [e]
    exact mul_le_mul_of_nonneg_right hwq (mul_nonneg hw0 (sq_nonneg _))
  rw [jumpEnergy_eq_half hs hf]
  calc ∫ X, ∑ i, ∫ z, incr g β q f X i z ^ 2 ∂torusHaar d ∂repLaw g β q
      ≤ ∫ X, ∑ i, qp * ∫ z, siteWeight g β q X i z *
          (f (Function.update X i z) - f X) ^ 2 ∂torusHaar d ∂repLaw g β q :=
        integral_mono (BM.sum _ fun i _ => b1 i).integrable
          (BM.sum _ fun i _ => (b2 i).const_mul qp).integrable
          fun X => Finset.sum_le_sum fun i _ => hpt X i
    _ = qp * ∑ i, siteInt g β q i (fun X Y => (f Y - f X) ^ 2) := by
        rw [integral_finsetSum _ fun i _ => ((b2 i).const_mul qp).integrable, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_const_mul]
        rfl
    _ = 2 * qp * (1 / 2 * ∑ i, siteInt g β q i (fun X Y => (f Y - f X) ^ 2)) := by ring

/-- `P ∑_{i≠j} ⟨F_i, T F_j⟩ ≥ -2q₊[N r(λ) + λc] 𝓔_J(f)`. -/
theorem Std.convolution_bound (hs : Std g β q qp) (hgF : FourierNonneg g)
    {f : Config d N → ℝ} (hf : BM f) :
    -(2 * qp * (N * rfun g (β / N) + β / N * ∫ x, g x ∂torusHaar d) * jumpEnergy g β q f) ≤
      ∫ X, ∑ i, ∑ j, (if i ≠ j then ∫ z, incr g β q f X i z *
        convOp g (β / N) (incr g β q f X j) z ∂torusHaar d else 0) ∂repLaw g β q := by
  have := hs.isProb
  have ht : 0 ≤ β / N := div_nonneg hs.β0 (Nat.cast_nonneg _)
  have hA0 : 0 ≤ (N : ℝ) * rfun g (β / N) + β / N * ∫ x, g x ∂torusHaar d :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (rfun_nonneg' _))
      (mul_nonneg ht (integral_nonneg hs.g0))
  have hpt : ∀ X, -(((N : ℝ) * rfun g (β / N) + β / N * ∫ x, g x ∂torusHaar d) *
      ∑ i, ∫ z, incr g β q f X i z ^ 2 ∂torusHaar d) ≤
      ∑ i, ∑ j, (if i ≠ j then ∫ z, incr g β q f X i z *
        convOp g (β / N) (incr g β q f X j) z ∂torusHaar d else 0) := fun X =>
    sum_ne_inner_convOp_ge' (F := incr g β q f X) hs.gm hs.g0 hs.ge hs.gi hgF ht
      fun i => hs.bm_incr_slice hf X i
  have hI := hs.integral_sum_incr_sq_le hf
  have b1 : BM (fun X => ∑ i, ∫ z, incr g β q f X i z ^ 2 ∂torusHaar d) :=
    BM.sum _ fun i _ => ((hs.bm_incr hf i).pow 2).integral_right
  have b2 : BM (fun X => ∑ i, ∑ j, (if i ≠ j then ∫ z, incr g β q f X i z *
      convOp g (β / N) (incr g β q f X j) z ∂torusHaar d else 0)) :=
    BM.sum _ fun i _ => BM.sum _ fun j _ => BM.ite_const _ (hs.bm_cross hf ht i j)
  calc -(2 * qp * ((N : ℝ) * rfun g (β / N) + β / N * ∫ x, g x ∂torusHaar d) *
        jumpEnergy g β q f)
      = -(((N : ℝ) * rfun g (β / N) + β / N * ∫ x, g x ∂torusHaar d) *
          (2 * qp * jumpEnergy g β q f)) := by ring
    _ ≤ -(((N : ℝ) * rfun g (β / N) + β / N * ∫ x, g x ∂torusHaar d) *
          ∫ X, ∑ i, ∫ z, incr g β q f X i z ^ 2 ∂torusHaar d ∂repLaw g β q) :=
        neg_le_neg (mul_le_mul_of_nonneg_left hI hA0)
    _ = ∫ X, -(((N : ℝ) * rfun g (β / N) + β / N * ∫ x, g x ∂torusHaar d) *
          ∑ i, ∫ z, incr g β q f X i z ^ 2 ∂torusHaar d) ∂repLaw g β q := by
        rw [integral_neg, integral_const_mul]
    _ ≤ _ := integral_mono (b1.const_mul _).neg.integrable b2.integrable hpt

/-- Off-diagonal product of the increments: screened part plus `⟨F_i, T F_j⟩`. -/
theorem Std.mul_integral_incr (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) {t : ℝ}
    (ht : 0 ≤ t) (X : Config d N) (i j : Fin N) :
    (∫ z, incr g β q f X i z ∂torusHaar d) * (∫ v, incr g β q f X j v ∂torusHaar d) =
      (∫ z, ∫ v, Real.exp (-(t * g (z - v))) * incr g β q f X i z * incr g β q f X j v
        ∂torusHaar d ∂torusHaar d) +
      ∫ z, incr g β q f X i z * convOp g t (incr g β q f X j) z ∂torusHaar d := by
  have hFi := hs.bm_incr_slice hf X i
  have hFj := hs.bm_incr_slice hf X j
  have hE := bm_expNeg hs.gm hs.g0 ht
  have hK := bm_expKer hs.gm hs.g0 ht
  have hzv : ∀ z, BM (fun v => Real.exp (-(t * g (z - v)))) := fun z =>
    hE.comp (φ := fun v => z - v) (measurable_const.sub measurable_id)
  have hzv' : ∀ z, BM (fun v => 1 - Real.exp (-(t * g (z - v)))) := fun z =>
    hK.comp (φ := fun v => z - v) (measurable_const.sub measurable_id)
  have hsplit : ∀ z, ∫ v, incr g β q f X i z * incr g β q f X j v ∂torusHaar d =
      (∫ v, Real.exp (-(t * g (z - v))) * incr g β q f X i z * incr g β q f X j v
        ∂torusHaar d) +
      incr g β q f X i z * convOp g t (incr g β q f X j) z := by
    intro z
    unfold convOp
    rw [← integral_const_mul, ← integral_add
      (((hzv z).mul (BM.const _)).mul hFj).integrable
      (((hzv' z).mul hFj).const_mul _).integrable]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only
    ring
  have hS3 : BM (fun p : Torus d × Torus d => Real.exp (-(t * g (p.1 - p.2))) *
      incr g β q f X i p.1 * incr g β q f X j p.2) :=
    ((hE.comp (φ := fun p : Torus d × Torus d => p.1 - p.2)
      (measurable_fst.sub measurable_snd)).mul (hFi.comp measurable_fst)).mul
      (hFj.comp measurable_snd)
  have hC : BM (fun z => incr g β q f X i z * convOp g t (incr g β q f X j) z) :=
    hFi.mul (bm_convOp hs.gm hs.g0 hs.ge ht hFj)
  rw [← integral_mul_const, ← integral_add hS3.integral_right.integrable hC.integrable]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← integral_const_mul, hsplit z]

/-- Expansion of `‖L_J f‖²`. -/
theorem Std.integral_jumpGen_sq_eq (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) :
    ∫ X, jumpGen g β q f X ^ 2 ∂repLaw g β q =
      ∑ i, ∫ X, (∫ z, incr g β q f X i z ∂torusHaar d) ^ 2 ∂repLaw g β q +
      ∑ i, ∑ j, (if i ≠ j then ∫ X, ∫ z, ∫ v, Real.exp (-(β / N * g (z - v))) *
        incr g β q f X i z * incr g β q f X j v ∂torusHaar d ∂torusHaar d ∂repLaw g β q
        else 0) +
      ∫ X, ∑ i, ∑ j, (if i ≠ j then ∫ z, incr g β q f X i z *
        convOp g (β / N) (incr g β q f X j) z ∂torusHaar d else 0) ∂repLaw g β q := by
  have := hs.isProb
  have ht : 0 ≤ β / N := div_nonneg hs.β0 (Nat.cast_nonneg _)
  have hpt : ∀ X, jumpGen g β q f X ^ 2 =
      ∑ i, (∫ z, incr g β q f X i z ∂torusHaar d) ^ 2 +
      ∑ i, ∑ j, (if i ≠ j then ∫ z, ∫ v, Real.exp (-(β / N * g (z - v))) *
        incr g β q f X i z * incr g β q f X j v ∂torusHaar d ∂torusHaar d else 0) +
      ∑ i, ∑ j, (if i ≠ j then ∫ z, incr g β q f X i z *
        convOp g (β / N) (incr g β q f X j) z ∂torusHaar d else 0) := fun X =>
    sq_sum_split (fun i => ∫ z, incr g β q f X i z ∂torusHaar d) _ _
      fun i j _ => hs.mul_integral_incr hf ht X i j
  have b1 : ∀ i, BM (fun X => (∫ z, incr g β q f X i z ∂torusHaar d) ^ 2) := fun i =>
    (hs.bm_incr hf i).integral_right.pow 2
  have b2 : ∀ i j, BM (fun X => if i ≠ j then ∫ z, ∫ v, Real.exp (-(β / N * g (z - v))) *
      incr g β q f X i z * incr g β q f X j v ∂torusHaar d ∂torusHaar d else 0) :=
    fun i j => BM.ite_const _ (hs.bm_screened hf ht i j)
  have b3 : BM (fun X => ∑ i, ∑ j, (if i ≠ j then ∫ z, incr g β q f X i z *
      convOp g (β / N) (incr g β q f X j) z ∂torusHaar d else 0)) :=
    BM.sum _ fun i _ => BM.sum _ fun j _ => BM.ite_const _ (hs.bm_cross hf ht i j)
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_add ((BM.sum _ fun i _ => b1 i).add
      (BM.sum _ fun i _ => BM.sum _ fun j _ => b2 i j)).integrable b3.integrable,
    integral_add (BM.sum _ fun i _ => b1 i).integrable
      (BM.sum _ fun i _ => BM.sum _ fun j _ => b2 i j).integrable,
    integral_finsetSum _ fun i _ => (b1 i).integrable,
    integral_finsetSum _ fun i _ => (BM.sum _ fun j _ => b2 i j).integrable]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (b2 i j).integrable]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i ≠ j
  · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
  · simp only [hij, ↓reduceIte, integral_zero]

/-- `∫_P (∫ F_i)² = P[Z_i² Var_{ν_i}(f)]`. -/
theorem Std.diag_eq (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) (i : Fin N) :
    ∫ X, (∫ z, incr g β q f X i z ∂torusHaar d) ^ 2 ∂repLaw g β q =
      ∫ X, siteZ g β q X i * (siteZ g β q X i * siteVar g β q f X i) ∂repLaw g β q := by
  have b1 : BM (fun X => (∫ z, incr g β q f X i z ∂torusHaar d) ^ 2) :=
    (hs.bm_incr hf i).integral_right.pow 2
  have b2 : BM (fun X => siteZ g β q X i * (siteZ g β q X i * siteVar g β q f X i)) :=
    (hs.bm_siteZ i).mul (hs.bm_Zvar hf i)
  rw [integral_repLaw_site hs i b1, integral_repLaw_site hs i b2]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [siteZ_update_self, siteVar_update_self]
  congr 1
  have hG : BM (fun z => f (Function.update X i z)) := hf.comp (measurable_update X)
  have hw := hs.bm_w X i
  set m1 := ∫ z, siteWeight g β q X i z * f (Function.update X i z) ∂torusHaar d with hm1
  set m2 := ∫ z, siteWeight g β q X i z * f (Function.update X i z) ^ 2 ∂torusHaar d with hm2
  set Z := siteZ g β q X i with hZ
  have hZw : ∫ z, siteWeight g β q X i z ∂torusHaar d = Z := rfl
  have hinc : ∀ x, ∫ z, incr g β q f (Function.update X i x) i z ∂torusHaar d =
      m1 - Z * f (Function.update X i x) := fun x => by
    unfold incr
    simp only [siteWeight_update_self, Function.update_idem]
    rw [← hZw, ← integral_mul_const, ← integral_sub (hw.mul hG).integrable
      (hw.mul (BM.const _)).integrable]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    ring
  simp_rw [hinc]
  have hq : ∀ x, siteWeight g β q X i x * (m1 - Z * f (Function.update X i x)) ^ 2 =
      siteWeight g β q X i x * (m1 ^ 2 - 2 * f (Function.update X i x) * (Z * m1) +
        f (Function.update X i x) ^ 2 * Z ^ 2) := fun x => by ring
  rw [integral_congr_ae (Eventually.of_forall hq), integral_weight_quad hw hG,
    integral_mul_const, hZw]
  have h := siteZ_sq_mul_siteVar hs hf X i
  rw [← hm1, ← hm2, ← hZ] at h
  linear_combination (-Z) * h

/-- Diagonal terms: `∑_i P[Z_i² Var_{ν_i}(f)] ≥ e^{-Bq₊c} 𝓔_J(f)`. -/
theorem Std.diag_ge (hs : Std g β q qp) {B : ℝ} (hβB : β ≤ B) {f : Config d N → ℝ}
    (hf : BM f) :
    Real.exp (-(B * qp * ∫ x, g x ∂torusHaar d)) * jumpEnergy g β q f ≤
      ∑ i, ∫ X, (∫ z, incr g β q f X i z ∂torusHaar d) ^ 2 ∂repLaw g β q := by
  have := hs.isProb
  have hE : jumpEnergy g β q f = ∑ i, ∫ X, siteZ g β q X i * siteVar g β q f X i
      ∂repLaw g β q := by
    rw [jumpEnergy_eq_half hs hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [siteInt_sq hs hf i]
    ring
  rw [hE, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hs.diag_eq hf i, ← integral_const_mul]
  refine integral_mono ((hs.bm_Zvar hf i).const_mul _).integrable
    ((hs.bm_siteZ i).mul (hs.bm_Zvar hf i)).integrable fun X => ?_
  have hZ := (siteZ_bounds' hs.gm hs.g0 hs.gi hs.β0 hβB hs.qm hs.q0 hs.qle hs.q1 X i).1
  exact mul_le_mul_of_nonneg_right hZ
    (mul_nonneg (hs.siteZ_pos X i).le (siteVar_nonneg f X i))

end Incr

/-! ### Public statements -/

section Public

variable {g : Torus d → ℝ}

/-- `P ∑_i ‖F_i‖² ≤ 2 q₊ 𝓔_J(f)`. -/
theorem integral_sum_incr_sq_le (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hge : ∀ x, g (-x) = g x) (hgi : Integrable g (torusHaar d)) {β : ℝ} (hβ : 0 ≤ β)
    {q : Fin N → Torus d → ℝ} {qp : ℝ} (hqm : ∀ i, Measurable (q i))
    (hq : ∀ i z, 0 ≤ q i z ∧ q i z ≤ qp) (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1)
    {f : Config d N → ℝ} (hfm : Measurable f) (hfb : ∃ C, ∀ X, |f X| ≤ C) :
    ∫ X, ∑ i, ∫ z, incr g β q f X i z ^ 2 ∂torusHaar d ∂repLaw g β q ≤
      2 * qp * jumpEnergy g β q f :=
  (Std.of hgm hg0 hge hgi hβ hqm hq hq1).integral_sum_incr_sq_le ⟨hfm, hfb⟩

/-- `P ∑_{i≠j} ⟨F_i, T F_j⟩ ≥ -2q₊[N r(λ) + λc] 𝓔_J(f)`, `λ = β/N`. -/
theorem convolution_bound (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hge : ∀ x, g (-x) = g x) (hgi : Integrable g (torusHaar d)) (hgF : FourierNonneg g)
    {β : ℝ} (hβ : 0 ≤ β) {q : Fin N → Torus d → ℝ} {qp : ℝ} (hqm : ∀ i, Measurable (q i))
    (hq : ∀ i z, 0 ≤ q i z ∧ q i z ≤ qp) (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1)
    {f : Config d N → ℝ} (hfm : Measurable f) (hfb : ∃ C, ∀ X, |f X| ≤ C) :
    -(2 * qp * (N * rfun g (β / N) + β / N * ∫ x, g x ∂torusHaar d) * jumpEnergy g β q f) ≤
      ∫ X, ∑ i, ∑ j, (if i ≠ j then ∫ z, incr g β q f X i z *
        convOp g (β / N) (incr g β q f X j) z ∂torusHaar d else 0) ∂repLaw g β q :=
  (Std.of hgm hg0 hge hgi hβ hqm hq hq1).convolution_bound hgF ⟨hfm, hfb⟩

/-- Expansion of `‖L_J f‖²`: diagonal, screened cross terms, unscreened cross terms. -/
theorem integral_jumpGen_sq_eq (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hge : ∀ x, g (-x) = g x) (hgi : Integrable g (torusHaar d)) {β : ℝ} (hβ : 0 ≤ β)
    {q : Fin N → Torus d → ℝ} {qp : ℝ} (hqm : ∀ i, Measurable (q i))
    (hq : ∀ i z, 0 ≤ q i z ∧ q i z ≤ qp) (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1)
    {f : Config d N → ℝ} (hfm : Measurable f) (hfb : ∃ C, ∀ X, |f X| ≤ C) :
    ∫ X, jumpGen g β q f X ^ 2 ∂repLaw g β q =
      ∑ i, ∫ X, (∫ z, incr g β q f X i z ∂torusHaar d) ^ 2 ∂repLaw g β q +
      ∑ i, ∑ j, (if i ≠ j then ∫ X, ∫ z, ∫ v, Real.exp (-(β / N * g (z - v))) *
        incr g β q f X i z * incr g β q f X j v ∂torusHaar d ∂torusHaar d ∂repLaw g β q
        else 0) +
      ∫ X, ∑ i, ∑ j, (if i ≠ j then ∫ z, incr g β q f X i z *
        convOp g (β / N) (incr g β q f X j) z ∂torusHaar d else 0) ∂repLaw g β q :=
  (Std.of hgm hg0 hge hgi hβ hqm hq hq1).integral_jumpGen_sq_eq ⟨hfm, hfb⟩

/-- Diagonal terms: `∑_i P[Z_i² Var_{ν_i}(f)] ≥ e^{-Bq₊c} 𝓔_J(f)`. -/
theorem diag_ge (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hge : ∀ x, g (-x) = g x) (hgi : Integrable g (torusHaar d)) {β B : ℝ} (hβ0 : 0 ≤ β)
    (hβB : β ≤ B) {q : Fin N → Torus d → ℝ} {qp : ℝ} (hqm : ∀ i, Measurable (q i))
    (hq : ∀ i z, 0 ≤ q i z ∧ q i z ≤ qp) (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1)
    {f : Config d N → ℝ} (hfm : Measurable f) (hfb : ∃ C, ∀ X, |f X| ≤ C) :
    Real.exp (-(B * qp * ∫ x, g x ∂torusHaar d)) * jumpEnergy g β q f ≤
      ∑ i, ∫ X, (∫ z, incr g β q f X i z ∂torusHaar d) ^ 2 ∂repLaw g β q :=
  (Std.of hgm hg0 hge hgi hβ0 hqm hq hq1).diag_ge hβB ⟨hfm, hfb⟩

end Public

end UniformLSI.Lib.ReplGap
