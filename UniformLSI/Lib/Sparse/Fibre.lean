module

public import Mathlib
public import UniformLSI.Lib.Sparse.Div

/-!
# The two-label fibre potential and its curvature against `B`

On the fibre `u = (x_i, x_j)` the augmented potential is
`V(u) = λ (S(u₀ - u₁) + ∑_O S(u₀ - x_k) + ∑_O S(u₁ - x_k) + S(u₁ - z))`.
We compute its cover Hessian and bound `-B : D²V` from below.
-/

@[expose] public section

open MeasureTheory Filter Topology Matrix
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Sparse

open UniformLSI UniformLSI.Lib.Calculus UniformLSI.Lib.Mobile UniformLSI.Lib.GroundState

noncomputable section

variable {d : ℕ}

/-- The fibre potential. -/
def fibV (G : Torus d → ℝ) (lam : ℝ) {N : ℕ} (O : Finset (Fin N)) (X : Config d N) (z : Torus d)
    (u : Config d 2) : ℝ :=
  lam * (termT G 0 ![1, -1] u + ∑ k ∈ O, termT G (-X k) ![1, 0] u +
    ∑ k ∈ O, termT G (-X k) ![0, 1] u + termT G (-z) ![0, 1] u)

theorem arg01 (u : Config d 2) : (0 : Torus d) + ∑ l, (![1, -1] : Fin 2 → ℤ) l • u l = u 0 - u 1 := by
  simp [Fin.sum_univ_two, sub_eq_add_neg]

theorem arg0 (x : Torus d) (u : Config d 2) :
    -x + ∑ l, (![1, 0] : Fin 2 → ℤ) l • u l = u 0 - x := by
  simp [Fin.sum_univ_two]; abel

theorem arg1 (x : Torus d) (u : Config d 2) :
    -x + ∑ l, (![0, 1] : Fin 2 → ℤ) l • u l = u 1 - x := by
  simp [Fin.sum_univ_two]; abel

theorem fibV_eq (G : Torus d → ℝ) (lam : ℝ) {N : ℕ} (O : Finset (Fin N)) (X : Config d N)
    (z : Torus d) (u : Config d 2) :
    fibV G lam O X z u = lam * (G (u 0 - u 1) + ∑ k ∈ O, G (u 0 - X k) +
      ∑ k ∈ O, G (u 1 - X k) + G (u 1 - z)) := by
  simp only [fibV, termT, arg01, arg0, arg1]

theorem isSmoothTest_add' {m : ℕ} {f g : Config d m → ℝ} (hf : IsSmoothTest f)
    (hg : IsSmoothTest g) : IsSmoothTest fun X => f X + g X := ContDiff.add hf hg

section Smooth

variable {G : Torus d → ℝ} (hG : IsSmoothTest fun Y : Config d 1 => G (Y 0))
include hG

theorem isSmoothTest_fibV (lam : ℝ) {N : ℕ} (O : Finset (Fin N)) (X : Config d N)
    (z : Torus d) : IsSmoothTest (fibV G lam O X z) := by
  have h := fun x σ => isSmoothTest_termT (m := 2) hG x σ
  unfold IsSmoothTest
  have e : fibV G lam O X z ∘ coverProj = fun y => lam * ((termT G 0 ![1, -1] ∘ coverProj) y +
      ((fun u => ∑ k ∈ O, termT G (-X k) ![1, 0] u) ∘ coverProj) y +
      ((fun u => ∑ k ∈ O, termT G (-X k) ![0, 1] u) ∘ coverProj) y +
      (termT G (-z) ![0, 1] ∘ coverProj) y) := rfl
  rw [e]
  exact contDiff_const.mul ((((h 0 _).add (isSmoothTest_sum O fun k _ => h _ _)).add
    (isSmoothTest_sum O fun k _ => h _ _)).add (h _ _))

theorem hessEntry_fibV (lam : ℝ) {N : ℕ} (O : Finset (Fin N)) (X : Config d N) (z : Torus d)
    (u : Config d 2) (k k' : Fin 2) (p p' : Fin d) :
    hessEntry (fibV G lam O X z) u (k, p) (k', p') = lam * (
      ((![1, -1] : Fin 2 → ℤ) k : ℝ) * ((![1, -1] : Fin 2 → ℤ) k' : ℝ) * hessT G (u 0 - u 1) p p' +
      ∑ l ∈ O, ((![1, 0] : Fin 2 → ℤ) k : ℝ) * ((![1, 0] : Fin 2 → ℤ) k' : ℝ) *
        hessT G (u 0 - X l) p p' +
      ∑ l ∈ O, ((![0, 1] : Fin 2 → ℤ) k : ℝ) * ((![0, 1] : Fin 2 → ℤ) k' : ℝ) *
        hessT G (u 1 - X l) p p' +
      ((![0, 1] : Fin 2 → ℤ) k : ℝ) * ((![0, 1] : Fin 2 → ℤ) k' : ℝ) * hessT G (u 1 - z) p p') := by
  have h := fun x σ => isSmoothTest_termT (m := 2) hG x σ
  have hS0 := isSmoothTest_sum O fun l _ => h (-X l) ![1, 0]
  have hS1 := isSmoothTest_sum O fun l _ => h (-X l) ![0, 1]
  have e : fibV G lam O X z = fun u => lam * ((fun u => (fun u => (fun u => termT G 0 ![1, -1] u +
      ∑ l ∈ O, termT G (-X l) ![1, 0] u) u + ∑ l ∈ O, termT G (-X l) ![0, 1] u) u +
      termT G (-z) ![0, 1] u) u) := rfl
  have h1 := isSmoothTest_add' (h 0 ![1, -1]) hS0
  have h2 := isSmoothTest_add' h1 hS1
  have h3 := isSmoothTest_add' h2 (h (-z) ![0, 1])
  rw [e, hessEntry_const_mul _ h3, hessEntry_add h2 (h _ _),
    hessEntry_add h1 hS1, hessEntry_add (h _ _) hS0,
    hessEntry_sum O (fun l _ => h (-X l) ![1, 0]), hessEntry_sum O (fun l _ => h (-X l) ![0, 1])]
  simp only [hessEntry_termT hG, arg01, arg0, arg1]

end Smooth

theorem contract_Bmat (b : Torus d → ℝ) (ℓ L M : ℝ) (q0 q1 : Torus d → ℝ) (u : Config d 2)
    (H : Fin 2 × Fin d → Fin 2 × Fin d → ℝ) :
    ∑ c, ∑ c', Bmat b ℓ L M q0 q1 u c c' * H c c' =
      ∑ p, M / q0 (u 0) * H (0, p) (0, p) + ∑ p, M / q1 (u 1) * H (1, p) (1, p) +
      (qprod q0 q1 u)⁻¹ * (∑ p, ∑ p', Eblock d 2 b (4 * ℓ) L (coverRep u) 0 1 p p' * H (0, p) (1, p') +
        ∑ p, ∑ p', Eblock d 2 b (4 * ℓ) L (coverRep u) 1 0 p p' * H (1, p) (0, p')) := by
  simp only [Bmat_apply, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ c : Fin 2 × Fin d, ∑ c' : Fin 2 × Fin d,
      (if c = c' then M / qsel q0 q1 u c.1 else 0) * H c c' =
      ∑ c : Fin 2 × Fin d, M / qsel q0 q1 u c.1 * H c c := by
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [ite_mul]
  rw [h1, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [qsel, ite_true, Fin.isValue, one_ne_zero, ite_false]
  congr 1
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Eell, ite_true, zero_mul, Finset.sum_const_zero,
    zero_add, add_zero, Fin.isValue, zero_ne_one, one_ne_zero, ite_false]

theorem hessT_symm {G : Torus d → ℝ} (hG : IsSmoothTest fun Y : Config d 1 => G (Y 0))
    (t : Torus d) (p p' : Fin d) : hessT G t p p' = hessT G t p' p := by
  unfold hessT
  exact ((contDiff_chartFn hG).contDiffAt).isSymmSndFDerivAt (by simp) _ _

/-- The fibre contraction, split into the pair part and the one-coordinate fields. -/
theorem neg_contract_fibV {G : Torus d → ℝ} (hG : IsSmoothTest fun Y : Config d 1 => G (Y 0))
    {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) {ℓ L : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 16)
    (M : ℝ) (q0 q1 : Torus d → ℝ) (lam : ℝ) {N : ℕ} (O : Finset (Fin N)) (X : Config d N)
    (z : Torus d) (u : Config d 2) :
    -∑ c, ∑ c', Bmat b ℓ L M q0 q1 u c c' * hessEntry (fibV G lam O X z) u c c' =
      lam * (-(M * (1 / q0 (u 0) + 1 / q1 (u 1))) * ∑ p, hessT G (u 0 - u 1) p p +
        2 / (q0 (u 0) * q1 (u 1)) * ∑ p, ∑ p', Eblock d 2 b (4 * ℓ) L (coverRep u) 0 1 p p' *
          hessT G (u 0 - u 1) p p') -
      lam * (M / q0 (u 0)) * ∑ l ∈ O, ∑ p, hessT G (u 0 - X l) p p -
      lam * (M / q1 (u 1)) * (∑ l ∈ O, ∑ p, hessT G (u 1 - X l) p p +
        ∑ p, hessT G (u 1 - z) p p) := by
  rw [contract_Bmat]
  simp only [hessEntry_fibV hG]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Int.cast_one, Int.cast_neg, Int.cast_zero, mul_one, one_mul, mul_zero, zero_mul, neg_mul,
    mul_neg, neg_neg, Finset.sum_const_zero, add_zero]
  have hE : ∀ p p', Eblock d 2 b (4 * ℓ) L (coverRep u) 1 0 p p' =
      Eblock d 2 b (4 * ℓ) L (coverRep u) 0 1 p' p := fun p p' => by
    rw [Eblock_symm hb 2 (by positivity : 0 < 4 * ℓ) (by linarith) (coverRep u) 0 1]
    rfl
  set h := hessT G (u 0 - u 1) with hh
  set E := Eblock d 2 b (4 * ℓ) L (coverRep u) 0 1 with hE01
  have hmix : ∑ p, ∑ p', -(Eblock d 2 b (4 * ℓ) L (coverRep u) 1 0 p p' * (lam * h p p')) =
      ∑ p, ∑ p', -(E p p' * (lam * h p p')) := by
    simp_rw [hE]
    rw [Finset.sum_comm]
    simp_rw [hh, hessT_symm hG (u 0 - u 1)]
  rw [hmix]
  have em : ∀ x x1, -(E x x1 * (lam * h x x1)) = (-lam) * (E x x1 * h x x1) := fun _ _ => by ring
  have e0 : ∀ x, M / q0 (u 0) * (lam * (h x x + ∑ l ∈ O, hessT G (u 0 - X l) x x)) =
      (M / q0 (u 0) * lam) * h x x + ∑ l ∈ O, (M / q0 (u 0) * lam) * hessT G (u 0 - X l) x x :=
    fun x => by rw [← Finset.mul_sum]; ring
  have e1 : ∀ x, M / q1 (u 1) * (lam * (h x x + ∑ l ∈ O, hessT G (u 1 - X l) x x +
      hessT G (u 1 - z) x x)) = (M / q1 (u 1) * lam) * h x x +
      ∑ l ∈ O, (M / q1 (u 1) * lam) * hessT G (u 1 - X l) x x +
      (M / q1 (u 1) * lam) * hessT G (u 1 - z) x x :=
    fun x => by rw [← Finset.mul_sum]; ring
  simp_rw [em, e0, e1, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := O), Finset.sum_comm (s := Finset.univ) (t := O)]
  simp_rw [← Finset.mul_sum]
  unfold qprod
  field_simp
  ring

end

end UniformLSI.Lib.Sparse
