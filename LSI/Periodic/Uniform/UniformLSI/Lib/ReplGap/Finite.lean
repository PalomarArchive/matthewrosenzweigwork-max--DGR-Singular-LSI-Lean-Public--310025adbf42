module

public import Mathlib
public import UniformLSI.Lib.ReplGap.Gap

/-!
# Replacement dynamics: telescoping the sweep and the finite gap

`∫_P K[(f(x) - f(·))²](x) ≤ 2N ∑_i P[Var_{ν_i} f]` (`integral_seqOp_le`), and the finite-`N`
spectral gap `Var_P(f) ≤ 4N e^{Bq⁺‖g‖₁(3N-1)/2} 𝓔_J(f)` (`finite_gap`), with the public
statements of the finite-gap group.
-/

@[expose] public section

open MeasureTheory Filter

namespace UniformLSI.Lib.ReplGap

open UniformLSI UniformLSI.Lib.CondPI

variable {d N : ℕ}

/-- Sites `j < k` from `y`, the others from `x`. -/
def stCfg (k : ℕ) (x y : Config d N) : Config d N :=
  fun j => if j.val < k then y j else x j

theorem measurable_stCfg (k : ℕ) (x : Config d N) : Measurable (fun y => stCfg k x y) := by
  refine Measurable.of_eval fun j => ?_
  unfold stCfg
  by_cases h : j.val < k
  · simp only [h, ↓reduceIte]
    exact measurable_pi_apply j
  · simp only [h, ↓reduceIte]
    exact measurable_const

theorem stCfg_update_of_le {m : ℕ} {a : Fin N} (h : m ≤ a.val) (x y : Config d N)
    (z : Torus d) : stCfg m x (Function.update y a z) = stCfg m x y := by
  funext j
  unfold stCfg
  by_cases hj : j.val < m
  · have hja : j ≠ a := fun e => by rw [e] at hj; omega
    rw [ite_eq_left hj, ite_eq_left hj, Function.update_of_ne hja]
  · rw [ite_eq_right hj, ite_eq_right hj]

/-- Telescoping along the sweep path. -/
theorem sq_sub_le_sum_stCfg (f : Config d N → ℝ) (x y : Config d N) :
    (f x - f y) ^ 2 ≤
      N * ∑ k : Fin N, (f (stCfg k.val x y) - f (stCfg (k.val + 1) x y)) ^ 2 := by
  have h0 : stCfg 0 x y = x := funext fun j => by unfold stCfg; simp
  have hN : stCfg N x y = y := funext fun j => by unfold stCfg; simp [j.isLt]
  have htel := Finset.sum_range_sub' (fun k => f (stCfg k x y)) N
  simp only [h0, hN] at htel
  have hsum : ∑ k : Fin N, (f (stCfg k.val x y) - f (stCfg (k.val + 1) x y)) = f x - f y := by
    rw [Fin.sum_univ_eq_sum_range (fun k => f (stCfg k x y) - f (stCfg (k + 1) x y)) N]
    exact htel
  rw [← hsum]
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
    (f := fun k : Fin N => f (stCfg k.val x y) - f (stCfg (k.val + 1) x y))
  simpa using this

/-- `V_k(X) = Z_k^{-1} ∫ w_k (f(X^{k→z}) - f(X))²`. -/
noncomputable def sweepVar (g : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ)
    (f : Config d N → ℝ) (k : Fin N) (X : Config d N) : ℝ :=
  (∫ z, siteWeight g β q X k z * (f (Function.update X k z) - f X) ^ 2 ∂torusHaar d) *
    (siteZ g β q X k)⁻¹

section Tele

variable {g : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ} {qp : ℝ}

theorem Std.bm_siteVar (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) (i : Fin N) :
    BM (fun X => siteVar g β q f X i) := by
  have h := (hs.bm_invZ i).mul (hs.bm_Zvar hf i)
  have e : (fun X => siteVar g β q f X i) =
      fun X => (siteZ g β q X i)⁻¹ * (siteZ g β q X i * siteVar g β q f X i) := by
    funext X
    have hZ := (hs.siteZ_pos X i).ne'
    field_simp
  rw [e]
  exact h

theorem Std.bm_sweepVar (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) (k : Fin N) :
    BM (sweepVar g β q f k) :=
  (bm_siteInner hs k (Φ := fun X Y => (f Y - f X) ^ 2)
    (((hf.comp measurable_snd).sub (hf.comp measurable_fst)).pow 2)).mul (hs.bm_invZ k)

/-- `∫_P ∫ w_i ρ(X) (f(X^{i→z}) - f(X))² = 2 P[ρ Z_i Var_{ν_i} f]` for `ρ` not depending on
`X_i`. -/
theorem siteInt_sq_mul (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) (i : Fin N)
    {ρ : Config d N → ℝ} (hρ : BM ρ) (hρi : ∀ X z, ρ (Function.update X i z) = ρ X) :
    siteInt g β q i (fun X Y => ρ X * (f Y - f X) ^ 2) =
      2 * ∫ X, ρ X * (siteZ g β q X i * siteVar g β q f X i) ∂repLaw g β q := by
  have hΦ : BM (Function.uncurry fun X Y : Config d N => ρ X * (f Y - f X) ^ 2) :=
    (hρ.comp measurable_fst).mul (((hf.comp measurable_snd).sub (hf.comp measurable_fst)).pow 2)
  rw [siteInt_eq hs i hΦ, integral_repLaw_site hs i (hρ.mul (hs.bm_Zvar hf i)), ← mul_div_assoc,
    ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [siteZ_update_self, siteVar_update_self, hρi]
  have hpull : ∀ x z : Torus d, siteWeight g β q X i x * siteWeight g β q X i z *
      (ρ X * (f (Function.update X i z) - f (Function.update X i x)) ^ 2) =
      ρ X * (siteWeight g β q X i x * siteWeight g β q X i z *
        (f (Function.update X i z) - f (Function.update X i x)) ^ 2) := fun x z => by ring
  simp_rw [hpull, integral_const_mul]
  rw [integral_mul_const,
    show (∫ x, siteWeight g β q X i x ∂torusHaar d) = siteZ g β q X i from rfl]
  have h2 : ∫ x, ∫ z, siteWeight g β q X i x * siteWeight g β q X i z *
      (f (Function.update X i z) - f (Function.update X i x)) ^ 2 ∂torusHaar d ∂torusHaar d =
      2 * (siteZ g β q X i * ∫ z, siteWeight g β q X i z * f (Function.update X i z) ^ 2
        ∂torusHaar d -
        (∫ z, siteWeight g β q X i z * f (Function.update X i z) ∂torusHaar d) ^ 2) :=
    integral_integral_weight_sq (hs.bm_w X i) (hf.comp (measurable_update X))
  rw [h2, ← siteZ_sq_mul_siteVar hs hf X i]
  ring

theorem integral_sweepVar (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) (k : Fin N) :
    ∫ X, sweepVar g β q f k X ∂repLaw g β q = 2 * ∫ X, siteVar g β q f X k ∂repLaw g β q := by
  have h1 : ∫ X, sweepVar g β q f k X ∂repLaw g β q =
      siteInt g β q k (fun X Y => (siteZ g β q X k)⁻¹ * (f Y - f X) ^ 2) := by
    unfold sweepVar siteInt
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only
    rw [mul_comm, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    ring
  rw [h1, siteInt_sq_mul hs hf k (hs.bm_invZ k) fun X z => by rw [siteZ_update_self]]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  have hZ := (hs.siteZ_pos X k).ne'
  simp only
  field_simp

/-- `K (f(x) - f(·))²(x)` is controlled by the prefix sweeps of the `V_k`. -/
theorem seqOp_telTerm (hs : Std g β q qp) (f : Config d N → ℝ) (x : Config d N)
    (k : Fin N) :
    seqOp g β q (fun y => (f (stCfg k.val x y) - f (stCfg (k.val + 1) x y)) ^ 2) x =
      foldOp g β q ((List.finRange N).take k.val) (sweepVar g β q f k) x := by
  set G : Config d N → ℝ := fun y => (f (stCfg k.val x y) - f (stCfg (k.val + 1) x y)) ^ 2
    with hGdef
  have hsplit : foldOp g β q (List.finRange N) G = foldOp g β q
      ((List.finRange N).take (k.val + 1)) (foldOp g β q ((List.finRange N).drop (k.val + 1)) G) := by
    rw [← foldOp_append, List.take_append_drop]
  have hign : foldOp g β q ((List.finRange N).drop (k.val + 1)) G = G := by
    refine foldOp_of_ignore hs _ fun a ha X z => ?_
    have hka := le_val_of_mem_drop ha
    simp only [hGdef]
    rw [stCfg_update_of_le (by omega), stCfg_update_of_le (by omega)]
  have ht : (List.finRange N).take (k.val + 1) = (List.finRange N).take k.val ++ [k] :=
    finRange_take_succ k.isLt
  rw [seqOp_eq_foldOp, hsplit, hign, ht, foldOp_append]
  refine foldOp_congr _ x fun X hX => ?_
  have hX' : ∀ a : Fin N, k.val ≤ a.val → X a = x a := fun a ha =>
    hX a fun hmem => by have := val_lt_of_mem_take hmem; omega
  have e1 : ∀ z, stCfg k.val x (Function.update X k z) = X := fun z => by
    funext j
    unfold stCfg
    by_cases hj : j.val < k.val
    · have hjk : j ≠ k := fun e => by rw [e] at hj; omega
      rw [ite_eq_left hj, Function.update_of_ne hjk]
    · rw [ite_eq_right hj, hX' j (by omega)]
  have e2 : ∀ z, stCfg (k.val + 1) x (Function.update X k z) = Function.update X k z :=
    fun z => by
      funext j
      unfold stCfg
      by_cases hj : j.val < k.val + 1
      · rw [ite_eq_left hj]
      · have hjk : j ≠ k := fun e => by rw [e] at hj; omega
        rw [ite_eq_right hj, Function.update_of_ne hjk, hX' j (by omega)]
  show siteOp g β q k G X = sweepVar g β q f k X
  unfold siteOp sweepVar
  rw [div_eq_mul_inv]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [hGdef, e1, e2]
  ring

theorem Std.integral_seqOp_le (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) :
    ∫ x, seqOp g β q (fun y => (f x - f y) ^ 2) x ∂repLaw g β q ≤
      2 * N * ∑ i, ∫ X, siteVar g β q f X i ∂repLaw g β q := by
  have := hs.isProb
  have hV := hs.bm_sweepVar hf
  have hpref : ∀ k : Fin N, BM (foldOp g β q ((List.finRange N).take k.val) (sweepVar g β q f k)) :=
    fun k => bm_foldOp hs _ (hV k)
  have hpt : ∀ x, seqOp g β q (fun y => (f x - f y) ^ 2) x ≤
      N * ∑ k : Fin N, foldOp g β q ((List.finRange N).take k.val) (sweepVar g β q f k) x :=
    fun x => by
      have hG : ∀ k : Fin N,
          BM (fun y => (f (stCfg k.val x y) - f (stCfg (k.val + 1) x y)) ^ 2) := fun k =>
        ((hf.comp (measurable_stCfg _ x)).sub (hf.comp (measurable_stCfg _ x))).pow 2
      have hsumG : BM (fun y => ∑ k : Fin N, (f (stCfg k.val x y) -
          f (stCfg (k.val + 1) x y)) ^ 2) := BM.sum _ fun k _ => hG k
      calc seqOp g β q (fun y => (f x - f y) ^ 2) x
          ≤ seqOp g β q (fun y => (N : ℝ) * ∑ k : Fin N, (f (stCfg k.val x y) -
              f (stCfg (k.val + 1) x y)) ^ 2) x :=
            foldOp_mono hs _ (((BM.const (f x)).sub hf).pow 2) (hsumG.const_mul _)
              (fun y => sq_sub_le_sum_stCfg f x y) x
        _ = N * ∑ k : Fin N, seqOp g β q (fun y => (f (stCfg k.val x y) -
              f (stCfg (k.val + 1) x y)) ^ 2) x := by
            rw [seqOp_eq_foldOp, foldOp_const_mul _ (N : ℝ) (fun y => ∑ k : Fin N,
              (f (stCfg k.val x y) - f (stCfg (k.val + 1) x y)) ^ 2)]
            simp only
            rw [foldOp_sum hs _ _ hG]
            rfl
        _ = _ := by simp_rw [seqOp_telTerm hs f x]
  calc ∫ x, seqOp g β q (fun y => (f x - f y) ^ 2) x ∂repLaw g β q
      ≤ ∫ x, (N : ℝ) * ∑ k : Fin N,
          foldOp g β q ((List.finRange N).take k.val) (sweepVar g β q f k) x ∂repLaw g β q :=
        integral_mono (hs.bm_sweep hf).integrable
          ((BM.sum _ fun k _ => hpref k).const_mul _).integrable hpt
    _ = N * ∑ k : Fin N, 2 * ∫ X, siteVar g β q f X k ∂repLaw g β q := by
        rw [integral_const_mul, integral_finsetSum _ fun k _ => (hpref k).integrable]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_foldOp hs _ (hV k), integral_sweepVar hs hf k]
    _ = 2 * N * ∑ i, ∫ X, siteVar g β q f X i ∂repLaw g β q := by
        rw [← Finset.mul_sum]; ring

theorem Std.jumpEnergy_eq_sum (hs : Std g β q qp) {f : Config d N → ℝ} (hf : BM f) :
    jumpEnergy g β q f = ∑ i, ∫ X, siteZ g β q X i * siteVar g β q f X i ∂repLaw g β q := by
  rw [jumpEnergy_eq_half hs hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [siteInt_sq hs hf i]
  ring

theorem Std.finite_gap (hs : Std g β q qp) {B : ℝ} (hβB : β ≤ B) {f : Config d N → ℝ}
    (hf : BM f) :
    varP (repLaw g β q) f ≤
      4 * N * Real.exp (B * qp * (∫ z, g z ∂torusHaar d) * (3 * N - 1) / 2) *
        jumpEnergy g β q f := by
  have := hs.isProb
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have h0 : varP (repLaw g β q) f = 0 := by
      unfold varP
      refine integral_eq_zero_of_ae (Eventually.of_forall fun X => ?_)
      have hc : ∫ Y, f Y ∂repLaw g β q = f X := by
        have e : (fun Y => f Y) = fun _ => f X :=
          funext fun Y => congrArg f (Subsingleton.elim (α := Fin 0 → Torus d) Y X)
        rw [e, integral_const, probReal_univ, one_smul]
      simp [hc]
    rw [h0]
    simp
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hqp : 0 ≤ qp := (hs.q0 ⟨0, hN⟩ 0).trans (hs.qle ⟨0, hN⟩ 0)
  have hK : 0 ≤ qp * ∫ z, g z ∂torusHaar d := mul_nonneg hqp (integral_nonneg hs.g0)
  have hE := hs.jumpEnergy_nonneg hf
  have h1 := hs.varP_le_seqOp hN hf
  have h2 := hs.integral_seqOp_le hf
  have hI0 : 0 ≤ ∫ x, seqOp g β q (fun y => (f x - f y) ^ 2) x ∂repLaw g β q :=
    integral_nonneg fun x => foldOp_nonneg hs _ (fun _ => sq_nonneg _) x
  -- `∑ P[Var] ≤ e^{B q⁺ ‖g‖₁} 𝓔_J`
  have hs0 : 0 ≤ ∑ i, ∫ X, siteVar g β q f X i ∂repLaw g β q :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun X => siteVar_nonneg f X i
  have h3 : ∑ i, ∫ X, siteVar g β q f X i ∂repLaw g β q ≤
      Real.exp (B * qp * ∫ z, g z ∂torusHaar d) * jumpEnergy g β q f := by
    have hlow : Real.exp (-(B * qp * ∫ z, g z ∂torusHaar d)) *
        ∑ i, ∫ X, siteVar g β q f X i ∂repLaw g β q ≤ jumpEnergy g β q f := by
      rw [hs.jumpEnergy_eq_sum hf, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← integral_const_mul]
      exact integral_mono ((hs.bm_siteVar hf i).const_mul _).integrable
        (hs.bm_Zvar hf i).integrable fun X => mul_le_mul_of_nonneg_right
          (siteZ_bounds' hs.gm hs.g0 hs.gi hs.β0 hβB hs.qm hs.q0 hs.qle hs.q1 X i).1
          (siteVar_nonneg f X i)
    have hexp : Real.exp (B * qp * ∫ z, g z ∂torusHaar d) *
        Real.exp (-(B * qp * ∫ z, g z ∂torusHaar d)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc ∑ i, ∫ X, siteVar g β q f X i ∂repLaw g β q
        = Real.exp (B * qp * ∫ z, g z ∂torusHaar d) *
            (Real.exp (-(B * qp * ∫ z, g z ∂torusHaar d)) *
              ∑ i, ∫ X, siteVar g β q f X i ∂repLaw g β q) := by
          rw [← mul_assoc, hexp, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
  have hM : 0 ≤ 3 * ((N : ℝ) - 1) * (qp * ∫ z, g z ∂torusHaar d) / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hK) (by norm_num)
  have h4 : 2 / Real.exp (-(3 * β * (N - 1) * qp * (∫ z, g z ∂torusHaar d) / 2)) ≤
      2 * Real.exp (3 * B * (N - 1) * qp * (∫ z, g z ∂torusHaar d) / 2) := by
    rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    calc 3 * β * (N - 1) * qp * (∫ z, g z ∂torusHaar d) / 2
        = β * (3 * ((N : ℝ) - 1) * (qp * ∫ z, g z ∂torusHaar d) / 2) := by ring
      _ ≤ B * (3 * ((N : ℝ) - 1) * (qp * ∫ z, g z ∂torusHaar d) / 2) :=
          mul_le_mul_of_nonneg_right hβB hM
      _ = 3 * B * (N - 1) * qp * (∫ z, g z ∂torusHaar d) / 2 := by ring
  have hexp2 : Real.exp (3 * B * (N - 1) * qp * (∫ z, g z ∂torusHaar d) / 2) *
      Real.exp (B * qp * ∫ z, g z ∂torusHaar d) =
        Real.exp (B * qp * (∫ z, g z ∂torusHaar d) * (3 * N - 1) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc varP (repLaw g β q) f
      ≤ 2 / Real.exp (-(3 * β * (N - 1) * qp * (∫ z, g z ∂torusHaar d) / 2)) *
          ∫ x, seqOp g β q (fun y => (f x - f y) ^ 2) x ∂repLaw g β q := h1
    _ ≤ 2 * Real.exp (3 * B * (N - 1) * qp * (∫ z, g z ∂torusHaar d) / 2) *
          (2 * N * (Real.exp (B * qp * ∫ z, g z ∂torusHaar d) * jumpEnergy g β q f)) := by
        refine mul_le_mul h4 (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) hI0
          (by positivity)
    _ = 4 * N * (Real.exp (3 * B * (N - 1) * qp * (∫ z, g z ∂torusHaar d) / 2) *
          Real.exp (B * qp * ∫ z, g z ∂torusHaar d)) * jumpEnergy g β q f := by ring
    _ = _ := by rw [hexp2]

end Tele

/-! ### Public statements of the finite-gap group -/

section Public

variable {g : Torus d → ℝ}

theorem seqOp_ge (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hge : ∀ x, g (-x) = g x)
    (hgi : Integrable g (torusHaar d)) {β : ℝ} (hβ : 0 ≤ β)
    {q : Fin N → Torus d → ℝ} {qp : ℝ} (hqm : ∀ i, Measurable (q i))
    (hq : ∀ i z, 0 ≤ q i z ∧ q i z ≤ qp) (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1)
    {h : Config d N → ℝ} (hhm : Measurable h) (hhb : ∃ C, ∀ X, |h X| ≤ C)
    (hh0 : ∀ X, 0 ≤ h X) (x : Config d N) :
    ∫ y, Real.exp (-(β / N * pairEnergy g y) - crossW g β x y) * (∏ i, q i (y i)) * h y
        ∂configHaar d N ≤ seqOp g β q h x :=
  (Std.of hgm hg0 hge hgi hβ hqm hq hq1).seqOp_ge ⟨hhm, hhb⟩ hh0 x

theorem overlap_mass_ge (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hge : ∀ x, g (-x) = g x)
    (hgi : Integrable g (torusHaar d)) {β : ℝ} (hβ : 0 ≤ β)
    {q : Fin N → Torus d → ℝ} {qp : ℝ} (hqm : ∀ i, Measurable (q i))
    (hq : ∀ i z, 0 ≤ q i z ∧ q i z ≤ qp) (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1)
    (hN : 1 ≤ N) (x x' : Config d N) :
    Real.exp (-(3 * β * (N - 1) * qp * (∫ z, g z ∂torusHaar d) / 2)) ≤
      ∫ y, Real.exp (-(β / N * pairEnergy g y) - crossW g β x y - crossW g β x' y) *
        ∏ i, q i (y i) ∂configHaar d N :=
  (Std.of hgm hg0 hge hgi hβ hqm hq hq1).overlap_mass_ge hN x x'

theorem varP_le_seqOp (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hge : ∀ x, g (-x) = g x)
    (hgi : Integrable g (torusHaar d)) {β : ℝ} (hβ : 0 ≤ β)
    {q : Fin N → Torus d → ℝ} {qp : ℝ} (hqm : ∀ i, Measurable (q i))
    (hq : ∀ i z, 0 ≤ q i z ∧ q i z ≤ qp) (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1)
    {f : Config d N → ℝ} (hfm : Measurable f) (hfb : ∃ C, ∀ X, |f X| ≤ C) :
    varP (repLaw g β q) f ≤
      2 / Real.exp (-(3 * β * (N - 1) * qp * (∫ z, g z ∂torusHaar d) / 2)) *
        ∫ x, seqOp g β q (fun y => (f x - f y) ^ 2) x ∂repLaw g β q := by
  have hs := Std.of hgm hg0 hge hgi hβ hqm hq hq1
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := hs.isProb
    have X0 : Config d 0 := fun i => i.elim0
    have hc : ∀ X, f X = f X0 := fun X => by rw [Subsingleton.elim X X0]
    have hseq : ∀ x, seqOp g β q (fun y => (f x - f y) ^ 2) x = 0 := fun x => by
      simp [seqOp]
    have hvar : varP (repLaw g β q) f = 0 := by
      simp [varP, hc]
    rw [hvar]
    simp [hseq]
  · exact hs.varP_le_seqOp hN ⟨hfm, hfb⟩

theorem integral_seqOp_le (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hge : ∀ x, g (-x) = g x)
    (hgi : Integrable g (torusHaar d)) {β : ℝ} (hβ : 0 ≤ β)
    {q : Fin N → Torus d → ℝ} {qp : ℝ} (hqm : ∀ i, Measurable (q i))
    (hq : ∀ i z, 0 ≤ q i z ∧ q i z ≤ qp) (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1)
    {f : Config d N → ℝ} (hfm : Measurable f) (hfb : ∃ C, ∀ X, |f X| ≤ C) :
    ∫ x, seqOp g β q (fun y => (f x - f y) ^ 2) x ∂repLaw g β q ≤
      2 * N * ∑ i, ∫ X, siteVar g β q f X i ∂repLaw g β q :=
  (Std.of hgm hg0 hge hgi hβ hqm hq hq1).integral_seqOp_le ⟨hfm, hfb⟩

theorem finite_gap (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hge : ∀ x, g (-x) = g x)
    (hgi : Integrable g (torusHaar d)) {β B : ℝ} (hβ0 : 0 ≤ β) (hβB : β ≤ B)
    {q : Fin N → Torus d → ℝ} {qp : ℝ} (hqm : ∀ i, Measurable (q i))
    (hq : ∀ i z, 0 ≤ q i z ∧ q i z ≤ qp) (hq1 : ∀ i, ∫ z, q i z ∂torusHaar d = 1)
    {f : Config d N → ℝ} (hfm : Measurable f) (hfb : ∃ C, ∀ X, |f X| ≤ C) :
    varP (repLaw g β q) f ≤
      4 * N * Real.exp (B * qp * (∫ z, g z ∂torusHaar d) * (3 * N - 1) / 2) *
        jumpEnergy g β q f :=
  (Std.of hgm hg0 hge hgi hβ0 hqm hq hq1).finite_gap hβB ⟨hfm, hfb⟩

end Public

end UniformLSI.Lib.ReplGap
