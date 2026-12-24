module

public import RieszPoincare.Providers.SmoothCase.MidPoint.Assembly
public import RieszPoincare.Providers.SmoothCase.MiddleCore.ShellSum
public import RieszPoincare.Providers.TorusPair.RegScoreIBP

@[expose] public section

set_option autoImplicit false

/-!
# `OneBodyStep` from the profile and covariance bounds (L1147–L1156, L1197–L1199, L1227–L1233)

`oneBodyStep_of : CutoffProfileStmt → PlainCovarianceStmt → OneBodyStep`.

At a point `x = π(y)` of the cube with centre `c`, `R = R_x`, `χ = h²`, `m = λ a_J ≤ C r² K^{-ξ}`:
* `|V·∇b| ≤ 3L C_V R χ` (`|∇b| ≤ 3L`, `eq:V`);
* `m(h²Δb₁ + h∇h·∇b₁) ≥ -m(|κ|χ + L C_h χ/R)` (`Δb₁ ≥ -κ`, `|∇h| ≤ C_h h/R`);
* `m h Δh ≥ -m d C_h χ/R²` (`|∇²h| ≤ C_h h/R²`).
With `R ≥ r`, `r ≤ 1` and `R χ ≤ (1+√d)^{1-δ} R^δ χ`, summing over labels by
`weightedShellSum` (`σ = δ, 0`) gives `∑_i ≥ -C L_X m_r (r^δ + K^{-ξ})`, and
`∑_Q w̃_Q L_X ≤ e^{-L̃} L̃ ≤ 1`.
-/

open MeasureTheory Finset Real
open scoped ContDiff NNReal

namespace RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
open RieszPoincare.Providers.SmoothCase.MiddleCore
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusIBP RieszPoincareDraft

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

lemma alg1 (Y A B D r : ℝ) (hr : r ≠ 0) :
    (Y * r ^ 2) * (A + B / r + D / r ^ 2) = Y * (A * r ^ 2 + B * r + D) := by
  field_simp

lemma coef_bound {m Y r R κ L Ch D : ℝ} (hm : m ≤ Y * r ^ 2) (h0 : 0 ≤ Y) (hr0 : 0 < r)
    (hr1 : r ≤ 1) (hRr : r ≤ R) (hL : 0 ≤ L) (hCh : 0 ≤ Ch) (hD : 0 ≤ D) :
    m * (|κ| + L * Ch / R + D * Ch / R ^ 2) ≤ Y * (|κ| + L * Ch + D * Ch) := by
  have hR0 : 0 < R := hr0.trans_le hRr
  have hinvR : 1 / R ≤ 1 / r := one_div_le_one_div_of_le hr0 hRr
  have hinvR2 : 1 / R ^ 2 ≤ 1 / r ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hr0.le hRr 2)
  have a1 : L * Ch / R ≤ L * Ch / r := by
    rw [div_eq_mul_one_div, div_eq_mul_one_div (L * Ch)]
    exact mul_le_mul_of_nonneg_left hinvR (by positivity)
  have a2 : D * Ch / R ^ 2 ≤ D * Ch / r ^ 2 := by
    rw [div_eq_mul_one_div, div_eq_mul_one_div (D * Ch)]
    exact mul_le_mul_of_nonneg_left hinvR2 (by positivity)
  have b0 : 0 ≤ |κ| + L * Ch / R + D * Ch / R ^ 2 := by positivity
  have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr0.le hr1
  calc m * (|κ| + L * Ch / R + D * Ch / R ^ 2)
      ≤ (Y * r ^ 2) * (|κ| + L * Ch / r + D * Ch / r ^ 2) :=
        mul_le_mul hm (by linarith) b0 (by positivity)
    _ = Y * (|κ| * r ^ 2 + L * Ch * r + D * Ch) := alg1 _ _ _ _ _ hr0.ne'
    _ ≤ Y * (|κ| + L * Ch + D * Ch) := by
        refine mul_le_mul_of_nonneg_left ?_ h0
        have b1 : |κ| * r ^ 2 ≤ |κ| := mul_le_of_le_one_right (abs_nonneg _) hr2
        have b2 : L * Ch * r ≤ L * Ch := mul_le_of_le_one_right (mul_nonneg hL hCh) hr1
        linarith

lemma R_le_rpow {R M δ : ℝ} (hR0 : 0 < R) (hRM : R ≤ M) (hδ1 : δ ≤ 1) :
    R ≤ M ^ (1 - δ) * R ^ δ := by
  have e : R = R ^ (1 - δ) * R ^ δ := by
    rw [← Real.rpow_add hR0, show 1 - δ + δ = (1 : ℝ) by ring, Real.rpow_one]
  conv_lhs => rw [e]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hR0.le hRM (by linarith)) (Real.rpow_nonneg hR0.le _)

lemma first_alg {L CV χ R c Rδ : ℝ} (hR : R ≤ c * Rδ) (h0 : 0 ≤ 3 * L * CV * χ) :
    3 * L * (CV * R * χ) ≤ 3 * L * CV * c * (χ * Rδ) := by
  have := mul_le_mul_of_nonneg_left hR h0
  calc 3 * L * (CV * R * χ) = 3 * L * CV * χ * R := by ring
    _ ≤ 3 * L * CV * χ * (c * Rδ) := this
    _ = 3 * L * CV * c * (χ * Rδ) := by ring

lemma exp_mul_le_one {Lx LS : ℝ} (h : Lx ≤ LS) (h1 : 1 ≤ Lx) : Real.exp (-LS) * Lx ≤ 1 := by
  have h2 := Real.add_one_le_exp LS
  have h3 : Real.exp (-LS) * Real.exp LS = 1 := by rw [← Real.exp_add]; simp
  have h4 : 0 < Real.exp (-LS) := Real.exp_pos _
  have h5 : Real.exp (-LS) * Lx ≤ Real.exp (-LS) * Real.exp LS :=
    mul_le_mul_of_nonneg_left (by linarith) h4.le
  linarith

lemma fin_alg {G e Lx : ℝ} (hG : 0 ≤ G) (he : e * Lx ≤ 1) : -G ≤ e * -(Lx * G) := by
  have := mul_le_mul_of_nonneg_right he hG
  linarith [show e * -(Lx * G) = -(e * Lx * G) by ring]

lemma abs_laplL_le (F : (E d) → ℝ) (y : E d) :
    |laplL F y| ≤ d * ‖fderiv ℝ (fderiv ℝ F) y‖ := by
  unfold laplL
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a, |fderiv ℝ (fderiv ℝ F) y (EuclideanSpace.single a 1) (EuclideanSpace.single a 1)|
      ≤ ∑ _a : Fin d, ‖fderiv ℝ (fderiv ℝ F) y‖ := Finset.sum_le_sum fun a _ => by
        rw [← Real.norm_eq_abs]
        refine ((fderiv ℝ (fderiv ℝ F) y).le_opNorm₂ _ _).trans ?_
        simp
    _ = d * ‖fderiv ℝ (fderiv ℝ F) y‖ := by simp

lemma abs_fderiv_apply_le (F : (E d) → ℝ) (y w : E d) :
    |fderiv ℝ F y w| ≤ ‖fderiv ℝ F y‖ * ‖w‖ := by
  rw [← Real.norm_eq_abs]; exact (fderiv ℝ F y).le_opNorm w

/-- The pointwise one-body lower bound at one label. -/
lemma oneBody_point {j : ℕ} {κ' : Fin d → ℤ} {s t : ℝ} {mexp : ℕ} {a₀ L κ CV Ch m : ℝ}
    {V : UnitAddTorus (Fin d) → E d} {b b₁ : UnitAddTorus (Fin d) → ℝ} (y : E d)
    (hL : 0 ≤ L) (hCh : 0 ≤ Ch)
    (hm0 : 0 ≤ m)
    (hm : a₀ * (((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t)) * aJ d (2 + s - t) (locRad mexp j) = m)
    (hbL : ‖fderiv ℝ (b ∘ torusProj d) y‖ ≤ 3 * L)
    (hb1L : ‖fderiv ℝ (b₁ ∘ torusProj d) y‖ ≤ L)
    (hlap : -κ ≤ laplL (b₁ ∘ torusProj d) y)
    (hV : ‖V (torusProj d y)‖ ≤ CV * RX j (cellCenter d j κ') (torusProj d y) *
      chiP d j (cellCenter d j κ') (torusProj d y))
    (hD1 : ‖fderiv ℝ (profL d j (cellCenter d j κ')) y‖ ≤
      Ch * profL d j (cellCenter d j κ') y / RX j (cellCenter d j κ') (torusProj d y))
    (hD2 : ‖fderiv ℝ (fderiv ℝ (profL d j (cellCenter d j κ'))) y‖ ≤
      Ch * profL d j (cellCenter d j κ') y / RX j (cellCenter d j κ') (torusProj d y) ^ 2) :
    -(3 * L * (CV * RX j (cellCenter d j κ') (torusProj d y) *
        chiP d j (cellCenter d j κ') (torusProj d y)) +
      m * ((|κ| + L * Ch / RX j (cellCenter d j κ') (torusProj d y) +
        d * Ch / RX j (cellCenter d j κ') (torusProj d y) ^ 2) *
          chiP d j (cellCenter d j κ') (torusProj d y))) ≤
      oneBodyAt d j κ' s t mexp a₀ V b b₁ y := by
  set c := cellCenter d j κ'
  set x := torusProj d y
  set h := profL d j c y with hh
  set R := RX j c x with hR
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) (r_le_RX j c x)
  have hh0 : 0 ≤ h := by
    simp only [hh, profL, profH]; exact Real.rpow_nonneg (by positivity) _
  have hχ : chiP d j c x = h ^ 2 := rfl
  unfold oneBodyAt secVar divTerm firstTerm
  rw [hm]
  -- first-order term
  have h1 : -(3 * L * (CV * R * chiP d j c x)) ≤
      fderiv ℝ (b ∘ torusProj d) y (V (torusProj d y)) := by
    have := abs_fderiv_apply_le (b ∘ torusProj d) y (V (torusProj d y))
    have h2 : ‖fderiv ℝ (b ∘ torusProj d) y‖ * ‖V (torusProj d y)‖ ≤
        3 * L * (CV * R * chiP d j c x) :=
      mul_le_mul hbL hV (norm_nonneg _) (by positivity)
    linarith [neg_abs_le (fderiv ℝ (b ∘ torusProj d) y (V (torusProj d y)))]
  -- second variation of b₁
  have hκ : -(|κ| * h ^ 2) ≤ h ^ 2 * laplL (b₁ ∘ torusProj d) y := by
    have := mul_le_mul_of_nonneg_left hlap (sq_nonneg h)
    have : -κ ≥ -|κ| := neg_le_neg (le_abs_self κ)
    nlinarith [sq_nonneg h]
  have hgr : -(L * Ch / R * h ^ 2) ≤
      h * fderiv ℝ (b₁ ∘ torusProj d) y (gradient (profL d j c) y) := by
    have a1 := abs_fderiv_apply_le (b₁ ∘ torusProj d) y (gradient (profL d j c) y)
    rw [norm_gradient_eq] at a1
    have a2 : ‖fderiv ℝ (b₁ ∘ torusProj d) y‖ * ‖fderiv ℝ (profL d j c) y‖ ≤ L * (Ch * h / R) :=
      mul_le_mul hb1L hD1 (norm_nonneg _) hL
    have a3 := neg_abs_le (fderiv ℝ (b₁ ∘ torusProj d) y (gradient (profL d j c) y))
    have a4 : -(L * (Ch * h / R)) ≤ fderiv ℝ (b₁ ∘ torusProj d) y (gradient (profL d j c) y) := by
      linarith
    have := mul_le_mul_of_nonneg_left a4 hh0
    have e : h * -(L * (Ch * h / R)) = -(L * Ch / R * h ^ 2) := by ring
    linarith
  have hdv : -(d * Ch / R ^ 2 * h ^ 2) ≤ h * laplL (profL d j c) y := by
    have a1 := abs_laplL_le (profL d j c) y
    have a2 : (d : ℝ) * ‖fderiv ℝ (fderiv ℝ (profL d j c)) y‖ ≤ d * (Ch * h / R ^ 2) :=
      mul_le_mul_of_nonneg_left hD2 (Nat.cast_nonneg d)
    have a3 := neg_abs_le (laplL (profL d j c) y)
    have a4 : -(d * (Ch * h / R ^ 2)) ≤ laplL (profL d j c) y := by linarith
    have := mul_le_mul_of_nonneg_left a4 hh0
    have e : h * -(d * (Ch * h / R ^ 2)) = -(d * Ch / R ^ 2 * h ^ 2) := by ring
    linarith
  have hsec : -(m * ((|κ| + L * Ch / R + d * Ch / R ^ 2) * h ^ 2)) ≤
      m * (h ^ 2 * laplL (b₁ ∘ torusProj d) y +
        h * fderiv ℝ (b₁ ∘ torusProj d) y (gradient (profL d j c) y)) +
      m * h * laplL (profL d j c) y := by
    have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hκ hgr) hdv) hm0
    nlinarith
  rw [hχ] at h1 ⊢
  linarith

/-- **`OneBodyStep`** from `eq:middle#cutoff-profile` and the `a_j` bound of
`eq:plain-covariance`. -/
theorem oneBodyStep_of (hProf : CutoffProfileStmt) (hCov : PlainCovarianceStmt) :
    OneBodyStep := by
  intro d hd s a B L κ α hs hsd ha hL η hη hηu t ht mexp hm CV hCV a₀ ha₀
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 1 ≤ d := by omega
  have hξ0 := xi_pos_of_admT hs ht
  have hξ2 := xi_lt_two_of_admT hsd ht
  obtain ⟨Ch, hCh, hprof⟩ := hProf d hd1
  obtain ⟨Ca, hCa, hcov⟩ := hCov d hd (2 + s - t) hξ0 hξ2
  have hu0 : (0 : ℝ) ≤ (d + s) / 2 := by linarith
  set δ : ℝ := ((d : ℝ) - (d + s) / 2) / 2 with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; linarith
  have hδ1 : δ ≤ 1 := by rw [hδ]; linarith
  have hδu : δ < (d : ℝ) - (d + s) / 2 := by rw [hδ]; linarith
  obtain ⟨Cδ, hCδ, hshδ⟩ := weightedShellSum d hd1 ((d + s) / 2) δ hu0 hδ0 hδu
  obtain ⟨C0, hC0, hsh0⟩ := weightedShellSum d hd1 ((d + s) / 2) 0 hu0 le_rfl (by linarith)
  set A₁ : ℝ := 3 * L * CV * (1 + √(d : ℝ)) ^ (1 - δ) with hA₁
  set A₂ : ℝ := a₀ * Ca * (|κ| + L * Ch + d * Ch) with hA₂
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  refine ⟨1, one_pos, A₁ * Cδ + A₂ * C0, by positivity, ?_⟩
  intro N β b b₁ b₂ b₃ c₀ f j hR V hV X _hX
  obtain ⟨-, -, -, href, -⟩ := hR
  obtain ⟨-, hbsum, -, -, -, hl1, hl2, hl3, hlap, -⟩ := href
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  set K : ℝ := (1 + (j : ℝ)) ^ mexp with hK
  have hK0 : 0 < K := by positivity
  set Kx : ℝ := K ^ (-(2 + s - t)) with hKx
  have hKx0 : 0 ≤ Kx := by positivity
  -- `|∇b| ≤ 3L`, `|∇b₁| ≤ L`
  have hLnn : ((L.toNNReal : ℝ)) = L := Real.coe_toNNReal _ hL
  have hfun : b ∘ torusProj d = fun z => (b₁ ∘ torusProj d) z + (b₂ ∘ torusProj d) z +
      (b₃ ∘ torusProj d) z + c₀ := funext fun z => hbsum _
  have hlipb : LipschitzWith (L.toNNReal + L.toNNReal + L.toNNReal + 0) (b ∘ torusProj d) := by
    rw [hfun]
    exact ((hl1.add hl2).add hl3).add (LipschitzWith.const (α := E d) c₀)
  have hbL : ∀ y, ‖fderiv ℝ (b ∘ torusProj d) y‖ ≤ 3 * L := fun y => by
    have := norm_fderiv_le_of_lipschitz ℝ (x₀ := y) hlipb
    push_cast at this; rw [hLnn] at this; linarith
  have hb1L : ∀ y, ‖fderiv ℝ (b₁ ∘ torusProj d) y‖ ≤ L := fun y => by
    have := norm_fderiv_le_of_lipschitz ℝ (x₀ := y) hl1
    rwa [hLnn] at this
  -- the coefficient `m = λ a_J ≤ a₀ C_a r² K^{-ξ}`
  set m : ℝ := a₀ * r ^ (2 - (2 + s - t)) * aJ d (2 + s - t) (locRad mexp j) with hmdef
  obtain ⟨haJ0, haJ, -⟩ := hcov j 0 (locRad mexp j) (one_le_locRad mexp j)
  have hm0 : 0 ≤ m := by positivity
  have hmle : m ≤ a₀ * Ca * Kx * r ^ 2 := by
    have h2 : ((2 : ℝ) ^ j) ^ (-(2 + s - t)) = r ^ (2 + s - t) := by
      rw [hr, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    have hloc : (locRad mexp j) ^ (-(2 + s - t)) = Kx * r ^ (2 + s - t) := by
      unfold locRad
      rw [Real.mul_rpow (by positivity) (by positivity), h2]
    have hrr : r ^ (2 - (2 + s - t)) * r ^ (2 + s - t) = r ^ 2 := by
      rw [← Real.rpow_add hr0, show 2 - (2 + s - t) + (2 + s - t) = (2 : ℝ) by ring,
        Real.rpow_two]
    calc m ≤ a₀ * r ^ (2 - (2 + s - t)) * (Ca * (locRad mexp j) ^ (-(2 + s - t))) :=
          mul_le_mul_of_nonneg_left haJ (by positivity)
      _ = a₀ * Ca * Kx * (r ^ (2 - (2 + s - t)) * r ^ (2 + s - t)) := by rw [hloc]; ring
      _ = a₀ * Ca * Kx * r ^ 2 := by rw [hrr]
  -- per-label bound
  have hlabel : ∀ (κ' : Fin d → ℤ) (i : Fin N),
      -(A₁ * (chiP d j (cellCenter d j κ') (X i) * RX j (cellCenter d j κ') (X i) ^ δ) +
        A₂ * Kx * (chiP d j (cellCenter d j κ') (X i) * RX j (cellCenter d j κ') (X i) ^ (0 : ℝ))) ≤
        oneBodyAt d j κ' s t mexp a₀ (V κ') b b₁ (torusRep d (X i)) := by
    intro κ' i
    set c := cellCenter d j κ'
    set y := torusRep d (X i)
    have hyx : torusProj d y = X i := torusProj_torusRep (X i)
    obtain ⟨-, hz⟩ := hprof j c
    obtain ⟨-, -, hD1, hD2⟩ := hz y
    have hpt := oneBody_point (j := j) (κ := κ) (Ch := Ch) (m := m) (V := V κ') (b := b) (b₁ := b₁)
      (κ' := κ') (s := s) (t := t) (mexp := mexp) (a₀ := a₀) (CV := CV) y hL hCh.le hm0 rfl
      (hbL y) (hb1L y) (hlap y) ((hV κ').2.2.1 _) hD1 hD2
    rw [hyx] at hpt
    set R := RX j c (X i) with hRdef
    set χ := chiP d j c (X i) with hχdef
    have hχ0 : 0 ≤ χ := sq_nonneg _
    have hRr : r ≤ R := r_le_RX j c (X i)
    have hR0 : 0 < R := hr0.trans_le hRr
    have hRmax : R ≤ 1 + √(d : ℝ) := by
      rw [hRdef]; unfold RX; linarith [tnorm_le_sqrt (X i - c)]
    have hRδ := R_le_rpow hR0 hRmax hδ1
    have hfirst : 3 * L * (CV * R * χ) ≤ A₁ * (χ * R ^ δ) := by
      rw [hA₁]; exact first_alg hRδ (by positivity)
    have hsec : m * (|κ| + L * Ch / R + d * Ch / R ^ 2) ≤ A₂ * Kx := by
      have := coef_bound (κ := κ) (D := (d : ℝ)) hmle
        (mul_nonneg (mul_nonneg ha₀.le hCa) hKx0) hr0 hr1 hRr hL hCh.le (Nat.cast_nonneg d)
      calc _ ≤ _ := this
        _ = A₂ * Kx := by rw [hA₂]; ring
    have hsec' : m * ((|κ| + L * Ch / R + d * Ch / R ^ 2) * χ) ≤ A₂ * Kx * (χ * R ^ (0 : ℝ)) := by
      rw [Real.rpow_zero, mul_one, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hsec hχ0
    exact le_trans (neg_le_neg (add_le_add hfirst hsec')) hpt
  -- sum over labels
  have hcube : ∀ κ' : Fin d → ℤ,
      -(Lx d ((d + s) / 2) j X * ((A₁ * Cδ + A₂ * C0) * (mr N ((d + s) / 2) j *
          (r ^ δ + Kx)))) ≤
        ∑ i, oneBodyAt d j κ' s t mexp a₀ (V κ') b b₁ (torusRep d (X i)) := by
    intro κ'
    have hs1 := hshδ N j (cellCenter d j κ') X
    have hs2 := hsh0 N j (cellCenter d j κ') X
    rw [← hr] at hs1 hs2
    rw [Real.rpow_zero r, mul_one] at hs2
    have hsum : -(A₁ * ∑ i, chiP d j (cellCenter d j κ') (X i) *
          RX j (cellCenter d j κ') (X i) ^ δ +
        A₂ * Kx * ∑ i, chiP d j (cellCenter d j κ') (X i) *
          RX j (cellCenter d j κ') (X i) ^ (0 : ℝ)) ≤
        ∑ i, oneBodyAt d j κ' s t mexp a₀ (V κ') b b₁ (torusRep d (X i)) := by
      calc _ = ∑ i, -(A₁ * (chiP d j (cellCenter d j κ') (X i) *
              RX j (cellCenter d j κ') (X i) ^ δ) +
            A₂ * Kx * (chiP d j (cellCenter d j κ') (X i) *
              RX j (cellCenter d j κ') (X i) ^ (0 : ℝ))) := by
            rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum fun i _ => hlabel κ' i
    generalize hS1 : ∑ i, chiP d j (cellCenter d j κ') (X i) *
      RX j (cellCenter d j κ') (X i) ^ δ = S1 at hsum hs1
    generalize hS0 : ∑ i, chiP d j (cellCenter d j κ') (X i) *
      RX j (cellCenter d j κ') (X i) ^ (0 : ℝ) = S0 at hsum hs2
    generalize hO : ∑ i, oneBodyAt d j κ' s t mexp a₀ (V κ') b b₁ (torusRep d (X i)) = O at hsum ⊢
    have hLv0 : 0 ≤ Lx d ((d + s) / 2) j X := zero_le_one.trans (one_le_Lx _ j X)
    have hM0 := mr_nonneg N ((d + s) / 2) j
    generalize hLx : Lx d ((d + s) / 2) j X = Lv at hs1 hs2 hLv0 ⊢
    generalize hmr' : mr N ((d + s) / 2) j = M at hs1 hs2 hM0 ⊢
    have k1 := mul_le_mul_of_nonneg_left hs1 hA₁0
    have k2 := mul_le_mul_of_nonneg_left hs2 (mul_nonneg hA₂0 hKx0)
    have hc1 : 0 ≤ Lv * A₁ * Cδ * M * Kx :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hLv0 hA₁0) hCδ) hM0) hKx0
    have hc2 : 0 ≤ Lv * A₂ * C0 * M * r ^ δ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hLv0 hA₂0) hC0) hM0)
        (Real.rpow_nonneg hr0.le δ)
    have e : Lv * ((A₁ * Cδ + A₂ * C0) * (M * (r ^ δ + Kx))) =
        A₁ * (Cδ * Lv * M * r ^ δ) + A₂ * Kx * (C0 * Lv * M) +
          (Lv * A₁ * Cδ * M * Kx + Lv * A₂ * C0 * M * r ^ δ) := by ring
    rw [e]
    linarith
  -- sum over cubes
  set G : ℝ := (A₁ * Cδ + A₂ * C0) * (mr N ((d + s) / 2) j * (r ^ δ + Kx)) with hG
  have hG0 : 0 ≤ G := by have := mr_nonneg N ((d + s) / 2) j; positivity
  have hw : ∀ κ' ∈ cellBox d j, wS d ((d + s) / 2) j X κ' * -(Lx d ((d + s) / 2) j X * G) ≤
      wS d ((d + s) / 2) j X κ' *
        ∑ i, oneBodyAt d j κ' s t mexp a₀ (V κ') b b₁ (torusRep d (X i)) :=
    fun κ' _ => mul_le_mul_of_nonneg_left (hcube κ') (wS_pos _ j X κ').le
  have hsw := Finset.sum_le_sum hw
  rw [← Finset.sum_mul] at hsw
  have hsumw : ∑ κ' ∈ cellBox d j, wS d ((d + s) / 2) j X κ' =
      Real.exp (-LxS d ((d + s) / 2) j X) := by
    unfold wS; rw [← Finset.mul_sum, sum_pQ, mul_one]
  rw [hsumw] at hsw
  have hfin := fin_alg (e := Real.exp (-LxS d ((d + s) / 2) j X)) hG0
    (exp_mul_le_one (Lx_le_LxS _ j X) (one_le_Lx ((d + s) / 2) j X))
  have e : (A₁ * Cδ + A₂ * C0) * (mr N ((d + s) / 2) j *
      ((((2 : ℝ) ^ j)⁻¹) ^ (((d : ℝ) - (d + s) / 2) / 2) +
        ((1 + (j : ℝ)) ^ mexp) ^ (-(2 + s - t)))) = G := rfl
  linarith

end RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint
