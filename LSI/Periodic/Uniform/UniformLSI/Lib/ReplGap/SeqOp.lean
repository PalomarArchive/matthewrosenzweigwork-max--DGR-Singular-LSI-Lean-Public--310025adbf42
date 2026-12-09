module

public import Mathlib
public import UniformLSI.Lib.ReplGap.Energy

/-!
# Replacement dynamics: the sequential resampling operator

Operators `K_l = K_{l_0} K_{l_1} ⋯` of lists of sites: boundedness, monotonicity, linearity,
locality, invariance of `P`, and the lower bound of the sequential sweep by the density
`e^{-λ H(y) - W_x(y)} ∏ q_i(y_i)` (`seqOp_ge`).
-/

@[expose] public section

open MeasureTheory Filter

namespace UniformLSI.Lib.ReplGap

open UniformLSI UniformLSI.Lib.CondPI

namespace BM

variable {α : Type*} [MeasurableSpace α]

theorem prod {ι : Type*} (s : Finset ι) {F : ι → α → ℝ} (h : ∀ i ∈ s, BM (F i)) :
    BM (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (α := α) 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end BM

variable {d N : ℕ}

/-- `K_l h = K_{l_0} (K_{l_1} (⋯ h))`. -/
noncomputable def foldOp (g : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ)
    (l : List (Fin N)) (h : Config d N → ℝ) : Config d N → ℝ :=
  l.foldr (fun i k => siteOp g β q i k) h

section Ops

variable {g : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ} {qp : ℝ}

theorem seqOp_eq_foldOp (h : Config d N → ℝ) :
    seqOp g β q h = foldOp g β q (List.finRange N) h := rfl

theorem foldOp_cons (i : Fin N) (l : List (Fin N)) (h : Config d N → ℝ) :
    foldOp g β q (i :: l) h = siteOp g β q i (foldOp g β q l h) := rfl

theorem foldOp_append (l l' : List (Fin N)) (h : Config d N → ℝ) :
    foldOp g β q (l ++ l') h = foldOp g β q l (foldOp g β q l' h) :=
  List.foldr_append

theorem Std.siteZ_ge (hs : Std g β q qp) (X : Config d N) (i : Fin N) :
    Real.exp (-(β * qp * ∫ x, g x ∂torusHaar d)) ≤ siteZ g β q X i :=
  (siteZ_bounds' hs.gm hs.g0 hs.gi hs.β0 le_rfl hs.qm hs.q0 hs.qle hs.q1 X i).1

theorem Std.bm_invZ (hs : Std g β q qp) (i : Fin N) :
    BM (fun X : Config d N => (siteZ g β q X i)⁻¹) :=
  ⟨(hs.bm_siteZ i).1.inv, (Real.exp (-(β * qp * ∫ x, g x ∂torusHaar d)))⁻¹, fun X => by
    rw [abs_of_pos (inv_pos.2 (hs.siteZ_pos X i))]
    exact inv_anti₀ (Real.exp_pos _) (hs.siteZ_ge X i)⟩

theorem abs_siteOp_le (hs : Std g β q qp) (i : Fin N) {h : Config d N → ℝ} (hh : Measurable h)
    {C : ℝ} (hC : ∀ Y, |h Y| ≤ C) (X : Config d N) : |siteOp g β q i h X| ≤ C := by
  have hZ := hs.siteZ_pos X i
  have hw := hs.bm_w X i
  have hH : BM (fun z => h (Function.update X i z)) :=
    ⟨hh.comp (measurable_update X), C, fun z => hC _⟩
  unfold siteOp
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  calc |∫ z, siteWeight g β q X i z * h (Function.update X i z) ∂torusHaar d|
      ≤ ∫ z, |siteWeight g β q X i z * h (Function.update X i z)| ∂torusHaar d :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z, siteWeight g β q X i z * C ∂torusHaar d :=
        integral_mono (hw.mul hH).integrable.abs (hw.integrable.mul_const _) fun z => by
          rw [abs_mul, abs_of_nonneg (siteWeight_nonneg hs.q0 X i z)]
          exact mul_le_mul_of_nonneg_left (hC _) (siteWeight_nonneg hs.q0 X i z)
    _ = C * siteZ g β q X i := by rw [integral_mul_const, mul_comm]; rfl

theorem bm_siteOp_param (hs : Std g β q qp) (i : Fin N) {α : Type*} [MeasurableSpace α]
    {H : α → Config d N → ℝ} (hH : BM (Function.uncurry H)) :
    BM (Function.uncurry fun p X => siteOp g β q i (H p) X) := by
  obtain ⟨C, -, hC⟩ := hH.exists_bound
  have hF : BM (fun r : (α × Config d N) × Torus d =>
      siteWeight g β q r.1.2 i r.2 * H r.1.1 (Function.update r.1.2 i r.2)) :=
    ((bm_siteWeight hs.gm hs.g0 hs.β0 hs.qm hs.q0 hs.qle i).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
      (hH.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_update_pair i).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
  refine ⟨hF.integral_right.1.div ((hs.bm_siteZ i).1.comp measurable_snd), C, fun p => ?_⟩
  exact abs_siteOp_le hs i (hH.1.comp measurable_prodMk_left) (fun Y => hC (p.1, Y)) p.2

theorem bm_foldOp_param (hs : Std g β q qp) (l : List (Fin N)) {α : Type*}
    [MeasurableSpace α] {H : α → Config d N → ℝ} (hH : BM (Function.uncurry H)) :
    BM (Function.uncurry fun p X => foldOp g β q l (H p) X) := by
  induction l with
  | nil => exact hH
  | cons i l ih => exact bm_siteOp_param hs i ih

theorem bm_foldOp (hs : Std g β q qp) (l : List (Fin N)) {h : Config d N → ℝ} (hh : BM h) :
    BM (foldOp g β q l h) :=
  (bm_foldOp_param hs l (α := Unit) (H := fun _ => h) (hh.comp measurable_snd)).comp
    ((measurable_const (a := ())).prodMk measurable_id)

theorem siteOp_mono (hs : Std g β q qp) (i : Fin N) {h h' : Config d N → ℝ} (hh : BM h)
    (hh' : BM h') (hle : ∀ Y, h Y ≤ h' Y) (X : Config d N) :
    siteOp g β q i h X ≤ siteOp g β q i h' X := by
  unfold siteOp
  refine div_le_div_of_nonneg_right ?_ (hs.siteZ_pos X i).le
  have hw := hs.bm_w X i
  exact integral_mono (hw.mul (hh.comp (measurable_update X))).integrable
    (hw.mul (hh'.comp (measurable_update X))).integrable
    fun z => mul_le_mul_of_nonneg_left (hle _) (siteWeight_nonneg hs.q0 X i z)

theorem foldOp_mono (hs : Std g β q qp) (l : List (Fin N)) {h h' : Config d N → ℝ}
    (hh : BM h) (hh' : BM h') (hle : ∀ Y, h Y ≤ h' Y) :
    ∀ X, foldOp g β q l h X ≤ foldOp g β q l h' X := by
  induction l with
  | nil => exact hle
  | cons i l ih => exact siteOp_mono hs i (bm_foldOp hs l hh) (bm_foldOp hs l hh') ih

theorem siteOp_nonneg (hs : Std g β q qp) (i : Fin N) {h : Config d N → ℝ}
    (hh0 : ∀ Y, 0 ≤ h Y) (X : Config d N) : 0 ≤ siteOp g β q i h X :=
  div_nonneg (integral_nonneg fun z => mul_nonneg (siteWeight_nonneg hs.q0 X i z) (hh0 _))
    (hs.siteZ_pos X i).le

theorem foldOp_nonneg (hs : Std g β q qp) (l : List (Fin N)) {h : Config d N → ℝ}
    (hh0 : ∀ Y, 0 ≤ h Y) : ∀ X, 0 ≤ foldOp g β q l h X := by
  induction l with
  | nil => exact hh0
  | cons i l ih => exact siteOp_nonneg hs i ih

theorem siteOp_add (hs : Std g β q qp) (i : Fin N) {h h' : Config d N → ℝ} (hh : BM h)
    (hh' : BM h') (X : Config d N) :
    siteOp g β q i (fun Y => h Y + h' Y) X = siteOp g β q i h X + siteOp g β q i h' X := by
  unfold siteOp
  have hw := hs.bm_w X i
  simp only [mul_add]
  rw [integral_add (hw.mul (hh.comp (measurable_update X))).integrable
    (hw.mul (hh'.comp (measurable_update X))).integrable, add_div]

theorem foldOp_add (hs : Std g β q qp) (l : List (Fin N)) {h h' : Config d N → ℝ}
    (hh : BM h) (hh' : BM h') :
    foldOp g β q l (fun Y => h Y + h' Y) = fun X => foldOp g β q l h X + foldOp g β q l h' X := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext X
    rw [foldOp_cons, ih]
    exact siteOp_add hs i (bm_foldOp hs l hh) (bm_foldOp hs l hh') X

theorem siteOp_const_mul (i : Fin N) (c : ℝ) (h : Config d N → ℝ) (X : Config d N) :
    siteOp g β q i (fun Y => c * h Y) X = c * siteOp g β q i h X := by
  unfold siteOp
  have : ∀ z, siteWeight g β q X i z * (c * h (Function.update X i z)) =
      c * (siteWeight g β q X i z * h (Function.update X i z)) := fun z => by ring
  simp_rw [this]
  rw [integral_const_mul, mul_div_assoc]

theorem foldOp_const_mul (l : List (Fin N)) (c : ℝ) (h : Config d N → ℝ) :
    foldOp g β q l (fun Y => c * h Y) = fun X => c * foldOp g β q l h X := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext X
    rw [foldOp_cons, ih]
    exact siteOp_const_mul i c _ X

theorem foldOp_zero (l : List (Fin N)) :
    foldOp g β q l (fun _ => 0) = fun _ => 0 := by
  have h := foldOp_const_mul (g := g) (β := β) (q := q) l 0 (fun _ => 0)
  simpa using h

theorem foldOp_sum (hs : Std g β q qp) (l : List (Fin N)) {ι : Type*} (s : Finset ι)
    {G : ι → Config d N → ℝ} (hG : ∀ k, BM (G k)) (X : Config d N) :
    foldOp g β q l (fun Y => ∑ k ∈ s, G k Y) X = ∑ k ∈ s, foldOp g β q l (G k) X := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact congrFun (foldOp_zero l) X
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [foldOp_add hs l (hG a) (BM.sum s fun k _ => hG k)]
    simp only [ih]

theorem siteOp_of_ignore (hs : Std g β q qp) (i : Fin N) {h : Config d N → ℝ}
    (hi : ∀ X z, h (Function.update X i z) = h X) (X : Config d N) :
    siteOp g β q i h X = h X := by
  unfold siteOp
  simp_rw [hi, integral_mul_const]
  rw [show ∫ z, siteWeight g β q X i z ∂torusHaar d = siteZ g β q X i from rfl,
    mul_div_cancel_left₀ _ (hs.siteZ_pos X i).ne']

theorem foldOp_of_ignore (hs : Std g β q qp) (l : List (Fin N)) {h : Config d N → ℝ}
    (hl : ∀ i ∈ l, ∀ X z, h (Function.update X i z) = h X) : foldOp g β q l h = h := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext X
    rw [foldOp_cons, ih fun j hj => hl j (List.mem_cons_of_mem _ hj)]
    exact siteOp_of_ignore hs i (hl i (by simp)) X

/-- `K_l H (x)` only sees `H` on configurations agreeing with `x` off `l`. -/
theorem foldOp_congr (l : List (Fin N)) {H H' : Config d N → ℝ} (x : Config d N)
    (h : ∀ X, (∀ a, a ∉ l → X a = x a) → H X = H' X) :
    foldOp g β q l H x = foldOp g β q l H' x := by
  induction l generalizing x with
  | nil => exact h x fun _ _ => rfl
  | cons i l ih =>
    rw [foldOp_cons, foldOp_cons]
    unfold siteOp
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    congr 1
    refine ih (Function.update x i z) fun X hX => h X fun a ha => ?_
    have hal : a ∉ l := fun hal => ha (List.mem_cons_of_mem _ hal)
    have hai : a ≠ i := by rintro rfl; exact ha (by simp)
    rw [hX a hal, Function.update_of_ne hai]

/-- `P` is invariant under each `K_i`. -/
theorem integral_siteOp (hs : Std g β q qp) (i : Fin N) {h : Config d N → ℝ} (hh : BM h) :
    ∫ X, siteOp g β q i h X ∂repLaw g β q = ∫ X, h X ∂repLaw g β q := by
  have := hs.isProb
  have hΦ : BM (Function.uncurry fun X Y : Config d N => h Y * (siteZ g β q X i)⁻¹) :=
    (hh.comp measurable_snd).mul ((hs.bm_invZ i).comp measurable_fst)
  have h1 : ∫ X, siteOp g β q i h X ∂repLaw g β q =
      siteInt g β q i (fun X Y => h Y * (siteZ g β q X i)⁻¹) := by
    unfold siteOp siteInt
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only
    rw [div_eq_mul_inv, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    ring
  rw [h1, siteInt_swap hs i hΦ]
  unfold siteInt
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [siteZ_update_self]
  rw [integral_mul_const]
  show siteZ g β q X i * (h X * (siteZ g β q X i)⁻¹) = h X
  have hZ := (hs.siteZ_pos X i).ne'
  field_simp

theorem integral_foldOp (hs : Std g β q qp) (l : List (Fin N)) {h : Config d N → ℝ}
    (hh : BM h) : ∫ X, foldOp g β q l h X ∂repLaw g β q = ∫ X, h X ∂repLaw g β q := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [foldOp_cons, integral_siteOp hs i (bm_foldOp hs l hh), ih]

end Ops

/-! ### Membership in prefixes and suffixes of `finRange` -/

theorem val_lt_of_mem_take {k : ℕ} {a : Fin N} (h : a ∈ (List.finRange N).take k) :
    a.val < k := by
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 h
  simp only [List.length_finRange] at hj
  simp only [List.getElem_finRange]
  show j < k
  omega

theorem mem_take_of_val_lt {k : ℕ} {a : Fin N} (h : a.val < k) :
    a ∈ (List.finRange N).take k :=
  List.mem_take_iff_getElem.2 ⟨a.val, by simp only [List.length_finRange]; have := a.isLt; omega,
    Fin.ext (by simp)⟩

theorem le_val_of_mem_drop {k : ℕ} {a : Fin N} (h : a ∈ (List.finRange N).drop k) :
    k ≤ a.val := by
  obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.1 h
  simp only [List.getElem_finRange]
  exact Nat.le_add_right k j

theorem finRange_drop_eq_cons {k : ℕ} (hk : k < N) :
    (List.finRange N).drop k = (⟨k, hk⟩ : Fin N) :: (List.finRange N).drop (k + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hk)]
  congr 1
  exact Fin.ext (by simp)

theorem finRange_take_succ {k : ℕ} (hk : k < N) :
    (List.finRange N).take (k + 1) = (List.finRange N).take k ++ [(⟨k, hk⟩ : Fin N)] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk)]
  congr 1
  simp only [Option.toList_some, List.cons.injEq, and_true]
  exact Fin.ext (by simp)

/-! ### The sequential sweep: lower bound -/

/-- Sites `j` with `k ≤ j < a` taken from `y`, the others from `X`. -/
def midCfg (k : ℕ) (a : Fin N) (X y : Config d N) : Config d N :=
  fun j => if k ≤ j.val ∧ j.val < a.val then y j else X j

/-- Sites `j ≥ k` taken from `y`, the others from `X`. -/
def updFrom (k : ℕ) (X y : Config d N) : Config d N :=
  fun j => if k ≤ j.val then y j else X j

/-- The (unnormalized) density of the sweep over the sites `j ≥ k`. -/
noncomputable def seqDens (g : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ) (k : ℕ)
    (X y : Config d N) : ℝ :=
  ∏ a : Fin N, if k ≤ a.val then siteWeight g β q (midCfg k a X y) a (y a) else 1

theorem measurable_midCfg (k : ℕ) (a : Fin N) :
    Measurable (fun p : Config d N × Config d N => midCfg k a p.1 p.2) := by
  refine Measurable.of_eval fun j => ?_
  unfold midCfg
  by_cases hj : k ≤ j.val ∧ j.val < a.val
  · simp only [ite_eq_left hj]
    exact (measurable_pi_apply j).comp measurable_snd
  · simp only [ite_eq_right hj]
    exact (measurable_pi_apply j).comp measurable_fst

theorem measurable_updFrom (k : ℕ) :
    Measurable (fun p : Config d N × Config d N => updFrom k p.1 p.2) := by
  refine Measurable.of_eval fun j => ?_
  unfold updFrom
  by_cases hj : k ≤ j.val
  · simp only [ite_eq_left hj]
    exact (measurable_pi_apply j).comp measurable_snd
  · simp only [ite_eq_right hj]
    exact (measurable_pi_apply j).comp measurable_fst

section Sweep

variable {g : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ} {qp : ℝ}

theorem bm_seqDens (hs : Std g β q qp) (k : ℕ) :
    BM (fun p : Config d N × Config d N => seqDens g β q k p.1 p.2) := by
  unfold seqDens
  refine BM.prod _ fun a _ => ?_
  by_cases hka : k ≤ a.val
  · simp only [ite_eq_left hka]
    exact (bm_siteWeight hs.gm hs.g0 hs.β0 hs.qm hs.q0 hs.qle a).comp
      ((measurable_midCfg k a).prodMk ((measurable_pi_apply a).comp measurable_snd))
  · simp only [ite_eq_right hka]
    exact BM.const 1

theorem seqDens_nonneg (hs : Std g β q qp) (k : ℕ) (X y : Config d N) :
    0 ≤ seqDens g β q k X y :=
  Finset.prod_nonneg fun a _ => by
    split_ifs
    · exact siteWeight_nonneg hs.q0 _ _ _
    · exact zero_le_one

theorem midCfg_step {k : ℕ} {a0 a : Fin N} (ha0 : a0.val = k) (ha : k < a.val)
    (X y : Config d N) (z : Torus d) :
    midCfg k a X (Function.update y a0 z) = midCfg (k + 1) a (Function.update X a0 z) y := by
  funext j
  unfold midCfg
  by_cases hj : j = a0
  · subst hj
    simp only [Function.update_self]
    rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  · have hjk : j.val ≠ k := fun h => hj (Fin.ext (h.trans ha0.symm))
    rw [Function.update_of_ne hj, Function.update_of_ne hj]
    split_ifs <;> first | rfl | (exfalso; omega)

theorem seqDens_step {k : ℕ} {a0 : Fin N} (ha0 : a0.val = k)
    (X y : Config d N) (z : Torus d) :
    seqDens g β q k X (Function.update y a0 z) =
      siteWeight g β q X a0 z * seqDens g β q (k + 1) (Function.update X a0 z) y := by
  unfold seqDens
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a0),
    ← Finset.mul_prod_erase Finset.univ (fun a : Fin N => if k + 1 ≤ a.val then
      siteWeight g β q (midCfg (k + 1) a (Function.update X a0 z) y) a (y a) else 1)
      (Finset.mem_univ a0)]
  have h0 : midCfg k a0 X (Function.update y a0 z) = X := by
    funext j; unfold midCfg; rw [ite_eq_right (by omega)]
  rw [ite_eq_left (by omega), ite_eq_right (by omega), h0, Function.update_self, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun a ha => ?_
  have hne : a ≠ a0 := Finset.ne_of_mem_erase ha
  have hak : a.val ≠ k := fun h => hne (Fin.ext (h.trans ha0.symm))
  by_cases hka : k ≤ a.val
  · rw [ite_eq_left hka, ite_eq_left (by omega), midCfg_step ha0 (by omega), Function.update_of_ne hne]
  · rw [ite_eq_right hka, ite_eq_right (by omega)]

theorem updFrom_step {k : ℕ} {a0 : Fin N} (ha0 : a0.val = k) (X y : Config d N) (z : Torus d) :
    updFrom k X (Function.update y a0 z) = updFrom (k + 1) (Function.update X a0 z) y := by
  funext j
  unfold updFrom
  by_cases hj : j = a0
  · subst hj
    rw [ite_eq_left (by omega), ite_eq_right (by omega), Function.update_self, Function.update_self]
  · have hjk : j.val ≠ k := fun h => hj (Fin.ext (h.trans ha0.symm))
    rw [Function.update_of_ne hj, Function.update_of_ne hj]
    split_ifs <;> first | rfl | (exfalso; omega)

theorem seqDens_le_foldOp (hs : Std g β q qp) {h : Config d N → ℝ} (hh : BM h)
    (hh0 : ∀ Y, 0 ≤ h Y) :
    ∀ m k : ℕ, k + m = N → ∀ X : Config d N,
      ∫ y, seqDens g β q k X y * h (updFrom k X y) ∂configHaar d N ≤
        foldOp g β q ((List.finRange N).drop k) h X := by
  intro m
  induction m with
  | zero =>
    intro k hk X
    have hdrop : (List.finRange N).drop k = [] := List.drop_eq_nil_of_le (by simp; omega)
    have h1 : ∀ y, seqDens g β q k X y = 1 := fun y =>
      Finset.prod_eq_one fun a _ => by have := a.isLt; rw [ite_eq_right (by omega)]
    have h2 : ∀ y, updFrom k X y = X := fun y => by
      funext j; unfold updFrom; have := j.isLt; rw [ite_eq_right (by omega)]
    rw [hdrop]
    simp only [h1, h2, one_mul, integral_const, probReal_univ, one_smul]
    exact le_rfl
  | succ m ih =>
    intro k hk X
    have hkN : k < N := by omega
    set a0 : Fin N := ⟨k, hkN⟩ with ha0def
    have ha0 : a0.val = k := rfl
    have hΘ : BM (fun p : Config d N × Config d N =>
        seqDens g β q (k + 1) p.1 p.2 * h (updFrom (k + 1) p.1 p.2)) :=
      (bm_seqDens hs (k + 1)).mul (hh.comp (measurable_updFrom (k + 1)))
    have hΨ : BM (fun p : Config d N × Config d N =>
        seqDens g β q k p.1 p.2 * h (updFrom k p.1 p.2)) :=
      (bm_seqDens hs k).mul (hh.comp (measurable_updFrom k))
    have hΨX : BM (fun y => seqDens g β q k X y * h (updFrom k X y)) :=
      hΨ.comp (measurable_prodMk_left (x := X))
    have hupd : Measurable fun z : Torus d => Function.update X a0 z := measurable_update X
    have hw := hs.bm_w X a0
    have hinner : BM (fun z => ∫ y, seqDens g β q (k + 1) (Function.update X a0 z) y *
        h (updFrom (k + 1) (Function.update X a0 z) y) ∂configHaar d N) :=
      (hΘ.comp ((hupd.comp measurable_fst).prodMk measurable_snd)).integral_right
    have hfold := bm_foldOp hs ((List.finRange N).drop (k + 1)) hh
    have hswap : Integrable (Function.uncurry fun (y : Config d N) (z : Torus d) =>
        seqDens g β q k X (Function.update y a0 z) * h (updFrom k X (Function.update y a0 z)))
        ((configHaar d N).prod (torusHaar d)) :=
      (hΨX.comp (measurable_update_pair a0)).integrable
    rw [integral_update a0 hΨX.integrable, integral_integral_swap hswap]
    simp_rw [seqDens_step ha0, updFrom_step ha0, mul_assoc]
    simp_rw [integral_const_mul]
    rw [finRange_drop_eq_cons hkN, foldOp_cons]
    calc ∫ z, siteWeight g β q X a0 z * ∫ y, seqDens g β q (k + 1) (Function.update X a0 z) y *
          h (updFrom (k + 1) (Function.update X a0 z) y) ∂configHaar d N ∂torusHaar d
        ≤ ∫ z, siteWeight g β q X a0 z * foldOp g β q ((List.finRange N).drop (k + 1)) h
            (Function.update X a0 z) ∂torusHaar d :=
          integral_mono (hw.mul hinner).integrable (hw.mul (hfold.comp hupd)).integrable
            fun z => mul_le_mul_of_nonneg_left (ih (k + 1) (by omega) _)
              (siteWeight_nonneg hs.q0 X a0 z)
      _ ≤ siteOp g β q a0 (foldOp g β q ((List.finRange N).drop (k + 1)) h) X := by
          unfold siteOp
          exact le_div_self (integral_nonneg fun z => mul_nonneg
              (siteWeight_nonneg hs.q0 X a0 z) (foldOp_nonneg hs _ hh0 _))
            (hs.siteZ_pos X a0) (hs.siteZ_le_one X a0)

theorem seqDens_zero (hge : ∀ x, g (-x) = g x) (x y : Config d N) :
    seqDens g β q 0 x y =
      Real.exp (-(β / N * pairEnergy g y) - crossW g β x y) * ∏ i, q i (y i) := by
  unfold seqDens
  simp only [Nat.zero_le, ↓reduceIte]
  unfold siteWeight
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, mul_comm (∏ a, q a (y a))]
  congr 1
  congr 1
  have hsum : ∀ a : Fin N, sitePot g β (midCfg 0 a x y) a (y a) =
      β / N * ((∑ j, if a < j then g (y a - x j) else 0) +
        ∑ j, if j < a then g (y a - y j) else 0) := fun a => by
    unfold sitePot
    rw [sum_erase_eq_lt_add_gt a (fun j => g (y a - midCfg 0 a x y j))]
    congr 2
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : a < j
      · rw [ite_eq_left h, ite_eq_left h]
        unfold midCfg
        rw [ite_eq_right (by rw [Fin.lt_def] at h; omega)]
      · rw [ite_eq_right h, ite_eq_right h]
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j < a
      · rw [ite_eq_left h, ite_eq_left h]
        unfold midCfg
        rw [ite_eq_left (show 0 ≤ j.val ∧ j.val < a.val from ⟨Nat.zero_le _, h⟩)]
      · rw [ite_eq_right h, ite_eq_right h]
  simp_rw [hsum, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hPE : (∑ a : Fin N, ∑ j : Fin N, if j < a then g (y a - y j) else 0) = pairEnergy g y := by
    unfold pairEnergy
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · rw [← hge, neg_sub]
    · rfl
  rw [hPE]
  unfold crossW
  ring

/-- The sequential sweep dominates the density `e^{-λH(y) - W_x(y)} ∏ q_i(y_i)`. -/
theorem Std.seqOp_ge (hs : Std g β q qp) {h : Config d N → ℝ} (hh : BM h)
    (hh0 : ∀ X, 0 ≤ h X) (x : Config d N) :
    ∫ y, Real.exp (-(β / N * pairEnergy g y) - crossW g β x y) * (∏ i, q i (y i)) * h y
        ∂configHaar d N ≤ seqOp g β q h x := by
  have := seqDens_le_foldOp hs hh hh0 N 0 (zero_add N) x
  have hupd : ∀ y, updFrom 0 x y = y := fun y => by
    funext j; unfold updFrom; rw [ite_eq_left (Nat.zero_le _)]
  simp only [seqDens_zero hs.ge, hupd, List.drop_zero] at this
  exact this

end Sweep

end UniformLSI.Lib.ReplGap
