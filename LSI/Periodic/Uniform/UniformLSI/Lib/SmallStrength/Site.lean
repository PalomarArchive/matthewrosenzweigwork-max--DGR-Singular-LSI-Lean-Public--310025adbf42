module

public import Mathlib
public import UniformLSI.Lib.SmallStrength.Gibbs

/-!
# One-site conditional structure of the Gibbs law

For `i ∈ S`: `wt (update Z i u) = Usite i Z u * Rsite i Z`, the one-site normalizer `Nsite`,
the heat-bath average `Esite`, and its `Qm`-invariance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace UniformLSI.Lib.SmallStrength

open UniformLSI

noncomputable section

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the smallness hypothesis: total mass seen by one site is at most `b` -/
def Bud (G : Data d ι) (b : ℝ) : Prop :=
  (∫ x, G.φ x ∂torusHaar d) + G.S.card * a₁ G.v ≤ b

structure Data.Good (G : Data d ι) (M b : ℝ) : Prop extends G.Ok M where
  bud : Bud G b
  Mb : M * b ≤ 1 / 2

theorem integrable_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (B : ℝ) (h : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using h x)

/-- exterior potential seen by site `i` -/
def psi (G : Data d ι) (i : ι) (Z : ι → Torus d) (u : Torus d) : ℝ :=
  G.φ u + ∑ b ∈ G.S.erase i, G.v (u - Z b)

def Usite (G : Data d ι) (i : ι) (Z : ι → Torus d) (u : Torus d) : ℝ :=
  G.q i u * Real.exp (-(psi G i Z u))

def Rsite (G : Data d ι) (i : ι) (Z : ι → Torus d) : ℝ :=
  Real.exp (-(peS G.v (G.S.erase i) Z + ∑ a ∈ G.S.erase i, G.φ (Z a))) *
    ∏ a ∈ G.S.erase i, G.q a (Z a)

omit [Fintype ι] in
theorem wt_update {G : Data d ι} {M : ℝ} (hG : G.Ok M) {i : ι} (hi : i ∈ G.S)
    (Z : ι → Torus d) (u : Torus d) :
    wt G (Function.update Z i u) = Usite G i Z u * Rsite G i Z := by
  have e1 : ∑ b ∈ G.S.erase i, G.v (Function.update Z i u i - Function.update Z i u b) =
      ∑ b ∈ G.S.erase i, G.v (u - Z b) :=
    Finset.sum_congr rfl fun b hb => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
  have e2 : peS G.v (G.S.erase i) (Function.update Z i u) = peS G.v (G.S.erase i) Z :=
    peS_update_of_notMem (Finset.notMem_erase i G.S) Z u
  have e3 : ∑ a ∈ G.S.erase i, G.φ (Function.update Z i u a) = ∑ a ∈ G.S.erase i, G.φ (Z a) :=
    Finset.sum_congr rfl fun a ha => by simp [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
  have e4 : ∏ a ∈ G.S.erase i, G.q a (Function.update Z i u a) = ∏ a ∈ G.S.erase i, G.q a (Z a) :=
    Finset.prod_congr rfl fun a ha => by simp [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
  unfold wt Usite Rsite psi
  rw [peS_erase hG.ve hi, ← Finset.add_sum_erase G.S (fun a => G.φ (Function.update Z i u a)) hi,
    ← Finset.mul_prod_erase G.S (fun a => G.q a (Function.update Z i u a)) hi, e1, e2, e3, e4]
  simp only [Function.update_self]
  have : Real.exp (-((∑ b ∈ G.S.erase i, G.v (u - Z b) + peS G.v (G.S.erase i) Z) +
      (G.φ u + ∑ a ∈ G.S.erase i, G.φ (Z a)))) =
      Real.exp (-(G.φ u + ∑ b ∈ G.S.erase i, G.v (u - Z b))) *
        Real.exp (-(peS G.v (G.S.erase i) Z + ∑ a ∈ G.S.erase i, G.φ (Z a))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]; ring

omit [Fintype ι] in
theorem Usite_update_self (G : Data d ι) (i : ι) (Z : ι → Torus d) (w u : Torus d) :
    Usite G i (Function.update Z i w) u = Usite G i Z u := by
  have : ∑ b ∈ G.S.erase i, G.v (u - Function.update Z i w b) = ∑ b ∈ G.S.erase i, G.v (u - Z b) :=
    Finset.sum_congr rfl fun b hb => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
  simp only [Usite, psi, this]

omit [Fintype ι] in
theorem Rsite_update_self (G : Data d ι) (i : ι) (Z : ι → Torus d) (w : Torus d) :
    Rsite G i (Function.update Z i w) = Rsite G i Z := by
  have e3 : ∑ a ∈ G.S.erase i, G.φ (Function.update Z i w a) = ∑ a ∈ G.S.erase i, G.φ (Z a) :=
    Finset.sum_congr rfl fun a ha => by simp [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
  have e4 : ∏ a ∈ G.S.erase i, G.q a (Function.update Z i w a) = ∏ a ∈ G.S.erase i, G.q a (Z a) :=
    Finset.prod_congr rfl fun a ha => by simp [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
  simp only [Rsite, peS_update_of_notMem (Finset.notMem_erase i G.S) Z w, e3, e4]

omit [Fintype ι] in
theorem psi_nonneg {G : Data d ι} {M : ℝ} (hG : G.Ok M) (i : ι) (Z : ι → Torus d) (u : Torus d) :
    0 ≤ psi G i Z u := add_nonneg (hG.φ0 u) (Finset.sum_nonneg fun _ _ => hG.v0 _)

omit [Fintype ι] in
theorem measurable_psi {G : Data d ι} {M : ℝ} (hG : G.Ok M) (i : ι) :
    Measurable (fun p : (ι → Torus d) × Torus d => psi G i p.1 p.2) := by
  unfold psi
  refine (hG.φm.comp measurable_snd).add (Finset.measurable_sum _ fun b _ => ?_)
  exact hG.vm.comp (measurable_snd.sub ((measurable_pi_apply b).comp measurable_fst))

omit [Fintype ι] in
theorem Usite_nonneg {G : Data d ι} {M : ℝ} (hG : G.Ok M) (i : ι) (Z : ι → Torus d) (u : Torus d) :
    0 ≤ Usite G i Z u := mul_nonneg (hG.q0 i u) (Real.exp_nonneg _)

omit [Fintype ι] in
theorem Usite_le_q {G : Data d ι} {M : ℝ} (hG : G.Ok M) (i : ι) (Z : ι → Torus d) (u : Torus d) :
    Usite G i Z u ≤ G.q i u := by
  unfold Usite
  refine mul_le_of_le_one_right (hG.q0 i u) ?_
  rw [Real.exp_le_one_iff, neg_nonpos]
  exact psi_nonneg hG i Z u

omit [Fintype ι] in
theorem Usite_le {G : Data d ι} {M : ℝ} (hG : G.Ok M) (i : ι) (Z : ι → Torus d) (u : Torus d) :
    Usite G i Z u ≤ M := (Usite_le_q hG i Z u).trans (hG.qM i u)

omit [Fintype ι] in
theorem measurable_Usite_uncurry {G : Data d ι} {M : ℝ} (hG : G.Ok M) (i : ι) :
    Measurable (fun p : (ι → Torus d) × Torus d => Usite G i p.1 p.2) := by
  unfold Usite
  exact (((hG.qm i).comp measurable_snd)).mul (Real.measurable_exp.comp (measurable_psi hG i).neg)

omit [Fintype ι] in
theorem measurable_Usite {G : Data d ι} {M : ℝ} (hG : G.Ok M) (i : ι) (Z : ι → Torus d) :
    Measurable (Usite G i Z) :=
  (measurable_Usite_uncurry hG i).comp (measurable_const.prodMk measurable_id)

omit [Fintype ι] in
theorem integrable_Usite {G : Data d ι} {M : ℝ} (hG : G.Ok M) (i : ι) (Z : ι → Torus d) :
    Integrable (Usite G i Z) (torusHaar d) :=
  integrable_of_bdd (measurable_Usite hG i Z) M fun u => by
    rw [abs_of_nonneg (Usite_nonneg hG i Z u)]; exact Usite_le hG i Z u

def Nsite (G : Data d ι) (i : ι) (Z : ι → Torus d) : ℝ := ∫ u, Usite G i Z u ∂torusHaar d

omit [Fintype ι] in
theorem Nsite_update_self (G : Data d ι) (i : ι) (Z : ι → Torus d) (w : Torus d) :
    Nsite G i (Function.update Z i w) = Nsite G i Z := by
  unfold Nsite; simp only [Usite_update_self]

omit [Fintype ι] [DecidableEq ι] in
theorem a₁_nonneg {G : Data d ι} {M : ℝ} (hG : G.Ok M) : 0 ≤ a₁ G.v :=
  integral_nonneg hG.v0

omit [Fintype ι] in
theorem integral_psi {G : Data d ι} {M : ℝ} (hG : G.Ok M) (i : ι) (Z : ι → Torus d) :
    ∫ u, psi G i Z u ∂torusHaar d = (∫ u, G.φ u ∂torusHaar d) + (G.S.erase i).card * a₁ G.v := by
  unfold psi
  have hint : ∀ b ∈ G.S.erase i, Integrable (fun u => G.v (u - Z b)) (torusHaar d) :=
    fun b _ => hG.vi.comp_sub_right (Z b)
  rw [integral_add hG.φi (integrable_finsetSum _ hint), integral_finsetSum _ hint]
  congr 1
  rw [Finset.sum_congr rfl fun b _ => integral_sub_right_eq_self G.v (Z b)]
  simp [a₁]

omit [Fintype ι] in
theorem integrable_psi {G : Data d ι} {M : ℝ} (hG : G.Ok M) (i : ι) (Z : ι → Torus d) :
    Integrable (psi G i Z) (torusHaar d) := by
  unfold psi
  exact hG.φi.add (integrable_finsetSum _ fun b _ => hG.vi.comp_sub_right (Z b))

omit [Fintype ι] in
theorem one_sub_Nsite_le {G : Data d ι} {M b : ℝ} (hG : G.Good M b) {i : ι} (_hi : i ∈ G.S)
    (Z : ι → Torus d) : 1 - Nsite G i Z ≤ M * b := by
  have hM0 : 0 ≤ M := (hG.q0 i 0).trans (hG.qM i 0)
  have hqi : Integrable (G.q i) (torusHaar d) :=
    integrable_of_bdd (hG.qm i) M fun u => by rw [abs_of_nonneg (hG.q0 i u)]; exact hG.qM i u
  have h1 : 1 - Nsite G i Z = ∫ u, (G.q i u - Usite G i Z u) ∂torusHaar d := by
    rw [integral_sub hqi (integrable_Usite hG.toOk i Z), hG.q1 i]; rfl
  rw [h1]
  have hpsi : ∫ u, psi G i Z u ∂torusHaar d ≤ b := by
    rw [integral_psi hG.toOk i Z]
    have : ((G.S.erase i).card : ℝ) ≤ G.S.card := by exact_mod_cast Finset.card_erase_le
    have := mul_le_mul_of_nonneg_right this (a₁_nonneg hG.toOk)
    have hb := hG.bud; unfold Bud at hb
    linarith
  calc ∫ u, (G.q i u - Usite G i Z u) ∂torusHaar d ≤ ∫ u, M * psi G i Z u ∂torusHaar d := by
        refine integral_mono (hqi.sub (integrable_Usite hG.toOk i Z))
          ((integrable_psi hG.toOk i Z).const_mul M) fun u => ?_
        have hp := psi_nonneg hG.toOk i Z u
        have h2 : 1 - Real.exp (-psi G i Z u) ≤ psi G i Z u := by
          have := Real.add_one_le_exp (-psi G i Z u); linarith
        have h3 : G.q i u - Usite G i Z u = G.q i u * (1 - Real.exp (-psi G i Z u)) := by
          unfold Usite; ring
        rw [h3]
        calc G.q i u * (1 - Real.exp (-psi G i Z u)) ≤ G.q i u * psi G i Z u :=
              mul_le_mul_of_nonneg_left h2 (hG.q0 i u)
          _ ≤ M * psi G i Z u := mul_le_mul_of_nonneg_right (hG.qM i u) hp
    _ = M * ∫ u, psi G i Z u ∂torusHaar d := integral_const_mul _ _
    _ ≤ M * b := mul_le_mul_of_nonneg_left hpsi hM0

omit [Fintype ι] in
theorem Nsite_ge {G : Data d ι} {M b : ℝ} (hG : G.Good M b) {i : ι} (hi : i ∈ G.S)
    (Z : ι → Torus d) : 1 / 2 ≤ Nsite G i Z := by
  have := one_sub_Nsite_le hG hi Z
  have := hG.Mb
  linarith

omit [Fintype ι] in
theorem Nsite_pos {G : Data d ι} {M b : ℝ} (hG : G.Good M b) {i : ι} (hi : i ∈ G.S)
    (Z : ι → Torus d) : 0 < Nsite G i Z :=
  lt_of_lt_of_le (by norm_num) (Nsite_ge hG hi Z)

/-- the one-site conditional density -/
def pd (G : Data d ι) (i : ι) (Z : ι → Torus d) (u : Torus d) : ℝ :=
  Usite G i Z u / Nsite G i Z

omit [Fintype ι] in
theorem pd_nonneg {G : Data d ι} {M b : ℝ} (hG : G.Good M b) {i : ι} (hi : i ∈ G.S)
    (Z : ι → Torus d) (u : Torus d) : 0 ≤ pd G i Z u :=
  div_nonneg (Usite_nonneg hG.toOk i Z u) (Nsite_pos hG hi Z).le

omit [Fintype ι] in
theorem pd_le {G : Data d ι} {M b : ℝ} (hG : G.Good M b) {i : ι} (hi : i ∈ G.S)
    (Z : ι → Torus d) (u : Torus d) : pd G i Z u ≤ 2 * M := by
  unfold pd
  have hN := Nsite_ge hG hi Z
  have hU := Usite_le hG.toOk i Z u
  have hU0 := Usite_nonneg hG.toOk i Z u
  rw [div_le_iff₀ (Nsite_pos hG hi Z)]
  nlinarith

omit [Fintype ι] in
theorem measurable_pd {G : Data d ι} {M : ℝ} (hG : G.Ok M) (i : ι) (Z : ι → Torus d) :
    Measurable (pd G i Z) := (measurable_Usite hG i Z).div_const _

omit [Fintype ι] in
theorem integral_pd {G : Data d ι} {M b : ℝ} (hG : G.Good M b) {i : ι} (hi : i ∈ G.S)
    (Z : ι → Torus d) : ∫ u, pd G i Z u ∂torusHaar d = 1 := by
  unfold pd
  rw [integral_div]
  exact div_self (Nsite_pos hG hi Z).ne'

omit [Fintype ι] in
theorem integrable_pd {G : Data d ι} {M b : ℝ} (hG : G.Good M b) {i : ι} (hi : i ∈ G.S)
    (Z : ι → Torus d) : Integrable (pd G i Z) (torusHaar d) :=
  integrable_of_bdd (measurable_pd hG.toOk i Z) (2 * M) fun u => by
    rw [abs_of_nonneg (pd_nonneg hG hi Z u)]; exact pd_le hG hi Z u

/-- heat-bath average at site `i` -/
def Esite (G : Data d ι) (i : ι) (H : (ι → Torus d) → ℝ) (Z : ι → Torus d) : ℝ :=
  ∫ u, H (Function.update Z i u) * pd G i Z u ∂torusHaar d

omit [Fintype ι] in
theorem Esite_update_self (G : Data d ι) (i : ι) (H : (ι → Torus d) → ℝ) (Z : ι → Torus d)
    (w : Torus d) : Esite G i H (Function.update Z i w) = Esite G i H Z := by
  unfold Esite pd
  simp only [Function.update_idem, Usite_update_self, Nsite_update_self]

omit [Fintype ι] in
theorem Esite_eq {G : Data d ι} (i : ι) (H : (ι → Torus d) → ℝ) (Z : ι → Torus d) :
    Esite G i H Z = (∫ u, H (Function.update Z i u) * Usite G i Z u ∂torusHaar d) / Nsite G i Z := by
  unfold Esite pd
  rw [← integral_div]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => by simp [mul_div_assoc])

omit [Fintype ι] in
theorem measurable_update_uncurry (i : ι) :
    Measurable (fun p : (ι → Torus d) × Torus d => Function.update p.1 i p.2) := by
  refine measurable_pi_iff.mpr fun a => ?_
  by_cases h : a = i
  · subst h; simpa using measurable_snd
  · have : Measurable (fun p : (ι → Torus d) × Torus d => p.1 a) :=
      (measurable_pi_apply a).comp measurable_fst
    simpa [Function.update_of_ne h] using this

omit [Fintype ι] in
theorem abs_Esite_le {G : Data d ι} {M b : ℝ} (hG : G.Good M b) {i : ι} (hi : i ∈ G.S)
    {H : (ι → Torus d) → ℝ} (hH : Measurable H) {B : ℝ} (hB : ∀ Z, |H Z| ≤ B) (Z : ι → Torus d) :
    |Esite G i H Z| ≤ B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hm : Measurable fun u => H (Function.update Z i u) :=
    hH.comp ((measurable_update_uncurry i).comp (measurable_const.prodMk measurable_id))
  have hint : Integrable (fun u => H (Function.update Z i u) * pd G i Z u) (torusHaar d) := by
    refine integrable_of_bdd (hm.mul (measurable_pd hG.toOk i Z)) (B * (2 * M)) fun u => ?_
    rw [abs_mul, abs_of_nonneg (pd_nonneg hG hi Z u)]
    exact mul_le_mul (hB _) (pd_le hG hi Z u) (pd_nonneg hG hi Z u) hB0
  unfold Esite
  calc |∫ u, H (Function.update Z i u) * pd G i Z u ∂torusHaar d|
      ≤ ∫ u, |H (Function.update Z i u) * pd G i Z u| ∂torusHaar d := abs_integral_le_integral_abs
    _ ≤ ∫ u, B * pd G i Z u ∂torusHaar d := by
        refine integral_mono hint.abs ((integrable_pd hG hi Z).const_mul B) fun u => ?_
        rw [abs_mul, abs_of_nonneg (pd_nonneg hG hi Z u)]
        exact mul_le_mul_of_nonneg_right (hB _) (pd_nonneg hG hi Z u)
    _ = B := by rw [integral_const_mul, integral_pd hG hi Z, mul_one]

omit [Fintype ι] in
theorem measurable_Esite {G : Data d ι} {M : ℝ} (hG : G.Ok M) (i : ι)
    {H : (ι → Torus d) → ℝ} (hH : Measurable H) : Measurable (Esite G i H) := by
  have h1 : Measurable (fun p : (ι → Torus d) × Torus d => H (Function.update p.1 i p.2) *
      Usite G i p.1 p.2) :=
    (hH.comp (measurable_update_uncurry i)).mul (measurable_Usite_uncurry hG i)
  have h2 : Measurable (fun Z => ∫ u, H (Function.update Z i u) * Usite G i Z u ∂torusHaar d) :=
    h1.stronglyMeasurable.integral_prod_right'.measurable
  have : Esite G i H = fun Z => (∫ u, H (Function.update Z i u) * Usite G i Z u ∂torusHaar d) /
      Nsite G i Z := funext fun Z => Esite_eq i H Z
  rw [this]
  refine h2.div ?_
  have : Nsite G i = fun Z => ∫ u, Usite G i Z u ∂torusHaar d := rfl
  rw [this]
  exact (measurable_Usite_uncurry hG i).stronglyMeasurable.integral_prod_right'.measurable

/-- `Qm`-invariance of the heat-bath average -/
theorem integral_Esite {G : Data d ι} {M b : ℝ} (hG : G.Good M b) {i : ι} (hi : i ∈ G.S)
    {H : (ι → Torus d) → ℝ} (hH : Measurable H) {B : ℝ} (hB : ∀ Z, |H Z| ≤ B) :
    ∫ Z, Esite G i H Z ∂(Qm G) = ∫ Z, H Z ∂(Qm G) := by
  have hwt := integrable_wt hG.toOk
  have hmw := measurable_wt hG.toOk
  have hE := measurable_Esite hG.toOk i hH
  have hEB : ∀ Z, |Esite G i H Z| ≤ B := abs_Esite_le hG hi hH hB
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hbdd : ∀ {K : (ι → Torus d) → ℝ}, Measurable K → (∀ Z, |K Z| ≤ B) →
      Integrable (fun Z => wt G Z * K Z) (μι d ι) := fun {K} hK hKB => by
    refine hwt.mul_bdd hK.aestronglyMeasurable (c := B) (Filter.Eventually.of_forall fun Z => ?_)
    simpa [Real.norm_eq_abs] using hKB Z
  have hLHS : ∫ Z, wt G Z * H Z ∂(μι d ι) =
      ∫ Z, Rsite G i Z * (Nsite G i Z * Esite G i H Z) ∂(μι d ι) := by
    rw [integral_eq_integral_update (torusHaar d) i _ (hbdd hH hB)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
    dsimp only
    have hN := (Nsite_pos hG hi Z).ne'
    have : Nsite G i Z * Esite G i H Z = ∫ u, H (Function.update Z i u) * Usite G i Z u ∂torusHaar d := by
      rw [Esite_eq, mul_div_cancel₀ _ hN]
    rw [this, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [wt_update hG.toOk hi]; ring
  have hRHS : ∫ Z, wt G Z * Esite G i H Z ∂(μι d ι) =
      ∫ Z, Rsite G i Z * (Nsite G i Z * Esite G i H Z) ∂(μι d ι) := by
    rw [integral_eq_integral_update (torusHaar d) i _ (hbdd hE hEB)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
    dsimp only
    simp only [wt_update hG.toOk hi, Esite_update_self]
    have : ∀ u, Usite G i Z u * Rsite G i Z * Esite G i H Z =
        (Rsite G i Z * Esite G i H Z) * Usite G i Z u := fun u => by ring
    simp only [this]
    rw [integral_const_mul]
    unfold Nsite; ring
  rw [integral_Qm hG.toOk, integral_Qm hG.toOk, hRHS, hLHS]

end

end UniformLSI.Lib.SmallStrength
