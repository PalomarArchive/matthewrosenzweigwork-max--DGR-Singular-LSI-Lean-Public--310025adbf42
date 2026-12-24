module

public import Mathlib
public import UniformLSI.Lib.SmallStrength.PairKernel
public import UniformLSI.Lib.Core.PairMeasure

/-!
# The pair density bound `ρ(u,u') ≤ (1 + A a₁) ρ₁(u) ρ₂(u')`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace UniformLSI.Lib.SmallStrength

open UniformLSI

noncomputable section

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the constant in the pair bound -/
def Aconst (M b : ℝ) : ℝ := 16 * (16 * M * (1 + 4 * M) * b + 8 * M)

theorem integral_rho {G : Data d ι} {M b : ℝ} (hG : G.Good M b) {i j : ι} (hi : i ∈ G.S)
    (hj : j ∈ G.S) (hij : i ≠ j) :
    ∫ p, rho G i j p ∂((torusHaar d).prod (torusHaar d)) = 1 := by
  have := Qm_isProb hG.toOk
  have h := integral_pair hG hi hj hij (Hp := fun _ => (1 : ℝ)) measurable_const (B := 1)
    (fun _ => by simp)
  simpa using h.symm

theorem ratio_le {ε w κ : ℝ} (hε : 0 ≤ ε) (hεw : ε ≤ w) (hw : w ≤ 1 / 2) (hκ : 1 - w ≤ κ) :
    (1 + ε) ^ 2 / κ ^ 2 ≤ 1 + 16 * w := by
  have hw0 : 0 ≤ w := hε.trans hεw
  have hκ0 : 0 < κ := by linarith
  rw [div_le_iff₀ (by positivity)]
  have h1 : (1 + ε) ^ 2 ≤ (1 + w) ^ 2 := by nlinarith
  have h2 : (1 - w) ^ 2 ≤ κ ^ 2 := by nlinarith
  have h3 : (1 + w) ^ 2 ≤ (1 + 16 * w) * (1 - w) ^ 2 := by
    nlinarith [mul_nonneg hw0 (mul_nonneg (show 0 ≤ 1 - 2 * w by linarith)
      (show 0 ≤ 3 - 2 * w by linarith))]
  calc (1 + ε) ^ 2 ≤ (1 + 16 * w) * (1 - w) ^ 2 := h1.trans h3
    _ ≤ (1 + 16 * w) * κ ^ 2 := mul_le_mul_of_nonneg_left h2 (by linarith)

omit [Fintype ι] [DecidableEq ι] in
theorem aH_le_b {G : Data d ι} {M b D : ℝ} (hC : Cx G M b D) {i : ι} (hi : i ∈ G.S) :
    aH G.v ≤ b := by
  have h1 := card_mul_aH_le hC
  have h2 : (1 : ℝ) ≤ G.S.card := by exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
  have h3 := aH_nonneg hC.good.toOk.vok
  nlinarith

theorem rho_ratio {G : Data d ι} {M b D : ℝ} (hC : Cx G M b D) (hS : Sm M D b) {i j : ι}
    (hi : i ∈ G.S) (hj : j ∈ G.S) (hij : i ≠ j) :
    ∀ᵐ p ∂((torusHaar d).prod (torusHaar d)),
      rho G i j p ≤ (1 + Aconst M b * a₁ G.v) *
        ((∫ z, rho G i j (p.1, z) ∂torusHaar d) * ∫ x, rho G i j (x, p.2) ∂torusHaar d) := by
  have hG := hC.good
  have hok := hG.toOk
  have hv := hok.vok
  have hD := hC.hD
  have hM0 := hS.hM0
  have hb0 := hS.hb0
  have hn := Qm_isProb hok
  have he : ∀ u, 1 / 2 ≤ ee G i j u := fun u => ee_ge hC hM0 hS.hMb u
  have hepos : ∀ u, 0 < ee G i j u := fun u => by linarith [he u]
  set m := torusHaar d with hm
  set t : ℝ := 16 * M * D * b with ht
  set E : ℝ := 16 * M * (1 + 4 * M) * b with hE
  have hD0 : 0 ≤ D := by linarith
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := hS.ht
  have hE0 : 0 ≤ E := by positivity
  have ha0 := aH_nonneg hv
  have haH : aH G.v ≤ b := aH_le_b hC hi
  have ha1 : aH G.v ≤ a₁ G.v := aH_le_a₁ hv
  have hw : (E + 8 * M) * aH G.v ≤ 1 / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left haH (by positivity)) ?_
    have := hS.hu
    simpa [hE] using this
  -- the one-site factors
  have hpw : ∀ c u, 0 ≤ pw G c u := fun c u => pw_nonneg hok c u
  have hφb : ∫ u, G.φ u ∂m ≤ b := by
    have hbud := hG.bud
    unfold Bud at hbud
    have := mul_nonneg (Nat.cast_nonneg G.S.card : (0 : ℝ) ≤ G.S.card) (a₁_nonneg hok)
    linarith
  have hpwi : ∀ c, Integrable (pw G c) m := fun c =>
    integrable_of_bdd (measurable_pw hok c) M fun u => by
      rw [abs_of_nonneg (hpw c u)]; exact pw_le hok c u
  have hint_pw : ∀ c : ι, 3 / 4 ≤ ∫ u, pw G c u ∂m := by
    intro c
    have hqi : Integrable (G.q c) m :=
      integrable_of_bdd (hok.qm c) M fun u => by rw [abs_of_nonneg (hok.q0 c u)]; exact hok.qM c u
    have h1 : ∫ u, (G.q c u - M * G.φ u) ∂m ≤ ∫ u, pw G c u ∂m := by
      refine integral_mono (hqi.sub (hok.φi.const_mul M)) (hpwi c) fun u => ?_
      unfold pw
      have e := Real.add_one_le_exp (-G.φ u)
      have h0 := hok.q0 c u
      have hq := hok.qM c u
      have hφ := hok.φ0 u
      nlinarith [mul_le_mul_of_nonneg_left e h0, mul_le_mul_of_nonneg_right hq hφ]
    rw [integral_sub hqi (hok.φi.const_mul M), integral_const_mul, hok.q1 c] at h1
    nlinarith [hS.hMb, mul_le_mul_of_nonneg_left hφb hM0]
  have hBgen : ∀ c : ι, Integrable (fun u => pw G c u * ee G i j u) m ∧
      3 / 8 ≤ ∫ u, pw G c u * ee G i j u ∂m := by
    intro c
    have hBi : Integrable (fun u => pw G c u * ee G i j u) m :=
      integrable_of_bdd ((measurable_pw hok c).mul (measurable_ee hok i j)) M fun u => by
        rw [abs_of_nonneg (mul_nonneg (hpw c u) (ee_nonneg G i j u))]
        calc pw G c u * ee G i j u ≤ M * 1 :=
              mul_le_mul (pw_le hok c u) (ee_le_one hok i j u) (ee_nonneg G i j u) hM0
          _ = M := mul_one M
    refine ⟨hBi, ?_⟩
    have : ∫ u, (1 / 2) * pw G c u ∂m ≤ ∫ u, pw G c u * ee G i j u ∂m :=
      integral_mono ((hpwi c).const_mul _) hBi fun u => by nlinarith [he u, hpw c u]
    rw [integral_const_mul] at this
    linarith [hint_pw c]
  have hB1m := measurable_B1 hok i j
  have hB2m := measurable_B2 hok i j
  have hB1i : Integrable (B1 G i j) m := (hBgen i).1
  have hB2i : Integrable (B2 G i j) m := (hBgen j).1
  have hβ1 : 3 / 8 ≤ ∫ u, B1 G i j u ∂m := (hBgen i).2
  have hβ2 : 3 / 8 ≤ ∫ u, B2 G i j u ∂m := (hBgen j).2
  have hB1le : ∀ u, B1 G i j u ≤ M := fun u =>
    (mul_le_mul (pw_le hok i u) (ee_le_one hok i j u) (ee_nonneg G i j u) hM0).trans_eq (mul_one M)
  have hB2le : ∀ u, B2 G i j u ≤ M := fun u =>
    (mul_le_mul (pw_le hok j u) (ee_le_one hok i j u) (ee_nonneg G i j u) hM0).trans_eq (mul_one M)
  -- the symmetric weight
  set HSf : Torus d × Torus d → ℝ := fun p => ((1 + t) / 2) * hs G.v D (p.1 - p.2) with hHSf
  have hHSm : Measurable HSf :=
    measurable_const.mul ((measurable_hs hv D).comp (measurable_fst.sub measurable_snd))
  have hhs_row : ∀ x : Torus d, ∫ z, hs G.v D (x - z) ∂m = aH G.v := fun x => by
    have : ∀ z, hs G.v D (x - z) = hs G.v D (z - x) := fun z => by
      have := hs_even hv D (z - x); rwa [neg_sub] at this
    simp only [this]
    exact integral_hs_sub hv hD hC.conv x
  have hHS1 : ∀ x, ∫ z, HSf (x, z) ∂m = ((1 + t) / 2) * aH G.v := fun x => by
    simp only [hHSf]; rw [integral_const_mul, hhs_row x]
  have hHS2 : ∀ z, ∫ x, HSf (x, z) ∂m = ((1 + t) / 2) * aH G.v := fun z => by
    simp only [hHSf]; rw [integral_const_mul, integral_hs_sub hv hD hC.conv z]
  have hU : ∀ᵐ p ∂(m.prod m), Kh G i j p ≤ 1 + E * aH G.v := by
    have hae : ∀ᵐ p ∂(m.prod m), hs G.v D (p.1 - p.2) = hFun G.v (p.1 - p.2) :=
      (UniformLSI.Lib.Core.measurePreserving_torus_sub (d := d)).quasiMeasurePreserving.ae
        (ae_hs_eq hv hD hC.conv)
    filter_upwards [hae] with p hp
    exact Kh_upper hC hS p hp
  have hLw : ∀ p, 1 - 2 * HSf p - E * aH G.v ≤ Kh G i j p := fun p => by
    have := Kh_lower hC hS (i := i) (j := j) p
    simp only [hHSf]; linarith
  have hεa : 0 ≤ E * aH G.v := mul_nonneg hE0 ha0
  have hκ : 0 < 1 - E * aH G.v - 2 * (4 * M) * (((1 + t) / 2) * aH G.v) := by
    have : 2 * (4 * M) * (((1 + t) / 2) * aH G.v) ≤ 8 * M * aH G.v := by
      nlinarith [mul_nonneg hM0 ha0]
    nlinarith
  have hpr := pair_ratio (m := m) (b₁ := B1 G i j) (b₂ := B2 G i j) hB1m hB2m
    (fun u => mul_nonneg (hpw i u) (ee_nonneg G i j u))
    (fun u => mul_nonneg (hpw j u) (ee_nonneg G i j u)) (L' := 4 * M) (by linarith)
    (β₁ := ∫ u, B1 G i j u ∂m) (β₂ := ∫ u, B2 G i j u ∂m) rfl rfl (by linarith) (by linarith)
    (fun u => by nlinarith [hB1le u]) (fun u => by nlinarith [hB2le u])
    (K := Kh G i j) (HS := HSf) (measurable_Kh hok i j) hHSm (Kh_nonneg i j)
    (Kmax := 4) (fun p => Kh_le_four hC hS p)
    (fun p => mul_nonneg (by linarith) (hs_nonneg hv D _)) (Hmax := 1)
    (fun p => by
      simp only [hHSf]
      calc (1 + t) / 2 * hs G.v D (p.1 - p.2) ≤ 1 * 1 :=
            mul_le_mul (by linarith) (hs_le_one hv hD _) (hs_nonneg hv D _) zero_le_one
        _ = 1 := one_mul 1)
    (a := ((1 + t) / 2) * aH G.v) (ε := E * aH G.v) hHS1 hHS2 hU hLw hεa hκ
  -- normalization
  set c₀ : ℝ := ZN (G2 G i j) / ZN G with hc₀
  have hc₀0 : 0 ≤ c₀ := div_nonneg (ZN_pos (hok.G2 i j)).le (ZN_pos hok).le
  set Tot : ℝ := ∫ q, Kh G i j q * (B1 G i j q.1 * B2 G i j q.2) ∂(m.prod m) with hTot
  have hnorm : c₀ * Tot = 1 := by
    have h1 := integral_rho hG hi hj hij
    rw [← h1]
    simp only [rho_eq hepos]
    exact (integral_const_mul _ _).symm
  have hrow : ∀ x : Torus d, ∫ z, rho G i j (x, z) ∂m =
      c₀ * (B1 G i j x * ∫ z, Kh G i j (x, z) * B2 G i j z ∂m) := fun x => by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [rho_eq hepos]; ring
  have hcol : ∀ z : Torus d, ∫ x, rho G i j (x, z) ∂m =
      c₀ * (B2 G i j z * ∫ x, Kh G i j (x, z) * B1 G i j x ∂m) := fun z => by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [rho_eq hepos]; ring
  have hκ' : (1 + E * aH G.v) ^ 2 / (1 - E * aH G.v - 2 * (4 * M) * (((1 + t) / 2) * aH G.v)) ^ 2 ≤
      1 + Aconst M b * a₁ G.v := by
    have h16 := ratio_le (ε := E * aH G.v) (w := (E + 8 * M) * aH G.v)
      (κ := 1 - E * aH G.v - 2 * (4 * M) * (((1 + t) / 2) * aH G.v)) hεa
      (by nlinarith [mul_nonneg hM0 ha0]) hw
      (by nlinarith [mul_nonneg hM0 ha0])
    refine h16.trans ?_
    have hA : 16 * ((E + 8 * M) * aH G.v) = Aconst M b * aH G.v := by
      unfold Aconst; simp only [hE]; ring
    rw [hA]
    have hA0 : 0 ≤ Aconst M b := by unfold Aconst; positivity
    nlinarith [mul_le_mul_of_nonneg_left ha1 hA0]
  filter_upwards [hpr] with p hp
  rw [hrow, hcol]
  have h2 : rho G i j p = c₀ ^ 2 * ((B1 G i j p.1 * B2 G i j p.2) * (Kh G i j p * Tot)) := by
    rw [rho_eq hepos]
    have : c₀ * (Kh G i j p * (B1 G i j p.1 * B2 G i j p.2)) =
        c₀ * (Kh G i j p * (B1 G i j p.1 * B2 G i j p.2)) * (c₀ * Tot) := by rw [hnorm, mul_one]
    rw [this]; ring
  rw [h2]
  have hq0 : 0 ≤ (c₀ * (B1 G i j p.1 * ∫ z, Kh G i j (p.1, z) * B2 G i j z ∂m)) *
      (c₀ * (B2 G i j p.2 * ∫ x, Kh G i j (x, p.2) * B1 G i j x ∂m)) := by
    rw [← hrow, ← hcol]
    exact mul_nonneg (integral_nonneg fun z => rho_nonneg hG i j _)
      (integral_nonneg fun x => rho_nonneg hG i j _)
  calc c₀ ^ 2 * ((B1 G i j p.1 * B2 G i j p.2) * (Kh G i j p * Tot))
      ≤ c₀ ^ 2 * (((1 + E * aH G.v) ^ 2 /
          (1 - E * aH G.v - 2 * (4 * M) * (((1 + t) / 2) * aH G.v)) ^ 2) *
        ((B1 G i j p.1 * ∫ z, Kh G i j (p.1, z) * B2 G i j z ∂m) *
          (B2 G i j p.2 * ∫ x, Kh G i j (x, p.2) * B1 G i j x ∂m))) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
    _ = ((1 + E * aH G.v) ^ 2 /
          (1 - E * aH G.v - 2 * (4 * M) * (((1 + t) / 2) * aH G.v)) ^ 2) *
        ((c₀ * (B1 G i j p.1 * ∫ z, Kh G i j (p.1, z) * B2 G i j z ∂m)) *
          (c₀ * (B2 G i j p.2 * ∫ x, Kh G i j (x, p.2) * B1 G i j x ∂m))) := by ring
    _ ≤ (1 + Aconst M b * a₁ G.v) * _ := mul_le_mul_of_nonneg_right hκ' hq0

end

end UniformLSI.Lib.SmallStrength
