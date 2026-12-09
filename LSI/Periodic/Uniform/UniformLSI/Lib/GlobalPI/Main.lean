module

public import Mathlib
public import UniformLSI.Lib.GlobalPI.Smooth
public import UniformLSI.Lib.GlobalPI.KernelLap

/-!
# The Poincaré half of the uniform labeled inequalities

`gibbsLaw_pi` applies `global_pi` to the frozen Gibbs law at the shifted kernel
`G = g_{d,s}(·, 0) + c`, where `c` is the uniform lower bound of the kernels: `G ≥ 0` is even,
integrable, Fourier positive and satisfies `ΔG ≤ M` (`0 ≤ s ≤ d - 2`); the heat-smoothed `G`
is the shifted kernel at heat time `ε`, and the shift does not change the law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.GlobalPI

open UniformLSI UniformLSI.Lib.CondPI UniformLSI.Lib.ReplGap UniformLSI.Lib.Kernel

/-- The PI half of `uniform_labeled_inequalities` (same `CP` quantifier shape). -/
theorem gibbsLaw_pi (d : ℕ) (hd : 2 ≤ d) (s a B qlo qhi : ℝ)
    (hs : 0 ≤ s) (hsd : s ≤ (d : ℝ) - 2) (ha : 0 < a) (hqlo : 0 < qlo) :
    ∃ CP : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, ∀ hβ : 0 ≤ β, β ≤ B → ∀ ε : ℝ≥0,
      ∀ q : Fin N → Torus d → ℝ, ∀ hqm : (∀ i, Measurable (q i)),
        ∀ hqb : (∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi),
        ∀ hq1 : (∀ i, ∫ x, q i x ∂torusHaar d = 1),
        let P := gibbsLaw s a hd hs (hsd.trans_lt (sub_lt_self (d : ℝ) two_pos)) ha ε β hβ q
          hqm (fun i => (hqb i).mono fun _ hx => hqlo.le.trans hx.1) hq1
        ∃ _ : IsProbabilityMeasure P,
        ∀ (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P),
          (f, v) ∈ gradientGraphClosure P →
          variance (fun X => f X) P ≤ CP * ‖v‖ ^ 2 := by
  have hsd' : s < d := hsd.trans_lt (sub_lt_self (d : ℝ) two_pos)
  obtain ⟨c, hc0, hc⟩ := exists_kernel_lower d s a hd hs hsd' ha
  set G : Torus d → ℝ := fun z => kernel d s a hd hs hsd' ha 0 z + c with hG
  have hGm : Measurable G := (measurable_kernel d s a hd hs hsd' ha 0).add_const c
  have hG0 : ∀ x, 0 ≤ G x := fun x => by
    have := hc 0 x
    simp only [hG]
    linarith
  have hGe : ∀ x, G (-x) = G x := fun x => by simp only [hG, kernel_neg]
  have hGi : Integrable G (torusHaar d) :=
    (integrable_kernel d s a hd hs hsd' ha 0).add (integrable_const c)
  have hGF : FourierNonneg G := fourierNonneg_kernel_add_const d s a hd hs hsd' ha hc0
  obtain ⟨MG, hMG⟩ := kernel_lap_le d s a hd hs hsd ha c
  obtain ⟨CP, -, hCP⟩ := global_pi hGm hG0 hGe hGi hGF MG hMG B qlo qhi hqlo
  refine ⟨CP, fun N hN β hβ hβB ε q hqm hqb hq1 => ?_⟩
  have hlaw : gibbsLaw s a hd hs hsd' ha ε β hβ q hqm
      (fun i => (hqb i).mono fun _ hx => hqlo.le.trans hx.1) hq1 =
        repLaw (heatSmooth G ε) β q := by
    rw [gibbsLaw_eq_repLaw, ← repLaw_add_const (kernel d s a hd hs hsd' ha ε) c β q]
    congr 1
    funext x
    exact kernel_add_const_eq_heatSmooth d s a hd hs hsd' ha c ε x
  have h := hCP N hN β hβ hβB ε q hqm hqb hq1
  rw [hlaw]
  exact h

end UniformLSI.Lib.GlobalPI
