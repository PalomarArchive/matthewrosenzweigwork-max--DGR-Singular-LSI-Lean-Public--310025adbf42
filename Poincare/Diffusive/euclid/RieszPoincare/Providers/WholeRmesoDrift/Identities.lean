import RieszPoincare.Providers.WholeRmesoDrift.Fields

set_option autoImplicit false

/-!
# `FieldIdentitiesStep`: `∫_v D_v²U` and `∫_v D_v div D_v` in closed form (source L3014–L3027)

For the local family `locField ξ j c = envField n ξ (profH j c)` (definitionally), off collisions
or at zero coupling:
`∫_v D_v²U = ∑_i a(χΔV + h∇h·∇V)(x_i) + (coupling/(Ns)) ∑_{i<l} pairLoc(x_i, x_l)`,
`∫_v D_v div D_v = ∑_i a hΔh(x_i)`.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RieszPoincare.Providers.WholeRmesoDrift

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP RieszPoincare.Providers.WholeRmeso RieszPoincare.WholeTail.Kraichnan

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

lemma locField_eq (ξ : ℝ) (j : ℕ) (c k : E n) (m : Fin (n + 1)) (b : Bool) :
    locField ξ j c k m b = envField n ξ (profH j c) k m b := rfl

lemma contDiff_two_profH (j : ℕ) (c : E n) : ContDiff ℝ 2 (profH j c) :=
  (contDiff_profH j c).of_le (by norm_cast)

/-- Per pair: `FInt` and the value `pairLoc` of the summed second derivative of `pairFn`. -/
lemma famSum_pairFn (hn : 1 ≤ n) {ξ lam : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (hlam : 0 < lam)
    (j : ℕ) (c : E n) {s : ℝ} (i l : Fin N) {X : ParticleConfig (n + 1) N}
    (hX : X ∉ CollisionSet (n + 1) N) :
    FInt n lam (fun k m b => dD (dD (pairFn s i l) (commonField (envField n ξ (profH j c) k m b)))
        (commonField (envField n ξ (profH j c) k m b)) X) ∧
    famSum lam (fun k m b => dD (dD (pairFn s i l) (commonField (envField n ξ (profH j c) k m b)))
        (commonField (envField n ξ (profH j c) k m b)) X) =
      if i < l then pairLoc n ξ s lam j c (ParticlePosition X i) (ParticlePosition X l) else 0 := by
  have hh := contDiff_two_profH (n := n) j c
  have hdiff : ∀ k m b, Differentiable ℝ (envField n ξ (profH j c) k m b) := fun k m b =>
    (contDiff_envField hh k m b).differentiable two_ne_zero
  by_cases hil : i < l
  · simp only [hil, if_true]
    have hz : ParticlePosition X i - ParticlePosition X l ≠ 0 := fun h0 =>
      hX ⟨i, l, hil, sub_eq_zero.mp h0⟩
    have hG := contDiffAt_rpow_norm (s := s) hz
    have e := fun k m b => dD_dD_pairFn (s := s) (hdiff k m b) hil hX
    obtain ⟨hI, hV⟩ := famSum_config_pair hn hξ0 hξ2 hlam hh (profH_pos j c) i l hG (X := X)
    refine ⟨hI.congr fun k m b => (e k m b).symm, ?_⟩
    rw [famSum_congr e, hV]
    unfold pairLoc
    rw [← sum_hess_incrL_eq hn hξ0 hξ2]
    rfl
  · simp only [hil, if_false]
    have h0 : ∀ k m b, dD (dD (pairFn (n := n) s i l)
        (commonField (envField n ξ (profH j c) k m b)))
        (commonField (envField n ξ (profH j c) k m b)) X = 0 := by
      intro k m b
      have : pairFn (n := n) (N := N) s i l = fun _ => 0 := by funext Y; simp [pairFn, hil]
      have h00 : dD (fun _ : ParticleConfig (n + 1) N => (0 : ℝ))
          (commonField (envField n ξ (profH j c) k m b)) = fun _ => 0 := by
        funext Z; simp [dD]
      rw [this, h00]; simp [dD]
    refine ⟨?_, ?_⟩
    · unfold FInt; simp [h0]
    · rw [famSum_def]; simp [h0]

lemma gibbsEnergy_zero (V : OneParticle (n + 1) → ℝ) (s : ℝ) :
    gibbsEnergy (n + 1) N V s 0 = fun X => ∑ i, V (ParticlePosition X i) := by
  funext X; simp [gibbsEnergy, PairInteraction]

theorem fieldIdentitiesStep : FieldIdentitiesStep := by
  intro n N hn ξ hξ0 hξ2 lam hlam j c V hV s coupling hs X hX
  have hh := contDiff_two_profH (n := n) j c
  have hpos := profH_pos (d := n + 1) j c
  refine ⟨?_, ?_⟩
  · simp only [locField_eq]
    rcases hX with h0 | hX
    · subst h0
      rw [gibbsEnergy_zero]
      rw [(famSum_config_well hξ0 hlam hh hpos hV X).2]
      simp
    · have hY : ∀ k m b, Differentiable ℝ (commonField (N := N) (envField n ξ (profH j c) k m b)) :=
        fun k m b => (contDiff_commonField ((contDiff_envField hh k m b).of_le
          one_le_two)).differentiable one_ne_zero
      have e := fun k m b => dD_dD_energy (N := N) hV hs.ne' coupling (hY k m b) hX
      obtain ⟨iW, vW⟩ := famSum_config_well hξ0 hlam hh hpos hV X (N := N)
      have iP : ∀ i l, FInt n lam (fun k m b => dD (dD (pairFn s i l)
          (commonField (envField n ξ (profH j c) k m b)))
          (commonField (envField n ξ (profH j c) k m b)) X) :=
        fun i l => (famSum_pairFn hn hξ0 hξ2 hlam j c i l hX).1
      have iPP : FInt n lam (fun k m b => ∑ i, ∑ l, dD (dD (pairFn s i l)
          (commonField (envField n ξ (profH j c) k m b)))
          (commonField (envField n ξ (profH j c) k m b)) X) :=
        FInt.finsetSum _ fun i _ => FInt.finsetSum _ fun l _ => iP i l
      rw [famSum_congr e, famSum_add iW (iPP.const_mul _), ← famSum_const_mul,
        famSum_finsetSum _ fun i _ => FInt.finsetSum _ fun l _ => iP i l]
      simp_rw [famSum_finsetSum _ fun l _ => iP _ l,
        fun i l => (famSum_pairFn (s := s) hn hξ0 hξ2 hlam j c (N := N) i l hX).2]
      rw [vW]
  · simp only [locField_eq]
    exact famSum_config_div hξ0 hlam hh hpos X

end RieszPoincare.Providers.WholeRmesoDrift
