import RieszPoincare.Providers.WholeMicroLevel.Geometry
import RieszPoincare.Providers.WholeMicroLevel.Split

set_option autoImplicit false

/-!
# Facts on one fibre of the mobile disintegration (`sec:Rlocal#micro-exclusion`, L3262–L3307)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart; helpers with distinct names).

For a mobile set `S` and an exterior `Y` outside the closed cube `J` (centre `c`, half-side
`ρ`), with the mobile labels `y ∈ J^S` (`boxSet`), `Z(y) = X^{S←y}`:
* `permitted_blkIns`: permitted data depend only on the mobile set and the exterior (L3264);
* `tileViol_blkIns_iff`: the violation of a tile contained in `J` is the violation event of the
  mobile labels alone (the event of `ViolationProbStep`);
* `blk_symm`: `y ↦ f(Z(y))` is symmetric when `f` is (L3304);
* `fibPhi_osc`: the total oscillation of the external and confining energy is at most
  `|S| (b B · one-label field oscillation + osc V)` (L3270–L3275, "total" clause).
-/

open MeasureTheory
open scoped ENNReal

namespace RieszPoincare.Providers.WholeMicroLevel

open RieszPoincare.Providers.WholeMicro RieszPoincare.Providers.WholeMain
  RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeRmeso
  RieszPoincare.Providers.EuclidMobile
open RieszPoincare.Providers.EuclidBulkCore (cfgOf)

variable {d N : ℕ}

lemma pp_blkIns_mem {S : Finset (Fin N)} (Y : Fin N → OneParticle d) (y : ParticleConfig d S.card)
    {k : Fin N} (hk : k ∈ S) :
    ParticlePosition (cfgOf (blkIns S Y y)) k = ParticlePosition y ((blkEquiv S).symm ⟨k, hk⟩) := by
  rw [particlePosition_cfgOf, blkIns_apply_mem Y y hk]

lemma pp_blkIns_not {S : Finset (Fin N)} (Y : Fin N → OneParticle d) (y : ParticleConfig d S.card)
    {k : Fin N} (hk : k ∉ S) : ParticlePosition (cfgOf (blkIns S Y y)) k = Y k := by
  rw [particlePosition_cfgOf, blkIns_of_notMem Y y hk]

lemma pp_blkIns_out_iff {S : Finset (Fin N)} {Y : Fin N → OneParticle d}
    {y : ParticleConfig d S.card} {c : OneParticle d} {ρ : ℝ} (hy : y ∈ boxSet S.card c ρ)
    (hext : ∀ k ∉ S, Y k ∉ closedCube c ρ) (k : Fin N) :
    ParticlePosition (cfgOf (blkIns S Y y)) k ∉ closedCube c ρ ↔ k ∉ S := by
  rw [← mem_mobileSet, (mobileSet_blkIns_eq_iff Y y c ρ).2 ⟨hy, hext⟩]

/-- Permitted data depend only on the mobile set and the exterior positions. -/
lemma permitted_blkIns {K u : ℝ} {M j : ℕ} {c : OneParticle d} {ρ ρU δ nmax : ℝ}
    {S : Finset (Fin N)} {Y : Fin N → OneParticle d} {y y' : ParticleConfig d S.card}
    (hy : y ∈ boxSet S.card c ρ) (hy' : y' ∈ boxSet S.card c ρ)
    (hext : ∀ k ∉ S, Y k ∉ closedCube c ρ)
    (h : permitted K u M N j c ρ ρU δ nmax (cfgOf (blkIns S Y y))) :
    permitted K u M N j c ρ ρU δ nmax (cfgOf (blkIns S Y y')) := by
  have hm : ∀ z ∈ boxSet S.card c ρ, mobileSet c ρ (cfgOf (blkIns S Y z)) = S :=
    fun z hz => (mobileSet_blkIns_eq_iff Y z c ρ).2 ⟨hz, hext⟩
  have heq : ∀ k ∉ S, ParticlePosition (cfgOf (blkIns S Y y)) k =
      ParticlePosition (cfgOf (blkIns S Y y')) k := fun k hk => by
    rw [pp_blkIns_not Y y hk, pp_blkIns_not Y y' hk]
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rwa [hm y' hy', ← hm y hy], fun k hk => ?_, fun j' hj' κ => ?_⟩
  · have hkS : k ∉ S := (pp_blkIns_out_iff hy' hext k).1 hk
    rw [← heq k hkS] at hk ⊢
    exact h2 k hk
  · convert h3 j' hj' κ using 2
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [pp_blkIns_out_iff hy' hext, pp_blkIns_out_iff hy hext]
    constructor
    · rintro ⟨hk, h⟩; exact ⟨hk, by rw [heq k hk]; exact h⟩
    · rintro ⟨hk, h⟩; exact ⟨hk, by rw [← heq k hk]; exact h⟩

/-- Labels with property `P ⊆ J` are mobile: their count is computed on the mobile labels. -/
lemma card_filter_blkIns {S : Finset (Fin N)} {Y : Fin N → OneParticle d}
    {y : ParticleConfig d S.card} {c : OneParticle d} {ρ : ℝ}
    (hext : ∀ k ∉ S, Y k ∉ closedCube c ρ) (P : OneParticle d → Prop) [DecidablePred P]
    (hP : ∀ x, P x → x ∈ closedCube c ρ) :
    (Finset.univ.filter fun k => P (ParticlePosition (cfgOf (blkIns S Y y)) k)).card =
      (Finset.univ.filter fun a => P (ParticlePosition y a)).card := by
  symm
  refine Finset.card_bij (fun a _ => ((blkEquiv S a : {x // x ∈ S}) : Fin N)) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [particlePosition_cfgOf, blkIns_equiv]; exact ha
  · intro a₁ _ a₂ _ h
    exact (blkEquiv S).injective (Subtype.ext h)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hkS : k ∈ S := by
      by_contra hn
      exact hext k hn (by rw [← pp_blkIns_not Y y hn]; exact hP _ hk)
    refine ⟨(blkEquiv S).symm ⟨k, hkS⟩, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← pp_blkIns_mem Y y hkS]; exact hk

/-- The violation of a tile inside `J` is the violation event of the mobile labels. -/
lemma tileViol_blkIns_iff {K u : ℝ} {M i j : ℕ} {τ : Fin d → ℤ} {S : Finset (Fin N)}
    {Y : Fin N → OneParticle d} {y : ParticleConfig d S.card} {c : OneParticle d} {ρ : ℝ}
    (hext : ∀ k ∉ S, Y k ∉ closedCube c ρ)
    (hsub : closedCube (cellCenter i τ) (side i / 2) ⊆ closedCube c ρ) :
    tileViol K u M N i j τ (cfgOf (blkIns S Y y)) ↔ tileViol K u M N i j τ y := by
  classical
  unfold tileViol
  refine exists_congr fun κ' => ?_
  rw [card_filter_blkIns hext (fun x => dyadicIndex j x = κ' ∧ dyadicIndex i x = τ)
    fun x hx => hsub (mem_closedCube_cellCenter hx.2)]

/-- Symmetric tests stay symmetric in the mobile labels. -/
lemma blk_symm {f : ParticleConfig d N → ℝ} (hfs : SymmetricTest f) (S : Finset (Fin N))
    (Y : Fin N → OneParticle d) (σ : Equiv.Perm (Fin S.card)) (y : ParticleConfig d S.card) :
    f (cfgOf (blkIns S Y (relabel σ y))) = f (cfgOf (blkIns S Y y)) := by
  classical
  set e := (blkEquiv S).toEquiv
  set π : Equiv.Perm (Fin N) := Equiv.Perm.ofSubtype (e.symm.trans (σ.trans e))
  rw [← hfs π (cfgOf (blkIns S Y y))]
  congr 1
  ext ⟨k, c'⟩
  simp only [relabel, EuclidBulkCore.cfgOf, PiLp.toLp_apply]
  by_cases hk : k ∈ S
  · rw [Equiv.Perm.ofSubtype_apply_of_mem _ hk]
    have hmem : ((e.symm.trans (σ.trans e)) ⟨k, hk⟩ : Fin N) ∈ S :=
      ((e.symm.trans (σ.trans e)) ⟨k, hk⟩).2
    rw [blkIns_apply_mem Y _ hk, blkIns_apply_mem Y _ hmem]
    have hsub : (⟨((e.symm.trans (σ.trans e)) ⟨k, hk⟩ : Fin N), hmem⟩ : {x // x ∈ S}) =
        (e.symm.trans (σ.trans e)) ⟨k, hk⟩ := Subtype.ext rfl
    rw [hsub]
    simp [ParticlePosition, e]
  · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hk, blkIns_of_notMem Y _ hk,
      blkIns_of_notMem Y _ hk]

/-- **Total oscillation** of `Φ` over `J^S` (L3270–L3275). -/
lemma fibPhi_osc {s b β B Bef Bv : ℝ} (hb : 0 < b) (hβ : 0 ≤ β) (hβB : β ≤ B)
    (hBef : 0 ≤ Bef) {V : OneParticle d → ℝ} {S : Finset (Fin N)} {Y : Fin N → OneParticle d}
    {c : OneParticle d} {ρ : ℝ}
    (hfield : ∀ z z', z ∈ closedCube c ρ → z' ∈ closedCube c ρ →
      (N : ℝ)⁻¹ * ∑ k ∈ Sᶜ, (‖z - Y k‖ ^ (-s) - ‖z' - Y k‖ ^ (-s)) ≤ Bef)
    (hVosc : ∀ z z', z ∈ closedCube c ρ → z' ∈ closedCube c ρ → V z - V z' ≤ Bv) :
    ∀ y ∈ boxSet S.card c ρ, ∀ y' ∈ boxSet S.card c ρ,
      fibPhi s b β V S Y y - fibPhi s b β V S Y y' ≤ S.card * (b * B * Bef + Bv) := by
  intro y hy y' hy'
  have key : ∀ z : OneParticle d, β / N * ∑ k ∈ Sᶜ, TagEuclid.rieszG s b z (Y k) =
      b * β * ((N : ℝ)⁻¹ * ∑ k ∈ Sᶜ, ‖z - Y k‖ ^ (-s)) := by
    intro z
    simp only [TagEuclid.rieszG, ← Finset.mul_sum]
    ring
  have e : fibPhi s b β V S Y y - fibPhi s b β V S Y y' = ∑ a : Fin S.card,
      (b * β * ((N : ℝ)⁻¹ * ∑ k ∈ Sᶜ, (‖ParticlePosition y a - Y k‖ ^ (-s) -
        ‖ParticlePosition y' a - Y k‖ ^ (-s))) +
        (V (ParticlePosition y a) - V (ParticlePosition y' a))) := by
    unfold fibPhi blkCross
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [key, key, Finset.sum_sub_distrib]
    ring
  rw [e]
  calc ∑ a : Fin S.card, (b * β * ((N : ℝ)⁻¹ * ∑ k ∈ Sᶜ, (‖ParticlePosition y a - Y k‖ ^ (-s) -
        ‖ParticlePosition y' a - Y k‖ ^ (-s))) +
        (V (ParticlePosition y a) - V (ParticlePosition y' a)))
      ≤ ∑ _a : Fin S.card, (b * B * Bef + Bv) := by
        refine Finset.sum_le_sum fun a _ => add_le_add ?_ (hVosc _ _ (hy a) (hy' a))
        have h1 := hfield _ _ (hy a) (hy' a)
        calc b * β * ((N : ℝ)⁻¹ * ∑ k ∈ Sᶜ, (‖ParticlePosition y a - Y k‖ ^ (-s) -
              ‖ParticlePosition y' a - Y k‖ ^ (-s))) ≤ b * β * Bef :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ b * B * Bef := by gcongr
    _ = S.card * (b * B * Bef + Bv) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma measurableSet_box_fin {n : ℕ} (c : OneParticle d) (ρ : ℝ) :
    volume (boxSet n c ρ) ≠ ⊤ := by
  have : boxSet n c ρ = (WithLp.ofLp) ⁻¹' (Set.univ.pi fun p : Fin n × Fin d =>
      Set.Icc (c p.2 - ρ) (c p.2 + ρ)) := by
    ext Y; rw [mem_boxSet_iff]; simp only [Set.mem_preimage, Set.mem_univ_pi]
  rw [this, (PiLp.volume_preserving_ofLp (Fin n × Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  exact ENNReal.prod_ne_top fun p _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top

end RieszPoincare.Providers.WholeMicroLevel
