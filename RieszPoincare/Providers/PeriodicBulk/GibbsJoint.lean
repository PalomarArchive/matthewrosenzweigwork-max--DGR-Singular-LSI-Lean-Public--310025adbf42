module

/-
Joint-insertion weight on `N+2` points (App. A, L4480–L4490): for the Gibbs form
`ρ(X) = e^{-a E(X)} 1{X adm}`, `b(X,z) = e^{-a ∑_j G(z,x_j)} 1{X+z adm}` and the remainder
kernel `T_X(z,v) = 1 - e^{-a G(z,v)} 1{X+z+v adm}`, the joint weight
`w₂ = ρ(X) b(X,z) b(X,v) (1 - T_X(z,v))` equals the Gibbs weight on the `N+2` points
`X, z, v` restricted to admissibility, hence is invariant under `x_i ↔ z` and `x_j ↔ v`.
-/
public import RieszPoincare.Providers.PeriodicBulk.AbstractGapMain

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

variable {Ω : Type*} {N : ℕ}

/-- Gibbs density `ρ(X) = e^{-a E(X)} 1{X adm}`. -/
noncomputable def gibbsRho (G : Ω → Ω → ℝ) (a : ℝ) (adm : ∀ n, (Fin n → Ω) → Prop)
    [∀ n Y, Decidable (adm n Y)] (X : Fin N → Ω) : ℝ :=
  Real.exp (-a * pairEnergy G X) * (if adm N X then 1 else 0)

/-- Rate `b(X,z) = e^{-a ∑_j G(z,x_j)} 1{X+z adm}`. -/
noncomputable def gibbsB (G : Ω → Ω → ℝ) (a : ℝ) (adm : ∀ n, (Fin n → Ω) → Prop)
    [∀ n Y, Decidable (adm n Y)] (p : (Fin N → Ω) × Ω) : ℝ :=
  Real.exp (-a * ∑ j, G p.2 (p.1 j)) * (if adm (N + 1) (addPt p.1 p.2) then 1 else 0)

/-- Remainder kernel `T_X(z,v) = 1 - e^{-a G(z,v)} 1{X+z+v adm}`. -/
noncomputable def gibbsT (G : Ω → Ω → ℝ) (a : ℝ) (adm : ∀ n, (Fin n → Ω) → Prop)
    [∀ n Y, Decidable (adm n Y)] (X : Fin N → Ω) (z v : Ω) : ℝ :=
  1 - Real.exp (-a * G z v) * (if adm (N + 2) (addPt (addPt X z) v) then 1 else 0)

lemma addPt_swap_last (X : Fin N → Ω) (z v : Ω) :
    addPt (addPt X z) v ∘ Equiv.swap (Fin.last N).castSucc (Fin.last (N + 1)) =
      addPt (addPt X v) z := by
  funext k
  refine Fin.lastCases ?_ (fun k' => ?_) k
  · simp [addPt, Equiv.swap_apply_right]
  · refine Fin.lastCases ?_ (fun c => ?_) k'
    · simp [addPt, Equiv.swap_apply_left]
    · have h1 : c.castSucc.castSucc ≠ (Fin.last N).castSucc :=
        fun h => (Fin.castSucc_lt_last c).ne (Fin.castSucc_injective _ h)
      have h2 : c.castSucc.castSucc ≠ Fin.last (N + 1) := (Fin.castSucc_lt_last _).ne
      simp [addPt, Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma addPt_comp_swap {n : ℕ} (Y : Fin n → Ω) (v : Ω) (a b : Fin n) :
    addPt (Y ∘ Equiv.swap a b) v = addPt Y v ∘ Equiv.swap a.castSucc b.castSucc := by
  funext k
  refine Fin.lastCases ?_ (fun c => ?_) k
  · have h1 : Fin.last n ≠ a.castSucc := (Fin.castSucc_lt_last a).ne'
    have h2 : Fin.last n ≠ b.castSucc := (Fin.castSucc_lt_last b).ne'
    simp [addPt, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · simp only [addPt, Function.comp_apply, Fin.snoc_castSucc]
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
    simp only [Fin.castSucc_inj]
    split_ifs <;> simp

lemma addPt_update (X : Fin N → Ω) (j : Fin N) (v z : Ω) :
    addPt (Function.update X j v) z = Function.update (addPt X z) j.castSucc v := by
  funext k
  refine Fin.lastCases ?_ (fun c => ?_) k
  · have : Fin.last N ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
    simp [addPt, Function.update_of_ne this]
  · by_cases h : c = j
    · subst h; simp [addPt]
    · have h' : c.castSucc ≠ j.castSucc := fun e => h (Fin.castSucc_injective _ e)
      simp [addPt, Function.update_of_ne h, Function.update_of_ne h']

variable (G : Ω → Ω → ℝ) (hG : ∀ x y, G x y = G y x) (a : ℝ)
  (adm : ∀ n, (Fin n → Ω) → Prop) [∀ n Y, Decidable (adm n Y)]
  (hperm : ∀ n (Y : Fin n → Ω) (e : Equiv.Perm (Fin n)), adm n (Y ∘ e) ↔ adm n Y)
  (hmono : ∀ n (Y : Fin n → Ω) z, adm (n + 1) (addPt Y z) → adm n Y)

include hG hperm hmono in
/-- `w₂(X; z, v) = e^{-a E(X+z+v)} 1{X+z+v adm}`. -/
lemma jointW_gibbs_eq (p : (Fin N → Ω) × (Fin 2 → Ω)) :
    jointW (gibbsRho G a adm) (gibbsB G a adm) (gibbsT G a adm) p =
      Real.exp (-a * pairEnergy G (addPt (addPt p.1 (p.2 0)) (p.2 1))) *
        (if adm (N + 2) (addPt (addPt p.1 (p.2 0)) (p.2 1)) then 1 else 0) := by
  obtain ⟨X, Z⟩ := p
  simp only [jointW, gibbsRho, gibbsB, gibbsT, sub_sub_cancel]
  have hE : pairEnergy G (addPt (addPt X (Z 0)) (Z 1)) =
      pairEnergy G X + ∑ j, G (Z 0) (X j) + ∑ j, G (Z 1) (X j) + G (Z 1) (Z 0) := by
    simp only [addPt]
    rw [pairEnergy_snoc G hG, pairEnergy_snoc G hG, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    ring
  by_cases h : adm (N + 2) (addPt (addPt X (Z 0)) (Z 1))
  · have hz : adm (N + 1) (addPt X (Z 0)) := hmono _ _ _ h
    have hX : adm N X := hmono _ _ _ hz
    have hv : adm (N + 1) (addPt X (Z 1)) := by
      have := (hperm _ _ (Equiv.swap (Fin.last N).castSucc (Fin.last (N + 1)))).2 h
      rw [addPt_swap_last] at this
      exact hmono _ _ _ this
    rw [if_pos h, if_pos hz, if_pos hX, if_pos hv, hE, hG (Z 0) (Z 1)]
    simp only [mul_one, ← Real.exp_add]
    congr 1; ring
  · rw [if_neg h]; simp

include hG hperm hmono in
/-- **Joint weight invariance** under `x_i ↔ z` (`exchV i 0`). -/
theorem jointW_gibbs_exch0 (i : Fin N) (p : (Fin N → Ω) × (Fin 2 → Ω)) :
    jointW (gibbsRho G a adm) (gibbsB G a adm) (gibbsT G a adm) (exchV i 0 p) =
      jointW (gibbsRho G a adm) (gibbsB G a adm) (gibbsT G a adm) p := by
  rw [jointW_gibbs_eq G hG a adm hperm hmono, jointW_gibbs_eq G hG a adm hperm hmono]
  obtain ⟨X, Z⟩ := p
  have hcfg : addPt (addPt (exchV i 0 (X, Z)).1 ((exchV i 0 (X, Z)).2 0))
      ((exchV i 0 (X, Z)).2 1) =
      addPt (addPt X (Z 0)) (Z 1) ∘ Equiv.swap i.castSucc.castSucc (Fin.last N).castSucc := by
    simp only [exchV, Function.update_self]
    rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), addPt_exch, addPt_comp_swap]
  rw [hcfg, pairEnergy_perm]
  simp only [hperm]

include hG hperm hmono in
/-- **Joint weight invariance** under `x_j ↔ v` (`exchV j 1`). -/
theorem jointW_gibbs_exch1 (j : Fin N) (p : (Fin N → Ω) × (Fin 2 → Ω)) :
    jointW (gibbsRho G a adm) (gibbsB G a adm) (gibbsT G a adm) (exchV j 1 p) =
      jointW (gibbsRho G a adm) (gibbsB G a adm) (gibbsT G a adm) p := by
  rw [jointW_gibbs_eq G hG a adm hperm hmono, jointW_gibbs_eq G hG a adm hperm hmono]
  obtain ⟨X, Z⟩ := p
  have hcfg : addPt (addPt (exchV j 1 (X, Z)).1 ((exchV j 1 (X, Z)).2 0))
      ((exchV j 1 (X, Z)).2 1) =
      addPt (addPt X (Z 0)) (Z 1) ∘ Equiv.swap j.castSucc.castSucc (Fin.last (N + 1)) := by
    simp only [exchV, Function.update_self]
    rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), addPt_update]
    have := addPt_exch (addPt X (Z 0)) (Z 1) j.castSucc
    simp only [addPt] at this ⊢
    convert this using 2
    simp [Fin.snoc_castSucc]
  rw [hcfg, pairEnergy_perm]
  simp only [hperm]

/-- `0 ≤ T_X ≤ 1` when `a G ≥ 0`. -/
lemma gibbsT_mem (ha : 0 ≤ a) (hG0 : ∀ x y, 0 ≤ G x y) (X : Fin N → Ω) (z v : Ω) :
    0 ≤ gibbsT G a adm X z v ∧ gibbsT G a adm X z v ≤ 1 := by
  have h1 : Real.exp (-a * G z v) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hG0 z v])
  have h0 := Real.exp_pos (-a * G z v)
  unfold gibbsT
  split_ifs <;> constructor <;> nlinarith

end RieszPoincare.Providers.PeriodicBulk
