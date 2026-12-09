module

public import Mathlib
public import UniformLSI.Lib.MobCurv.PackR
public import UniformLSI.Lib.MobCurv.MobE2

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Matrix

namespace UniformLSI.Lib.MobCurv

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.Mobile UniformLSI.Lib.CondPI
  UniformLSI.Lib.Kernel

noncomputable section

/-- the row term -/
def tt (d : ℕ) {m : ℕ} (α h : ℝ) (X : Config d m) (i j : Fin m) : ℝ :=
  (max (torusDist (X i - X j)) h) ^ (-((d : ℝ) - α))

theorem tt_symm {d m : ℕ} (α h : ℝ) (X : Config d m) (i j : Fin m) :
    tt d α h X i j = tt d α h X j i := by
  unfold tt; rw [td_swap X i j]

theorem tt_nonneg {d m : ℕ} {h : ℝ} (hh : 0 < h) (α : ℝ) (X : Config d m) (i j : Fin m) :
    0 ≤ tt d α h X i j :=
  Real.rpow_nonneg (le_trans hh.le (le_max_right _ _)) _

theorem T_nonJJ (d : ℕ) (hd : 3 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (X : Config d m) (h : ℝ), 0 < h →
      ∑ i, ∑ j ∈ (Finset.univ.erase i).filter (fun j => ¬ (mcNear X i < h ∧ mcNear X j < h)),
          tt d α h X i j ≤
        C * ((m : ℝ) ^ (α / (d : ℝ)) * ∑ i, (max (mcNear X i) h) ^ (-((d : ℝ) - α))) := by
  classical
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hτ0 : 0 < (d : ℝ) - α := by linarith
  have hτd : (d : ℝ) - α < d := by linarith
  obtain ⟨Cps, hCps, hps⟩ := ps_sum d hτ0 hτd
  refine ⟨2 * Cps, by positivity, ?_⟩
  intro m X h hh
  set δ : Fin m → ℝ := mcNear X with hδ
  set τ : ℝ := (d : ℝ) - α with hτ
  set Term : Fin m → Finset (Fin m) := fun i =>
    (Finset.univ.erase i).filter (fun j => h ≤ δ j ∧ max (δ i) h ≤ max (δ j) h) with hTerm
  have hδsep : ∀ k k' : Fin m, k ≠ k' → δ k ≤ torusDist (X k - X k') :=
    fun k k' hkk => mcNear_le X (Ne.symm hkk)
  set T2 : Fin m → Finset (Fin m) := fun i => (Finset.univ.erase i).filter (fun j => i ∈ Term j) with hT2
  have hcov : ∀ i, ∑ j ∈ (Finset.univ.erase i).filter (fun j => ¬ (δ i < h ∧ δ j < h)), tt d α h X i j ≤
      ∑ j ∈ Term i, tt d α h X i j + ∑ j ∈ T2 i, tt d α h X i j := by
    intro i
    have hsub : (Finset.univ.erase i).filter (fun j => ¬ (δ i < h ∧ δ j < h)) ⊆ Term i ∪ T2 i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, not_and_or, not_lt] at hj
      obtain ⟨hji, hcase⟩ := hj
      simp only [hTerm, hT2, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        and_true]
      by_cases hjh : h ≤ δ j
      · by_cases hρ : max (δ i) h ≤ max (δ j) h
        · exact Or.inl ⟨hji, hjh, hρ⟩
        · right
          have hρ' : max (δ j) h < max (δ i) h := not_le.1 hρ
          have hih : h ≤ δ i := by
            by_contra hc
            have : max (δ i) h = h := max_eq_right (not_le.1 hc).le
            rw [this] at hρ'
            exact absurd hρ' (not_lt.2 (le_max_right _ _))
          refine ⟨hji, Ne.symm hji, hih, ?_⟩
          have hmi : max (δ i) h = δ i := max_eq_left hih
          rw [max_eq_left hjh, hmi] at hρ'
          rw [max_eq_left hjh, hmi]; exact hρ'.le
      · right
        have hjh' : δ j < h := not_le.1 hjh
        have hih : h ≤ δ i := by
          rcases hcase with hc | hc
          · exact hc
          · exact absurd hc (not_le.2 hjh')
        refine ⟨hji, Ne.symm hji, hih, ?_⟩
        rw [max_eq_right hjh'.le, max_eq_left hih]; exact hih
    calc _ ≤ ∑ j ∈ Term i ∪ T2 i, tt d α h X i j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => tt_nonneg hh α X i j
      _ ≤ _ := by
          have := Finset.sum_union_inter (s₁ := Term i) (s₂ := T2 i) (f := fun j => tt d α h X i j)
          have h0 : 0 ≤ ∑ j ∈ Term i ∩ T2 i, tt d α h X i j :=
            Finset.sum_nonneg fun j _ => tt_nonneg hh α X i j
          linarith
  -- the second sum equals the first
  have hswap : ∑ i, ∑ j ∈ T2 i, tt d α h X i j = ∑ j, ∑ i ∈ Term j, tt d α h X i j := by
    refine Finset.sum_comm' ?_
    intro i j
    simp only [hT2, hTerm, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨-, -, h2⟩; exact h2
    · intro h2; exact ⟨trivial, h2.1.symm, h2⟩
  have hS1 : ∑ i, ∑ j ∈ Term i, tt d α h X i j ≤
      Cps * ((m : ℝ) ^ (α / (d : ℝ)) * ∑ i, (max (δ i) h) ^ (-τ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hρpos : 0 < max (δ i) h := lt_of_lt_of_le hh (le_max_right _ _)
    have hsep : ∀ s ∈ Term i, ∀ s' ∈ Term i, s ≠ s' → max (δ i) h ≤ torusDist (X s - X s') := by
      intro s hs s' _ hss
      simp only [hTerm, Finset.mem_filter] at hs
      calc max (δ i) h ≤ max (δ s) h := hs.2.2
        _ = δ s := max_eq_left hs.2.1
        _ ≤ _ := hδsep s s' hss
    have hdist : ∀ s ∈ Term i, max (δ i) h ≤ torusDist (X i - X s) := by
      intro s hs
      simp only [hTerm, Finset.mem_filter, Finset.mem_erase] at hs
      calc max (δ i) h ≤ max (δ s) h := hs.2.2
        _ = δ s := max_eq_left hs.2.1
        _ ≤ torusDist (X s - X i) := hδsep s i hs.1.1
        _ = _ := td_swap X s i
    have hcard : ((Term i).card : ℝ) ≤ m := by
      have : (Term i).card ≤ m := by
        calc (Term i).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
          _ = m := by simp
      exact_mod_cast this
    have h1 := hps m X (Term i) (X i) (max (δ i) h) m hρpos (Nat.cast_nonneg m) hcard hsep hdist
    have e : ((d : ℝ) - τ) / d = α / d := by rw [hτ]; ring
    rw [e] at h1
    calc ∑ j ∈ Term i, tt d α h X i j ≤ ∑ j ∈ Term i, torusDist (X i - X j) ^ (-τ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hD : 0 < torusDist (X i - X j) := lt_of_lt_of_le hρpos (hdist j hj)
          exact Real.rpow_le_rpow_of_nonpos hD (le_max_left _ _) (by linarith)
      _ ≤ _ := h1
      _ = _ := by ring
  have hsym : ∑ j, ∑ i ∈ Term j, tt d α h X i j = ∑ i, ∑ j ∈ Term i, tt d α h X i j := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    exact tt_symm α h X i j
  calc _ ≤ ∑ i, (∑ j ∈ Term i, tt d α h X i j + ∑ j ∈ T2 i, tt d α h X i j) :=
        Finset.sum_le_sum fun i _ => hcov i
    _ = ∑ i, ∑ j ∈ Term i, tt d α h X i j + ∑ i, ∑ j ∈ T2 i, tt d α h X i j := Finset.sum_add_distrib
    _ = 2 * ∑ i, ∑ j ∈ Term i, tt d α h X i j := by rw [hswap, hsym]; ring
    _ ≤ 2 * (Cps * ((m : ℝ) ^ (α / (d : ℝ)) * ∑ i, (max (δ i) h) ^ (-τ))) := by linarith
    _ = _ := by ring


theorem exists_net {d m : ℕ} (X : Config d m) (J : Finset (Fin m)) {h : ℝ} (hh : 0 < h) :
    ∃ J' : Finset (Fin m), J' ⊆ J ∧ (∀ c ∈ J', ∀ c' ∈ J', c ≠ c' → h ≤ torusDist (X c - X c')) ∧
      ∀ i ∈ J, ∃ c ∈ J', torusDist (X i - X c) < h := by
  classical
  set P : Finset (Finset (Fin m)) := J.powerset.filter
    (fun S => ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → h ≤ torusDist (X c - X c')) with hP
  have hne : P.Nonempty := ⟨∅, by simp [hP]⟩
  obtain ⟨S, hSP, hmax⟩ := Finset.exists_max_image P Finset.card hne
  simp only [hP, Finset.mem_filter, Finset.mem_powerset] at hSP
  refine ⟨S, hSP.1, hSP.2, fun i hi => ?_⟩
  by_contra hcon
  push Not at hcon
  have hiS : i ∉ S := fun hiS => by
    have := hcon i hiS
    rw [sub_self] at this
    simp [torusDist] at this; linarith
  have hins : insert i S ∈ P := by
    simp only [hP, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset hi hSP.1, ?_⟩
    intro c hc c' hc' hcc
    rw [Finset.mem_insert] at hc hc'
    rcases hc with rfl | hc <;> rcases hc' with rfl | hc'
    · exact absurd rfl hcc
    · exact hcon c' hc'
    · rw [td_swap X c c']; exact hcon c hc
    · exact hSP.2 c hc c' hc' hcc
  have := hmax _ hins
  rw [Finset.card_insert_of_notMem hiS] at this
  omega

theorem sum_ordered_all {m : ℕ} (f : Fin m → Fin m → ℝ) (hsym : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, f i j = 2 * ∑ p ∈ pairs m, f p.1 p.2 := by
  classical
  rw [sum_pairs_eq f]
  have h1 : ∀ i, ∑ j ∈ Finset.univ.erase i, f i j =
      ∑ j ∈ Finset.Ioi i, f i j + ∑ j ∈ Finset.Iio i, f i j := by
    intro i
    have : Finset.univ.erase i = Finset.Ioi i ∪ Finset.Iio i := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Ioi,
        Finset.mem_Iio]
      constructor
      · intro hj
        rcases lt_or_gt_of_ne hj with h | h
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h)
        · exact ne_of_gt h
        · exact ne_of_lt h
    rw [this, Finset.sum_union]
    rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [Finset.mem_Ioi, Finset.mem_Iio] at hj hj'
    exact absurd hj (not_lt.2 hj'.le)
  simp only [h1, Finset.sum_add_distrib]
  have h2 : ∑ i, ∑ j ∈ Finset.Iio i, f i j = ∑ i, ∑ j ∈ Finset.Ioi i, f i j := by
    have e1 : ∀ i, ∑ j ∈ Finset.Iio i, f i j = ∑ j, if j < i then f i j else 0 := by
      intro i; rw [← Finset.sum_filter]; congr 1; ext j; simp
    have e2 : ∀ i, ∑ j ∈ Finset.Ioi i, f i j = ∑ j, if i < j then f i j else 0 := by
      intro i; rw [← Finset.sum_filter]; congr 1; ext j; simp
    simp only [e1, e2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym i j]
  rw [h2]; ring

end
end UniformLSI.Lib.MobCurv
