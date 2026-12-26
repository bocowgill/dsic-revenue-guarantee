module

public import Proof.Survival

/-! # A bound on the welfare contributed by low signals -/

@[expose] public section

open Finset Function
open scoped BigOperators

noncomputable section
namespace DSICRevenueGap.Core


open Law Threshold Bayesian
open scoped Classical
variable {n m : ℕ} {D : Market n m}

def lowAssignment (D : Market n m) (s : Seed D) : Allocation n m :=
  fun j ↦ if j ∈ safeItems (flags D s) then
    (VCG.best D (baseline D s) j).filter (fun i ↦ decide (cleanRow (flags D s) i))
  else none

def joined (D : Market n m) (s : Seed D) : Allocation n m :=
  fun j ↦ ((VCG.best D (actual D s) j).filter
      (fun i ↦ flags D s i j)).or (lowAssignment D s j)

theorem lowAssignment_iff {s : Seed D} {i : Fin n} {j : Fin m} :
    lowAssignment D s j = some i ↔
      VCG.best D (baseline D s) j = some i ∧
      j ∈ safeItems (flags D s) ∧ cleanRow (flags D s) i := by
  by_cases h : j ∈ safeItems (flags D s)
  · simp [lowAssignment, h, Option.filter_eq_some_iff]
  · simp [lowAssignment, h]

theorem flag_of_safe {z : Mask n m} {j : Fin m} (h : j ∈ safeItems z) (i : Fin n) :
    z i j = false :=
  (Finset.mem_filter.mp h).2 i

theorem joined_iff (s : Seed D) (i : Fin n) (j : Fin m) :
    joined D s j = some i ↔
      (VCG.best D (actual D s) j = some i ∧ flags D s i j = true) ∨
      (VCG.best D (baseline D s) j = some i ∧
        j ∈ safeItems (flags D s) ∧ cleanRow (flags D s) i) := by
  cases h : VCG.best D (actual D s) j with
  | none =>
    simp [joined, h, lowAssignment_iff]
  | some k =>
    cases hb : flags D s k j with
    | false =>
      simp [joined, h, hb, lowAssignment_iff, show ¬(k = i ∧ flags D s i j = true) from
        fun ⟨he,ht⟩ ↦ by subst i; rw [hb] at ht; cases ht]
    | true =>
      have hn : j ∉ safeItems (flags D s) := fun h' ↦ by
        have hh := flag_of_safe h' k
        rw [hb] at hh
        cases hh
      have he : k = i ∧ flags D s i j = true ↔ k = i := ⟨And.left, fun h' ↦ ⟨h',h' ▸ hb⟩⟩
      simp [joined, h, hb, hn, he]

theorem bundle_joined_clean (s : Seed D) (i : Fin n)
    (hc : cleanRow (flags D s) i) :
    bundle (joined D s) i = bundle (VCG.best D (baseline D s)) i ∩ safeItems (flags D s) := by
  ext j
  simp [mem_bundle, joined_iff, hc, show flags D s i j = false from hc j]

theorem bundle_joined_high {s : Seed D} (hs : 0 < (seedLaw D).mass s) (i : Fin n)
    (hc : ¬cleanRow (flags D s) i) :
    bundle (joined D s) i = bundle (VCG.best D (actual D s)) i ∩ highs D (actual D s) i := by
  ext j
  simp [mem_bundle, joined_iff, hc, mem_highs, high_iff_flag hs]

theorem high_empty_of_clean {s : Seed D} (hs : 0 < (seedLaw D).mass s) (i : Fin n)
    (hc : cleanRow (flags D s) i) : highs D (actual D s) i = ∅ := by
  ext j
  simp [mem_highs, high_iff_flag hs, show flags D s i j = false from hc j]

def retained (D : Market n m) (t : D.Profile) (z : Mask n m) :=
  ∑ i, indicator (cleanRow z i) *
    D.value i (t i) (bundle (VCG.best D t) i ∩ safeItems z)

def keptValue (D : Market n m) (t : D.Profile) :=
  ∑ i, D.value i (t i) (bundle (VCG.best D t) i ∩ highs D t i)

theorem joined_welfare {s : Seed D} (hs : 0 < (seedLaw D).mass s) :
    welfare D (actual D s) (joined D s) =
      keptValue D (actual D s) + retained D (baseline D s) (flags D s) := by
  unfold welfare keptValue retained
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hc : cleanRow (flags D s) i
  · rw [bundle_joined_clean s i hc, high_empty_of_clean hs i hc]
    have he := D.value_local i (actual D s i) (baseline D s i)
      (bundle (VCG.best D (baseline D s)) i ∩ safeItems (flags D s))
      (fun j hj ↦ if_unmarked s i j (flag_of_safe (Finset.mem_inter.mp hj).2 i))
    simp [he, hc, indicator, D.value_empty]
  · rw [bundle_joined_high hs i hc]
    simp [hc, indicator]

theorem retained_le_low {s : Seed D} (hs : 0 < (seedLaw D).mass s) :
    retained D (baseline D s) (flags D s) ≤
      lowWelfare D (actual D s) (VCG.best D (actual D s)) := by
  have h := VCG.optimal D (actual D s) (joined D s)
  rw [joined_welfare hs] at h
  have h' : welfare D (actual D s) (VCG.best D (actual D s)) ≤
      keptValue D (actual D s) + lowWelfare D (actual D s) (VCG.best D (actual D s)) := by
    unfold welfare keptValue lowWelfare
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hs' := D.value_subadditive i (actual D s i)
      (bundle (VCG.best D (actual D s)) i ∩ highs D (actual D s) i)
      (bundle (VCG.best D (actual D s)) i \ highs D (actual D s) i)
    simpa using hs'
  linarith only [h,h']

theorem seed_maxLow_le {s : Seed D} (hs : 0 < (seedLaw D).mass s) :
    maxLow D (actual D s) ≤ welfare D (baseline D s) (VCG.best D (baseline D s)) := by
  let a := VCG.argmax (lowWelfare D (actual D s))
  refine le_trans (b := welfare D (baseline D s) a) ?_ (VCG.optimal _ _ _)
  change lowWelfare D (actual D s) a ≤ _
  apply Finset.sum_le_sum
  intro i _
  have hl := D.value_local i (actual D s i) (baseline D s i)
    (bundle a i \ highs D (actual D s) i)
    (fun j hj ↦ same_low_signal hs i j (Finset.mem_sdiff.mp hj).2)
  rw [hl]
  exact D.value_mono i _ Finset.sdiff_subset

def baselineWelfare (D : Market n m) :=
  (lowMarket D).mean (fun t ↦ welfare D t (VCG.best D t))

theorem cap_le_baseline (D : Market n m) : coreCap D ≤ baselineWelfare D := by
  unfold coreCap baselineWelfare
  rw [← seed_mean_actual D (maxLow D)]
  have h := seed_mean_split D (fun t _ ↦ welfare D t (VCG.best D t))
  simp only [mean_const] at h
  rw [← h]
  exact mean_mono_support _ (fun _ ↦ seed_maxLow_le)

theorem retained_mean (D : Market n m) :
    (3/8:ℝ) * baselineWelfare D ≤ (seedLaw D).mean (fun s ↦ retained D (baseline D s) (flags D s)) := by
  rw [seed_mean_split D (retained D), baselineWelfare, ← mean_smul]
  apply mean_mono
  intro t
  change (3/8:ℝ) * welfare D t (VCG.best D t) ≤ (flagMarket D).mean (fun z ↦ ∑ i,
    indicator (cleanRow z i) * D.value i (t i) (bundle (VCG.best D t) i ∩ safeItems z))
  rw [mean_sum, welfare, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ retained_value D i (t i) (bundle (VCG.best D t) i)

theorem baseline_bound (D : Market n m) :
    (3/8:ℝ) * baselineWelfare D ≤ lowVCG D := by
  refine (retained_mean D).trans (le_trans (b :=
    (seedLaw D).mean (fun s ↦ lowWelfare D (actual D s) (VCG.best D (actual D s))))
    (mean_mono_support _ fun _ ↦ retained_le_low) ?_)
  exact (seed_mean_actual D (fun t ↦ lowWelfare D t (VCG.best D t))).le

theorem core_bound (D : Market n m) : coreCap D ≤ (8/3:ℝ) * lowVCG D :=
  (cap_le_baseline D).trans (by linarith only [baseline_bound D])

end DSICRevenueGap.Core
end
