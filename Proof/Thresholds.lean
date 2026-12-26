module

public import Proof.PostedRevenue

/-! # Thresholds from VCG and revenue from prices -/

@[expose] public section

open Finset Function
open scoped BigOperators

noncomputable section
namespace DSICRevenueGap.Threshold


open Law
open scoped Classical
variable {n m : ℕ} {D : Market n m}

def target (D : Market n m) (i : Fin n) (j : Fin m) := VCG.unmet D i j / 4

theorem target_nn (D : Market n m) (i : Fin n) (j : Fin m) : 0 ≤ target D i j :=
  div_nonneg (VCG.unmet_nn _ _ _) (by norm_num)

theorem target_row (D : Market n m) (i : Fin n) : ∑ j, target D i j ≤ 1/4 := by
  simp only [target, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (VCG.unmet_row D i) (by norm_num)

theorem target_col (D : Market n m) (j : Fin m) : ∑ i, target D i j ≤ 1/4 := by
  simp only [target, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (VCG.unmet_col D j) (by norm_num)

theorem target_unit (D : Market n m) (i : Fin n) (j : Fin m) :
    target D i j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨target_nn _ _ _, (Finset.single_le_sum (fun k _ ↦ target_nn D i k)
    (Finset.mem_univ j)).trans ((target_row D i).trans (by norm_num))⟩

def cutoff (D : Market n m) (i : Fin n) (j : Fin m) : ℝ :=
  singleton D i j ((signalLaw D i j).quantile (singleton D i j) (target_unit D i j)).choose

def high (D : Market n m) (i : Fin n) (j : Fin m) (x : Fin (D.supportSize i j)) :=
  cutoff D i j < singleton D i j x

def highs (D : Market n m) (t : D.Profile) (i : Fin n) :=
  Finset.univ.filter (fun j ↦ high D i j (t i j))

@[simp] theorem mem_highs (t : D.Profile) (i : Fin n) (j : Fin m) :
    j ∈ highs D t i ↔ high D i j (t i j) := by simp [highs]

theorem cutoff_nn (D : Market n m) (i : Fin n) (j : Fin m) : 0 ≤ cutoff D i j :=
  singleton_nn _ _ _ _

theorem low_le {t : D.Profile} {i : Fin n} {j : Fin m} (h : j ∉ highs D t i) :
    singleton D i j (t i j) ≤ cutoff D i j := le_of_not_gt (fun h' ↦ h ((mem_highs _ _ _).mpr h'))

def highProb (D : Market n m) (i : Fin n) (j : Fin m) :=
  (signalLaw D i j).prob (high D i j)

theorem high_le (D : Market n m) (i : Fin n) (j : Fin m) :
    highProb D i j ≤ target D i j :=
  ((signalLaw D i j).quantile (singleton D i j) (target_unit D i j)).choose_spec.1

theorem cutoff_accept (D : Market n m) (i : Fin n) (j : Fin m) :
    target D i j ≤ (signalLaw D i j).prob (fun x ↦ cutoff D i j ≤ singleton D i j x) :=
  ((signalLaw D i j).quantile (singleton D i j) (target_unit D i j)).choose_spec.2

theorem high_row (D : Market n m) (i : Fin n) : ∑ j, highProb D i j ≤ 1/4 :=
  (Finset.sum_le_sum fun j _ ↦ high_le D i j).trans (target_row _ _)

theorem high_col (D : Market n m) (j : Fin m) : ∑ i, highProb D i j ≤ 1/4 :=
  (Finset.sum_le_sum fun i _ ↦ high_le D i j).trans (target_col _ _)

theorem high_unit (D : Market n m) (i : Fin n) (j : Fin m) :
    highProb D i j ∈ Set.Icc (0 : ℝ) 1 := (signalLaw D i j).prob_unit _

theorem high_quarter (D : Market n m) (i : Fin n) (j : Fin m) : highProb D i j ≤ 1/4 :=
  (Finset.single_le_sum (fun k _ ↦ (high_unit D i k).1) (Finset.mem_univ j)).trans (high_row _ _)

def cutoffPlan (D : Market n m) : Posted.Plan D :=
  ⟨cutoff D, target D, cutoff_nn D, target_nn D, cutoff_accept D, target_row D, target_col D⟩

def cutoffRevenue (D : Market n m) := ∑ i, ∑ j, cutoff D i j * target D i j

def eligiblePrice (D : Market n m) (i : Fin n) (j : Fin m)
    (x : Fin (D.supportSize i j)) :=
  if high D i j x then singleton D i j x else 0

def eligibleTarget (D : Market n m) (i : Fin n) (j : Fin m)
    (x : Fin (D.supportSize i j)) :=
  if high D i j x then (signalLaw D i j).prob
       (fun y ↦ singleton D i j x ≤ singleton D i j y) else 0

theorem eligibleTarget_nn (D : Market n m) (i : Fin n) (j : Fin m) (x : Fin (D.supportSize i j)) :
    0 ≤ eligibleTarget D i j x := by
  unfold eligibleTarget
  split
  · exact (prob_unit _ _).1
  · rfl

theorem eligibleTarget_le (D : Market n m) (i : Fin n) (j : Fin m) (x : Fin (D.supportSize i j)) :
    eligibleTarget D i j x ≤ highProb D i j := by
  unfold eligibleTarget
  split
  · rename_i h
    exact prob_mono _ fun _ hy ↦ h.trans_le hy
  · exact (high_unit _ _ _).1

def tailSignal (D : Market n m) (i : Fin n) (j : Fin m) : Fin (D.supportSize i j) :=
  letI : Nonempty (Fin (D.supportSize i j)) := ⟨(signalLaw D i j).exists_mass_pos.choose⟩
  VCG.argmax fun x ↦ eligiblePrice D i j x * eligibleTarget D i j x

def tailPrice (D : Market n m) (i : Fin n) (j : Fin m) :=
  eligiblePrice D i j (tailSignal D i j)

def tailTarget (D : Market n m) (i : Fin n) (j : Fin m) :=
  eligibleTarget D i j (tailSignal D i j)

def tailRevenue (D : Market n m) (i : Fin n) (j : Fin m) := tailPrice D i j * tailTarget D i j

def tails (D : Market n m) := ∑ i, ∑ j, tailRevenue D i j

theorem tail_nn (D : Market n m) (i : Fin n) (j : Fin m) : 0 ≤ tailRevenue D i j := by
  have h : 0 ≤ tailPrice D i j := by
    unfold tailPrice eligiblePrice
    split
    · exact singleton_nn _ _ _ _
    · rfl
  exact mul_nonneg h (eligibleTarget_nn _ _ _ _)

def tailPlan (D : Market n m) : Posted.Plan D where
  price := tailPrice D
  target := tailTarget D
  price_nn i j := by
    unfold tailPrice eligiblePrice
    split
    · exact singleton_nn _ _ _ _
    · rfl
  target_nn i j := eligibleTarget_nn _ _ _ _
  target_le i j := by
    unfold tailPrice tailTarget eligiblePrice eligibleTarget
    split_ifs
    · rfl
    · exact (prob_unit _ _).1
  row i := (Finset.sum_le_sum fun j _ ↦ eligibleTarget_le D i j _).trans (high_row _ _)
  col j := (Finset.sum_le_sum fun i _ ↦ eligibleTarget_le D i j _).trans (high_col _ _)

theorem tail_max (D : Market n m) (i : Fin n) (j : Fin m) (x : Fin (D.supportSize i j)) :
    eligiblePrice D i j x * eligibleTarget D i j x ≤ tailRevenue D i j := by
  let _ : Nonempty (Fin (D.supportSize i j)) := ⟨(signalLaw D i j).exists_mass_pos.choose⟩
  exact VCG.argmax_ge (fun x ↦ eligiblePrice D i j x * eligibleTarget D i j x) x

theorem tail_test (D : Market n m) (i : Fin n) (j : Fin m) (x : ℝ) :
    x * (signalLaw D i j).prob (fun y ↦ high D i j y ∧ x ≤ singleton D i j y) ≤
      tailRevenue D i j := by
  let S := Finset.univ.filter (fun y ↦ high D i j y ∧ x ≤ singleton D i j y)
  by_cases h : S.Nonempty
  · obtain ⟨a, ha, hm⟩ := Finset.exists_min_image S (singleton D i j) h
    have ha' := (Finset.mem_filter.mp ha).2
    have he : (fun y ↦ high D i j y ∧ x ≤ singleton D i j y) =
        fun y ↦ singleton D i j a ≤ singleton D i j y := by
      funext y
      exact propext ⟨fun h ↦ hm y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),
        fun h ↦ ⟨ha'.1.trans_le h, ha'.2.trans h⟩⟩
    rw [he]
    exact (mul_le_mul_of_nonneg_right ha'.2 (prob_unit _ _).1).trans (by
      simpa only [eligiblePrice, eligibleTarget, ite_eq_left ha'.1] using tail_max D i j a)
  · have he (y : Fin (D.supportSize i j)) :
        ¬(high D i j y ∧ x ≤ singleton D i j y) := fun hy ↦
      h ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩⟩
    simpa [prob, indicator, he] using tail_nn D i j


theorem value_le_singletons (D : Market n m) (i : Fin n) (t : D.BidderType i)
    (S : Finset (Fin m)) :
    D.value i t S ≤ ∑ j ∈ S, D.value i t {j} := by
  induction S using Finset.induction_on with
  | empty => simp [D.value_empty]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, ← Finset.singleton_union]
    exact (D.value_subadditive _ _ _ _).trans (add_le_add_right ih _)

def lowVCG (D : Market n m) : ℝ :=
  marketMean D (fun t ↦ ∑ i, D.value i (t i) (bundle (VCG.best D t) i \ highs D t i))

theorem small_value (t : D.Profile) (i : Fin n) (y : D.BidderType i)
    (hy : VCG.small D t i y) {S : Finset (Fin m)}
    (hS : S ⊆ bundle (VCG.best D t) i) (hMatch : ∀ j ∈ S, t i j = y j) :
    D.value i (t i) S ≤ VCG.fee D t i + VCG.price D t i := by
  have h := (VCG.auction_dsic D).2 (update t i y) i (t i)
  simp only [VCG.auction, utility_det, update_self, update_invariant, update_eq_self] at h
  have ht := VCG.truthful (update t i y) i
  rw [update_self] at ht
  rw [ht] at h
  rw [D.value_local i _ _ S hMatch]
  refine (D.value_mono i y hS).trans ?_
  unfold VCG.small at hy
  linarith only [hy, h]

theorem pointwise_low (t : D.Profile) (i : Fin n) :
    D.value i (t i) (bundle (VCG.best D t) i \ highs D t i) ≤
      2 * (VCG.fee D t i + VCG.price D t i) + ∑ j, cutoff D i j *
        indicator (VCG.best D t j = some i ∧ VCG.missed D t i j) := by
  let S := bundle (VCG.best D t) i \ highs D t i
  let y := (VCG.witnesses D t i).1
  let z := (VCG.witnesses D t i).2
  let Y := S.filter (fun j ↦ t i j = y j)
  let Z := S.filter (fun j ↦ t i j = z j)
  let U := S.filter (fun j ↦ VCG.missed D t i j)
  have he : Y ∪ Z ∪ U = S := by
    ext j
    simp only [Y,Z,U,Finset.mem_union,Finset.mem_filter]
    change ((_ ∧ t i j = y j) ∨ (_ ∧ t i j = z j)) ∨ (_ ∧ t i j ≠ y j ∧ t i j ≠ z j) ↔ j ∈ S
    tauto
  obtain ⟨hy,hz,_⟩ := VCG.witness_spec t i
  have hY : D.value i (t i) Y ≤ VCG.fee D t i + VCG.price D t i :=
    small_value t i y hy (fun j hj ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).1)
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
  have hZ : D.value i (t i) Z ≤ VCG.fee D t i + VCG.price D t i :=
    small_value t i z hz (fun j hj ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).1)
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
  have hU : D.value i (t i) U ≤ ∑ j, cutoff D i j *
        indicator (VCG.best D t j = some i ∧ VCG.missed D t i j) := by
    refine (value_le_singletons D i (t i) U).trans ?_
    refine le_trans (b := ∑ j ∈ U, cutoff D i j *
      indicator (VCG.best D t j = some i ∧ VCG.missed D t i j)) ?_ ?_
    · refine Finset.sum_le_sum fun j hj ↦ ?_
      have hA := Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1
      have hM := (Finset.mem_filter.mp hj).2
      rw [show indicator (VCG.best D t j = some i ∧ VCG.missed D t i j) = 1 from
        ite_eq_left ⟨mem_bundle.mp hA.1,hM⟩, mul_one, ← singleton_eq D i j]
      exact low_le hA.2
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun j _ _ ↦
        mul_nonneg (cutoff_nn _ _ _) (indicator_nonneg _)
  change D.value i (t i) S ≤ _
  rw [← he]
  have h := D.value_subadditive i (t i) (Y ∪ Z) U
  have h' := D.value_subadditive i (t i) Y Z
  linarith only [h,h',hY,hZ,hU]

end DSICRevenueGap.Threshold
end
