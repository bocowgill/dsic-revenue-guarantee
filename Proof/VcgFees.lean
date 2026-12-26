module

public import Proof.AuctionBase

/-! # VCG with a median participation fee -/

@[expose] public section

open Finset Function
open scoped BigOperators

noncomputable section
namespace DSICRevenueGap.VCG


open Law
open scoped Classical
variable {n m : ℕ} {D : Market n m}

theorem alloc_nonempty (n m : ℕ) : Nonempty (Allocation n m) := ⟨fun _ ↦ none⟩

def argmax {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) : α :=
  (Finset.exists_max_image Finset.univ f Finset.univ_nonempty).choose

theorem argmax_ge {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (x : α) :
    f x ≤ f (argmax f) :=
  (Finset.exists_max_image Finset.univ f Finset.univ_nonempty).choose_spec.2 x
    (Finset.mem_univ x)

def best (D : Market n m) (t : D.Profile) : Allocation n m :=
  argmax (welfare D t)

theorem optimal (D : Market n m) (t : D.Profile) (a : Allocation n m) :
    welfare D t a ≤ welfare D t (best D t) := argmax_ge _ _

def others (D : Market n m) (t : D.Profile) (i : Fin n) (a : Allocation n m) :=
  ∑ k ∈ Finset.univ.erase i, D.value k (t k) (bundle a k)

theorem welfare_split (t : D.Profile) (i : Fin n) (a : Allocation n m) :
    welfare D t a = D.value i (t i) (bundle a i) + others D t i a :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm

def outside (D : Market n m) (t : D.Profile) (i : Fin n) :=
  others D t i (argmax (others D t i))

theorem others_le (t : D.Profile) (i : Fin n) (a : Allocation n m) :
    others D t i a ≤ outside D t i := argmax_ge _ _

theorem others_update (t : D.Profile) (i : Fin n) (x : D.BidderType i) :
    others D (update t i x) i = others D t i := by
  funext a
  apply Finset.sum_congr rfl
  intro k hk
  rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]

@[simp] theorem outside_update (t : D.Profile) (i : Fin n) (x : D.BidderType i) :
    outside D (update t i x) i = outside D t i := by rw [outside, others_update, ← outside]

def without (a : Allocation n m) (i : Fin n) : Allocation n m :=
  fun j ↦ if a j = some i then none else a j

theorem without_other (a : Allocation n m) {i k : Fin n} (hk : k ≠ i) :
    bundle (without a i) k = bundle a k := by
  ext j
  simp only [mem_bundle, without]
  split_ifs with h
  · simp [h, hk.symm]
  · rfl

theorem without_self (a : Allocation n m) (i : Fin n) : bundle (without a i) i = ∅ := by
  ext j
  simp [without]

theorem outside_le_best (t : D.Profile) (i : Fin n) :
    outside D t i ≤ welfare D t (best D t) := by
  let a := argmax (others D t i)
  have h : welfare D t (without a i) = outside D t i := by
    rw [welfare_split t i, without_self, D.value_empty, zero_add]
    unfold outside
    exact Finset.sum_congr rfl fun k hk ↦ by rw [without_other _ (Finset.mem_erase.mp hk).1]
  rw [← h]
  exact optimal _ _ _

def price (D : Market n m) (t : D.Profile) (i : Fin n) :=
  outside D t i - others D t i (best D t)

def surplus (D : Market n m) (t : D.Profile) (i : Fin n) :=
  welfare D t (best D t) - outside D t i

theorem price_nn (t : D.Profile) (i : Fin n) : 0 ≤ price D t i :=
  sub_nonneg.mpr (others_le _ _ _)

theorem surplus_nn (t : D.Profile) (i : Fin n) : 0 ≤ surplus D t i :=
  sub_nonneg.mpr (outside_le_best _ _)

def auction (D : Market n m) : Mechanism D := deterministic (best D) (price D)

theorem deviation (t : D.Profile) (i : Fin n) (x : D.BidderType i) :
    D.value i (t i) (bundle (best D (update t i x)) i) - price D (update t i x) i =
      welfare D t (best D (update t i x)) - outside D t i := by
  rw [price, outside_update, others_update, welfare_split t i]
  ring

theorem truthful (t : D.Profile) (i : Fin n) :
    D.value i (t i) (bundle (best D t) i) - price D t i = surplus D t i := by
  simpa only [Function.update_eq_self, surplus] using deviation t i (t i)

theorem auction_dsic (D : Market n m) : (auction D).IsDSICAdmissible := by
  constructor
  · intro t i
    rw [auction, utility_det, truthful]
    exact surplus_nn _ _
  · intro t i x
    rw [auction, utility_det, utility_det, deviation, truthful, surplus]
    exact sub_le_sub_right (optimal _ _ _) _

def fee (D : Market n m) (t : D.Profile) (i : Fin n) : ℝ :=
  let f := fun x ↦ surplus D (update t i x) i
  f ((rowLaw D i).quantile f (show (1/2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)).choose

theorem fee_accept (t : D.Profile) (i : Fin n) :
    1/2 ≤ (rowLaw D i).prob (fun x ↦ fee D t i ≤ surplus D (update t i x) i) :=
  ((rowLaw D i).quantile (fun x ↦ surplus D (update t i x) i) (show (1/2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)).choose_spec.2

theorem fee_reject (t : D.Profile) (i : Fin n) :
    1/2 ≤ (rowLaw D i).prob (fun x ↦ surplus D (update t i x) i ≤ fee D t i) := by
  have h := ((rowLaw D i).quantile (fun x ↦ surplus D (update t i x) i)
    (show (1/2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)).choose_spec.1
  change (rowLaw D i).prob (fun x ↦ fee D t i < surplus D (update t i x) i) ≤ 1/2 at h
  have he : (fun x ↦ surplus D (update t i x) i ≤ fee D t i) =
      fun x ↦ ¬ fee D t i < surplus D (update t i x) i := funext fun _ ↦ propext not_lt.symm
  rw [he, prob_not]
  linarith

theorem fee_nn (t : D.Profile) (i : Fin n) : 0 ≤ fee D t i := surplus_nn _ _

@[simp] theorem fee_update (t : D.Profile) (i : Fin n) (x : D.BidderType i) :
    fee D (update t i x) i = fee D t i := by simp [fee]

def accept (D : Market n m) (t : D.Profile) (i : Fin n) :=
  fee D t i ≤ surplus D t i

def feeAllocation (D : Market n m) (t : D.Profile) : Allocation n m :=
  fun j ↦ (best D t j).filter (fun i ↦ decide (accept D t i))

theorem fee_bundle (t : D.Profile) (i : Fin n) :
    bundle (feeAllocation D t) i = if accept D t i then bundle (best D t) i else ∅ := by
  ext j
  unfold feeAllocation
  by_cases h : accept D t i
  · simp [h, Option.filter_eq_some_iff]
  · simp [h, Option.filter_eq_some_iff]

def feePrice (D : Market n m) (t : D.Profile) (i : Fin n) :=
  if accept D t i then price D t i + fee D t i else 0

def feeAuction (D : Market n m) : Mechanism D := deterministic (feeAllocation D) (feePrice D)

theorem fee_util (t : D.Profile) (i : Fin n) (r : D.BidderType i) :
    (feeAuction D).utility i (t i) (update t i r) =
      if accept D (update t i r) i then
        welfare D t (best D (update t i r)) - outside D t i - fee D t i else 0 := by
  rw [feeAuction, utility_det, fee_bundle, feePrice]
  split_ifs
  · rw [← sub_sub, fee_update, deviation]
  · simp [D.value_empty]

theorem fee_truth (t : D.Profile) (i : Fin n) :
    (feeAuction D).utility i (t i) t = max 0 (surplus D t i - fee D t i) := by
  have he := fee_util t i (t i)
  rw [Function.update_eq_self] at he
  rw [he, accept, ← surplus]
  split_ifs with h
  · exact (max_eq_right (sub_nonneg.mpr h)).symm
  · exact (max_eq_left (sub_nonpos.mpr (le_of_not_ge h))).symm

theorem fee_dsic (D : Market n m) : (feeAuction D).IsDSICAdmissible := by
  constructor
  · intro t i
    rw [fee_truth]
    exact le_max_left _ _
  · intro t i r
    rw [fee_truth, fee_util]
    split_ifs
    · exact (sub_le_sub_right (sub_le_sub_right (optimal _ _ _) _) _).trans (le_max_right _ _)
    · exact le_max_left _ _

theorem fee_le_payment (t : D.Profile) (i : Fin n) :
    indicator (accept D t i) * fee D t i ≤ feePrice D t i := by
  unfold feePrice indicator
  split
  · simp [price_nn]
  · simp

theorem mean_fee_bound (D : Market n m) (i : Fin n) :
    (1/2 : ℝ) * marketMean D (fun t ↦ fee D t i) ≤
      marketMean D (fun t ↦ feePrice D t i) := by
  rw [← mean_smul]
  refine le_trans (b := marketMean D (fun t ↦ indicator (accept D t i) * fee D t i)) ?_
    (mean_mono _ fun t ↦ fee_le_payment t i)
  conv_rhs => rw [mean_rows D i]
  refine mean_mono _ fun t ↦ ?_
  simp only [accept, fee_update, mean, ← mul_assoc]
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (fee_accept t i) (fee_nn t i)

def small (D : Market n m) (t : D.Profile) (i : Fin n) (x : D.BidderType i) :=
  surplus D (update t i x) i ≤ fee D t i

theorem small_update (t : D.Profile) (i : Fin n) (x : D.BidderType i) :
    small D (update t i x) i = small D t i := by
  funext r
  simp [small]

theorem witness_exists (t : D.Profile) (i : Fin n) :
    ∃ a : D.BidderType i × D.BidderType i,
      small D t i a.1 ∧ small D t i a.2 ∧
      Witness.gap (small D t i) (small D t i) (t i) = Witness.miss (t i) a.1 a.2 := by
  have h : ∃ x, small D t i x := Witness.exists_of_prob_pos (lt_of_lt_of_le (by norm_num) (fee_reject t i))
  obtain ⟨y,hy,z,hz,he⟩ := Witness.attains h h (t i)
  exact ⟨(y,z), hy, hz, he⟩

def witnesses (D : Market n m) (t : D.Profile) (i : Fin n) :=
  (witness_exists (D := D) t i).choose

theorem witness_spec (t : D.Profile) (i : Fin n) :
    small D t i (witnesses D t i).1 ∧ small D t i (witnesses D t i).2 ∧
    Witness.gap (small D t i) (small D t i) (t i) =
      Witness.miss (t i) (witnesses D t i).1 (witnesses D t i).2 :=
  (witness_exists t i).choose_spec

def missed (D : Market n m) (t : D.Profile) (i : Fin n) (j : Fin m) :=
  t i j ≠ (witnesses D t i).1 j ∧ t i j ≠ (witnesses D t i).2 j

theorem mean_missed (D : Market n m) (i : Fin n) :
    marketMean D (fun t ↦ ∑ j, indicator (missed D t i j)) ≤ 1 := by
  rw [← (marketLaw D).mean_const 1, mean_rows D i]
  refine mean_mono _ fun t ↦ ?_
  have he (x : D.BidderType i) : (∑ j, indicator (missed D (update t i x) i j)) =
      Witness.gap (small D t i) (small D t i) x := by
    change Witness.miss (update t i x i) (witnesses D (update t i x) i).1
      (witnesses D (update t i x) i).2 = _
    rw [← (witness_spec (update t i x) i).2.2, small_update, update_self]
  simp_rw [he]
  exact Witness.half_cover _ _ (fee_reject t i)

def unmet (D : Market n m) (i : Fin n) (j : Fin m) :=
  marketProb D (fun t ↦ best D t j = some i ∧ missed D t i j)

theorem unmet_nn (D : Market n m) (i : Fin n) (j : Fin m) : 0 ≤ unmet D i j :=
  (prob_unit _ _).1

theorem unmet_row (D : Market n m) (i : Fin n) : ∑ j, unmet D i j ≤ 1 := by
  change (∑ j, (marketLaw D).mean (fun t ↦ indicator (best D t j = some i ∧ missed D t i j))) ≤ 1
  rw [← mean_sum (marketLaw D) _ (fun j t ↦ indicator (best D t j = some i ∧ missed D t i j))]
  refine (mean_mono _ fun t ↦ Finset.sum_le_sum fun j _ ↦ ?_).trans (mean_missed D i)
  by_cases h : best D t j = some i
  · simp [h]
  · simpa [h, indicator] using indicator_nonneg (missed D t i j)

theorem unmet_col (D : Market n m) (j : Fin m) : ∑ i, unmet D i j ≤ 1 := by
  change (∑ i, (marketLaw D).mean (fun t ↦ indicator (best D t j = some i ∧ missed D t i j))) ≤ 1
  rw [← mean_sum (marketLaw D) _ (fun i t ↦ indicator (best D t j = some i ∧ missed D t i j)),
    ← (marketLaw D).mean_const 1]
  refine mean_mono _ fun t ↦ ?_
  cases best D t j with
  | none => simp [indicator]
  | some i =>
    rw [Finset.sum_eq_single i]
    · exact indicator_le_one _
    · intro k _ hk
      simp [hk.symm, indicator]
    · simp

end DSICRevenueGap.VCG
end
