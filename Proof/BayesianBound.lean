module

public import Proof.ScalarMenu

/-! # Bayesian payments through discounted scalar menus -/

@[expose] public section

open Finset Function
open scoped BigOperators

noncomputable section
namespace DSICRevenueGap.Bayesian


open Law Threshold Scalar
open scoped Classical
variable {n m : ℕ} {D : Market n m}

def interim (M : Mechanism D) (i : Fin n) (r : D.BidderType i) (f : Allocation n m → ℝ) :=
  marketMean D (fun t ↦ (draw M (update t i r)).mean f)

def payment (M : Mechanism D) (i : Fin n) (r : D.BidderType i) :=
  marketMean D (fun t ↦ M.payment (update t i r) i)

theorem interim_mono (M : Mechanism D) (i : Fin n) (r : D.BidderType i)
    {f g : Allocation n m → ℝ} (h : ∀ a, f a ≤ g a) : interim M i r f ≤ interim M i r g :=
  mean_mono _ fun _ ↦ mean_mono _ h

@[simp] theorem interim_const (M : Mechanism D) (i : Fin n) (r : D.BidderType i) (c : ℝ) :
    interim M i r (fun _ ↦ c) = c := by simp [interim]

@[simp] theorem interim_add (M : Mechanism D) (i : Fin n) (r : D.BidderType i)
    (f g : Allocation n m → ℝ) :
    interim M i r (fun x ↦ f x + g x) = interim M i r f + interim M i r g := by
  simp only [interim, mean_add]

@[simp] theorem interim_smul (M : Mechanism D) (i : Fin n) (r : D.BidderType i)
    (c : ℝ) (f : Allocation n m → ℝ) :
    interim M i r (fun x ↦ c * f x) = c * interim M i r f := by
  simp only [interim, mean_smul]

theorem interim_zero_le (M : Mechanism D) (i : Fin n) (r : D.BidderType i)
    {f : Allocation n m → ℝ} (hf : ∀ a, 0 ≤ f a) : 0 ≤ interim M i r f := by
  rw [← interim_const M i r 0]
  exact interim_mono _ _ _ hf

theorem interimUtility_eq (M : Mechanism D) (i : Fin n) (x r : D.BidderType i) :
    M.interimUtility i x r =
      interim M i r (fun a ↦ D.value i x (bundle a i)) - payment M i r := by
  change marketMean D (fun t ↦ M.utility i x (update t i r)) = _
  simp only [utility_eq, mean_sub, interim, payment]

theorem payment_mean (M : Mechanism D) (i : Fin n) :
    (rowLaw D i).mean (payment M i) = marketMean D (fun t ↦ M.payment t i) := by
  unfold payment
  exact (mean_comm _ _ _).trans (mean_rows D i (fun t ↦ M.payment t i)).symm

def quantity (M : Mechanism D) (i : Fin n) (j : Fin m) (r : D.BidderType i) :=
  interim M i r (fun a ↦ indicator (a j = some i))

theorem quantity_unit (M : Mechanism D) (i : Fin n) (j : Fin m) (r : D.BidderType i) :
    quantity M i j r ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨interim_zero_le _ _ _ fun _ ↦ indicator_nonneg _, ?_⟩
  rw [← interim_const M i r 1]
  exact interim_mono _ _ _ fun _ ↦ indicator_le_one _

def menuQ (M : Mechanism D) (i : Fin n) (j : Fin m) :=
  fun r : Option (D.BidderType i) ↦ r.elim 0 (quantity M i j)

def menuP (M : Mechanism D) (i : Fin n) :=
  fun r : Option (D.BidderType i) ↦ r.elim 0 (fun s ↦ payment M i s / 5)

def report (M : Mechanism D) (i : Fin n) (j : Fin m) (v : ℝ) :=
  VCG.argmax fun r ↦ v * menuQ M i j r - menuP M i r

theorem report_opt (M : Mechanism D) (i : Fin n) (j : Fin m) (v : ℝ)
    (r : Option (D.BidderType i)) :
    v * menuQ M i j r - menuP M i r ≤
      v * menuQ M i j (report M i j v) - menuP M i (report M i j v) :=
  VCG.argmax_ge (fun r ↦ v * menuQ M i j r - menuP M i r) r

def menu (M : Mechanism D) (i : Fin n) (j : Fin m) : Menu where
  alloc x := menuQ M i j (report M i j x)
  charge x := menuP M i (report M i j x)
  alloc_nn x := by
    cases report M i j x with
    | none => rfl
    | some r => exact (quantity_unit M i j r).1
  alloc_le x := by
    cases report M i j x with
    | none => exact zero_le_one
    | some r => exact (quantity_unit M i j r).2
  participate x := by
    have h := report_opt M i j x none
    change x * 0 - 0 ≤ _ at h
    linarith
  incentive x y := report_opt M i j x (report M i j y)

def residual (M : Mechanism D) (i : Fin n) (j : Fin m) (x : D.BidderType i) :=
  interim M i x (fun a ↦ D.value i x ((bundle a i).erase j))

theorem lower_value (D : Market n m) (i : Fin n) (j : Fin m) (x : D.BidderType i)
    (a : Allocation n m) :
    singleton D i j (x j) * indicator (a j = some i) ≤ D.value i x (bundle a i) := by
  rw [singleton_eq]
  by_cases h : a j = some i
  · simpa [indicator,h] using
      D.value_mono i x (Finset.singleton_subset_iff.mpr (mem_bundle.mpr h))
  · simpa [indicator,h] using val_nn D i x (bundle a i)

theorem upper_value (D : Market n m) (i : Fin n) (j : Fin m) (x : D.BidderType i)
    (a : Allocation n m) :
    D.value i x (bundle a i) ≤ singleton D i j (x j) * indicator (a j = some i) +
      D.value i x ((bundle a i).erase j) := by
  rw [singleton_eq]
  by_cases h : a j = some i
  · have he : {j} ∪ (bundle a i).erase j = bundle a i := by
      rw [Finset.singleton_union, Finset.insert_erase (mem_bundle.mpr h)]
    simpa only [he, indicator, ite_eq_left h, mul_one] using
      D.value_subadditive i x {j} ((bundle a i).erase j)
  · simp [indicator, h]

theorem payment_scalar (M : Mechanism D) (hM : M.IsBICAdmissible)
    (i : Fin n) (j : Fin m) (x : D.BidderType i) :
    payment M i x ≤ (5/4:ℝ) * residual M i j x +
      5 * (menu M i j).charge (singleton D i j (x j)) := by
  let v := singleton D i j (x j)
  let r := report M i j v
  have h₁ : M.interimUtility i x x ≤ v * quantity M i j x + residual M i j x - payment M i x := by
    rw [interimUtility_eq]
    apply sub_le_sub_right
    exact (interim_mono M i x (fun a ↦ upper_value D i j x a)).trans_eq
      (by simp only [v, quantity, residual, interim_add, interim_smul])
  have h₂ : v * menuQ M i j r - 5 * menuP M i r ≤ M.interimUtility i x x := by
    cases h : r with
    | none =>
      simpa [menuQ,menuP,h] using hM.1 i x
    | some y =>
      refine le_trans (b := M.interimUtility i x y) ?_ (hM.2 i x y)
      rw [interimUtility_eq]
      have hh := interim_mono M i y (fun a ↦ lower_value D i j x a)
      simp only [interim_smul] at hh
      change v * quantity M i j y ≤ _ at hh
      simp only [menuQ, menuP, Option.elim]
      linarith only [hh]
  have h₃ := report_opt M i j v (some x)
  change v * quantity M i j x - payment M i x / 5 ≤
    v * menuQ M i j r - menuP M i r at h₃
  change payment M i x ≤ (5/4:ℝ) * residual M i j x + 5 * menuP M i r
  linarith only [h₁,h₂,h₃]

def highRow (D : Market n m) (i : Fin n) (x : D.BidderType i) : Finset (Fin m) :=
  Finset.univ.filter (fun j ↦ high D i j (x j))

def favorite (D : Market n m) (i : Fin n) (x : D.BidderType i) : Option (Fin m) :=
  if h : (highRow D i x).Nonempty then
    some ((Finset.exists_max_image (highRow D i x) (fun j ↦ singleton D i j (x j)) h).choose)
  else none

theorem favorite_spec (D : Market n m) (i : Fin n) (x : D.BidderType i) :
    match favorite D i x with
    | none => highRow D i x = ∅
    | some j => j ∈ highRow D i x ∧ ∀ k ∈ highRow D i x,
        singleton D i k (x k) ≤ singleton D i j (x j) := by
  by_cases h : (highRow D i x).Nonempty
  · rw [favorite, dite_eq_left h]
    exact (Finset.exists_max_image _ _ h).choose_spec
  · rw [favorite, dite_eq_right h]
    exact Finset.not_nonempty_iff_eq_empty.mp h

theorem mem_highRow {i : Fin n} {x : D.BidderType i} {j : Fin m} :
    j ∈ highRow D i x ↔ high D i j (x j) := by simp [highRow]

def otherHit (D : Market n m) (i : Fin n) (x : D.BidderType i) (j : Fin m) :=
  high D i j (x j) ∧ favorite D i x ≠ some j

def otherValue (D : Market n m) (i : Fin n) (x : D.BidderType i) :=
  ∑ j, singleton D i j (x j) * indicator (otherHit D i x j)

def core (M : Mechanism D) (i : Fin n) (x : D.BidderType i) :=
  interim M i x (fun a ↦ D.value i x (bundle a i \ highRow D i x))

theorem core_nn (M : Mechanism D) (i : Fin n) (x : D.BidderType i) : 0 ≤ core M i x :=
  interim_zero_le _ _ _ (fun _ ↦ val_nn _ _ _ _)

theorem otherValue_nn (D : Market n m) (i : Fin n) (x : D.BidderType i) :
    0 ≤ otherValue D i x :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (singleton_nn _ _ _ _) (indicator_nonneg _)

theorem residual_le (M : Mechanism D) (i : Fin n) (j : Fin m) (x : D.BidderType i)
    (hj : favorite D i x = some j) :
    residual M i j x ≤ core M i x + otherValue D i x := by
  rw [core, ← interim_const M i x (otherValue D i x), ← interim_add]
  apply interim_mono
  intro a
  let S := bundle a i \ highRow D i x
  let T := (highRow D i x).erase j
  have hst : (bundle a i).erase j ⊆ S ∪ T := by
    intro k hk
    have hb := Finset.mem_erase.mp hk
    by_cases h : k ∈ highRow D i x
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hb.1,h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb.2,h⟩)
  refine ((D.value_mono i x hst).trans (D.value_subadditive i x S T)).trans ?_
  apply add_le_add_right
  refine (value_le_singletons D i x T).trans ?_
  refine le_trans (b := ∑ k ∈ T, singleton D i k (x k) * indicator (otherHit D i x k)) ?_ ?_
  · refine Finset.sum_le_sum fun k hk ↦ ?_
    have h := Finset.mem_erase.mp hk
    have hhit : otherHit D i x k := ⟨mem_highRow.mp h.2, by simp [hj,h.1.symm]⟩
    rw [show indicator (otherHit D i x k) = 1 from ite_eq_left hhit, mul_one, singleton_eq]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun k _ _ ↦
      mul_nonneg (singleton_nn _ _ _ _) (indicator_nonneg _)

def scalarReceipts (M : Mechanism D) (i : Fin n) (x : D.BidderType i) :=
  ∑ j, indicator (high D i j (x j)) * max 0 ((menu M i j).charge (singleton D i j (x j)))

theorem scalarReceipts_nn (M : Mechanism D) (i : Fin n) (x : D.BidderType i) :
    0 ≤ scalarReceipts M i x :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (indicator_nonneg _) (le_max_left _ _)

theorem payment_core_tail (M : Mechanism D) (hM : M.IsBICAdmissible)
    (i : Fin n) (x : D.BidderType i) :
    payment M i x ≤ (5/4:ℝ) * (core M i x + otherValue D i x) + 5 * scalarReceipts M i x := by
  have hs := favorite_spec D i x
  cases he : favorite D i x with
  | none =>
    rw [he] at hs
    have h := hM.1 i x
    rw [interimUtility_eq, sub_nonneg] at h
    have hw : core M i x = interim M i x (fun a ↦ D.value i x (bundle a i)) := by simp [core, hs]
    rw [← hw] at h
    linarith only [h, core_nn M i x, otherValue_nn D i x, scalarReceipts_nn M i x]
  | some j =>
    rw [he] at hs
    have hpay := payment_scalar M hM i j x
    have hres := residual_le M i j x he
    have hscalar : (menu M i j).charge (singleton D i j (x j)) ≤ scalarReceipts M i x := by
      refine (le_max_right (0:ℝ) _).trans ?_
      rw [← one_mul (max 0 _), ← show indicator (high D i j (x j)) = 1 from
        ite_eq_left (mem_highRow.mp hs.1)]
      exact Finset.single_le_sum (f := fun k ↦ indicator (high D i k (x k)) *
        max 0 ((menu M i k).charge (singleton D i k (x k))))
        (fun _ _ ↦ mul_nonneg (indicator_nonneg _) (le_max_left _ _))
        (Finset.mem_univ j)
    linarith only [hpay,hres,hscalar]

theorem other_witness {i : Fin n} {x : D.BidderType i} {j : Fin m}
    (h : otherHit D i x j) :
    ∃ k ∈ Finset.univ.erase j, high D i k (x k) ∧ singleton D i j (x j) ≤ singleton D i k (x k) := by
  have hs := favorite_spec D i x
  cases he : favorite D i x with
  | none =>
    rw [he] at hs
    have hj : j ∈ highRow D i x := mem_highRow.mpr h.1
    rw [hs] at hj
    exact (Finset.notMem_empty j hj).elim
  | some k =>
    rw [he] at hs
    have hk : k ≠ j := fun hj ↦ h.2 (hj ▸ he)
    exact ⟨k, Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩, mem_highRow.mp hs.1,
      hs.2 j (mem_highRow.mpr h.1)⟩

def lossTerm (D : Market n m) (i : Fin n) (j k : Fin m) (x : D.BidderType i) :=
  indicator (high D i j (x j)) *
    (singleton D i j (x j) * indicator
      (high D i k (x k) ∧ singleton D i j (x j) ≤ singleton D i k (x k)))

theorem otherValue_le (D : Market n m) (i : Fin n) (x : D.BidderType i) :
    otherValue D i x ≤ ∑ j, ∑ k ∈ Finset.univ.erase j, lossTerm D i j k x := by
  apply Finset.sum_le_sum
  intro j _
  have hn (k : Fin m) : 0 ≤ lossTerm D i j k x :=
    mul_nonneg (indicator_nonneg _) (mul_nonneg (singleton_nn _ _ _ _) (indicator_nonneg _))
  by_cases h : otherHit D i x j
  · obtain ⟨k,hk,hk'⟩ := other_witness h
    refine le_trans (b := lossTerm D i j k x) ?_ (Finset.single_le_sum (fun r _ ↦ hn r) hk)
    simp [h, hk', h.1, lossTerm, indicator]
  · rw [show indicator (otherHit D i x j) = 0 from ite_eq_right h, mul_zero]
    exact Finset.sum_nonneg fun k _ ↦ hn k

theorem loss_mean (D : Market n m) (i : Fin n) (j k : Fin m) (hjk : j ≠ k) :
    (rowLaw D i).mean (lossTerm D i j k) ≤ highProb D i j * tailRevenue D i k := by
  change (pi (fun l ↦ signalLaw D i l)).mean (lossTerm D i j k) ≤ _
  rw [mean_replace (fun l ↦ signalLaw D i l) k]
  have he (x : D.BidderType i) :
      (signalLaw D i k).mean (fun r ↦ lossTerm D i j k (update x k r)) ≤
      indicator (high D i j (x j)) * tailRevenue D i k := by
    simp only [lossTerm, update_of_ne hjk, update_self, mean_smul]
    exact mul_le_mul_of_nonneg_left
      (tail_test D i k (singleton D i j (x j))) (indicator_nonneg _)
  refine (mean_mono _ he).trans_eq ?_
  rw [show (fun x : D.BidderType i ↦ indicator (high D i j (x j)) * tailRevenue D i k) =
    (fun x ↦ tailRevenue D i k * indicator (high D i j (x j))) from funext fun _ ↦ mul_comm _ _,
    mean_smul, mean_pi_eval (fun l ↦ signalLaw D i l) j (fun y ↦ indicator (high D i j y))]
  exact mul_comm _ _

theorem row_other_bound (D : Market n m) (i : Fin n) :
    (rowLaw D i).mean (otherValue D i) ≤ (1/4:ℝ) * ∑ k, tailRevenue D i k := by
  refine (mean_mono _ (otherValue_le D i)).trans ?_
  rw [mean_sum (rowLaw D i) _ (fun j x ↦ ∑ k ∈ Finset.univ.erase j, lossTerm D i j k x)]
  refine le_trans (b := ∑ j, highProb D i j * ∑ k, tailRevenue D i k) ?_ ?_
  · apply Finset.sum_le_sum
    intro j _
    rw [mean_sum]
    refine (Finset.sum_le_sum (fun k hk ↦ loss_mean D i j k
      (Finset.mem_erase.mp hk).1.symm)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun k _ _ ↦ tail_nn D i k))
      (high_unit D i j).1
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (high_row D i) (Finset.sum_nonneg fun k _ ↦ tail_nn D i k)

theorem row_scalar_bound (M : Mechanism D) (i : Fin n) :
    (rowLaw D i).mean (scalarReceipts M i) ≤ ∑ j, tailRevenue D i j := by
  unfold scalarReceipts
  rw [mean_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  change (pi (fun k ↦ signalLaw D i k)).mean _ ≤ _
  rw [mean_pi_eval (fun k ↦ signalLaw D i k) j (fun x ↦ indicator (high D i j x) *
    max 0 ((menu M i j).charge (singleton D i j x)))]
  exact Menu.tail_bound (menu M i j) (signalLaw D i j) (singleton D i j)
    (cutoff_nn _ _ _) (tail_nn _ _ _) fun z hz ↦ by
      have he : (fun a ↦ high D i j a ∧ z ≤ singleton D i j a) =
        fun a ↦ z ≤ singleton D i j a := funext fun a ↦
          propext ⟨And.right, fun h ↦ ⟨hz.trans_le h,h⟩⟩
      simpa only [he] using tail_test D i j z

def lowWelfare (D : Market n m) (t : D.Profile) (a : Allocation n m) :=
  ∑ i, D.value i (t i) (bundle a i \ highs D t i)

def maxLow (D : Market n m) (t : D.Profile) :=
  lowWelfare D t (VCG.argmax (lowWelfare D t))

def coreCap (D : Market n m) := marketMean D (maxLow D)

theorem low_le_max (D : Market n m) (t : D.Profile) (a : Allocation n m) :
    lowWelfare D t a ≤ maxLow D t := VCG.argmax_ge (lowWelfare D t) a

theorem core_mean (M : Mechanism D) (i : Fin n) :
    (rowLaw D i).mean (core M i) =
      marketMean D (fun t ↦ (draw M t).mean (fun a ↦ D.value i (t i) (bundle a i \ highs D t i))) := by
  unfold core interim
  refine (mean_comm _ _ _).trans ?_
  rw [mean_rows D i (fun t ↦ (draw M t).mean (fun a ↦ D.value i (t i) (bundle a i \ highs D t i)))]
  simp only [highs, highRow, update_self]

theorem core_total_bound (M : Mechanism D) :
    (∑ i, (rowLaw D i).mean (core M i)) ≤ coreCap D := by
  simp only [core_mean]
  let f (i : Fin n) (t : D.Profile) (a : Allocation n m) := D.value i (t i) (bundle a i \ highs D t i)
  change (∑ i, (marketLaw D).mean (fun t ↦ (draw M t).mean (f i t))) ≤ coreCap D
  rw [← mean_sum]
  apply mean_mono
  intro t
  rw [← mean_sum (draw M t), ← (draw M t).mean_const (maxLow D t)]
  exact mean_mono _ (low_le_max D t)

theorem bic_core_tail (D : Market n m) :
    optimalBICRevenue D ≤ (5/4:ℝ) * coreCap D + (85/16:ℝ) * tails D := by
  apply bic_le_of_all
  intro M hM
  rw [revenue_eq]
  simp_rw [← payment_mean]
  have h (i : Fin n) := mean_mono (rowLaw D i) (payment_core_tail M hM i)
  have h' := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h i
  simp only [mean_add, mean_smul, Finset.sum_add_distrib, ← Finset.mul_sum] at h'
  have ho := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ row_other_bound D i
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ row_scalar_bound M i
  rw [← Finset.mul_sum] at ho
  change (∑ i, (rowLaw D i).mean (otherValue D i)) ≤ 1/4 * tails D at ho
  change (∑ i, (rowLaw D i).mean (scalarReceipts M i)) ≤ tails D at hs
  linarith only [h', ho, hs, core_total_bound M]

end DSICRevenueGap.Bayesian
end
