module

public import Proof.VcgFees

/-! # A deterministic posted-price rule for a given offer mask -/

@[expose] public section

open Finset Function
open scoped BigOperators

noncomputable section
namespace DSICRevenueGap.Posted


open Law
open scoped Classical
variable {n m : ℕ} {D : Market n m}

abbrev Mask (n m : ℕ) := Fin n → Fin m → Bool
abbrev Prices (n m : ℕ) := Fin n → Fin m → ℝ

def earlier (rev : Bool) (r i : Fin n) : Prop := if rev then i < r else r < i

theorem earlier_ne {rev : Bool} {r i : Fin n} (h : earlier rev r i) : r ≠ i := by
  cases rev <;> simp [earlier] at h
  · exact ne_of_lt h
  · exact ne_of_gt h

theorem earlier_total (rev : Bool) {i r : Fin n} (h : i ≠ r) :
    earlier rev i r ∨ earlier rev r i := by
  cases rev <;> simp [earlier, lt_or_gt_of_ne h, (lt_or_gt_of_ne h.symm)]

def active (D : Market n m) (b : Prices n m) (o : Mask n m) (t : D.Profile)
    (i : Fin n) (j : Fin m) :=
  o i j = true ∧ b i j ≤ singleton D i j (t i j)

def available (D : Market n m) (rev : Bool) (b : Prices n m) (o : Mask n m) (t : D.Profile)
    (i : Fin n) (j : Fin m) :=
  o i j = true ∧ ∀ r, earlier rev r i → ¬ active D b o t r j

theorem available_update (rev : Bool) (b : Prices n m) (o : Mask n m) (t : D.Profile)
    (i : Fin n) (r : D.BidderType i) (j : Fin m) :
    available D rev b o (update t i r) i j ↔ available D rev b o t i j := by
  simp only [available, active]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro k
  by_cases h : earlier rev k i
  · simp [h, Function.update_of_ne (earlier_ne h)]
  · simp [h]

def score (D : Market n m) (rev : Bool) (b : Prices n m) (o : Mask n m)
    (t : D.Profile) (i : Fin n) (x : D.BidderType i) (j : Option (Fin m)) : ℝ :=
  match j with
  | none => 0
  | some j => if available D rev b o t i j then singleton D i j (x j) - b i j else -1

def choice (D : Market n m) (rev : Bool) (b : Prices n m) (o : Mask n m)
    (t : D.Profile) (i : Fin n) :=
  let f := score D rev b o t i (t i)
  let k := VCG.argmax f
  if h : ∃ j, f (some j) = f k then some h.choose else k

theorem choice_best (rev : Bool) (b : Prices n m) (o : Mask n m)
    (t : D.Profile) (i : Fin n) (j : Option (Fin m)) :
    score D rev b o t i (t i) j ≤ score D rev b o t i (t i) (choice D rev b o t i) :=
  by
    unfold choice
    dsimp only
    split
    · rename_i h
      rw [h.choose_spec]
      exact VCG.argmax_ge _ _
    · exact VCG.argmax_ge _ _

theorem choice_valid {rev : Bool} {b : Prices n m} {o : Mask n m} {t : D.Profile}
    {i : Fin n} {j : Fin m} (h : choice D rev b o t i = some j) :
    available D rev b o t i j ∧ active D b o t i j := by
  have hb := choice_best rev b o t i none
  rw [h, score, score] at hb
  split at hb
  · rename_i h'
    exact ⟨h', h'.1, sub_nonneg.mp hb⟩
  · norm_num at hb

theorem choice_unique {rev : Bool} {b : Prices n m} {o : Mask n m} {t : D.Profile}
    {i r : Fin n} {j : Fin m} (h : choice D rev b o t i = some j)
    (h' : choice D rev b o t r = some j) : i = r := by
  by_contra ne
  rcases earlier_total rev ne with h₁ | h₂
  · exact (choice_valid h').1.2 i h₁ (choice_valid h).2
  · exact (choice_valid h).1.2 r h₂ (choice_valid h').2

def allocation (D : Market n m) (rev : Bool) (b : Prices n m) (o : Mask n m)
    (t : D.Profile) : Allocation n m :=
  fun j ↦ if h : ∃ i, choice D rev b o t i = some j then some h.choose else none

theorem alloc_iff {rev : Bool} {b : Prices n m} {o : Mask n m} {t : D.Profile}
    {i : Fin n} {j : Fin m} :
    allocation D rev b o t j = some i ↔ choice D rev b o t i = some j := by
  unfold allocation
  split
  · rename_i h
    simp only [Option.some.injEq]
    exact ⟨fun e ↦ e ▸ h.choose_spec, fun he ↦ choice_unique h.choose_spec he⟩
  · rename_i h
    constructor
    · intro e
      cases e
    · intro h'
      exact (h ⟨i,h'⟩).elim

theorem bundle_eq (rev : Bool) (b : Prices n m) (o : Mask n m)
    (t : D.Profile) (i : Fin n) :
    bundle (allocation D rev b o t) i =
      (choice D rev b o t i).elim ∅ (fun j ↦ {j}) := by
  ext j
  rw [mem_bundle, alloc_iff]
  cases choice D rev b o t i <;> simp [eq_comm]

def price (D : Market n m) (rev : Bool) (b : Prices n m) (o : Mask n m)
    (t : D.Profile) (i : Fin n) : ℝ :=
  (choice D rev b o t i).elim 0 (b i)

def auction (D : Market n m) (rev : Bool) (b : Prices n m) (o : Mask n m) : Mechanism D :=
  deterministic (allocation D rev b o) (price D rev b o)

theorem util_eq (rev : Bool) (b : Prices n m) (o : Mask n m)
    (t : D.Profile) (i : Fin n) (r x : D.BidderType i) :
    (auction D rev b o).utility i x (update t i r) =
      score D rev b o t i x (choice D rev b o (update t i r) i) := by
  rw [auction, utility_det, bundle_eq, price]
  cases h : choice D rev b o (update t i r) i with
  | none => simp [score, D.value_empty]
  | some j =>
    have hj := (available_update rev b o t i r j).mp (choice_valid h).1
    simp [score, hj, singleton_eq]

theorem auction_dsic (D : Market n m) (rev : Bool) (b : Prices n m) (o : Mask n m) :
    (auction D rev b o).IsDSICAdmissible := by
  have ht (t : D.Profile) (i : Fin n) :
      (auction D rev b o).utility i (t i) t =
        score D rev b o t i (t i) (choice D rev b o t i) := by
    simpa only [Function.update_eq_self] using util_eq rev b o t i (t i) (t i)
  constructor
  · intro t i
    rw [ht]
    exact choice_best rev b o t i none
  · intro t i r
    rw [ht, util_eq]
    exact choice_best rev b o t i _

theorem price_eq_sum (rev : Bool) (b : Prices n m) (o : Mask n m)
    (t : D.Profile) (i : Fin n) :
    price D rev b o t i = ∑ j, b i j * indicator (choice D rev b o t i = some j) := by
  unfold price
  cases choice D rev b o t i with
  | none => simp [indicator]
  | some j =>
    rw [Finset.sum_eq_single j]
    · simp [indicator]
    · intro k _ h; simp [indicator, h.symm]
    · simp


theorem unique_active_choice (rev : Bool) (b : Prices n m) (o : Mask n m) (t : D.Profile)
    (i : Fin n) (j : Fin m) (ha : active D b o t i j)
    (hr : ∀ k, k ≠ j → ¬active D b o t i k)
    (hc : ∀ r, earlier rev r i → ¬active D b o t r j) :
    choice D rev b o t i = some j := by
  have hj : 0 ≤ score D rev b o t i (t i) (some j) := by
    rw [score, ite_eq_left ⟨ha.1,hc⟩]
    exact sub_nonneg.mpr ha.2
  have hi (k : Fin m) (hk : k ≠ j) : score D rev b o t i (t i) (some k) < 0 := by
    simp only [score]
    split
    · rename_i h
      exact sub_neg.mpr (lt_of_not_ge fun hh ↦ hr k hk ⟨h.1,hh⟩)
    · norm_num
  have hb : 0 ≤ score D rev b o t i (t i) (VCG.argmax (score D rev b o t i (t i))) :=
    hj.trans (VCG.argmax_ge _ (some j))
  cases h : VCG.argmax (score D rev b o t i (t i)) with
  | none =>
    have hv := VCG.argmax_ge (score D rev b o t i (t i)) (some j)
    rw [h, score] at hv
    have he : score D rev b o t i (t i) (some j) = 0 := le_antisymm hv hj
    have hsome : ∃ k, score D rev b o t i (t i) (some k) =
      score D rev b o t i (t i) (VCG.argmax (score D rev b o t i (t i))) := ⟨j, by rw [h, score, he]⟩
    rw [choice, dite_eq_left hsome, Option.some.injEq]
    refine by_contra fun he' ↦ ?_
    have hh := hi hsome.choose he'
    rw [hsome.choose_spec, h, score] at hh
    exact (lt_irrefl _ hh)
  | some k =>
    have he : k = j := by
      by_contra hk
      rw [h] at hb
      exact (hi k hk).not_ge hb
    subst k
    have hsome : ∃ k, score D rev b o t i (t i) (some k) =
      score D rev b o t i (t i) (VCG.argmax (score D rev b o t i (t i))) := ⟨j, by rw [h]⟩
    rw [choice, dite_eq_left hsome, Option.some.injEq]
    refine by_contra fun he' ↦ ?_
    have hh := hi hsome.choose he'
    rw [hsome.choose_spec, h] at hh
    exact hh.not_ge hj

end DSICRevenueGap.Posted
end
