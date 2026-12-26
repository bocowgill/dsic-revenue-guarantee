module

public import Proof.PostedMechanism

/-! # Revenue from sparse independent posted-price offers -/

@[expose] public section

open Finset Function
open scoped BigOperators

noncomputable section
namespace DSICRevenueGap.Posted


open Law
open scoped Classical
variable {n m : ℕ} {D : Market n m}

structure Plan (D : Market n m) where
  price : Prices n m
  target : Prices n m
  price_nn : ∀ i j, 0 ≤ price i j
  target_nn : ∀ i j, 0 ≤ target i j
  target_le : ∀ i j, target i j ≤ (signalLaw D i j).prob
    (fun x ↦ price i j ≤ singleton D i j x)
  row : ∀ i, ∑ j, target i j ≤ 1/4
  col : ∀ j, ∑ i, target i j ≤ 1/4

variable (P : Plan D)

def hiProb (i : Fin n) (j : Fin m) : ℝ :=
  (signalLaw D i j).prob (fun x ↦ P.price i j ≤ singleton D i j x)

def rate (i : Fin n) (j : Fin m) := P.target i j / hiProb P i j

theorem rate_unit (i : Fin n) (j : Fin m) : rate P i j ∈ Set.Icc (0 : ℝ) 1 := by
  have hh : 0 ≤ hiProb P i j := (prob_unit _ _).1
  refine ⟨div_nonneg (P.target_nn i j) hh, ?_⟩
  rcases hh.eq_or_lt with he | hp
  · simp [rate, ← he]
  · exact (div_le_one hp).mpr (P.target_le _ _)

theorem rate_exact (i : Fin n) (j : Fin m) : rate P i j * hiProb P i j = P.target i j := by
  by_cases h : hiProb P i j = 0
  · simp only [h, mul_zero]
    exact le_antisymm (P.target_nn _ _) (h ▸ P.target_le i j)
  · exact div_mul_cancel₀ _ h

def maskLaw : Law (Mask n m) :=
  pi fun i : Fin n ↦ pi fun j : Fin m ↦ bernoulli (rate P i j) (rate_unit P i j)

def jointLaw : Law (D.Profile × Mask n m) := (marketLaw D).prod (maskLaw P)

theorem mask_factor (i : Fin n) (j : Fin m) (f : Bool → ℝ) (g : Mask n m → ℝ)
    (hg : ∀ t x, g (update t i (update (t i) j x)) = g t) :
    (maskLaw P).mean (fun t ↦ f (t i j) * g t) =
      (bernoulli (rate P i j) (rate_unit P i j)).mean f * (maskLaw P).mean g := by
  let μ (i : Fin n) (j : Fin m) := bernoulli (rate P i j) (rate_unit P i j)
  change (pi fun i ↦ pi (μ i)).mean _ = (μ i j).mean f * (pi fun i ↦ pi (μ i)).mean g
  rw [mean_replace (fun i ↦ pi (μ i)) i (fun t ↦ f (t i j) * g t)]
  have he (t : Mask n m) : (pi (μ i)).mean (fun x ↦
      f (update t i x i j) * g (update t i x)) =
      (μ i j).mean f * (pi (μ i)).mean (fun x ↦ g (update t i x)) := by
    simp only [update_self]
    apply mean_pi_factor
    intro x r
    simpa only [update_self, Function.update_idem] using hg (update t i x) r
  simp_rw [he, mean_smul, ← mean_replace (fun i ↦ pi (μ i)) i g]

theorem mean_active_factor (i : Fin n) (j : Fin m) (g : D.Profile × Mask n m → ℝ)
    (ht : ∀ t o x, g (update t i (update (t i) j x), o) = g (t,o))
    (ho : ∀ t o x, g (t, update o i (update (o i) j x)) = g (t,o)) :
    (jointLaw P).mean (fun w ↦ indicator (active D P.price w.2 w.1 i j) * g w) =
      P.target i j * (jointLaw P).mean g := by
  have hf (t : D.Profile) :
      (maskLaw P).mean (fun o ↦ indicator (active D P.price o t i j) * g (t,o)) =
        rate P i j *
          (indicator (P.price i j ≤ singleton D i j (t i j)) *
            (maskLaw P).mean (fun o ↦ g (t,o))) := by
    simp only [active, indicator_and, mul_assoc]
    rw [mask_factor P i j (fun x ↦ indicator (x = true))
      (fun o ↦ indicator (P.price i j ≤ singleton D i j (t i j)) * g (t,o))
      (fun o x ↦ by rw [ho])]
    rw [mean_bernoulli, mean_smul]
    simp [indicator]
  rw [jointLaw, mean_prod, mean_prod]
  simp_rw [hf, mean_smul]
  have hh : (marketLaw D).mean (fun t ↦ indicator (P.price i j ≤ singleton D i j (t i j)) *
      (maskLaw P).mean (fun o ↦ g (t,o))) =
      hiProb P i j * (marketLaw D).mean (fun t ↦ (maskLaw P).mean fun o ↦ g (t,o)) :=
    mean_signal_factor D i j (fun x ↦ indicator (P.price i j ≤ singleton D i j x))
      (fun t ↦ (maskLaw P).mean (fun o ↦ g (t,o))) (fun t x ↦ congrArg _ (funext fun o ↦ ht t o x))
  rw [hh, ← mul_assoc, rate_exact]

theorem active_prob (i : Fin n) (j : Fin m) :
    (jointLaw P).prob (fun w ↦ active D P.price w.2 w.1 i j) = P.target i j := by
  have h := mean_active_factor P i j (fun _ ↦ 1) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  simpa only [prob, mul_one, mean_const] using h

theorem active_intersection (i : Fin n) (j : Fin m) (k : Fin n) (l : Fin m)
    (hne : (i,j) ≠ (k,l)) :
    (jointLaw P).prob (fun w ↦ active D P.price w.2 w.1 i j ∧ active D P.price w.2 w.1 k l) =
      P.target i j * P.target k l := by
  unfold prob
  simp only [indicator_and]
  rw [mean_active_factor P i j (fun w ↦ indicator (active D P.price w.2 w.1 k l))]
  · rw [← active_prob P k l]
    rfl
  · intro t o x
    simp only [active, coordinate_invariant i k j l hne]
  · intro t o x
    by_cases he : k = i
    · subst k
      have hn : l ≠ j := fun e ↦ hne (by rw [e])
      simp [active, hn]
    · simp [active, he]

def before (rev : Bool) (i : Fin n) := Finset.univ.filter (fun r ↦ earlier rev r i)

def rowMass (i : Fin n) (j : Fin m) := ∑ k ∈ Finset.univ.erase j, P.target i k

def colMass (rev : Bool) (i : Fin n) (j : Fin m) := ∑ r ∈ before rev i, P.target r j

theorem choice_credit (rev : Bool) (i : Fin n) (j : Fin m)
    (w : D.Profile × Mask n m) :
    indicator (active D P.price w.2 w.1 i j) -
      (∑ k ∈ Finset.univ.erase j,
        indicator (active D P.price w.2 w.1 i j ∧ active D P.price w.2 w.1 i k)) -
      (∑ r ∈ before rev i,
        indicator (active D P.price w.2 w.1 i j ∧ active D P.price w.2 w.1 r j)) ≤
      indicator (choice D rev P.price w.2 w.1 i = some j) := by
  by_cases ha : active D P.price w.2 w.1 i j
  · simp only [ha, true_and, show indicator True = 1 from ite_eq_left trivial]
    by_cases hr : ∃ k, k ≠ j ∧ active D P.price w.2 w.1 i k
    · obtain ⟨k,hne,hk⟩ := hr
      have hb : (1:ℝ) ≤ ∑ k ∈ Finset.univ.erase j, indicator (active D P.price w.2 w.1 i k) := by
        rw [← show indicator (active D P.price w.2 w.1 i k) = 1 from ite_eq_left hk]
        exact Finset.single_le_sum (fun _ _ ↦ indicator_nonneg _) (by simp [hne])
      have hn : 0 ≤ ∑ r ∈ before rev i, indicator (active D P.price w.2 w.1 r j) :=
        Finset.sum_nonneg fun _ _ ↦ indicator_nonneg _
      exact (by linarith only [hb,hn,indicator_nonneg (choice D rev P.price w.2 w.1 i = some j)])
    · by_cases hc : ∃ r, earlier rev r i ∧ active D P.price w.2 w.1 r j
      · obtain ⟨r,he,hr'⟩ := hc
        have hb : (1:ℝ) ≤ ∑ r ∈ before rev i, indicator (active D P.price w.2 w.1 r j) := by
          rw [← show indicator (active D P.price w.2 w.1 r j) = 1 from ite_eq_left hr']
          have hm : r ∈ before rev i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
          exact Finset.single_le_sum (f := fun r ↦ indicator (active D P.price w.2 w.1 r j))
            (fun _ _ ↦ indicator_nonneg _) hm
        have hn : 0 ≤ ∑ k ∈ Finset.univ.erase j, indicator (active D P.price w.2 w.1 i k) :=
          Finset.sum_nonneg fun _ _ ↦ indicator_nonneg _
        exact (by linarith only [hb,hn,indicator_nonneg (choice D rev P.price w.2 w.1 i = some j)])
      · have hh := unique_active_choice rev P.price w.2 w.1 i j ha
          (fun k h h' ↦ hr ⟨k,h,h'⟩) (fun r h h' ↦ hc ⟨r,h,h'⟩)
        have hn : 0 ≤ ∑ k ∈ Finset.univ.erase j, indicator (active D P.price w.2 w.1 i k) :=
          Finset.sum_nonneg fun _ _ ↦ indicator_nonneg _
        have hn' : 0 ≤ ∑ r ∈ before rev i, indicator (active D P.price w.2 w.1 r j) :=
          Finset.sum_nonneg fun _ _ ↦ indicator_nonneg _
        rw [show indicator (choice D rev P.price w.2 w.1 i = some j) = 1 from ite_eq_left hh]
        linarith
  · simpa [ha, indicator] using indicator_nonneg (choice D rev P.price w.2 w.1 i = some j)

theorem choice_prob_bound (rev : Bool) (i : Fin n) (j : Fin m) :
    P.target i j * (1 - rowMass P i j - colMass P rev i j) ≤
      (jointLaw P).prob (fun w ↦ choice D rev P.price w.2 w.1 i = some j) := by
  have h := mean_mono (jointLaw P) (choice_credit P rev i j)
  rw [mean_sub, mean_sub, mean_sum, mean_sum] at h
  change (jointLaw P).prob (fun w ↦ active D P.price w.2 w.1 i j) -
    (∑ k ∈ Finset.univ.erase j,
      (jointLaw P).prob (fun w ↦ active D P.price w.2 w.1 i j ∧ active D P.price w.2 w.1 i k)) -
    (∑ r ∈ before rev i,
      (jointLaw P).prob (fun w ↦ active D P.price w.2 w.1 i j ∧ active D P.price w.2 w.1 r j)) ≤ _ at h
  rw [active_prob] at h
  have hr : (∑ k ∈ Finset.univ.erase j,
      (jointLaw P).prob (fun w ↦ active D P.price w.2 w.1 i j ∧ active D P.price w.2 w.1 i k)) =
      P.target i j * rowMass P i j := by
    rw [rowMass, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ active_intersection _ _ _ _ _
      (fun he ↦ (Finset.mem_erase.mp hk).1 (congrArg Prod.snd he).symm)
  have hc : (∑ r ∈ before rev i,
      (jointLaw P).prob (fun w ↦ active D P.price w.2 w.1 i j ∧ active D P.price w.2 w.1 r j)) =
      P.target i j * colMass P rev i j := by
    rw [colMass, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r hr ↦ active_intersection _ _ _ _ _
      (fun he ↦ earlier_ne (Finset.mem_filter.mp hr).2 (congrArg Prod.fst he).symm)
  rw [hr,hc] at h
  simpa only [prob, mul_sub, mul_one] using h

theorem rowMass_le (i : Fin n) (j : Fin m) : rowMass P i j ≤ 1/4 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun k _ _ ↦
    P.target_nn i k).trans (P.row i)

theorem colMass_add (i : Fin n) (j : Fin m) :
    colMass P false i j + colMass P true i j ≤ 1/4 := by
  unfold colMass before
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun r _ ↦ ?_).trans (P.col j)
  rcases lt_trichotomy r i with h | rfl | h
  · simp [earlier, h, not_lt_of_ge h.le]
  · simpa [earlier] using P.target_nn r j
  · simp [earlier, h, not_lt_of_ge h.le]

def expected (rev : Bool) : ℝ :=
  (maskLaw P).mean (fun o ↦ (auction D rev P.price o).revenue)

theorem expected_eq (rev : Bool) : expected P rev =
    ∑ i, ∑ j, P.price i j * (jointLaw P).prob
      (fun w ↦ choice D rev P.price w.2 w.1 i = some j) := by
  have e (o : Mask n m) : (auction D rev P.price o).revenue =
      marketMean D (fun t ↦ ∑ i, ∑ j, P.price i j *
        indicator (choice D rev P.price o t i = some j)) := by
    change marketMean D (fun t ↦ ∑ i, price D rev P.price o t i) = _
    simp only [price_eq_sum]
  unfold expected
  simp_rw [e]
  rw [← mean_comm (marketLaw D) (maskLaw P) (fun t o ↦ ∑ i, ∑ j, P.price i j *
      indicator (choice D rev P.price o t i = some j))]
  rw [← mean_prod (marketLaw D) (maskLaw P) (fun w ↦ ∑ i, ∑ j,
    P.price i j * indicator (choice D rev P.price w.2 w.1 i = some j))]
  change (jointLaw P).mean _ = _
  rw [mean_sum (jointLaw P) _ (fun i w ↦ ∑ j, P.price i j *
      indicator (choice D rev P.price w.2 w.1 i = some j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [mean_sum (jointLaw P) _ (fun j w ↦ P.price i j *
      indicator (choice D rev P.price w.2 w.1 i = some j))]
  exact Finset.sum_congr rfl fun _ _ ↦ mean_smul _ _ _

def credit (rev : Bool) (i : Fin n) (j : Fin m) :=
  P.price i j * (P.target i j * (1 - rowMass P i j - colMass P rev i j))

theorem expected_ge (rev : Bool) :
    (∑ i, ∑ j, credit P rev i j) ≤ expected P rev := by
  rw [expected_eq]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (choice_prob_bound P rev i j) (P.price_nn i j)

theorem average_credit (i : Fin n) (j : Fin m) :
    (5/4:ℝ) * (P.price i j * P.target i j) ≤ credit P false i j + credit P true i j := by
  have h : (5/4:ℝ) ≤ (1 - rowMass P i j - colMass P false i j) +
      (1 - rowMass P i j - colMass P true i j) := by
    linarith [rowMass_le P i j, colMass_add P i j]
  have he := mul_le_mul_of_nonneg_left h (mul_nonneg (P.price_nn i j) (P.target_nn i j))
  unfold credit
  linarith only [he]

end DSICRevenueGap.Posted
end
