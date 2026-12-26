module

public import Proof.Thresholds

/-! # A tail bound for the payments of a finite scalar menu -/

@[expose] public section

open Finset Function
open scoped BigOperators

noncomputable section
namespace DSICRevenueGap.Scalar


open Law
open scoped Classical

/-- The allocations and signed payments selected from a scalar menu at each value. -/
structure Menu where
  alloc : ℝ → ℝ
  charge : ℝ → ℝ
  alloc_nn : ∀ x, 0 ≤ alloc x
  alloc_le : ∀ x, alloc x ≤ 1
  participate : ∀ x, charge x ≤ x * alloc x
  incentive : ∀ x y, x * alloc y - charge y ≤ x * alloc x - charge x

theorem Menu.monotone (M : Menu) : Monotone M.alloc := by
  intro x y hxy
  rcases hxy.eq_or_lt with h | h
  · exact h ▸ le_rfl
  · by_contra! hn
    have a := M.incentive x y
    have b := M.incentive y x
    nlinarith only [a,b,mul_pos (sub_pos.mpr h) (sub_pos.mpr hn)]

theorem Menu.increment (M : Menu) (x y : ℝ) :
    M.charge y ≤ M.charge x + y * (M.alloc y - M.alloc x) := by
  linarith only [M.incentive y x]

/-- A monotone allocation can be written as a sum of nonnegative increments.
    At every listed value, the payment is bounded by the prices of the increments already won. -/
theorem Menu.increments (M : Menu) (S : Finset ℝ) (hs : ∀ x ∈ S, 0 ≤ x) :
    ∃ w : ℝ → ℝ, (∀ x, 0 ≤ w x) ∧
      ∑ x ∈ S, w x ≤ 1 ∧
      (∀ x ∈ S, M.alloc x = ∑ z ∈ S.filter (fun y ↦ y ≤ x), w z) ∧
      ∀ x ∈ S, M.charge x ≤ ∑ z ∈ S.filter (fun y ↦ y ≤ x), z * w z := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · let y := S.max' hn
      let T := S.erase y
      have hy : y ∈ S := Finset.max'_mem _ _
      have hT : T ⊂ S := Finset.erase_ssubset hy
      obtain ⟨w, hnneg, _, ha, hp⟩ := ih T hT (fun x hx ↦ hs x (Finset.mem_erase.mp hx).2)
      let q := ∑ x ∈ T, w x
      have hw : ∀ x ∈ T, x < y := fun x hx ↦
        lt_of_le_of_ne (Finset.le_max' _ _ (Finset.mem_erase.mp hx).2) (Finset.mem_erase.mp hx).1
      have hq : q ≤ M.alloc y := by
        by_cases hT' : T.Nonempty
        · let x := T.max' hT'
          have hx : x ∈ T := Finset.max'_mem _ _
          have he : T.filter (fun z ↦ z ≤ x) = T :=
            Finset.filter_eq_self.mpr (fun z hz ↦ Finset.le_max' _ _ hz)
          exact (by rw [ha x hx, he] : q = M.alloc x).le.trans (M.monotone (hw x hx).le)
        · simp only [Finset.not_nonempty_iff_eq_empty.mp hT', q, Finset.sum_empty]
          exact M.alloc_nn _
      let w' (x : ℝ) := if x = y then M.alloc y - q else w x
      have hwy : w' y = M.alloc y - q := by simp [w']
      have hw' (x : ℝ) (hx : x ∈ T) : w' x = w x := by simp [w', (hw x hx).ne]
      have hsum : (∑ x ∈ S, w' x) = M.alloc y := by
        rw [← Finset.add_sum_erase _ w' hy, hwy]
        change M.alloc y - q + (∑ x ∈ T, w' x) = M.alloc y
        rw [Finset.sum_congr rfl hw', sub_add_cancel]
      have hfilter (x : ℝ) (hx : x ∈ T) :
          S.filter (fun z ↦ z ≤ x) = T.filter (fun z ↦ z ≤ x) := by
        ext z
        simp only [T, Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun h ↦ ⟨⟨fun he ↦ (hw x hx).not_ge (he ▸ h.2),h.1⟩,h.2⟩,
          fun h ↦ ⟨h.1.2,h.2⟩⟩
      refine ⟨w', fun x ↦ by
        unfold w'; split
        · exact sub_nonneg.mpr hq
        · exact hnneg x,
        hsum.trans_le (M.alloc_le _), ?_, ?_⟩
      · intro x hx
        by_cases h : x = y
        · subst x
          rw [Finset.filter_eq_self.mpr (fun z hz ↦ Finset.le_max' _ _ hz), hsum]
        · have hx' := Finset.mem_erase.mpr ⟨h,hx⟩
          rw [hfilter x hx', Finset.sum_congr rfl (fun z hz ↦ hw' z (Finset.mem_filter.mp hz).1)]
          exact ha x hx'
      · intro x hx
        by_cases h : x = y
        · subst x
          rw [Finset.filter_eq_self.mpr (fun z hz ↦ Finset.le_max' _ _ hz),
            ← Finset.add_sum_erase _ (fun z ↦ z * w' z) hy, hwy]
          change M.charge y ≤ y * (M.alloc y - q) + ∑ x ∈ T, x * w' x
          rw [Finset.sum_congr rfl (fun z hz ↦ congrArg (z * ·) (hw' z hz))]
          by_cases hT' : T.Nonempty
          · let x := T.max' hT'
            have hx := Finset.max'_mem T hT'
            have he : T.filter (fun z ↦ z ≤ x) = T :=
              Finset.filter_eq_self.mpr (fun z hz ↦ Finset.le_max' _ _ hz)
            have hpay := hp x hx
            rw [he] at hpay
            have hq' : q = M.alloc x := (by rw [ha x hx, he])
            rw [hq']
            linarith only [M.increment x y, hpay]
          · simp only [Finset.not_nonempty_iff_eq_empty.mp hT', q, Finset.sum_empty, sub_zero, add_zero]
            exact M.participate _
        · have hx' := Finset.mem_erase.mpr ⟨h,hx⟩
          rw [hfilter x hx', Finset.sum_congr rfl (fun z hz ↦
            congrArg (z * ·) (hw' z (Finset.mem_filter.mp hz).1))]
          exact hp x hx'
    · have he := Finset.not_nonempty_iff_eq_empty.mp hn
      rw [he]
      exact ⟨fun _ ↦ 0, fun _ ↦ le_rfl, by simp, by simp, by simp⟩

/-- Payments on a high tail are bounded even if menu transfers are signed. -/
theorem Menu.tail_bound {α : Type*} [Fintype α] (M : Menu) (μ : Law α)
    (f : α → ℝ) {h R : ℝ} (hh : 0 ≤ h) (hR : 0 ≤ R)
    (ht : ∀ z, h < z → z * μ.prob (fun a ↦ z ≤ f a) ≤ R) :
    μ.mean (fun a ↦ indicator (h < f a) * max 0 (M.charge (f a))) ≤ R := by
  let S := (Finset.univ.image f).filter fun x ↦ h < x
  obtain ⟨w, hw, hsum, _, hpay⟩ := M.increments S
    (fun x hx ↦ hh.trans (Finset.mem_filter.mp hx).2.le)
  have hn (x : ℝ) (hx : x ∈ S) : 0 ≤ x * w x :=
    mul_nonneg (hh.trans (Finset.mem_filter.mp hx).2.le) (hw x)
  refine le_trans (b := μ.mean (fun a ↦ ∑ z ∈ S, (z * w z) * indicator (z ≤ f a))) ?_ ?_
  · refine mean_mono _ fun a ↦ ?_
    by_cases ha : h < f a
    · have hmem : f a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ _), ha⟩
      rw [show indicator (h < f a) = 1 from ite_eq_left ha, one_mul]
      have he : (∑ z ∈ S.filter (fun z ↦ z ≤ f a), z * w z) =
          ∑ z ∈ S, z * w z * indicator (z ≤ f a) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun z _ ↦ by by_cases hz : z ≤ f a <;> simp [indicator,hz]
      rw [← he]
      exact max_le (Finset.sum_nonneg (fun z hz ↦ hn z (Finset.mem_filter.mp hz).1)) (hpay _ hmem)
    · rw [show indicator (h < f a) = 0 from ite_eq_right ha, zero_mul]
      exact Finset.sum_nonneg fun z hz ↦ mul_nonneg (hn z hz) (indicator_nonneg _)
  · rw [mean_sum]
    simp only [mean_smul]
    have hc (z : ℝ) (hz : z ∈ S) :
        z * w z * μ.mean (fun a ↦ indicator (z ≤ f a)) ≤ R * w z := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (ht z (Finset.mem_filter.mp hz).2) (hw z)
    exact (Finset.sum_le_sum hc).trans (by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hsum hR).trans_eq (mul_one _))

end DSICRevenueGap.Scalar
end
