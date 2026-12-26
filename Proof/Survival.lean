module

public import Proof.Coupling

/-! # Survival of low items after removing high signals -/

@[expose] public section

open Finset Function
open scoped BigOperators

noncomputable section
namespace DSICRevenueGap.Core


open Law Threshold
open scoped Classical
variable {n m : ℕ} {D : Market n m}

def cleanRow (z : Mask n m) (i : Fin n) := ∀ j, z i j = false

def safeItems (z : Mask n m) : Finset (Fin m) :=
  Finset.univ.filter (fun j ↦ ∀ i, z i j = false)

def rivalsSafe (z : Mask n m) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun j ↦ ∀ r, r ≠ i → z r j = false)

theorem safe_eq_of_clean {z : Mask n m} {i : Fin n} (h : cleanRow z i) :
    safeItems z = rivalsSafe z i := by
  ext j
  simp only [safeItems,rivalsSafe,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · exact fun h' r _ ↦ h' r
  · intro h' r
    by_cases he : r = i
    · subst r
      exact h j
    · exact h' r he

theorem rivalsSafe_update (z : Mask n m) (i : Fin n) (x : Fin m → Bool) :
    rivalsSafe (update z i x) i = rivalsSafe z i := by
  ext j
  simp only [rivalsSafe,Finset.mem_filter,Finset.mem_univ,true_and]
  exact forall_congr' fun r ↦ by
    by_cases hr : r ≠ i
    · simp [hr]
    · simp [hr]

theorem flag_true_prob (D : Market n m) (i : Fin n) (j : Fin m) :
    (flagLaw D i j).prob (· = true) = highProb D i j := by
  unfold flagLaw prob
  rw [mean_bernoulli]
  simp [indicator]

theorem cleanRow_prob (D : Market n m) (i : Fin n) :
    3/4 ≤ (flagMarket D).prob (fun z ↦ cleanRow z i) := by
  have H := prob_union_bound (pi (flagLaw D i)) Finset.univ (fun j z ↦ z j = true)
  have hs (j : Fin m) :
      (pi (flagLaw D i)).prob (fun z ↦ z j = true) = highProb D i j :=
    (mean_pi_eval (flagLaw D i) j (fun b ↦ indicator (b = true))).trans (flag_true_prob _ _ _)
  simp_rw [hs] at H
  have he : cleanRow (n := n) (m := m) = fun z i ↦ ¬(∃ j ∈ Finset.univ, z i j = true) := by
    funext z i
    apply propext
    constructor
    · intro hr ⟨j,_,hj⟩
      rw [hr j] at hj
      cases hj
    · intro h j
      cases h' : z i j with
      | false => rfl
      | true => exact (h ⟨j,Finset.mem_univ _,h'⟩).elim
  change 3/4 ≤ (pi fun i ↦ pi (flagLaw D i)).mean (fun z ↦ indicator (∀ j, z i j = false))
  rw [mean_pi_eval (fun i ↦ pi (flagLaw D i)) i (fun x ↦ indicator (∀ j, x j = false))]
  change _ ≤ (pi (flagLaw D i)).prob (fun x ↦ ∀ j, x j = false)
  have h' : (fun x : Fin m → Bool ↦ ∀ j, x j = false) =
      fun x ↦ ¬(∃ j ∈ Finset.univ, x j = true) := by
    funext x
    simpa only [cleanRow] using congrFun (congrFun he (fun _ ↦ x)) i
  rw [h', prob_not]
  linarith [high_row D i]

def colLaw (D : Market n m) (j : Fin m) : Law (Fin n → Bool) :=
  pi fun i ↦ flagLaw D i j

def freeExcept (i : Fin n) (x : Fin n → Bool) : Bool :=
  decide (∀ r, r ≠ i → x r = false)

def survival (D : Market n m) (i : Fin n) (j : Fin m) : Law Bool :=
  (colLaw D j).push (freeExcept i)

theorem survival_low (D : Market n m) (i : Fin n) (j : Fin m) :
    3/4 ≤ (survival D i j).mass true := by
  have h := prob_union_bound (colLaw D j) Finset.univ (fun r x ↦ x r = true)
  have hh (r : Fin n) : (colLaw D j).prob (fun x ↦ x r = true) = highProb D r j :=
    (mean_pi_eval (fun r ↦ flagLaw D r j) r (fun b ↦ indicator (b = true))).trans
      (flag_true_prob _ _ _)
  simp_rw [hh] at h
  have he : 3/4 ≤ (colLaw D j).prob (fun x ↦ ¬(∃ r ∈ Finset.univ, x r = true)) := by
    rw [prob_not]
    linarith [high_col D j]
  refine he.trans (prob_mono _ fun x hx ↦ ?_)
  unfold freeExcept
  rw [decide_eq_true_eq]
  intro r _
  cases hr : x r with
  | false => rfl
  | true => exact (hx ⟨r,Finset.mem_univ _,hr⟩).elim

def sample (S : Finset (Fin m)) (x : Fin m → Bool) := S.filter (fun j ↦ x j = true)

def fair (m : ℕ) : Law (Fin m → Bool) :=
  pi fun _ ↦ bernoulli (1/2) (by constructor <;> norm_num)

theorem fair_flip (m : ℕ) : (fair m).push (fun x j ↦ !(x j)) = fair m := by
  unfold fair
  rw [push_pi (fun _ : Fin m ↦ bernoulli (1/2) (by constructor <;> norm_num))
    (fun _ x ↦ !x)]
  congr 1
  funext j
  apply Law_ext
  intro b
  change (bernoulli (1/2:ℝ) _).mean (fun x ↦ indicator ((!x) = b)) =
    if b = true then 1/2 else 1-1/2
  cases b <;> simp [mean_bernoulli, indicator] <;> norm_num

theorem fair_value (D : Market n m) (i : Fin n) (t : D.BidderType i)
    (S : Finset (Fin m)) :
    (1/2:ℝ) * D.value i t S ≤ (fair m).mean (fun x ↦ D.value i t (sample S x)) := by
  have h (x : Fin m → Bool) : sample S x ∪ sample S (fun j ↦ !(x j)) = S := by
    ext j
    cases he : x j <;> simp [sample,he]
  have hh := mean_mono (fair m) (fun x ↦ h x ▸
    D.value_subadditive i t (sample S x) (sample S (fun j ↦ !(x j))))
  rw [mean_const, mean_add] at hh
  have he : (fair m).mean (fun x ↦ D.value i t (sample S (fun j ↦ !(x j)))) =
      (fair m).mean (fun x ↦ D.value i t (sample S x)) := by
    exact (mean_push (fair m) (fun x j ↦ !(x j)) (fun x ↦ D.value i t (sample S x))).symm.trans
      (congrArg (fun μ ↦ μ.mean (fun x ↦ D.value i t (sample S x))) (fair_flip m))
  rw [he] at hh
  linarith only [hh]

theorem survival_value (D : Market n m) (i : Fin n) (t : D.BidderType i)
    (S : Finset (Fin m)) :
    (1/2:ℝ) * D.value i t S ≤ (flagMarket D).mean (fun z ↦ D.value i t (S ∩ rivalsSafe z i)) := by
  let μ := pi (survival D i)
  let f := fun x : Fin m → Bool ↦ D.value i t (sample S x)
  have hμ : (flagMarket D).push (fun z j ↦ freeExcept i (fun r ↦ z r j)) = μ := by
    have he : (flagMarket D).push (Equiv.piComm (fun (_ : Fin n) (_ : Fin m) ↦ Bool)) =
        pi (colLaw D) := push_transpose (flagLaw D)
    change (flagMarket D).push ((fun x j ↦ freeExcept i (x j)) ∘
      Equiv.piComm (fun (_ : Fin n) (_ : Fin m) ↦ Bool)) = μ
    rw [← push_comp, he, push_pi (colLaw D) (fun _ ↦ freeExcept i)]
    rfl
  have hpush : (flagMarket D).mean (fun z ↦ D.value i t (S ∩ rivalsSafe z i)) = μ.mean f := by
    have he (z : Mask n m) :
        S ∩ rivalsSafe z i = sample S (fun j ↦ freeExcept i (fun r ↦ z r j)) := by
      ext j
      simp [rivalsSafe, sample, freeExcept]
    simp_rw [he]
    change (flagMarket D).mean (f ∘ (fun z j ↦ freeExcept i (fun r ↦ z r j))) = _
    rw [← mean_push, hμ]
  rw [hpush]
  refine (fair_value D i t S).trans ?_
  have hq (j : Fin m) : (survival D i j).mass true ∈ Set.Icc (0:ℝ) 1 := by
    rw [← mean_eq_mass]
    exact prob_unit _ _
  have hpid : μ = pi (fun j ↦ bernoulli ((survival D i j).mass true) (hq j)) := by
    unfold μ
    congr 1
    funext j
    exact bernoulli_ident _
  rw [hpid, fair]
  refine bernoulli_pi_mono _ _ _ _ (fun j ↦ (by norm_num : (1/2:ℝ) ≤ 3/4).trans (survival_low _ _ _))
    f fun x y hxy ↦ D.value_mono _ _ ?_
  intro j hj
  simp only [sample,Finset.mem_filter] at hj ⊢
  exact ⟨hj.1,hxy j hj.2⟩

theorem retained_value (D : Market n m) (i : Fin n) (t : D.BidderType i)
    (S : Finset (Fin m)) :
    (3/8:ℝ) * D.value i t S ≤
      (flagMarket D).mean (fun z ↦ indicator (cleanRow z i) * D.value i t (S ∩ safeItems z)) := by
  have he (z : Mask n m) :
      indicator (cleanRow z i) * D.value i t (S ∩ safeItems z) =
      indicator (cleanRow z i) * D.value i t (S ∩ rivalsSafe z i) := by
    by_cases h : cleanRow z i
    · rw [safe_eq_of_clean h]
    · simp [indicator,h]
  simp_rw [he]
  have hh := mean_pi_factor (fun i ↦ pi (flagLaw D i)) i
    (fun x ↦ indicator (∀ j, x j = false)) (fun z ↦ D.value i t (S ∩ rivalsSafe z i))
    (fun z x ↦ by rw [rivalsSafe_update])
  change ((flagMarket D).mean fun z ↦ indicator (cleanRow z i) *
    D.value i t (S ∩ rivalsSafe z i)) =
      (pi (flagLaw D i)).prob (fun x ↦ ∀ j, x j = false) *
        (flagMarket D).mean (fun z ↦ D.value i t (S ∩ rivalsSafe z i)) at hh
  rw [hh]
  have hclean : 3/4 ≤ (pi (flagLaw D i)).prob (fun x ↦ ∀ j, x j = false) :=
    (cleanRow_prob D i).trans_eq
      (mean_pi_eval (fun i ↦ pi (flagLaw D i)) i (fun x ↦ indicator (∀ j, x j = false)))
  exact (show (3/8:ℝ) * D.value i t S = (3/4:ℝ) * ((1/2:ℝ) * D.value i t S) by ring).le.trans
    (mul_le_mul hclean (survival_value D i t S) (by positivity [val_nn D i t S]) (by linarith))

end DSICRevenueGap.Core
end
