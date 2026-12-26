module

public import Proof.MarketModel

/-! # Finite probability laws and independent coordinates -/

@[expose] public section

open Finset Function
open scoped BigOperators Classical

noncomputable section
namespace DSICRevenueGap


/-- A probability law given by nonnegative real weights on a finite type. -/
structure Law (α : Type*) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

namespace Law

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

def mean (μ : Law α) (f : α → ℝ) : ℝ := ∑ a, μ.mass a * f a

def indicator (s : Prop) : ℝ := @ite ℝ s (Classical.propDecidable s) 1 0

def prob (μ : Law α) (p : α → Prop) : ℝ := μ.mean fun a ↦ indicator (p a)

theorem mean_mono (μ : Law α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    μ.mean f ≤ μ.mean g :=
  Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h a) (μ.nonneg a)

@[simp] theorem mean_const (μ : Law α) (c : ℝ) : μ.mean (fun _ ↦ c) = c := by
  rw [mean, ← Finset.sum_mul, μ.total, one_mul]

theorem mean_nonneg (μ : Law α) {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ μ.mean f :=
  Finset.sum_nonneg fun a _ ↦ mul_nonneg (μ.nonneg a) (h a)

@[simp] theorem mean_add (μ : Law α) (f g : α → ℝ) :
    μ.mean (fun x ↦ f x + g x) = μ.mean f + μ.mean g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

@[simp] theorem mean_sub (μ : Law α) (f g : α → ℝ) :
    μ.mean (fun x ↦ f x - g x) = μ.mean f - μ.mean g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

@[simp] theorem mean_smul (μ : Law α) (c : ℝ) (f : α → ℝ) :
    μ.mean (fun x ↦ c * f x) = c * μ.mean f := by
  simp only [mean, Finset.mul_sum, mul_left_comm]

theorem mean_sum {ι : Type*} (μ : Law α) (s : Finset ι) (f : ι → α → ℝ) :
    μ.mean (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.mean (f i) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

def ofPMF (μ : PMF α) : Law α where
  mass a := (μ a).toReal
  nonneg _ := ENNReal.toReal_nonneg
  total := by
    have h : (∑ a, μ a) = 1 := by simpa only [tsum_fintype] using μ.tsum_coe
    rw [← ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top μ a), h, ENNReal.toReal_one]

def prod (μ : Law α) (ν : Law β) : Law (α × β) where
  mass a := μ.mass a.1 * ν.mass a.2
  nonneg a := mul_nonneg (μ.nonneg a.1) (ν.nonneg a.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ν.total, mul_one, μ.total]

theorem mean_prod (μ : Law α) (ν : Law β) (f : α × β → ℝ) :
    (μ.prod ν).mean f = μ.mean (fun a ↦ ν.mean (fun b ↦ f (a,b))) := by
  simp only [mean, Fintype.sum_prod_type, prod, Finset.mul_sum, mul_assoc]

def pi {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : ι → Type*} [∀ i, Fintype (τ i)]
    (μ : ∀ i, Law (τ i)) : Law (∀ i, τ i) where
  mass x := ∏ i, (μ i).mass (x i)
  nonneg x := Finset.prod_nonneg fun i _ ↦ (μ i).nonneg (x i)
  total := by
    rw [← Fintype.prod_sum]
    simp only [total, Finset.prod_const_one]

theorem mean_pi_product {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : ι → Type*} [∀ i, Fintype (τ i)]
    (μ : ∀ i, Law (τ i)) (f : ∀ i, τ i → ℝ) :
    (pi μ).mean (fun x ↦ ∏ i, f i (x i)) = ∏ i, (μ i).mean (f i) := by
  simp only [mean, pi, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem mean_split {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : ι → Type*}
    [∀ i, Fintype (τ i)] (μ : ∀ i, Law (τ i)) (i : ι) (f : (∀ j, τ j) → ℝ) :
    (pi μ).mean f =
      (μ i).mean (fun a ↦ (pi fun j : {j // j ≠ i} ↦ μ j).mean fun r ↦
        f ((Equiv.piSplitAt i τ).symm (a,r))) := by
  let e := Equiv.piSplitAt i τ
  have h (x : ∀ j, τ j) :
      (pi μ).mass x = ((μ i).prod (pi fun j : {j // j ≠ i} ↦ μ j)).mass (e x) := by
    change (∏ j, (μ j).mass (x j)) =
      (μ i).mass (x i) * ∏ j : {j // j ≠ i}, (μ j).mass (x j)
    rw [← Finset.prod_subtype (Finset.univ.erase i) (fun j ↦ by simp)
      (f := fun j ↦ (μ j).mass (x j))]
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  let ν := pi (fun j : {j // j ≠ i} ↦ μ j)
  calc
    _ = ((μ i).prod ν).mean (f ∘ e.symm) :=
      Fintype.sum_equiv e _ _ fun x ↦ by
        change (pi μ).mass x * f x = _ * f (e.symm (e x))
        rw [h x, e.symm_apply_apply]
    _ = _ := mean_prod _ _ _

theorem mean_pi_eval {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : ι → Type*}
    [∀ i, Fintype (τ i)] (μ : ∀ i, Law (τ i)) (i : ι) (f : τ i → ℝ) :
    (pi μ).mean (fun x ↦ f (x i)) = (μ i).mean f := by
  simp [mean_split μ i, Equiv.piSplitAt_symm_apply]

theorem mean_comm (μ : Law α) (ν : Law β) (f : α → β → ℝ) :
    μ.mean (fun a ↦ ν.mean (f a)) = ν.mean (fun b ↦ μ.mean (fun a ↦ f a b)) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem mean_replace {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : ι → Type*}
    [∀ i, Fintype (τ i)] (μ : ∀ i, Law (τ i)) (i : ι) (f : (∀ j, τ j) → ℝ) :
    (pi μ).mean f = (pi μ).mean (fun x ↦ (μ i).mean (fun a ↦ f (Function.update x i a))) := by
  have hu (a b : τ i) (r : ∀ j : {j // j ≠ i}, τ j) :
      Function.update ((Equiv.piSplitAt i τ).symm (b,r)) i a =
        (Equiv.piSplitAt i τ).symm (a,r) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [Equiv.piSplitAt_symm_apply]
    · simp [Equiv.piSplitAt_symm_apply, hj]
  rw [mean_split μ i f, mean_split μ i (fun x ↦ _)]
  simp only [hu, mean_const]
  exact mean_comm _ _ _

theorem mean_pi_factor {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : ι → Type*}
    [∀ i, Fintype (τ i)] (μ : ∀ i, Law (τ i)) (i : ι) (f : τ i → ℝ)
    (g : (∀ j, τ j) → ℝ) (hg : ∀ x r, g (Function.update x i r) = g x) :
    (pi μ).mean (fun x ↦ f (x i) * g x) = (μ i).mean f * (pi μ).mean g := by
  conv_lhs => rw [mean_replace μ i]
  have he (x : ∀ j, τ j) :
      (μ i).mean (fun a ↦ f (Function.update x i a i) * g (Function.update x i a)) =
        (μ i).mean f * g x := by
    simp only [Function.update_self, hg, mean, ← mul_assoc, Finset.sum_mul]
  simp_rw [he, mean_smul]

theorem prob_unit (μ : Law α) (p : α → Prop) : 0 ≤ μ.prob p ∧ μ.prob p ≤ 1 := by
  constructor
  · exact mean_nonneg μ (fun a ↦ by unfold indicator; split <;> norm_num)
  · rw [← μ.mean_const 1]
    exact mean_mono μ (fun a ↦ by unfold indicator; split <;> norm_num)

theorem prob_mono (μ : Law α) {p q : α → Prop} (h : ∀ a, p a → q a) :
    μ.prob p ≤ μ.prob q :=
  mean_mono μ fun a ↦ by
    unfold indicator
    split_ifs with ha hb
    · rfl
    · exact (hb (h a ha)).elim
    · norm_num
    · rfl

theorem prob_not (μ : Law α) (p : α → Prop) : μ.prob (fun a ↦ ¬p a) = 1 - μ.prob p := by
  rw [prob, prob, ← mean_const μ 1, ← mean_sub]
  congr 1
  funext a
  by_cases h : p a <;> simp [indicator, h]

theorem mean_cons {n : ℕ} {τ : Fin (n+1) → Type*} [∀ i, Fintype (τ i)]
    (μ : ∀ i, Law (τ i)) (f : (∀ i, τ i) → ℝ) :
    (pi μ).mean f = (μ 0).mean (fun a ↦ (pi (fun i : Fin n ↦ μ i.succ)).mean
      (fun x ↦ f (Fin.cons a x))) := by
  let e := Fin.consEquiv τ
  calc
    _ = ((μ 0).prod (pi (fun i : Fin n ↦ μ i.succ))).mean (fun t ↦ f (e t)) := by
      refine Fintype.sum_equiv e.symm _ _ fun x ↦ ?_
      simp only [Equiv.apply_symm_apply]
      simp only [pi, prod, Fin.prod_univ_succ, e, Fin.consEquiv_symm_apply, Fin.tail]
    _ = _ := mean_prod _ _ _

theorem mean_ite (μ : Law α) (p : α → Prop) (f g : α → ℝ) :
    μ.mean (fun x ↦ if p x then f x else g x) =
      μ.mean (fun x ↦ indicator (p x) * f x) +
        μ.mean (fun x ↦ indicator (¬p x) * g x) := by
  rw [← mean_add]
  congr 1
  funext x
  by_cases h : p x <;> simp [h, indicator]

@[simp] theorem indicator_nonneg (p : Prop) : 0 ≤ indicator p := by
  unfold indicator
  split <;> norm_num

theorem indicator_le_one (p : Prop) : indicator p ≤ 1 := by
  unfold indicator
  split <;> norm_num

theorem indicator_and (p q : Prop) : indicator (p ∧ q) = indicator p * indicator q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [indicator, hp, hq]

theorem prob_union_bound {ι : Type*} (μ : Law α) (s : Finset ι) (p : ι → α → Prop) :
    μ.prob (fun x ↦ ∃ i ∈ s, p i x) ≤ ∑ i ∈ s, μ.prob (p i) := by
  unfold prob
  rw [← mean_sum μ s (fun i x ↦ indicator (p i x))]
  apply mean_mono
  intro x
  by_cases h : ∃ i ∈ s, p i x
  · obtain ⟨i, hi, hp⟩ := h
    have he : indicator (∃ j ∈ s, p j x) = indicator (p i x) := by
      simp [indicator, hp, show ∃ j ∈ s, p j x from ⟨i, hi, hp⟩]
    rw [he]
    exact Finset.single_le_sum (fun j _ ↦ indicator_nonneg (p j x)) hi
  · rw [show indicator (∃ i ∈ s, p i x) = 0 by simp [indicator, h]]
    exact Finset.sum_nonneg fun i _ ↦ indicator_nonneg (p i x)

def cond (μ : Law α) (p : α → Prop) (hp : 0 < μ.prob p) : Law α where
  mass a := μ.mass a * indicator (p a) / μ.prob p
  nonneg a := div_nonneg (mul_nonneg (μ.nonneg a) (indicator_nonneg _)) hp.le
  total := by
    rw [← Finset.sum_div]
    change μ.prob p / μ.prob p = 1
    exact div_self hp.ne'

theorem cond_scale {μ : Law α} {p : α → Prop} (hp : 0 < μ.prob p) (f : α → ℝ) :
    μ.prob p * (μ.cond p hp).mean f = μ.mean (fun x ↦ indicator (p x) * f x) := by
  rw [mean, mean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [cond]
  field_simp

theorem cond_support {μ : Law α} {p : α → Prop} (hp : 0 < μ.prob p) {a : α}
    (h : ¬p a) : (μ.cond p hp).mass a = 0 := by simp [cond, indicator, h]

def bernoulli (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : Law Bool where
  mass s := if s then x else 1-x
  nonneg s := by cases s <;> simp [hx.1, sub_nonneg.mpr hx.2]
  total := by simp

theorem mean_bernoulli (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (f : Bool → ℝ) :
    (bernoulli x hx).mean f = (1-x) * f false + x * f true := by
  simp [mean, bernoulli, add_comm]

theorem mean_ind_eq (μ : Law α) (h : α → β) (f : β → ℝ) :
    (∑ b, μ.prob (fun a ↦ h a = b) * f b) = μ.mean (f ∘ h) := by
  unfold prob mean
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [mul_assoc, ← Finset.mul_sum, Function.comp_apply]
  congr 1
  simp [indicator]

def push (μ : Law α) (h : α → β) : Law β where
  mass b := μ.prob (fun a ↦ h a = b)
  nonneg b := (prob_unit μ _).1
  total := by
    simpa only [mul_one, Function.comp_def, mean_const] using mean_ind_eq μ h (fun _ ↦ 1)

theorem mean_push (μ : Law α) (h : α → β) (f : β → ℝ) :
    (μ.push h).mean f = μ.mean (f ∘ h) := mean_ind_eq μ h f

theorem Law_ext {μ ν : Law α} (h : ∀ a, μ.mass a = ν.mass a) : μ = ν := by
  cases μ
  cases ν
  congr 1
  exact funext h

theorem indicator_all {ι : Type*} (s : Finset ι) (p : ι → Prop) :
    indicator (∀ i ∈ s, p i) = ∏ i ∈ s, indicator (p i) := by
  by_cases h : ∀ i ∈ s, p i
  · simp only [indicator, ite_eq_left h]
    exact (Finset.prod_eq_one (fun i hi ↦ ite_eq_left (h i hi))).symm
  · push Not at h
    obtain ⟨i, hi, hn⟩ := h
    rw [show indicator (∀ i ∈ s, p i) = 0 by
      exact ite_eq_right (fun h ↦ hn (h i hi))]
    exact (Finset.prod_eq_zero hi (show indicator (p i) = 0 from ite_eq_right hn)).symm

theorem push_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {τ σ : ι → Type*}
    [∀ i, Fintype (τ i)] [∀ i, Fintype (σ i)]
    (μ : ∀ i, Law (τ i)) (h : ∀ i, τ i → σ i) :
    (pi μ).push (fun x i ↦ h i (x i)) = pi (fun i ↦ (μ i).push (h i)) := by
  apply Law_ext
  intro y
  change (pi μ).mean (fun x ↦ indicator ((fun i ↦ h i (x i)) = y)) =
    ∏ i, (μ i).mean (fun z ↦ indicator (h i z = y i))
  refine Eq.trans (congrArg _ (funext fun x ↦ ?_)) (mean_pi_product _ _)
  rw [show ((fun i ↦ h i (x i)) = y) = (∀ i ∈ Finset.univ, h i (x i) = y i) by
    exact propext ⟨fun e i _ ↦ congrFun e i, fun h' ↦ funext fun i ↦ h' i (Finset.mem_univ i)⟩,
    indicator_all]

end Law
end DSICRevenueGap
end
