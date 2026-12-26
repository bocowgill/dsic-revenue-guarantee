module

public import Proof.Transport

/-! # Coupling a truncated market to the original market -/

@[expose] public section

open Finset Function
open scoped BigOperators

noncomputable section
namespace DSICRevenueGap.Core


open Law Threshold
open scoped Classical
variable {n m : ℕ} {D : Market n m}

abbrev Signal (D : Market n m) (i : Fin n) (j : Fin m) := Fin (D.supportSize i j)
abbrev Mask (n m : ℕ) := Posted.Mask n m
abbrev Cell (D : Market n m) (i : Fin n) (j : Fin m) :=
  Signal D i j × (Bool × Signal D i j)
abbrev Seed (D : Market n m) := ∀ i j, Cell D i j

theorem low_prob_eq (D : Market n m) (i : Fin n) (j : Fin m) :
    (signalLaw D i j).prob (fun x ↦ ¬ high D i j x) = 1 - highProb D i j :=
  prob_not _ _

theorem low_prob_pos (D : Market n m) (i : Fin n) (j : Fin m) :
    0 < (signalLaw D i j).prob (fun x ↦ ¬ high D i j x) := by
  rw [low_prob_eq]
  linarith [high_quarter D i j]

def lowLaw (D : Market n m) (i : Fin n) (j : Fin m) : Law (Signal D i j) :=
  (signalLaw D i j).cond (fun x ↦ ¬ high D i j x) (low_prob_pos D i j)

def highLaw (D : Market n m) (i : Fin n) (j : Fin m) : Law (Signal D i j) :=
  if h : 0 < highProb D i j then (signalLaw D i j).cond (high D i j) h else signalLaw D i j

def flagLaw (D : Market n m) (i : Fin n) (j : Fin m) : Law Bool :=
  bernoulli (highProb D i j) (high_unit D i j)

def cellLaw (D : Market n m) (i : Fin n) (j : Fin m) : Law (Cell D i j) :=
  (lowLaw D i j).prod ((flagLaw D i j).prod (highLaw D i j))

def seedLaw (D : Market n m) : Law (Seed D) :=
  pi fun i ↦ pi (cellLaw D i)

def lowMarket (D : Market n m) : Law D.Profile :=
  pi fun i ↦ pi (lowLaw D i)

def flagMarket (D : Market n m) : Law (Mask n m) :=
  pi fun i ↦ pi (flagLaw D i)

def actualCell (D : Market n m) (i : Fin n) (j : Fin m) (x : Cell D i j) : Signal D i j :=
  if x.2.1 then x.2.2 else x.1

def actual (D : Market n m) (s : Seed D) : D.Profile := fun i j ↦ actualCell D i j (s i j)

def baseline (D : Market n m) (s : Seed D) : D.Profile := fun i j ↦ (s i j).1

def flags (D : Market n m) (s : Seed D) : Mask n m := fun i j ↦ (s i j).2.1

theorem high_component (D : Market n m) (i : Fin n) (j : Fin m) (f : Signal D i j → ℝ) :
    highProb D i j * (highLaw D i j).mean f =
      (signalLaw D i j).mean (fun x ↦ indicator (high D i j x) * f x) := by
  unfold highLaw
  split
  · rename_i h
    exact cond_scale (p := high D i j) h f
  · rename_i h
    have hz : highProb D i j = 0 := le_antisymm (le_of_not_gt h) (high_unit D i j).1
    rw [hz, zero_mul, mean]
    symm
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : high D i j x
    · rw [(prob_eq_zero_iff _ _).mp hz x hx, zero_mul]
    · simp [indicator,hx]

theorem low_component (D : Market n m) (i : Fin n) (j : Fin m) (f : Signal D i j → ℝ) :
    (1-highProb D i j) * (lowLaw D i j).mean f =
      (signalLaw D i j).mean (fun x ↦ indicator (¬ high D i j x) * f x) := by
  rw [← low_prob_eq]
  exact cond_scale (low_prob_pos D i j) f

theorem actualCell_law (D : Market n m) (i : Fin n) (j : Fin m) :
    (cellLaw D i j).push (actualCell D i j) = signalLaw D i j := by
  apply ext_mean
  intro f
  rw [mean_push, cellLaw, mean_prod]
  have he (x : Signal D i j) :
      ((flagLaw D i j).prod (highLaw D i j)).mean (fun y ↦ f (actualCell D i j (x,y))) =
        (1-highProb D i j) * f x + highProb D i j * (highLaw D i j).mean f := by
    rw [mean_prod]
    simp [flagLaw, mean_bernoulli, actualCell]
  simp only [Function.comp_apply, he, mean_add, mean_smul, mean_const,
    low_component, high_component]
  have hh := mean_ite (signalLaw D i j) (high D i j) f f
  simpa only [ite_self, add_comm] using hh.symm

theorem actual_law (D : Market n m) : (seedLaw D).push (actual D) = marketLaw D := by
  unfold seedLaw actual marketLaw
  rw [push_pi (fun i ↦ pi (cellLaw D i)) (fun i x j ↦ actualCell D i j (x j))]
  congr 1
  funext i
  rw [push_pi (cellLaw D i) (actualCell D i)]
  simp only [actualCell_law, rowLaw, signalLaw]

theorem seed_mean_actual (D : Market n m) (f : D.Profile → ℝ) :
    (seedLaw D).mean (f ∘ actual D) = marketMean D f := by
  rw [← mean_push, actual_law]

theorem first_two_law (D : Market n m) (i : Fin n) (j : Fin m) :
    (cellLaw D i j).push (fun x ↦ (x.1,x.2.1)) = (lowLaw D i j).prod (flagLaw D i j) := by
  apply ext_mean
  intro f
  rw [mean_push, cellLaw, mean_prod, mean_prod]
  simp only [Function.comp_apply, mean_prod, mean_const]

theorem seed_mean_split (D : Market n m) (f : D.Profile → Mask n m → ℝ) :
    (seedLaw D).mean (fun s ↦ f (baseline D s) (flags D s)) =
      (lowMarket D).mean (fun t ↦ (flagMarket D).mean (fun z ↦ f t z)) := by
  let h := fun u : (∀ i j, Signal D i j × Bool) ↦ f (fun i j ↦ (u i j).1) (fun i j ↦ (u i j).2)
  let e := fun s : Seed D ↦ fun i j ↦ ((s i j).1, (s i j).2.1)
  have he : (seedLaw D).push e = pi (fun i ↦ pi (fun j ↦ (lowLaw D i j).prod (flagLaw D i j))) := by
    unfold seedLaw e
    rw [push_pi (fun i ↦ pi (cellLaw D i)) (fun _ x j ↦ ((x j).1, (x j).2.1))]
    congr 1
    funext i
    rw [push_pi (cellLaw D i) (fun _ x ↦ (x.1,x.2.1))]
    simp only [first_two_law]
  change (seedLaw D).mean (h ∘ e) = _
  rw [← mean_push, he]
  rw [← push_matrix_zip (lowLaw D) (flagLaw D), mean_push]
  exact mean_prod _ _ _

theorem cell_pos {s : Seed D} (h : 0 < (seedLaw D).mass s) (i : Fin n) (j : Fin m) :
    0 < (cellLaw D i j).mass (s i j) := by
  have h' : 0 ≤ (cellLaw D i j).mass (s i j) := (cellLaw D i j).nonneg _
  rcases h'.eq_or_lt with he | hp
  · exfalso
    have hr : (pi (cellLaw D i)).mass (s i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) he.symm
    have hs : (seedLaw D).mass s = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hr
    linarith
  · exact hp

theorem baseline_low {s : Seed D} (h : 0 < (seedLaw D).mass s) (i : Fin n) (j : Fin m) :
    ¬ high D i j (baseline D s i j) := by
  intro hh
  have hn := cell_pos h i j
  change 0 < (lowLaw D i j).mass (s i j).1 *
    ((flagLaw D i j).prod (highLaw D i j)).mass (s i j).2 at hn
  rw [show (lowLaw D i j).mass (s i j).1 = 0 from cond_support _ (not_not_intro hh),
    zero_mul] at hn
  exact (lt_irrefl _ hn)

theorem marked_high {s : Seed D} (h : 0 < (seedLaw D).mass s) (i : Fin n) (j : Fin m)
    (hz : flags D s i j = true) :
    high D i j (actual D s i j) := by
  have hp := cell_pos h i j
  have h₁ : 0 < highProb D i j := by
    by_contra! h'
    have h0 := le_antisymm h' (high_unit D i j).1
    have hf : (flagLaw D i j).mass (s i j).2.1 = 0 := by
      change (if (s i j).2.1 then highProb D i j else 1 - highProb D i j) = 0
      rw [show (s i j).2.1 = true from hz]
      exact h0
    change 0 < (lowLaw D i j).mass (s i j).1 *
      ((flagLaw D i j).mass (s i j).2.1 * (highLaw D i j).mass (s i j).2.2) at hp
    rw [hf, zero_mul, mul_zero] at hp
    exact lt_irrefl _ hp
  change high D i j (if (s i j).2.1 then (s i j).2.2 else (s i j).1)
  rw [show (s i j).2.1 = true from hz, ite_eq_left rfl]
  by_contra hn
  change 0 < (lowLaw D i j).mass (s i j).1 *
    ((flagLaw D i j).mass (s i j).2.1 * (highLaw D i j).mass (s i j).2.2) at hp
  rw [show (highLaw D i j).mass (s i j).2.2 = 0 by
    rw [highLaw, dite_eq_left h₁]
    exact cond_support h₁ hn, mul_zero, mul_zero] at hp
  exact lt_irrefl _ hp

theorem if_unmarked (s : Seed D) (i : Fin n) (j : Fin m)
    (hz : flags D s i j = false) : actual D s i j = baseline D s i j := by
  change (if (s i j).2.1 then (s i j).2.2 else (s i j).1) = _
  rw [show (s i j).2.1 = false from hz, ite_eq_right Bool.false_ne_true]
  rfl

theorem high_iff_flag {s : Seed D} (h : 0 < (seedLaw D).mass s) (i : Fin n) (j : Fin m) :
    high D i j (actual D s i j) ↔ flags D s i j = true := by
  refine ⟨fun hh ↦ ?_, marked_high h i j⟩
  cases hz : flags D s i j with
  | false => exact (baseline_low h i j (if_unmarked s i j hz ▸ hh)).elim
  | true => rfl

theorem same_low_signal {s : Seed D} (h : 0 < (seedLaw D).mass s) (i : Fin n) (j : Fin m)
    (hn : j ∉ highs D (actual D s) i) : actual D s i j = baseline D s i j := by
  cases hz : flags D s i j with
  | false => exact if_unmarked s i j hz
  | true => exact (hn ((mem_highs _ _ _).mpr (marked_high h i j hz))).elim

theorem mean_mono_support {α : Type*} [Fintype α] (μ : Law α) {f g : α → ℝ}
    (h : ∀ a, 0 < μ.mass a → f a ≤ g a) : μ.mean f ≤ μ.mean g := by
  apply Finset.sum_le_sum
  intro a _
  rcases (μ.nonneg a).eq_or_lt with he | hp
  · simp [← he]
  · exact mul_le_mul_of_nonneg_left (h a hp) hp.le

end DSICRevenueGap.Core
end
