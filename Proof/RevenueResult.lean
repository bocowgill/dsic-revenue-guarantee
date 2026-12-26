module

public import Proof.CoreWelfare

/-! # Selecting a deterministic auction and combining the revenue bounds -/

@[expose] public section

open Finset Function
open scoped BigOperators

noncomputable section
namespace DSICRevenueGap


open Law Threshold
open scoped Classical
variable {n m : ℕ} {D : Market n m}

namespace Posted

def bestOffer (P : Plan D) : Bool × Mask n m :=
  VCG.argmax (fun (r,o) ↦ (auction D r P.price o).revenue)

def bestAuction (P : Plan D) : Mechanism D :=
  auction D (bestOffer P).1 P.price (bestOffer P).2

theorem best_dsic (P : Plan D) : (bestAuction P).IsDSICAdmissible :=
  auction_dsic _ _ _ _

theorem best_deterministic (P : Plan D) (t : D.Profile) :
    ∃ a, (bestAuction P).allocation t = PMF.pure a := ⟨_,rfl⟩

theorem expected_le_best (P : Plan D) (rev : Bool) :
    expected P rev ≤ (bestAuction P).revenue := by
  unfold expected
  rw [← (maskLaw P).mean_const (bestAuction P).revenue]
  exact mean_mono _ fun o ↦
    VCG.argmax_ge (fun (r,o) ↦ (auction D r P.price o).revenue) (rev,o)

theorem guarantee_best (P : Plan D) :
    (5/8:ℝ) * (∑ i, ∑ j, P.price i j * P.target i j) ≤ (bestAuction P).revenue := by
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ average_credit P i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h₁
  have h₂ := add_le_add (expected_ge P false) (expected_ge P true)
  have h₃ := add_le_add (expected_le_best P false) (expected_le_best P true)
  linarith only [h₁,h₂,h₃]

end Posted

namespace VCG

theorem fee_mean_candidate (D : Market n m) :
    (∑ i, marketMean D (fun t ↦ fee D t i)) ≤ 2 * (feeAuction D).revenue := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ mean_fee_bound D i
  rw [← Finset.mul_sum] at h
  change (1/2 : ℝ) * (∑ i, marketMean D (fun t ↦ fee D t i)) ≤
    ∑ i, marketMean D (fun t ↦ (feeAuction D).payment t i) at h
  rw [← revenue_eq] at h
  linarith

end VCG

namespace Threshold

theorem lowVCG_candidate (D : Market n m) :
    lowVCG D ≤ 2 * (2 * (VCG.feeAuction D).revenue + (VCG.auction D).revenue) +
      4 * cutoffRevenue D := by
  have h (i : Fin n) := mean_mono (marketLaw D) (fun t ↦ pointwise_low t i)
  change (marketLaw D).mean (fun t ↦ ∑ i, D.value i (t i) (bundle (VCG.best D t) i \ highs D t i)) ≤ _
  rw [mean_sum (marketLaw D) _ (fun i t ↦ D.value i (t i) (bundle (VCG.best D t) i \ highs D t i))]
  have h' := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)
  simp only [mean_add, mean_smul, mean_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h'
  have he : (∑ i, ∑ j, cutoff D i j * VCG.unmet D i j) = 4 * cutoffRevenue D := by
    rw [cutoffRevenue, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [target]; ring
  change (∑ i, marketMean D (fun t ↦ D.value i (t i) (bundle (VCG.best D t) i \ highs D t i))) ≤
    2 * ((∑ i, marketMean D (fun t ↦ VCG.fee D t i)) +
        (∑ i, marketMean D (fun t ↦ (VCG.auction D).payment t i))) +
    (∑ i, ∑ j, cutoff D i j * VCG.unmet D i j) at h'
  rw [he, ← revenue_eq] at h'
  linarith only [h', VCG.fee_mean_candidate D]

end Threshold

/-- The four deterministic auctions compared in the revenue proof. -/
inductive Candidate
  | vcg | fee | cutoff | tail
  deriving DecidableEq, Nonempty

instance : Fintype Candidate where
  elems := {.vcg, .fee, .cutoff, .tail}
  complete x := by cases x <;> simp

def candidate (D : Market n m) : Candidate → Mechanism D
  | .vcg => VCG.auction D
  | .fee => VCG.feeAuction D
  | .cutoff => Posted.bestAuction (cutoffPlan D)
  | .tail => Posted.bestAuction (tailPlan D)

def selected (D : Market n m) := candidate D (VCG.argmax fun c ↦ (candidate D c).revenue)

theorem selected_ge (D : Market n m) (c : Candidate) :
    (candidate D c).revenue ≤ (selected D).revenue :=
  VCG.argmax_ge (fun c ↦ (candidate D c).revenue) c

theorem candidate_dsic (D : Market n m) (c : Candidate) : (candidate D c).IsDSICAdmissible := by
  cases c
  · exact VCG.auction_dsic D
  · exact VCG.fee_dsic D
  · exact Posted.best_dsic _
  · exact Posted.best_dsic _

theorem candidate_det (D : Market n m) (c : Candidate) (t : D.Profile) :
    ∃ a, (candidate D c).allocation t = PMF.pure a := by
  cases c
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩
  · exact Posted.best_deterministic _ _
  · exact Posted.best_deterministic _ _

theorem selected_nn (D : Market n m) : 0 ≤ (selected D).revenue := by
  refine le_trans (b := (candidate D .vcg).revenue) ?_ (selected_ge D .vcg)
  rw [revenue_eq]
  exact Finset.sum_nonneg fun i _ ↦ mean_nonneg _ fun t ↦ VCG.price_nn t i

theorem explicit_ratio (D : Market n m) :
    optimalBICRevenue D ≤ (299/6:ℝ) * (selected D).revenue := by
  have hb := Bayesian.bic_core_tail D
  have hc := Core.core_bound D
  have hl := lowVCG_candidate D
  have hvcg := selected_ge D .vcg
  have hfee := selected_ge D .fee
  have hposted := (Posted.guarantee_best (cutoffPlan D)).trans (selected_ge D .cutoff)
  have htail := (Posted.guarantee_best (tailPlan D)).trans (selected_ge D .tail)
  change (VCG.auction D).revenue ≤ (selected D).revenue at hvcg
  change (VCG.feeAuction D).revenue ≤ (selected D).revenue at hfee
  change (5/8:ℝ) * cutoffRevenue D ≤ (selected D).revenue at hposted
  change (5/8:ℝ) * tails D ≤ (selected D).revenue at htail
  linarith only [hb, hc, hl, hvcg, hfee, hposted, htail]

/-- A deterministic auction with dominant strategies earns at least one fiftieth
of optimal Bayesian revenue in every finite market of the stated form. -/
theorem deterministic_guarantee (D : Market n m) :
    ∃ M : Mechanism D, M.IsDSICAdmissible ∧
      (∀ t, ∃ a, M.allocation t = PMF.pure a) ∧
      (1 / 50 : ℝ) * optimalBICRevenue D ≤ M.revenue := by
  refine ⟨selected D, candidate_dsic _ _, candidate_det _ _, ?_⟩
  linarith only [explicit_ratio D, selected_nn D]

end DSICRevenueGap
end
