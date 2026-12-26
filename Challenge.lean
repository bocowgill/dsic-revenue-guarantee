/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# A uniform dominant-strategy revenue guarantee for subadditive bidders

Bidder-item signals are mutually independent and have finite support. Bidders
can have different priors and valuation functions. A bundle has a nonnegative,
monotone, subadditive value that depends only on its items' signals. The empty
bundle is worth zero.

Both revenue benchmarks allow lotteries over allocations and signed expected
payments. The dominant-strategy benchmark evaluates incentives and participation
at each profile of rivals' reports. The Bayesian benchmark averages over rivals'
truthful reports and requires interim participation.

The first statement gives a deterministic witness for the explicit factor $1/50$.
The second states the resulting inequality between optimal revenues. The final corollary is the
existential-constant formulation of Formal Conjectures PR #10689. The market
and mechanism definitions are copied from that PR and its lottery-utility module.
The Challenge contains deliberate placeholders for the compared results.
-/

@[expose] public section

open scoped BigOperators

namespace Economics

/-- Expected utility from a lottery over finitely many outcomes and an expected payment. -/
noncomputable def lotteryUtility {α : Type*} [Fintype α] (v : α → ℝ) (q : PMF α) (p : ℝ) : ℝ :=
  (∑ a, (q a).toReal * v a) - p

end Economics

open Economics (lotteryUtility)
open scoped BigOperators

namespace DSICRevenueGap

/-- A finite market with $n$ bidders and $m$ items. -/
structure Market (n m : ℕ) where
  /-- The number of signals in the support of each bidder-item marginal. -/
  supportSize : Fin n → Fin m → ℕ
  /-- The marginal signal distributions. -/
  prior : (i : Fin n) → (j : Fin m) → PMF (Fin (supportSize i j))
  /-- Each signal in the report space has positive probability. -/
  prior_full_support : ∀ i j, (prior i j).support = Set.univ
  /-- The value of each bundle for each bidder and signal vector. -/
  value : (i : Fin n) → ((j : Fin m) → Fin (supportSize i j)) → Finset (Fin m) → ℝ
  /-- The empty bundle has zero value. -/
  value_empty : ∀ i t, value i t ∅ = 0
  /-- Adding items cannot decrease a bundle's value. -/
  value_mono : ∀ i t, Monotone (value i t)
  /-- The union of two bundles is worth at most the sum of their values. -/
  value_subadditive : ∀ i t S T, value i t (S ∪ T) ≤ value i t S + value i t T
  /-- A bundle's value depends only on the signals for items in that bundle. -/
  value_local : ∀ i t t' S, (∀ j ∈ S, t j = t' j) → value i t S = value i t' S

variable {n m : ℕ}

/-- The signal vector of one bidder. -/
abbrev Market.BidderType (D : Market n m) (i : Fin n) :=
  (j : Fin m) → Fin (D.supportSize i j)

/-- The signal vectors of all bidders. -/
abbrev Market.Profile (D : Market n m) := (i : Fin n) → D.BidderType i

/-- Signals are drawn independently across both bidders and items. -/
noncomputable def Market.profileProbability (D : Market n m) (t : D.Profile) : ℝ :=
  ∏ i, ∏ j, (D.prior i j (t i j)).toReal

/-- An allocation assigns each item to at most one bidder. An item assigned `none` is withheld. -/
abbrev Allocation (n m : ℕ) := Fin m → Option (Fin n)

/-- A randomized direct mechanism assigns a lottery over feasible allocations and
an expected payment from each bidder at every report profile. -/
structure Mechanism (D : Market n m) where
  /-- The lottery over allocations. -/
  allocation : D.Profile → PMF (Allocation n m)
  /-- The expected payment to the seller, with negative values allowed. -/
  payment : D.Profile → Fin n → ℝ

variable {D : Market n m}

/-- A bidder's expected utility over the allocation lottery at a fixed report profile. -/
noncomputable def Mechanism.utility (M : Mechanism D) (i : Fin n) (x : D.BidderType i)
    (reports : D.Profile) : ℝ :=
  lotteryUtility (fun a ↦ D.value i x (Finset.univ.filter fun j ↦ a j = some i))
    (M.allocation reports) (M.payment reports i)

/-- The interim utility of reporting `r` when the bidder's true type is `x`.
Replacing the bidder's own draw by `r` averages only over rivals' reports. -/
noncomputable def Mechanism.interimUtility (M : Mechanism D) (i : Fin n)
    (x r : D.BidderType i) : ℝ :=
  ∑ t : D.Profile, D.profileProbability t * M.utility i x (Function.update t i r)

/-- At every profile of rivals' reports, truth-telling maximizes expected utility over
the mechanism's lottery and gives nonnegative expected utility. -/
def Mechanism.IsDSICAdmissible (M : Mechanism D) : Prop :=
  (∀ t i, 0 ≤ M.utility i (t i) t) ∧
    ∀ t i r, M.utility i (t i) (Function.update t i r) ≤ M.utility i (t i) t

/-- Truth-telling maximizes interim utility and gives nonnegative interim utility. -/
def Mechanism.IsBICAdmissible (M : Mechanism D) : Prop :=
  (∀ i x, 0 ≤ M.interimUtility i x x) ∧
    ∀ i x r, M.interimUtility i x r ≤ M.interimUtility i x x

/-- Expected total payments when all bidders report truthfully. -/
noncomputable def Mechanism.revenue (M : Mechanism D) : ℝ :=
  ∑ t : D.Profile, D.profileProbability t * ∑ i, M.payment t i

/-- Optimal revenue under dominant-strategy incentive compatibility and ex-post participation. -/
noncomputable def optimalDSICRevenue (D : Market n m) : ℝ :=
  sSup {r | ∃ M : Mechanism D, M.IsDSICAdmissible ∧ M.revenue = r}

/-- Optimal revenue under Bayesian incentive compatibility and interim participation. -/
noncomputable def optimalBICRevenue (D : Market n m) : ℝ :=
  sSup {r | ∃ M : Mechanism D, M.IsBICAdmissible ∧ M.revenue = r}

/-- A deterministic auction secures the factor $1/50$ against the Bayesian optimum. -/
theorem deterministic_guarantee (D : Market n m) :
    ∃ M : Mechanism D, M.IsDSICAdmissible ∧
      (∀ t, ∃ a, M.allocation t = PMF.pure a) ∧
      (1 / 50 : ℝ) * optimalBICRevenue D ≤ M.revenue := by
  sorry

/-- The dominant-strategy optimum earns at least $1/50$ of the Bayesian optimum. -/
theorem one_fiftieth :
    ∀ (n m : ℕ), 0 < n → 0 < m → ∀ D : Market n m,
      (1 / 50 : ℝ) * optimalBICRevenue D ≤ optimalDSICRevenue D := by
  sorry

/-- The qualitative constant-factor question in Formal Conjectures PR #10689. -/
theorem constant_factor_dsic_revenue :
    ∃ c : ℝ, 0 < c ∧ ∀ (n m : ℕ), 0 < n → 0 < m → ∀ D : Market n m,
      c * optimalBICRevenue D ≤ optimalDSICRevenue D := by
  refine ⟨1 / 50, ?_, one_fiftieth⟩
  norm_num

end DSICRevenueGap
end
