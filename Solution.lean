module

public import Proof.RevenueResult

/-! # Verified revenue guarantee -/

@[expose] public section

namespace DSICRevenueGap

/-- The dominant-strategy optimum earns at least $1/50$ of the Bayesian optimum. -/
theorem one_fiftieth :
    ∀ (n m : ℕ), 0 < n → 0 < m → ∀ D : Market n m,
      (1 / 50 : ℝ) * optimalBICRevenue D ≤ optimalDSICRevenue D := by
  intro n m _ _ D
  obtain ⟨M, hM, _, h⟩ := deterministic_guarantee D
  exact h.trans (le_dsic M hM)

/-- The qualitative constant-factor question in Formal Conjectures PR #10689. -/
theorem constant_factor_dsic_revenue :
    ∃ c : ℝ, 0 < c ∧ ∀ (n m : ℕ), 0 < n → 0 < m → ∀ D : Market n m,
      c * optimalBICRevenue D ≤ optimalDSICRevenue D := by
  refine ⟨1 / 50, ?_, one_fiftieth⟩
  norm_num

end DSICRevenueGap
end
