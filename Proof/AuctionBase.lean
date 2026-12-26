module

public import Proof.TwoWitness

/-! # Finite auction expectations and revenue benchmarks -/

@[expose] public section

open Finset Function
open scoped BigOperators

noncomputable section
namespace DSICRevenueGap


open Law
open scoped Classical
variable {n m : ℕ} {D : Market n m}

def bundle (a : Allocation n m) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦ a j = some i

@[simp] theorem mem_bundle {a : Allocation n m} {i : Fin n} {j : Fin m} :
    j ∈ bundle a i ↔ a j = some i := by simp [bundle]

theorem val_nn (D : Market n m) (i : Fin n) (t : D.BidderType i) (S : Finset (Fin m)) :
    0 ≤ D.value i t S := (D.value_empty i t).symm ▸ D.value_mono i t (Finset.empty_subset S)

def welfare (D : Market n m) (t : D.Profile) (a : Allocation n m) :=
  ∑ i, D.value i (t i) (bundle a i)

def rowLaw (D : Market n m) (i : Fin n) : Law (D.BidderType i) :=
  Law.pi fun j ↦ Law.ofPMF (D.prior i j)

def marketLaw (D : Market n m) : Law D.Profile := Law.pi (rowLaw D)

abbrev marketMean (D : Market n m) (f : D.Profile → ℝ) := (marketLaw D).mean f

abbrev marketProb (D : Market n m) (f : D.Profile → Prop) := (marketLaw D).prob f

theorem mean_rows (D : Market n m) (i : Fin n) (f : D.Profile → ℝ) :
    marketMean D f = marketMean D (fun t ↦ (rowLaw D i).mean fun x ↦ f (update t i x)) :=
  mean_replace _ i f

theorem prob_rows (D : Market n m) (i : Fin n) (f : D.Profile → Prop) :
    marketProb D f = marketMean D (fun t ↦ (rowLaw D i).prob fun x ↦ f (update t i x)) :=
  mean_rows D i _

theorem update_invariant (t : D.Profile) (i : Fin n) (x r : D.BidderType i) :
    update (update t i x) i r = update t i r := Function.update_idem _ _ _

def draw (M : Mechanism D) (t : D.Profile) : Law (Allocation n m) :=
  ofPMF (M.allocation t)

theorem utility_eq (M : Mechanism D) (i : Fin n) (x : D.BidderType i) (t : D.Profile) :
    M.utility i x t = (draw M t).mean (fun a ↦ D.value i x (bundle a i)) - M.payment t i := rfl

theorem revenue_eq (M : Mechanism D) :
    M.revenue = ∑ i, marketMean D (fun t ↦ M.payment t i) := by
  change marketMean D (fun t ↦ ∑ i, M.payment t i) = _
  exact mean_sum _ _ _

def deterministic (a : D.Profile → Allocation n m) (p : D.Profile → Fin n → ℝ) : Mechanism D :=
  ⟨fun t ↦ PMF.pure (a t), p⟩

theorem utility_det (a : D.Profile → Allocation n m) (p : D.Profile → Fin n → ℝ)
    (t : D.Profile) (i : Fin n) (x : D.BidderType i) :
    (deterministic a p).utility i x t = D.value i x (bundle (a t) i) - p t i := by
  rw [utility_eq]
  change (∑ b, ((PMF.pure (a t) : PMF (Allocation n m)) b).toReal *
      D.value i x (bundle b i)) - p t i = _
  congr 1
  rw [Finset.sum_eq_single (a t)]
  · simp [PMF.pure_apply]
  · intro b _ hb; simp [PMF.pure_apply, hb]
  · simp

def null (D : Market n m) : Mechanism D := deterministic (fun _ _ ↦ none) (fun _ _ ↦ 0)

theorem null_util (i : Fin n) (x : D.BidderType i) (t : D.Profile) :
    (null D).utility i x t = 0 := by
  rw [null, utility_det, show bundle (fun _ ↦ none) i = ∅ by ext; simp]
  simp [D.value_empty]

theorem null_dsic (D : Market n m) : (null D).IsDSICAdmissible := by
  constructor <;> intros <;> simp only [null_util, le_refl]

theorem null_bic (D : Market n m) : (null D).IsBICAdmissible := by
  have h i x r : (null D).interimUtility i x r = 0 := by
    simp [Mechanism.interimUtility, null_util]
  constructor <;> intros <;> simp [h]

theorem null_rev (D : Market n m) : (null D).revenue = 0 := by
  simp [Mechanism.revenue, null, deterministic]

theorem dsic_bdd (D : Market n m) :
    BddAbove {r | ∃ M : Mechanism D, M.IsDSICAdmissible ∧ M.revenue = r} := by
  refine ⟨∑ i, marketMean D (fun t ↦ D.value i (t i) Finset.univ), ?_⟩
  rintro r ⟨M, hM, rfl⟩
  rw [revenue_eq]
  refine Finset.sum_le_sum fun i _ ↦ mean_mono _ fun t ↦ ?_
  have h := hM.1 t i
  rw [utility_eq, sub_nonneg] at h
  exact h.trans ((draw M t).mean_const (D.value i (t i) Finset.univ) ▸
    mean_mono _ fun a ↦ D.value_mono i (t i) (Finset.subset_univ (bundle a i)))

theorem le_dsic (M : Mechanism D) (hM : M.IsDSICAdmissible) :
    M.revenue ≤ optimalDSICRevenue D :=
  le_csSup (dsic_bdd D) ⟨M,hM,rfl⟩

theorem dsic_nonneg (D : Market n m) : 0 ≤ optimalDSICRevenue D :=
  (null_rev D) ▸ le_dsic (null D) (null_dsic D)

theorem bic_le_of_all (D : Market n m) (R : ℝ)
    (h : ∀ M : Mechanism D, M.IsBICAdmissible → M.revenue ≤ R) :
    optimalBICRevenue D ≤ R :=
  csSup_le ⟨0, null D, null_bic D, null_rev D⟩
    (fun _ ⟨M, hM, he⟩ ↦ he ▸ h M hM)

namespace Law

theorem exists_mass_pos {α : Type*} [Fintype α] (μ : Law α) : ∃ a, 0 < μ.mass a := by
  by_contra! h
  have hz (a : α) : μ.mass a = 0 := le_antisymm (h a) (μ.nonneg a)
  simpa [hz] using μ.total

theorem prob_eq_zero_iff {α : Type*} [Fintype α] (μ : Law α) (q : α → Prop) :
    μ.prob q = 0 ↔ ∀ a, q a → μ.mass a = 0 := by
  constructor
  · intro h a ha
    have h' : μ.mass a * indicator (q a) ≤ μ.prob q :=
      Finset.single_le_sum (fun b _ ↦ mul_nonneg (μ.nonneg b) (indicator_nonneg _))
        (Finset.mem_univ a)
    rw [h, indicator, ite_eq_left ha, mul_one] at h'
    exact le_antisymm h' (μ.nonneg a)
  · intro h
    unfold prob mean
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : q a <;> simp [indicator, ha, h]

theorem quantile {α : Type*} [Fintype α] (μ : Law α) (f : α → ℝ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ a, μ.prob (fun x ↦ f a < f x) ≤ s ∧ s ≤ μ.prob (fun x ↦ f a ≤ f x) := by
  have hα : Nonempty α := ⟨μ.exists_mass_pos.choose⟩
  obtain ⟨lo, _, hlo⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  let S := Finset.univ.filter (fun a ↦ s ≤ μ.prob (fun x ↦ f a ≤ f x))
  have hprob : μ.prob (fun x ↦ f lo ≤ f x) = 1 := by
    unfold prob
    simp only [indicator, ite_eq_left (hlo _ (Finset.mem_univ _)), mean_const]
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image S f
    ⟨lo, by simp [S, hprob, hs.2]⟩
  refine ⟨a, ?_, (Finset.mem_filter.mp ha).2⟩
  by_contra! h
  let T := Finset.univ.filter (fun x ↦ f a < f x)
  have hne : T.Nonempty := by
    obtain ⟨x,hx⟩ := Witness.exists_of_prob_pos (hs.1.trans_lt h)
    exact ⟨x, by simp [T, hx]⟩
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image T f hne
  have hba := (Finset.mem_filter.mp hb).2
  have he : (fun x ↦ f a < f x) = fun x ↦ f b ≤ f x := funext fun x ↦
    propext ⟨fun hx ↦ hmin x (by simp [T, hx]), fun hx ↦ hba.trans_le hx⟩
  have hm : b ∈ S := by rw [he] at h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.le⟩
  exact hba.not_ge (hmax b hm)

end Law

/-- A bidder's singleton value depends on only that singleton's signal. -/
theorem singleton_local (D : Market n m) (i : Fin n) (j : Fin m)
    {t r : D.BidderType i} (h : t j = r j) :
    D.value i t {j} = D.value i r {j} :=
  D.value_local i t r {j} fun _ hk ↦ (Finset.mem_singleton.mp hk).symm ▸ h

def singleton (D : Market n m) (i : Fin n) (j : Fin m) (x : Fin (D.supportSize i j)) : ℝ :=
  D.value i (update ((rowLaw D i).exists_mass_pos.choose) j x) {j}

theorem singleton_eq (D : Market n m) (i : Fin n) (j : Fin m) (t : D.BidderType i) :
    singleton D i j (t j) = D.value i t {j} :=
  singleton_local D i j (Function.update_self _ _ _)

theorem singleton_nn (D : Market n m) (i : Fin n) (j : Fin m) (x : Fin (D.supportSize i j)) :
    0 ≤ singleton D i j x := val_nn _ _ _ _

def signalLaw (D : Market n m) (i : Fin n) (j : Fin m) : Law (Fin (D.supportSize i j)) :=
  ofPMF (D.prior i j)

theorem mean_signal (D : Market n m) (i : Fin n) (j : Fin m)
    (f : Fin (D.supportSize i j) → ℝ) :
    marketMean D (fun t ↦ f (t i j)) = (signalLaw D i j).mean f := by
  exact (mean_pi_eval (rowLaw D) i (fun x ↦ f (x j))).trans
    (mean_pi_eval (fun j ↦ signalLaw D i j) j f)

theorem coordinate_invariant (i k : Fin n) (j l : Fin m) (h : (i,j) ≠ (k,l))
    (t : D.Profile) (x : Fin (D.supportSize i j)) :
    update t i (update (t i) j x) k l = t k l := by
  by_cases he : k = i
  · subst k
    have hn : l ≠ j := fun e ↦ h (by rw [e])
    simp [hn]
  · simp [he]

theorem mean_signal_factor (D : Market n m) (i : Fin n) (j : Fin m)
    (f : Fin (D.supportSize i j) → ℝ) (g : D.Profile → ℝ)
    (hg : ∀ t x, g (update t i (update (t i) j x)) = g t) :
    marketMean D (fun t ↦ f (t i j) * g t) = (signalLaw D i j).mean f * marketMean D g := by
  rw [mean_rows D i (fun t ↦ f (t i j) * g t)]
  have h (t : D.Profile) : (rowLaw D i).mean (fun x ↦
      f (update t i x i j) * g (update t i x)) =
      (signalLaw D i j).mean f * (rowLaw D i).mean (fun x ↦ g (update t i x)) := by
    simp only [Function.update_self]
    apply mean_pi_factor
    intro x r
    simpa only [Function.update_self, update_invariant] using hg (update t i x) r
  simp_rw [h, mean_smul, ← mean_rows D i g]

theorem prob_signal (D : Market n m) (i : Fin n) (j : Fin m)
    (f : Fin (D.supportSize i j) → Prop) :
    marketProb D (fun t ↦ f (t i j)) = (signalLaw D i j).prob f :=
  mean_signal D i j (fun x ↦ indicator (f x))

end DSICRevenueGap
end
