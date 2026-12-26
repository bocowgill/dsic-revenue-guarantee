module

public import Proof.BayesianBound

/-! # Transport of finite product laws and Boolean subsampling -/

@[expose] public section

open Finset Function
open scoped BigOperators

noncomputable section
namespace DSICRevenueGap.Law


open scoped Classical

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem mean_eq_mass (μ : Law α) (a : α) : μ.mean (fun x ↦ indicator (x = a)) = μ.mass a := by
  simp [mean, indicator]

theorem ext_mean {μ ν : Law α} (h : ∀ f, μ.mean f = ν.mean f) : μ = ν :=
  Law_ext fun a ↦ by rw [← mean_eq_mass μ a, ← mean_eq_mass ν a, h]

theorem push_equiv_mass (μ : Law α) (e : α ≃ β) (b : β) :
    (μ.push e).mass b = μ.mass (e.symm b) := by
  change μ.mean (fun a ↦ indicator (e a = b)) = _
  simp_rw [← Equiv.eq_symm_apply]
  exact mean_eq_mass _ _

def zipEquiv {ι : Type*} (A B : ι → Type*) :
    ((∀ i, A i) × (∀ i, B i)) ≃ (∀ i, A i × B i) where
  toFun p i := (p.1 i,p.2 i)
  invFun x := (fun i ↦ (x i).1,fun i ↦ (x i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem push_zip {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (μ : ∀ i, Law (A i)) (ν : ∀ i, Law (B i)) :
    ((pi μ).prod (pi ν)).push (zipEquiv A B) = pi (fun i ↦ (μ i).prod (ν i)) := by
  apply Law_ext
  intro x
  rw [push_equiv_mass]
  change (∏ i, (μ i).mass (x i).1) * (∏ i, (ν i).mass (x i).2) =
    ∏ i, (μ i).mass (x i).1 * (ν i).mass (x i).2
  exact Finset.prod_mul_distrib.symm

theorem push_comp (μ : Law α) (f : α → β) (g : β → γ) :
    (μ.push f).push g = μ.push (g ∘ f) := by
  apply ext_mean
  intro h
  simp only [mean_push, Function.comp_assoc]

theorem push_matrix_zip {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A B : ι → κ → Type*} [∀ i j, Fintype (A i j)] [∀ i j, Fintype (B i j)]
    (μ : ∀ i j, Law (A i j)) (ν : ∀ i j, Law (B i j)) :
    ((pi fun i ↦ pi (μ i)).prod (pi fun i ↦ pi (ν i))).push
      (fun x i j ↦ (x.1 i j,x.2 i j)) = pi (fun i ↦ pi (fun j ↦ (μ i j).prod (ν i j))) := by
  let L := (pi fun i ↦ pi (μ i)).prod (pi fun i ↦ pi (ν i))
  let f := zipEquiv (fun i ↦ ∀ j, A i j) (fun i ↦ ∀ j, B i j)
  let g (x : ∀ i, (∀ j, A i j) × (∀ j, B i j)) := fun i ↦ zipEquiv (A i) (B i) (x i)
  change L.push (g ∘ f) = _
  rw [← push_comp]
  have he : L.push f = pi (fun i ↦ (pi (μ i)).prod (pi (ν i))) := push_zip _ _
  rw [he]
  unfold g
  rw [push_pi]
  congr 1
  funext i
  exact push_zip _ _

theorem push_transpose {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : ι → κ → Type*} [∀ i j, Fintype (A i j)] (μ : ∀ i j, Law (A i j)) :
    (pi fun i ↦ pi (μ i)).push (Equiv.piComm A) = pi (fun j ↦ pi (fun i ↦ μ i j)) := by
  apply Law_ext
  intro x
  rw [push_equiv_mass]
  change (∏ i, ∏ j, (μ i j).mass (x j i)) = ∏ j, ∏ i, (μ i j).mass (x j i)
  exact Finset.prod_comm

theorem bernoulli_ident (μ : Law Bool) :
    μ = bernoulli (μ.mass true) (show μ.mass true ∈ Set.Icc (0:ℝ) 1 from
      ⟨μ.nonneg _, (mean_eq_mass μ true) ▸ (prob_unit μ (· = true)).2⟩) := by
  apply Law_ext
  intro a
  have h := μ.total
  rw [Fintype.sum_bool] at h
  cases a
  · change μ.mass false = 1 - μ.mass true
    linarith
  · rfl

theorem bernoulli_mono {p q : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (h : p ≤ q) (f : Bool → ℝ) (hf : f false ≤ f true) :
    (bernoulli p hp).mean f ≤ (bernoulli q hq).mean f := by
  rw [mean_bernoulli, mean_bernoulli]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hf)]

theorem bernoulli_pi_mono {n : ℕ} (p q : Fin n → ℝ)
    (hp : ∀ j, p j ∈ Set.Icc (0:ℝ) 1) (hq : ∀ j, q j ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ j, p j ≤ q j) (f : (Fin n → Bool) → ℝ)
    (hf : ∀ x y, (∀ j, x j = true → y j = true) → f x ≤ f y) :
    (pi fun j ↦ bernoulli (p j) (hp j)).mean f ≤
    (pi fun j ↦ bernoulli (q j) (hq j)).mean f := by
  induction n with
  | zero =>
    let x : Fin 0 → Bool := Fin.elim0
    have he : f = fun _ ↦ f x := funext fun y ↦ congrArg f (Subsingleton.elim y x)
    rw [he, mean_const, mean_const]
  | succ n ih =>
    rw [mean_cons, mean_cons]
    refine le_trans (b := (bernoulli (p 0) (hp 0)).mean fun a ↦
      (pi fun j : Fin n ↦ bernoulli (q j.succ) (hq j.succ)).mean (fun x ↦ f (Fin.cons a x))) ?_ ?_
    · refine mean_mono _ fun a ↦ ih _ _ _ _ (fun j ↦ h j.succ) _ fun x y hx ↦ hf _ _ ?_
      intro j
      exact Fin.cases (by simp) (fun k ↦ by simpa only [Fin.cons_succ] using hx k) j
    · apply bernoulli_mono _ _ (h 0)
      exact mean_mono _ (fun x ↦ hf _ _ (fun j ↦ Fin.cases (by simp) (fun k ↦ by simp) j))

end DSICRevenueGap.Law
end
