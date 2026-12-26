module

public import Proof.FiniteLaw

/-! # Two witnesses for a finite product law -/

@[expose] public section

open Finset Function
open scoped BigOperators

noncomputable section
namespace DSICRevenueGap.Witness


open Law
open scoped Classical

variable {n : ℕ} {τ : Fin n → Type*}
abbrev Space (τ : Fin n → Type*) := ∀ j, τ j

def miss (x y z : Space τ) : ℝ := ∑ j, indicator (x j ≠ y j ∧ x j ≠ z j)

def gap (F G : Space τ → Prop) (x : Space τ) : ℝ :=
  sInf {r | ∃ y, F y ∧ ∃ z, G z ∧ r = miss x y z}

theorem miss_nonneg (x y z : Space τ) : 0 ≤ miss x y z :=
  Finset.sum_nonneg fun _ _ ↦ indicator_nonneg _

theorem gap_le {F G : Space τ → Prop} (x : Space τ) {y z}
    (hy : F y) (hz : G z) : gap F G x ≤ miss x y z :=
  csInf_le ⟨0, fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ miss_nonneg _ _ _⟩ ⟨y, hy, z, hz, rfl⟩

theorem attains [∀ i, Fintype (τ i)] {F G : Space τ → Prop}
    (hF : ∃ x, F x) (hG : ∃ x, G x) (x : Space τ) :
    ∃ y, F y ∧ ∃ z, G z ∧ gap F G x = miss x y z := by
  let S := Finset.univ.filter (fun t : Space τ × Space τ ↦ F t.1 ∧ G t.2)
  obtain ⟨y, hy⟩ := hF
  obtain ⟨z, hz⟩ := hG
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image S (fun a ↦ miss x a.1 a.2)
    ⟨(y,z), by simp [S, hy, hz]⟩
  have hm := (Finset.mem_filter.mp ha).2
  refine ⟨a.1, hm.1, a.2, hm.2, le_antisymm (gap_le x hm.1 hm.2) ?_⟩
  exact le_csInf ⟨miss x a.1 a.2, a.1, hm.1, a.2, hm.2, rfl⟩
    (fun r ⟨u, hu, v, hv, hr⟩ ↦ hr ▸ hmin (u,v) (by simp [S, hu, hv]))

theorem exists_of_prob_pos {α : Type*} [Fintype α] {μ : Law α} {F : α → Prop}
    (hF : 0 < μ.prob F) : ∃ x, F x := by
  by_contra! h
  have he : μ.prob F = 0 := by
    change μ.mean (fun x ↦ indicator (F x)) = 0
    simp [indicator, h]
  linarith

variable {κ : Fin (n+1) → Type*}
abbrev Tail (κ : Fin (n+1) → Type*) := Space (fun i ↦ κ i.succ)

def slice (F : Space κ → Prop) (a : κ 0) (x : Tail κ) := F (Fin.cons a x)

def project (F : Space κ → Prop) (x : Tail κ) := ∃ a, slice F a x

theorem miss_cons (a b c : κ 0) (x y z : Tail κ) :
    miss (Fin.cons a x) (Fin.cons b y) (Fin.cons c z) =
      indicator (a ≠ b ∧ a ≠ c) + miss x y z := by
  simp [miss, Fin.sum_univ_succ]

theorem project_nonempty {F : Space κ → Prop} (h : ∃ x, F x) : ∃ x, project F x := by
  obtain ⟨x, h⟩ := h
  exact ⟨Fin.tail x, x 0, by simpa only [slice, Fin.cons_self_tail] using h⟩

theorem gap_both_project [∀ j, Fintype (κ j)] {F G : Space κ → Prop}
    (hF : ∃ x, F x) (hG : ∃ x, G x) (a : κ 0) (x : Tail κ) :
    gap F G (Fin.cons a x) ≤ gap (project F) (project G) x + 1 := by
  obtain ⟨y, ⟨b, hb⟩, z, ⟨c, hc⟩, he⟩ := attains (project_nonempty hF) (project_nonempty hG) x
  refine (gap_le (Fin.cons a x) hb hc).trans ?_
  rw [miss_cons, he]
  linarith [indicator_le_one (a ≠ b ∧ a ≠ c)]

theorem gap_left_section [∀ j, Fintype (κ j)] {F G : Space κ → Prop}
    (hG : ∃ x, G x) {a : κ 0} (hF : ∃ x, slice F a x) (x : Tail κ) :
    gap F G (Fin.cons a x) ≤ gap (slice F a) (project G) x := by
  obtain ⟨y, hy, z, ⟨c, hc⟩, he⟩ := attains hF (project_nonempty hG) x
  refine (gap_le (Fin.cons a x) hy hc).trans ?_
  simp [miss_cons, he, indicator]

theorem gap_right_section [∀ j, Fintype (κ j)] {F G : Space κ → Prop}
    (hF : ∃ x, F x) {a : κ 0} (hG : ∃ x, slice G a x) (x : Tail κ) :
    gap F G (Fin.cons a x) ≤ gap (project F) (slice G a) x := by
  obtain ⟨y, ⟨b, hb⟩, z, hz, he⟩ := attains (project_nonempty hF) hG x
  refine (gap_le (Fin.cons a x) hb hz).trans ?_
  simp [miss_cons, he, indicator]

def logBound (a b : ℝ) : ℝ := -(Real.log a + Real.log b) / Real.log 4

theorem log_four_positive : 0 < Real.log 4 := Real.log_pos (by norm_num)

theorem log_four_le : Real.log 4 ≤ 3/2 := by
  rw [show (4 : ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9]

theorem log_chord {u : ℝ} (hu : 1/4 ≤ u) (hu' : u ≤ 1) :
    -Real.log u / Real.log 4 ≤ 4/3*(1-u) := by
  let a := (4/3:ℝ)*(1-u)
  let b := 1-a
  have he : a • (1/4:ℝ) + b • (1:ℝ) = u := by simp [a,b,smul_eq_mul]; ring
  have hh := (strictConcaveOn_log_Ioi).concaveOn.2 (x := (1/4 : ℝ)) (y := 1)
    (by norm_num : (1/4 : ℝ) ∈ Set.Ioi 0) (by norm_num : (1:ℝ) ∈ Set.Ioi 0)
    (show 0 ≤ a by dsimp [a]; linarith) (show 0 ≤ b by dsimp [b,a]; linarith)
    (show a+b = 1 by dsimp [b]; ring)
  rw [he, Real.log_one, smul_zero, add_zero, one_div, Real.log_inv, smul_eq_mul] at hh
  exact (div_le_iff₀ log_four_positive).mpr (by dsimp [a] at hh; linarith)

theorem ratio_credit {a b : ℝ} (ha : a ∈ Set.Ioc 0 1) (hb : b ∈ Set.Ioc 0 1) :
    2/3*(2-a-b) ≤ logBound a b := by
  rw [logBound, le_div_iff₀ log_four_positive]
  have hn : 0 ≤ (2/3:ℝ)*(2-a-b) := by linarith [ha.2, hb.2]
  exact (mul_le_mul_of_nonneg_left log_four_le hn).trans (by
    linarith [Real.log_le_sub_one_of_pos ha.1, Real.log_le_sub_one_of_pos hb.1])

theorem logBound_mul {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    logBound (a*c) (b*d) = logBound a b + logBound c d := by
  rw [logBound, logBound, logBound, Real.log_mul ha.ne' hc.ne', Real.log_mul hb.ne' hd.ne']
  ring

theorem credit_window {a b X R : ℝ} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : X ≤ R+1)
    (hl : 0 < a → X ≤ R - Real.log a / Real.log 4)
    (hr : 0 < b → X ≤ R - Real.log b / Real.log 4) :
    X ≤ R + 2/3*(2-a-b) := by
  by_cases hu : max a b ≤ 1/4
  · linarith [le_max_left a b, le_max_right a b]
  have h' : X ≤ R - Real.log (max a b) / Real.log 4 := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab] at hu ⊢
      exact hr (by linarith)
    · rw [max_eq_left hba] at hu ⊢
      exact hl (by linarith)
  have hh := log_chord (le_of_lt (lt_of_not_ge hu)) (max_le ha hb)
  rw [neg_div] at hh
  linarith [le_max_left a b, le_max_right a b]

theorem prob_slice_bound [∀ j, Fintype (κ j)] (ν : Law (Tail κ))
    (F : Space κ → Prop) (a : κ 0) : ν.prob (slice F a) ≤ ν.prob (project F) :=
  prob_mono _ fun _ h ↦ ⟨a,h⟩

theorem prob_total_slices [∀ j, Fintype (κ j)] (μ : ∀ j, Law (κ j)) (F : Space κ → Prop) :
    (pi μ).prob F =
      (μ 0).mean (fun a ↦ (pi fun j : Fin n ↦ μ j.succ).prob (slice F a)) := by
  unfold prob
  rw [mean_cons]
  rfl

theorem log_left_div {u p q : ℝ} (hu : 0 < u) (hp : 0 < p) :
    logBound u q = logBound p q - Real.log (u/p) / Real.log 4 := by
  rw [logBound, logBound, Real.log_div hu.ne' hp.ne']
  ring

theorem log_right_div {u p q : ℝ} (hu : 0 < u) (hq : 0 < q) :
    logBound p u = logBound p q - Real.log (u/q) / Real.log 4 := by
  rw [logBound, logBound, Real.log_div hu.ne' hq.ne']
  ring

theorem head_credit [∀ j, Fintype (κ j)] (μ : ∀ j, Law (κ j))
    {F G : Space κ → Prop} (hF : 0 < (pi μ).prob F) (hG : 0 < (pi μ).prob G)
    (ih : ∀ (f g : Tail κ → Prop),
      0 < (pi fun j : Fin n ↦ μ j.succ).prob f →
      0 < (pi fun j : Fin n ↦ μ j.succ).prob g →
      (pi fun j : Fin n ↦ μ j.succ).mean (gap f g) ≤
        logBound ((pi fun j : Fin n ↦ μ j.succ).prob f) ((pi fun j : Fin n ↦ μ j.succ).prob g)) :
    (pi μ).mean (gap F G) ≤ logBound ((pi μ).prob F) ((pi μ).prob G) := by
  let ν := pi fun j : Fin n ↦ μ j.succ
  let p := ν.prob (project F)
  let q := ν.prob (project G)
  have hf : 0 < p := hF.trans_le (by
    rw [prob_total_slices, ← (μ 0).mean_const p]
    exact mean_mono _ fun a ↦ prob_slice_bound ν F a)
  have hg : 0 < q := hG.trans_le (by
    rw [prob_total_slices, ← (μ 0).mean_const q]
    exact mean_mono _ fun a ↦ prob_slice_bound ν G a)
  let f (a : κ 0) := ν.prob (slice F a) / p
  let g (a : κ 0) := ν.prob (slice G a) / q
  have h₁ (a : κ 0) : f a ≤ 1 := (div_le_one hf).mpr (prob_slice_bound _ _ _)
  have h₂ (a : κ 0) : g a ≤ 1 := (div_le_one hg).mpr (prob_slice_bound _ _ _)
  have hF' := exists_of_prob_pos hF
  have hG' := exists_of_prob_pos hG
  have hx (a : κ 0) :
      ν.mean (fun x ↦ gap F G (Fin.cons a x)) ≤ logBound p q + 2/3*(2-f a-g a) := by
    apply credit_window (h₁ a) (h₂ a)
    · refine (mean_mono _ (gap_both_project hF' hG' a)).trans ?_
      rw [mean_add, mean_const]
      exact add_le_add (ih _ _ hf hg) le_rfl
    · intro h
      have hm := (div_pos_iff.mp h).resolve_right (fun he ↦ (not_lt_of_ge hf.le) he.2) |>.1
      exact (mean_mono _ (gap_left_section hG' (exists_of_prob_pos hm))).trans
        ((ih _ _ hm hg).trans_eq (log_left_div hm hf))
    · intro h
      have hm := (div_pos_iff.mp h).resolve_right (fun he ↦ (not_lt_of_ge hg.le) he.2) |>.1
      exact (mean_mono _ (gap_right_section hF' (exists_of_prob_pos hm))).trans
        ((ih _ _ hf hm).trans_eq (log_right_div hm hg))
  rw [mean_cons μ]
  refine (mean_mono _ hx).trans ?_
  rw [mean_add, mean_const, mean_smul, mean_sub, mean_sub, mean_const]
  have he₁ : (μ 0).mean f = (pi μ).prob F / p := by
    simp only [f, div_eq_inv_mul, mean_smul, ← prob_total_slices μ F, div_eq_inv_mul, ν]
  have he₂ : (μ 0).mean g = (pi μ).prob G / q := by
    simp only [g, div_eq_inv_mul, mean_smul, ← prob_total_slices μ G, div_eq_inv_mul, ν]
  rw [he₁, he₂]
  have h₃ : (pi μ).prob F / p ∈ Set.Ioc 0 1 := ⟨div_pos hF hf, by
    rw [div_le_one hf, prob_total_slices, ← mean_const (μ 0) p]
    exact mean_mono _ fun a ↦ prob_slice_bound ν F a⟩
  have h₄ : (pi μ).prob G / q ∈ Set.Ioc 0 1 := ⟨div_pos hG hg, by
    rw [div_le_one hg, prob_total_slices, ← mean_const (μ 0) q]
    exact mean_mono _ fun a ↦ prob_slice_bound ν G a⟩
  refine (add_le_add_right (ratio_credit h₃ h₄) _).trans_eq ?_
  rw [← logBound_mul hf hg h₃.1 h₄.1]
  congr 1 <;> field_simp

/-- The expected number of coordinates missed by two witnesses from the two sets. -/
theorem mean_gap {n : ℕ} {τ : Fin n → Type*} [∀ j, Fintype (τ j)]
    (μ : ∀ j, Law (τ j)) {F G : Space τ → Prop}
    (hF : 0 < (pi μ).prob F) (hG : 0 < (pi μ).prob G) :
    (pi μ).mean (gap F G) ≤ logBound ((pi μ).prob F) ((pi μ).prob G) := by
  induction n with
  | zero =>
    have he (x : Space τ) : gap F G x = 0 := by
      obtain ⟨y, _, z, _, he⟩ := attains (exists_of_prob_pos hF) (exists_of_prob_pos hG) x
      rw [he, miss, Finset.univ_eq_empty, Finset.sum_empty]
    rw [show gap F G = fun _ ↦ 0 from funext he, mean_const]
    apply div_nonneg _ log_four_positive.le
    linarith [Real.log_nonpos hF.le (prob_unit _ _).2, Real.log_nonpos hG.le (prob_unit _ _).2]
  | succ n ih =>
    exact head_credit μ hF hG (fun f g hf hg ↦ ih _ hf hg)

theorem half_cover [∀ j, Fintype (τ j)] (μ : ∀ j, Law (τ j)) (F : Space τ → Prop)
    (h : 1/2 ≤ (pi μ).prob F) : (pi μ).mean (gap F F) ≤ 1 := by
  have hp : 0 < (pi μ).prob F := by linarith
  refine (mean_gap μ hp hp).trans ?_
  rw [logBound, div_le_iff₀ log_four_positive, one_mul]
  have hl := Real.log_le_log (show 0 < (1/2 : ℝ) by norm_num) h
  rw [one_div, Real.log_inv] at hl
  rw [show (4 : ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith

end DSICRevenueGap.Witness
end
