module

public import DimerLimit.LadderBalancedTransfer

public section

open Finset

namespace DimerLimit.Ladder

variable {H i : ℕ}

theorem zero_part (H : ℕ) : Z H 0 = 1 := by
  have eq : ensemble (graph 0) = {∅} := by
    ext M
    simp
    rintro rfl
    simp [Matching]
  rw [Z,total,eq,sum_singleton,wt_empty]

theorem upper_step (lt : i < H)
    (z : Z H i ≤ (2 * i + 1 : ℝ) * (1 + 4 * eps H i))
    (u : ∀ s, U H i s ≤ 1 + (2 * i + 1 : ℝ) * (eps H i + 2 * eps H i ^ 2))
    (d : total H (i+1) (dominos i) ≤ (2 * i + 1 : ℝ) * (1 + 2 * eps H i) / 2) :
    Z H (i+1) ≤ (2 * (i+1 : ℕ) + 1 : ℝ) * (1 + 4 * eps H (i+1)) ∧
    ∀ s, U H (i+1) s ≤ 1 + (2 * (i+1 : ℕ) + 1 : ℝ) * (eps H (i+1) + 2 * eps H (i+1) ^ 2) := by
  have p := eps_pos H i
  have q := eps_small lt
  have v := mul_le_mul_of_nonneg_left z p.le
  have e : 0 ≤ eps H i * (1 - 4 * eps H i) := mul_nonneg p.le (by linarith)
  have f := mul_nonneg (by positivity : 0 ≤ 2 * (i : ℝ) + 1) e
  have g : 0 ≤ (2 * (i : ℝ) + 1) * eps H i ^ 2 := by positivity
  rw [eps_step lt]
  push_cast
  constructor
  · linarith only [partition_step lt,u false,u true,d,v,z,p,f]
  · intro s
    linarith only [tip_step lt s,u (!s),v,p,g,sq_nonneg (eps H i)]

theorem transfer_bound (le : i ≤ H) :
    Z H i ≤ (2 * i + 1 : ℝ) * (1 + 4 * eps H i) ∧
    ∀ s, U H i s ≤ 1 + (2 * i + 1 : ℝ) * (eps H i + 2 * eps H i ^ 2) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero =>
      have p := eps_pos H 0
      constructor
      · rw [zero_part]
        push_cast
        linarith
      · intro s
        have sub : tips 0 s ⊆ ensemble (graph 0) := fun _ h => (mem_tips.mp h).1
        have b : U H 0 s ≤ Z H 0 := total_mono H _ sub
        rw [zero_part] at b
        push_cast
        linarith [sq_nonneg (eps H 0)]
    | succ i =>
      obtain ⟨z,u⟩ := ih i (Nat.lt_succ_self i) (by omega)
      refine upper_step le z u ?_
      cases i with
      | zero =>
        have p := eps_pos H 0
        simp [total,dominos]
        positivity
      | succ i =>
        rw [domino_total le,eps_step (by omega : i < H)]
        have b := (ih i (by omega) (by omega)).1
        have p := eps_pos H i
        push_cast
        linarith

theorem balanced_upper (H : ℕ) : Z H H ≤ 3 * (2 * H + 1 : ℝ) := by
  have b := (transfer_bound (le_refl H)).1
  have e : eps H H = 1/2 := by simp [eps,factor]
  rw [e] at b
  linarith

theorem total_ratio (H : ℕ) (D : Finset (Edges ℕ)) :
    total H H D / Z H H = (∑ M ∈ D, mass (balanced H) M) / part (graph H) (balanced H) := by
  have eq (D : Finset (Edges ℕ)) :
      total H H D = (∑ M ∈ D, mass (balanced H) M) / scale H H := by
    rw [total,sum_div]
    rfl
  rw [Z,eq,eq,part]
  have p := scale_pos H H
  field_simp

theorem Z_pos (H : ℕ) : 0 < Z H H := by
  have hb (e) (_ : e ∈ graph H) := (balanced_pos H e).le
  have eq : Z H H = part (graph H) (balanced H) / scale H H := by
    rw [Z,total,part,sum_div]
    rfl
  rw [eq]
  exact div_pos (part_pos hb) (scale_pos H H)

theorem scaled_total {D : Finset (Edges ℕ)} {r : ℝ} (p : 0 ≤ r) (w : r / 8 ≤ total H H D) :
    reserve H * r ≤ (∑ M ∈ D, mass (balanced H) M) / part (graph H) (balanced H) := by
  rw [← total_ratio]
  apply (le_div_iff₀ (Z_pos H)).mpr
  rw [reserve,div_mul_eq_mul_div,one_mul,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 24 * (2 * H + 1 : ℝ))).mpr
  have b := mul_le_mul_of_nonneg_left (balanced_upper H) p
  have c := mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ 24 * (2 * H + 1 : ℝ))
  linarith only [b,c]

end DimerLimit.Ladder
