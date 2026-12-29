module

public import FiberBound.AxisEstimate
public import FiberBound.AxisCoordinates
public import FiberBound.Components

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

namespace Rows

def edge (x : Words) (i : ℕ) : Gate := (vert true^(i+1)*x,false)

lemma edge_inj (x : Words) : Function.Injective (edge x) := by
  intro i j h
  have hv := congrArg (fun p => height true p.1) h
  simp [edge] at hv
  omega

lemma edge_toward (x : Words) (i : ℕ) : toward x (edge x i) := by
  have h := walk_pow 1 (true,false) (i+1) (by simp) (Nat.succ_pos i)
  rw [one_mul] at h
  unfold toward edge
  simp only [mul_inv_rev,mul_inv_cancel_left,←inv_pow,vert_inv]
  exact h

lemma parent (x : Words) (i : ℕ) : (turn (edge x i)).1 = vert true^i*x := by
  have h : vert false * vert true = 1 := by
    simpa using inv_mul_cancel (vert true)
  simp [edge,turn,pow_succ',← mul_assoc,h]

variable {A B : Finset ℕ} {n : ℕ}

lemma contains (x : Words) {i : ℕ} (hi : i < n) (h : B ⊆ A) :
    B ⊆ slots A (array B n x) (vert true^i*x) :=
  fun _ hm => mem_slots.mpr ⟨h hm,array_mem hi hm⟩

lemma array_edges (x : Words) (n : ℕ) (hB : B.Nonempty) (h : B ⊆ A) :
    n*B.card^2 ≤ edgeCount A (array B (n+1) x) x := by
  let D := (range n).image (edge x)
  have hc : D.card = n := by
    unfold D
    rw [card_image_of_injective _ (edge_inj x),card_range]
  have hg : D ⊆ gates A (array B (n+1) x) x := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    have hn := mem_range.mp hi
    exact mem_gates.mpr ⟨hB.mono (contains x (Nat.succ_lt_succ hn) h),edge_toward x i⟩
  unfold edgeCount
  apply le_trans _ (sum_le_sum_of_subset hg)
  have hsum : n*B.card^2 = ∑ _ ∈ D, B.card^2 := by simp [hc]
  rw [hsum]
  apply sum_le_sum
  intro e he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  rw [parent,pow_two]
  have hn := mem_range.mp hi
  exact Nat.mul_le_mul (card_le_card (contains x (Nat.succ_lt_succ hn) h))
    (card_le_card (contains x (Nat.lt_succ_of_lt hn) h))

lemma array_mean (x : Words) (hn : 0 < n) (hB : B.Nonempty) (h : B ⊆ A) :
    2*(B.card:ℝ)*(1-1/(n:ℝ)) ≤
       meanCell (induced (adjacent A)) (array B n x) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [meanCell,total_edges A _ x,array_card,Nat.cast_mul,Nat.cast_succ]
    have hc : 0 < (B.card:ℝ) := by exact_mod_cast card_pos.mpr hB
    have he : (m:ℝ)*(B.card:ℝ)^2 ≤ edgeCount A (array B (m+1) x) x :=
      by exact_mod_cast array_edges x m hB h
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = 2 * m * (B.card:ℝ)^2 := by
        field_simp
        ring
      _ ≤ _ := by linarith

lemma to_limit (x y : ℝ) (h : ∀ n : ℕ, 0 < n → x*(1-1/(n:ℝ)) ≤ y) :
    x ≤ y := by
  by_contra! hy
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (x/(x-y)))
  have hp := (lt_of_le_of_lt (le_max_left _ _) hn)
  have h₁ := (div_lt_iff₀ (sub_pos.mpr hy)).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  have h₂ := h n (by exact_mod_cast hp)
  rw [mul_sub,mul_one,←mul_div_assoc,mul_one,sub_le_comm,le_div_iff₀ hp] at h₂
  linarith

end Rows

/-- Companion Proposition 21 `prop:axisFinite`.
The finite degree supremum is 2k and the boundary infimum is 2k²−2k. -/
theorem axisFinite (A : Finset ℕ) (h₀ : 0 ∈ A) (h₁ : A.gcd id = 1) :
    IsLUB (finiteScores (adjacent A)) (2*(A.card:ℝ)) ∧
    IsGLB (boundaryRatios frame (jumps A)) (2*(A.card:ℝ)^2-2*A.card) := by
  have ha : IsLUB (finiteScores (adjacent A)) (2*(A.card:ℝ)) := by
    constructor
    · rintro _ ⟨K,hK,rfl⟩
      have h : 0 < (K.card:ℝ) := by exact_mod_cast card_pos.mpr hK
      rw [total_edges A K 1,div_le_iff₀ h,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Capacity.upper A h₀ K 1) (by norm_num)
    intro y hy
    apply Rows.to_limit
    intro n hn
    apply le_trans (Rows.array_mean 1 hn ⟨0,h₀⟩ (Subset.refl A))
    exact hy ⟨_,⟨_,array_mem hn h₀⟩,rfl⟩
  refine ⟨ha,?_⟩
  have hb := (isoperimetry _ _ _ (axisGraph A h₀ h₁).1.1 _).mp ha
  simpa [jump_count] using hb

end Axis

end FiberBound
