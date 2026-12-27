module

public import SpectralMatching.SwitchBounds

@[expose] public section

open Finset

namespace SpectralMatching

variable {V : Type} [Fintype V] [DecidableEq V]
variable {P W : V → V → ℝ} {r : V → ℝ} {F : Finset V} {σ : V → V} {x z : V}

namespace Switching

theorem weight_scale (scale : ∀ i j, P i j = r i * r j * W i j) (hs : σ ∈ matchings F) :
    (∏ i ∈ F, r i) * matchingWeight P σ = (∏ i, r i) * matchingWeight W σ := by
  let idx := Fintype.equivFin V
  let a (i : V) := if idx i < idx (σ i) then r i else 1
  let b (i : V) := if idx i < idx (σ i) then r (σ i) else 1
  obtain ⟨hi, hf⟩ := mem_matchings.mp hs
  let e : V ≃ V := ⟨σ, σ, hi, hi⟩
  have split : matchingWeight P σ = ((∏ i, a i) * ∏ i, b i) * matchingWeight W σ := by
    unfold matchingWeight
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl ?_
    intro i _
    change (if idx i < idx (σ i) then P i (σ i) else 1) =
      a i * b i * (if idx i < idx (σ i) then W i (σ i) else 1)
    by_cases h : idx i < idx (σ i) <;> simp [a, b, h, scale]
  have total : (∏ i ∈ F, r i) * ((∏ i, a i) * ∏ i, b i) = ∏ i, r i := by
    have outside : ∏ i ∈ F, r i = ∏ i, if i ∈ F then r i else 1 := by
      rw [← prod_filter, filter_mem_eq_inter, univ_inter]
    rw [outside, ← e.prod_comp b, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl ?_
    intro i _
    change (if i ∈ F then r i else 1) * (a i * b (σ i)) = r i
    by_cases h : i ∈ F
    · simp [a, b, h, (hf i).mpr h]
    have hn : idx i ≠ idx (σ i) := idx.injective.ne (fun he => h ((hf i).mp he.symm))
    rcases lt_or_gt_of_ne hn with hlt|hgt
    · simp [a, b, hi i, h, hlt, not_lt_of_ge hlt.le]
    · simp [a, b, hi i, h, hgt, not_lt_of_ge hgt.le]
  rw [split, ← mul_assoc, total]

end Switching

/-- Scale each edge by the product of the factors at its endpoints. -/
theorem partition_scale (scale : ∀ i j, P i j = r i * r j * W i j) (F : Finset V) :
    (∏ i ∈ F, r i) * partition P F = (∏ i, r i) * partition W F := by
  unfold partition
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun _ hs => Switching.weight_scale scale hs

theorem ratio_scale (scale : ∀ i j, P i j = r i * r j * W i j)
    (hr : ∀ i, 0 < r i) (hxz : x ≠ z) :
    partition W {x,z} / partition W ∅ =
      r x * r z * (partition P {x,z} / partition P ∅) := by
  have h0 : partition P ∅ = (∏ i, r i) * partition W ∅ := by
    simpa using partition_scale scale ∅
  have h1 : r x * r z * partition P {x,z} = (∏ i, r i) * partition W {x,z} := by
    rw [← prod_pair hxz, partition_scale scale]
  have hpos : 0 < ∏ i, r i := prod_pos fun i _ => hr i
  rw [← mul_div_assoc, h1, h0, mul_div_mul_left _ _ hpos.ne']

namespace Switching

theorem half_card (hs : σ ∈ matchings F) :
    (univ.filter (fun i => Fintype.equivFin V i < Fintype.equivFin V (σ i))).card =
      (Fintype.card V - F.card) / 2 := by
  let idx := Fintype.equivFin V
  let a (i : V) : ℕ := if idx i < idx (σ i) then 1 else 0
  obtain ⟨hi, hf⟩ := mem_matchings.mp hs
  let e : V ≃ V := ⟨σ, σ, hi, hi⟩
  have h : (∑ i, a i) + (∑ i, a (e i)) + (∑ i, if i ∈ F then 1 else 0) =
      Fintype.card V := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    calc
      _ = ∑ _i : V, 1 := by
        refine sum_congr rfl ?_
        intro i _
        change a i + a (σ i) + (if i ∈ F then 1 else 0) = 1
        by_cases h : i ∈ F
        · simp [a, h, (hf i).mpr h]
        have hn : idx i ≠ idx (σ i) := idx.injective.ne (fun he => h ((hf i).mp he.symm))
        rcases lt_or_gt_of_ne hn with hlt|hgt
        · simp [a, h, hi i, hlt, not_lt_of_ge hlt.le]
        · simp [a, h, hi i, hgt, not_lt_of_ge hgt.le]
      _ = _ := by simp
  rw [e.sum_comp a, ← card_filter (fun i => i ∈ F), filter_mem_eq_inter, univ_inter] at h
  rw [card_filter]
  change (∑ i, a i) = _
  omega

end Switching

theorem partition_scalar {d : ℝ} (scale : ∀ i j, W i j = d * P i j) (F : Finset V) :
    partition W F = d ^ ((Fintype.card V - F.card) / 2) * partition P F := by
  unfold partition
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro σ hs
  rw [← Switching.half_card hs, ← prod_const, prod_filter]
  unfold matchingWeight
  rw [← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro i _
  split <;> simp [scale]

theorem deletion_scalar {d : ℝ} (scale : ∀ i j, W i j = d * P i j) (hd : d ≠ 0)
    (hF : F.card = 2) :
    partition P F / partition P ∅ = d * (partition W F / partition W ∅) := by
  have hc : F.card ≤ Fintype.card V := card_le_univ _
  have he : Fintype.card V / 2 = (Fintype.card V - F.card) / 2 + 1 := by omega
  rw [partition_scalar scale F, partition_scalar scale ∅, card_empty, Nat.sub_zero, he,
    pow_succ, ← mul_div_assoc, mul_left_comm d, ← mul_assoc, mul_div_mul_left]
  exact mul_ne_zero (pow_ne_zero _ hd) hd

end SpectralMatching
