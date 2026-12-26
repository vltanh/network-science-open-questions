module

public import OddDiameter.Scores

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter.Short

variable {V : Type*} [Fintype V] {G : V → Finset V} {x b y z u v w c a : V} {k s n t i j : ℕ}
  {T : Search G x (2*k+1)}

open Search

namespace Root

variable (R : Root T s t b w)

noncomputable def centre : ℤ := 2*((k : ℤ)+1)*T.unused b - R.discount b

lemma centre_floor : 4*(T.unused b : ℤ) ≤ R.centre := by
  have hs := R.hs
  have ht := R.ht
  have he := R.eq
  have hh : 0 ≤ (T.unused b : ℤ) := by omega
  have hx : (s : ℤ)+1 ≤ k := by omega
  unfold centre discount
  split_ifs with hw
  · have ha : 1 ≤ (T.unused b : ℤ) := by rw [hw]; have := R.paid; omega
    nlinarith
  nlinarith

lemma centre_total :
    R.centre + ∑ y ∈ T.children b, R.score y ≤ 2*((G b).card : ℤ) - 2 := by
  have hw := R.below (T.branch_depth R.run R.back.branch)
  have hd := R.inside hw
  rw [T.cone_sum] at hd
  have hu : (T.units b : ℤ) = (excess G : ℤ)+1 := by rw [← R.units, Nat.cast_add]; simp
  have hm : (k : ℤ)*excess G+k+3 ≤ (T.count b : ℤ)+s := by
    rw [← Nat.cast_mul]
    have := R.bad
    have := R.count
    omega
  have he : (T.unused b : ℤ)+(T.children b).card = (G b).card := by have := T.slots b; omega
  rw [R.child_sum, R.depth, hu, centre]
  simp only [allowance, offset, le_refl, ite_true]
  linarith

noncomputable def free := (T.children b).filter fun y => R.score y = 0

lemma mem_free : y ∈ R.free ↔ y ∈ T.children b ∧ R.score y = 0 := mem_filter

noncomputable def busy := T.children b \ R.free

lemma split_children : T.unused b + R.busy.card + R.free.card = (G b).card := by
  have hh : R.busy.card + R.free.card = (T.children b).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have := T.slots b
  omega

lemma busy_cost {Y : Finset V} (hY : Y ⊆ R.busy) :
    2*(Y.card : ℤ) ≤ ∑ y ∈ Y, R.score y := by
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨hm, hn⟩ := mem_sdiff.mp (hY hy)
  exact R.even_head (R.child_depth hm) fun h => hn (R.mem_free.mpr ⟨hm, h⟩)

lemma subset_cost {Y : Finset V} (hY : Y ⊆ T.children b) :
    R.centre + ∑ y ∈ Y, R.score y ≤ 2*((G b).card : ℤ) - 2 :=
  le_trans (add_le_add_right (sum_le_sum_of_subset_of_nonneg hY
    (fun _ hy _ => R.nonneg (R.child_depth hy).ge)) _) R.centre_total

lemma count_free : T.unused b + 1 ≤ R.free.card := by
  have := R.subset_cost (Y := R.busy) sdiff_subset
  have := R.busy_cost (Subset.refl R.busy)
  have := R.centre_floor
  have := R.split_children
  omega

lemma choose_free : ∃ y, y ∈ R.free := card_pos.mp (by have := R.count_free; omega)

lemma child_bound (hy : y ∈ T.children b) : R.score y ≤ 2*(R.free.card : ℤ) := by
  have h₀ := R.subset_cost (insert_subset hy ((erase_subset y R.busy).trans sdiff_subset))
  rw [sum_insert (notMem_erase y R.busy)] at h₀
  have h₁ := R.busy_cost (erase_subset y R.busy)
  have h₂ := R.centre_floor
  have h₃ := R.split_children
  by_cases he : y ∈ R.busy
  · rw [card_erase_of_mem he] at h₁
    omega
  · rw [erase_eq_of_notMem he] at h₁ h₀
    omega

end Root

end OddDiameter.Short
