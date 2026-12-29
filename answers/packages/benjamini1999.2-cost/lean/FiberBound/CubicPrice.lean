module

public import FiberBound.CubicDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Cubic

def positions (i : Direction) := univ.filter fun u => port u = i

lemma two_positions : ∀ i : Direction, #(positions i) = 2 := by decide

lemma port_cap (M : Finset Seat) (i : Direction) : #(M.filter fun u => port u = i) ≤ 2 := by
  rw [← two_positions i]
  exact card_le_card (filter_subset_filter _ (subset_univ M))

lemma full_iff (M : Finset Seat) (i : Direction) :
    i ∈ fullPorts M ↔ positions i ⊆ M := by
  simp only [fullPorts,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    have he : M.filter (fun u => port u = i) = positions i :=
      eq_of_subset_of_card_le (filter_subset_filter _ (subset_univ M))
        (by rw [two_positions,h])
    rw [← he]
    exact filter_subset _ _
  · intro h
    suffices M.filter (fun u => port u = i) = positions i by rw [this,two_positions]
    exact Subset.antisymm (filter_subset_filter _ (subset_univ M))
      (fun u hu => mem_filter.mpr ⟨h hu,(mem_filter.mp hu).2⟩)

namespace Price

def offset (i : Direction) (u : Seat) : Seat :=
  u - ⟨2*i.val,by have := i.isLt;omega⟩

def forward (i : Direction) (u : Seat) : ℕ :=
  [6,11,16,0,4,7,11,15,18,22].getD (offset i u).val 0

def backward (i : Direction) (u : Seat) : ℕ := 22 - forward i (u-1)

def cross (i : Direction) (u : Seat) : ℕ :=
  [1,0,0,1,1,2,1,1,2,1].getD (offset i u).val 0

lemma split_cycle : ∀ (i : Direction) (u : Seat),
    forward i u + backward i (u+1) = 22 := by decide

lemma split_port : ∀ i j : Direction, ∑ u ∈ positions j, cross i u = 2 := by decide

lemma prices : ∀ (i : Direction) (u : Seat),
    forward i u + backward i u + cross i u + (if port u = i then 20 else 0) = 27 := by
  decide


lemma cycle_le (M : Finset Seat) (i : Direction) :
    22 * cycleCount M ≤ ∑ u ∈ M, (forward i u + backward i u) := by
  let F := M.filter fun u => u+1 ∈ M
  have hi : Set.InjOn (fun u : Seat => u+1) F := fun _ _ _ _ h => add_right_cancel h
  have hs : F.image (fun u => u+1) ⊆ M := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp hu).2
  calc
    _ = ∑ u ∈ F, (forward i u + backward i (u+1)) := by
      simp [split_cycle,F,cycleCount,mul_comm]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← sum_image hi]
      exact add_le_add (sum_le_sum_of_subset (filter_subset _ _)) (sum_le_sum_of_subset hs)

lemma port_le (M : Finset Seat) (i : Direction) :
    2 * #(fullPorts M) ≤ ∑ u ∈ M, cross i u := by
  rw [← sum_fiberwise M port (cross i)]
  calc
    _ = ∑ j ∈ fullPorts M, ∑ u ∈ M with port u = j, cross i u := by
      have he (j) (h : j ∈ fullPorts M) :
          M.filter (fun u => port u = j) = positions j :=
        eq_of_subset_of_card_le (filter_subset_filter _ (subset_univ M))
          (by rw [two_positions,(mem_filter.mp h).2])
      rw [sum_congr rfl (fun j h => by rw [he j h,split_port] : ∀ j ∈ fullPorts M,
        ∑ u ∈ M with port u = j, cross i u = 2)]
      simp [mul_comm]
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

end Price

open Price

/-- Split weight 22 along each cycle edge and 2 along each full port.
The chosen full port saves 20 units at each of its ends. -/
theorem portPrice (M : Finset Seat) (h : (fullPorts M).Nonempty) :
    22 * cycleCount M + 2 * #(fullPorts M) + 40 ≤ 27 * M.card := by
  obtain ⟨i,hi⟩ := h
  have hs : ∑ u ∈ M, (if port u = i then 20 else 0) = 40 := by
    rw [← sum_filter,sum_const,(mem_filter.mp hi).2]
    decide
  have hh := add_le_add (cycle_le M i) (port_le M i)
  rw [← sum_add_distrib] at hh
  apply (Nat.add_le_add_right hh 40).trans
  rw [← hs,← sum_add_distrib]
  simp [prices,mul_comm]

end Cubic

end FiberBound
