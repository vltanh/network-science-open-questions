module

public import FiberBound.Winners
public import FiberBound.Charges
public import FiberBound.Transfer

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Incidence

variable {Q : Type}

variable [Fintype Q]

def load (g : Equiv.Perm Q → Q) (i : Q) : ℕ := (univ.filter fun σ => g σ = i).card

lemma load_cross (f g : Equiv.Perm Q → Q) :
    (∑ σ, (load f (g σ):ℝ)) = ∑ i, (load f i:ℝ)*load g i := by
  rw [← sum_fiberwise_of_maps_to (t := univ) (g := g) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr (g := fun _ => (load f i:ℝ)) rfl
    (fun σ h => by rw [(mem_filter.mp h).2]),sum_const,nsmul_eq_mul,mul_comm]
  rfl

lemma load_total (f : Equiv.Perm Q → Q) :
    (∑ σ, (load f (f σ):ℝ)) = collisions f := by
  apply sum_congr rfl
  intro σ _
  rw [sum_boole]
  simp [load,eq_comm]

lemma load_square (f : Equiv.Perm Q → Q) :
    ∑ i, (load f i:ℝ)^2 = collisions f := by
  simp only [sq]
  rw [← load_cross,load_total]

lemma collision_product (f g : Equiv.Perm Q → Q) :
    (∑ σ, (load f (g σ):ℝ)) ≤ (collisions f + collisions g)/2 := by
  rw [load_cross,← load_square,← load_square,← sum_add_distrib,sum_div]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg ((load f i:ℝ)-load g i)]

variable [Nonempty Q]

lemma collision_bound (J : Finset Q) (hj : J.Nonempty) (f : Equiv.Perm Q → Q)
    (hf : ∀ σ, f σ ∈ chosen J σ) :
    collisions f ≤ ∑ σ, ∑ τ, ratio J σ τ := by
  let g := fun σ => winner (load f) (chosen J σ)
  have h : collisions f ≤ ∑ σ, (load f (g σ):ℝ) := by
    rw [← load_total]
    exact sum_le_sum fun σ _ => Nat.cast_le.mpr (winner_max _ (hf σ))
  have h' : collisions f ≤ (collisions f + collisions g)/2 := h.trans (collision_product _ _)
  rw [← winner_collisions (load f) J hj]
  change collisions f ≤ collisions g
  linarith

variable {M : Type} [Group M] {c : Flag M Q → Finset (Flag M Q)}

omit [Nonempty Q] in
@[simp] lemma slice_eq (K : Finset (Flag M Q)) (x : Bags M Q) : Bag.slice K x = occupied K x := by
  ext; simp

/-- Assign a flag to the most frequent label in its cell if eligible. -/
def assign (J : Finset Q) (c : Flag M Q → Finset (Flag M Q)) (σ : Equiv.Perm Q) :=
  let i := select J (occupied (c (1,σ)) 1)
  if i ∈ chosen J σ then i else winner (fun _ => 0) (chosen J σ)

lemma assign_mem (J : Finset Q) (hj : J.Nonempty) (σ : Equiv.Perm Q) :
    assign J c σ ∈ chosen J σ := by
  dsimp only [assign]
  split
  · assumption
  · exact (winner_spec _ (show (chosen J σ).Nonempty from hj.map)).1

lemma part_load (J : Finset Q) (hc : cells c) (K : Finset (Flag M Q)) (hk : K ∈ Bag.pieces c) :
    most J (occupied K 1)^2 ≤
      ∑ σ ∈ occupied K 1, (load (assign J c) (assign J c σ):ℝ) := by
  let C := occupied K 1
  let i := select J C
  have he (σ : Equiv.Perm Q) (h : σ ∈ uses J C i) : assign J c σ = i := by
    have hσ := (mem_uses _ _ _ _).mp h
    have heq : c (1,σ) = K := (Bag.piece_mem hc hk σ).mp (mem_occupied.mp hσ.1)
    unfold assign
    rw [heq]
    exact ite_eq_left hσ.2
  have hl : (uses J C i).card ≤ load (assign J c) i := by
    exact card_le_card (fun σ hσ => mem_filter.mpr ⟨mem_univ _,he _ hσ⟩)
  calc
    _ = ∑ _ ∈ uses J C i, ((uses J C i).card:ℝ) := by rw [sum_const,nsmul_eq_mul,sq]; rfl
    _ ≤ ∑ σ ∈ uses J C i, (load (assign J c) (assign J c σ):ℝ) := by
      exact sum_le_sum fun σ hσ => by rw [he σ hσ]; exact_mod_cast hl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

lemma bag_squares (J : Finset Q) (hj : J.Nonempty) (hc : cells c) :
    ∑ K ∈ Bag.pieces c, most J (occupied K 1)^2 ≤ ∑ σ, ∑ τ, ratio J σ τ := by
  refine le_trans ?_ (collision_bound J hj (assign J c) (assign_mem J hj))
  rw [← load_total,Bag.sum_pieces hc]
  simp only [slice_eq]
  exact sum_le_sum (part_load J hc)

end Incidence

end FiberBound
