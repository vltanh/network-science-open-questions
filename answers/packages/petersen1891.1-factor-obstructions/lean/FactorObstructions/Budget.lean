module

public import FactorObstructions.Criterion
public import FactorObstructions.Bipartite

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

variable {I : Type*} [Fintype I] {A B : Finset V} {C : I → Finset V} {d : ℝ}

noncomputable def localDeficit (G : Graph V E) (d : ℝ) (A : Finset V) :=
  ∑ v ∈ A, (d - ((G.star v).card : ℝ))

noncomputable def surplus (G : Graph V E) (A B : Finset V) (C : I → Finset V) : ℝ :=
  (A.card : ℝ) - B.card - ∑ i, (((G.boundary A (C i)).card / 2 : ℕ) : ℝ)

noncomputable def penalty (G : Graph V E) (d : ℝ) (A S : Finset V) : ℝ :=
  (d - 4) * (((G.boundary A S).card / 2 : ℕ) : ℝ) +
    (G.cut S).card - ((2 : ℕ) : ℝ) * (((G.boundary A S).card % 2 : ℕ) : ℝ)

omit [Fintype V] in
lemma localDeficit_eq (gl : G.Loopless) (d : ℝ) (A : Finset V) :
    G.localDeficit d A = d * A.card - (G.cut A).card - 2 * (G.inside A).card := by
  have ht := volume_inside gl univ A
  simp only [univ_inter] at ht
  have he : (∑ v ∈ A, ((G.star v).card : ℝ)) =
      (G.cut A).card + 2 * ((G.inside A).card : ℝ) := by exact_mod_cast ht
  rw [localDeficit,sum_sub_distrib,sum_const,nsmul_eq_mul,he]
  ring

omit [Fintype V] in
lemma localDeficit_nonneg (hd : G.DegreeCap d) (A : Finset V) :
    0 ≤ G.localDeficit d A := sum_nonneg fun _ _ => sub_nonneg.mpr (hd _)

omit [Fintype V] in
lemma localDeficit_zero (hd : G.DegreeCap d) (h : G.localDeficit d A = 0)
    (hv : v ∈ A) : ((G.star v).card : ℝ) = d := by
  have ht := single_le_sum (f := fun v => d - ((G.star v).card : ℝ))
    (fun u _ => sub_nonneg.mpr (hd u)) hv
  unfold localDeficit at h
  linarith [hd v]

omit [Fintype V] [Fintype I] in
lemma Regions.penalty_eq (r : G.Regions A B C) (i : I) (d : ℝ) :
    G.penalty d A (C i) = d * (((G.boundary A (C i)).card / 2 : ℕ) : ℝ) +
      (G.boundary B (C i)).card - (G.boundary A (C i)).card := by
  have hc := r.region_count univ i
  simp only [univ_inter] at hc
  have hq := Nat.mod_add_div (G.boundary A (C i)).card 2
  have he : (((G.boundary A (C i)).card % 2 : ℕ) : ℝ) +
      2 * (((G.boundary A (C i)).card / 2 : ℕ) : ℝ) = (G.boundary A (C i)).card :=
    by exact_mod_cast hq
  rw [penalty,hc,Nat.cast_add]
  linarith

omit [Fintype V] in
lemma Regions.charge (r : G.Regions A B C) (gl : G.Loopless) (d : ℝ) :
    G.localDeficit d A = d * G.surplus A B C + G.localDeficit d B +
      2 * (G.inside B).card + ∑ i, G.penalty d A (C i) := by
  have hl := r.left_count univ
  have hr := r.right_count univ
  simp only [univ_inter] at hl hr
  have h₁ : ((G.cut A).card : ℝ) = (G.boundary A B).card +
      ∑ i, ((G.boundary A (C i)).card : ℝ) := by exact_mod_cast hl
  have h₂ : ((G.cut B).card : ℝ) = (G.boundary A B).card +
      ∑ i, ((G.boundary B (C i)).card : ℝ) := by exact_mod_cast hr
  simp only [r.penalty_eq, sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [localDeficit_eq gl,localDeficit_eq gl,r.independent.empty,card_empty,Nat.cast_zero,
    h₁,h₂,surplus]
  ring

theorem Regions.budget (r : G.Regions A B C) (gl : G.Loopless) (d : ℝ) :
    G.deficit d = d * G.surplus A B C + 2 * G.localDeficit d B +
      (∑ i, G.localDeficit d (C i)) + 2 * (G.inside B).card +
      ∑ i, G.penalty d A (C i) := by
  have hs : G.localDeficit d A + G.localDeficit d B + (∑ i, G.localDeficit d (C i)) =
      G.deficit d := r.sum _
  rw [← hs,r.charge gl]
  ring

omit [Fintype V] in
lemma Obstruction.surplus (r : G.Obstruction A B C) : 1 ≤ G.surplus A B C := by
  have h : (B.card : ℝ) + (∑ i, (((G.boundary A (C i)).card / 2 : ℕ) : ℝ)) + 1 ≤
      A.card := by exact_mod_cast Nat.succ_le_of_lt r.excess
  unfold Graph.surplus
  linarith

end FactorObstructions.Graph
