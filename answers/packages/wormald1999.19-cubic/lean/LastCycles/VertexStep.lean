module

public import LastCycles.VertexCost

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} [Fintype V] {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}
variable {T U : Stamps V y}
  {b c : Graph V → Stamps V y → ℝ}
variable {f : Layout V r l} {u : Slot r l} {a : Slot r l → Fin (y+1)}

def loss (d m : ℕ) : ℝ :=
  2 * (2*((d:ℝ)+m)*d^2 + 8*(6*(d:ℝ)^2)^2)

lemma loss_nonneg (d m : ℕ) : 0 ≤ loss d m := by unfold loss; positivity

lemma loss_bound (s : Stage d i G) (m : ℕ) :
    2 * (2*((d:ℝ)+m) / #(options d univ G) + 8*(ratio d G)^2) ≤
      loss d m / (i:ℝ)^2 := by
  have hi := s.pos
  have h₁ : 2*((d:ℝ)+m) / #(options d univ G) ≤
      2*((d:ℝ)+m)*d^2/(i:ℝ)^2 := by
    rw [div_le_div_iff₀ s.card_pos (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left s.denominator
      (show 0 ≤ 2*((d:ℝ)+m) by positivity)]
  have h₂ := pow_le_pow_left₀ (ratio_nonneg d G) s.ratio_bound 2
  rw [div_pow] at h₂
  refine le_trans (b:=2*(2*((d:ℝ)+m)*d^2/(i:ℝ)^2 + 8*((6*(d:ℝ)^2)^2/(i:ℝ)^2))) ?_ ?_
  · gcongr
  unfold loss
  exact le_of_eq (by ring)

lemma left_step (a : Slot r l → Fin (y+1)) (u : Slot r l)
    (x : ℝ) (hh : 0 ≤ h) : left a x u ≤ left a (x+h) u + h := by
  unfold left
  apply max_le
  · linarith [le_max_left ((cutoffAt a u:ℝ)-(x+h)) 0]
  exact add_nonneg (le_max_right _ _) hh

lemma vertex_advance (s : Stage d i G) (h : Possible d f a G T) (mt : Marked G T x)
    (u : Slot r l) :
    adjusted d f a G (x+stepSize d G) u ≤
      (1+loss d (r*l)/(i:ℝ)^2) * vertex d f a G x u := by
  have hL := loss_nonneg d (r*l)
  by_cases hx : x < cutoffAt a u
  · have ht : ratio d G - 2*((d:ℝ)+(r*l:ℕ)) / #(options d univ G) ≤
        contactRate d f G u := by
      simpa using contact_estimate s (h.active s.valid.simple mt hx)
    refine le_trans (mass_term (show 0 ≤ left a (x+stepSize d G) u from le_max_right _ _)
      (step_nonneg _ _) s.step_small (ratio_nonneg _ _) (by positivity) ht
        (step_eq _ _) s.step_le (margin d f G u)) ?_
    refine mul_le_mul (add_le_add le_rfl (loss_bound s _)) ?_
      (poisson_nonneg _ (add_nonneg (le_max_right _ _) (step_nonneg _ _))) (by positivity)
    exact poisson_antitone _ (le_max_right _ _) (left_step _ _ _ (step_nonneg _ _))
  refine (adjusted_bounds s _ _ _ _).2.trans ?_
  have hv : vertex d f a G (x+stepSize d G) u = vertex d f a G x u := by
    rw [vertex,vertex,left,left,max_eq_right (by linarith [step_nonneg d G]),
      max_eq_right (by linarith)]
  rw [hv]
  exact le_mul_of_one_le_left (vertex_nonneg _ _ _ _ _ _) (le_add_of_nonneg_right (by positivity))

lemma vertex_slack (s : Stage d i G) (f : Layout V r l)
    (a : Slot r l → Fin (y+1)) (x : ℝ) (u : Slot r l) :
    vertex d f a G (x+stepSize d G) u ≤ exp 1 * vertex d f a G x u := by
  let q := left a (x+stepSize d G) u
  have hq : 0 ≤ q := le_max_right _ _
  have hx := poisson_antitone (margin d f G u) (show 0 ≤ left a x u from le_max_right _ _)
    (show left a x u ≤ q+1 from (left_step _ _ _ (step_nonneg _ _)).trans
      (add_le_add le_rfl (s.step_small.trans (by norm_num))))
  have hh := (poisson_lower_step (margin d f G u) hq zero_le_one).trans hx
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hh
  exact le_trans (le_add_of_nonneg_right (mul_nonneg zero_le_one
    (poisson_nonneg _ hq))) hh

lemma reserve_step (s : Stage d i G) (h : Possible d f a G T) (mt : Marked G T x) :
    (∑ p ∈ options d univ G, reserveProduct d f a (link G p.1 p.2) (x+stepSize d G))
      / #(options d univ G) ≤
        (1+loss d (r*l)/(i:ℝ)^2)^(r*l) * reserveProduct d f a G x := by
  have hp := product_real univ (fun u => (adjusted_bounds s f a (x+stepSize d G) u).1)
    (vertex_advance s h mt)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hp
  exact (vertex_average s _ _ _).trans hp

lemma reserve_slack (s : Stage d i G) (f : Layout V r l)
    (a : Slot r l → Fin (y+1)) (x : ℝ) :
    reserveProduct d f a G (x+stepSize d G) ≤ (exp 1)^(r*l) * reserveProduct d f a G x := by
  have hp := product_real univ (fun u => vertex_nonneg d f a G (x+stepSize d G) u)
    (vertex_slack s f a x)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hp
  exact hp

end LastCycles
