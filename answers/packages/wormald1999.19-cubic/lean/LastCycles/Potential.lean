module

public import LastCycles.EdgeStep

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

def potential (d : ℕ) (f : Layout V r l) (a : Slot r l → Fin (y+1))
    (G : Graph V) (T : Stamps V y) (x : ℝ) : ℝ :=
  reserveProduct d f a G x * edges d f a G T x

lemma potential_nonneg (d : ℕ) (f : Layout V r l) (a : Slot r l → Fin (y+1))
    (G : Graph V) (T : Stamps V y) (x : ℝ) : 0 ≤ potential d f a G T x :=
  mul_nonneg (reserve_nonneg _ _ _ _ _) (edges_nonneg _ _ _ _ _ _)

lemma point_payment (s : Stage d i G) (hp : (v,w) ∈ options d univ G)
    (hl : 3 ≤ l) (f : Layout V r l) (a : Slot r l → Fin (y+1))
    (T : Stamps V y) (x : ℝ) :
    potential d f a (link G v w) (write T x v w) (x+stepSize d G) ≤
    reserveProduct d f a (link G v w) (x+stepSize d G) *
      edges d f a G T (x+stepSize d G) +
    reserveProduct d f a G x * (exp 1)^(r*l) * spent d f a G T x (v,w) := by
  refine (mul_le_mul_of_nonneg_left (edge_transition s hp hl f a T x)
    (reserve_nonneg d f a (link G v w) (x+stepSize d G))).trans ?_
  rw [mul_add,mul_comm (reserveProduct d f a G x)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ((reserve_link _ _ _ _ _ _ _).trans
    (reserve_slack s f a x)) (spent_nonneg _ _ _ _ _ _ _))

lemma potential_step (s : Stage d i G) (h : regularSpeed d (Fintype.card V) i x)
    (hl : 3 ≤ l) (hx : 0 ≤ x) (hxy : x < y) (hp : Possible d f a G T) (mt : Marked G T x) :
    (∑ p ∈ options d univ G,
      potential d f a (link G p.1 p.2) (write T x p.1 p.2) (x+stepSize d G)) /
      #(options d univ G) ≤ (1+loss d (r*l)/(i:ℝ)^2)^(r*l) * potential d f a G T x := by
  let g := (1+loss d (r*l)/(i:ℝ)^2)^(r*l)
  have hg : 1 ≤ g := one_le_pow₀ (le_add_of_nonneg_right
    (div_nonneg (loss_nonneg _ _) (sq_nonneg _)))
  have hh (p : V × V) (hh : p ∈ options d univ G) :=
    point_payment s (show (p.1,p.2) ∈ options d univ G from hh) hl f a T x
  refine (div_le_div_of_nonneg_right (sum_le_sum hh) s.card_pos.le).trans ?_
  rw [sum_add_distrib,← sum_mul,← mul_sum,add_div,mul_div_right_comm,mul_div_assoc]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right (reserve_step s hp mt)
    (edges_nonneg d f a G T (x+stepSize d G))) le_rfl) ?_
  have he := mul_le_mul_of_nonneg_left (edges_payment s h hx hxy f a T)
    (mul_nonneg (zero_le_one.trans hg) (reserve_nonneg d f a G x))
  rw [mul_add] at he
  rw [potential,← mul_assoc]
  refine le_trans (add_le_add le_rfl ?_) he
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (reserve_nonneg _ _ _ _ _) hg) ?_
  exact mul_nonneg (by positivity) (div_nonneg
    (sum_nonneg (fun _ _ => spent_nonneg _ _ _ _ _ _ _)) s.card_pos.le)

end LastCycles
