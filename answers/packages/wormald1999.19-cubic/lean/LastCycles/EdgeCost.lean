module

public import LastCycles.VertexStep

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

def charge (d m : ℕ) := 40*(d:ℝ)*(exp 1)^m

def price (d m n j : ℕ) := charge d m / (n * poisson d (j+1))

def ticket (d m n y j : ℕ) (x : ℝ) :=
  if j = y then (1:ℝ) else max 0 (min 2 (2+j-x)) * price d m n j

def due (d m n y j : ℕ) (x : ℝ) :=
  if j = (interval y x).val then price d m n j else 0

lemma price_nonneg (d m n j : ℕ) : 0 ≤ price d m n j := by
  have hp := poisson_nonneg d (show 0 ≤ (j:ℝ)+1 by positivity)
  unfold price charge
  positivity

lemma due_nonneg (d m n y j : ℕ) (x : ℝ) : 0 ≤ due d m n y j x := by
  rw [due]
  split
  · exact price_nonneg _ _ _ _
  exact le_rfl

lemma ticket_nonneg (d m n y j : ℕ) (x : ℝ) : 0 ≤ ticket d m n y j x := by
  rw [ticket]
  split
  · norm_num
  exact mul_nonneg (le_max_left _ _) (price_nonneg _ _ _ _)

lemma ticket_step (d m n j : ℕ) (hx : 0 ≤ x) (hxy : x < y) (hh : 0 ≤ h)
    (hh' : h ≤ 1/2) :
    ticket d m n y j (x+h) + h * due d m n y j x ≤ ticket d m n y j x := by
  unfold due ticket
  by_cases hj : j = (interval y x).val
  · have h₁ : j ≠ y := ne_of_lt (hj ▸ interval_lt hx hxy)
    have h₂ : (j:ℝ) ≤ x := hj ▸ interval_le y hx
    have h₃ : x < (j:ℝ)+1 := hj ▸ lt_interval hxy hx
    rw [ite_eq_right h₁,ite_eq_right h₁,ite_eq_left hj]
    rw [min_eq_right (by linarith : 2+(j:ℝ)-(x+h) ≤ 2),
      max_eq_right (by linarith : 0 ≤ 2+(j:ℝ)-(x+h)),
      min_eq_right (by linarith : 2+(j:ℝ)-x ≤ 2),max_eq_right (by linarith)]
    linarith
  rw [ite_eq_right hj,mul_zero,add_zero]
  split
  · exact le_rfl
  exact mul_le_mul_of_nonneg_right (max_le_max le_rfl
    (min_le_min le_rfl (by linarith))) (price_nonneg _ _ _ _)

lemma poisson_pos (hd : 1 ≤ d) (hx : 0 ≤ x) : 0 < poisson d x := by
  have h := poisson_order hd hx
  simp [poisson] at h
  exact lt_of_lt_of_le (Real.exp_pos _) h

lemma price_bound (s : Stage d i G) (h : regularSpeed d (Fintype.card V) i x)
    (hx : 0 ≤ x) (hxy : x < y) (m : ℕ) :
    (exp 1)^m * (2 / #(options d univ G)) ≤
      stepSize d G * price d m (Fintype.card V) (interval y x).val := by
  have hn : 0 < Fintype.card V := by
    obtain ⟨p,_⟩ := s.live
    exact Fintype.card_pos_iff.mpr ⟨p.1⟩
  have hA : 2*i ≤ d * #(active d univ G) := by
    have := s.index
    exact le_trans (by omega) (active_bounds _ _ _).2
  have hA' : (2:ℝ)*i ≤ d * (#(active d univ G):ℝ) := by exact_mod_cast hA
  have h₁ := poisson_antitone d hx (lt_interval hxy hx).le
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (Fintype.card V))).trans h
  have h₃ : (Fintype.card V:ℝ)*poisson d ((interval y x).val+1) ≤
      (#(active d univ G):ℝ)*(40*d) := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show ratio d G ≤ stepSize d G by rw [step_eq]; exact le_add_of_nonneg_right (by positivity))
    (price_nonneg _ _ _ _))
  have hp := poisson_pos s.degree (show 0 ≤ ((interval y x).val:ℝ)+1 by positivity)
  have hc := s.card_pos
  rw [price,charge,ratio_eq]
  field_simp
  linarith

def edge (d : ℕ) (f : Layout V r l) (a : Slot r l → Fin (y+1))
    (G : Graph V) (T : Stamps V y) (x : ℝ) (u : Slot r l) :=
  if G (f u) (f (nxt u)) then
    (if T (f u) (f (nxt u)) = a u then (1:ℝ) else 0)
  else ticket d (r*l) (Fintype.card V) y (a u).val x

def edges (d : ℕ) (f : Layout V r l) (a : Slot r l → Fin (y+1))
    (G : Graph V) (T : Stamps V y) (x : ℝ) :=
  ∏ u, edge d f a G T x u

def deployed (f : Layout V r l) (a : Slot r l → Fin (y+1)) (G : Graph V)
    (x : ℝ) (u : Slot r l) : Prop :=
  ¬G (f u) (f (nxt u)) ∧ interval y x = a u

def payment (d : ℕ) (f : Layout V r l) (a : Slot r l → Fin (y+1)) (G : Graph V)
    (T : Stamps V y) (x : ℝ) (u : Slot r l) :=
  if deployed f a G x u then ∏ z ∈ univ.erase u, edge d f a G T (x+stepSize d G) z else 0

lemma edge_nonneg (d : ℕ) (f : Layout V r l) (a : Slot r l → Fin (y+1))
    (G : Graph V) (T : Stamps V y) (x : ℝ) (u : Slot r l) : 0 ≤ edge d f a G T x u := by
  rw [edge]
  split
  · split <;> norm_num
  exact ticket_nonneg _ _ _ _ _ _

lemma edges_nonneg (d : ℕ) (f : Layout V r l) (a : Slot r l → Fin (y+1))
    (G : Graph V) (T : Stamps V y) (x : ℝ) : 0 ≤ edges d f a G T x :=
  prod_nonneg (fun _ _ => edge_nonneg _ _ _ _ _ _ _)

lemma payment_nonneg (d : ℕ) (f : Layout V r l) (a : Slot r l → Fin (y+1))
    (G : Graph V) (T : Stamps V y) (x : ℝ) (u : Slot r l) :
    0 ≤ payment d f a G T x u := by
  rw [payment]
  split
  · exact prod_nonneg (fun _ _ => edge_nonneg _ _ _ _ _ _ _)
  exact le_rfl

lemma edge_down (s : Stage d i G) (hx : 0 ≤ x) (hxy : x < y)
    (f : Layout V r l) (a : Slot r l → Fin (y+1)) (T : Stamps V y) (u : Slot r l) :
    edge d f a G T (x+stepSize d G) u ≤ edge d f a G T x u := by
  rw [edge,edge]
  split
  · exact le_rfl
  exact (le_add_of_nonneg_right (mul_nonneg (step_nonneg _ _) (due_nonneg _ _ _ _ _ _))).trans
    (ticket_step _ _ _ _ hx hxy (step_nonneg _ _) s.step_small)

lemma edge_decrease (s : Stage d i G) (hx : 0 ≤ x) (hxy : x < y)
    (h : deployed f a G x u) (T : Stamps V y) :
    stepSize d G * price d (r*l) (Fintype.card V) (interval y x).val ≤
      edge d f a G T x u - edge d f a G T (x+stepSize d G) u := by
  rw [le_sub_iff_add_le',edge,edge,ite_eq_right h.1,ite_eq_right h.1,← h.2]
  simpa only [due,ite_true] using ticket_step d (r*l) (Fintype.card V) (interval y x).val hx hxy
    (step_nonneg d G) s.step_small

end LastCycles
