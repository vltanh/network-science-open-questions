module

public import StrictExchange.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

variable {X B V : Type} [Fintype X] {n : ℕ} {G : SimpleGraph X} {x y z : X → B}

@[simp] theorem bit_yes {P : Prop} (h : P) : bit P = 1 := ite_eq_left h

@[simp] theorem bit_no {P : Prop} (h : ¬P) : bit P = 0 := ite_eq_right h

theorem bit_bounds (P : Prop) : 0 ≤ bit P ∧ bit P ≤ 1 := by
  unfold bit
  split <;> omega

theorem bit_nn (P : Prop) : 0 ≤ bit P := (bit_bounds P).1

theorem bit_le (P : Prop) : bit P ≤ 1 := (bit_bounds P).2

theorem bit_swap {T : Type} (i j : T) : bit (i = j) = bit (j = i) := by rw [eq_comm (a := i)]

theorem bit_sym {T : Type} (i j : T) : bit (i ≠ j) = bit (j ≠ i) := by rw [ne_comm]

theorem bit_not (P : Prop) : bit (¬P) = 1 - bit P := by by_cases h : P <;> simp [h]

theorem bit_ne {T : Type} (i j : T) : bit (i ≠ j) = 1 - bit (i = j) := bit_not _

theorem bit_and (P Q : Prop) : bit (P ∧ Q) = bit P * bit Q := by
  by_cases h : P <;> simp [h]

theorem bit_imp {P Q : Prop} (e : P → Q) : bit P ≤ bit Q := by
  by_cases h : P
  · simp [h, e h]
  · exact (bit_no h).trans_le (bit_nn _)

theorem bit_diff {T : Type} (i j k : T) :
    bit (i ≠ k) ≤ bit (i ≠ j) + bit (j ≠ k) := by
  by_cases e : i = j
  · simp [e]
  rw [bit_yes e]
  exact (bit_le _).trans (le_add_of_nonneg_right (bit_nn _))

theorem bit_tri {T : Type} (i j k : T) :
    bit (i = k) ≤ bit (i = j) + bit (j ≠ k) := by
  by_cases e : j = k
  · simp [e]
  rw [bit_yes e]
  exact (bit_le _).trans (le_add_of_nonneg_left (bit_nn _))

theorem bit_mul (P : Prop) (a : ℤ) : bit P * a = if P then a else 0 := by
  by_cases h : P <;> simp [h]

theorem bit_times {a b : ℤ} (P : Prop) (h : a ≤ b) : bit P * a ≤ bit P * b :=
  mul_le_mul_of_nonneg_left h (bit_nn _)

omit [Fintype X] in
theorem bit_filter (s : Finset X) (P : X → Prop) [DecidablePred P] :
    ∑ u ∈ s, bit (P u) = (#(s.filter P) : ℤ) := by
  have e := sum_filter (s := s) P (fun _ => (1 : ℤ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at e
  rw [e]
  exact sum_congr rfl fun u _ => by by_cases h : P u <;> simp [h]

theorem sum_bits (P : X → Prop) [DecidablePred P] :
    ∑ u, bit (P u) = (#(univ.filter P) : ℤ) := bit_filter _ _

omit [Fintype X] in
theorem bit_sum (s : Finset X) (v : X) (f : X → ℤ) :
    ∑ u ∈ s, bit (u = v) * f u = if v ∈ s then f v else 0 := by
  simp [bit_mul]

@[simp] theorem bit_univ (v : X) (f : X → ℤ) :
    ∑ u, bit (u = v) * f u = f v := by simp [bit_sum]

@[simp] theorem bit_one (v : X) : ∑ u, bit (u = v) = 1 := by simpa using bit_univ v (fun _ => 1)

theorem bit_zero {P : X → Prop} (zero : ∑ u, bit (P u) = 0) (u : X) : ¬ P u := by
  intro h
  have ha := single_le_sum (f := fun v => bit (P v)) (fun _ _ => bit_nn _) (mem_univ u)
  rw [zero, bit_yes h] at ha
  omega

theorem load_card (x : X → B) (i : B) : load x i = (#(univ.filter fun u => x u = i) : ℤ) :=
  sum_bits _

theorem cost_perm (G : SimpleGraph X) (x : X → B) (σ : Equiv.Perm B) :
    cost G (σ ∘ x) = cost G x := by simp [cost, ne_eq]

theorem load_perm (x : X → B) (σ : Equiv.Perm B) (i : B) :
    load (σ ∘ x) i = load x (σ.symm i) := by simp [load, Equiv.eq_symm_apply]

theorem Balanced.relabel (hx : Balanced x n) (σ : Equiv.Perm B) :
    Balanced (σ ∘ x) n := fun i => (load_perm _ _ i).trans (hx _)

variable [Fintype B]

theorem distance_lost (x y : X → B) :
    distance x y = ∑ i, lost x y i i := by
  unfold distance lost
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_eq_single (x u)]
  · rw [bit_yes rfl, one_mul, bit_sym]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

/-- The edit radius is the sum of the losses at the incumbent labels.
    See `lem:profile`. -/
theorem profile
    {H : SimpleGraph V} {h n r : ℕ} {g : ℤ} {G : SimpleGraph X} {x : X → B}
    {route : Finset V → X → B} (code : Encoding H h n r g G x route)
    {S : Finset V} (wit : Witness H h S) :
    distance x (route S) = (Fintype.card B : ℤ) * r := by
  rw [distance_lost]
  simp [code.movement S wit]

end StrictExchange
end
