module

public import StrictExchange.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

variable {P B : Type} [Fintype P]

abbrev Grid (P B : Type) := Slot P → Slot P → B

def port (p : P) : Slot P := (some p, 0)
def spare (P : Type) : Slot P := (none, 0)
def jack (p : P) : Slot P × Slot P := (port p, port p)

omit [Fintype P] in
theorem port_inj : Function.Injective (port (P := P)) := by intro i j; simp [port]

omit [Fintype P] in
theorem jack_inj : Function.Injective (jack (P := P)) :=
  fun _ _ e => port_inj (congrArg Prod.fst e)

def terminal (i j : Slot P) : Prop := ∃ p, jack p = (i,j)

theorem terminal_card (P : Type) [Fintype P] :
    ∑ i : Slot P, ∑ j, bit (terminal i j) = (size P : ℤ) := by
  rw [← Fintype.sum_prod_type (fun a : Slot P × Slot P => bit (terminal a.1 a.2)), sum_bits]
  have eq : univ.filter (fun a : Slot P × Slot P => terminal a.1 a.2) = univ.image jack := by
    ext ⟨i,j⟩
    simp [terminal]
  rw [eq, card_image_of_injective _ jack_inj, card_univ]

omit [Fintype P] in
theorem free_row (j : Slot P) : ¬terminal (spare P) j := by
  simp [terminal, spare, jack, port]

omit [Fintype P] in
theorem free_col (i : Slot P) : ¬terminal i (spare P) := by
  simp [terminal, spare, jack, port]

def lines (A : Grid P B) := ∑ i, bit (varies (A i))

def along (A : Grid P B) := ∑ i, ∑ j, bit (A i j ≠ A i (shift P j))

def gap (A D : Grid P B) (i j : Slot P) := bit (A i j ≠ D j i)

def defects (A D : Grid P B) := ∑ i, ∑ j, gap A D i j

def rung (A D : Grid P B) := ∑ i, ∑ j, bit (¬terminal i j) * gap A D i j

def inner (A D : Grid P B) := along A + along D + rung A D

theorem varying_cost (A : Grid P B) : 2 * lines A ≤ along A := by
  unfold lines along
  rw [mul_sum]
  exact sum_le_sum fun i _ => cycle_cost (A i)

theorem lines_nn (A : Grid P B) : 0 ≤ lines A := sum_nonneg fun _ _ => bit_nn _

omit [Fintype P] in
theorem gap_nn (A D : Grid P B) (i j : Slot P) : 0 ≤ gap A D i j := bit_nn _

theorem rung_nn (A D : Grid P B) : 0 ≤ rung A D :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (bit_nn _) (gap_nn ..)

theorem defects_swap (A D : Grid P B) : defects D A = defects A D := by
  unfold defects
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => bit_sym _ _

theorem defects_le (A D : Grid P B) : defects A D ≤ rung A D + (size P : ℤ) := by
  rw [← terminal_card, defects, rung, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases t : terminal i j
  · rw [bit_yes t, bit_no (not_not.mpr t), zero_mul, zero_add]
    exact bit_le _
  · simp [t]

theorem no_gap {A D : Grid P B} (z : rung A D = 0) {i j : Slot P} (ok : ¬terminal i j) :
    A i j = D j i := by
  let f (a b : Slot P) := bit (¬terminal a b) * gap A D a b
  have nn (a b : Slot P) : 0 ≤ f a b := mul_nonneg (bit_nn _) (gap_nn ..)
  have e : f i j ≤ rung A D :=
    (single_le_sum (f := f i) (fun b _ => nn i b) (mem_univ j)).trans
      (single_le_sum (f := fun a => ∑ b, f a b) (fun a _ => sum_nonneg fun b _ => nn _ _)
        (mem_univ i))
  by_contra ne
  rw [z] at e
  simp [f, ok, gap, ne, bit] at e

end StrictExchange
end
