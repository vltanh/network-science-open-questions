module

public import StrictExchange.Groups

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

variable {P B X : Type} [Fintype P] [Fintype X] {n : ℕ}
  {y : Fiber X P → B} {r : Fin (factor P) → X → B}

def linkTip (a : X × P) (b : Bool) : Fiber X P := (a.1, tip a.2 b)

def links (π : Equiv.Perm (X × P)) (y : Fiber X P → B) : ℤ :=
  ∑ a, bit (y (linkTip a false) ≠ y (linkTip (π a) true))

def changes (y : Fiber X P → B) (r : Fin (factor P) → X → B) (t : Fin (factor P))
    (a : X × P) (b : Bool) : ℤ := bit (r t a.1 ≠ y (linkTip a b))

theorem change_sum (ok : Rounds y r n) :
    ∑ t, ∑ a, (changes y r t a false + changes y r t a true) =
      ∑ u, bothEnds (piece y u) := by
  rw [sum_comm, Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => sum_congr rfl fun p _ => ?_
  rw [sum_add_distrib]
  exact congrArg₂ (· + ·) (ok.disagree u (tip p false)) (ok.disagree u (tip p true))

theorem wire_round (π : Equiv.Perm (X × P)) (y : Fiber X P → B)
    (r : Fin (factor P) → X → B) (t : Fin (factor P)) :
    wireCost π (r t) ≤ links π y + ∑ a, (changes y r t a false + changes y r t a true) := by
  rw [wireCost, links, sum_add_distrib, ← Equiv.sum_comp π (fun a => changes y r t a true),
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have one := bit_diff (r t a.1) (y (linkTip a false)) (r t (π a).1)
  have two := bit_diff (y (linkTip a false)) (y (linkTip (π a) true)) (r t (π a).1)
  rw [bit_sym (y (linkTip (π a) true)) (r t (π a).1)] at two
  unfold changes
  omega

/-- Some balanced round saves at least two undirected edges in any
    split assignment and uses only labels present in each group.
    See `thm:rounding`. -/
theorem rounded [Fintype B] (π : Equiv.Perm (X × P))
    (bal : Balanced y (n * factor P)) (mixed : Mixed y) :
    ∃ z, Balanced z n ∧ Supported y z ∧
      wireCost π z + 2 ≤ links π y + inside y := by
  obtain ⟨r,ok⟩ := rounds bal
  by_contra! fail
  have lb (t : Fin (factor P)) (_ : t ∈ univ) :
      inside y - 1 ≤ ∑ a, (changes y r t a false + changes y r t a true) := by
    have := fail (r t) (ok.1 t) (ok.supported t)
    have := wire_round π y r t
    omega
  have cap := sum_le_sum lb
  rw [change_sum ok, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub, mul_one] at cap
  have := total_ends ok mixed
  omega

end StrictExchange
end
