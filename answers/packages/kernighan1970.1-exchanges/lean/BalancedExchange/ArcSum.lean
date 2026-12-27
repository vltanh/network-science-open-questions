module

public import BalancedExchange.Network

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B]
  {p q : V → B} {L C : Finset (Finset V)} {S T : Finset V} {i j : B} {u v : V}
  {c : Finset V → ℝ} {h : V → B → ℝ} {π : B → ℝ} {τ : Finset V → B → ℝ}
  {A : Finset (Arc V B)}

def onLink (A : Finset (Arc V B)) (g : Arc V B → ℝ) (e : Bool → Arc V B) : ℝ :=
  (if e true ∈ A then g (e true) else 0) + (if e false ∈ A then g (e false) else 0)

def net (A : Finset (Arc V B)) (e : Bool → Arc V B) : ℤ :=
  (if e true ∈ A then 1 else 0) - (if e false ∈ A then 1 else 0)

def itemArc (v : V) (i : B) (b : Bool) : Arc V B := Sum.inl ((v,i),b)
def groupArc (S : Finset V) (i : B) (b : Bool) : Arc V B := Sum.inr ((S,i),b)

abbrev sent (A : Finset (Arc V B)) (v : V) (i : B) := net A (itemArc v i)
abbrev through (A : Finset (Arc V B)) (S : Finset V) (i : B) := net A (groupArc S i)

theorem arc_sum (sub : A ⊆ network L p) (g : Arc V B → ℝ) :
    (∑ e ∈ A, g e) = (∑ v, ∑ i, onLink A g (itemArc v i)) +
      ∑ S ∈ L, ∑ i, onLink A g (groupArc S i) := by
  have inc : A ⊆ allArcs L := sub.trans (filter_subset _ _)
  have eq : (allArcs L).filter (· ∈ A) = A := by ext; grind
  conv => lhs; rw [← eq, sum_filter, allArcs, sum_disjSum, sum_product, sum_product]
  simp only [Fintype.sum_bool, Fintype.sum_prod_type, sum_product, onLink, itemArc, groupArc]
  rfl

omit [Fintype B] [Fintype V] in
theorem onLink_skew (e : Bool → Arc V B) (g : Arc V B → ℝ) (x : ℝ) (fwd : g (e true) = x)
    (back : g (e false) = -x) : onLink A g e = (net A e : ℝ) * x := by
  unfold net onLink
  rw [fwd, back]
  split_ifs <;> norm_num

theorem conservation (sub : A ⊆ network L p)
    (cyc : Circulation (tailNode L) (headNode L) A) (φ : Node V B → ℝ) :
    (∑ v, ∑ i, (sent A v i : ℝ) * (φ (.inr (i, above L v)) - φ (.inl v))) +
    (∑ S ∈ L, ∑ i, (through A S i : ℝ) *
      (φ (.inr (i, (cone L S).erase S)) - φ (.inr (i, cone L S)))) = 0 := by
  let g := fun e => φ (headNode L e) - φ (tailNode L e)
  have id := arc_sum sub g
  have zero : (∑ e ∈ A, g e) = 0 := cyc φ
  rw [id] at zero
  refine Eq.trans ?_ zero
  congr 1
  · refine sum_congr rfl fun v _ => sum_congr rfl fun i _ => ?_
    symm
    apply onLink_skew
    · rfl
    · simp [g, itemArc, headNode, tailNode]
  · refine sum_congr rfl fun S _ => sum_congr rfl fun i _ => ?_
    symm
    apply onLink_skew
    · rfl
    · simp [g, groupArc, headNode, tailNode]

end BalancedExchange
