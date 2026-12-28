module

public import BipartiteWalk.Transport

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace BipartiteWalk

variable {V : Type} [LinearOrder V] {c : V → Bool} {s : Finset V}
  {p : V → V} {x y z a b u v : V} [Fintype V]

omit [LinearOrder V] in
lemma inside_subset (c : V → Bool) (s : Finset V) (b : Bool) :
    inside c s b ⊆ side c b :=
  fun _ h ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩

lemma outside_count (c : V → Bool) (s : Finset V) (b : Bool) :
    #(inside c sᶜ b) = #(side c b) - #(inside c s b) := by
  have e : inside c sᶜ b = side c b \ inside c s b := by
    ext v
    simp only [inside,side,mem_sdiff,mem_filter,mem_compl,mem_univ]
    tauto
  rw [e,card_sdiff_of_subset (inside_subset c s b)]

lemma draw_count (c : V → Bool) (s : Finset V) (x : V) :
    #(draw c s x) = #(side c (c x)) * degree c x -
      #(inside c s (c x)) * #(inside c s (!c x)) := by
  rw [draw,card_sdiff_of_subset (product_subset_product
    (inside_subset ..) (inside_subset ..)),card_product,card_product,degree]

lemma distinct {α β : Type} [DecidableEq α] [DecidableEq β] (S : Finset α) (D : α → Finset β) :
    (↑S : Set α).PairwiseDisjoint (fun a ↦ (D a).image fun b ↦ (a,b)) := by
  intro a _ b _ h
  exact disjoint_left.mpr fun i hi hi' ↦ by
    obtain ⟨_,_,rfl⟩ := mem_image.mp hi
    obtain ⟨_,_,e⟩ := mem_image.mp hi'
    exact h (congrArg Prod.fst e.symm)

lemma move_sum (c : V → Bool) (s : Finset V) (x : V) (f : Mode → ℕ) :
    let m := #(side c (c x))
    let n := degree c x
    let i := #(inside c s (c x))
    let j := #(inside c s (!c x))
    (∑ e ∈ moves c s x, f e.1) =
      (n-j) * f .direct + (i*(n-j) * f .via + j*(m-i) * f .same) := by
  dsimp only
  rw [moves,sum_biUnion (distinct _ (fun k ↦ parents c s x k ×ˢ inside c sᶜ (!shade c x k)))]
  have aux (k : Mode) (A : Finset (V × V)) :
      (∑ e ∈ A.image (fun d ↦ (k,d)), f e.1) = #A * f k := by
    rw [sum_image (by intro a _ b _ h; simpa using h)]
    simp
  simp [aux,parents,shade,card_product,outside_count,degree]

lemma balance {m n i j : ℕ} (hi : i ≤ m) (hj : j ≤ n) :
    (n-j) * (m*n-i*j) + (i*(n-j)*j + j*(m-i)*n) = n*(m*n-i*j) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show (i+r)*(j+s) = i*j + (i*s + r*(j+s)) by ring]
  simp only [Nat.add_sub_cancel_left]
  ring

/-- Branch multiplicities and the total number of slots. `thm:mass` -/
theorem mass {V : Type} [LinearOrder V] [Fintype V] {c : V → Bool}
    {s : Finset V} {x : V} (_hx : x ∈ s) :
    let m := #(side c (c x))
    let n := degree c x
    let i := #(inside c s (c x))
    let j := #(inside c s (!c x))
    let D := m * n - i * j
    let w := fun k : Mode ↦ ∑ e ∈ moves c s x, if e.1 = k then #(spare c s x k) else 0
    #(draw c s x) = D ∧ w .direct = (n - j) * D ∧ w .via = i * j * (n - j) ∧
      w .same = j * n * (m - i) ∧ (∑ e ∈ moves c s x, #(spare c s x e.1)) = n * D := by
  dsimp only
  have aux (k : Mode) := move_sum c s x (fun l ↦ if l = k then #(spare c s x k) else 0)
  refine ⟨draw_count ..,?_,?_,?_,?_⟩
  · rw [aux .direct]
    simp [spare,draw_count]
  · rw [aux .via]
    simp [spare,mul_comm,mul_assoc,mul_left_comm]
  · rw [aux .same]
    simp [spare,degree,mul_comm,mul_assoc,mul_left_comm]
  · rw [move_sum c s x (fun k ↦ #(spare c s x k))]
    simpa [spare,degree,draw_count] using balance
      (card_le_card (inside_subset c s (c x))) (card_le_card (inside_subset c s (!c x)))

end BipartiteWalk
