module

public import MatchingRatio.Growth

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] [Fintype V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

/-- Weight with an additional hole. Repeated holes contribute zero. -/
noncomputable def extra (G : Edges V) (b : Finset V → ℝ) (S : Finset V) (x : V) :=
  if x ∈ S then 0 else ratio G b (insert x S)

omit [Fintype V] in
theorem Model.extra_nn (h : Model G b K) (S : Finset V) (x : V) : 0 ≤ extra G b S x := by
  unfold extra
  split
  · exact le_rfl
  apply h.ratio_nn

theorem Model.singleton (h : Model G b K) (u x : V) : extra G b {u} x = C G b u x := by
  by_cases a : x = u
  · simp [extra,a,h.diag]
  rw [C_symm]
  simp [extra,a,C]

variable {r : ℝ}

def Control (G : Edges V) (b : Finset V → ℝ) (S : Finset V) (r : ℝ) : Prop :=
  ∀ y ∈ S, ratio G b (S.erase y) * height G b y ≤ r

omit [Fintype V] in
theorem toggle_pair (xs : x ∉ S) (ys : y ∈ S) :
    toggle (insert x S) {x,y} = S.erase y := by ext; simp [toggle]; grind

omit [Fintype V] in
theorem toggle_next (xs : x ∉ S) (ys : y ∉ S) (ne : x ≠ y) :
    toggle (insert x S) {x,y} = insert y S := by ext; simp [toggle]; grind

theorem Model.extra_le (h : Model G b K) (hr : 0 ≤ r) (c : Control G b S r) (x : V) :
    extra G b S x ≤ Fintype.card V * r := by
  unfold extra
  split
  · positivity
  rename_i xs
  have a := h.pairing (A := insert x S) (B := ∅) (x := x) (disjoint_empty_right _) (by simp)
  rw [h.unit,mul_one,union_empty,erase_insert xs] at a
  refine a.trans ?_
  calc
    _ ≤ ∑ _ ∈ S, r := by
      refine sum_le_sum fun y ys => ?_
      rw [toggle_pair xs ys,show toggle ∅ ({x,y} : Finset V) = {x,y} by simp [toggle]]
      exact (mul_le_mul_of_nonneg_left (le_C G b x y) (h.ratio_nn _)).trans (c _ ys)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; gcongr; exact card_le_univ _

omit [Fintype V] in
theorem Model.include_edge (h : Model G b K) (e : ({x,v} : Finset V) ∈ G)
    (xA : x ∈ A) (vA : v ∈ A) : ratio G b A ≤ ratio G b (A \ {x,v}) :=
  (le_mul_of_one_le_left (h.ratio_nn A) (h.lower _ e)).trans (h.add_edge e xA vA)

theorem Model.small_extra (h : Model G b K) (e : ({x,v} : Finset V) ∈ G)
    (hr : 0 ≤ r) (c : Control G b S r) (vs : v ∈ S) :
    extra G b S x * height G b v ≤ r := by
  unfold extra
  split
  · rwa [zero_mul]
  rename_i xs
  have a := h.include_edge (A := insert x S) e (mem_insert_self _ _) (mem_insert_of_mem vs)
  rw [show insert x S \ {x,v} = S.erase v by ext; simp; grind] at a
  exact (mul_le_mul_of_nonneg_right a (h.h_nn _)).trans (c v vs)

omit [DecidableEq V] in
theorem order_pos (x : V) : (1 : ℝ) ≤ Fintype.card V := by
  let _ : Nonempty V := ⟨x⟩
  exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := V))

theorem Model.extra_move (h : Model G b K) (e : ({x,v} : Finset V) ∈ G)
    (hr : 0 ≤ r) (c : Control G b S r)
    (xs : x ∉ S) (wx : w ≠ x) (wv : w ≠ v)
    (y : V) (yx : y ≠ x) (yv : y ≠ v) (hy : y ∈ S ∨ y = w)
    (ns : y ∉ S ∩ {v,w}) :
    ratio G b (toggle (insert x S) {x,y}) * ratio G b (toggle {v,w} {x,y}) ≤
      Fintype.card V * r := by
  have vx : v ≠ x := by rintro rfl; simpa using h.graph _ e
  by_cases ys : y ∈ S
  · have yw : y ≠ w := fun eq => ns (mem_inter.mpr ⟨ys,by simp [eq]⟩)
    rw [toggle_pair xs ys,show toggle ({v,w} : Finset V) {x,y} = {x,v,w,y} by
      ext; simp [toggle]; grind]
    have z := h.include_edge (A := {x,v,w,y}) e (by simp) (by simp)
    rw [show ({x,v,w,y} : Finset V) \ {x,v} = {w,y} by ext; simp; grind] at z
    exact (mul_le_mul_of_nonneg_left (z.trans (le_C G b w y)) (h.ratio_nn _)).trans
      ((c y ys).trans (le_mul_of_one_le_left hr (order_pos x)))
  have eq := hy.resolve_left ys
  subst y
  rw [toggle_next xs ys wx.symm,
    show toggle ({v,w} : Finset V) {x,w} = {x,v} by ext; simp [toggle]; grind]
  have a := h.extra_le hr c w
  rw [extra,ite_eq_right ys] at a
  exact (mul_le_of_le_one_right (h.ratio_nn _) (h.edge e)).trans a

end MatchingRatio
