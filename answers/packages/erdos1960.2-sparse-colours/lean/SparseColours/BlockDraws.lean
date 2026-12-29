module

public import SparseColours.Partitions

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {A B V : Type} [Fintype A] [Fintype B] [Fintype V] {T u v : ℝ}

variable (q : ℕ) [NeZero q]

def merge (e : A ⊕ B ≃ V) (x : Graph A) (y : Graph B) : Graph V :=
  x.map (edgeMap (left e)) + y.map (edgeMap (right e))

omit [NeZero q] in
lemma cost_lift (f : A ↪ V) (x : Graph A) (c : V → Fin q) :
    cost q (x.map (edgeMap f)) c = cost q x (c ∘ f) := by
  simp only [cost,Multiset.map_map]
  rfl

lemma success_merge (e : A ⊕ B ≃ V) {r s j : ℕ} (h : r+s ≤ j) (x : Graph A) (y : Graph B) :
    feasible q r x * feasible q s y ≤ feasible q j (merge e x y) := by
  have h₀ := feasible_nonneg q j (merge e x y)
  by_cases hx : opt q x ≤ r
  · by_cases hy : opt q y ≤ s
    · obtain ⟨c,hc⟩ := exists_opt q x
      obtain ⟨d,hd⟩ := exists_opt q y
      let g := Sum.elim c d ∘ e.symm
      have hl : g ∘ left e = c := by ext1 a; simp [g,left]
      have hr : g ∘ right e = d := by ext1 b; simp [g,right]
      have hu := opt_le q (merge e x y) g
      rw [merge,cost_plus,cost_lift,cost_lift,hl,hr,hc,hd] at hu
      simp [feasible,hx,hy,show opt q (merge e x y) ≤ j from hu.trans ((Nat.add_le_add hx hy).trans h)]
    simp only [feasible,ite_eq_right hy,mul_zero]
    exact h₀
  simp only [feasible,ite_eq_right hx,zero_mul]
  exact h₀

variable (p : SplitLaw A B V T u v)

lemma draws_end {E D : Type} [Fintype E] [Fintype D] (g : Multiset E → ℝ) (j : ℕ)
    (f : D → E) (x : Multiset E) :
    draws (fun y => avg fun d => g (f d ::ₘ y)) j x =
      avg (fun d => draws g j (f d ::ₘ x)) := by
  rw [draws_avg]
  refine congrArg avg (funext fun d => ?_)
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [draws,draws]
    refine congrArg avg (funext fun d' => ?_)
    rw [ih,Multiset.cons_swap]

lemma interpolate_words (r m : ℕ) (x : Graph V) :
    T * (u * avg (fun d => draws (feasible q r) m (edgeMap (left p.e) d ::ₘ x)) +
         v * avg (fun d => draws (feasible q r) m (edgeMap (right p.e) d ::ₘ x))) ≤
      draws (feasible q r) (m+1) x := by
  have h := draws_le (interpolate_step q p r) m x
  rw [draws_mul,draws_add,draws_mul,draws_mul,draws_end,draws_end,← draws_succ] at h
  exact h

/-- Expected payoff after allocating occurrences independently to the two blocks. -/
def blocks (u v : ℝ) (G : ℕ → ℕ → ℝ) : ℕ → ℝ
  | 0 => G 0 0
  | m+1 => u * blocks u v (fun i j => G (i+1) j) m +
           v * blocks u v (fun i j => G i (j+1)) m

lemma blocks_avg {D : Type} [Fintype D] (G : D → ℕ → ℕ → ℝ) (m : ℕ) :
    avg (fun d => blocks u v (G d) m) = blocks u v (fun i j => avg fun d => G d i j) m := by
  induction m generalizing G with
  | zero => rfl
  | succ m ih => simp only [blocks,avg_add,mul_avg,ih]


lemma interpolate (m : ℕ) {r s j : ℕ} (h : r+s ≤ j) (x : Graph A) (y : Graph B) :
    T^m * blocks u v (fun i l => draws (feasible q r) i x * draws (feasible q s) l y) m ≤
      draws (feasible q j) m (merge p.e x y) := by
  induction m generalizing x y with
  | zero =>
    rw [pow_zero,one_mul]
    exact success_merge q p.e h x y
  | succ m ih =>
    have hl := avg_le (fun d => ih (d ::ₘ x) y)
    have hr := avg_le (fun d => ih x (d ::ₘ y))
    simp only [mul_avg,blocks_avg,avg_mul,merge,Multiset.map_cons,Multiset.cons_add] at hl
    simp only [mul_avg,blocks_avg,merge,Multiset.map_cons,Multiset.add_cons] at hr
    refine le_trans ?_ (interpolate_words q p j m (merge p.e x y))
    have hw := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hl p.hu) (mul_le_mul_of_nonneg_left hr p.hv)) p.hT
    refine le_trans (le_of_eq ?_) hw
    rw [pow_succ,blocks]
    simp only [draws]
    ring

lemma blocks_left (G : ℕ → ℕ → ℝ) (m : ℕ) : blocks 1 0 G m = G m 0 := by
  induction m generalizing G with
  | zero => rfl
  | succ m ih => simp only [blocks,ih,one_mul,zero_mul,add_zero]

end SparseColours.Occ
