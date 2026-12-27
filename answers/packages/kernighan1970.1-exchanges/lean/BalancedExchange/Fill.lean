module

public import BalancedExchange.Force

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B E : Type} [DecidableEq V] [DecidableEq B] [DecidableEq E]
  [Fintype V] [Fintype B] [Fintype E] {x y : V ⊕ E → B} {L : Finset (Finset V)} {n : ℕ}
  {U : Finset B} {S : Finset V}

/-- An equitable load vector of integral mean is constant. -/
theorem uniform_of_mean {p : V → Option B} {j : ℕ} (even : Equitable p S)
    (total : ∑ i, tally p S i = (Fintype.card B : ℤ) * j) (i : B) : tally p S i = j := by
  have eq : ∑ i, tally p S i = ∑ _ : B, (j : ℤ) := by simpa using total
  rcases lt_trichotomy (tally p S i) (j : ℤ) with lt | ok | gt
  · have le (a : B) (_ : a ∈ (univ : Finset B)) : tally p S a ≤ j := by
      have h := even a i
      unfold tally at *
      omega
    exact (lt.ne ((sum_eq_sum_iff_of_le le).mp eq i (mem_univ _))).elim
  · exact ok
  · have le (a : B) (_ : a ∈ (univ : Finset B)) : (j : ℤ) ≤ tally p S a := by
      have h := even i a
      unfold tally at *
      omega
    exact (gt.ne ((sum_eq_sum_iff_of_le le).mp eq.symm i (mem_univ _))).elim

variable {w : V ⊕ E → V ⊕ E → ℝ}

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem split_weights (sym : ∀ a b, w a b = w b a) :
    combined (fun u v : V => w (.inl u) (.inl v)) (fun v e => w (.inl v) (.inr e))
      (fun e f => w (.inr e) (.inr f)) = w := by
  funext a b
  cases a <;> cases b <;> first | rfl | apply sym

/-- A cluster with no pooled members and size divisible by the
    number of free labels has uniform loads at any optimum. See `lem:fill`. -/
theorem optimal_fill (sym : ∀ u v, w u v = w v u)
    (rep : Represents (fun u v : V => w (.inl u) (.inl v)) (fun _ => 0) L (fun _ => 1))
    (lam : Hierarchy L) (hx : Balanced x n) (opt : ∀ y : V ⊕ E → B, Balanced y n → cut w x ≤ cut w y)
    (src : ∀ e, x (.inr e) ∈ U) (hs : S ∈ L) (out : ∀ v ∈ S, x (.inl v) ∉ U)
    {j : ℕ} (sz : #S = (Fintype.card B - #U) * j) (i : B) (hi : i ∉ U) :
    #(S ∩ block (x ∘ Sum.inl) i) = j := by
  let p := x ∘ Sum.inl
  let r := x ∘ Sum.inr
  have hx' : Balanced (Sum.elim p r) n := by rw [split_assignment]; exact hx
  have even : Equitable (pool U p) S := by
    refine pool_equity (z := fun v e => w (.inl v) (.inr e))
      (k := fun e f => w (.inr e) (.inr f)) lam (fun _ _ => zero_lt_one) rep hx' src ?_ _ hs
    intro u v _ _
    rw [split_weights sym, split_assignment]
    exact opt _ (balanced_exchange hx _ _)
  have nil : S ∩ block (pool U p) none = ∅ := by
    ext v
    simp only [mem_inter, in_block, pool_blank, notMem_empty, iff_false]
    exact fun h => out v h.1 h.2
  have total := count_total (pool U p) S
  rw [show blank (pool U p) S = 0 by simp [blank, countAt, nil], zero_add, sz] at total
  have eq := uniform_of_mean (j := j) even (by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, total, Nat.cast_mul]) ⟨i, hi⟩
  rw [tally, countAt, pool_block] at eq
  exact Int.ofNat_inj.mp eq

end BalancedExchange
