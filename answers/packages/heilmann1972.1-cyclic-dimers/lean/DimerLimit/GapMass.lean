module

public import DimerLimit.GapPath

@[expose] public section

open Finset

namespace DimerLimit.Gap

section Budget

variable {α ι : Type*} {A : Finset α} {I : Finset ι}
    {f : α → ℝ} {P : α → Prop} {Q : ι → α → Prop}
    [DecidablePred P] [∀ i, DecidablePred (Q i)]

theorem finite_budget (p : ∀ x ∈ A, 0 ≤ f x)
    (hit : ∀ x ∈ A, ∃ i ∈ I, Q i x) :
    ∑ x ∈ A, f x ≤ ∑ i ∈ I, ∑ x ∈ A with Q i x, f x := by
  classical
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum ?_
  intro x hx
  obtain ⟨i,hi,g⟩ := hit x hx
  have nonneg (j) (_ : j ∈ I) : 0 ≤ if Q j x then f x else 0 := by
    split
    · exact p x hx
    · exact le_rfl
  simpa only [ite_eq_left g] using single_le_sum nonneg hi

theorem split_budget (p : ∀ x ∈ A, 0 ≤ f x)
    (hit : ∀ x ∈ A, P x ∨ ∃ i ∈ I, Q i x) :
    ∑ x ∈ A, f x ≤ (∑ x ∈ A with P x, f x) + ∑ i ∈ I, ∑ x ∈ A with Q i x, f x := by
  rw [← sum_filter_add_sum_filter_not A P f]
  apply add_le_add_right
  apply le_trans (finite_budget (Q := Q) (I := I) (fun x hx => p x (mem_filter.mp hx).1) ?_)
  · refine sum_le_sum ?_
    intro i _
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun x hx _ => p x (mem_filter.mp hx).1)
    exact fun x hx => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
  · intro x hx
    exact (hit x (mem_filter.mp hx).1).resolve_left (mem_filter.mp hx).2

end Budget

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {S C : Finset V} {b : Finset V → ℝ}
    {u v w x y z : V} {e f : Finset V}

noncomputable def wt (G : Edges V) (b : Finset V → ℝ) (M : Edges V) := mass b M / part G b

noncomputable def pair (G : Edges V) (b : Finset V → ℝ) (p : Edges V × Edges V) :=
  wt G b p.1 * wt G b p.2

section
omit [DecidableEq V]

theorem wt_nonneg (hb : ∀ e ∈ G, 0 ≤ b e) (hm : M ∈ ensemble G) : 0 ≤ wt G b M :=
  div_nonneg (mass_nonneg hb (mem_ensemble.mp hm).1) (part_pos hb).le

theorem pair_nonneg (hb : ∀ e ∈ G, 0 ≤ b e) {p : Edges V × Edges V}
    (hm : p.1 ∈ ensemble G) (hn : p.2 ∈ ensemble G) : 0 ≤ pair G b p :=
  mul_nonneg (wt_nonneg hb hm) (wt_nonneg hb hn)

theorem wt_prob (G : Edges V) (b : Finset V → ℝ) (P : Edges V → Prop) :
    ∑ M ∈ event G P, wt G b M = prob G b P := by simp only [wt,prob,← sum_div]

theorem wt_sum (hb : ∀ e ∈ G, 0 ≤ b e) : ∑ M ∈ ensemble G, wt G b M = 1 := by
  simp only [wt,← sum_div]
  exact div_self (part_pos hb).ne'

theorem rect (G : Edges V) (b : Finset V → ℝ) (P Q : Edges V → Prop) :
    ∑ p ∈ event G P ×ˢ event G Q, pair G b p = prob G b P * prob G b Q := by
  simp only [sum_product,pair,← mul_sum,← sum_mul,wt_prob]

theorem left_mass (hb : ∀ e ∈ G, 0 ≤ b e) (P : Edges V → Prop) :
    ∑ p ∈ event G P ×ˢ ensemble G, pair G b p = prob G b P := by
  simp only [sum_product,pair,← mul_sum,wt_sum hb,mul_one,wt_prob]

theorem from_event {P : Edges V → Prop} (hm : M ∈ event G P) : M ∈ ensemble G :=
  mem_ensemble.mpr (mem_event.mp hm).1

end

theorem erase_good (hm : M ∈ ensemble G) (e : Finset V) : M.erase e ∈ ensemble G :=
  mem_ensemble.mpr ⟨(erase_subset _ _).trans (mem_ensemble.mp hm).1,
    (mem_ensemble.mp hm).2.subset (erase_subset _ _)⟩

theorem wt_erase (he : e ∈ M) (G : Edges V) (b : Finset V → ℝ) :
    wt G b M = b e * wt G b (M.erase e) := by
  rw [wt,wt,mass,mass,← mul_div_assoc,mul_comm (b e),prod_erase_mul _ _ he]

theorem erase_inj (he : e ∈ M) (hf : e ∈ N) (eq : M.erase e = N.erase e) : M = N :=
  (insert_erase he).symm.trans ((congrArg (insert e) eq).trans (insert_erase hf))

noncomputable def turn (S : Finset V) (u : V) (p : Edges V × Edges V) :=
  let C := zone S u (p.1 ∪ p.2)
  (exchange C p.1 p.2,exchange C p.2 p.1)

theorem turn_inv (S : Finset V) (u : V) : Function.Involutive (turn S u) := by
  intro p
  simp only [turn,exchange_union,exchange_twice]

theorem turn_weight (S : Finset V) (u : V) (p : Edges V × Edges V)
    (G : Edges V) (b : Finset V → ℝ) : pair G b (turn S u p) = pair G b p := by
  simp only [turn,pair,wt,div_mul_div_comm,exchange_mass]

theorem turn_good (g : Pairs G) (hm : M ∈ ensemble G) (hn : N ∈ ensemble G)
    (cl : Closed (M ∪ N) (zone S u (M ∪ N))) (h : free N u) :
    let p := turn S u (M,N)
    p.1 ∈ ensemble G ∧ p.2 ∈ ensemble G ∧ free p.1 u ∧
    ∀ w ∈ S.erase u, (free M w → free p.1 w) ∧
      (free (inside M S) w → free (inside p.1 S) w) := by
  have un := edges_union (g.subset (mem_ensemble.mp hm).1) (g.subset (mem_ensemble.mp hn).1)
  have c : Closed (N ∪ M) (zone S u (M ∪ N)) := by rw [union_comm N M]; exact cl
  refine ⟨exchange_mem cl hm hn,exchange_mem c hn hm,?_,?_⟩
  · intro e he ue
    rcases mem_exchange.mp he with a|a
    · exact h e a.1 ue
    exact a.2 (cl _ (mem_union_left _ a.1) u ue (pivot un _ _))
  · intro w ws
    have prior (e : Finset V) (he : e ∈ (turn S u (M,N)).1) (we : w ∈ e) : e ∈ M := by
      rcases mem_exchange.mp he with a|a
      · exact (outside (a.2 we) ws).elim
      exact a.1
    constructor
    · exact fun f e he we => f e (prior e he we) we
    · intro f e he we
      exact f e (mem_inside.mpr ⟨prior _ (mem_inside.mp he).1 we,(mem_inside.mp he).2⟩) we

end DimerLimit.Gap
