module

public import BalancedExchange.ArcSum

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B]
  {p q : V → B} {L C : Finset (Finset V)} {S T : Finset V} {i j : B} {u v : V}
  {c : Finset V → ℝ} {h : V → B → ℝ} {π : B → ℝ} {τ : Finset V → B → ℝ}
  {A : Finset (Arc V B)}

theorem unit_balance (sub : A ⊆ network L p)
    (cyc : Circulation (tailNode L) (headNode L) A) (v : V) :
    (∑ i, sent A v i) = 0 := by
  let φ : Node V B → ℝ := Sum.elim (fun u => if u = v then -1 else 0) fun _ => 0
  have h := conservation sub cyc φ
  have e (u : V) (i : B) : (sent A u i : ℝ) * (φ (.inr (i, above L u)) - φ (.inl u)) =
      if u = v then (sent A u i : ℝ) else 0 := by
    by_cases eq : u = v <;> simp [φ, eq]
  rw [sum_comm (s := univ) (t := univ)] at h
  simp_rw [e] at h
  simp only [sum_ite_eq', mem_univ, ite_true, φ, Sum.elim_inr, sub_self, mul_zero,
    sum_const_zero, add_zero] at h
  exact_mod_cast h

theorem label_balance (sub : A ⊆ network L p)
    (cyc : Circulation (tailNode L) (headNode L) A) (i : B) :
    (∑ v, sent A v i) = 0 := by
  let φ : Node V B → ℝ := Sum.elim (fun _ => 0) fun b => if b.1 = i then 1 else 0
  have h := conservation sub cyc φ
  simp only [φ, Sum.elim_inl, Sum.elim_inr, sub_self, sub_zero, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ite_true, sum_const_zero, add_zero] at h
  exact_mod_cast h

theorem cluster_balance (sub : A ⊆ network L p)
    (cyc : Circulation (tailNode L) (headNode L) A) (hs : S ∈ L) (i : B) :
    ∑ v ∈ S, sent A v i = through A S i := by
  let φ : Node V B → ℝ := Sum.elim (fun _ => 0)
    fun b => if b.1 = i ∧ S ∈ b.2 then 1 else 0
  have item (v : V) (j : B) : φ (.inr (j, above L v)) - φ (.inl v) =
      if j = i then (if v ∈ S then 1 else 0) else 0 := by
    simp only [φ, Sum.elim_inl, Sum.elim_inr, above, mem_filter, hs]
    split_ifs <;> grind
  have family (T : Finset V) (j : B) : φ (.inr (j,(cone L T).erase T)) - φ (.inr (j,cone L T)) =
      if j = i then (if T = S then -1 else 0) else 0 := by
    by_cases eq : T = S
    · subst T
      by_cases eq : j = i <;> simp [φ, cone_edge hs, eq]
    · simp [φ, Ne.symm eq, eq]
  have h := conservation sub cyc φ
  simp_rw [item, family] at h
  simp only [mul_ite, mul_one, mul_zero, mul_neg, sum_ite_eq', mem_univ, ite_true, hs] at h
  rw [← sum_filter, show univ.filter (· ∈ S) = S by ext; simp] at h
  exact_mod_cast eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h :
    (∑ v ∈ S, (sent A v i : ℝ)) - (through A S i : ℝ) = 0)

end BalancedExchange
