module

public import BalancedExchange.Balance

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B]
  {p q : V → B} {L C : Finset (Finset V)} {S T : Finset V} {i j : B} {u v : V}
  {c : Finset V → ℝ} {h : V → B → ℝ} {π : B → ℝ} {τ : Finset V → B → ℝ}
  {A : Finset (Arc V B)}

theorem unit_vector (x : B → ℤ) (nn : ∀ i, 0 ≤ x i) (one : ∑ i, x i = 1) :
    ∃ i, ∀ j, x j = tick i j := by
  obtain ⟨i, pos⟩ : ∃ i, 0 < x i := by
    by_contra! bad
    have zero : (∑ i, x i) ≤ 0 := sum_nonpos (fun i _ => bad i)
    omega
  have upper := (single_le_sum (f := x) (fun j _ => nn j) (mem_univ i)).trans one.le
  refine ⟨i, fun j => ?_⟩
  by_cases eq : i = j
  · rw [tick, ite_eq_left eq, ← eq]
    omega
  · have le := sum_le_sum_of_subset_of_nonneg (show ({i,j} : Finset B) ⊆ univ from subset_univ _)
      (f := x) (fun k _ _ => nn k)
    rw [sum_pair eq, one] at le
    rw [tick, ite_eq_right eq]
    have := nn j
    omega

def Realizes (p q : V → B) (A : Finset (Arc V B)) : Prop :=
  ∀ v i, sent A v i = tick (q v) i - tick (p v) i

theorem reroute (sub : A ⊆ network L p) (cyc : Circulation (tailNode L) (headNode L) A) :
    ∃ q, Realizes p q A := by
  have row (v : V) : ∃ j, ∀ i, tick (p v) i + sent A v i = tick j i := by
    refine unit_vector _ (fun i => ?_) ?_
    · have h : itemArc v i false ∈ A → p v = i := fun mem => member_reverse.mp (sub mem)
      unfold tick sent net
      split_ifs <;> grind
    · rw [sum_add_distrib, unit_balance sub cyc v]
      simp [tick]
  choose q good using row
  exact ⟨q, fun v i => by have := good v i; omega⟩

omit [Fintype B] in
theorem Realizes.inside (eq : Realizes p q A) (S : Finset V) (i : B) :
    countAt q S i - countAt p S i = ∑ v ∈ S, sent A v i := by
  rw [count_sum, count_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun v _ => (eq v i).symm

theorem Realizes.sizes (eq : Realizes p q A) (sub : A ⊆ network L p)
    (cyc : Circulation (tailNode L) (headNode L) A) : Quotas p q := by
  intro i
  have h := eq.inside univ i
  rw [label_balance sub cyc, countAt, countAt, univ_inter, univ_inter] at h
  omega

theorem Realizes.load (eq : Realizes p q A) (sub : A ⊆ network L p)
    (cyc : Circulation (tailNode L) (headNode L) A) (hs : S ∈ L) (i : B) :
    countAt q S i - countAt p S i = through A S i :=
  (eq.inside S i).trans (cluster_balance sub cyc hs i)

theorem Realizes.cost (eq : Realizes p q A) (h : V → B → ℝ) (c : Finset V → ℝ) (v : V) :
    (∑ i, onLink A (arcCost p c h) (itemArc v i)) = h v (q v) - h v (p v) := by
  have step (i : B) :
      onLink A (arcCost p c h) (itemArc v i) =
      (if q v = i then h v i else 0) - (if p v = i then h v i else 0) := by
    rw [onLink_skew (itemArc v i) (arcCost p c h) (h v i) rfl rfl]
    change (sent A v i : ℝ) * _ = _
    rw [eq v i, tick, tick]
    split_ifs <;> simp
  simp_rw [step]
  simp [sum_sub_distrib]

end BalancedExchange
