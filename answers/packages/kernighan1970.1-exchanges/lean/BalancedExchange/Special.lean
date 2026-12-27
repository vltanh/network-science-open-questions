module

public import BalancedExchange.Equity

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B] [Nonempty B]
  {p q r : V → Option B} {A S T C X Y Z U W : Finset V} {i j : B} {u v : V}
  {L : Finset (Finset V)} {n : ℕ}
  {c : Finset V → ℝ} {fee : V → ℝ} {l h : Finset V → B} {g : ℝ}

variable {w : V → V → ℝ} {a z : V → ℝ}

-- BEGIN EXCEPTION DEFINITION
/-- Ordered cut including a distinguished vertex in the special block.
    Its cost to each ordinary vertex v is z v in either direction. -/
def augmented (w : V → V → ℝ) (z : V → ℝ) (p : V → Option B) : ℝ :=
  cut w p + 2 * ∑ v, if p v = none then 0 else z v
-- END EXCEPTION DEFINITION

theorem positive_representation (sym : ∀ u v, w u v = w v u) (four : FourPoint w) :
    ∃ (a : V → ℝ) (L : Finset (Finset V)) (c : Finset V → ℝ),
      Hierarchy L ∧ (∀ S ∈ L, 0 < c S) ∧ Represents w a L c := by
  classical
  obtain ⟨a, L, c, lam, pos, rep⟩ := representation sym four
  refine ⟨a, L.filter (fun S => 0 < c S), c, ?_, fun S hs => (mem_filter.mp hs).2, ?_⟩
  · exact fun S hs T ht => lam _ (mem_filter.mp hs).1 _ (mem_filter.mp ht).1
  · intro u v ne
    rw [rep _ _ ne, sum_filter]
    congr 1
    refine sum_congr rfl fun S hs => ?_
    have := pos S hs
    split_ifs <;> grind

omit [DecidableEq V] [Nonempty B] in
theorem offset_sum (hp : Reserved p n) (a : V → ℝ) :
    (∑ i, 2 * (#(block p i) : ℝ) * (∑ v ∈ block p i, a v)) =
    2 * (n : ℝ) * (∑ v, a v) - 2 * ∑ v ∈ block p none, a v := by
  rw [← reindex p a, Fintype.sum_option, Fintype.sum_option]
  simp only [hp.2 _, ← Finset.mul_sum]
  have a0 : (#(block p none) : ℝ) + 1 = n := by exact_mod_cast hp.1
  rw [← a0]
  ring

omit [Nonempty B] in
theorem distinguished_cost (rep : Represents w a L c) (hp : Reserved p n) (z : V → ℝ) :
    augmented w z p =
      ((∑ u, ∑ v, template a L c u v) - 2 * (n : ℝ) * (∑ u, a u) + 2 * ∑ u, z u) +
      objective L c (fun v => 2 * (a v - z v)) p := by
  have hz : (∑ v, if p v = none then 0 else z v) =
      (∑ v, z v) - ∑ v ∈ block p none, z v := by
    rw [block, sum_filter, ← sum_sub_distrib]
    exact sum_congr rfl fun v _ => by split <;> simp
  rw [augmented, hz, off_diagonal rep p, internal]
  simp only [block_cost, sum_sub_distrib]
  rw [offset_sum hp, sum_comm (s := univ) (t := L)]
  simp only [energy, square, objective, ← Finset.mul_sum, sum_sub_distrib]
  ring

omit [Nonempty B] in
/-- One reserved place changes the linear coefficient. The remaining
    nonlinear cost is the occupancy energy. See `lem:distinguished`. -/
theorem distinguished_difference (rep : Represents w a L c)
    (hp : Reserved p n) (hq : Reserved q n) (z : V → ℝ) :
    augmented w z p - augmented w z q =
      objective L c (fun v => 2 * (a v - z v)) p - objective L c (fun v => 2 * (a v - z v)) q := by
  rw [distinguished_cost rep hp, distinguished_cost rep hq]
  ring

end BalancedExchange
