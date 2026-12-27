module

public import BalancedExchange.Paths

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B]
  {p q : V → B} {L C : Finset (Finset V)} {S T : Finset V} {i j : B} {u v : V}
  {c : Finset V → ℝ} {h : V → B → ℝ} {π : B → ℝ} {τ : Finset V → B → ℝ}

-- BEGIN PRICE DEFINITIONS
/-- The assignments agree on the size of every block. -/
def Quotas (p q : V → B) : Prop := ∀ i, #(block p i) = #(block q i)

/-- Occupancy costs plus arbitrary assignment costs. -/
def loadCost (L : Finset (Finset V)) (c : Finset V → ℝ) (h : V → B → ℝ) (p : V → B) : ℝ :=
  (∑ v, h v (p v)) + energy L c p

/-- Total unit price of the clusters containing one vertex. -/
def pathPrice (L : Finset (Finset V)) (τ : Finset V → B → ℝ) (v : V) (i : B) : ℝ :=
  ∑ S ∈ L, if v ∈ S then τ S i else 0

/-- Prices lie between consecutive marginal costs. Each vertex
    minimizes its adjusted assignment cost. -/
def Certificate (L : Finset (Finset V)) (c : Finset V → ℝ) (h : V → B → ℝ)
    (p : V → B) (π : B → ℝ) (τ : Finset V → B → ℝ) : Prop :=
  (∀ S ∈ L, ∀ i, c S * (2 * (countAt p S i : ℝ) - 1) ≤ τ S i ∧
    τ S i ≤ c S * (2 * (countAt p S i : ℝ) + 1)) ∧
  ∀ v i, h v (p v) - π (p v) + pathPrice L τ v (p v) ≤ h v i - π i + pathPrice L τ v i
-- END PRICE DEFINITIONS

omit [DecidableEq V] in
theorem Quotas.price (same : Quotas p q) (π : B → ℝ) : ∑ v, π (p v) = ∑ v, π (q v) := by
  have eq (x : V → B) : (∑ v, π (x v)) = ∑ i, (#(block x i) : ℝ) * π i := by
    rw [← reindex x (fun v => π (x v))]
    refine sum_congr rfl fun i _ => ?_
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun v hv => by rw [in_block.mp hv]
  rw [eq, eq]
  simp_rw [same _]

theorem path_total (L : Finset (Finset V)) (τ : Finset V → B → ℝ) (p : V → B) :
    (∑ v, pathPrice L τ v (p v)) =
      ∑ S ∈ L, ∑ i, τ S i * (countAt p S i : ℝ) := by
  unfold pathPrice
  rw [sum_comm]
  refine sum_congr rfl fun S hs => ?_
  rw [← reindex p (fun v => if v ∈ S then τ S (p v) else 0)]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, show (block p i).filter (· ∈ S) = S ∩ block p i by ext; simp [and_comm]]
  rw [countAt, Int.cast_natCast, mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun v hv => by rw [in_block.mp (mem_inter.mp hv).2]

theorem marginal_line {x y : ℤ} {c t : ℝ} (nn : 0 ≤ c)
    (lo : c * (2 * (x : ℝ) - 1) ≤ t) (hi : t ≤ c * (2 * (x : ℝ) + 1)) :
    t * ((y : ℝ) - x) ≤ c * ((y:ℝ)^2 - (x : ℝ)^2) := by
  by_cases h : x ≤ y
  · have le : (x : ℝ) ≤ y := by exact_mod_cast h
    have rem := mul_nonneg nn (factorial_nonneg (y-x))
    rw [Int.cast_sub] at rem
    linarith [mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr le)]
  · have le : (y : ℝ) ≤ x := by exact_mod_cast (show y ≤ x by omega)
    have rem := mul_nonneg nn (factorial_nonneg (x-y))
    rw [Int.cast_sub] at rem
    linarith [mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr le)]

end BalancedExchange
