module

public import BalancedExchange.Splits

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B]
  {p q : V → B} {L C : Finset (Finset V)} {S T : Finset V} {i j : B} {u v : V}
  {c : Finset V → ℝ} {h : V → B → ℝ} {π : B → ℝ} {τ : Finset V → B → ℝ}

-- BEGIN METRIC DEFINITIONS
/-- Finite metric on a set of vertices. -/
def MetricMatrix (w : V → V → ℝ) : Prop :=
  (∀ u v, w u v = w v u) ∧ (∀ u, w u u = 0) ∧ (∀ u v, u ≠ v → 0 < w u v) ∧
    (∀ u v t, w u v ≤ w u t + w v t)

/-- Strong triangle inequality restricted to distinct vertices. -/
def StrongTriangle (w : V → V → ℝ) : Prop :=
  ∀ u v t, u ≠ v → u ≠ t → v ≠ t → w u v ≤ max (w u t) (w v t)

/-- A common off-diagonal shift. -/
def lifted (w : V → V → ℝ) (D : ℝ) (u v : V) := if u = v then 0 else D + w u v
-- END METRIC DEFINITIONS

variable {w : V → V → ℝ} {d : ℝ} {t : V} {n : ℕ}

omit [Fintype V] in
theorem flat_hit (rep : Represents w (fun _ => d) L c) (pos : ∀ S ∈ L, 0 ≤ c S)
    (uv : u ≠ v) (ut : u ≠ t) (lt : w u t < w u v) :
    ∃ S ∈ L, u ∈ S ∧ t ∈ S ∧ v ∉ S := by
  by_contra! bad
  have le : (∑ S ∈ L, if u ∈ S ∧ t ∈ S then c S else 0) ≤
      ∑ S ∈ L, if u ∈ S ∧ v ∈ S then c S else 0 := by
    refine sum_le_sum fun S hs => ?_
    have a := pos S hs
    have h := bad S hs
    split_ifs <;> grind
  rw [rep _ _ ut, rep _ _ uv] at lt
  dsimp only at lt
  linarith

omit [Fintype V] in
/-- A common offset gives the ultrametric inequality on distinct vertices.
    See `lem:flat`. -/
theorem flat_triangle (sym : ∀ u v, w u v = w v u) (rep : Represents w (fun _ => d) L c)
    (lam : Hierarchy L) (pos : ∀ S ∈ L, 0 ≤ c S) : StrongTriangle w := by
  intro u v t uv ut vt
  by_contra! h
  obtain ⟨l,r⟩ := max_lt_iff.mp h
  obtain ⟨S, hs, us, ts, vs⟩ := flat_hit rep pos uv ut l
  rw [sym u v] at r
  obtain ⟨T, ht, vT, tT, uT⟩ := flat_hit rep pos (Ne.symm uv) vt r
  rcases lam _ hs _ ht with st | ts | dis
  · exact uT (st us)
  · exact vs (ts vT)
  · exact disjoint_left.mp dis ts tT

omit [Fintype V] in
theorem lifted_four (four : FourPoint w) (d : ℝ) : FourPoint (lifted w d) := by
  intro u v s t uv us ut vs vt st
  simp only [lifted, ite_eq_right uv, ite_eq_right us, ite_eq_right ut,
    ite_eq_right vs, ite_eq_right vt, ite_eq_right st]
  rcases le_max_iff.mp (four u v s t uv us ut vs vt st) with le | le
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

omit [Fintype V] in
theorem lifted_strong (strong : StrongTriangle w) (d : ℝ) : StrongTriangle (lifted w d) := by
  intro u v t uv ut vt
  simp only [lifted, ite_eq_right uv, ite_eq_right ut, ite_eq_right vt]
  rcases le_max_iff.mp (strong u v t uv ut vt) with le | le
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

/-- Any signed symmetric matrix admits a common shift to a metric.
    See `lem:metric`. -/
theorem metric_lift (sym : ∀ u v, w u v = w v u) : ∃ d, MetricMatrix (lifted w d) := by
  let M := 1 + ∑ x, ∑ y, |w x y|
  have bound (x y : V) : |w x y| < M := by
    have a := single_le_sum (f := fun y => |w x y|) (fun _ _ => abs_nonneg _) (mem_univ y)
    have b := single_le_sum (f := fun x => ∑ y, |w x y|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ x)
    unfold M
    linarith
  have pos (x y : V) : 0 ≤ lifted w (3*M) x y := by
    unfold lifted
    obtain ⟨l,r⟩ := abs_lt.mp (bound x y)
    split <;> linarith
  refine ⟨3*M, ?_, fun u => by simp [lifted], ?_, ?_⟩
  · intro u v
    unfold lifted
    rw [sym u v]
    split_ifs <;> grind
  · intro u v ne
    rw [lifted, ite_eq_right ne]
    obtain ⟨l,r⟩ := abs_lt.mp (bound u v)
    linarith
  · intro u v t
    by_cases eq : u = v
    · rw [eq, show lifted w (3*M) v v = 0 by simp [lifted]]
      exact add_nonneg (pos ..) (pos ..)
    obtain ⟨l,r⟩ := abs_lt.mp (bound u v)
    obtain ⟨a,b⟩ := abs_lt.mp (bound u t)
    obtain ⟨c,d⟩ := abs_lt.mp (bound v t)
    unfold lifted
    split_ifs <;> first | linarith | grind

theorem lift_invariant (w : V → V → ℝ) (hp : Balanced p n) (hq : Balanced q n) (d : ℝ) :
    cut (lifted w d) p - cut (lifted w d) q = cut w p - cut w q := by
  have extra (r : V → B) :
      cut (lifted w d) r = cut w r + cut (fun _ _ => d) r := by
    simp only [cut, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
      unfold lifted
      split_ifs <;> grind
  have rep : Represents (fun _ _ : V => d) (fun _ => d/2) ∅ (fun _ => 0) := by
    intro u v _
    rw [sum_empty]
    ring
  have zero := cost_difference rep hp hq
  simp only [energy, sum_empty] at zero
  rw [extra, extra]
  linarith

end BalancedExchange
