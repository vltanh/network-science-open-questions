module

public import RangeTail.Potential

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace RangeTail

variable {V Ω : Type} (X : ℕ → Ω → V)

lemma hit_le (x v : V) : hit x v ≤ 1 := by unfold hit; split <;> simp

@[simp] lemma hit_self (v : V) : hit v v = 1 := by simp [hit]

@[simp] lemma sum_hit [Fintype V] (x : V) : ∑ v, hit x v = 1 := by simp [hit]

@[simp] lemma sum_hit_real [Fintype V] (x : V) : ∑ v, (hit x v : ℝ) = 1 := by simp [hit]

lemma visits_succ (i : ℕ) (ω : Ω) (v : V) :
    visits X (i+1) ω v = visits X i ω v + hit (X i ω) v := by
  simp [visits, sum_range_succ]

lemma visits_mono {i m : ℕ} (hi : i ≤ m) (ω : Ω) (v : V) :
    visits X i ω v ≤ visits X m ω v := sum_le_sum_of_subset (range_mono hi)

@[simp] lemma visits_sum [Fintype V] (m : ℕ) (ω : Ω) : ∑ v, visits X m ω v = m := by
  unfold visits
  rw [sum_comm]
  simp

@[simp] lemma visits_sum_real [Fintype V] (m : ℕ) (ω : Ω) :
    ∑ v, (visits X m ω v : ℝ) = m := by rw [← Nat.cast_sum, visits_sum]

/-- A mark on the last K visits to each state, determined by the suffix from i. -/
def mark (m K i : ℕ) (ω : Ω) : ℕ :=
  if visits X m ω (X i ω) - visits X i ω (X i ω) ≤ K then 1 else 0

lemma mark_le (m K i : ℕ) (ω : Ω) : mark X m K i ω ≤ 1 := by
  unfold mark
  split <;> simp

lemma mark_future {m K i : ℕ} (hi : i < m) {ω ω' : Ω}
    (h : ∀ t, i ≤ t → t < m → X t ω = X t ω') :
    mark X m K i ω = mark X m K i ω' := by
  have hu (v : V) (η : Ω) :
      visits X m η v - visits X i η v = ∑ j ∈ range (m-i), hit (X (i+j) η) v := by
    unfold visits
    conv_lhs => lhs; rw [← Nat.add_sub_of_le hi.le, sum_range_add]
    omega
  unfold mark
  rw [hu, hu, h i le_rfl hi]
  have ht (v : V) : (∑ j ∈ range (m-i), hit (X (i+j) ω) v) =
      ∑ j ∈ range (m-i), hit (X (i+j) ω') v := by
    refine sum_congr rfl fun j hj => ?_
    rw [h _ (by omega) (by have := mem_range.mp hj; omega)]
  rw [ht]

lemma marks_count (m K : ℕ) (ω : Ω) (v : V) :
    (∑ i ∈ range m, mark X m K i ω * hit (X i ω) v) = min K (visits X m ω v) := by
  let f (i : ℕ) := min K (visits X m ω v - visits X i ω v)
  have hs (j : ℕ) (hj : j ≤ m) :
      (∑ i ∈ range j, mark X m K i ω * hit (X i ω) v) + f j = f 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := ih (by omega)
      rw [sum_range_succ, add_assoc]
      suffices mark X m K j ω * hit (X j ω) v + f (j+1) = f j by rwa [this]
      have hm := visits_mono X hj ω v
      rw [visits_succ] at hm
      dsimp [f]
      rw [visits_succ]
      by_cases he : X j ω = v
      · rw [he, hit_self] at hm
        simp only [mark, he, hit_self, mul_one]
        split <;> omega
      · simp [hit, he]
  have h := hs m le_rfl
  simp [f, show visits X 0 ω v = 0 by simp [visits]] at h
  exact h

variable (G : ℕ → Ω → V → Prop)

/-- Count a hit if its state passes the retention test at this time. -/
def retained (ω : Ω) (v : V) (i : ℕ) : ℕ := if G i ω v then hit (X i ω) v else 0

/-- Cost of discarding a marked observation. -/
def discarded (m K i : ℕ) (ω : Ω) : ℕ :=
  if G i ω (X i ω) then 0 else mark X m K i ω

lemma retained_le (ω : Ω) (v : V) (i : ℕ) : retained X G ω v i ≤ hit (X i ω) v := by
  unfold retained
  split <;> simp

lemma retained_sum_le (m : ℕ) (ω : Ω) (v : V) :
    ∑ i ∈ range m, retained X G ω v i ≤ visits X m ω v :=
  sum_le_sum fun i _ => retained_le X G ω v i

lemma discarded_le (m K i : ℕ) (ω : Ω) : discarded X G m K i ω ≤ 1 := by
  unfold discarded
  split
  · omega
  · exact mark_le _ _ _ _ _

lemma residual_cost {k K : ℕ} (hk : k ≤ K) (m : ℕ) (ω : Ω) (v : V) :
    residual k (retained X G ω v) m ≤ k - visits X m ω v +
      ∑ i ∈ range m, discarded X G m K i ω * hit (X i ω) v := by
  let t (i : ℕ) := mark X m K i ω * retained X G ω v i
  have hu : ∑ i ∈ range m, t i ≤ ∑ i ∈ range m, retained X G ω v i := by
    refine sum_le_sum fun i _ => ?_
    exact (Nat.mul_le_mul_right _ (mark_le X m K i ω)).trans_eq (one_mul _)
  have hv : (∑ i ∈ range m, discarded X G m K i ω * hit (X i ω) v) +
      (∑ i ∈ range m, t i) = min K (visits X m ω v) := by
    rw [← sum_add_distrib, ← marks_count X]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : X i ω = v
    · simp only [t, discarded, retained, h, hit_self, mul_one]
      split <;> simp
    · simp [t, retained, hit, h]
  unfold residual
  omega

lemma total_cost [Fintype V] {k : V → ℕ} {K : ℕ} (hk : ∀ v, k v ≤ K) (m : ℕ) (ω : Ω) :
    ∑ v, (residual (k v) (retained X G ω v) m - (k v - visits X m ω v)) ≤
      ∑ i ∈ range m, discarded X G m K i ω := by
  have h (v : V) : residual (k v) (retained X G ω v) m - (k v - visits X m ω v) ≤
      ∑ i ∈ range m, discarded X G m K i ω * hit (X i ω) v := by
    have := residual_cost X G (hk v) m ω v
    omega
  refine (sum_le_sum (s := univ) (fun v _ => h v)).trans_eq ?_
  rw [sum_comm]
  simp [← mul_sum]

/-- A charged match of an observation with a marked return after lag twice u. -/
def charge (m K u i : ℕ) (ω : Ω) : ℕ :=
  if 2*u ≤ i then mark X m K i ω * hit (X i ω) (X (i-2*u) ω) else 0

lemma charge_le (m K u i : ℕ) (ω : Ω) : charge X m K u i ω ≤ 1 := by
  unfold charge
  split
  · exact (Nat.mul_le_mul (mark_le _ _ _ _ _) (hit_le _ _)).trans_eq (one_mul _)
  · omega

/-- Each earlier index is charged for at most K later visits, across all lags. See `lem:charge`. -/
theorem charge_sum (m K : ℕ) (S : Finset ℕ) (ω : Ω) :
    ∑ u ∈ S, ∑ i ∈ range m, charge X m K u i ω ≤ m * K := by
  let f (j i : ℕ) := mark X m K i ω * hit (X i ω) (X j ω)
  have h1 (u i : ℕ) (hi : i < m) :
      charge X m K u i ω ≤ ∑ j ∈ range m, if j + 2*u = i then f j i else 0 := by
    unfold charge
    split
    · rename_i hu
      apply le_trans (b := if i - 2*u + 2*u = i then f (i-2*u) i else 0)
      · simp [hu, f]
      · exact single_le_sum (f := fun j => if j + 2*u = i then f j i else 0)
          (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    · exact Nat.zero_le _
  have h2 (i j : ℕ) : (∑ u ∈ S, if j + 2*u = i then f j i else 0) ≤ f j i := by
    by_cases hu : (i-j)/2 ∈ S
    · rw [sum_eq_single_of_mem _ hu (fun u _ hne => ite_eq_right (by omega))]
      split <;> simp
    · rw [sum_eq_zero]
      · exact Nat.zero_le _
      · intro u h
        exact ite_eq_right (by
          intro hji
          exact hu ((show u = (i-j)/2 by omega) ▸ h))
  calc
    _ ≤ ∑ u ∈ S, ∑ i ∈ range m, ∑ j ∈ range m, if j + 2*u = i then f j i else 0 :=
      sum_le_sum fun u _ => sum_le_sum fun i hi => h1 u i (mem_range.mp hi)
    _ ≤ ∑ i ∈ range m, ∑ j ∈ range m, f j i := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun j _ => h2 i j
    _ ≤ ∑ _ ∈ range m, K := by
      rw [sum_comm]
      exact sum_le_sum fun j _ => (marks_count X m K ω (X j ω)).trans_le (min_le_left _ _)
    _ = m * K := by simp

end RangeTail
