module

public import ReplicaBalance.Comparison

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace ReplicaBalance


open AddMonoidAlgebra

lemma single_product {k n : ℕ} (w : Spin k → ℝ) (σ : Fin n → Spin k)
    (I : Finset (Fin n)) :
    (∏ i ∈ I, single (vec (σ i)) (w (σ i))) =
      single (∑ i ∈ I, vec (σ i)) (∏ i ∈ I, w (σ i)) := by
  induction I using Finset.induction_on with
  | empty => rw [prod_empty, sum_empty, prod_empty, one_def]
  | @insert i s h ih => rw [prod_insert h, ih, single_mul_single, sum_insert h, prod_insert h]

/-- A constant term enforces all balance constraints. See `lem:trace`. -/
theorem trace_ct {k : ℕ} (w : Spin k → ℝ) (n : ℕ) :
    restricted n w = ct (inventory w ^ n) := by
  have h : inventory w ^ n =
      ∏ _ : Fin n, ∑ s : Spin k, single (vec s) (w s) := by simp [inventory]
  unfold restricted ct
  rw [h, Fintype.prod_sum
    (fun (_ : Fin n) (s : Spin k) => single (vec s) (w s)), coeff_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [single_product, coeff_single, Finsupp.single_apply]

def mask {n : ℕ} (A : Finset (Fin n)) : Spin n := fun i => decide (i ∈ A)

@[simp] lemma mem_minus {n : ℕ} {i : Fin n} {s : Spin n} : i ∈ minus s ↔ s i := by
  simp [minus]

@[simp] lemma minus_mask {n : ℕ} (A : Finset (Fin n)) : minus (mask A) = A := by
  ext
  simp [mask]

@[simp] lemma mask_minus {n : ℕ} (s : Spin n) : mask (minus s) = s := by
  funext
  simp [mask]

/-- Balanced rows correspond to subsets of half the size. See `lem:count`. -/
theorem count_balanced (m : ℕ) :
    (univ.filter fun s : Spin (2*m) => balanced s).card = m.centralBinom := by
  have h : (univ.filter fun s : Spin (2*m) => balanced s).card =
      (univ.powersetCard m : Finset (Finset (Fin (2*m)))).card := by
    refine Finset.card_bij' (fun s _ => minus s) (fun A _ => mask A) ?_ ?_
      (fun s _ => mask_minus s) (fun A _ => minus_mask A)
    · intro s hs
      have h' : 2 * (minus s).card = 2*m := (Finset.mem_filter.mp hs).2
      exact mem_powersetCard.mpr ⟨subset_univ _, by omega⟩
    · intro A hA
      simp [balanced, (mem_powersetCard.mp hA).2]
  simpa [Nat.centralBinom_eq_two_mul_choose] using h

lemma sum_spin {n : ℕ} (s : Spin n) :
    ∑ i, bit (s i) = (n : ℤ) - 2 * (minus s).card := by
  have he (i : Fin n) : bit (s i) = 1 - 2 * (if s i then 1 else (0 : ℤ)) := by
    unfold bit
    cases s i <;> norm_num
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp [minus]

lemma across {n k : ℕ} (σ : Fin n → Spin k) :
    (∑ i, vec (σ i)) = 0 ↔ ∀ a, balanced (fun i => σ i a) := by
  rw [funext_iff]
  refine forall_congr' fun a => ?_
  rw [Finset.sum_apply]
  change (∑ i, bit (σ i a)) = 0 ↔ _
  rw [sum_spin (fun i => σ i a)]
  unfold balanced
  omega

lemma independent (k m : ℕ) :
    ∑ σ : Fin (2*m) → Spin k, (if ∑ i, vec (σ i) = 0 then (1 : ℝ) else 0) =
      (m.centralBinom : ℝ)^k := by
  let e : (Fin (2*m) → Spin k) ≃ (Fin k → Spin (2*m)) :=
    ⟨fun σ a i => σ i a, fun σ a i => σ i a, fun _ => rfl, fun _ => rfl⟩
  calc
    _ = ∑ σ : Fin k → Spin (2*m), ∏ a, if balanced (σ a) then (1 : ℝ) else 0 := by
      refine Fintype.sum_equiv e _ _ fun σ => ?_
      simp [prod_boole, across, e]
    _ = _ := by
      rw [← Fintype.prod_sum (fun (_ : Fin k) (s : Spin (2*m)) =>
        if balanced s then (1 : ℝ) else 0)]
      simp only [sum_boole, count_balanced, prod_const, card_univ, Fintype.card_fin]

@[simp] lemma card_spin (k : ℕ) : Fintype.card (Spin k) = 2^k := by
  simp [Spin]

/-- Independent replicas give the central binomial baseline. See `lem:uniform`. -/
theorem uniform (k m : ℕ) (a : ℝ) :
    restricted (2*m) (fun _ : Spin k => a) =
      central m ^ k * full (2*m) (fun _ : Spin k => a) := by
  calc
    _ = ((m.centralBinom : ℝ)^k) * a^(2*m) := by
      rw [← independent k m, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp
    _ = _ := by
      simp only [central, full, sum_const, card_univ, card_spin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, div_pow, mul_pow]
      rw [← pow_mul (2 : ℝ) (2*m) k, ← pow_mul (2 : ℝ) k (2*m), Nat.mul_comm k (2*m)]
      field_simp

end ReplicaBalance
