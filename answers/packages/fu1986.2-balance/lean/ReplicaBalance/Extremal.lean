module

public import ReplicaBalance.Count

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace ReplicaBalance


open AddMonoidAlgebra

variable {k : ℕ}

@[simp] lemma flip_flip (s : Spin k) : flip (flip s) = s := by
  funext i
  simp [flip]

@[simp] lemma vec_flip (s : Spin k) : vec (flip s) = -vec s := by
  funext i
  simp only [vec, flip, Pi.neg_apply]
  cases s i <;> simp [bit]

lemma inventory_symm {w : Spin k → ℝ} (hw : ∀ s, w (flip s) = w s) :
    symmetric (inventory w) := by
  let e : Equiv.Perm (Spin k) := ⟨flip, flip, flip_flip, flip_flip⟩
  rw [symm_iff, inventory, map_sum]
  refine Fintype.sum_equiv e _ _ fun s => ?_
  rw [domCongr_single]
  change single (-vec s) (w s) = single (vec (flip s)) (w (flip s))
  rw [vec_flip, hw]

lemma gauge_twice (t s : Spin k) : gauge t (gauge t s) = s := by
  funext i
  unfold gauge
  cases t i <;> cases s i <;> rfl

def spinEquiv (t : Spin k) : Equiv.Perm (Spin k) :=
  ⟨gauge t, gauge t, gauge_twice t, gauge_twice t⟩

def turn (t : Spin k) : (Fin k → ℤ) ≃+ (Fin k → ℤ) where
  toFun v i := bit (t i) * v i
  invFun v i := bit (t i) * v i
  left_inv v := by funext i; cases h : t i <;> simp [h, bit]
  right_inv v := by funext i; cases h : t i <;> simp [h, bit]
  map_add' v u := by funext i; simp [mul_add]

lemma turn_vec (t s : Spin k) : turn t (vec s) = vec (gauge t s) := by
  funext i
  change bit (t i) * bit (s i) = bit (t i ^^ s i)
  cases t i <;> cases s i <;> norm_num [bit]

lemma constant_invariance (a : ℝ) (t : Spin k) :
    domCongr ℝ ℝ (turn t) (inventory (fun _ => a)) = inventory (fun _ => a) := by
  rw [inventory, map_sum]
  refine Fintype.sum_equiv (spinEquiv t) _ _ fun s => ?_
  rw [domCongr_single, turn_vec]
  rfl

lemma neighbor (a : ℝ) (j : ℕ) (s : Spin k) :
    (inventory (fun _ : Spin k => a)^j).coeff (-vec s) =
      (inventory (fun _ : Spin k => a)^j).coeff (-vec (fun _ => false)) := by
  let z : Spin k := fun _ => false
  have hz : s = gauge s z := by funext i; simp [gauge, z]
  have h : domCongr ℝ ℝ (turn s) (inventory (fun _ : Spin k => a)^j) =
      inventory (fun _ : Spin k => a)^j := by rw [map_pow, constant_invariance]
  calc
    _ = (domCongr ℝ ℝ (turn s) (inventory (fun _ : Spin k => a)^j)).coeff
          (turn s (-vec z)) := by rw [h, map_neg (turn s), turn_vec, ← hz]
    _ = _ := by rw [coeff_domCongr, AddEquiv.symm_apply_apply]

lemma mixed (w : Spin k → ℝ) (a : ℝ) (j : ℕ) :
    ct (inventory w * inventory (fun _ => a)^j) =
      (∑ s, w s) * (inventory (fun _ : Spin k => a)^j).coeff (-vec (fun _ => false)) := by
  unfold ct
  rw [inventory, Finset.sum_mul, coeff_sum, Finsupp.finsetSum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_single_mul_apply, add_zero, neighbor]

/-- The independent baseline is minimal for every symmetric site weight. See `thm:extremal`. -/
theorem extremal {k : ℕ} (w : Spin k → ℝ) (hw : ∀ s, w (flip s) = w s) (m : ℕ) :
    central m ^ k * full (2*m) w ≤ restricted (2*m) w := by
  by_cases hm : m = 0
  · subst m
    simp [restricted, central, full, Nat.centralBinom_zero]
  let a := (∑ s, w s) / (2 : ℝ)^k
  have ha : ∑ _ : Spin k, a = ∑ s, w s := by
    simp only [sum_const, card_univ, card_spin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, a]
    field_simp
  have he : full (2*m) w = full (2*m) (fun _ : Spin k => a) := by
    rw [full, full, ha]
  rw [he, ← uniform, trace_ct, trace_ct]
  apply comparison (inventory_symm hw) (inventory_symm (fun _ => rfl))
  calc
    _ = ct (inventory (fun _ : Spin k => a) * inventory (fun _ => a)^(2*m-1)) := by
        rw [mixed, mixed, ha]
    _ = _ := by rw [← pow_succ', show 2*m-1+1 = 2*m from by omega]

end ReplicaBalance
