module

public import ReplicaBalance.Channel

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace ReplicaBalance


variable {n : ℕ}

def corr (i j : Fin n) : ℝ :=
  avg fun x => ∑ y, channel x y *
    ((vec (gauge x y) i : ℝ) * (vec (gauge x y) j : ℝ))

lemma reindex_corr (e : Equiv.Perm (Fin n)) (i j : Fin n) :
    corr (e i) (e j) = corr i j := by
  unfold corr avg
  congr 1
  refine Fintype.sum_equiv (reindex e) _ _ fun x => ?_
  refine Fintype.sum_equiv (reindex e) _ _ fun y => ?_
  rw [reindex_channel]
  rfl

lemma same_corr {i j a b : Fin n} (hij : i ≠ j) (hab : a ≠ b) : corr a b = corr i j := by
  let e := Equiv.swap i a
  have h : a ≠ e j := by
    have hi : e i = a := Equiv.swap_apply_left i a
    rw [← hi]
    exact e.injective.ne hij
  have hh := reindex_corr (e.trans (Equiv.swap (e j) b)) i j
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne h hab, Equiv.swap_apply_left] at hh
  exact hh

lemma smooth_sum {I : Type*} [Fintype I] (F : I → Spin n → ℝ) (s : Spin n) :
    smooth (fun x => ∑ i, F i x) s = ∑ i, smooth (F i) s := by
  unfold smooth avg
  simp only [div_eq_mul_inv, Finset.mul_sum]
  rw [← Finset.sum_mul]
  congr 1
  simp_rw [Finset.sum_comm (γ := Spin n) (α := I)]

lemma smooth_edge (i j : Fin n) (a : ℝ) (s : Spin n) :
    smooth (fun x => a * (vec x i : ℝ) * (vec x j : ℝ)) s =
      corr i j * (a * (vec s i : ℝ) * (vec s j : ℝ)) := by
  unfold smooth corr avg
  rw [div_mul_eq_mul_div]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  rw [gauge_vec s, gauge_vec s]
  ring

/-- The same scalar applies to every off-diagonal pair. See `lem:contraction`. -/
theorem contraction {m : ℕ} (hm : 0 < m) :
    ∃ ρ : ℝ, ∀ Q : Fin (2*m) → Fin (2*m) → ℝ, (∀ i, Q i i = 0) →
      ∀ s, smooth (quadratic Q) s = ρ * quadratic Q s := by
  let a : Fin (2*m) := ⟨0, by omega⟩
  let b : Fin (2*m) := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  refine ⟨corr a b, ?_⟩
  intro Q hQ s
  unfold quadratic
  rw [smooth_sum (fun i x => ∑ j, Q i j * (vec x i : ℝ) * (vec x j : ℝ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smooth_sum (fun j x => Q i j * (vec x i : ℝ) * (vec x j : ℝ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smooth_edge]
  by_cases h : i = j
  · simp [h, hQ]
  · rw [same_corr hab h]

end ReplicaBalance
