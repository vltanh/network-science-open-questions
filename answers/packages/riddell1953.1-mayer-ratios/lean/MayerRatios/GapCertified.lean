module

public import MayerRatios.GapTable

@[expose] public section

namespace MayerRatios.Jacobi.Witness

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

lemma total_eq (g : ℕ → ℕ) (n : ℕ) :
    total g n = ∑ j ∈ range n, g j := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,sum_range_succ]

private lemma valid {n : ℕ} (hn : n ≤ 32) : entries n = true := by
  suffices ∀ m, block m = true → n < m → entries n = true from this 33 table (by omega)
  intro m
  induction m with
  | zero => omega
  | succ m ih =>
    rw [block,Bool.and_eq_true]
    rintro ⟨a,b⟩ h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with he|he
    · exact he.symm ▸ a
    exact ih b he

private lemma valid_moment {n : ℕ} (hn : n ≤ 32) :
    (scaled n : ℝ) = (n+1:ℝ)*((d3 n:ℝ) + (d6 n:ℝ) - d4 n) := by
  have h := (Bool.and_eq_true_iff.mp (valid hn)).1
  have hh := congrArg Nat.cast (α := ℕ) (β := ℝ) (beq_iff_eq.mp h)
  push_cast at hh
  linarith only [hh]

private lemma valid_next {n : ℕ} (hn : n < 32) :
    d3 (n+1) = 3 * step d3 n ∧ d4 (n+1) = 4 * step d4 n ∧ d6 (n+1) = 6 * step d6 n := by
  have h := (Bool.and_eq_true_iff.mp (valid hn.le)).2
  simpa only [show (n == 32) = false from beq_eq_false_iff_ne.mpr hn.ne, Bool.false_or,
    Bool.and_eq_true,beq_iff_eq,and_assoc] using h

private lemma step_eq (d : ℕ → ℕ) (n : ℕ) :
    (step d n : ℝ) = ∑ j ∈ range (n+1), (n.choose j : ℝ) * scaled j * d (n-j) := by
  rw [step,total_eq,Nat.cast_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.choose_eq_factorial_div_factorial (Nat.le_of_lt_succ (mem_range.mp hj))]
  simp only [Nat.cast_mul]

private lemma same_step (u v : ℕ → ℝ) (r : ℕ) (d : ℕ → ℕ) (n : ℕ)
    (hv : v (n+1) = r * ∑ j ∈ range (n+1), (n.choose j : ℝ) * u j * v (n-j))
    (hd : d (n+1) = r * step d n) (hu : ∀ j ≤ n, u j = scaled j)
    (hg : ∀ j ≤ n, v j = d j) :
    v (n+1) = d (n+1) := by
  rw [hv,hd,Nat.cast_mul,step_eq]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [hu j (Nat.le_of_lt_succ (mem_range.mp hj)),hg (n-j) (Nat.sub_le ..)]

lemma certify (u : ℕ → ℝ) (D : ℝ → ℕ → ℝ) (h₀ : ∀ r, D r 0 = 1)
    (hD : ∀ r n, D r (n+1) = r * ∑ j ∈ range (n+1), (n.choose j : ℝ) * u j * D r (n-j))
    (hu : ∀ n, u n = (n+1:ℝ) * (D 3 n + D 6 n - D 4 n)) (n : ℕ) (hn : n ≤ 32) :
    u n = scaled n := by
  suffices ∀ n ≤ 32, u n = scaled n ∧
      D 3 n = d3 n ∧ D 4 n = d4 n ∧ D 6 n = d6 n from (this n hn).1
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    suffices D 3 k = d3 k ∧ D 4 k = d4 k ∧ D 6 k = d6 k by
      refine ⟨?_,this⟩
      rw [hu,valid_moment hk,this.1,this.2.1,this.2.2]
    cases k with
    | zero => simp only [h₀,d3,d4,d6,Nat.cast_one,and_self]
    | succ k =>
      have h (j : ℕ) (hj : j ≤ k) := ih j (by omega) (by omega)
      have hh := valid_next (Nat.lt_of_succ_le hk)
      have hg : ∀ j ≤ k, u j = scaled j := fun j hj => (h j hj).1
      exact ⟨same_step u (D 3) 3 d3 k (by push_cast; exact hD 3 k)
          hh.1 hg (fun j hj => (h j hj).2.1),
        same_step u (D 4) 4 d4 k (by push_cast; exact hD 4 k)
          hh.2.1 hg (fun j hj => (h j hj).2.2.1),
        same_step u (D 6) 6 d6 k (by push_cast; exact hD 6 k)
          hh.2.2 hg (fun j hj => (h j hj).2.2.2)⟩

def coeff (n : ℕ) : ℝ := (-1:ℝ)^n * magnitude n

private def unsigned (i j : ℕ) :=
  magnitude i * magnitude j * ((32).factorial / (i+j).factorial * scaled (i+j))

private lemma side_eq (a : ℕ) :
    (side a : ℝ) = ∑ i : Fin 17, ∑ j : Fin 17,
      if (i.val+j.val)%2 = a then (unsigned i j : ℝ) else 0 := by
  simp only [side,total_eq,Nat.cast_sum,beq_iff_eq,apply_ite Nat.cast,Nat.cast_zero]
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => (Fin.sum_univ_eq_sum_range
    (fun j => if (i.val+j)%2 = a then (unsigned i j:ℝ) else 0) 17).symm

private lemma entry_eq (v : ℕ → ℝ)
    (h : ∀ n ≤ 32, (n.factorial:ℝ)*v n = scaled n) (i j : ℕ) (hij : i+j ≤ 32) :
    ((32).factorial:ℝ) * (coeff i * coeff j * v (i+j)) =
      (if (i+j)%2 = 0 then (unsigned i j:ℝ) else 0) -
      (if (i+j)%2 = 1 then (unsigned i j:ℝ) else 0) := by
  have he : (unsigned i j : ℝ) =
      ((32).factorial:ℝ) * ((magnitude i:ℝ)*magnitude j*v (i+j)) := by
    simp only [unsigned,Nat.cast_mul,Nat.cast_div_charZero (Nat.factorial_dvd_factorial hij),
      ← h (i+j) hij]
    field_simp
  rw [he,coeff,coeff,mul_mul_mul_comm ((-1:ℝ)^i),← pow_add]
  rcases Nat.mod_two_eq_zero_or_one (i+j) with hv|hv
  · have h' := (Nat.even_iff.mpr hv).neg_one_pow (α := ℝ)
    simp [hv,h']
  · have h' := (Nat.odd_iff.mpr hv).neg_one_pow (α := ℝ)
    simp [hv,h']

lemma negative_hankel (v : ℕ → ℝ)
    (h : ∀ n ≤ 32, (n.factorial:ℝ)*v n = scaled n) :
    hankel v 17 (fun i => coeff i) < 0 := by
  have hl : (side 0:ℝ) < side 1 := by exact_mod_cast negative
  have he : ((32).factorial:ℝ) * hankel v 17 (fun i => coeff i) = (side 0:ℝ) - side 1 := by
    simp only [hankel,mul_sum,side_eq,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      entry_eq v h i j (by omega)
  exact neg_of_mul_neg_right (he.trans_lt (sub_neg.mpr hl)) (by positivity)

end
end MayerRatios.Jacobi.Witness
