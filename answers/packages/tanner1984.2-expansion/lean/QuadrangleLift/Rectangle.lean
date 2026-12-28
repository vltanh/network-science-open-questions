module

public import QuadrangleLift.Permutation

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace QuadrangleLift

variable {d h : ℕ}

private def slice (S : Finset (Port d h)) (i : Fin d) : Finset (Fin h) :=
  univ.filter fun x => (i, x) ∈ S

private lemma slices (S : Finset (Port d h)) : ∑ i, (slice S i).card = S.card := by
  have aux : (univ.filter (fun x : Port d h => x ∈ S)) = S := by ext; simp
  calc
    _ = ∑ p : Port d h, if p ∈ S then 1 else 0 := by
      rw [Fintype.sum_prod_type]
      simp only [slice, card_filter]
    _ = _ := by rw [← card_filter, aux]

private lemma blocks (S Y : Finset (Port d h)) :
    trapped S Y = Fintype.piFinset (fun ij : Fin d × Fin d =>
        allowed (slice S ij.1) (slice Y ij.2)) := by
  ext P
  simp only [trapped, mem_filter, mem_univ, true_and, Fintype.mem_piFinset,
    allowed, slice]
  constructor
  · intro ht ij x hx
    exact ht (mem_filter.mpr ⟨mem_univ _, (ij.1, x), hx, rfl⟩)
  · intro ha y hy
    obtain ⟨_, x, hx, he⟩ := mem_filter.mp hy
    have hmem := ha (x.1, y.1) x.2 hx
    change (y.1, P (x.1, y.1) x.2) ∈ Y at hmem
    rw [show P (x.1, y.1) x.2 = y.2 from he] at hmem
    exact hmem

private lemma balance (hd : 0 < d) (Y : Finset (Port d h)) :
    (∏ j, ((slice Y j).card : ℝ) / h) ≤ ((Y.card : ℝ) / (d * h)) ^ d := by
  let z (j : Fin d) := ((slice Y j).card : ℝ) / h
  have hz (j : Fin d) : 0 ≤ z j := by unfold z; positivity
  have hsum : (∑ j, z j) = (Y.card : ℝ) / h := by
    unfold z
    rw [← sum_div, ← Nat.cast_sum, slices]
  have hg := Real.geom_mean_le_arith_mean univ (fun _ : Fin d => 1) z (by simp)
    (by simpa using hd) (fun j _ => hz j)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul,
    Real.rpow_one, hsum, div_div, mul_comm (h : ℝ) d] at hg
  have hp : 0 ≤ ∏ j, z j := prod_nonneg (fun j _ => hz j)
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hp _) hg d
  rw [Real.rpow_inv_natCast_pow hp hd.ne'] at hpow
  exact hpow

/-- A prescribed set of outputs traps the images of a given input set. See `lem:rectangle`. -/
theorem rectangle (d h : ℕ) (hd : 0 < d) (hh : 0 < h) (S Y : Finset (Port d h)) :
    ((trapped S Y).card : ℝ) ≤ (Fintype.card (Mix d h) : ℝ) *
      ((Y.card : ℝ) / (d * h)) ^ (d * S.card) := by
  let p (j : Fin d) := ((slice Y j).card : ℝ) / h
  let N : ℝ := Fintype.card (Equiv.Perm (Fin h))
  have hp : 0 ≤ ∏ j, p j := prod_nonneg fun j _ => by unfold p; positivity
  rw [blocks, Fintype.card_piFinset, Nat.cast_prod]
  calc
    _ ≤ ∏ ij : Fin d × Fin d, N * (p ij.2) ^ (slice S ij.1).card :=
      prod_le_prod₀ (by intros; positivity) (fun _ _ => permutation h hh _ _)
    _ = (Fintype.card (Mix d h) : ℝ) * (∏ j, p j) ^ S.card := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.prod_prod_type]
      simp only [prod_pow, prod_pow_eq_pow_sum, slices, Mix, Fintype.card_fun,
        Nat.cast_pow, N]
    _ ≤ _ := by
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (balance hd Y) _) (by positivity)

end QuadrangleLift
