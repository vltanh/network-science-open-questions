module

public import BalancedNets.Allocation
public import BalancedNets.Bound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! When only a single target is outside the seed set, the avoidance probability
has a closed form. This case attains the quantitative bound. -/

public section

namespace BalancedNets

open Finset Function

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma exterior_miss (z : V) (g : Net V) (t : ℕ) (ht : 0 < t) :
    miss {z}ᶜ {z} t g = bit (∀ x, g x ⊆ if x = z then univ else {z}ᶜ) := by
  classical
  have he : ¬ Hit g {z}ᶜ {z} t ↔ ∀ x, g x ⊆ if x = z then univ else {z}ᶜ := by
    constructor
    · intro hn x
      by_cases hx : x = z
      · simp [hx]
      rw [ite_eq_right hx]
      intro y hy
      rw [mem_compl, mem_singleton]
      rintro rfl
      exact hn ⟨x, by simp [hx], y, mem_singleton_self _,
        (Route.step hy (.stop _ 0)).later ht⟩
    · intro hg
      have h : ∀ {x y k}, Route g x y k → x ≠ z → y ≠ z := by
        intro x y k r
        induction r with
        | stop => exact id
        | @step x w y _ hw _ ih =>
          intro hx
          have h' := hg x hw
          rw [ite_eq_right hx, mem_compl, mem_singleton] at h'
          exact ih h'
      rintro ⟨x, hx, y, hy, r⟩
      exact h r (by simpa using hx) (mem_singleton.mp hy)
  rw [← he]
  by_cases hh : Hit g {z}ᶜ {z} t <;> simp [hh, miss]

variable (p : Draw V)

private lemma exterior_loss (z : V) (t : ℕ) (ht : 0 < t) (d : V → ℕ) :
    loss p {z}ᶜ {z} t d = cap p {z}ᶜ ^ ((∑ x, d x) - d z) := by
  unfold loss
  simp_rw [exterior_miss z _ t ht]
  rw [mass_boxes p d (fun x => if x = z then univ else {z}ᶜ),
    ← prod_erase_mul _ _ (mem_univ z)]
  simp only [ite_true, cap_univ, one_pow, mul_one]
  have he : (∑ x, d x) - d z = ∑ x ∈ univ.erase z, d x := by
    rw [← sum_erase_add _ d (mem_univ z)]
    omega
  rw [he, ← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun x hx => by simp [(mem_erase.mp hx).1]

lemma sum_assignment (f : V → ℝ) (z : V) :
    (Fintype.card V : ℝ) * (∑ σ : Equiv.Perm V, f (σ.symm z)) =
      (Fintype.card (Equiv.Perm V) : ℝ) * ∑ i, f i := by
  have h (x : V) : ∑ σ : Equiv.Perm V, f (σ.symm x) = ∑ σ : Equiv.Perm V, f (σ.symm z) := by
    apply Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap x z))
    intro σ
    apply congrArg f
    change σ.symm x = (Equiv.swap x z * σ).symm z
    apply (Equiv.swap x z * σ).injective
    simp
  calc
    _ = ∑ x, ∑ σ : Equiv.Perm V, f (σ.symm x) := by
      simp only [h, sum_const, card_univ, nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      simp only [Equiv.sum_comp, sum_const, card_univ, nsmul_eq_mul]

/-- Exact hit probability when only `z` lies outside the seed set. -/
theorem exterior_chance (z : V) (t : ℕ) (ht : 0 < t) (d : V → ℕ) :
    (Fintype.card V : ℝ) * (1 - chance p {z}ᶜ {z} t d) =
      ∑ i, cap p {z}ᶜ ^ ((∑ x, d x) - d i) := by
  let f := fun i => cap p {z}ᶜ ^ ((∑ x, d x) - d i)
  have h (σ : Equiv.Perm V) : loss p {z}ᶜ {z} t (assign σ d) = f (σ.symm z) := by
    rw [exterior_loss p z t ht]
    have he : ∑ x, assign σ d x = ∑ x, d x := σ.symm.sum_comp d
    rw [he]
    rfl
  have hP : 0 < (Fintype.card (Equiv.Perm V) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [chance, sub_sub_cancel, ← mul_div_assoc]
  simp_rw [h]
  rw [sum_assignment f z, mul_div_cancel_left₀ _ hP.ne']

/-- Sharpness of the transfer bound for every budget and positive horizon. -/
theorem transfer_exact (z : V) (t : ℕ) (ht : 0 < t) (d : V → ℕ)
    (i j : V) (hij : i ≠ j) (a b : ℕ) (hab : b ≤ a) :
    let q := cap p {z}ᶜ
    let m := ∑ x, put d i j 0 0 x
    (Fintype.card V : ℝ) * (chance p {z}ᶜ {z} t (put d i j a (b + 1)) -
        chance p {z}ᶜ {z} t (put d i j (a + 1) b)) =
      q ^ (m + b) * (1 - q) * (1 - q ^ (a - b)) := by
  intro q m
  let f (a b : ℕ) (x : V) := q ^ ((∑ y, put d i j a b y) - put d i j a b x)
  have hi (u v : ℕ) : f u v i = q ^ (m + v) := by
    unfold f
    rw [put_total d hij]
    congr 1
    have he : put d i j u v i = u := by simp [put, hij]
    unfold m
    omega
  have hj (u v : ℕ) : f u v j = q ^ (m + u) := by
    unfold f
    rw [put_total d hij]
    congr 1
    have he : put d i j u v j = v := by simp [put]
    unfold m
    omega
  have hsub : (∑ x, (f (a + 1) b x - f a (b + 1) x)) =
      ∑ x ∈ ({i, j} : Finset V), (f (a + 1) b x - f a (b + 1) x) := by
    symm
    apply sum_subset (subset_univ _)
    intro x _ hx
    simp only [mem_insert, mem_singleton, not_or] at hx
    unfold f
    rw [put_total d hij (a + 1) b, put_total d hij a (b + 1)]
    simp [put, hx.1, hx.2, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have h₁ := exterior_chance p z t ht (put d i j (a + 1) b)
  have h₂ := exterior_chance p z t ht (put d i j a (b + 1))
  change _ = ∑ x, f (a + 1) b x at h₁
  change _ = ∑ x, f a (b + 1) x at h₂
  have he : (Fintype.card V : ℝ) * (chance p {z}ᶜ {z} t (put d i j a (b + 1)) -
      chance p {z}ᶜ {z} t (put d i j (a + 1) b)) =
      ∑ x, (f (a + 1) b x - f a (b + 1) x) := by
    rw [sum_sub_distrib, ← h₁, ← h₂]
    ring
  rw [he, hsub, sum_insert (by simp [hij]), sum_singleton, hi, hi, hj, hj]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  simp only [Nat.add_sub_cancel_left, pow_add, pow_one]
  ring

end BalancedNets
