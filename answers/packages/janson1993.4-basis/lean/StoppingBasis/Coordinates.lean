module

public import StoppingBasis.Pivot

@[expose] public section
open Finset Function Matrix
open scoped Classical
noncomputable section

namespace StoppingBasis


variable {K : Type} [Field K]

def recover (b : Family K) (y : Series K) (n : ℕ) : Row K :=
  invFun (diagonal b n) (y n - ∑ i : Fin n, b i.val (recover b y i.val) n)
termination_by n

/-- Successive solution in the row filtration. See `thm:basis`. -/
theorem basis {K : Type} [Field K] (b : Family K)
    (hb : ∀ i, pivot (diagonal b i)) : Bijective (assemble b) := by
  have h (n : ℕ) := pivotBijective (diagonal b n) (hb n)
  constructor
  · intro x y he
    funext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hh := congrFun he n
      unfold assemble at hh
      rw [sum_range_succ, sum_range_succ] at hh
      have eq : ∑ i ∈ range n, b i (x i) n = ∑ i ∈ range n, b i (y i) n := by
        apply sum_congr rfl
        intro i hi
        rw [ih i (mem_range.mp hi)]
      rw [eq] at hh
      exact (h n).1 (add_left_cancel hh)
  intro y
  refine ⟨recover b y, ?_⟩
  funext n
  unfold assemble
  rw [sum_range_succ]
  change _ + diagonal b n (recover b y n) = _
  rw [recover.eq_1 b y n, rightInverse_invFun (h n).2]
  rw [Fin.sum_univ_eq_sum_range (fun i => b i (recover b y i) n), add_sub_cancel]

/-- Binomial transform of the distinguished coordinates. See `thm:response`. -/
theorem response {K : Type} [Field K] (b : Family K) (φ : ℕ → Series K →ₗ[K] K)
    (ht : ∀ i j x, j < i → b i x j = 0) (hl : localTest φ) (hi : images φ b)
    (x : Series K) (n : ℕ) (hn : 0 < n) :
    φ n (assemble b x) = ∑ i ∈ range n, (n.choose (i+1) : K) * x (i+1) 0 := by
  let f : Series K := ∑ i ∈ range (n+1), b i (x i)
  have he : φ n (assemble b x) = φ n f := by
    apply hl
    intro j hj
    unfold f assemble
    rw [Finset.sum_apply]
    apply sum_subset (range_mono (by omega))
    intro a _ ha
    exact ht a j _ (by simp at ha; omega)
  rw [he]
  unfold f
  rw [map_sum]
  simp_rw [hi n _ _ hn]
  rw [sum_range_succ']
  simp

/-- Kernel coordinates in a complete triangular system. See `thm:nullspace`. -/
theorem nullspace {K : Type} [Field K] (b : Family K) (φ : ℕ → Series K →ₗ[K] K)
    (ht : ∀ i j x, j < i → b i x j = 0) (hl : localTest φ) (hi : images φ b)
    (f : Series K) (hb : ∀ i, pivot (diagonal b i)) :
    (∀ n, 0 < n → φ n f = 0) ↔
      ∃! x : Series K, assemble b x = f ∧ ∀ i, 0 < i → x i 0 = 0 := by
  have h := basis b hb
  constructor
  · intro hf
    obtain ⟨x,hx⟩ := h.2 f
    refine ⟨x, ⟨hx, ?_⟩, fun y hy => h.1 (hy.1.trans hx.symm)⟩
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hg
      have hs := hf i hg
      rw [← hx, response b φ ht hl hi x i hg] at hs
      obtain _|i := i
      · contradiction
      rw [sum_range_succ] at hs
      have he : ∑ j ∈ range i, ((i+1).choose (j+1) : K) * x (j+1) 0 = 0 := by
        apply sum_eq_zero
        intro j hj
        rw [ih _ (Nat.succ_lt_succ (mem_range.mp hj)) (by omega), mul_zero]
      simpa [he] using hs
  intro hf n hn
  obtain ⟨x,⟨hx,h0⟩,_⟩ := hf
  rw [← hx, response b φ ht hl hi x n hn]
  exact sum_eq_zero fun i _ => by rw [h0 (i+1) (by omega), mul_zero]

end StoppingBasis
