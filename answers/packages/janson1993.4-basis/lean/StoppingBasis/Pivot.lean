module

public import StoppingBasis.Laurent

@[expose] public section
open Finset Function Matrix
open scoped Classical
noncomputable section

namespace StoppingBasis


variable {K : Type} [Field K]

lemma single_smul (i : ℕ) (s : K) : Finsupp.single i s = s • mon i := by
  simp [mon, Finsupp.smul_single]

lemma pivot_first (d : Row K →ₗ[K] Row K) (ψ : Row K →ₗ[K] K)
    (h0 : ψ (d (mon 0)) = 1) (hh : ∀ r, ψ (d (mon (r+1))) = 0) (x : Row K) :
    ψ (d x) = x 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single i s =>
    rw [single_smul, map_smul, map_smul]
    obtain _|i := i
    · rw [h0]
      simp [mon]
    · rw [hh]
      simp [mon]

lemma pivot_coefficient (d : Row K →ₗ[K] Row K) (a b : ℕ → K)
    (hh : ∀ r, d (mon (r+1)) = a r • mon (r+1) + b r • mon r) (x : Row K) (r : ℕ) :
    d x (r+1) = x 0 * d (mon 0) (r+1) + x (r+1) * a r + x (r+2) * b (r+1) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, Finsupp.add_apply, hf, hg]
    ring
  | single i s =>
    rw [single_smul, map_smul]
    obtain _|i := i
    · simp [mon]
    rw [hh]
    by_cases hi : i = r
    · subst i
      simp [mon]
    by_cases hj : i = r+1
    · subst i
      simp [mon]
    simp [mon, hi, hj]

lemma pivot_kernel (d : Row K →ₗ[K] Row K) (hd : pivot d)
    (x : Row K) (hx : d x = 0) : x = 0 := by
  obtain ⟨a,b,ψ,ha,hb,_,h0,h1⟩ := hd
  have hh : x 0 = 0 := by rw [← pivot_first d ψ h0 h1 x, hx, map_zero]
  by_contra he
  have hn := Finsupp.support_nonempty_iff.mpr he
  let n := x.support.max' hn
  have hm : x n ≠ 0 := Finsupp.mem_support_iff.mp (max'_mem x.support hn)
  have hz : x (n+1) = 0 := by
    by_contra h
    have := le_max' x.support (n+1) (Finsupp.mem_support_iff.mpr h)
    exact Nat.not_succ_le_self n this
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by
    intro he
    rw [he, hh] at hm
    contradiction)
  rw [hr] at hm hz
  have hy := pivot_coefficient d a b hb x r
  rw [hx, hh, hz] at hy
  simp [hm, ha] at hy

lemma reduce_monomial (d : Row K →ₗ[K] Row K) (a b : ℕ → K)
    (ha : ∀ r, a r ≠ 0)
    (hh : ∀ r, d (mon (r+1)) = a r • mon (r+1) + b r • mon r) (r : ℕ) :
    ∃ (y : Row K) (c : K), d y + c • mon 0 = mon r ∧ y 0 = 0 := by
  induction r with
  | zero => exact ⟨0, 1, by simp, rfl⟩
  | succ r ih =>
    obtain ⟨y,c,hy,h0⟩ := ih
    refine ⟨(a r)⁻¹ • (mon (r+1) - b r • y), (a r)⁻¹ * (b r * (-c)), ?_, ?_⟩
    · rw [map_smul, map_sub, map_smul, hh, ← hy, smul_add, mul_smul, mul_smul,
        neg_smul, smul_neg, ← smul_add]
      rw [add_sub_assoc, add_comm (b r • d y), add_sub_cancel_right,
        ← sub_eq_add_neg, add_sub_cancel_right]
      rw [inv_smul_smul₀ (ha r)]
    · simp [h0, mon]

lemma reduce_row (d : Row K →ₗ[K] Row K) (a b : ℕ → K)
    (ha : ∀ r, a r ≠ 0)
    (hh : ∀ r, d (mon (r+1)) = a r • mon (r+1) + b r • mon r) (x : Row K) :
    ∃ (y : Row K) (c : K), d y + c • mon 0 = x ∧ y 0 = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, by simp, rfl⟩
  | single i s =>
    obtain ⟨y,c,hy,h0⟩ := reduce_monomial d a b ha hh i
    exact ⟨s • y, s*c, by rw [map_smul, mul_smul, ← smul_add, hy, single_smul], by simp [h0]⟩
  | add f g hf hg =>
    obtain ⟨y,c,hy,h0⟩ := hf
    obtain ⟨z,e,hz,h1⟩ := hg
    refine ⟨y+z, c+e, ?_, by simp [h0,h1]⟩
    rw [map_add, add_smul, add_add_add_comm, hy, hz]

/-- Adjacent leading pairs and one complementary column give a basis. See `lem:pivot`. -/
theorem pivotBijective {K : Type} [Field K] (d : Row K →ₗ[K] Row K) (hd : pivot d) :
    Bijective d := by
  constructor
  · intro x y h
    exact sub_eq_zero.mp (pivot_kernel d hd (x-y) (by rw [map_sub, h, sub_self]))
  intro x
  obtain ⟨a,b,ψ,ha,hb,hu,h0,h1⟩ := hd
  obtain ⟨y,c,hy,hz⟩ := reduce_row d a b ha hb (x - ψ x • d (mon 0))
  have hc := congrArg ψ hy
  rw [map_add, pivot_first d ψ h0 h1 y, hz, map_smul, map_sub, map_smul, h0] at hc
  have he : c = 0 := by simpa [hu] using hc
  refine ⟨y + ψ x • mon 0, ?_⟩
  rw [he, zero_smul, add_zero] at hy
  rw [map_add, map_smul, hy, sub_add_cancel]

end StoppingBasis
