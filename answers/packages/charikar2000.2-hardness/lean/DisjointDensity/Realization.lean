module

public import DisjointDensity.Transference

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

variable {V : Type} [Fintype V]

private def integralWeight (A : Kernel V) (w : ℝ) :=
  ∀ i j, ∃ n : ℕ, (n:ℝ) = w * A i j

private theorem integral_compose {A B : Kernel V} {x y : ℝ}
    (ha : integralWeight A x) (hb : integralWeight B y) :
    integralWeight (compose A B) (x*y) := by
  intro i j
  choose f hf using ha i
  choose g hg using fun k => hb k j
  refine ⟨∑ k, f k * g k, ?_⟩
  unfold compose
  rw [Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [Nat.cast_mul, hf, hg]
  ring

private theorem assign_labels (K : Type) [Fintype K] {D : ℕ} (hDK : D ≤ Fintype.card K)
    (H : Kernel V) (h0 : ∀ i, H i i = 0) (hs : ∀ i j, H i j = H j i)
    (hd : ∀ i, ∑ j, H i j = (D:ℝ)) (hi : ∀ i j, ∃ n : ℕ, (n:ℝ) = H i j) :
    ∃ L : V → V → Finset K, regularLabels L D ∧ multiple L = H := by
  choose n hn using hi
  have hrow (i : V) : ∑ j, n i j = D := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_sum, ← hd i]
    exact sum_congr rfl fun j _ => hn i j
  let labels (k : ℕ) : Finset K :=
    if ht : k ≤ Fintype.card K then
      (exists_subset_card_eq (s := (univ : Finset K)) (n := k) (by simpa using ht)).choose
    else ∅
  have hcard (k : ℕ) (hk : k ≤ Fintype.card K) : #(labels k) = k := by
    dsimp only [labels]
    rw [dite_eq_left hk]
    exact (exists_subset_card_eq (s := (univ : Finset K)) (n := k) (by simpa using hk)).choose_spec.2
  have hc (i j : V) : #(labels (n i j)) = n i j := by
    apply hcard
    refine le_trans ?_ hDK
    rw [← hrow i]
    exact single_le_sum (f := n i) (fun _ _ => Nat.zero_le _) (mem_univ j)
  refine ⟨fun i j => labels (n i j), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    exact card_eq_zero.mp ((hc i i).trans (by
      exact_mod_cast ((hn i i).trans (h0 i))))
  · intro i j
    have he : n i j = n j i := by
      apply Nat.cast_injective (R := ℝ)
      rw [hn, hn, hs]
    exact congrArg labels he
  · intro i
    simp only [hc, hrow]
  · ext i j
    simp only [multiple, hc, hn]

private theorem sparse_labels (K : Type) [Fintype K]
    (A B E R : Kernel V) (h b : ℕ) (μ : ℝ)
    (hA : Stochastic A) (hB : Stochastic B) (hE : Stochastic E) (hR : Stochastic R)
    (hzero : ∀ i, threeStep A B i i = 0) (he : ∀ i, E i i = 0) (hr : ∀ i, R i i = 0)
    (ha : integralWeight A h) (hb' : integralWeight B 1)
    (hen : integralWeight E ((h:ℝ)^2)) (hr' : integralWeight R 1)
    (hb : (b:ℝ) = (h:ℝ)^2 * μ) (hq : 2*h^2+b ≤ Fintype.card K) :
    ∃ L : V → V → Finset K, regularLabels L (2*h^2+b) ∧
      multiple L = times ((h:ℝ)^2) (sparse A B E R μ) := by
  have hz := three_stochastic hA hB
  apply assign_labels K hq
  · intro i
    simp [times, sparse, hzero i, he i, hr i]
  · intro i j
    unfold times sparse
    rw [hz.2.1 i j, hE.2.1 i j, hR.2.1 i j]
  · intro i
    simp only [times, sparse, ← mul_sum, sum_add_distrib, hz.2.2, hE.2.2, hR.2.2]
    push_cast
    rw [hb]
    ring
  · intro i j
    obtain ⟨x,hx⟩ := integral_compose ha (integral_compose hb' ha) i j
    obtain ⟨y,hy⟩ := hen i j
    obtain ⟨z,hz⟩ := hr' i j
    refine ⟨x+y+b*z, ?_⟩
    push_cast
    rw [hx,hy,hb,hz]
    unfold times sparse threeStep
    ring


private theorem local_zero {I U : Type} [Fintype I] (v : I → U) (τ : Equiv.Perm I)
    (hl : ∀ i, v i ≠ v (τ i)) (A : Kernel (Bool × I))
    (hc : ∀ i j, v i.2 ≠ v j.2 → A i j = 0) (i : Bool × I) :
    threeStep A (sheets (shuffle τ)) i i = 0 := by
  apply sum_eq_zero
  intro j _
  by_cases hj : v i.2 = v j.2
  · apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro k _
    by_cases ht : τ j.2 = k.2
    · have hk : v k.2 ≠ v i.2 := by rw [← ht,hj]; exact (hl _).symm
      rw [hc k i hk, mul_zero]
    · simp [sheets, shuffle, ht]
  · rw [hc i j hj, zero_mul]

/-- Sparse transference from darts and local and global expanders. See `thm:graphGap`. -/
theorem graphGap (I U K : Type) [Fintype I] [Fintype U] [Field K] [Fintype K]
    (v : I → U) (τ : Equiv.Perm I) (γ : ℝ)
    (hi : Function.Involutive τ) (hl : ∀ i, v i ≠ v (τ i)) (hγ : MaxFraction v τ γ)
    (A E : Kernel (Bool × I)) (h b : ℕ) (μ δ : ℝ)
    (hA : Stochastic A) (hE : Stochastic E)
    (hc : ∀ i j, v i.2 ≠ v j.2 → A i j = 0) (he : ∀ i, E i i = 0)
    (ha : ∀ i j, ∃ n : ℕ, (n:ℝ) = h * A i j)
    (hen : ∀ i j, ∃ n : ℕ, (n:ℝ) = (h:ℝ)^2 * E i j)
    (hb : (b:ℝ) = (h:ℝ)^2 * μ) (hμ : coeff ≤ μ)
    (hδ : 0 ≤ δ) (hm : Near A (sheets (project v)) δ)
    (hm' : Near E (uniform _) δ) (hq : 2*h^2 + b ≤ Fintype.card K) :
    let D := 2*h^2 + b
    let W := massScale K ((h:ℝ)^2)
    let ε := liftError K D ((h:ℝ)^2) δ
    ∃ G : Arc ((Bool × I) × Fiber K), Simple G ∧ Regular G (D * Fintype.card K) ∧
      Sandwich G (W * (γ + 1/2 + μ) - ε) (W * (γ + 1/2 + μ) + ε) ∧
      SpectralBound G (W * (1 + μ) + ε) := by
  let B := sheets (shuffle τ)
  let R := shuffle (exchange I)
  have hB := sheets_stochastic (shuffle_stochastic _ hi)
  have hR := shuffle_stochastic (exchange I) (by rintro ⟨i,j⟩; simp [exchange])
  have hr (i : Bool × I) : R i i = 0 := by
    obtain ⟨i,j⟩ := i
    cases i <;> simp [R, shuffle, exchange]
  have hb' : integralWeight B 1 := by
    intro i j
    unfold B sheets shuffle
    split
    · split <;> simp
    · simp
  have hr' : integralWeight R 1 := by
    intro i j
    unfold R shuffle
    split <;> simp
  obtain ⟨L, hL,hw⟩ := sparse_labels K A B E R h b μ hA hB hE hR
    (local_zero v τ hl A hc) he hr ha hb' hen hr' hb hq
  have hc' := dartProfile _ _ _ _ _ hi hl hγ
  exact ⟨simpleLift L, transferGap _ _ A _ B E R L _ _ _ _ _ hA
    (sheets_stochastic (project_stochastic v)) hB hc' ((coefficient _).mpr hμ)
    (sq_nonneg _) hδ hm hm' hL hw⟩

end DisjointDensity
