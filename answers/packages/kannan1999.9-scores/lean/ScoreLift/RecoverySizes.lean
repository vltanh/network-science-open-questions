module

public import ScoreLift.RecoveryBits

@[expose] public section

namespace ScoreLift

open Finset Recovery
open scoped BigOperators Classical

noncomputable section

/-- Unary input length bounds the query volume, the answer lengths and the arithmetic sizes.
See `thm:batch-sizes`. -/
theorem batchSizes (k : ℕ) (hk : 3 ≤ k) (r c answers : List ℕ) :
    let t := unaryLength r + unaryLength c
    let U := 32 * (t+2)^4
    let N := t + U^(k+1)
    let P := chosen r c
    let B := batch k r c
    P.Nodup ∧ B.length = P.length ∧ P.length ≤ U ∧
      (B.map unaryLength).sum ≤ U*N^2 ∧
      (B.map (fun s => (queryCount s).size)).sum ≤ U*(N^2+1) ∧
      (∀ s ∈ B, s.length ≤ N ∧ (queryCount s).size ≤ s.length.choose 2 + 1) ∧
      P.prod.size ≤ U^2+1 ∧ (crtTerms k P answers).sum.size ≤ 4*U^2+1 ∧
      ∀ p ∈ P, p.Prime ∧ r.length+c.length+2 < p ∧ p ≤ primeLimit r.length c.length ∧
        p ≤ U ∧ (2^half (p^(k+1)) : ℕ).size ≤ N+1 ∧
        ((inverseBase k P.prod p)^(p-2)).size ≤ U^2+1 := by
  intro t U N P B
  have ht : r.length ≤ t := by simp only [t,unaryLength];omega
  have hs (p) (hp : p ∈ P) : 0 < p ∧ p ≤ U := by
    obtain ⟨prime,_,hle⟩ := chosen_info hp
    exact ⟨prime.pos,hle.trans (limit_bound r c)⟩
  have hn := chosen_nodup r c
  have hP : P.length ≤ U := length_bound hn hs
  have he : B.length = P.length := List.length_map _
  have hB := he.trans_le hP
  have hq (s) (h : s ∈ B) : s.length ≤ N ∧ Nonempty (Fiber s.get) :=
    query_length hk ht hs h
  refine ⟨hn,he,hP,?_,?_,fun s h => ⟨(hq s h).1,answer_bound _⟩,
    (Nat.size_le_size (product_bound hn hs)).trans (le_of_eq Nat.size_pow),
    sum_size k answers hn hs,?_⟩
  · refine le_trans (map_bound ?_) (Nat.mul_le_mul_right _ hB)
    intro s h
    exact (unary_bound (hq s h).2).trans (Nat.pow_le_pow_left (hq s h).1 _)
  · refine le_trans (map_bound ?_) (Nat.mul_le_mul_right _ hB)
    intro s h
    exact (answer_bound s).trans (Nat.add_le_add_right
      ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (hq s h).1 _)) _)
  intro p hp
  obtain ⟨prime,hlo,hhi⟩ := chosen_info hp
  have hpow : p^(k+1) ≤ U^(k+1) := Nat.pow_le_pow_left (hs p hp).2 _
  refine ⟨prime,hlo,hhi,(hs p hp).2,?_,base_size _ _ (hs p hp)⟩
  rw [Nat.size_pow]
  unfold half
  dsimp only [N]
  omega

end

end ScoreLift
