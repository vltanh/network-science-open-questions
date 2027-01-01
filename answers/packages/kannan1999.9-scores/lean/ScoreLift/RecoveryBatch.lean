module

public import ScoreLift.RecoveryLabels
public import ScoreLift.RecoveryCRT

@[expose] public section

namespace ScoreLift

open Finset Recovery
open scoped BigOperators Classical

noncomputable section

/-- The selected primes yield labelled queries with an equal split and an explicit residue.
See `thm:batch-data`. -/
theorem batchData (k : ℕ) (hk : 3 ≤ k) (r c : List ℕ)
    (hr : 0 < r.length) (hc : 0 < c.length) (hb : balanced r c = true) :
    let m := r.length
    let n := c.length
    let P := chosen r c
    m*n < P.length ∧ 2^(m*n) < P.prod ∧
      ∀ p ∈ P, let s := scoresAt k r c p
        s.length = m+p^(k+1) ∧ promised m s (2*(p:ℝ)^2) ∧
        queryCount s ≡ 2^half (p^(k+1)) * Nat.card (Tables r.get c.get) [MOD p] := by
  exact ⟨chosen_length hr hc hb,chosen_prod hr hc hb,fun _ hp => one_query hk hp⟩

/-- Exact answers on the listed queries determine the table count through a closed sum.
See `thm:batch-recovery`. -/
theorem batchRecovery (k : ℕ) (hk : 3 ≤ k) (r c : List ℕ) (oracle : List ℕ → ℕ)
    (ho : ∀ s ∈ batch k r c, oracle s = queryCount s) :
    decode k r c ((batch k r c).map oracle) = Nat.card (Tables r.get c.get) := by
  by_cases hb : balanced r c = true
  · rw [decode,ite_eq_left hb]
    split
    · rename_i he
      obtain ⟨hr,hc,_⟩ := allowed.mp hb
      simp only [Bool.or_eq_true,List.isEmpty_iff,← List.length_eq_zero_iff] at he
      exact (zero_input he hr hc).symm
    rename_i he
    simp only [Bool.or_eq_true,List.isEmpty_iff,← List.length_eq_zero_iff] at he
    obtain ⟨_,hbig,info⟩ := batchData k hk r c (by omega) (by omega) hb
    rw [batch,List.map_map]
    refine decode_residues k _ (chosen_nodup r c) ?_ ((table_bound _ _).trans_lt hbig) ?_
    · intro p hp
      obtain ⟨prime,hp',_⟩ := chosen_info hp
      exact ⟨prime,by omega⟩
    intro p hp
    rw [Function.comp_apply,ho _ (List.mem_map.mpr ⟨p,hp,rfl⟩)]
    exact (info p hp).2.2
  rw [decode,ite_eq_right hb]
  exact (invalid_zero hb).symm

end

end ScoreLift
