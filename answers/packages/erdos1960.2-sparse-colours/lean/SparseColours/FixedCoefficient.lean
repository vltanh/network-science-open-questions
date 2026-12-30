module

public import SparseColours.FixedBlocks
public import SparseColours.FixedKeys
public import SparseColours.FixedPartition
public import SparseColours.FixedResult

/-! Evaluate the leading coefficient by marking an unordered clique partition. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Fixed

variable {q u k : ℕ} [NeZero q]

private lemma exponent (hq : 3 ≤ q) (hu : 1 ≤ u) (h : q = 3 ∨ u = 1) :
    leastExcess q u = u * paletteExcess q := by
  rcases h with rfl|rfl
  · rw [core_law.three u hu,mul_comm]
    rfl
  · rw [core_law.proper q hq,one_mul]

private lemma valid_size (hq : 3 ≤ q) (hu : 1 ≤ u) (h : q = 3 ∨ u = 1) :
    u*(q+1) ≤ 2*leastExcess q u := by
  have he : q+1 ≤ 2*paletteExcess q := by
    rcases hq.eq_or_lt with hj|hj
    · subst q; decide
    have ht : q+1 ≤ paletteExcess q :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (Nat.mul_le_mul_left _ (by omega))
    omega
  rw [exponent hq hu h,mul_left_comm]
  exact Nat.mul_le_mul_left _ he

private lemma edge_total (hq : 3 ≤ q) (hu : 1 ≤ u) (h : q = 3 ∨ u = 1) :
    u*(q+1) + leastExcess q u = u*(q+1).choose 2 := by
  rw [VectorLaw.clique_size hq,exponent hq hu h,← Nat.mul_add]

private lemma pair_card {V : Type} [Fintype V] {F : Finset (Finset V)}
    (e : Finset V) (h : e ∈ blockEdges F) : e.card = 2 := by
  obtain ⟨S,_,hs⟩ := mem_biUnion.mp h
  exact (mem_powersetCard.mp hs).2

private lemma marked (hq : 3 ≤ q) (hu : 1 ≤ u) (h : q = 3 ∨ u = 1) (k : ℕ) :
    patterns q u (leastExcess q u) k =
      (blocks (Fin k) (q+1) u).card *
        (2^(k+leastExcess q u) * (k+leastExcess q u).factorial) := by
  let t := k + leastExcess q u
  let W (F : Finset (Finset (Fin k))) :=
    univ.filter fun ω : Fresh (Fin k) t => keys ω = blockEdges F
  let B := blocks (Fin k) (q+1) u
  have he : (univ.filter fun ω : Fresh (Fin k) t => witness q u k (edgeBag ω)) =
      B.biUnion W := by
    ext ω
    simp only [mem_filter,mem_univ,true_and,mem_biUnion,W,B]
    exact witness_blocks q hq u hu h k ω
  have hd : (↑B : Set _).PairwiseDisjoint W := by
    intro F hf G hg hfg
    refine disjoint_left.mpr fun ω hw hx => ?_
    exact hfg (unique_blocks hf hg (by omega)
      ((mem_filter.mp hw).2.symm.trans (mem_filter.mp hx).2))
  have hw (F : Finset (Finset (Fin k))) (hf : F ∈ B) : (W F).card = 2^t * t.factorial := by
    have hk : k = u*(q+1) := by simpa using blocks_size hf
    refine keys_count k t (blockEdges F) ?_ ?_
    · exact pair_card
    rw [block_edges_size hf]
    exact (edge_total hq hu h).symm.trans (congrArg (· + leastExcess q u) hk.symm)
  rw [patterns,he,card_biUnion hd,sum_congr rfl hw,sum_const,smul_eq_mul]

private lemma pattern_total (hq : 3 ≤ q) (hu : 1 ≤ u) (h : q = 3 ∨ u = 1) :
    let k := u*(q+1)
    let t := u*(q+1).choose 2
    patterns q u (leastExcess q u) k * ((q+1).factorial^u * u.factorial) =
      k.factorial * (2^t * t.factorial) := by
  dsimp only
  have he := blocks_count (Fin (u*(q+1))) (q+1) u (by omega) (Fintype.card_fin _)
  rw [Fintype.card_fin] at he
  rw [marked hq hu h,edge_total hq hu h,mul_right_comm,he]

theorem clique_coefficient : CliqueCoefficient := by
  intro q _ hq u hu h d
  let k := u*(q+1)
  rw [coefficient,sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_of_le (valid_size hq hu h)))]
  · dsimp only [k]
    rw [edge_total hq hu h,div_pow,div_div,← pow_mul, Nat.mul_comm ((q+1).choose 2) u]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    have he : (patterns q u (leastExcess q u) (u*(q+1)):ℝ) *
        (((q+1).factorial:ℝ)^u * u.factorial) =
        (k.factorial:ℝ) * (2^(u*(q+1).choose 2) * (u*(q+1).choose 2).factorial) := by
      exact_mod_cast pattern_total hq hu h
    rw [mul_pow]
    unfold k at he
    rw [mul_right_comm,he]
    ring
  · intro i _ hi
    have hz : (blocks (Fin i) (q+1) u).card = 0 := by
      by_contra! hn
      obtain ⟨F,hF⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
      exact hi (by simpa [k] using blocks_size hF)
    rw [marked hq hu h,hz]
    simp

end SparseColours.Fixed
