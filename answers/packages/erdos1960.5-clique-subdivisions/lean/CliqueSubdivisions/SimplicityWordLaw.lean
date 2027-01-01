module

public import CliqueSubdivisions.SimplicityComparison

@[expose] public section

namespace CliqueSubdivisions.Simplicity

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {s u m : ℕ}

def Eligible (w : Word s m) := Simple w ∧ ∀ i, 2 ≤ freq w i

def words (s m : ℕ) := univ.filter (Eligible (s := s) (m := m))

def wordCounts (w : Word s m) (i : ℕ) :=
  (univ.filter fun j => freq w j = i+4).card

lemma sum_extra (w : Word s m) (h : ∀ i, 2 ≤ freq w i) :
    2*m = 2*s + ∑ i, (freq w i - 2) := by
  have he : 2*s = ∑ _i : Fin s, 2 := by simp [mul_comm]
  rw [← sum_freq w, he, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => (Nat.add_sub_of_le (h i)).symm

private lemma list_unique {x y : ListX s u} {w : Word s m} (hx : Meets w x) (hy : Meets w y) :
    x = y := funext fun i => Fin.ext (Nat.add_right_cancel ((hx i).symm.trans (hy i)))

lemma list_of_word (hm : 2*m = 2*s+u) {w : Word s m} (h : ∀ i, 2 ≤ freq w i) :
    ∃ x : ListX s u, total x = u ∧ Meets w x := by
  have hsum : (∑ i, (freq w i - 2)) = u := Nat.add_left_cancel ((sum_extra w h).symm.trans hm)
  have hle (i : Fin s) : freq w i - 2 ≤ u :=
    (single_le_sum (f := fun i => freq w i - 2) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hsum
  refine ⟨fun i => ⟨freq w i - 2, (hle i).trans_lt (by omega)⟩,hsum,fun i => ?_⟩
  exact (Nat.sub_add_cancel (h i)).symm

private lemma hist_of_word {x : ListX s u} {w : Word s m} (h : Meets w x) :
    histogram x = wordCounts w := by
  funext i
  unfold histogram wordCounts
  apply congrArg card
  exact filter_congr fun j _ => by rw [h j]; omega

private lemma indicator_sum (hm : 2*m = 2*s+u) (w : Word s m) (y : ℕ → ℕ) :
    (∑ x : ListX s u, bit (histogram x = y ∧ total x = u ∧ Meets w x ∧ Simple w)) =
      if Eligible w then bit (wordCounts w = y) else 0 := by
  by_cases he : Eligible w
  · obtain ⟨x,hx,hw⟩ := list_of_word hm he.2
    rw [sum_eq_single x, ite_eq_left he, hist_of_word hw]
    · simp only [hx, hw, he.1, and_true]
    · intro z _ hz; exact bit_no fun h => hz (list_unique h.2.2.1 hw)
    · simp
  rw [ite_eq_right he]
  apply sum_eq_zero
  intro x _
  apply bit_no
  rintro ⟨_,_,h,h'⟩
  exact he ⟨h',fun i => by rw [h i]; omega⟩

lemma word_sum (hm : 2*m = 2*s+u) (y : ℕ → ℕ) :
    simplePart s m u y = ∑ w ∈ words s m, bit (wordCounts w = y) := by
  unfold words
  rw [sum_filter]
  simp_rw [← indicator_sum hm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases hx : histogram x = y
  · by_cases ht : total x = u
    · simp [number,hx,ht,simpleCount]
    simp [number,hx,ht,bit]
  simp [hx,bit]

lemma words_total (hm : 2*m = 2*s+u) :
    simpleTotal s m u = ((words s m).card : ℝ) := by
  have h : HasSum (fun y => ∑ w ∈ words s m, bit (wordCounts w = y)) ((words s m).card : ℝ) := by
    have hh := hasSum_sum (s := words s m) (fun w _ => hasSum_ite_eq' (wordCounts w) (1:ℝ))
    simpa only [sum_const, nsmul_eq_mul, mul_one,bit] using hh
  exact (simplePart_sum _ _ _).unique (h.congr_fun (word_sum hm))

lemma word_law (hm : 2*m = 2*s+u) (y : ℕ → ℕ) :
    simpleLaw s m u y = (∑ w ∈ words s m, bit (wordCounts w = y)) / (words s m).card := by
  rw [simpleLaw,word_sum hm,words_total hm]

end

end CliqueSubdivisions.Simplicity
