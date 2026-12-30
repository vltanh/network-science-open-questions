module

public import SparseColours.FixedCountLabels
public import SparseColours.SlotOrder

/-! The expected number of witnesses of a given excess in a simple sample. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Fixed

open Occ Shift

section Sampling

variable {V : Type} [Fintype V] {m t : ℕ}

/-- At each step both orientations of every unused pair are available. -/
lemma fresh_size (n t : ℕ) :
    Fintype.card (Fresh (Fin n) t) = 2^t * (n.choose 2).descFactorial t := by
  suffices h : ∀ (V : Type) [Fintype V] (l : ℕ),
      Fintype.card (Fresh V l) = 2^l * (lengthAll V).descFactorial l by
    have h' := h (Fin n) t
    rw [lengthAll,Fintype.card_fin] at h'
    convert! h' using 2
  intro V _ l
  induction l with
  | zero => simp [fresh_empty]
  | succ l ih =>
    rw [fresh_step,ih,← Nat.mul_sub,Nat.descFactorial_succ,pow_succ]
    ring

private lemma prefix_initial (h : t ≤ m) (w : Fresh V m) :
    prefixBag w t = edgeBag (initial h w) := by
  unfold prefixBag edgeBag
  have he : (List.ofFn w.val).take t = List.ofFn (initial h w).val := by
    apply List.ext_getElem
    · simp [min_eq_left h]
    intro i hi hi'
    rw [List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
    rfl
  rw [he]

/-- Positions in a prescribed set have the same multiset law as an initial segment. -/
lemma sample_average (g : Graph V → ℝ) (hm : m ≤ lengthAll V) {I : Finset (Fin m)}
    (hI : I.card = t) :
    avg (fun w : Fresh V m => g (I.val.map w.val)) =
      avg (fun w : Fresh V t => g (edgeBag w)) := by
  have ht : t ≤ m := hI.symm.le.trans ((card_le_univ I).trans_eq (Fintype.card_fin m))
  obtain ⟨π,hπ⟩ := labels_on ht hI
  have hs : (univ.filter fun i => (π.symm i).val < t) = I := by
    ext i
    rw [← hπ,mem_map,mem_filter,iff_true_intro (mem_univ i),true_and]
    constructor
    · intro hi
      exact ⟨⟨(π.symm i).val,hi⟩,mem_univ _,π.apply_symm_apply i⟩
    · rintro ⟨j,_,rfl⟩
      change (π.symm (π (Fin.castLE ht j))).val < t
      rw [π.symm_apply_apply]
      exact j.isLt
  let F := fun w : Fresh V m => g (prefixBag w t)
  calc
    _ = avg (fun w => F (move π.symm w)) := by
      refine congrArg avg (funext fun w => ?_)
      unfold F
      rw [moved_prefix,hs]
      rfl
    _ = avg F := (avg_equiv F (move π.symm)).symm
    _ = _ := by
      unfold F
      simp only [prefix_initial ht]
      exact avg_initial ht hm (fun w => g (edgeBag w))

/-- If the requested set has more positions than the sample, the sum is empty
and the binomial coefficient vanishes. -/
private lemma sum_positions (g : Graph V → ℝ) (t : ℕ) (hm : m ≤ lengthAll V) :
    avg (fun w : Fresh V m => ∑ I ∈ univ.powersetCard t, g (I.val.map w.val)) =
      (m.choose t:ℝ) * avg (fun w : Fresh V t => g (edgeBag w)) := by
  rw [avg_sum]
  refine (sum_congr rfl (fun _ hI => sample_average g hm (mem_powersetCard.mp hI).2)).trans ?_
  rw [sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul]

end Sampling

variable (q : ℕ) [NeZero q] (u : ℕ) {n m : ℕ}

/-- Choosing the positions of each candidate and counting its possible label
sets gives the first moment before any correction for overlaps. -/
theorem copies_mean (a : ℕ) (hn : 2*a ≤ n) (hm : m ≤ n.choose 2) :
    avg (fun ω : Fresh (Fin n) m => copies q u a ω) = firstMoment q u a n m := by
  unfold copies firstMoment
  rw [avg_sum]
  refine sum_congr rfl ?_
  intro k hk
  have hkn : k ≤ n := (Nat.le_of_lt_succ (mem_range.mp hk)).trans hn
  let g := fun x : Graph (Fin n) => if witness q u k x then (1:ℝ) else 0
  have h : avg (fun w : Fresh (Fin n) m =>
      ∑ I ∈ univ.powersetCard (k+a), g (I.val.map w.val)) =
      (m.choose (k+a):ℝ) * avg (fun w : Fresh (Fin n) (k+a) => g (edgeBag w)) := by
    convert! sum_positions g (k+a) (show m ≤ lengthAll (Fin n) by simpa [lengthAll]) using 3
  refine h.trans ?_
  unfold g
  rw [avg,sum_boole,count_words q u a k n hkn,fresh_size,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  ring

end SparseColours.Fixed
