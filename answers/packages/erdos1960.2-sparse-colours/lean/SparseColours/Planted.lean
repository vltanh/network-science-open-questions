module

public import SparseColours.Interior
public import SparseColours.ChromaticDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V] {n m k l : ℕ}
abbrev Pattern (V : Type) := Finset (Finset V)
abbrev Word (V : Type) := Multiset (Finset V)

variable {S T U : Pattern V} {z : Word V}

def validEdges (S : Pattern V) := ∀ a ∈ S, ∃ e : Pair V, a = key e

def copyWeight (S : Pattern V) (z : Word V) : ℝ := ∏ a ∈ S, (z.count a:ℝ)

def edgeMean (V : Type) [Fintype V] (m k : ℕ) : ℝ :=
  m.descFactorial k * ((lengthAll V:ℝ)⁻¹)^k

def testMean (m : ℕ) (F : Word V → ℝ) :=
  draws (fun x : Graph V => F (x.map key)) m 0

lemma match_mean (e : Pair V) :
    avg (fun b : Pair V => if key b = key e then (1:ℝ) else 0) = (lengthAll V:ℝ)⁻¹ := by
  have h (b : Pair V) : (if key b = key e then (1:ℝ) else 0) =
      (if b = e then 1 else 0) + (if b = flipPair e then 1 else 0) := by
    simp only [same_key]
    have := flip_ne e
    split_ifs <;> norm_num
    all_goals grind
  simp only [avg,h,sum_add_distrib,pair_twice,Nat.cast_mul,Nat.cast_ofNat,
    sum_ite_eq',mem_univ,ite_true]
  rw [mul_inv_rev]
  ring

lemma match_mark (a : Finset V) (x : Graph V) :
    mark (fun _ b => if key b = a then (1:ℝ) else 0) x = ((x.map key).count a:ℝ) := by
  induction x using Multiset.induction_on with
  | empty => simp
  | cons b x ih =>
    rw [mark_cons,Multiset.map_cons,Multiset.count_cons,Nat.cast_add,ih,add_comm]
    simp [eq_comm]

lemma match_test (e : Pair V) (F : Word V → ℝ) (m : ℕ) :
    testMean (m+1) (fun z => (z.count (key e):ℝ) * F z) =
      (m+1:ℝ)*(lengthAll V:ℝ)⁻¹ * testMean m (fun z => F (key e ::ₘ z)) := by
  let R := fun (x : Graph V) b => (if key b = key e then (1:ℝ) else 0) * F (key e ::ₘ x.map key)
  have h (x : Graph V) : ((x.map key).count (key e):ℝ) * F (x.map key) = mark R x := by
    rw [← match_mark,mul_comm,← mark_mul]
    apply mark_congr
    rintro y b rfl
    unfold R
    rw [Multiset.map_cons,mul_comm]
    split <;> simp_all only [zero_mul,one_mul]
  unfold testMean
  simp only [h,draws_mark,R,avg_mul,match_mean,draws_mul]
  ring

omit [Fintype V] in
lemma copies_extra {a : Finset V} (ha : a ∉ S) (z : Word V) :
    copyWeight S (a ::ₘ z) = copyWeight S z := by
  exact prod_congr rfl fun b hb => by rw [Multiset.count_cons_of_ne (ne_of_mem_of_not_mem hb ha)]

lemma plant (hv : validEdges S) (F : Word V → ℝ) (hm : S.card ≤ m) :
    testMean m (fun z => copyWeight S z * F z) =
      edgeMean V m S.card * testMean (m-S.card) (fun z => F (S.val+z)) := by
  induction S using Finset.induction_on generalizing m F with
  | empty => simp [copyWeight,edgeMean]
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha] at hm ⊢
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨e,rfl⟩ := hv a (mem_insert_self _ _)
      have hh (z : Word V) : copyWeight (insert (key e) S) z * F z =
          (z.count (key e):ℝ) * (copyWeight S z * F z) := by
        rw [copyWeight,prod_insert ha,mul_assoc]; rfl
      simp only [hh,match_test,copies_extra ha]
      rw [ih (fun b hb => hv b (mem_insert_of_mem hb)) (fun z => F (key e ::ₘ z)) (by omega)]
      rw [edgeMean,edgeMean,Nat.succ_descFactorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ,
        Nat.succ_sub_succ,insert_val,Multiset.ndinsert_of_notMem (by simpa)]
      simp only [Multiset.cons_add]
      ring

end SparseColours.Occ
