module

public import SparseColours.SurplusGraph

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Surplus

open Occ

variable {V : Type} [Fintype V] {x : Graph V} {S A B : Finset V} {u v w : V}

variable {q : ℕ}

def assign (c : V → Fin q) (v : V) (j : Fin q) : V → Fin q :=
  fun w => if v = w then j else c w

lemma assign_hit (c : V → Fin q) {e : Pair V} (hi : incident v e = true) :
    (∑ j : Fin q, if assign c v j e.val.1 = assign c v j e.val.2 then 1 else 0) = (1:ℕ) := by
  rcases (incident_iff _ _).mp hi with rfl|rfl
  · simp [assign,ends e]
  · simp [assign,(ends e).symm]

lemma assign_miss (c : V → Fin q) {e : Pair V} (hi : incident v e ≠ true) :
    (∑ j : Fin q, if assign c v j e.val.1 = assign c v j e.val.2 then 1 else 0) =
      q * (if c e.val.1 = c e.val.2 then 1 else 0) := by
  have h₁ : v ≠ e.val.1 := fun h => hi ((incident_iff _ _).mpr (.inl h))
  have h₂ : v ≠ e.val.2 := fun h => hi ((incident_iff _ _).mpr (.inr h))
  simp [assign,h₁,h₂]

lemma assign_total (x : Graph V) (c : V → Fin q) (v : V) :
    ∑ j : Fin q, cost q x (assign c v j) =
      q * cost q (dropAt x v) c + (star x v).card := by
  induction x using Multiset.induction_on with
  | empty => simp [dropAt,star,cost]
  | cons e x ih =>
    simp only [cost_cons,sum_add_distrib,ih]
    by_cases hi : incident v e = true
    · rw [assign_hit c hi]
      simp [dropAt,star,hi,add_comm,add_left_comm]
    rw [assign_miss c hi]
    simp [dropAt,star,hi,cost_cons,mul_add,add_assoc]

variable (q : ℕ) [NeZero q]

lemma zero_cost : opt q (0 : Graph V) = 0 := by
  have h := opt_le q (0 : Graph V) (fun _ => 0)
  simpa [cost] using h

lemma greedy (hs : Simple x) (hv : v ∈ S) :
    q * opt q (insideSet S x) + deg x S v % q ≤
    q * opt q (insideSet (S.erase v) x) + deg x S v := by
  obtain ⟨c,hc⟩ := exists_opt q (dropAt (insideSet S x) v)
  have h := sum_le_sum (s:=univ) (fun j _ => opt_le q (insideSet S x) (assign c v j))
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,assign_total,hc,← deg_star hs hv] at h
  have hq := NeZero.pos q
  rw [mul_comm q (opt q (insideSet S x)),← Nat.le_div_iff_mul_le hq,Nat.mul_add_div hq] at h
  have hh := Nat.mul_le_mul_left q h
  rw [Nat.mul_add] at hh
  rw [inside_erase]
  have := Nat.div_add_mod (deg x S v) q
  omega

lemma peel (hs : Simple x) (hv : v ∈ S) (hd : deg x S v < q) :
    opt q (insideSet S x) = opt q (insideSet (S.erase v) x) := by
  rw [inside_erase]
  exact peel_one q _ _ ((deg_star hs hv).symm.trans_lt hd)

end SparseColours.Surplus
