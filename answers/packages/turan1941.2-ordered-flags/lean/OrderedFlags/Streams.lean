module

public import OrderedFlags.Potential

@[expose] public section

namespace OrderedFlags

open Finset
open Module
open scoped Classical
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable [Fintype F] [Fintype V] [FiniteDimensional F V] {q D : ℕ}

def paths (S : Set (Flag F V)) (t : ℕ) : Finset (Fin t → Flag F V) :=
  univ.filter fun f => Consistent f ∧ ∀ i, Eligible S (f i)

omit [FiniteDimensional F V] in
private lemma paths_step (S : Set (Flag F V)) (t : ℕ) :
    #(paths S (t+1)) ≤ ∑ e ∈ univ.filter (Eligible S), #(paths (insert e S) t) := by
  have hh : Set.MapsTo (fun f : Fin (t+1) → Flag F V => f 0) (paths S (t+1))
      (univ.filter (Eligible S)) :=
    fun _ hf => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2.2 0⟩
  rw [card_eq_sum_card_fiberwise hh]
  apply sum_le_sum
  intro e _
  apply card_le_card_of_injOn (fun f : Fin (t+1) → Flag F V => fun i : Fin t => f i.succ)
  · intro f hf
    obtain ⟨h,rfl⟩ := mem_filter.mp hf
    obtain ⟨_,hc,ha⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_univ _,fun i j hij => hc i.succ j.succ (Nat.succ_lt_succ hij),?_⟩
    intro i p hp
    rcases hp with rfl|hp
    · exact hc _ _ (Fin.succ_pos _)
    · exact ha _ p hp
  intro f hf f' hf' h
  funext i
  refine Fin.cases ?_ ?_ i
  · exact (mem_filter.mp hf).2.trans (mem_filter.mp hf').2.symm
  · intro j; exact congrFun h j

lemma paths_bound {m : ℕ} (hq : Fintype.card F = q) (hD : finrank F V = D) (hd : 2 ≤ D)
    (hm : q ≤ 2 ^ m) (S : Set (Flag F V)) (t : ℕ) :
    #(paths S t) ≤ credit S q D m * branching q D ^ t := by
  induction t generalizing S with
  | zero =>
    rw [pow_zero,mul_one]
    exact le_trans (card_le_one.mpr fun _ _ _ _ => Subsingleton.elim _ _) credit_pos
  | succ t ih =>
    refine (paths_step S t).trans ((sum_le_sum (fun e _ => ih (insert e S))).trans ?_)
    rw [← sum_mul,pow_succ',← mul_assoc]
    exact Nat.mul_le_mul_right _ (step_credit hq hD hd hm)

theorem stream_bound {m t : ℕ}
    (hq : Fintype.card F = q) (hD : finrank F V = D) (hD2 : 2 ≤ D)
    (hm : q ≤ 2 ^ m) :
    Nat.card {f : Fin t → Flag F V // Consistent f} ≤
      (2 ^ D * q ^ D) ^ (8 * q * m * D) *
      (8 * 2 ^ D * (D + 1)^2 * q ^ D)^t := by
  have h := (paths_bound hq hD hD2 hm ∅ t).trans
    (Nat.mul_le_mul_right _ (initial_credit hq hD))
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simpa [paths,Eligible,branching] using h

end
end OrderedFlags
