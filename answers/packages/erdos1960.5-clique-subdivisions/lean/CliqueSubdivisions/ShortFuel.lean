module

public import CliqueSubdivisions.ShortAverage
public import CliqueSubdivisions.ShortAdvance

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Short

variable {Ω I V α : Type} [DecidableEq I] [DecidableEq V] [Fintype I]
  {H : Finset Ω} {R U : Finset I} {P : Ω → I → I} {f : I → V} {root : α → I}
  {L : V → Option α} {F : α → Finset I} {a : α} {i j : I}
variable {D A N K b T J c t k d h : ℕ} {lam τ ρ : ℝ}

/-- A layer can use at most M exposures. At most two of them have
at most two shallow slots remaining. -/
def fuel (T M d k h : ℕ) :=
  if d < T then (T-(d+1))*M + min M (k-h) else 0

lemma fuel_initial (T M : ℕ) : fuel T M 0 1 0 ≤ T*M := by
  unfold fuel
  split
  · have he : T = T - (0+1) + 1 := by omega
    calc
      _ ≤ (T-(0+1))*M + M := Nat.add_le_add_left (min_le_left _ _) _
      _ = T * M := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,he.symm]
  exact Nat.zero_le _

lemma fuel_roll (M k : ℕ) (hd : d < T) :
    fuel T M (d+1) k 0 ≤ fuel T M d k k := by
  unfold fuel
  rw [ite_eq_left hd,Nat.sub_self,min_eq_right (Nat.zero_le _),add_zero]
  split
  · have he : T-(d+1) = T-(d+1+1)+1 := by omega
    rw [he,Nat.succ_mul]
    exact Nat.add_le_add_left (min_le_left _ _) _
  exact Nat.zero_le _

def perk (k h : ℕ) := if k-h ≤ 2 then 1 else 0

lemma fuel_next (hd : d < T) (hh : h < k) (hk : k ≤ 4*b)
    {k' h' : ℕ} (he : k'+h < k+h') :
    fuel T (4*b) d k' h' + 1 ≤ fuel T (4*b) d k h ∧
    fuel T 2 d k' h' + perk k h ≤ fuel T 2 d k h := by
  unfold fuel perk
  simp only [ite_eq_left hd]
  split <;> omega

def reserve (C ρ : ℝ) (b c W X : ℕ) :=
  C + (c:ℝ)/b + W*(2*ρ/b) + X*ρ

lemma reserve_nonneg {C : ℝ} {W X : ℕ} (hC : 0 ≤ C) (hr : 0 ≤ ρ) :
    0 ≤ reserve C ρ b c W X := by unfold reserve; positivity

lemma reserve_more {C : ℝ} {W X W' X' : ℕ} (hr : 0 ≤ ρ)
    (hW : W' ≤ W) (hX : X' ≤ X) :
    reserve C ρ b c W' X' ≤ reserve C ρ b c W X := by
  unfold reserve
  gcongr

lemma reserve_toll {C : ℝ} {W X W' X' : ℕ} (hr : 0 ≤ ρ) (hW : W'+1 ≤ W)
    (hX : X'+perk k h ≤ X) :
    reserve C ρ b c W' X' + 2*ρ/b + ρ*perk k h ≤ reserve C ρ b c W X := by
  refine le_trans ?_ (reserve_more hr hW hX)
  unfold reserve
  push_cast
  exact le_of_eq (by ring)

omit [Fintype I] in
lemma reserve_pay {C : ℝ} {W X : ℕ} :
    reserve C ρ b (c + if j ∈ U then 0 else 1) W X ≤
      reserve C ρ b c W X + (if j ∈ U then 0 else 1/(b:ℝ)+perk k h) := by
  unfold reserve
  split
  · simp
  push_cast
  rw [add_div]
  linarith only [Nat.cast_nonneg (α := ℝ) (perk k h)]

variable [Fintype α] [DecidableEq α] {Y : Finset α} {F' : α → Finset I}

def Waiting (b c : ℕ) (root : α → I) (Y : Finset α) (F : α → Finset I) (a : α) :=
  if a ∈ Y then F a = {root a} else 4*b ≤ (F a).card + c

omit [Fintype I] [Fintype α] in
lemma waiting_next (h : Waiting b c root Y F a)
    (he : F' a = (F a).erase j) (hj : j ∉ Y.image root) (ha : Disjoint (F a) U) :
    Waiting b (c + if j ∈ U then 0 else 1) root Y F' a := by
  unfold Waiting at h ⊢
  split at h
  · rename_i hy
    rw [ite_eq_left hy,he,h,erase_eq_of_notMem]
    exact fun hm => hj (mem_image.mpr ⟨_,hy,(mem_singleton.mp hm).symm⟩)
  rename_i hy
  rw [ite_eq_right hy,he]
  by_cases hj' : j ∈ F a
  · rw [card_erase_of_mem hj',ite_eq_right (disjoint_left.mp ha hj')]
    omega
  rw [erase_eq_of_notMem hj']
  omega

omit [Fintype I] [Fintype α] [DecidableEq α] [DecidableEq V] [DecidableEq I] in
lemma Layer.roll (hl : Layer f root P H L F a d h) :
    Layer f root P H L F a (d+1) 0 := by
  obtain ⟨_,_,_,_,hu⟩ := hl
  exact ⟨F a,Subset.rfl,by omega,hu,fun ω hω i hi => (hu ω hω i hi).wait⟩

end Short
end CliqueSubdivisions
