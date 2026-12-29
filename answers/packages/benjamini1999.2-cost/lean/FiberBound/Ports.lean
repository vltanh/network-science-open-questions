module

public import FiberBound.FlagDefs
public import FiberBound.Tree

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Incidence

variable {Q : Type}

@[simp] lemma card_chosen (J : Finset Q) (σ : Equiv.Perm Q) :
    (chosen J σ).card = J.card := card_map _

lemma mem_chosen (J : Finset Q) (σ : Equiv.Perm Q) (i : Q) :
    i ∈ chosen J σ ↔ σ.symm i ∈ J := mem_map_equiv

@[simp] lemma chosen_mul (J : Finset Q) (a σ : Equiv.Perm Q) (i : Q) :
    a i ∈ chosen J (a*σ) ↔ i ∈ chosen J σ := by
  rw [mem_chosen,mem_chosen]
  change σ.symm (a.symm (a i)) ∈ J ↔ _
  simp

lemma perm_pair {i j s t : Q} (h : i ≠ j) (h' : s ≠ t) :
    ∃ σ : Equiv.Perm Q, σ i = s ∧ σ j = t := by
  let τ : Equiv.Perm Q := Equiv.swap i s
  have hn : τ j ≠ s := by
    have hτ : τ i = s := by simp [τ]
    rw [← hτ]
    exact fun h' => h (τ.injective h').symm
  refine ⟨Equiv.swap (τ j) t * τ, ?_, by simp⟩
  rw [Equiv.Perm.mul_apply, show τ i = s by simp [τ]]
  exact Equiv.swap_apply_of_ne_of_ne hn.symm h'

lemma choose_pair (J : Finset Q) (hj : 1 < J.card) (i j : Q) :
    ∃ σ, i ∈ chosen J σ ∧ j ∈ chosen J σ := by
  obtain ⟨s,hs,t,ht,hst⟩ := one_lt_card.mp hj
  by_cases h : i = j
  · subst j
    exact ⟨Equiv.swap s i, by simp [mem_chosen,hs]⟩
  obtain ⟨σ,hσ,hτ⟩ := perm_pair hst h
  exact ⟨σ,by simp [mem_chosen,← hσ, ← hτ,hs,ht]⟩

def uses (J : Finset Q) (C : Finset (Equiv.Perm Q)) (i : Q) :=
  C.filter fun σ => i ∈ chosen J σ

@[simp] lemma mem_uses (J : Finset Q) (C : Finset (Equiv.Perm Q)) (i : Q) (σ : Equiv.Perm Q) :
    σ ∈ uses J C i ↔ σ ∈ C ∧ i ∈ chosen J σ := mem_filter

def count (J : Finset Q) (C : Finset (Equiv.Perm Q)) (i : Q) : ℝ :=
  (uses J C i).card

lemma count_nonneg (J : Finset Q) (C : Finset (Equiv.Perm Q)) (i : Q) :
    0 ≤ count J C i := by unfold count; positivity

lemma count_le (J : Finset Q) (C : Finset (Equiv.Perm Q)) (i : Q) :
    count J C i ≤ C.card := by
  unfold count uses
  exact_mod_cast card_filter_le _ _

lemma count_sum (J : Finset Q) (C : Finset (Equiv.Perm Q)) (i : Q) :
    count J C i = ∑ σ ∈ C, if i ∈ chosen J σ then (1:ℝ) else 0 := by
  rw [sum_boole]; rfl

variable [Fintype Q]

def width (J : Finset Q) : ℝ :=
  Fintype.card (Equiv.Perm Q) * (J.card:ℝ) / Fintype.card Q

lemma width_pos {J : Finset Q} (hj : 0 < J.card) : 0 < width J := by
  have hq : 0 < Fintype.card Q := hj.trans_le (card_le_univ _)
  have hp : 0 < Fintype.card (Equiv.Perm Q) := Fintype.card_pos
  unfold width
  positivity

lemma sum_count (J : Finset Q) (C : Finset (Equiv.Perm Q)) :
    ∑ i : Q, count J C i = C.card * (J.card:ℝ) := by
  simp_rw [count_sum]
  rw [sum_comm]
  simp

lemma count_const (J : Finset Q) (i j : Q) :
    count J univ i = count J univ j := by
  let a : Equiv.Perm Q := Equiv.swap i j
  rw [count_sum,count_sum, ← Equiv.sum_comp (Equiv.mulLeft a)
    (fun σ => if j ∈ chosen J σ then (1:ℝ) else 0)]
  refine sum_congr rfl fun σ _ => ?_
  have he : a i = j := by simp [a]
  simp only [← he,Equiv.coe_mulLeft,chosen_mul]

@[simp] lemma count_all (J : Finset Q) (i : Q) :
    count J univ i = width J := by
  let : Nonempty Q := ⟨i⟩
  have h := sum_count J univ
  rw [sum_congr (g := fun _ => count J univ i) rfl (fun j _ => count_const J j i),
    sum_const,nsmul_eq_mul,card_univ,card_univ,mul_comm] at h
  exact (eq_div_iff (by exact_mod_cast (Fintype.card_pos (α := Q)).ne')).mpr h

lemma count_width (J : Finset Q) (C : Finset (Equiv.Perm Q)) (i : Q) :
    count J C i ≤ width J := by
  rw [← count_all J i,count,count]
  exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ C))

lemma pair_sum (J : Finset Q) (i j : Q) :
    count J (uses J univ i) j =
      ∑ σ : Equiv.Perm Q, if i ∈ chosen J σ ∧ j ∈ chosen J σ then (1:ℝ) else 0 := by
  rw [count_sum,uses,sum_filter]
  simp only [ite_and]

lemma pair_const (J : Finset Q) (i j k : Q) (h : i ≠ j) (h' : i ≠ k) :
    count J (uses J univ i) j = count J (uses J univ i) k := by
  let a : Equiv.Perm Q := Equiv.swap j k
  rw [pair_sum,pair_sum, ← Equiv.sum_comp (Equiv.mulLeft a)
    (fun σ => if i ∈ chosen J σ ∧ k ∈ chosen J σ then (1:ℝ) else 0)]
  refine sum_congr rfl fun σ _ => ?_
  have hi : i ∈ chosen J (a*σ) ↔ i ∈ chosen J σ := by
    have hc := chosen_mul J a σ i
    rwa [show a i = i from Equiv.swap_apply_of_ne_of_ne h h'] at hc
  have hk : a j = k := by simp [a]
  simp only [← hk,Equiv.coe_mulLeft,hi,chosen_mul]

@[simp] lemma pair_diag (J : Finset Q) (i : Q) :
    count J (uses J univ i) i = width J := by
  rw [pair_sum]
  simp only [and_self, ← count_sum]
  exact count_all _ _

def pairWidth (J : Finset Q) : ℝ :=
  width J * (J.card-1:ℝ) / (Fintype.card Q-1:ℝ)

lemma pair_count (J : Finset Q) (i j : Q) (h : i ≠ j) :
    count J (uses J univ i) j = pairWidth J := by
  have hq : 1 < (Fintype.card Q:ℝ) := by
    exact_mod_cast (one_lt_card.mpr ⟨i,mem_univ _,j,mem_univ _,h⟩ :
      1 < (univ : Finset Q).card)
  have hs := sum_count J (uses J univ i)
  rw [← add_sum_erase _ _ (mem_univ i),pair_diag,sum_congr
    (g := fun _ => count J (uses J univ i) j) rfl
    (fun k hk => pair_const J i k j (mem_erase.mp hk).1.symm h),
    sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,
    Nat.cast_sub (by exact_mod_cast hq.le),Nat.cast_one] at hs
  rw [pairWidth, eq_div_iff (by linarith)]
  have hi : ((uses J univ i).card:ℝ) = width J := count_all _ _
  rw [hi] at hs
  nlinarith

end Incidence

end FiberBound
