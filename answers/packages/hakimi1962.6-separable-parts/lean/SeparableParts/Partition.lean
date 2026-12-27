module

public import SeparableParts.Tree

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts



/-- Two offsets per item. The first offset in each pair is a distinct power of
three times the common base. -/
def tags (B : ℕ) : List ℕ → Multiset ℕ :=
  List.rec 0 (fun x xs t => B*3^xs.length ::ₘ (B*3^xs.length+x) ::ₘ t)

theorem tags_cons (B x : ℕ) (xs : List ℕ) :
    tags B (x::xs) = B*3^xs.length ::ₘ (B*3^xs.length+x) ::ₘ tags B xs := rfl

def Shift (s : Multiset ℕ) (r t : ℕ) : Prop :=
  ∃ u v : Multiset ℕ, s = u+v ∧ r + u.sum = t + v.sum

def Split (s : Multiset ℕ) (r t : ℕ) : Prop :=
  ∃ u v : Multiset ℕ, s = u+v ∧ r + u.sum = t + v.sum ∧ u.card = v.card

variable {B x r t C A : ℕ} {s u v : Multiset ℕ} {xs : List ℕ}

theorem split_cons (he : x ::ₘ s = u+v) :
    (∃ w, u = x ::ₘ w ∧ s = w+v) ∨ (∃ w, v = x ::ₘ w ∧ s = u+w) := by
  have hm : x ∈ u+v := by rw [← he];simp
  rcases mem_add.mp hm with hu | hv
  · obtain ⟨w,rfl⟩ := exists_cons_of_mem hu
    rw [cons_add] at he
    exact .inl ⟨w,rfl,(cons_inj_right _).mp he⟩
  obtain ⟨w,rfl⟩ := exists_cons_of_mem hv
  rw [add_cons] at he
  exact .inr ⟨w,rfl,(cons_inj_right _).mp he⟩

theorem shift_cons :
    Shift (x ::ₘ s) r t ↔ Shift s (r+x) t ∨ Shift s r (t+x) := by
  constructor
  · rintro ⟨u,v,he,hs⟩
    rcases split_cons he with ⟨w,rfl,h⟩ | ⟨w,rfl,h⟩
    · exact .inl ⟨_,_,h,by simpa [add_assoc] using hs⟩
    · exact .inr ⟨_,_,h,by simpa [add_assoc] using hs⟩
  rintro (⟨u,v,rfl,h⟩ | ⟨u,v,rfl,h⟩)
  · exact ⟨x ::ₘ u,v,(cons_add ..).symm,by simpa [add_assoc] using h⟩
  · exact ⟨u,x ::ₘ v,(add_cons ..).symm,by simpa [add_assoc] using h⟩

theorem tag_sum (xs : List ℕ) :
    (tags B xs).sum+B = B*3^xs.length+xs.sum := by
  induction xs with
  | nil => simp [tags]
  | cons x xs ih =>
    simp only [tags_cons,sum_cons,List.length_cons,pow_succ,List.sum_cons]
    linarith

theorem tag_card (xs : List ℕ) : (tags B xs).card = 2*xs.length := by
  induction xs with
  | nil => simp [tags]
  | cons x xs ih =>
    simp only [tags_cons,card_cons,List.length_cons,ih]
    omega

theorem tags_nodup (hB : xs.sum < B) (hp : ∀ z ∈ xs, 0 < z) :
    (tags B xs).Nodup := by
  induction xs with
  | nil => simp [tags]
  | cons x xs ih =>
    rw [List.sum_cons] at hB
    simp only [List.forall_mem_cons] at hp
    have hs := tag_sum (B:=B) xs
    rw [tags_cons,nodup_cons,mem_cons,nodup_cons]
    refine ⟨?_,?_,ih (by omega) hp.2⟩
    · rintro (h | h)
      · omega
      have := le_sum_of_mem h
      omega
    intro h
    have := le_sum_of_mem h
    omega

theorem tags_back (hB : r+t+xs.sum < B) (h : Shift (tags B xs) r t) :
    Shift (xs : Multiset ℕ) r t := by
  induction xs generalizing r t with
  | nil => simpa [tags] using h
  | cons x xs ih =>
    rw [List.sum_cons] at hB
    rw [tags_cons,shift_cons,shift_cons,shift_cons] at h
    change Shift (x ::ₘ (xs : Multiset ℕ)) r t
    rw [shift_cons]
    have hs := tag_sum (B:=B) xs
    rcases h with (⟨u,v,he,hu⟩ | ⟨u,v,he,hu⟩) | (⟨u,v,he,hu⟩ | ⟨u,v,he,hu⟩)
    · rw [he,sum_add] at hs
      omega
    · exact .inr (ih (by omega) ⟨u,v,he,by omega⟩)
    · exact .inl (ih (by omega) ⟨u,v,he,by omega⟩)
    rw [he,sum_add] at hs
    omega

theorem tags_forward (h : Shift (xs : Multiset ℕ) r t) :
    Split (tags B xs) r t := by
  induction xs generalizing r t with
  | nil =>
    obtain ⟨u,v,he,hh⟩ := h
    have ht := congrArg Multiset.sum he
    simp at ht
    exact ⟨0,0,by simp [tags],by rw [sum_zero];omega,rfl⟩
  | cons x xs ih =>
    change Shift (x ::ₘ (xs : Multiset ℕ)) r t at h
    rw [shift_cons] at h
    let p := B*3^xs.length
    rw [tags_cons]
    rcases h with h | h
    · obtain ⟨u,v,he,hs,hc⟩ := ih h
      exact ⟨(p+x) ::ₘ u,p ::ₘ v,by rw [he,add_cons,cons_add],
        by simp only [sum_cons];omega,by simp [hc]⟩
    obtain ⟨u,v,he,hs,hc⟩ := ih h
    exact ⟨p ::ₘ u,(p+x) ::ₘ v,by rw [he,cons_add,add_cons],
      by simp only [sum_cons];omega,by simp [hc]⟩


def raiseBy (A C x : ℕ) : ℕ := A + C*x

theorem raise_sum (s : Multiset ℕ) (A C : ℕ) :
    (s.map (raiseBy A C)).sum = s.card * A + C*s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [map_cons,sum_cons,ih,card_cons,sum_cons]
    unfold raiseBy
    ring

theorem map_split {f : ℕ → ℕ} (he : s.map f = u+v) :
    ∃ a b, s = a+b ∧ u = a.map f ∧ v = b.map f := by
  induction s using Multiset.induction_on generalizing u v with
  | empty =>
    have := congrArg Multiset.card he.symm
    simp at this
    exact ⟨0,0,by simp,by simp [this],by simp [this]⟩
  | cons x s ih =>
    rw [map_cons] at he
    rcases split_cons he with ⟨w,rfl,h⟩ | ⟨w,rfl,h⟩
    · obtain ⟨a,b,rfl,rfl,rfl⟩ := ih h
      exact ⟨x ::ₘ a,b,(cons_add ..).symm,by simp,rfl⟩
    obtain ⟨a,b,rfl,rfl,rfl⟩ := ih h
    exact ⟨a,x ::ₘ b,(add_cons ..).symm,rfl,by simp⟩

theorem raise_back (hC : 0 < C) (hA : C*s.sum < A)
    (h : Balanced (s.map (raiseBy A C))) : Shift s 0 0 := by
  obtain ⟨a,b,he,hh⟩ := h
  obtain ⟨u,v,rfl,rfl,rfl⟩ := map_split he
  rw [sum_add,mul_add] at hA
  rw [raise_sum,raise_sum] at hh
  have hc : u.card = v.card := by
    rcases lt_trichotomy u.card v.card with h | h | h
    · have := Nat.mul_le_mul_right A (show u.card+1 ≤ v.card by omega)
      rw [add_mul,one_mul] at this
      omega
    · exact h
    have := Nat.mul_le_mul_right A (show v.card+1 ≤ u.card by omega)
    rw [add_mul,one_mul] at this
    omega
  rw [hc] at hh
  have hs := Nat.eq_of_mul_eq_mul_left hC (Nat.add_left_cancel hh)
  exact ⟨u,v,rfl,by simp [hs]⟩

theorem raise_forward (h : Split s 0 0) : Balanced (s.map (raiseBy A C)) := by
  obtain ⟨u,v,rfl,hs,hc⟩ := h
  simp only [zero_add] at hs
  exact ⟨_,_,map_add ..,by rw [raise_sum,raise_sum,hc,hs]⟩

theorem tags_balance (hB : xs.sum < B) (hC : 0 < C) (hA : C*(tags B xs).sum < A) :
    Balanced ((tags B xs).map (raiseBy A C)) ↔ Balanced (xs : Multiset ℕ) := by
  constructor
  · intro h
    have := tags_back (by simpa using hB) (raise_back hC hA h)
    simpa [Shift,Balanced] using this
  intro h
  exact raise_forward (tags_forward (by simpa [Shift,Balanced] using h))

end SeparableParts
