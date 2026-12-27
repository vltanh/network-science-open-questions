module

public import SeparableParts.Safe

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts



/-- The most frequent value is two, the next four, and so on. -/
def multiples (i : ℕ) : List ℕ → Multiset ℕ
  | [] => 0
  | u :: h => replicate u (2*(i+1)) + multiples (i+1) h

variable {h : List ℕ} {s : Multiset ℕ} {a i n : ℕ}

theorem multiples_bounds (hz : a ∈ multiples i h) :
    2*(i+1) ≤ a ∧ a ≤ 2*(i+h.length) ∧ 2 ∣ a := by
  induction h generalizing i with
  | nil => simp [multiples] at hz
  | cons u h ih =>
    rw [multiples,mem_add,mem_replicate] at hz
    rw [List.length_cons]
    rcases hz with ⟨_,rfl⟩ | hz
    · omega
    have := ih hz
    omega

theorem Sorted.multiples (hs : Sorted h) (i : ℕ) :
    Frequencies h (SeparableParts.multiples i h) := by
  induction h generalizing i with
  | nil => exact .empty
  | cons u h ih =>
    refine .next (hs.1 u (by simp)) ?_ (ih hs.tail (i+1))
    intro he
    have := multiples_bounds he
    omega

theorem multiples_sum (i : ℕ) (h : List ℕ) :
    (multiples i h).sum = 2*(weight h+i*h.sum) := by
  induction h generalizing i with
  | nil => simp [multiples,weight]
  | cons u h ih =>
    rw [multiples,sum_add,ih,weight_cons,List.sum_cons]
    rw [show (replicate u (2*(i+1))).sum = u*(2*(i+1)) by simp]
    ring

def Unsafe (h : List ℕ) : Prop :=
  ∃ s m D, Frequencies h s ∧ Degrees s m D ∧ ¬Full s

theorem unsafe_even (hs : Sorted h) (hn : 5 ≤ h.sum) (hh : 2 ≤ h.length)
    (hl : h.sum + h.length ≤ weight h) (hu : weight h + 2 ≤ 2*h.sum) : Unsafe h := by
  let s := multiples 0 h
  have hf : Frequencies h s := hs.multiples 0
  have hc := hf.card
  have he : s.sum = 2*weight h := by simpa using multiples_sum 0 h
  have hs2 : ∀ z ∈ s, 2 ≤ z := fun _ hz => (multiples_bounds hz).1
  have hp : Positive s := fun z hz => by have := hs2 z hz;omega
  have hd : Divides 2 s := fun _ hz => (multiples_bounds hz).2.2
  have ht : ∀ z ∈ s, z ≤ weight h := fun _ hz => by
    have := (multiples_bounds hz).2.1
    omega
  obtain ⟨D,d⟩ := degrees_of_bound (by omega) hp he ht
  refine ⟨_,_,_,hf,d,?_⟩
  intro ha
  have hmax := (even_counts d.order hp hd he ht (by omega)).2
  have hmin := (least_connected d (by omega)).1
  have hh' : leastConnected s (weight h) D < weight h - s.card := by
    have := (multiples_bounds d.top).2.1
    rw [leastConnected,leaves_absent hs2,ite_eq_right (by omega)]
    omega
  have hforbid := ha _ (weight h - s.card) _ hmin hmax hh'.le (by omega)
  have := hforbid.no_even_excess hd
  omega

theorem Sorted.sum_length (hs : Sorted h) : h.length ≤ h.sum := by
  induction h with
  | nil => simp
  | cons u h ih =>
    rw [List.length_cons,List.sum_cons]
    have := ih hs.tail
    have := hs.1 u (by simp)
    omega

theorem Sorted.large_weight (hs : Sorted h) (hn : 3 ≤ h.length) :
    h.sum + h.length ≤ weight h := by
  rcases h with _ | ⟨a,h⟩
  · simp at hn
  rcases h with _ | ⟨b,h⟩
  · simp at hn
  simp only [List.length_cons] at hn
  have := hs.tail.sum_length
  have := hs.tail.tail.sum_length
  have := weight_sum h
  simp only [List.sum_cons,List.length_cons,weight_cons] at *
  omega


theorem unsafe_witness {l b u : ℕ} (hn : 2 ≤ h.sum) (hf : Frequencies h s)
    (hl : Parts l 1 s) (hu : Parts u 1 s) (ha : l ≤ b) (hb : b ≤ u)
    (hf' : ¬Parts b 1 s) : Unsafe h := by
  obtain ⟨m,hm⟩ := hl.even
  have ht : ∀ z ∈ s, z ≤ m := by
    intro z hz
    have := hl.hub z hz
    have := hl.rank
    omega
  obtain ⟨D,d⟩ := degrees_of_bound (by rwa [hf.card]) hl.positive hm ht
  exact ⟨_,_,_,hf,d,fun h => hf' (h _ _ _ hl hu ha hb)⟩

theorem one_two (ha : 2 ≤ a) (he : 2 ∣ a) :
    Parts 1 1 (2 ::ₘ replicate a 3) := by
  apply Block.single
  refine ⟨by simp;omega,by simp [Positive,mem_replicate],?_,
    by simp [mem_replicate],?_⟩
  · simp
    omega
  simp [mem_replicate]
  omega

theorem almost_profile {u : ℕ} (ha : 0 < a) (hu : u ≠ 3) :
    Frequencies [a,1] (u ::ₘ replicate a 3) := by
  have ht : Frequencies [1] (replicate 1 u+0) :=
    .next (by decide) (by simp) .empty
  have hc := Frequencies.next (x:=3) ha (by simp [Ne.symm hu]) ht
  rw [add_zero,show replicate 1 u = u ::ₘ 0 by simp,add_cons,add_zero] at hc
  exact hc

theorem unsafe_almost (ha : 4 ≤ a) : Unsafe [a,1] := by
  by_cases he : 2 ∣ a
  · have hl := one_two (by omega) he
    have hu := regular_tail (x:=2) (q:=3) (k:=a) (by omega) (by decide)
      (.inl rfl) (by omega)
    apply unsafe_witness (b:=2) (by simp;omega) (almost_profile (by omega) (by decide))
      hl hu (by decide) (by omega)
    intro hf
    have := (hf.two (by simp [mem_replicate])).1
    simp [mem_replicate] at this
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  have hl := Parts.leaf (x:=1) (by decide) (one_two (a:=k) (by omega) (by omega))
  have hu := Parts.leaf (x:=1) (by decide) (regular_tail (x:=2) (q:=3) (k:=k)
    (by omega) (by decide) (.inl rfl) (by omega))
  rw [show 1+2=3 by decide,← replicate_succ] at hl hu
  apply unsafe_witness (b:=3) (by simp) (almost_profile (by omega) (by decide))
    hl hu (by decide) (by omega)
  intro hf
  exact (hf.three (by simp [mem_replicate])) (by simp [count_replicate])

theorem unsafe_cubic (hn : 6 ≤ n) (he : 2 ∣ n) : Unsafe [n] := by
  have hf : Frequencies [n] (replicate n 3) := by
    simpa using (Frequencies.next (x:=3) (u:=n) (by omega) (by simp) .empty)
  have hl : Parts 1 1 (replicate n 3) := by
    apply Block.single
    refine ⟨by simpa using (show 2 ≤ n by omega),by simp [Positive,mem_replicate],
      by simp;omega,by simp [mem_replicate],by simp [mem_replicate];omega⟩
  have hu := constant_connected (q:=3) (n:=n) (b:=3) (by decide) (by omega)
    (by decide) hn (by decide)
  apply unsafe_witness (b:=2) (by simp;omega) hf hl hu (by decide) (by decide)
  intro h
  have := (h.two (by simp [mem_replicate])).1
  simp [mem_replicate] at this

end SeparableParts
