module

public import SeparableParts.PairProfile

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


variable {s : Multiset ℕ} {x y p k b ℓ : ℕ}

theorem shared_block (hp : 2 ≤ p) (k : ℕ) : Block (p ::ₘ p ::ₘ replicate k 2) := by
  constructor <;> simp [Positive,mem_replicate] <;> omega

theorem unit_path (k : ℕ) : Parts (k+1) 1 (1 ::ₘ 1 ::ₘ replicate k 2) := by
  have h := scaled_forest (s:=1 ::ₘ 1 ::ₘ replicate k 2) (g:=1) (k:=k+1)
    (by decide) (by simp) (by simp;omega) (by simp [Positive,mem_replicate])
    (fun _ _ => one_dvd _) (by simp [mem_replicate];omega)
  simpa using h

theorem add_side_cycles (h : Parts b 1 (x ::ₘ y ::ₘ replicate k 2)) (i j : ℕ) :
    Parts (b+i+j) 1 ((x+2*i) ::ₘ (y+2*j) ::ₘ replicate (k+i+j) 2) := by
  have hx : Positive (replicate i 2) := by simp [Positive,mem_replicate]
  have hy : Positive (replicate j 2) := by simp [Positive,mem_replicate]
  have ht := h.star hx
  rw [cons_add, ← replicate_add,cons_swap] at ht
  have hu := ht.star hy
  rw [cons_add,← replicate_add,cons_swap] at hu
  simpa [mul_comm] using hu

theorem add_long_cycle (h : Parts b 1 (x ::ₘ y ::ₘ replicate k 2)) (t : ℕ) :
    Parts (b+1) 1 ((x+2) ::ₘ y ::ₘ replicate (k+t+1) 2) := by
  have ht := all_twos (n:=t+1+1) (by omega)
  rw [replicate_succ] at ht
  have hu := Parts.attach ht h
  rw [add_cons, ← replicate_add, add_comm 2 x, show t+1+k = k+t+1 by omega] at hu
  exact hu

theorem profile_parts (hx : 2 ≤ x) (hy : 2 ≤ y) (h : Profile x y b) (hk : b ≤ k+1) :
    Parts b 1 (x ::ₘ y ::ₘ replicate k 2) := by
  rcases h with ⟨p,i,j,hp,rfl,rfl,rfl⟩ | ⟨i,j,rfl,rfl,hij⟩
  · have ht := add_side_cycles (shared_block hp (k-(i+j))).single i j
    rwa [show 1+i+j = i+j+1 by omega,show k-(i+j)+i+j = k by omega] at ht
  have ht := add_long_cycle (unit_path (b-(i+j+1))) (k+1-b)
  have hu := add_side_cycles ht (i-1) j
  rw [show b-(i+j+1)+1+1+(i-1)+j=b by omega,
    show 1+2+2*(i-1)=1+2*i by omega,
    show b-(i+j+1)+(k+1-b)+1+(i-1)+j = k by omega] at hu
  exact hu

theorem two_hubs (hx : 2 ≤ x) (hy : 2 ≤ y) (k b : ℕ) :
    Parts b 1 (x ::ₘ y ::ₘ replicate k 2) ↔ b ≤ k+1 ∧ Profile x y b := by
  constructor
  · intro h
    have hn := h.rank
    simp only [card_cons,card_replicate] at hn
    exact ⟨by omega,profile b h (by simp [Twos,mem_replicate])⟩
  rintro ⟨hk,hp⟩
  exact profile_parts hx hy hp hk

end SeparableParts
