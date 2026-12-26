module

public import OddDiameter.Triangle

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter.Triangle

variable {s i j n : ℕ}

def initial (s : ℕ) (a : Fin 3) := if a = 1 then 0 else s+1

def depth (s : ℕ) : Vertex s → ℕ :=
  Sum.elim (initial s) (fun p => initial s p.1.val.1 + p.2.val + 1)

lemma depth_step (hs : 1 ≤ s) (a b : Vertex s) (he : b ∈ graph s a) :
    depth s b ≤ depth s a + 1 := by
  cases a with
  | inl a =>
    obtain ⟨e, he, hv⟩ := mem_image.mp he
    have hh := mem_exits.mp he
    subst b
    simp [point, depth, show 0 < s by omega, hh]
  | inr p =>
    obtain ⟨e, v⟩ := p
    change b ∈ ({point s e (v.val+1)} : Finset _) at he
    rw [mem_singleton] at he
    subst b
    unfold point
    split
    · simp [depth, Nat.add_assoc]
    · have hh : initial s e.val.2 ≤ s+1 := by unfold initial; split <;> omega
      change initial s e.val.2 ≤ initial s e.val.1 + v.val + 1 + 1
      omega

lemma exact_distance (hs : 1 ≤ s) : ¬ Ordinary (graph s) (3*s) := by
  let e : Edge := ⟨(0,1), by decide⟩
  let f : Edge := ⟨(2,1), by decide⟩
  let v : Fin s := ⟨s-1, by omega⟩
  have hn : e ≠ f := by decide
  intro h
  obtain ⟨i, hi, hp⟩ := h (point s e 0) (.inr (f,v))
  by_cases he : i < s
  · have hr := follow (s := s) e (i := 0) (j := i) (by omega)
    have := hr.match_walk hp
    simp [point, he, hn] at this
  have hr := follow (s := s) e (i := 0) (j := s) (by omega)
  rw [zero_add, finish] at hr
  have := potential (depth s) (depth_step hs) (hr.remainder hp (by omega))
  change initial s 2 + (s-1) + 1 ≤ initial s 1 + (i-s) at this
  rw [show initial s 2 = s+1 by rfl, show initial s 1 = 0 by rfl] at this
  omega

end OddDiameter.Triangle
