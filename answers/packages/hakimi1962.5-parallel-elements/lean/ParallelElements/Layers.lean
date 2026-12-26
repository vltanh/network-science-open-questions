module

public import ParallelElements.Degree

public section

namespace ParallelElements

open Finset
variable {V : Type*} [DecidableEq V] {d : V → ℕ} {S A B : Finset V}
  {g f : Net V} {x y : V} {b p k m : ℕ}

omit [DecidableEq V] in
theorem Legal.map (a : Legal S g) (u : ℕ → ℕ) (z : u 0 = 0) :
    Legal S (fun x y ↦ u (g x y)) := by
  intro x hx
  obtain ⟨e,r⟩ := a x hx
  exact ⟨by simp [e,z],fun y hy ↦ by simp [r y hy]⟩

private def unit (v : ℕ) := if v = 1 then 1 else 0
private def triple (v : ℕ) := if 3 ≤ v then v % 2 else 0
private def pair (v : ℕ) := (v - unit v - 3*triple v) / 2

private theorem decompose (v : ℕ) : v = 2*pair v + 3*triple v + unit v := by
  unfold pair unit triple
  split_ifs <;> omega

theorem layers :
    FewSingles d S k ↔ ∃ (a b c : V → ℕ) (i j t : ℕ),
      Layer a S i ∧ Layer b S j ∧ Layer c S t ∧ t ≤ k ∧
      ∀ x ∈ S, d x = 2*a x + 3*b x + c x := by
  constructor
  · rintro ⟨g,h,s⟩
    obtain ⟨i,a⟩ := (h.1.map pair rfl).layer
    obtain ⟨j,b⟩ := (h.1.map triple rfl).layer
    obtain ⟨t,c⟩ := (h.1.map unit rfl).layer
    refine ⟨_,_,_,i,j,t,a,b,c,?_,?_⟩
    · have e : singles S g = 2*t := c.1
      omega
    · intro x hx
      simp only [← h.2 x hx,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun y _ ↦ decompose (g x y)
  · rintro ⟨a,b,c,i,j,t,e,r,s,tk,eq⟩
    obtain ⟨A,u⟩ := e.realizable
    obtain ⟨B,v⟩ := r.realizable
    obtain ⟨C,w⟩ := s.realizable
    let D := fun x y ↦ 2*A x y + 3*B x y + C x y
    have z : Legal S D := ((u.1.map (2*·) rfl).add (v.1.map (3*·) rfl)).add w.1
    refine ⟨D,⟨z,?_⟩,?_⟩
    · intro x hx
      simp only [D,sum_add_distrib,← mul_sum,u.2 x hx,v.2 x hx,w.2 x hx,eq x hx]
    · have m : mass S C = 2*t := (sum_congr rfl w.2).trans s.1
      refine le_trans (b := mass S C) (mass_mono ?_) (by omega)
      intro x hx y hy
      simp only [D]
      split <;> omega

omit [DecidableEq V] in
theorem FewSingles.overlay {a b : V → ℕ} (left : FewSingles a S k)
    (right : FewSingles b S m) (eq : ∀ x ∈ S, d x = a x + b x) :
    FewSingles d S (k+m) := by
  obtain ⟨f,l,u⟩ := left
  obtain ⟨g,r,v⟩ := right
  refine ⟨_,⟨l.1.add r.1,?_⟩,?_⟩
  · intro x hx
    rw [sum_add_distrib,l.2 x hx,r.2 x hx,eq x hx]
  · have value : singles S (fun x y ↦ f x y + g x y) ≤ singles S f + singles S g := by
      unfold singles mass
      rw [← sum_add_distrib]
      refine sum_le_sum fun x hx ↦ ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun y hy ↦ ?_
      simp only
      split_ifs <;> omega
    omega

theorem Layer.units (h : Layer d S m) : FewSingles d S m := by
  obtain ⟨g,r⟩ := h.realizable
  exact ⟨g,r,by have := counts r; rw [h.1] at this; omega⟩

theorem FewSingles.extend {r : V → ℕ} {t : ℕ} (h : FewSingles r S k)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (large : 2 ≤ t)
    (eq : ∀ v ∈ S, d v = r v + ((if x = v then t else 0) + (if y = v then t else 0))) :
    FewSingles d S k := by
  obtain ⟨g,r,a⟩ := h
  refine ⟨_,r.extend hx hy ne eq,le_trans (mass_mono ?_) a⟩
  intro v hv w hw
  simp only [link]
  split_ifs <;> omega

end ParallelElements
