module

public import Midpoint.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Midpoint

variable {X I : Type}

def level [Fintype I] (a : I → ℤ) := ∑ j, a j

theorem moved [Fintype I] (a : I → ℤ) (e : Dir I) (s : ℕ) :
    level (shift a e s) = level a + if e.2 then (s : ℤ) else -(s : ℤ) := by
  simp [level, shift, sum_add_distrib]

theorem reverseMove (a : I → ℤ) (e : Dir I) (s : ℕ) :
    shift (shift a (e.1,true) s) (e.1,false) s = a := by
  funext j
  by_cases h : j = e.1 <;> simp [shift,h]

theorem growth [Fintype I] {a : X → I → ℤ} {u : X → Dir I → X}
    (hr : Rule a u) (x : X) (e : Dir I) (h : u x e ≠ x) :
    ∃ y, active u y ∧ level (a (u x e)) < level (a y) := by
  obtain ⟨s,hs,⟨z,hz⟩,_⟩ := hr.2 x e
  have hn : s ≠ 0 := by
    intro e0
    subst s
    apply h
    apply hr.1
    rw [hs]
    funext i
    simp [shift]
  obtain ⟨j,b⟩ := e
  cases b
  · refine ⟨x,⟨_,h⟩,?_⟩
    rw [hs,moved]
    simp only [Bool.false_eq_true,↓reduceIte]
    omega
  · refine ⟨z,?_,?_⟩
    · obtain ⟨t,ht,_,hm⟩ := hr.2 z (j,false)
      have hge : s ≤ t := by
        apply hm s
        exact ⟨x, by rw [hz,reverseMove (a x) (j,true) (2*s)]⟩
      refine ⟨(j,false),?_⟩
      intro he
      have hlev := congrArg level ht
      rw [he,moved] at hlev
      simp only [Bool.false_eq_true,↓reduceIte] at hlev
      omega
    · rw [hs,hz,moved,moved]
      simp
      omega

/-- A highest moving state receives no moves from other states. See `lem:exposed`. -/
theorem exposed {X I : Type} [Fintype X] [Fintype I]
    {a : X → I → ℤ} {u : X → Dir I → X}
    (hr : Rule a u) (ha : ∃ x, active u x) :
    ∃ v, active u v ∧ ∀ x e, u x e = v → x = v := by
  obtain ⟨x,hx⟩ := ha
  let S := univ.filter (active u)
  have hs : S.Nonempty := ⟨x, mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image S (fun y => level (a y)) hs
  refine ⟨v,(mem_filter.mp hv).2,?_⟩
  intro y e he
  by_contra h
  obtain ⟨z,hz,hl⟩ := growth hr y e (by rw [he];exact Ne.symm h)
  rw [he] at hl
  exact hl.not_ge (hmax z (mem_filter.mpr ⟨mem_univ _,hz⟩))

theorem transfer [Fintype X] [Fintype I] {u : X → Dir I → X} {v : X}
    (hs : ∀ x e, u x e = v → x = v) (h : ℕ) (p : X → ℕ) :
    traffic u h p v = (h + count u v v) * p v := by
  unfold traffic
  rw [sum_eq_single v, add_mul]
  · intro y _ hne
    have hm (e) : u y e ≠ v := fun he => hne (hs y e he)
    simp [count, hm]
  · simp

/-- The number of words ending at an exposed state evolves geometrically. See `thm:attrition`. -/
theorem attrition {X I : Type} [Fintype X] [Fintype I]
    {a : X → I → ℤ} {u : X → Dir I → X}
    (hr : Rule a u) (ha : ∃ x, active u x) :
    ∃ v, count u v v < Fintype.card (Dir I) ∧
      ∀ h t (p : X → ℕ), (traffic u h)^[t] p v = (h + count u v v)^t * p v := by
  obtain ⟨v,⟨e,he⟩,hs⟩ := exposed hr ha
  refine ⟨v,?_,?_⟩
  · unfold count
    rw [← card_univ]
    apply card_lt_card
    exact (ssubset_iff_of_subset (filter_subset _ _)).2
      ⟨e,mem_univ _,fun h => he (mem_filter.mp h).2⟩
  · intro h t p
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply',transfer hs,ih,pow_succ']
      ring

/-- Uniform stationarity is equivalent to the identity walk. See `thm:stationary`. -/
theorem stationary {X I : Type} [Fintype X] [Fintype I]
    {a : X → I → ℤ} {u : X → Dir I → X} (hr : Rule a u) (h : ℕ) :
    Flat u h ↔ ∀ x e, u x e = x := by
  constructor
  · intro hF x e
    by_contra hne
    obtain ⟨v,hl,hp⟩ := attrition hr ⟨x,e,hne⟩
    have h₁ := hp h 1 (fun _ => 1)
    simp only [Function.iterate_one,pow_one,mul_one] at h₁
    rw [hF v] at h₁
    omega
  · intro hI v
    have hm : ∀ x e, u x e = v → x = v := by
      intro x e h
      exact (hI x e).symm.trans h
    rw [transfer hm]
    simp [count,hI]

end Midpoint
