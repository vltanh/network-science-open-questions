module

public import BridgeRange.Graph

public section

namespace BridgeRange

open Finset
variable {V : Type*} [DecidableEq V] {d : V → ℕ} {S A B : Finset V}
  {E F : List (V × V)} {x y : V} {b p k : ℕ}

variable {H : List (V × V)}

/-- The edges between the two sides of a cut of size at most one. -/
@[expose] def Link (H : List (V × V)) (A B : Finset V) : Prop :=
  H.length ≤ 1 ∧ ∀ e ∈ H, (e.1 ∈ A ∧ e.2 ∈ B) ∨ (e.1 ∈ B ∧ e.2 ∈ A)

omit [DecidableEq V] in
theorem Link.symm (h : Link H A B) : Link H B A :=
  ⟨h.1,fun e he ↦ (h.2 e he).symm⟩

theorem Link.members (h : Link H A B) (k : 0 < H.length) :
    ∃ x ∈ A, 0 < degree H x := by
  cases H with
  | nil => simp at k
  | cons e H =>
    obtain ⟨x,y⟩ := e
    rcases h.2 (x,y) (by simp) with h|h
    · exact ⟨x,h.1,by simp⟩
    · exact ⟨y,h.2,by simp⟩

theorem Link.extend (h : Link H A B) (dis : Disjoint A B) (f : V → Bool) :
    ∃ g : V → Bool, (∀ x ∈ A, g x = f x) ∧ (∃ u, ∀ x ∈ B, g x = u) ∧ cut H g = 0 := by
  have one (u : Bool) : ∃ g : V → Bool, (∀ x ∈ A, g x = f x) ∧ (∀ x ∈ B, g x = u) := by
    refine ⟨fun x ↦ if x ∈ A then f x else u,?_,?_⟩
    · intro x hx
      simp [hx]
    · intro x hx
      simp [disjoint_right.mp dis hx]
  cases H with
  | nil =>
    obtain ⟨g,v,t⟩ := one false
    exact ⟨g,v,⟨_,t⟩,rfl⟩
  | cons e H =>
    have nil : H = [] := List.length_eq_zero_iff.mp (by simpa using h.1)
    subst H
    rcases h.2 e (by simp) with ⟨a,b⟩|⟨a,b⟩
    · obtain ⟨g,v,t⟩ := one (f e.1)
      exact ⟨g,v,⟨_,t⟩,by simp [cut,cross,v _ a,t _ b]⟩
    · obtain ⟨g,v,t⟩ := one (f e.2)
      exact ⟨g,v,⟨_,t⟩,by simp [cut,cross,v _ b,t _ a]⟩

private theorem bridge_left {G : List (V × V)} (a : Within E A) (b : Within F B)
    (dis : Disjoint A B) (h : Link H A B) (eval : ∀ f, cut G f = cut H f + cut E f + cut F f)
    {e : V × V} (he : e ∈ E) : Bridge G e ↔ Bridge E e := by
  constructor
  · rintro ⟨f,x,y⟩
    rw [eval] at y
    have := cost_le he f
    exact ⟨f,x,by omega⟩
  · rintro ⟨f,x,y⟩
    obtain ⟨g,u,⟨v,t⟩,z⟩ := h.extend dis f
    obtain ⟨s,r,_⟩ := a e he
    refine ⟨g,?_,?_⟩
    · simpa [cross,u _ s,u _ r] using x
    · rw [eval,z,cut_zero b t,cut_congr a u,y]

theorem bridges_join (a : Within E A) (b : Within F B) (dis : Disjoint A B)
    (h : Link H A B) : bridges (H ++ E ++ F) = H.length + bridges E + bridges F := by
  classical
  let G := H ++ E ++ F
  let score (L : List (V × V)) (e : V × V) := if Bridge L e then 1 else (0 : ℕ)
  have l : E.map (score G) = E.map (score E) := by
    apply List.map_congr_left
    intro e he
    simp only [score,bridge_left (G := G) a b dis h (fun f ↦ by simp only [G,cut_append]) he]
  have r : F.map (score G) = F.map (score F) := by
    apply List.map_congr_left
    intro e he
    simp only [score,bridge_left (G := G) b a dis.symm h.symm (fun f ↦ by simp only [G,cut_append,add_right_comm]) he]
  have middle : (H.map (score G)).sum = H.length := by
    cases H with
    | nil => rfl
    | cons e H =>
      have nil : H = [] := List.length_eq_zero_iff.mp (by simpa using h.1)
      subst H
      let f := fun x ↦ decide (x ∈ A)
      have s (x) (hx : x ∈ A) : f x = true := by simp [f,hx]
      have t (x) (hx : x ∈ B) : f x = false := by simp [f,disjoint_right.mp dis hx]
      have diff : cross f e = 1 := by
        rcases h.2 e (by simp) with ⟨u,v⟩|⟨u,v⟩
        · simp [cross,s _ u,t _ v]
        · simp [cross,t _ u,s _ v]
      have yes : Bridge G e := ⟨f,diff,by simp [G,diff,cut_zero a s,cut_zero b t]⟩
      simp [score,yes]
  change ((H ++ E ++ F).map (score G)).sum = H.length + (E.map (score E)).sum + (F.map (score F)).sum
  simp only [List.map_append,List.sum_append,middle,l,r]

end BridgeRange
