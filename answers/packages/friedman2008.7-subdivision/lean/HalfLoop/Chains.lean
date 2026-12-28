module

public import HalfLoop.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HalfLoop

private lemma code_eq {V E : Type} {G : Graph V E} (p q : Segment G)
    (h : (p.1, p.2.val) = (q.1, q.2.val)) : p = q := by
  apply Sigma.ext (Prod.mk.inj h).1
  exact (Fin.heq_ext_iff (congrArg G.len (Prod.mk.inj h).1)).2 (Prod.mk.inj h).2

/-- A turn strictly inside a chain is forced. See `lem:inner`. -/
theorem innerTurn {V E : Type} (G : Graph V E) (ha : admissible G)
    (e : E) (i : Fin (G.len e)) (hi : i.val + 1 < G.len e) (q : Segment G) :
    turn (unit G) ⟨e,i⟩ q ↔ q = ⟨e, ⟨i.val+1, hi⟩⟩ := by
  rcases q with ⟨f, j⟩
  let p : Segment G := ⟨e,i⟩
  have hne : G.rev e ≠ e := fun h => by have := ha _ h; omega
  have hb : origin G (back G p) =
      Sum.inr {(G.rev e, G.len e - 1 - i.val), (e, i.val+1)} := by
    have h₁ : G.len e - 1 - i.val ≠ 0 := by omega
    have h₂ : G.len e - (G.len e - 1 - i.val) = i.val + 1 := by omega
    simp [origin, back, p, h₁, h₂, G.same, G.inv e]
  change (origin G (back G p) = origin G ⟨f,j⟩ ∧ back G p ≠ ⟨f,j⟩) ↔ _
  rw [hb]
  constructor
  · rintro ⟨ho,hn⟩
    by_cases hj : j.val = 0
    · simp [origin,hj] at ho
    have he := Sum.inr.inj (ho.trans (ite_eq_right hj : origin G ⟨f,j⟩ = _))
    have hm : (f,j.val) ∈ ({(G.rev e, G.len e - 1 - i.val), (e,i.val+1)} : Set (E × ℕ)) := by
      rw [he]
      exact Set.mem_insert _ _
    rcases Set.mem_insert_iff.mp hm with h|h
    · exact (hn (code_eq _ _ h.symm)).elim
    · exact code_eq _ _ (Set.mem_singleton_iff.mp h)
  · intro he
    rw [he]
    constructor
    · have hp : G.len e - (i.val + 1) = G.len e - 1 - i.val := by omega
      simp only [origin, Nat.add_one_ne_zero, ↓reduceIte, hp]
      rw [Set.pair_comm]
    · intro hh
      exact hne (congrArg Sigma.fst hh)

/-- The last segment turns into a first segment in the next chain. See `lem:last`. -/
theorem endTurn {V E : Type} (G : Graph V E) (e : E)
    (i : Fin (G.len e)) (hi : i.val + 1 = G.len e) (f : E) (j : Fin (G.len f)) :
    turn (unit G) ⟨e,i⟩ ⟨f,j⟩ ↔ j.val = 0 ∧ turn G e f := by
  have hb : back G ⟨e,i⟩ = start G (G.rev e) := by
    apply code_eq
    simp only [back,start, Prod.mk.injEq]
    exact ⟨trivial,by omega⟩
  change (origin G (back G ⟨e,i⟩) = origin G ⟨f,j⟩ ∧ back G ⟨e,i⟩ ≠ ⟨f,j⟩) ↔ _
  rw [hb]
  by_cases hj : j.val = 0
  · have hf : (⟨f,j⟩ : Segment G) = start G f := by
      apply code_eq
      simp [start,hj]
    rw [hf]
    have hs : start G (G.rev e) = start G f ↔ G.rev e = f :=
      ⟨fun h => congrArg Sigma.fst h, congrArg (start G)⟩
    simp only [hj, true_and, ne_eq, hs, turn]
    simp [origin, start]
  · simp [origin, start, hj]

/-- Evaluate a row at a forced turn. See `lem:innerRow`. -/
theorem innerRow {V E : Type} [Fintype E] (G : Graph V E) (ha : admissible G)
    (x : Segment G → ℝ) (e : E) (i : Fin (G.len e)) (hi : i.val + 1 < G.len e) :
    row (unit G) x ⟨e,i⟩ = x ⟨e, ⟨i.val+1,hi⟩⟩ := by
  unfold row
  simp only [innerTurn G ha e i hi]
  simp

/-- Evaluate a row at a chain endpoint. See `lem:endRow`. -/
theorem endRow {V E : Type} [Fintype E] (G : Graph V E)
    (x : Segment G → ℝ) (e : E) (i : Fin (G.len e)) (hi : i.val + 1 = G.len e) :
    row (unit G) x ⟨e,i⟩ = row G (fun f => x (start G f)) e := by
  unfold row
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro f _
  simp only [endTurn G e i hi]
  rw [sum_eq_single (⟨0, G.pos f⟩ : Fin (G.len f))]
  · simp [start]
  · intro j _ h
    have : j.val ≠ 0 := fun hj => h (Fin.ext hj)
    simp [this]
  · simp

end HalfLoop
