module

public import BalancedExchange.Insertion

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V]
  {p q r : V → Option B} {A S T C X Y Z U W : Finset V} {i j : B} {u v : V}
  {L : Finset (Finset V)} {n : ℕ}

def Fork (L : Finset (Finset V)) (X Y : Finset V) : Prop :=
  ∀ S ∈ L, S ⊆ X ∨ S ⊆ Y ∨ Disjoint S (X ∪ Y) ∨ X ∪ Y ⊆ S

omit [Fintype V] in
theorem fork (lam : Hierarchy L) (ne : u ≠ v) :
    ∃ X Y, Region L X ∧ Region L Y ∧ u ∈ X ∧ v ∈ Y ∧ Disjoint X Y ∧ Fork L X Y := by
  obtain ⟨X, rx, ux, vx, maxX⟩ := Region.pick L (fun S => v ∉ S)
    (show v ∉ ({u} : Finset V) by grind)
  obtain ⟨Y, ry, vy, uy, maxY⟩ := Region.pick L (fun S => u ∉ S)
    (show u ∉ ({v} : Finset V) by grind)
  have dis : Disjoint X Y := by
    rcases rx.compare lam ry with xy | yx | d
    · exact (uy (xy ux)).elim
    · exact (vx (yx vy)).elim
    · exact d
  refine ⟨X, Y, rx, ry, ux, vy, dis, fun S hs => ?_⟩
  have rs : Region L S := Or.inl hs
  have dx := rs.compare lam rx
  have dy := rs.compare lam ry
  have mx := maxX S hs
  have my := maxY S hs
  simp only [disjoint_left] at *
  grind

def flipAt (u : V) (S : Finset V) : Finset V := if u ∈ S then univ \ S else S

theorem reroot (lam : Hierarchy L) (u : V) : Hierarchy (L.image (flipAt u)) := by
  intro S hs T ht
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hs
  obtain ⟨T, hT, rfl⟩ := mem_image.mp ht
  have nest := lam S hS T hT
  simp only [flipAt, disjoint_left] at *
  split_ifs <;> grind

theorem transfer_trade (ux : u ∈ X) (vy : v ∈ Y) (dis : Disjoint X Y)
    (qu : q u ≠ none) (rv : r v = none) (eq : Same p q u) (er : Same p r v) :
    Trade p (glue X q r) u v := by
  ext t
  rw [disjoint_left] at dis
  simp only [glue, in_block, mem_insert, mem_erase]
  split_ifs <;> grind [Same]

theorem transfer_good (forked : Fork L X Y) (dis : Disjoint X Y)
    (old : Good L p univ) (loc : LocalTo p r Y) (left : Good L q X) (right : Good L r Y)
    (hs : S ∈ L) (out : ¬ X ∪ Y ⊆ S) : Equitable (glue X q r) S := by
  rw [disjoint_left] at dis
  rcases forked S hs with sx | sy | sep | full
  · exact equitable_congr (fun x hx => by simp [glue, sx hx]) (left S hs sx)
  · exact equitable_congr (fun x hx => by simp [glue, show x ∉ X by grind]) (right S hs sy)
  · rw [disjoint_left] at sep
    exact equitable_congr (fun x hx => by
      simp [glue, show x ∉ X by grind, loc x (by grind)]) (old S hs (subset_univ _))
  · exact (out full).elim

theorem transfer_shift (dis : Disjoint X Y)
    (lq : LocalTo p q X) (lr : LocalTo p r Y)
    (plus : Shift p q X none (some j)) (minus : Shift p r Y (some i) none) :
    Shift p (glue X q r) (X ∪ Y) (some i) (some j) := by
  intro t
  rw [disjoint_left] at dis
  unfold tally
  rw [glue_counts lq (fun x hx => lr x (dis hx)), lq.enlarge subset_union_left,
    lr.enlarge subset_union_right]
  have a := plus t
  have b := minus t
  unfold tally at *
  omega

end BalancedExchange
