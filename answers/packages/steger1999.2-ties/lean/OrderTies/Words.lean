module

public import OrderTies.Likelihood

@[expose] public section
open Finset Filter
open scoped Classical
noncomputable section

namespace OrderTies

/-- An incidence-preserving exchange off the frontier transports a marked order. See `lem:transport`. -/
theorem wordTransport {V E C : Type} (s : Equiv.Perm V) (p : Equiv.Perm E)
    (inc inc' cut cut' : V × E → Prop) (r r' : E → ℕ) (tag tag' : V × E → C)
    (rank : ∀ e, r' (p e) = r e)
    (safe : ∀ v e, (inc (v,e) ∧ ¬ cut (v,e)) ↔
      (inc' (s v,p e) ∧ ¬ cut' (s v,p e)))
    (tags : ∀ v e, inc (v,e) → ¬ cut (v,e) → tag' (s v,p e) = tag (v,e))
    (w : List (Letter V E)) (hw : allowed inc cut r w) :
    let w' := w.map (Letter.move s p)
    allowed inc' cut' r' w' ∧ weight w' = weight w ∧ marks tag' w' = marks tag w ∧
      w'.map (Letter.move s.symm p.symm) = w := by
  let movePort : V × E → V × E := fun b => (s b.1,p b.2)
  have ports (a : Letter V E) :
      (a.move s p).ports = a.ports.map movePort := by
    rcases a with ⟨t,u,v,i,j,_|g⟩ <;> rfl
  have fires (a : Letter V E) : (a.move s p).fires r' ↔ a.fires r := by
    rcases a with ⟨t,u,v,i,j,_|g⟩ <;> simp [Letter.fires, Letter.move, rank]
  have undo (a : Letter V E) : (a.move s p).move s.symm p.symm = a := by
    rcases a with ⟨t,u,v,i,j,_|g⟩ <;> simp [Letter.move]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold allowed
    rw [List.forall_mem_map]
    intro a ha
    refine ⟨(fires a).mpr (hw a ha).1, ?_⟩
    rw [ports, List.forall_mem_map]
    exact fun b hb => (safe b.1 b.2).mp ((hw a ha).2 b hb)
  · simp [weight, Letter.move, Function.comp_def]
  · unfold marks
    rw [List.flatMap_map, List.map_flatMap, List.map_flatMap]
    apply List.flatMap_congr
    intro a ha
    rw [ports, List.map_map]
    apply List.map_congr_left
    intro b hb
    exact tags b.1 b.2 ((hw a ha).2 b hb).1 ((hw a ha).2 b hb).2
  · simp [List.map_map, Function.comp_def, undo]

end OrderTies
