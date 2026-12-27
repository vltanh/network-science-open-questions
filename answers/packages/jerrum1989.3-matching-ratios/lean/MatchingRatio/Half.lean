module

public import MatchingRatio.TileChoice

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

/-- One half of the construction. Only edges induced by S matter here. -/
structure Half (G : Edges V) (S : Finset V) (x a c u v : V) : Prop where
  odd : #S % 2 = 1
  distinct : [x,a,c,u,v].Nodup
  left : x ∈ S
  right : c ∈ S
  root : a ∈ S
  port₁ : u ∈ S
  port₂ : v ∈ S
  xa : ({x,a} : Finset V) ∈ G
  au : ({a,u} : Finset V) ∈ G
  av : ({a,v} : Finset V) ∈ G
  cu : ({c,u} : Finset V) ∈ G
  cv : ({c,v} : Finset V) ∈ G
  tip : ∀ z ∈ S, ({x,z} : Finset V) ∈ G → z = a
  forks : ∀ z ∈ S, ({a,z} : Finset V) ∈ G → z = x ∨ z = u ∨ z = v
  fork : ∀ z ∈ S, ({c,z} : Finset V) ∈ G → z = u ∨ z = v

variable {a c : V}

def core (S : Finset V) (x a c : V) := S \ {x,a,c}

theorem Half.close (h : Half G S x a c u v) (g : Pairs G) :
    count G (S.erase c) = count G (core S x a c) := by
  have ne := h.distinct
  simp at ne
  rw [count_force g (S := S.erase c) (mem_erase.mpr ⟨by grind,h.left⟩)
    (mem_erase.mpr ⟨by grind,h.root⟩) h.xa (fun _ hz => h.tip _ (mem_of_mem_erase hz))]
  congr 1
  ext
  simp [core]
  grind

theorem Half.expose (h : Half G S x a c u v) (g : Pairs G) :
    count G (S.erase x) = 2 * count G (core S x a c \ {u,v}) := by
  have ne := h.distinct
  simp at ne
  have ca := h.right
  have ua := h.port₁
  have va := h.port₂
  have fa := h.forks
  have fc := h.fork
  rw [count_choice g (S := S.erase x) (mem_erase.mpr ⟨by grind,h.root⟩)
    (mem_erase.mpr ⟨by grind,ua⟩) (mem_erase.mpr ⟨by grind,va⟩) h.au h.av (by grind)
      (fun z hz ez => (fa _ (mem_of_mem_erase hz) ez).resolve_left (mem_erase.mp hz).1),two_mul]
  congr 1
  · rw [count_force g (S := (S.erase x) \ {a,u}) (by simp; grind) (by simp; grind)
      h.cv (by intro z hz ez; simp at hz; grind)]
    congr 1
    ext
    simp [core]
    grind
  rw [count_force g (S := (S.erase x) \ {a,v}) (by simp; grind) (by simp; grind)
      h.cu (by intro z hz ez; simp at hz; grind)]
  congr 1
  ext
  simp [core]
  grind

end MatchingRatio
