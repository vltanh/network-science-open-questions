module

public import StrictExchange.Parity

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

variable {X : Type} [Fintype X] {G : SimpleGraph X} {x : X → Bool} {u v : X}

theorem cut_tip (matchCut : CutMatching G x) (adj : G.Adj u v)
    (diff : x u ≠ x v) : boundary G x u = 1 := by
  rw [boundary, sum_eq_single v]
  · simp [edgeCut, adj, diff]
  · intro w _ ne
    by_cases e : G.Adj u w
    · have eq : x u = x w := by
        by_contra d
        exact ne (matchCut u w v e adj d diff)
      simp [edgeCut, eq]
    · simp [edgeCut, e]
  · simp

theorem tip_pair (matchCut : CutMatching G x) (cut : 4 ≤ cost G x) :
    ∃ u v, x u ≠ x v ∧ ¬ G.Adj u v ∧ boundary G x u = 1 ∧ boundary G x v = 1 := by
  obtain ⟨u,w,e,d⟩ : ∃ u w, G.Adj u w ∧ x u ≠ x w := by
    by_contra! no
    have zero : cost G x = 0 := by
      refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
      by_cases a : G.Adj u v
      · simp [no u v a]
      · simp [a]
    omega
  obtain ⟨v,xv,ne,t,f,g⟩ : ∃ v, x v = x w ∧ v ≠ w ∧ ∃ t, G.Adj v t ∧ x v ≠ x t := by
    by_contra! single
    have eq := from_side G x (x w)
    rw [sum_eq_single w] at eq
    · rw [bit_yes rfl, one_mul, cut_tip matchCut e.symm d.symm] at eq
      omega
    · intro v _ ne
      by_cases h : x v = x w
      · have zero : boundary G x v = 0 := by
          refine sum_eq_zero fun t _ => ?_
          by_cases f : G.Adj v t
          · simp [edgeCut, single v h ne t f]
          · simp [edgeCut, f]
        simp [zero]
      · simp [h]
    · simp
  have diff : x u ≠ x v := by rw [xv]; exact d
  exact ⟨u,v,diff, fun a => ne (matchCut u v w a e diff d), cut_tip matchCut e d,
    cut_tip matchCut f g⟩

def flipAt (x : X → Bool) (u v : X) := if v = u then !(x v) else x v

theorem same_boundary (x : X → Bool) (ne : v ≠ u) (out : ¬G.Adj v u) :
    boundary G (flipAt x u) v = boundary G x v := by
  refine sum_congr rfl fun w _ => ?_
  by_cases eq : w = u
  · simp [edgeCut, eq, out]
  · simp [edgeCut, flipAt, ne, eq]

theorem changed_boundary (G : SimpleGraph X)
    (deg : ∀ u, #(univ.filter (G.Adj u)) = 3) (x : X → Bool) (u : X) :
    boundary G (flipAt x u) u = 3 - boundary G x u := by
  rw [boundary, boundary, ← cubic_count G deg u, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases ne : v = u
  · simp [edgeCut, ne]
  · simp only [edgeCut, flipAt, ↓reduceIte, ite_eq_right ne]
    cases x u <;> cases x v <;> simp [bit]

end StrictExchange
end
