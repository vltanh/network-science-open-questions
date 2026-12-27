module

public import MatchingRatio.Four

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] [Fintype V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

omit [Fintype V] in
theorem Model.edge (h : Model G b K) (e : ({v,x} : Finset V) ∈ G) : C G b v x ≤ 1 :=
  (le_mul_of_one_le_left (h.C_nn _ _) (h.lower _ e)).trans (h.adjacent e)

/-- A switch across an edge. The two terms involving perfect matchings
are each bounded by the cost of the opposite pair of holes. -/
theorem Model.step (h : Model G b K) (e : ({v,x} : Finset V) ∈ G) (u y : V) :
    C G b u v * C G b x y ≤ 2 * C G b u y + C G b u x * C G b v y := by
  have p := h.C_nn u y
  have q := mul_nonneg (h.C_nn u x) (h.C_nn v y)
  have a := h.edge e
  have vx : v ≠ x := by
    rintro rfl
    simpa using h.graph _ e
  by_cases uv : u = v
  · subst v
    rw [h.diag,zero_mul]
    exact add_nonneg (by positivity) q
  by_cases xy : x = y
  · subst y
    rw [h.diag,mul_zero]
    exact add_nonneg (by positivity) q
  by_cases uy : u = y
  · subst y
    rw [h.diag,C_symm _ _ x,C_symm _ _ v]
    simp [mul_comm]
  by_cases ux : u = x
  · subst x
    rw [C_symm _ _ u v]
    linarith [mul_le_of_le_one_left p a]
  by_cases vy : v = y
  · subst y
    rw [C_symm _ _ x v]
    linarith [mul_le_of_le_one_right p a]
  have f := h.add_edge (A := {u,v,x,y}) e (by simp) (by simp)
  have t : ({u,v,x,y} : Finset V) \ {v,x} = {u,y} := by ext; simp; grind
  rw [t] at f
  have z : ratio G b {u,v,x,y} ≤ C G b u y :=
    (le_mul_of_one_le_left (h.ratio_nn _) (h.lower _ e)).trans f
  linarith [h.cross uv ux uy vx vy xy,mul_le_of_le_one_right p a]

theorem C_le (G : Edges V) (b : Finset V → ℝ) (u v : V) : C G b u v ≤ height G b u :=
  le_sup' (C G b u) (mem_univ v)

theorem le_C (G : Edges V) (b : Finset V → ℝ) (u v : V) : C G b u v ≤ height G b v :=
  (C_symm G b _ _).le.trans (C_le G b _ _)

theorem Model.h_nn (h : Model G b K) (u : V) : 0 ≤ height G b u :=
  (h.C_nn u u).trans (C_le G b _ _)

theorem attain (G : Edges V) (b : Finset V → ℝ) (u : V) :
    ∃ v, C G b u v = height G b u := by
  obtain ⟨v,_,a⟩ := exists_mem_eq_sup' (show (univ : Finset V).Nonempty from ⟨u, mem_univ u⟩) (C G b u)
  exact ⟨v,a.symm⟩

theorem Model.grow (h : Model G b K) (e : ({v,x} : Finset V) ∈ G) (u : V) :
    C G b u v * height G b x ≤ 2 * height G b u + C G b u x * height G b v := by
  obtain ⟨y,a⟩ := attain G b x
  rw [← a]
  exact (h.step e u y).trans (add_le_add (by gcongr; apply C_le)
    (mul_le_mul_of_nonneg_left (C_le G b _ _) (h.C_nn _ _)))

end MatchingRatio
