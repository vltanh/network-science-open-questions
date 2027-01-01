module

public import Broom.Parent
public import Broom.Optimization

@[expose] public section
open Finset
noncomputable section

namespace Broom

open SimpleGraph

section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {o p u : V} {f : V → V} {T B R : Finset V} {w : V → ℝ} {x y : ℝ}

omit [DecidableEq V] in
lemma Peak.first (E : Peak G o x w) : ∑ v ∈ G.neighborFinset o, w v = x := by
  rw [E.equation, E.root, mul_one]

lemma Peak.equalSet (E : Peak G o x w) {A B : Finset V} (sub : A ⊆ B)
    (e : ∑ v ∈ A, w v = ∑ v ∈ B, w v) : B = A := by
  refine Finset.Subset.antisymm ?_ sub
  intro v hv
  by_contra h
  have b := sum_le_sum_of_subset_of_nonneg (insert_subset hv sub)
    (fun i _ _ => (E.pos i).le)
  rw [sum_insert h] at b
  linarith [E.pos v]

lemma Split.edgeBound (D : Split o f p T u B R) (W : Rooting G o f)
    (H : Below o f p T) (E : Peak G o x w) :
    w p + ∑ v ∈ children f u B, w v ≤ x * w u := by
  have b := sum_le_sum_of_subset_of_nonneg (D.edgeSet W H)
    (fun i _ _ => (E.pos i).le)
  rwa [sum_insert (D.parentNotChild H), E.equation] at b

lemma Rooting.forest (W : Rooting G o f) (E : Peak G o x w) (hy : x ≤ y)
    (H : Below o f p T) :
    Forest y (w p) #(children f p T) (#T - #(children f p T))
      (∑ v ∈ children f p T, w v) ((∑ v ∈ T, w v) - ∑ v ∈ children f p T, w v) := by
  induction T using Finset.strongInductionOn generalizing p with
  | _ T ih =>
    rcases eq_empty_or_nonempty T with rfl|a
    · simpa [children] using (Forest.nil (x := y) (E.pos p).le)
    obtain ⟨u,B,R,D⟩ := W.split H a
    have F := ih B D.smallB D.branch
    have L := ih R D.smallR D.rest
    have t := (D.edgeBound W H E).trans (mul_le_mul_of_nonneg_right hy (E.pos u).le)
    have c := Forest.cons (E.pos p).le (E.pos u).le t F L
    rw [D.deeperCard, D.layerCard, D.layerSum, D.sum]
    rw [Nat.add_sub_of_le (childCount f u B)] at c
    convert c using 1
    ring

lemma Rooting.firstBound (W : Rooting G o f) (E : Peak G o x w) (hx : 2 ≤ x)
    (H : Below o f p T) : pathRatio x #T * w p ≤ ∑ v ∈ children f p T, w v := by
  have t := (pathTree x hx _ _ _ _ _ (W.forest E le_rfl H)).1
  rwa [Nat.add_sub_of_le (childCount f p T)] at t

lemma Split.lower (D : Split o f p T u B R) (W : Rooting G o f)
    (H : Below o f p T) (E : Peak G o x w) (hx : 2 ≤ x) :
    pathRatio x (#B+1)*w p ≤ w u := by
  have h : w p ≤ (x-pathRatio x #B)*w u := by
    linarith [D.edgeBound W H E, W.firstBound E hx D.branch]
  have b := mul_le_mul_of_nonneg_left h (ratioBounds hx (#B+1)).1
  rwa [← mul_assoc, ratioStep hx, one_mul] at b

lemma Split.tight (D : Split o f p T u B R) (W : Rooting G o f)
    (H : Below o f p T) (E : Peak G o x w) (hx : 2 ≤ x)
    (e : pathRatio x (#B+1)*w p = w u) :
    G.neighborFinset u = insert p (children f u B) ∧
      pathRatio x #B * w u = ∑ v ∈ children f u B, w v := by
  have a : (x-pathRatio x #B)*w u = w p := by
    rw [← e, ← mul_assoc, mul_comm (x - _), ratioStep hx, one_mul]
  have b := W.firstBound E hx D.branch
  have c := D.edgeBound W H E
  refine ⟨E.equalSet (D.edgeSet W H) ?_, by linarith⟩
  rw [sum_insert (D.parentNotChild H), E.equation]
  linarith
end

/-- Shortest-path parents give a rooted forest containing every root edge. See `lem:root`. -/
theorem peakForest {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ)
    (E : Peak G o x w) (y : ℝ) (hy : x ≤ y) :
    Forest y 1 (G.degree o) (Fintype.card V - G.degree o - 1)
      x ((∑ v, w v) - 1 - x) := by
  obtain ⟨f,W⟩ := rootingExists C o
  have t := W.forest E hy (wholeBelow o f)
  rwa [W.firstLayer C, E.root, card_neighborFinset_eq_degree,
    card_erase_of_mem (mem_univ o), card_univ, Nat.sub_right_comm,
    E.first, sum_erase_eq_sub (mem_univ o), E.root] at t

end Broom
