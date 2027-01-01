module

public import Broom.ForkAttainment

@[expose] public section
open Finset
noncomputable section

namespace Broom

/-- Normalized path data on a forked broom, including the terminal leaves. -/
structure ForkPath (i : ℕ) (x S : ℝ) (v : ℕ → ℝ) : Prop where
  len : 2 ≤ i
  high : 5/2 < x
  pos : ∀ j, 0 < v j
  root : v 0 = 1
  first : v 1 = x-5/x
  step : ∀ j, j+2 ≤ i → v j+v (j+2) = x*v (j+1)
  terminal : v (i-1) = (x-2/x)*v i
  mass : S = 5/x + (∑ j ∈ range i, v j) + (1+2/x)*v i

lemma RootFork.data {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {o : V} {x : ℝ} {w : V → ℝ} {i : ℕ}
    (F : RootFork G o i) (E : Peak G o x w) : ∃ v, ForkPath i x (∑ j, w j) v := by
  have h := (F.window E).1
  have xp : 0 < x := by linarith
  obtain ⟨n,L,p,a,b,B,hab,ha,hb,free,la,lb,last⟩ := F
  have aa : G.Adj (p i) a := ((G.mem_neighborFinset a _).mp (la ▸ mem_singleton_self _)).symm
  have ab : G.Adj (p i) b := ((G.mem_neighborFinset b _).mp (lb ▸ mem_singleton_self _)).symm
  have wa := E.equation a
  have wb := E.equation b
  rw [la,sum_singleton] at wa
  rw [lb,sum_singleton] at wb
  have pair : w a+w b = (2/x)*w (p i) := by
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff xp.ne').mpr
    linarith
  refine ⟨fun j => w (p j),B.len,h,fun j => E.pos _,by rw [B.root,E.root],
    B.firstWeight E xp,fun _ hl => B.recurrence E hl,?_,?_⟩
  · have hz := E.equation (p i)
    obtain ⟨ne1,ne2⟩ := free (i-1) (by omega)
    rw [last,sum_insert (show p (i-1) ∉ ({a,b}:Finset V) by simp [ne1.symm,ne2.symm]),
      sum_pair hab,pair] at hz
    linarith
  · have hd := (B.forkBounds E hab ha hb free aa ab).2.2 n
    rw [B.massFormula w (by omega),B.leafMass E xp,add_assoc,pair] at hd
    linarith

lemma ForkPath.order {i : ℕ} {x y S T : ℝ} {v w : ℕ → ℝ}
    (F : ForkPath i x S v) (H : ForkPath i y T w) : y ≤ x := by
  by_contra! h
  have xp : 0 < x := by linarith [F.high]
  have r (j : ℕ) (hj : j+1 ≤ i) : v (j+1)*w j < w (j+1)*v j := by
    induction j with
    | zero =>
      rw [F.root,H.root,mul_one,mul_one,F.first,H.first]
      linarith [div_le_div_of_nonneg_left (show (0:ℝ) ≤ 5 by norm_num) xp h.le]
    | succ j ih =>
      have d := mul_lt_mul_of_pos_right h (mul_pos (F.pos (j+1)) (H.pos (j+1)))
      have a := congrArg (fun z => z*w (j+1)) (F.step j hj)
      have b := congrArg (fun z => z*v (j+1)) (H.step j hj)
      linarith [ih (by omega)]
  have hi := F.len
  have t := r (i-1) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ i by omega),F.terminal,H.terminal] at t
  have q : x-2/x < y-2/y := by
    linarith [div_le_div_of_nonneg_left (show (0:ℝ) ≤ 2 by norm_num) xp h.le]
  linarith [mul_lt_mul_of_pos_right q (mul_pos (F.pos i) (H.pos i))]

lemma RootFork.sameCost {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {o : V} {x : ℝ} {w : V → ℝ}
    {H : SimpleGraph W} [DecidableRel H.Adj] {a : W} {y : ℝ} {v : W → ℝ} {i : ℕ}
    (F : RootFork G o i) (E : Peak G o x w) (A : RootFork H a i) (P : Peak H a y v) :
    (∑ j, w j) = ∑ j, v j := by
  obtain ⟨z,B⟩ := F.data E
  obtain ⟨u,C⟩ := A.data P
  obtain rfl := le_antisymm (B.order C) (C.order B)
  have h (j : ℕ) (hj : j ≤ i) : z j = u j := by
    induction j using Nat.twoStepInduction with
    | zero => rw [B.root,C.root]
    | one => rw [B.first,C.first]
    | more j ih ih' =>
      have k := B.step j hj
      rw [ih (by omega),ih' (by omega)] at k
      linarith [C.step j hj]
  rw [B.mass,C.mass,h i le_rfl]
  rw [sum_congr (s₁ := range i) rfl (fun j hj => h j (mem_range.mp hj).le)]

end Broom
