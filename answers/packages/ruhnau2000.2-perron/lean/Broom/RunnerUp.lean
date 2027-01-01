module

public import Broom.ForkOrder
public import Broom.Stability

@[expose] public section
open Finset Filter Topology
noncomputable section

namespace Broom

lemma RootFork.above {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {o : V} {x : ℝ} {w : V → ℝ} {i : ℕ}
    (F : RootFork G o i) (E : Peak G o x w) (hn : 20 ≤ Fintype.card V) :
    4 < ∑ v, w v := by
  have h := F.1
  have hi : 12 ≤ i := by omega
  have a := Fork.binaryBound hi
  have t : (12:ℝ) ≤ i := by exact_mod_cast hi
  have low := (F.window E).2.1
  have z := mul_le_mul_of_nonneg_right t (show 0 ≤ (1/2:ℝ)^(i-1) by positivity)
  apply sub_pos.mp
  apply (mul_pos_iff_of_pos_left (show (0:ℝ) < 2^i by positivity)).mp
  linarith

/-- From order 64 the thresholds at four and at four plus the
exponential correction isolate the best and second best shapes. See `thm:second`. -/
theorem forkInterval {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ) (E : Peak G o x w)
    (hn : 64 ≤ Fintype.card V) :
    ((∑ j, w j) ≤ 4 ↔ RootBroom G o (Fintype.card V-6)) ∧
    (4 < ∑ j, w j ∧ (∑ j, w j) ≤ 4 + 128 / 2 ^ Fintype.card V ↔
      RootFork G o (Fintype.card V-8)) := by
  have small : 128 / (2:ℝ)^Fintype.card V ≤ 128 / 2^64 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hn)
  have best (B : RootBroom G o (Fintype.card V-6)) : (∑ v, w v) ≤ 4 := by
    obtain ⟨μ,h,_,e,_⟩ := degreeSixRoot (Fintype.card V-6) (by omega)
    have m : 2 ≤ μ := by linarith
    rw [← (graphBroom G C o x w E (by omega) μ m e).2.mpr B]
    obtain ⟨s,t⟩ := degreeSixUpper _ (by omega) μ m e
    exact (s.trans t).le
  have close (hs : (∑ j, w j) ≤ 4 + 128 / 2 ^ Fintype.card V) :
      RootBroom G o (Fintype.card V-6) ∨ RootFork G o (Fintype.card V-8) := by
    have R := graphRootData G C o x w E (by omega)
    have u : (∑ v, w v) ≤ 4 + 1/1000 := by linarith
    have dx : (G.degree o:ℝ) ≤ 16 := by nlinarith [R.square,R.pos,R.base]
    have l : G.degree o ≤ 16 := by exact_mod_cast dx
    have z := finiteGap R (by omega) u
    have p := pow_le_pow_of_le_one (show (0:ℝ) ≤ 2/3 by norm_num)
      (by norm_num) (show 48 ≤ Fintype.card V-G.degree o by omega)
    have hx : |x-5/2| < 1/1000 := by
      have t : (x-5/2)^2 < (1/1000:ℝ)^2 := by linarith only [hs,small,z,p]
      exact (sq_lt_sq.mp t).trans_eq (abs_of_pos (by norm_num))
    obtain ⟨L,f,Y⟩ := E.stem C hx u (by omega)
    rcases Y.classify C with ⟨B,_⟩|⟨q,i,F⟩
    · exact Or.inl B
    have hi : 12 ≤ i := by
      by_contra! hi
      have low := F.toBroomPrefix.weightLower E (by linarith [(abs_lt.mp hx).2]) (le_refl i)
      have a := pow_le_pow_of_le_one (show (0:ℝ) ≤ 399/1000 by norm_num) (by norm_num) hi.le
      have gap := firstForkGap G o x w E L q i F hx
      linarith only [a,low,gap,hs,small]
    right
    by_contra bad
    exact hs.not_gt (otherForkBound G o x w E L q i F hi hx bad)
  refine ⟨⟨fun h => ?_,best⟩,⟨?_,?_⟩⟩
  · have pos : 0 < 128 / (2:ℝ)^Fintype.card V := by positivity
    exact (close (by linarith)).resolve_right (fun F => h.not_gt (F.above E (by omega)))
  · rintro ⟨low,high⟩
    exact (close high).resolve_left (fun B => low.not_ge (best B))
  · intro F
    exact ⟨F.above E (by omega),(forkCost G o x w E _ F).2.le⟩

/-- At large order, the interval just above four isolates the forked
broom rooted at the peak. See `thm:second`. -/
theorem secondExtremum :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (_C : G.Connected)
      (o : V) (x : ℝ) (w : V → ℝ) (_E : Peak G o x w) (_hn : N ≤ Fintype.card V),
      (4 < ∑ v, w v ∧ (∑ v, w v) ≤ 4 + 128 / 2 ^ Fintype.card V ↔
        RootFork G o (Fintype.card V - 8)) := by
  refine ⟨64,?_⟩
  intro V _ _ G _ C o x w E hn
  exact (forkInterval G C o x w E hn).2

/-- Among graphs of the same sufficiently large order, the forked broom
uniquely minimizes mass once the optimal broom is excluded. See `thm:second`. -/
theorem runnerUp :
    ∃ N : ℕ, ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
      (G : SimpleGraph V) [DecidableRel G.Adj] (_C : G.Connected)
      (o : V) (x : ℝ) (w : V → ℝ) (_E : Peak G o x w)
      (H : SimpleGraph W) [DecidableRel H.Adj] (a : W) (y : ℝ) (v : W → ℝ)
      (_P : Peak H a y v) (_n : Fintype.card W = Fintype.card V)
      (_hn : N ≤ Fintype.card V) (_F : RootFork H a (Fintype.card W - 8)),
      ((∑ j, v j) ≤ (∑ j, w j) ↔ ¬ RootBroom G o (Fintype.card V - 6)) ∧
      ((∑ j, v j) = (∑ j, w j) ↔ RootFork G o (Fintype.card V - 8)) := by
  refine ⟨64,?_⟩
  intro V W _ _ _ _ G _ C o x w E H _ a y v P n hn F
  obtain ⟨low,high⟩ := (forkInterval H F.connected a y v P (by omega)).2.mpr F
  rw [n] at high F
  have eq (B : RootFork G o (Fintype.card V - 8)) : (∑ j, v j) = ∑ j, w j :=
    F.sameCost P B E
  obtain ⟨best,second⟩ := forkInterval G C o x w E hn
  constructor
  · rw [← best,not_le]
    refine ⟨fun b => low.trans_le b,fun h => ?_⟩
    rcases le_total (∑ j, w j) (4 + 128 / 2 ^ Fintype.card V) with q|q
    · exact (eq (second.mp ⟨h,q⟩)).le
    exact high.trans q
  · exact ⟨fun e => second.mp ⟨low.trans_eq e,e.symm.trans_le high⟩,eq⟩

end Broom
