module

public import DimerLimit.LadderWitness

@[expose] public section

open Finset

namespace DimerLimit.Ladder

variable {h i x y : ℕ} {M N : Edges ℕ} {a : ℝ}

structure Miss (a : ℝ) (h i x : ℕ) (M : Edges ℕ) : Prop where
  feasible : M ∈ ensemble (graph h)
  weight : a * mass (activity a h) M = peak a h
  below : #(prev i M) = i
  hole : free (prev i M) x
  defect : #(prev (i+1) M) = i

theorem Opt.omit_stage (opt : Opt a i x M) : Miss a (i+1) i x M := by
  refine ⟨keep opt.feasible,?_,?_,?_,?_⟩
  · rw [next_mass _ (keep opt.feasible),prev_id opt.feasible,opt.weight,opt.full,peak,pow_succ]
    ring
  · rw [prev_id opt.feasible,opt.full]
  · rw [prev_id opt.feasible]
    exact opt.hole
  · rw [prev_id (keep opt.feasible),opt.full]

theorem Miss.extend (w : Miss a h i x M) (le : i+1 ≤ h)
    (hn : N ∈ ensemble (graph (h+1))) (p : prev h N = M) (full : #N = h+1) :
    Miss a (h+1) i x N := by
  have below (j : ℕ) (b : j ≤ h) : prev j N = prev j M := by
    change inside N (block j) = _
    rw [prev_inside (sub_block b),p]
    rfl
  refine ⟨hn,?_,?_,?_,?_⟩
  · rw [next_mass _ hn,p,full,peak,← w.weight]
    ring
  · rw [below i (by omega),w.below]
  · rw [below i (by omega)]
    exact w.hole
  · rw [below (i+1) le,w.defect]

theorem Opt.rejoin (opt : Opt a i x M) :
    Miss a (i+2) i x (double (i+1) M) ∧ #(double (i+1) M) = i+2 := by
  have h := keep opt.feasible
  have n := add_double h (Nat.succ_pos i) (tip_free (mem_ensemble.mp opt.feasible).1)
  have c : #(double (i+1) M) = i+2 := by rw [double_size h,opt.full]
  refine ⟨opt.omit_stage.extend le_rfl n ?_ c,c⟩
  rw [double,prev_insert (rail_mem _ _),prev_insert (rail_mem _ _),prev_id h]

theorem miss_above (a : ℝ) (hx : x ∈ block i) (le : i+2 ≤ h) :
    ∃ M, Miss a h i x M ∧ #M = h := by
  induction h,le using Nat.le_induction with
  | base =>
    obtain ⟨M,opt⟩ := expose a hx
    exact ⟨_,opt.rejoin⟩
  | succ h le ih =>
    obtain ⟨M,w,full⟩ := ih
    have hn := add_rung w.feasible
    have c : #(insert (rung h) M) = h+1 := by rw [insert_size w.feasible (rung_mem _),full]
    refine ⟨_,w.extend (by omega) hn ?_ c,c⟩
    rw [prev_insert (rung_mem _),prev_id w.feasible]

theorem miss (a : ℝ) (hx : x ∈ block i) (le : i+1 ≤ h) : ∃ M, Miss a h i x M := by
  rcases le.eq_or_lt with eq|lt
  · subst h
    obtain ⟨M,opt⟩ := expose a hx
    exact ⟨M,opt.omit_stage⟩
  · obtain ⟨M,w,_⟩ := miss_above a hx lt
    exact ⟨M,w⟩

noncomputable def misses (h i : ℕ) := event (graph h) fun M => #(prev (i+1) M) = i

theorem misses_bound (pa : 0 < a) (le : i+1 ≤ h) :
    (2 * i + 1 : ℝ) * peak a h ≤ a * ∑ M ∈ misses h i, mass (activity a h) M := by
  classical
  let f (x : ℕ) := if hx : x ∈ block i then (miss a hx le).choose else (∅ : Edges ℕ)
  have w (x : ℕ) (hx : x ∈ block i) : Miss a h i x (f x) := by
    simp only [f,dite_eq_left hx]
    exact (miss a hx le).choose_spec
  have into (x) (hx : x ∈ block i) : f x ∈ misses h i :=
    mem_event.mpr ⟨mem_ensemble.mp (w x hx).feasible,(w x hx).defect⟩
  have inj : Set.InjOn f (block i) := by
    intro x hx y hy eq
    have t := (w y hy).hole
    rw [← eq] at t
    exact only_hole (restrict (w x hx).feasible i) (w x hx).below hx hy (w x hx).hole t
  have pos (M) (hm : M ∈ misses h i) : 0 ≤ a * mass (activity a h) M :=
    mul_nonneg pa.le (wt_nonneg pa (mem_ensemble.mpr (mem_event.mp hm).1))
  have z := push_sum (f := fun _ => peak a h) f into inj (fun x hx => (w x hx).weight.ge) pos
  simpa [sum_const,nsmul_eq_mul,← mul_sum] using z

end DimerLimit.Ladder
