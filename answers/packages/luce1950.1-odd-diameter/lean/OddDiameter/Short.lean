module

public import OddDiameter.Units

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter.Short

variable {V : Type*} [Fintype V] {G : V → Finset V} {x b y z u v w c a : V} {k s n t i j : ℕ}
  {T : Search G x (2*k+1)}

open Search

/-- A candidate with fewer arcs than a flower and no forced run of length k. -/
structure Case (G : V → Finset V) (k s t : ℕ) : Prop where
  hs : 1 ≤ s
  ht : 3 ≤ t
  eq : 2*k+1 = 2*s+t
  h : Budget G (2*k+1)
  stop : ¬ HasRun G (s+1)
  bad : k*excess G+k+2 < Fintype.card V

structure Root (T : Search G x (2*k+1)) (s t : ℕ) (b w : V) : Prop extends Case G k s t where
  run : Run G x b s
  back : T.Reserve w

lemma Case.root (C : Case G k s t) (hr : Run G x b s) :
    ∃ (T : Search G x (2*k+1)), ∃ w, Root T s t b w := by
  obtain ⟨T⟩ := search_exists C.h.close x
  obtain ⟨i, hi, _, hp⟩ := C.h.enlarge x x
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨w, hw, _⟩ := hp.last
    refine ⟨T, w, C, hr, hw, ?_⟩
    by_contra he
    obtain ⟨u, hu⟩ := C.h.singleton he
    rw [hu, mem_singleton] at hw
    exact C.stop ⟨w, b, .step (by rw [hu, hw]) hr⟩

omit [Fintype V] in
lemma shorten (hr : Run G v z j) (h : i ≤ j) : ∃ a, Run G a z i := by
  induction hr with
  | stop => rw [show i = 0 by omega]; exact ⟨_, .stop _⟩
  | @step v u z j hv hr ih =>
    by_cases hi : i = j+1
    · subst i; exact ⟨_, .step hv hr⟩
    exact ih (by omega)

lemma Case.limit (C : Case G k s t) (hr : Run G v z j) : j ≤ s := by
  by_contra! hn
  obtain ⟨a, ha⟩ := shorten hr hn
  exact C.stop ⟨a, z, ha⟩

lemma Case.one_count (C : Case G k s t) (hu : T.units v = 1) : T.count v ≤ s := by
  obtain ⟨z, hz⟩ := one_chain C.h hu
  exact C.limit hz

namespace Root

variable (R : Root T s t b w)

include R

lemma branch : Branch G b := R.run.ends R.h.enlarge R.stop

lemma depth : T.level b = s := T.terminal_depth R.run R.branch

lemma child_depth (hy : y ∈ T.children b) : T.level y = s + 1 := by
  rw [next_level hy, R.depth]

lemma count : Fintype.card V = T.count b + s := (initial R.h R.run R.branch T).1

lemma units : excess G + 1 = T.units b := (initial R.h R.run R.branch T).2.1

lemma below (hz : s ≤ T.level z) : z ∈ T.cone b := (initial R.h R.run R.branch T).2.2 z hz

lemma group (hz : Branch G z) (he : z ≠ b) : ∃ y ∈ T.children b, z ∈ T.cone y :=
  cone_split (R.below (T.branch_depth R.run hz)) he

lemma paid : 0 < T.unused w := to_root R.back.edge

end Root

end OddDiameter.Short
