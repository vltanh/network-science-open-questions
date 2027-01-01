module

public import Broom.Rigidity

@[expose] public section
open Finset
noncomputable section

namespace Broom

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p u : V} {T : Finset V} {x : ℝ}

lemma Handle.reachable (H : Handle G p u T) : ∀ v ∈ T, G.Reachable p v := by
  induction H with
  | @tip p u _ e =>
    intro v hv
    rw [mem_singleton] at hv
    subst v
    exact ((G.mem_neighborFinset u p).mp (by rw [e]; exact mem_singleton_self _)).symm.reachable
  | @step p u v T _ _ e _ ih =>
    have a : G.Reachable p u :=
      ((G.mem_neighborFinset u p).mp (by rw [e]; exact mem_insert_self _ _)).symm.reachable
    intro z hz
    rcases mem_insert.mp hz with rfl|b
    · exact a
    exact a.trans (ih z b)

lemma RootBroom.connected {m : ℕ} (H : RootBroom G p m) : G.Connected := by
  obtain ⟨u,A,L,arm,_,_,_,e,_,leaf⟩ := H
  rw [connected_iff_exists_forall_reachable]
  refine ⟨p, ?_⟩
  intro v
  by_cases h : v=p
  · subst v
    exact Reachable.refl p
  have s := mem_erase.mpr ⟨h, mem_univ v⟩
  rw [← e, mem_union] at s
  rcases s with a|b
  · exact arm.reachable _ a
  exact ((G.mem_neighborFinset v p).mp (by rw [leaf v b]; exact mem_singleton_self _)).symm.reachable

private lemma nextWeight {x y : ℝ} (hx : 2 ≤ x) (hy : 0 < y) (k : ℕ) :
    0 < pathRatio x (k+1)*y ∧ pathRatio x (k+1)*y < y ∧
    y + pathRatio x k * (pathRatio x (k+1)*y) = x * (pathRatio x (k+1)*y) := by
  have a : 0 < pathRatio x (k+1) := by
    rw [pathRatio]
    exact one_div_pos.mpr (ratioDenom hx _)
  exact ⟨mul_pos a hy, mul_lt_of_lt_one_left hy (ratioBounds hx _).2,
    by linarith [congrArg (fun z => z*y) (ratioStep hx k)]⟩

lemma Handle.assign (H : Handle G p u T) (hx : 2 ≤ x) (y : ℝ) (hy : 0 < y) :
    ∃ f : V → ℝ, f u = pathRatio x #T * y ∧
      (∀ v ∈ T, 0 < f v ∧ f v < y) ∧
      ∀ w : V → ℝ, (∀ v ∈ T, w v = f v) → w p = y →
        ∀ v ∈ T, (∑ z ∈ G.neighborFinset v, w z) = x * w v := by
  induction H generalizing y with
  | @tip p u _ leaf =>
    obtain ⟨a,b,e⟩ := nextWeight hx hy 0
    rw [show pathRatio x 0 = 0 from rfl, zero_mul, add_zero] at e
    refine ⟨fun _ => pathRatio x 1*y, by rw [card_singleton], fun _ _ => ⟨a,b⟩, ?_⟩
    intro w h wp v hv
    rw [mem_singleton] at hv
    subst v
    rw [leaf, sum_singleton, wp, h u (mem_singleton_self u)]
    exact e
  | @step p u v T out hu edge tail ih =>
    let z := pathRatio x (#T+1)*y
    obtain ⟨a,b,e⟩ := nextWeight hx hy #T
    obtain ⟨g,k,t,d⟩ := ih z a
    let f := fun i => if i=u then z else g i
    have first : f u = z := by simp [f]
    have rest (i : V) (hi : i ∈ T) : f i = g i :=
      ite_eq_right (show i ≠ u by intro l; exact hu (l ▸ hi))
    refine ⟨f, by rw [card_insert_of_notMem hu, first], ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|s
      · rw [first]
        exact ⟨a,b⟩
      rw [rest i s]
      exact ⟨(t i s).1, (t i s).2.trans b⟩
    · intro w h wp i hi
      have wu : w u = z := (h _ (mem_insert_self _ _)).trans first
      have wt (j : V) (hj : j ∈ T) : w j = g j :=
        (h j (mem_insert.mpr (Or.inr hj))).trans (rest j hj)
      rcases mem_insert.mp hi with rfl|s
      · have ne : p ≠ v := by
          intro l
          exact out (mem_insert.mpr (Or.inr (l.symm ▸ tail.mem)))
        rw [edge, sum_pair ne, wp, wu, wt v tail.mem, k]
        exact e
      exact d w wt wu i s

lemma RootBroom.eigen {m : ℕ} (H : RootBroom G p m) (hx : 2 ≤ x)
    (he : x = 5/x + pathRatio x m) : ∃ w : V → ℝ, Peak G p x w := by
  obtain ⟨u,A,L,arm,j,k,disj,t,g,leaves⟩ := H
  obtain ⟨f,a,b,c⟩ := arm.assign hx 1 zero_lt_one
  rw [j,mul_one] at a
  let w := fun i => if i=p then 1 else if i ∈ A then f i else 1/x
  have wp : w p = 1 := by simp [w]
  have wa (i : V) (hi : i ∈ A) : w i = f i := by
    have ne : i ≠ p := fun e => arm.parent (e ▸ hi)
    simp [w,ne,hi]
  have wl (i : V) (hi : i ∈ L) : w i = 1/x := by
    have mem : i ∈ univ.erase p := by rw [← t]; exact mem_union.mpr (Or.inr hi)
    simp [w,(mem_erase.mp mem).1, disjoint_right.mp disj hi]
  have pos : 0 < x := by linarith
  have ofNe (i : V) (h : i ≠ p) : i ∈ A ∨ i ∈ L := by
    rw [← mem_union, t]
    exact mem_erase.mpr ⟨h, mem_univ i⟩
  refine ⟨w, ?_, ?_, wp, ?_⟩
  · intro i
    by_cases e : i=p
    · rw [e,wp]; norm_num
    rcases ofNe i e with s|s
    · rw [wa i s]; exact (b i s).1
    rw [wl i s]
    positivity
  · intro i
    by_cases e : i=p
    · rw [e,wp]
    rcases ofNe i e with s|s
    · rw [wa i s]; exact (b i s).2.le
    rw [wl i s]
    exact (div_le_one pos).mpr (by linarith)
  · intro i
    by_cases e : i=p
    · subst i
      have sum : ∑ v ∈ L, w v = 5/x := by
        rw [sum_congr rfl wl, sum_const, nsmul_eq_mul, k, div_eq_mul_one_div (5:ℝ)]
        norm_num
      rw [g, sum_insert (disjoint_left.mp disj arm.mem), wa u arm.mem,
        a, sum, wp, mul_one, add_comm]
      exact he.symm
    rcases ofNe i e with s|s
    · exact c w wa wp i s
    rw [leaves i s, sum_singleton, wp, wl i s, mul_one_div_cancel pos.ne']

end Broom
