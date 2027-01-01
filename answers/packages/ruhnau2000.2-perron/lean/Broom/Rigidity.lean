module

public import Broom.Peak

@[expose] public section
open Finset
noncomputable section

namespace Broom

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {o p u : V} {f : V → V} {T B R : Finset V} {w : V → ℝ} {x : ℝ}

lemma Handle.mem (H : Handle G p u T) : u ∈ T := by
  cases H with
  | tip => exact mem_singleton_self _
  | step => exact mem_insert_self _ _

lemma Handle.parent (H : Handle G p u T) : p ∉ T := by
  cases H with
  | tip a _ => simpa using a
  | step a _ _ _ => exact a

lemma Handle.ne (H : Handle G p u T) : p ≠ u := by
  intro h
  exact H.parent (h.symm ▸ H.mem)

lemma Rooting.path (W : Rooting G o f) (E : Peak G o x w) (hx : 2 ≤ x)
    (H : Below o f p T) (hT : T.Nonempty)
    (e : pathRatio x #T * w p = ∑ v ∈ children f p T, w v) :
    ∃ u, children f p T = {u} ∧ Handle G p u T := by
  induction T using Finset.strongInductionOn generalizing p with
  | _ T ih =>
    obtain ⟨u,B,R,D⟩ := W.split H hT
    have b := D.lower W H E hx
    have c := W.firstBound E hx D.rest
    rw [D.card, D.layerSum] at e
    have empty : R = ∅ := by
      by_contra h
      have d := strictMerge (pathRatio x) rfl (pathIncrements x hx).2.2.1 (#B+1) #R
        (by omega) (card_pos.mpr (ne_empty_iff_nonempty.mp h))
      linarith [mul_lt_mul_of_pos_right d (E.pos p)]
    subst R
    have all : T = insert u B := by simpa using D.all
    have a : pathRatio x (#B+1)*w p = w u := by simpa [children] using e
    obtain ⟨g,t⟩ := D.tight W H E hx a
    refine ⟨u, by simpa [children] using D.first, ?_⟩
    rw [all]
    rcases eq_empty_or_nonempty B with rfl|b
    · exact Handle.tip (fun ne => H.outside (ne.symm ▸ D.mem)) (by simpa [children] using g)
    obtain ⟨v,k,Tail⟩ := ih B D.smallB D.branch b t
    rw [k] at g
    exact Handle.step (by rw [← all]; exact H.outside) D.branch.outside g Tail

lemma Split.arm (D : Split o f p T u B R) (W : Rooting G o f)
    (H : Below o f p T) (E : Peak G o x w) (hx : 2 ≤ x)
    (e : pathRatio x (#B+1)*w p = w u) :
    Handle G p u (insert u B) := by
  obtain ⟨g,t⟩ := D.tight W H E hx e
  have out : p ∉ insert u B := notMem_mono (insert_subset D.mem D.smallB.1) H.outside
  rcases eq_empty_or_nonempty B with rfl|b
  · exact Handle.tip (by simpa using out) (by simpa [children] using g)
  obtain ⟨v,k,Tail⟩ := W.path E hx D.branch b t
  rw [k] at g
  exact Handle.step out D.branch.outside g Tail

private def layerMinimum (x : ℝ) (f : V → V) (p : V) (T : Finset V) :=
  (#(children f p T) : ℝ)*pathRatio x 1 +
    gain (pathRatio x) (#T - #(children f p T))

private lemma layerBound (W : Rooting G o f) (E : Peak G o x w) (hx : 2 ≤ x)
    (H : Below o f o T) : layerMinimum x f o T ≤ ∑ v ∈ children f o T, w v := by
  obtain ⟨a,b⟩ := pathProfile x hx
  have t := (costs x _ _ (fun _ => 0) a b.antitone (by intro i j; norm_num) rfl
    (fun i => mul_nonneg (a.rp (i+1)) (a.hp i)) _ _ _ _ _ (W.forest E le_rfl H)).1
  rwa [E.root, mul_one] at t

private lemma tightSplit (D : Split o f o T u B R) (W : Rooting G o f)
    (H : Below o f o T) (E : Peak G o x w) (hx : 2 ≤ x)
    (e : layerMinimum x f o T = ∑ v ∈ children f o T, w v) :
    pathRatio x (#B+1)*w o = w u ∧
    layerMinimum x f o R = ∑ v ∈ children f o R, w v ∧
    (B.Nonempty → #R = #(children f o R)) := by
  have m := D.lower W H E hx
  have n := layerBound W E hx D.rest
  have gh := (pathProfile x hx).2
  have g0 : gain (pathRatio x) 0 = 0 := by simp [gain]
  have a := merge _ g0 gh.antitone #B (#R - #(children f o R))
  unfold layerMinimum at e n ⊢
  rw [D.deeperCard, D.layerCard, Nat.cast_add_one, D.layerSum] at e
  rw [E.root] at m ⊢
  refine ⟨by unfold gain at *; linarith, by unfold gain at *; linarith, ?_⟩
  intro hB
  have r := childCount f o R
  by_contra h
  have b := strictMerge _ g0 gh #B (#R - #(children f o R)) (card_pos.mpr hB) (by omega)
  unfold gain at *
  linarith


private lemma leafForest (W : Rooting G o f) (E : Peak G o x w)
    (hx : 2 ≤ x) (H : Below o f o T)
    (e : layerMinimum x f o T = ∑ v ∈ children f o T, w v)
    (k : #T = #(children f o T)) : ∀ v ∈ T, G.neighborFinset v = {o} := by
  have eq := eq_of_subset_of_card_le (childrenSubset f o T) k.le
  have a (v : V) (hv : v ∈ T) : o ∈ G.neighborFinset v := by
    have b := W.adj v (H.inside v hv).1
    have h : f v = o := (mem_filter.mp (show v ∈ children f o T by rwa [eq])).2
    rw [h] at b
    exact (G.mem_neighborFinset v o).mpr b
  have b (v : V) (hv : v ∈ T) : 1 ≤ x*w v := by
    have p := single_le_sum (f := w) (fun i _ => (E.pos i).le) (a v hv)
    rwa [E.root,E.equation] at p
  have u : ∑ _v ∈ T, (1:ℝ) = ∑ v ∈ T, x*w v := by
    unfold layerMinimum at e
    rw [eq, Nat.sub_self, show gain (pathRatio x) 0 = 0 by simp [gain], add_zero,
      show pathRatio x 1 = 1/x by simp [pathRatio]] at e
    rw [sum_const, nsmul_eq_mul, mul_one, ← mul_sum, ← e]
    have p : 0 < x := by linarith
    field_simp
  intro v hv
  apply E.equalSet (singleton_subset_iff.mpr (a v hv))
  rw [sum_singleton, E.root, E.equation]
  exact (sum_eq_sum_iff_of_le b).mp u v hv

private lemma rootShape (W : Rooting G o f) (E : Peak G o x w) (hx : 2 ≤ x)
    (H : Below o f o T) (hT : #(children f o T) < #T)
    (e : layerMinimum x f o T = ∑ v ∈ children f o T, w v) :
    ∃ (u : V) (A L : Finset V), Handle G o u A ∧ Disjoint A L ∧ T = A ∪ L ∧
      children f o T = insert u L ∧ ∀ v ∈ L, G.neighborFinset v = {o} := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    obtain ⟨u,B,R,D⟩ := W.split H (card_pos.mp (by omega))
    obtain ⟨b,r,z⟩ := tightSplit D W H E hx e
    have arm := D.arm W H E hx b
    rcases eq_empty_or_nonempty B with rfl|bn
    · have l : #(children f o R) < #R := by
        rw [D.layerCard, D.card, card_empty] at hT
        omega
      obtain ⟨v,A,L,ha,d,t,g,leaves⟩ := ih R D.smallR D.rest l r
      have s : G.neighborFinset u = {o} := by
        simpa [children] using (D.tight W H E hx b).1
      have no : u ∉ A := by
        intro a
        exact D.notR (t.symm ▸ (mem_union.mpr (Or.inl a) : u ∈ A ∪ L))
      refine ⟨v,A,insert u L,ha, disjoint_insert_right.mpr ⟨no,d⟩, ?_, ?_, ?_⟩
      · rw [D.all, empty_union, t, union_insert]
      · rw [D.first, g, Finset.insert_comm]
      · intro i hi
        rcases mem_insert.mp hi with rfl|a
        · exact s
        exact leaves i a
    · have k := z bn
      refine ⟨u,insert u B,R,arm,disjoint_insert_left.mpr ⟨D.notR,D.disj⟩, ?_, ?_,
        leafForest W E hx D.rest r k⟩
      · rw [D.all, insert_union]
      · rw [D.first, eq_of_subset_of_card_le (childrenSubset _ _ _) k.le]

lemma Peak.broomOfEquation (E : Peak G o x w) (C : G.Connected)
    (hx : 2 ≤ x) (hn : 9 ≤ Fintype.card V) (d : G.degree o = 6)
    (he : x = 5/x + pathRatio x (Fintype.card V - 6)) :
    RootBroom G o (Fintype.card V - 6) := by
  obtain ⟨f,W⟩ := rootingExists C o
  have first := W.firstLayer C
  have c : #(children f o (univ.erase o)) = 6 := by
    rw [first, card_neighborFinset_eq_degree, d]
  have k : #(univ.erase o) = Fintype.card V - 1 := by
    rw [card_erase_of_mem (mem_univ o), card_univ]
  have e : layerMinimum x f o (univ.erase o) = ∑ v ∈ children f o (univ.erase o), w v := by
    rw [layerMinimum, c, k, first, E.first, gain,
      show Fintype.card V-1-6+1 = Fintype.card V-6 by omega,
      show pathRatio x 1 = 1/x by simp [pathRatio]]
    norm_num
    rw [div_eq_mul_inv (5:ℝ)] at he
    linarith
  obtain ⟨u,A,L,arm,disj,t,g,leaves⟩ :=
    rootShape W E hx (wholeBelow o f) (by omega) e
  have no : u ∉ L := disjoint_left.mp disj arm.mem
  have v := c
  rw [g, card_insert_of_notMem no] at v
  have a : #A = Fintype.card V-6 := by
    rw [t, card_union_of_disjoint disj] at k
    omega
  exact ⟨u,A,L,arm,a,by omega,disj,t.symm,first.symm.trans g,leaves⟩


lemma Handle.weights (H : Handle G p u T) (E : Peak G o x w) (hx : 2 ≤ x) :
    w u = pathRatio x #T * w p ∧ ∑ v ∈ T, w v = pathMass x #T * w p := by
  induction H with
  | @tip p u _ leaf =>
    have a := E.equation u
    rw [leaf, sum_singleton] at a
    have e : w u = pathRatio x 1 * w p := by
      rw [a, show pathRatio x 1=1/x by simp [pathRatio]]
      have z : 0 < x := by linarith
      field_simp
    rw [card_singleton, sum_singleton, pathMass, pathMass, add_zero, mul_one]
    exact ⟨e,e⟩
  | @step p u v T out hu edge rest ih =>
    obtain ⟨b,c⟩ := ih
    have ne : p ≠ v := by
      intro h
      exact out (mem_insert.mpr (Or.inr (h.symm ▸ rest.mem)))
    have a := E.equation u
    rw [edge, sum_insert (by simpa using ne : p ∉ ({v}:Finset V)), sum_singleton, b] at a
    have e : w u = pathRatio x (#T+1) * w p := by
      have z : w p = (x-pathRatio x #T)*w u := by linarith
      rw [z, ← mul_assoc, ratioStep hx, one_mul]
    rw [card_insert_of_notMem hu, sum_insert hu, c, e, pathMass]
    exact ⟨rfl, by ring⟩

lemma RootBroom.degree {m : ℕ} (H : RootBroom G o m) : G.degree o = 6 := by
  obtain ⟨u,A,L,arm,_,k,d,_,e,_⟩ := H
  rw [← card_neighborFinset_eq_degree, e, card_insert_of_notMem (disjoint_left.mp d arm.mem), k]

lemma RootBroom.mass {m : ℕ} (H : RootBroom G o m) (E : Peak G o x w) (hx : 2 ≤ x) :
    x = 5/x + pathRatio x m ∧ pathCost m x = ∑ v, w v := by
  obtain ⟨u,A,L,arm,j,k,d,t,g,leaves⟩ := H
  have l : ∑ v ∈ L, w v = 5/x := by
    calc
      _ = ∑ _v ∈ L, 1/x := by
        apply sum_congr rfl
        intro v hv
        have z := E.equation v
        rw [leaves v hv, sum_singleton, E.root] at z
        exact (eq_div_iff (by linarith : x ≠ 0)).mpr (by linarith)
      _ = _ := by rw [sum_const, nsmul_eq_mul, k, div_eq_mul_one_div (5:ℝ)]; norm_num
  obtain ⟨r,h⟩ := arm.weights E hx
  rw [j, E.root, mul_one] at r h
  have f := E.first
  rw [g, sum_insert (disjoint_left.mp d arm.mem), r, l] at f
  have z := sum_erase_add univ w (mem_univ o)
  rw [← t, sum_union d, E.root, h, l] at z
  rw [pathCost,pathDeep]
  exact ⟨by linarith, by linarith⟩


/-- The sharp mass inequality and equality characterization on connected graphs
from order nine onward. See `thm:main`. -/
theorem graphBroom {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ)
    (E : Peak G o x w) (hn : 9 ≤ Fintype.card V)
    (μ : ℝ) (hm : 2 ≤ μ) (he : μ = 5/μ + pathRatio μ (Fintype.card V - 6)) :
    pathCost (Fintype.card V - 6) μ ≤ ∑ v, w v ∧
    (pathCost (Fintype.card V - 6) μ = ∑ v, w v ↔ RootBroom G o (Fintype.card V - 6)) := by
  have r := graphRootData G C o x w E (by omega)
  have z := broomOptimum _ _ _ _ r hn μ hm he
  refine ⟨z.1, ?_⟩
  constructor
  · intro e
    obtain ⟨d,h⟩ := z.2 e
    subst x
    exact E.broomOfEquation C hm hn d he
  · intro b
    have q := r.square
    rw [b.degree] at q
    norm_num at q
    have hx : 2 ≤ x := by nlinarith [r.pos]
    obtain ⟨g,t⟩ := b.mass E hx
    obtain ⟨y,_,_,_,unique⟩ := degreeSixRoot (Fintype.card V-6) (by omega)
    rw [(unique μ hm he).trans (unique x hx g).symm]
    exact t

end Broom
