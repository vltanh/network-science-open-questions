module

public import Broom.ForkGap

@[expose] public section
open Finset
open SimpleGraph
noncomputable section

namespace Broom

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {o a b u v : V} {w : V → ℝ} {x : ℝ}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma crossing (C : G.Connected) {T : Finset V} (h : T.Nonempty) (ho : o ∉ T) :
    ∃ a ∈ T, ∃ b ∉ T, G.Adj a b := by
  have step {a b : V} (path : G.Walk a b) (ha : a ∈ T) (hb : b ∉ T) :
      ∃ r ∈ T, ∃ s ∉ T, G.Adj r s := by
    induction path with
    | nil => exact False.elim (hb ha)
    | @cons a r b e _ ih =>
      by_cases hr : r ∈ T
      · exact ih hr hb
      exact ⟨a,ha,r,hr,e⟩
  obtain ⟨a,ha⟩ := h
  obtain ⟨p⟩ := C a o
  exact step p ha ho

/-- The vertices beyond the immediate neighbors of the root. -/
def deepLayer (G : SimpleGraph V) [DecidableRel G.Adj] (o : V) :=
  univ.erase o \ G.neighborFinset o

lemma mem_deepLayer : v ∈ deepLayer G o ↔ v ≠ o ∧ ¬G.Adj o v := by
  simp [deepLayer]

lemma deepLayer_card (G : SimpleGraph V) [DecidableRel G.Adj] (o : V) :
    #(deepLayer G o) = Fintype.card V - 1 - G.degree o := by
  have a : G.neighborFinset o ⊆ univ.erase o :=
    fun _ h => mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp h).symm.ne, mem_univ _⟩
  rw [deepLayer, card_sdiff_of_subset a, card_erase_of_mem (mem_univ o), card_univ,
    card_neighborFinset_eq_degree]

lemma Peak.deepMass (E : Peak G o x w) :
    ∑ v ∈ deepLayer G o, w v = (∑ v, w v) - 1 - x := by
  have a : G.neighborFinset o ⊆ univ.erase o :=
    fun _ h => mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp h).symm.ne, mem_univ _⟩
  have b := sum_sdiff (f := w) a
  rw [sum_erase_eq_sub (mem_univ o), E.root, E.first] at b
  exact eq_sub_of_add_eq b

lemma Peak.pairBound (E : Peak G o x w) (ha : G.Adj v a) (hb : G.Adj v b)
    (ne : a ≠ b) : w a + w b ≤ x*w v := by
  have s : ({a,b} : Finset V) ⊆ G.neighborFinset v :=
    insert_subset ((G.mem_neighborFinset _ _).mpr ha)
      (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr hb))
  have h := sum_le_sum_of_subset_of_nonneg s (fun z _ _ => (E.pos z).le)
  rwa [sum_pair ne, E.equation] at h

lemma Peak.pairStep (E : Peak G o x w) (hx : x ≤ 2501/1000) (ha : G.Adj v a)
    (hb : G.Adj v b) (ne : a ≠ b) : 399/1000 * (w a + w b) ≤ w v := by
  linarith only [E.pairBound ha hb ne, mul_le_mul_of_nonneg_right hx (E.pos v).le, E.pos v]

private lemma secondWeight (E : Peak G o x w) (hx : x ≤ 2501/1000)
    (hu : G.Adj o u) (e : G.Adj u v) (hv : v ∈ deepLayer G o) :
    189/1000 ≤ w v := by
  linarith only [E.stepBound hx e, E.pairStep hx hu.symm e (mem_deepLayer.mp hv).1.symm,
    E.root]

private lemma deepTransition (E : Peak G o x w) (C : G.Connected)
    (hx : x ≤ 2501/1000) (hm : ∑ z ∈ deepLayer G o, w z ≤ 502/1000)
    (hn : 3 ≤ #(deepLayer G o)) :
    ∃ u v t, G.Adj o u ∧ v ∈ deepLayer G o ∧ t ∈ deepLayer G o ∧
      G.Adj u v ∧ G.Adj v t ∧ ∀ a, G.Adj o a → ¬G.Adj a t := by
  classical
  let T := (deepLayer G o).filter (fun z => ∀ a, G.Adj o a → ¬G.Adj a z)
  have t : T.Nonempty := by
    by_contra h
    have b (v : V) (hv : v ∈ deepLayer G o) : 189/1000 ≤ w v := by
      by_contra! l
      exact h ⟨v, mem_filter.mpr ⟨hv, fun _ hu e => l.not_ge (secondWeight E hx hu e hv)⟩⟩
    have z := sum_le_sum b
    rw [sum_const, nsmul_eq_mul] at z
    have c : (3:ℝ) ≤ #(deepLayer G o) := by exact_mod_cast hn
    linarith
  obtain ⟨a,ha,b,hb,e⟩ := crossing C t (o := o)
    (fun h => (mem_deepLayer.mp (mem_filter.mp h).1).1 rfl)
  obtain ⟨m,k⟩ := mem_filter.mp ha
  have d : b ∈ deepLayer G o := mem_deepLayer.mpr ⟨fun eq =>
    (mem_deepLayer.mp m).2 (eq ▸ e.symm), fun f => k b f e.symm⟩
  have notAll : ¬∀ u, G.Adj o u → ¬G.Adj u b := fun c => hb (mem_filter.mpr ⟨d,c⟩)
  push Not at notAll
  obtain ⟨u,hu,e'⟩ := notAll
  exact ⟨u,b,a,hu,d,m,e',e.symm,k⟩

/-- The root weight and total mass force a unique edge from the first layer
to all deeper vertices. -/
lemma Peak.uniqueDeepEdge (E : Peak G o x w) (C : G.Connected)
    (hx : x ≤ 2501/1000) (hm : ∑ z ∈ deepLayer G o, w z ≤ 502/1000)
    (hn : 3 ≤ #(deepLayer G o)) :
    ∃ u v, G.Adj o u ∧ v ∈ deepLayer G o ∧ G.Adj u v ∧ 49/100 ≤ w u ∧
      ∀ a b, G.Adj o a → b ∈ deepLayer G o → G.Adj a b → a = u ∧ b = v := by
  obtain ⟨u,v,t,hu,hv,ht,e,f,far⟩ := deepTransition E C hx hm hn
  have ne : ∀ a, G.Adj o a → a ≠ t := fun _ h eq => (mem_deepLayer.mp ht).2 (eq ▸ h)
  have y := E.pairStep hx hu.symm e (mem_deepLayer.mp hv).1.symm
  have z := E.pairStep hx e.symm f (ne _ hu)
  have l := E.stepBound hx f
  have c : 233/1000 ≤ w v := by linarith only [y,z,l,E.root]
  refine ⟨u,v,hu,hv,e,by linarith only [c,y,E.root],?_⟩
  intro a b ha hb g
  have bv : b = v := by
    by_contra q
    have r : b ≠ t := fun eq => far a ha (eq ▸ g)
    have s : ({b,v,t}:Finset V) ⊆ deepLayer G o :=
      insert_subset hb (insert_subset hv (singleton_subset_iff.mpr ht))
    have d := sum_le_sum_of_subset_of_nonneg s (fun i _ _ => (E.pos i).le)
    rw [sum_insert (by simp [q,r] : b ∉ ({v,t}:Finset V)), sum_pair f.ne] at d
    linarith only [d,hm,c,l,secondWeight E hx ha g hb]
  subst b
  refine ⟨?_,rfl⟩
  by_contra q
  have s : ({v,t}:Finset V) ⊆ deepLayer G o :=
    insert_subset hv (singleton_subset_iff.mpr ht)
  have d := sum_le_sum_of_subset_of_nonneg s (fun i _ _ => (E.pos i).le)
  rw [sum_pair f.ne] at d
  have a1 := E.pairStep hx ha.symm g (mem_deepLayer.mp hv).1.symm
  have a2 := E.pairStep hx g.symm e.symm q
  linarith only [d,hm,a1,a2,y,l,E.root]

end Broom
