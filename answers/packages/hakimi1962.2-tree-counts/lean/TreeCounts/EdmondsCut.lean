module

public import TreeCounts.Slots

@[expose] public section

open Finset
open scoped Classical

namespace TreeCounts.Graph.Slots

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x : E → ℝ}
  {b : V → ℕ} {e : E} {v : V}

variable {Y : Finset (Nodes b E)}

def together (Y : Finset (Nodes b E)) := ∀ s t : Place b, s.1 = t.1 →
  (slot s ∈ Y ↔ slot t ∈ Y)

noncomputable def region (Y : Finset (Nodes b E)) : Finset V :=
  univ.filter fun v => ∀ s : Place b, s.1 = v → slot s ∈ Y

omit [Fintype E] in
lemma in_region (h : together Y) (s : Place b) : s.1 ∈ region Y ↔ slot s ∈ Y := by
  simp only [region,mem_filter,mem_univ,true_and]
  exact ⟨fun ha => ha s rfl,fun hs t he => (h t s he).mpr hs⟩

noncomputable def wire (G : Graph V E) (x : E → ℝ) (Y : Finset (Nodes b E)) (e : E) (i : Bool) :=
  ∑ s : Place b, if slot s ∈ Y ↔ port e i ∈ Y then 0 else arc G x b e i s

noncomputable def toll (G : Graph V E) (x : E → ℝ) (Y : Finset (Nodes b E)) (e : E) :=
  (if port e false ∈ Y ↔ port e true ∈ Y then 0 else 1-x e) + ∑ i, wire G x Y e i

lemma cut_value (G : Graph V E) (x : E → ℝ) (Y : Finset (Nodes b E)) :
    (∑ a ∈ (lift G b).cut Y, mass G x b a) = ∑ e, toll G x Y e := by
  rw [cut,sum_filter]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,toll,wire,
    sum_add_distrib,crosses,lift,mass,port,slot,Sum.elim_inl,Sum.elim_inr]
  congr 1
  · refine sum_congr rfl fun e _ => ?_
    split <;> simp_all
  refine sum_congr rfl fun e _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split <;> simp_all

lemma wire_nn (h : G.Demands x b) (Y : Finset (Nodes b E)) (e : E) (i : Bool) :
    0 ≤ wire G x Y e i := by
  exact sum_nonneg fun s _ => by split; exact le_rfl; exact arc_nn h _ _ _

lemma pair_nn (h : G.Demands x b) (Y : Finset (Nodes b E)) (e : E) :
    0 ≤ if port e false ∈ Y ↔ port e true ∈ Y then 0 else 1-x e := by
  split
  · exact le_rfl
  exact sub_nonneg.mpr (h.bounded _)

lemma toll_nn (h : G.Demands x b) (Y : Finset (Nodes b E)) (e : E) :
    0 ≤ toll G x Y e :=
  add_nonneg (pair_nn h _ _) (sum_nonneg fun _ _ => wire_nn h _ _ _)

lemma wire_lower (h : G.Demands x b) (e : E) (i : Bool) (s : Place b)
    (hs : ¬ (slot s ∈ Y ↔ port e i ∈ Y)) :
    arc G x b e i s ≤ wire G x Y e i := by
  unfold wire
  let f (u : Place b) := if slot u ∈ Y ↔ port e i ∈ Y then 0 else arc G x b e i u
  have hn (u : Place b) : 0 ≤ f u := by
    unfold f
    split
    · exact le_rfl
    exact arc_nn h _ _ _
  have ha := single_le_sum (f := f) (fun u _ => hn u) (mem_univ s)
  exact (show arc G x b e i s = f s from (ite_eq_right hs).symm).trans_le ha

lemma split_cut (h : G.Demands x b) (hs : ¬together Y) :
    1 ≤ ∑ a ∈ (lift G b).cut Y, mass G x b a := by
  unfold together at hs
  obtain ⟨s,hs⟩ := not_forall.mp hs
  obtain ⟨t,hs⟩ := not_forall.mp hs
  obtain ⟨hst,hd⟩ := not_imp.mp hs
  rw [cut_value,← slot_mass h s]
  apply sum_le_sum
  intro e _
  apply le_add_of_nonneg_of_le (pair_nn h Y e)
  apply sum_le_sum
  intro i _
  by_cases hu : slot s ∈ Y ↔ port e i ∈ Y
  · have hx : ¬ (slot t ∈ Y ↔ port e i ∈ Y) := fun hh => hd (hu.trans hh.symm)
    have he : arc G x b e i s = arc G x b e i t := by simp [arc,hst]
    rw [he]
    exact wire_lower h e i t hx
  exact wire_lower h e i s hu

lemma wire_value (h : G.Demands x b) (ht : together Y) (e : E) (i : Bool) :
    wire G x Y e i = if owner G e i ∈ region Y ↔ port e i ∈ Y then 0 else x e := by
  rw [← arc_sum h e i]
  conv_rhs => arg 2; rw [← sum_const_zero (s := (univ : Finset (Place b))) (M := ℝ)]
  rw [← sum_ite_irrel]
  refine sum_congr rfl fun s _ => ?_
  by_cases he : owner G e i = s.1
  · simp only [he,in_region ht]
  simp [arc,he]

end TreeCounts.Graph.Slots
