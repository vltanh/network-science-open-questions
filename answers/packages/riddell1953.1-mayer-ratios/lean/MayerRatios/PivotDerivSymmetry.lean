module

public import MayerRatios.PivotDerivTerms

@[expose] public section

namespace MayerRatios.Variation.Flux

open Filter Topology Finset MeasureTheory ShiftRoot
open scoped Classical
noncomputable section

variable {d : ℕ} {ι : Type} {f h : Space d → ℝ}

private lemma bond_swap (hf : ∀ y, f (-y) = f y) (p : Option ι) (x : ι → Space d)
    (e : Sym2 (Option ι)) :
    bondFactor f (reroot p d x) ((Equiv.swap none p).toEmbedding.sym2Map e) =
      bondFactor f x e := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    change bondFactor f (reroot p d x)
      (Sym2.mk (Equiv.swap none p a) (Equiv.swap none p b)) = _
    rw [bondFactor_mk hf,bondFactor_mk hf,pinned_reroot,pinned_reroot,
      Equiv.swap_apply_self,Equiv.swap_apply_self,sub_sub_sub_cancel_right]

variable [Fintype ι]

omit [Fintype ι] in
private lemma mark_swap (hf : ∀ y, f (-y) = f y) (hh : ∀ y, h (-y) = h y)
    (p : Option ι) (x : ι → Space d) (e : Sym2 (Option ι))
    (s r : Finset (Sym2 (Option ι))) (hs : r = s.map (Equiv.swap none p).toEmbedding.sym2Map) :
    let j := (Equiv.swap none p).toEmbedding.sym2Map e
    (if e ∈ s then bondFactor h x e * ∏ b ∈ s.erase e, bondFactor f x b else 0) =
      if j ∈ r then bondFactor h (reroot p d x) j *
        ∏ b ∈ r.erase j, bondFactor f (reroot p d x) b else 0 := by
  dsimp only
  simp only [hs,Finset.mem_map',← map_erase,prod_map,bond_swap hh,bond_swap hf]

private lemma pivot_swap (hf : ∀ y, f (-y) = f y) (hh : ∀ y, h (-y) = h y)
    (p : Option ι) (x : ι → Space d) (e : Sym2 (Option ι)) :
    pivot f h e x =
      pivot f h ((Equiv.swap none p).toEmbedding.sym2Map e) (reroot p d x) := by
  let a := Equiv.swap none p
  have hm (G : SimpleGraph (Option ι)) (hG : G ∈ connectedGraphs ι) :
      G.map a ∈ connectedGraphs ι :=
    mem_filter.mpr ⟨mem_univ _,(SimpleGraph.Iso.map a G).connected_iff.mp (mem_filter.mp hG).2⟩
  have inv (G : SimpleGraph (Option ι)) : (G.map a).map a = G := by
    have ha : a ∘ a = id := funext (Equiv.swap_apply_self none p)
    rw [SimpleGraph.map_map,ha,SimpleGraph.map_id]
  rw [pivot,pivot]
  congr 1
  refine sum_bij' (fun G _ => G.map a) (fun G _ => G.map a) hm hm
    (fun G _ => inv G) (fun G _ => inv G) ?_
  intro G _
  refine mark_swap hf hh p x e _ _ ?_
  rw [← Finset.coe_inj]
  push_cast
  exact G.edgeSet_map a.toEmbedding

private lemma exchange (hf : ∀ y, f (-y) = f y) (hh : ∀ y, h (-y) = h y)
    (p a b : Option ι) :
    (∫ x, pivot f h (Sym2.mk a b) x) =
      ∫ x, pivot f h (Sym2.mk (Equiv.swap none p a) (Equiv.swap none p b)) x := by
  have hs := preserves p d
  let E : (ι → Space d) ≃ᵐ (ι → Space d) :=
    { toFun := reroot p d
      invFun := reroot p d
      left_inv := reroot_twice p
      right_inv := reroot_twice p
      measurable_toFun := hs.measurable
      measurable_invFun := hs.measurable }
  have hm : MeasurableEmbedding (reroot p d) := E.measurableEmbedding
  rw [← hs.integral_comp hm (pivot f h (Sym2.mk (Equiv.swap none p a) (Equiv.swap none p b)))]
  exact integral_congr_ae (.of_forall fun x => pivot_swap hf hh p x (Sym2.mk a b))

private lemma rooted_edge (hf : ∀ y, f (-y) = f y) (hh : ∀ y, h (-y) = h y)
    (b q : Option ι) (hb : b ≠ none) (hq : q ≠ none) :
    (∫ x, pivot f h (Sym2.mk none b) x) =
      ∫ x, pivot f h (Sym2.mk none q) x := by
  by_cases h : b = q
  · rw [h]
  rw [exchange hf hh q none b,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hb h,
    exchange hf hh b q b,Equiv.swap_apply_of_ne_of_ne hq (Ne.symm h),
    Equiv.swap_apply_right,Sym2.eq_swap]

lemma all_equal (hf : ∀ y, f (-y) = f y) (hh : ∀ y, h (-y) = h y)
    (q : Option ι) (hq : q ≠ none) (e : Sym2 (Option ι)) (he : e ∈ pairs ι) :
    (∫ x, pivot f h e x) = ∫ x, pivot f h (Sym2.mk none q) x := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    unfold pairs at he
    rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,SimpleGraph.top_adj] at he
    rw [exchange hf hh a a b,Equiv.swap_apply_right]
    refine rooted_edge hf hh _ _ ?_ hq
    intro hb
    exact he ((Equiv.swap none a).injective ((Equiv.swap_apply_right none a).trans hb.symm))

end
end MayerRatios.Variation.Flux
