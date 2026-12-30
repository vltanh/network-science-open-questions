module

public import MayerRatios.TestIdentity

@[expose] public section

namespace MayerRatios.Test

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {ι κ : Type} {f g : Space d → ℝ}

private lemma edge_equiv (e : ι ≃ κ) (x : ι → Space d) (y : κ → Space d)
    (he : ∀ i, y (e i) = x i) (hf : Repulsive f) (g : Space d → ℝ) (j : Sym2 (Option ι)) :
    edgeWeight f g y ((Equiv.optionCongr e).toEmbedding.sym2Map j) =
      edgeWeight f g x j := by
  have hp (v : Option ι) : pinned y (Equiv.optionCongr e v) = pinned x v := by
    cases v <;> simp [pinned,he]
  induction j using Sym2.inductionOn with
  | _ a b =>
    change edgeWeight f g y (Sym2.mk (Equiv.optionCongr e a) (Equiv.optionCongr e b)) = _
    rw [edgeWeight,edgeWeight,bondFactor_mk hf.even,bondFactor_mk hf.even,hp,hp]
    congr 1
    cases a with
    | none =>
      cases b with
      | none =>
        have h (s : Type) (z : s → Space d) :
            rootFactor g z (Sym2.mk none none) = 1 := by
          unfold rootFactor
          have ho := Sym2.eq_iff.mp
            (Sym2.mk_fst_out_snd_out (Sym2.mk (none : Option s) none))
          generalize (Sym2.mk (none : Option s) none).out = j at ho ⊢
          rcases j with ⟨a,b⟩
          simp only [or_self] at ho
          rw [Prod.ext (x := (a,b)) (y := (none,none)) ho.1 ho.2]
        exact (h _ _).trans (h _ _).symm
      | some j =>
        rw [Sym2.eq_swap,show Sym2.mk none (some j) = Sym2.mk (some j) none from Sym2.eq_swap]
        simp [factor_eq,he]
    | some i =>
      cases b <;> simp [factor_eq,he]

variable [Fintype ι] [Fintype κ]

lemma kernel_equiv (e : ι ≃ κ) (x : ι → Space d) (y : κ → Space d)
    (he : ∀ i, y (e i) = x i) (hf : Repulsive f) (g : Space d → ℝ) :
    kernel f g y = kernel f g x := by
  let a := Equiv.optionCongr e
  have hm {I J : Type} [Fintype I] [Fintype J] (b : I ≃ J) (G : SimpleGraph (Option I))
      (hG : G ∈ connectedGraphs I) :
      G.map (Equiv.optionCongr b) ∈ connectedGraphs J :=
    mem_filter.mpr ⟨mem_univ _,(SimpleGraph.Iso.map _ G).connected_iff.mp (mem_filter.mp hG).2⟩
  rw [kernel,kernel,Fintype.card_congr e]
  congr 1
  symm
  refine sum_bij' (fun G _ => G.map a) (fun H _ => H.map a.symm) (hm e) (hm e.symm) ?_ ?_ ?_
  · intro G _
    rw [SimpleGraph.map_map,show a.symm ∘ a = id by ext; simp,SimpleGraph.map_id]
  · intro G _
    rw [SimpleGraph.map_map,show a ∘ a.symm = id by ext; simp,SimpleGraph.map_id]
  intro G _
  symm
  refine (prod_congr (s₂ := G.edgeFinset.map a.toEmbedding.sym2Map) ?_
    (g := edgeWeight f g y) (fun _ _ => rfl)).trans ?_
  · rw [← Finset.coe_inj]
    push_cast
    exact G.edgeSet_map a.toEmbedding
  rw [prod_map]
  exact prod_congr rfl fun j _ => edge_equiv e x y he hf g j


lemma norm_kernel (ι : Type) [Fintype ι] (hf : Repulsive f) (hg : Gate g) :
    let n := Fintype.card ι
    (∫ x : ι → Space d, kernel f g x) =
      mass f ^ n * (n.factorial * gated f g n) := by
  intro n
  let e := Fintype.equivFin ι
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin n => Space d) e
  have h : MeasurePreserving E volume volume := volume_measurePreserving_piCongrLeft _ e
  have eq : (∫ x : ι → Space d, kernel f g x) = ∫ y : Fin n → Space d, kernel f g y := by
    rw [← h.integral_comp E.measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun x => (kernel_equiv e x (E x) ?_ hf g).symm)
    exact fun i => Equiv.piCongrLeft_apply_apply (fun _ => Space d) e x i
  rw [eq,(kernel_integral (Fin n) hf hg).2,Fintype.card_fin,gated,tsum_fintype,
    mul_div_cancel₀ _ (show (n.factorial:ℝ) ≠ 0 by positivity)]

lemma block_equiv (e : ι ≃ κ) (x : Option ι → Space d) (y : Option κ → Space d)
    (he : ∀ i, y (Equiv.optionCongr e i) = x i) (hf : Repulsive f) (g : Space d → ℝ) :
    block f g y = block f g x := by
  rw [block,block,← constant,← constant]
  refine congrArg₂ (· * ·) (kernel_equiv e _ _ ?_ hf _) ?_
  · intro i
    rw [show y (some (e i)) = x (some i) from he (some i),show y none = x none from he none]
  unfold hit
  congr 1
  symm
  exact Fintype.prod_equiv (Equiv.optionCongr e) _ _ fun i => by rw [he]

lemma int_block_equiv (e : ι ≃ κ) (hf : Repulsive f) (g : Space d → ℝ) :
    (∫ x : Option ι → Space d, block f g x) = ∫ y : Option κ → Space d, block f g y := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : Option κ => Space d) (Equiv.optionCongr e)
  have h : MeasurePreserving E volume volume :=
    volume_measurePreserving_piCongrLeft _ (Equiv.optionCongr e)
  rw [← h.integral_comp E.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun x => (block_equiv e x (E x) ?_ hf g).symm)
  exact fun i => Equiv.piCongrLeft_apply_apply (fun _ => Space d) (Equiv.optionCongr e) x i

end
end MayerRatios.Test
