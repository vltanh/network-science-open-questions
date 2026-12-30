module

public import MayerRatios.Connected

@[expose] public section

namespace MayerRatios.ShiftRoot

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {ι : Type} {d : ℕ} {f : Space d → ℝ}

def pLin (v : Option ι) (d : ℕ) : (ι → Space d) →ₗ[ℝ] Space d where
  toFun x := pinned x v
  map_add' := by cases v <;> simp [pinned]
  map_smul' := by cases v <;> simp [pinned]

def reroot (p : Option ι) (d : ℕ) : Module.End ℝ (ι → Space d) :=
  LinearMap.pi fun i => pLin (Equiv.swap none p (some i)) d - pLin p d

lemma pinned_reroot (x : ι → Space d) (p v : Option ι) :
    pinned (reroot p d x) v = pinned x (Equiv.swap none p v) - pinned x p := by
  cases v with
  | none => simp [pinned]
  | some i => rfl

lemma reroot_twice (p : Option ι) (x : ι → Space d) : reroot p d (reroot p d x) = x := by
  funext j
  change pinned (reroot p d (reroot p d x)) (some j) = _
  simp only [pinned_reroot,Equiv.swap_apply_self,Equiv.swap_apply_right,sub_sub_sub_cancel_right]
  simp [pinned]

variable [Fintype ι]

lemma preserves (p : Option ι) (d : ℕ) :
    MeasurePreserving (reroot p d) volume volume := by
  let L := reroot p d
  have hL : L.comp L = LinearMap.id := LinearMap.ext (reroot_twice p)
  have det := LinearMap.det_comp L L
  rw [hL,LinearMap.det_id] at det
  have hn : LinearMap.det L ≠ 0 := by intro he; simp [he] at det
  have he : |LinearMap.det L| = 1 := by
    have hab := congrArg (|·|) det
    rw [abs_mul,abs_one] at hab
    nlinarith [abs_nonneg (LinearMap.det L)]
  refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn,abs_inv,he]
  simp

lemma graph_swap (hf : Repulsive f) (p : Option ι) (G : SimpleGraph (Option ι))
    (x : ι → Space d) :
    graphKernel f (G.map (Equiv.swap none p)) (reroot p d x) = graphKernel f G x := by
  let e := (Equiv.swap none p).toEmbedding
  unfold graphKernel
  refine (prod_congr (s₂ := G.edgeFinset.map e.sym2Map) ?_
    (g := bondFactor f (reroot p d x)) (fun _ _ => rfl)).trans ?_
  · rw [← Finset.coe_inj]
    push_cast
    exact G.edgeSet_map e
  rw [prod_map]
  refine prod_congr rfl fun j _ => ?_
  induction j using Sym2.inductionOn with
  | _ a b =>
    change bondFactor f (reroot p d x)
      (Sym2.mk (Equiv.swap none p a) (Equiv.swap none p b)) = _
    rw [bondFactor_mk hf.even,bondFactor_mk hf.even,pinned_reroot,pinned_reroot,
      Equiv.swap_apply_self,Equiv.swap_apply_self,sub_sub_sub_cancel_right]


lemma kernel_swap (hf : Repulsive f) (p : Option ι) (x : ι → Space d) :
    connectedKernel ι f (reroot p d x) = connectedKernel ι f x := by
  let e := Equiv.swap none p
  have hm (G : SimpleGraph (Option ι)) (hG : G ∈ connectedGraphs ι) :
      G.map e ∈ connectedGraphs ι :=
    mem_filter.mpr ⟨mem_univ _,(SimpleGraph.Iso.map e G).connected_iff.mp (mem_filter.mp hG).2⟩
  have inv (G : SimpleGraph (Option ι)) : (G.map e).map e = G := by
    have hh : e ∘ e = id := funext (Equiv.swap_apply_self none p)
    rw [SimpleGraph.map_map,hh,SimpleGraph.map_id]
  symm
  exact sum_bij' (fun G _ => G.map e) (fun G _ => G.map e) hm hm
    (fun G _ => inv G) (fun G _ => inv G) (fun G _ => (graph_swap hf p G x).symm)

lemma coordinate_distinct (ι : Type) [Fintype ι] (i : Fin d) :
    ∀ᵐ x : ι → Space d, Function.Injective (fun v => pinned x v i) := by
  change ∀ᵐ x : ι → Space d, ∀ a b, pinned x a i = pinned x b i → a = b
  apply ae_all_iff.mpr
  intro a
  apply ae_all_iff.mpr
  intro b
  by_cases hab : a = b
  · exact .of_forall fun _ _ => hab
  let L := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
    (pLin (ι := ι) a d - pLin b d)
  have hker : LinearMap.ker L ≠ ⊤ := by
    intro h
    let x := fun k : ι => fun _ : Fin d => if a = some k ∨ a = none then (1:ℝ) else 0
    have he := DFunLike.congr_fun (LinearMap.ker_eq_top.mp h) x
    change pinned x a i - pinned x b i = 0 at he
    cases a <;> cases b <;> simp_all [x,pinned]
  refine ae_iff.mpr (measure_mono_null ?_ (Measure.addHaar_submodule volume _ hker))
  intro x hx
  rw [SetLike.mem_coe,LinearMap.mem_ker]
  change pinned x a i - pinned x b i = 0
  exact sub_eq_zero.mpr (by by_contra he; exact hx (fun h => absurd h he))

end
end MayerRatios.ShiftRoot
