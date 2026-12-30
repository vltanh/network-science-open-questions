module

public import MayerRatios.Pressure
public import MayerRatios.Canon

@[expose] public section

namespace MayerRatios.Region

open Finset Graft MeasureTheory
open scoped Classical
noncomputable section

variable {ι κ : Type} {d : ℕ} {f : Space d → ℝ} {D E : Set (Space d)}

def pairs (ι : Type) [Fintype ι] := (⊤ : SimpleGraph ι).edgeFinset

lemma pair_subset [Fintype ι] [Fintype κ] (e : κ ↪ ι) :
    (pairs κ).map e.sym2Map ⊆ pairs ι := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  induction j using Sym2.ind with
  | _ a b =>
    simp only [pairs,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,SimpleGraph.top_adj,
      Function.Embedding.sym2Map_apply,Sym2.map_mk] at hj ⊢
    exact e.injective.ne hj

lemma pair_weight [Fintype κ] (hf : Repulsive f) (e : κ ↪ ι) (x : ι → Space d) :
    (∏ i ∈ (pairs κ).map e.sym2Map, (1 + Canon.pair f x i)) = boltzmann f (x ∘ e) := by
  rw [prod_map,Canon.boltzmann_product]
  exact prod_congr rfl fun j _ => congrArg (1 + ·) (Canon.pair_map hf e _ _ (fun _ => rfl) j)

lemma pair_disjoint {σ : Type} [Fintype σ] [Fintype κ] (e : κ ↪ ι) (g : σ ↪ ι)
    (h : ∀ a b, g b ≠ e a) :
    Disjoint ((pairs κ).map e.sym2Map) ((pairs σ).map g.sym2Map) := by
  refine disjoint_left.mpr fun i hi hi' => ?_
  obtain ⟨a,_,rfl⟩ := mem_map.mp hi
  obtain ⟨b,_,he⟩ := mem_map.mp hi'
  induction a using Sym2.ind with
  | _ u v =>
    induction b using Sym2.ind with
    | _ w z =>
      rw [Function.Embedding.sym2Map_apply,Function.Embedding.sym2Map_apply,Sym2.map_mk,
        Sym2.map_mk] at he
      rcases Sym2.eq_iff.mp he with ⟨hp,_⟩ | ⟨hp,_⟩ <;> exact h _ _ hp

lemma pair_bound (hf : Repulsive f) (x : ι → Space d) (j : Sym2 ι) :
    0 ≤ 1 + Canon.pair f x j ∧ 1 + Canon.pair f x j ≤ 1 := by
  rw [Canon.pair,← sub_eq_add_neg]
  exact ⟨sub_nonneg.mpr (hf.le_one _),sub_le_self _ (hf.nonneg _)⟩

variable [Fintype ι]

/-- Removing pairs that cross the label partition can only increase the weight. -/
lemma discard (hf : Repulsive f) (s : Finset ι) (x : ι → Space d) :
    boltzmann f x ≤ boltzmann f (x ∘ (Subtype.val : Branch s → ι)) *
      boltzmann f (x ∘ (Subtype.val : Trunk s → ι)) := by
  let e : Branch s ↪ ι := Function.Embedding.subtype _
  let g : Trunk s ↪ ι := Function.Embedding.subtype _
  have hd := pair_disjoint e g (fun a b he =>
    b.property ((show b.val = a.val from he).symm ▸ a.property))
  have hs := union_subset (pair_subset e) (pair_subset g)
  have he := pair_weight hf e x
  have hg := pair_weight hf g x
  change boltzmann f x ≤ boltzmann f (x ∘ e) * boltzmann f (x ∘ g)
  rw [← he,← hg,← prod_union hd,Canon.boltzmann_product]
  refine le_trans (le_of_eq (prod_sdiff hs).symm) ?_
  exact mul_le_of_le_one_left (prod_nonneg fun j _ => (pair_bound hf x j).1)
    (prod_le_one₀ (fun j _ => (pair_bound hf x j).1) fun j _ => (pair_bound hf x j).2)

def assignment (f : Space d → ℝ) (D E : Set (Space d)) (s : Finset ι) (x : ι → Space d) :=
  Canon.gas f D (x ∘ (Subtype.val : Branch s → ι)) *
    Canon.gas f E (x ∘ (Subtype.val : Trunk s → ι))

lemma assignment_nonneg (hf : Repulsive f) (D E : Set (Space d)) (s : Finset ι)
    (x : ι → Space d) : 0 ≤ assignment f D E s x :=
  mul_nonneg (mul_nonneg (Canon.inside_nonneg _ _) (Canon.boltzmann_range hf _).1)
    (mul_nonneg (Canon.inside_nonneg _ _) (Canon.boltzmann_range hf _).1)

lemma covers {x : ι → Space d} (h : ∀ i, x i ∈ D) : inside D x = 1 :=
  prod_eq_one fun i _ => Set.indicator_of_mem (h i) _

/-- All assignments have nonnegative weight. Choosing D whenever possible covers the overlap. -/
lemma gas_le_sum (hf : Repulsive f) (D E : Set (Space d)) (x : ι → Space d) :
    Canon.gas f (D ∪ E) x ≤ ∑ s : Finset ι, assignment f D E s x := by
  have hp := fun s (_ : s ∈ univ) => assignment_nonneg hf D E s x
  by_cases h : ∀ i, x i ∈ D ∪ E
  · let s := univ.filter fun j => x j ∈ D
    have h₁ : ∀ i : Branch s, (x ∘ Subtype.val) i ∈ D := fun i => (mem_filter.mp i.property).2
    have h₂ : ∀ i : Trunk s, (x ∘ Subtype.val) i ∈ E := fun i =>
      (h i.val).resolve_left (fun he => i.property (mem_filter.mpr ⟨mem_univ _,he⟩))
    refine le_trans ?_ (single_le_sum hp (mem_univ s))
    rw [Canon.gas,assignment,Canon.gas,Canon.gas,covers h,covers h₁,covers h₂,one_mul,one_mul,one_mul]
    exact discard hf s x
  obtain ⟨i,hi⟩ := not_forall.mp h
  have hz : inside (D ∪ E) x = 0 := prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)
  rw [Canon.gas,hz,zero_mul]
  exact sum_nonneg hp

end
end MayerRatios.Region
