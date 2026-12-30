module

public import MayerRatios.Positive

@[expose] public section

namespace MayerRatios.Surface

open Finset Graft Region MeasureTheory Physical
open scoped Classical
noncomputable section

variable {ι κ : Type} {d : ℕ} {f : Space d → ℝ} {D E : Set (Space d)}

lemma mapped [Fintype κ] (e : κ ↪ ι) (u v : κ) (h : e u ≠ e v) :
    s(e u, e v) ∈ (pairs κ).map e.sym2Map := by
  refine mem_map.mpr ⟨s(u,v),?_,by simp⟩
  simp only [pairs,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,SimpleGraph.top_adj]
  exact fun he => h (congrArg e he)

variable [Fintype ι]

/-- Pairs crossing a separated partition have unit Boltzmann factor. -/
lemma split_weight (hf : Repulsive f) (hX : ∀ u ∈ D, ∀ v ∈ E, f (u-v) = 0)
    (s : Finset ι) (x : ι → Space d) (h₁ : ∀ i ∈ s, x i ∈ D) (h₂ : ∀ i ∉ s, x i ∈ E) :
    boltzmann f x = boltzmann f (x ∘ (Subtype.val : Branch s → ι)) *
      boltzmann f (x ∘ (Subtype.val : Trunk s → ι)) := by
  let e : Branch s ↪ ι := Function.Embedding.subtype _
  let g : Trunk s ↪ ι := Function.Embedding.subtype _
  have hd := pair_disjoint e g (fun a b he =>
    b.property ((show b.val = a.val from he).symm ▸ a.property))
  change boltzmann f x = boltzmann f (x ∘ e) * boltzmann f (x ∘ g)
  rw [← pair_weight hf e x,← pair_weight hf g x,← prod_union hd,Canon.boltzmann_product]
  symm
  refine prod_subset (union_subset (pair_subset e) (pair_subset g)) ?_
  intro j hj hx
  induction j using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,SimpleGraph.top_adj] at hj
    rw [Canon.pair_eq hf]
    by_cases hu : u ∈ s <;> by_cases hv : v ∈ s
    · exact (hx (mem_union.mpr (.inl (mapped e ⟨u,hu⟩ ⟨v,hv⟩ hj)))).elim
    · rw [hX _ (h₁ u hu) _ (h₂ v hv),neg_zero,add_zero]
    · rw [← neg_sub,hf.even,hX _ (h₁ v hv) _ (h₂ u hu),neg_zero,add_zero]
    · exact (hx (mem_union.mpr (.inr (mapped g ⟨u,hu⟩ ⟨v,hv⟩ hj)))).elim

lemma belongs {x : ι → Space d} (hz : Canon.gas f D x ≠ 0) (i : ι) : x i ∈ D := by
  by_contra h
  have e : inside D x = 0 := prod_eq_zero (mem_univ i) (Set.indicator_of_notMem h _)
  exact hz (by rw [Canon.gas,e,zero_mul])

lemma assigned {x : ι → Space d} {s : Finset ι} (hz : assignment f D E s x ≠ 0) :
    (∀ i ∈ s, x i ∈ D) ∧ (∀ i ∉ s, x i ∈ E) := by
  unfold assignment at hz
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hz
  exact ⟨fun i hi => belongs h₁ ⟨i,hi⟩,fun i hi => belongs h₂ ⟨i,hi⟩⟩

lemma gas_eq (hf : Repulsive f) (hde : Disjoint D E)
    (hX : ∀ u ∈ D, ∀ v ∈ E, f (u-v) = 0) (x : ι → Space d) :
    Canon.gas f (D ∪ E) x = ∑ s : Finset ι, assignment f D E s x := by
  refine le_antisymm (gas_le_sum hf D E x) ?_
  let s := univ.filter fun i => x i ∈ D
  rw [sum_eq_single_of_mem s (mem_univ _)]
  · by_cases h : assignment f D E s x = 0
    · rw [h]
      exact mul_nonneg (Canon.inside_nonneg _ _) (Canon.boltzmann_range hf x).1
    obtain ⟨h₁,h₂⟩ := assigned h
    have hu : ∀ i, x i ∈ D ∪ E := fun i => by
      by_cases hi : i ∈ s
      · exact .inl (h₁ _ hi)
      exact .inr (h₂ _ hi)
    have hd : ∀ i : Branch s, (x ∘ Subtype.val) i ∈ D := fun i => h₁ _ i.property
    have he : ∀ i : Trunk s, (x ∘ Subtype.val) i ∈ E := fun i => h₂ _ i.property
    rw [assignment,Canon.gas,Canon.gas,Canon.gas,covers hu,covers hd,covers he,one_mul,
      one_mul,one_mul,split_weight hf hX s x h₁ h₂]
  intro u _ hne
  by_contra h
  obtain ⟨h₁,h₂⟩ := assigned h
  apply hne
  ext i
  rw [mem_filter,and_iff_right (mem_univ _)]
  exact ⟨h₁ i,fun hi => by
    by_contra hn
    exact Set.disjoint_left.mp hde hi (h₂ i hn)⟩

lemma coefficient_eq (hf : Repulsive f) (hD : MeasurableSet D) (hE : MeasurableSet E)
    (hV : volume D ≠ ⊤) (hW : volume E ≠ ⊤)
    (hde : Disjoint D E) (hX : ∀ u ∈ D, ∀ v ∈ E, f (u-v) = 0) (n : ℕ) :
    gasCoeff f (D ∪ E) n = convolution (gasCoeff f D) (gasCoeff f E) n := by
  have hi (s : Finset (Fin n)) (_ : s ∈ univ) := (assignment_integral hf hD hE hV hW s).1
  have h : (∫ x : Fin n → Space d, Canon.gas f (D ∪ E) x) =
      ∑ s : Finset (Fin n), ∫ x, assignment f D E s x := by
    rw [← integral_finsetSum _ hi]
    exact integral_congr_ae (Filter.Eventually.of_forall (gas_eq hf hde hX))
  rw [Canon.gas_norm _ hf _,Fintype.card_fin,← powerset_univ,
    sum_powerset,card_univ,Fintype.card_fin,sum_congr rfl (fun k hk =>
      assignment_class hf hD hE hV hW n k (Fintype.card_fin n)
        (Nat.le_of_lt_succ (mem_range.mp hk))),← mul_sum] at h
  exact mul_left_cancel₀ (by positivity) h

/-- The log partition function is additive on disjoint sets without cross interactions. -/
lemma add_log (hf : Repulsive f) (hD : MeasurableSet D) (hE : MeasurableSet E)
    (hV : volume D ≠ ⊤) (hW : volume E ≠ ⊤)
    (hde : Disjoint D E) (hX : ∀ u ∈ D, ∀ v ∈ E, f (u-v) = 0) (t : ℝ) :
    logPartition f (D ∪ E) t = logPartition f D t + logPartition f E t := by
  have h₁ := partition_sum hf hD hV t
  have h₂ := partition_sum hf hE hW t
  have h := hasSum_sum_range_mul_of_summable_norm h₁.summable.norm h₂.summable.norm
  rw [h₁.tsum_eq,h₂.tsum_eq] at h
  have he : realPartition f (D ∪ E) t = realPartition f D t * realPartition f E t := by
    apply (partition_sum hf (hD.union hE) (measure_union_ne_top hV hW) t).unique
    refine h.congr_fun fun n => ?_
    rw [coefficient_eq hf hD hE hV hW hde hX,convolution,sum_mul]
    refine sum_congr rfl fun k hk => ?_
    rw [mul_mul_mul_comm (gasCoeff f D k) (Real.exp t ^ k),← pow_add,
      Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]
  rw [logPartition,he,Real.log_mul (positive hf hD hV t).ne' (positive hf hE hW t).ne']
  rfl

end
end MayerRatios.Surface
