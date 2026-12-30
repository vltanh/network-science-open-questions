module

public import MayerRatios.BarrierDefs
public import MayerRatios.GapIntegralOrder

@[expose] public section

namespace MayerRatios.Barrier

open Finset MeasureTheory Test Jacobi
open scoped Classical
noncomputable section

/-- At two successive allowed gaps the outside particles have no interaction. -/
structure Nearest (f : Space 1 → ℝ) : Prop extends Repulsive f where
  core : f 0 = 1
  distant : ∀ x y : Space 1, 0 ≤ x 0 → 0 ≤ y 0 →
    1 - f x ≠ 0 → 1 - f y ≠ 0 → f (x+y) = 0

lemma nearest_of_core {f : Space 1 → ℝ} (hf : Repulsive f) {a : ℝ} (ha : 0 < a)
    (hc : ∀ x : Space 1, |x 0| < a → f x = 1)
    (hr : ∀ x : Space 1, 2*a ≤ |x 0| → f x = 0) : Nearest f := by
  have he {x : Space 1} (hx : 0 ≤ x 0) (hg : 1 - f x ≠ 0) : a ≤ x 0 := by
    by_contra! h
    exact hg (sub_eq_zero.mpr (hc x (by rwa [abs_of_nonneg hx])).symm)
  refine ⟨hf,hc _ (by simpa using ha),fun x y hx hy hₓ hᵧ => hr _ ?_⟩
  rw [Pi.add_apply,abs_of_nonneg (add_nonneg hx hy),two_mul]
  exact add_le_add (he hx hₓ) (he hy hᵧ)

namespace Interval

variable {f : Space 1 → ℝ} {L : ℝ} {a : Bool} {ι : Type}

/-- The boundary may be free or carry a particle at zero. -/
def gate (f : Space 1 → ℝ) (a : Bool) (y : Space 1) : ℝ :=
  if a then 1 - f y else 1

def step (f : Space 1 → ℝ) (a : Bool) (L y : ℝ) : ℝ :=
  if y ∈ Set.Icc (0:ℝ) L then gate f a (fun _ => y) else 0

abbrev later (ι : Type) : ι ↪ Option ι := ⟨some,Option.some_injective _⟩

def incident (ι : Type) : ι ↪ Sym2 (Option ι) where
  toFun i := s(some i,none)
  inj' := by
    intro i j he
    simpa [Sym2.eq_iff] using he

variable [Fintype ι]

def base (f : Space 1 → ℝ) (a : Bool) (L : ℝ) (x : ι → Space 1) : ℝ :=
  Canon.gas f (sectionBox L) x * ∏ i, gate f a (x i)

def least (f : Space 1 → ℝ) (a : Bool) (L : ℝ) (i : ι) (x : ι → Space 1) : ℝ :=
  if Gap.first i x then base f a L x else 0

lemma pairs_decomp (ι : Type) [Fintype ι] :
    Region.pairs (Option ι) =
      (Region.pairs ι).map (later ι).sym2Map ∪ univ.map (incident ι) := by
  apply Subset.antisymm
  · intro e he
    induction e using Sym2.ind with
    | _ i j =>
      simp only [Region.pairs,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,
        SimpleGraph.top_adj] at he
      cases i with
      | none =>
        cases j with
        | none => exact (he rfl).elim
        | some j => exact mem_union_right _ (mem_map.mpr
            ⟨j,mem_univ _,Sym2.eq_swap⟩)
      | some i =>
        cases j with
        | none => exact mem_union_right _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
        | some j =>
          have hij : i ≠ j := fun h => he (congrArg some h)
          exact mem_union_left _ (mem_map.mpr ⟨s(i,j),by simpa [Region.pairs] using hij,rfl⟩)
  refine union_subset (Region.pair_subset _) ?_
  intro e he
  obtain ⟨j,_,rfl⟩ := mem_map.mp he
  simp [Region.pairs,incident]

lemma pairs_disjoint (ι : Type) [Fintype ι] :
    Disjoint ((Region.pairs ι).map (later ι).sym2Map) (univ.map (incident ι)) := by
  refine disjoint_left.mpr fun e he he' => ?_
  obtain ⟨j,_,rfl⟩ := mem_map.mp he
  obtain ⟨i,_,h⟩ := mem_map.mp he'
  induction j using Sym2.ind with
  | _ u v => simp [incident,later] at h

/-- Split pairs incident to the distinguished particle from all other pairs. -/
lemma translated_weight (hf : Repulsive f) (x : ι → Space 1) (y : Space 1) :
    boltzmann f (translate x y) = boltzmann f x * ∏ i, (1 - f (x i)) := by
  have h : boltzmann f (translate x y ∘ later ι) = boltzmann f x := by
    simp only [boltzmann,Function.comp_apply,later,Function.Embedding.coeFn_mk,Gap.at_some,
      add_sub_add_right_eq_sub]
  rw [Canon.boltzmann_product,← Region.pairs,pairs_decomp,prod_union (pairs_disjoint _),
    Region.pair_weight hf,h,prod_map]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  change 1 + Canon.pair f (translate x y) s(some i,none) = _
  rw [Canon.pair_eq hf,Gap.at_some,Gap.at_none,add_sub_cancel_right,sub_eq_add_neg]

omit [Fintype ι] in
lemma in_interval (x : ι → Space 1) (y : Space 1) :
    Gap.first none (translate x y) ∧ (∀ i, translate x y i ∈ sectionBox L) ↔
    y 0 ∈ Set.Icc (0:ℝ) L ∧ (∀ i, x i ∈ sectionBox (L - y 0)) := by
  simp only [Gap.in_box]
  constructor
  · rintro ⟨hm,hx⟩
    refine ⟨by simpa only [Gap.at_none] using hx none,fun i => ?_⟩
    have h₀ := hm (some i)
    have h₁ := (hx (some i)).2
    simp only [Gap.at_some,Gap.at_none,Pi.add_apply] at h₀ h₁
    exact ⟨by linarith only [h₀],by linarith only [h₁]⟩
  rintro ⟨hy,hx⟩
  constructor
  · rintro (_|i)
    · exact le_rfl
    simp only [Gap.at_none,Gap.at_some,Pi.add_apply]
    exact le_add_of_nonneg_left (hx i).1
  rintro (_|i)
  · simpa only [Gap.at_none] using hy
  simp only [Gap.at_some,Pi.add_apply]
  exact ⟨add_nonneg (hx i).1 hy.1,by linarith only [(hx i).2]⟩

lemma outside {x : ι → Space 1} (hx : ¬∀ i, x i ∈ sectionBox L) :
    base f a L x = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp hx
  have hz : inside (sectionBox L) x = 0 :=
    prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)
  rw [base,Canon.gas,hz,zero_mul,zero_mul]

lemma boundary_product (hf : Nearest f) (a : Bool) (x : ι → Space 1) (y : Space 1)
    (hy : 0 ≤ y 0) (hx : ∀ i, 0 ≤ x i 0) :
    (∏ i, (1 - f (x i))) * (∏ i, gate f a (translate x y i)) =
      gate f a y * (∏ i, (1 - f (x i))) := by
  rw [Fintype.prod_option,Gap.at_none,mul_left_comm]
  by_cases h : gate f a y = 0
  · rw [h,zero_mul,zero_mul]
  rw [← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : 1 - f (x i) = 0
  · rw [hi,zero_mul]
  cases a
  · simp [gate]
  rw [Gap.at_some,gate,ite_eq_left rfl,hf.distant _ _ (hx i) hy hi h,sub_zero,mul_one]

/-- Only the first particle retains the original boundary weight. -/
lemma translated (hf : Nearest f) (a : Bool) (L : ℝ) (x : ι → Space 1) (y : Space 1) :
    least f a L none (translate x y) = step f a L (y 0) * base f true (L-y 0) x := by
  have he := in_interval (L := L) x y
  by_cases h : y 0 ∈ Set.Icc (0:ℝ) L ∧ (∀ i, x i ∈ sectionBox (L-y 0))
  · obtain ⟨hm,hcov⟩ := he.mpr h
    have hx (i : ι) := ((Gap.in_box _).mp (h.2 i)).1
    rw [least,ite_eq_left hm,base,Canon.gas,Region.covers hcov,one_mul,
      translated_weight hf.toRepulsive,mul_assoc,boundary_product hf a x y h.1.1 hx,
      step,ite_eq_left h.1,Gap.as_constant,base,Canon.gas,Region.covers h.2,one_mul,mul_left_comm]
    rfl
  have hz : least f a L none (translate x y) = 0 := by
    rw [least]
    split
    · exact outside fun q => h (he.mp ⟨by assumption,q⟩)
    rfl
  rw [hz,step]
  split
  · rw [outside (show ¬∀ i, x i ∈ sectionBox (L-y 0) from fun q => h ⟨by assumption,q⟩),mul_zero]
  rw [zero_mul]

end Interval
end
end MayerRatios.Barrier
