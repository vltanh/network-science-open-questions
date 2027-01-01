module

public import CliqueSubdivisions.BranchRank

@[expose] public section

namespace CliqueSubdivisions.Bare.Branch

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Arms Simplicity Pivot

variable {m n s B k : ℕ} {v : Word s m} {A : Finset (Fin n)} {S : EdgeSet n}

/-- Reading the core word identifies all additive functions of the core degrees. -/
lemma degree_sum {w : Word A.card m} (ha : verts S = A)
    (hr : Realizes A (within A S) w) (f : ℕ → ℕ) :
    (∑ j, f (freq w j)) =
      ∑ x ∈ core (host S), f (nbr (host S) (core (host S)) x).card := by
  change core (host S) = A at ha
  rw [ha]
  refine sum_bij (fun j _ => name A j) (fun _ _ => name_mem A _)
    (fun _ _ _ _ he => name_inj A he) ?_ ?_
  · intro x hx
    obtain ⟨j,rfl⟩ := name_surj hx
    exact ⟨j,mem_univ _,rfl⟩
  intro j _
  rw [realized_degree hr,internal_neighbors _ _ (name_mem A j)]

lemma heavy_supply {w : Word A.card m} (ha : verts S = A)
    (hr : Realizes A (within A S) w) (d : ℕ) :
    (heavy w d).card = supply (host S) d := by
  rw [heavy,supply,card_filter,card_filter]
  exact degree_sum ha hr (fun t => if d ≤ t then 1 else 0)

def surplus (v : Word s m) := ∑ i, (freq v i - 2)

def degreeCost (v : Word s m) := ∑ i, (freq v i - 2) * (freq v i + 1)

/-- The core degree statistics read from the frequencies of a paired word. -/
structure Records (v : Word s m) (S : EdgeSet n) : Prop where
  low : ∀ i, 2 ≤ freq v i
  size : coreSize S = s
  total : coreSurplus S = surplus v
  cost_eq : coreCost S = degreeCost v
  supply_eq : ∀ d, supply (host S) d = (heavy v d).card

lemma records_of_shuffle {v : Word A.card m} {π : Shuffle m} (ha : verts S = A)
    (hr : Realizes A (within A S) (v ∘ π.symm)) (hv : Eligible (v ∘ π.symm)) :
    Records v S := by
  have hf : freq (v ∘ π.symm) = freq v := funext (freq_change π v)
  refine ⟨fun i => (hv.2 i).trans_eq (congrFun hf i),congrArg card ha,?_,?_,?_⟩
  · rw [surplus,← hf]
    exact (degree_sum ha hr (fun t => t-2)).symm
  · rw [degreeCost,← hf]
    exact (degree_sum ha hr (fun t => (t-2)*(t+1))).symm
  intro d
  rw [heavy,← hf]
  exact (heavy_supply ha hr d).symm

lemma Records.max_degree {D : ℕ} (h : Records v S) (hn : ¬ hubs (D+1) 1 S) :
    ∀ i, freq v i ≤ D := by
  intro i
  by_contra! hi
  have hm : 0 < (heavy v (D+1)).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  exact hn (hm.trans_eq (h.supply_eq _).symm)

lemma Records.volume (h : Records v S) :
    2*coreSize S + coreSurplus S = 2*m := by
  rw [h.size,h.total]
  exact (sum_extra v h.low).symm

lemma Records.acceptance (h : Records v S) (h₀ : 32 ≤ coreSize S)
    (hc₀ : 160 * coreCost S ≤ coreSize S) : 1/16 ≤ accept (pairs v) := by
  rw [h.size] at h₀
  rw [h.size,h.cost_eq] at hc₀
  have hm := sum_extra v h.low
  have hs : s ≤ m := by omega
  obtain ⟨x,ht,hv⟩ := list_of_word hm h.low
  have hc : cost x = ((∑ i, (freq v i - 2) * (freq v i + 1) : ℕ) : ℝ) := by
    rw [cost,Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [hv i,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_add,Nat.cast_add]
    push_cast
    ring
  have hc' : 160 * cost x ≤ m := by
    rw [hc]
    exact_mod_cast hc₀.trans hs
  obtain ⟨a,ha,hsub⟩ := allocate x ht hm hs
  have hl := allocated_loss ha hsub h₀
  rw [slots_eq] at hl
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (h₀.trans hs))
  have hh : 10 * cost x / (2*m) ≤ 1/16 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hc',hp])
  have he := mul_left_cancel₀ (mul_pos (factor_pos _ _) (product_pos x)).ne'
    ((simple_count ha).symm.trans (simple_count hv))
  rw [← he]
  linarith only [hl,hh,baseline_pos hs h₀]

lemma Records.simple_volume (h : Records v S) (hs : 32 ≤ coreSize S)
    (hc : 160 * coreCost S ≤ coreSize S) :
    (Fintype.card (Shuffle m):ℝ) ≤
      (∑ π : Shuffle m, bit (Eligible (v ∘ π.symm))) * 16 := by
  have he := h.acceptance hs hc
  rw [accept,avg,div_le_div_iff₀ (by norm_num) (by positivity),one_mul] at he
  refine he.trans (mul_le_mul_of_nonneg_right (sum_le_sum ?_) (by norm_num))
  intro π _
  by_cases hp : Good (pairs v) π
  · have hv : Eligible (v ∘ π.symm) :=
      ⟨simple_shuffle π hp,fun i => (h.low i).trans_eq (freq_change π v i).symm⟩
    rw [bit_yes hp,bit_yes hv]
  rw [bit_no hp]
  exact bit_nonneg _

end

end CliqueSubdivisions.Bare.Branch
