module

public import MayerRatios.Leaves

@[expose] public section

namespace MayerRatios.Rare

open Filter Topology Finset MeasureTheory MayerRatios.Tree
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {n l : ℕ} {d : ℕ} {f : Space d → ℝ}

abbrev LeafSets (ι : Type) [Fintype ι] (l : ℕ) :=
  {L : Finset ι // L ∈ powersetCard l univ}

abbrev Nonleaf (L : Finset ι) := {i // i ∉ L}

abbrev Spares {L : Finset ι} (E : Nonleaf L ↪ ι) := {j // j ∉ Set.range E}

/-- Reserve a distinct child for each nonleaf label. The remaining children
can name arbitrary parents, including the root. -/
abbrev Record (ι : Type) [Fintype ι] (l : ℕ) :=
  Σ L : LeafSets ι l, Σ E : Nonleaf L.val ↪ ι, Spares E → Option ι

def decode (p : Record ι l) (j : ι) : Option ι :=
  if h : j ∈ Set.range p.2.1 then some (Classical.choose h).val else p.2.2 ⟨j,h⟩

lemma encode (t : Tree ι) (ht : t.leaves.card = l) :
    ∃ p : Record ι l, decode p = t.parent := by
  have hx (i : Nonleaf t.leaves) : ∃ j, t.parent j = some i.val := by
    by_contra! hn
    exact i.property ((mem_leaves _ _).mpr hn)
  choose g hg using hx
  have hi : Function.Injective g := by
    intro i j hij
    have h := hg i
    rw [hij,hg] at h
    exact Subtype.ext (Option.some.inj h).symm
  let E : Nonleaf t.leaves ↪ ι := ⟨g,hi⟩
  let L : LeafSets ι l := ⟨t.leaves,mem_powersetCard.mpr ⟨subset_univ _,ht⟩⟩
  refine ⟨⟨L,E,fun j => t.parent j.val⟩,?_⟩
  funext j
  unfold decode
  split
  · rename_i h
    have h' : g (Classical.choose h) = j := Classical.choose_spec h
    exact (hg (Classical.choose h)).symm.trans (congrArg t.parent h')
  · rfl

def stratum (ι : Type) [Fintype ι] (l : ℕ) := univ.filter fun t : Tree ι => t.leaves.card = l

lemma stratum_le (ι : Type) [Fintype ι] (l : ℕ) :
    (stratum ι l).card ≤ Fintype.card (Record ι l) := by
  have h (t : ↥(stratum ι l)) := encode t.val (show t.val.leaves.card = l from
    (mem_filter.mp t.property).2)
  choose g hg using h
  rw [←Fintype.card_coe (stratum ι l)]
  refine Fintype.card_le_of_injective g fun t u he => Subtype.ext (parent_injective ?_)
  rw [←hg,←hg,he]

lemma nonleaf_card (hn : Fintype.card ι = n) (L : LeafSets ι l) :
    Fintype.card (Nonleaf L.val) = n-l := by
  rw [Fintype.card_subtype_compl (fun i => i ∈ L.val),hn,Fintype.card_coe,
    (mem_powersetCard.mp L.property).2]

lemma spares_card (hn : Fintype.card ι = n) (hl : l ≤ n) (L : LeafSets ι l)
    (E : Nonleaf L.val ↪ ι) : Fintype.card (Spares E) = l := by
  rw [Fintype.card_subtype_compl (fun j => j ∈ Set.range E),Fintype.card_range E,
    nonleaf_card hn L,hn,Nat.sub_sub_self hl]

lemma fixed_card (hn : Fintype.card ι = n) (hl : l ≤ n) (L : LeafSets ι l) :
    Fintype.card (Σ E : Nonleaf L.val ↪ ι, Spares E → Option ι) =
      n.descFactorial (n-l) * (n+1)^l := by
  rw [Fintype.card_sigma]
  have he (E : Nonleaf L.val ↪ ι) : Fintype.card (Spares E → Option ι) = (n+1)^l := by
    rw [Fintype.card_fun,Fintype.card_option,hn,spares_card hn hl L E]
  rw [sum_congr rfl (fun E _ => he E),sum_const,card_univ,smul_eq_mul,
    Fintype.card_embedding_eq,hn,nonleaf_card hn L]

lemma stratum_bound (hn : Fintype.card ι = n) (hl : l ≤ n) :
    (stratum ι l).card ≤ n.choose l * (n.descFactorial (n-l) * (n+1)^l) := by
  refine (stratum_le ι l).trans_eq ?_
  rw [Fintype.card_sigma,sum_congr rfl (fun L _ => fixed_card hn hl L),
    sum_const,card_univ,smul_eq_mul,Fintype.card_coe (powersetCard l (univ : Finset ι)),
    card_powersetCard,card_univ,hn]

lemma parent_bound (hn : Fintype.card ι = n) : Fintype.card (Tree ι) ≤ (n+1)^n := by
  refine (Fintype.card_le_of_injective _ parent_injective).trans_eq ?_
  rw [Fintype.card_fun,Fintype.card_option,hn]

end
end MayerRatios.Rare
