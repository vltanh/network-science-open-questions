module

public import SparseColours.SharedEdges

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} {n m k l : ℕ} {S T U : Pattern V} {z : Word V}
variable [NeZero l] {f g : ZMod l ↪ V}

variable [Fintype V]

def constrained (f : ZMod l ↪ V) (J : Finset (ZMod l)) : Finset (ZMod l ↪ V) :=
  univ.filter fun g => ∀ i ∈ J, g i ∈ vertices f

lemma count_constrained (f : ZMod l ↪ V) (J : Finset (ZMod l)) :
    (constrained f J).card ≤ l^J.card * (Fintype.card V)^(l-J.card) := by
  let code : ↥(constrained f J) → ((↥J → ↥(vertices f)) × (↥(Jᶜ) → V)) := fun g =>
    (fun i => ⟨g.val i,(mem_filter.mp g.property).2 i i.property⟩,fun i => g.val i)
  have h : Function.Injective code := by
    intro g g' he
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    by_cases hi : i ∈ J
    · exact congrArg Subtype.val (congrFun (congrArg Prod.fst he) ⟨i,hi⟩)
    · exact congrFun (congrArg Prod.snd he) ⟨i,mem_compl.mpr hi⟩
  have hh := Fintype.card_le_of_injective code h
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,card_compl,ZMod.card,
    vertices_size] using hh

lemma partial_extensions (hl : 3 ≤ l) (hf : U ⊆ polygon f)
    (hk : 0 < U.card) (hk' : U.card < l) :
    (extensions l U).card ≤ (2^l * l^l) * (Fintype.card V)^(l-(U.card+1)) := by
  let K := univ.powersetCard (α:=ZMod l) (U.card+1)
  have h : extensions l U ⊆ K.biUnion (constrained f) := by
    intro g hg
    have ha : U ⊆ polygon g := (mem_filter.mp hg).2
    obtain ⟨J,hJ,hc⟩ := exists_subset_card_eq (shared_vertices hl hf ha hk hk')
    exact mem_biUnion.mpr ⟨J,mem_powersetCard.mpr ⟨subset_univ _,hc⟩,
      mem_filter.mpr ⟨mem_univ _,fun _ hi => (mem_filter.mp (hJ hi)).2⟩⟩
  let M := l^l * (Fintype.card V)^(l-(U.card+1))
  have h₀ : K.card ≤ 2^l := by
    rw [show K = _ from rfl,card_powersetCard,card_univ,ZMod.card]
    exact Nat.choose_le_two_pow _ _
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  refine le_trans (b:=∑ _ ∈ K, M) (sum_le_sum fun J hJ => ?_) ?_
  · refine (count_constrained f J).trans ?_
    rw [(mem_powersetCard.mp hJ).2]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hk')
  · rw [sum_const,smul_eq_mul,mul_assoc]
    exact Nat.mul_le_mul_right _ h₀

end SparseColours.Occ
