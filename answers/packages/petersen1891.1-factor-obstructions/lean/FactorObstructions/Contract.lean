module

public import FactorObstructions.Graph
public import Mathlib.Data.Fintype.Option

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

noncomputable def point (S : Finset V) (v : V) : Option ↥S :=
  if h : v ∈ S then some ⟨v,h⟩ else none

noncomputable def contract (G : Graph V E) (S : Finset V) : Graph (Option ↥S) E where
  left e := point S (G.left e)
  right e := point S (G.right e)

def near (G : Graph V E) (S : Finset V) (e : E) := G.left e ∈ S ∨ G.right e ∈ S

noncomputable def restrict (G : Graph V E) (S : Finset V) (x : E → ℝ) (e : E) :=
  if G.near S e then x e else 0

omit [Fintype E] [Fintype V] in
lemma point_some (u : S) (v : V) : point S v = some u ↔ v = u.val := by
  unfold point
  split
  · simp [Subtype.ext_iff]
  rename_i h
  have hn : v ≠ u.val := fun hv => h (hv ▸ u.property)
  simp [hn]

omit [Fintype E] [Fintype V] in
lemma point_none (S : Finset V) (v : V) : point S v = none ↔ v ∉ S := by
  unfold point
  split <;> simp_all

omit [Fintype E] [Fintype V] in
lemma contract_hits (u : S) (e : E) :
    (G.contract S).hits (some u) e ↔ G.hits u.val e := by
  simp only [hits, contract, point_some]

omit [Fintype E] [Fintype V] in
lemma near_hit (hv : v ∈ S) (he : G.hits v e) : G.near S e := by
  rcases he with h|h
  · exact .inl (h.symm ▸ hv)
  exact .inr (h.symm ▸ hv)

omit [Fintype E] [Fintype V] in
lemma restrict_pos (he : 0 < G.restrict S x e) : G.near S e ∧ 0 < x e := by
  unfold restrict at he
  split at he
  · exact ⟨by assumption, he⟩
  exact False.elim (lt_irrefl _ he)

omit [Fintype V] in
lemma cut_near (he : e ∈ G.cut S) : G.near S e := by
  by_contra h
  exact mem_cut.mp he (iff_of_false (fun hl => h (.inl hl)) (fun hr => h (.inr hr)))

omit [Fintype V] in
lemma none_crosses (hn : G.near S e) :
    (G.contract S).hits none e ↔ e ∈ G.cut S := by
  simp only [hits, contract, point_none, mem_cut, crosses]
  unfold near at hn
  tauto

omit [Fintype V] in
lemma restrict_cut (he : e ∈ G.cut S) : G.restrict S x e = x e :=
  ite_eq_left (cut_near he)

omit [Fintype V] in
lemma sum_none : (∑ e ∈ (G.contract S).star none, G.restrict S x e) =
    ∑ e ∈ G.cut S, x e := by
  simp only [star, cut, sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases hn : G.near S e
  · simp only [none_crosses hn, mem_cut, restrict, ite_eq_left hn]
  have hc : ¬G.crosses S e := fun h => hn (cut_near (mem_cut.mpr h))
  simp [hc, restrict, hn]

omit [Fintype V] in
lemma sum_some (v : S) : (∑ e ∈ (G.contract S).star (some v), G.restrict S x e) =
    ∑ e ∈ G.star v.val, x e := by
  simp only [star, contract_hits]
  exact sum_congr rfl fun _ he => ite_eq_left (near_hit v.property (mem_filter.mp he).2)

noncomputable def pull (Y : Finset (Option ↥S)) : Finset V :=
  univ.filter fun v => point S v ∈ Y

omit [Fintype E] in
lemma pull_mem {Y : Finset (Option ↥S)} : v ∈ pull Y ↔ point S v ∈ Y := by simp [pull]

omit [Fintype E] in
lemma pull_card {Y : Finset (Option ↥S)} (hn : none ∉ Y) : (pull Y).card = Y.card := by
  have hm (v : V) (hv : v ∈ pull Y) : v ∈ S := by
    by_contra h
    exact hn ((point_none S v).mpr h ▸ pull_mem.mp hv)
  have hp : (pull Y).image (point S) = Y := by
    ext u
    rw [mem_image]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact pull_mem.mp hv
    intro hu
    cases u with
    | none => exact (hn hu).elim
    | some v =>
      have he := (point_some v v).mpr rfl
      exact ⟨v.val,pull_mem.mpr (he.symm ▸ hu),he⟩
  refine Eq.trans ?_ (congrArg Finset.card hp)
  symm
  apply card_image_iff.mpr
  intro v hv u hu he
  have hm' := (point_some (⟨u,hm u hu⟩ : S) u).mpr rfl
  exact (point_some (⟨u,hm u hu⟩ : S) v).mp (he.trans hm')

lemma pull_weight (G : Graph V E) (x : E → ℝ) (Y : Finset (Option ↥S)) :
    (∑ e ∈ (G.contract S).cut Y, G.restrict S x e) = ∑ e ∈ G.cut (pull Y), x e := by
  have hp : (G.contract S).cut Y = G.cut (pull Y) := by
    ext
    simp only [mem_cut,crosses,pull_mem,contract]
  rw [← hp]
  refine sum_congr rfl fun e he => ite_eq_left ?_
  by_contra h
  have hl := (point_none S (G.left e)).mpr (fun hv => h (.inl hv))
  have hr := (point_none S (G.right e)).mpr (fun hv => h (.inr hv))
  exact mem_cut.mp he (by simp [contract, hl, hr])

omit [Fintype E] in
lemma odd_compl (he : Even (Fintype.card V)) (ho : Odd S.card) : Odd Sᶜ.card := by
  have := card_add_card_compl S
  rw [Nat.even_iff] at he
  rw [Nat.odd_iff] at ho ⊢
  omega

lemma Fractional.contract (h : G.Fractional x) (ho : Odd S.card)
    (ht : ∑ e ∈ G.cut S, x e = 1) : (G.contract S).Fractional (G.restrict S x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e
    unfold restrict
    split <;> simp [h.nonneg]
  · intro e he hn
    obtain ⟨ha, hx⟩ := restrict_pos he
    apply h.clean e hx
    rcases ha with hl|hr
    · let v : S := ⟨G.left e,hl⟩
      exact ((point_some v _).mp (hn.symm.trans ((point_some v _).mpr rfl))).symm
    let v : S := ⟨G.right e,hr⟩
    exact (point_some v _).mp (hn.trans ((point_some v _).mpr rfl))
  · rintro (_|v)
    · rw [sum_none,ht]
    rw [sum_some,h.degree]
  intro Y hY
  have short (Z : Finset (Option ↥S)) (hz : Odd Z.card) (hn : none ∉ Z) :
      1 ≤ ∑ e ∈ (G.contract S).cut Z, G.restrict S x e := by
    rw [pull_weight]
    exact h.oddCut _ ((pull_card hn).symm ▸ hz)
  by_cases hn : none ∈ Y
  · have he : Even (Fintype.card (Option ↥S)) := by
      rw [Fintype.card_option, Fintype.card_coe, Nat.even_iff]
      rw [Nat.odd_iff] at ho
      omega
    rw [← complement]
    exact short _ (odd_compl he hY) (by simpa)
  exact short Y hY hn

omit [Fintype E] in
lemma contracted_lt (h : 1 < Sᶜ.card) : Fintype.card (Option ↥S) < Fintype.card V := by
  rw [Fintype.card_option,Fintype.card_coe]
  have := card_add_card_compl S
  omega

end FactorObstructions.Graph
