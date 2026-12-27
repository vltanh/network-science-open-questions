module

public import HakimiBonds.Cuts
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.NormNum

@[expose] public section

open Finset
open scoped Classical

namespace HakimiBonds



open Submodule

variable {A B H : Adj} {V U W S T : Finset ℕ} {d : ℕ → ℕ} {x y m t : ℕ}
  {C D E : Finset Pair} {p : Pair}

def mark (A : Adj) (V : Finset ℕ) (C : Finset Pair) (p : support A V) : ℚ :=
  if p.val ∈ C then 1 else 0

noncomputable def bondSpan (A : Adj) (V : Finset ℕ) :=
  span ℚ (Set.range (fun C : bonds A V => mark A V C.val))

theorem mark_cut_mem {C : Finset Pair} (h : C ∈ cuts A V) : mark A V C ∈ bondSpan A V := by
  by_cases hn : C.Nonempty
  · obtain ⟨p,hp⟩ := hn
    obtain ⟨D,hD,hs,he⟩ := bond_through h hp
    have hd : mark A V D ∈ bondSpan A V := subset_span
      (Set.mem_range.mpr ⟨⟨D,hD⟩,rfl⟩)
    have hk : mark A V C = mark A V D + mark A V (C \ D) := by
      funext q
      have hr : q.val ∈ D → q.val ∈ C := fun hw => hs hw
      simp only [Pi.add_apply,mark,mem_sdiff]
      split_ifs <;> simp_all
    rw [hk]
    exact add_mem hd (mark_cut_mem (cut_subtract (mem_bonds.mp hD).1 h hs))
  have hk : mark A V C = 0 := by
    funext p
    simp [mark,not_nonempty_iff_eq_empty.mp hn]
  exact hk.symm ▸ (bondSpan A V).zero_mem
termination_by C.card
decreasing_by
  rw [card_sdiff_of_subset hs]
  have := card_pos.mpr (show D.Nonempty from ⟨p,he⟩)
  have := card_le_card hs
  omega

theorem cut_difference (e : support A V) :
    mark A V (cut A V {e.val.1}) + mark A V (cut A V {e.val.2}) -
    mark A V (cut A V {e.val.1,e.val.2}) = Pi.single e (2 : ℚ) := by
  funext q
  have he := (mem_support.mp e.property).2.2.1
  have hq := (mem_support.mp q.property).2.2.1
  simp only [Pi.sub_apply,Pi.add_apply,mark,mem_cut,q.property,true_and,cross,
    mem_singleton,mem_insert,Pi.single_apply,Subtype.ext_iff,Prod.ext_iff]
  split_ifs <;> first | omega | norm_num

theorem bondSpan_top (A : Adj) (V : Finset ℕ) : bondSpan A V = ⊤ := by
  apply eq_top_iff.mpr
  intro f _
  rw [← Finset.univ_sum_single f]
  apply sum_mem
  intro e _
  have he := sub_mem (add_mem (mark_cut_mem (cut_any A V {e.val.1}))
      (mark_cut_mem (cut_any A V {e.val.2})))
    (mark_cut_mem (cut_any A V {e.val.1,e.val.2}))
  rw [cut_difference e] at he
  have hu : Pi.single e (f e) = (f e / 2) • Pi.single e (2 : ℚ) := by
    funext q
    by_cases h : q=e
    · subst q
      simp
    simp [h]
  rw [hu]
  exact smul_mem _ _ he

theorem support_bound (A : Adj) (V : Finset ℕ) : (support A V).card ≤ beta A V := by
  have h := finrank_le_of_span_eq_top (R:=ℚ)
    (v:=fun C : bonds A V => mark A V C.val) (bondSpan_top A V)
  simpa only [Module.finrank_pi,Fintype.card_coe,beta] using h

end HakimiBonds
