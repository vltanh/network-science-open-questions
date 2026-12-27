module

public import HakimiBonds.Cap

@[expose] public section

open Finset
open scoped Classical

namespace HakimiBonds



variable {A B H : Adj} {V U W S T : Finset ℕ} {d : ℕ → ℕ} {x y m t : ℕ}
  {C E : Finset Pair} {p : Pair}

variable {D : ℕ}

theorem extend {H : Adj} (h : Reserve H V d) :
    ∃ G, MaximalReserve G V d ∧ support H V ⊆ support G V := by
  by_cases hm : MaximalReserve H V d
  · exact ⟨H,hm,Subset.rfl⟩
  have he : ¬∀ G, Reserve G V d → support H V ⊆ support G V →
      support G V = support H V := fun he => hm ⟨h,he⟩
  push Not at he
  obtain ⟨J,hj,hs,hne⟩ := he
  obtain ⟨G,hg,hg'⟩ := extend hj
  exact ⟨G,hg,hs.trans hg'⟩
termination_by holes H V
decreasing_by
  have hv := absent_total hj.1 V
  rw [hj.1.volume] at hv
  have hl := card_lt_card (show support H V ⊂ support J V from
    ⟨hs,fun hu => hne (Subset.antisymm hu hs)⟩)
  unfold holes
  omega

theorem maximum_capped (hs : ∑ x ∈ V, d x = 2*m) (hd : ∀ x ∈ V, d x ≤ D) (t : ℕ) :
    (∃ A, Realizes A V d ∧ t ≤ beta A V) ↔
    ∃ H, Reserve H V d ∧ holes H V ≤ 3*first V d m D ∧ t ≤ beta H V := by
  rw [maximum_test]
  constructor
  · rintro ⟨H,h,hb⟩
    obtain ⟨G,hg,he⟩ := extend h
    exact ⟨G,hg.1,cap hg hs hd,hb.trans (beta_mono he)⟩
  rintro ⟨H,h,_,hb⟩
  exact ⟨H,h,hb⟩

theorem maximizer_iff (h : Realizes A V d) :
    (∀ B, Realizes B V d → beta B V ≤ beta A V) ↔
      ∃ H, Reserve H V d ∧ support H V ⊆ support A V ∧
        ∀ G, Reserve G V d → beta G V ≤ beta H V := by
  constructor
  · intro hu
    have hsimple := simple_ok h.1
    have hs : support (simplePart A) V ⊆ support A V := by rw [support_simple]
    refine ⟨simplePart A,(reserve_iff hsimple).mpr ⟨A,h,hs⟩,hs,?_⟩
    intro G hg
    obtain ⟨B,hB,he⟩ := (reserve_iff hg.1).mp hg
    exact (beta_mono he).trans ((hu B hB).trans (beta_mono (by rw [support_simple])))
  rintro ⟨H,_,hs,hg⟩ B hB
  obtain ⟨G,hG,he⟩ := (maximum_test V d (beta B V)).mp ⟨B,hB,le_rfl⟩
  exact he.trans ((hg G hG).trans (beta_mono hs))

end HakimiBonds
