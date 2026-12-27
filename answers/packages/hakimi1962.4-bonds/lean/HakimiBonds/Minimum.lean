module

public import HakimiBonds.Sparse
public import HakimiBonds.Span

@[expose] public section

open Finset
open scoped Classical

namespace HakimiBonds



variable {A B H : Adj} {V U W S T : Finset ℕ} {d : ℕ → ℕ} {x y m t : ℕ}
  {C D E : Finset Pair} {p : Pair}

theorem low_vertex (h : Undirected A) (hl : (support A V).card < V.card) :
    ∃ x ∈ V, row (simplePart A) V x ≤ 1 := by
  by_contra! hg
  have he : ∑ _i ∈ V, 2 ≤ total (simplePart A) V :=
    sum_le_sum (fun i hi => hg i hi)
  rw [(simple_ok h).volume,support_simple] at he
  simp at he
  omega

theorem support_erase (h : Undirected A) (hx : x ∈ V) :
    (support A (V.erase x)).card + row (simplePart A) V x = (support A V).card := by
  have he := (simple_ok h).1.handshake hx
  rw [(simple_ok h).volume,(simple_ok h).volume,support_simple,support_simple] at he
  omega

theorem leaf_remainder (h : Realizes A V d) (hx : x ∈ V) (hp : 0 < d x)
    (ht : row (simplePart A) V x ≤ 1) :
    ∃ y ∈ V.erase x, d x ≤ d y ∧ 0 < row (simplePart A) V x ∧
      Realizes A (V.erase x) (remainder d x y) := by
  obtain ⟨y,hy,he⟩ := neighbor (show 0 < row A V x by rwa [h.2 x hx])
  have hn : y ≠ x := by
    intro e
    rw [e,h.1.diag] at he
    omega
  have hs : simplePart A x y = 1 := by simp [simplePart,he]
  have hh := row_erase (A:=simplePart A) (y:=x) hy
  have hz : ∀ z ∈ V, z ≠ y → A x z = 0 := by
    intro z hv hne
    have hb := row_upper (x:=x) (A:=simplePart A) (mem_erase.mpr ⟨hne,hv⟩)
    have he' : simplePart A x z = 0 := by omega
    unfold simplePart at he'
    split at he' <;> omega
  have hd : d x = A x y := by
    rw [← h.2 x hx]
    exact sum_eq_single_of_mem y hy hz
  have hxy := row_upper (x:=y) (A:=A) hx
  rw [h.1.symm y,h.2 y hy] at hxy
  refine ⟨y,mem_erase.mpr ⟨hn,hy⟩,by omega,by omega,h.1,?_⟩
  intro z hv
  have hv' := mem_of_mem_erase hv
  have hr := row_erase (A:=A) (y:=z) hx
  rw [h.2 z hv',h.1.symm z] at hr
  unfold remainder
  split
  · rename_i e
    subst z
    omega
  rename_i e
  have := hz z hv' e
  omega

theorem improve {A : Adj} {V : Finset ℕ} {d : ℕ → ℕ} (h : Realizes A V d) :
    ∃ B, Realizes B V d ∧ beta B V ≤ (support A V).card := by
  by_cases hl : (support A V).card < V.card
  · obtain ⟨x,hx,ht⟩ := low_vertex h.1 hl
    have he := support_erase h.1 hx
    by_cases hp : d x = 0
    · have ha : Realizes A (V.erase x) d := by
        refine ⟨h.1,?_⟩
        intro z hz
        have hr := row_erase (A:=A) (y:=z) hx
        have hb := row_upper (A:=A) (x:=x) (mem_of_mem_erase hz)
        rw [h.2 x hx] at hb
        rw [h.2 z (mem_of_mem_erase hz),h.1.symm z] at hr
        omega
      obtain ⟨B,hB,hb⟩ := improve ha
      obtain ⟨H,hH,hh⟩ := restore_zero hx hp hB
      exact ⟨H,hH,by omega⟩
    obtain ⟨y,hy,hxy,hy',ha⟩ := leaf_remainder h hx (by omega) ht
    obtain ⟨B,hB,hb⟩ := improve ha
    obtain ⟨H,hH,hh⟩ := restore_pendant hx hy hxy hB
    exact ⟨H,hH,by omega⟩
  obtain ⟨m,hm⟩ := h.1.even V
  have hs : ∑ z ∈ V, d z = 2*m := (sum_congr rfl fun z hz => (h.2 z hz).symm).trans hm
  have hd : ∀ z ∈ V, d z ≤ m := by
    intro z hz
    have he := h.1.handshake hz
    rw [h.2 z hz] at he
    omega
  obtain ⟨B,hB,hb⟩ := sparse hs hd
  exact ⟨B,hB,by omega⟩
termination_by V.card
decreasing_by all_goals exact card_erase_lt_of_mem hx

theorem minimum_test (V : Finset ℕ) (d : ℕ → ℕ) (t : ℕ) :
    (∃ A, Realizes A V d ∧ beta A V ≤ t) ↔
      ∃ A, Realizes A V d ∧ (support A V).card ≤ t := by
  constructor
  · rintro ⟨A,ha,hb⟩
    exact ⟨A,ha,(support_bound ..).trans hb⟩
  rintro ⟨A,ha,hb⟩
  obtain ⟨B,hB,hb'⟩ := improve ha
  exact ⟨B,hB,hb'.trans hb⟩

theorem minimizer_iff (h : Realizes A V d) :
    (∀ B, Realizes B V d → beta A V ≤ beta B V) ↔
      beta A V = (support A V).card ∧
      ∀ B, Realizes B V d → (support A V).card ≤ (support B V).card := by
  constructor
  · intro hl
    have ht : ∀ B, Realizes B V d → beta A V ≤ (support B V).card := by
      intro B hB
      obtain ⟨H,hH,hh⟩ := improve hB
      exact (hl H hH).trans hh
    exact ⟨le_antisymm (ht A h) (support_bound ..),
      fun B hB => (support_bound ..).trans (ht B hB)⟩
  rintro ⟨he,hb⟩ B hB
  rw [he]
  exact (hb B hB).trans (support_bound ..)

end HakimiBonds
