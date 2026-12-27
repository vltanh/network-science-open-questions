module

public import DimerLimit.LadderDefs
public import DimerLimit.Basic

public section

open Finset

namespace DimerLimit.Ladder

variable {i j h x y : ℕ} {s t : Bool} {M N : Edges ℕ} {e : Finset ℕ}

@[simp] theorem mem_block : x ∈ block h ↔ x ≤ 2 * h := by
  simp [block, Nat.lt_succ_iff]

@[simp] theorem card_block : #(block h) = 2 * h + 1 := by simp [block]

theorem sub_block (l : i ≤ j) : block i ⊆ block j := by
  intro x hx
  simp at hx ⊢
  omega

@[simp] theorem tip_zero (s : Bool) : tip 0 s = 0 := by cases s <;> rfl

@[simp] theorem tip_mem (h : ℕ) (s : Bool) : tip h s ∈ block h := by
  simp [tip]

@[simp] theorem tip_fresh (h : ℕ) (s : Bool) : tip (h+1) s ∉ block h := by
  cases s <;> simp [tip]
  omega

theorem tip_ne (h : ℕ) (s : Bool) : tip (h+1) s ≠ tip h s :=
  fun eq => tip_fresh h s (eq.symm ▸ tip_mem h s)

theorem tips_ne (h : ℕ) (s : Bool) : tip (h+1) s ≠ tip (h+1) (!s) := by
  cases s <;> simp [tip] <;> omega

theorem mem_next : x ∈ block (h+1) ↔ x ∈ block h ∨ ∃ s, x = tip (h+1) s := by
  simp [Bool.exists_bool, tip]
  omega

@[simp] theorem graph_zero : graph 0 = ∅ := by simp [graph]

theorem graph_next : graph (h+1) = graph h ∪ stage h := by
  rw [graph,graph,range_add_one,biUnion_insert,union_comm]

theorem sub_graph (l : i ≤ j) : graph i ⊆ graph j :=
  biUnion_subset_biUnion_of_subset_left stage (range_mono l)

@[simp] theorem rung_mem (h : ℕ) : rung h ∈ stage h := mem_insert_self _ _

@[simp] theorem rail_mem (h : ℕ) (s : Bool) : rail h s ∈ stage h := by
  cases s <;> simp [stage]

theorem stage_mem (he : e ∈ stage h) : e ∈ graph (h+1) := by
  rw [graph_next]
  exact mem_union_right _ he

theorem stage_cases (he : e ∈ stage h) : e = rung h ∨ ∃ s, e = rail h s := by
  simpa [stage, Bool.exists_bool] using he

theorem rung_tip (h : ℕ) (s : Bool) : tip (h+1) s ∈ rung h := by
  cases s <;> simp [rung]

theorem rung_tip_cases (hx : x ∈ rung h) : ∃ s, x = tip (h+1) s := by
  simpa [rung, Bool.exists_bool] using hx

theorem rung_rail_ne (h : ℕ) (s : Bool) : rung h ≠ rail h s := by
  intro eq
  have mem : tip h s ∈ rung h := eq.symm ▸ mem_insert_self _ _
  obtain ⟨t,f⟩ := rung_tip_cases mem
  exact tip_fresh h t (f ▸ tip_mem h s)

theorem rail_ne (h : ℕ) (s : Bool) : rail h s ≠ rail h (!s) := by
  intro eq
  have mem : tip (h+1) s ∈ rail h (!s) := by rw [← eq]; simp [rail]
  rcases (show _ ∨ _ by simpa [rail] using mem) with a|a
  · exact tip_fresh h s (a.symm ▸ tip_mem h (!s))
  · exact tips_ne h s a

theorem stage_sub (he : e ∈ stage h) : e ⊆ block (h+1) := by
  rcases stage_cases he with rfl | ⟨s,rfl⟩
  · intro x hx
    obtain ⟨s,rfl⟩ := rung_tip_cases hx
    exact tip_mem _ _
  · intro x hx
    simp [rail] at hx
    rcases hx with rfl|rfl
    · exact sub_block (Nat.le_succ h) (tip_mem _ _)
    · exact tip_mem _ _

theorem stage_fresh (he : e ∈ stage h) : ¬ e ⊆ block h := by
  rcases stage_cases he with rfl | ⟨s,rfl⟩
  · exact fun sub => tip_fresh h false (sub (rung_tip h false))
  · exact fun sub => tip_fresh h s (sub (by simp [rail]))

theorem graph_sub (he : e ∈ graph h) : e ⊆ block h := by
  obtain ⟨i,hi,ie⟩ := mem_biUnion.mp he
  exact (stage_sub ie).trans (sub_block (mem_range.mp hi))

theorem pairs (h : ℕ) : Pairs (graph h) := by
  intro e he
  obtain ⟨i,_,ie⟩ := mem_biUnion.mp he
  rcases stage_cases ie with rfl | ⟨s,rfl⟩
  · exact card_pair (tips_ne i false)
  · exact card_pair (tip_ne i s).symm

theorem fresh_edge (he : e ∈ stage h) (sub : M ⊆ graph h) : e ∉ M :=
  fun em => stage_fresh he (graph_sub (sub em))

theorem tip_free (sub : M ⊆ graph h) (s : Bool) : free M (tip (h+1) s) :=
  fun _ he hx => tip_fresh h s (graph_sub (sub he) hx)

theorem covered_sub (sub : M ⊆ graph h) : covered M ⊆ block h := by
  intro x hx
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
  exact graph_sub (sub he) hx

theorem card_le (hm : M ∈ ensemble (graph h)) : #M ≤ h := by
  obtain ⟨sub,p⟩ := mem_ensemble.mp hm
  have t := card_le_card (covered_sub sub)
  rw [twice p ((pairs h).subset sub),card_block] at t
  omega

theorem only_hole (hm : M ∈ ensemble (graph h)) (full : #M = h)
    (hx : x ∈ block h) (hy : y ∈ block h) (fx : free M x) (fy : free M y) : x = y := by
  obtain ⟨sub,p⟩ := mem_ensemble.mp hm
  have t : #(block h \ covered M) = 1 := by
    rw [card_sdiff_of_subset (covered_sub sub),twice p ((pairs h).subset sub),card_block,full]
    omega
  obtain ⟨z,hz⟩ := card_eq_one.mp t
  have eq (a : ℕ) (ha : a ∈ block h) (f : free M a) : a = z := by
    have h' := mem_sdiff.mpr ⟨ha,free_iff.mp f⟩
    rwa [hz,mem_singleton] at h'
  exact (eq x hx fx).trans (eq y hy fy).symm

end DimerLimit.Ladder
