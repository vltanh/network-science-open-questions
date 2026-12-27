module

public import DimerLimit.LadderGraph

public section

open Finset

namespace DimerLimit.Ladder

variable {i j h x : ℕ} {s t : Bool} {e : Finset ℕ}

theorem tip_eq (eq : tip (i+1) s = tip (j+1) t) : i = j ∧ s = t := by
  cases s <;> cases t <;> simp [tip] at * <;> omega

theorem tip_nonzero (i : ℕ) (s : Bool) : tip (i+1) s ≠ 0 := by
  intro eq
  have h := tip_fresh i s
  rw [eq] at h
  simp at h

theorem root_cases (he : e ∈ graph h) (hx : 0 ∈ e) :
    e ∈ ({rail 0 false, rail 0 true} : Edges ℕ) := by
  obtain ⟨k,_,he⟩ := mem_biUnion.mp he
  rcases stage_cases he with rfl|⟨t,rfl⟩
  · obtain ⟨t,eq⟩ := rung_tip_cases hx
    exact (tip_nonzero k t eq.symm).elim
  · simp [rail] at hx
    rcases hx with eq|eq
    · cases k with
      | zero => cases t <;> simp
      | succ k => exact (tip_nonzero k t eq.symm).elim
    · exact (tip_nonzero k t eq.symm).elim

theorem tip_cases (he : e ∈ graph h) (hx : tip (i+1) s ∈ e) :
    e ∈ ({rung i, rail i s, rail (i+1) s} : Edges ℕ) := by
  obtain ⟨k,_,he⟩ := mem_biUnion.mp he
  rcases stage_cases he with rfl|⟨t,rfl⟩
  · obtain ⟨t,eq⟩ := rung_tip_cases hx
    obtain ⟨rfl,_⟩ := tip_eq eq
    simp
  · simp [rail] at hx
    rcases hx with eq|eq
    · cases k with
      | zero => exact (tip_nonzero i s (by simpa using eq)).elim
      | succ k =>
        obtain ⟨rfl,rfl⟩ := tip_eq eq
        simp
    · obtain ⟨rfl,rfl⟩ := tip_eq eq
      simp

theorem degree_bound (h x : ℕ) : #((graph h).filter fun e => x ∈ e) ≤ 3 := by
  by_cases z : x = 0
  · subst x
    have sub : (graph h).filter (fun e => 0 ∈ e) ⊆ {rail 0 false, rail 0 true} := by
      intro e he
      exact root_cases (mem_filter.mp he).1 (mem_filter.mp he).2
    apply (card_le_card sub).trans
    rw [card_pair (show rail 0 false ≠ rail 0 true from rail_ne 0 false)]
    decide
  have ex : ∃ i s, x = tip (i+1) s := by
    refine ⟨(x-1)/2,?_⟩
    simp [Bool.exists_bool,tip]
    omega
  obtain ⟨i,s,rfl⟩ := ex
  have sub : (graph h).filter (fun e => tip (i+1) s ∈ e) ⊆ {rung i, rail i s, rail (i+1) s} := by
    intro e he
    exact tip_cases (mem_filter.mp he).1 (mem_filter.mp he).2
  apply (card_le_card sub).trans
  have a := card_insert_le (rung i) ({rail i s, rail (i+1) s} : Edges ℕ)
  have b := card_insert_le (rail i s) ({rail (i+1) s} : Edges ℕ)
  rw [card_singleton] at b
  omega

theorem origin_edge (ph : 0 < h) : ({0,1} : Finset ℕ) ∈ graph h :=
  sub_graph (show 1 ≤ h from ph) (stage_mem (rail_mem 0 false))

theorem origin_activity (a : ℝ) (h : ℕ) : activity a h {0,1} = a ^ h := by
  induction h with
  | zero => simp [activity]
  | succ h ih =>
    rw [activity,ite_eq_left (graph_sub (origin_edge (Nat.succ_pos h))),ih,pow_succ,mul_comm]

end DimerLimit.Ladder
