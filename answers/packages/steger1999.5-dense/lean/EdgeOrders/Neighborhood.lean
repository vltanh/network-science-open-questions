module

public import EdgeOrders.Graph

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

variable {V : Type} [LinearOrder V] {G S : Finset (V × V)}

theorem closed_card (G : Finset (V × V)) (v : V) :
    (closed G v).card ≤ degree G v + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)

theorem closed_left {u v : V} (h : (u,v) ∈ G) : v ∈ closed G u := by
  unfold closed
  exact mem_insert_of_mem (mem_image.mpr ⟨(u,v), mem_filter.mpr ⟨h,.inl rfl⟩, by simp⟩)

theorem closed_right {u v : V} (h : (u,v) ∈ G) : u ∈ closed G v := by
  unfold closed
  exact mem_insert_of_mem (mem_image.mpr ⟨(u,v), mem_filter.mpr ⟨h,.inr rfl⟩, by
    by_cases he : u = v <;> simp [he]⟩)

variable [Fintype V]

/-- Sum of the nonneighbour counts over ordered residual endpoints. -/
theorem outside_bound (G S : Finset (V × V)) :
    (∑ v, (degree S v : ℝ) * outside G S v) ≤ 2 * available G S := by
  let f (e : V × V) := if e ∈ eligible (G \ S) then ways S e else 0
  have hf (e : V × V) : 0 ≤ f e := by
    unfold f
    split
    · exact ways_nonneg _ _
    exact le_rfl
  have h (e : V × V) :
      (if e.2 ∉ closed G e.1 then ways S e else 0) ≤ f e + f (e.2,e.1) := by
    obtain ⟨u,v⟩ := e
    simp only
    split
    · rename_i hv
      rcases lt_trichotomy u v with hu | rfl | hu
      · have he : (u,v) ∈ eligible (G \ S) :=
          (eligible_mem _ _).mpr ⟨hu, fun H => hv (closed_left (mem_sdiff.mp H).1)⟩
        apply le_add_of_le_of_nonneg _ (hf _)
        simp [f, he]
      · exact (hv (mem_insert_self _ _)).elim
      have he : (v,u) ∈ eligible (G \ S) :=
        (eligible_mem _ _).mpr ⟨hu, fun H => hv (closed_right (mem_sdiff.mp H).1)⟩
      apply le_add_of_nonneg_of_le (hf _)
      simp [f, he, ways, mul_comm]
    exact add_nonneg (hf _) (hf _)
  have h₁ : (∑ e, f e) = available G S := by simp [f, available]
  have h₂ : (∑ e : V × V, f (e.2,e.1)) = ∑ e, f e :=
    Equiv.sum_comp (Equiv.prodComm V V) f
  calc
    _ = ∑ e : V × V, (if e.2 ∉ closed G e.1 then ways S e else 0) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun v _ => ?_
      simp only [outside, Nat.cast_sum, mul_sum, ways]
      rw [← sum_filter]
      exact sum_congr (by ext; simp) fun _ _ => rfl
    _ ≤ ∑ e : V × V, (f e + f (e.2,e.1)) := sum_le_sum fun e _ => h e
    _ = _ := by rw [sum_add_distrib, h₂, h₁, two_mul]

/-- A nearly blocked step concentrates the remaining points in a closed neighbourhood. -/
theorem neighborhood (G S : Finset (V × V)) (r : ℕ) (hg : simple G) (hs : S ⊆ G)
    (hne : S.Nonempty) (h : available G S ≤ (S.card : ℝ) * r) :
    ∃ v, outside G S v ≤ r := by
  by_contra! hbad
  have hs' := degree_sum_real (hg.sub hs)
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  have h₁ : (2 * (S.card : ℝ)) * (r + 1 : ℝ) ≤ 2 * available G S := by
    rw [← hs', sum_mul]
    refine le_trans (sum_le_sum fun v _ => ?_) (outside_bound G S)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.succ_le_of_lt (hbad v)))
      (by positivity)
  linarith

end EdgeOrders
