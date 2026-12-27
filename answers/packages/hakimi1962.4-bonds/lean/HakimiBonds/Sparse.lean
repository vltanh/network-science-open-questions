module

public import HakimiBonds.Restore
public import HakimiBonds.Shores

@[expose] public section

open Finset
open scoped Classical

namespace HakimiBonds



variable {A B H : Adj} {V U W S T : Finset ℕ} {d : ℕ → ℕ} {x y m t : ℕ}
  {C D E : Finset Pair} {p : Pair}

theorem peel (hn : 4 ≤ V.card) (hs : ∑ z ∈ V, d z = 2*m)
    (hd : ∀ z ∈ V, d z ≤ m) :
    ∃ x ∈ V, ∃ y ∈ V.erase x, d x ≤ d y ∧
    (∑ z ∈ V.erase x, remainder d x y z = 2*(m-d x)) ∧
    ∀ z ∈ V.erase x, remainder d x y z ≤ m-d x := by
  obtain ⟨x,hx,hmin⟩ := V.exists_min_image d (card_pos.mp (by omega))
  have hc := card_erase_of_mem hx
  obtain ⟨y,hy,hmax⟩ := (V.erase x).exists_max_image d (card_pos.mp (by omega))
  have hxy := hmin y (mem_of_mem_erase hy)
  refine ⟨x,hx,y,hy,hxy,?_,?_⟩
  · have := remainder_sum hx hy hxy
    omega
  intro z hz
  by_cases he : z=y
  · have := hd y (mem_of_mem_erase hy)
    simp [he,remainder]
    omega
  simp only [remainder,ite_eq_right he,Nat.sub_zero]
  have hz' := mem_erase.mpr ⟨he,hz⟩
  have hc' := card_erase_of_mem hy
  have hc'' := card_erase_of_mem hz'
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (((V.erase x).erase y).erase z).card by omega)
  have hl := sum_erase_add V d hx
  have hr := sum_erase_add (V.erase x) d hy
  have ht := sum_erase_add ((V.erase x).erase y) d hz'
  have hl' := hmin w (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hw)))
  have hb := single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) hw
  have hu := hmax z hz
  omega

/-- Zeros may remain after an equal pair has been removed. -/
theorem sparse {V : Finset ℕ} {d : ℕ → ℕ} {m : ℕ}
    (hs : ∑ z ∈ V, d z = 2*m) (hd : ∀ z ∈ V, d z ≤ m) :
    ∃ A, Realizes A V d ∧ beta A V ≤ V.card := by
  by_cases hn : 4 ≤ V.card
  · obtain ⟨x,hx,y,hy,hxy,hs',hd'⟩ := peel hn hs hd
    obtain ⟨A,ha,hb⟩ := sparse hs' hd'
    obtain ⟨B,hB,hb'⟩ := restore_pendant hx hy hxy ha
    have := card_erase_add_one hx
    exact ⟨B,hB,by omega⟩
  obtain ⟨A,ha⟩ := matrix_exists hs hd
  refine ⟨A,ha,?_⟩
  by_cases hv : V.Nonempty
  · have ht := beta_upper A hv
    have hl := card_pos.mpr hv
    have he : V.card = 1 ∨ V.card = 2 ∨ V.card = 3 := by omega
    rcases he with h|h|h <;> rw [h] at ht ⊢ <;> omega
  rw [not_nonempty_iff_eq_empty.mp hv]
  simp [beta,bonds,cuts,cut_empty]
termination_by V.card
decreasing_by exact card_erase_lt_of_mem hx

end HakimiBonds
