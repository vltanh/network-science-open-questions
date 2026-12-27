module

public import SnowballReplay.File

@[expose] public section

open Finset
noncomputable section

namespace SnowballReplay

variable {g g' : Rows} {s m h : ℕ} {S V A : People} {p : ℝ}

theorem fibre_rows (hrows : ∀ x ∈ A, g x = g' x) (h : ℕ) :
    fibre g h A = fibre g' h A := by
  suffices aux : ∀ g₁ g₂ : Rows, (∀ x ∈ A, g₁ x = g₂ x) →
      fibre g₁ h A ⊆ fibre g₂ h A from
    Subset.antisymm (aux g g' hrows) (aux g' g fun x hx => (hrows x hx).symm)
  intro g₁ g₂ he S hS
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hS
  have h₃ : ∀ x ∈ reach g₁ h S, g₁ x = g₂ x := by rwa [h₂]
  exact mem_filter.mpr ⟨h₁, (reach_congr h₃ Subset.rfl).symm.trans h₂⟩

theorem same_file (hrows : ∀ x ∈ A, g x = g' x) (s m h : ℕ) (p : ℝ) :
    project g h p (estimate g s m h p) A =
      project g' h p (estimate g' s m h p) A := by
  rw [project,project,← fibre_rows hrows]
  congr 1
  refine sum_congr rfl fun S hS => ?_
  have h₁ : ∀ x ∈ reach g h S, g x = g' x := by rwa [(mem_filter.mp hS).2]
  obtain ⟨hf,hc⟩ := observable h₁ s m
  rw [estimate,estimate,need,need,z,z,hf,hc]

theorem same_average (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V) (hA : A ⊆ V)
    (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) :
    project g h p (simplified g s m h p) A = project g h p (estimate g s m h p) A := by
  have e := histories hs ht hV hp hp' hm (fun J => if J = A then 1 else 0)
  simp only [avg,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,← sum_filter,fibre_sub hA,
    file_mean hA g h hp hp'] at e
  by_cases hh : (fibre g h A).Nonempty
  · exact mul_left_cancel₀ (sum_pos (fun S _ => mass_pos hp hp' V S) hh).ne' e
  · simp [project,not_nonempty_iff_eq_empty.mp hh]

theorem average_gain (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V)
    (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) :
    variance p V (simplified g s m h p) -
      variance p V (fun S => project g h p (estimate g s m h p) (reach g h S)) =
    avg p V (missed g s m h) / hitChance p m +
      ((1-hitChance p m)/hitChance p m)^2 * avg p V
        (fun S => (z g s m h S -
          project g h p (fun I => (z g s m h I : ℝ)) (reach g h S))^2) := by
  have ha := hitChance_pos hp hp' hm
  rw [← gain hs ht hV hp hp' hm, ← sub_add_sub_cancel
    (variance p V (simplified g s m h p)) (variance p V (estimate g s m h p))
    (variance p V (fun S => project g h p (estimate g s m h p) (reach g h S))),
    (pythagoras hV h hp hp' (estimate g s m h p)).2]
  congr 1
  rw [avg,avg,mul_sum]
  refine sum_congr rfl fun S _ => ?_
  have hf : (fibre g h (reach g h S)).Nonempty :=
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (seed_sub _ _ _),rfl⟩⟩
  have e := (eq_div_iff ha.ne').mpr (pointwise g s m h p S ha)
  rw [e,project_formula g s m h hp hp' hm _ hf]
  ring

end SnowballReplay
