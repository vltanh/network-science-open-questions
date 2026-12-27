module

public import SnowballReplay.History

@[expose] public section

open Finset
noncomputable section

namespace SnowballReplay

/-- A file is indexed by its interviewed set in a fixed population.
Histories are replayed from this set alone. -/
def fibre (g : Rows) (h : ℕ) (A : People) : Groups :=
  A.powerset.filter (fun S => reach g h S = A)

/-- Average over all histories compatible with the file.
Values on impossible files play no role. -/
def project (g : Rows) (h : ℕ) (p : ℝ) (f : People → ℝ) (A : People) : ℝ :=
  (∑ S ∈ fibre g h A, mass p A S * f S) / ∑ S ∈ fibre g h A, mass p A S

variable {g : Rows} {s m h : ℕ} {V A : People} {p : ℝ}

theorem fibre_sub (hA : A ⊆ V) (g : Rows) (h : ℕ) :
    V.powerset.filter (fun S => reach g h S = A) = fibre g h A := by
  ext S
  simp only [mem_filter,mem_powerset,fibre]
  refine ⟨fun ⟨_,he⟩ => ⟨?_,he⟩,fun ⟨hs,he⟩ => ⟨Subset.trans hs hA,he⟩⟩
  rw [← he]
  exact seed_sub _ _ _

theorem mass_sub (hA : A ⊆ V) {S : People} (hS : S ⊆ A) (p : ℝ) :
    mass p V S = (1-p)^(V.card - A.card) * mass p A S := by
  have h₁ := card_le_card hA
  have h₂ := card_le_card hS
  rw [mass,mass,show V.card-S.card=V.card-A.card+(A.card-S.card) by omega,pow_add]
  ring

theorem file_mean (hA : A ⊆ V) (g : Rows) (h : ℕ) (hp : 0 < p) (hp' : p < 1)
    (f : People → ℝ) :
    ∑ S ∈ fibre g h A, mass p V S * f S =
      (∑ S ∈ fibre g h A, mass p V S) * project g h p f A := by
  by_cases hF : (fibre g h A).Nonempty
  · have hd : 0 < ∑ S ∈ fibre g h A, mass p A S := sum_pos (fun S _ => mass_pos hp hp' A S) hF
    have eq : ∀ S ∈ fibre g h A, mass p V S = (1-p)^(V.card-A.card) * mass p A S :=
      fun S hS => mass_sub hA (mem_powerset.mp (mem_filter.mp hS).1) p
    rw [sum_congr rfl eq, ← mul_sum, mul_assoc, project, mul_div_cancel₀ _ hd.ne',mul_sum]
    refine sum_congr rfl fun S hS => ?_
    rw [eq S hS,mul_assoc]
  · simp [not_nonempty_iff_eq_empty.mp hF]

theorem projection (hV : Closed g V) (h : ℕ) (hp : 0 < p) (hp' : p < 1)
    (f φ : People → ℝ) :
    avg p V (fun S => φ (reach g h S) * f S) =
      avg p V (fun S => φ (reach g h S) * project g h p f (reach g h S)) := by
  have hmap : ∀ S ∈ V.powerset, reach g h S ∈ V.powerset :=
    fun S hS => mem_powerset.mpr (reach_sub hV (mem_powerset.mp hS))
  unfold avg
  conv_lhs => rw [← sum_fiberwise_of_maps_to hmap]
  conv_rhs => rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun A hA => ?_
  rw [fibre_sub (mem_powerset.mp hA)]
  calc
    _ = φ A * ∑ S ∈ fibre g h A, mass p V S * f S := by
      rw [mul_sum]
      refine sum_congr rfl fun S hS => ?_
      dsimp only
      rw [(mem_filter.mp hS).2]
      ring
    _ = _ := by
      rw [file_mean (mem_powerset.mp hA) g h hp hp',sum_mul,mul_sum]
      refine sum_congr rfl fun S hS => ?_
      dsimp only
      rw [(mem_filter.mp hS).2]
      ring

theorem pythagoras (hV : Closed g V) (h : ℕ) (hp : 0 < p) (hp' : p < 1)
    (f : People → ℝ) :
    avg p V (fun S => project g h p f (reach g h S)) = avg p V f ∧
    variance p V f - variance p V (fun S => project g h p f (reach g h S)) =
      avg p V (fun S => (f S - project g h p f (reach g h S))^2) := by
  have he := projection hV h hp hp' f (fun _ => 1)
  simp only [one_mul] at he
  refine ⟨he.symm,?_⟩
  have hx := projection hV h hp hp' f (fun A => 2*(project g h p f A - avg p V f))
  rw [variance,variance,← he]
  refine sub_eq_zero.mp ?_
  rw [← sub_self (avg p V (fun S => 2*(project g h p f (reach g h S) - avg p V f) *
      project g h p f (reach g h S)))]
  conv_rhs => lhs; rw [← hx]
  simp only [avg, ← sum_sub_distrib]
  refine sum_congr rfl fun S _ => ?_
  ring

theorem pointwise (g : Rows) (s m h : ℕ) (p : ℝ) (S : People) (ha : 0 < hitChance p m) :
    estimate g s m h p S * hitChance p m =
      (targets g s m (reach g h S)).card - (1-hitChance p m) * z g s m h S := by
  have hz : covered g s m h S ⊆ found g s m h S := filter_subset _ _
  rw [estimate,need,card_sdiff_of_subset hz,Nat.cast_sub (card_le_card hz),add_mul,
    div_mul_cancel₀ _ ha.ne',z,found]
  ring

theorem project_formula (g : Rows) (s m h : ℕ) (hp : 0 < p) (hp' : p < 1) (hm : 0 < m)
    (A : People) (hF : (fibre g h A).Nonempty) :
    project g h p (estimate g s m h p) A =
      ((targets g s m A).card - (1-hitChance p m) *
        project g h p (fun S => (z g s m h S : ℝ)) A) / hitChance p m := by
  have ha := hitChance_pos hp hp' hm
  have hd : 0 < ∑ S ∈ fibre g h A, mass p A S := sum_pos (fun S _ => mass_pos hp hp' A S) hF
  unfold project
  rw [div_eq_div_iff hd.ne' ha.ne',sub_mul,mul_assoc,div_mul_cancel₀ _ hd.ne',
    sum_mul,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun S hS => ?_
  rw [mul_assoc,pointwise g s m h p S ha,(mem_filter.mp hS).2]
  ring

end SnowballReplay
