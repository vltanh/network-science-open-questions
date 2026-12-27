module

public import SnowballReplay.Moments

@[expose] public section

open Finset
noncomputable section

namespace SnowballReplay

variable {g : Rows} {s m h k : ℕ} {V : People} {p : ℝ}

theorem gain (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V)
    (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) :
    variance p V (simplified g s m h p) - variance p V (estimate g s m h p) =
      avg p V (missed g s m h) / hitChance p m := by
  rw [(baseline ht hV hp hp' hm).2, (exact_variance hs ht hV hp hp' hm).2,
    expected_missed hs ht hV]
  ring

theorem strict (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V)
    (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) :
    variance p V (estimate g s m h p) < variance p V (simplified g s m h p) ↔
      ∃ C ∈ targets g s m V, C ⊆ reach g h (V \ C) := by
  have ha := hitChance_pos hp hp' hm
  have hb := sub_pos.mpr (hitChance_lt hp' m)
  rw [← sub_pos, gain hs ht hV hp hp' hm, expected_missed hs ht hV,
    div_pos_iff_of_pos_right ha, mul_pos_iff_of_pos_left hb]
  constructor
  · intro he
    by_contra hh
    have e : avg p V (fun S => (z g s m h S : ℝ)) = avg p V (fun _ => 0) := by
      refine avg_congr fun S hS => ?_
      have h0 : covered g s m h S = ∅ := by
        apply eq_empty_of_forall_notMem
        intro C hC
        obtain ⟨hc,hr⟩ := (erasure hs ht hV hS).mp hC
        exact hh ⟨C,hc, Subset.trans hr (reach_mono (sdiff_subset_sdiff hS Subset.rfl))⟩
      rw [z, h0, card_empty, Nat.cast_zero]
    rw [e, avg_const] at he
    exact lt_irrefl _ he
  · rintro ⟨C,hC,he⟩
    refine sum_pos' (fun S _ => mul_nonneg (mass_pos hp hp' V S).le (Nat.cast_nonneg _))
      ⟨V,mem_powerset.mpr Subset.rfl,mul_pos (mass_pos hp hp' V V) ?_⟩
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨C,(erasure hs ht hV Subset.rfl).mpr ⟨hC,he⟩⟩)

theorem diagnostics (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V)
    (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) :
    avg p V (fun S => (1-hitChance p m)/(hitChance p m)^2 * need g s m h S) =
      variance p V (estimate g s m h p) ∧
    avg p V (fun S => (1-hitChance p m)/hitChance p m * z g s m h S) =
      variance p V (simplified g s m h p) - variance p V (estimate g s m h p) := by
  have ha := hitChance_pos hp hp' hm
  have hE := exact_variance hs ht hV hp hp' hm
  have lin : ∀ f g : People → ℝ, ∀ b : ℝ,
      avg p V (fun S => f S + b * g S) = avg p V f + b * avg p V g := by
    intro f g b
    unfold avg
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun S _ => by ring
  have scale : ∀ f : People → ℝ, ∀ b : ℝ,
      avg p V (fun S => b * f S) = b * avg p V f := by
    intro f b
    simpa only [zero_add] using avg_affine p V f 0 b
  have e := hE.1
  unfold estimate at e
  simp only [div_eq_inv_mul] at e
  rw [lin] at e
  rw [hE.2, (baseline ht hV hp hp' hm).2, ← e, scale, scale]
  constructor <;> ring

/-- Goodman's design with inclusion probability p, k outgoing names and
s stages after the initial interviews. -/
theorem goodman (hs : 0 < s) (hk : 0 < k) (hV : Lists g V k)
    (hp : 0 < p) (hp' : p < 1) :
    avg p V (estimate g s (s+k) s p) = (targets g s (s+k) V).card ∧
    variance p V (simplified g s (s+k) s p) - variance p V (estimate g s (s+k) s p) =
      avg p V (missed g s (s+k) s) / (1-(1-p)^(s+k)) :=
  ⟨(exact_variance hs le_rfl hV.1 hp hp' (Nat.add_pos_left hs k)).1,
   gain hs le_rfl hV.1 hp hp' (Nat.add_pos_right s hk)⟩

end SnowballReplay
