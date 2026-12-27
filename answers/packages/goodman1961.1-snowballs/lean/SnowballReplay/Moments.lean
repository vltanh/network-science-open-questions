module

public import SnowballReplay.Replay

@[expose] public section

open Finset
noncomputable section

namespace SnowballReplay

variable {g : Rows} {s m h : ℕ} {V B : People} {p a : ℝ}

theorem inverse_mean (ha : 0 < a) (n : ℕ) (u : ℝ) :
    binomial a n (fun i => u + i / a) = u + n := by
  simp only [div_eq_inv_mul, binomial_affine, inv_mul_cancel_left₀ ha.ne']

theorem inverse_square (ha : 0 < a) (n : ℕ) (u : ℝ) :
    binomial a n (fun i => (u + i / a - (u+n))^2) = (1-a)/a * n := by
  have eq : (fun i : ℕ => (u + i / a - (u+n))^2) =
      (fun i : ℕ => (-(n : ℝ) + a⁻¹ * i)^2) := by
    funext i
    rw [div_eq_inv_mul]
    ring
  rw [eq, binomial_square]
  field_simp
  ring

theorem baseline (ht : s ≤ h) (hV : Closed g V) (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) :
    avg p V (simplified g s m h p) = (targets g s m V).card ∧
    variance p V (simplified g s m h p) =
      (1-hitChance p m)/hitChance p m * (targets g s m V).card := by
  have ha := hitChance_pos hp hp' hm
  have eq : ∀ f : ℝ → ℝ, avg p V (fun S => f (simplified g s m h p S)) =
      binomial (hitChance p m) (targets g s m V).card (fun i => f (0 + i / hitChance p m)) := by
    intro f
    rw [← full_hit_law (targets_uniform g s m V) (targets_sub _ _ _ _)]
    refine avg_congr fun S hS => ?_
    rw [simplified, seeded ht hV hS, zero_add]
  have he := eq (fun x => x)
  rw [inverse_mean ha, zero_add] at he
  refine ⟨he,?_⟩
  rw [variance, he, eq (fun x => (x - (targets g s m V).card)^2)]
  simpa only [zero_add] using inverse_square ha (targets g s m V).card 0

theorem z_bound (ht : s ≤ h) (hV : Closed g V) (hB : B ⊆ outside (targets g s m V) V) :
    z g s m h B ≤ (targets g s m V).card := by
  unfold z
  rw [covered_eq ht hV (Subset.trans hB sdiff_subset)]
  exact card_le_card (filter_subset _ _)

theorem expected_z (ht : s ≤ h) (hV : Closed g V) (p : ℝ) (m : ℕ) :
    avg p V (fun S => (z g s m h S : ℝ)) =
      avg p (outside (targets g s m V) V) (fun B => (z g s m h B : ℝ)) := by
  rw [outside_law (targets_sub g s m V)]
  refine avg_congr fun B hB => ?_
  have he := fixed (I:=∅) ht hV hB (empty_subset _)
  rw [union_empty] at he
  conv_rhs => rw [← avg_const p (members (targets g s m V)) (z g s m h B : ℝ)]
  refine avg_congr fun I hI => ?_
  rw [z,z,fixed ht hV hB hI,he]

theorem expected_missed (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V) (p : ℝ) (m : ℕ) :
    avg p V (missed g s m h) =
      (1-hitChance p m) * avg p V (fun S => (z g s m h S : ℝ)) := by
  rw [outside_law (targets_sub g s m V), expected_z ht hV,
    ← zero_add ((1-hitChance p m) * _), ← avg_affine]
  refine avg_congr fun B hB => ?_
  have eq := joint hs ht hV hB p (fun r _ j => (r : ℝ) - (j : ℝ))
  rw [← show (fun j : ℕ => (z g s m h B : ℝ) + (-1) * j) =
      (fun j : ℕ => (z g s m h B : ℝ) - (j : ℝ)) by funext j; ring,
    binomial_affine, binomial_const] at eq
  refine Eq.trans ?_ (eq.trans (by ring))
  exact avg_congr fun I hI => unseeded hs ht hV (union_subset (Subset.trans hB sdiff_subset)
    (Subset.trans hI (targets_sub _ _ _ _))) m

theorem conditional (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V)
    (hB : B ⊆ outside (targets g s m V) V) (p : ℝ) (f : ℝ → ℝ) :
    avg p (members (targets g s m V)) (fun I => f (estimate g s m h p (B ∪ I))) =
      binomial (hitChance p m) ((targets g s m V).card - z g s m h B)
        (fun i => f (z g s m h B + i / hitChance p m)) := by
  simpa only [binomial_const, estimate] using
    joint hs ht hV hB p (fun r i _ => f ((r : ℝ) + i / hitChance p m))

/-- The mean and variance use the observed, replayed groups. -/
theorem exact_variance (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V)
    (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) :
    avg p V (estimate g s m h p) = (targets g s m V).card ∧
    variance p V (estimate g s m h p) =
      (1-hitChance p m)/hitChance p m *
        ((targets g s m V).card - avg p V (fun S => (z g s m h S : ℝ))) := by
  have ha := hitChance_pos hp hp' hm
  have he : avg p V (estimate g s m h p) = (targets g s m V).card := by
    rw [outside_law (targets_sub g s m V)]
    conv_rhs => rw [← avg_const p (outside (targets g s m V) V) ((targets g s m V).card : ℝ)]
    refine avg_congr fun B hB => ?_
    rw [conditional hs ht hV hB p (fun x => x), inverse_mean ha,
      Nat.cast_sub (z_bound ht hV hB)]
    ring
  refine ⟨he,?_⟩
  rw [variance, he, outside_law (targets_sub g s m V), expected_z ht hV, mul_sub, sub_eq_add_neg,
    ← neg_mul, ← avg_affine]
  refine avg_congr fun B hB => ?_
  rw [conditional hs ht hV hB p (fun x => (x - (targets g s m V).card)^2)]
  have eq := inverse_square ha ((targets g s m V).card - z g s m h B) (z g s m h B)
  have e : (z g s m h B : ℝ) + ↑((targets g s m V).card - z g s m h B) =
      (targets g s m V).card := by
    rw [Nat.cast_sub (z_bound ht hV hB)]
    ring
  rw [e, Nat.cast_sub (z_bound ht hV hB)] at eq
  exact eq.trans (by ring)

end SnowballReplay
