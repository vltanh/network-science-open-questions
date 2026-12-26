module

public import IsomerDelay.Promote

public section

open Finset

namespace IsomerDelay

variable {V : Type*} {X Y Z F R S : Graph V} {a b c d : V}

variable [Fintype V] {conn : Prop} {L : Graph V} {r : V → ℕ}

omit [Fintype V] in
theorem left_split (X Y : Graph V) : (X ⊓ Y) + (X-Y) = X := by
  funext i j
  simp only [Pi.add_apply, Pi.inf_apply, Pi.sub_apply]
  omega

omit [Fintype V] in
theorem right_split (X Y : Graph V) : (X ⊓ Y) + (Y-X) = Y := by
  rw [inf_comm, left_split]

theorem difference (eq : degree X = degree Y) : degree (X-Y) = degree (Y-X) := by
  apply degree_cancel (P := X ⊓ Y)
  rw [left_split, right_split, eq]

theorem gap_pos (eq : degree X = degree Y) (ne : X ≠ Y) : 0 < gap Y X := by
  by_contra! le
  have hy : mass (Y-X) = 0 := Nat.eq_zero_of_le_zero le
  have hx : mass (X-Y) = 0 := by simpa only [mass, difference eq] using hy
  apply ne
  exact (left_split X Y).symm.trans (by rw [no_edges hx, ← no_edges hy, right_split])

theorem saving (e : R ≤ Y - X) (z : R ≤ F) :
    gap Y ((X ⊓ Y) + F) + mass R ≤ gap Y X := by
  unfold gap
  rw [← mass_add]
  apply mass_mono
  intro i j
  have hi := e i j
  have hj := z i j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.inf_apply] at *
  omega

variable [DecidableEq V]

theorem advance (x : Fibre L r conn X) (y : Fibre L r conn Y) (ne : X ≠ Y) :
    ∃ Z t, Fibre L r conn Z ∧ Packet X Z ∧ X ⊓ Y ≤ Z ∧
      gap Y Z + t ≤ gap Y X ∧ gap Y X ≤ (2 * Fintype.card V ^ 4) * t := by
  obtain ⟨vx, lx, dx, cx⟩ := x
  obtain ⟨vy, ly, dy, cy⟩ := y
  have de := dx.trans dy.symm
  have eq := difference de
  obtain ⟨a,b,k,hp,cap,lim,bound⟩ := choose_packet (gap_pos de ne)
  obtain ⟨T, vt, dt, good, le, step⟩ :=
    promote (vx.inf vy) (vx.sub vy) (vy.sub vx) eq hp cap lim
      (conn := conn) (by rw [left_split]; exact cx) (by rw [right_split]; exact cy)
  rw [left_split] at step
  refine ⟨(X ⊓ Y) + T, 2^k, ⟨(vx.inf vy).add vt,
    (le_inf lx ly).trans (le_add _ _), ?_, good⟩, step, le_add _ _, ?_, bound⟩
  · rw [degree_congr dt, left_split, dx]
  · have cost := saving (copies (vy.sub vx) (Nat.pow_pos (by decide)) cap) le
    rw [mass_scale, edge_mass] at cost
    omega

end IsomerDelay
