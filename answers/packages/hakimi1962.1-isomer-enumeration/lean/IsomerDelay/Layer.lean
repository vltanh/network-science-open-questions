module

public import IsomerDelay.Port

public section

open Finset

namespace IsomerDelay

variable {V : Type*} {X Y Z F R S : Graph V} {a b c d : V}

variable [Fintype V] [DecidableEq V] {conn : Prop} {P : Graph V}

/-- A change of degree profile can be performed from every upper representative.
P can join isolated positions to one active position when testing connectivity.
The correction is measured in directed edge entries. -/
theorem layer (v : Valid X) (w : Valid Y) (ne : a ≠ b)
    {t u : ℕ} (ht : 0 < t) (hu : 0 < u)
    (pa : u ≤ degree X a) (pb : u ≤ degree X b)
    (off : ∀ z, a ≠ z → b ≠ z → 2 * degree X z + u ≤ mass X)
    (lim : t = 1 ∨ Fintype.card V ^ 2 * t ≤ u)
    (eq : degree X = degree (Y + t • edge a b))
    (src : conn → Connected (P+X)) (goal : conn → Connected (P+Y)) :
    ∃ R S G T, Valid R ∧ Valid S ∧ Valid G ∧ Valid T ∧
      mass R ≤ 6 ∧ mass S ≤ 4 ∧ t • R ≤ X ∧ G + t • R = X + t • S ∧
      Small G T 12 ∧ degree T = degree Y ∧ (conn → Connected (P+T)) := by
  obtain ⟨R,S,vr,vs,rm,sm,hr,dr⟩ := decrease v ne ht hu pa pb off lim
  let G := X - t • R + t • S
  have vg : Valid G := (v.sub (vr.scale _)).add (vs.scale _)
  have changed : G + t • R = X + t • S := by
    unfold G
    rw [swap_end, sub_add hr]
  have dg : degree G = degree Y := by
    funext i
    have h := congrArg (fun W => degree W i) changed
    simp only [degree_add, degree_scale, dr, eq, mul_add] at h
    omega
  have bound (c : conn) : (cuts (P+G)).card ≤ 2^3 * (cuts (P+Y)).card := by
    have le : P + X ≤ P+G+t • R := by
      rw [add_assoc, changed, ← add_assoc]
      exact le_add _ _
    exact (damage vr rm le).trans
      (Nat.mul_le_mul_left _ (card_le_card ((src c).cuts_mono _)))
  obtain ⟨T,vt,dt,ok,cost⟩ := fixup vg w dg goal bound
  refine ⟨R,S,G,T,vr,vs,vg,vt,rm,sm,hr,changed,?_,dt.trans dg,ok⟩
  have cancel (A B : Graph V) : P+A-(P+B) = A-B := by
    funext i j
    simp only [Pi.add_apply, Pi.sub_apply]
    omega
  simpa only [Small, gap, cancel] using cost

end IsomerDelay
