module

public import IsomerDelay.Join
public import IsomerDelay.Reduce
public import IsomerDelay.Size

public section

open Finset

namespace IsomerDelay

variable {V : Type*} {X Y Z F R S : Graph V} {a b c d : V}

variable [Fintype V] [DecidableEq V] {conn : Prop} {k : ℕ} {P : Graph V}

/-- The number of cut classes can grow by at most a factor eight for an edit
removing a packet from at most three pairs, independently of packet size. -/
theorem damage (v : Valid R) (h : mass R ≤ 6) {t : ℕ}
    (le : X ≤ Y + t • R) : (cuts Y).card ≤ 2^3 * (cuts X).card := by
  have sub : cuts (Y+R) ⊆ cuts X := by
    intro s hs
    obtain ⟨hy, hr⟩ := closed_add.mp (cut_mem.mp hs)
    exact cut_mem.mpr ((closed_add.mpr ⟨hy, hr.scale t⟩).mono le)
  exact (cut_budget Y v (k := 3) h).trans (Nat.mul_le_mul_left _ (card_le_card sub))

theorem fixup (v : Valid F) (w : Valid Y) (deg : degree F = degree Y)
    (goal : conn → Connected (P+Y))
    (bound : conn → (cuts (P+F)).card ≤ 2^3 * (cuts (P+Y)).card) :
    ∃ T, Valid T ∧ degree T = degree F ∧ (conn → Connected (P+T)) ∧ Small (P+F) (P+T) 12 := by
  by_cases c : conn
  · obtain ⟨T, vt, dt, ok, cost⟩ := repair v w deg (goal c) (bound c)
    exact ⟨T, vt, dt, fun _ => ok, cost⟩
  · exact ⟨F, v, rfl, (fun h => (c h).elim), by simp [Small, gap_refl]⟩

omit [DecidableEq V] in
theorem degree_cancel (h : degree (P+X) = degree (P+Y)) : degree X = degree Y := by
  funext i
  have := congrFun h i
  simp only [degree_add] at this
  omega

omit [DecidableEq V] in
theorem degree_congr (h : degree X = degree Y) (P : Graph V) :
    degree (P+X) = degree (P+Y) := by
  funext i
  simp only [degree_add, h]

theorem promote (vp : Valid P) (v : Valid X) (w : Valid Y) (eq : degree X = degree Y)
    (hp : 0 < Y a b) (enough : 2^k ≤ Y a b)
    (lim : 2^k = 1 ∨ Fintype.card V ^ 2 * 2^k ≤ Y a b)
    (src : conn → Connected (P+X)) (goal : conn → Connected (P+Y)) :
    ∃ T, Valid T ∧ degree T = degree X ∧ (conn → Connected (P+T)) ∧
      (2^k : ℕ) • edge a b ≤ T ∧ Packet (P+X) (P+T) := by
  let t := 2^k
  have ht : 0 < t := Nat.pow_pos (by decide)
  obtain ⟨R,S,vr,vs,rm,sm,hr,dr⟩ := reduce v w eq ht hp lim
  let E := t • edge a b
  have ve : Valid E := (edge_ok (w.ne hp)).scale t
  have he : E ≤ Y := copies w ht enough
  let G := X - t • R + t • S
  have vg : Valid G := (v.sub (vr.scale _)).add (vs.scale _)
  have h1 : E + G + t • R = X + t • (S + edge a b) := by
    have distr : t • (S + edge a b) = t • S + t • edge a b := by
      funext i j
      exact Nat.mul_add _ _ _
    simp only [E, G, distr]
    calc
      _ = (X - t • R + t • R) + (t • S + t • edge a b) := by ac_rfl
      _ = _ := by rw [sub_add hr]
  have deg : degree (E+G) = degree X := by
    funext i
    have h := congrArg (fun W => degree W i) h1
    simp only [degree_add, degree_scale, dr] at h
    rw [degree_add]
    omega
  have tail : degree G = degree (Y-E) := by
    apply degree_cancel (P := E)
    rw [deg, eq, add_comm E, sub_add he]
  have hg : conn → Connected (P+E+(Y-E)) := by
    rw [add_assoc, add_comm E, sub_add he]
    exact goal
  have changed : P+E+G+t • R = P+X+t • (S + edge a b) := by
    simpa only [add_assoc] using congrArg (P+·) h1
  have count (c : conn) : (cuts (P+E+G)).card ≤ 2^3 * (cuts (P+E+(Y-E))).card := by
    have le : P + X ≤ P+E+G+t • R := by rw [changed]; exact le_add _ _
    exact (damage vr rm le).trans
      (Nat.mul_le_mul_left _ (card_le_card ((src c).cuts_mono _)))
  obtain ⟨U, vu, du, ok, edit⟩ := fixup vg (w.sub ve) tail hg count
  refine ⟨E+U, ve.add vu, (degree_congr du E).trans deg, ?_, le_add _ _,
    k, R, S + edge a b, P+E+G, vr, vs.add (edge_ok (w.ne hp)), ?_, ?_, rm, ?_, ?_, changed, ?_⟩
  · rw [← add_assoc]
    exact ok
  · exact (vp.add ve).add vg
  · rw [show mass R = mass (S + edge a b) by simp only [mass, dr], mass_add, edge_mass]
    omega
  · rw [mass_add, edge_mass]
    omega
  · exact hr.trans (le_add' _ _)
  · rw [← add_assoc P E U]
    exact edit

end IsomerDelay
