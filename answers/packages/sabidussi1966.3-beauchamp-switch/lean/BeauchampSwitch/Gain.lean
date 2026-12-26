module

public import BeauchampSwitch.Leaf
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open SimpleGraph Finset

namespace BeauchampSwitch

variable {V : Type*} {G : SimpleGraph V} {x w z v : V}

theorem through (hc : G.Connected) (hx : G.Adj x w)
    (star : ∀ v, G.Adj w v → v ≠ x → Leaf G v w) (vw : v ≠ w) (non : ¬ G.Adj w v) :
    G.dist v w = G.dist v x + 1 := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist w v
  obtain ⟨u, wu, q, rfl⟩ := p.exists_eq_cons_of_ne vw.symm
  rw [Walk.length_cons] at hp
  have ql := dist_le q
  rw [dist_comm] at ql
  rw [dist_comm] at hp
  have e : u = x := by
    by_contra e
    have vu : v ≠ u := by rintro rfl; exact non wu
    rw [leaf_dist hc (star u wu e) vu] at ql
    omega
  subst u
  have tri := hx.reachable.dist_triangle_right v
  rw [dist_eq_one_iff_adj.mpr hx] at tri
  omega

variable [Fintype V]

private theorem positive_score (hc : G.Connected) (ne : x ≠ z) (v : V) : 0 < score G v := by
  obtain ⟨u, hu⟩ : ∃ u, v ≠ u := by
    by_cases e : v = z
    · exact ⟨x, e ▸ ne.symm⟩
    exact ⟨z, e⟩
  exact sum_pos' (fun u _ ↦ Nat.cast_nonneg _) ⟨u, mem_univ _, by
    exact_mod_cast hc.pos_dist_of_ne hu⟩

private theorem neighbor_score (hc : G.Connected) (xv : G.Adj x v) :
    score G v ≤ score G x + Fintype.card V - 2 := by
  classical
  have le (u : V) (_ : u ∈ univ) :
      (G.dist v u : ℚ) ≤ G.dist x u + 1 - (if u = v then (2 : ℚ) else 0) := by
    by_cases e : u = v
    · subst u
      norm_num [dist_eq_one_iff_adj.mpr xv]
    have tri := hc.dist_triangle (u := v) (v := x) (w := u)
    rw [dist_eq_one_iff_adj.mpr xv.symm, add_comm] at tri
    simp only [ite_eq_right e, sub_zero]
    exact_mod_cast tri
  simpa [score, sum_sub_distrib, sum_add_distrib] using sum_le_sum le

private theorem difference {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    a⁻¹ - b⁻¹ = (b - a) * (a * b)⁻¹ := by
  field_simp

private theorem gain {a b t : ℚ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ t) :
    (b - a) * (t * (t + 1))⁻¹ ≤ a⁻¹ - b⁻¹ := by
  have pos := ha.trans_le hab
  have pt := pos.trans_le hb
  rw [difference ha pos]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hab)
  apply (inv_le_inv₀ (by positivity) (by positivity)).2
  exact mul_le_mul (hab.trans hb) (by linarith) pos.le pt.le

theorem local_gain (hc : G.Connected) (hx : G.Adj x w) (hz : Leaf G z w) (ne : x ≠ z)
    (star : ∀ v, G.Adj w v → v ≠ x → Leaf G v w)
    (hs : score G x ≤ score G w)
    (hd : valency G w ≤ valency G x + (score G w - score G x) + 2) :
    beta G < beta (move G z w x) := by
  classical
  let H := move G z w x
  let d := score G w - score G x
  let t := score G z
  let k := (t * (t + 1))⁻¹
  let dx := (score H x)⁻¹ - (score G x)⁻¹
  let dw := (score H w)⁻¹ - (score G w)⁻¹
  obtain ⟨con, _, zval, val⟩ := leaf_formula hc hz ne
  have hxw := dist_eq_one_iff_adj.mpr hx
  have hwx := dist_eq_one_iff_adj.mpr hx.symm
  have orig := positive_score hc ne
  have post : ∀ v, 0 < score H v := positive_score con ne
  have tp : 0 < t := orig z
  have kp : 0 < k := by unfold k; positivity
  have zold : t = score G w + Fintype.card V - 2 := leaf_score hc hz
  have znew : score H z = t - (d + 1) := by
    rw [hxw] at zval
    change score H z = _ at zval
    unfold d
    push_cast at zval
    linarith
  have xnew : score H x = score G x - 1 := by simpa [hxw] using val x ne
  have wnew : score H w = score G w + 1 := by simpa [hwx] using val w hz.1.ne.symm
  have strict : 0 < dx + dw := by
    unfold dx dw
    rw [difference (post x) (orig x), difference (post w) (orig w)]
    rw [show score G x - score H x = 1 by linarith, show score G w - score H w = -1 by linarith,
        one_mul, neg_one_mul, ← sub_eq_add_neg, sub_pos]
    apply (inv_lt_inv₀ (mul_pos (post w) (orig w)) (mul_pos (post x) (orig x))).2
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (by linarith) hs (post x).le (orig w)
  have bound (v : V) (_ : v ∈ univ) :
      ((if G.Adj x v then (1 : ℚ) else 0) - (if G.Adj w v then 1 else 0) +
          (if v = z then d + 2 else 0)) * k +
        (if v = x then dx + k else 0) + (if v = w then dw - k else 0) ≤
      (score H v)⁻¹ - (score G v)⁻¹ := by
    by_cases vx : v = x
    · subst v
      simp [ne, hx.ne, hx.symm, dx]
    by_cases vw : v = w
    · subst v
      simp [vx, hz.1.ne.symm, hx, dw]
    simp only [ite_eq_right vx, ite_eq_right vw, add_zero]
    by_cases vz : v = z
    · subst v
      have non : ¬ G.Adj x z := fun a ↦ hx.ne (hz.2 x a.symm)
      have term := gain (t := t) (post z) (show score H z ≤ score G z from
        znew.le.trans (sub_le_self _ (show 0 ≤ d + 1 by unfold d; linarith))) le_rfl
      have ee : score G z - score H z = d + 1 := by rw [znew]; unfold t; ring
      rw [ee] at term
      simp only [ite_eq_right non, ite_eq_left hz.1.symm, ite_true]
      rw [show (0 : ℚ) - 1 + (d + 2) = d + 1 by ring]
      exact term
    rw [ite_eq_right vz, add_zero]
    have sv : score H v = _ := val v vz
    by_cases wv : G.Adj w v
    · have lf := star v wv vx
      have non : ¬ G.Adj x v := fun a ↦ hx.ne (lf.2 x a.symm)
      have xval := leaf_dist hc lf (Ne.symm vx)
      rw [dist_comm (u := x) (v := v), hxw] at xval
      have sv0 : score G v = t := (leaf_score hc lf).trans zold.symm
      rw [xval, dist_eq_one_iff_adj.mpr wv.symm, sv0] at sv
      push_cast at sv
      have new' : score H v = t + 1 := by linarith
      rw [ite_eq_right non, ite_eq_left wv, new', sv0, difference (by linarith) tp]
      unfold k
      rw [mul_comm (t + 1) t]
      exact le_of_eq (by ring)
    have dist := through hc hx star vw wv
    rw [dist] at sv
    push_cast at sv
    have ee : score G v - score H v = 1 := by linarith
    rw [ite_eq_right wv, sub_zero]
    by_cases xv : G.Adj x v
    · have le : score G v ≤ t := by linarith [neighbor_score hc xv]
      have := gain (post v) (show score H v ≤ score G v by linarith) le
      rw [ee] at this
      rw [ite_eq_left xv]
      exact this
    rw [ite_eq_right xv, zero_mul]
    exact sub_nonneg.mpr ((inv_le_inv₀ (orig v) (post v)).2 (by linarith))
  have b := sum_le_sum bound
  simp only [sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true] at b
  change (valency G x - valency G w + (d + 2)) * k + (dx + k) + (dw - k) ≤
    beta H - beta G at b
  have pos : 0 ≤ (valency G x - valency G w + (d + 2)) * k :=
    mul_nonneg (by unfold d; linarith) kp.le
  change beta G < beta H
  linarith

end BeauchampSwitch
