module

public import BeauchampSwitch.Gain
import Mathlib.Tactic.Linarith

public section

open SimpleGraph Finset

namespace BeauchampSwitch

variable {V : Type*} {G : SimpleGraph V} {x w z : V}

/-- A walk in a tree without an immediate reversal is a shortest path. -/
private theorem no_four (ht : G.IsTree) (diam : ∀ u v, G.dist u v ≤ 3)
    {a b c d e : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) : False := by
  let p : G.Walk a e := .cons ab (.cons bc (.cons cd (.cons de .nil)))
  have path : p.IsPath := by
    rw [ht.isAcyclic.isPath_iff_isChain]
    simp [p, List.isChain_cons_cons, ab.ne, bc.ne, cd.ne, ac, bd, ce]
  obtain ⟨q, hq, len⟩ := ht.connected.exists_path_of_dist a e
  have eq := (ht.existsUnique_path a e).unique path hq
  rw [← eq] at len
  have h := diam a e
  rw [← len] at h
  simp [p] at h

private theorem end_leaves (ht : G.IsTree) (diam : ∀ u v, G.dist u v ≤ 3)
    {a : V} (ax : G.Adj a x) (xw : G.Adj x w) (aw : a ≠ w) :
    ∀ v, G.Adj w v → v ≠ x → Leaf G v w := by
  intro v wv vx
  refine ⟨wv.symm, ?_⟩
  intro b vb
  by_contra bw
  exact no_four ht diam ax xw wv vb aw vx.symm (Ne.symm bw)

variable [Fintype V]

private theorem other_neighbor (hc : G.Connected) (size : 2 < (Fintype.card V : ℚ))
    (hm : Median G x) (xw : G.Adj x w) : ∃ a, G.Adj x a ∧ a ≠ w := by
  by_contra no
  have leaf : Leaf G x w := ⟨xw, fun v xv ↦ by_contra fun vn ↦ no ⟨v,xv,vn⟩⟩
  linarith [leaf_score hc leaf, hm w]

private theorem balance (hc : G.Connected) (xw : G.Adj x w)
    (left : ∀ v, G.Adj x v → v ≠ w → Leaf G v x)
    (right : ∀ v, G.Adj w v → v ≠ x → Leaf G v w) :
    valency G x - valency G w = score G w - score G x := by
  classical
  have step (v : V) :
      (if G.Adj x v then (1 : ℚ) else 0) - (if G.Adj w v then 1 else 0) =
      (G.dist w v : ℚ) - G.dist x v - (if v = x then 2 else 0) + (if v = w then 2 else 0) := by
    by_cases vx : v = x
    · subst v
      norm_num [xw.ne, xw.symm, dist_eq_one_iff_adj.mpr xw.symm]
    by_cases vw : v = w
    · subst v
      norm_num [vx, xw, dist_eq_one_iff_adj.mpr xw]
    simp only [ite_eq_right vx, ite_eq_right vw, sub_zero, add_zero]
    by_cases xv : G.Adj x v
    · have lf := left v xv vw
      have nw : ¬ G.Adj w v := fun wv ↦ xw.ne.symm (lf.2 w wv.symm)
      rw [leaf_dist hc lf (Ne.symm vw)]
      norm_num [xv, nw, dist_eq_one_iff_adj.mpr xw.symm, dist_eq_one_iff_adj.mpr xv]
    by_cases wv : G.Adj w v
    · rw [leaf_dist hc (right v wv vx) (Ne.symm vx)]
      norm_num [xv, wv, dist_eq_one_iff_adj.mpr xw, dist_eq_one_iff_adj.mpr wv]
    have a := through hc xw right vw wv
    have b := through hc xw.symm left vx xv
    omega
  have e := sum_congr (s₁ := univ) rfl (fun v _ ↦ step v)
  simpa [valency, score, sum_sub_distrib, sum_add_distrib] using e

theorem short_gain (ht : G.IsTree) (diam : ∀ u v, G.dist u v ≤ 3) (hm : Median G x)
    (zw : G.Adj z w) (ne : x ≠ z) (fresh : ¬ G.Adj x z) (adm : G.dist x w ≤ G.dist x z) :
    beta G < beta (move G z w x) := by
  classical
  have hc := ht.connected
  have xnw : x ≠ w := by rintro rfl; exact fresh zw.symm
  have size : 2 < (Fintype.card V : ℚ) := by
    have n := card_le_univ ({x,w,z} : Finset V)
    simp [xnw, ne, zw.ne.symm] at n
    exact_mod_cast (show 2 < Fintype.card V by omega)
  have xw : G.Adj x w := by
    by_contra no
    have d := hc.one_lt_dist_of_ne_of_not_adj xnw no
    have b := ht.dist_eq_dist_add_one_of_adj x zw
    have c := diam x z
    have xw2 : G.edist x w = 2 := by
      rw [← (hc x w).coe_dist_eq_edist, show G.dist x w = 2 by omega]
      rfl
    obtain ⟨u, hu⟩ := (edist_eq_two_iff.mp xw2).2.2
    obtain ⟨xu, wu⟩ := G.mem_commonNeighbors.mp hu
    obtain ⟨a, xa, au⟩ := other_neighbor hc size hm xu
    have uz : u ≠ z := by rintro rfl; exact fresh xu
    exact no_four ht diam xa.symm xu wu.symm zw.symm au xnw uz
  obtain ⟨a, xa, aw⟩ := other_neighbor hc size hm xw
  have right := end_leaves ht diam xa.symm xw aw
  have left := end_leaves ht diam zw xw.symm ne.symm
  have bal := balance hc xw left right
  exact local_gain hc xw (right z zw.symm ne.symm) ne right (hm w) (by linarith [hm w])

end BeauchampSwitch
