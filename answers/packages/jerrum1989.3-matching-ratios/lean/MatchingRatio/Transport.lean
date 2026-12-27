module

public import MatchingRatio.Extra

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] [Fintype V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

theorem Model.h_pos (h : Model G b K) (x : V) : 0 < height G b x := by
  obtain ⟨M,m⟩ : (states G ∅).Nonempty := by
    by_contra! no
    have p := h.perfect
    simp [Z,no] at p
  have nf : ¬ free M x := by simp [state_free m]
  unfold free at nf
  push Not at nf
  obtain ⟨e,em,xe⟩ := nf
  have xe' := h.graph e (state_sub m em)
  obtain ⟨a,c,_,rfl⟩ := card_eq_two.mp xe'
  obtain ⟨y,he⟩ : ∃ y, ({x,y} : Finset V) = {a,c} := by
    simp only [mem_insert,mem_singleton] at xe
    rcases xe with rfl|rfl
    · exact ⟨c,rfl⟩
    exact ⟨a,pair_comm _ _⟩
  have p := erase_state m em
  rw [empty_union,← he] at p
  apply lt_of_lt_of_le _ (C_le G b x y)
  unfold C ratio
  refine lt_of_lt_of_le ?_ (single_le_sum (fun _ m => h.wt_nn (state_ens m)) p)
  exact div_pos (prod_pos fun _ e => zero_lt_one.trans_le (h.lower _ (state_sub p e))) h.perfect

variable {r : ℝ}

theorem Model.extra_step (h : Model G b K) (e : ({x,v} : Finset V) ∈ G)
    (hr : 0 ≤ r) (c : Control G b S r) :
    extra G b S x * height G b v ≤
      (Fintype.card V : ℝ)^2 * r + extra G b S v * height G b x := by
  have p := order_pos x
  have nn := mul_nonneg (h.extra_nn S v) (h.h_nn x)
  have r1 := le_mul_of_one_le_left hr p
  have r2 : Fintype.card V * r ≤ (Fintype.card V : ℝ)^2 * r := by
    rw [sq,mul_assoc]
    exact le_mul_of_one_le_left (hr.trans r1) p
  by_cases vs : v ∈ S
  · exact (h.small_extra e hr c vs).trans (r1.trans (r2.trans (le_add_of_nonneg_right nn)))
  by_cases xs : x ∈ S
  · rw [show extra G b S x = 0 by simp [extra,xs],zero_mul]
    exact add_nonneg (by positivity) nn
  obtain ⟨w,hw⟩ := attain G b v
  by_cases wx : w = x
  · subst w
    rw [← hw,C_symm _ _ v]
    exact (mul_le_of_le_one_right (h.extra_nn _ _) (h.edge e)).trans
      ((h.extra_le hr c x).trans (r2.trans (le_add_of_nonneg_right nn)))
  have wv : w ≠ v := by
    rintro rfl
    rw [h.diag] at hw
    exact (h.h_pos w).ne hw
  have xv : x ≠ v := by rintro rfl; simpa using h.graph _ e
  let I := ((insert x S ∪ {v,w}).erase x \ (insert x S ∩ {v,w}))
  have a := h.exchange_bound (A := insert x S) (B := {v,w}) (x := x)
    (by simp [xv,Ne.symm wx]) (by simp)
  rw [← hw,extra,ite_eq_right xs]
  refine a.trans ?_
  have vi : v ∈ I := by simp [I,xv.symm,vs]
  rw [← add_sum_erase I _ vi,add_comm]
  apply add_le_add
  · calc
      _ ≤ ∑ _ ∈ I.erase v, Fintype.card V * r := by
        refine sum_le_sum ?_
        intro y hy
        simp only [I,mem_erase,mem_sdiff,mem_union,mem_inter,mem_insert,mem_singleton] at hy
        apply h.extra_move e hr c xs wx wv y hy.2.1.1 hy.1
        · tauto
        simp only [mem_inter,mem_insert,mem_singleton]
        tauto
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,sq,mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ _) (hr.trans r1)
  rw [toggle_next xs vs xv,show toggle ({v,w} : Finset V) {x,v} = {x,w} by
      ext; simp [toggle]; grind,extra,ite_eq_right vs]
  exact mul_le_mul_of_nonneg_left (C_le G b x w) (h.ratio_nn _)

end MatchingRatio
