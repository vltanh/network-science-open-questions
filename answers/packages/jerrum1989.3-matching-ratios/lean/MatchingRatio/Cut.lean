module

public import MatchingRatio.Local

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

noncomputable def ave (G : Edges V) (b : Finset V → ℝ) (A : Finset V) (F : Edges V) :=
  ∑ M ∈ states G A, wt G b M * #(M ∩ F)

noncomputable def gain (G : Edges V) (b : Finset V → ℝ) (A : Finset V) (F : Edges V) :=
  ave G b ∅ F * ratio G b A - ave G b A F

theorem Model.gain_eq (h : Model G b K) (A : Finset V) (F : Edges V) :
    gain G b A F = ∑ p ∈ both G ∅ A, pair G b p *
      ((#(p.1 ∩ F) : ℝ) - #(p.2 ∩ F)) := by
  have e : ratio G b ∅ * ave G b A F = ave G b A F := by rw [h.unit,one_mul]
  unfold gain
  rw [← e]
  unfold ratio ave both
  rw [sum_mul_sum,sum_mul_sum,sum_product,← sum_sub_distrib]
  refine sum_congr rfl fun M _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun N _ => by unfold pair; dsimp; ring

theorem edge_mass (g : Pairs G) (eg : E ∈ G) (dis : Disjoint A E) (b : Finset V → ℝ) :
    (∑ M ∈ states G A with E ∈ M, wt G b M) = b E * ratio G b (A ∪ E) := by
  unfold ratio
  rw [mul_sum]
  apply sum_bij (fun M _ => M.erase E)
  · intro M m
    exact erase_state (mem_filter.mp m).1 (mem_filter.mp m).2
  · intro M m N n eq
    have p := congrArg (insert E) eq
    simpa only [insert_erase (mem_filter.mp m).2,insert_erase (mem_filter.mp n).2] using p
  · intro M m
    obtain ⟨v,x,_,rfl⟩ := card_eq_two.mp (g E eg)
    have hv : v ∈ A ∪ ({v,x} : Finset V) := by simp
    have hv' := fresh m hv (show v ∈ ({v,x} : Finset V) by simp)
    refine ⟨insert {v,x} M,mem_filter.mpr ⟨?_,mem_insert_self _ _⟩,erase_insert hv'⟩
    have p := insert_state m eg hv (by simp)
    have eq : (A ∪ {v,x}) \ {v,x} = A := by
      ext y
      have a : y ∈ A → y ∉ ({v,x} : Finset V) := fun m => disjoint_left.mp dis m
      simp only [mem_sdiff,mem_union]
      tauto
    rwa [eq] at p
  exact fun _ m => erase_wt _ _ (mem_filter.mp m).2

noncomputable def freq (G : Edges V) (b : Finset V → ℝ) (A E : Finset V) :=
  ∑ M ∈ states G A with E ∈ M, wt G b M

noncomputable def diff (G : Edges V) (b : Finset V → ℝ) (A E : Finset V) :=
  freq G b ∅ E * ratio G b A - freq G b A E

theorem ave_eq (G : Edges V) (b : Finset V → ℝ) (A : Finset V) (F : Edges V) :
    ave G b A F = ∑ e ∈ F, freq G b A e := by
  have eq (M : Edges V) : F.filter (· ∈ M) = M ∩ F := by ext; simp [and_comm]
  calc
    _ = ∑ M ∈ states G A, ∑ f ∈ F, if f ∈ M then wt G b M else 0 := by
      refine sum_congr rfl fun M _ => ?_
      rw [← sum_filter,eq,sum_const,nsmul_eq_mul,mul_comm]
    _ = _ := by rw [sum_comm]; simp [freq,sum_filter]

theorem gain_sum (G : Edges V) (b : Finset V → ℝ) (A : Finset V) (F : Edges V) :
    gain G b A F = ∑ e ∈ F, diff G b A e := by
  simp only [gain,ave_eq,sum_mul,← sum_sub_distrib,diff]

end MatchingRatio
