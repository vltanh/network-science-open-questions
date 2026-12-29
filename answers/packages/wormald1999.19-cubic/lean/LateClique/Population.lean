module

public import LateClique.Survival
public import LateClique.LastBounds

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {V : Type} [Fintype V] {d b i M t : ℕ} {G : Graph V} {x y : ℝ}


def liveCount (d : ℕ) (G : Graph V) : ℝ :=
  ∑ v, ∑ w, indicator (liveEdge d v w) G

lemma live_lower (h : singles d G) :
    indicator (fun G => ¬ ready d G) G ≤ liveCount d G := by
  unfold liveCount
  have he (v w : V) : 0 ≤ indicator (liveEdge d v w) G := by
    unfold indicator
    split <;> simp
  unfold indicator
  split
  · rename_i hn
    unfold ready at hn
    push Not at hn
    obtain ⟨v,hv,w,hw,hvw⟩ := hn h
    have hl : liveEdge d v w G := ⟨hv,hw,hvw⟩
    have h1 := single_le_sum (f := fun w => indicator (liveEdge d v w) G)
      (fun w _ => he v w) (mem_univ w)
    have h2 := single_le_sum (f := fun v => ∑ w, indicator (liveEdge d v w) G)
      (fun v _ => sum_nonneg fun w _ => he v w) (mem_univ v)
    simpa only [indicator,ite_eq_left hl] using h1.trans h2
  exact sum_nonneg fun v _ => sum_nonneg fun w _ => he v w

lemma live_upper (s : Stage d i G) :
    liveCount d G ≤ (2*(i:ℝ)+1)*d := by
  let A := active d univ G
  have hf (v) : (∑ w, indicator (liveEdge d v w) G) ≤ if v ∈ A then (d:ℝ) else 0 := by
    by_cases hv : v ∈ A
    · rw [ite_eq_left hv]
      refine le_trans (b := ∑ w, if w ∈ neighbors G v then (1:ℝ) else 0) ?_ ?_
      · apply sum_le_sum
        intro w _
        unfold indicator
        split
        · rename_i h
          simp [h.2.2]
        split <;> simp
      rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast s.valid.bound v
    simp only [indicator,liveEdge,show v ∉ active d univ G from hv,false_and,
      ite_false,sum_const_zero,ite_eq_right hv,le_rfl]
  have hi := s.index
  have ha : #A ≤ 2*i+1 := (active_bounds d univ G).1.trans (by omega)
  refine le_trans (sum_le_sum fun v _ => hf v) ?_
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (by positivity)

lemma run_stage_compare (s : Stage d (M+t) G) (hm : 100*d^2 ≤ M)
    {f g : Graph V → ℝ} (h : ∀ G, Stage d M G → f G ≤ g G) :
    run d f t G ≤ run d g t G := by
  induction t generalizing G with
  | zero => exact h G s
  | succ t ih =>
    rw [run,run,ite_eq_left s.live,ite_eq_left s.live]
    exact div_le_div_of_nonneg_right (sum_le_sum fun p hp =>
      ih (s.next (hm.trans (Nat.le_add_right M t)) hp)) s.card_pos.le

lemma run_live (h : singles d G) (t : ℕ) :
    run d (indicator (fun G => ¬ ready d G)) t G ≤ run d (liveCount d) t G := by
  induction t generalizing G with
  | zero => exact live_lower h
  | succ t ih =>
    rw [run,run]
    split
    · exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => ih h.next) (by positivity)
    exact ih h

def conflictCost (d i M : ℕ) : ℝ :=
  (shifted d M / shifted d i)^2 * ((2*(i:ℝ)+1)*d)

lemma conflictCost_nonneg (d i M : ℕ) : 0 ≤ conflictCost d i M := by
  unfold conflictCost
  positivity

lemma live_probability (s : Stage d (M+t) G) (hm : 100*d^2 ≤ M) :
    run d (indicator (fun G => ¬ ready d G)) t G ≤
      indicator (fun G => ¬ singles d G) G + conflictCost d (M+t) M := by
  by_cases h : singles d G
  · rw [show indicator (fun G => ¬ singles d G) G = 0 by simp [indicator,h],zero_add]
    apply le_trans (run_live h t)
    apply le_trans _ (mul_le_mul_of_nonneg_left (live_upper s) (sq_nonneg _))
    unfold liveCount
    rw [run_sum,mul_sum]
    apply sum_le_sum
    intro a _
    rw [run_sum,mul_sum]
    exact sum_le_sum fun b _ => live_bound s hm h a b
  rw [show indicator (fun G => ¬ singles d G) G = 1 by simp [indicator,h]]
  exact le_trans (prob_bounds _ _ _ _).2 (le_add_of_nonneg_right (conflictCost_nonneg _ _ _))

lemma run_plus (d t : ℕ) (f g : Graph V → ℝ) (G : Graph V) :
    run d (fun J => f J + g J) t G = run d f t G + run d g t G := by
  have h := track_plus d t (fun J _ => f J) (fun J _ => g J) G 0
  rw [track_run,track_run,track_run] at h
  exact h

lemma population_bound (V : Type) [Fintype V] (hd : 1 ≤ d) (hm : 100*d^2 ≤ M)
    (hi : M ≤ i) (ht : i ≤ d * Fintype.card V / 2) :
    run d (indicator (fun G => ¬ ready d G))
        (d * Fintype.card V / 2 - M) (emptyGraph : Graph V) ≤
      run d (indicator (fun G => ¬ singles d G))
        (d * Fintype.card V / 2 - i) (emptyGraph : Graph V) + conflictCost d i M := by
  let T := d * Fintype.card V / 2
  have hs := starting_stage V hd (hm.trans hi) (show T-i+i = T by omega)
  have hh : T-M = T-i+(i-M) := by omega
  conv_lhs => rw [hh,run_add]
  conv_rhs => rhs; rw [← run_const d (T-i) (conflictCost d i M) (emptyGraph : Graph V)]
  rw [← run_plus]
  apply run_stage_compare hs (hm.trans hi)
  intro G s
  have h := live_probability (G := G) (t := i-M) (by rw [Nat.add_sub_of_le hi]; exact s) hm
  rw [Nat.add_sub_of_le hi] at h
  exact h

end LateClique
