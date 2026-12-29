module

public import LateClique.Marked
public import LateClique.Endpoint

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Sum

variable {m k d t j : ℕ} {E U : EdgeSet k} {R : Finset (Fin m)}
  {G : Graph (Fin k ⊕ Fin m)} {I : Graph (Fin k)} {J : Graph (Fin m)}
  {x y : Fin k} {v w : Fin m} {g : Schedule k → EdgeHistory (Fin m) → ℝ}

def mixedTest (E U : EdgeSet k) (r : ℕ) (g : Schedule k → EdgeHistory (Fin m) → ℝ)
    (_ : Graph (Fin m)) (w : EdgeHistory (Fin m)) :=
  scheduleMean E U r (fun σ => g σ w)

lemma terminal_mix_step (E U : EdgeSet k) (hpos : 0 < #U+j)
    (s : ExactStage d j J) (hr : ready d J) (g : Schedule k → EdgeHistory (Fin m) → ℝ) :
    history d j J (mixedTest E U j g) =
    (outsidePairs j * history d j J (mixedTest E U (j-1) g) +
      ∑ p ∈ U, history d j J (mixedTest E (U.erase p) j (insertTest g p.1 p.2))) /
        pairCount E U j := by
  let h (p : Fin k × Fin k) := mixedTest E (U.erase p) j (insertTest g p.1 p.2)
  rw [← history_scale,← history_sum d j J U h,← history_plus,← history_div]
  apply history_ready s hr
  intro H w hw
  unfold h mixedTest insertTest
  rw [hw]
  exact schedule_step E U j _ hpos

lemma terminal_mix_outer (E U : EdgeSet k) (s : ExactStage d j J) (h : ready d J)
    (ho : options d univ J = outerOptions R) (hr : #R = 2*j)
    (g : Schedule k → EdgeHistory (Fin m) → ℝ) :
    (∑ p ∈ outerOptions R, history d (j-1) (link J p.1 p.2)
      (mixedTest E U (j-1) (shiftTest g p.1 p.2))) =
        2 * outsidePairs j * history d j J (mixedTest E U (j-1) g) := by
  cases j with
  | zero =>
    have he : R = ∅ := card_eq_zero.mp (by omega)
    simp [he,outerOptions,outsidePairs]
  | succ j =>
    have hn := ready_options s h
    have h0 : (0:ℝ) < #(options d univ J) := by exact_mod_cast card_pos.mpr hn
    have hh := outer_count hr
    rw [← ho] at hh ⊢
    rw [← hh,history,ite_eq_left hn,mul_div_cancel₀ _ h0.ne',Nat.add_sub_cancel]
    unfold mixedTest shiftTest
    congr!

lemma marked_terminal (E : EdgeSet k) (he : Target d E) (t : ℕ)
    (hu : U ⊆ E) (hr : #R = 2*j) (hg : LastState d E U R (splitGraph I J))
    (s : ExactStage d j J) (h : ready d J) (ht : #U+j = t)
    (g : Schedule k → EdgeHistory (Fin m) → ℝ) :
    markedRun d E t (splitGraph I J) g = history d j J (mixedTest E U j g) := by
  induction t generalizing U R j I J g with
  | zero =>
    have hj : j = 0 := by omega
    have hU : U = ∅ := card_eq_zero.mp (by omega)
    have hR : R = ∅ := card_eq_zero.mp (by omega)
    subst j U R
    simp [markedRun,history,indicator,hg.endgame he,mixedTest,readHistory]
  | succ t ih =>
    let G := splitGraph I J
    let f := branch d E t G g
    have hpos : 0 < #U+j := by omega
    have hn : (options d univ G).Nonempty := by
      have h' : 0 < (#(options d univ G):ℝ) := by
        rw [option_count hg he hu hr]
        exact mul_pos (by norm_num) (pair_live he hu hpos)
      exact card_pos.mp (by exact_mod_cast h')
    have hsec := sectors hg he hu f (branch_symm _ _ _ _ _)
    have ho : options d univ J = outerOptions R := by
      ext ⟨v,w⟩
      exact split_option_right.symm.trans (hg.outer_option v w)
    have hleft : (∑ p ∈ insidePairs E U, f (inl p.1) (inl p.2)) =
        ∑ p ∈ U, history d j J (mixedTest E (U.erase p) j (insertTest g p.1 p.2)) := by
      apply Eq.trans (sum_subset (he.inside hu) (by
        rintro ⟨x,y⟩ hp hn
        exact branch_zero (forbidden_zero _ _ _ hp hn) g)).symm
      apply sum_congr rfl
      rintro ⟨x,y⟩ hp
      have h' := hg.left_move he hu hp
      rw [split_link_left] at h'
      dsimp only [f,G]
      rw [branch_left]
      exact ih ((erase_subset _ _).trans hu) hr h' s h
        (by have := card_erase_add_one hp; omega) _
    have hcross : (∑ p ∈ support U ×ˢ R, f (inl p.1) (inr p.2)) = 0 :=
      sum_eq_zero (fun _ _ => branch_zero (mixed_zero _ _ _ _ _ _) g)
    have hright : (∑ p ∈ outerOptions R, f (inr p.1) (inr p.2)) =
        2 * outsidePairs j * history d j J (mixedTest E U (j-1) g) := by
      rw [← terminal_mix_outer E U s h ho hr g]
      apply sum_congr rfl
      rintro ⟨v,w⟩ hp
      obtain ⟨hj,hr'⟩ := outer_remove hp hr
      have h' := hg.right_move hp
      rw [split_link_right] at h'
      have hp' : (v,w) ∈ options d univ J := ho.symm ▸ hp
      have s' : ExactStage d (j-1+1) J := by rwa [Nat.sub_add_cancel hj]
      dsimp only [f,G]
      rw [branch_right]
      exact ih hu hr' h' (s'.next hp') (ready_link h hp') (by omega) _
    rw [hleft,hcross,hright] at hsec
    rw [marked_step hn,option_count hg he hu hr,terminal_mix_step _ _ hpos s h]
    rw [hsec]
    ring

lemma marked_endpoint (hd : 1 ≤ d) (E : EdgeSet k) (he : Target d E)
    (s : ExactStage d j J) (h : ready d J) (g : Schedule k → EdgeHistory (Fin m) → ℝ) :
    markedRun d E (j+d*k/2) (splitGraph emptyGraph J) g =
      history d j J (mixedTest E E j g) := by
  have hg : LastState d E E (active d univ J) (splitGraph emptyGraph J) := by
    refine ⟨split_valid (empty_valid _ _) s.valid,?_,?_,?_,?_⟩
    · intro x y hxy
      simp [splitGraph,emptyGraph]
    · intro x y
      exact id
    · intro y
      have hh := h.1 y
      have hb := s.valid.bound y
      simp
      split <;> omega
    exact fun x hx y hy => h.2 x hx y hy
  have ha := (active_singles h.1).trans s.index
  exact marked_terminal E he _ (Subset.refl _) ha hg s h
    (by rw [Nat.mul_comm d k,← he.size hd]; omega) _

end LateClique
