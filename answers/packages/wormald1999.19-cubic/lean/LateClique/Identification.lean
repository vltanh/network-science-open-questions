module

public import LateClique.Sectors

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Sum

variable {m k d j : ℕ} {E U : EdgeSet k} {R : Finset (Fin m)}
  {G : Graph (Fin k ⊕ Fin m)} {x y : Fin k} {v w : Fin m}


lemma pair_live (he : Target d E) (hu : U ⊆ E) (h : 0 < #U+j) :
    0 < pairCount E U j := by
  by_cases hj : j = 0
  · exact pair_nonempty he hu (card_pos.mp (by omega)) j
  exact pair_pos (by omega) _ _

lemma tail_live (E U : EdgeSet k) (j : ℕ) (h : 0 < #U+j) :
    tailProb E U j =
      (outsidePairs j * tailProb E U (j-1) + ∑ p ∈ U, tailProb E (U.erase p) j) /
        pairCount E U j := by
  by_cases hj : j = 0
  · subst j
    rw [start_tail E (card_pos.mp (by omega : 0 < #U))]
    simp [pairCount,outsidePairs]
  exact step_tail _ _ (by omega)

lemma outer_remove (hp : (v,w) ∈ outerOptions R) (hr : #R = 2*j) :
    0 < j ∧ #((R.erase v).erase w) = 2*(j-1) := by
  obtain ⟨hv,hw,hne⟩ := outer_iff.mp hp
  have hw' := mem_erase.mpr ⟨hne.symm,hw⟩
  have h1 := card_erase_add_one hv
  have h2 := card_erase_add_one hw'
  omega

lemma terminal_identity (E : EdgeSet k) (he : Target d E) (t : ℕ)
    (hu : U ⊆ E) (hr : #R = 2*j) (hg : LastState d E U R G) (ht : #U+j = t) :
    run d (indicator (realizes d E)) t G = tailProb E U j := by
  induction t generalizing U R j G with
  | zero =>
    have hj : j = 0 := by omega
    have hU : U = ∅ := card_eq_zero.mp (by omega)
    have hR : R = ∅ := card_eq_zero.mp (by omega)
    subst j U R
    simp [run,indicator,hg.endgame he]
  | succ t ih =>
    let f (x y : Fin k ⊕ Fin m) :=
      run d (indicator (realizes d E)) t (link G x y)
    have hpos : 0 < #U+j := by omega
    have hn : (options d univ G).Nonempty := by
      have h : 0 < (#(options d univ G):ℝ) := by
        rw [option_count hg he hu hr]
        exact mul_pos (by norm_num) (pair_live he hu hpos)
      exact card_pos.mp (by exact_mod_cast h)
    have hsec := sectors hg he hu f (by intro x y; unfold f; rw [link_comm])
    have hleft : (∑ p ∈ insidePairs E U, f (inl p.1) (inl p.2)) =
        ∑ p ∈ U, tailProb E (U.erase p) j := by
      apply Eq.trans (sum_subset (he.inside hu) (by
        rintro ⟨x,y⟩ hp hn
        exact forbidden_zero _ _ _ hp hn)).symm
      apply sum_congr rfl
      rintro ⟨x,y⟩ hp
      exact ih ((erase_subset _ _).trans hu) hr (hg.left_move he hu hp)
        (by have := card_erase_add_one hp; omega)
    have hcross : (∑ p ∈ support U ×ˢ R, f (inl p.1) (inr p.2)) = 0 :=
      sum_eq_zero (fun _ _ => mixed_zero _ _ _ _ _ _)
    have hright : (∑ p ∈ outerOptions R, f (inr p.1) (inr p.2)) =
        2 * outsidePairs j * tailProb E U (j-1) := by
      have h (p : Fin m × Fin m) (hp : p ∈ outerOptions R) :
          f (inr p.1) (inr p.2) = tailProb E U (j-1) := by
        obtain ⟨v,w⟩ := p
        obtain ⟨hj,hr'⟩ := outer_remove hp hr
        exact ih hu hr' (hg.right_move hp) (by omega)
      rw [sum_congr rfl h,sum_const,nsmul_eq_mul,outer_count hr]
    rw [hleft,hcross,hright] at hsec
    rw [run,ite_eq_left hn,option_count hg he hu hr,tail_live _ _ _ hpos]
    change (∑ p ∈ options d univ G, f p.1 p.2) / _ = _
    rw [hsec]
    ring

/-- Identification of the terminal recurrence with the success probability from a specified state.
See `lem:identity`. -/
theorem tailProcess {m k d j : ℕ}
    (E U : EdgeSet k) (he : Target d E) (hu : U ⊆ E)
    (R : Finset (Fin m)) (hr : #R = 2*j) (G : Graph (Fin k ⊕ Fin m))
    (hg : LastState d E U R G) :
    run d (indicator (realizes d E)) (#U+j) G = tailProb E U j := by
  exact terminal_identity E he _ hu hr hg rfl

end LateClique
