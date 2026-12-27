module

public import SnowballReplay.Average

@[expose] public section

open Finset
noncomputable section

namespace SnowballReplay

variable {g : Rows} {s m n : ℕ} {S V J : People} {p : ℝ}

/-- Any horizon at least the population size reveals the whole closure. -/
theorem saturated (hV : Closed g V) (hS : S ⊆ V) (hn : V.card ≤ n) :
    Closed g (reach g n S) := by
  have grow : ∀ i, ¬ Closed g (reach g i S) → i < (reach g i S).card := by
    intro i
    induction i with
    | zero =>
      intro h
      exact card_pos.mpr (ne_empty_iff_nonempty.mp fun he =>
        h (by rw [he]; simp [Closed]))
    | succ i ih =>
      intro h
      have step := reach_step g S i
      have he : reach g i S ≠ reach g (i+1) S := by
        intro he
        apply h
        intro x hx y hy
        rw [← he] at hx
        rw [reach]
        exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨x,hx,hy⟩))
      have hc : ¬ Closed g (reach g i S) := by
        intro hh
        apply he
        refine Subset.antisymm step ?_
        rw [reach]
        exact union_subset Subset.rfl (biUnion_subset.mpr hh)
      exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (ih hc))
        (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨step,he⟩))
  by_contra hh
  exact (not_lt_of_ge ((card_le_card (reach_sub hV hS)).trans hn)) (grow n hh)

theorem stable (hV : Closed g V) (hS : S ⊆ V) (hn : V.card ≤ n) :
    reach g n (reach g n S) = reach g n S :=
  Subset.antisymm (reach_sub (saturated hV hS hn) Subset.rfl) (seed_sub _ _ _)

theorem closure_estimate (hs : 0 < s) (ht : s ≤ n) (hV : Closed g V)
    (hS : S ⊆ V) (hn : V.card ≤ n) (p : ℝ) (m : ℕ) :
    estimate g s m n p (reach g n S) = estimate g s m n p S := by
  have hd : found g s m n (reach g n S) = found g s m n S := by
    rw [found,found,stable hV hS hn]
  have hc : covered g s m n (reach g n S) = covered g s m n S := by
    ext C
    rw [erasure hs ht hV (reach_sub hV hS),erasure hs ht hV hS]
    refine and_congr_right fun hC => ⟨?_,fun h => Subset.trans h
      (reach_mono (sdiff_subset_sdiff (seed_sub _ _ _) Subset.rfl))⟩
    intro h
    refine Subset.trans h (reach_sub (saturated hV (Subset.trans sdiff_subset hS) hn) ?_)
    intro x hx
    obtain ⟨hx',hxc⟩ := mem_sdiff.mp hx
    obtain ⟨y,hy,hyx⟩ := mem_reach_iff.mp hx'
    exact mem_reach_iff.mpr ⟨y,mem_sdiff.mpr ⟨hy,fun hyc =>
      hxc (reach_sub (target_closed hs hC) (singleton_subset_iff.mpr hyc) hyx)⟩,hyx⟩
  rw [estimate,estimate,z,z,need,need,hd,hc]

/-- An unbiased estimator on each closed subpopulation has zero mean
residual on the histories of each closure. The seed weights are those
of the ambient population. -/
theorem residual (hV : Closed g V) (hs : 0 < s) (ht : s ≤ n) (hn : V.card ≤ n) (hp : 0 < p)
    (hp' : p < 1) (hm : 0 < m) (f : People → ℝ)
    (hu : ∀ I ⊆ V, Closed g I → avg p I f = (targets g s m I).card)
    (hJ : J ⊆ V) :
    ∑ S ∈ fibre g n J, mass p V S * (f S - estimate g s m n p S) = 0 := by
  induction J using Finset.strongInductionOn
  rename_i J ih
  by_cases hj : Closed g J
  · have hmap : ∀ S ∈ J.powerset, reach g n S ∈ J.powerset :=
      fun S hS => mem_powerset.mpr (reach_sub hj (mem_powerset.mp hS))
    have eq : ∑ S ∈ J.powerset, mass p V S * (f S - estimate g s m n p S) = 0 := by
      calc
        _ = (1-p)^(V.card-J.card) * (avg p J f - avg p J (estimate g s m n p)) := by
          rw [avg,avg,← sum_sub_distrib,mul_sum]
          refine sum_congr rfl fun S hS => ?_
          rw [mass_sub hJ (mem_powerset.mp hS)]
          ring
        _ = 0 := by rw [hu J hJ hj,(exact_variance hs ht hj hp hp' hm).1,sub_self,mul_zero]
    rw [← sum_fiberwise_of_maps_to hmap, sum_eq_single J] at eq
    · rwa [fibre_sub (Subset.rfl : J ⊆ J)] at eq
    · intro I hI hne
      have hi := mem_powerset.mp hI
      rw [fibre_sub hi]
      exact ih I (Finset.ssubset_iff_subset_ne.mpr ⟨hi,hne⟩) (Subset.trans hi hJ)
    · simp
  · refine sum_eq_zero fun S hS => ?_
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hS
    exact (hj (h₂ ▸ saturated hV (Subset.trans (mem_powerset.mp h₁) hJ) hn)).elim

theorem closure_mean (hV : Closed g V) (hs : 0 < s) (ht : s ≤ n) (hn : V.card ≤ n)
    (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) (f : People → ℝ)
    (hu : ∀ I ⊆ V, Closed g I → avg p I f = (targets g s m I).card)
    (hS : S ⊆ V) :
    project g n p f (reach g n S) = estimate g s m n p S := by
  let J := reach g n S
  have hJ : J ⊆ V := reach_sub hV hS
  have hf : (fibre g n J).Nonempty :=
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (seed_sub _ _ _),rfl⟩⟩
  have hd : 0 < ∑ I ∈ fibre g n J, mass p V I := sum_pos (fun I _ => mass_pos hp hp' V I) hf
  apply mul_left_cancel₀ hd.ne'
  rw [← file_mean hJ g n hp hp' f, sum_mul]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib, ← residual hV hs ht hn hp hp' hm f hu hJ]
  refine sum_congr rfl fun I hI => ?_
  have hi := Subset.trans (mem_powerset.mp (mem_filter.mp hI).1) hJ
  have e := closure_estimate hs ht hV hi hn p m
  rw [(mem_filter.mp hI).2, show J = reach g n S from rfl, closure_estimate hs ht hV hS hn] at e
  rw [mul_sub,e]

theorem closure_variance (hV : Closed g V) (hs : 0 < s) (ht : s ≤ n) (hn : V.card ≤ n)
    (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) (f : People → ℝ)
    (hu : ∀ I ⊆ V, Closed g I → avg p I f = (targets g s m I).card) :
    variance p V f = (1-hitChance p m)/hitChance p m *
      ((targets g s m V).card - avg p V (fun S => (z g s m n S : ℝ))) +
        avg p V (fun S => (f S - estimate g s m n p S)^2) := by
  have e := (pythagoras hV n hp hp' f).2
  have he := fun {I : People} (hi : I ⊆ V) => closure_mean hV hs ht hn hp hp' hm f hu hi
  have hv : variance p V (fun S => project g n p f (reach g n S)) =
      variance p V (estimate g s m n p) := by
    rw [variance,variance, avg_congr (f:=fun S => project g n p f (reach g n S))
      (g:=estimate g s m n p) (fun _ hI => he hI)]
    exact avg_congr fun S hS => by rw [he hS]
  rw [hv,(exact_variance hs ht hV hp hp' hm).2] at e
  rw [add_comm,← sub_eq_iff_eq_add]
  exact e.trans (avg_congr fun S hS => by rw [he hS])

end SnowballReplay
