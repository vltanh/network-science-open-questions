module

public import DimerLimit.Model

@[expose] public section

open Finset

namespace DimerLimit

open Real

variable {V : Type*} {G M N : Edges V} {S e : Finset V}
    {x y z w b : Finset V → ℝ} {L : ℝ} {F H : Finset (Edges V)}
variable {π : V ↪ V} {I : Type*} {c : Finset V → I}

theorem Matching.map (h : Matching M) (π : V ↪ V) : Matching (lift (lift π) M) := by
  intro a ha d hd u hu gu
  obtain ⟨e,he,rfl⟩ := mem_map.mp ha
  obtain ⟨f,hf,rfl⟩ := mem_map.mp hd
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hu
  exact congrArg _ (h _ he _ hf _ hv ((mem_map' π).mp gu))

theorem Preserves.maps (h : Preserves G y π) (m : M ∈ ensemble G) :
    lift (lift π) M ∈ ensemble G := by
  obtain ⟨a,d⟩ := mem_ensemble.mp m
  refine mem_ensemble.mpr ⟨?_,d.map π⟩
  intro f hf
  obtain ⟨e,u,rfl⟩ := mem_map.mp hf
  exact h.1 _ (a u)

theorem Preserves.law (h : Preserves G y π) (m : M ∈ ensemble G) :
    DimerLimit.law (ensemble G) y (lift (lift π) M) = DimerLimit.law (ensemble G) y M := by
  rw [log_law (exists_match _),log_law (exists_match _),lift_apply,sum_map]
  have r : ∑ e ∈ M, y (lift π e) = ∑ e ∈ M, y e :=
    sum_congr rfl fun _ he => h.2 _ ((mem_ensemble.mp m).1 he)
  rw [r]

theorem Preserves.profile (h : Preserves G y π) (e : Finset V) :
    DimerLimit.profile (ensemble G) y (e.map π) = DimerLimit.profile (ensemble G) y e := by
  classical
  unfold DimerLimit.profile
  have eq : (ensemble G).map (lift (lift π)) = ensemble G :=
    same_map fun _ m => h.maps m
  conv_lhs =>
    arg 1
    rw [← eq]
  rw [sum_map]
  apply sum_congr rfl
  intro M hm
  change (if lift π e ∈ lift (lift π) M then DimerLimit.law _ y (lift (lift π) M) else 0) = _
  rw [h.law hm]
  have eq' : lift π e ∈ lift (lift π) M ↔ e ∈ M := mem_map' (lift π)
  simp only [eq']

theorem profile_constant (o : OrbitClasses G c) (a : ConstantOn G c y) :
    ConstantOn G c (profile (ensemble G) y) := by
  intro e he f hf k
  obtain ⟨π,t,r,rfl⟩ := o e he f hf k
  have p : Preserves G y π := ⟨t,fun d hd => a _ (t d hd) _ hd (r _ hd)⟩
  exact (p.profile _).symm

theorem profile_major {I : Type*} (G : Edges V) (c : Finset V → I) (y : Finset V → ℝ) :
    majorized G c (profile (ensemble G) y) :=
  profile_majorized c (Subset.refl _) (exists_match G) y

theorem profile_nonneg (G : Edges V) (y : Finset V → ℝ) (e : Finset V) :
    0 ≤ profile (ensemble G) y e := by
  rw [profile_eq]
  exact prob_nonneg (activity_nonneg G y) _

private theorem eta_incidences [DecidableEq V] {v : V} :
    free M v ↔ incident M v = ∅ := by
  simp [free,incident,filter_eq_empty_iff]

variable [DecidableEq V]

theorem vacancy_eq (G : Edges V) (y : Finset V → ℝ) (v : V) :
    vacancy G (activity y) v = slack G (profile (ensemble G) y) v := by
  classical
  rw [slack,profile_eq,vacancy,← mean_indicator]
  conv_rhs =>
    rw [← mean_const (activity_nonneg G y) 1]
  have sum : mean G (activity y) (fun M => (#(incident M v) : ℝ)) =
      ∑ e ∈ incident G v, marginal G (activity y) e := by
    apply mean_card _ (fun e M => e ∈ M)
    intro M hm e
    simp only [incident,mem_filter]
    exact ⟨fun h => ⟨⟨(mem_ensemble.mp hm).1 h.1,h.2⟩,h.1⟩,
      fun h => ⟨h.2,h.1.2⟩⟩
  rw [← sum,eq_sub_iff_add_eq,← mean_add]
  unfold mean
  refine congrArg (· / part G (activity y)) (sum_congr rfl ?_)
  intro M hm
  rcases incident_cases (mem_ensemble.mp hm).2 v with h|⟨e,_,_,h⟩ <;>
    simp [eta_incidences,h]

theorem edge_cap (g : Pairs G) (he : e ∈ G) (y : Finset V → ℝ) :
    profile (ensemble G) y e ≤ exp (y e) := by
  obtain ⟨u,v,_,rfl⟩ := card_eq_two.mp (g e he)
  rw [profile_eq,marginal_eq he]
  exact mul_le_of_le_one_right (exp_pos _).le (prob_le_one (activity_nonneg G y) _)

end DimerLimit
