module

public import LastCycles.LossRate

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {A V : Type} [Fintype V]
  {d n k M i t : ℕ} {x h S : ℝ}
  {E H : Finset (A × A)} {q : A → ℕ} {f : A ↪ V} {G J : Graph V}
  {a b : A} {u v : V} {e : A × A} {R : Profile A}
variable {m η c C : ℝ}

lemma deg_reserve (hg : Simple G) (hp : (f e.1,f e.2) ∈ options d univ G)
    (q : A → ℕ) (a : A) :
    deg (link G (f e.1) (f e.2)) (f a) + q a = deg G (f a) + reserve q e a := by
  have h := (mem_options.mp hp).2.2
  have ht : e.1 ≠ e.2 := fun hx => h.1 (congrArg f hx)
  unfold reserve raise
  by_cases h₁ : a = e.1
  · subst a
    rw [deg_link h.1 h.2,ite_eq_left rfl,ite_eq_right ht]
    omega
  by_cases h₂ : a = e.2
  · subst a
    have hr := (mem_options.mp (flip_option hg hp)).2.2
    rw [link_comm,deg_link hr.1 hr.2,ite_eq_left rfl,ite_eq_right ht.symm]
    omega
  rw [deg_link_other G (fun h => h₁ (f.injective h)) (fun h => h₂ (f.injective h)),
    ite_eq_right h₁,ite_eq_right h₂]
  omega

lemma contains_added (hg : Simple G) (he : oriented E)
    (ha : e ∈ E) (hp : (f e.1,f e.2) ∈ options d univ G) (q : A → ℕ) :
    contains d E q f (link G (f e.1) (f e.2)) ↔
      contains d (E.erase e) (reserve q e) f G := by
  unfold contains
  simp only [deg_reserve hg hp]
  apply and_congr_left
  intro _
  constructor
  · intro hh b hb
    obtain ⟨hne,he'⟩ := mem_erase.mp hb
    refine (hh b he').resolve_right fun hs => ?_
    exact hne (drawn_unique (f:=f) (p:=(f e.1,f e.2)) he he' ha hs
      (drawn_iff.mpr (Or.inl rfl)))
  intro hh b hb
  by_cases h' : b = e
  · subst b
    exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  exact Or.inl (hh b (mem_erase.mpr ⟨h',hb⟩))

lemma link_choice (hg : Simple G) (hp : (u,v) ∈ options d univ G)
    (hh : drawn f e (u,v)) :
    (f e.1,f e.2) ∈ options d univ G ∧
      link G u v = link G (f e.1) (f e.2) := by
  rcases hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁,h₂]; exact ⟨hp,rfl⟩
  rw [h₁,h₂]
  exact ⟨flip_option hg hp,link_comm G u v⟩

lemma chosen_reward (hg : Simple G) (he : oriented E) (ha : e ∈ E)
    (hh : ¬ G (f e.1) (f e.2)) (q : A → ℕ)
    (hp : (u,v) ∈ options d univ G) :
    reward d E q f (link G u v) =
      if drawn f e (u,v) then sizeR V * reward d (E.erase e) (reserve q e) f G else 0 := by
  split
  · rename_i hw
    obtain ⟨hp',he'⟩ := link_choice hg hp hw
    rw [he',reward,reward,indicator,indicator]
    simp only [contains_added hg he ha hp']
    rw [← mul_assoc,← pow_succ',card_erase_add_one ha]
  rename_i hw
  exact reward_neg fun h => hw ((h.1 e ha).resolve_left hh)

lemma birth_only (ha : e ∈ E) (hh : ¬ G (f e.1) (f e.2)) (q : A → ℕ) (d : ℕ) :
    birth d E q f G = reward d (E.erase e) (reserve q e) f G := by
  unfold birth
  apply sum_eq_single_of_mem e ha
  intro w _ hw
  exact reward_neg fun h => hh (h.1 e (mem_erase.mpr ⟨hw.symm,ha⟩))

lemma birth_ready (he : oriented E) (ha : e ∈ E) (hh : ¬ G (f e.1) (f e.2))
    (hc : contains d (E.erase e) (reserve q e) f G) :
    (f e.1,f e.2) ∈ options d univ G := by
  have hu := hc.2 e.1
  have hv := hc.2 e.2
  rw [reserve,raise,raise_val] at hu
  rw [reserve,raise_val] at hv
  exact mem_options.mpr ⟨⟨mem_univ _,by omega⟩,⟨mem_univ _,by omega⟩,
    fun h => he.distinct ha (f.injective h),hh⟩

lemma only_birth (s : Stage d i G) (he : oriented E)
    (hp : ¬present E f G) (q : A → ℕ) :
    drift d G (reward d E q f) = (2*rate d G*sizeR V) * birth d E q f G := by
  unfold present at hp
  push Not at hp
  obtain ⟨e,ha,hh⟩ := hp
  have hz : ¬contains d E q f G := fun h => hh (h.1 e ha)
  rw [birth_only ha hh,drift_eq d G _ (k:=fun p => if drawn f e p then
      sizeR V * reward d (E.erase e) (reserve q e) f G else 0)
      (fun _ _ hp => by rw [reward_neg hz,sub_zero,chosen_reward s.valid.simple he ha hh q hp]),
    ← sum_filter (drawn f e) (fun _ => sizeR V * reward d (E.erase e) (reserve q e) f G),
    sum_const,nsmul_eq_mul]
  by_cases h : contains d (E.erase e) (reserve q e) f G
  · rw [draw_eq s.valid.simple (birth_ready he ha hh h)]
    push_cast
    ring
  simp [reward_neg h]

lemma birth_nonneg (d : ℕ) (E : Finset (A × A)) (q : A → ℕ) (f : A ↪ V) (G : Graph V) :
    0 ≤ birth d E q f G := sum_nonneg fun _ _ => reward_nonneg _ _ _ _ _

lemma birth_le (s : Bulk d i m G) (E : Finset (A × A)) (q : A → ℕ) (f : A ↪ V) :
    birth d E q f G ≤ (#E:ℝ) * boost E f G := by
  rw [birth,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun e _ => reward_le s (erase_subset e E) (reserve q e) f

lemma small_birth (s : Bulk d i m G) (hp : present E f G) (q : A → ℕ) :
    (2 * rate d G * sizeR V) * birth d E q f G ≤
      m * (#E:ℝ) * stepSize d G * boost E f G := by
  have hb := boost_pos s E f
  let C := 2 * rate d G * sizeR V
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) s.posRate.le) s.size.le
  have hh (e : A × A) (ha : e ∈ E) :
      C * reward d (E.erase e) (reserve q e) f G ≤ m * stepSize d G * boost E f G := by
    by_cases hg : contains d (E.erase e) (reserve q e) f G
    · rw [reward_of hg]
      refine le_trans (b:=2*rate d G*boost E f G) ?_
        (mul_le_mul_of_nonneg_right s.rare_step hb.le)
      unfold C
      rw [boost,supply_all hp,mul_assoc,← pow_succ',card_erase_add_one ha]
    rw [reward_neg hg,mul_zero]
    exact mul_nonneg (mul_nonneg s.posM.le s.step.le) hb.le
  have h := sum_le_sum hh
  rw [← mul_sum,sum_const,nsmul_eq_mul] at h
  change C * (∑ e ∈ E, _) ≤ _
  exact h.trans (le_of_eq (by ring))

end LastCycles
