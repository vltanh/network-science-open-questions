module

public import LastCycles.Fund

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {A V : Type} [Fintype A] [Fintype V]
  {d n k M i t : ℕ} {x h S : ℝ}
  {E H : Finset (A × A)} {q : A → ℕ} {f : A ↪ V} {G J : Graph V}
  {a b : A} {u v : V} {e : A × A} {R : Profile A}
variable {m η c C : ℝ}

def critical (d : ℕ) (q : A → ℕ) (f : A ↪ V) (G : Graph V) :=
  (charged q).filter fun a => deg G (f a) + q a = d

def hazard (d : ℕ) (E : Finset (A × A)) (q : A → ℕ) (f : A ↪ V) (G : Graph V) :=
  -(#(charged q):ℝ) * reward d E q f G + ∑ u ∈ charged q, reward d E (raise q u) f G

def birth (d : ℕ) (E : Finset (A × A)) (q : A → ℕ) (f : A ↪ V) (G : Graph V) :=
  ∑ e ∈ E, reward d (E.erase e) (reserve q e) f G

lemma critical_card (d : ℕ) (q : A → ℕ) (f : A ↪ V) (G : Graph V) :
    #((critical d q f G).image f) ≤ Fintype.card A :=
  card_image_le.trans (card_le_univ _)

lemma critical_active (d : ℕ) (q : A → ℕ) (f : A ↪ V) (G : Graph V) :
    (critical d q f G).image f ⊆ active d univ G := by
  intro v hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  obtain ⟨ha,hb⟩ := mem_filter.mp hu
  have := (mem_filter.mp ha).2
  exact mem_active.mpr ⟨mem_univ _,by omega⟩

omit [Fintype A] in
lemma contains_mono (h : contains d E q f G) {q' : A → ℕ} (h' : ∀ a, q' a ≤ q a) :
    contains d E q' f G :=
  ⟨h.1,fun a => (Nat.add_le_add_left (h' a) _).trans (h.2 a)⟩

omit [Fintype A] in
lemma contains_raise (h : contains d E q f G) (a : A) :
    contains d E (raise q a) f G ↔ deg G (f a) + q a < d := by
  refine ⟨fun hh => ?_,fun hh => ⟨h.1,fun b => ?_⟩⟩
  · have := hh.2 a
    rw [raise_val] at this
    omega
  by_cases he : b = a
  · subst b; rw [raise_val]; omega
  simpa [raise,he] using h.2 b

lemma hazard_zero (h : ¬contains d E q f G) : hazard d E q f G = 0 := by
  have hh (a : A) : reward d E (raise q a) f G = 0 :=
    reward_neg fun hg => h (contains_mono hg (raise_le q a))
  simp [hazard,reward_neg h,hh]

lemma hazard_present (h : contains d E q f G) :
    hazard d E q f G = -(#((critical d q f G).image f):ℝ) * sizeR V ^ (#E) := by
  have hh (a : A) (_ : a ∈ charged q) :
      reward d E (raise q a) f G =
        sizeR V ^ (#E) -
        if deg G (f a) + q a = d then sizeR V ^ (#E) else 0 := by
    split
    · rename_i he
      rw [reward_neg (fun ha => (contains_raise h a).mp ha |>.ne he),sub_self]
    rename_i he
    rw [reward_of ((contains_raise h a).mpr (lt_of_le_of_ne (h.2 a) he)),sub_zero]
  rw [hazard,reward_of h,sum_congr rfl hh,sum_sub_distrib,
    ← sum_filter (fun a => deg G (f a) + q a = d) (fun _ => sizeR V ^ (#E)),
    card_image_of_injective _ f.injective,critical,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul]
  ring

omit [Fintype A] in
lemma no_survival (h : ¬ contains d E q f G) (he : present E f G) (u v : V) :
    ¬ contains d E q f (link G u v) := by
  intro hp
  exact h ⟨he,fun a =>
    (Nat.add_le_add_right (deg_mono (G:=G) (J:=link G u v) (fun _ _ => Or.inl) _) _).trans
      (hp.2 a)⟩

lemma dies_at {E : Finset (A × A)} (hp : (u,v) ∈ options d univ G)
    (hu : u ∈ (critical d q f G).image f) : ¬ contains d E q f (link G u v) := by
  obtain ⟨a,ha,he⟩ := mem_image.mp hu
  intro hh
  have hh' := hh.2 a
  have hn := (mem_options.mp hp).2.2
  have hg := (mem_filter.mp ha).2
  rw [he,deg_link hn.1 hn.2] at hh'
  rw [he] at hg
  omega

lemma survives (hg : Valid d univ G) (h : contains d E q f G)
    (hp : (u,v) ∈ options d univ G)
    (hu : u ∉ (critical d q f G).image f) (hv : v ∉ (critical d q f G).image f) :
    contains d E q f (link G u v) := by
  refine ⟨fun e he => Or.inl (h.1 e he),fun a => ?_⟩
  have hq := h.2 a
  by_cases hc : 0 < q a
  · have he : deg G (f a) + q a = d → f a ∈ (critical d q f G).image f :=
      fun ht => mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hc⟩,ht⟩,rfl⟩
    by_cases ha : f a = u
    · have hh : deg G (f a)+q a ≠ d := fun e => hu (ha ▸ he e)
      rw [ha] at hh hq ⊢
      rw [deg_link (mem_options.mp hp).2.2.1 (mem_options.mp hp).2.2.2]
      omega
    by_cases hb : f a = v
    · have hh : deg G (f a)+q a ≠ d := fun e => hv (hb ▸ he e)
      rw [hb] at hh hq ⊢
      have ho := (mem_options.mp (flip_option hg.simple hp)).2.2
      rw [link_comm,deg_link ho.1 ho.2]
      omega
    rw [deg_link_other _ ha hb]
    exact hq
  have hh := (hg.link hp).bound (f a)
  omega

lemma death_split (s : Stage d i G) (h : contains d E q f G)
    (hp : (u,v) ∈ options d univ G) :
    reward d E q f (link G u v) - reward d E q f G =
      -(sizeR V ^ (#E)) *
      (if u ∈ (critical d q f G).image f ∨ v ∈ (critical d q f G).image f then
        (1:ℝ) else 0) := by
  rw [reward_of h]
  split
  · rename_i he
    rcases he with hu|hv
    · rw [reward_neg (dies_at hp hu)]
      ring
    rw [link_comm,reward_neg (dies_at (flip_option s.valid.simple hp) hv)]
    ring
  rename_i h'
  rw [reward_of (survives s.valid h hp (fun hu => h' (Or.inl hu)) (fun hv => h' (Or.inr hv)))]
  ring

def deathError (d : ℕ) (m a : ℝ) := (4+m*d)*a + m*a^2

lemma death_bound (s : Bulk d i m G) (h : present E f G) (q : A → ℕ) :
    |drift d G (reward d E q f) - hazard d E q f G| ≤
      deathError d m (sizeR A) * stepSize d G * boost E f G := by
  have hm := s.posM
  have hp := boost_pos s E f
  have ht := s.step
  by_cases hc : contains d E q f G
  · let T := (critical d q f G).image f
    have he : drift d G (reward d E q f) = -(sizeR V ^ (#E)) * strike d G T := by
      rw [drift_eq _ _ _ (k:=fun p => -(sizeR V ^ (#E)) *
        (if p.1 ∈ T ∨ p.2 ∈ T then (1:ℝ) else 0))
        (fun _ _ hp => death_split s.toStage hc hp),← mul_sum,strike]
      ring
    have hh := strike_error s (critical_active d q f G)
    have ha : (#T:ℝ) ≤ sizeR A := by exact_mod_cast critical_card d q f G
    have hb : (#T:ℝ)-strike d G T ≤ deathError d m (sizeR A) * stepSize d G := by
      unfold deathError
      exact hh.2.trans (mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left ha (by positivity))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha _) hm.le)) ht.le)
    rw [he,hazard_present hc,show
      -(sizeR V ^ (#E))*strike d G T - -(#T:ℝ)*sizeR V ^ (#E) =
        (#T-strike d G T)*boost E f G by rw [boost,supply_all h]; ring,abs_mul,
      abs_of_nonneg hh.1,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right hb hp.le
  have he : drift d G (reward d E q f) = 0 := by
    rw [drift,sum_eq_zero (fun p _ => by
      rw [reward_neg hc,reward_neg (no_survival hc h _ _),sub_zero]),mul_zero]
  rw [he,hazard_zero hc,sub_zero,abs_zero]
  have ha : 0 ≤ sizeR A := by unfold sizeR; positivity
  unfold deathError
  positivity

end LastCycles
