module

public import LastCycles.Energy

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

def drawn (f : A ↪ V) (e : A × A) (p : V × V) : Prop :=
  (f e.1 = p.1 ∧ f e.2 = p.2) ∨ (f e.1 = p.2 ∧ f e.2 = p.1)

def supply (E : Finset (A × A)) (f : A ↪ V) (G : Graph V) :=
  E.filter fun e => G (f e.1) (f e.2)

def boost (E : Finset (A × A)) (f : A ↪ V) (G : Graph V) :=
  sizeR V ^ #(supply E f G)

def reward (d : ℕ) (E : Finset (A × A)) (q : A → ℕ) (f : A ↪ V) (G : Graph V) :=
  sizeR V ^ (#E) * indicator (contains d E q f) G

def fund (E : Finset (A × A)) (f : A ↪ V) (d : ℕ) (η : ℝ) (G : Graph V) (x : ℝ) :=
  boost E f G * weight d η G x

lemma oriented.distinct (he : oriented E) (hu : e ∈ E) : e.1 ≠ e.2 := by
  intro h
  exact he e hu (by convert hu using 1; ext <;> simp [h])

lemma oriented.subset (he : oriented E) (hh : H ⊆ E) : oriented H :=
  fun p hp h => he p (hh hp) (hh h)

omit [Fintype V] in
lemma drawn_iff {p : V × V} :
    drawn f e p ↔ p = (f e.1,f e.2) ∨ p = (f e.2,f e.1) := by
  simp [drawn,Prod.ext_iff,eq_comm,and_comm]

omit [Fintype V] in
lemma drawn_unique (he : oriented E) {a b : A × A} (ha : a ∈ E) (hb : b ∈ E)
    {p : V × V} (h₁ : drawn f a p) (h₂ : drawn f b p) : a = b := by
  rcases h₁ with ⟨h₁,h₂'⟩|⟨h₁,h₂'⟩ <;> rcases h₂ with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
  · exact Prod.ext (f.injective (h₁.trans h₃.symm)) (f.injective (h₂'.trans h₄.symm))
  · have hu : a.swap = b := Prod.ext (f.injective (h₂'.trans h₃.symm))
      (f.injective (h₁.trans h₄.symm))
    exact (he a ha (hu.symm ▸ hb)).elim
  · have hu : a.swap = b := Prod.ext (f.injective (h₂'.trans h₃.symm))
      (f.injective (h₁.trans h₄.symm))
    exact (he a ha (hu.symm ▸ hb)).elim
  exact Prod.ext (f.injective (h₁.trans h₃.symm)) (f.injective (h₂'.trans h₄.symm))

lemma draw_upper (f : A ↪ V) (e : A × A) (d : ℕ) (G : Graph V) :
    #((options d univ G).filter (drawn f e)) ≤ 2 := by
  refine (card_le_card (t:={(f e.1,f e.2),(f e.2,f e.1)}) ?_).trans (card_le_two)
  intro p hp
  simpa only [mem_insert,mem_singleton] using drawn_iff.mp (mem_filter.mp hp).2

lemma draw_eq (hg : Simple G) (hp : (f e.1,f e.2) ∈ options d univ G) :
    #((options d univ G).filter (drawn f e)) = 2 := by
  apply le_antisymm (draw_upper _ _ _ _)
  have hh : (f e.1,f e.2) ∈ (options d univ G).filter (drawn f e) :=
    mem_filter.mpr ⟨hp,drawn_iff.mpr (Or.inl rfl)⟩
  have he : (f e.2,f e.1) ∈ (options d univ G).filter (drawn f e) :=
    mem_filter.mpr ⟨flip_option hg hp,drawn_iff.mpr (Or.inr rfl)⟩
  exact one_lt_card.mpr ⟨_,hh,_,he,fun h => (mem_options.mp hp).2.2.1 (congrArg Prod.fst h)⟩

omit [Fintype V] in
lemma supply_add (he : oriented E) (he' : e ∈ E) (h : drawn f e (u,v)) :
    supply E f (link G u v) = insert e (supply E f G) := by
  ext a
  constructor
  · intro hh
    obtain ⟨ha,hh⟩ := mem_filter.mp hh
    rcases hh with hp|hd
    · exact mem_insert_of_mem (mem_filter.mpr ⟨ha,hp⟩)
    exact mem_insert.mpr (Or.inl (drawn_unique (f:=f) (p:=(u,v)) he ha he' hd h))
  intro hh
  rcases mem_insert.mp hh with rfl|hp
  · exact mem_filter.mpr ⟨he',Or.inr h⟩
  obtain ⟨ha,hg⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨ha,Or.inl hg⟩

omit [Fintype V] in
lemma supply_fixed (h : ¬ ∃ e ∈ E, drawn f e (u,v)) :
    supply E f (link G u v) = supply E f G := by
  ext a
  simp only [supply,mem_filter]
  exact ⟨fun h' => ⟨h'.1,h'.2.resolve_right fun h₁ => h ⟨a,h'.1,h₁⟩⟩,
    fun h' => ⟨h'.1,Or.inl h'.2⟩⟩

lemma boost_pos (s : Bulk d i m G) (E : Finset (A × A)) (f : A ↪ V) :
    0 < boost E f G := pow_pos s.size _

omit [Fintype V] in
lemma supply_all (h : present E f G) : supply E f G = E :=
  filter_true_of_mem fun _ ha => h _ ha

lemma boost_empty (E : Finset (A × A)) (f : A ↪ V) :
    boost E f emptyGraph = 1 := by
  have hh : supply E f emptyGraph = ∅ := eq_empty_iff_forall_notMem.mpr
    fun _ h => (mem_filter.mp h).2
  rw [boost,hh,card_empty,pow_zero]

lemma boost_add (s : Bulk d i m G) (he : oriented E)
    (he' : e ∈ E) (hp : (u,v) ∈ options d univ G) (h : drawn f e (u,v)) :
    boost E f (link G u v) = sizeR V * boost E f G := by
  have h₁ := (mem_options.mp hp).2.2.2
  have hn : e ∉ supply E f G := by
    intro hh
    have hg := (mem_filter.mp hh).2
    rcases h with ⟨h₁',h₂⟩|⟨h₁',h₂⟩
    · rw [h₁',h₂] at hg
      exact h₁ hg
    rw [h₁',h₂] at hg
    exact h₁ (s.valid.simple.2 _ _ hg)
  rw [boost,supply_add he he' h,card_insert_of_notMem hn,pow_succ',boost]

lemma reward_nonneg (d : ℕ) (E : Finset (A × A)) (q : A → ℕ) (f : A ↪ V) (G : Graph V) :
    0 ≤ reward d E q f G := by unfold reward indicator sizeR; split <;> positivity

lemma reward_of (h : contains d E q f G) : reward d E q f G = sizeR V ^ (#E) := by
  rw [reward,indicator,ite_eq_left h,mul_one]

lemma reward_neg (h : ¬contains d E q f G) : reward d E q f G = 0 := by
  rw [reward,indicator,ite_eq_right h,mul_zero]

lemma reward_le (s : Bulk d i m G) (h : H ⊆ E) (q : A → ℕ) (f : A ↪ V) :
    reward d H q f G ≤ boost E f G := by
  by_cases he : contains d H q f G
  · rw [reward_of he]
    apply pow_le_pow_right₀ s.scale
    exact card_le_card (show H ⊆ supply E f G from fun a ha =>
      mem_filter.mpr ⟨h ha,he.1 a ha⟩)
  rw [reward_neg he]
  exact (boost_pos s _ _).le

lemma reward_empty (d : ℕ) (E : Finset (A × A)) (q : A → ℕ) (f : A ↪ V) :
    reward d E q f emptyGraph = if E = ∅ ∧ (∀ u, q u ≤ d) then 1 else 0 := by
  by_cases he : E = ∅
  · simp [he,reward,indicator,contains,present]
  obtain ⟨e,hh⟩ := ne_empty_iff_nonempty.mp he
  rw [reward_neg (fun h => (h.1 e hh).elim),ite_eq_right (fun h => he h.1)]

lemma reward_dead (hq : ¬ ∀ u, q u ≤ d) (E : Finset (A × A)) (f : A ↪ V) (G : Graph V) :
    reward d E q f G = 0 :=
  reward_neg fun h => hq (fun a => (Nat.le_add_left _ _).trans (h.2 a))

end LastCycles
