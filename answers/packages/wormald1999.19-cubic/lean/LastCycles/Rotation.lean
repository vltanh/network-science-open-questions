module

public import LastCycles.Overlap

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}
variable {L : List ℕ} {S : ℝ} {p : Fin l ↪ V}
open Filter Topology
variable {A : Type} {m k : ℕ} {q : Fin m ↪ V} {f : A ↪ V}
  {E : Finset (V × V)} {T : Finset V}

variable {z : V} {g r' : Fin l ↪ V}

lemma along_choices (p : Fin l ↪ V) (a : Fin l) (v : V) (h : along p (p a) v) :
    v = p (finRotate l a) ∨ v = p ((finRotate l).symm a) := by
  rcases h with h|h <;> obtain ⟨j,hj⟩ := mem_arrows.mp h
  · have he : j = a := p.injective (congrArg Prod.fst hj)
    subst j; exact Or.inl (congrArg Prod.snd hj).symm
  have he : finRotate l j = a := p.injective (congrArg Prod.snd hj)
  subst a
  rw [Equiv.symm_apply_apply]
  exact Or.inr (congrArg Prod.fst hj).symm

lemma along_unique {r : V} (hv : along p z v) (hw : along p z w)
    (hr : along p z r) (hn₁ : v ≠ r) (hn₂ : w ≠ r) : v = w := by
  obtain ⟨a,rfl⟩ := mem_vertices.mp (along_start hv)
  have h₁ := along_choices _ _ _ hv
  have h₂ := along_choices _ _ _ hw
  have h₃ := along_choices _ _ _ hr
  grind

lemma no_return (hl : 3 ≤ l) (p : Fin l ↪ V) (a : Fin l) :
    p (finRotate l (finRotate l a)) ≠ p a :=
  fun h => nxt_twice_ne hl ((0:Fin 1),a) (Prod.ext rfl (p.injective h))

lemma follows (hl : 3 ≤ l) (h : ∀ i, along p (g i) (g (finRotate l i)))
    (h' : ∀ i, along p (r' i) (r' (finRotate l i))) (a : Fin l)
    (he : g a = r' a) (hn : g (finRotate l a) = r' (finRotate l a)) :
    g = r' := by
  have hh (i : Fin l) : g i = r' i ∧ g (finRotate l i) = r' (finRotate l i) := by
    refine cycle_induction
      (fun i => g i = r' i ∧ g (finRotate l i) = r' (finRotate l i))
      a ⟨he,hn⟩ ?_ i
    rintro j ⟨h₁,h₂⟩
    refine ⟨h₂,along_unique (h (finRotate l j)) ?_ (along_rev (h j))
      (no_return hl g j) ?_⟩
    · rw [h₂]; exact h' _
    rw [h₁]; exact no_return hl r' j
  exact Function.Embedding.ext fun i => (hh i).1

variable [NeZero l]

def twist (p : Fin l ↪ V) : Fin l × Bool → (Fin l ↪ V)
  | (a,false) => ⟨fun i => p (a+i),fun _ _ h => add_left_cancel (p.injective h)⟩
  | (a,true) => ⟨fun i => p (a-i),fun _ _ h => sub_right_injective (p.injective h)⟩

lemma twist_forward (p : Fin l ↪ V) (a i : Fin l) : twist p (a,false) i = p (a+i) := rfl

lemma twist_back (p : Fin l ↪ V) (a i : Fin l) : twist p (a,true) i = p (a-i) := rfl

lemma twist_start (p : Fin l ↪ V) (a : Fin l) (b : Bool) : twist p (a,b) 0 = p a := by
  cases b <;> simp [twist_forward,twist_back]

lemma twist_second (p : Fin l ↪ V) (a : Fin l) :
    twist p (a,false) (finRotate l 0) = p (finRotate l a) ∧
    twist p (a,true) (finRotate l 0) = p ((finRotate l).symm a) := by
  simp [twist_forward,twist_back,finRotate_apply,finRotate_symm_apply]

lemma twist_unique (hl : 3 ≤ l) (p : Fin l ↪ V) : Function.Injective (twist p) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  have h₁ : twist p (a,x) 0 = twist p (b,y) 0 := by rw [h]
  rw [twist_start,twist_start] at h₁
  obtain rfl := p.injective h₁
  have h₂ := congrArg (fun f : Fin l ↪ V => f (finRotate l 0)) h
  have h₃ : p ((finRotate l).symm a) ≠ p (finRotate l a) :=
    fun he => prv_ne_nxt hl ((0:Fin 1),a) (Prod.ext rfl (p.injective he))
  cases x <;> cases y <;> try rfl
  · exact (h₃ ((twist_second p a).2.symm.trans (h₂.symm.trans (twist_second p a).1))).elim
  exact (h₃ ((twist_second p a).2.symm.trans (h₂.trans (twist_second p a).1))).elim

lemma twist_follows (p : Fin l ↪ V) (b : Fin l × Bool) (i : Fin l) :
    along p (twist p b i) (twist p b (finRotate l i)) := by
  rcases b with ⟨a,_|_⟩
  · simp only [twist_forward,finRotate_apply,← add_assoc]
    simpa only [finRotate_apply] using arrow_step p (a+i)
  simp only [twist_back,finRotate_apply,sub_add_eq_sub_sub]
  apply along_rev
  simpa only [finRotate_apply,sub_add_cancel] using arrow_step p (a-i-1)

lemma twist_surj (hl : 3 ≤ l) (h : ∀ a, along p (g a) (g (finRotate l a))) :
    ∃ b, twist p b = g := by
  obtain ⟨a,ha⟩ := mem_vertices.mp (along_start (h 0))
  have hx := h 0
  rw [← ha] at hx
  rcases along_choices _ _ _ hx with he|he
  · exact ⟨(a,false),follows hl (twist_follows p _) h 0
      ((twist_start _ _ _).trans ha) ((twist_second p a).1.trans he.symm)⟩
  exact ⟨(a,true),follows hl (twist_follows p _) h 0
    ((twist_start _ _ _).trans ha) ((twist_second p a).2.trans he.symm)⟩

variable [Fintype V]

def blocked [Fintype A] (l : ℕ) (G : Graph V) (f : A ↪ V) :=
  (roots l G).filter fun p => cross p f

omit [NeZero l] in
lemma edge_along (hs : Simple G) (hp : p ∈ roots l G) (h : along p v w) : G v w := by
  rcases h with h|h
  · exact (arrows_support hp _ h).2.2
  exact hs.2 _ _ (arrows_support hp _ h).2.2

lemma blocked_twist (hs : Simple G) (hp : p ∈ roots l G) (b : Fin l × Bool) :
    twist p b ∈ blocked l G p := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun i => edge_along hs hp
    (twist_follows p b i)⟩,?_⟩
  exact ⟨0,along_start (twist_follows _ _ _)⟩

omit [NeZero l] in
lemma all_blocked (hs : Simple G) (hg : thin k G) (hk : l+m ≤ k)
    (hl : 3 ≤ l) (hm : 3 ≤ m) (hp : p ∈ roots l G) :
    #(blocked m G p) = if m = l then 2*l else 0 := by
  split
  · rename_i he; subst m
    have : NeZero l := ⟨by omega⟩
    have hh : blocked l G p = univ.image (twist p) := by
      ext g
      constructor
      · intro h
        obtain ⟨h₁,h₂⟩ := mem_filter.mp h
        obtain ⟨b,rfl⟩ := twist_surj hl (along_overlap hg hk hl hm hp h₁ h₂)
        exact mem_image_of_mem _ (mem_univ b)
      intro h
      obtain ⟨b,_,rfl⟩ := mem_image.mp h
      exact blocked_twist hs hp _
    rw [hh,card_image_of_injective _ (twist_unique hl p),card_univ,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_bool,mul_comm]
  rename_i h
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro f hf
  exact h (length_overlap hg hk hl hm hp (mem_filter.mp hf).1 (mem_filter.mp hf).2)

end LastCycles
