module

public import BipartiteWalk.Peel

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace BipartiteWalk

variable {V : Type} [LinearOrder V] {c : V → Bool} {s : Finset V}
  {p : V → V} {x y z a b u v : V} {r : V} {q : V → V}

lemma count_words (A : Finset V) (n : ℕ) : #(strings A n) = #A ^ n := by
  induction n with
  | zero => simp [strings]
  | succ n ih =>
    rw [strings,card_image_of_injective _,card_product,ih,pow_succ',mul_comm]
    rintro ⟨a,l⟩ ⟨b,m⟩ h
    simpa using h

lemma member (A : Finset V) (l : List V) (h : ∀ x ∈ l, x ∈ A) :
    l ∈ strings A l.length := by
  induction l with
  | nil => simp [strings]
  | cons a l ih =>
    rw [List.length_cons,strings]
    exact mem_image.mpr ⟨(a,l),mem_product.mpr
      ⟨h _ (by simp),ih (fun x hx ↦ h x (by simp [hx]))⟩,rfl⟩

variable [Fintype V]

lemma live (r : V) (p : V → V) : Closed r p (univ.erase r) := by
  refine ⟨notMem_erase _ _,fun v _ ↦ ?_⟩
  by_cases h : p v = r
  · exact .inl h
  · exact .inr (mem_erase.mpr ⟨h,mem_univ _⟩)

lemma encode_mem (hc : ∀ t, (side c t).Nonempty) (hp : p ∈ trees c r) :
    encode c r p ∈ words c r := by
  have hf := (mem_filter.mp hp).2
  obtain ⟨b,hb⟩ := hc (!c r)
  have he : (univ.erase r).Nonempty := by
    have hb' := (mem_filter.mp hb).2
    exact ⟨b,mem_erase.mpr ⟨by grind,mem_univ _⟩⟩
  obtain ⟨u,hu⟩ := root_last hf (live r p) he
  obtain ⟨ha,hb,h1,h2⟩ := written hf (live r p)
  have hr : r ∉ side c (!c r) := by simp [side,inside]
  have hs : r ∈ side c (c r) := by simp [side,inside]
  erw [hu,List.length_append,List.length_singleton,inside,filter_erase,
    erase_eq_of_notMem hr] at ha
  erw [inside,filter_erase,card_erase_of_mem hs] at hb
  rw [hu] at h1
  refine mem_product.mpr ⟨mem_image.mpr ⟨u,?_,hu.symm⟩,?_⟩
  · have hl : degree c r - 1 = u.length := by rw [degree,← ha]; omega
    rw [hl]
    exact member _ _ fun x hx ↦ mem_filter.mpr ⟨mem_univ _,h1 x (by simp [hx])⟩
  · rw [← hb]
    exact member _ _ fun x hx ↦ mem_filter.mpr ⟨mem_univ _,h2 x hx⟩

lemma unique_code (hp : p ∈ trees c r) (hq : q ∈ trees c r)
    (he : encode c r p = encode c r q) : p = q := by
  have h := (mem_filter.mp hp).2
  have h' := (mem_filter.mp hq).2
  funext v
  by_cases hv : v = r
  · subst v; rw [h.1 r (mem_singleton_self _),h'.1 r (mem_singleton_self _)]
  exact inject h h' (live r p) (live r q) he v (mem_erase.mpr ⟨hv,mem_univ _⟩)

omit [LinearOrder V] in
lemma total_degree (c : V → Bool) (r : V) :
    (∏ y, degree c y) = degree c r ^ #(side c (c r)) * #(side c (c r)) ^ degree c r := by
  rw [← prod_filter_mul_prod_filter_not univ (fun v ↦ c v = c r)]
  have he : (univ.filter fun v ↦ ¬ c v = c r) = side c (!c r) := by
    ext v
    simp [side,inside]
    cases h : c r <;> grind
  rw [he]
  congr 1
  · rw [← prod_const]
    refine prod_congr rfl ?_
    intro v hv
    rw [degree,degree,(mem_filter.mp hv).2]
  · rw [degree,← prod_const]
    refine prod_congr rfl ?_
    intro v hv
    rw [degree,(mem_filter.mp hv).2,Bool.not_not]

lemma tree_total (hc : ∀ t, (side c t).Nonempty) (r : V) :
    #(trees c r) = #(side c (c r)) ^ (degree c r - 1) * degree c r ^ (#(side c (c r)) - 1) := by
  have h := completion hc (mem_singleton_self r)
  erw [(endpoints (c := c) r).1,card_product,card_product,
    prod_step c (show r ∉ (∅ : Finset V) by simp),compl_empty,total_degree c r] at h
  have hn : 0 < degree c r := card_pos.mpr (hc _)
  have hm := card_pos.mpr (hc (c r))
  apply Nat.mul_right_cancel (Nat.mul_pos hm hn)
  calc
    _ = _ := h
    _ = _ := by
      rw [show degree c r ^ #(side c (c r)) =
        degree c r ^ (#(side c (c r))-1) * degree c r by rw [← pow_succ,Nat.sub_add_cancel hm]]
      rw [show #(side c (c r)) ^ degree c r =
        #(side c (c r)) ^ (degree c r-1) * #(side c (c r)) by rw [← pow_succ,Nat.sub_add_cancel hn]]
      ring

/-- A bijection of rooted trees with rectangular word pairs. `thm:enumeration` -/
theorem enumeration {V : Type} [LinearOrder V] [Fintype V] {c : V → Bool}
    (hc : ∀ b, (side c b).Nonempty) (r : V) :
    Set.BijOn (encode c r) ↑(trees c r) ↑(words c r) ∧
      #(trees c r) = #(side c (c r)) ^ (degree c r - 1) * degree c r ^ (#(side c (c r)) - 1) := by
  refine ⟨?_,tree_total hc r⟩
  have hi : Set.InjOn (encode c r) ↑(trees c r) := fun _ hp _ hq ↦ unique_code hp hq
  have hsub : (trees c r).image (encode c r) ⊆ words c r := by
    intro w hw
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    exact encode_mem hc hp
  have eq : (trees c r).image (encode c r) = words c r := by
    apply eq_of_subset_of_card_le hsub
    rw [card_image_iff.mpr hi,tree_total hc r,words,card_product,
      card_image_of_injective _ (fun _ _ h ↦ List.append_cancel_right h),count_words,count_words]
    exact le_rfl
  rw [← eq,coe_image]
  exact hi.bijOn_image

end BipartiteWalk
