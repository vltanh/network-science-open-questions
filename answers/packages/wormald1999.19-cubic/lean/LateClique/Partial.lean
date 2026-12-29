module

public import LateClique.Process

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {V : Type} [Fintype V] {d : ℕ} {U : Finset V} {G J : Graph V} {x y : V}

@[simp] lemma mem_neighbors : y ∈ neighbors G x ↔ G x y := by simp [neighbors]

@[simp] lemma mem_active : x ∈ active d U G ↔ x ∈ U ∧ deg G x < d := by simp [active]

@[simp] lemma mem_options : (x,y) ∈ options d U G ↔
    (x ∈ U ∧ deg G x < d) ∧ (y ∈ U ∧ deg G y < d) ∧ x ≠ y ∧ ¬ G x y := by
  simp [options,and_assoc]

lemma flip_option (h : Simple G) (he : (x,y) ∈ options d U G) :
    (y,x) ∈ options d U G := by
  obtain ⟨hx,hy,hne,hm⟩ := mem_options.mp he
  exact mem_options.mpr ⟨hy,hx,hne.symm,fun hyx => hm (h.2 _ _ hyx)⟩

lemma options_mono {W : Finset V} (h : U ⊆ W) : options d U G ⊆ options d W G := by
  rintro ⟨x,y⟩ hp
  obtain ⟨hx,hy,he⟩ := mem_options.mp hp
  exact mem_options.mpr ⟨⟨h hx.1,hx.2⟩,⟨h hy.1,hy.2⟩,he⟩

lemma deg_mono (h : ∀ v w, G v w → J v w) (x : V) : deg G x ≤ deg J x :=
  card_le_card fun _ hy => mem_neighbors.mpr (h _ _ (mem_neighbors.mp hy))

lemma Valid.right (h : Valid d U G) (he : G x y) : y ∈ U :=
  h.inside _ _ (h.simple.2 _ _ he)

lemma Valid.no_edges (h : Valid d U G) (hx : x ∉ U) : deg G x = 0 := by
  have ht : neighbors G x = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun y hy => hx (h.inside x y (mem_neighbors.mp hy))
  simp [deg,ht]

lemma Valid.widen {W : Finset V} (h : Valid d U G) (hs : U ⊆ W) : Valid d W G :=
  ⟨h.simple,fun v w he => hs (h.inside v w he),h.bound⟩

lemma Valid.active_eq (h : Valid d U G) (hd : 1 ≤ d) :
    active d univ G = active d U G ∪ Uᶜ := by
  ext v
  by_cases hv : v ∈ U
  · simp [hv]
  · simp [hv,h.no_edges hv]
    exact hd

@[simp] lemma deg_empty (v : V) : deg emptyGraph v = 0 := by
  simp [deg,neighbors,emptyGraph]

lemma empty_valid (d : ℕ) (U : Finset V) : Valid d U emptyGraph :=
  ⟨⟨fun _ => id,fun _ _ h => h⟩,fun _ _ h => False.elim h,fun _ => by simp⟩

@[simp] lemma deficit_empty (d : ℕ) (U : Finset V) :
    deficit d U emptyGraph = d * #U := by simp [deficit,mul_comm]

lemma active_sum (d : ℕ) (U : Finset V) (G : Graph V) :
    deficit d U G = ∑ v ∈ active d U G, (d - deg G v) := by
  unfold deficit active
  rw [sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split <;> omega

lemma active_bounds (d : ℕ) (U : Finset V) (G : Graph V) :
    #(active d U G) ≤ deficit d U G ∧ deficit d U G ≤ d * #(active d U G) := by
  rw [active_sum]
  constructor
  · simpa using sum_le_sum (s := active d U G) (fun v hv =>
      show 1 ≤ d - deg G v by have := (mem_active.mp hv).2; omega)
  · simpa [mul_comm] using sum_le_sum (s := active d U G)
      (fun v _ => Nat.sub_le d (deg G v))

lemma prepared_iff (h : Valid d U G) : prepared d U G ↔ ∀ x ∈ U, deg G x = d := by
  constructor
  · rintro ⟨_,he⟩ v hv
    have hx : d - deg G v ≤ deficit d U G :=
      single_le_sum (f := fun y => d - deg G y) (fun _ _ => Nat.zero_le _) hv
    have := h.bound v
    omega
  · intro h0
    exact ⟨h,sum_eq_zero fun v hv => by rw [h0 v hv,Nat.sub_self]⟩

lemma prepared_active (h : prepared d U G) (hd : 1 ≤ d) : active d univ G = Uᶜ := by
  rw [h.1.active_eq hd]
  have h1 := (active_bounds d U G).1.trans_eq h.2
  rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h1),empty_union]

omit [Fintype V] in
lemma link_comm (G : Graph V) (x y : V) : link G x y = link G y x := by
  funext v w
  simp only [link,or_comm]

lemma deg_link (hne : x ≠ y) (hm : ¬ G x y) : deg (link G x y) x = deg G x + 1 := by
  have h : neighbors (link G x y) x = insert y (neighbors G x) := by
    ext v
    simp [link,hne,or_comm]
  rw [deg,h,card_insert_of_notMem (by simpa using hm)]
  rfl

lemma deg_link_other (G : Graph V) {v : V} (hx : v ≠ x) (hy : v ≠ y) :
    deg (link G x y) v = deg G v := by
  have h : neighbors (link G x y) v = neighbors G v := by
    ext w
    simp [link,hx,hy]
  rw [deg,h]
  rfl

lemma Valid.link (h : Valid d U G) (he : (x,y) ∈ options d U G) :
    Valid d U (LateClique.link G x y) := by
  obtain ⟨hx,hy,hne,hm⟩ := mem_options.mp he
  have hr : ¬ G y x := fun h' => hm (h.simple.2 _ _ h')
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro v (hv|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact h.simple.1 _ hv
    · exact hne rfl
    · exact hne rfl
  · rintro v w (h'|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact Or.inl (h.simple.2 _ _ h')
    · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · rintro v w (h'|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact h.inside _ _ h'
    · exact hx.1
    · exact hy.1
  intro v
  by_cases hxv : v = x
  · subst v
    rw [deg_link hne hm]
    exact hx.2
  by_cases hyv : v = y
  · subst v
    rw [link_comm,deg_link hne.symm hr]
    exact hy.2
  · rw [deg_link_other _ hxv hyv]
    exact h.bound _

omit [Fintype V] in
lemma endpoint_sum {M : Type} [AddCommMonoid M] (f g : V → M)
    (hx : x ∈ U) (hy : y ∈ U) (yne : x ≠ y)
    (h : ∀ v, v ≠ x → v ≠ y → f v = g v) :
    ∑ v ∈ U, f v = ∑ v ∈ (U.erase x).erase y, g v + f y + f x := by
  have hy' := mem_erase.mpr ⟨yne.symm,hy⟩
  rw [← sum_erase_add _ _ hx, ← sum_erase_add _ _ hy']
  congr 2
  exact sum_congr rfl fun v hv => h v (mem_erase.mp (mem_erase.mp hv).2).1 (mem_erase.mp hv).1

lemma deficit_link (hs : Simple G) (he : (x,y) ∈ options d U G) :
    deficit d U (link G x y) + 2 = deficit d U G := by
  obtain ⟨hx,hy,hne,hm⟩ := mem_options.mp he
  have hr : ¬ G y x := fun h' => hm (hs.2 _ _ h')
  let f (v : V) := d - deg G v
  have h := endpoint_sum (fun v => d - deg (link G x y) v) f hx.1 hy.1 hne
    (fun v hv hw => by simp only [f,deg_link_other G hv hw])
  have h' := endpoint_sum f f hx.1 hy.1 hne (fun _ _ _ => rfl)
  unfold f at h h'
  rw [deg_link hne hm,link_comm,deg_link hne.symm hr] at h
  unfold deficit
  rw [link_comm]
  omega

lemma active_le {W : Finset V} (h : ∀ v w, G v w → J v w) :
    active d W J ⊆ active d W G := by
  intro v hv
  obtain ⟨hv1,hv2⟩ := mem_active.mp hv
  exact mem_active.mpr ⟨hv1,lt_of_le_of_lt (deg_mono h v) hv2⟩


def partners (d : ℕ) (U : Finset V) (G : Graph V) (v : V) :=
  (active d U G).filter fun w => v ≠ w ∧ ¬ G v w

lemma card_partners (hv : x ∈ active d U G) :
    #(active d U G) ≤ #(partners d U G x) + d := by
  have hh : active d U G ⊆ partners d U G x ∪ insert x (neighbors G x) := by
    intro y hy
    by_cases h : x = y
    · exact mem_union_right _ (mem_insert.mpr (Or.inl h.symm))
    by_cases h' : G x y
    · exact mem_union_right _ (mem_insert_of_mem (mem_neighbors.mpr h'))
    exact mem_union_left _ (mem_filter.mpr ⟨hy,h,h'⟩)
  apply (card_le_card hh).trans
  apply (card_union_le _ _).trans
  exact Nat.add_le_add_left ((card_insert_le _ _).trans (mem_active.mp hv).2) _

lemma sum_options {M : Type} [AddCommMonoid M] (d : ℕ) (U : Finset V) (G : Graph V)
    (f : V × V → M) :
    ∑ p ∈ options d U G, f p = ∑ v ∈ active d U G, ∑ w ∈ partners d U G v, f (v,w) := by
  simp only [options,sum_filter,sum_product,partners]

lemma sum_option_snd {M : Type} [AddCommMonoid M] (hs : Simple G) (d : ℕ)
    (U : Finset V) (f : V → M) :
    (∑ p ∈ options d U G, f p.2) = ∑ p ∈ options d U G, f p.1 := by
  apply sum_bij (fun p _ => p.swap)
  · rintro ⟨x,y⟩ he
    exact flip_option hs he
  · exact fun _ _ _ _ hp => Prod.swap_injective hp
  · rintro ⟨x,y⟩ h
    exact ⟨(y,x),flip_option hs h,rfl⟩
  · exact fun _ _ => rfl

lemma card_options_lower (d : ℕ) (U : Finset V) (G : Graph V) :
    #(active d U G)^2 ≤ #(options d U G) + #(active d U G) * d := by
  have h := sum_le_sum (s := active d U G) (fun _ hv => card_partners hv)
  have h' := sum_options d U G (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at h'
  simpa only [sum_const,smul_eq_mul,sum_add_distrib,← h',sq] using h

lemma card_options_upper (d : ℕ) (U : Finset V) (G : Graph V) :
    #(options d U G) ≤ #(active d U G)^2 := by
  simpa [sq] using card_le_card
    (show options d U G ⊆ _ from filter_subset _ ((active d U G) ×ˢ (active d U G)))

lemma Valid.count_all (h : Valid d U G) (hd : 1 ≤ d) :
    #(options d univ G) ≤ #(options d U G) + 2 * #Uᶜ * #(active d U G) + #Uᶜ^2 := by
  let a := active d U G
  let b := active d univ G
  have hb : b = a ∪ Uᶜ := h.active_eq hd
  have hsub : options d univ G ⊆ options d U G ∪ ((b ×ˢ b) \ (a ×ˢ a)) := by
    rintro ⟨v,w⟩ hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    by_cases he : (v,w) ∈ a ×ˢ a
    · exact mem_union_left _ (mem_filter.mpr ⟨he,h2⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h1,he⟩)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have ha : a ⊆ b := by rw [hb]; exact subset_union_left
  rw [card_sdiff_of_subset (product_subset_product ha ha),card_product,card_product] at h1
  have h2 : #b ≤ #a + #Uᶜ := by rw [hb]; exact card_union_le _ _
  apply h1.trans
  rw [Nat.add_assoc]
  apply Nat.add_le_add_left
  rw [Nat.sub_le_iff_le_add]
  exact (Nat.mul_le_mul h2 h2).trans_eq (by dsimp [a]; ring)

lemma active_of_gap (h : ∀ x y, G x y → J x y) (hj : Valid d U J)
    (he : J x y) (hm : ¬ G x y) : x ∈ active d U G := by
  have hne : x ≠ y := fun heq => hj.simple.1 y (heq ▸ he)
  have hG : ∀ v w, link G x y v w → J v w := by
    rintro v w (h'|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact h _ _ h'
    · exact he
    · exact hj.simple.2 _ _ he
  exact mem_active.mpr ⟨hj.inside _ _ he,(deg_link hne hm).ge.trans
    ((deg_mono hG x).trans (hj.bound x))⟩

lemma new_pair (hg : Valid d U G) (hj : prepared d U J)
    (h : ∀ x y, G x y → J x y) (hd : deficit d U G ≠ 0) :
    ∃ x y, (x,y) ∈ options d U G ∧ ∀ v w, link G x y v w → J v w := by
  obtain ⟨x,y,he,hm⟩ : ∃ x y, J x y ∧ ¬ G x y := by
    by_contra! hc
    have hG : G = J := funext fun v => funext fun w => propext ⟨h v w,hc v w⟩
    exact hd (hG ▸ hj.2)
  have hx := active_of_gap h hj.1 he hm
  have hy := active_of_gap h hj.1 (hj.1.simple.2 _ _ he) (fun h' => hm (hg.simple.2 _ _ h'))
  have hne : x ≠ y := fun heq => hj.1.simple.1 y (heq ▸ he)
  refine ⟨x,y,mem_options.mpr ⟨mem_active.mp hx,mem_active.mp hy,hne,hm⟩,?_⟩
  rintro v w (h'|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact h _ _ h'
  · exact he
  · exact hj.1.simple.2 _ _ he

lemma prepared_ext (hg : prepared d U G) (hj : prepared d U J)
    (h : ∀ x y, G x y → J x y) : G = J := by
  funext v w
  apply propext
  refine ⟨h v w,fun he => ?_⟩
  by_contra hm
  obtain ⟨hv,hlt⟩ := mem_active.mp (active_of_gap h hj.1 he hm)
  exact (ne_of_lt hlt) ((prepared_iff hg.1).mp hg v hv)

lemma Valid.deficit_univ (h : Valid d U G) :
    deficit d univ G = deficit d U G + d * #Uᶜ := by
  unfold deficit
  rw [← sum_add_sum_compl U]
  have h0 (v : V) (hv : v ∈ Uᶜ) : d - deg G v = d := by
    simp [h.no_edges (mem_compl.mp hv)]
  rw [sum_congr rfl h0,sum_const,smul_eq_mul,mul_comm #Uᶜ]

lemma prepared_regular (h : prepared d univ G) : regular d G :=
  fun v => (prepared_iff h.1).mp h v (mem_univ v)

lemma complement_active (h : Valid d U G) (hd : 1 ≤ d) :
    #(active d univ G) ≤ deficit d U G + #Uᶜ := by
  rw [h.active_eq hd]
  exact (card_union_le _ _).trans (Nat.add_le_add_right (active_bounds d U G).1 _)

end LateClique
