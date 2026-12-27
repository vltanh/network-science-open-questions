module

public import SeparableParts.Terminal

@[expose] public section

open Finset
open scoped Classical

namespace SeparableParts.Graph


/-- Components can be counted by independent choices of closed shores. -/
noncomputable def shores (A : Adj) (V : Finset ℕ) : Finset (Finset ℕ) :=
  V.powerset.filter (Closed A V)

noncomputable def components (A : Adj) (V : Finset ℕ) : ℕ := (shores A V).card.log2

noncomputable def blocks (A : Adj) (V : Finset ℕ) : ℕ :=
  (∑ x ∈ V, components A (V.erase x)) + components A V - components A V*V.card

variable {A B : Adj} {U V W : Finset ℕ} {d f : ℕ → ℕ} {x y m : ℕ} {b c r : ℕ} {s t : Multiset ℕ}

@[simp] theorem mem_shores : U ∈ shores A V ↔ U ⊆ V ∧ Closed A V U := by
  simp [shores]

theorem shores_pos (A : Adj) (V : Finset ℕ) : 0 < (shores A V).card :=
  card_pos.mpr ⟨∅,mem_shores.mpr ⟨empty_subset _,by simp [Closed]⟩⟩

theorem Closed.inter (h : Closed A W V) (hu : U ⊆ W) :
    Closed A U (V ∩ U) := by
  intro x hx y hy hxy
  exact mem_inter.mpr ⟨h _ (mem_inter.mp hx).1 y (hu hy) hxy,hy⟩

theorem Connected.shore (h : Connected A U) (hw : U ⊆ W) (hv : V ∈ shores A W) :
    U ⊆ V ∨ Disjoint U V := by
  have hh := (mem_shores.mp hv).2.inter hw
  rcases (V ∩ U).eq_empty_or_nonempty with he | he
  · exact .inr (disjoint_iff_inter_eq_empty.mpr (by rwa [inter_comm]))
  have ht := h _ inter_subset_right he hh
  exact .inl (by rw [← ht];exact inter_subset_left)

theorem attach_shore {tU tV : Finset ℕ} (ha : Undirected A) (hs : Separate A U V)
    (ht : tV ∈ shores A V) (hw : tU ∈ shores A U) :
    tU ∪ tV ∈ shores A (U ∪ V) := by
  obtain ⟨hv,ht'⟩ := mem_shores.mp ht
  obtain ⟨hu,hw'⟩ := mem_shores.mp hw
  refine mem_shores.mpr ⟨union_subset_union hu hv,?_⟩
  intro x hx y hy hxy
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact mem_union_left _ (hw' _ hx _ hy hxy)
  · rw [hs _ (hu hx) _ hy] at hxy
    omega
  · rw [ha.symm,hs _ hy _ (hv hx)] at hxy
    omega
  exact mem_union_right _ (ht' _ hx _ hy hxy)

theorem shores_separate (ha : Undirected A) (hd : Disjoint U V) (hs : Separate A U V)
    (hc : Connected A U) (hne : U.Nonempty) :
    (shores A (U ∪ V)).card = 2*(shores A V).card := by
  let F (T : Finset ℕ) := U ∪ T
  have he : shores A (U ∪ V) = shores A V ∪ (shores A V).image F := by
    ext T
    constructor
    · intro ht
      have hh := (mem_shores.mp ht).2.inter (subset_union_right (s₁:=U) (s₂:=V))
      have hm := (mem_shores.mp ht).1
      have ht' := mem_shores.mpr ⟨inter_subset_right,hh⟩
      rcases hc.shore subset_union_left ht with h1 | h1
      · refine mem_union_right _ (mem_image.mpr ⟨_,ht',?_⟩)
        ext z
        simp only [F,mem_union,mem_inter]
        have hz : z ∈ T → z ∈ U ∨ z ∈ V := fun h => mem_union.mp (hm h)
        exact ⟨fun h => h.elim (fun hx => h1 hx) And.left,fun h => (hz h).imp_right (And.intro h)⟩
      have hv : T ⊆ V := fun _ hz =>
        (mem_union.mp (hm hz)).resolve_left (disjoint_left.mp h1.symm hz)
      rw [inter_eq_left.mpr hv] at ht'
      exact mem_union_left _ ht'
    intro ht
    rcases mem_union.mp ht with ht | ht
    · have hw := attach_shore ha hs ht (tU:=∅) (by simp [Closed])
      simpa using hw
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    exact attach_shore ha hs hq (mem_shores.mpr ⟨Subset.refl _,fun _ _ _ hy _ => hy⟩)
  have hdis : Disjoint (shores A V) ((shores A V).image F) := by
    apply disjoint_left.mpr
    intro T ht hi
    obtain ⟨t,_,rfl⟩ := mem_image.mp hi
    obtain ⟨x,hx⟩ := hne
    exact disjoint_left.mp hd hx ((mem_shores.mp ht).1 (mem_union_left _ hx))
  have hinj : Set.InjOn F ↑(shores A V) := by
    intro t ht w hw he
    have h1 := (mem_shores.mp ht).1
    have h2 := (mem_shores.mp hw).1
    have hsub : ∀ t ⊆ V, F t ∩ V = t := by
      intro t ht
      ext z
      simp only [F,mem_inter,mem_union]
      exact ⟨fun h => h.1.resolve_left (disjoint_left.mp hd.symm h.2),
        fun h => ⟨.inr h,ht h⟩⟩
    exact (hsub t h1).symm.trans ((congrArg (· ∩ V) he).trans (hsub w h2))
  rw [he,card_union_of_disjoint hdis,card_image_iff.mpr hinj,two_mul]

theorem shores_join (ha : Undirected A) (hd : Disjoint U V)
    (hr : r ∉ U) (hs : Separate A U V) (hc : Connected A (insert r U)) :
    (shores A (insert r (U ∪ V))).card = (shores A (insert r V)).card := by
  let F (T : Finset ℕ) := if r ∈ T then U ∪ T else T
  have hlu : insert r U ⊆ insert r (U ∪ V) := insert_subset_insert _ subset_union_left
  have hlv : insert r V ⊆ insert r (U ∪ V) := insert_subset_insert _ subset_union_right
  have hback : ∀ T ∈ shores A (insert r V), F T ∩ insert r V = T := by
    intro T ht
    have htv := (mem_shores.mp ht).1
    have hd' := disjoint_insert_right.mpr ⟨hr,hd⟩
    unfold F
    split
    · ext z
      simp only [mem_inter,mem_union]
      exact ⟨fun h => h.1.resolve_left (disjoint_left.mp hd'.symm h.2),
        fun h => ⟨.inr h,htv h⟩⟩
    exact inter_eq_left.mpr htv
  symm
  apply card_bij (fun T _ => F T)
  · intro T ht
    obtain ⟨htv,htc⟩ := mem_shores.mp ht
    unfold F
    split
    next h =>
      refine mem_shores.mpr ⟨union_subset (subset_union_left.trans (subset_insert ..))
        (htv.trans hlv),?_⟩
      intro x hx y hy hxy
      have hy' : y ∈ insert r V → x ∈ T → y ∈ U ∪ T :=
        fun hm hn => mem_union_right _ (htc _ hn _ hm hxy)
      rcases mem_insert.mp hy with rfl | hy
      · exact mem_union_right _ h
      rcases mem_union.mp hy with hy | hy
      · exact mem_union_left _ hy
      rcases mem_union.mp hx with hx | hx
      · rw [hs _ hx _ hy] at hxy
        omega
      exact hy' (mem_insert_of_mem hy) hx
    next h =>
      refine mem_shores.mpr ⟨htv.trans hlv,?_⟩
      intro x hx y hy hxy
      have hx' : x ∈ V := (mem_insert.mp (htv hx)).resolve_left (fun e => h (e ▸ hx))
      rcases mem_insert.mp hy with rfl | hy
      · exact htc _ hx _ (mem_insert_self ..) hxy
      rcases mem_union.mp hy with hy | hy
      · rw [ha.symm,hs _ hy _ hx'] at hxy
        omega
      exact htc _ hx _ (mem_insert_of_mem hy) hxy
  · intro t ht w hw he
    exact (hback t ht).symm.trans ((congrArg (· ∩ insert r V) he).trans (hback w hw))
  intro T ht
  obtain ⟨htw,htc⟩ := mem_shores.mp ht
  refine ⟨T ∩ insert r V,mem_shores.mpr ⟨inter_subset_right,htc.inter hlv⟩,?_⟩
  unfold F
  rcases hc.shore hlu ht with hsub | hdis
  · rw [ite_eq_left (mem_inter.mpr ⟨hsub (mem_insert_self ..),mem_insert_self ..⟩)]
    ext z
    simp only [mem_union,mem_inter]
    refine ⟨fun h => h.elim (fun hz => hsub (mem_insert_of_mem hz)) And.left, fun hz => ?_⟩
    rcases mem_insert.mp (htw hz) with hz' | hz'
    · exact .inr ⟨hz,mem_insert.mpr (.inl hz')⟩
    exact (mem_union.mp hz').imp_right (fun hv => ⟨hz,mem_insert_of_mem hv⟩)
  have hn := disjoint_left.mp hdis (mem_insert_self ..)
  rw [ite_eq_right (by simp [hn])]
  apply inter_eq_left.mpr
  intro z hz
  rcases mem_insert.mp (htw hz) with hz' | hz'
  · exact mem_insert.mpr (.inl hz')
  exact mem_insert_of_mem ((mem_union.mp hz').resolve_left (fun hu =>
    disjoint_left.mp hdis (mem_insert_of_mem hu) hz))

theorem components_separate (ha : Undirected A) (hd : Disjoint U V)
    (hs : Separate A U V) (hc : Connected A U) (hn : U.Nonempty) :
    components A (U ∪ V) = components A V + 1 := by
  unfold components
  rw [shores_separate ha hd hs hc hn,Nat.log2_two_mul (shores_pos ..).ne']

theorem components_join (ha : Undirected A) (hd : Disjoint U V)
    (hr : r ∉ U) (hs : Separate A U V) (hc : Connected A (insert r U)) :
    components A (insert r (U ∪ V)) = components A (insert r V) := by
  unfold components
  rw [shores_join ha hd hr hs hc]

end SeparableParts.Graph
