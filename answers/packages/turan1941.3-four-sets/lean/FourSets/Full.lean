module

public import FourSets.Nine
public import FourSets.Peeling

@[expose] public section

namespace FourSets

open Finset
variable {V W X T A B C D F S U : Pts} {E G H : Fam} {x y z t b m k : ℕ}

private theorem deg_three (hu : Uniform V E) (hd : Subcubic V E) (hv : #V = 6*m+3)
    (he : #E = 3*m+2) : ∃ x ∈ V, #(star E x) = 3 := by
  by_contra! hn
  have hb : ∀ x ∈ V, #(star E x) ≤ 2 := by
    intro x hx
    have := hd _ hx
    have := hn _ hx
    omega
  have := sum_le_sum hb
  rw [degree_sum hu, sum_const, nsmul_eq_mul, Nat.cast_id] at this
  omega

theorem core_full_form (cm : ChvatalMcDiarmid) (hl : HenningLowenstein)
    (hu : Uniform V E) (hd : Subcubic V E) (hv : #V = 6*m+3)
    (he : #E = 3*m+2) (hlg : Large E (2*m+1)) : Form V E (2*m) := by
  obtain ⟨w,hw,hdeg⟩ := deg_three hu hd hv he
  have h₀ := core_single E w
  have h₁ := card_erase_add_one hw
  have hg : Uniform (V.erase w) (core E {w}) := by
    rw [← sdiff_singleton_eq_erase]
    exact core_uniform hu
  have gl : ∀ T, Covers T (core E {w}) →
      #(V.erase w) + 2 * #(core E {w}) ≤ 6 * #T := by
    intro T ht
    have hc := core_large hlg T ht
    rw [card_singleton] at hc
    omega
  obtain ⟨T,hT,hc⟩ := cm _ _ hg
  obtain ⟨b,t,tiles⟩ := hl _ _ hg ⟨T,hT,Nat.le_antisymm hc (gl _ hT)⟩ gl
  obtain ⟨hc₁,hc₂⟩ := tiles.count
  obtain ⟨A,V₁,E₁,b₁,t₁,ha,da,va,ea,hA,hb₁,ht₁⟩ := tiles.block_out (by omega)
  obtain ⟨B,W,G,b₂,u,hb,db,rfl,rfl,hB,hb₂,ht₂⟩ := hA.block_out (by omega)
  have hb' : b₂ = 0 := by omega
  subst b₂
  have ut : u+2 = 2*m := by omega
  obtain ⟨X,Y,Z,_,_,_,eq⟩ := card_eq_three.mp hdeg
  have outside : ∀ f ∈ star E w, f.erase w ⊆ A ∪ (B ∪ W) ∧ #(f.erase w) = 3 := by
    intro f hf
    obtain ⟨hf,hm⟩ := mem_star.mp hf
    rw [← va]
    exact ⟨erase_subset_erase w (hu _ hf).1,by rw [card_erase_of_mem hm,(hu _ hf).2]⟩
  have ex : X ∈ star E w := by rw [eq]; simp
  have ey : Y ∈ star E w := by rw [eq]; simp
  have ez : Z ∈ star E w := by rw [eq]; simp
  obtain ⟨sx,nx⟩ := outside X ex
  obtain ⟨sy,ny⟩ := outside Y ey
  obtain ⟨sz,nz⟩ := outside Z ez
  have hw' : w ∉ A ∪ (B ∪ W) := by rw [← va]; simp
  have es : core E {w} ∪ star E w = E := by simpa using core_star E ∅ w
  have bad : ¬Three (A ∪ (B ∪ W)) (insert A (insert B G)) (u+2)
      (X.erase w) (Y.erase w) (Z.erase w) := by
    rintro ⟨S,hp,hx,hy,hz⟩
    have hh : Covers S E := by
      intro f hf
      rw [← es,mem_union,ea,eq] at hf
      rcases hf with hf|hf
      · exact hp.2.1 _ hf
      simp only [mem_insert,mem_singleton] at hf
      rcases hf with rfl|rfl|rfl
      · exact hx.weaken (erase_subset _ _)
      · exact hy.weaken (erase_subset _ _)
      · exact hz.weaken (erase_subset _ _)
    have := hlg _ hh
    have := hp.2.2
    omega
  have hh := classified hB hw' ha hb da db nx ny nz sx sy sz bad
  rw [← va,insert_erase hw,insert_erase (mem_star.mp ex).2,
    insert_erase (mem_star.mp ey).2,insert_erase (mem_star.mp ez).2,← ea,ut] at hh
  have e' : insert X (insert Y (insert Z (core E {w}))) = E := by
    rw [← es,eq]
    ext; simp; tauto
  rwa [e'] at hh


private theorem must_touch (q : Tight m V E) (s : Selected V E S)
    (ht : Tiles W G 0 t) (hd : #D = 3) (hs : Disjoint D W)
    (hv : V \ S = D ∪ W) (he : core E S = insert (insert x D) (insert (insert y D) G)) :
    ∃ z ∈ S, ∃ A ∈ star E z, Meets (A.erase z) D := by
  have sub : D ⊆ V \ S := by rw [hv]; exact subset_union_left
  have pt : ∃ d ∈ D, 3 ≤ #(star E d) := by
    by_contra! hh
    have := q.deficit (k := 2) (sub.trans sdiff_subset) (fun d h => by have := hh d h; omega)
    omega
  obtain ⟨d,hd',h₃⟩ := pt
  have hsmall : #(star (core E S) d) ≤ 2 := by
    have hsub : star (core E S) d ⊆ {insert x D,insert y D} := by
      intro f hf
      obtain ⟨hf,hm⟩ := mem_star.mp hf
      rw [he,mem_insert,mem_insert] at hf
      rcases hf with hh|hh|hh
      · simp [hh]
      · simp [hh]
      · exact (disjoint_left.mp hs hd' ((ht.uniform f hh).1 hm)).elim
    exact (card_le_card hsub).trans card_le_two
  obtain ⟨A,ha,hbad⟩ := exists_mem_notMem_of_card_lt_card
    (show #(star (core E S) d) < #(star E d) by omega)
  obtain ⟨ha,hm⟩ := mem_star.mp ha
  obtain ⟨z,hz,haz,_⟩ := s.locate q ha (fun h => hbad (mem_star.mpr ⟨h,hm⟩))
  have hn : d ≠ z := fun h => (mem_sdiff.mp (sub hd')).2 (h.symm ▸ hz)
  exact ⟨z,hz,A,haz,d,mem_erase.mpr ⟨hn,hm⟩,hd'⟩

theorem Terminal.not_full (cm : ChvatalMcDiarmid) (hl : HenningLowenstein)
    (hy : HenningYeo) (q : Tight m V E) (s : Terminal V E S) : #S + 1 = m := by
  obtain ⟨h₀,h₁,h₂⟩ := s.numbers cm hy q.toObstruction
  rcases h₂ with hs|hs
  case inr => exact hs
  have hv := card_sdiff_add_card_eq_card s.sub
  have ho := q.order
  have bl : Large (core E S) (2*m+1) := by
    have h := core_large (S := S) q.large
    rwa [show 3*m+1-#S = 2*m+1 by omega] at h
  obtain ⟨D,W,G,x,y,hd,ds,hv',he,ht⟩ :=
    core_full_form cm hl (core_uniform q.unif) s.stop (by omega) (by omega) bl
  obtain ⟨z,hz,A,ha,hm⟩ := must_touch q s.toSelected ht hd ds hv' he
  have hdeg := (s.star_eq q hz).2
  obtain ⟨B,C,F,_,_,_,rest⟩ := card_eq_three.mp
    (show #((star E z).erase A) = 3 by rw [card_erase_of_mem ha,hdeg])
  have all : star E z = {A,B,C,F} := by rw [← insert_erase ha,rest]
  have hb : B ∈ star E z := by rw [all]; simp
  have hc : C ∈ star E z := by rw [all]; simp
  have hf : F ∈ star E z := by rw [all]; simp
  obtain ⟨a₁,a₂⟩ := s.outside q hz ha
  obtain ⟨b₁,b₂⟩ := s.outside q hz hb
  obtain ⟨c₁,c₂⟩ := s.outside q hz hc
  obtain ⟨f₁,f₂⟩ := s.outside q hz hf
  rw [hv'] at a₁ b₁ c₁ f₁
  obtain ⟨T,d,tg,nt,_,dd,hA,hB,hC,hF⟩ :=
    requests ht hd ds a₁ b₁ c₁ f₁ a₂ b₂ c₂ f₂ hm
  have ht' : Covers (insert d T) (core E (S.erase z)) := by
    rw [s.restore q hz,he,all]
    intro f hh
    simp only [mem_union,mem_insert,mem_singleton] at hh
    rcases hh with (rfl|rfl|hg)|(rfl|rfl|rfl|rfl)
    · exact ⟨_,mem_insert_self ..,mem_insert_of_mem dd⟩
    · exact ⟨_,mem_insert_self ..,mem_insert_of_mem dd⟩
    · exact (tg _ hg).mono (subset_insert ..)
    · exact hA.weaken (erase_subset ..)
    · exact hB.weaken (erase_subset ..)
    · exact hC.weaken (erase_subset ..)
    · exact hF.weaken (erase_subset ..)
  have := core_large q.large _ ht'
  have := card_insert_le d T
  have := card_erase_add_one hz
  omega

end FourSets
