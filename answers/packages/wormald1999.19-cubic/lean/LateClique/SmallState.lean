module

public import LateClique.SmallDefs
public import LateClique.Partial

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {V : Type} [Fintype V] {d k j t : ℕ} {S : Finset V} {G : Graph V} {x y : V}

lemma small_active (hg : SmallState d S G) (hs : #S ≤ d) (hx : x ∈ S) :
    deg G x < d := by
  have h : neighbors G x ⊆ S.erase x := by
    intro v hv
    have he := mem_neighbors.mp hv
    refine mem_erase.mpr ⟨?_,?_⟩
    · exact fun hh => hg.valid.simple.1 x (hh ▸ he)
    by_contra hn
    exact hg.separated _ hx _ hn he
  exact lt_of_le_of_lt (card_le_card h) (lt_of_lt_of_le (card_erase_lt_of_mem hx) hs)

lemma small_cross (hg : SmallState d S G) (hs : #S ≤ d) (hx : x ∈ S)
    (hy : y ∈ active d Sᶜ G) : (x,y) ∈ options d univ G := by
  obtain ⟨hy,hy'⟩ := mem_active.mp hy
  have hn := mem_compl.mp hy
  exact mem_options.mpr ⟨⟨mem_univ _,small_active hg hs hx⟩,⟨mem_univ _,hy'⟩,
    fun h => hn (h ▸ hx),hg.separated _ hx _ hn⟩

lemma small_outer (hg : SmallState d S G) :
    options d Sᶜ G = ((active d Sᶜ G) ×ˢ (active d Sᶜ G)).filter (fun p => p.1 ≠ p.2) := by
  ext ⟨x,y⟩
  simp only [options,mem_filter,mem_product,and_congr_right_iff]
  exact fun ⟨hx,hy⟩ => and_iff_left (hg.independent _ hx _ hy)

lemma small_active_change (hg : SmallState d S G) (hp : (x,y) ∈ options d univ G) :
    active d Sᶜ (link G x y) = ((active d Sᶜ G).erase x).erase y := by
  obtain ⟨⟨_,hx⟩,⟨_,hy⟩,hne,he⟩ := mem_options.mp hp
  ext z
  by_cases hz : z = x
  · subst z
    by_cases hx' : x ∈ Sᶜ
    · have hr := hg.residual _ (mem_active.mpr ⟨hx',hx⟩)
      simp [deg_link hne he,hr]
    simp [hx']
  by_cases hw : z = y
  · subst z
    by_cases hy' : y ∈ Sᶜ
    · have hr := hg.residual _ (mem_active.mpr ⟨hy',hy⟩)
      rw [link_comm]
      simp [deg_link hne.symm (fun h => he (hg.valid.simple.2 _ _ h)),hr]
    simp [hy']
  simp [hw,hz,deg_link_other G hz hw]

lemma small_next (hg : SmallState d S G) (hp : (x,y) ∈ options d univ G)
    (h : x ∈ S ↔ y ∈ S) : SmallState d S (link G x y) := by
  refine ⟨hg.valid.link hp,?_,?_,?_⟩
  · intro u hu v hv he
    rcases he with he | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hg.separated _ hu _ hv he
    · exact hv (h.mp hu)
    exact hv (h.mpr hu)
  · intro u hu
    rw [small_active_change hg hp] at hu
    obtain ⟨hy,hu⟩ := mem_erase.mp hu
    obtain ⟨hx,hu⟩ := mem_erase.mp hu
    rw [deg_link_other _ hx hy]
    exact hg.residual _ hu
  intro u hu v hv
  rw [small_active_change hg hp] at hu hv
  obtain ⟨hy,hu⟩ := mem_erase.mp hu
  obtain ⟨hx,hu⟩ := mem_erase.mp hu
  exact fun he => he.elim
    (hg.independent _ hu _ (mem_of_mem_erase (mem_of_mem_erase hv)))
    (fun h => h.elim (fun h => hx h.1) (fun h => hy h.1))

lemma small_stopped (hg : SmallState d S G) (hs : #S = k) (hk : 1 ≤ k)
    (hd : k ≤ d) (hn : ¬ (options d univ G).Nonempty) :
    active d Sᶜ G = ∅ ∧ smallFinish d S G := by
  have ha : active d Sᶜ G = ∅ := by
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < #S)
    exact eq_empty_iff_forall_notMem.mpr
      fun y hy => hn ⟨(x,y),small_cross hg (hs ▸ hd) hx hy⟩
  refine ⟨ha,hg.separated,?_,?_⟩
  · intro x hx y hy hne
    by_contra he
    exact hn ⟨(x,y),mem_options.mpr
      ⟨⟨mem_univ _,small_active hg (hs ▸ hd) hx⟩,
       ⟨mem_univ _,small_active hg (hs ▸ hd) hy⟩,hne,he⟩⟩
  intro x hx
  have hn : x ∉ active d Sᶜ G := by simp [ha]
  exact le_antisymm (hg.valid.bound x)
    (le_of_not_gt fun h => hn (mem_active.mpr ⟨mem_compl.mpr hx,h⟩))

lemma small_outer_count (hg : SmallState d S G) :
    #(options d Sᶜ G) = #(active d Sᶜ G) * (#(active d Sᶜ G)-1) := by
  let A := active d Sᶜ G
  rw [small_outer hg,card_filter,sum_product]
  have hs (v : V) (hv : v ∈ A) :
      (∑ w ∈ A, if v ≠ w then (1:ℕ) else 0) = #A-1 := by
    rw [← card_filter,filter_ne,card_erase_of_mem hv]
  rw [sum_congr rfl hs]
  simp [A]

lemma outer_after_link (hg : SmallState d S G) (ha : #(active d Sᶜ G) = 2*j)
    (hp : (x,y) ∈ options d univ G) (hx : x ∉ S) (hy : y ∉ S) :
    0 < j ∧ #(active d Sᶜ (link G x y)) = 2*(j-1) := by
  rw [small_active_change hg hp]
  obtain ⟨⟨_,hx'⟩,⟨_,hy'⟩,hne,_⟩ := mem_options.mp hp
  have hxA := mem_active.mpr ⟨mem_compl.mpr hx,hx'⟩
  have hyA := mem_active.mpr ⟨mem_compl.mpr hy,hy'⟩
  have h1 := card_erase_add_one hxA
  have h2 := card_erase_add_one (mem_erase.mpr ⟨hne.symm,hyA⟩)
  omega

lemma inner_after_link (hg : SmallState d S G)
    (hp : (x,y) ∈ options d univ G) (hx : x ∈ S) (hy : y ∈ S) :
    active d Sᶜ (link G x y) = active d Sᶜ G := by
  rw [small_active_change hg hp]
  have h : x ∉ active d Sᶜ G := by simp [hx]
  have h' : y ∉ active d Sᶜ G := by simp [hy]
  rw [erase_eq_of_notMem h,erase_eq_of_notMem h']

end LateClique
