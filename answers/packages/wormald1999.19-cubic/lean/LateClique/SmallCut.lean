module

public import LateClique.Stopped
public import LateClique.SplitGraph

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {V U : Type} [Fintype V] [Fintype U] {d k n m j i : ℕ}
    {S T : Finset V} {G : Graph V} {f g : Graph V → ℝ}

lemma cut_neighbors (hs : Simple G) (h : separated G S) {x} (hx : x ∈ S) :
    neighbors G x ⊆ S.erase x := by
  intro y hy
  have he := mem_neighbors.mp hy
  exact mem_erase.mpr ⟨by rintro rfl; exact hs.1 _ he,
    by by_contra hn; exact h _ hx _ hn he⟩

lemma cut_degree (hs : Simple G) (h : separated G S) {x} (hx : x ∈ S) :
    deg G x ≤ #S-1 := by
  simpa only [deg,card_erase_of_mem hx] using card_le_card (cut_neighbors hs h hx)

lemma smallFinish.degree (hs : Simple G) (h : smallFinish d S G) {x} (hx : x ∈ S) :
    deg G x = #S-1 := by
  have he : neighbors G x = S.erase x := by
    refine Subset.antisymm (cut_neighbors hs h.1 hx) ?_
    intro y hy
    exact mem_neighbors.mpr (h.2.1 x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm)
  rw [deg,he,card_erase_of_mem hx]

lemma smallFinish.regular (hs : Simple G) (h : smallFinish d S G) (hk : #S = d+1) :
    LateClique.regular d G := by
  intro x
  by_cases hx : x ∈ S
  · rw [h.degree hs hx,hk,Nat.add_sub_cancel]
  exact h.2.2 x hx

lemma regular_cut (hs : Simple G) (h : separated G S) (hk : #S = d+1)
    (hg : regular d G) : smallFinish d S G := by
  refine ⟨h,?_,fun v _ => hg v⟩
  intro x hx y hy hne
  have he : neighbors G x = S.erase x := eq_of_subset_of_card_le (cut_neighbors hs h hx)
    (by rw [card_erase_of_mem hx,hk,← show deg G x = #(neighbors G x) from rfl,hg];omega)
  exact mem_neighbors.mp (he.symm ▸ mem_erase.mpr ⟨hne.symm,hy⟩)

lemma stopped.active (hg : stopped d G) {x y} (hx : deg G x < d) (hy : deg G y < d)
    (hne : x ≠ y) : G x y := by
  by_contra h
  exact hg.2 ⟨(x,y),mem_options.mpr ⟨⟨mem_univ _,hx⟩,⟨mem_univ _,hy⟩,hne,h⟩⟩

lemma stopped.tiny (hg : stopped d G) (h : separated G S)
    (hs : S.Nonempty) (hk : #S ≤ d) : smallFinish d S G := by
  have hh (v) (hv : v ∈ S) : deg G v < d := by
    have := cut_degree hg.1.simple h hv
    have := card_pos.mpr hs
    omega
  refine ⟨h,fun x hx y hy => hg.active (hh _ hx) (hh _ hy),?_⟩
  intro y hy
  refine (hg.1.bound y).eq_or_lt.resolve_right ?_
  intro hh'
  obtain ⟨x,hx⟩ := hs
  exact h _ hx _ hy (hg.active (hh x hx) hh' (by rintro rfl; contradiction))

lemma left_regular (d m : ℕ) (G : Graph (Fin (d+1) ⊕ Fin m)) (hs : Simple G) :
    smallFinish d (leftSide (d+1) m) G ↔ realizes d (fullSet (d+1)) G := by
  constructor
  · intro h
    refine ⟨h.regular hs (left_card _ _),fun x y => h.1 _ (inl_leftSide x _)
      _ (inr_leftSide y _),?_⟩
    intro x y hxy
    have hg := h.2.1 _ (inl_leftSide x _) _ (inl_leftSide y _)
      (by simpa using hxy.ne)
    simp [fullSet,hxy,hg]
  rintro ⟨hr,hc,-⟩
  refine regular_cut hs ?_ (left_card _ _) hr
  rintro (x|v) hx (y|w) hy <;> simp at hx hy
  exact hc _ _

lemma realizes_clique (d m : ℕ) :
    process d (smallFinish d (leftSide (d+1) m)) =
    process (V:=Fin (d+1) ⊕ Fin m) d (realizes d (fullSet (d+1))) :=
  process_equal fun _ h => left_regular d m _ h.1.simple

lemma separated_compl [DecidableEq V] (hs : Simple G) (h : separated G S) : separated G Sᶜ := by
  intro x hx y hy he
  simp only [mem_compl,not_not] at hx hy
  exact h _ hy _ hx (hs.2 _ _ he)

lemma handshake_cut [LinearOrder V] (hs : Simple G) (h : separated G S) :
    Even (∑ x ∈ S, deg G x) := by
  let F (x y : V) := if x < y ∧ G x y then (1:ℕ) else 0
  have he (x y : V) : (if G x y then (1:ℕ) else 0) = F x y + F y x := by
    have hh : G y x ↔ G x y := ⟨hs.2 _ _,hs.2 _ _⟩
    rcases lt_trichotomy x y with hxy|hxy|hxy
    · simp [F,hxy,hh,hxy.not_gt]
    · subst y
      simp [F,hs.1 _]
    simp [F,hxy,hh,hxy.not_gt]
  have h₁ (x : V) (hx : x ∈ S) : deg G x = ∑ y ∈ S, (F x y + F y x) := by
    have h₂ : neighbors G x = S.filter (G x) := by
      ext y
      rw [mem_neighbors,mem_filter]
      exact ⟨fun hxy => ⟨by by_contra hn; exact h x hx y hn hxy,hxy⟩,And.right⟩
    rw [deg,h₂,card_filter]
    exact sum_congr rfl fun y _ => he x y
  refine ⟨∑ x ∈ S, ∑ y ∈ S, F x y,?_⟩
  rw [sum_congr rfl h₁]
  simp only [sum_add_distrib]
  rw [sum_comm (f:=fun x y => F y x)]

lemma smallFinish.parity [LinearOrder V] (hs : Simple G) (h : smallFinish d S G) :
    Even (d*(Fintype.card V-#S)) := by
  have hh := handshake_cut hs (separated_compl hs h.1)
  have he (v) (hv : v ∈ Sᶜ) : deg G v = d := h.2.2 _ (mem_compl.mp hv)
  rw [sum_congr rfl he,sum_const,card_compl,smul_eq_mul,mul_comm] at hh
  exact hh

end LateClique
