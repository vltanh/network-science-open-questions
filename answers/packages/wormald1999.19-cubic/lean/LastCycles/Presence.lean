module

public import LastCycles.TraceLaws

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} [Fintype V] {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}
variable {T U : Stamps V y}
  {b c : Graph V → Stamps V y → ℝ}
variable {f : Layout V r l} {u : Slot r l} {a : Slot r l → Fin (y+1)}

def imageSet (f : Layout V r l) : Finset V := univ.image f

omit [Fintype V] in
lemma mem_imageSet (f : Layout V r l) (u : Slot r l) : f u ∈ imageSet f :=
  mem_image_of_mem _ (mem_univ _)

omit [Fintype V] in
@[simp] lemma card_imageSet (f : Layout V r l) : #(imageSet f) = r*l := by
  simp [imageSet,card_image_of_injective _ f.injective,Slot]

def externalN (f : Layout V r l) (G : Graph V) (u : Slot r l) :=
  neighbors G (f u) \ imageSet f

def margin (d : ℕ) (f : Layout V r l) (G : Graph V) (u : Slot r l) :=
  d - 1 - #(externalN f G u)

def scheduled (f : Layout V r l) (a : Slot r l → Fin (y+1))
    (G : Graph V) (T : Stamps V y) : ℝ :=
  if fits f G ∧ ∀ u, T (f u) (f (nxt u)) = a u then 1 else 0

structure Possible (d : ℕ) (f : Layout V r l) (a : Slot r l → Fin (y+1))
    (G : Graph V) (T : Stamps V y) : Prop where
  completion : ∃ J, Valid d univ J ∧ (∀ v w, G v w → J v w) ∧ fits f J
  agrees : ∀ u, G (f u) (f (nxt u)) → T (f u) (f (nxt u)) = a u

lemma impossible (hg : Valid d univ G) (h : ¬ Possible d f a G T)
    (t I : ℕ) (x : ℝ) : traced d I (scheduled f a) t G T x ≤ 0 := by
  rw [← traced_zero d I t G T x]
  apply traced_compatible hg
  intro J U hj he ht
  rw [scheduled]
  split
  · rename_i hs
    refine (h ⟨⟨J,hj,he,hs.1⟩,?_⟩).elim
    intro u hu
    exact (ht _ _ hu).symm.trans (hs.2 u)
  exact le_rfl

lemma external_mono (f : Layout V r l) (h : ∀ v w, G v w → J v w)
    (u : Slot r l) : externalN f G u ⊆ externalN f J u := by
  intro w hw
  obtain ⟨hw,hf⟩ := mem_sdiff.mp hw
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,h _ _ (mem_filter.mp hw).2⟩,hf⟩

lemma external_inside (f : Layout V r l) (G : Graph V) (u p : Slot r l) :
    f p ∉ externalN f G u := fun h => (mem_sdiff.mp h).2 (mem_imageSet _ _)

lemma Possible.margin_pos (h : Possible d f a G T) (hl : 3 ≤ l) (u : Slot r l) :
    0 < margin d f G u := by
  obtain ⟨J,hj,he,hf⟩ := h.completion
  have hp : f (prv u) ≠ f (nxt u) := fun h => prv_ne_nxt hl u (f.injective h)
  have hs : insert (f (prv u)) (insert (f (nxt u)) (externalN f G u)) ⊆
      neighbors J (f u) := by
    rw [insert_subset_iff,insert_subset_iff]
    have hh := hf (prv u)
    rw [nxt_prv] at hh
    exact ⟨mem_filter.mpr ⟨mem_univ _,hj.simple.2 _ _ hh⟩,mem_filter.mpr ⟨mem_univ _,hf u⟩,
      (external_mono f he u).trans sdiff_subset⟩
  have hh := (card_le_card hs).trans (hj.bound (f u))
  rw [card_insert_of_notMem (by simp [hp,external_inside]),
      card_insert_of_notMem (external_inside _ _ _ _)] at hh
  unfold margin
  omega

lemma degree_strict (h : ∀ v w, G v w → J v w) (hm : ¬G v w) (hp : J v w) :
    deg G v < deg J v := by
  apply card_lt_card
  refine ⟨fun a ha => mem_filter.mpr ⟨mem_univ _,h _ _ (mem_filter.mp ha).2⟩,?_⟩
  exact fun hs => hm (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ _,hp⟩))).2

def cutoffAt (a : Slot r l → Fin (y+1)) (u : Slot r l) :=
  max (a u).val (a (prv u)).val

lemma Possible.active (h : Possible d f a G T) (hg : Simple G) (mt : Marked G T x)
    (hx : x < cutoffAt a u) : f u ∈ LateClique.active d univ G := by
  obtain ⟨J,hj,he,hf⟩ := h.completion
  have hh (i : Slot r l) (hi : x < (a i).val) : ¬ G (f i) (f (nxt i)) := by
    intro hp
    have ht := mt.past _ _ hp
    rw [h.agrees i hp] at ht
    exact hi.not_ge ht
  refine mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le ?_ (hj.bound (f u))⟩
  rw [cutoffAt,Nat.cast_max,lt_max_iff] at hx
  rcases hx with hx|hx
  · exact degree_strict he (hh u hx) (hf u)
  have hm := hh _ hx
  have hp := hf (prv u)
  rw [nxt_prv] at hm hp
  exact degree_strict he (fun h => hm (hg.2 _ _ h)) (hj.simple.2 _ _ hp)

end LastCycles
