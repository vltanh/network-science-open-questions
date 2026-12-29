module

public import FiberBound.AxisModel
public import FiberBound.VAnchor

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

open Virtual (letter)
open Virtual.Tree (route branch)

abbrev Gate := Words × Bool

def point (x : Words) (i : ℕ) : Point := (horiz^i * x,())

@[simp] lemma point_zero (x : Words) : point x 0 = (x,()) := by
  simp [point]

lemma point_inj (x : Words) : Function.Injective (point x) :=
  fun _ _ h => horiz_inj (mul_right_cancel (congrArg Prod.fst h))

/-- A vertical tree edge, from its indicated end to the opposite one. -/
def turn (e : Gate) : Gate := (vert e.2 * e.1,!e.2)

@[simp] lemma turn_turn (e : Gate) : turn (turn e) = e := by
  have h := inv_mul_cancel (vert e.2)
  rw [vert_inv] at h
  simp [turn,← mul_assoc,h]

lemma turn_inj : Function.Injective turn := Function.LeftInverse.injective turn_turn

def toward (r : Words) (e : Gate) : Prop :=
  route (r * e.1⁻¹) = some (true,e.2)

lemma toward_flip (r : Words) (e : Gate) :
    toward r (turn e) ↔ ¬ toward r e := by
  unfold toward turn
  simp only [mul_inv_rev,vert_inv,←mul_assoc]
  unfold vert
  rw [branch]
  simp [Virtual.back]

lemma toward_unique {r : Words} {e f : Gate} {i j : ℕ}
    (he : toward r e) (hf : toward r f) (h : point e.1 i = point f.1 j) :
    e = f ∧ i = j := by
  let v := (point e.1 i).1
  have via {g : Gate} {m : ℕ} (hg : toward r g) (hm : point g.1 m = point e.1 i) :
      route (r * v⁻¹ * horiz^m) = some (true,g.2) := by
    unfold v
    rw [←hm,point]
    simpa [mul_assoc] using (show route (r * g.1⁻¹) = _ from hg)
  obtain ⟨rfl,hd⟩ := vert_unique _ (via he rfl) (via hf h.symm)
  exact ⟨Prod.ext (mul_left_cancel (congrArg Prod.fst h)) hd,rfl⟩

def slots (A : Finset ℕ) (K : Finset Point) (x : Words) : Finset ℕ :=
  A.filter fun i => point x i ∈ K

def starts (A : Finset ℕ) (K : Finset Point) : Finset Words :=
  (K ×ˢ A).image fun p => (horiz^p.2)⁻¹ * p.1.1

def gates (A : Finset ℕ) (K : Finset Point) (r : Words) : Finset Gate :=
  ((starts A K) ×ˢ univ).filter (toward r)

def full (A : Finset ℕ) (K : Finset Point) : Finset Words :=
  (starts A K).filter fun x => (slots A K x).card = A.card

variable {A : Finset ℕ} {K : Finset Point} {x r : Words} {e : Gate} {i : ℕ}

@[simp] lemma mem_slots : i ∈ slots A K x ↔ i ∈ A ∧ point x i ∈ K :=
  mem_filter

lemma slots_le (A : Finset ℕ) (K : Finset Point) (x : Words) :
    (slots A K x).card ≤ A.card := card_filter_le _ _

lemma slots_equal : (slots A K x).card = A.card ↔ ∀ i ∈ A, point x i ∈ K := by
  rw [slots,card_filter_eq_iff]

lemma mem_starts : x ∈ starts A K ↔ (slots A K x).Nonempty := by
  constructor
  · intro h
    obtain ⟨⟨⟨z,u⟩,i⟩,hm,rfl⟩ := mem_image.mp h
    obtain ⟨hv,hi⟩ := mem_product.mp hm
    refine ⟨i,mem_slots.mpr ⟨hi,?_⟩⟩
    simpa [point] using hv
  rintro ⟨i,hi⟩
  obtain ⟨ha,hk⟩ := mem_slots.mp hi
  exact mem_image.mpr ⟨(point x i,i),mem_product.mpr ⟨hk,ha⟩,by simp [point]⟩

@[simp] lemma mem_gates : e ∈ gates A K r ↔ (slots A K e.1).Nonempty ∧ toward r e := by
  simp [gates,mem_starts]

lemma mem_full (h₀ : 0 ∈ A) :
    x ∈ full A K ↔ ∀ i ∈ A, point x i ∈ K := by
  refine ⟨fun h => slots_equal.mp (mem_filter.mp h).2,fun h => mem_filter.mpr ?_⟩
  exact ⟨mem_starts.mpr ⟨0,mem_slots.mpr ⟨h₀,h _ h₀⟩⟩,slots_equal.mpr h⟩

/-- Full matches, oriented from the piece to its predecessor. -/
def double (A : Finset ℕ) (K : Finset Point) (r : Words) : Finset Gate :=
  (gates A K r).filter fun e =>
    (slots A K e.1).card = A.card ∧ (slots A K (turn e).1).card = A.card

def chosen (A : Finset ℕ) (K : Finset Point) (r : Words) : Finset Words :=
  (double A K r).image Prod.fst

lemma chosen_card (A : Finset ℕ) (K : Finset Point) (r : Words) :
    (chosen A K r).card = (double A K r).card := by
  apply card_image_of_injOn
  intro e he f hf h
  exact (toward_unique (mem_gates.mp (mem_filter.mp he).1).2
    (mem_gates.mp (mem_filter.mp hf).1).2 (congrArg (fun x => point x 0) h)).1

lemma fits_chosen (A : Finset ℕ) (K : Finset Point) (r : Words) :
    fits A K (chosen A K r) := by
  constructor
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact slots_equal.mp (mem_filter.mp he).2.1
  intro x hx y hy i _ j _ h
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
  exact congrArg Prod.fst (toward_unique (mem_gates.mp (mem_filter.mp he).1).2
    (mem_gates.mp (mem_filter.mp hf).1).2 (Prod.ext h rfl : point e.1 i = point f.1 j)).1

end Axis

end FiberBound
