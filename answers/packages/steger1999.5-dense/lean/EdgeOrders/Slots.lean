module

public import EdgeOrders.Graph

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

namespace Pairing

variable {V : Type} [LinearOrder V] [ft : Fintype V] {j : V → ℕ} {q : ℕ}

/-- The slots in the fixed labelled pairing. -/
abbrev Slot (q : ℕ) := Fin q × Bool

/-- A vertex label and the ordinal of a point at that vertex. -/
abbrev Point (j : V → ℕ) := Σ v, Fin (j v)

/-- An assignment of distinct points to slots. -/
abbrev Layout (j : V → ℕ) (q : ℕ) := Slot q ≃ Point j

def mate (x : Slot q) : Slot q := (x.1, !x.2)

@[simp] theorem mate_mate (x : Slot q) : mate (mate x) = x := by simp [mate]
@[simp] theorem mate_ne (x : Slot q) : mate x ≠ x := by
  rcases x with ⟨i, _ | _⟩ <;> simp [mate]

theorem mate_bijective : Function.Bijective (@mate q) :=
  Function.Involutive.bijective mate_mate

theorem sum_mate {A : Type} [AddCommMonoid A] (f : Slot q → A) :
    ∑ x, f (mate x) = ∑ x, f x :=
  Fintype.sum_bijective mate mate_bijective _ _ (fun _ => rfl)

theorem card_slot (q : ℕ) : Fintype.card (Slot q) = 2*q := by
  simp [Slot, mul_comm]

theorem card_layout (hj : ∑ v, j v = 2*q) :
    Fintype.card (Layout j q) = (2*q).factorial := by
  have hc : Fintype.card (Slot q) = Fintype.card (Point j) := by
    simp [Point, Fintype.card_sigma, hj, mul_comm]
  rw [Fintype.card_equiv (Fintype.equivOfCardEq hc), card_slot]

def label (π : Layout j q) (x : Slot q) : V := (π x).1
def link (π : Layout j q) (x : Slot q) : V × V := (label π x, label π (mate x))
def arcs (π : Layout j q) : Finset (V × V) :=
  (univ.image (link π)).filter (fun e => e.1 ≠ e.2)
def support (π : Layout j q) : Finset (V × V) :=
  (arcs π).filter (fun e => e.1 < e.2)
def defect (π : Layout j q) : ℕ := q - (support π).card

omit ft

omit [LinearOrder V] in
@[simp] theorem link_mate (π : Layout j q) (x : Slot q) :
    link π (mate x) = (link π x).swap := by simp [link]

theorem arc_iff (π : Layout j q) (e : V × V) :
    e ∈ arcs π ↔ e.1 ≠ e.2 ∧ ∃ x, link π x = e := by
  simp [arcs, and_comm]

theorem swap_arc (π : Layout j q) (e : V × V) :
    e.swap ∈ arcs π ↔ e ∈ arcs π := by
  have h (a : V × V) (ha : a ∈ arcs π) : a.swap ∈ arcs π := by
    obtain ⟨he,x,rfl⟩ := (arc_iff _ _).mp ha
    exact (arc_iff _ _).mpr ⟨he.symm, mate x, link_mate π x⟩
  exact ⟨fun ha => by simpa using h _ ha, h e⟩

include ft in
omit [LinearOrder V] in
theorem sum_slot {A : Type} [AddCommMonoid A] (π : Layout j q) (f : V → A) :
    ∑ x, f (label π x) = ∑ v, j v • f v := by
  rw [show (fun x => f (label π x)) = (fun x => (fun r : Point j => f r.1) (π x)) from rfl,
    Equiv.sum_comp π (fun r => f r.1), Fintype.sum_sigma]
  simp

theorem arcSum {A : Type} [AddCommMonoid A] (π : Layout j q) (f : V × V → A) :
    (∑ a ∈ arcs π, f a) = ∑ e ∈ support π, (f e + f e.swap) := by
  unfold support
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not (arcs π) (fun e => e.1 < e.2) f]
  congr 1
  refine sum_bijective Prod.swap (Equiv.prodComm V V).bijective (fun a => ?_) (by simp)
  simp only [mem_filter, swap_arc]
  exact and_congr_right fun ha => ⟨fun h => lt_of_le_of_ne (le_of_not_gt h)
    ((arc_iff _ _).mp ha).1.symm, fun h => not_lt_of_ge (le_of_lt h)⟩

theorem support_simple (π : Layout j q) : simple (support π) :=
  fun _ h => (mem_filter.mp h).2

theorem arc_card (π : Layout j q) : (arcs π).card = 2*(support π).card := by
  simpa [mul_comm] using arcSum π (fun _ => (1:ℕ))

theorem support_le (π : Layout j q) : (support π).card ≤ q := by
  have h : (arcs π).card ≤ (univ : Finset (Slot q)).card :=
    (card_filter_le _ _).trans card_image_le
  rw [card_univ, card_slot, arc_card] at h
  omega

theorem slot_bound {A : Type} [AddCommMonoid A] [Preorder A] [AddLeftMono A]
    (π : Layout j q) (f : V × V → A) (hf : ∀ e, 0 ≤ f e) :
    (∑ e ∈ support π, (f e + f e.swap)) ≤ ∑ x, f (link π x) := by
  rw [← arcSum]
  exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e _ _ => hf e))
    (sum_image_le_of_nonneg (fun e _ => hf e))

include ft

theorem support_degree_le (π : Layout j q) (v : V) : degree (support π) v ≤ j v := by
  let f (u : V) := if u = v then 1 else 0
  have h := slot_bound π (fun e => f e.1) (fun _ => Nat.zero_le _)
  change (∑ e ∈ support π, (f e.1 + f e.2)) ≤ ∑ x, f (label π x) at h
  rw [← incidence_sum (support_simple π) (fun u _ => f u), sum_slot] at h
  simpa [degree, f] using h

theorem support_degree (π : Layout j q) (h : (support π).card = q)
    (hj : ∑ v, j v = 2*q) : degree (support π) = j := by
  have hsum : ∑ v, degree (support π) v = ∑ v, j v := by
    rw [degree_sum (support_simple π), h, hj]
  exact funext fun v => (sum_eq_sum_iff_of_le
    (fun u _ => support_degree_le π u)).mp hsum v (mem_univ v)

theorem support_weight (π : Layout j q) (h : (support π).card = q)
    (hj : ∑ v, j v = 2*q) :
    2 * ∑ e ∈ support π, ways (support π) e ≤
      ∑ x, (j (label π x):ℝ) * j (label π (mate x)) := by
  simp only [ways, support_degree π h hj, two_mul, ← sum_add_distrib]
  have H := slot_bound π (fun e => (j e.1:ℝ) * j e.2) (by intros; positivity)
  simpa [link, mul_comm] using H

omit ft

/-- A loop or an orientation of an edge attained by a second slot. -/
def bad (π : Layout j q) (x : Slot q) : Prop :=
  label π x = label π (mate x) ∨ ∃ z, z ≠ x ∧ link π z = link π x

theorem bad_count (π : Layout j q) :
    2 * defect π ≤ (univ.filter (bad π)).card := by
  have good : (univ.filter (fun x => ¬bad π x)).card ≤ (arcs π).card := by
    apply card_le_card_of_injOn (link π)
    · intro x hx
      exact (arc_iff _ _).mpr ⟨fun e => (mem_filter.mp hx).2 (.inl e), x, rfl⟩
    intro x hx y _ he
    exact by_contra fun hn => (mem_filter.mp hx).2 (.inr ⟨y,Ne.symm hn,he.symm⟩)
  have h := card_filter_add_card_filter_not (s := univ) (bad π)
  rw [card_univ, card_slot] at h
  rw [arc_card] at good
  unfold defect
  omega

def touch (π : Layout j q) (u v : V) : Prop := u = v ∨ (u,v) ∈ arcs π

theorem touch_slot (π : Layout j q) (x : Slot q) :
    touch π (label π x) (label π (mate x)) :=
  or_iff_not_imp_left.mpr fun hn => (arc_iff _ _).mpr ⟨hn,x,rfl⟩

theorem touch_symm (π : Layout j q) (u v : V) : touch π u v ↔ touch π v u :=
  or_congr eq_comm (swap_arc π (v,u))

/-- Destinations giving two fresh non-loop edges. The two edges can coincide. -/
def allows (π : Layout j q) (x y : Slot q) : Prop :=
  ¬touch π (label π (mate x)) (label π y) ∧
  ¬touch π (label π x) (label π (mate y))

include ft

theorem touch_card (π : Layout j q) (u : V) :
    (univ.filter (touch π u)).card ≤ j u + 1 := by
  let S := univ.filter fun x => label π x = u
  have hc : S.card = j u := by
    unfold S
    rw [card_filter]
    simpa using sum_slot π (fun v => if v = u then (1:ℕ) else 0)
  have hs : univ.filter (touch π u) ⊆ insert u (S.image (fun x => label π (mate x))) := by
    intro v hv
    rcases (mem_filter.mp hv).2 with rfl|hedge
    · exact mem_insert_self _ _
    obtain ⟨_,x,hx⟩ := (arc_iff _ _).mp hedge
    exact mem_insert_of_mem (mem_image.mpr
      ⟨x, mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst hx⟩, congrArg Prod.snd hx⟩)
  exact (card_le_card hs).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans_eq hc) 1))

end Pairing

end EdgeOrders
