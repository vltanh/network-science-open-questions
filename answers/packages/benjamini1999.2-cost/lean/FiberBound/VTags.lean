module

public import FiberBound.VAnchor

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

namespace Label

open Virtual.Tree

variable {A H : Type} {B : Window A}

def view (B : Window A) (C : Site A H → Finset (Site A H)) (x : FreeGroup A)
    (u : Slot B H) := translate x⁻¹ (C (shift x (site u)))

variable [Nonempty H]

local instance slot_ne : Nonempty (Slot B H) := ⟨center B (Classical.arbitrary H)⟩

def encode (L : Slot B H → Finset (Site A H)) : Tag B H :=
  (fun u => Classical.epsilon (fun v => L v = L u), fun u => route (pin (L u)))

lemma representative (L : Slot B H → Finset (Site A H)) (u : Slot B H) :
    L ((encode L).1 u) = L u :=
  Classical.epsilon_spec (show ∃ v, L v = L u from ⟨u,rfl⟩)

lemma id_iff (L : Slot B H → Finset (Site A H)) (u v : Slot B H) :
    (encode L).1 u = (encode L).1 v ↔ L u = L v := by
  constructor
  · intro e
    exact (representative L u).symm.trans ((congrArg L e).trans (representative L v))
  · intro e
    simp only [encode,e]

def label (B : Window A) (C : Site A H → Finset (Site A H)) (x : FreeGroup A) : Tag B H :=
  encode (view B C x)

variable {C : Site A H → Finset (Site A H)}

omit [Nonempty H] in
lemma positive (hc : cells C) (x : FreeGroup A) (u : Slot B H) :
    (view B C x u).Nonempty :=
  (show (C (shift x (site u))).Nonempty from ⟨_,hc.1 _⟩).map

omit [Nonempty H] in
lemma observed (C : Site A H → Finset (Site A H)) (x : FreeGroup A)
    (i : Dir A) {u v : Slot B H} (h : overlap i u v) :
    view B C (letter i*x) v = translate (letter i)⁻¹ (view B C x u) := by
  unfold overlap at h
  rw [view,view,h,shift_mul,twice_translate,mul_inv_rev]

lemma pointer (hc : cells C) (x : FreeGroup A)
    (i : Dir A) {u v : Slot B H} (h : overlap i u v) :
    (label B C x).2 ((label B C x).1 u) = some i ↔
      (label B C (letter i*x)).2 ((label B C (letter i*x)).1 v) ≠ some (back i) := by
  change route (pin (view B C x ((encode _).1 u))) = _ ↔
    route (pin (view B C (letter i*x) ((encode _).1 v))) ≠ _
  rw [representative (view B C x) u,representative (view B C (letter i*x)) v,observed _ _ _ h,pin_shift _ (positive hc _ _),inv_letter]
  simp only [ne_eq,branch,twice,not_not]

lemma compatibility [Fintype H] (hc : cells C) (x : FreeGroup A) (i : Dir A) :
    linkedTags i (label B C x) (label B C (letter i*x)) := by
  let m (j k : Slot B H) := ∃ u v, overlap i u v ∧
    (label B C x).1 u = j ∧ (label B C (letter i*x)).1 v = k
  have hm : ∀ j k j' k', m j k → m j' k' → (j = j' ↔ k = k') := by
    rintro _ _ _ _ ⟨u,v,h,rfl,rfl⟩ ⟨u',v',h',rfl,rfl⟩
    simp only [label,id_iff,observed C x i h,observed C x i h']
    constructor
    · exact fun e => congrArg _ e
    · intro e
      have h₀ := congrArg (translate (letter i)) e
      simpa only [twice_translate,inv_mul_cancel,translate_id] using h₀
  obtain ⟨π,hπ⟩ := rename_parts m hm
  exact ⟨π,fun u v h => ⟨hπ _ _ ⟨u,v,h,rfl,rfl⟩,pointer hc x i h⟩⟩

omit [Nonempty H] in
lemma label_shift_view (C D : Site A H → Finset (Site A H)) (x : FreeGroup A)
    (h : ∀ v, D (shift x v) = translate x (C v)) :
    view B D x = view B C 1 := by
  funext u
  rw [view,h,twice_translate,mul_inv_cancel,view,shift_id,inv_one]

lemma root_id (u v : Slot B H) :
    (label B C 1).1 u = (label B C 1).1 v ↔ C (site u) = C (site v) := by
  simp only [label,id_iff,view,shift_id,inv_one,translate_id]

end Label

end Virtual

end FiberBound
